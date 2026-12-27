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
private def s529141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528305946681) (lf 57349) (lf 57349)) (node (lf 53328528793617) (lf 3244399) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216672799) (lf 9150395795362336374814) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 9372026966613175435342) (lf 2056347) (lf 2056347))) (node (node (lf 81000834017446539126980612) (lf 9445872510601273245884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 163831125213194) (lf 1117015863829921888) (lf 163831125213194) (lf 163831125213194)) (node (lf 9445602263833815416992) (lf 9371756733043346669614) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9445746397715736690848)) (node (node (lf 88520417992841) (lf 141303956119745) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325524299827) (lf 9298239956233342550032) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448463) (lf 8265069185507607035956) (lf 14027448463) (lf 14027448463)) (lf 139104396091627)) (node (node (lf 2080612379) (lf 3260715) (lf 2080612379) (lf 2080612379)) (node (lf 138001528610995) (lf 1117010363385823256) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564352149) (lf 8855446063959214129210) (lf 14564352149) (lf 14564352149)) (lf 16577880243))) (node (node (node (lf 1335443) (lf 136905641107641) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 3277175) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117039) (lf 9150485867354883948574) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510338135) (lf 9372081019704308629600) (lf 6510338135) (lf 6510338135))) (node (node (lf 6346382602072256233604) (lf 1153061709118619838) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 7526983229984559317008) (lf 130304812884109) (lf 130304812884109)) (node (lf 126458200129670) (lf 8855301942174068244526) (lf 126458200129670) (lf 126458200129670)) (lf 1089999768121016482)) (node (node (lf 7674638256168252833928) (lf 3293443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702859460773) (lf 1116979577059786776) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368016167084)) (node (node (lf 85837127663781805736280084) (lf 3211583) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 7379472334386467536924) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967054551) (lf 8855401031261475225664) (lf 14967054551) (lf 14967054551)) (lf 139104933028069))) (node (node (node (lf 1122439) (lf 17114816699) (lf 1122439) (lf 1122439)) (node (lf 3020201989) (lf 3277185) (lf 3020201989) (lf 3020201989)) (node (lf 9371810785588483047582) (lf 7600842279266732589100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 2097280) (lf 17114587295) (lf 17114587295))) (node (node (lf 81605370723245044590043142) (lf 70926889590897) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 855780697969049742) (lf 9297942718657935556624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15772262603) (lf 9298086850338686091310) (lf 15772262603) (lf 15772262603)) (lf 1908967)) (node (node (lf 10182836929063844724740) (lf 3260687) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841255) (lf 918834384642424856) (lf 105015642841255) (lf 105015642841255)) (node (lf 114912858317001) (lf 9150503894947532996662) (lf 114912858317001) (lf 114912858317001)) (lf 1648386739695894574)) (node (node (lf 121508719730837) (lf 3211601) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 8265006121918684200988) (lf 106115557187765) (lf 106115557187765)) (node (lf 12691900407449987498056) (lf 9371864833728054919240) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 69826975260759))) (node (node (node (lf 1812062219) (lf 139105067180221) (lf 1812062219) (lf 1812062219)) (node (lf 1515687) (lf 1080962877555081268) (lf 1515687) (lf 1515687)) (node (lf 106115691389089) (lf 8265006130714777223212) (lf 106115691389089) (lf 106115691389089)) (lf 141302345490641)) (node (node (lf 7600770206283894702214) (lf 141304359002361) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 9371810759746200797200) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960662733) (lf 8264961099116549947444) (lf 130306960662733) (lf 130306960662733)) (lf 16175145161)) (node (node (lf 3691241479) (lf 3326231) (lf 3691241479) (lf 3691241479)) (node (lf 16711622837) (lf 1008916274136809496) (lf 16711622837) (lf 16711622837)) (node (lf 123709085524113) (lf 9298276005921082507318) (lf 123709085524113) (lf 123709085524113)) (lf 1153054011597586640)) (node (node (lf 122608365609119) (lf 3440993) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 9298275991627431346204) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 778333) (lf 8855446073854818779212) (lf 778333) (lf 778333)) (lf 135805995245751)))) (node (node (node (node (lf 155655) (lf 141303956300021) (lf 155655) (lf 155655)) (node (lf 35736342732817) (lf 3342703) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251527134608856891422) (lf 7084387480700872769566) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6510321693) (lf 9150593984532266614870) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 8658083903) (lf 112709673787531) (lf 112709673787531)) (node (lf 3020201997) (lf 819734300642705424) (lf 3020201997) (lf 3020201997)) (node (lf 1459221259950292996) (lf 9150404811357684154414) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 942183)) (node (node (lf 114910844559503) (lf 9482770506747171569856) (lf 114910844559503) (lf 114910844559503)) (node (lf 103916265447603) (lf 927827290380009496) (lf 103916265447603) (lf 103916265447603)) (node (lf 999913480378728590) (lf 9150593965840568942644) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104127639725)) (node (node (lf 12550643867) (lf 3162419) (lf 12550643867) (lf 12550643867)) (node (lf 1126004373065261210) (lf 1135030259721961496) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16443449493) (lf 9372026955618059157562) (lf 16443449493) (lf 16443449493)) (lf 66528306159669))) (node (node (node (lf 1409392645) (lf 9445854497302812229816) (lf 1409392645) (lf 1409392645)) (node (lf 123705863938193) (lf 3424633) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866551) (lf 8855364983772758523934) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604055) (lf 1146892) (lf 8523604055) (lf 8523604055))) (node (node (lf 7527046286980775231620) (lf 1148555360443547838) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877965025420) (lf 6420241635954756255760) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7047159881) (lf 7527172397661583638574) (lf 7047159881) (lf 7047159881)) (lf 893029)) (node (node (lf 417811) (lf 3416479) (lf 417811) (lf 417811)) (node (lf 9002839869819446395028) (lf 963864884028997656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395921) (lf 9150449851752004452406) (lf 53331750395921) (lf 53331750395921)) (lf 9298240007367613317292)) (node (node (lf 103914654638235) (lf 3350935) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311925) (lf 8855220867485170778140) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108007568621101266) (lf 8855446067257749012544) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 16712114357))) (node (node (node (lf 1677860873) (lf 70926889558125) (lf 1677860873) (lf 1677860873)) (node (lf 8412526040113556504708) (lf 123156241842200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862583869) (lf 7084360466799689891884) (lf 70922862583869) (lf 70922862583869)) (lf 70925010313297)) (node (node (lf 87420906365063) (lf 70926889525313) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702701) (lf 9297969740255699828752) (lf 11879702701) (lf 11879702701)) (node (lf 15772246155) (lf 9298122879135705120814) (lf 15772246155) (lf 15772246155)) (lf 1908841)) (node (node (lf 12147925139) (lf 3457297) (lf 12147925139) (lf 12147925139)) (node (lf 855785096552530086) (lf 1116992771199516696) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123709085573321) (lf 8265105215404137693238) (lf 123709085573321) (lf 123709085573321)) (lf 8657969257)) (node (node (lf 8117414157133615939732) (lf 3342673) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665309) (lf 7600959364060951412764) (lf 103916399665309) (lf 103916399665309)) (node (lf 103972048137830297584074776) (lf 9298086864632337252424) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 113039213253971786519461942))) (node (node (node (lf 13624254603) (lf 141304224653533) (lf 13624254603) (lf 13624254603)) (node (lf 1351817) (lf 1080963977066709046) (lf 1351817) (lf 1351817)) (node (lf 106115557171361) (lf 9371810775139363586092) (lf 106115557171361) (lf 106115557171361)) (lf 123709890961569)) (node (node (lf 7600842271574514024582) (lf 141304358969585) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289920815357093109778) (lf 8855355968876922372112) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1062970472298815690) (lf 8264979113515059462196) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 15906726091)) (node (node (lf 10256777031044749737990) (lf 3490077) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 4228358203) (lf 1144024264971190296) (lf 4228358203) (lf 4228358203)) (node (lf 8265082710607389065360) (lf 8265006138411358617658) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1153054011328954544)) (node (node (lf 999887088878043278) (lf 3228003) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1564735) (lf 6862972508620426952734) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 9372026965513663807564) (lf 1810635) (lf 1810635)) (lf 9372063017957968363734)))) (node (node (node (node (lf 1138821) (lf 141303956300009) (lf 1138821) (lf 1138821)) (node (lf 53328528744465) (lf 3195253) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691405495) (lf 8265006123018195828766) (lf 106115691405495) (lf 106115691405495)) (node (lf 16980386013) (lf 9372026971011221946454) (lf 16980386013) (lf 16980386013))) (node (node (lf 112709673787525) (lf 141304358985975) (lf 112709673787525) (lf 112709673787525)) (node (lf 59927477723149) (lf 1080943082922508304) (lf 59927477723149) (lf 59927477723149)) (node (lf 15503843529) (lf 7896044228741662457902) (lf 15503843529) (lf 15503843529)) (lf 1990885)) (node (node (lf 114909770817677) (lf 3162371) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915996995733) (lf 819741997224149016) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843434573) (lf 9372026952319524274228) (lf 62127843434573) (lf 62127843434573)) (lf 132507057823917)) (node (node (lf 12550627475) (lf 3309875) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026805) (lf 1144046255204073496) (lf 35738222026805) (lf 35738222026805)) (node (lf 1098999269854691476) (lf 8265042170506912530496) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 13724936103172250681396))) (node (node (node (lf 10000343173) (lf 8523849851) (lf 10000343173) (lf 10000343173)) (node (lf 1008894837821505680) (lf 3391869) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015642808479) (lf 9150593953745941037086) (lf 105015642808479) (lf 105015642808479)) (node (lf 15101321423) (lf 1458226) (lf 15101321423) (lf 15101321423))) (node (node (lf 25840603766799) (lf 70927023841377) (lf 25840603766799) (lf 25840603766799)) (node (lf 516143) (lf 8855211853688846254096) (lf 516143) (lf 516143)) (node (lf 15638077641) (lf 8855337970971087274030) (lf 15638077641) (lf 15638077641)) (lf 16443613413)) (node (node (lf 12013756563) (lf 3195149) (lf 12013756563) (lf 12013756563)) (node (lf 4228309043) (lf 837765192095219736) (lf 4228309043) (lf 4228309043)) (node (lf 62127843385361) (lf 7896107283534492270646) (lf 62127843385361) (lf 62127843385361)) (lf 8523751471)) (node (node (lf 88521223348365) (lf 3178821) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 7896026204447548293148) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287348761) (lf 9298276011418640646208) (lf 53332287348761) (lf 53332287348761)) (lf 9298276040563618513076))) (node (node (node (lf 13490004103) (lf 68727329366077) (lf 13490004103) (lf 13490004103)) (node (lf 12282290311) (lf 1008900885470511148) (lf 12282290311) (lf 12282290311)) (node (lf 96716463925156082222497824) (lf 8855256905078282829868) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 70925010214945)) (node (node (lf 113811198713999) (lf 70926620958785) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953460909) (lf 9150404794865009737744) (lf 12953460909) (lf 12953460909)) (node (lf 7315529805) (lf 9150666020136072118318) (lf 7315529805) (lf 7315529805)) (lf 8121032777)) (node (node (lf 810733704834072708) (lf 3277077) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 963872580610506776) (lf 3825655861) (lf 3825655861)) (node (lf 123709085573265) (lf 9371909859828724056118) (lf 123709085573265) (lf 123709085573265)) (lf 70926084186193)) (node (node (lf 4228128799) (lf 3211609) (lf 4228128799) (lf 4228128799)) (node (lf 106115557138605) (lf 9371864809538799108124) (lf 106115557138605) (lf 106115557138605)) (node (lf 16711885015) (lf 9298167929425630068808) (lf 16711885015) (lf 16711885015)) (lf 140204444672243))) (node (node (node (lf 1155085) (lf 139104664527037) (lf 1155085) (lf 1155085)) (node (lf 1908913) (lf 1144019869408149568) (lf 1908913) (lf 1908913)) (node (lf 141300197728417) (lf 8265069181109560524844) (lf 141300197728417) (lf 141300197728417)) (lf 141302345441489)) (node (node (lf 44532435656719) (lf 141304358904001) (lf 44532435656719) (lf 44532435656719)) (node (lf 6863008549520194945170) (lf 9150512881256066826256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1062970472298815628) (lf 8265042163909842763828) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 68726792429645)) (node (node (lf 10256777044239291924486) (lf 3244321) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 8254873651) (lf 1117004865827602456) (lf 8254873651) (lf 8254873651)) (node (lf 8855446076609772716176) (lf 7600959380553625829434) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852679219)) (node (node (lf 999903581552459918) (lf 3178861) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956091) (lf 7600842271570151194654) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 8855401038958056620110) (lf 1827019) (lf 1827019)) (lf 9372063017957162926262)))) (node (node (node (node (lf 1204359) (lf 136905775325369) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 3162487) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372719) (lf 9371810767442782191646) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810589) (lf 9298240000213807661152) (lf 1810589) (lf 1810589))) (node (node (lf 95118293049477) (lf 141304358756543) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8855139796094808195088) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430101639) (lf 9371783754641110941742) (lf 14430101639) (lf 14430101639)) (lf 1892515)) (node (node (lf 7674566190327676371080) (lf 3227907) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702322573461) (lf 927828389891653656) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 7896044233139708969014) (lf 44535523123217) (lf 44535523123217)) (lf 139104127590605)) (node (node (lf 18143888187405) (lf 3178813) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 7084261378811794538524) (lf 33539064504365) (lf 33539064504365)) (node (lf 1761367) (lf 7896134310629814681664) (lf 1761367) (lf 1761367)) (lf 139104933028083))) (node (node (node (lf 738671712145571973) (lf 16980599019) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1008911880453062800) (lf 3408255) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7084410014100092207262) (lf 9372062969021915398174) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114587351) (lf 1769560) (lf 17114587351) (lf 17114587351))) (node (node (lf 81604190059559036492267526) (lf 70927023808577) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 7600842263873569800208) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668971721) (lf 9371864819434403758126) (lf 128107668971721) (lf 128107668971721)) (lf 1892455)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 7986470967) (lf 1008905279020367896) (lf 7986470967) (lf 7986470967)) (node (lf 101553901283135817486237712) (lf 9371846809433940754486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1648386740367179854)) (node (node (lf 121506840682637) (lf 3293509) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899919687724) (lf 7527109337371195686940) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66526963769417) (lf 8265060189303468556360) (lf 66526963769417) (lf 66526963769417)) (lf 69827109511271))) (node (node (node (lf 900799099506311300) (lf 141304224768237) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 860217) (lf 918829992434565166) (lf 860217) (lf 860217)) (node (lf 106115691421881) (lf 7379562415175108132908) (lf 106115691421881) (lf 106115691421881)) (lf 106390194929469984315408416)) (node (node (lf 96217938911367) (lf 116061638510497148659564608) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174817457) (lf 8265006115321614434320) (lf 16174817457) (lf 16174817457)) (node (lf 7315496973) (lf 9372080992216517935150) (lf 7315496973) (lf 7315496973)) (lf 16175145189)) (node (node (lf 5838725145) (lf 3211543) (lf 5838725145) (lf 5838725145)) (node (lf 12416639157) (lf 1008911876090232856) (lf 12416639157) (lf 12416639157)) (node (lf 114912724066449) (lf 9371954895824997842998) (lf 114912724066449) (lf 114912724066449)) (lf 141303419347153)) (node (node (lf 88521357615247) (lf 3342681) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472861) (lf 8855446047466539712540) (lf 139101174472861) (lf 139101174472861)) (node (lf 16711950553) (lf 9372062992111659581512) (lf 16711950553) (lf 16711950553)) (lf 136905775440087))) (node (node (node (lf 42334217707533) (lf 9445872513900345131196) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959808045) (lf 1144024267454660680) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595545776) (lf 9298276000423524368428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9445746397716005191888)) (node (node (lf 79724190736521) (lf 141304224686305) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061901273685835922) (lf 8855446040869469945872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6375989263) (lf 8855355988668131672116) (lf 6375989263) (lf 6375989263)) (lf 13429734148748914294828)) (node (node (lf 5972959257) (lf 3457321) (lf 5972959257) (lf 5972959257)) (node (lf 138001528627387) (lf 1117005965339246616) (lf 138001528627387) (lf 138001528627387)) (node (lf 1990867) (lf 9150503897146556252218) (lf 1990867) (lf 1990867)) (lf 16443662547)) (node (node (lf 18144022437905) (lf 3309933) (lf 18144022437905) (lf 18144022437905)) (node (lf 69823350956063) (lf 9150368773764572102686) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 9150593980134220103758) (lf 2056403) (lf 2056403)) (lf 66528440393817))))) (node (node (node (node (node (lf 90117) (lf 70926621024345) (lf 90117) (lf 90117)) (node (lf 18143888220177) (lf 3260783) (lf 18143888220177) (lf 18143888220177)) (node (lf 69823216607263) (lf 6863008537417445982238) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224371956932425629850) (lf 9298276019115222040654) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000834017453136398098442) (lf 2089087) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 163831125229578) (lf 1135030262339436640) (lf 163831125229578) (lf 163831125229578)) (node (lf 6778626121) (lf 7084369475098456277038) (lf 6778626121) (lf 6778626121)) (lf 9445746396616225063072)) (node (node (lf 114908697059465) (lf 141303419248833) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 9372026932528314974224) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609573945487) (lf 9150512901047276126260) (lf 122609573945487) (lf 122609573945487)) (lf 132507057873101)) (node (node (lf 3959660571) (lf 3309867) (lf 3959660571) (lf 3959660571)) (node (lf 855787295844221082) (lf 1135024762163740696) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16443400341) (lf 9150593969139103825978) (lf 16443400341) (lf 16443400341)) (lf 16846315699))) (node (node (node (lf 729663413244969092) (lf 141303956185305) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 106113677910161) (lf 3309943) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200686117023) (lf 8855355976573503766558) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510338127) (lf 9298276037806919712880) (lf 6510338127) (lf 6510338127))) (node (node (lf 7526974222789667537028) (lf 9445881521099733975230) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580074636) (lf 8264852992934283558928) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 126458200178822) (lf 9150449847353957941294) (lf 126458200178822) (lf 126458200178822)) (lf 1876069)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 1134993975837704216) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418185) (lf 7896071254737473241142) (lf 62127843418185) (lf 62127843418185)) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736230924) (lf 3244351) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 7600833263271384809500) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577667287) (lf 9150548936441364922432) (lf 16577667287) (lf 16577667287)) (lf 16980582645))) (node (node (node (lf 11208351879) (lf 16846250171) (lf 11208351879) (lf 11208351879)) (node (lf 3557072901) (lf 3309953) (lf 3557072901) (lf 3557072901)) (node (lf 9371806279240076607646) (lf 8264925065921484406828) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1843297)) (node (node (lf 81605370723245044522893318) (lf 70926889590881) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 104465350049934) (lf 9371729694952907980816) (lf 104465350049934) (lf 104465350049934)) (node (lf 13758980235) (lf 9371873826633658515502) (lf 13758980235) (lf 13758980235)) (lf 2023655)) (node (node (lf 10182836931262867980292) (lf 3293455) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322675) (lf 963870381587218456) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573325) (lf 9371864823832450269238) (lf 123709085573325) (lf 123709085573325)) (lf 1974385)) (node (node (lf 121508719730829) (lf 3244369) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187757) (lf 8855301932278463594524) (lf 106115557187757) (lf 106115557187757)) (node (lf 12691792317210438467608) (lf 7896134315027861192776) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 69826975260727))) (node (node (node (lf 122891) (lf 141304224719085) (lf 122891) (lf 122891)) (node (lf 1368201) (lf 837769597188259894) (lf 1368201) (lf 1368201)) (node (lf 106115691323553) (lf 8855301941074556616748) (lf 106115691323553) (lf 106115691323553)) (lf 123710025113761)) (node (node (lf 7600842263877932630150) (lf 141304359002353) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289668611578937106450) (lf 7600959357463881646096) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 121510062301325) (lf 9371765743541136310324) (lf 121510062301325) (lf 121510062301325)) (lf 16712016073)) (node (node (lf 5838921759) (lf 3408153) (lf 5838921759) (lf 5838921759)) (node (lf 16711688377) (lf 1080973869248479256) (lf 16711688377) (lf 16711688377)) (node (lf 132505178546321) (lf 9372062982216054931510) (lf 132505178546321) (lf 132505178546321)) (lf 1153054011597586608)) (node (node (lf 105014032031887) (lf 3473761) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401632412) (lf 9372062967922403770396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 104576584825608356753915930) (lf 9150593979034708475980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310323415)))) (node (node (node (node (lf 155659) (lf 136905775554793) (lf 155659) (lf 155659)) (node (lf 53328528777233) (lf 3457393) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251527134608856825886) (lf 8855274911780210950174) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8389369885) (lf 9298167937122211463254) (lf 8389369885) (lf 8389369885))) (node (node (lf 112710479093899) (lf 8523833463) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094009357) (lf 864770297587499024) (lf 4094009357) (lf 4094009357)) (node (lf 178127595175940) (lf 9297978763947629002798) (lf 178127595175940) (lf 178127595175940)) (lf 194621209362532)) (node (node (lf 88520417976457) (lf 9482770506746634698944) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740181) (lf 963856087935844376) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 9298167918430513791028) (lf 1712209) (lf 1712209)) (lf 130307900154029)) (node (node (lf 10671579283) (lf 3195187) (lf 10671579283) (lf 10671579283)) (node (lf 1126003273486450842) (lf 1144037459110920216) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443482261) (lf 9372062984415078187066) (lf 16443482261) (lf 16443482261)) (lf 68727597867061))) (node (node (node (lf 106501) (lf 9187586568371679461560) (lf 106501) (lf 106501)) (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911243935) (lf 9150512888952648220702) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523604047) (lf 1163278) (lf 8523604047) (lf 8523604047))) (node (node (lf 7527046286980976582788) (lf 2105473) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 7084324422609508073488) (lf 1433647) (lf 1433647)) (node (lf 5973286921) (lf 7600959373956556062766) (lf 5973286921) (lf 5973286921)) (lf 958565)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1008900880973791256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418129) (lf 9298023804341949300790) (lf 62127843418129) (lf 62127843418129)) (lf 8523751527)) (node (node (lf 86322065875085) (lf 3375425) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 9297942725255005323292) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777753) (lf 9371954901322555981888) (lf 1777753) (lf 1777753)) (lf 16980549861))) (node (node (node (lf 4899086345) (lf 70926889558077) (lf 4899086345) (lf 4899086345)) (node (lf 12282355879) (lf 1008895937332641822) (lf 12282355879) (lf 12282355879)) (node (lf 70922862583841) (lf 7084369473998944649260) (lf 70922862583841) (lf 70922862583841)) (lf 70925010280529)) (node (node (lf 113809185431687) (lf 70926889394241) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460911) (lf 7084369458605781860368) (lf 12953460911) (lf 12953460911)) (node (lf 1053955576194228362) (lf 9371909855430677545006) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7047274569)) (node (node (lf 10537312389) (lf 3178773) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974287311026) (lf 1135007169977434136) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 132505178595529) (lf 8855401025763917086774) (lf 132505178595529) (lf 132505178595529)) (lf 8657969233)) (node (node (lf 8117414157133615890572) (lf 3277139) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 8265042150715703230492) (lf 103916399599773) (lf 103916399599773)) (node (lf 12691900407449987383320) (lf 8265105225299742343240) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 113038991888536552793096246))) (node (node (node (lf 10403045515) (lf 141304224653501) (lf 10403045515) (lf 10403045515)) (node (lf 1908901) (lf 1008908582051905594) (lf 1908901) (lf 1908901)) (node (lf 141300197728441) (lf 7600959372857044434988) (lf 141300197728441) (lf 141300197728441)) (lf 141302345474257)) (node (node (lf 1187857) (lf 141304358969569) (lf 1187857) (lf 1187857)) (node (lf 11289920815357227327506) (lf 7896134284241535614992) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 990906280989769868) (lf 8855274923874838855732) (lf 990906280989769868) (lf 990906280989769868)) (lf 137454793089226)) (node (node (lf 10256777044239291973650) (lf 3359007) (lf 10256777044239291973650) (lf 10256777044239291973650)) (node (lf 4094124083) (lf 963882476215304216) (lf 4094124083) (lf 4094124083)) (node (lf 8855378520966094717072) (lf 8855301948771138011194) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9445818463007429755056)) (node (node (lf 999903581619609754) (lf 3260771) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738356244535) (lf 7084333437505344225310) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 9298276018015710412876) (lf 2056413) (lf 2056413)) (lf 9372063017957968363702)))) (node (node (node (node (lf 1204357) (lf 141303956299993) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 3228021) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405487) (lf 8855301933377975222302) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101304989) (lf 9298276023513268551766) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 141304358985919) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 1116971880478343184) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893181575) (lf 8264979110216524578862) (lf 13893181575) (lf 13893181575)) (lf 1876131)) (node (node (lf 114910844559501) (lf 3187075) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702859460787) (lf 837756396002066456) (lf 134702859460787) (lf 134702859460787)) (node (lf 44535523155985) (lf 9298276004821570879540) (lf 44535523155985) (lf 44535523155985)) (lf 139104396091597)) (node (node (lf 12550627467) (lf 3326259) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 1144050653250650136) (lf 35738222026797) (lf 35738222026797)) (node (lf 134154915823764) (lf 8855337980866691924032) (lf 134154915823764) (lf 134154915823764)) (lf 13724918087124272316468))) (node (node (node (lf 10000375941) (lf 8389615675) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079196) (lf 3416479) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 140200551833775) (lf 9150666011339979096094) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 1540156) (lf 17114603743) (lf 17114603743))) (node (node (lf 43432789811215) (lf 70927023841345) (lf 43432789811215) (lf 43432789811215)) (node (lf 385039) (lf 6862972500923845558288) (lf 385039) (lf 385039)) (node (lf 14027399305) (lf 9371846805035894243374) (lf 14027399305) (lf 14027399305)) (lf 15906676901)) (node (node (lf 14161436819) (lf 3244301) (lf 14161436819) (lf 14161436819)) (node (lf 65425170161715) (lf 864786790262095896) (lf 65425170161715) (lf 65425170161715)) (node (lf 62128917192721) (lf 8265042165009354391606) (lf 62128917192721) (lf 62128917192721)) (lf 7583948847)) (node (node (lf 103914654638229) (lf 3195205) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 8264961085922410414108) (lf 68723570810909) (lf 68723570810909)) (node (lf 66526426882121) (lf 9372062987713613070400) (lf 66526426882121) (lf 66526426882121)) (lf 2023543))) (node (node (node (lf 9731907717) (lf 114852675792889672658419772) (lf 9731907717) (lf 9731907717)) (node (lf 15503646887) (lf 819750800632234030) (lf 15503646887) (lf 15503646887)) (node (lf 96718788228421268288241696) (lf 7084387488397454164012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 106390194929471084095537232)) (node (node (lf 96217938911371) (lf 70926084087873) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 7084387473004291375120) (lf 11879686289) (lf 11879686289)) (node (lf 5436448781) (lf 9298239972726016966702) (lf 5436448781) (lf 5436448781)) (lf 16175145191)) (node (node (lf 5838675987) (lf 3293461) (lf 5838675987) (lf 5838675987)) (node (lf 4362543157) (lf 1008908577555300376) (lf 4362543157) (lf 4362543157)) (node (lf 132505178595473) (lf 8855446061760190873654) (lf 132505178595473) (lf 132505178595473)) (lf 111225898279994892218925104)) (node (node (lf 34636831121423) (lf 3227993) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138589) (lf 8265069172313467502620) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709622509769) (lf 9371954905720602493000) (lf 123709622509769) (lf 123709622509769)) (lf 136905775538391))) (node (node (node (lf 24740152582149) (lf 139104664395965) (lf 24740152582149) (lf 24740152582149)) (node (lf 1515657) (lf 963880282359513160) (lf 1515657) (lf 1515657)) (node (lf 141300197695649) (lf 8855446056262632734764) (lf 141300197695649) (lf 141300197695649)) (lf 123709622460577)) (node (node (lf 44532435656717) (lf 141304224751857) (lf 44532435656717) (lf 44532435656717)) (node (lf 8929061901273753084066) (lf 8265105194513416765456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1695823) (lf 8855337974269622157364) (lf 1695823) (lf 1695823)) (lf 68726792233005)) (node (node (lf 2214797333) (lf 3326241) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 963883575726948376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728595) (lf 8855337977568157040698) (lf 1728595) (lf 1728595)) (lf 7986896947)) (node (node (lf 1318945) (lf 3195245) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 7895990176750040891422) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 9298122896727891165262) (lf 2056415) (lf 2056415)) (lf 9372058511608756486326)))) (node (node (node (node (lf 1335431) (lf 141303956283625) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 3211639) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691372703) (lf 7600959365160463040542) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 9372026976508780085344) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093893) (lf 140204578889919) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 6420178585559972954128) (lf 103915460010125) (lf 103915460010125)) (node (lf 126458200178888) (lf 7600923345159537033262) (lf 126458200178888) (lf 126458200178888)) (lf 1990891)) (node (node (lf 7674638247921714299016) (lf 3252619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103916265447573) (lf 963857187447488536) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192783) (lf 8264979114614571089974) (lf 62128917192783) (lf 62128917192783)) (lf 139104127590573)) (node (node (lf 33537319477269) (lf 3244349) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 7526983236581629083676) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986683991) (lf 8265069192104676802624) (lf 7986683991) (lf 7986683991)) (lf 16712114419))) (node (node (node (lf 1105927) (lf 16980598971) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 3178881) (lf 1351843) (lf 1351843)) (node (lf 9371810785588751548590) (lf 6862972516317008347180) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14967038111) (lf 1933420) (lf 14967038111) (lf 14967038111))) (node (node (lf 81605370651179753903570950) (lf 70927023743073) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 104465417232550) (lf 8264925050528321617936) (lf 104465417232550) (lf 104465417232550)) (node (lf 119311039013001) (lf 8265069182209072152622) (lf 119311039013001) (lf 119311039013001)) (lf 974951)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015777091763) (lf 1080962874132037656) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298487312) (lf 7896125297933001785398) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1648386740367179822)) (node (node (lf 121508719763613) (lf 3342661) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899919622172) (lf 8855274910680699322396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332287234073) (lf 8855355999663247949896) (lf 53332287234073) (lf 53332287234073)) (lf 69827109511255))) (node (node (node (lf 1138699) (lf 141304224768189) (lf 1138699) (lf 1138699)) (node (lf 89464347826477860477239304) (lf 1008901984982138926) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115691421873) (lf 7527136367765052981292) (lf 106115691421873) (lf 106115691421873)) (lf 123710025179345)) (node (node (lf 113810124955783) (lf 116061638510497148122693696) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686353) (lf 8855301925681393827856) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323595) (lf 7379517383576880857140) (lf 130306155323595) (lf 130306155323595)) (lf 16712016101)) (node (node (lf 3691192327) (lf 3227927) (lf 3691192327) (lf 3691192327)) (node (lf 12953526455) (lf 1080969471201902616) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353741) (lf 9150666024534118629430) (lf 132506252353741) (lf 132506252353741)) (lf 141303419347121)) (node (node (lf 105014166282395) (lf 3473755) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971869) (lf 9298167905236374257692) (lf 139100905971869) (lf 139100905971869)) (node (lf 16711885001) (lf 8855365009061525962828) (lf 16711885001) (lf 16711885001)) (lf 136905775308983))) (node (node (node (lf 42334217805837) (lf 9445872513900345000124) (lf 42334217805837) (lf 42334217805837)) (node (lf 1342104577880981514) (lf 1135019267223158860) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 9445602264933595545760) (lf 9372062976718496792620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8302034753247350751392)) (node (node (lf 88520417992845) (lf 141304224555201) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 9298167898639304491024) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 9150503893848021368884) (lf 14027448523) (lf 14027448523)) (lf 13429788193594314162220)) (node (node (lf 5973155865) (lf 3162411) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1135020364117164056) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728659) (lf 8855364999165921312826) (lf 1728659) (lf 1728659)) (lf 16443662515)) (node (node (lf 35736342749209) (lf 3342701) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576148511) (lf 9297942726354516951070) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 9298167932724164952142) (lf 1728667) (lf 1728667)) (lf 70926621139033))))) (node (node (node (node (node (lf 155653) (lf 113643749955258445145505848) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 3285391) (lf 35736342732825) (lf 35736342732825)) (node (lf 96111964126363120197550110) (lf 7896026205547059920926) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 9372062995410194464846) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017453136196747268) (lf 8658083959) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1144037461594194016) (lf 1417261) (lf 1417261)) (node (lf 178127595208776) (lf 7896026214343152943150) (lf 178127595208776) (lf 178127595208776)) (lf 843877)) (node (node (lf 97317584773263) (lf 9482770506747171700960) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325524299797) (lf 9372062961325334003728) (lf 64325524299797) (lf 64325524299797)) (node (lf 13893197967) (lf 8855401024664405458996) (lf 13893197967) (lf 13893197967)) (lf 132507057873069)) (node (node (lf 3959676955) (lf 3326251) (lf 3959676955) (lf 3959676955)) (node (lf 1126004373065261234) (lf 1080987063388209176) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16443482329) (lf 9150666026733141884986) (lf 16443482329) (lf 16443482329)) (lf 16309182643))) (node (node (node (lf 1089541) (lf 9445854497302812360920) (lf 1089541) (lf 1089541)) (node (lf 123705863954577) (lf 3342711) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911309487) (lf 9150503881753393463326) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523620447) (lf 9372063014101892137072) (lf 8523620447) (lf 8523620447))) (node (node (lf 7527046280383705464964) (lf 1153061709118423230) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877965025444) (lf 8855148803294062952464) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (lf 860261)) (node (node (lf 172051) (lf 3326211) (lf 172051) (lf 172051)) (node (lf 6936804533563976614036) (lf 1144001175226662936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 8265006136212335362102) (lf 44535388905489) (lf 44535388905489)) (lf 9298240007368015970476)) (node (node (lf 88521223397525) (lf 3277119) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221977645) (lf 6862972507520915324956) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577650899) (lf 9298122889031309770816) (lf 16577650899) (lf 16577650899)) (lf 139104933028021))) (node (node (node (lf 1171591) (lf 9372081034555501134010) (lf 1171591) (lf 1171591)) (node (lf 12148121765) (lf 819744752043212816) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 9371729710346070769708) (lf 1581121) (lf 1581121)) (lf 53332690018385)) (node (node (lf 96216999387275) (lf 70926889590849) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477585) (lf 8264952072126085890064) (lf 4362477585) (lf 4362477585)) (node (lf 15772278987) (lf 8265105211006091182126) (lf 15772278987) (lf 15772278987)) (lf 16577781927)) (node (node (lf 10182836931263069331460) (lf 3326223) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135801968418983) (lf 1008906378532012056) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178595533) (lf 8265069186607118663734) (lf 132505178595533) (lf 132505178595533)) (lf 8657969261)) (node (node (lf 6936696433977169445004) (lf 3260753) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187741) (lf 9371810766343270563868) (lf 106115557187741) (lf 106115557187741)) (node (lf 12691900407449987498008) (lf 8265069196502723313736) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 113039213253971786519593046))) (node (node (node (lf 9597722763) (lf 141304224719069) (lf 9597722763) (lf 9597722763)) (node (lf 1908903) (lf 963870386754863158) (lf 1908903) (lf 1908903)) (node (lf 141300197744817) (lf 9150449846254446313516) (lf 141300197744817) (lf 141300197744817)) (lf 123709890961617)) (node (node (lf 7600842271574581174410) (lf 141304359002337) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11289920815357227335731) (lf 8855337954478412857360) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 130306155323533) (lf 7379535397975390371892) (lf 130306155323533) (lf 130306155323533)) (lf 9150666052579048063176)) (node (node (lf 5838921735) (lf 3424537) (lf 5838921735) (lf 5838921735)) (node (lf 1531963) (lf 1117002666804314136) (lf 1531963) (lf 1531963)) (node (lf 132506252353681) (lf 9372080996614564446262) (lf 132506252353681) (lf 132506252353681)) (lf 1085497268139327664)) (node (node (lf 122608365592719) (lf 3162467) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298010295745849426076) (lf 7084324430306089467934) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1827037) (lf 9150666036628746534988) (lf 1827037) (lf 1827037)) (lf 140204310323383)))) (node (node (node (node (lf 1161938600137375748) (lf 136905775554777) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 53330676293661) (lf 3482023) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608588390430) (lf 9150422816960100646942) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843421) (lf 9371954913417183887446) (lf 1843421) (lf 1843421))) (node (node (lf 86321394720901) (lf 8523800639) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315365933) (lf 963849490866044944) (lf 7315365933) (lf 7315365933)) (node (lf 178127595208708) (lf 9371765740242601426990) (lf 178127595208708) (lf 178127595208708)) (lf 1892581)) (node (node (lf 114908697043081) (lf 9482770504547611443392) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025331) (lf 1008892084880637976) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523156041) (lf 9150666023434607001652) (lf 44535523156041) (lf 44535523156041)) (lf 139104396091621)) (node (node (lf 10671579275) (lf 3227955) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078618) (lf 1117024657037197336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134155184308434) (lf 9372080998813587701818) (lf 134155184308434) (lf 134155184308434)) (lf 13724936103172250681444))) (node (node (node (lf 172037) (lf 9445854497302006923448) (lf 172037) (lf 172037)) (node (lf 123708011454609) (lf 3187075) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866543) (lf 9371909846634584522782) (lf 140200551866543) (lf 140200551866543)) (node (lf 6375989279) (lf 1212436) (lf 6375989279) (lf 6375989279))) (node (node (lf 1171471) (lf 70927023841401) (lf 1171471) (lf 1171471)) (node (lf 401455) (lf 7527046280379342618640) (lf 401455) (lf 401455)) (node (lf 12101532535098593320968) (lf 7896107279136445759534) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 15906709733)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1080958476085461016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192777) (lf 9371810780636921724982) (lf 62128917192777) (lf 62128917192777)) (lf 7584145455)) (node (node (lf 103914386186389) (lf 3408193) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 9371729701549977747484) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332287348809) (lf 9298239982621621616704) (lf 53332287348809) (lf 53332287348809)) (lf 16980549813))) (node (node (node (lf 4899151881) (lf 70926889492541) (lf 4899151881) (lf 4899151881)) (node (lf 11745419399) (lf 783720904101576748) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 7896026213243641315372) (lf 70922862567473) (lf 70922862567473)) (lf 53332287299617)) (node (node (lf 96217938927759) (lf 70926621089889) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 7896026197850478526480) (lf 11879702673) (lf 11879702673)) (node (lf 1679437) (lf 8855446057362144362542) (lf 1679437) (lf 1679437)) (lf 8121098345)) (node (node (lf 12147990677) (lf 3195157) (lf 12147990677) (lf 12147990677)) (node (lf 1107986675685277862) (lf 1144014369366392856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 114912858284177) (lf 9150548930943806783542) (lf 114912858284177) (lf 114912858284177)) (lf 8657969201)) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 8855337961075482624028) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272279) (lf 8855401035659521736776) (lf 15101272279) (lf 15101272279)) (lf 113039213253971785714155574))) (node (node (node (lf 13624270987) (lf 141304224522429) (lf 13624270987) (lf 13624270987)) (node (lf 1515697) (lf 1080966176089964602) (lf 1515697) (lf 1515697)) (node (lf 106115557105825) (lf 8855355984270085161004) (lf 106115557105825) (lf 106115557105825)) (lf 123709890896033)) (node (node (lf 18143082831885) (lf 141304358969537) (lf 18143082831885) (lf 18143082831885)) (node (lf 102816619602099) (lf 8265069165716397735952) (lf 102816619602099) (lf 102816619602099)) (node (lf 1062963875027697804) (lf 9298023803242437673012) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1941613)) (node (node (lf 10256777044238889271302) (lf 3178785) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 4228341811) (lf 1008918473160097816) (lf 4228341811) (lf 4228341811)) (node (lf 8855446076609906966672) (lf 9298023806540972556346) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1990771)) (node (node (lf 8191210140627843104910) (lf 3309923) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244527) (lf 7379481342685233922078) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 9372062994310682837068) (lf 1810587) (lf 1810587)) (lf 9372063017957968232630)))) (node (node (node (node (lf 1335429) (lf 141303956299961) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 3277173) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691405471) (lf 9150449838557864919070) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810637) (lf 9372062999808240975958) (lf 1810637) (lf 1810637))) (node (node (lf 112710479126669) (lf 141304358953183) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 5829873768000938803216) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503909065) (lf 8855274920576303972398) (lf 15503909065) (lf 15503909065)) (lf 1925351)) (node (node (lf 114910844690577) (lf 3195139) (lf 114910844690577) (lf 114910844690577)) (node (lf 99517816152213) (lf 864777994168942616) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 9372062981116543303732) (lf 53331750412361) (lf 53331750412361)) (lf 139104396091565)) (node (node (lf 6862900449933387776138) (lf 3391797) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 1144052852273938456) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155184259220) (lf 9371846814931498893376) (lf 134155184259220) (lf 134155184259220)) (lf 13724936101522781798452))) (node (node (node (lf 11074117765) (lf 17114833147) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 3359103) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551833759) (lf 9298239963929923944478) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321375) (lf 1556542) (lf 15101321375) (lf 15101321375))) (node (node (lf 43433863553039) (lf 70927023808625) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228243471) (lf 7084333429808762830864) (lf 4228243471) (lf 4228243471)) (node (lf 15638143177) (lf 8265060175009817395246) (lf 15638143177) (lf 15638143177)) (lf 16443547813)) (node (node (lf 945853788618653843) (lf 3260685) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3691405351) (lf 1008901980485435416) (lf 3691405351) (lf 3691405351)) (node (lf 101553901350691461298487368) (lf 8855337975369133785142) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 8523669583)) (node (node (lf 121506840682645) (lf 3227973) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 8855256896282189807644) (lf 68723570745373) (lf 68723570745373)) (node (lf 48934106505241) (lf 9372081002112122585152) (lf 48934106505241) (lf 48934106505241)) (lf 69827109511283))) (node (node (node (lf 13490004101) (lf 114852675792889672121417788) (lf 13490004101) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 837765199141748782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288176160) (lf 8855274919476792344620) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 106389051217826615441096736)) (node (node (lf 113810124955787) (lf 116061638510497148659695712) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 8264979093723850162192) (lf 16174686381) (lf 16174686381)) (node (lf 59928820162573) (lf 9372026949020989390894) (lf 59928820162573) (lf 59928820162573)) (lf 16712016103)) (node (node (lf 2080579591) (lf 3326229) (lf 2080579591) (lf 2080579591)) (node (lf 4362543129) (lf 1080966172666970136) (lf 4362543129) (lf 4362543129)) (node (lf 123709085556937) (lf 9150593966940080570422) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347177)) (node (node (lf 4228112399) (lf 3277145) (lf 4228112399) (lf 4228112399)) (node (lf 139101174472885) (lf 8855364982673246896156) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904298930391) (lf 9150666034429723279432) (lf 136904298930391) (lf 136904298930391)) (lf 140204444672215))) (node (node (node (lf 24740957921293) (lf 139104127525053) (lf 24740957921293) (lf 24740957921293)) (node (lf 1908921) (lf 1008916278633300040) (lf 1908921) (lf 1908921)) (node (lf 141300197630113) (lf 9371954890327439704108) (lf 141300197630113) (lf 141300197630113)) (lf 141302345441441)) (node (node (lf 82209907429036952849072136) (lf 141304224751841) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8929043885775664726162) (lf 8855401004873196158992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6376005711) (lf 9150485879449511854132) (lf 6376005711) (lf 6376005711)) (lf 13429788193594314358860)) (node (node (lf 5972893717) (lf 3408169) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 1008919572671741976) (lf 105016045559987) (lf 105016045559987)) (node (lf 1522279351986053138) (lf 9150485882748046737466) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16577896691)) (node (node (lf 18144022470681) (lf 3244397) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356146207) (lf 8264925058224903012382) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 9371909873022863589454) (lf 1826971) (lf 1826971)) (lf 2039929)))) (node (node (node (node (lf 1204363) (lf 141303956283609) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972785569808) (lf 3228023) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 140200686117047) (lf 8265042151815214858270) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832738461) (lf 9298276029010826690656) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835717) (lf 140204310257855) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884133) (lf 6862900443329807499280) (lf 130304812884133) (lf 130304812884133)) (node (lf 117661570236550) (lf 7896071250339426730030) (lf 117661570236550) (lf 117661570236550)) (lf 1925283)) (node (node (lf 7674638256168252850316) (lf 3260675) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859493557) (lf 1008893184392282136) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412305) (lf 8855274924974350483510) (lf 53331750412305) (lf 53331750412305)) (lf 139104127393965)) (node (node (lf 33537319477261) (lf 3277117) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 8855148809891132719132) (lf 68723570860085) (lf 68723570860085)) (node (lf 12618104422856315822162) (lf 8855365002464456196160) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16980549875))) (node (node (node (lf 122887) (lf 17114816755) (lf 122887) (lf 122887)) (node (lf 1368227) (lf 3211649) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751548574) (lf 7084333445201925619756) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114587343) (lf 1998964) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370723237347941498886) (lf 70927023743041) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96768768655502) (lf 8855220860888101011472) (lf 96768768655502) (lf 96768768655502)) (node (lf 1044953874766045320) (lf 8855364992568851546158) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 843815)) (node (node (lf 10182728842672787832836) (lf 3211535) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 1116991671687872536) (lf 135802102669491) (lf 135802102669491)) (node (lf 101553901350691461298454544) (lf 8265060179407863906358) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1648379043114500142)) (node (node (lf 103914386137229) (lf 3424585) (lf 103914386137229) (lf 103914386137229)) (node (lf 95509714816837451367415836) (lf 9150422815860589019164) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66526963769369) (lf 9150503904843137646664) (lf 66526963769369) (lf 66526963769369)) (lf 69827109511223))) (node (node (node (lf 1006739467) (lf 139105067245805) (lf 1006739467) (lf 1006739467)) (node (lf 1368229) (lf 1144009973803499566) (lf 1368229) (lf 1368229)) (node (lf 106115691421857) (lf 7600923344060025405484) (lf 106115691421857) (lf 106115691421857)) (lf 141302345490649)) (node (node (lf 113811198828687) (lf 116061638510494949099438144) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497320592) (lf 9150449830861283524624) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724082829) (lf 7527091336166825705524) (lf 114912724082829) (lf 114912724082829)) (lf 15638241481)) (node (node (lf 5838921753) (lf 3277079) (lf 5838921753) (lf 5838921753)) (node (lf 16711622839) (lf 1135012667535654936) (lf 16711622839) (lf 16711622839)) (node (lf 132505178579089) (lf 9298239977124063477814) (lf 132505178579089) (lf 132505178579089)) (lf 132507057660081)) (node (node (lf 105014166282383) (lf 3318163) (lf 105014166282383) (lf 105014166282383)) (node (lf 7084401006900703232156) (lf 9150666010240467468316) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904298930377) (lf 8855401037858544992332) (lf 136904298930377) (lf 136904298930377)) (lf 140204310421719))) (node (node (node (lf 80999653353768227677749252) (lf 9445872513899808129212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 163831125229612) (lf 1008923975214694486) (lf 163831125229612) (lf 163831125229612)) (node (lf 9445602264933595480224) (lf 7896017207143898185774) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9445746397716005191840)) (node (node (lf 97316511015053) (lf 141303956250849) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 9371954874934276915216) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858300559) (lf 9298077846437966217268) (lf 114912858300559) (lf 114912858300559)) (lf 13429788191944442740780)) (node (node (lf 48930482233365) (lf 3195179) (lf 48930482233365) (lf 48930482233365)) (node (lf 138001394393267) (lf 1008923970718318616) (lf 138001394393267) (lf 138001394393267)) (node (lf 14430134419) (lf 8855401027962940342330) (lf 14430134419) (lf 14430134419)) (lf 16846348531)) (node (node (lf 53328528793625) (lf 3162479) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638307647519) (lf 9371729702649489375262) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056395) (lf 9371954909019137376334) (lf 2056395) (lf 2056395)) (lf 70926621122649))))) (node (node (node (node (node (lf 90119) (lf 113643749955257345633878072) (lf 90119) (lf 90119)) (node (lf 53328528777241) (lf 3309935) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251527134608856891438) (lf 9150404802561591132190) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 8389402717) (lf 8855446079352376918102) (lf 8389402717) (lf 8389402717))) (node (node (lf 81000834017453136398098436) (lf 70927023792191) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288702989) (lf 1144046257687216240) (lf 3288702989) (lf 3288702989)) (node (lf 178125984563204) (lf 8264961095818015064110) (lf 178125984563204) (lf 178125984563204)) (lf 942181)) (node (node (lf 114909770817679) (lf 9482770506747171700928) (lf 114909770817679) (lf 114909770817679)) (node (lf 93091568025198314593222676) (lf 819740897712504856) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966972559) (lf 8855446060660679245876) (lf 14966972559) (lf 14966972559)) (lf 139104127639757)) (node (node (lf 10671595675) (lf 3440941) (lf 10671595675) (lf 10671595675)) (node (lf 9224227824150620029082) (lf 1117015860944044056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832836757) (lf 9298239979323086733370) (lf 14832836757) (lf 14832836757)) (lf 2007157))) (node (node (node (lf 73733) (lf 9445854497302812360888) (lf 73733) (lf 73733)) (node (lf 106113677893777) (lf 3375481) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015911309471) (lf 8265069173412979130398) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338079) (lf 9372081028500401651824) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980976582794) (lf 1153061708849987774) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 9150296708473952649232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973352521) (lf 9371810776238875213870) (lf 5973352521) (lf 5973352521)) (lf 7852630117)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 864785690750451736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 8855301946572114755638) (lf 62128917192781) (lf 62128917192781)) (lf 9298226494919463764140)) (node (node (lf 88521223397517) (lf 3326271) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977629) (lf 8264925057125391384604) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577716439) (lf 9371909865326282195008) (lf 16577716439) (lf 16577716439)) (lf 16712114405))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 100066497314840) (lf 12148056197) (lf 12148056197)) (node (lf 35738356260897) (lf 6715425585324827770924) (lf 35738356260897) (lf 35738356260897)) (lf 53332555800657)) (node (node (lf 113809185431691) (lf 70926889525345) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 9150395787665754980368) (lf 7583703057) (lf 7583703057)) (node (lf 13893197963) (lf 8855401021365870575662) (lf 13893197963) (lf 13893197963)) (lf 1892519)) (node (node (lf 10537312403) (lf 3375377) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 1080963973643681816) (lf 135802505322663) (lf 135802505322663)) (node (lf 114912858316945) (lf 8855364996966898057270) (lf 114912858316945) (lf 114912858316945)) (lf 7584194641)) (node (node (lf 8117288054694580748428) (lf 3293521) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472891) (lf 7527172387765978988572) (lf 139101174472891) (lf 139101174472891)) (node (lf 12691900403601495359512) (lf 8855365006862502707272) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 113039213253971786519593014))) (node (node (node (lf 10403029131) (lf 141304224719037) (lf 10403029131) (lf 10403029131)) (node (lf 1450149) (lf 1008906383028650038) (lf 1450149) (lf 1450149)) (node (lf 141300197744801) (lf 9298023798844391161900) (lf 141300197744801) (lf 141300197744801)) (lf 141302345474265)) (node (node (lf 7600842271574581174406) (lf 141304359002305) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11289920813158069854226) (lf 8265060158517142978576) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306960629901) (lf 7527109350565335220276) (lf 130306960629901) (lf 130306960629901)) (lf 16846266603)) (node (node (lf 10256632915856673882118) (lf 3391773) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 34638710399027) (lf 1135017065582231576) (lf 34638710399027) (lf 34638710399027)) (node (lf 8855446076609906966728) (lf 7379562422871689527354) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1153054011597390000)) (node (node (lf 855771900802187406) (lf 3195235) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9298023808193998979228) (lf 6641611579735509680158) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810643) (lf 9298239989218691383372) (lf 1810643) (lf 1810643)) (lf 140204310192311)))) (node (node (node (node (lf 1106053) (lf 136905775554745) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 3178869) (lf 35736342700049) (lf 35736342700049)) (node (lf 96114251522628260181950494) (lf 7379562407478526738462) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305037) (lf 9150666042126304673878) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743109) (lf 115457138711704186634616894) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234829) (lf 1008885487810838544) (lf 7315234829) (lf 7315234829)) (node (lf 14430101705) (lf 7084387489496965791790) (lf 14430101705) (lf 14430101705)) (lf 1925349)) (node (node (lf 97317584773261) (lf 9482761497348356702400) (lf 97317584773261) (lf 97317584773261)) (node (lf 103915996995749) (lf 783713199668314136) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750412365) (lf 9298239976024551850036) (lf 53331750412365) (lf 53331750412365)) (lf 132507057823949)) (node (node (lf 12550660251) (lf 3277107) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 1135039055815114776) (lf 1548349) (lf 1548349)) (node (lf 120960776290452) (lf 7600959383852160712768) (lf 120960776290452) (lf 120960776290452)) (lf 112434676557187077582389300))) (node (node (node (lf 9463472261) (lf 9445854496202495295672) (lf 9463472261) (lf 9463472261)) (node (lf 864779649745649808) (lf 3219847) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551866527) (lf 8855446048566051340318) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321431) (lf 1310752) (lf 15101321431) (lf 15101321431))) (node (node (lf 43431850270731) (lf 70927023841393) (lf 43431850270731) (lf 43431850270731)) (node (lf 4228243471) (lf 8264916043329066860560) (lf 4228243471) (lf 4228243471)) (node (lf 14564335817) (lf 8265042160611307880494) (lf 14564335817) (lf 14564335817)) (lf 16443580645)) (node (node (lf 14161191059) (lf 3178765) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 819750793317302296) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 7600959378354602573878) (lf 53331750363153) (lf 53331750363153)) (lf 8523751503)) (node (node (lf 103914386186381) (lf 3506497) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 8855247889082935050268) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769431) (lf 9372026958916594040896) (lf 66526963769431) (lf 66526963769431)) (lf 16443547829))) (node (node (node (lf 9731907719) (lf 68727329366109) (lf 9731907719) (lf 9731907719)) (node (lf 15503581351) (lf 864785697394393132) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 8264961094718503436332) (lf 70922862567457) (lf 70922862567457)) (lf 70925010280481)) (node (node (lf 113810124972175) (lf 70926621089857) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 8264961079325340647440) (lf 16174686383) (lf 16174686383)) (node (lf 5167996941) (lf 9371954891426951331886) (lf 5167996941) (lf 5167996941)) (lf 7584161865)) (node (node (lf 12147925125) (lf 3227925) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974287311014) (lf 864793387331960856) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 132506252353743) (lf 9298122883533751631926) (lf 132506252353743) (lf 132506252353743)) (lf 7583965233)) (node (node (lf 2214846479) (lf 3178841) (lf 2214846479) (lf 2214846479)) (node (lf 139100906021021) (lf 8855355975473992138780) (lf 139100906021021) (lf 139100906021021)) (node (lf 14564384969) (lf 8855446071655795523656) (lf 14564384969) (lf 14564384969)) (lf 113039213249465437307715638))) (node (node (node (lf 909811796654784651) (lf 139104664527069) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1450121) (lf 1008911880586788928) (lf 1450121) (lf 1450121)) (node (lf 141300197728433) (lf 9150503889449974857772) (lf 141300197728433) (lf 141300197728433)) (lf 141302345474209)) (node (node (lf 44531361898509) (lf 141304358904033) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617462112403) (lf 8855364976076177129488) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727060930637)) (node (node (lf 10256777044239291973638) (lf 3211553) (lf 10256777044239291973638) (lf 10256777044239291973638)) (node (lf 3959840795) (lf 1080976068271767576) (lf 3959840795) (lf 3959840795)) (node (lf 8855446076609906933904) (lf 9371810782835944980538) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7986913395)) (node (node (lf 999903581619609742) (lf 3342691) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 35738356244511) (lf 7527055295275178770462) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827027) (lf 8265105228598277226574) (lf 1827027) (lf 1827027)) (lf 9150697582724241866934)))) (node (node (node (node (lf 1138823) (lf 136905775456473) (lf 1138823) (lf 1138823)) (node (lf 87046201075363972919820312) (lf 3342709) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 140200686117051) (lf 9298023791147809767454) (lf 140200686117051) (lf 140200686117051)) (node (lf 2072797) (lf 9150666047623862812768) (lf 2072797) (lf 2072797))) (node (node (lf 112711552868493) (lf 141304358953151) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 6420169578360718196752) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430052487) (lf 9297996778346138517550) (lf 14430052487) (lf 14430052487)) (lf 1990887)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322573477) (lf 900806791724777496) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 7379535399074901999670) (lf 62127843434569) (lf 62127843434569)) (lf 132507057627309)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 6715326497336932417564) (lf 68723839311931) (lf 68723839311931)) (node (lf 134155184308372) (lf 8855355995265201438784) (lf 134155184308372) (lf 134155184308372)) (lf 13724936103172250566708))) (node (node (node (lf 11074183301) (lf 16980599027) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079184) (lf 3383707) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551768223) (lf 9372026940224896368670) (lf 140200551768223) (lf 140200551768223)) (node (lf 14967038159) (lf 1704016) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863667727) (lf 70927023808609) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155279) (lf 7527055287578597376016) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564270217) (lf 8855355985369596788782) (lf 14564270217) (lf 14564270217)) (lf 1099008067021611172)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 7986405427) (lf 1080959575597105176) (lf 7986405427) (lf 7986405427)) (node (lf 101553310987325458780586000) (lf 9150485880549023481910) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523472943)) (node (node (lf 103914654638221) (lf 3260741) (lf 103914654638221) (lf 103914654638221)) (node (lf 95507501207548606221221916) (lf 9150404801462079504412) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66526426882073) (lf 7896125307828606435400) (lf 66526426882073) (lf 66526426882073)) (lf 66528440377399))) (node (node (node (lf 13490069641) (lf 141304224768245) (lf 13490069641) (lf 13490069641)) (node (lf 466993) (lf 900815593925050414) (lf 466993) (lf 466993)) (node (lf 96718788228421268019740704) (lf 9371783753541599313964) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 106390194929471083827036192)) (node (node (lf 113811198697611) (lf 116061638510497148659695680) (lf 113811198697611) (lf 113811198697611)) (node (lf 12953460881) (lf 9371783738148436525072) (lf 12953460881) (lf 12953460881)) (node (lf 6241755149) (lf 9372062977818008420398) (lf 6241755149) (lf 6241755149)) (lf 15638257865)) (node (node (lf 3691241497) (lf 3162391) (lf 3691241497) (lf 3691241497)) (node (lf 8120639513) (lf 1116994970222805016) (lf 8120639513) (lf 8120639513)) (node (lf 132505178579145) (lf 9298167919530025418806) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856721)) (node (node (lf 86441664369572614550798350) (lf 3293529) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139101174472877) (lf 9150548916650155622428) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101272265) (lf 9372026963314640552008) (lf 15101272265) (lf 15101272265)) (lf 140204444672183))) (node (node (node (lf 42333143965709) (lf 9445872513900345131228) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009300832780424) (lf 1080973872671359048) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 7121298999747529801888) (lf 9372026947921477763116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 141302345375905)) (node (node (lf 82209907429036952849055752) (lf 141304224751809) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8929061900174174208146) (lf 9371909838938003128336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465167) (lf 8265060178308352278580) (lf 5436465167) (lf 5436465167)) (lf 13429788193594314358828)) (node (node (lf 3825475609) (lf 3424553) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 1080977167783411736) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761491) (lf 8855355991966666555450) (lf 1761491) (lf 1761491)) (lf 16846332147)) (node (node (lf 18144022470673) (lf 3260781) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823350956079) (lf 8855220868584682405918) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 8855446074954330406990) (lf 1728715) (lf 1728715)) (lf 70926621139061)))) (node (node (node (node (lf 1335435) (lf 141303956283577) (lf 1335435) (lf 1335435)) (node (lf 88521357631633) (lf 3252619) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691307167) (lf 8855337962174994251806) (lf 106115691307167) (lf 106115691307167)) (node (lf 16980353181) (lf 9372063005305799114848) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 1153061709118619870) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 7084261372214724771856) (lf 130303739076749) (lf 130303739076749)) (node (lf 126457663258758) (lf 8265006131814288850990) (lf 126457663258758) (lf 126457663258758)) (lf 1990819)) (node (node (lf 7674638256168252850312) (lf 3285391) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996881045) (lf 1080950779503951896) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843434513) (lf 9150422830154240180278) (lf 62127843434513) (lf 62127843434513)) (lf 9298240007368016167116)) (node (node (lf 33537050976269) (lf 3162431) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 7084324429206577840156) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564384979) (lf 8265105220901695832128) (lf 14564384979) (lf 14564384979)) (lf 139104664576181))) (node (node (node (lf 9597689991) (lf 17114816747) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 3244417) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751483038) (lf 7527055302971760164908) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14966972575) (lf 2015350) (lf 14966972575) (lf 14966972575))) (node (node (lf 81605370723245044590043146) (lf 70927023611969) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 104465417232526) (lf 9150368766067990708240) (lf 104465417232526) (lf 104465417232526)) (node (lf 13893214411) (lf 9150512897748741242926) (lf 13893214411) (lf 13893214411)) (lf 16577798375)) (node (node (lf 10182836931263069331474) (lf 3244303) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802505339063) (lf 864791188308672536) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901350691461164236816) (lf 8855355989767643299894) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1648386740366983214)) (node (node (lf 121506572181645) (lf 3178833) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899516968988) (lf 9371783744745506291740) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66526426767385) (lf 9298077857433082495048) (lf 66526426767385) (lf 66526426767385)) (lf 66528440148023))) (node (node (node (lf 106507) (lf 139105067245757) (lf 106507) (lf 106507)) (node (lf 1450151) (lf 1008905283517022260) (lf 1450151) (lf 1450151)) (node (lf 141300197744829) (lf 7896071249239915102252) (lf 141300197744829) (lf 141300197744829)) (lf 123710025179297)) (node (node (lf 6420178585566483398790) (lf 116061638501487749844697152) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 7896026217641687826484) (lf 130305886871693) (lf 130305886871693)) (lf 16712081641)) (node (node (lf 3691241491) (lf 3293463) (lf 3691241491) (lf 3691241491)) (node (lf 12953526453) (lf 1144019866924613656) (lf 12953526453) (lf 12953526453)) (node (lf 132506252353737) (lf 9372026953419035902006) (lf 132506252353737) (lf 132506252353737)) (lf 141303419117745)) (node (node (lf 122606352326799) (lf 3375457) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697964) (lf 9372026939125384740892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1117015867454570696) (lf 9150548943038434689100) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204310421687))) (node (node (node (lf 81000833945388945089052676) (lf 9335178535360133824700) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 163830319906826) (lf 1080987066810892384) (lf 163830319906826) (lf 163830319906826)) (node (lf 9445602264933327044768) (lf 9150395804158429397038) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9445746397716005126304)) (node (node (lf 114908697059469) (lf 141303956250817) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834773) (lf 9150666003643397701648) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966989007) (lf 7896134304032744914996) (lf 14966989007) (lf 14966989007)) (lf 110016824881924623227781164)) (node (node (lf 84628054252200188107194376) (lf 3244331) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015911276699) (lf 1080981565829988376) (lf 105015911276699) (lf 105015911276699)) (node (lf 16443449555) (lf 9150548933142830039098) (lf 16443449555) (lf 16443449555)) (lf 16577880275)) (node (node (lf 35736342749201) (lf 3211631) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216672815) (lf 8855247890182446678046) (lf 69823216672815) (lf 69823216672815)) (node (lf 1663131) (lf 9150666037728258162766) (lf 1663131) (lf 1663131)) (lf 70926621122617))))))
set_option maxRecDepth 524288 in
private def p529141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13347d7891312ae27f40b6817102f2073471781b108ce08bc07d8fc29f5f1aa47d74eb98d52129c7cc89b1136e244c48f8a151d713ebe4d884849d73255c36180251d723ec47178e31036208fc09687811f7638ac7d781d51c6a0d0c17882f51f921faa7d7c12d004a0014000817102ce16dc7d74f25847e04b43c082f50fd60bec1888f249fa338c47e7c23f025a1e0418882f49f9b0bec1b282e89f971dd440487ea9f930bec792c7f51e493f1e42883010f293d4e0ed83771ea53d6e0bc8f5a9f8b244c4f28f629f8738ac27b8ef09f8305e400280011f7e05b47158599008a12827dfc005000205e47dec1cf02cd0df6096823f06220bdc1bd837d0c053eee0328fb9808a3a5a7dbc1d51f593ed635380050dea1be44238851050a38cc23883e707c60bec18883651c620b8c7918fb3931e28144f54fb193ca3c8a7d7c15105f60c44792cf250f2d3eb615780c29eab279c7914eb9800a00040bc864d1d7216640b68f5512ad3ae636180250e8e3eac7158065008a3a5c2518e3109e63c8c75c85349f57001400081cf01e2059c29f89bf1f5328b44ab4fa7800a00040b881cd03aa08c47d2c0fb1c553e8e30786789f4321347cfc28d0df93e760bc864f0b913e6e26686a909093e6635584849f2f1dbc3fc87c49f2b1a9c4f886fc9f271dbc76c8f139e26286a75fcebf12ad3b663b78ed89c971d1c39c407381d6009414280731c5201947254f9186ca0da41b68e331c6206cc18883e49d5b000c13f43ff800a3ab2073c7390e7a0014000840307fe05c2072c0e5002e039a7c7c9f9126f277449b4f8d851e3e0a7c5c005000205e40e881689f130d9c7714f87851609fa7c2c86b08e2242a7c1c0031f0309fc37c8f7f92f628b44f84f7d909221447208e3303663a62798cf3101753dee3258f798ea214d27bacf751c75275e49189d69eef14445ba4f758dce1a8275cceb913c93dce4858e409ee324347204ef39de638d27b7c06501f606c40514f6d940a27127b5c12f0256180a74bc23f1d2d3da64ad8a1f134520364068e389ecf28b449d4f65856602f27b1c6a70d153d8651689ce9ebf1a2c4f28f5d9226283c3c64f5b8c9a170a7acce331eaf0c447184f559226273c2e14f5380ce06ac0ca4f3d9e7a0a0a7a8c7f50b8d3d3e2a9811e9e9b1f147a5cf270e813d2605e8f478e7e3d164a189dd140d3d0e42387909e831e047184f3f8df21bd4142884707cd3cf61b58e329e77211c3c64f3986d63b8a780c23f025a3c0279bc00305053cd61b282829e670d0c3f94f31927e3cbe50f895a9e5b249c4b04f2b8fe638fa771c0051dc53ca650787949e4f287450f8a009dc71dc47714f2590a238ca791c6a71cad3c867188f1f825a0c4478ec37505ed3c6e2a98e369e3316942d386029e2f00740a84f158ede3c4e3538f11922e279c3454f0f8ffa1e32786c0050ee60baa785c9591e1328bc4c542f1825a08fc188837505e13c1e491895e9e0b38c4096831102a13c0e0a68e2c9e031e0417c4eff85023bf64978efb945a25ea77cc2b318793bde77b89829d6b0dac75a4ef7817a3bd649189429de71a1444188970e721d2c7204ef185661cf2777c12905fe3bb60ba81409dd71c1c3504401855e3ba21fec68507fa10043a04ee980c6030a773c36705c93b9600d8019065e0ce417a87811c7d3b8e18082e89dc30b4c08d4edf92fa3b76517893c9db701147154ed98ff21f2a76bc28504fd3b560ea80b89da7192c768c7fb0b813b3e517897c9d9b1e0417a4ec18d0e0f9c1f182fb06ca0dd47604ecb86f221841f14ec981f6077411b4ec78d0e05161b582e8827f0514002813e9d8b119c7174813902638fa761c1cd01753b061748e30924b249c4924ebf945a24ba75ec2db02353aee4888eb9945a26fa75bc2f11c613ad614582809d6704940a14441888238d2576c2b31c5519d633a8e2e95c72b8c29885331b892b8e576852d15c53ac648585dd120d3abe0cb82309d4b04a47524ead86620baa755c0ef01793aa6186831704ed3a9e14282a10502017c7144ea586623a8e1b682ea9d4312942798599008a127274fc02b1cde136474ec9bb010a24e649389389d3700ac0bc8125033204f274cc67708e208e274bc12d00451d663ac8e3a9d2b1e043504e93911211242064e9189ca1d642b64e8f894a1b0c0158e6f1c763a2c71e8e8d8d56393a745c7750d621a82744c02509153a1e342848a9d0b00b42454e838e861cea740c5cd1c7139fe003800b02e139f62bb85a89cf716642cd849d095e38e273cc2ff027539de1b282ea9ceb103c4d1891b12b605ae0b5800902dd1f263e486890f9939ce423878d0f221a9c1828e719c7621ac7194e6f8056136435484889cdb1a1c37e4e6b865e0cdc718823f0ef639a618c812d05e9399e3558e6589a61212731c2b106d20a2c13e4e618f0208fc17c83450f020be417b833d061e09da72fc7471c85397607f856c9cb70c041828e311c5a08fc096803300451f9617d8301060a38c47168781025a1a843f282f49cb30ac43a04e578ee21a2a72ac4a50909394e01d80010d86393c24f85011ca300f47154e4f894a122a726c0450a02038a725c1b10141392622381d30815021e158836904f9020e0418003010d391e07580ff022238ac71782b50183074c05fc0bf000e0302722c0ff1c51390e35484d10de9) (ReplayFast.packedGroup 6 0x13bc2fe88768ecf1b7c417446b9c7638dc71c90391c7a1dd4235823f068639a2235c0e70ece11ac2d38fa32076186c43e85fd09d140ee71d8e391c6e39043a8864b206f1d8481b5039899a3ae23b3c0e71c8238dc71d87511c72192c7ec846b0b4e3e8c25387611aa6373c70d87db091e385c6fb88b90e6e36a420c8ccc8ec31d9c1388760a06f354c70c8e1b0fb622b470b50358c2a13a2819c6a10036128a805c91313113cce3c08f3288d71b0c0738e411c6e38ec3a88e390c9638c42358e33109a402c71e87750fd2202c6e884e90be217f47d1887d0ec238626e8ce391c6e129c7208e3b0ea2192c307861b1ba2386425e826f0ed5402e42686a71fbe0c043fe87711f93264c3c786ff924e285a235c6c301ce390471b8e3b0ea238e43258003099a06f42358e3d0eea0c8c3f4880b094e1aa43b08fc51c5e117437f8f3f06ca27c44f98913122e25ec4e08281050614fc15980731c553f1671c8e37094e390432584cd02f23eac7158fed1f462e1237fc323037a1e8c1f0446b8d4e3f247d887fd10921dc448989f1141e28ec37f878f11be0a1417d844507b9039e71b8e3901ce3f148058ffd1c7e38d419c8e390b360094002800108d6406e7dd8e2b03aa05c44ad891b127e3eda235ce3f1c6a0ce471c859b1c621dcc2358e3306ce3c344c5891714362d3644687ce88d738c471c8e3f0b3638d419c901b08e211ac717834b111a05e45a6500b9c7238dc0738e3f0b363f1480583371c6239ac71e812d0ede1fe4818d0131ff9076e0ed8e2ea027009426684a70d563e644d989b7122e247c4e88a150b821e4c32682fb2025402e2cd900b1c623ff4096823f004a13347dd8e2b094e40bc71e86b110c60c643bd82f70f620d943fa82b31e6e25ec4be8913122e26c450d84850d0e1f2a817ced91f3240b650c902b945a26c2805d00b1ff940a650f898ca017166c8148e33201638f44318773000a0004266836b1e1a26244c584a71226245c4df8959143605c40b687cb039a05e42de87f51c5e119c0d88907045e1d0c075853ea053133422f886b203638c411f831106ea3c7c1f0877b036606f471e8e2f1c523b640798a2512723c9280dc86b099a1dcc7f38ed90f9638f43fa8323120e1c5c1f3802b1fff06f47144fe78ee6001450c8a1b1226245c497898b1fce0b9c7868e2905f60d940de83e09f8b38fc71d8fc51c6a0ce47ff8e33200e38c480d90211c79409e15a8fb703aa103c812c941204728144d250219c763ff418c812d047e1dec17b83651c7e38d419c859b004a00140008fbb1c5607540b88959122e25f480fc003203b0a34140501b8b361dbc3fc8ed90d4e21447ae8a18a00f0ce48034fff9c7e38d419c859b004a000c7ff8e31047e04b4188900f12b2257c48b892312fa288c76c8e3d0ef60bdc1b2901985020a0c14782af1c52405e7dd8e2aa01f00947c58e2f036605427ffce3f1c6a100e2cd877306720014001800106da3c344c5898d122e246c4ac8a1b12fe05c43e7840305053f1671d84cd1ffe38cc8078e311f7e39ac71e876f1f2b3f14428828d1f293efe71d8fbf1ff9405648f89f69f7f00947dd8e2b1f7e404471e4fbf825a08fc012800306321dec17b8365051a0a044be891712b23efc809ce2f03620542808c59b1f25403e71d8fff1c660cdc803500d8ee600141738f0d073a0e6437d500780060a341b59006a0173b647ef90099e12286a7ffcffd004a06f478281bd08be166c00183371ffe38f4191886707c20f9c1b28285200f3c34802c98f20070a04800c91f13013ffe76c8f55145e286a073c0e71ffb00ac7144ffb931a287c4bf4ff98fea1e327fbcfed03c6180a7fac77d0dce21127f9cfed1c553fc6147827e9fdf1e041be4fe99fd20f8a7f6c0450d86169c28384a29fd70ac479b4fe9850a0ac47564fe7800a0bac173836505f63c941f080f31fcb06cc7174e95847e3a527f1c36b05013c8e3a386a71e4638cc14886f913e2244c4bd89891fbe38c47f18e631c693ede00180011f6d3f8e00183431e020d941404f238d4e000c7f1891312f62794791868b1c621db411f812d06220bdc1b28fdc9fc71a9c4f88fe1851e1be27ebc4711fae07447174fb39f660b9a7efc0050ee20c041734fdd851e0a027edce311fb30d0c1784f259e4a0f827ebc44508e238bc0bc864d04353f56279849e9f931dc4002836505d6264c7b1892713dd3c961ef8197050a020a073c6c3004a000c0008e371c72133425380e7065e3f2c71e86ab1f3226c44db8913123e24ec4f28a151e4a38ec26f84e71f9238d41988e311f7638ac7dbc4f71f6d3f2678c8e571c613c961978f251e4638c2073ce391c6e129c3618005000613340738e3b09be139c7e18e3d0eea202435888630fd21ec42cc82fb06460c640a68e331c620dac1718989131a244c48d89b112fe12147e48e351fa70ac41414fc9800a000c000868705ce262c4c6836b122e246c4ac897f02da05c41418179039a0acc7178e2b08ce03ec1174fc3894e009400180010d563e644d889131276279472b8e311f7638ac27b8f191f6e38d278cc7810d860d0c78087f306fe0e0478c40e79c6e129c3618005000213343a38eb91c7a1dd440487e90b323f0c71a8faf1226255c4fe81711f16039c0e681d51c5e13cc715806501f601140704fc39c6e1d1c25380050002)) (q (ReplayFast.packedGroup 6 0x292e71f8e410d8220b41ae88851aa122b6381874b110a38423f9ce391c8238fc3fd86b10c961fcc5428e391c8238fc3fd8f17115a292c3504a858eda1dec3e58e311436245c4c58a7d86d63c32525ce3f1c821b04416835d110a3562456c23d047e299c1ae834c8fe71c0c3a588851c351e6671c8e411c6e192c7d18e7d1c72390471f87fb0d6238246a48a7d1c160d743838799105a1b0435047e1845a38cc3588e391c6e390432586c30eea1fcc3f587e90b4e3e8c45688470e0e1c4c3f08e8b14fe22d454248ad8eea1ac454187b1029a2f647458a81115a2a123f9c7750d8608b43588e391c6e390432587f30b4e16943ed8fa314962a0c38387131d161d2c53f4a4b8eea3e547188e331c8231547458a67150a0cc4459836b1c6a29bc53584151496055c5244c558dce1ba45ec861d18aa180c0d5c1ab1c511fce40586c3045a390470a87f30c6234ce24d904709451fce2fa85f30d8638cc3588e391c6e192c3f9871d0e0e1e947458e9514be29441cc838b14d51fce7f68e2b0be217943ba86c30fe60cbc71986b11c7238dc3258025099a2a0c69984eb094e06c471781790e963eaa79bce310bea17cc719870307161d2c1b58d809c2b1e8c7d187750d861fcc197880b045a38cc3588e391c6e39043258025150600ac7148d33036238bc227874b1f8a1c0c3b48e8b05b229ba699ce391c6e192c5ec8e8b0f52410a5ecc70b0e061d2c5ec83b518e53156373870b0e06180c3a5828b06d6062462a422d9c7238dc720864b1c2a38fc3fd822d1a663c5e4428e1e9a6738e470a8e3f0b363904735822d064621c471b864b1c1615dc2d485e50be213ac25381bd05420f941f38363105a09943718d3308220d3a70ec179168908b61918871004a183c33c86830be206cc27582a107ce08b478b80a09c1739047068d491c1622bc1ae8e070dbe20b270ac32310e21ac471c8e371c82192c01284cd0d861dd43d887f5101e202c01584a71c5206f415083e707ca0d9470a85990b4e17047d189cf13a6410c489891b1d1625ec4e187030e963cdc70d87370a6938561b2802b1c521b0c0128e370fe60cbc81f84111c6a0d247dd8e2b1112409a46fce391c6e039c720864b1c7a1ff446f8e3f0b36209470a8e1d0bca179c30785a91c11387671e8e411c66212c4128e390ffa38dc325903d209a17cc317887b1c39413671e8e411c66212c4128e390ffa38dc3258fa30b5238742fc887aa07b38f47208e33109638e43fe8e370c96382470986790be621ea70ac8df1c7e385481cc32f06720cdc178ce3505e238c270ac0e711be209471c8e3f0b36390471e87fd1c6e192c00280011db2288c491895f02da05c40bc81cd1c5e06cc70a85770b5218bc1198e1f08ba221c71a4e159c8220a64428e14904b209413a882895072a0c35087030e963862775c4a71f3226cc48b89d10b8205742e547e18fc21f6c5408eeb1c39237e2358e3711be3ff27e1c37910c23fd246fce391c7a133426f84e71f8511ae073846b11be39ac71f86c31dc53e5611f8e689ba3390471d8e33109a1b0c3ba87f30b4e3e8c3f5880b1c6e1d4471c864b1ba213a42fe887d0ec23862771ce6b1c7e0cbc3ba87eb0eea162c3d3903d09d13ae60708e2a9b971dd43d3903c91bf11ac19780e71c8238dc71d87511c72192c0128dcb11be38d419c83311c7e38c436187811f763c043f987eb1c56169c75c81d51f4630bc0c781f091bf039c71e8e3b08d60cbc26688df1c7e0cdc3b78e3105e23e5471948df9c8238ec71e88491c721ff41978e370ea2192c26686c3207238cc46f8e310f023ccc78087eb0b4e0e0475c8fa310f2386246fc8490d4e1dc4180878f141e28445098913122e246c4c48a3d13ea3b8c46f83930df940e67208e3b1c7a212471c87fd0d4e38dc2668fd91c621dc48254dcb9c8238ec71e88491c721ff471b87510c9640e46e58e1d1d723862825c4a71f321e34824c9b7140a285275cc6df0ed609b4417446b81ce390471b8e3b0ea238e43258005000211ac71a8eb91c7e166c3fd88870f9a286450d8a231226245c4918a3b1316257c46a88dd02e2212442683ef1c7a38cc7868323201e41060968e309d7311ac07380251d7240de7fe8e3b1c7238dc720864b208238cc42690490b4e3e8c30a84e90bfa21f481b50498eea1b0c3f987e9101e202c6e8903f09d20d2403484bf1d2e126c823c041097941063ba86c3064606f482085a71f4640ec30d84e90982411682187ab0d41410e0108150a06f390471b8e3b0ea240da820c7750d861fcc3f4880f101640fc1a4858b0f4e13a42608e94a07f098c1288fbf897a128275cc0e71c6e38ec71c84cd1c7a3ae47208e3b1c7a212471b87511c72192c81c87671b97183c33c85f109dd1d9e71c8e411c7a1ff470e8e191aae0d743b3446b81ce390471c846b1c7e3efc6e58e329f7f1fec2cd8e371c761d443258005109a3efc71887730f96286450d8913122e28ec4c588df05ce0e447864dcb899a38e47208e370c9638ec3a88e3f0b363e4c71e84a71e3e38c481f861b09d217c42fb8fa30b5238e47208e3f0ff6372c6a48e071c121b841ae882c9e3f08fc3bd8f1ea07f1fec2cd87730f9628647f3891308ba273c7ce8e2e9ec33d844ab446b88d63ff281ece411c6e38ec3a88e390c9617c42608fa30d421d8453f50398c36) (q (ReplayFast.packedGroup 6 0x192c71d875114fe1dd43eb841d1c2e36a44628e190b161eac27484c10d41100e07380450ece38e471b8e410c9638f43fe840302f61d3c71f88250b36382431c85a90bf2228a3a7ce350ffa192c44184cd0e9e38cc425844911b228f448b89b311bf129c7cc474f9c6a1d3c3ccc32f06623f423a7c6c31c6a1ff432584cd0e9e1f7c46f87990d41237e441883f0e06237c3a588298fae385a3efca810fae299a0bdce391c8238f43fe8e370c96220c0bd44039c7201147208e3d0ffa039c3b38e370c96100c71f88250b361dbc70486390b52179c2fb812f202613aa3b3c6331f45100e07380451c72390471e87fd1c6e192c266889d1f463bac720874b113638e471e864b080638cc42587670c3621ea201ce3d1c723f642018e308e9f1f443ef8d548807133425386ab1f3226c448989e51cad05ee2668e3b0ea21a9c42488d5147a245c4f986f4808b039c4418e371c7213340bd80450d62218c2018e350e9e38fc2cd8e6b105238cc1ff8e3106321dec7ca87b1103e206c2c1834f0d8e40fc31c85a887ff1dcc1b387cf20120ffa414ce6b0b36218c3588323105238c4096877b201e1ec44af87f51246288c3e64829864639ac2cd88630ee600ac3e78e2914360a840de891707ca262c1b28f0c8e9f218c35880050eea202430587b11c660bec18c8e3106620d9c41482e28807220c00280011c72225c44c8d331c7e38c42cd8e6b0ee61d3c3e78e331436288c48b89231316257c78682e702da0e741c881791c5e119c73e8da4808b05ec0738e371c72133471d80451c7e166c7358a631c6a35fc3bd84031c6135fe2668e371c7638fc2cd8e6b14c638d46bf8e33200e40847184d7f8b3600940018323080638c411f812d05ee403c1b28959122e25f480c4a6391061d1c3a78e3314c638c4699c77b063204b411f8e69150b10a417b4a638ee61f3c50c8a1b1226245c4f8898b20191d3e22f8f1f10ce38c43b98fe70f9d01160bd80e70eea225c71a8045070f0cbc1988f951c61011671d80e71c6e1d1c44b8e35112205ec3ba86c31106009471c84cd0e9e2a142cc87e71f2a38c40398e330d660d9c71790271c56011453186a10d5e00ac71481b101f60194050802302560e1c68e8bd785aa1d92531ce351c6238cc1b3838514c501ce71d8e370e8e1334191860b0b161a8c27881bd094e12144d889b3136a244c48b891b1276255c4b789f51f6e3e2c37c8f3f1c5638bc0398fd6950b039c44b8e350d8638ec4418e371c7213342538faf122624ec4fe8fb71c9638ac2798045094526be51789fe90671b0c305858b0d5e13a425f8d328e9f130481a46b3800a00040bc864d088e07440b3895712b6244c48d896d13e2268c10b840907460e7c37d460b90121dd419188670f6105ee71b8e391c7a1acc71f859b0ede1fe40bd83371c6204b4818417b9c7a1acc0738e39150a00040028e3f0ede220c2cd87f90f8a288c491895f02da05e4717817b02e2287448d893f1436245c4c5897d099a38dc41986970d321b1c3058e351f6e38ac022874f115218f424e84a5205d25a6238892b836608ca3a7ce35108220d43a78e331f1238c409682f705f20c2c1a7474f88e206cc7f4460b9c5e0734455813707d2119c496823311de23ac4728e131c1e368c5eb874f08ae182c1d68181135e06844958968925b06c47fe48338002001471f876f1106166c3fc87c51446248c4af816d02f605e40b88a1d1236280449f8e37106638d47db8e2b008a3ec2419ce2f039a2864489892f115638dc26683e908ce3d5447788eb11ca35347098e0f1b4610a43a784571afe26ac0c28833072e24b471989971fce0dca7aac4cd046608dc0cb81b3036203ac7198e290516020a791c23f1c612a1631c8e7c8d67133471c8e3701ce38f401288971c6a1acc3cdc3311c6200ac2538e291f323eec4d88e2b122624ec7db46b381ce225c71a88910d86133471c8e371c7a1e6c71d8883150a3c8c3598e2f11ca3e447aa8799804a1a8c01584a71c523e644d88913127627947db8e570f313ed67dd8e309f231c2c7c88feb204e25f47158917008a27fc7d8c4a31c1713cc72c4a859c7a220c3f388de8d6738dc07384cd1c721e6c71d8897112a22445428e350d86220c7058f231c5e1acc3ef88de8d6738d436180250fde3d5435986ad0e321c3c81f890f00560d6c23a8e29069209dc26f8fbb008214242514f559d2a22b47184f23800a0004266817903a2059c4ab895b1226246c4d8893f1f6e38ac02284a1094a3e62705ce350d361a7438387030fde243c15888ad088a38c41a28e0b1c660da47f58f17880e3c4e4be8e15945e2682705c12d1c6a0ac4238846f062238bc15d82f70c9a07441bd81eb17e92a1644187d711bd292e1b290271c55237e71a8025115a38c47e78f0106ca0e2481381931f7238aa456c77106da0ffc414cffb1fd51e6e441879b1c7e166c3b787f90fe73c4c3e2479b8d4e225c71a87470f360cbc1988e311f9e3c04719836510a21bd44f8891312f6407a3cdc7470d4e009400280011e4638a43f9891313e21bd44288e33037a3ed4717817903a2059c4ac895b122e246c7aa893f0f351fce012893b1f621e6e7db8799a02e38c2235c5b1168d039e71b8e3901ce390423588df0d6208b471987e11c7e166c3fd8e6b0f321fcc318862f115a20a4525879b2065) (ReplayFast.packedGroup 6 0x225c71a8883008a1a1426683111afe38c2188c747004a08fc096878106220bdc1b290271c560ac47c68fbb1c5135fe0bd8e3d112e22b471a41b383661d3c3268e2e92c3402c4d8424384862582494c9291f3d2586022890b8d7638fa121c243099a38e471b8e3d1c76390442480450d121a143fe87511215090e71e8e3b008a38dc71c82431c662144266896118ab1a147cf4bd993ea246c509879494df244c4c48f3892eb27d4201ca1f1425090e2018e3d1c7601143428e371c72133462a8243108e1d1c4ba42438c1e38e4022832f1f9e38c41988e3514de117c71d86890d0a001471b84cd1afe17c433d81b3094e3bac7cc87f51362241c48987431312090c7e68bd89b47249c4a24d7f8c1e13a262ace3d0806315430d8d7f0bee16326bfc61b09d1315671c8045065e3f3c71883311c6a29bc22f8e37099a24243fa8eea97b30f8c21d828505563e0a537ce3b1c6e1d1c71b8e3b0d0a1334537884712e929be71b864d1c5e06cc321845f1c761334121890914c70bec3fa899493f7263c1479002932b1a2434284a71f32200e8248792880738f471d80451c6e38e42018e330e8e200a4c2c6890d0a0c047ef88119312244c79448039c7621444c24707923e2502201ce39008a1c1c71d86b91c6e1334201860f1022265471d8e370e8e11c40d98689000a133412182fb0622200c7184995908e1d1c71d89858d0a38dc26689758dea25864fa891b136a237a486c689000a000c1f383e1050a0d9480282ea902338dc71c8e2f0cf605e42d38fed0c6238ac24d84a50e8e3eaa201ce3b008a009471b8e39099a204471a874f0806243423883d71c5e24ac4ab891312da3f5c07580f301e224b67148e2b00ca0282486c4cd1c6e38ec71a874f0806211c486892b1c5e08e407587471259257e0ea8e2a925b1ae43448685000a000437a89f313ea245c48d89c1142614fc29d84a509e6126c2cc816d0b7e1e32486c6890d0a255c48989f1141e1bd43a18ff912191d3e0cb81b3037a38bc714817903a224ac079895b042a246c4b844038d120094002840308e238bc495895712b2244c48b896d13163f5c07980f11c5238ac7dd8ea31c61100e3448685000a24243a787f505f60c442018e3092570014000817903a2059a408ce3b008a1ae43448685000a38e4266845f1fb238c44088847125a24ac3fa890d0e861bd44f8891312ae262417382eb05f60d941ee82d50eca09ac3708fc11c5e08e404b82a692573f6471886890d0a257c17d892a925b211c71d8e37099a06cc0de8e2f1c5203cc3a386b90d0a1bd44f889f31226245c4ab89c11f82129429f492b925624b24afc6890d0a00147e482e6925b133449486fc92573f647188005050a0f741b282eb1eba2622485c9290de9204622f8e3b008a38dc71c890b1212204449581b3037a38bc714817901e61d9416d8a8e9257117c7ec8e310d120014266874f10530bec401c2e71312244c4d888de8e0f38ec342800500021c1c7198851100627c449589130b5e16f44ab816c900721442668f9e8e0f38dc3268e2f1c7613340d9847110521c1c2668e3b1c6e193471784711052190c344868510051c1e17d83110e0e38c2495c6890d0a24a64fa89239236284c3c648298c861a1400280010fea16bc2de890d121205b43a1884712c21bd449389fa90071d3c423904a8e9f242c3a182428e0f1a24342800508070b9c4c48913141e1e4a121c68500060f9c1f08f3f050a0d944fd828101cf249c4c24045800a000471b8e39099a039c44180451c82192c3b384030e9e090c71f859b0ff639ac3e48a231246257c0b681791c5e1c1c71a892d1cd63e9c7fe47079436245c4c58a19122628ec44180051a6638c43b98f0d05ce1c1c7198391073a2362383c87108ba3f9a121c4030e9e1ac407380450ece38e471b8e410c961b0c3ba876b065e3e5471883311c6a1d2c1218e33029a3a2c53f87170e260dac5288a8314d60eac20b8a6e829b1dd4358870b0e0e1c0c6398a8307622f640a68d06848738dc0228e4101ce38e4325876708061d3c361876b0eea0cbc7ca8e31066238d43a582430fbe1c0c36f87d51d161da400d826f1f7d1dae3ba86b11c821dac3ef8e33100638d422488291d163a5411e8a6714de0d6c1a448298fbe1ac4720883f0e0e22943d883191e6d200e3ba876b0fbe38cc699889d1c62200c7458a6708520dac53548038fbe38cc35887071506160c62a47df8d6221c419187b08ed71fd43eb87df1d161c0c3a58d528e9f100c07380450ece38e471b8e410c96220c00280011c761d443a78e3f0b361fec73587c91432288c48989231476257c46a88dd02e205b44268445039a05e4719892b1c5d1d3e20180e7008a1d9c71c86c30eea0c1e1838e35070e390471b8e3b0ea21d9c71c864b110613343b58e33109a112446d8a3d122e27cc3a786a30de91dae7208e371c761d443b38e390c9600943a7868f0d5e00ac714876b1aa60cd43f38e070b6e2e123b5c1bd06461dd4361876b052a0b6482283e68e9f1dd4361861509d2130425f86a120661f9c53343359052354a183ce411c6e38ec3a8864b11361d843a78d53048638cc4268e190c3621f2121cd331c620cd43c38137004e0e3c1918d0704860d4417083071b022654216842f125233346178975055a058c12d8e0710061f5470b474f9c6e)))) (q (q (ReplayFast.packedGroup 6 0x38bc2248e35045220a46198b8d1baa242c3f086310f35242e212886b82ae356a414c8b9150e375c35085d71c721fec361c6c31c7d03d6720844f1c5e112471a863301ea20a4435842f085a2ffc60f8bf7074e1e6c5ce8c290452242c552486b90d608844958baf072a33aa495c391074e2eea435cbff0722302a414c6331c82113c71784491c6a20a443585d71c7219e43fd85611c7e02c4216892b0722298459d85b70d421f8c682492b94da2d5435085b70fc635f2058c1cd01ca38ac0588abd016e2bba058c0b3016232f2435c1cd19e60e441d38d73179a10b41148cb101ca2b940588e2a905318cc72084491c6a1e6c67983911ae610a469a815716c51e6e2eb862d8a9219e207acb8d1baa175c07a444d9c8238cc2248e35117a233c3cd844d19ea37641c88d75085e10a461081571a6d113672088cf117a38cc2278e2f089238d42eb80f51a2a0e441d38d8b17c608841148c39160a14ac71b85490fc210940ab8d6281eb39042278e2f089238d422686330cf2142c2a4856110d6340c563804912563004414862d0166061407a492b83ba10dc71580b518fd21ae720844f1c5e112471a8391074e20a4435842f085a30ac5538bf91217039405a8e2a90d72ef41108c0c90531f84219842d02ae347a3f0c1cd01ca38ac3f08af1016e2afa3f0c0b1016632fa3cdce41119e22f42248e3516ca2cf45c985d7072218cc33c8b570a921584217842d01ca2de45498b21016638aa07ac0f503ae251c3ccca3712d51e060548e288ed700f47de474f85a212020d9c4151c6904b67508e2a80e704c40998602808b01cc022812d1215053611f877b0d4104b671c8e37008a04b40d98e330e9e390432586b1094e1ae43ba87e10ece1dac1978f951c620cc471a889b0e9605347458a7514fe1c5c38986e106d62944541876914d60ed41d582d9071606245e0474f9c72129c3448685099a242c43186b1000a1dd440487b105f60c642428e3113620e1e1b5822d9226262417441b39c7238dc09684a7008a1ae40d98e41045a192c4418767070e38fc2cd8e6b0ff61f24359ca191226273c2e04387864621c43ba876b065e3e540158e311c520cc415081bd1c6a0f9c20b83e483671ac4305890a825b011471b8e3d025a38fc71c87f90b3606cc7198ffd0d1213348098019003a396c4ca41b38ff2166c81c81b31ff90c4605e8307927a245c4be827e83671a240d99041202504b671e80450d121a1471b8e39099a04b472087fd060e38cc425904a860f38e471e812d1c821ff471b864b099a3bac71c8e3d025a390471b864b008a0c1c71a874f1ffa1ff401281b31e090c1e71c8e3d1c821ff471b8fd91c623ff40d9c6890d0a001426682a1037a129c7cc8995209626c417d884712260f944c48e76825b011434480251c6e38e4266812d112e38d40d98e330f360e1a0d9c799036504b602286b91c6e38e42668307065e0c4471986b31c6a0cc4718823f025a1e0417a8a630fd51ace71b84cd1ffa137c2738f19094e3e647188a6f13610c46183832f008a1a2471b8e3910d63f3c71883311c6a117c7fe8005099a0a840de83e707c6129c7cc82fb06ca26ec0bd82e8860f011471b8e39060e38cc1888e35070f3ff40128005000213342538f991362244c4ab898912563f7c7178e31036204b47dd8e2b03aa05c40b385b702a20bec4ca43119c6e3ff426684df09ce3c642538f991c6226ec0bd8fde860f01143448e371c720c4471a81b39ffa06cc43584cd0542129c7cc89b11226255c4958e2f08e20c1c7ab83e6862321ac02286891c6e38e422f8fd91c623ff4183c005099a0a840de882907cd05ee493899280e705ec022890b0622011435c8e390eea01cc3b3830680e71dd418888831c76011471b8e39099a225c71a80731c660e1c3a386b31c5e3ff401281b1130a38c411f812d06323eec52582f6930b1d1c3448685004a00141b382eb204e2624715891301f601944f880a112530a1437c43119c7238dc2538e3b008a1a1426683111c6624a4720864b0ea2213437a89f3122e27444c28e3f0b363b424c2c929008a0c444c2832f1ba126160129037099a38dc71d8e410ea21a14719884d0dea27c448989890d1200146e883431c6224ee1b582ea9253011448583111c6638ec7fe89291c6a1dd402286b910121fa42cc8fcb065e1a240128005000238dc71c893b203638c249dce37094e00141b382eb1312244c4d88f9a9253011435c8fcb068638c41978e391c6e129c3448685000a133424287471f5e26d4489891b131227d41738c5507621be2188c0450d720c441978e6b1c7e3f2c771490d936620ce51789d086230114485802500e640dc30a8e3b1c6e01cc72087511c72129c0228685099a0c4442386f513e6245c4e08f7b106619e42f884e8906738ec71b8e410ea2192c3b087351c350c4618881bd09e10c467ec8e310eea0c8c35c890d08ba1a0c2748dcb20761fa2039c3231c7601143428e371c72133441985990b1613c42538485037a26d448d874700e627d479f824388be38d20bdce3b008a1a1471b8e39099a38f4121817b062238cc42889291216225c49d8e35066238c2494c8510d121a144c28e31127638fc3fc89289277009444b8e350e8e1bd44f88913127625ec7db8e2b1f76398c7144311808a242c0bd88971c6a1e6471d8e3702f6) (q (ReplayFast.packedGroup 6 0x38f435186910d1a38b442580ff0f2a0cb43b78359082b1fbc71f40ff81fe2b2467e8d0b1a2614a44668e370a96343a07fc8ab071e0a1417f8e3105ea0bdc1b280ff033604e41d38e2f16ba08c4168841506b611e207fcbdb17c223441dd40e180661a3400780e10c2a03fc2a087e109452a0e1b5828d04f91f862bb85cf0b1d1c6617b8e3081ff038404d80910c2a00cc1f286a3004a129424589b7123e28544a889b1122627944cf86dd0d221a34716802f0022003c25e80ff091e175c25f84e90d621c3c38c8e3d0b2a17bc2fc87e115ca2a0c06f8b3b0fde2a1259dc1cd11060cbc21a8e35114a0ac459d890e950724445414b3b888a1032578c6bb0d152b9635186910d1a1fa4542ce3f0d761dbc34547e18d461a4434680331c5a00d40178025002a004c008800f0fc21fa44828e3f1c821dbc3fb879305f60c0c72d8e311c660bd41f3824b05960d6c13b47e195ca142406e82311c5e04940b9813d0282066c17d8aa681c300cc1f286dd0d1a00bc00787e101c203fa1f2c5db0f4e164a07fc4bd0b9e128a070c00f00661a343f080e114d6128a070cb3b001e00cc34686dd0fc22cf454282ab0d460094252848b1362244c4bd869100220f941b28841085a0a0c0318e2b1cba03fc1678af101c20aec320824b0fde22a21f2c7af0f56003c019868d0dba1f8459e8a8505561a8c01284a5091626c4489897b0d22005400982f71c62128c01985770b9e2bc42c78e5d0c3238ac1f280631e792cee007802f00661a3436e87e1167a1a8c01284a5091626cc48b89d11c5a2cec2cc85cf14d62bc471c84bd0f5615b448281111c8238bc3278b6582fa170a5abc7730d152cf630685d70b1e15dc2514b3b8d1a128a578c033005e00442bb85cf0b1e12f430c8563014d10ae2158e3495cb0d9415586910d1a220c2168e35115222943f7890f065e2a4e22284068827104c71a47e1805e1b742478a8505561a8c01284a5091626c448989fd13ca1a443468033152638fc57287e10b2612f43d385010fde10cc12582c28fc31a8c01284a5091626c448989fd150a0aac279802f006627945498e3f15ca220c39f8691095e38dc3a387e11c752b9624786910d1a2afc2ed87e8952713cc35186bb0e821cf43458883110a1d0c3b78abf1c8238f42ed85d70f562412542c02f1526123c54286910d1a00cc3518025094a122c4d8891313fa2afc2ed87e91c7e13cc4f284af1c6e1aec345876f1c7a1ac471d84d11c961ed43e08dde958f1aec3a38ef0957f1b7424784f30d221a342c984bd0f561e9c280854b0a921fa471589051c7e0acc72088850d761d02549ca8500221b74019802f152615dc2e78a6b0b1e38e425e86b10f561e9c30c860d1c76029c2b180ff022224147158e2f1c820acc3a2864f19992a4e346800f09452a16346800f150a128c36e803515261adc3d787ab002238ec3518025094a122c4d8891312f600cc01785770b9e163c25e8619014e03fc715806305660a0c13f8365051a2a9e1f28e32950b1b7401a8a930d6e38ec3518025094a122c4d98917138226c44898aa70a022a12553c63d09e6220c4fe84a5005e00440078e37097a13442c2857f154e03ac0538a850a0a037c0c387471c96180c39f86bb0562226e71f889b1c692a9e27987470a712a4e3518025094a122c34887e18d6238f444189b7123e25444d88913133e00cc7168025002a004c0088a85024a2a4c05380fb1c5e05cc0a082fb060638c43f082f705ea38d41b2832f056207442074a93806638b409280250022003c0cb813d028605cc72d8a879c5e06dc7194a85922200cc7168025150738ac0318a6f824a165e01e800c8b27165c2f3859294d715dc2e78592845b15ec7b58594837b1dc40128033091638b44d88127060608b2054c025005a02a40de8e2c94c727944f48913123626c44bf8ead09151ca62d185770b191c9639285e70bd2164c25785088e4b165c2ca84af0bee14220e5c06305663d2208ece33054238a208cc11d04de04620e2c1cb0bda071222ac7290d1e1c92229c013003a028212bc45304ae115206cc0d901a6008a3f8c6950d361fa23f6c7ed0d2e1fc2530c5a90fb2127a528c501093d292e2cc859b0d86128a4cac6a909b23f824afc1cd036208cc118846701f6257c71a423f86620ce47188e3f047e3b324c2c23f0af61e1417a496b897e18f430149478bd61794452492b8ef61ec2485c0670715233e1a182f2917b1a1c342833702521f2c80482ea8e3b08fc098818905ed10a63f08e3081eb1aa471d86ab1c7a21c4431871d0e2a03d421447e1950a0bd2316c5dd0c5910a67208e33089238d43d687a30fc222f44678ded19f62dc41c88d79085e10a461281571a811f867208e33089238d467c8b6f1bca0e4445c8d771bd210bc2148c2302ae34fa07ac6a91c761aac71e88631c8221c471984491c6a1c2438a886f0d46120c3d687a30f3a03d43f088bd119e234c70f8b871a120e446c1842f085221ae61881571aa91f8671984491c6a11343f088d11a0e2e141c88d81085e10a461781571aa51f867198d0d171a0e446c2842f085221ac619444d889a389445f8e16889b234445c8e1a81eb38cc720844d01ea242c1c883a710521f846c488b91b09242e68688b91a211f867208e33089e38bc11087e090532f7c45c8bdc8fc338cc07a8e41089e) (ReplayFast.packedGroup 6 0x442d18e3f08ce0d64196832905420dd41a080a707c60b5c13b44678db61dbc71b8637006638b4012812508e6249c4db891f12a228540a0879302e61fdc7178e4108ce3b242844927891a148424544739c6e18dc0198e2d19e233dc29284729227168c71f46db806638b400a80130022003c1818e5b1c623c747194473958a2ce40b98e2f01f614220dec03306961ac42c98e3d16f2038435186911c5a0054009832b037a1b6c2bb8b9d0aa6165471b84e70c32168c71f891308e6337466d852119c1244e71e8033006a0054009891306be0cb4194837505f1244e71b8599002600540198e2d065613cc01281250b4638fc3b789131c561aec7648e2f0d1605cc4f7891b8282245e49389549227018c01e8a6f122224544898917136224f44ac848d09162a1c2928e2f0176073411941bd81c21a3400781bd09410cae17d830305e906f671a834b0d6238f43518691006600d400a80130022003c2bb85950bd617b427386170aa638dc48d8455054238cc1c483691cb60be4718832b037a339c2918cea9237154c1a586b1006615dc2ca85e90b262de471680110e222cec31b85090b4603ec0678e3f1c5e0ce40e881731621154e1a586b1006615dc2ca861709ce2e745bc80e10022246c38885531675246e48d845495072fd45fb88cd17f1246e047809d0ae124164828e408db70384346800f0941177e3d386db0d6d17365de814087cf402c4a543e58bbe38e21a5ce3b07ce2de427980e10d221a340198035002a004c00784a109fe13ec28085990aee2e7471585cd099a0f947178111069615c444187430db21adc3d7891b0c32069c0db82b30c0638cc39f884113fe0bdc48b8e3112fa2a0a48dc033173a004405382d50ec623c411c43e5806638b4092802502e6073c543895712b2256c48989171236252c4be893f027a065c1f28bd7850a2ebe159868f80c609fa1f2c011014e0acc07580be869717342668b7907ce1404715803d00661a3400780e109422ebc5ce85770b3213ec27f8e2d024a13cc348868f006a009408885710e861b641f286b70f5e0d2c0cb8619034e06dc2c786031c66168c4228e3f0d7611cc159873d13fa2804489891b1296256c0a1817105fe07541c0ce31070238d25e6c125027a05b45e0cfa9129511ce00a801317810d2e36c87431c5600f42cc80331c5a049471d86a30d22009400a80130022029c14282d50ec62424238846708e638cc71a81d5069605a44ab8913129627c40a0813d177b0ecc37b434b9c6a05d41188e3903e2168c0c78e3f05ee223419c8e3106960bfc67145cd96f20f9c2808e2b007a00cc346800f01c212845ce85770b3238b40928e3b0d461a440128015002612344d889b71226247c4ab8951150e38bc0888bbd02ea38e42d18e3f0b9a185404d859504621ebc0e6817117830cbc19b82f585ea38c22e6c5cd0ae12ef62cc8e2d024a05a409e81cd1d5d2a1e01e812502e61ee60e781688b9b009424689b7123e25444da891b13ea00cc716812500221d0c2a986f90dea0a140538197027a050c0b983b1150d0f9e71d8b7909e60384351868d004a003c71b84d1091a26c44da8913123627f44fa83e7094e38e425085a30b9a174471f87b91cbe2eec42388851c82241448486d905b21d923dcc4f311062eea1f3cb79172600943518e3b1c6e134424689b1122627f4070868d0066003c2508577173a36e45d787b9177a38e42c9858f0c9a192c35787ab0f5e18647178e411b7e33bc5e383b31c6611c44878bd707cd2ef644184f30b4638fc5ddc6bb1c951ee62688baf1b7a2e742bb86a3091a26c448989e51b822eec2d18e3f0f721ed43454bbb9b7237046de88b71c8238e42c9858f0c9a1eac3d786191c5e36fc4848cef178e11c41d98e32975f1e9c2e88592973b18342bb85cd0b1d2e4e30a84bf09d12de6070868d001e127a5b8c33d1c612d762688f78967b17bc2ca4b3b8c3218540534aed9f9638fa572c3e71c652b260ba85c2957f0cbc11f47eb8e8a1bd238dca2d1221117e3f58e3e882f105c71a43e58db21eac38686b681ff146c2878dba81c31a8c3468033005e009400784a50dba122c4d8891312ae27f41f280e1011e027407f85cf14d6123c25e86b10f561ebc59e856d011e00cc01a802f00260044007845f0556038c576445f85aa1d8c3a18e390b3238b422f890911061cec35d8e3f0fce225c71a8125047e05d40b6816b007a11de0e68eb888bf0b543b187431c7238b447884771c7e1aec39d888d1c6a117c15244778b321a4434687eb065e0d6c13b812502ea092c0b680e31ca103fe346800f09460384142803307ca1a8c01284a5091626d448d89f51362244c4fe897b0dba1a4401a802f002a004c07f8e3b0d6e1eac3d7871b133611dc55f8e41121e0f0c22f82f71c6a38c4158836d04f92afe35187450df2134471b84af157d1fa63f48e3e957f13cc55f8501110638ac542c2b30e7d11de71d82850d4638cc23b87ef1c81266e2eb8549097911de01a84768fdf1d1442686f68e37152c5eb4477921e0b4415240ff81c2026404e808f00660f943518025094a122c4db891f142a26d448d899b1362244c4f2899f006a00540098011001e1ac415082990e221c6c71e85931c66175c72d80ff1c82241431e8a85121e2414348868d0fde224444b8b3b06b608c423b40ff9c66))) (q (ReplayFast.packedGroup 6 0x13b2440c8ab0f0e0e3c376888090fb22ac376838f10f916462d581370f0e164243fc6ed071e1e1c43f44eb80e2142c2754227844e38ba114c2291c5d03360668e2a819303247154223844638ba08bc0ad00e207cc08b411f83e6142c056811e824301c428581f3024104660f980710a1602b408c411b815a142c038811a98ff02b4038850b1d7915462a88e36821738bc0858e28820338bc0808e2a8a9b153471b4097812e38a22b2c5651c6d158e2b18e36822338bc71b81111c5131567158e451c6d0436714810d1c6d02260448e28818f031c71541039c6e040c7154c319c823ac471c443d887a38d2221c4431c690e261c783e907110e361f482df07190e0e16f83e9071e0e0a0e4c38f026e07cc0e446eb8dda1baa06ec0dd1c551426056850b0a11036e06d8e2a819f033c71540cb819638aa06ac0d51c5503460688e2a89fb38ac27e8e3689f713ec71b45019c6e140471544ff89fe38da283c5071c55140e71b85031c55038e0718e2a85f30be471842f385e638c221fc43f1c6903960728e2a985738dc7238e288bb7176c71c47a38f4638f22c7c5ab026e163a3cec79d1c791eae3d58e3c8f4f1e9c71e45859c7a161471c458b9c5a162c71e414f829e38b23d7c7af1c79164e2d58787026e164a2c1ce2d0b0638f22c0ce2d0b0238e22c3ce2d0b0e38e22cac1370f0e16522c6c7870b5616322c4ce2d1c7a162471c457f9c7a15fc71c47ad8f5a38f23f6c7ed1c7d1f9e3f38e3e8faf1f5c71f4435886a38d25b8cb711c7d0d363d982df06990bb61768e308823104471a433b9c6a0cec718433f9c7e0cfc71a4427884e38d21a2ce3f068a38c21a3ce3f068e38d2218c4311c6910962128e34886710cc71a4419883238d2483c9071c8130a67398e4081f338ac07c8e28984b38bc7158e351d9238a20eece351c5e077471545058a0a38aa021c0431c5500fe01f8e2a869f0fa43d9834e86930fa416f8348864b0b7c1c7813706490ca609b878705be0ca2151c071071e0a8a01cc13700e200e223ace4108ea38ba232ce4108ca38d23afce410ebe38da3adce410eb638ea231ce2f08c638d2236ce3308da38ba082ce2f020a38aa22dce3308b638d23aece3b0eba38da087ce2f021e38a208ace2f022a38da084ce37021238aa07ece2901fa38aa237ce4108de38ca089ce29022638da15bce35056e38aa0a8c1511c5924264848e408f631ec471e43e387c638ca1f0c3e11c650f7e1ef8e328e431c8471d47278e4e38ea610ce331d8238d2384c7091c751c163828e3a8e2b1c5471d47178e2e38ea606c0ad0a1601c47704093812638a214ace33052a38a214ece33053a38ea14bce3b052e38ca14cce3b053238a214dce33053638a214fce29053e38ea08ec11d1c750a96376838f05491e7e3cf8e3c861f38c41878e32862b38c418a8e2c863338c471683191c790c4e7198e3d062638c2600ce3d1d5238c2185ce2d061638c2193c2df0f0e0e3c19347a98f5238f21edc3db1c650f4e1e98e32865b0e3c09b878706590f261e48e32864738f471983231c590c6e716831b1c650c7e719831f1c590f461e88e3285df0bbc7184149829238b20f0ce3503c238ba0edc1db1c6911a671784691c65118671784611c6906c67178e2d036238a25ffce2f1f4a38a210fc21f1c5d06de7198e29036e38ba5f0ce331fca38b2336ce370cda38ba33bce411c5e19dc71b46739c5e38dc3398e38820f38bc71581071c6d2f7e7198e411c6e3a64717482b8b561e1c3d9882a8d6f1e1c37686b6897b16ac28584bc8adf15bc71b46bf8d7e38fa362c6c51c7d2f7671f8e531c6d1dd671e87751c7d2f6e7a08e3e901b38f44068e3e9227244c71c437b9c660dec71843099c660c2471843439c7e38d41a18e3086eb38cc71883751c692ef67ac8e2c96f34104716471f8e3e38ea22ac4551c751c8e3918e3a8adb15b471b4b3d9c5638a472e8e368ad715ac71b47038e0638ea385c70b1c7515162a28e368a87150c71b45478a8e38da2a0c5411c6d156e2ad8e368abb157471b470f8e1e38ea273ce2909ce38ea270ce3b09c238da26dce3709b638ea04fc09f1c5115662ac8e3689df01c4376850b09dd13c603886ed0a1613c204ec09d1c5102460488e2889bf38ec26f8e2889bb38a426e8e3689d31bb428584e889cb38ec71484e51c6d155e2ab8e368aab155471b42a980e21bb41c782a8914f22ac3d983e9114d0cf61a2833d04ee12d44aa42f78ef60054009836506d20bdc1898e3296771aec588c88d1cb1255e815895692ab003c36084a0924f12bc2b8491f824a07440b981668db7092c15d45a3801e1b0424f4553824a05cc3b544738d76223439d434186820cec13b40fb8556037e06f8e2a81c3003c34680e101f61282233c33d068a09da1a5c127060606f41f381428543179459e41bd824e1dc418182e681f706f4019834b0d62164c5bc80e10aee2e742a985950bd217ac2f684e70c2e186434886a30d621ab42338e3708e60a84489863701f50a8671a86b11c7a004400782a10e2238cc1c483691cb633ac674852d19c903ee3d98e35006638b400880a70a1222a444680fb019e38bc0e88173164911ce71a8637006600d4017801300220d64196832905420bb405383e305ae09dc730824b1c7e22a4158888d196632e42908cce88cf38f40198035005e) (q (ReplayFast.packedGroup 6 0x38fa681ce411c6638ec7c28e2e99fb38b474b8e3099f738bc7168e291ede38aa67bcf3f1c65228e7198e2d1e4238d2178ce3305e238b2341c5ab03e622ac2858682844308847174225844a38ba33fc8ab0a1607cc33f46798b5622ac28586788cfb22ac0f985ab0cf91a060f985ab1156142c34047b391561ecc1f488a283d707cc1f481ea8cf716ac0f9850b0cf507c61f480ad03e107a60f980ad03d107be0f983e9015a07ba335ce370cd63902337ce410cde38ba334ce390cd238ba333ce390cce3902332ce390cca38da117c22f1c5d23be4778e4091cb239472048a191560fa43d988a091530fa43d988a8914b22ac1f488a4913f22ac3d9889e885f10bc71a41e39c6a078c71541d99c5e076471548939c82224c71a48919c7e22447204cf59c7638d47658e3280cf019c714406d80da38aa035c06b1c5501a60348e2886ff38d41bf8e3086ef38d41bb8e3286f338d41bc8e32886f10dc71a442d885a38d2069c0d31c55035e06b8e2a818b031471547e38fc638fa3eec7dd1c7d1f563ea8e3e8bab175471c45d38ba638e22d4c7b30b5616a22cfc59f1c7116962d28e3e887710ec71a482f8b561e1c455882e904f22ac3d98787104d20b645587b30b5620b2475c8eb1c8123d647a8e4091fb23f472047d98fb238fa3edc7db1c7d20962d587870f6622ac41247d38fa638fa3e8c7d11c7d17662ec8e388bbb177471c45d18ba238e247cce311c5a39a471e47778eee38f23bcc7791c791e963d28e3c903338e440c8e3e902b38fc40a8e40863b38cc18e8e3c861b38f41868e30903f38f440f8e40901f38fc4078e3c904338f44108e38864338f41908e32862f38c418b8e3c806f00dc7164035806a38a215dc3e905751da6455850b0ed10b0605683e905810af605682bc857f0fa405682be836b38b40da8e2e834f38bc0d38e28834b38bc0d28e2c835706ac71641ad9c5a06b471941bf9c5a06fc71441a99c6606a471743cb879638ca0ddce33037638ba0dcce2f037238a20e1ce33038638a20e0ce2d038238ca0d7ce33035e38a20a5c14b1c59022e0458e2891c3238472048e391f2390243dc8e31c81216e719885b1c81216672088591c7521d64558787071e21ea42fce3310be38f242bce4110ae38f242ece3d10ba38ea437ce3b10de38f21e7c3cf1c65219e7198e4110ce38f2439ce3d10e638ca438ce3310ea38ea430ce331c7621c471e43dd9c66218471d43cd879a38ca055c0ab1c51029e0538e288143028471440a5814a38a2099c1331c61051e0a38e2c826304c4718412b825638b2097c12f1c5907b61ee8e3283cf07cc05683e903d9071e0f980ad07d2079a038c13700e207cc0e341c5826e01c41c781f30389205e71c88171c7d206e720881b1c79202e71e880b1c7d00be0178e28806300c471644b1896238da2a4c5491c6d175e2eb8e388b9f173c71c45618ac238da25dce39097638da25ac4b51c7112e671c84b91c6d157e2af8e3699e738ec71e8e8b1c7d1dfe3bf8e3e8efb1df471f47838f0638c23c2c7851c611dee71e877b1c611c063808e3a8e271c4c71d476391561bb43b1476191561bb428587608a97152c71b454f8a9e38da3abce3b0eae38da3d0c7a11c791c363868e3a8d5f1abc71e46b58d6a38f2358ce3d0d6238ea388c7111c751ab63568e3a8fcb1f9471f40a3814638a2678ce2d1ffe38ca04ac0951c51138e71b84e31c5102360468e288137026c7144099813238a2019ce2d006638a2047c08f1c51019671580651c5112de25b8e38896712cc71b44af9c7212bc71b42c387d202b4161438b85be0e3c1c5438585be0e3c1f4838480df01c4056806e857338d415c8e2a99df3b947184ce99c5a39ac71e413585be04dc09a4ce59c56393471b4ce39cf638da3b2c6ed0a161d92153c0710dda0a9a43bc8ab0dda1e1c43b487991560e3c3c386ed10f11ba63748e3a8dcf1b9c71d4ce19c663a9c71d4cdd9d1e38fa240c8ab071e07cc240441b883638d21ebc3d71c650f0e1e18e3288ff22ac0f983e908fd23fe47f8e409203240472043d587aa38ca1e0c3c11c65108e2118e3488f322ac1f4838f08f1107620e8e3488b338cc22c8e3491db23b472043c7878e38ca23dc8ab03e60fa41c7847a88fb22ac1f4838f03e611f21ecc3d91c6508ae1158e2e88bb38cc717845d1c690f161e28e3291e323c4720441f883e38d2473c8e71c81240e4818e4091f723ec72048f791ee3902210c4211c6908ce1198e2e846f08dc7174235846a38ba11cc2391c5d08c61188e2e8ae315c471b45678ace38da2b4c5691c6d243e4878e4090db39044368e3290d338ec4348e4091d323a472046759c8219d471c48f391e63902238ce411c5e11c471947559c821d5471d48099c8238fc4048e3c90c7390471d88631c7920767208e39103a38f2432ce4110ca38f2411ce41104638e244bce351c82225c71f48139c82204c71c4cdb9c823b1471a42439c82090c7194cbf9ce23902658ce371c7638a47488e408eb339043ac8e368ce3390471c86711c6d10e621c8e3481d303a471545a78b4e38fa44ace41112a38fa44ece35113a38fa0f2ce3503ca38aa44cce3511323902331ce2f0cc638da32fce390cbe38ba0efce2f03be38aa2d0c5a11c71198672086611c6d1976720865d1c71196e71c865b1c6d13b6038850b0dda) (ReplayFast.packedGroup 6 0x33c4af4573812a05e45cf85d703ea31645f280cf18ba157609689848a5b318c0bc85d718b2145c62e80cf12150dce6318c5b1c5e1444291861118ba3164318852c8193013c08c811f05b60b346318c3d0192318471d863506e6316c71785230c223164296c67b0bad0dce31a8119149e0244044802301b7062c0f440c9840e149c5cf809518b501862ed8c58809f013c62c806117ca056471a4061809e316403080db18c2124c62e851d155613dc064404f80c2036c630852f0a4214542968aab18b63174631804f05b6032c25f8c7f1a160254119863f0a1101867158061095e316208bc915001902de40289e1145628a2030c04d094a02dc715811701b631841b9806118ca0f94368855d0c76244c2568c69137a28ac4f086571186319c41a889e86e7188c3108e3080c33b6c25280b71c56045c06d8c6100c2195c32a86070c1218146338b9f18b6061c10f85d10f46317c0ae8c4b06ba0dcc631856f117618fc63481f108690dce36f8545104e0966361849a80c33b6c023804d016e38ac08b80db18c2277c4f08a371456265c4e68965137a12b436482590d961a94367817f18c601841b98c67116231a42b98c5f02ba312c1ae8435069e1f5a2b9ce2b0ba10dce2e88c5f02ba185c3d18c4b0b2a0d742b988270b3901860168813103a1d6447488f30ede31a4633868b1116223442885d113da27ac62f89dd140a0574490898f189629bc0de842700c20dcc62940b79c56045c06d8c6117ca08dc313810702b2055c0ea8c5f1896126424b8c5d18b202dc0268c3d086631a42ae85d118c9157636888b7095a195c4de8a2b13c1045e0bc80db18c207f45f28207173e084455580c9009e1e1c2a380950aba317408b8c63059a1ccc61e478781b631840fe8be5040e2e7c0c38211155603243c38c5d0c7e07a2717cc6318b6319c37784548f0f036c63081fd17ca081c5cf818704222aac06484f3095e159c05a81e90c76126a06dc7871c66317c06d8e2f0aa2158462c85b5093619c42ec81730d8631943fb85889c5f38e406d804f0f0e005c0078119023e0b6c1668c63187a38ec31a8e3d0f02183433d85d718b238bc71fc4bf0a1138f630980950cf6316c2eb852318b138ee5f280b71216317271cc0db1c66317c0648e3782b22f9206dc7871556080c0fc8b9f17ca184c31a8e3701e219ec06d4e378f0e2aac1018b9f03f22f940c38e3318be005c0078e37014a03b476d4e378c6a15542a18c5918ba07a40964e2f8a2e31723c3c7871c5e3b6a4c2ce8118bd036e06d8c5d0a3226123c3c22517ca1e1c719ce2b1d0138be5558e2f1c7238ca717c6731c573b6c7158b2702f238dc6328e2f0cee23f46318e3917ca056462f8499092e317428b8c589c73005c0078221044a2aac07780a09c6f16fc2db8c591c6b125c62f4e2f9c563b6c59381791c5e08a41108aab1c672f940ac80b31c63317c24c8c5c9c5f2c9c0ba8e2b0032003c0a8860d06c21ea441788250dc631642da872918bd38ae6308e2b18be38b62d88b269c57318424b8c591c5316ec5934565859a0af205ac6c70d8613dc71580b5155615946308e2918ce21ec41a88a1113e190431c8be518be02dc61e81630866312a715c4f70d8e1b0c63488850e6e1d7c15e8c3c9c53181c42384f90d8e1b4c34a868d016a2aac2ae82db0ac61c9c3b18e2918b102d605a80b3187a2f9416782c1086d38a64748c650b721b4432989e1145626f4256804d164d384e16d81209bb323bc47e8c690f7631926eacedb0941374616d8d0a9b970f6c5cf4b9d93da12245c9c9dd137129463ba87e8930b175c62c495f97ca18c40fa8b9f0c2619ec74089478f0e2f92485c631164e2f940fa8b9f0c2619ec0fc8aab121631642918c5b012a249e25f84ea92172c9c5f285d30f0f056462f46ed89a6316c275860f0c3a08ca36dc6951d02128219ece3f1c720cf471842f79c7a0bdc71844679c72249c71b43e99c7e119c718434187d21b6a150ce35068238c2070c0e11c5104de3c381370541177e37685de8e3b1c7471848cf9c5e3904716895f1c5122ae4c28e30885310a471a47f19c7e38d44678e308e9f1fc471f438f91560fa44a342df85be0e3c4858e2883e722ac0f9838f0e9d02a671980a91c5108b63c3822c81b30364715492b9c6e2944715479b9c7a24ac718472591561e6a056c787026e02b439247298f0e1ca471f445388a638a2285c6ed0a162e4a535c13717391f8609b87e094c31e1c09b8a6a8b5716ac530462d915618b26dfcf251c650cd619a8e3e829b38c40a68e3c9b7b38c474a8e3e9b4b3dac7164aed9c7a2bb472049699c5e390471689691c65362e71990391c590df67168e3306fa38c26c2ce311c6a38fc78c8e2c9b0738b471f8e311fde38ca6c0ce331c5a38d47ed8e3e9aff38b47188e3f1f9e38ca6bece2d1c6638c471e8f1f1c6935e671f8e2b1fee38d26bace2b1c5a3ed47144d739fe638fa6adce351c7638cc7e18e3e9a6f38fc7fa8e3a9a6738c47168e3d1a6638d23b3c8ab0b56142c3b3407380e638c269ac5ab1156142c7d14d1f9c5e38cc71a8e291ea638b268ace3f1c6a3ccc71847df9c5a38cc71e87df1c75344e28585ab207d182e7198e3d1c7e38b43058e40808b38b42d5850b008934367178e2d1efa38da685c1f3015a3d3a684ce2d1c623c0471f4d059de6))))) (q (q (q (ReplayFast.packedGroup 6 0x3de3028b2680c327bc345404d8096318c0298b2700c23194302867118c203dc62c804d0c422c9c0308c650c0a014c33880f718b2012c7b8863d18c215c416381fd040e2f945cf80cf095b061c0f442c7809a014c3388c6118c61b3425685e081ef014c593806118ca18143388c610096318c36685410a9a316c55582c7042201242f089e3141a252450580f709b21d4a302c0530b7a16fc630854918b10186025805300c21674630854311ea38ba2cecb270b7616c42ce8c5880c30184029867118c22c9c0258c63009a1814310c5471556084431085e18cb2178432b46218d9e12b2302cc630d9e014c3388c6118b638bc30288e10c4231a2025c0531e3615142a5854f1556316c62c8c610096188c3ac88f318ce2c9c10885bb0472207442884d9036d188e02580530a9e3c6c311863d18c22aac5938211046e189462586530faa057462f4653914e077421b8ef88c4b10d445387d68c47014c2a58c590a9e31840258e291e362aac6348889164e084411b81dd0ba2317c0ae8c4b08623be2308c211164d02de05b86528ba73194630874300a631a445b875912121a9c42386f682df1fdc3b78f630eb1012e029854b18b23194368854f18c216e42a28c5b0c0a3c6c555804b0ba618dc308891302de18863128653095b278451589bd095905be35d80530eb216642a58c590da2153c63085b90a8a316c3028f1b1556012c3a184f318d21ce443d8a0118ce287c378895b13d21a2c3db84ad0a0226f401e8a2b13c21964108820102dd184645b88c318d2319c41a889f1225174e029854f18c2152c62c8c650b720f922b2c24b06911256517896e86e7091c01c42258196031c01140c98ef2188a045c00f002e0282029cb27011631842b2849501163184064862118be2c9c02986d681930dcc0458c61164e014c2e982250192251a2e9c565011631845938495892a05d42eb4565964e014c62c85d318ba159428c8aaa8ba7022c6308b2700a63164253865f0cea0dcc307804f0c4212fc25084eb0d821b0c3a58509110a318c5ff806518d21da445382cf0a47077406f4373811631845938053009e316c269837318b2129c29285230cea2aac6318787021e1284360876886e7316c269808b18c22c9c029837318ba1bfc28885130ba6318c55586e1021612f21b9c08b18c218442eb408b964e1ccc4028aab0caa2c9c3998c5f0b6220145558053011631742b2851b06e6318a32acc5b0dfe148432a8c58900b14a428e8c5b011631723c3ce8118c21cce3108c5d164e014c287851d18b6032455546ff964e014c62e850f18c2144c5558225128d1b5e1128e36892b2c9c36b84d318b6125404584bf18c2183c275449589a6316c55580ef00a6013c62e85190a3e147462c8c6318c2183c27584f10be217dc26084c31d7207742eb860f009e293c69a8a4b11de317c634888d092a1bb62c68cf28daf2c9c0298033036202840558239045e019426186d709ee317236bc6350a111956593805318b618442eb865509a62ffc01981b104661e0431f86c9898e142232ac6110c42316c59380530bae176c6328c6118be195426984d117fe1ac43648c490f5a319c39388c3098a2424365c63d0a111b2609c8b9f043e38da32acc5b164e014c32a46a58dfe1e5232ac4d3026e02b45ff461198b6188462f865518c638bc2938c610c62184433c8b2711ea16dc63246558c42317c32a86310d4919563108c5f0caa1a967168c608cab183462f867911fa31942db8b268c5323f463285bf164d1886310848f18b23a04630852118b6022c5934621891e129c62c4373894a0dcc2eb8c6086e7013c321808b18ba147455580c9094602d45ff837303ba03341588c3c81932c9c064856500ae31743108c610a36318c37084bd0b9d189e4ee89f88c432c9c064856500ae183c11285d30c5e2f9433c8621097a1b5c37186dd0aee16342d486268113022426184ea8c4f293c3ba81570d42312c26087e709d2218c48346218dc212f22b2cc5d009e316428b851518c6318416d849f0d821da447e86750b7e3192064cb27020e1564027849f0d8e159477c408b8c8603245558211047208dc31f8187097e14bc2998c630c3a065c0278a4f09d213ac3878713013606c404586210045188e3bb86028c43048c0168c59099a121c2bd89b702ea180c2ca8a050bb61ddc4a887b10c0f0bec0a140c98a8e12fc27986070a120322303c6370c7e251a2cec48f18bd15ce4da84888abb20d443a452d94de287c48c4373899a014c1198197010624cc50f89b5099a07d601584868193014c5ff8c5d097e033c37640538ae62aac064805718b207d463081fd0a4214545f28c5b18ba033c31f805283eb15cc55580c900ae31640fa8c6306e614b428b8c5d0c62014a0fac04f0ae62aac064805718b207d462e81790aba317405a849e83eb15cc55580c900ae3164131826f0c62167430681790cfe3a042ec88ef11c6317c6328c6918ce376431483570da220c44028a27146e28d444782c11df1014e2b98aab02320324029804f149e02540448b9f004607d406d8be48ae7013c5278203042203c40798b9f18c201940bc85d718b2149462d809b004605cc0a340c9819215cc63081fd040e2f945cf80cf18ba143c28d8c5b18c6384c04a4573819214b416d81210ae6316c2ce8c5d0a1a31640bc85d68b3b) (ReplayFast.packedGroup 6 0x28144c489b705ce001424546058ee21aac18088510f22283c50a8a2d140a26244db8fdf09150cd625784b10ffa0cd4795869b0d221a7c3b68bdb07221d14235c46b1aa50e4635584a50e3e1c8c423878d141e28545168a05131226dc66e848b1e72047219ac3350ffa164c1c88d55159e20bc1b18b451a4a083c46482391aae187c2ae8be087231ff42d888d3118e0e4420a8d610efe18821c8c82f06c62cfa19ac7fd08d60cd20b7c7751e561054404816f114a20d441f83f50e8a0e421fac6b10e3d0e4653487a70d4105be40487f502de1d1419a864f0f463574465884d08ba349a0b7c809072233cc5338063056605ba1c8c8090fea018c159816f190e0cd4210842d1a4a346c4648d5710c21e9438483930722311a0b7c8830f461154142827f12fa28bc4ff873f11a6231c69584211915024e247809302de15242a5850109fe35246a588bb11a6231c6a88d231a9e20d445284210c0905be049848f02de192c6a48631077f183433c416f82de024c247849107ea0efc1fbc5db08290fd62ed87ec877f1df4116c63d1149024e2488493091e0fdc20a87ed1a9a1a6c348877d0eea1dfc44b8623077e024c11685d71a9108b66a587470c7a0fd429385331a4634ec56688e7097e1c8404b861509d5024e31e8a6511e223bc43d8d231a92353c3c58cdf012612fc30a84eb0a1208b42ca8065029e008a049cd4f1a7614a426984d1159a1c9c049811d075a2ec21dfc3bf11de18a46a443bf8c52352447283bf0c1e1632314c5bd1685188e31184ae87ef123c1fb863d112e23ac47088ed11d235246a78d231a960fd42a085011a760ad43778c8508aa0b2415f43f58a4e14cc69d8acd097e142406880cf190a0fd460243f7902a20244098491091e3cac6a8869b0d221df45ed877f0c4605bc1fb8631120223d447e8d23077e0fc41fc84bf0c1e3464602818f0c050fde6a88d490c9a18a432288ff1a460fdc1fc8c85180a0b3c15f80dc8c8b353c7b984710602214466f87210c570914193462991ee23cc6918d4b07e20fe42938d19180a34ec31f818f097e186c3014623891e15042a583bf0c43185c2c643bf9a96353c348869b0c4234ea163c78f141e0dac516898905c905be1df848f02de0b1c304874b06ae352c167860585663212163c48f077e18140b78491058e188c6a486470c8a192c44b8cdb1a2a3cac3be862b0a1217d431f8441087a194c6a585330c51194e44b8d5111e60b3c6a787651062223c51c8a3314620e2c42a462b82de12fc69d85290c532b34312c0570979188e16386310a1217a426284bf0cf234ec44b88f511fa3cac6a78d4b0d221886377871e8c0b1814308c64d1a9218c433d85e90a110efe24783bf0ba618160b786090e960d5c6a582d905b62d0c691820f15990efe247816f0a0a124424986050c121d2c1ab8d4b056e041416a83bf159a313403280791a7601d4275861d1761182640988970fd9181630281dd077e01ac0638065159a182444b864b0e960d5c6a48d4b0ece0b5469d80791899182668a8f2b0882110c3be838b08b9181616381dd05560adc0688357112e202466d8d15087a1dc4094836505d6262c4c78a2f140a25644c08283000e017c0b685e182ea06c411745d382f22d0a1dfc1dd01be04141ab889719b611021abc74b0ed2352a163c4150fda35343ba87fd112d05be37186e10fda352c3a58896816f0ac41b68282815f3cac3f4805386ba1b8c417404f8dce2292025c04b015e2c9c027849f0d72184430282c718c202bc62c8b270b76012c62e8c690c56014c2e88c651ee2242436883570eb2211c2f085d30d4e27c44fb8a2d140a27944ce816f0d1602dc3c4860918920efc6e545e1858e18443028c61015e316459385bb0ba2242430b8c6506ae1b4402988670f3a16243d68807189228a409c82ff14562e7c38e89e103921782308cb27009e02bc025849c8c0b31a41638c61116e31940578c59164e16ec2e845bf97c208e22cec10701c91646073827e816b28b44f2868a815f014c0258c5d18d21cbc63180b50eb20b1c63085570ac616745558b27042208dc057888d0b2231942de84ae8b23014c3ac88f30b22319a057c197094a077405784af1d3e05d40d8459195562c9c1088053102620242d888511a1a317c0dd85770b2102d6029804b18ba31a43978c630ac62aac39b8c3d059e1b841638c61149e22c445b8889110a1d8c6338c650e021c343088b27046e013c0ee80b509461f4c35045ab83120e22163c04b18ba31a402982c70abe1cbc63142c780a60b1c3388c690096317462c872f0c52318a163cc6900a60b1c631855f0b56221474086048b57014c1638c630abe3164634804b110a18143178b27009e16fc63285770b55181602582588b3b2aac3028c5a858f012c62e872f18d103de2bb858c809b082c11c404b809a012c631805301ee0b1c63086730a8615443188e810bb238bc5558c5f164e31940fc88b517ca31a441a88a5086a1672163c04d0096318c46688c7117631946338c690f460b1c310835d104e1f5a310c0f7009a012c63188cd18ca2c9c2e88c5f0b3b057462542c781ee01340258c63119a3194593804f0ba2176c36a84a081ef03dc2ce8c6081ef03dc632804b00a6150c2a4860d1c5e3164163857718be16d45934605973e01dc053c0a7002202aa163c58d0f45)) (q (ReplayFast.packedGroup 6 0xdac40284150d361a4434f876d0eea1f94174884b0d56262c4c78a2f140a27fc4db89f71cca397c019887b05be008c095838a90f700cc3bf874b1136220c279873f05560acc03284390a0a033c6bc81bf09ce028a402c7f5101a1dc444547b78e561e942578049091e12440948387096a1eda1c3c7ed1e561fd4406876d0602212c35583870f1d1ede1988423082e1d2c3d3836b0f6d1eb646b8a11145e28f23d3c2d90ed11e9602483310e56124424784f3100a10543f6869b0d221a7c3b6877d0eea1f9442587fd10f615042a587ad07221e94230874502f22e323d2c48f09221cac2798049066220143f684150eda1dd434d869f0d221f94425887b0a9a152431e87a70f4a08da43dc7fd1106192c3a588d5147628fc5168a1f13fa284c682878e900b1e9c024833102521cac248848f0fea201443d8f2b087a1db43ba836511170c0442582e9132626a450b879090f720143fa87a700920cc4094872b092613cc25288830c7a226c3d288550c961d2c1b5887b11ba23541d483ab111e28144c782e90d121ce450389ff13ba28bc4e3897d0a7a222c13e488f940627144c0873f0a7a222e14082ab056603ac02d80de90f728ec5208a2d140a27f44e2873f0a7a0aac15980eb0872037c0c9838a90ab1524403c54d046d20163d3804906621cac248848f06c61e1c2108417100a14041b582b31922058c5f448058dc61d2c25e826f06d61da43dbcb5502ae302a3d3c04906621cac248848f0f4e108c3f683630f0d1e9e31f872b0f4e0efc2a447ad89621dc442587fd105e105434d86910d3e0e443a288791c451e9e02483310e5618fc3d281dd007a07340948491091e1e9c32587b70f5a12f402b82388f6f192c13582750dc61b8436e8787082a1a6c34f87750e961f941938d068f5b06d40d8821f01de134c4938ae68f4f13cc2a6823903620174015800d122a28bc49e82b301851e96327844f02f22d643cec6810a911e1e3f68f2b0dc620bc3ba472b891e124436b872b02521fd418087710d561d4e3c98387870e283a399c2ab06ca0a1413e472b891e01243f6870d8662225a380c30104760c9c52f46ff99b61926326817904c7073c58e416f831a008a049c631097e183c6d2404d83260e22024c0490dfe204c37187f5091e124436b864902de01340498493094a12f402a80570e563cac34d869117b6054c311830104c623f447a87010e3e1c8430789270239098e386826304851c3638687330b7e19340788ace8e6718fc28280d5004636940e0870904711cae409889711d6098a386c2370e13193470e426384c609bc15882bb165e16c464347018a161bc237fc48f0922012436b84a5082a1fb43b68bdb112e04a435586ff140a263c75146ff930226dc2458003016d1bc626887471a7d1bbe25f89271b4a00cc01146d78eea202420a46d593220504368c9dd12a51a9638b8ae48d27247400646558a120352324c8910efa3caa302d02905cd15761b2843c8447131c283806b0c050686284806a830701940114049894a1a4c36a877517b6054c3bf877d0eda12d432a804d091e04a4024818305ce0bec18085db0b0e1fb46aa86d10f1600cc6788d5702a221dc00e812b023a25ac3c04183894a1dd45ed81530d221a6c27984a5131628bc4e08b5d131e28144db86ab090a176c2c384cd09a61fb42ae817f823a33c439180a705b61da20a9c6ab005a06f44b0848a80931b545ed81290d261dd4355877d0eda1a4434d84b5096e013404984a50bb6012417386231326230c35240498b0e194409486ab05f60c045f0804911a223340a982eb131e28144db84850916133426984d1004a04740a8801d0151054e1b2815306da11720a9cd270c0a07b2024c65106022f8417e82fb0c922d245db81530dae0bac1b281830342259c519896302fe05640248c0715a2033c11183e103da21dc606811c8daf1aac4c78993140a26a44db8a17090a1e3426688470c891b563498491091e0fda368c4d3124e34f22aec84b0aba355a349c655009a12442478693082a1b8c325874b1aa61b3e3b486cd84de12f2349c04d0c9619543ba87fd1aaa1b8c32cc82f0caf09cc25e46558c6201341df85d68ca728144db4647836e029a322c6290ec2181439346298e3e13443a888491bcd181616a87688b6f0474393446b85b60b3c06f4335803a028a0b7c04d0922123c34f8f2b082a18f40b7833514ce0efc2ee43358c96176a0b7c23d0d261a7444b88eb11d223841588a6714d2294c3a3853305761c841698a44809b024c2488493091e13cc2a485410a9a152c28084ff095e05bc19a804d0d3e08f41598f2b14a60b0c44b404d895e0cd42358bdb1e56105444b88ed009a164c6bf404d8b262de417a85b70b623c0c544804d160d16de6928f03088e08e2235c4af066a11ac25286050b2618a418086230b6e2d12314cacf1a7a1aac3148cf1014e0a1414a82b314c6321c72b82bf0e56225c6ac462980ee03b45f08bb28c0b12bc25884b3094a16c42d786230c0a0c0444b82b50c5232fc22a8297053a0afc12a8c89102a09da314c629082a23845a086ef169518a63bf87d11a821bbc2c6886d1ac118163b886ab095e1294795869b0d221dfc1c886050c521cac72b89ed13ca277451689b9141e3954377878c8c53350c2c686ef10da3592311c7710d561e4c5078a15145a) (q (ReplayFast.packedGroup 6 0x13419584a5024a05d4314432b86062f6c1954165809a0124248848f094a22ec0b284af0bb623da4a3c77106061e4a47bc833005a1aac24589b7140a28544a889b1145a262409284f3082a1db45ed833106060ba43db862902861e541b2836b0e9605cc0cb88471092230c22e81a111db04741f1483390261824419841482cb013401684a511761aac24589b7140a25444d98a2f13a226c45168911024a0124248848f02ea18a409e8303032e2f6c79584150fea1b8c2e585c70c86059400680630a0212f4325864d00ae23b411c48bb809a00b409280490922123c27984a50eea1b5c7958415110618f43fa86e3101a05d445d85490a8215342a585010caa050409e81970f521e8c47b864f046208e42118331047e04c40f848f7970a2e245478b6d0e8a0ecc03b811d08a922ee01684a5097a192c02b85cb139e27544e88a2d140a28bc4bd89c5136e25345ae8487028204f426684d3032e02ac0518285023a016c436c39b050120ce1988bda900720cc4a647d180c60abc14147b7805a1aac401848a8f0f287c4da46a58bd6163a32ac94b12a228b450289fd136e122c34282b30e8118a601686ab0282122c30dc65312a10fde000814080df21041c6404d809201346bf833100dd063631f80d5031a079a0a5c537023626ca049c63f098e1952037c14b00921244247806f1e56105431e88970dc60fdc25e86e30c9609bc139882f0b16024a1fbc48f092201bc1fb4361823627ca0d0ce6509a605fe30d89b2823728bc4e0406f80de225c3e8863d0eea1a4434d814b0092123c08d87fd0c9605fc33c8b8702ba38220bfc61502fe1b8430b862882ff185c322411b80de1dfc3ba869f0d221a6c24784910f6e052c0268493094a12d42c386ab112e18f46bf81a10c8a21dc0bf83610a0a088c6d2811a834318f425f896b03421bba037c48f0fda01bc2ed43619cca00ac395426388ba0774119411b9af2180c1bb81ad032901be24787ed0dc612440a5806f0cae1e1a049c48f0e4a1d2c3b48e0702ba2e12037c14b091e1fb437186210d3e01342498243012601bc0114093823612fc0268243091e1fb4371876d09221edc0a58d7f094a024c1b0843d08820d9413186a510da13a465f46a5899a13cc7b98743059e22ec3b286a484c707045f08da50c9a05e41318d729177048c17d82e912d2262c326861b945e270429a4361891e12443db811b012612fc026824302961fb43fa84a50c7e369430d8f730e860d8428481dc86c31334279864d02f214d44e18a1f13a6172a08dc04d0486123c3f6814b0dc618843bf86910d3612443db84f306c222ec0e6811b087623dc28280cf1af2077432681790382028c43680f3121623f438f874709aa2ba2485c0a301e62a3a47bc03d0566018c45b88e79dbe030a08dc63f039a1a7c24980230256090c37184f30856037401e81e917c2239c47988fd059e0f8c3b2811d0b7e015c08d48e785561a4434d8063018624f4517897d04fe0a143c0828f0e4522ee026814b091e12443db87750fda0d8424986e30c42090c348869b0092129421e844111ce22ec0e08be1079e3dcc318867a91cf090c21e84410dc6129447982cf0eca1c9c08e873312fe287c4da8e6691770d9445d8cbf079a1d1c3c0828f09aa31b245dc2ab0d3e008c3f687f50d221a6c7b9871f0c621d1c45d850501a23694051866f09aa03cc57448bb8c8613cc01e8063050625f4517893d13a2030c0b185c08c43015425e4361809a090c0a5806f86c2131c02d84f30a1217d4318863f087a110401e88b7055601bc4be8cf1145e24f406180bd039e0e46075823486c3035406b8440829701346bf80490922123c2a485410a9612c427f84fb095e0b7c3db814b003a004400f83610eea1dfc1c8862104863dcc4368603031a064c21e46218fda22ec0a881c10b190e4625787750efe1db4348869b0fa2225c3fe83910e8a21243108e2286c3123c2488049009a15042a684af05be1edc0a5801f09f612c46bf8f2b082a225c45d836119e2029c14d811d0bbe238637586a08f6f1df444d8f2a8297123c2498491009201342a0854d0a0213fc25782df09f612c43db8f2b082a225c0a588bb86460c6c417414b891e124c2488049009a15042a6850109fe0b7c27d87b71e56225c6bf814b06c21f9667880a286c312bc280854d0a920d843f28be11117117411c47e581da193c56a82e115890d8625785010a9a152420b842f085a0acc42a80ed0c9e2aea0a5c48f09261244024804d0a82153428084ff095e0b7c27d87b71e56225c2a48d7f094a00cc1b08a2d136239bc159814b082e10bc2168855039e193c5fa414b80261f9443085830b16052c30183e1084606521b0c03300ba00941b047b79afe1dd435587b7111522de1b2888f85660a0a445c69f0d36008c0918da5007a0704051802b19ba017443dc00d0e371c6c4d847e58d561ede01280331c9e1cae02e89b1145a0d8648881290b2d0b7e1988d7e809b1244249848f05be3c8c5ed88f916f23424795841505ea210437183610e5620bc44b804d029e33f2395c2df1a12123c2488bdb1e563c8c47c8493094a12bc355872a8f4b399402e80ef13663b7405d472b8c7a0d941c3828b00be399414086c99df626c21c3c0331aea1b2467e42df80921244249848f094a1cac09483310f4a12bc1c3889b0f6e) (ReplayFast.packedGroup 6 0x5e458e8b5903fe2a3a055c77102a60bec19382e7131e28144db8f991cce13342688cf1023a02aa485c89702a626742f285e90c2e185430c860d0a1226f40a8801d01be07743268179121526f617d83270c46090c3fa8908933b054c2c685ef0af615e43f487f50c460bec180815119e22f8426989270c9a19ec65a499b84e60d22057c04d015e265e2f285ef0b1902be024804d09261294057499381863d9c4d840af86862f6c10689b1145a25ec0578593130b3c8c5bc82b100be398c1418bbd06ca1c62057c593070d014e02680490922123c0298bdb068602bc31e88a50bd617e42c6483f8c7a36f4392c83f1149014e2528049065e01343fe862306020bec0a980530c9626144c986e1132e18c43068724932f192c3fe874b1c2d264e25e862100ae054400e812f0b1a185430680a309a6378a4c2c64b19e218645f084d30d06249c6f1404d8bb6013208dc0ef1366046c29c42c78ee20c0442582c6900f00cc403480590260dac402496b90921faa106c6ab04192596224840492c70ad43a588890e7d256e0198cfc841b39947428386809b1aac2578049065e1244249848f09e61294026820d17b60d0c3f488830c7a252428282b112b6399402f89b1145a27f44bd873f1cc609fc3a1874b0e8e32fc142845512bf1854493495b8562220c79186ab1aea01940168023091604c409989b1145a27f44bd873f0e861d2c3a388910c06139c4348455050a021c08e49499e4600f40ea8063055e030c49f8941143e281448c89a5081e0d941b4822d0e322ef42c0c02d14dd08b60918b79005a0032106c04d0d5612bc024832f0922124c24784f3094a054c3b8820d12921414283812912be007411681290ee2054c355836d115a0ac44ad82eb1106263c3f48a050efa26044db858104fa122414284cd0f01257e094836d12b60bac441898f0fd2281434f89810046016c05b495b82520db415882eb1316263c5178a0513fe26844db873f081e39943a581d112a719d4467406f80de29524a4c771065e13cc0ea803d02520db403182af11ef0bac0618edd131522ee18f829b04911c6e4258794865b00ac732871b05c1083624784910e1a01240948771094a0cbc0a9804d096a12dc25784f3047e0cb401e820d19e206c418080f1039e0b9c4c58a2f127a018c05d420d867e0d1c10685090bfe12fc26380a30f020b4c13b829b053e09141b5830107161d1c3b28cea841b1794318863f0c7a083445d82330822117466d87a7109621d43a5836b1b0d22ee08f81cf05b60b5c7b8874b0ca230ba106c7b70462073c5518a950ca2083454f841104860dac54e47b781d603c4118432d89e6012419784af047e123c248870d02520cfc1a384a502a6013425a84b7092614142838065065a03ac3db8581014221fe14c829f04ed16060d581bf0b02180a3dbc48f09221c3402684af092613443db8cf1037e21fc4288da509d229ec01147b78a16028a196c0650ee2054c19684cd09a233ec3db87a5137e28b44c482eb06d6201e678811d0f011ede38688970fd21a7c01185871b491e963a586510a791c363be889b0fd10cb63b88153065a0c04173898b145e270429c85370e861d2c3a38643112e1fa4482869f0efa21a46d28022865b1aac19686559386165e50f89b509090cb629c85370e861d2c321889704863dc211fc1290ee2129435584d3005639944d889b3136a28b45178a1f122226244e0893305c20bac173836505f60c042eb823f0a720cb43a58242847f03ac079845d015b077411b404d8d5612d425b84af00920cbc248848f09e612940568033006e134c73289b1136626d45168a2f143e26244e08933009a1dc411f8347067e04a413b82eb05ce0d9417d83010bae116c19680eb01e616fa196c5391b7e1d2c3a38cbe85c301742cb423f80660cbc094822d9cca26c451689891d45053e0798be0809b00cc73289b1145a267c01b801500260cbc2798bdb06860fa43f4863d045a01340a78718809b220c42088a5009a07340e88675020a11d411b422d807a07543d240ad802a004c01286ab095e01241978491091e13cc252815317b60d0c24587e9136218f451689fd133e02b417d83050e320d944208883114a0ac4207873f080e07443a18747088a19d465f890e815b009425286ab091626c451689fd091e1244024832f02a62f6c3f48883068602b43448e0a82cb20d445240ad804a1294355848b136e28144a88049065e054c0928143032e18a40b98a1516e212d425b8795108e02b41768247065a0fa401c829508da0f8a056c025094a1aac24589b7140a2544024832f02a604940a181970c5205cc4d88a2d133e123c2488bdb0fd218f44418343002a004c38c88410bae08b4056804d039a08cc1188471033e2ffa026c3650562103a024c491091e1294024804d047e10543ba816511ee12ba0b2c04d0922123c11f841517b605943ba876d0092004c00a832b0fda0b843fe870c85c312943db423f82ca01340248491091e22ec3ba86d7101a3cac31e801500260094247894905f60bd409382ff05c205d411f86550f3a193c5be8b5302c610bc58e465582ea1b8c02a84f308ba195425e899b100d195622e8883004a12940ee842f0f460f8432a81970279252644187f509e6129409281750282253451789d10b96192c32a85009177176c0b28013002a)))) (q (q (ReplayFast.packedGroup 6 0x1244249848f09e615e42828021064a1952386c8391c31195654484a509a21aa438686551ef51c3619f834700ca1dd425b84b5101a1fa438684350866037c07e827704761ad4470479d80ca2ffc0d380a2864b0c94247804d10121e742bc80210e8e141427984a509a21aa436689891bca37742d7817f82fe1212366c6e10d9a1d92192c79d0af2008428385050c961d84444874709a20c946f48d351c351e762bc80210a0a1e744c4c61509d11e762478049009a15e42828507004212d4406877509221fa419288910f3a13443a389890c860ac41b68cb71aee0d04165838510ce243a4c4c5d71bc11e764ef87648ddf161434ec57f0c050c9626887470ec222942f5884109d20db46bb40218af2013402484910926123c2798021064a123c248804d1512192c3a5804900ca141c3ba84930c5a1fa421a843301be015c5ff84bd02f21e743708b848c5b192c3a5804d09221b8c25e826f00aa015c3b4862d0146028469a870b14fe33ca316c62d170a05d40bc81b0864b04a4544833f068e1ac40328775065e129425b84b5101a21fc3f484350866037c0758bff01fa1e9413b89bf047600d41248a2d05f60c844c4836b05c50086024804d0d621294279832f0af212443ba82b106da123c2838a6d138e202443187b106b20bec3f4889100ca14142498a7b00421334273832504e20d0452a869d0dde00b4093848712c20b8a52ac36d0d6233cc3908a55070a0472527c73f149e14d2192c0490922123c1924a7b8dc20c96689834880431ac41fa84550d3a0a7c08e83250066162c0108022938f22243a5864b0e7e281c4ff8a0313ba28bc50289c712fa269429a853d04fa103c20384cd01d607fc14284490c8d29b63ba836d0d62129425a880d0fd2220c53688630f62162417d802d024e0b8c4c5898f145e28144ff89b71d0e3962536c74b009e2294679884114da2954324c2cf0ed115e60268491091e13cc25285791512192454e864b14f52a762478491009a2a2432487610e961dd4024880d09a21fa431e84330a1212fc1598cb695131dd440488970fd119265448491009a1dd40248347091e192c54e86310c7e18f43f486e3153e19240878463046d2a7e3a582b30ed20af46664a9d8c961d2c15985090bd2131433c8cf314b629fc54ac2cf05792a26248804d0eea012401e833f068e123c27984b7096a203443f87e9110618f444b85090e96131425f84c7039633cc0758015014929ee5ae84d10d521952534c7a902a118b6309862c8af30134024832f0922123c27984a50af2294c1724a678e7e27fc52fca2f12fa242a529c747056a1dd427984d10d52294c40487e911061cfc2cb8a0094a7192c4b18b5d149f281c514c9dd138d0b963ba86b100c60db405b897d12fe28bc50f89ff131a258c40488630fd21ec444182fb1cb21a24172499390121fa22bcc04d0eea124424784f3094a20343f488830c7a0ad428485fd0bfe131425f84c7114a15e426886a90e8e1cfc5008a0713fa287c4ee8a2d136a271c4f884890a721be401280eb050a02922bcc2b50d62218c679836d071a1c9c11e86b714a9014e4308454809b01242488493091e13cc252804d00a615042a6850109fe13ec355857917b60d0c01e81d5056a28a4015805d1326122a514c1d5007a164c0198a288e5707540bc81ef161d1ade16482c08af31aac25286b70e560cbc0a98cf1036206ac0df83010c461fd43fe8a4f0e1a225c30185790fd1293e15a8a4f06ce111c0e9898b1c2a101235bc6ab094a1adc395c02b0e56122a170c12905c1293e3b883011dcd29164238f0f197d1ade3b884a5065e054c35584b1096600cc05380a3050a016c00f82b304fe25fc50f898d136a393c0028fdf05d6047414d836d0d6e0d1c19f897a947300f40ea8166946f059c4a0c95d140a25042004a3580b63eb2514cf2316f233f402d82af018624f4517897d0fa20d941b48bbd0e3126064c78a051302282a513c77105ce0bac17d830106ca11741f049fb86ca27ec175497b917625ea509c10f04ed282e02f8eb493ef28bc49e8f6493df106411749e399b608e24f0c97f20520baa4efc25f04da0d22010c0211b4a1df47ba4811860220422b2c35b0ac9125624a894c939b226c6ad49c5807a0174798876a937b065c3c0499b80ca02924c2c78101421334075853692f70a5413b429d852e0a7413b490b86da1f42408c6a70ee20d9c428881105c91dfe318857a864f183c33d40af80be02da055ccbf120d014e0268593094a123c24984910092013402980ab04ca09ac13a86e30dc202bc1938bdb06861fa431e8387041a26c4516897b13090c9e1a488971ee2090c66d8301064e19340bc8b38815f18c42bd866f0b2602bc3378349112e1fa43bf858c815f18c432186ab09e62f6c1a187e911ca0e1c1068927034226c43a38a2d08aa25ec158805f1dad02ae029804d00921244249848f094a12f4689805500ae02ac057457b8c1a19ea134c4710b7d02ae197815304e609a413786ab1336225c09480ab137a242c2bd89c50c9a05e45c58b39151e1cc418080f301e22e1467880650eca047405049c599b608dc11c81dd065a06c22bdc6310c1a163433d85f90bf617dc2bd8cdb0a1205440ee8be1071610fa4dec419086210944ce86310c1a19ec11781b117c2134c493830106d6339a4cec2370c9a) (q (ReplayFast.packedGroup 6 0x2f449f8945143e26a448c898d1412272400687410e7a1e9453e88830e860132618c129186116462c88a08828b0bfc0a24c8990fe0292642c6bb0e821cf4442874310c631fe66d8f7298d30acc13f4c6786d631964bf902905d1318651689fd158d317e1b6838d057e326262ecc5d19b6218c4874c5d8e961fec3258e1698b710646124c5980be31625cec6bb09a21aa45ce8b5688cb11943ad82dc976f1d2c3288885034229fc70d889f0dce20f4350477f8c9a05f40788bb700ae1dfc5474bb781e205f432684bd04e21b8408f8bb70c622a3a62cc4d3005a066403f82e585ca24ca626ccdb046d312e166823698931ac426284bf014a1c8c393810f0ed2218a623ca0113d3287c4f44c3189e6303619987731676280450f898d1d45302e20782eb2052268a602c9451352282472c4be58c1e249a5dbc0f10c9a14242f484c5097e19ec57c87470e96218c1fa494393ba250c05f4bb38c7e14242ff81e697631d0c4874b9f81e22976159868b017e3b744f3406f85620db40378a5c96bb2794578469f8d3e03240338022967f049c59f4b5585f62d2e1428aa6968328bc4984b3f8ee60ccc59cc36d13c21f42598c64d02fa172a41fcb7917c220fa597c77b1e461f441b2836906261c62593c1f10262063c17c4b079e461dec47c4ae7836206ac0f440c181e20302311c4a502a2175c17d82330c461fdc66d4ad581e22b460e780ba959f139c566c61901452b1602b8a8e955724ec4304aa392ba24764708a0512392a7e358886f09ce1c9a54ec8610f612a4e06486a084f3134c01580ef04f129ee430872084f301743b98129007a0cdc1708915122224745178a2d140a24f4497898f017a020413c82ea94db299c25e8d1304e60d32533c26504ea0d3252ac58b0c05294e17d81ec949f1ddc42249df835606fc30149c782ea2d0a4c9c02d091626c4516891111c3018c2c048bf99b619d448748b180662de4678883f977a0542415c1cf02f207a458d47b79e460e043c182f887671aac269802b01de017473289b3136a26dc5178a1f140a27044998a150a6e01fc04087930f1a192c3268197050a0bec1d9884708e22b923d0c26d069d1bae0db8ae48caf066403f462d83aa10022d8c7f90b36353423ac6e30cae20aa231c93d1dd202f40e681cf0cea0cf60d887b6809b090c65f8c308093054c3fb86ab058e201c00e815300661aac3fb82c719e2054417d86228043124424784f300920cbc0268775004215242a0854d0a96140425984b109f612bc19e8474868f3b74061433d894a0d1c197833d151215e4231457390ce11c44874463856a018c1b680b712fa25fc5178a1f13fe26844c689b51cb2101c2078e6f0d1211140e681d305d608d409381b0868f0cf42b987450d521dd415984630fae0d1c26c862c88c71fa42198cd1198e16bc66643478566018c19f83470e8a1dd43eb85b10dd61ad43d08277107e193c45888bf08c636b241fcccd1c3210644598da88b63386c70885b117211bae3a286eb0c9e22c43868285051a191a386c27f1efe1bda375c745199a29fc20c86a11b521bac459870c8c5b37a46f08cb7117e10646cb45738e8a0ad42bc8a66867b1dd4197833d08eb0d0c2bc8948867b0acc031832f08ea15e41b680b7067a25f44048863145e243c4d08a9288eb018c1a3833f025200f423a802b001a246450f897f14160a740294475807a0acc031887f00a6029c1b5888f12fa25fc5178a1f127a24640618581039e06c219ec57906da02dc4be897f145e287c4ff89a1131a1d04203840f0d121114224844b039a0bac11a812717c10086252833d0e8e0084737846b936a287c4fa899480430cf435484d10e8e123c248804d009200841a185790eea124c27984a508d620243f4863d070e00b424489b1145a27f4158873e88d70cf435484d1009200841a1804d0922124c24784f3094a11ac5298f7b0a0e270c1c38a1f005a15ca235c33d0ec213443a3848f092201340248021068615e43ba84f3094a20343f4863d114a17ac2fe883509d237946f382b11186293a19ec04900420d0c0268491091e129435882b1067a134c015846b1012218c3cd83131cc61b24243446b8af21dd4279874b107e293c3f4864b10190cf62798049065e00840268775091e12441a185791292141c79182b10d62124c1c3806508d62024431879b062e0c4c17682ef06d2008c02a833d02ea12f4598827106810cf602a833d0bae1d6c48782cb08ea05cc598446b89e601241978021009a1dd42478491068615e44a480650a0e1ac441f87e90c5a20320d0c46b0ed10086010802b09a6123c248804d11c22a243a584f3094a068432585351313270c172ca1f136a121a0d0c02109a60b942478491009a2384544874b0eea012424984f3094a20343f48435086610740d086430ca2262406f80eb0a7226fc4e18a2d143e27f44da8d051cc9262606382368343134c29a81a1137e0c9468248e180420134248848f09e612942bc865580be02dc4be897f145e287c4ff89b51cb21a1473245798eea220c444899285cb00840268491091e13cc25282e515121d2c07784d3005614e475d82e085cb0084077804d00920cbc248848f09e6129426982e5101220343258537137e28b44fe896285cb1dd427987e911060ad417287471cde1cfc4d88325945a27f2010c04d0092) (ReplayFast.packedGroup 6 0xf42c4802d068e29ba116c2b300c600f45bc822d068f1e9448a81cf068d1e0e49e80c28dab287c50e87c6874727fc02f8a2f12fa0a0a176c6e70f060e0442c82a191262112111c1750b8d00d62838505009200842488493091e13cc25282230f3e0ce419784a50d6233a40a6802d024a1b9c01a859b02ea0a842698487136226cc4db8a2d145e28144fe89d112a2188c2e3814110c61fd417d879a85430194150801300e6139c176805715990bb60ba84bd0dc22dfc5b5860d0a4e2df2150c175024a00b43bd8f23094a008c17a805505f612f40a086e1129a25445bf8a2f140a27444db85c30a4e121a01ac6b1029a1b9c25b84b5006a161417640358b0a0194358814d0dce1a7401a807303c6069c1bf81948447008435d84a505420e8c2cd82231cce40b476c426b945a2862111c0210746166c15084d3091e088c2c581750c2a2daa111c04909221ac40a686e700420e8c2cd82a109a6141c2828f230926123c493807304d612f402a802316d6088c0ba858284d71ac4138826b0dc61b846ef87fb10c61e6c22a82a306250e8e15085070a0a012401086bb0922124c25284b70daa0e8a32ac17302790e8e26986b1029a1b9c2c2892705da223415888a91972350c1a0824b0f410bbe49b808485db3c8c039869d0caa01ac18c83170072008a150c5070a0a012479180210922124c24784f3094a0e1c03288bf0d62053437382a105da015402b8023159e01ca176c1750b361ac479184bd0dc62d0c5c087fb10c61e6c5c1831305da0bbc5a8802307420e8c594809916150a8625b84b5054122fe283879f8d761b563b786ab041a1a7e05a89b08543019435d86b1029a1b9c1508bff0d3e22341588e59140628144d2858517fe019479180730d3a008c0ec81a705ee0654203837b088a112433a82348d3f077406f82b9056e30042c286558ef63c8c039869d06fe1c62150c6b1029a1b9c0328f230d760a8403980350046223415881d11cb20bdc2f0c40f08cb408c50142a18bda258201ac6b1029a1b9c3bd80651e4601cc34e802303c60dfc01a85e105f20654150808d01320adc232404980421294094833701260122302c88d03aa30b2291cbff0a45024e3a387730d7613443548b9d16ae00ac01689e513d628b450289f1131e397c37c82e705d6211c14283b105f60d946788aa680930084279804904f2024a2e4c1cf02f227122d8c00d13ee245211fc64d02f217220a9c6d505cd024e0248021066e124424784d30126166c536895f1a75024e024802109e61294049888d0ca9024e01080490a0a141c279815301260cdc094877303ba017c0c8845d047e218435885d70b0a08cc49381a912c21c9a11fc45d10c2077401084f3094a0a1411f80eb0b61174e33481bb046916c62eb8236847f00ac2698081125e24c45168a2f13fa27043118539103a1d0c45f419194160dac4f04153866e04a4606823e8127012407984a518b21622026ca2d133d012601083370922124c24780490a0a141c026859b14da29942d885d3138e2ffc3588065006606c467d80230142139c385812b152501360248065004230c419b81290ee61aec24984f3094a12dc25a809317fe077406f82ab05720adc0c881530d5600cc0d8804d014106460ee8bff00ca1dcc2c481910d3e00d413b8461184a08bc33a81b70c460bfc3028a008d3f00b43b980a5014213340db82ff0d3d0646142811d05fe0dac1738ffb04f9024e02485070a0a0084618833702521dcc24884f3094a024c358879f005a05cc1f3811d0322004c00a895312c22a7c54949618dce1bba4a9c06503c606bc1abc37703290646010877302520cdc25284931862012428285070f3e00b40b983e7023a13cc04988610d6201941ab881d0486254c26684e703221ec417d869f85ce2584243419181921a7c0c881af07c5254e08e88610d621e0439381c3035e1b9c34e43578d6212d403285070042124424984a506ae175c5db4357823a019427980cf014a13341ab88e1937e28b44fe862287cf0bfc0cd82e707ce04ea3cfc4f301261622311c6bb0e96184644287388bc319fc5db43578e96194429a409380ca1dcc35d81530d560134578803313ce27ac5178a051382263c17382eb05f60c041b28cf103da26143288242809b04741808fb30d1501260108c31066e04a43b98491091e2514024859b14da16c4308804d097a024c137805706ae2d0c66d85e0809b123c30886b100421b8c3708d4d18ba1fec31888630a121314390404980421dcc0948337128a30c424884f3096a01340248623002a00cc3cf86310c7a1e9615988e1190a26bc48a479f8d62142415985fd098a12fc39187270d42218c430879f110a1da444f82ff059e3202311c77302520cdc4a284f30f4a31243114945823a23de031836b05d63fec44747a589e6131c311c509056618c431e8c851402287c48c88e10b11024e358803d066e04a43b984f3039a18fc28485fd098a12fc04987230e4e218c15988850ed2227c12f826d059e0d346464093823a018c1b582b311ed0126279804d066e1dcc35d84a502a61aac01981b10126188c00e8049097e1424318823319b61174163c7f7058d012619b8153036200cc35587730d76028c075804912a62972049c4f3039a18fc0498509097e028c0758a5c809b00f419b81290d76129407880630566))) (q (ReplayFast.packedGroup 6 0x31260328eb8988f0aac0e680e4986315a42b784cd0e861bd4616c0b513e122063ac86710acd21e644085eb10f1306e317863b1b8a306c326864b119d30361f482f48caf03cc32b4a0d80ba03b45064ad180ba03b45684bb797b62de402f8b9d1b022ef41588f350e312e7602f828b143e0a025c1c05d017a030c07681cd17c208c25b5c9151376122a5b2c07904fd28463b8830114212d76094833705cd2d5e4cc83b68f7305e43dc4a338ee23f1a518c8471ee528be3a88e42945b04940cb8655036d28ae2008edf04f5287e1b28369143b0d0c6844a1190961e3a501c88d140528360e980ba940b07340e7879e94070ce43e749ed897e13a24eec4d3090d26a61b287d106e9269e4d489a692e726a44b9400d93ba0032345ca050d151a4e502869293d728145014919943e24624e9ca1f13a5253e50f894e93b7287c50e4117945e045a4e5ca2f142126ce51789b2929b28bc4a64911945a244212dca0d04b52486515892092f328cc51849679466259a345c9eb0d1525de4f6868a8bc7276c2f14575939615d212dc97904b524864bb825a801b2484006491992320032488c91100192d46142811d00be09fa5a1c6c30947128401084a292f700cc4bd49fb93f60dd21ffc33907fd0cf6077833c935f01b44d745c981da1722593cf23164d054e0938152936f26dc40647cd8d761f324afc95f023920ce1978832965f242c5974a35946a0192563c4f7158d28663588a18924b1dec492498d8d7626323bfc0670efd2ca6094854a917700dc45d47018e023c8a4b1c4f712c525ae353896a8af322342bc406f80de3c8a3f8cf230fe110a67918428815300ac0544b118256347a1b9c05506e503fe28a80fe95e3129c73348bf826222fa17ccf2305f12b3e7918eb685e73c8c17942f59e460bd2566c0331ae92a4e1988cee85ef0db417b48a39e46228a124c23b0491095611e82548e333c8c38c458586261dec79187b10b0a15fc42f860300e60dec38c4a7d9e461c6417a8365065e101a537c4d10d5200b42444a6d8ca2113c10e4a658bca13ba531c7431209286643085b693fb0a340318fe293ef112420349f38c06019c2c049e9832e029a4f3c6370c7a1fa24f2c6e310592726076807c938f049c0a24925862624924e2c359069126e644387c690df21744378602936f1fd440e88870f9126d609281cd03ba05cc0b449af803e01ac5494935940a24d2041c19d01e6020a4cfc64d16c9265e14681b693270734626498d8e8a18424c5c063111d26160e7816a8f9b1fec44287cc8dbb1d1436e497d8146029c02d828518d11506093854092c31d1439c495f850a3f8a4a9cf2305ea0be417d8365077924c65ff80a2917f3c8c45f460986861822492c6b110c2176c3d84915924a003247cca2f13e522fe1a1837f05f12156500882b93d21a2a3f2c95102811e960ec82348eff06bc05146dd8c9e2e1235fc06500661f92313c6a91cde13644dc86270de917860198cfa8b0300cc4ef80a28a9b00b4777454b86ce152619882e28a83066c73c44ff82e604ea248c8850d521d145ab8c470e710f9e09383e6891f17a433c4387864a27c2170c6dd0d7e1a82024c883121100d6431881d120900862528021006a15042a6854b0a0212bc02482e10d561fe43b7859b05662bc453189e7050a0a3c1468a2f014e27441118cf085c312bc3fc84a50d561dbc1598af113ca298c5168285141e3cec22a4049806a12bc280854b0a9a15042a4802109e612942cd804905c21aa44c9803509e600842a48501095e15042a6854b00921dec79186bb19d22de418c88f90e320d941c3888d03aa0ad42f08740870f008401a84af0b3613fc280848f06fe1044213882b10a90b8635d806305660b842c08915145e27fc4ac8b110e822a1c44187a485c30acc031877b1e4600f435d8b7906321c641b2888f12fa28bc4ff893d1622030c69981cf1909012635d877302520cdc0248a2f122a262c4f382eb05c20e1c3548b56870f25141b5805285c300ac1704049866e04a43b9859b007a256450d816d02e21f2c0bc81cd0ff608dc0ea8cda806b00d4010848f070e01242cd84908927073421e44918e8e13443668ddd041b12fc27485e50a1101261c380350092008424984f3094a12d426886a909220834016848918c226c208dc4d1023639ba248c6a909a21244242438780420e1c2cd80350e8e123c26886cd0a1637721c3c507006a0124010849309e6129425a86a9070e26c42488605945a1dbc5ae43878d5213447378489005a0e1a248c4d10e8e1aec4d889b3136a28b45178a1f13fa27044fa8e4b0c4614d472f8883103a190c423890512120b643b243b38ede0d1e355822d911a1aec5788c471cb100d601a8347045a00843fc876f0092124c27984a50766164c4cb8386845b00841a3859b006a0124248848f0d62053426285090c7e18f430280350d620124248814d098a142431e8631056600841a3859b091e13cc11688bf0efe1e9245fc77b1e460c6447c8d7d0e3210942088cc518fa327432583a910c633221a3c035009200842488493094a0d1c355899304191e8649c8080841b1aac3b7803d09e6018c1598af113ce27b451789dd127a26e406180bd041a39940e681cf01d618c43cfc1b104610d1e27986b10ef6053426285090c6218f41a3888d067225221a3c2b300c6) (q (ReplayFast.packedGroup 6 0x123441f89bb01da1e825f3c07702160a3c02f86a719a21b0c24d849f0b4e00ec0238edb17ce0abc0ea827f0586260c77d872b1dea27c420080b91b9613dc07586770ade15a43a184cd0df12f9e66880770686353c6c04b178e862c5a4b2ca210ca6121a03bc96500ee1aec5bc83190ef61c641b2810b00562c1c19786b100be2f9c2cd8de51afa0dfc1c0828b050225fc4ed87870f9a218c3d887f50b06162c3e58687091a1334269875907ea159c37486610c053796358888d05620a0c4bf89db0f9a1f2443187f50f612f9e03b858892cb2de403b83190ef61c641b28b07065e042c3618d5b0686126c24f8bb705621f6c76d8ecf0fbe07544d0896492a702043abcefd04fd0e5666d823485e33d9c497427b881a0e54207407780ee1dbc35582f10216017c145827b0ff21aec05a882b141e25fc3c9878d073b0e74140427b85e2042c145805f00ee1dbc355802b16f21aec78880b51056286c4d8897f050209fc1b282b31db6127c24e86970b320be419787cb0fee09ec177c4d3091909ee1778bc9033a041a03bc10b0d86127c76d805d008e00ec24d85a719a22f6c355802b05e22de41458a1f04f62edc159897f13063bec3c389191dea2664578848d099a1d5c0af80b901d601dc2b5895310961d623abc6ab19a2042c01582f10d86127c02080471db62de45ed849b0b4e00ec50f827b05ea2edc4bf8787091a13345788f2f0b4a166430b858d0c1a15a42b381150eae0c2a13dc28b00ba1664355802b065e0d0c15781d504f60b0c4bf89831d9e1cac79787871dea26840b58af109161004749840f0b761d64397867719990bc66f286ab17ce166c3b786bb1e22286c76c8f97065e22341784be78d562de45de810b17b61b0c6bf8d81068a1c6424d849f06f6169c3f387db1db607c415781d5176e0b0c4bf8bfd17e22fe45f387890e6a20aa6f2c6ab19a21dbc6c58bbd16f237942cc849b093a1a5c35c8edb11461c6478882b303aa22341b28de79342103a6f2ccd10d76042c02f86ab19a21dbc6c58bbd1aba3c4441588a306ea286c4bf86970f96127c3fb8edb197e090c1598ed707bd378e0e780ed0171377e35387fd10921e326ecc1070469372e35388490e8a1bda6e4c59b1db136fe1b2805f1fb9361e81687c6807f00fc02c4d79888a07341194d7583a2112c2064d6183a2112c2044d5d98c2280a6adc6b110123556431879a9aa3100c3cb4d4f8d4e042c148885116f22f6c17a82fb173a25fc77d8403133227c44a98f9f0dee067426684d50e86159c33b87fd0f2d3536339856e8997136c2654d4b902619d41f24d4990260f923cac6890f29350607580b89a7b1fd43c94d3b9f3e3dfc5ce4d279362122a68fc5f30bea0e2268dc05f1dfe021268ccc910df9344e15a873e9a1b054417d8d0b8d56123482487949a0f22143e246e58d561b92635cc6b010932465ec89f498d724cc5ecc78709192f263388b238eb215ba58bc4cd0ad52b3e2458985921a171a372c8510dc90bbe440805f0516133417789768dcb1364372410b821622c22dcc6c3093d042e5bc810b063200cc46c8acd02162c1c1978589063200cc5bc898506861b0c0bc81cf088e071c24d85990fb6185c7d48151162e2c844b681970b72085a4c2cacd021616242cd8b790ef60c6438c8365160e0cbc30b8cc512b923660d881508c2f05e44c2410b916223640858033159a1b0c24d849f0e52169c2d280170082011c2f585ed0bd2185430c86170c1a1e042c082d3159e044425384f705660af46554acf96f205e40e781e9023e05445918567061621443ab4a43972627e246cc10b0d561dbc3fc859b0d76290c46c81b1159a29043558cfb159e13945cfc111014d2b3e25384f71b862f246358577076a163430b8dc894871aec3b786ab16f22ef45218f11159e286c1978ed895c70bec0a84a438d761aac3b7806101ce0d944c58acc91b31aec08587f90ede1aac46c8a4190a23d7a46cc10b159a166c521410b821633423d6c0eb017907be4f58a40838f07bc2fa81c682171aac3b7810b0d761eb408886730ad213946868c308f5b22c446c876f0d56214457187f7110a1d1422787ad0f192b8e3558acd0216236435d876f039e00f44288671192230c2185c30b062a09da46cc10b0ede1aac27288810fee2214458884b089e1e344e58a3d11ae23643a186430acd1b966168f9e82171dbc355803316f22e7c0d888b102a20bec085885117b2397a085cacd00661dbc5cf81b1007a13dc35d86ab056633ec57180eb0216016c05e8f111279042e5cf80330d561dbc0d886bb159a13dc45882b319f62b8c087810b16f2054418a830b12b61e0402382770d821ab424d85d10dca1c4c3aa87f71096380a571c0a1002e12747888e8113fe2b8c39e4cfb85660a140318c7c973f1dbc56686ab173d33be30088a499d727d437c4ce78ca628543c389f510a239b43ca4b7197b62de41858b7105e9337e272880699a31b0c6684cdd8eaa1b92668c91309353326272856a998b40044c54cb5822232c2521c03d0ff21dbc35586bb02f22e7c0e784e5192215a42b586430e861d642e288851096113c46b89d7148532460758c80991713742654c859f5205aa640c2b31e22018c49e80b898fb20ac634c97f04fd31867888a1a973f073c35d84f7173d317626888de98b3276c4d14c4d839e) (ReplayFast.packedGroup 6 0xa1c0bd845900c60acc01e88bd19e201dc0948063056600f445e80330d862e0c24f49e1912e2bb245ec28f06de31a20bdc0ab050e1aa403b812906461dcc35d859b066e357478880b500c2286c4f8817b0f961f343e782eb0fea219c121888306ca241c1f08743132a33c2143c077025202ac1918861050e22f44f08cf1023a2a9c5728365131625fc79789fb0b3209624fdc03d025221643dc845c93c300f4159806306de24fc4bf8de3131609fc5f0896586ca2d2a45ec28708b31b0c70442878156218403b812906461dcc19b828708b233c408e8aa706ca18e64f0898a88b300f4159806306de24fc4bf8de313162d445f08365154d0a1e35d8965050e139470a42878156017c03b83370b361dcc76d82871c12127434b86c70d8215dc2d487df03ca18e43fa87cb14421a2c45e836508b20d3441689fa88b311641ae843c92cb01dc19b859b0d761dcc055886102520c8c2538965006633c408e806501421e0455380eb17fe13341b2864d05d6263c7848f6d143614dc29f872f0f9d259605584a700ee0cdc2cd86bb0ee600ac26989650d2e382676d849e92cb1f7c3fa89650f953796001848c9a1b26c480582ea97cf01740768de4970700640a84b3996523c2c42cc12910b127f626c802b091927ee121843c93ef3ea40b4492992d625d46ef48bb86be11e242dc599140521660ea833102e11eb60618729a04a102a2c6c88913ed135e441888510b22112255c05d017a03ac0768673170510ee30a858c8637216c150427985d60b9c1b28a52815702ac03b877109ae1a9c3a3827906020dac428828d09561bdc35d8c2c84f309e401980ab19e20c6c361849f002e00ec76d8063056613dc21d80a30f0203ac1428310887702ac26b831b0d86127c76d84f70566018c03b81290076005c668827919e200cc266804508762464142893f0f5a028218dc0ab09ae1a9c03b87710d760c6c2bac855158d0c6e35d80ab09ae1d1c353827900ee1dc426880b5063627c449444d780ee1dc435584d704f21aac05580770ee215d4361849b093e005c40384e70e5115d608e8cf100ee1aec788806113fe039c18d84f71316242c3118365197e090c1f1431b80ee1aec345898f19e200cc76d8065093e1274050868d0d321b1c360859901fa03e445d802304ee048c18d83371aba0bac22c836503d910ee35380ab00ee1dc43a386f913e23bec13f82b31db6127c35c80b484f302ac03b857504f23344094843a84f302ac03b84f704f115d676d849f0d7202ac03b87710d5600ac269825a8953076c0ca443b8d56129c19640ab80ee1dc4055803308761a9c254830106d60a3425586bb0aea34344fe45759db63154032849f19ca3ae434c82ab01b209f40918c64895301dc0558033087633c42ba86bb0d4e1dc419b84a900ee02ac019843b19e215d44fd877109f200f415980630d761a9c05a8f11105601844f8893d12fe05ec71588b704fe25f45ae8285099a0bec4b5824303d927ee03b80ab006610ec67885750d761a9c3b88edb18aa3854032892d093e12746728eb9099a137427182950d2a1a5c34c86c70b42036415d8da5016a10dc215884513e225ac42d457599a21b0c24d849f0b32005c01d8edb0252018c15988010aea028a400c1111c5605e40e7893f0bc73cbc0b4457589c61ca227cc12906622ce221dc0ab00ee1dc4355843b09af0c041b584ab0d76133e030817b16b912ae361849f1db604a40318c65111d10ee272811d100e385400b849f0d1a1a5435c86c30e463c4415987430eb227fc17ec8850e7502ae03b80ab0d4e38a417e80ab0d4e01dc255843a85430de415044ab8d761dc419b84a998c2372221dc2fd01560a3c02f80770ee21b0c24d849f0b32003c00c803b008e3b6c09482b304fe25fc4c18efb20523bd44f88ea51b96225c12184a9065e378c5f08be7057a10ec1b28e088953090c147805f056609fc4bf8f2f13f6185c0b88be7039a0af421f437189b200ac48a89bb09190dbe015891885fb334403b80ab0d761a9c3b884d90056096e05a8d188157017c03b87710d5600ac12d80ab051304a419b819081571dc40948337050e1aec78889771436003401d8ce30f961f3c3fa87f711061d6412180aa850f3a944c79001016d096e01586ab00be01dc3b88cd10d86126c24f859900763b6c094811712222464349800d127a26c4507897f131e15d4246848b1d4a135c26784a90956282c159898b116e25dc13f837106de1af41428289050e01e405e80b909f2073c2f18be108ba096c1f182fd10023d0a717c4d1090938b63a1856e925b31544964e2b81d604440e780b89c53282c4bf84031465388e5ff822e9c3b16640b84e1598aa1afa709c743120d28be4248a2e9c17165c4fa4e0995c60ba2701c0eb01c937960e980b89a9f133407580a6838306b40e086029a9b03ac0768d4c9a3326c424649b98fee26e263ec19718d51b9633b856e82172de43bd831918fa1c6203bcb790dca1dec18c871900ee042c63ec4d90d5200ac6df8bd997b225fa5f3c1150cee1d7c2b747a185222144353802b09b23462372cbe70d761dbc03b810b051e017c3538c7d0f421b9445147a197ce01dc0858697093e003c3d08eda98fb1aec1588c7c9a1b20ac4bf47a18ede0a3c02f86a716f200ac26c87a110a23e7c4fc8937010a065c68647a18056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa407580c512a6008c14286078afa396c1f145d389a6049476d805f197e077412185d301ca03a4075806d00d638cc0ba859f0cea168411981bb0c05174e269805f03ba00a415586071d7201b42e984eb0e4e0a142f3c7570109174e2f285e70b52174a303c2ab024a017c01480eb018a254c03f8023050a24cc2be8e5b07be253c3034c6b9cf213643548077033200a402f828f18d539f672981429cf71dcc05a4e7980be0c3c65f8077033200a47048e73126639de4a78655824a1952739c199005239b43ac8e7189a6195a736c6950d1a1c7c39084cd1cd70a140424e69832e098a591c677020e2c8a730c951050a24d403e4e5d832e08ca4a9c05f12a5396e1ba8377026938ce0148e3300fd39664a7813c9caf06dc7114011801e00440744b1986860dd458c4e5586420922729c91700c1394617d8140869700b41a54e4d901a117a723c2ab110a38ba722c375062639063bd87189c7b00344c1827e9c6704f46ecc94f126535c61478d2f80be1642683c00f00223ae258ccbdb05f12c4e1a18ae386ea2f6c17949e18ee60cdc13c47c58fee1dbc3e249bd899a014a3f9c37506260bca21cc9bd1f2d0c3e03b84591db61aec442830f0e8a10e40ee8dc70052017c147859105560394075810709aa020449b89f9132910e618787451c123b6c24e85990d821a5c22c88850d7601dc0b9843906ea1fcc189871905e6007419789e115c610c421a80e318aa1d845c84ae38e3200740b9874501d22c6415b8763172127860b9802900be06641478591055603a407181cd01d605ac75f807c8b23164439d47f38fee1dbc3f944398d761dcc19b87cf14361aa4788433b8ff626f2187ce091db612742cc86c10d8e1a5c3468459110a1aec03b89e108ba07746e3802915c60dd458985a1061e35c421e832f0d761fdc3b7833b1e4e1f2a187c37503ba117444f8b19061e0c2421c84330f6f03940828d06887307743db8439003a0adc75c8d07820209da58cc71905e6007421980e886771fdc44286bb087a10fc19d82ab104e1cec6d9874b11a619cc70f4b1386ea077422e8b190ff63e5c51189d70da204940ba85c5027a190c32581971bb12b8e76d84591c12127434a89e103ba371c2cc86970d1a221435d80770ee62b8c3b981dd08ba166444286bb0ff6341c6978a21143627ac8008f0913962c4a6e3c06517fe3ae2697c8610d7616643b98d0714363c2451186d108ba00a46974dc590c20bec18e8143032e0f8c1178101053934be3b9812702ea0cdc5ae813d05d60bec143c197050d2c4e0938303037a1e44174832f108e0d9421c82ab0e762d443a1872093c3166436086970d1a01dc58989e11a5e35c643083130ba21e6a697c8850d761fdc3b787c51957286c3558f1093c30dd44f0876f16332184189879b05e60cec4164b138b32221435d80770ee62784571c3370f9e286c7848b5d037a0bec43085d10f61278635d864f0ff605f468389bd9446275c2e2447b8d5211ec7d048f789ca029a23ec03d1c5511ee35489f113ea3bec3c3901f09110ebe23d826d08f901de05580770b1105ee14687ee80ef01dc1d7817b06ce23dc22c86c3007a126c2cc885912ba40043e843af9c7a01dc09480ab11ee38cc019817b0d86127c24d8017003616642d385a51c820ebc19789e115c634bc354884d137a06c408880a3099a1fac4f88efb131526f63a2884d007a05e40e7864f089e1ee44ae8fa9202a25b43f786f5042e0a1426689bc95c723dc71980330156129c27b874b0c96371c6e287610cf234d467981bf0e0a1e021d7ce4111ee1b0c24d85a50b4e166424f801b0032005c71e8077025202ac719803302f632ac69786a9075e202444b89e115c606c433b8cdb02222424051823510ca215c26e81db0c052b8e094803302f2185c0e789591e120b8c17d815115ce2c4c58c8b25084a1cdc58743af825200cc42683af0362044405184cd0fd627c48058ae305c50ebe09481790c2e073c327844f12ba25647d490151e1225b43f782e3075e085a697c03d0566139467980630dce1ba440085809957390471e84a709ee34bc6b882b3084a32aa720c07706d605ea71ec45911ef02ac47b8588969b223419986bb0ee604a41758edb1e12127450d85990f9d23de03b88f7066605ec1b3859b0ee61aec5a6807714363c2409482ea983715dc2d448f780ee05ec60d833702521dcc47b4c1b983638cc62a80650066382476d86991d72127401181e5025f04bc2d44c1b8156160c71e84f71835370e66d82329837129c2cd8dc31c66306c2d44e3d9c66019435d80ab094e166c03b8773006605ec094833701261ac41b582eb13223c247048edb13ae286c34b86991da61f2c01188630fea05243d84e3b83ba039271cc2eb20121f3a71bc6330cf938ce015817b00ee38cc22c8129007a01740068983141538d601584a713b9272602e819d13910a263b982889a0f1fec6834e3380ee1dcc144817b815605ec2c44e3180c60acc39e8f45018538be3a2873a9c53211c3f588669c0704a4670c03d122927ee45e89fb090931a673789b113761e1c77d893913ea1aa402f828f09b200ac4ca80b70502021437e874506ca065c423824307c11ace3fd87cd0c9e1aca5c1c3e115ca0d946704b4b8556380a4fdc4cd1c2922f635484a71c5d0a1e1b283e082f701dc09480ab0646) (ReplayFast.packedGroup 6 0x5cc0ee87b697971c64179801d065e03a40e681dd02e605aa2a0c077005a00441b58bcb125e252c2a081dd012200441458c8a8a8305cc2a04bcb802201dc17f812520160ba43b9845896af0dac17f819f05162d5c50547c9911a0ce42cd87c8962f05d45af43b5962e004403b8305179600b466483b50d4e116476d86bb0ede338c6e38d5d03b9332635384d90522339c24649b782ea26da5ecc28d00212f2e58b807700220c141da81071646212c01686ab1796139409285690ce61ff40ba87970282245c50b4bcb962e0ed40088b2300ee067c0168107060a2f642248bca97b3067c0ee828b01ca0aac02f8cc904fd0ed66b880770d5600b4008830517b204947178143076a021c4bf89db1ba50ed60cb8b1717fe01dc0168011060a0a141da80a7099a342c3b784589c5f252c1358dd297b3134c5ec8e629ba7116476d849d0d761dbc42d4cc9999225fa6e0c233019a08e26b8cb1703ba024403b86ab005a0044269819f0516123402f8e9c9993253c7594c8b802201dc0cf802900be134c04246138c260722618cc5519912f2e731836905162d5e77d8b56962f01dc0b981250022066c18284590d761dbc01686ab1ca604ea453c173024a2d7419b899107ce3c1c000816c914322247174757899a0a1405345b7823a23da265ca2d014d0cee3c987f507c90c3e1588ca71b5e0b3c15d424780be31aa09cc6e900da132a01cc8a70be62282008cc31002201dc22c8e091db6127435d868d0b3200e41878139048e19dc0838569099a39c418988670f3615dc30a8bca848f1664446807709a239c418988670b6d04e618780391c121a5434684590d7600444468edb093a0cec03281391916091a187c0391db612742cc8e090d1a116435d8011111a30c403b830f197e2c8c1c78e71062616de3cd8577103a163c25385e50bd618544548dc0871f1a5434684cd09a616da187c0391c121a3476d849d08b230c40088077071e041c187831310c21e6c2bb8a6b0ba2163c2708568861f00e403b8011186211647048edb093a0e3c08385990d760c3c58b8e70871f166434686bb111a1d2c187831310c21e6c2bb8a6b0ba2163c253864b071e374a01ccedb093a1664704868d08b21aec618801100ee1d5c72d8d711cda315401c831310ce1e6c2bb8a6b103a163c27185688073223403b8e71099a15a4321867102fa00e2736c59900ee1344738831310ce1e6c2bb8a6b103a163c253864d0c2a36e26b8cd710eaf3b6c24e85991c121a5434684590d7630c400880771cb632fc3ab811d0e4e13342738e7106261e6c2bb8bcb8b1e20723abc077197e1a54346802d03322f2c3ac82b100be1c8473682850ead2f2e03b81990b32134c73883130f3615dc535881d094e19342c78619179539c603b802d0d561dbc24689b104d6280a72dcedb093a166422c8011111a01dc0e88173067205ac1588f2f134635d2618cc3108b1255e4ab848a807f00bc01f4e438b3215e248fcf69123d1196232840a9b8b19cc11c4d7189b201dc0168011033215f2232c4650e750c7618e87b09a2318cc4524c6b805a39c2618c01106661dcc35d8077024e3b6c24e888d0b321f3c50d8f09185b0db43d24c298c8222925a5c6850df126de33a82389273221c3fd87c8905309ac4e747a58ee60ccc17546078dbe1da22e9c88906771d1419d44778b42087410b80eb08ed168672c89708b0b1d0c3a286e48afb0ac402f828f0bcd146677e80848a2b184c33d437b86f60be2234c915141110e60d487a486b3017c147870c86770ac46b84247867216644468745061228044ed8a030f9a1f144db87730b42161209cc74708b2004419c8edb093a166470486c10d8e223403b8761048e168445381391c02375c28c8b02861f22343e28a2113d60c26158847282731d2c0088339111a01dc08287691abe38046eb834f0a2a11a41ac835d1c3636bc6888b91045204e4414424782ea192c19d87cc826b09ac4a54101851e254a01cc7f9087100460088039018b0774048cedb1b8d00e601c801100ca0c3c121807708b2382476d849d0d761a5c34c86c70d82031475c80e303c610c421b82b7085605cc01686a901220404123829b026a004c04c82f907c21dcc19b82a185f6054a09ac0230afa04d4179830900b209da123c3e307be28b44a580b50ede1dcc18941018d5201dc42388670ede02d46188a0f0ce21fe461440918e8e1d940488a6b1ee5031622c86bb002200e4187824300ee31543a3802d0d521344048848d13621e1c05a89f50ede1dcc37c831306ea0a141ef40918d52211c4338e430ede30b2044c4e50eb2115201cc011023a0c3c65f8065048601dc7048edb093a1a3434a86970d321c9c15084e709be00e475c80e303ca078c215860307c615f404d80d88073024404a86070045004600884d90d5231ac0ee80770052017c147848d136226ec77d893904fe2d2c0404011861e31ac591830f00be32fc63581dd00ee00a412184d30112004468382ab01d604044a98039050a091c57283df032e0d9403f8efd050502262698077024a382434a830f197e1a5c1508edb093a1b0436386990d1a116402f8c6b03ba00a412185d3032e396c07580c501d202241428081125e24cc77d894f0f0e0a04246836517061aac6e240898e4e18540444e5b98d60774187824300ee29ac11a40c58556)) (q (ReplayFast.packedGroup 6 0x206e092813b178205a22dcc911129511a603180bc854b004427b803d00ee049415280f1036e004403b8125007a13dc15280eb08d2022c1428e3c88d3004401e8077024a11a40088ac70b711ede0ed801100ee00a407784d502030acc08045b1801a260a0edc01100c601dc00881db005a00f40928919122225fc4a58011056601dc016812504fe223c1cf83990285127603182a483b701dc016801109ee00f4092881b0f6e04742d880f108ba06dc67a80a709be139c045849d045e07840ed85770c051ede00880ef0f6d206e03b802d002213dc01e812501d616c603185b08f6f004402e8077005a13dc01e81250b6115f60928eec876b0bec181837503d90a9605e8919127d040e17d891a8023004415280770206067c0cd8bff00ca0ed2152c01100ee040c0cf819b0189084e016812502ea04f2081c10300ca0a941098c5507690e1e1c388a0876b024400884591db6223419c8eb9051a0da404382b1039a0e5e7678de684270a940818065042602442688edb1d720734048874700220a34158839708b1084e152810300222ffc2238212854b040c15283b509a202421dac1030afa0a9662a806501220ed4008807708b2382476d8ce519c61a5c75c82b703ba078c215843110360be41798013062e0a943db481b85fe1dcc45347b798aa24b44cd861d039115f6048810300ca01dc3a386a90afa1be44f889f51f523bec4a78edb093a166437d80e31d720aac4da800704fd1bee016865517fd15f65ec80908a971034205832f06ca0be2081c07701220e9c08144ff824a0bfc2a543a78052071626c857c825b3bec73141038122040c26c805f00ee04941d3801101220a4401483b51a3602141b2836b08b23b6c49789330ef6338c7d48efb129e09fc15580e51796077417d84fe8207017c03b812501220e9c008829100520ed40758107021201f40e282a9125e2e8c5d08efb122204b4505803b1c121b1c3608102872f2234239833913fe282447c89a70df610341cb840e8a831dcc5ae447781d603cc71d43a781221354008829100ee00a402f8085126e27e407cc7471329024607c83b5002201dc3db8091032e067c0cd806518aa1394591856b01461d0c0078d0701c607340ee82ab0892222417b846481231edc07c801101220ac41b483a718aa13942b587430eba1d64224888908ca07340e880e51b8e010e02182ba874f0ac403b80290516017c731821d1306133449b807d01d615ac3a1875911121642048c3a703ba024407c83a7020e077407282ab00ee00b459187b700220a2c02f827f13063b3c49b89ff010a116426688851d0615aa1d3c0f900220e9c22787591862017c008828b074e113c03b80f9076a11647048edb0d8e1b04144847719c6040a1d3c07702e6049407c83a700ca3154272802d0ad2190c03b8edb1d7216840e68216874f01dc00883b5024a05cc014828b00be2d5c3bd854106ca071407c84591c123b6c36386c119c6040c23b8885074d150614085199cb225fa23bc0771792218c74d8dd91ce50e9e76d83a708ee339400e82f9083610d45e24477883e10dc5e243a79d72039400e82f9086610645e241038ef6017c01480eb0206042403e8c01125e3ea477d828104fe0d941558bca826b066c0b98a6c81f303e423b82b100ca01dc01680110a3215042238bff026a206c4a5413580221124223844500ee04941da8135032e0e9c4db8140826b01dc09a896f85f63aca40dc01106d201dc0928fa91df63b6c1418eb908b2127400381cd067238722a0cedb01f200441b4847700ee15040cd8bff0a321edc1588065076a038c75c81cd103625bc186801106d21edc22c8e090d8e223419c82bb069e11941658d210a622b2a4b7c8630d6201dc6ad879b111a0ce440e81750b3639d22a0c0f908ee084c0328ce701f200441b483b50a321edc1588077005a206c09a82fb0a823aca40dc8890e9611923dbc6b91c1115064a5804d080a0ce422c451980220d9c5a68458842701dc01680eb17fe05cc0e882131cee25c223bc0f900ee00b400884d3033e087209ac86300ee04943588d5b0f361fd440e81750f9204d409e421d9cc6017c145851881f3004403b85410f6e087422280f9032e066c0ee8e2281f315043db80c5043a15043db8065076a01dc092802d002205cc2278b31027a252c7d48efb1db6206c23b8e09093a1b1c3608599136a001c07c828288ef0044227806501d211dc15583ab04f9206e008844f00ee01941da8393072e11dc704849d0d8e1b042cc89b5000e09fc07cc2ab01c603f407c8c0088ef0ed4431807702e601940748eb905720b3407c8c010eaa2d9c5bd8517171d08762a087b7002201dc062819b1db6322c17d8077024a00b40b9813b129a25bc2a087b700ca0ed423b821d039a085c10980eb0a5e1474071841f1b1d08760328eb901d203ac07e80f90572087460086430c9a19443aa881b121e108401a447780ee04940168173076a11dc4314c8b8a821edc03283b5002201dc062819b024a05cc5988651191625344b7821d042e03ac673c1cd1db63ae2645c02d0ca92cc601686b110c604f43cd894d0fea20744e884a7166111de32884768f6f0ed43bd8077024a00b400884d3033e0a2c02f8085125e24cc7d48efb1222253c13f82810076382424e86c10d8e0aac1b2859917960bec18683170276) (q (ReplayFast.packedGroup 6 0x1a8c3538b510d42273461086e903810eb631285be862b35143848d5909ee16fc4b48737019a321a151cd7f16f20bd418a855d16ea37ec6cd817910a20eb41d5875b17a631c415181b081a703dc05687d50fb61f4c37185db0c42125c01087f5094a115c5bc82f90992034c2aec4f7159a2edc4bf851b93a61702069cd451bfa37dc67e81570e62064c6138cbb0c7610ac0f880d288af03dc05687d50042115c264cb75170a1cbc5c5445786aa03dc05687d50bb61fd425281790ee217044e789d12016272c22b8d0306022ca43c88cdb1461115e3b886a714661e342388a3086ab1b8c32c85da81ef02b42ed862f077e02b431785db0af603da162c77102520ba4594855c81ef19bc05680f70bb5088667e82f91b7a064c42184c90c05078628a8220815b00842ed86e30c4a02b42ed86e3097a09bc139804109462d0c346869508ea20b447a890111d623f40f08aeb16e635346f98d991bea20c41aa820f058a223422b89ad12f21ea442983a919fd078627b81e10c1e146c6d08e1115ea2dfc107888d03ba3ae46e3806d09d5146e28f872f15ed078638f874715ea144c6ee40ad815a00842ed8af30c961934371851b1be223a447f8df5097a00845b9804100ae2d0c5758239046e22340ee81e101de05d4573451b8bb61b8c299862515d502b66b88af30a3614742ed864b0c9a010402b8b4315ea13dc47488ff015a223457b4af3804237bc6b880571aba2bcc28f8e069ae31b8c25e85da9abb00846f78b7d0bb61b8c25e804100ae2d0c57984f70d9e23fc4748d9f1c1a083c44680ac90ef187c43b4d4d8e8e1d946f84d218e860c22498c197033624c20c5c18b0c7e07c2685c5990b362d0a67ac1d5007a21640b4817519f9339e6178c230a42307a347c2af0d1d0c1e1578063060e1002234c2b308d1322e19b87730f95320662a8eb898631b1420a4bd9867e225c40a845e97971b0c5e4cedb094524560948914973b220c03785f519dd02460ed82c301211b3e37086ce969b017c01584a5166225fc05b4b318f0e40a424586871d492c8e73789b11df61dd402f888105020c8c1b28c6916f21c62440ca0b17390b0e161825f057d1b9602e8eaa895300440ed81d5007a0e6c15a84a912ba1c1c77444a98022076c0ea803d07360ad42548cd11dd215a677a8a07167512a6008803d00ee04940ba84a8873700440ed82b500ee13dc2b486850d721aec24f849b19a200ec2cc812503aa0e6c5e28063023a20045a64569966201dc016801109ee076c15a8125007a07541cd8cd106721b945e48e9313463cbc2a986730ad2159c27246e583b62cc41cd8cd1111a00440ea84f70dca13940888881038e111c1d7803918311b96075801103b6075401e8077024a0ad402e8b2301710e6e00881db03aa00f403b8125005a13dc15a817504b215ac5e2816902221b944ac8f2f089222244a689a30816084c1cd8140966300440318077005a13dc0ed82b5024a00f40ea8b3109ca04745ec8cd117961664671849b001e005c34a80a5143203ac355876f19012f66008803d00ee0494016817504b220040b480a712b225345164b318022076c0ea803d00ee0494031802d09ee0ad45e28cd1022e27fc49e8b3101712f2e19c81710d2625725e2c011007a01dc092802d02ea09640b4895d00ba1a4a5e0c75d05b92e8e093802d06061dc473e4ba18ee220aa5bdc8830e712d9e03182b3051a09fa5aec11d0c8d1b963ac86e496af3bec265c05d05663fc20edc1db099600440318077002200b401e81250b4517363548acb050a05d4354802d024a252c4f885cd04252d36016803d169704944888acb805a252c4d88213091a065c529c4cd014d168e159828d1c7915ae0cd8a871782084a0edc01100c6076a17ec02d0919076e00882fd0566132c3548077005a076c01e812512222464349800d129626c449f897f12ba38ac45b856b19a21aec4bb876d0ede1dcc18982f3065e154c22e81b71b8915ae3548077005a0044516848d04b21334543856b0ad2029c4be82d50cee168c3b144cb85fa076c00884cb00c6139400882b300ee00b401e8125122224644a5896d127e25fc715856b0ad21d643218a530ce6066c0b981cf089e085a529c02d024a05d410981410736223a265c01100c60bf408e81db09ca00441598077005a00f409289111232252c49f8e2b09950bf60088077024a00f4016856705f922fe5ed88be914f1b1c600456780ba16c426742fd914e076c5298acb0ce611740088cd10d76017401e8077024a0acc1b7893312fe280445b827f050a2cc45a584cd11020bf42b34b4b805a01fc0cb83e303da211c43082fb0ede342a598c6bb002203ac6a68bc905fb1d0c17e4acb802201dc02e803d024a2b2c6f18b2386de24fa565c2b30021294e008807700ba00b401e812514a6244422e894b1d35294e0ba805d005a00f409282b306de24444bf894b116e09fc1098141050a065c52944a982d209662cc859b04b106a60d484a894bb073c52e48a780220acc031803d00ee0494014828f1c79133e02e82b31f0d0a9635d8773099d076e0ed82a500221ede159828d114d0a9603b802d03b600443db82b30022018c1524a6d81de04024dac0811f1e1be24b8c2fb060a390248dcb4b0e79229e3a384f700c609fc77d8ecf13e227fc39e868509a21be22cfc59f0c05) (ReplayFast.packedGroup 6 0x252c4a886d1064a402c32984570e860fd42668097013a123401180590d0e048c0a28c0088af1aec29d853d0e72120c4bb87c10f6a05cc5c043f189e600b40788509075a137c26286b110c60acc50c872703360a14031827f1cee25fa10dc1db09e600b407984d3124e086c1d6853b10c61d0c1fa84550d2a0a146ea82b312a5086e4e08b41048d086620d8906823f1d1c2688643108e238c47d836116de083c6cb40ab8ce202ac27984f70233175c00840ab8ce2086426886a90232129433a86670c861d1c055888d023e2eec03b8a0713fe28a447c83ad0df203ac07980f1050a00cc032850509d20292055c0ab103a197433886750eea0c2c48986c319a21fa40e98509176623bc25f8c22823f1344354802d091a26c44d9832513820eb4078811e8433046425280ab0cea190c35888630b1200b453582190662207410d42198cea02ac40e86b110c619c42c4865d0c86086410dc79b06260bec223819b03a205cc7598495042d086643186b1103a08643ba8b430d861b5c3d88047138908663588589024e12a43b982190f620bec173898f13d62cea10cc88d0d2e1ddc6ea88a903a205cc5d98b2482973c244d08408823302ac2c486710cea190c10c80f1023213440a58a6e823319d410c81d30ce203c4055864310c6175c15a811901823d9c4b6817304350866185888d01560fc4431802d0ce219d432185d714d6086459d8a010f0e121c266845714320fd4223890311de365222bc6951ba90866269898904310fc6338864309a229bc4d989c10e8e14d210cc0f309a614da055c3f10156115a0c6c0330d4e1bd437c8851050a33c4050411f861622345dd40ab87e206342eb865d0ce219d432180f103a60ad40608f6712da086410d80ab056a030452f893c81570ad40608f67137e24fc3c380ab02e60bbc45840ab9e46065c078819b033a02ac5bc80330a1201a425f80230f02028c1d680410532047a1fcc03d10b10bbe355802b05dd0fc62eb83f10ce106362eb8671031a0fc627984f70021063633a84470ce211a44238cbf0d4e0634268802d091a0f363c389f51cbd06362648675088e11a465f88e50bae19c43338643015627b42238cf10066211c268818d04120d820c6c44717a20fe41f88b9b177206341e68780899319d42238469197e211c338867501e6190c1b0ce5f06c20eb223ac285060d11a62eb811908af0ecc185443d8e3e1c9c3a18285056234ba1f9c6bb10b50c2e4898bca823319d4338864301e20ad40608f67137e0c2c08c874709aa14ea08cc119056a074c07884a917660b0c54d430b8ce219d415a80c11ece26fc0788643075a197433884a91c7e0c2a1d6c74709a214ea185c6710cea0ad40608da3141224fc79784470cba12a408e850908aa131c3a188070e7e0fcc2a9423f96f20c2c38c423d8fda34b469487bb1a4508765c78b6f165a1bcc22a40d381a62e142878b7681a7149c7bb40ad8bb602b4069821d0c5e0efc11e421d9ae209bc11f80d30bb605d401086e3075a192c10e876917090eb606985db047a02b21aac02d130a121a11ec5770fc2164c2f2823c847f08fc2ed4273839a07546e1423f8dc6189210eca8f0a3e2dd20d5c4710469043e14784d51a35034e11f81ab0dc6176c05684bd04e6015c06989e51836134c015863b0c5e08c44ce810f032e087466d42a385f6150418c426989e217a427640d38bb606ac269802b01a61fd425282c5101108fe0d585db0c9a1fd4252802b09a60a8a0d5c6e30bb612f402b85db04d219340568497004206ac31d862f02f2313458e41ab815a176c02b826901a61b8c31084970042129432687f502f208fc4ea89d90ca625cc1aa819719e206ac28a8a8f16ea03c428980651d72038c5b681cd03d610ac04f821716a60e4c59543558aee29a42d4801d08a620240518d35099a01145478b750912147c354871717090c562f285f109d109a637185db097a1b8c2ed862101a606c4534801d015a15dc13487f5094a015c11880a30c7613342d48809008a0b1632582a38b82243424342698362034c37185db0c4202b43178577097a29a400e85a91012015c69a80a2847b16a4404423b80be2edc05b843d08820d941558282844313dc0dac0631dee0a0a0c9c2b509ee2fc2087c47117c208d207bc277053a0c7c12440d38bb611d437185db015a1fd43ea80f706aa2054069864d036a064c11e823b044211c42df805704ee0b6c08282d3059a043c68182b3051e2932110c2a31e4506d63268621092e129435181b5054633f402d822112fe260c3c38ef515e23e642458acd0a1e14a400084688443287c440888f159906d623883ac832703dc2ed80d30c9a0d543fa86e3015a1f643e986a10fb6188424b84bd00ae169c2d2826905462de417c8cfd0442210c0c981b50712278a151c6ab0ee204a4180875281a70d5440a80f7015a1f543ec87db0fa6176c01087f5094a034c47988ff05460c54380845709ee13245c482c51aad13262ae885109921c1438886a08abb2d6469282c582f20cc416244c9875631d46278b2b07e605e41624457860237ec6cd8d01075618ac63842c5860230940ee898105890c5625287f50bb602b401086e30fa61f6c3ec87d501ee0d5406988f311fe0a8c0948771062a0cc41d68179047e29245ba8b8b139e13dc39b87351df6402c6b985a5016a)))) (q (q (ReplayFast.packedGroup 6 0x212443c8c35160207e45c741f383120b2c38881f30579093e348871f0e4620dc43a83d683e707240c482cb03ce106421084d70a4e19cc004826504c2093c240835f03e61a4438f83d70e4507ce0048189059619cc1308481049e09940e481e70832108426b85270e2207cc22f88850fee2c1461c80ed03ee04745f183d908a90d7e388867300121a6c0f9845f110a1fdc0e78c3883e700242ea88271e5507260c482cb03ce135c29387110ce600240e486b1057a0984240886100a60fd41e8869b0bb21ec20e4c1e703120b2c20c842100121d140f385270e2219cc15e824f039e30dc44287751c9906260f385270e2219cc00482b303121d1455e8bf703f22cda0c4c7110566110c0f385270ce600240c481c9083a07cc442880d039e2fdc45a8bf883e7073c5fe41c98d621c4403182b303ce135c29386650cb619cc0e481f304fe0a1402984550e460dac42e869b0dd201cc17c41f38e2219cc4c18ef5039e1c4403182b303ce12bc0ed803d09e6030a0e4c2b3039e2fa20c4c1e709ae149c38886650ce600241b2841113163bec4cc81890786014a0c4c6b103120fd422a869b03e60d7c41087b083130d94222884710ba1eec41883bb0516029c0c481c907162c1a418c197033a029a3ddc445050a0eec0cd858888871c4415981e70a4e1c4433286730012073c22144d78aaa150c0ed4443953603b45fb874509ca1eec41880a707b221d441a883b0dce20dc5fe844317d2135c1b583429063047443a81f3106a20ec1ad84428f772fec22a884b0239149e2af854f03b5079e38886650cb619cc00482b503a620c43dd8039114a21042fc85fd0c021df40f38843075e149c5f4837d86da16541be484383ce074c22582b510851eee00486730f761c42418c0090ce61c4441887bb838e1eea418c5890e2219cc0e9800908960ad432d88a50c02079c418884385862faa418c1d3056a149c3ecc173161d1eee0e9888908960ad460c8bfd0a4f149c165826105811d3e1b683128e4b1c943a747a982e62dba3c8c88100be16c23bbc5610aa200423a9c5550a8600421eac55f0a9e00421e3c3d5078e1c621bdc13106f51d4642088a48e6f0bec182830315c51cd6227884b07751c462eb87098a020042380c6b10c0621bc373871e8de7129400846e380be1a660148125022d19d630784ee8cb318c432c446183ba1184117403f97fe00fa338cb7902a119be279801082970ccc443814b0f49199e8008b2e8cbb1e0411480a48cb3183433f463b8ede26e22aec02d0ab918ae2b0855100ed1896094833702e11886355878c85df0bbc2c44609805a018c349418f831e07c210ac1cf02e603b410a460580ba03bc26a8751136917c64918a3e8abb1aac2454537805a0032295cbe7204a35d216fc32f05bd08560cc82148a4f0b2c23f450d82520dba278c80d14a113b61428063023a0abc1b48a2a83530ddc0d444c9936212560318910876b0754791836d080224f476787d084371664055c94102d10276016811e8013027405586710cea1aac10d8009048e24bc22b8469076a0dac18082a50616244c5a182b3007603c411043b5876a1aec56680f109ee2972234c0f309a600ac02f819d00fd115e3b78771076b244c30443ad82522782004c21b013a1aac05586710cea190c1da800500120eb427981db094a115c24543ad8d560eb4269845709190eb612186ab19e2091c4d889bf023e12341d684cd00ca201a1dac21b013a19c433a83b50002000c015846889071dc41ba44698436027405586710cea190c23484f30bae076a234ccf10486091c23489bf0d760eb4185446999e2090c3558247137e27c41d6830b159a1dbc345882b131e25fc4f0828512be13443a386f8875b03c415981b5075a0d9465f88ec88af091c4d843b58d56091c4d8811f0916123429284cd0a1a134c40380650566115a123c38f01e213dc123421b813a1aac05586710cea00b410d84d10e8e047c4dd8787122e27d41f886f904860a1409281730caa05040cb83b488af00f424e43f183361952123cf6705660fc20a2c145071e252a0a2c02d028a090c1c7892f048e04740928173145a0ed40a0438f8616096e3558604843700b404e86ab0156197433886750cce175c740859503b617dc284830b1baa1dbc35d825b005a1aac05a894b028a32fc1c74145860a066c759409d815619c433a86670c8620742eb8e810b12076c279821b013a26fc4e1900b1ece1e1c4a78145056603c41f8c1cf017d0516016811f10c63b6c0a284a10d6200b434b838f0f62066c4b74145805a047c43186b1091a375434b87b105f63acc0cb819b0486047418981271841047e35484d10919027632186670cea19c405585d71d02162410d81db09e600b440e865d07e2027435484d10e8e0eb4285848d1baa03ac08f89bb0f0e1a3434b891713ea1ec437c82fb050a27a4759409d8c86199c33a86710156175c7408589043619740ed83f100ca15fc40e8863013a218c35881db09e600b440e830b1db6375428286970f620bec0a28eb30406066c0a081270625051635d80eb12962544192900b0ca6051406f82ab0e7a14c42958486828b078c301854105d9027635881db09e6375434a809d0e421c9c3a184cd0a75027608e819b05321ac403281db09e600b41858edb1baa1a5434b86990d8e1b043d882fb1d66) (q (ReplayFast.packedGroup 6 0x27e0fd822d03922ffc01f80a7034e019432e807b03fe002408c8021041e093c76d86690c621414740857f1baa255438086c7034100fe004807b03f6083c08c84f3049e188c1928a3b13fe3b3c0ff86b103920084116803f17fe18c4442874b0c86137c76d8e810afe375434a86c70d82027c0d08721108e21bc46d81d9034e111411741a1910a01943b4835f0341027e5ff8285013e047443f808708c10d860e48edb03fe093c35880090232008410788850d7612840a685990ee604a419b836b1c710d7e13682cf03ba00e419c82b1069e3232127c1fb039208b45ff866900120464279820f00f61d2c26886a9131a27fc28288f909d2397c37c884d050a191a116c00900f6196408c420d8d2e2f220ffce81041e00240fd807b0e96190c10686ab0ede1fdc44286bb03fe211c4258849023a096c5078a3b0f26237417d844508962b941ef819719e22e8c1ba41ff8ede1fdc2f881fe841b002403d874b0392083c16386ab0ede1fdc44281fb00ca19a432f8bff041a13cc01085051baa08b43468695049e00b42ae848d0a4a1334581889f106a027438f42c784b626c2127cbff0d5601942f0803303622b3427480a1066e0b1c08e422d9db6375436081a1045a0772106c1fb03922ffc032800900f61d2c00885dd041a0854167823d9db6038a106c885041a389401c81dc842b1b843b4420f83920c2a106ce0f171a056461941fb9d0207242eb80110a0a3b6c185807b17ca134c31884f303f600243a586431baa1a3434a86c10c46281c4ff8325145223e451d853b01e619a410687610ed20b54158872703ba211c0d081ff00d6217434e420d910a134c3a58de9113e20d44ca864507e90816269874b11c214d2101c127185907fe44287f711a907ee02f81fb04fe0a2c14782850392002403d874b06161aec442873b140e27fc5148119004213cc0e4830b0d76002403d874b0c86134c29d80f30cd2249c0ff86ab0ede3c420ffc1c91db61ac443086db0e4d04660e4811883f707240738a0903f613cc08c41fb8392002403d86230615079e3188508839301ec0e484d100121d8435485d70e96190c15980630f6e079c01e81f90586076c31885090bd212fc33f81b708ba365c0fd80eb014e0a147c041fb89ee1d2c1b088b3039507e626884f7196e083465e41e78d5200ac1478604839301ec27b80090e96190c1598063039203bc269853b137e3d9c01e80bc83930acc03181f904fe0a144c580090bae01ec25486310a1217a433f84c7097e13142fb85fd0cba00cc0e485951431072614282b303ce0dac1c981c90b2a1ac40a686d30d861e9c442889f194d07e603182b30012175c03d84a90c62142426384bf09ee1d2c4bf898301ce40a450489630e7e1cf431188830d72244c68a803d09e204a42868537001a3ce440341e78e46115443a86b083930b3c3b48265057906263a58e010c92330a0aec1250a6d01ee25781e701b6135c29387110cca196c33981db02ba01ec0fc81890392047422a80a70e460f740d786e90b3d07e603d815d03ce036c26b87110ce600f40fc811d014e018c0cb8cf1005a04942dc865483f31c4401e869102ba079c0ed84f30ce6190c02e8ad1127e3d9c286896d042a228a0e4c1db0312047439186950942003c00b80a4831313cc02e80ed005606243918285056609fc4c181cf12850626279869b056600f424e81250252228a03dc0090e8a079c06d807b0a4e1c4432d867300121764740818903922a440fd8205154a12b454c41c9841e07fc1598b1f166e2e3421b88b91721062656d8b5b03f20acc6098ca1086e10c46d788850fd905760f380db00f6149c33286730012113c0c4815d0e8a21346d6887910fa18045ad82031786184c2c4415d83ce076c279815d03921c4415981e70ce6176474087ed068600f40e7836b00c607ce473898a83930574388867303120acc004844f03ce036c03d8885194e17647408b5f1b66369c0fc87bf183210c411e415d8e22079c26b85270cca196c004815d0d76227c2fc85fd0c0220d438084550d561dbc67d415d82ba1c4433981890566002422781e701b601ec332889b039e2c545f5820302e610cc2168b990b123c0c684884b10ea0c04676415d8e2219cc1598009089e079c06d807b086a10dc6418e811666057464e41898ce6002422781e701b601ec293866515b617645458add116a23045708adf106a21d40c3c1730b11036e2b0855103b501ee388867300f603b40f9407b801219cc38881e70a4e135c0c4841f0846072403d81b30cca0acc06d86970d361a441278775029a22141b58c9881b71c440e482b3001219cc0f3852709ae062420f842300f606cc20d86650cb6061c4428c9906d6036c17c4187883e06cc0f486010bf617fc45f818713e60dac0cd8ba483e70024339871103ce149c26b8189083e108c0e4807b0366196c1598ab315860dac44288bf03d101ee0f9835f07b20f5c05380ed0566029c54b8aa900f62ada1afc455023a0acc0768ac1115e2b0a0f9c1f308aa047415980ed157907ce1ec83d7014e03b45748a9900f62ac20e4c711056600243a281e70312107c29387110cb619cc55e8b37040612b45d4418983ce135c29387110ce600240c482ab084210640e481f30d4e21243a2835f00c60d643868285014e33c41ec83d31c4e343c442873686bf) (ReplayFast.packedGroup 6 0x560d1802100ae3b6c00a841d028e0b54071806500da135423b828f056230fc62086750a3a310a00acedb0346008402b84a50e8e0054294864d0a3a376c30a86a904d213a424280650bee26c4525858f1f5202b401981d70b7a37fa00acedb0042015c3a380551bee078426a8ddb002a19d42618eb883c3008402b811909a2005202ac74700aa07840f2c179170907860108edb00ae079403280e30346015428987471bc2078407c81df03ba292c0568e17048a36a411e8573118a11340b28e18848b07745c28175159a0cc42b28d52847b1d1c6f084a51b5211244878847079a08720f2c1a300aa144c3a382691bc1078676d802100ae1d1c08c8eb901ca03cc036828f09de31cc30e82c9054e08d4154825d0576117202ac1a30a263b6c0108057094a005408c8eb901ca016c155828f04fe25fc3c38e6e802b3b6c0d180f90042015c25287470c6a078435481e500ca038c15582070c1e0c9c27481dd098208744d88787064a27d423986f90eea0a14050801500aa0b8210ec6a914de01142444207814e028c1428e8914861be20f2c6a90e8e09a47378bcf0f0e01d467541a380ae1d1c0d1821d09ee079426884a515d214fc4e18787152205d4022811e83cb3b6c0108057083a051c16a80e501c6019426a8207051e07740f28aad064e2aba10ec02100ae1d1c3668aee8347008402b8747043a13dc0d1421d8042015c3a38edb043a019452580e3015a051c57f85bd15210876326802100ae1d1c10e8147040e38ea10ec4d504d22ba2103c057083a051c16a828f05622aa20ebceb919fa07340ee833102d5068e5778147031b0acc55c4147859e107207cc6a7094a134470584d100ae12943a38e5f028e13dc07c8065031a00b453789b1137626cc48b89d104b612945e5830b0b3215f43c58222828f1d1c4ca8147083a0b3c136826705b21b3472f8851108e13440108057094a1d1c0d1818d14de26c44d98efb138214e411e86a70e8e1be414280f1036e33dc1f183291351068e00b8065013e2b1c35d8f1513fd051e35384d10e8e1be41428e5f109e21444238a2f0042015c5778ddb04d2075c07881b708e22f5467b83e31b3a081c0c681a3177a130c4b384e9135a051c12b42078b26176c004890e83af00843a384d11bb609a402b84a51db60194071818d055629bc4d8832514c21cf435c8bc8830b002440e8df70ae608445bb40bf908e00246fb80bf02421944465845d1b390486004881d03ad02fe423800907560e844268d9d1af6207420b890480af015c27b818501d612943a3802100c60acc65e82cd057a092c10384d10a7226fc7b380bf02c202f2066c5cf1791015e02b84cd01d612943a3812117fe03345008a070f0e28a429f864d0125033610e82b102422ffc02b81850e8e11cc6b9830b03a20c9c3268c2f019a333210ec121043a270c3c382451db600845ff864d13a6129452581790b850916252809394de024a10ec12117fe015c266818501d612943a3853f0c86193432880930d5229bc4d88787048e27d440e8e5f0df2211c14681d78486243a0c2c2db083906062798edb01d1048613480578e8e048426a805705a60b6c2114121894a1d1c07e8bff083a1344090864d0f52024e1858acd066e04a404941218e8e134435480eb094a14fc6f089c1001223e472f86f9108e0a140bc821c80af03ac26a828f00ae0aac015895280af135420e874700ae04841478c6d0042376c27a8cb70876077461182ad05520a9c22e82451b2e33e41a9845113561e640eb8185030235dc1e58bce88771d1c1588cb6886b1f9c5e54423851e31b2103c747040e0b4c16d8c5108460a3c07e442389ee00846a3420780ae1d1c20e80211a8e13dc21181210de2025418a8bb5064e354c1038b46864f0c9c00444238e8e04145ff841d09aa09a469f441d8dc21d9220dc4f700a11066358831315390fd626986a90e8e0a4437c43d78e5202e2104c20915b22b6c4638ade8413082446988cb1601082657c88c915f507de57e88d31605060e33d8008828f17ac2f6838c80a30ad47a380be8063014402b81791a16051c018857b0c6a18bc5858a8d03ee2c6a018c147094a0144685864d02f2170c4e78fa9015a015c0188ac5161a2df407880f3041207dc2bb806501462d6458e816b19fa0cbc19b833108761b0c3ba842308bd051e0bc805100ae00c4326814707ae2b1452480f101e6060a1ebcd0b02f214541eb862f01e22a321ebcd0b02f2145431886350c5e31240798a8c87870c8c572439b814215643c043938082027a1c2c02b19910e0e03b856d094a133423d423f97b634241a2823e86c32f6c38c42e185c212f21afc3830c020e12127c077094a0a343d08b22845f39bc3648dbe845b0d9480e8374841f2de43bd83190e3107fe43383e083f7166c19c893883b3005c68541c9899a13942538045090d0686016869282333b6c624409f92262d0a03dc4f3073500fe35d888d056a1d02004c00900f607240fd806503fe083c08c84f30c6208b43348bff049e188c4ff8ecf007e3b6c5ae809f050a0a6404381dd01be0aac13e836b1e4614140d0879d004604cc03987010dce1da43608360834307fc0fd822d03922ffc127803f16ba027c004807b041e0464279862313fe3b3c14280651db6021c0ee80df055609f41b5877b0e66004c04c89ef05f1))) (q (ReplayFast.packedGroup 6 0xa142388be10785051e02b84a70d52134405585050e8e13a4134861d00ca00cc0bf80a1050a1be40a389f482ff015c25384d1015613cc3a380eb0a72270c0a3c7870439046e26880ab09e6015c3a386430d52129c0bf40f38156141c02b83bf00ae192c3a38761002a129c6e740d786261fc204bc0ab00ae00543a380970ec2192c04e8dcf01ae142431b818c81af015c325876101561d1c25f84d11bc10276318848f03cd025e02b8097094e02ac31881e70bd2060c26384bf0c8613cc3a386a909a2046c29a89c313821e1c47c8e890df20a1432e4097828e015c00a8097152a134425380f2812f051c06b80ab097e025c284863f030e068c54a809c83471bfc02b409d815618fc31e809d08820cbc1b2803d015613cc02b8cc512ba185c3db81b7072206120c3c0ab097e142431f863d0c6e051c06b80570b361b0c5448d1502521bfc54a87710c7e18f404e844106ca0cbc31c4147815600543a384d1028e142431b863f030e373460f815916c5061e05584d1028e14243a3805703ce18dc0c3818d9c0e16d45c2418780ae1d1c2dd85ad16fd061615981b4828f02ac02b80150e8e12fc2538dba81e70acc65440d785860ad4055874701ae075407c8bf681af0ad40558057002a035c44680cf094e32ca06bc761056a02ac02b801503aa035c24c80f301f318fc0f885ff0a1103ce5f98bed0b6616b45fc88fd17e9035e0ea82b501562d0c31b85090bfe12fc0f884d117dd03560ea8168819f18f445485fd0a1103062538a6e8157015c00a8259002213dc0ed8077007a05d409281d50155027631e863f087d025e25f8a650a11024e22e81b70469023e0ea8e3080af005402b81db01263342041ce7b1a31015e04186a9011e1aec02b809d0ede1a7a02bc057011e024c04b84f700120304192898d1776090c40e886700910306041802d017f13443548d188127015c04b84f70e8e0ad40ea803f111a0ce45048051134e03ac07780f1081a11140c2408f810600b426886a9011e024c68c408f813e0064489808309a21aa404b8015163200b400483e50fea20342469049128d020e26886a9012e002400a80bf013e244c1c9800f0032020c5f083e51a9605442c487f5109225ac17d808e817f015c04b80bf09a213dc3a380cf0182128c2cc86370a12131c06a8cfd12b6009453640d59b161aec01e86a90ee60a9409484911cf6018417d824313e23cb467b8171039e2f82067c0970d52134400780190082020c5f08151107e0bec15240c1812e1aec35480570d2e228c3b98574817f024c4f8805709a213dc00480150b1225ac05f80c1018f244c1f240c18d521aec01f876f10a902fe3fa88130d7600fc44683390ede1b5450040978f6e015a049c057056a13dc00a8747064a3d9c23989630182244c6a5408f92ea1e5a041c057001200543a380f1039e023c28485ff097e07a4041408f80ae03c400480150e8e18fc18a80839542374467340579db6023c02f80150022015c06880cf09e61d1c18580831329023e02b84d101d62ffc0478015002213cc3a386510a7626fc192898d0615023e06a805701fa005435480930562004406880cf017e13cc4f88325016a392c441808f0486035c21f848310cd023e02b80150022031c2688093056203cc05f84f313e20c94725828d012e0e3c18585070a0a207443288570ee61ed403984e91e4631bc0478022812f27c41c7830b103a1ed463c80971bd503ce00a80bf002213cc4f883251c96220c4fa894f17fe03f442380d704860c2c3b98acd03361bea06ac05701fa005435480930562004426880bf09e61d1c37c86f5050a0a34423824301ae220c44b8bbb1402035441540d7801224247b988230ec9035612184570ee60c4c1ba83de8127005400884d1017e13cc3a380f301262804354878710560c2c3b982fd1599015e00a801100ae0aac06b84d1002a0044282874709e6024c35480f313fe23e437c828d050a28043c380d5004a1232079c015002213cc3a3873d017f1aec1854093851e017c13f8efb01ce27c4504891a80af015c06f84d1017e1d1c35489950df20a1414680150022015c1858505012626c406a8025023d0356050899b038613a205fc05701be27c418580938d523ea419281cd002a004427986bb17762cec12d80b503ba1f043e1818702d5020e14784d513e227e41928efb126e26345dd8b3b0502220c1b2843f0486020c66d405780ca0a3c26a80150022035402d84f300121d1c015899513e227e41928efb126e09fc040808505620c2c0798197131a0e5200ac74700ae008405f84f71db6024c3c389f503460054049878713ea397c42386a909a21d1c37c89b1064a02fc27b830b0d7603e4155814708e6391c1468120812702fc27b8015094a39bc04940bf89a21aa42528e0b017e1aa42688747051a1be205fc18d017e397a0c6c4d10d52078205fc4d10d52008402b87470df202fc20e82d9028e063476d81a381c62654032418d802a008402b84a50e8e046c0c280f10319061600481b7047102fe00a800901f2008402b874715de37dc05f81851112230c7008dff0072203200ac0f9094a1d1c0d1801501de03c436686a909a2075c0fc81e11cbe1be4423828505860a34031845d036e33dc1f18323116e1b2453741e1894a382a0ebc2b30029015603182b304fe2d9c14281b70141) (q (ReplayFast.packedGroup 6 0x17f441a87270d62059427985090e7e2f2c1858a010b32192c25387fd0a35059603880f3114a20d409b8455009609c4300803904de041425484bd03e20c2a09bc27104de09b412f829d05a20b2413340f38072012c15886410c6618f40798105826e012a038c04b00e2190431e8105026f0b3c16d80e503aa064a082c0710c7a1904025824500720ac4079c2070e9633345fb8cbd0ca202c427b810480e3012c122874b0ea222942f585fd106a01c407982cd05960b2410484eb04aa0f8c0db8651089636a2079c04b0e960ac464a8ccd19a60da432888cb08da3282038c8a5107a013c01c82cf0e1e2e7436186a080971d74038800900960a5c0798633114a03642f584550cfa1d4c16181f681e701c40c3804b052e01c4004875d05622224138826d00a6068c41787fd01d631ec6f681e1012301e42258b5c809701c43ae888908920da404882cd05960b24161875308aa012c14580a701b235bc06ec83b0b55036631981648097012c0c18c5281230da403882b11112099c16882d7075e198c11588f7051630ec3a88c4480e31d74158888901220b2c16882d700e206ac6678c4519aa231c66c80d906d20a2c1348c9881b30b2c23683d904162eb2038c09105ae0b44165875d0562036423680dd01e601c41b681b5188503763a880dd0c8218f407280ed03a62a6a038c09101b211b401c82d705a20b2c3ae82b101e60db45ed81b5157604dc27084e500ea01c45d341b580722f6c32781b508aa138427281d700e30f4c38e871900e22de20ebcaa7177a06645d488c7175506d601c8bdb078e063600c809e81e7324c64a8ab3118e082c64b83d91749036604882d705a20b2c3ae82b106d2097461d828b01e5024644480d9012211241b48dab04ba35a2048c0d90eba0ac44448297031a0b0c0488dab1c362324710886103ae06d4185409185621d7406c8297031a0b0c280803905621d7406c8297031a04dc272805f005613842668091094a07e402788a503ce17e4355848913623bec05b8595176d07e6158875d01b20a5c0c682cd0c8208dc22581d11821063664f844b03ed04de14b875d0562222422a813707ba2294320863d0ada0424166811503a62fd206cc75d05620a9c06c8365031a00e442087510bea190431e838d03f215b408482cd022a074c2258bea83f30a5c3ae82b111121334272802b00be0a0c4bf8ecf0f0e26840fc844b03ee081e1618d7283f32f6c15882ad14fa0c4c355848c831b03641b282a7052e1d741588889035603ac06e805f050625fc0738787141204dc266802b091a1a14355873b10c2234c4638db4826f06ac075875d01550376272818c81b30a9c14b875d05622224138826d026e06ac07582dd058607e46d78d6f14e22334463836d1b6636d443883dd10c2209c5ed80dd01b2077c1088b5e81bb03ac60c8201046d036606e81390ade15b403984e501b21c641b98bbc83f30b0c44482b1035603ac3ae88d3119611346c48e2707de218461b81d701ba08f209bc2a7052e1d740fc8641026e112c10381f6826f1d74153829703f218f43208039055a0aa46b5836d17b61c645de813706250aa63ae82a7052e07e4320863d055a00e415888cd118e0aa415e836d191e30241668ad30402081a15ecbdb05f21c643eb83db1946305416681d104690ab61588019003a0ab40fb8beb03a603a2156c01d00320b341618eb88553305c6d88d6d07f61f5c69541f980720ac402788a503ce17ac2fc85fd107a20d41f181f905520b0c65088c7194907e622581f885530aa41be8d6a855323344638db10faa2f2a153c75d111211241b48267059a0b2416182a71ade35ac62988c7051635b42728b3d106a140c45242a78892222468f87511b5e012c463828b1b6a09a6272883b0b56029a133c36908920ac44448ca7191e097668f875084af002434185e50d0109561b4844904e209bc12b82550012091c25e84a71a3e359a12bc51d0a6614bc6ce80211b2509566d485310a3e36440108d9a848f34d400442458ece002211ec5db0add08762578cd0840f0b2c62541f98b2a2f820fbc11508da0b720f3c6b114f507866d982cb19ad06d6138826d104e1fdc0da41d784e209b43fe882f036b389470f8cd711a60b2c6d941ab83560b3416582cf03ee2b820d5cccf15860b6c16b8cd511a6329a0d1c27104da20bc3fe8b05059a335a0c6c455079e029a0c3c5430aaa12a20c1c8411a2103ce27280ab8ae200842b64057807a3b5200ac057094e005204bc2b904a9005626880ab012e097c1328765002a1d1c6dd84bf01e6183c27440f38156025c3638047094618dc12f82650eca00543a38dbb097e1424079417f8c96373a0a3c5a51795046e0db81aa812f025c08d80f3802a134405584f300ae1d1c35484a702fe31744d98787138227d429a85391cbe1be4326885101e6051c2f08be100ea2f1a079c057015613cc2688747094e05fc62e89b3138214d432680f30f0e27d472f885108e21aa437c8285108e26ec48b802d030e2b9417d857c82ff015c25386a909a202ac279874702fe03044d989c10a7203ac0c18065030e142c10341878306134402b84a70e8e02ac27980c11366270429a864d0d521e1c4fa89970df1060e02b874708d603020bfc057094e1aa400a84d101e61d1c0a38db90c9a178473786270f0e211c4fa86f907ea) (ReplayFast.packedGroup 6 0x139409c801100ca013c62a8bcb1ae6169408c81eb0c0217b43f08580813b013c2728b3d0012183404e8d730cf9027602784e5167a17845358bca809f013c04e830b002a03e419c8887009e0024025874b007235646af8769042a1b7c69c8d630a42230c6a187131ac903e607c888700960d3c132824b0e961da401c816481ff1a1c24540f984ea03fc1ae80f881ff09d4443804f0012012c07f874b0ed200e42268dae81ff09d41ad80f9910e012c3a587690072064a067c6b10eea2a72027c09d009e13cc325804b11121d2c0c380cf01f21b0c5e58d73030622942f5867901fe1ff40b74183813a013c3a5804b09e6061c06780f91ae6192c1df818881f322243fd80391c49033e04e804f1db613cc0088d0b0159013e02780f91112192c04e80390316033c0c18e1e8317012c303804f00721d2c444864b013a062470081838c1a141c33c404f813a013a07cc09d0ff6013e6b983bf013a35cc07c86c31112192c0258015056205bc3b482650576333c52d804e82df1d2c00a8a7f0312013e0278cf281f3222407c809d1ae62f2c36187fd0c96012c1df80ff0faa181c0c440ff8e9600540258a811c3e385c3ee804f0ed21b6435040f98ffa192c04e8825019e141c01c83bf1c3d033e3258df9019e381204ec0ff00961da4132816f013a12fc36581d50096222415a80f905822ff204ec0ff0096085404e40cf8c6619e42f587b2813b012c07f8183013a221c0b78769056a033c13286df0582335c65987fb0a42075a0b7c0ff0096061a04ec04b01fe061c279803d03aa03fc0c184d109a613b404e8521094e00241c9809f001e005c05287811ba2089c10f80911821027601e84f303aa03fc0c184d109a613b40f0809d013e005c0f380a50f021944113821f0122303a04ec03d09e6075407f818309a213b41da864b03ce2d0c31b809d183a062c0b781f083cf005c02080a50f023744114821f183907860078033013e04943258d0b02ea077e2e18f6102d1075e0048cce830703fc0258183030d06d61b681a2830f005410a84a8830703fc02580150ed2222415a82650d5a1b041608cb914b218f401c804f0d421df445240ff830e1d2c0ef8183036a075c07f8ddb03aa03e461141df8e96060c0da85291112075420d41d78e9613dc15a82c3004232f20c1c009077e18cc3188182836b1d2c02582b5057e33320d5c34910320f920c3c187097e22243a585090c7a18fc0ea8c36830f012c0c381830e9613dc15a80391bee32f432582c1049a027a0d1c33102521dc460541938672357a0c4c8890e96386a0c3c245030722243a584f71c0103ce0798234822b018c0918ce0820b0bec3cb40f3832e06dc5f0805f0052179a06cce37001102c627181c3014d01c65bc8bbd0e31012e025874500e20a140588449052a0ac402f80b384fe3bec4f88994816301c416482d105aa012c3a282b1194101c6038804b002a1d1406c80f3020a190431e80b1056a042407240b181660b5c16c80b117ed02ce6508beb19360b6c07280b31569041607980d900e2012c3a28751114a180441a82b10306041408a8849030e0b641ef874f191d061e0f581d117ed045608a8ca48307012c3a28267109a045616c8cd2820b11b41f18c3d051e06da079c0d900e2012c00a84450896112408a818301e6062408240f3889611142f986410c6618f411a80e5056a04dc46888cb03aa2fec0798bf8826f039455d8bf5016632ea06cc071059a0b2c0c3844b089204dc0c384490896012c03882cd05960b3c06c8189832e0e9c5f04187809601c416682cb059e03643a2828f18c503663a2818315b6061c0c481b701b236b442481930ea235ac3a783de832719043198c13040236a206cc0d9106a36a445282010c82304a0c4c84d1b5a20d430f887c830f060c6318bc30116061c3a88105073e35aa0c3c6410c6618f4609823503a631220c1c44b0892024409bc1050c8218cc11a41058ea2229441a83e280e32224025874500e2041416682cb05920b3c6f48b0318ee36bc03c8091014d04160388889009600543a28137030604140538091030e0ad466a82d9194d061e0328ce483072224025874505aa05961588cd4820b04140258745002a222409b82b1188a01e4561413782120b6c15a8cd4820b01c444482b1197103ce43b87a28123112c22481b680e30ac4444804b002a1d14136825f00e2335416c855b0aae15146538ccf11a2232c66b8cd9012233441a7833919190246138826d105e1e8a038c889009600543a282cf00e2155407985430aaa01dc0048b910b6a29ac708407191120b2c0258745059e36bc224844b059231dc14782c3036e3702025c25f11120ac4025874b00e202440b28105059a0b2c16782c3061e112c0ef8c3707de141c3a582b11ae604641d18472820b2224158804b00e202440b2874b04e2097c66a87a70e260c3c66c88cb199e18c431a8104812301c409b804b0e960ac4444827104be060c6228cd519721e9c16d8267061e0244561418380e204dc025874b1112097c16682cb059e2c0c1878de918ee112c224807916b90596138874b02ca062412381ab004203cc297818282cb059412381ab0a3a060e70d82cf199d05960b282cd059e2c0c2898de882cb335465c82db0a262b0a079ccb3059e375a038c13700961d2c1588889007201c4079804f114a))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0c184f318560624489804301ba027415a88a1011e01540288325030613cc0278a071dea30ac0108189101a03ea0c4c6a9007a075423a8aca8307023c04e804301ba0ad44508a011e5e015401e8051009e012c10e818303aa05d4092816702d2342c12c804700822a4c2588c008307049c01e821d03aa05d41988166811f010c06e8745009e012c04784f300ee12c43b182bf0311023e021809d01ba00f43a2808e81bb01940278c55013a010c3a2805500960c2c2808ce5179635cc08c8459055616640e684b111421d8c50089ff01ba3cbc7678acd016e0cc473f409d80a2010c3a2888900aa013c0258091013a3154032850119ca2f2c6b98459068212c43b180dd159a0cc41b68d5f0ea2347206ec88902ea2e4445285eb0fc1027602a80510122010c3a2804f0096027427980dd008e0b040c48763096201dc12c8175030506260ea82b511122fdc66a864119de07c20c1c04b01ba011c1608019013a13cc0ea82b5007a0144021804f030601dc09281690cce25720c1c7450962125c3b18cc681bb0274279805503aa0ad401e805101221a2435c868500861d14027804b1a16128c24f85a7094a12c43b180dd029a06240c18129041e0b0c0c78bf6831305e40d884f9063219c20c1c68500aa0144048803d03aa027468586b909e6127c252804b0086013c2588763056a05a44ae87070ca6122c24281df00061334321847d0ad905360ba802d024a255c0b440dd80663a240ba812513ee26c204ec1d5056a00f4021874511121cfc5038ef50801024635c8775009e0024406821d095e027c48989e70032011c2788725082a06ac3a8814d0f5e1c62028c04300a202444ff88f9051a372a048c09100a2010c3538889009e027445080dd12c20aac15a84a509e6315403280e3001e05ec4cd89f5099a165a04ec0430e8a222402781830a0213cc689409180a2010c35382850fde27c477d808680a3010c0288091050a372c158838681230144021809d01220ac4450409189e6010c42487451112015402789ff064a23e451d896b099a024446b87fd04390276028809d1112010c0278961140e27fc77a88f9185625ac266899b014a029c01e8a3503a206da028c09d00861d14444804f030613cc280803d03aa11d402880eb1a26010c50389ff1dea23e451a896b099a02920c1c68900860154027821d1bbe060c50a8285202a372a0c1c04310921d1444489290ffa377c26689cb012228f446b409d80861a9c3a2888900aa003c01282b1013a1ae4344809f1bbe283c50a83250ca61cfc7278fd4813b0ac402180250066027426680130d4e21243a2888900aa013c4508a0113fe2824192894f174220ac47c89a714762f6c6e582850122235c46d854b0f12075462a80a7032e06dc0fe813e81bb22244508961056a19ba048c04f089602445cf409d8d4e32444b540558086013c06e84450896112404881110e8a015404e86a90fee1dbc42481c70f19027635d86a905620c2450089ff10563b3c47c877304fa0c4c1428a5319ed015635d80dd00860fb41f5809d1402276c31d82f70d7603741f5804307da027450089db0c7627fc7678365009e112c088844900960db43bd83130e320bcc00e834100aa33920b2c7d104fa0a14496414b822208e207dc00907c9037606e804303aa221c15a809d1412269c19c840c81bb01940278c55110e0ce4280811919ca00440e682ab095e103462c81fa813b1aec4504043809e13940218887013a060c62a806503ae0594142899b01ba003c01983330406049c784814b1342073407d840682cb07840eb809d0086221c15880871d9e268419c840681bb013c0c18c5509ca266c0098043013a062405381e103ae221c0258039056205943a1845501ba0be41a08c9882cb0ac402186bb001e07840c18065009e02744438165039a140464041e1809e13940c18c55023a029c0cb8e150086078419982030696263c02989eb1a410786027818318aa139408e899b0026029c0eb809d0086221c025818903c20f141e482f500720ac41a08ca683c3221c38c83d3007235ba0ebc04f0306315404e804309ca0d941b68369023a266c0c4801305ee1c643fb876f0d560bec0e9c793038f096c5074183813a010c443804f09ca0abc0c1836506da0da408e818900e2064c01e8339123e35d20c9c4e502222d720c4c8870d361a443bd87230e4e1fdc3a18847061207bc46b418380860ce404e8043110e0abc20380f9998a269204ec04f0896044407c40438306010c027809d0222112c157804b057e06220c5c02d024a24620c4c1d3038e2faa0c1c043007a013c04e811103a6112c07582af009611fc13082c103062dc40e387d88307018c1b6888907ad027602181d501f2010c02784e511120ad40c48063030613cc01e809d204a030a0c4c2b50066003c5a1809f007a0274092859902ea178c4d14183809e010c15a888901f2139402584a9095e12c4259809d134626944a790011316242c4be8365047e05be0cb8212813b10341988bdb013a00742a540438086013c28040f9809e1394225844916b90276205836d06d22f6c08e854b00260292021c043039a02743a18011094a0ac4444804f18aa139407c8b5d0bc21124016816f0d0a122c4d88369009a102a021c065009e31540258c81008603920b7c2b102cb0da423240f9809e) (q (ReplayFast.packedGroup 6 0x1fc142819703d909362f7858e847f1dec189881d0f6108ae02f8e9e843f1444243421188e21baa101c77b083107ee65f811d011107e64ea86530ab904b62808011094a00b42ae848b090e1aa4266875916a2014a07cc2af06d203e472440f581f2103a048c67700df04443cf404f825a26c2025c4af0ede1fe43558d871c9d010e00480f1067900e6048803916f2012c07a806f17b62dc402781d511120ad4021836500e20be42248479068a0b045f58c29194d010e02782b511120754021805d01ea00e44478ecf1342102c207844905bd013e025804f0a02004425880f500720244259823f06ca010c01581fd12fe1e1c0fc832f1d1a2c1a0fcc043007207f476789a105622224048804f00963584207858d020e07346bf834101c903d6021802b0072024402780f50a020044257805f056207ec510865320020a0c1b28e8d041d03d619c8887008600ac01c8091009e00f40ea82b503f214ac2798077095e07ec5108a250ca6269c749840d081e2ef45f0844506ca0f840f680f51c9d07e60ea803d0086017415a80758ad2030a01cc043009e00e4224807509e6140444482b500ba00f40ea83690f5907c660082f281670edc1dd82fb108e1ec203ac0750022010c01c819f009e12bc73182130da2260a03ac03d008600e409280290acd00e601c807503f100e6048807517b600e4059831310c21064405880d0fb61f5c0488bdb0086017c025888905620d0410f8ccb03e200646854075807202cc048822b0ef610641ae834f049a09941298251105a1744250403981660244021805f04061dec189886108320dec17988ab06ca01d4443833900720ac41088f17050501d605986b100ea20342f2858e840708ac0fcc04300be00a40fc804f04be075412e80430dc624f420084f30405097e280845884bb1b0c01d803d125507e625286ab0aba08044d9803d13a207e2115c0b30456288432989eb04b212942ae425980f62cea115c76f04550956355825b1a3109363bd841913ca2492125c787044d091e488823d9362089a059c0430e8a017c14782b1016508de26c83548457221c3fb83390d761f1a114c59902d90826015805d01da020449789331ece1e1c50682090911089e35489fc8417151c2ac801084131294279807681230244021815f015d081e0ea81a28123024425282070d12010c1588889015e039c504807b0e81024610489b10d0e024402142099df602bc021420780861a242e9406f8c0201ba0afc97f20523a92048c02b091501d63ba806f0086013c44488a500be0ac40af8207088a0244105831300ea1e6c0f8828f0fea00640918013003a2de413f8175041225fa105c2b106620db478b80b680eb01bc3ba88a51112057c103804b03de11fc03a87f501221114158804300be013c18981f10032048c009801d16f204cc0ba858f037608244bf827f12ca0a0a104cd0b1e5e274c67a85c7094a1b0c49541f194fa1c644d2836520020a0a03ac8890086013c02587b108320f441e083d306da07c40838074812322240378043009e024437785d309b61ba421e4207911201bc452815f0eea010c1048091101a174c10384188413012c444806f114a057c10487750086082c3d882fb06460c4c01481750662081c344815284171fd4405821f0d86082a10fc2b11112013c025834119b223244658cd5199e1d8c2af854f0951082e15888890eea3cac2cc820b04230ac4444804f1aca323446488cb0586357c1ea8d588417010c02f82df07d605d41418b9512fe232c4e985c484130ac43ba8ca705760d04362845f1a5a203458b82de82bf1dd4037844902be0da41c48d6e840f2224021805f05620e341b680b71ade363407388c914121cea0f8c2b518bd01d656b8c5700ea2efa0f7c775101e0c720afc04b08f2057c40787b082bf012c45d406f82be17cc0f8806f111207ba101cbc5043907be34281d50086017401e877d0bfa17e42f585f3056a080c27981ee84070ad4021802b03aa017401e85f3009e012c10e8bc5094a12c42598201040604a411f8751057e2ff2101c0431232080a100c12516d501be44486c302be17e42f58043009e012c10084f3057e174c10e806f0dce1bb2100c2b503aa010c02e803d0efa17f42fc85eb0be607be061893f127a1c1c28689a506de1a640918d830892152a0afc04f0a02057a0f5cecf1cc5057e2f9804f009600440af8777020e158c22581d103d622240f7847f04c20ac415d8363150507be60c8c11182620d44638c1682bf00442fe85f90bd617cc02181ef02be2d346c1415f80862224015844906d20ac47318ecf13420804205815f02c21e42101c97f03f9080644484490b1a311c20441fd80be02dc5db41ef8022129402181ef03ef39bc3c389f50e8a26520f7c1ef002217e42f5804f009616540fb41f986162f2c3fe8599044507de2fe85f90be621bc35881f70efa17ac25c84bb101a1e6c18b8c010fc20fa461841f78bf21a920f7c011169a010a0f3c02d002212940ba8bcb0232122c2cc81cd190a26c20f0c02d0d52122c4d889bb1df6245c516816483af2f2c6b985a50c05071e03185b10fa106260198cf1073601da0c1c28d0d1d03762798050813b004c19a408f80a200f4200893d1d9e01563e8890b06ca2f6c0384051851a0c1a021c0550086013c04e80dd056a228450383251dea) (ReplayFast.packedGroup 6 0x86e0ea8125005a00f40ba814105f6086c5a182cd952628da10dc17503aa049401e821a85930494361802d0936127c66887dd0fce006400d817502820bec195808705e908c607580f1046108ce18183430e6d048e0918129163101be00481cd039e01ba118c009111508be031800904fe07cc4c180eb1dea281406141f380c60c42089c09f008e006c00c801712260e4c678803300ee00241f28151102e20642c3831f0bbe09dc4bd808b0f0227b40894185813e011c00c8913072633c4019800908ba0f940a885bf102e206418f8a12818f06cc0c281290012129440280c6830b287c252807709e600f40c281cf03c3018c15981f2830b2874004803d036206120d9c4a500ee13cc004803d019a360450e8bdb06862de450f828b05ea00ac0ac8f03030b06140758239036608c20accad105e22722066c05d00ee13cc004803d0d5600ac2868e03127e285c4dd8ad1019a0c040ac88971026336c7b882ef070a1d620acc3010ee21c6a066c45d17c216fc11980eb1d8502be043803910ce02bc11f868d019a000401c8867010e02bc11f868d01e73b6c00a892a815f00e40008087015e049c3fa859b0d520a0c0798175005a2b3a079c2830002021c07941278626219c3cd868d05062f242bb85a90bca163c079c20f045e2b32057c08700020a0c057820f045e22c2057c03900022024043831310ce1e6c14186af057e1dec00a825f09662f2c1588a6b057a0fa460682f300260d9411781e0810f000401c8159066206ac0438867015e2f2c2cc80f30d520a0c00a850106da0b244d881271cde31540f342c982523ea477d900b02d639fc17181791fba0a0417d8285042103ce0ac80f3015e10d401c808710ce202400081d108e2241c484801507a903ce0578edb010e00e400080150a020ac416481cd03a2099c33b8471020e136414780f2859306ac05780010072056414182b106da1b0c57688831796166404383311cea103c0ba89a30f0e049a057c159056a075419886c306da242c4bf8ecf1e5e26841fc8e43081d021e00080150002056405785990d520d9c19880391012021c01e81d507f20ad459c895d1e5e40544d1840f080a220c222844707520e9433b86f70e863dc2043c159035602bc2cc82cd05920d9c198800100721404141828d04f60ac40438c5504ce25fc76781cd1e5e26840b5840502f2111433b81b104710b3627f82cb93221b442a642c98b3200ec76d849709322ce417f8076815f0d9c0ac83310d862f2c2bc82b503aa02ba0d5c1590d86000401c80091226027c36b8047002a12bc0d542c1805a050a15fc8090eea219c35a83210f610af6237875f121d0aee4d88efb03f909ee1478b2282b31aec000801502b209ec28086a9005a004473d84a51a4d09ee59f8158843f12bc1f2415786661dcc0ab415986661dcc44686bb025a055e15d87ce825b166c2c441279cde1aa44fd8588816f1aa434540af881e3c4c4854001815e263c000812d016e04a43d240b7824e000405b80af131e00e443186b10eea182c3d882fb165104b61b68000824f000409380af131e30b400080b70072218c35887750f620bec1b68001024e02bc4c78548800302dc05789510072098417d8319024a00040ba8049805a0502000c001065e04b401c80b704c20c64092877b05f6106405789a512a200240168eb30282065c0cf819b02ae0ac41b48049110622542058445136e08cc5938bfe8093000405b877b025a0cbc361845e800304b401c80b704c20c64431877b05f6106405789a512a20004004802d1d66065c0cf819b05620da40ac8405081e111402441f58076027a0acc1cd03aa2ffc1184001824a25744a88175147205045e58001045104b601c80b704c20c6409282fb015e25744a8833902b207d40ba812c83eb0ce44468039016e098418c877b05f6106405789a512a200240168eb3032e066c1588369081e35e420341598672223401c80b704c20c64092877b05f6106405789a512a200b4759814102b20ac413d40b7815e288401c87f5103a1f2440440af807202dc057858910c61ac4016823f13d64004329803906d2021c731898b03e902be05b89eb2002194c01c886306da262c15880af1fd609f40fac28501123b6c04f83091676145c10f412d87ee05b205bc2bd0e0e27ac800865300720ac459d807b094a02dc01e81d50fa22ebc27b806301720da40fd807903e902de4f582bd167601ec2528309056202dc2cd877b2002194c01c8863057e0d941b4820f083202b409642bf8562400432980391fd63f4c13e805f050a087c04442bd816e1dec4f590010ca600e443188091ab6106417d8319010e0da47318175024a0a147f5898b1fa602240a08edb000e129c4a589171a163ea44ec848b090e05b40b485c30a1e0ff205bd0010ca600e443186b102520cc415e877510120db4057890b016e1ec476d800705f6342c17189911e0e05c40b681d102ea07242f042bd8d761dcc2cd8a030577286c7848ea4855b1d0439e88831c250aa601480eb020e066403e42a790ce19dc2b984710e862dec484429789ba005426f4283894a129c38442758d56393c38442719d3e1404379426d926a09a6042852500f9099e0328c8084cb1d642b842618d62355212ec6bb0e7a1d043a1888504a1094e145808484a319dc05541ed93623bec0c140818102))) (q (ReplayFast.packedGroup 6 0x1a240bb8b431a161f743ea810502520ba43dc82fb060206c435880a70e2a1ec20bbc033002e006c05280a3050a1c140cb81b10e6a33ca06cc04901b600f403181371316260c44182b30216059c0ae80331dea38ac0bb8017014606c40df80d882ef012401c80db007a018c09b898b1306220c15980f90216059c0ae80331dea38ac4bf84031e5e009c44e889b1686342c3ee85a5020a04a43dc81b10cda028c03489f282cf1d2c27b873e820b00e40ae8d3316f2212c3fe86ab020a10a209bc0f901b6012401c8063007a009c1b2836b17b60d0c68482f3024a05d417d81a1005a1f92085c0f901b6012401c80630566009c50089ff129e3b3c4c5827f06ca0dac1cf83430426342207cc0db009200e403182b3004e03e44c5836506d62f6c1a1818d05f103e6004803d0092220c4c180e71dea282407a80bd0e7e03ac3a1874b08cd03d627984f7043903ce3f187dd0d41036e03280490072227444d804f06163b6c0a384a71a16032c06884f30a0a16040ba80490c9600e401685c3139e275419286531a0a122a068c06501c610dc62440cb894e192c5ff80fd04ae05e45b0808f84ae192c3a58021042a034c6f04027809200e4013804f0616129c006802700ca201c08e80490072013c1858bcb0246192c0ba85990faa02a42e189d513a2194c4a6855d02820bec0674027801a04740248039113a00f41598063004e13cc27b821d0326193c0bc8123039e01c449f8e2b014e02c40d780d903d22c72038cf2f123205a40ec80a8804f012401c800d023a018c159803d110601c43a1874b0e921d3422a80530326211c04787410d0a1a2435e8123039e030c49f893d1e5e100c48c8ecf004e2ebc1208293130e24840bb87ff02ce0d443c7408f80c60acc01e8a071dea073c0614071801a018c159803d11061cfc5038ef5018602f407581cf16b900961468024801b012401c8015009e00f43a28883001a03ac06d811100e2087427981ca80e3073c01c864f02f20acc59a84371639003600686a9009200e400a804f007a227444d80a700e2029400b805b00d2027c5a185a513be00b45a54071832e012401c804f007a227444d800f0066027c5a18d0b024a084c56585a512a23ea432987b91d1206e40d384a50c0613ec0ed400d809200e400a804f050a0032027c0650a02315467284370231003615986a900920034012c7ef13e23bec5d7400d807a1aa402480390e8a005444e889b02462ebc03189830e1a003477a8537109200947158cf10efe028c034858314a9012644188970092013c038808f0196178407986bf01a2005412f40d180020ac406840f38bc2019462a801500020ac440380d186d22b340e881a28197023c024807100ee013c0198891112a225c14b80f318aa03440658015013e0ac427384a714ae369411240f381e60734027808f00ca01240388033112e07440d880a101ea005408e8acd061610d41b4833106be129c68b40f58ea61e7a079c04f011e01240388891112a225c44182b100ca00cc07a80a10d8603cc5668001023a0d9c0d140f5852e051c4ef408f809201c403b84f3009e225444b803d01ea0a5c28484e503aa023a07ac07701ea03e440381fb00d2142207cc03d00ee13cc1b481d503c103d603b84f303aa00f404740718092013c44a8897110601c4000808710122c1c10787e7068a22c42c4801501ea00540108acd056a07540c780f90d6e19dc0888bf317f216bc09b40f580662b345a180f9002e07aa038c049009e225c441810b00e22b341b6821a80e30ad41038bdb00e20b7c0ea836501e9081e15a836d040d042e02788971106042c1b3821b8042086c1588edb034607340e88dc684370ac4103410b8092287c08541eb83620e6a085c883112e0124027810b002a00842528acd056a03e408881d5036219dc11c8883088a23c4205856d134613343c38f98821700841b48acd007a075407c81e109ee19dc65a404f912e042c10d81eb094a1aac015804e83d7225c024821b05a2075402e803d056a01dc27980c303d624f2168c2d106150b4e3ac886909c21c7a168c21b0216225c355802b0506013e027848a859b2f841f0421b912e0124085821b0ee2057e0af81fc8437225c02482df110635fc10d81d508690b2676781fc84372de45de836103fa0ac41b28396836b0aec245410b8092225c0008087021506ae26687430155012644b88830d860124489830b102620cc10d81d5056a06d40d5421b8616244c0048bdb07ca12bc27b894880931b0c44b888302ea086c5e58b43056a0b241698175024a28e44ac894d009106f60928087066206f47858a38859300640ea812505f62a4c51c8f2f1346103c1b283610606021a10dc175024a225c3ee87e705923b6c10d84a5004200b416b80150d52122c15889b113763bec48b8141027a0bec0cb82cd00be3fc2166c06518aa038c0f38331157e0bcc399845284370b2410d80108593166444b812502ea03544ac894d12ba194c0ea803d04360b24252814d0aba1aa4000421b8d86225c279802105a20b342cc82d5043603cc16bc59300010b560ba81250d86252c4a88fa90ca6035407982830aba000206ac03d01a90b360ba81250d8600b45e58b43007a0754166814112963ea40b382d3865e164c36b42cd83aa049417d82cc8437225c16484f304360b4600489131a91) (q (ReplayFast.packedGroup 6 0x1ee20f4c47d18a9079601e8ad483a328b467841bf8052195a0dbc00d1b0906ce433823e8243219c09041af810e0c620d4c0ef08ed00d60048034834f22b404340f581ea0c2a0d1c00d09e106366c582de82ff0bfc4b8417b8af600220b3c515001104ee1b58a1e8273003468a4105801a3caa06dc00d15d9035e006845e819f003469b40c7801a1fa2024c4fd0271009e3f6800d809200e400680c70eea009c0828029024a05d4067819f01ae017c14582fb0276252c4a88efb126a282c5d7827f0502021403e834305560d9407582f9003a134c67240d7801a0414067819f004e05d409280290a320034067828b00be012401c80c70eea282c140834306ca0bca067c027020a05d409280c7001a012401c80db007a017406b86b110c207bc0b380cf0faa202c5a1800f0082011c14e824904ee116c1ef88b702df05744c1416780ba0bec0b0c029026e252c0a040d7801a036c02e803d020a00a40638775009200e426c86a9091a26c44dd8efb122a08b406b40db81b60034024825f094a07dc013810501b6097c2528bcb0faa16640ba8125001a00a406380490072033c17d87e114d6050430c891704c6276432785c281b7009c0828175024a003401480c70092005432580db179616643ea80cf05f6050448b89d90506170a06dc049001a220c01e80da820b009c0638775001a01244418105002a059c3ef87f50faa058406d8bca82cf012401c800d018e34cc0828a0b12fe1e1c71a8026820b012401c80c71a66009c3ba800d113a226c082803b007a2d0c68581470a020a0c3ea827b0d621f7c09c828b14160dac4bf8efb13a6266405981dd020e3ae40358a54820b0034063802b009200e46998129004e1dd40828bcb05061f543c8827b0fbd041600680c70056012401c8d330252017409b891913e224fc4bf81050646042c0bb82b31bc5042e43084d90d5238a2082ca0b0019009e006804911060c2c0fa80f5020a1d2c01341059226031c4068009043d031e00680490072220c063877102520414004830b122607d402e810b0466036c25786ab026e283c19d410b820a0c2c0638129001a012401c80cd036612bc355832c820b042c02487fd020a0584006888301b5042e02481050c9600e43fe889d086a2f2c3ea810b03ba059c1df886a82cf192c3fe83bf170d05860248039007600f45a184350faa042c0ee8167164205845a4416782b60554603410b8c96095c0bc8b8681b71d2c07780da820b01243fe80c70ee2042c0068039020a00f402e8167129626c4507816f00561aac2868e4f0f261e3449f897f00f60bec4238ad1142205de45b845d059905be0068049007200a4119857c82cf0034082805d007a031c094813780562442082c10b00921ff4063800d0072227444d8bcb028e041412f85010b32129409c802b0d56393c4d889b31df6274450585c11f3a07043218262818f003402480391106031c18587fd020a2edc6c08a1d01e63bec145884b143e10bc21682fb133228ec1de819d026e14042ce41378e96192c46a410597961664024830b0ffa003401c8029046604940ba857d01f2245c25289d904be192c2e240c7801a012401c803d00ba031c0148233024a04142be81a112a1041601e80490072059c00640c7809200e409b800d00ba00f45ed8bb71b02287407982b312fe260c77d828b1096287c21682fb0f0e100c4cc83b911a600ac08286ab1c9e00240638cae826f003402e80490072220c09b8bb71b0203cc159897f0516212c17d84030b221a143ca4137801a00f402480390052049409b8167813e00642b38b18826f0494024803904660034014803d0afa12544a5410b801a01243a286a71092042c1598358821701243a28015001a097c252862681f3171c401814081e72f6c1a18b7905e902ce7ce819d089e1fd405940d9846618a2013c0ef039500360248039004e005400680d90e061c4c38b86c301e6076c0c386e104de0b3c16d84bd0616027c07a82b301f2006c0458cc101e233cc42581b681e7012401c8027002a003406c870f0e06091414b889d004214241858bcb0506192c53a80f281b301240068027048a00e43a58297113a0364010850906160a0c0bf40d9804e012401c80d9021613dc76d80d0821703640248039004e0034122874b110637dc3258651061607d4159806302ce32f4503843702ba1e7a06cc049001a009c122874b01d6036407cc049004e1d2c441803d01b713dc0e540d997fe0c2c32881e4804f003402480390126009c2ac854703b5024e2a2855703b5009e0248039009e009c1598092804f012401c802703b600342718297113a226c00c8da50fc22d0a049c00d09ca009c10e804900721d1427184d7052e133444e889b01b22d0c2d286030b1e22fc033809306d60e0a06cc03903b612943548745002e12144dd8787122e27d437c817b050a022c0b78188812700e41bb81a9035e193c0ca84371999009e0248039009e13cc0248039001a139435484d7099a220c01e80931726379401340938e8a281c54240278d52220c77a82b30e8a00e439f80c313fe07340e788f90fd62134049400d8092220c06d803d0566018c08581371316260c77a81671c5603640558049001a036c01e8063026e262c4c18883056603e4085816702ba3bd47158efb133225fc2018f2f20521b0c01387430e76) (ReplayFast.packedGroup 6 0xc4c7228aa70266070c2c7417d8ee60cdc25386b102ea00b40be81530d361de454f858e82fb1fd40dc40b580b6218404e859b00be02d410183130fea0b440cc845d059d02d602d8861016a02720a9c2a10f61049e34b87790b522f2205ac773066e00a4060859b02ea0494141826309a6054c4d889bb06aa0bec80589170ff60bac1098243050d027602d809d016a049c3bd837506260bcc1978118824f0cdc08cc0c118aa166c0ba802d0a020a0c354848b136204647d481cd02d502d604e805b0182166c05a812702ea0a0c11b41278fea1fec09340b58ee6030414186a91cde26c435d80b4813b016c060817502fa047462a84e503f6266c3fd86bb0506004c04e8e4482fb016c43080c1024a00a402f8edb0a0205fc3bd837506263914179801d02fa3ae421880e282ff03040ba828300520cdc3b9815305f605fc0dcc6bb013905fe43086b10fea1fec3d8869b0ef20b4c2c7409d8b36171c4148c8a80b7016c00a805b045a03042cd802d050607c403282ad17fe077476d8119013a037c010850702fe109460d8d3082ff030402d828303e2166c116877b005a0ab45ff81dd00ca3b6c06f82b705720aac08c85070042141427986b11e4605d40928307086601cc011817f0e3200bc07c8c010fea1fec3608cdc80e71dec099813100e621bc3738844813b0cbc06081dd17fe01943bd859b02ea049476d811901be13cc28280210a0e0aac1838381085a01cc17a82fb01f21ef45b4407380e606e4273809c860f1aec3bd859b02ea049417c82f3026604c417d886f028203e44a587f50ff60c940b042ad933e200c1f841f1833e098c30d821280b7016c0608183805a140414186a9091626ec48b821307e23b6c0cf816d83ba371a02dc22d0ef603042cd805b1db61c2428084b1096605b40328c5504ce0c3c07182b9056e10c40f8416d82ea017c0cf828b0426252c4a88fa91df624d40b5827f0306311a02dc32f01820a0c116877b0b360ab40b6805b00be1394183830900420c3e62a811908563392184c0c10e110c1e62a802d02ea0be4179801305f6085440d85010597073408c42ad8ef600ec3848501096212cc140806518aa099c07182b9056e10ac0f842818a02001c01d819f0516084c4a589511df624d413f828103060aac1b280e3003a0be2116c2ff059615020b0ccdb055903060608161007a018c2538201805a1aac10040c1845a058401e8125005a1324060422d807a166c0ba8125061e0cdc0318161007a129c0b641f98b361fe40fc822282db166c0ba8125005a06844a889d50282171c17d87f50ff609820b0c161067205d40928aa31471058618381610d4e08b20b0c30702c200f42cd8175024a00b4354830906221dec18983751c8a0bcc009801d065e05b45e6895d032e194c800848d099a2f5c3c04311807a166c0ba8125066e0c3e0b6860912b90c26183802d007a05d40928063092a0a340ae894b1306084c4368140860f058401e859b02ea04942728063005a06844a8895d04260504543816d032e0bec0c98111065e0cdc182809d0ef60bd216fc759197e19dc16f429d805204940cf8519099d058602e803d02ea04940b08339147206844ae416180ba00a401e859b02ea0494371849502c225644a58a0f05f62a1c0b68213065e0cdc0cb819f06ea117417983e10eda1dec42387f90c41042653a8cf2806f00dc14e845b02120adc5e042fd99561f1217bc8990cc23dca178c06b06ad0bbe02f802910c200840f7817d01ca341c15c82d5053a3952173c2ab0559098e01489dc840b129c102420b997e224c1bc86e7149d03de6338a0a806f03dc01b827682fb03ac083820b04c605f40cc84551cc204f211fc4cf047d0b8605a8d2685bf1aec7b9890f11061fd47a642dd8b320cbc08242db8b3612ba16cc07709e61c24159803d03e50b5e355876f105625fc3458a21142a1fe46e487930f1a362c1d8839c845b1dbc3fc803d0b361aec031825b1e2220ac4bb8a0f143625fc0ae87930f1a1f2c5d783b11b15040635d859b004a362c7c940258d521aec01287f90ede2902012c6a9045a0094080422d8d521aec674822d0ee604a4345898f127508b60418acc84571dcc6308c8a8203020c00a814b0b3605e40e782d681071aa435d802b01060a443d0822b125e26c44f88e6f0fde0a0c4e4810084573bec73d820f00be08b2041c4d900561aa435d8083091a26c41358d8b1b91020e26c802b0d521aec0418d7c820313640158015045603ac080810684570a4426c802b002a19dc66d82d9046a065c16d828304550b6e02e808516ae24ba16cc0150cee0a4426c802b19b61aa40ee805d18fa08e20a5c67719b606c40a542d799d205ac4ae900116cd0b5615c82b704ed0b460ba8125005204f448b89d90b8e1714290852f1c650b3e0cb819f06ea0f82102c64b04090b361918aa68583129473342a98f8e40241734293927e1e1c177405781de015a124c2490f8d09ce48986c317b604e40638039102509be24c849703b5098e78d856303b5097e3a186110eb109061208c5484931fd407d42458b3203ea0a2c0150289090601e88008477003411d423f8dca12aa0acc03d02b108967158c5484430b042c441838552315202ac18300a9087e0e78272843b0fcc489421b8566088210ac19f1261081e00a858483ef01746f141eb807a)))) (q (q (ReplayFast.packedGroup 6 0x32c2036c0331442288c80087071e0e07a430b81b112f9014e15986bb09ca00f4003806d00de08bc71881e1050a1d0c1b2805306d6083a036c00719d20acc272803d0b3600bc4318089050a2ebc0f9897f01ce03ac7978a090c2e097201ac03500c3001c355876f00c600f435d82b31e220b5c030893d095e039c03d823e806b001c01a807705b612bc0038ce900c600f4159806d0f9a218c3ac807f1afa0c8c286893f12fe07dc0bb407f800e33a414484cf1a662c1c107897f08223cbc7b986170ced01b60158063007a28845129001122a01fa01ac007005613cc35d82b300da02543a0825f1106221401a409580c600f450089ff0a1a3b3c03fc4cf1af901b6159800719d2166c01788630eb201b41218d7d02521dcc2e482de80db001c144828b02b234cc33b8c7e805f166c35d87cd110a3d2a003c06d005e001c00a84ae80db01b403f800080db01b403fc02f094a0b1c2ae406d813202e401780211db601b40b68173000e00b43588009103a218c03f811d124a043c121877302a6242434d889901a2286454f84df012a03241bb83e280ff001c40e8173005e00b425b84b5095e008425280b9001204940cd807f027a09844a88653090e173c0698bc90eb6229a04cc6bb017200bc0108edb00da05b40328007095e1ac425288850e96194404c811d124a2184087811f1386280439d82ab01c603ac07e853f030e26f204cc02f000e12bc3288173005a008405c81250336113c2d08135042e03ac165407f82e60cdc3b983e680db001c01784af09a6017c35880b900121aec03f881d10c60464101810f0486048410589090e86220c44c811f1266280463587390e760774155818100d601b4377407f8d76001c01784af09a6017c01686b1004202e400488850e9602644928861021e047c4998a0118d61cec15581a91cd201fa04cc02f000e12bc269802d094a0b9407d402f817200bc039c0150e1100be01780b9002213cc1d98000805f030400a8117018202e400884f30d76001c017876f0d5601cc17d8305023a023465f81450421023642a862280e7045c017802d0172001c004812500e61fdc05f814104b6252a039c6ab0ede074a017c6b1022e00b406080b9002213cc35d8007001200bc08e8861021e01cc05f881d048604840d989090e861dcc0a98883041a1ce42cc8a0113b61f3a039c10f002213cc35d8623110a280481489db129e04541ba831303a22a9a017c0b90022141c2828edb022e00b403280c109e6001c039881d10c6050c79182ed04c21bbc18b830d0262078c1bf8023032a00bc04d8099011a115406f875505a9050e00380090172045c05f8edb005a004427986bb066e1dcc0b083e7131e05f466d89eb05cd01ce05c80070012188c5009029129e05841f8817d18b607745ff877b0286065c11a8413084201cc17c4143824a050c17d8c2508260bca0bec0650a4505863b989c6822f030400a80c1022e00a42698254822f02e400884f301821aec00380090d62134c08b881d10c6046412181210366043c484874311061ce4500811fa052276c08a4119800e2074092819f051203ec130893305f6253c11041178182134c35880b9002213cc02f80290d76188c4428a01140e40a44ed8937037e03ec430845d021e04541ba8118822b1dcc2a087cf0f8e0bec2cc87f5041a1ec2087c32f066e1dec3f940fb80be00a40cf8252818302e438440bf82e6336c61240b980c602fc01e80b9094a03ec0608201000102e605c8015021d02e605c80bf022e0abc3b781d5007a001c0048115127e280411280c308e613cc7164117821e02fc19c8039000e049440e802d022e05844ae8653023d05860ea803d048a05c208bc0bf0072001c40e80b9021e075419c8009111a0ad40b089a31402045c206847310ce11145d84161805a14b208bc2b5111a075419c803d127e268c50080c3044a103423984f3088e081a05cc10f017208f208ac0bf111a1aec19c800713b6087412440b9821e02fc19c8fa90aa60ad40ea803d064a3d9c01f8473017213cc0758206821f02fc01e815d140e0962060c125005a21ec53740bf805a03040878125007a125405f410f822a1dbc031803d0d76043a08ac063018200f40038125005a057448c8a07127e018c35d84f70566188c0f2881d10c6058207dc007095d02ee69e80fa80f3017435d876f007a1fdc4c688851402281c4ff89db1dea23e43e287c712d6372c0b180790175030635d80c10ede00f4031810f8d5605744bb40c180c6001c25781db09e6030435d86a9005a00f4092817d02fe0c4c722877b06ea0bcc1978115022e28244ac8553021d05fe3b98e0300c105f6092802d018204ce01e85a28183001c060802d007a04940318919127e280400484af00c6139435d807b0566097c0f480aa81830304354805d007a04941b8411986260b3c73583de821f1aec4c6881d054d030600384af007a01740ae8a070052049403d86bb0566159c12f8741110a0482003c0c1050607e400340b580be00a40ba8125060a067c145857d01f209b44a8409d82ea0a0c269835480b70a0c13a890d0445001e02d8001002a001c02d800106720462003c05b000203040578029033e001c1b4810e800f016c00080c1015e0a440cf80290672166c0ba8bcd0182001c138405b813a005404e805b10c202d408e817d06ea) (q (ReplayFast.packedGroup 6 0x940ce8197141625fc36189831452017c3ba850d007600f46858283005e036c06b801d09a602b4325874b00f614d200ec0070d861dd406b81dd001a041c2808d071d7200745344025800e00343ba858b141625fc3618efb1332260c49b89d306d60a2c02f86b1010a01f426980eb0a1a00ec01e8d0b1ae61404141802f01b60094059815502b607745cb8eb9180606944d786e7071500be505897f0f0e04a419780ff032100960038d0b0eea3d4406b4023800e1b0c48981a2801b0034011800717b60d0c01486c304e604e406b81750b321fd414e80b500b5008e0038775001a0d0c02f8029033e049436182730272035c0ba85990fea04f44a882d1053a0a040d0400d80be00a40cf812514160dac17f897f2052253c48c82e302b604fa005c00d000f008c00386bb002a00d4012888d00163b6c566850119c6055a005c025111a0ce401a8023002a1aec00381d5056a002c2798077095e0b6c0ab901116f200cc0d7820f06ca39d40bc88d88017075401e833900461aec003803f008628044ff800b1e5e3c540968170804b00d40118015000e00bc76d8065159a01cc2808c5504ce0c3c0b68ce3066e129425780250096339420f86b319e20c8c0ff402f806a008c00a86bb000e00f401784af05b61aa4012804b1b1635f43b9822b016e1fec4ae86170c4a044433b81cd023500be01e80350046005435d800700ee13cc017806f0172018c1598f150f0500be003807709e600bc025c023000e0402017c59b006a008c00a86bb000e33a401282b31afa00bc3b9814b016e257430b4035804600d40258073094a39bc147805f05621b2413f404b806a223419c8023002a1aec00381d5056a017402184f300ee129416d802b1cde055c02589b1041e01341b2840e80870ad40ea803d00e900d60118015008600d43844043804600540038083095d00d601a805d007a008c003807709e601e4021800909960a3c159898303e63bd407580ed1326030a021c0070106008a01ac023000e020c2c440238046223435d80010ede001c01a8043009e2b34752898f0d561a2a027c2b1007a075427b8c051dd1010e01a80430046223435d8001067200e4003805305b607ec02583ff159900d602180230002023401a4043804600043b7807b068d00d601a805f0d76008c000807f0e1100d601182b1111a1aec000803d00c213dc60286e4804700d4003804f159a008c3b786bb0086001c355868b054a263c1808cf1023a090c1d6404f80461aec02f80950046010c01a800700ee1c242828507009e1aac015825b09a624bc4d88e6500da0bb40408243197e2ef445183750f0a07041f040818056002402f828b08d209a40ee8cdb1cb901b6011876f0d761a2c4c7805f0086001c094833705120a941758243197e0bec1b28081029e0f82027c00700be008c35d82d68047001c0368033006a01940218ce91db62b3404c802102da013c2c48edb000e00c40bc864d097a1b045338bc9148e2d14011862f025d013e0108edb00ca218c62a8759011212c4259804f04ce038c14f841f05aa207c4834099800e162401a800700ee141c3848043013201b45668edb0066019443186b119d2129c09385830b522f245398d310d8e008c1a68149103e1ec2036c0350086218c05c806d0b36001c05f80ad01820a2412187df0d2e049c5e488990c5e2422060c31904c102fe01a804310c602e40368021000e1d640608289017e090c3fa82f7024e1f7a060cd33160e083c2128427082203943158f72817f001c0218759006a012405c859b0d76218c1448c8b04160c8c1218a2105ee40045c18583038101b62cd806c8173001c2c4406d800e1c2426980770a0e0a0c2c1858b0b52249c6db4043806a010c03680b9017e1d2c44286bb0fee1dbc0038edb159a00840b68129066e0aa432887c70602286c1358cf1023a3c2451d8279088a237205fc8850d761dbc16d82fc8173010c036805f0d76025603f808d858e0b02036c00700da010c0108ce9006a1624252859b0d660312036c0430042001c67484a500da134c2c4874b110a1aec2cd87cd0c9628844f58f6d0e7614fc15581a880db00d402f80430042001c67484a5095e0b6c3fd87cd1442288c50d900113ae3c247ce82a303ba041c07282ab04fe0a2c4308be108ba2e0a021c03500861dbc355800700ee13cc35d808d0e11010e01a80430d62001c674807709e61aec44287090c46280481489db159a04a43b98aab0229010e00380350b12001c03b84f3040a1c2201ac0b900da00d402182b309ee1aec3b78063007a001c35582d71e22118a021c4f70d7600f400388850e96188c04a81cb1c6228040e6816313b63e5c02140b9800e33a403680350566025443180b906322c1c107858904c210942cd84a70b0602b403b8cad0c6e16a205cc00719d204a43b989450c72026e1b2836b19e20b3204cc0070259025615984f70d7600f400388850e9600bc0e58e31039a010a036c03501de018c01e800709ee0acc10d81f3017a0d94142828b127e368c8148a090c46090c65f83df05f615045de4035806a014e03186bb00a601b403fc00705ae12ba036c0530ede0acc35d8063007a001c03b84f30d560b5c788806f0f05014e15984e500c6001c674805309e601dc16d84af00da1f344318089050a2ebc4bf89831e5e3bd430b81e90cee) (ReplayFast.packedGroup 6 0x2f6c361801d15460022017c2af00ad00260038008803b001c00186c3003a00340ba812506860dd409c82330b3200bc4ac894d005a15f2017c003001600f40f5816908ba124a00ec003001a00f4189801303aa000c0038313002600e44048bdb10ce1ec435786a3057e00040ba81250d86036c06380430b3225740a68a6b0ca6129425382bd044e0fa407080410099004e0018007162500360068015024a00b4354801300c60072012c00700061dd406387b10b4a21cc2c7401d856600b4092803d02ba062c4888983127e08945eb8aca802700f402e8246801b05d40de801f00062184001817500c6049401e81a102ba00b44a88983027a05045d788b7032e2d52004ca3905ba0352001c00700060c2c00180130012003400e802500622b32012c08715990076001801300120034000801d1599000e005802f004a2144354800d03aa0ad401e8035008a393c0018369051a0144161870d0e5e2ff464c8d1f031d01160f6800c806b00f400681d5004a004c06e8076806300341988810805f004c2c48025000e00340098087041e00e44048775002a0ad400486c3018e169c0c782c30e560242012c007001a075415a803d001200e41b487d10586018c0f0898309e613dc77a84e50eb203d4112856d0cee19843954013800e004c1858007005a004c0fa8125001a0da40e3401380260c140188175024a0a0c3144013800e004c006808704e5004e0068001002a0024003800d00021aa401c88090eea1b0c06d80c7065e16640098c550a02079a009c02d001a00043548175024a00e406a856b12ba3ea408886770ca617340d5848c801300243d080070012004c0068e6312fe260c3c38ef504e62bc4003802b0d56393c13a8bdd00f618b2004c007001a00e4000880905221aa426c802f00120092017c007006a00340008015005e0a0c13d402f800e003400084d90d520a4401c8809007a082433b8025805e009201ac029033e00340e280008027003401a8086801b001c009804500b20d0c58388510d4e03cc17d8bdb001a1b0c56680d716ce1fd46a8897e80b3001c009804502520164353885106021dc4146813b05d2263c800901504fa1bdc396868a80b301142c48007008a016409d8013002a001c0068c5500ca1b0c76d850119ca05b4187826702f210c420f80db089e2d3a02cc0450b12001c01e8013002a011400686a90eea04a41468b6712fe3bec79789f10fde1b0c40480d7018e010c197859902f205c433b88ce80a705e43b5404f896212cc13b404d821a0162025c0070b4a169c3014045800e01141858013024a00b40318132808b00c400980150305010e00380d7018e0cbc1144013800e004c1398007002604a41b5804306021dc4174898f2002262c18540438026162400380130616001c1b581f500c605bc4c5401f800e04940ba8233005a03642be8283123a2542009c01f001a010c5668007003e010c07982fb143a0e0409d8bdb06860034159898b12fe260c4e984031dea1b0c09c80d70b32169413785a70fea256c03481b713be004c0068063007a1aac3cb884b008a171c2e081790c86336c10f8d410471011627384a5094e089433582648087001c009812502ea00c414180d88027001c00f8343117e00340218007050601945838175024a1ac45ed86c31796051c6b98dbd01ae166437386e90fea180c01684e701f2171c17d89d105ea253400982150425010e003801f06862c1c018c063007a05d4092802d02ba06844c1895113162ebc1cc8140803f003400f801d86020dac094877105d226444eb898f2002194c4c58edb1a16007401980310086133446f40438506010a018c4e518aa09d44cd800312bd007e006801d06d604a401f801f006225fc3c389d30392001c5e58599094e0034021cf5b0bc100c60038bcb0b323b6c6b98147001a019436187750062010c01080ad02da035c0bc83270c9a2d4c5ba8427084a0602021c0070016137c03284a70066010c02280a1050a1c5c385827d19e629dc3988a78808b2ffc0bc83270c9a2d82021c007094e06c40b389df0c9a0112018c00700162f2c2cc8edb001a019436187750bc205e40218285053209f4155804b004202b401884bd011e03a406b875510c60862025c007001a178432681791ae6129c0bd8b60808b1b9c0844043800e019401986b10eea1e044cd80cb1012218c78187b0803f001c3618033007a018c4c5821b12fe03ac0788919036201140518017003e01a42518cf30b4e1694373858b13e500fe00384e5007e01940a38d730a02012462a8581061e2174067403f800e139436180330eea00f41598063131625fc4c18f2f1dea089401f84a3020a031c00b8041008e0cfc4058c88807f001c27286c3006616642d385a503d606c405380a3003e01a467986e70e0a27cc33680aa803b0dac17f8129005a15344a589511df6402c329898b1d8e0a0c245400d800e003400e80f3063200fc353885109b234ea01fc007003a09cc003801d001a03cc18c82fb05162f6c1a18bb712fe260c3c38403126e1b0c06b87f50d5600ac578848d0f2e09d472782d9099a212c4e480eb0eb2094200ec01d006b0c043b880348077001c18584af019900d609480f6805f092c4fa402580161bf437c884714c50076003801d002a04a4006802b00be093c0998500803b00342c4802b000e))) (q (ReplayFast.packedGroup 6 0x2400280070d5607f43648e64801b0004280400b8b2600260028003000202ba002c00700020c2c0018001000e00140398021001a3b6c0b681790d860024678803300ca002c00a8e1518aa24b426e84e309ae024c67282950536003c15c804f0efa1b745ec400d800e000c00280091b0200040038073094a39bc3c389f513623bec354802b00be0a3c13d899504fe1dc439682e08013001400a80030002001c00280730042002476d816d094a1b0c03281750246315413380e3005a1aa406c843109161dd406d89b301ae193c4e887f50b9500260008003000e001403984a5005205d40918e6f01b226ec00689171ca231a2002c001000e0c2c00380030002001400589cd0012019440384e709be003e000800703ad0026000800717961664004400b8002000c09581ad03c60bc2004c0070006000400480051b020a0c01584d300162bc43558771136226cc3298efb2016274450a800f1eb6000c0008007000a3604091845d17c2077411d832f144d003e0018a4480170004003800305061dd435887df0c161fd41624009800e0004001800b009227345e582830056166400482751366274400781790b86171c321864f0fea090c3ac8f70801f001c00180011db635cc0a3850108ba07740838eb9001e01ac33686028013000c00380010e1212cc2588edb17961b0c00287750d6221840f787df006e1f6c04b4005800e00041858003000e002c0ba80050012004c65f8243003e2024484817b0c1a0932009c0010c9a0a0c3a58257170a1b3c5b040098002000c004845d03ba395a007c0070002000c5e58439046a06ec02540098006001c0008bcb0b321b0c014800502ea048c14180d9013a098c35887f51376040c01240058002000c00280650506315408e81fb0326139401c80a50c9e065c00782131a16245c4ec8ac8800b000c000800702462f2c2cc86c302ea0a0c06c8005039a077474d894b122e3ea44ec816b0b860cbc32780da800b00040018007000a13cc008817502460a0c06c86b1096212cc17740058006001c000817502460a0c06c86b1009227342808709179612c425982ef03ba078c0cc804b0c322c22000c007002e00040ea8013007a13dc0f0836d04e500060038009002e000401189b11df60152000c0030026129c0048017031a075400c803d0002047427b86ab080224fc3c38f2f11be122c2668005015207640b840178006001c004801919e2004c00d823100c600f400a82b309ee007405e874b1ece26fc04f8017100e133429c853b094a19440c24023917a004a00dc013002a000c00c811d0026129c0048cf109ee0074325874b00463d9c4df801b1a9e14d2011c003000e004c27b8019056604744e68063001233c4019803d018602f40f281cd01d611745888b5d046a00c4045860f00962d0a00ec0070006006408e80091b02018c0918cf1048632fc57283e305f60c8c1b288b70ee2319200cc01300ba0064017801d00120a4c009401d800e006402e80130012007415780551dbe015a00ec01900ba004c00082b500ae24fc3c38af08037192c3a5853c8033001c00180130012360402e803d09ee0acc372850d127d004e00180130012006400d88b10ee213e200dc003010e22c200cc0070026002400c84a50056006c35582bb1c9d006e003827b000100660038013056a017400481d5007a01dc27980c3059224f2009c0070006004c0048019013e12bc089801719bd00660038003002600246c08123007a0acc00c87710d5600d40bc81cf003a076c031801b0ab209040f48d0b127e005c2018071100e377c011401b8016001c00180090026018c0ed80351b021dc415986c319e200cc01880390036090c01181890162029c04580670aae135c251804b1ee63dc43e988390635008e0018007039e05e4091828500462ebc19f881512fe009c797859903d500e600185b6803b001c00180130566048c01e84f300c6030c49f893d003a3b3c2a38baf050a01c201ac007000600246c0877100260acc67881930222018c00d8bde8047001c0018013024600f4142829505362ebc027897f008e3cbc6858168803b000c0048cf1007a24fc49e8f2f1d9e05a45d78d0b050a022a00dc8490e8a24a43ab870c8033000c0038013056600246788033024600f41918039003a076c25284b100c6006c0bc81cf02a200640958d0b03be0904327803104862024011401b800e000c00480130d8633c4019845d16220444018801b000600d2018c29700d2028a00ec003000e1dd415986c3024600f42798031039e018c061893f1e5e007201cc007000636040918861023a026c01f40318006001c27d800900261b0c678845d1622064c08880391016006e407801b0946000c191858b0f4600c200dc00319e2006c020804701160a6c2ef897a8073000c588845d09f600d66788023800e000c01187750d86031c191858b0f5600c6025837907c1008e00380030eea1b0c06383230f62162c42f804a8027001c00180091b02004c01d80228027000c00381230012360402e803d00561a4c4ae8137136214344fa897f0d86004c3ba8323021605dc00ec1eb05ba014a009c02b00ba00f43558e4f044e123403d82b316ca1272006c0030626004a004c009007a018c0118201094a001c13980230ee20c0c48981250d56068450a80ba8013001c0928175001a) (q (ReplayFast.packedGroup 2 0xc2c0008003000a0024005818d001a129400780090002001400386ab001600342528011159a00ac0da40118012001c0018005056200342528771034e2cc41b6815f12fe00cc6788164801b0004003830b00060004002800900220a0c005818d001a003e00a800f00ca2b34403812906da1dc468681c8801f) (ReplayFast.packedGroup 0 0x70002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  intro h11 h21 h34 h35 h55 h76 h106
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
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
  have u98 := (R u34 Z1712 34)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3068,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z786,Z3821,Z786,Z786⟩,⟨Z1572,Z5232,Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z5834,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z270,Z3210,Z270,Z270⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),Z4698,(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨Z1658,Z5430,Z1658,Z1658⟩,Z2486⟩,⟨⟨Z384,Z3309,Z384,Z384⟩,⟨Z1295,Z4899,Z1295,Z1295⟩,⟨(R u99 Z2010 99),Z5561,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2762⟩,⟨⟨(R u45 Z622 45),Z3522,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1486,(R Z5044 u76 76),Z1486,Z1486⟩,⟨(R u106 Z2166 106),Z5698,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3094,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z807,Z3855,Z807,Z807⟩,⟨Z1588,Z5274,Z1588,Z1588⟩,⟨(R u45 Z2383 45),Z5868,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z294,(R Z3259 u119 119),Z294,Z294⟩,⟨Z1122,Z4775,Z1122,Z1122⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5460,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z405,Z3325,Z405,Z405⟩,⟨Z1332,(R Z4934 u76 76),Z1332,Z1332⟩,⟨Z2041,Z5598,Z2041,Z2041⟩,Z2782⟩,⟨⟨Z694,Z3608,Z694,Z694⟩,⟨Z1509,Z5078,Z1509,Z1509⟩,⟨(R u99 Z2220 99),Z5739,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2983⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u109 Z3147 109),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u20 Z895 20),Z3890,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1604,Z5319,Z1604,Z1604⟩,⟨(R u109 Z2424 109),Z5890,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z325,Z3275,Z325,Z325⟩,⟨(R Z1180 u119 119),Z4811,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u109 Z1905 109),Z5486,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R Z483 u42 42),Z3386,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1378,(R Z4982 u76 76),Z1378,Z1378⟩,⟨Z2057,Z5622,Z2057,Z2057⟩,(R u55 (R Z2813 u53 53) 55)⟩,⟨⟨Z716,Z3690,Z716,Z716⟩,⟨Z1527,Z5143,Z1527,Z1527⟩,⟨(R Z2263 u42 42),Z5760,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3193,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1009 84),Z4406,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1638,Z5368,Z1638,Z1638⟩,Z2469⟩,⟨⟨Z348,Z3291,Z348,Z348⟩,⟨Z1236,Z4858,Z1236,Z1236⟩,⟨Z1964,Z5516,Z1964,Z1964⟩,(R u84 Z2673 84)⟩,⟨⟨(R u11 Z529 11),Z3430,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u84 Z1435 84),(R Z5016 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2074,Z5650,Z2074,Z2074⟩,(R Z2887 u119 119)⟩,⟨⟨Z760,Z3760,Z760,Z760⟩,⟨Z1549,Z5190,Z1549,Z1549⟩,⟨(R u45 Z2297 45),Z5807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3079,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,Z3825,Z791,Z791⟩,⟨Z1576,Z5247,Z1576,Z1576⟩,⟨(R u45 Z2333 45),Z5854,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,(R u55 Z3220 55),Z277,Z277⟩,⟨(R u21 Z1082 21),(R Z4738 u76 76),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5440,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u49 Z2496 49)⟩,⟨⟨Z389,Z3313,Z389,Z389⟩,⟨Z1315,(R Z4913 u76 76),Z1315,Z1315⟩,⟨(R Z2027 u119 119),Z5578,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2769⟩,⟨⟨(R u109 Z654 109),Z3553,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1497 u85 85),(R Z5049 u76 76),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u106 Z2178 106),Z5704,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2950⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3101,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z818,Z3860,Z818,Z818⟩,⟨Z1592,Z5288,Z1592,Z1592⟩,⟨(R u45 Z2394 45),Z5873,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z298,(R Z3263 u119 119),Z298,Z298⟩,⟨(R Z1126 u85 85),Z4784,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u34 Z1832 34),Z5464,(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3331,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1338,(R Z4946 u76 76),Z1338,Z1338⟩,⟨Z2045,Z5605,Z2045,Z2045⟩,Z2786⟩,⟨⟨Z700,Z3613,Z700,Z700⟩,⟨Z1513,Z5098,Z1513,Z1513⟩,⟨(R Z2238 u75 75),Z5743,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u106 Z2988 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3169,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z934,(R Z4102 u76 76),Z934,Z934⟩,⟨Z1610,Z5329,Z1610,Z1610⟩,Z2449⟩,⟨⟨Z331,Z3279,Z331,Z331⟩,⟨(R u84 Z1209 84),Z4824,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u109 Z1917 109),Z5497,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2628⟩,⟨⟨(R u106 Z495 106),Z3395,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1388 u75 75),(R Z4988 u76 76),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2061,Z5638,Z2061,Z2061⟩,(R u55 Z2845 55)⟩,⟨⟨Z720,Z3696,Z720,Z720⟩,⟨Z1532,Z5149,Z1532,Z1532⟩,⟨Z2267,Z5766,Z2267,Z2267⟩,Z3022⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1014 84),Z4454,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1644,Z5372,Z1644,Z1644⟩,Z2474⟩,⟨⟨Z352,Z3295,Z352,Z352⟩,⟨(R Z1260 u17 17),Z4872,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z1971 u98 98),Z5527,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u11 Z534 11),Z3456,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R u21 Z1449 21),(R Z5020 u76 76),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2078,Z5658,Z2078,Z2078⟩,(R Z2891 u119 119)⟩,⟨⟨(R Z772 u75 75),Z3769,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z5813,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3083,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,Z3843,Z795,Z795⟩,⟨Z1580,Z5263,Z1580,Z1580⟩,⟨(R u109 Z2358 109),Z5859,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z286,Z3238,Z286,Z286⟩,⟨Z1096,(R Z4747 u76 76),Z1096,Z1096⟩,⟨(R u99 Z1797 99),Z5448,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 Z2508 113)⟩,⟨⟨Z394,Z3317,Z394,Z394⟩,⟨Z1320,(R Z4924 u76 76),Z1320,Z1320⟩,⟨Z2033,Z5583,Z2033,Z2033⟩,Z2773⟩,⟨⟨(R u109 Z663 109),Z3560,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1501,(R Z5053 u76 76),Z1501,Z1501⟩,⟨(R u106 Z2185 106),Z5712,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3108 45),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z825 u76 76),Z3874,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1596,Z5304,Z1596,Z1596⟩,⟨(R u109 Z2410 109),Z5879,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z308,Z3267,Z308,Z308⟩,⟨(R u55 (R u21 Z1144 21) 55),Z4795,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨(R u99 Z1850 99),Z5469,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z449 65),Z3373,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u11 Z1353 11),(R Z4954 u76 76),(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨Z2049,Z5611,Z2049,Z2049⟩,(R u55 Z2796 55)⟩,⟨⟨Z708,Z3632,Z708,Z708⟩,⟨Z1518,Z5121,Z1518,Z1518⟩,⟨Z2249,Z5750,Z2249,Z2249⟩,Z2994⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3176,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z970 84),Z4294,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1627,Z5348,Z1627,Z1627⟩,Z2455⟩,⟨⟨Z336,Z3283,Z336,Z336⟩,⟨(R u84 Z1219 84),Z4835,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u34 Z1936 34),Z5503,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u20 Z2648 20)⟩,⟨⟨(R Z506 u76 76),Z3417,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1396 20),(R Z4996 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2065,Z5642,Z2065,Z2065⟩,Z2854⟩,⟨⟨(R u11 Z730 11),Z3726,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1537,Z5164,Z1537,Z1537⟩,⟨(R u106 Z2271 106),Z5781,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3026⟩⟩,⟨⟨⟨Z247,Z3202,Z247,Z247⟩,⟨(R u84 Z1018 84),Z4550,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1648,Z5392,Z1648,Z1648⟩,Z2478⟩,⟨⟨Z362,Z3299,Z362,Z362⟩,⟨Z1282,Z4880,Z1282,Z1282⟩,⟨(R Z1976 u98 98),Z5546,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2751⟩,⟨⟨(R u11 Z538 11),Z3471,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u21 Z1465 21),(R Z5026 u76 76),(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨Z2082,Z5664,Z2082,Z2082⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z776 u75 75),Z3810,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1557,Z5214,Z1557,Z1557⟩,⟨(R u109 Z2319 109),Z5824,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,Z3850,Z801,Z801⟩,⟨Z1584,Z5267,Z1584,Z1584⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5864,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z290,Z3247,Z290,Z290⟩,⟨Z1118,Z4764,Z1118,Z1118⟩,⟨(R u99 Z1809 99),Z5453,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u113 Z2514 113)⟩,⟨⟨Z401,Z3321,Z401,Z401⟩,⟨Z1324,(R Z4929 u76 76),Z1324,Z1324⟩,⟨Z2037,Z5592,Z2037,Z2037⟩,Z2777⟩,⟨⟨Z682,Z3598,Z682,Z682⟩,⟨Z1505,Z5062,Z1505,Z1505⟩,⟨Z2189,Z5726,Z2189,Z2189⟩,Z2973⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u109 Z3139 109),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z829 u76 76),Z3882,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1600,Z5311,Z1600,Z1600⟩,⟨(R u109 Z2420 109),Z5885,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z321,Z3271,Z321,Z321⟩,⟨Z1172,Z4805,Z1172,Z1172⟩,⟨Z1861,Z5480,Z1861,Z1861⟩,Z2575⟩,⟨⟨Z471,Z3380,Z471,Z471⟩,⟨(R u11 Z1360 11),(R Z4974 u76 76),(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨Z2053,Z5616,Z2053,Z2053⟩,(R u55 (R Z2808 u53 53) 55)⟩,⟨⟨Z712,Z3639,Z712,Z712⟩,⟨Z1522,Z5129,Z1522,Z1522⟩,⟨Z2259,Z5756,Z2259,Z2259⟩,Z3004⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3186,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u20 Z1004 20),Z4334,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1633,Z5363,Z1633,Z1633⟩,Z2461⟩,⟨⟨Z343,Z3287,Z343,Z343⟩,⟨(R u84 Z1226 84),Z4854,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u34 Z1943 34),Z5508,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u11 Z519 11),Z3424,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u84 Z1422 84),(R Z5007 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2069,Z5646,Z2069,Z2069⟩,Z2880⟩,⟨⟨Z752,Z3732,Z752,Z752⟩,⟨Z1542,Z5183,Z1542,Z1542⟩,⟨(R u106 Z2280 106),Z5787,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3033⟩⟩,⟨⟨⟨Z263,Z3206,Z263,Z263⟩,⟨(R u21 Z1025 21),Z4586,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1654,Z5415,Z1654,Z1654⟩,Z2482⟩,⟨⟨Z380,Z3304,Z380,Z380⟩,⟨Z1287,Z4894,Z1287,Z1287⟩,⟨(R u55 Z1997 55),Z5555,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z2757 u53 53)⟩,⟨⟨(R u11 Z572 11),Z3512,(R u11 Z572 11),(R u11 Z572 11)⟩,⟨Z1477,(R Z5033 u76 76),Z1477,Z1477⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5677,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z782,Z3816,Z782,Z782⟩,⟨Z1563,Z5219,Z1563,Z1563⟩,⟨(R u109 Z2323 109),Z5829,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3069,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z788,Z3822,Z788,Z788⟩,⟨Z1573,Z5235,Z1573,Z1573⟩,⟨(R u109 Z2328 109),Z5835,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z271,Z3211,Z271,Z271⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),Z4702,(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R u34 Z1724 34),Z5432,(R u34 Z1724 34),(R u34 Z1724 34)⟩,Z2487⟩,⟨⟨Z386,Z3310,Z386,Z386⟩,⟨Z1298,Z4900,Z1298,Z1298⟩,⟨Z2012,Z5563,Z2012,Z2012⟩,Z2763⟩,⟨⟨(R u45 Z628 45),Z3524,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1494 u85 85),(R Z5045 u76 76),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u106 Z2172 106),Z5699,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3095,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z811,Z3856,Z811,Z811⟩,⟨Z1589,Z5281,Z1589,Z1589⟩,⟨(R u45 Z2384 45),Z5869,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z295,Z3260,Z295,Z295⟩,⟨(R Z1123 u85 85),Z4779,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5461,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2522⟩,⟨⟨Z406,Z3326,Z406,Z406⟩,⟨Z1333,(R Z4935 u76 76),Z1333,Z1333⟩,⟨Z2042,Z5602,Z2042,Z2042⟩,Z2783⟩,⟨⟨Z697,Z3609,Z697,Z697⟩,⟨Z1510,Z5080,Z1510,Z1510⟩,⟨(R u99 Z2223 99),Z5740,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u106 Z2984 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 Z3151 109),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z897 20),Z3891,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1605,Z5322,Z1605,Z1605⟩,Z2435⟩,⟨⟨Z326,Z3276,Z326,Z326⟩,⟨(R (R Z1181 u85 85) u119 119),Z4812,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R u109 Z1906 109),Z5487,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R Z484 u42 42),Z3388,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1380,(R Z4985 u76 76),Z1380,Z1380⟩,⟨Z2058,Z5624,Z2058,Z2058⟩,Z2840⟩,⟨⟨Z717,Z3691,Z717,Z717⟩,⟨Z1528,Z5144,Z1528,Z1528⟩,⟨(R Z2264 u42 42),Z5762,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3012⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3195,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1010 84),Z4422,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1640,Z5369,Z1640,Z1640⟩,Z2470⟩,⟨⟨Z349,Z3292,Z349,Z349⟩,⟨(R Z1256 u17 17),Z4860,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1965,Z5520,Z1965,Z1965⟩,(R u84 Z2674 84)⟩,⟨⟨(R u11 Z531 11),Z3433,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u84 Z1438 84),(R Z5017 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2075,Z5651,Z2075,Z2075⟩,(R Z2888 u119 119)⟩,⟨⟨Z764,Z3761,Z764,Z764⟩,⟨Z1550,Z5191,Z1550,Z1550⟩,⟨(R u45 Z2312 45),Z5808,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z792,Z3829,Z792,Z792⟩,⟨Z1577,Z5254,Z1577,Z1577⟩,⟨(R u45 Z2339 45),Z5855,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z282,(R u55 Z3222 55),Z282,Z282⟩,⟨(R u21 Z1084 21),(R Z4740 u76 76),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5441,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u53 53)⟩,⟨⟨Z390,Z3314,Z390,Z390⟩,⟨Z1317,(R Z4915 u76 76),Z1317,Z1317⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,Z2770⟩,⟨⟨(R u109 Z657 109),Z3555,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1498 u85 85),(R Z5050 u76 76),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u106 Z2181 106),Z5706,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z2959⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3102,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z819,Z3861,Z819,Z819⟩,⟨Z1593,Z5289,Z1593,Z1593⟩,⟨(R u45 Z2396 45),Z5874,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z299,Z3264,Z299,Z299⟩,⟨Z1129,Z4788,Z1129,Z1129⟩,⟨(R u34 Z1833 34),Z5465,(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨(R u65 Z437 65),Z3337,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1339,(R Z4947 u76 76),Z1339,Z1339⟩,⟨Z2046,Z5606,Z2046,Z2046⟩,(R u55 Z2792 55)⟩,⟨⟨Z702,Z3614,Z702,Z702⟩,⟨Z1515,Z5100,Z1515,Z1515⟩,⟨Z2242,Z5746,Z2242,Z2242⟩,(R u106 Z2989 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3171,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z967 84),Z4234,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1616,Z5341,Z1616,Z1616⟩,Z2452⟩,⟨⟨Z333,Z3280,Z333,Z333⟩,⟨(R u84 Z1213 84),Z4827,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1920 u97 97),Z5498,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u20 Z2638 20)⟩,⟨⟨(R u106 Z503 106),Z3412,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1390 u75 75),(R Z4989 u76 76),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2062,Z5639,Z2062,Z2062⟩,(R u55 Z2848 55)⟩,⟨⟨Z723,Z3703,Z723,Z723⟩,⟨Z1534,Z5152,Z1534,Z1534⟩,⟨(R Z2268 u42 42),Z5774,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3199,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1015 84),Z4494,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1645,Z5374,Z1645,Z1645⟩,Z2475⟩,⟨⟨Z353,Z3296,Z353,Z353⟩,⟨(R Z1261 u17 17),Z4877,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1972 u98 98),Z5528,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨(R u11 Z535 11),Z3460,(R u11 Z535 11),(R u11 Z535 11)⟩,⟨(R u21 Z1452 21),(R Z5023 u76 76),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2079,Z5659,Z2079,Z2079⟩,Z2892⟩,⟨⟨(R Z773 u75 75),Z3771,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨(R u109 Z2316 109),Z5814,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z3845,Z798,Z798⟩,⟨Z1581,Z5264,Z1581,Z1581⟩,⟨(R u109 Z2359 109),Z5860,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3241,Z287,Z287⟩,⟨Z1102,(R Z4748 u76 76),Z1102,Z1102⟩,⟨(R u99 Z1798 99),Z5449,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u113 Z2510 113)⟩,⟨⟨Z395,Z3318,Z395,Z395⟩,⟨Z1321,(R Z4925 u76 76),Z1321,Z1321⟩,⟨Z2034,Z5584,Z2034,Z2034⟩,Z2774⟩,⟨⟨(R u109 Z664 109),Z3561,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1502,(R Z5055 u76 76),Z1502,Z1502⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5713,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 Z3115 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z826 u76 76),Z3875,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1597,Z5307,Z1597,Z1597⟩,⟨(R u109 Z2411 109),Z5880,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z309,Z3268,Z309,Z309⟩,⟨(R u55 (R u21 Z1145 21) 55),Z4801,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨(R u99 Z1851 99),Z5472,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z452 65),Z3375,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R Z4955 u76 76),Z1354,Z1354⟩,⟨Z2050,Z5612,Z2050,Z2050⟩,(R u55 Z2797 55)⟩,⟨⟨Z709,Z3633,Z709,Z709⟩,⟨Z1519,Z5122,Z1519,Z1519⟩,⟨Z2250,Z5751,Z2250,Z2250⟩,Z2999⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3180,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z971 84),Z4318,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1629,Z5352,Z1629,Z1629⟩,Z2456⟩,⟨⟨Z340,Z3284,Z340,Z340⟩,⟨(R u84 Z1220 84),Z4838,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u34 Z1937 34),Z5504,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u11 Z516 11),Z3418,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u20 Z1405 20),(R Z4997 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2066,Z5643,Z2066,Z2066⟩,Z2866⟩,⟨⟨Z732,Z3727,Z732,Z732⟩,⟨Z1538,Z5167,Z1538,Z1538⟩,⟨Z2273,Z5782,Z2273,Z2273⟩,Z3028⟩⟩,⟨⟨⟨Z259,Z3203,Z259,Z259⟩,⟨(R u84 Z1019 84),Z4566,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1651,Z5408,Z1651,Z1651⟩,Z2479⟩,⟨⟨Z368,Z3301,Z368,Z368⟩,⟨Z1283,Z4889,Z1283,Z1283⟩,⟨Z1977,Z5547,Z1977,Z1977⟩,Z2754⟩,⟨⟨(R u11 Z566 11),Z3475,(R u11 Z566 11),(R u11 Z566 11)⟩,⟨Z1470,(R Z5030 u76 76),Z1470,Z1470⟩,⟨Z2083,Z5668,Z2083,Z2083⟩,(R u49 Z2908 49)⟩,⟨⟨Z777,Z3811,Z777,Z777⟩,⟨Z1560,Z5216,Z1560,Z1560⟩,⟨(R u109 Z2320 109),Z5826,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3089,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z802,Z3852,Z802,Z802⟩,⟨Z1585,Z5269,Z1585,Z1585⟩,⟨(R u109 Z2363 109),Z5865,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z291,Z3250,Z291,Z291⟩,⟨Z1119,Z4769,Z1119,Z1119⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5456,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z402,Z3322,Z402,Z402⟩,⟨Z1326,(R Z4931 u76 76),Z1326,Z1326⟩,⟨Z2038,Z5593,Z2038,Z2038⟩,Z2778⟩,⟨⟨Z683,Z3601,Z683,Z683⟩,⟨Z1506,Z5064,Z1506,Z1506⟩,⟨(R u11 Z2199 11),Z5727,(R u11 Z2199 11),(R u11 Z2199 11)⟩,(R u106 Z2975 106)⟩⟩,⟨⟨⟨Z88,(R u109 Z3141 109),Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z3887,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1601,Z5315,Z1601,Z1601⟩,⟨(R u109 Z2421 109),Z5886,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z322,Z3272,Z322,Z322⟩,⟨(R (R Z1177 u85 85) u119 119),Z4808,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z1862,Z5483,Z1862,Z1862⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨Z480,Z3382,Z480,Z480⟩,⟨Z1368,(R Z4975 u76 76),Z1368,Z1368⟩,⟨Z2054,Z5619,Z2054,Z2054⟩,(R u55 (R Z2809 u53 53) 55)⟩,⟨⟨Z713,Z3641,Z713,Z713⟩,⟨Z1524,Z5134,Z1524,Z1524⟩,⟨Z2260,Z5757,Z2260,Z2260⟩,Z3005⟩⟩,⟨⟨⟨Z194,Z3188,Z194,Z194⟩,⟨(R u20 Z1006 20),Z4350,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1634,Z5364,Z1634,Z1634⟩,Z2466⟩,⟨⟨Z344,Z3288,Z344,Z344⟩,⟨(R u84 Z1227 84),Z4855,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1953,Z5511,Z1953,Z1953⟩,(R u84 Z2669 84)⟩,⟨⟨(R u11 Z520 11),Z3425,(R u11 Z520 11),(R u11 Z520 11)⟩,⟨(R u84 Z1425 84),(R Z5008 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2070,Z5647,Z2070,Z2070⟩,Z2881⟩,⟨⟨Z753,Z3738,Z753,Z753⟩,⟨Z1545,Z5185,Z1545,Z1545⟩,⟨(R u106 Z2282 106),Z5792,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3035⟩⟩,⟨⟨⟨Z267,Z3207,Z267,Z267⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4614,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1655,Z5416,Z1655,Z1655⟩,Z2483⟩,⟨⟨Z381,Z3306,Z381,Z381⟩,⟨Z1288,Z4896,Z1288,Z1288⟩,⟨(R u99 Z2004 99),Z5556,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R Z2758 u53 53)⟩,⟨⟨(R u11 Z575 11),Z3517,(R u11 Z575 11),(R u11 Z575 11)⟩,⟨Z1479,(R Z5034 u76 76),Z1479,Z1479⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5683,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z783,Z3817,Z783,Z783⟩,⟨Z1565,Z5220,Z1565,Z1565⟩,⟨(R u109 Z2324 109),Z5830,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3077,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z789,Z3823,Z789,Z789⟩,⟨Z1574,Z5241,Z1574,Z1574⟩,⟨(R u45 Z2331 45),Z5836,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z272,(R u55 Z3216 55),Z272,Z272⟩,⟨Z1076,Z4706,Z1076,Z1076⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5437,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,(R u49 Z2490 49)⟩,⟨⟨Z387,Z3311,Z387,Z387⟩,⟨Z1307,Z4902,Z1307,Z1307⟩,⟨(R u99 Z2016 99),Z5573,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2764⟩,⟨⟨(R u45 Z634 45),Z3525,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1495 u85 85),(R Z5047 u76 76),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u106 Z2174 106),Z5702,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨Z35,Z3099,Z35,Z35⟩,⟨Z812,Z3857,Z812,Z812⟩,⟨Z1590,Z5282,Z1590,Z1590⟩,⟨(R u45 Z2385 45),Z5870,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z296,(R Z3261 u119 119),Z296,Z296⟩,⟨(R Z1124 u85 85),Z4780,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1818,Z5462,Z1818,Z1818⟩,(R u49 (R u34 Z2525 34) 49)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3327,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1335,(R Z4936 u76 76),Z1335,Z1335⟩,⟨Z2043,Z5603,Z2043,Z2043⟩,Z2784⟩,⟨⟨Z698,Z3610,Z698,Z698⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨(R u99 Z2229 99),Z5741,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2985⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3153,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z920 84),Z3998,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1606,Z5326,Z1606,Z1606⟩,Z2440⟩,⟨⟨Z329,Z3277,Z329,Z329⟩,⟨(R u20 Z1199 20),Z4821,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u109 Z1911 109),Z5494,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z485 u42 42),Z3390,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1382,(R Z4986 u76 76),Z1382,Z1382⟩,⟨Z2059,Z5627,Z2059,Z2059⟩,(R u55 Z2842 55)⟩,⟨⟨Z718,Z3692,Z718,Z718⟩,⟨Z1529,Z5147,Z1529,Z1529⟩,⟨(R Z2265 u42 42),Z5763,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3020⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3196,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1011 84),Z4446,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1641,Z5370,Z1641,Z1641⟩,Z2472⟩,⟨⟨Z350,Z3293,Z350,Z350⟩,⟨(R Z1257 u17 17),Z4864,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1966,Z5522,Z1966,Z1966⟩,Z2675⟩,⟨⟨(R u11 Z532 11),Z3434,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨Z1447,(R Z5018 u76 76),Z1447,Z1447⟩,⟨Z2076,Z5652,Z2076,Z2076⟩,(R Z2889 u119 119)⟩,⟨⟨Z770,Z3765,Z770,Z770⟩,⟨Z1551,Z5197,Z1551,Z1551⟩,⟨(R u109 Z2313 109),Z5811,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3043⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3081,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z793,Z3830,Z793,Z793⟩,⟨Z1578,Z5255,Z1578,Z1578⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5856,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z284,(R u55 Z3229 55),Z284,Z284⟩,⟨(R u21 Z1085 21),(R Z4745 u76 76),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5442,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,(R u113 Z2506 113)⟩,⟨⟨Z392,Z3315,Z392,Z392⟩,⟨Z1318,(R Z4916 u76 76),Z1318,Z1318⟩,⟨Z2031,Z5581,Z2031,Z2031⟩,Z2771⟩,⟨⟨(R u109 Z659 109),Z3557,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1499 u85 85),(R Z5051 u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5707,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,(R Z2967 u42 42)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3103,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z823,Z3866,Z823,Z823⟩,⟨Z1594,Z5302,Z1594,Z1594⟩,⟨(R u45 Z2397 45),Z5875,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z300,Z3265,Z300,Z300⟩,⟨(R u55 (R u21 Z1133 21) 55),Z4790,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨(R Z1843 u35 35),Z5467,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z440 65),Z3341,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1340,(R Z4948 u76 76),Z1340,Z1340⟩,⟨Z2047,Z5607,Z2047,Z2047⟩,(R u55 Z2794 55)⟩,⟨⟨Z703,Z3615,Z703,Z703⟩,⟨Z1516,Z5101,Z1516,Z1516⟩,⟨Z2247,Z5748,Z2247,Z2247⟩,(R u106 Z2991 106)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3173,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z968 84),Z4254,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1621,Z5346,Z1621,Z1621⟩,Z2453⟩,⟨⟨Z334,Z3281,Z334,Z334⟩,⟨(R u84 Z1214 84),Z4832,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,(R u20 Z2646 20)⟩,⟨⟨(R u106 Z504 106),Z3413,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1391 u75 75),(R Z4990 u76 76),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2063,Z5640,Z2063,Z2063⟩,(R u55 Z2849 55)⟩,⟨⟨Z724,Z3716,Z724,Z724⟩,⟨Z1535,Z5153,Z1535,Z1535⟩,⟨(R u106 Z2269 106),Z5775,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3024⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3200,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1016 84),Z4498,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1646,Z5386,Z1646,Z1646⟩,Z2476⟩,⟨⟨Z355,Z3297,Z355,Z355⟩,⟨Z1262,Z4878,Z1262,Z1262⟩,⟨(R Z1973 u98 98),Z5540,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2734⟩,⟨⟨(R u11 Z536 11),Z3469,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u21 Z1458 21),(R Z5024 u76 76),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2080,Z5661,Z2080,Z2080⟩,Z2893⟩,⟨⟨Z774,Z3773,Z774,Z774⟩,⟨Z1555,Z5212,Z1555,Z1555⟩,⟨(R u109 Z2317 109),Z5815,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3085,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,Z3847,Z799,Z799⟩,⟨Z1582,Z5265,Z1582,Z1582⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5861,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z288,Z3243,Z288,Z288⟩,⟨Z1116,Z4751,Z1116,Z1116⟩,⟨(R u99 Z1799 99),Z5450,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2511 113)⟩,⟨⟨Z399,Z3319,Z399,Z399⟩,⟨Z1322,(R Z4926 u76 76),Z1322,Z1322⟩,⟨Z2035,Z5585,Z2035,Z2035⟩,Z2775⟩,⟨⟨Z665,Z3564,Z665,Z665⟩,⟨Z1503,(R Z5056 u76 76),Z1503,Z1503⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5716,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3134 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z827,Z3880,Z827,Z827⟩,⟨Z1598,Z5308,Z1598,Z1598⟩,⟨(R u109 Z2412 109),Z5881,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z310,Z3269,Z310,Z310⟩,⟨(R u55 Z1149 55),Z4802,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R u99 Z1852 99),Z5476,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z455 u75 75),Z3376,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u11 Z1355 11),(R Z4961 u76 76),(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨Z2051,Z5613,Z2051,Z2051⟩,(R u55 Z2804 55)⟩,⟨⟨Z710,Z3635,Z710,Z710⟩,⟨Z1520,Z5123,Z1520,Z1520⟩,⟨Z2251,Z5752,Z2251,Z2251⟩,Z3000⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3182,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z988,Z4322,Z988,Z988⟩,⟨Z1630,Z5359,Z1630,Z1630⟩,Z2457⟩,⟨⟨Z341,Z3285,Z341,Z341⟩,⟨(R u84 Z1221 84),Z4844,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1940,Z5505,Z1940,Z1940⟩,(R u84 Z2663 84)⟩,⟨⟨(R u11 Z517 11),Z3420,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u20 Z1411 20),(R Z4998 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2067,Z5644,Z2067,Z2067⟩,Z2877⟩,⟨⟨(R u11 Z741 11),Z3729,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1539,Z5168,Z1539,Z1539⟩,⟨Z2274,Z5783,Z2274,Z2274⟩,Z3031⟩⟩,⟨⟨⟨Z261,Z3204,Z261,Z261⟩,⟨(R u84 Z1020 84),Z4570,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1652,Z5411,Z1652,Z1652⟩,Z2480⟩,⟨⟨Z378,Z3302,Z378,Z378⟩,⟨Z1285,Z4890,Z1285,Z1285⟩,⟨(R u55 Z1985 55),Z5548,(R u55 Z1985 55),(R u55 Z1985 55)⟩,(R Z2755 u53 53)⟩,⟨⟨(R u11 Z569 11),Z3509,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨Z1474,(R Z5031 u76 76),Z1474,Z1474⟩,⟨(R (R Z2107 u33 33) u42 42),Z5669,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u113 Z2921 113)⟩,⟨⟨Z778,Z3813,Z778,Z778⟩,⟨Z1561,Z5217,Z1561,Z1561⟩,⟨(R u109 Z2321 109),Z5827,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z803,Z3853,Z803,Z803⟩,⟨Z1586,Z5272,Z1586,Z1586⟩,⟨(R u109 Z2364 109),Z5866,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z292,Z3256,Z292,Z292⟩,⟨Z1120,Z4772,Z1120,Z1120⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5458,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u113 Z2517 113)⟩,⟨⟨Z403,Z3323,Z403,Z403⟩,⟨Z1327,(R Z4932 u76 76),Z1327,Z1327⟩,⟨Z2039,Z5594,Z2039,Z2039⟩,Z2780⟩,⟨⟨Z685,Z3602,Z685,Z685⟩,⟨Z1507,Z5069,Z1507,Z1507⟩,⟨(R Z2210 u35 35),Z5728,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),(R u109 Z3143 109),(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3888,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1602,Z5316,Z1602,Z1602⟩,⟨(R u109 Z2422 109),Z5888,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z323,Z3273,Z323,Z323⟩,⟨(R (R Z1178 u85 85) u119 119),Z4809,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R Z1870 u98 98),Z5484,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨(R Z481 u42 42),Z3384,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1371,(R Z4976 u76 76),Z1371,Z1371⟩,⟨Z2055,Z5620,Z2055,Z2055⟩,(R u55 (R Z2810 u53 53) 55)⟩,⟨⟨Z714,Z3654,Z714,Z714⟩,⟨Z1525,Z5135,Z1525,Z1525⟩,⟨Z2261,Z5758,Z2261,Z2261⟩,Z3006⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3189,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1007 84),Z4366,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1635,Z5365,Z1635,Z1635⟩,Z2467⟩,⟨⟨Z346,Z3289,Z346,Z346⟩,⟨Z1232,Z4856,Z1232,Z1232⟩,⟨Z1954,Z5512,Z1954,Z1954⟩,(R u84 Z2670 84)⟩,⟨⟨(R u11 Z522 11),Z3427,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u84 Z1429 84),(R Z5010 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2072,Z5648,Z2072,Z2072⟩,Z2882⟩,⟨⟨Z758,Z3756,Z758,Z758⟩,⟨Z1547,Z5187,Z1547,Z1547⟩,⟨Z2285,Z5803,Z2285,Z2285⟩,Z3037⟩⟩,⟨⟨⟨Z268,Z3208,Z268,Z268⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z4674,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1656,Z5425,Z1656,Z1656⟩,Z2484⟩,⟨⟨Z382,Z3307,Z382,Z382⟩,⟨Z1292,Z4897,Z1292,Z1292⟩,⟨Z2007,Z5557,Z2007,Z2007⟩,(R Z2759 u53 53)⟩,⟨⟨Z578,Z3519,Z578,Z578⟩,⟨Z1480,(R Z5042 u76 76),Z1480,Z1480⟩,⟨(R u109 Z2122 109),Z5694,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2930 113)⟩,⟨⟨Z784,Z3818,Z784,Z784⟩,⟨Z1570,Z5221,Z1570,Z1570⟩,⟨(R u109 Z2325 109),Z5831,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3078,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z790,Z3824,Z790,Z790⟩,⟨Z1575,Z5244,Z1575,Z1575⟩,⟨(R u45 Z2332 45),Z5853,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z273,Z3218,Z273,Z273⟩,⟨(R u21 Z1079 21),Z4718,(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5438,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,(R u49 Z2492 49)⟩,⟨⟨Z388,Z3312,Z388,Z388⟩,⟨Z1314,(R Z4908 u76 76),Z1314,Z1314⟩,⟨(R u99 Z2021 99),Z5577,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2768⟩,⟨⟨(R u109 Z648 109),Z3530,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1496,(R Z5048 u76 76),Z1496,Z1496⟩,⟨(R u106 Z2175 106),Z5703,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2946⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3100,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z817,Z3858,Z817,Z817⟩,⟨Z1591,Z5287,Z1591,Z1591⟩,⟨(R u45 Z2386 45),Z5871,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z297,(R Z3262 u119 119),Z297,Z297⟩,⟨(R Z1125 u85 85),Z4781,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u34 Z1829 34),Z5463,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u1 Z414 1),Z3328,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,(R Z4941 u76 76),Z1336,Z1336⟩,⟨Z2044,Z5604,Z2044,Z2044⟩,Z2785⟩,⟨⟨Z699,Z3612,Z699,Z699⟩,⟨Z1512,Z5097,Z1512,Z1512⟩,⟨(R u99 Z2232 99),Z5742,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u106 Z2986 106)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3158,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z923 84),(R Z4070 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1609,Z5327,Z1609,Z1609⟩,Z2446⟩,⟨⟨Z330,Z3278,Z330,Z330⟩,⟨(R u20 Z1201 20),Z4823,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u109 Z1912 109),Z5495,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u106 Z492 106),Z3392,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1385,(R Z4987 u76 76),Z1385,Z1385⟩,⟨Z2060,Z5628,Z2060,Z2060⟩,(R u55 Z2843 55)⟩,⟨⟨Z719,Z3694,Z719,Z719⟩,⟨Z1530,Z5148,Z1530,Z1530⟩,⟨(R Z2266 u42 42),Z5764,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3021⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3197,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1012 84),Z4450,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1642,Z5371,Z1642,Z1642⟩,Z2473⟩,⟨⟨Z351,Z3294,Z351,Z351⟩,⟨(R Z1259 u17 17),Z4871,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1970,Z5523,Z1970,Z1970⟩,(R u113 Z2712 113)⟩,⟨⟨(R u11 Z533 11),Z3452,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨Z1448,(R Z5019 u76 76),Z1448,Z1448⟩,⟨Z2077,Z5653,Z2077,Z2077⟩,(R Z2890 u119 119)⟩,⟨⟨(R Z771 u75 75),Z3767,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1552,Z5208,Z1552,Z1552⟩,⟨(R u109 Z2314 109),Z5812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z3842,Z794,Z794⟩,⟨Z1579,Z5258,Z1579,Z1579⟩,⟨(R u109 Z2357 109),Z5857,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z285,Z3234,Z285,Z285⟩,⟨(R u21 Z1086 21),(R Z4746 u76 76),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u99 Z1796 99),Z5443,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2507 113)⟩,⟨⟨Z393,Z3316,Z393,Z393⟩,⟨Z1319,(R Z4922 u76 76),Z1319,Z1319⟩,⟨Z2032,Z5582,Z2032,Z2032⟩,Z2772⟩,⟨⟨(R u109 Z660 109),Z3559,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1500,(R Z5052 u76 76),Z1500,Z1500⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5709,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z824 u76 76),Z3868,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1595,Z5303,Z1595,Z1595⟩,⟨(R u109 Z2409 109),Z5877,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z304,Z3266,Z304,Z304⟩,⟨(R u21 Z1143 21),Z4794,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u99 Z1849 99),Z5468,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z441 65),Z3372,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z4953 u76 76),Z1341,Z1341⟩,⟨Z2048,Z5609,Z2048,Z2048⟩,(R u55 Z2795 55)⟩,⟨⟨Z705,Z3618,Z705,Z705⟩,⟨Z1517,Z5111,Z1517,Z1517⟩,⟨Z2248,Z5749,Z2248,Z2248⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3175,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z969 84),Z4270,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1622,Z5347,Z1622,Z1622⟩,Z2454⟩,⟨⟨Z335,Z3282,Z335,Z335⟩,⟨(R u84 Z1215 84),Z4833,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u34 Z1931 34),Z5502,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u20 Z2647 20)⟩,⟨⟨(R u106 Z505 106),Z3415,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1392 u75 75),(R Z4991 u76 76),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2064,Z5641,Z2064,Z2064⟩,(R u55 Z2850 55)⟩,⟨⟨(R u11 Z729 11),Z3725,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1536,Z5161,Z1536,Z1536⟩,⟨(R u106 Z2270 106),Z5779,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3025⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3201,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u84 Z1017 84),Z4534,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1647,Z5387,Z1647,Z1647⟩,Z2477⟩,⟨⟨Z357,Z3298,Z357,Z357⟩,⟨Z1264,Z4879,Z1264,Z1264⟩,⟨Z1974,Z5542,Z1974,Z1974⟩,Z2748⟩,⟨⟨(R u11 Z537 11),Z3470,(R u11 Z537 11),(R u11 Z537 11)⟩,⟨(R u21 Z1464 21),(R Z5025 u76 76),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2081,Z5662,Z2081,Z2081⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z775 u75 75),Z3774,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1556,Z5213,Z1556,Z1556⟩,⟨(R u109 Z2318 109),Z5823,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3086,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z800,Z3849,Z800,Z800⟩,⟨Z1583,Z5266,Z1583,Z1583⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5863,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z289,Z3244,Z289,Z289⟩,⟨Z1117,Z4753,Z1117,Z1117⟩,⟨(R u99 Z1800 99),Z5452,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 Z2512 113)⟩,⟨⟨Z400,Z3320,Z400,Z400⟩,⟨Z1323,(R Z4927 u76 76),Z1323,Z1323⟩,⟨Z2036,Z5588,Z2036,Z2036⟩,Z2776⟩,⟨⟨Z671,Z3589,Z671,Z671⟩,⟨Z1504,Z5060,Z1504,Z1504⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5721,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3137 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z828 u76 76),Z3881,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1599,Z5309,Z1599,Z1599⟩,⟨(R u109 Z2419 109),Z5884,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z320,Z3270,Z320,Z320⟩,⟨Z1163,Z4804,Z1163,Z1163⟩,⟨(R u99 Z1853 99),Z5477,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z2574 u98 98)⟩,⟨⟨Z459,Z3378,Z459,Z459⟩,⟨(R u11 Z1357 11),(R Z4962 u76 76),(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨Z2052,Z5614,Z2052,Z2052⟩,(R u55 Z2807 55)⟩,⟨⟨Z711,Z3637,Z711,Z711⟩,⟨Z1521,Z5124,Z1521,Z1521⟩,⟨Z2252,Z5755,Z2252,Z2252⟩,Z3003⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3185,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u20 Z1000 20),Z4330,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1631,Z5362,Z1631,Z1631⟩,Z2460⟩,⟨⟨Z342,Z3286,Z342,Z342⟩,⟨(R u84 Z1225 84),Z4848,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u34 Z1942 34),Z5507,(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u11 Z518 11),Z3422,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u20 Z1414 20),(R Z4999 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2068,Z5645,Z2068,Z2068⟩,Z2878⟩,⟨⟨Z748,Z3730,Z748,Z748⟩,⟨Z1541,Z5180,Z1541,Z1541⟩,⟨(R u106 Z2279 106),Z5785,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3032⟩⟩,⟨⟨⟨Z262,Z3205,Z262,Z262⟩,⟨(R u84 Z1022 84),Z4574,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1653,Z5414,Z1653,Z1653⟩,Z2481⟩,⟨⟨Z379,Z3303,Z379,Z379⟩,⟨Z1286,Z4893,Z1286,Z1286⟩,⟨(R u55 Z1987 55),Z5554,(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R Z2756 u53 53)⟩,⟨⟨(R u11 Z571 11),Z3510,(R u11 Z571 11),(R u11 Z571 11)⟩,⟨Z1476,(R Z5032 u76 76),Z1476,Z1476⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5676,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z779,Z3814,Z779,Z779⟩,⟨Z1562,Z5218,Z1562,Z1562⟩,⟨(R u109 Z2322 109),Z5828,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3091,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z805,Z3854,Z805,Z805⟩,⟨Z1587,Z5273,Z1587,Z1587⟩,⟨(R u109 Z2365 109),Z5867,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z293,(R Z3258 u119 119),Z293,Z293⟩,⟨Z1121,Z4773,Z1121,Z1121⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5459,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u113 Z2519 113)⟩,⟨⟨Z404,Z3324,Z404,Z404⟩,⟨Z1331,(R Z4933 u76 76),Z1331,Z1331⟩,⟨Z2040,Z5595,Z2040,Z2040⟩,Z2781⟩,⟨⟨Z688,Z3606,Z688,Z688⟩,⟨Z1508,Z5077,Z1508,Z1508⟩,⟨(R u99 Z2217 99),Z5738,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3145 109),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3889,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1603,Z5318,Z1603,Z1603⟩,⟨(R u109 Z2423 109),Z5889,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z324,Z3274,Z324,Z324⟩,⟨(R (R Z1179 u85 85) u119 119),Z4810,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R u109 Z1899 109),Z5485,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z482 u42 42),Z3385,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1374,(R Z4980 u76 76),Z1374,Z1374⟩,⟨Z2056,Z5621,Z2056,Z2056⟩,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨Z715,Z3689,Z715,Z715⟩,⟨Z1526,Z5137,Z1526,Z1526⟩,⟨Z2262,Z5759,Z2262,Z2262⟩,Z3009⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3191,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1008 84),Z4402,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1636,Z5367,Z1636,Z1636⟩,Z2468⟩,⟨⟨Z347,Z3290,Z347,Z347⟩,⟨Z1235,Z4857,Z1235,Z1235⟩,⟨Z1960,Z5515,Z1960,Z1960⟩,(R u84 Z2672 84)⟩,⟨⟨(R u11 Z524 11),Z3428,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u84 Z1431 84),(R Z5011 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2073,Z5649,Z2073,Z2073⟩,Z2886⟩,⟨⟨Z759,Z3758,Z759,Z759⟩,⟨Z1548,Z5189,Z1548,Z1548⟩,⟨(R Z2293 u76 76),Z5804,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3038⟩⟩,⟨⟨⟨Z269,Z3209,Z269,Z269⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z4694,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨Z1657,Z5428,Z1657,Z1657⟩,Z2485⟩,⟨⟨Z383,Z3308,Z383,Z383⟩,⟨Z1294,Z4898,Z1294,Z1294⟩,⟨(R u99 Z2008 99),Z5560,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2760⟩,⟨⟨Z591,Z3521,Z591,Z591⟩,⟨Z1485,(R Z5043 u76 76),Z1485,Z1485⟩,⟨(R u106 Z2165 106),Z5695,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z785,Z3820,Z785,Z785⟩,⟨Z1571,Z5231,Z1571,Z1571⟩,⟨(R u109 Z2326 109),Z5832,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529141 ok529141)
