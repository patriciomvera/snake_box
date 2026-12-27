import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s527236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 1515685) (lf 9372062977818008420398) (lf 1515685) (lf 1515685)) (lf 44535388872717) (lf 9298226494919463764140)) (node (node (lf 112710479093893) (lf 123156241842200) (lf 112710479093893) (lf 112710479093893)) (node (lf 11289920813158069854226) (lf 2097280) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 8855446076609906966672) (lf 113039213253971786519593046)) (node (node (lf 10403111059) (lf 9298077826646756917264) (lf 10403111059) (lf 10403111059)) (lf 105016045559963) (lf 9224371956932425629850) (lf 9445872513900345131228)) (node (node (lf 88521357615255) (lf 9298167906335885885470) (lf 88521357615255) (lf 88521357615255)) (lf 140200686117023) (lf 1594336947366314084) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965370890) (lf 9298023806540972556346) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 130306960629901) (lf 1144046262184165550)) (node (node (lf 87420906365063) (lf 1008913531800387648) (lf 87420906365063) (lf 87420906365063)) (lf 134702859460787) (lf 2007237) (lf 9372063017957968232630)) (node (node (lf 84023517546408279848181766) (lf 1116987273641295896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 95509714830349899919687724) (lf 16980353181) (lf 140204578889919)) (node (node (lf 8191210140627843072142) (lf 7527136367765052981292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 70922862567457) (lf 7852564549) (lf 3293455))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 9298167925027583557696) (lf 130304812884109) (lf 130304812884109)) (lf 5436465229) (lf 141303419314385)) (node (node (lf 9346855575561) (lf 9297861653864642740240) (lf 9346855575561) (lf 9346855575561)) (lf 135802102669491) (lf 1108007568621101266) (lf 141303956185305)) (node (node (lf 10330573028832560988168) (lf 8855220867485170778140) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 139101174472861) (lf 9371954918370892693662) (lf 70926889590897)) (node (node (lf 123705863954577) (lf 9150666019036560490540) (lf 123705863954577) (lf 123705863954577)) (lf 9445602264933327044768) (lf 925801) (lf 3490077))) (node (node (node (lf 909811796654784651) (lf 3342711) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879702701) (lf 9372063014101892137072) (lf 11879702701) (lf 11879702701)) (lf 6510223377) (lf 68727597867061)) (node (node (lf 114910844559501) (lf 8855220860888101011472) (lf 114910844559501) (lf 114910844559501)) (lf 3825655833) (lf 136354476007638) (lf 2072701)) (node (node (lf 12684861595) (lf 9297933719155262193694) (lf 12684861595) (lf 12684861595)) (lf 34638576148511) (lf 123709890896033) (lf 141304358904033)) (node (node (lf 10847144912193109417990) (lf 8265006131814288850990) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 663621) (lf 62129722466349) (lf 3277107)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 1908913) (lf 8855446060660679245876) (lf 1908913) (lf 1908913)) (lf 100344237589254090412032012) (lf 16175128783)) (node (node (lf 7527046286980976582794) (lf 864785697394393132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 6863008549520194945170) (lf 1990867) (lf 113039213253971785714155574)) (node (node (lf 1482909) (lf 9371909838938003128336) (lf 1482909) (lf 1482909)) (lf 105015911276699) (lf 6510321693) (lf 9335178535360133824700)) (node (node (lf 105014166282391) (lf 7600842279266732589100) (lf 105014166282391) (lf 105014166282391)) (lf 105015642808479) (lf 1876163) (lf 3326211))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 3020201997) (lf 9150593969139103825978) (lf 3020201997) (lf 3020201997)) (lf 1695823) (lf 13577380161132188991568)) (node (node (lf 113810124972175) (lf 1135014321366990912) (lf 113810124972175) (lf 113810124972175)) (lf 12685058213) (lf 5973401623) (lf 2039929)) (node (node (lf 118209782210711) (lf 1117010363385823256) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187765) (lf 6510338079) (lf 9445881521099733975230)) (node (node (lf 18144022437905) (lf 8855301941074556616748) (lf 18144022437905) (lf 18144022437905)) (lf 106115691421857) (lf 15906676933) (lf 3490065))) (node (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 1062952877965025420) (lf 9372026958916594040896) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 7583965263) (lf 7852679219)) (node (node (lf 44532435656717) (lf 8855148803294062952464) (lf 44532435656717) (lf 44532435656717)) (lf 105015642841239) (lf 1777753) (lf 9445854497302812229816)) (node (node (lf 3959660571) (lf 9298023790048298139676) (lf 3959660571) (lf 3959660571)) (lf 7084401006900703232156) (lf 70925010280481) (lf 70926889394241)) (node (node (lf 864779649745649808) (lf 9372062976718496792620) (lf 864779649745649808) (lf 864779649745649808)) (lf 1728707) (lf 1117024664621465828) (lf 3408169))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953460909) (lf 1163278) (lf 12953460909) (lf 12953460909)) (lf 132505178595533) (lf 13724936101522781798452)) (node (node (lf 7674566190327676371080) (lf 8264979093723850162192) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953526455) (lf 104576584825608356753915930) (lf 70926889558077)) (node (node (lf 103914654638221) (lf 9297942726354516951070) (lf 103914654638221) (lf 103914654638221)) (lf 69823216672799) (lf 141302345375905) (lf 9482770506747171700960)) (node (node (lf 15503646887) (lf 9371810776238875213870) (lf 15503646887) (lf 15503646887)) (lf 729169) (lf 110016824881924623630434348) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 8560118009300832780424) (lf 8855301946572114755638) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 112713566560397) (lf 17114652879)) (node (node (lf 43432789811215) (lf 1008901984982138926) (lf 43432789811215) (lf 43432789811215)) (lf 8929061901273685835922) (lf 2007251) (lf 140204444672215)) (node (node (lf 47830433718291) (lf 9371954874934276915216) (lf 47830433718291) (lf 47830433718291)) (lf 1126004373065261210) (lf 15101305037) (lf 14093889002893577470046)) (node (node (lf 105014032031895) (lf 7084360466799689891884) (lf 105014032031895) (lf 105014032031895)) (lf 9371810785588751548574) (lf 1892515) (lf 3244301))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 7315234829) (lf 9298077853035035983936) (lf 7315234829) (lf 7315234829)) (lf 114912858300559) (lf 16175177961)) (node (node (lf 113810124955783) (lf 1080987068958376032) (lf 113810124955783) (lf 113810124955783)) (lf 1499191) (lf 103367511432038939215151126) (lf 70926621122649)) (node (node (lf 963870386419851410) (lf 7084261378811794538524) (lf 963870386419851410) (lf 963870386419851410)) (lf 139100906021045) (lf 17114603743) (lf 70927023841377)) (node (node (lf 35736342732825) (lf 8855355984270085161004) (lf 35736342732825) (lf 35736342732825)) (lf 141300197728441) (lf 1892455) (lf 3277079))) (node (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 9371954913417183887446) (lf 12819243183) (lf 12819243183)) (lf 62127843434513) (lf 16846348531)) (node (node (lf 114908697059469) (lf 7084324422609508073488) (lf 114908697059469) (lf 114908697059469)) (lf 135801968418967) (lf 66526426882073) (lf 8523849851)) (node (node (lf 6862900449933387776138) (lf 9371954881531346681884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1564735) (lf 106390194929471083827036192) (lf 70926084087873)) (node (node (lf 1008911880453079184) (lf 7527109347266800336942) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1459221259950268420) (lf 876619) (lf 3195179))) (node (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817457) (lf 1540156) (lf 16174817457) (lf 16174817457)) (lf 132505178595473) (lf 16980582645)) (node (node (lf 1204243) (lf 8265006115321614434320) (lf 1204243) (lf 1204243)) (lf 16711688377) (lf 1827027) (lf 141304224768237)) (node (node (lf 121508719730829) (lf 8855301933377975222302) (lf 121508719730829) (lf 121508719730829)) (lf 96114251527134608856891422) (lf 9445746397716005126304) (lf 9482770504547611443392)) (node (node (lf 860217) (lf 8855446057362144362542) (lf 860217) (lf 860217)) (lf 12101532535098593280008) (lf 139104127590605) (lf 3211583)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 1342104577880981514) (lf 8855446061760190873654) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 130306960662733) (lf 1144046262452797646)) (node (node (lf 81605370723237347941498886) (lf 878307492667850806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 103916265447603) (lf 1777861) (lf 140204310323415)) (node (node (lf 47832447000599) (lf 9298275985030361579536) (lf 47832447000599) (lf 47832447000599)) (lf 33538661785629) (lf 2072797) (lf 141304358953151)) (node (node (lf 7010483411371519295630) (lf 9150404810258172526636) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1581121) (lf 8929278100447367282850) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 9298122889031309770816) (lf 130304007577741) (lf 130304007577741)) (lf 13893197967) (lf 16175145169)) (node (node (lf 7600842271574581174410) (lf 1144046259834699888) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 65424633258023) (lf 122610110881943) (lf 141303956299961)) (node (node (lf 48932092846103) (lf 7084324429206577840156) (lf 48932092846103) (lf 48932092846103)) (lf 106115557138605) (lf 14967038111) (lf 70927023808577)) (node (node (lf 87046201075363972919820304) (lf 9371909854331165917228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7121298999747529801888) (lf 1908967) (lf 3424537))) (node (node (node (lf 9597722763) (lf 3211639) (lf 9597722763) (lf 9597722763)) (node (lf 855780697969049742) (lf 9298240000213807661152) (lf 855780697969049742) (lf 855780697969049742)) (lf 62128917192781) (lf 16309182643)) (node (node (lf 114910844559503) (lf 9371720687753653223440) (lf 114910844559503) (lf 114910844559503)) (lf 135801968320663) (lf 15101272279) (lf 16980598971)) (node (node (lf 10478164998020239958042) (lf 7084324430306089467934) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 69823350956087) (lf 141302345490641) (lf 141304359002337)) (node (node (lf 1466531) (lf 9150422825756193669166) (lf 1466531) (lf 1466531)) (lf 843855) (lf 1925323) (lf 3326251))) (node (node (node (lf 112709673787531) (lf 1008895936393117712) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284441139) (lf 1769560) (lf 32439284441139) (lf 32439284441139)) (lf 132506252353681) (lf 16980549813)) (node (node (lf 1237139) (lf 9371810759746200797200) (lf 1237139) (lf 1237139)) (lf 4228358203) (lf 1728715) (lf 141304224653501)) (node (node (lf 34636831121431) (lf 7600977379558972555294) (lf 34636831121431) (lf 34636831121431)) (lf 140200686117051) (lf 942181) (lf 3195139)) (node (node (lf 1515687) (lf 9150666020136072118318) (lf 1515687) (lf 1515687)) (lf 13893197963) (lf 9298240007368016167116) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 1908901) (lf 9298023803242437673012) (lf 1908901) (lf 1908901)) (lf 59928820162573) (lf 9298240007367613317292)) (node (node (lf 6346382602072256233604) (lf 1008895937198424092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11289920815357093109778) (lf 1080987069898670224) (lf 113039213253971786519593014)) (node (node (lf 12013723795) (lf 8265069165716397735952) (lf 12013723795) (lf 12013723795)) (lf 138001528627387) (lf 1810525) (lf 9445872513900345131196)) (node (node (lf 88521357615247) (lf 6862972516317008347180) (lf 88521357615247) (lf 88521357615247)) (lf 105015911309471) (lf 1892581) (lf 3285391))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9371810782835944980538) (lf 1417261) (lf 1417261)) (lf 8117504253868195217548) (lf 1144042963649282222)) (node (node (lf 96216999387271) (lf 1080969474624847936) (lf 96216999387271) (lf 96216999387271)) (lf 12148170917) (lf 1098999269854691524) (lf 9150697582724241866934)) (node (node (lf 84023517546408279781031942) (lf 837765192095219736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 95509714830349899919622172) (lf 6510338135) (lf 17114816703)) (node (node (lf 8191210140077751713934) (lf 7600923344060025405484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 96716463925156082222497824) (lf 15906709733) (lf 3326223))) (node (node (node (lf 747680011046158471) (lf 3342701) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 846773498580074636) (lf 9371954901322555981888) (lf 846773498580074636) (lf 846773498580074636)) (lf 53331750412365) (lf 9445818463007429755056)) (node (node (lf 18143082831885) (lf 6420178585559972954128) (lf 18143082831885) (lf 18143082831885)) (lf 105015777091735) (lf 999917878962176150) (lf 141303956054201)) (node (node (lf 84628054252200188107210760) (lf 9371729701549977747484) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100905971885) (lf 1843297) (lf 70926889590881)) (node (node (lf 123708011454623) (lf 9298239971626505338924) (lf 123708011454623) (lf 123708011454623)) (lf 9445602263833815416992) (lf 991337) (lf 3359007))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 9372081028500401651824) (lf 12953460911) (lf 12953460911)) (lf 7583965201) (lf 13724936103172250681444)) (node (node (lf 114909770817673) (lf 9150368766067990708240) (lf 114909770817673) (lf 114909770817673)) (lf 3825639449) (lf 778333) (lf 68727732084845)) (node (node (lf 103914386186381) (lf 9371720695450234617886) (lf 103914386186381) (lf 103914386186381)) (lf 69823216705583) (lf 141302345441489) (lf 141304224751841)) (node (node (lf 12282355879) (lf 8855301942174068244526) (lf 12282355879) (lf 12282355879)) (lf 729157) (lf 110016824881924623630630988) (lf 3309875)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 1515657) (lf 9150593965840568942644) (lf 1515657) (lf 1515657)) (lf 114912724082885) (lf 17114734799)) (node (node (lf 7527046286980775231620) (lf 878307491996762156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8929061901273753084066) (lf 14564352197) (lf 113039213249465437307715638)) (node (node (lf 1482885) (lf 8855446040869469945872) (lf 1482885) (lf 1482885)) (lf 138001528610995) (lf 6241755165) (lf 9445872510601273245884)) (node (node (lf 122606352326807) (lf 8855220876281263800364) (lf 122606352326807) (lf 122606352326807)) (lf 140200551833775) (lf 1925351) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 7315234853) (lf 9298167921729048674362) (lf 7315234853) (lf 7315234853)) (lf 5436465167) (lf 13577312604388730732592)) (node (node (lf 113811198713999) (lf 1144019869408149568) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 65426915254295) (lf 70926621139061)) (node (node (lf 118209782145159) (lf 1135024762163740696) (lf 118209782145159) (lf 118209782145159)) (lf 106115557187757) (lf 8523604055) (lf 2105473)) (node (node (lf 35736342749209) (lf 9150449846254446313516) (lf 35736342749209) (lf 35736342749209)) (lf 141300197744829) (lf 15906676901) (lf 3162391))) (node (node (node (lf 204809) (lf 3178869) (lf 204809) (lf 204809)) (node (lf 1062952877763625100) (lf 9298276011418640646208) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5436465169) (lf 7986896947)) (node (node (lf 82209907429036952849055752) (lf 9297870661063897497616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 135802505322675) (lf 6510288983) (lf 9187586568371679461560)) (node (node (lf 10671595675) (lf 9371810766343270563868) (lf 10671595675) (lf 10671595675)) (lf 9298023808194401697948) (lf 70925010214945) (lf 70926621089889)) (node (node (lf 1008894837821505680) (lf 8264961095818015064110) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1613893) (lf 1925227) (lf 3457321))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 1228822) (lf 11879686289) (lf 11879686289)) (lf 114912858316945) (lf 13724936103172250566708)) (node (node (lf 7674638247921714299016) (lf 8855274904083629555728) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711622839) (lf 1827037) (lf 70926889492541)) (node (node (lf 12684861581) (lf 7084369466302363254814) (lf 12684861581) (lf 12684861581)) (lf 69823216607263) (lf 9445746397716005191888) (lf 9482770506747171700928)) (node (node (lf 8486322024707295297670) (lf 8855355985369596788782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 860249) (lf 110016824868412175078228012) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 3959808045) (lf 9150449851752004452406) (lf 3959808045) (lf 3959808045)) (lf 121510062301381) (lf 17114652847)) (node (node (lf 43433863667727) (lf 1008913530592428078) (lf 43433863667727) (lf 43433863667727)) (lf 1482805) (lf 14832836805) (lf 140204444672183)) (node (node (lf 30238650343447) (lf 9150666003643397701648) (lf 30238650343447) (lf 30238650343447)) (lf 1126004372998078618) (lf 16980386013) (lf 14093889002893577273406)) (node (node (lf 105014031999119) (lf 7896017206044386557996) (lf 105014031999119) (lf 105014031999119)) (lf 9371810785588751483038) (lf 1990891) (lf 3260685))) (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 9371864829330008408128) (lf 59927477723149) (lf 59927477723149)) (lf 14966989007) (lf 17248952557)) (node (node (lf 6420178585566483398790) (lf 1144037461594194016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 65424767508531) (lf 135804250415315) (lf 113643749955258445145505848)) (node (node (lf 963870385950048390) (lf 7895918118056491204636) (lf 963870385950048390) (lf 963870385950048390)) (lf 103916399599773) (lf 15101321375) (lf 70927023841345)) (node (node (lf 53328528777241) (lf 9371864818334892130348) (lf 53328528777241) (lf 53328528777241)) (lf 106115557105825) (lf 860263) (lf 3326231))) (node (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 11879702671) (lf 9372026971011221946454) (lf 11879702671) (lf 11879702671)) (lf 6510223437) (lf 16577880275)) (node (node (lf 114908697059465) (lf 8264916043329066860560) (lf 114908697059465) (lf 114908697059465)) (lf 105015642742935) (lf 6510288921) (lf 17114833147)) (node (node (lf 1286173) (lf 9372026939125384740892) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 106390194929469984315408416) (lf 116061638510497148659564608)) (node (node (lf 1008911880453062800) (lf 7600896323561772761134) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 13758931077) (lf 1941739) (lf 3244331))) (node (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174686353) (lf 1556542) (lf 16174686353) (lf 16174686353)) (lf 132506252353741) (lf 139104933028021)) (node (node (lf 3422740499) (lf 8855301925681393827856) (lf 3422740499) (lf 3422740499)) (lf 1116998273120780468) (lf 1827019) (lf 141304224768189)) (node (node (lf 8117414157133615939724) (lf 9150449838557864919070) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 96114251527134608856825886) (lf 9445746397715736690848) (lf 9482761497348356702400)) (node (node (lf 89464347826477860477239304) (lf 9150593962542034059310) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (lf 13893214411) (lf 139104127590573) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 1342130966965370924) (lf 7527136375461634375738) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 121510062301325) (lf 1144046262452797614)) (node (node (lf 81605370723245044590043146) (lf 864793393975787578) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (lf 12416622771) (lf 2007257) (lf 140204310192311)) (node (node (lf 47832447049751) (lf 9372062961325334003728) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 1810589) (lf 17249067231)) (node (node (lf 8191075032088930599054) (lf 7084387488397454164012) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356260897) (lf 1876069) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 9371909865326282195008) (lf 103915460010125) (lf 103915460010125)) (lf 14966972559) (lf 17248952529)) (node (node (lf 7600842271574581174406) (lf 1116971880478343184) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 65424633258007) (lf 135804250415255) (lf 136905775456473)) (node (node (lf 10330428900450345598984) (lf 9150359765465805717532) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115557138589) (lf 17114587343) (lf 70927023743073)) (node (node (lf 88521357631633) (lf 8855446056262632734764) (lf 88521357631633) (lf 88521357631633)) (lf 9445602264933595545776) (lf 2023655) (lf 3473689))) (node (node (node (lf 10403029131) (lf 3228023) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9372026976508780085344) (lf 1450033) (lf 1450033)) (lf 53331750395921) (lf 9224480056519836713138)) (node (node (lf 114908697043081) (lf 6862972500923845558288) (lf 114908697043081) (lf 114908697043081)) (lf 9076653869361651925158) (lf 16711885015) (lf 17114816755)) (node (node (lf 88521223397517) (lf 7527046288075924013086) (lf 88521223397517) (lf 88521223397517)) (lf 35738356146207) (lf 123710025113761) (lf 141304358969585)) (node (node (lf 11611185285) (lf 9297996778346138517550) (lf 11611185285) (lf 11611185285)) (lf 843863) (lf 1941613) (lf 3162419))) (node (node (node (lf 95118293049483) (lf 1008913528579162128) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439150206995) (lf 1933420) (lf 32439150206995) (lf 32439150206995)) (lf 1080987069898670284) (lf 2023543)) (node (node (lf 1269907) (lf 8265060158517142978576) (lf 1269907) (lf 1269907)) (lf 4094124083) (lf 2056403) (lf 141304224522429)) (node (node (lf 34636831121423) (lf 9298077834343338311710) (lf 34636831121423) (lf 34636831121423)) (lf 106115691372703) (lf 876647) (lf 3219847)) (node (node (lf 1368201) (lf 9298239972726016966702) (lf 1368201) (lf 1368201)) (lf 8634004080183119200394) (lf 9298240007368016167084) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 1515697) (lf 9371810779537410097204) (lf 1515697) (lf 1515697)) (lf 51132458639373) (lf 17114734827)) (node (node (lf 7526974222789667537028) (lf 878307491057238046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11289920815357227327506) (lf 1080987069898653840) (lf 113039213253971786519461942)) (node (node (lf 1286291) (lf 8855364976076177129488) (lf 1286291) (lf 1286291)) (lf 103916399648923) (lf 6510321741) (lf 9445872513900345000124)) (node (node (lf 105014166282395) (lf 7084333445201925619756) (lf 105014166282395) (lf 105014166282395)) (lf 105015911243935) (lf 1925349) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 9371909862027747311674) (lf 3288702989) (lf 3288702989)) (lf 8707854109071898132620) (lf 1974385)) (node (node (lf 113809185431687) (lf 1080971125838446656) (lf 113809185431687) (lf 113809185431687)) (lf 16443154611) (lf 1761367) (lf 9372063017957162926262)) (node (node (lf 100615985488007) (lf 1135012667535654936) (lf 100615985488007) (lf 100615985488007)) (lf 95509714816837451367415836) (lf 6510338127) (lf 17114783967)) (node (node (lf 1318945) (lf 7896071249239915102252) (lf 1318945) (lf 1318945)) (lf 106115691421881) (lf 15638241477) (lf 3408145))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 1062952877965025444) (lf 9150666030031676768320) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 62127843434573) (lf 1990771)) (node (node (lf 44531361898509) (lf 7084261372214724771856) (lf 44531361898509) (lf 44531361898509)) (lf 135802505339063) (lf 1108004270019068054) (lf 9445854497302812360920)) (node (node (lf 10330573028833030774792) (lf 8265006121918684200988) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 139100905971869) (lf 70925010313249) (lf 70926889525345)) (node (node (lf 123705863938193) (lf 9372026947921477763116) (lf 123705863938193) (lf 123705863938193)) (lf 1614019) (lf 16712016103) (lf 3277089))) (node (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 9372081032898448162936) (lf 11879702673) (lf 11879702673)) (lf 62128917192721) (lf 112434676557187077582389300)) (node (node (lf 114910844690577) (lf 9371729694952907980816) (lf 114910844690577) (lf 114910844690577)) (lf 4362543129) (lf 761939) (lf 70926889558125)) (node (node (lf 10805813389) (lf 7084333437505344225310) (lf 10805813389) (lf 10805813389)) (lf 34638307647519) (lf 123709622460577) (lf 141304224686305)) (node (node (lf 11745419399) (lf 9150449847353957941294) (lf 11745419399) (lf 11745419399)) (lf 860229) (lf 110016824881924623630630956) (lf 3326259)))) (node (node (node (node (lf 1161938600137375748) (lf 3211591) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1908921) (lf 7084387493895012302902) (lf 1908921) (lf 1908921)) (lf 130306155323595) (lf 16174932143)) (node (node (lf 7527046286980976582788) (lf 864786796906020910) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 8929043885775664726162) (lf 1777875) (lf 140204444672243)) (node (node (lf 98966516678788) (lf 9150593946049359642640) (lf 98966516678788) (lf 98966516678788)) (lf 855787295844221082) (lf 12839492374438441746460) (lf 2089087)) (node (node (lf 122608365609119) (lf 9297942734051098345516) (lf 122608365609119) (lf 122608365609119)) (lf 140200551833759) (lf 1990887) (lf 3178765))) (node (node (node (lf 1351813) (lf 3162467) (lf 1351813) (lf 1351813)) (node (lf 4094009357) (lf 9298239979323086733370) (lf 4094009357) (lf 4094009357)) (lf 6375989263) (lf 13577380161132188794928)) (node (node (lf 96217938911371) (lf 1144021520621748288) (lf 96217938911371) (lf 96217938911371)) (lf 16443154597) (lf 7986733143) (lf 66528440393817)) (node (node (lf 819742003734659206) (lf 1144031961552699416) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557187741) (lf 15101321431) (lf 70927023841401)) (node (node (lf 53328528793625) (lf 9298023798844391161900) (lf 53328528793625) (lf 53328528793625)) (lf 141300197744825) (lf 16443547845) (lf 3211543))) (node (node (node (lf 9731907719) (lf 3195253) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 9372062987713613070400) (lf 1433647) (lf 1433647)) (lf 62128917192783) (lf 16577896691)) (node (node (lf 88520417992845) (lf 6420241635954756255760) (lf 88520417992845) (lf 88520417992845)) (lf 100617327796375) (lf 53332287348761) (lf 9445854497302006923448)) (node (node (lf 12550643867) (lf 9371909845535072895004) (lf 12550643867) (lf 12550643867)) (lf 9298023808194401632412) (lf 106390194929471084095537232) (lf 70926621089857)) (node (node (lf 1008911880453079196) (lf 9297978763947629002798) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6778626117) (lf 893035) (lf 3506473))) (node (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686381) (lf 1310752) (lf 16174686381) (lf 16174686381)) (lf 132506252353743) (lf 16980549875)) (node (node (lf 7674638256168252850316) (lf 7527136352371890192400) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953526453) (lf 2056413) (lf 68727329366077)) (node (node (lf 14832345229) (lf 7896071241543333707806) (lf 14832345229) (lf 14832345229)) (lf 96111964126363120197550110) (lf 8302034753247350751392) (lf 9482770506747171569856)) (node (node (lf 466993) (lf 9371864819434403758126) (lf 466993) (lf 466993)) (lf 729097) (lf 110016824881924623227781164) (lf 3326269)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 7181033517) (lf 9298023804341949300790) (lf 7181033517) (lf 7181033517)) (lf 130306155323589) (lf 15503843503)) (node (node (lf 81604190059559036492267526) (lf 1080959579020197934) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 64325255864371) (lf 1810649) (lf 136905775308983)) (node (node (lf 47830836387863) (lf 9298239956233342550032) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 15101304989) (lf 17249067259)) (node (node (lf 122606218043535) (lf 9150395803058917769260) (lf 122606218043535) (lf 122606218043535)) (lf 9371810785588483047582) (lf 1925315) (lf 3293453))) (node (node (node (lf 122887) (lf 3309923) (lf 122887) (lf 122887)) (node (lf 103915728511117) (lf 8855365002464456196160) (lf 103915728511117) (lf 103915728511117)) (lf 122609573945487) (lf 16175177937)) (node (node (lf 7600770206283894702214) (lf 1144037463741677664) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 34638307680279) (lf 119311441748119) (lf 136905775554777)) (node (node (lf 7896026205551422750854) (lf 9371657643955939688476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100906021037) (lf 14967038159) (lf 70927023808625)) (node (node (lf 35736342700049) (lf 9298086849239174463532) (lf 35736342700049) (lf 35736342700049)) (lf 141300197728433) (lf 974951) (lf 3375385))) (node (node (node (lf 106507) (lf 3342709) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 9298276023513268551766) (lf 12819226791) (lf 12819226791)) (lf 7583965261) (lf 16577880243)) (node (node (lf 97317584773263) (lf 8855211853688846254096) (lf 97317584773263) (lf 97317584773263)) (lf 135802505322663) (lf 66526963769369) (lf 16980599027)) (node (node (lf 33537319477261) (lf 9372062967922403770396) (lf 33537319477261) (lf 33537319477261)) (lf 35738356244527) (lf 123710025179345) (lf 141304359002361)) (node (node (lf 1351843) (lf 8264979110216524578862) (lf 1351843) (lf 1351843)) (lf 1026932878448541828) (lf 16846266603) (lf 3260715))) (node (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8855301943827497320592) (lf 1605700) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123709085556881) (lf 16712114357)) (node (node (lf 3422773267) (lf 9150449830861283524624) (lf 3422773267) (lf 3422773267)) (lf 1531963) (lf 2056415) (lf 139105067180221)) (node (node (lf 1302559) (lf 9298023791147809767454) (lf 1302559) (lf 1302559)) (lf 96114251527134608588390430) (lf 843877) (lf 3162371)) (node (node (lf 1368229) (lf 9298167915131978907694) (lf 1368229) (lf 1368229)) (lf 15772262603) (lf 130307497500845) (lf 3277119)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 1342130966160048138) (lf 8265006138411358617658) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 130306155323533) (lf 1080992568866095278)) (node (node (lf 81605370723245044590043142) (lf 878307492936286266) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 134702591025331) (lf 1810629) (lf 9372063017957968363734)) (node (node (lf 84023517438318590189256710) (lf 9372080975723843518480) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570810909) (lf 16980353229) (lf 17249067199)) (node (node (lf 8191210140627843104918) (lf 8855274919476792344620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 70922862583869) (lf 7852630117) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 8855446067257749012544) (lf 130304812884133) (lf 130304812884133)) (lf 999913480378728590) (lf 16174948529)) (node (node (lf 7600842271574514024582) (lf 1134986279256260624) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 65425170161687) (lf 135804116164759) (lf 136905775325369)) (node (node (lf 10330573015638421454856) (lf 9371720694350722990108) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 139101174472885) (lf 14966972575) (lf 70927023743041)) (node (node (lf 123705863954589) (lf 9150593961442522431532) (lf 123705863954589) (lf 123705863954589)) (lf 9445602264933595545760) (lf 1892519) (lf 3522841))) (node (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 3288719377) (lf 9372063005305799114848) (lf 3288719377) (lf 3288719377)) (lf 62127843418129) (lf 2007157)) (node (node (lf 97317584773261) (lf 7084333429808762830864) (lf 97317584773261) (lf 97317584773261)) (lf 9076626847213796245654) (lf 136904298930391) (lf 17114816699)) (node (node (lf 103914654638235) (lf 8264916051025648255006) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956079) (lf 123709890961617) (lf 141304358969569)) (node (node (lf 15369347237) (lf 7527136368864564609070) (lf 15369347237) (lf 15369347237)) (lf 6912925775) (lf 62129722712141) (lf 3195187))) (node (node (node (lf 95118293082253) (lf 1080953530431176720) (lf 95118293082253) (lf 95118293082253)) (node (lf 63225878454323) (lf 1998964) (lf 63225878454323) (lf 63225878454323)) (lf 1008921229322190992) (lf 69827109511255)) (node (node (lf 1466515) (lf 8855355968876922372112) (lf 1466515) (lf 1466515)) (lf 4228341811) (lf 2056395) (lf 139104664527037)) (node (node (lf 34636696838159) (lf 9150548917749667250206) (lf 34636696838159) (lf 34636696838159)) (lf 140200686117047) (lf 942183) (lf 3227907)) (node (node (lf 1908903) (lf 9372026949020989390894) (lf 1908903) (lf 1908903)) (lf 1679437) (lf 8855504637150434525356) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 1450121) (lf 9371909858729212428340) (lf 1450121) (lf 1450121)) (lf 59928551661581) (lf 17114734823)) (node (node (lf 7527046280383705464964) (lf 1008895937332641822) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 102816619602099) (lf 1761491) (lf 113038991888536552793096246)) (node (node (lf 1286277) (lf 9150512881256066826256) (lf 1286277) (lf 1286277)) (lf 138001394393267) (lf 8389402717) (lf 9445872513899808129212)) (node (node (lf 88521357582479) (lf 7527055302971760164908) (lf 88521357582479) (lf 88521357582479)) (lf 140200551866527) (lf 1990885) (lf 3318163))) (node (node (node (lf 1122437) (lf 3473761) (lf 1122437) (lf 1122437)) (node (lf 7315267629) (lf 8855446063959214129210) (lf 7315267629) (lf 7315267629)) (lf 8707854107422429315212) (lf 70926084186193)) (node (node (lf 96217938927759) (lf 1135012670153392192) (lf 96217938927759) (lf 96217938927759)) (lf 12685090997) (lf 7986683991) (lf 9372058511608756486326)) (node (node (lf 118208171532423) (lf 1144019866924613656) (lf 118208171532423) (lf 118208171532423)) (lf 95509714830349899516968988) (lf 8523620447) (lf 17114783935)) (node (node (lf 18144022470681) (lf 8265006130714777223212) (lf 18144022470681) (lf 18144022470681)) (lf 106115691421873) (lf 16443613413) (lf 3457297))) (node (node (node (lf 1677860873) (lf 3457393) (lf 1677860873) (lf 1677860873)) (node (lf 1062946280693858444) (lf 9298239982621621616704) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510223439) (lf 7986913395)) (node (node (lf 44532435656719) (lf 7526983229984559317008) (lf 44532435656719) (lf 44532435656719)) (lf 135802102669463) (lf 1108007568553951382) (lf 9445854497302812360888)) (node (node (lf 2080612379) (lf 8855301932278463594524) (lf 2080612379) (lf 2080612379)) (lf 139100905906333) (lf 53332287299617) (lf 70926889525313)) (node (node (lf 123708011454621) (lf 9298276000423524368428) (lf 123708011454621) (lf 123708011454621)) (lf 1663171) (lf 16712016101) (lf 3260711))) (node (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 1146892) (lf 16174686383) (lf 16174686383)) (lf 123709085573325) (lf 13724918087124272316468)) (node (node (lf 6493974569610265067656) (lf 7084387473004291375120) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8120639513) (lf 614427) (lf 70926889558109)) (node (node (lf 12684894365) (lf 9150368773764572102686) (lf 12684894365) (lf 12684894365)) (lf 69823216672815) (lf 141302345441441) (lf 141303956250849)) (node (node (lf 12282290311) (lf 9298023799943902789678) (lf 12282290311) (lf 12282290311)) (lf 565257) (lf 110016382146554406048989228) (lf 3178813)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 1908873) (lf 8265006136212335362102) (lf 1908873) (lf 1908873)) (lf 114912724082829) (lf 17114685647)) (node (node (lf 1171471) (lf 878307492130979886) (lf 1171471) (lf 1171471)) (lf 8929061900174174208146) (lf 1728709) (lf 136905775538359)) (node (node (lf 1237015) (lf 9298167898639304491024) (lf 1237015) (lf 1237015)) (lf 1126004373065261234) (lf 1843421) (lf 70927023792191)) (node (node (lf 87421577519247) (lf 9371729710346070769708) (lf 87421577519247) (lf 87421577519247)) (lf 9371810785588751548590) (lf 1892547) (lf 3195149))) (node (node (node (lf 1613957) (lf 3195235) (lf 1613957) (lf 1613957)) (node (lf 7315365933) (lf 8855355995265201438784) (lf 7315365933) (lf 7315365933)) (lf 14027448523) (lf 13577380161131920359472)) (node (node (lf 96217938911367) (lf 1080987066810892384) (lf 96217938911367) (lf 96217938911367)) (lf 9002857885867424759972) (lf 7986667543) (lf 70926621139033)) (node (node (lf 963857191810515078) (lf 6420178592157042720796) (lf 963857191810515078) (lf 963857191810515078)) (lf 139101174472891) (lf 15101321423) (lf 70927023841393)) (node (node (lf 18143888220177) (lf 9371810775139363586092) (lf 18143888220177) (lf 18143888220177)) (lf 141300197744801) (lf 15369543845) (lf 3227927))) (node (node (node (lf 79174032212100) (lf 3228021) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243471) (lf 9372081002112122585152) (lf 4228243471) (lf 4228243471)) (lf 53331750412305) (lf 16443662515)) (node (node (lf 97316511015053) (lf 6862963493724590800912) (lf 97316511015053) (lf 97316511015053)) (lf 135801968418983) (lf 5973401625) (lf 9445854496202495295672)) (node (node (lf 12550660251) (lf 8855446047466539712540) (lf 12550660251) (lf 12550660251)) (lf 9298023808193998979228) (lf 106389051217826615441096736) (lf 70926620958785)) (node (node (lf 8265006124671624773776) (lf 7084387489496965791790) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5167947781) (lf 1007723) (lf 3162411))) (node (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460881) (lf 1458226) (lf 12953460881) (lf 12953460881)) (lf 123709085573265) (lf 139104933028069)) (node (node (lf 7674638256168252850312) (lf 7600923328666862616592) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711622837) (lf 1810587) (lf 114852675792889672121417788)) (node (node (lf 14832607389) (lf 8265006123018195828766) (lf 14832607389) (lf 14832607389)) (lf 96114251527134608856891438) (lf 9445746397716005191840) (lf 9482770506746634698944)) (node (node (lf 860209) (lf 9150512897748741242926) (lf 860209) (lf 860209)) (lf 5973352517) (lf 139104396091597) (lf 3162431)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 7181131821) (lf 9150548930943806783542) (lf 7181131821) (lf 7181131821)) (lf 114912724033677) (lf 17114456239)) (node (node (lf 81605370651179753903570950) (lf 1080971124630487086) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 64325524299827) (lf 16443449541) (lf 140204310421719)) (node (node (lf 47830433718279) (lf 9372026932528314974224) (lf 47830433718279) (lf 47830433718279)) (lf 33539064504349) (lf 1810637) (lf 17249067255)) (node (node (lf 122608365592727) (lf 7084369473998944649260) (lf 122608365592727) (lf 122608365592727)) (lf 9371806279240076607646) (lf 1925283) (lf 3326221))) (node (node (node (lf 188423) (lf 3342691) (lf 188423) (lf 188423)) (node (lf 130304812916909) (lf 9298086860234290741312) (lf 130304812916909) (lf 130304812916909)) (lf 14027448463) (lf 16175177905)) (node (node (lf 7600842263877932630150) (lf 1144046257687216240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 65425170161715) (lf 135804653084887) (lf 141303956299993)) (node (node (lf 48930482233367) (lf 6420241642551826022428) (lf 48930482233367) (lf 48930482233367)) (lf 139100906021021) (lf 17114587351) (lf 70927023808609)) (node (node (lf 53328528744465) (lf 9298122878036193493036) (lf 53328528744465) (lf 53328528744465)) (lf 141300197728417) (lf 843815) (lf 3408153))) (node (node (node (lf 122891) (lf 3162487) (lf 122891) (lf 122891)) (node (lf 12819226767) (lf 9150666047623862812768) (lf 12819226767) (lf 12819226767)) (lf 5436448785) (lf 16846315699)) (node (node (lf 114909770817679) (lf 9150359758868735950864) (lf 114909770817679) (lf 114909770817679)) (lf 135802505322647) (lf 8120901657) (lf 16980599019)) (node (node (lf 10478164982626875817996) (lf 6420241643651337650206) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 35738356211743) (lf 123710025179297) (lf 141304359002353)) (node (node (lf 1368227) (lf 8855274920576303972398) (lf 1368227) (lf 1368227)) (lf 712783) (lf 2056427) (lf 3309867))) (node (node (node (lf 81000834017453136398098436) (lf 3211649) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 1704016) (lf 1466419) (lf 1466419)) (lf 132505178579089) (lf 16980549861)) (node (node (lf 5570453523) (lf 9298023783451228373008) (lf 5570453523) (lf 5570453523)) (lf 34638710399027) (lf 1826971) (lf 141304224719085)) (node (node (lf 18144022421519) (lf 9371810767442782191646) (lf 18144022421519) (lf 18144022421519)) (lf 96114251522628260181950494) (lf 876645) (lf 3187075)) (node (node (lf 1450151) (lf 9371954891426951331886) (lf 1450151) (lf 1450151)) (lf 13758980235) (lf 139104127393965) (lf 3326271)))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354506) (lf 8855301948771138011194) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 130305886822541) (lf 1144046262452601006)) (node (node (lf 81605370723245044522893318) (lf 1008911880586788928) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12685058227) (lf 2007261) (lf 9372063017957968363702)) (node (node (lf 84023517546408279848181778) (lf 864785690750451736) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (lf 95507501207548606221221916) (lf 14832738461) (lf 17114816759)) (node (node (lf 8191210140627843104910) (lf 9150422824656682041388) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 70922862583841) (lf 7315693637) (lf 3260687))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 9150593972437638709312) (lf 130303739076749) (lf 130303739076749)) (lf 1712209) (lf 141303419347153)) (node (node (lf 1187857) (lf 9150287701274697891856) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 135804653068439) (lf 141303956283609)) (node (node (lf 10330573028833030774806) (lf 7084333436405832597532) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 106115557073053) (lf 17114587295) (lf 70927023611969)) (node (node (lf 106113677910161) (lf 9371954890327439704108) (lf 106113677910161) (lf 106113677910161)) (lf 9445602264933595480224) (lf 8121098345) (lf 3391773))) (node (node (node (lf 10403045515) (lf 3277175) (lf 10403045515) (lf 10403045515)) (node (lf 7583703057) (lf 9372081019704308629600) (lf 7583703057) (lf 7583703057)) (lf 7584096337) (lf 68727329415221)) (node (node (lf 114909770817677) (lf 8264925050528321617936) (lf 114909770817677) (lf 114909770817677)) (lf 9076653869361651826838) (lf 16711950553) (lf 9372081034555501134010)) (node (node (lf 10537361549) (lf 9150359766565317345310) (lf 10537361549) (lf 10537361549)) (lf 69823350956063) (lf 141302345474257) (lf 141304358969537)) (node (node (lf 8412526040113556504708) (lf 7600923345159537033262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1468229559387799558) (lf 68727060930637) (lf 3227955))) (node (node (node (lf 112710479126669) (lf 1080971122617221136) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289920815357227335731) (lf 2015350) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 1080978823360118928) (lf 69826975031351)) (node (node (lf 1728659) (lf 9150503874056812068880) (lf 1728659) (lf 1728659)) (lf 105016045559987) (lf 2056347) (lf 139104127525053)) (node (node (lf 86441664369572614550798358) (lf 8855446048566051340318) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691307167) (lf 942187) (lf 3252619)) (node (node (lf 1450149) (lf 9298276001523035996206) (lf 1450149) (lf 1450149)) (lf 59928820162629) (lf 9298240007368015970476) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p527236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11cc53b447788ee29da209ca75082629da205ca77081629d220aca7514ee105453d442194ce108453d441994f6106453b440d94ee103453d45f58bea29ea2f8c5f114f5109603185db087e1092207ca67081e29da20eca7b14ce107453b441f94ea107c53d441794ea29dc20b8a668497176c03183150495092603185db062a0922021c10f011e010a582cb0514e90f4e1e98a74805f00bc53a45ad94fa16b453a43c5878a29d224cc49914f12a7653d8a6914fe2a7453b428f8c9e005400982f505f20a3c1508a7096bf10a42da84af07bd02ce0598a6885830b04167821085a329ac1688a6e96bb0e3439484ff033d2d6e40083d0826b04d453547698ed22a02270c4e114f12d6602b821c861729bc1858a72851b0a345374b5782ee0472590c2c114dd0d3e1a78a70962317345884ab78026003c0c8812e8d3f1a7c53f437986f229ca1beca7306fa29aa34ec69d14fd1a8e3518a7e926b0a3c53747218b0a160c387863b8c762a021c2c38514e504ce0998a6a8c070afc16682108b5329fc3908a7282d705e41bb408b804605ac0454241805616a41ea40ed94e2090453340e981da081c07445ff8c0616142ff40af8026007404140ad815e02b401041d985620ad407e81d8807b00f402c802085130b2414446a58b16164c34e46a18d421634352463b8c761862497c59f080e2c820ecc2b5057a29bc53f81d9156d04c629f853702610d6e5ab892f12860d6c49a492f86ba0d7c4974b57929624fc1b5893096ab053c1c1831096a704c45354a578e72298439f8a568e731d3c39c8a5a96a3022c5334b4d94e6186430f85b916992d3e0ba8193031229a453680530186025a5a6c6190b7a094410845778aee0e0602a821e86fb0e041be812c909f009c01d804e8fcb09bc1e147d181321dee3cd877b0fa208723c5c78b0fc90eae1d58a728eff1dfc42786689697217442747a38f161e8a3c1c7830f3d2d261fa83f30c312cbe5978284968f299c534805901052bae57587da968b1e644254b43907a2d063bf884f0cc52cfe10f87d98f161f6259ec5311625059e1db816703992cee0ec8a6e82bf057c5334ad185620af415d86c994e62b4453746c58d8a08343644b2b86061bd459540b5816a29a23bbc663100e211442840fd81fa29ba279c5110ad613cc21246a78eee1f6a32ac6550d4d2ce63f286650f1621520c2c18514d91f7e42e87de966f05ac5334b358f3e21143fa4b338b9a08bc10f4b039606215a41fc783107d000e00185cd045e0bec56b8b2f965e087a598cad310b11f563c187d4965f1f7c42e87d2965b1aa43314b198dda16743248b18965719442ea86de9653195458b4b2782ce29b2344c1d90d112c9617d821e96470bd410f4b218462179a58fc5cd0462087a58eca6f05962b4214fc1d901fa195414f828c96371bb458cc2970cd12c5e07e81d9053e0a3c18283070a012c561658acf06120c2c28047ab90d21eaa066c0cd14d12c4e288856a96231bac55ec22f0bd5210631184690c351e5632386ad0d0102ee3238abc817302e400c80ba8edf2104002c8230f2900060028001026e05e408e46f98df20edc3b74b0f8b9a000c10e85e70f9f1f3c4348838961b0fd41f9862296171b943768a8114e2059c54d4adf95be179a584c76f15011dc63b88a80960f016406681650109126624c8a74901721a440540ff81fe03ec2804a9983b22a6231ac63514f51ad635a8a788f3321a43cc471d8e3a29ca582c5a914f52c0e3bb8b019096198a57fca71053e29ba098c0f902612bf602d815f02a110461e2841100ba0fea238c47101dd2bee3ce880f90ba203a57cc65514dd2bde540863b14ed2b3e0ec80fd159d1a9e16586a695eb1e743d7c85d0f5d1ece3c587b295e71a9c53f4af181ba09b40414aef8b4a16bc1084aed87320c82575c86910952ba6149810c86971b84372834b07562a02573ca6f01fa0a7c17f828e95cb0ff42f14ac78b762b1a571c47114ed2b862f28adf8b3a128256ec5cd0b012b6e323859d105f1dec417858095b31ac43314ad7800a192c1424ad5850a1eb4569c86b0fb92b4607e81d9053e0bfc1444acf8caa0a42566c21f15971e34564c8690f9d1e863d087d695570bec55547a181321e1e3c387a0958f1c9c3114ac5849e015c04f4ac385ee09fa55dc57905ee2aea560c7d1157f21ac3cd44a1894229f255ec6ad0d0d2aee0798aa2955f2abc5354ab990d61f4255bc65505192ad617d8282875f0ebc53646b78d6e29fa559c5d30c6617ea558c175012d2abe01e8a688f131e2c3c440eb84e603aa556c28914dd2aae116821e95531a2c553c85f102321144084395872a29ca552c5d30c66187a020c04114d5159e2b38a6c953f03cc54f4aa3856a0a1220fc41f14cd2a861ce86e906412a7e15a82fd05091e5e3c58796953b16ec21b86350c3918fe2d3863f0dee17ea54dc569076e074a54cc0fd00412a5e1198074952b18fc53d46898caa166226cc64d0b4e1662090c4d914f1001e003800b0245047e08f800902411a16342857d0d112a4e53d86f914e12a462ba857b0bd52a3e2bc857f0bd52a3615882bb14de07643278a8b854a03f41464a898592040c09a40d181a21202543c02f07a902761cd817b06e501de01e80d7030e02d2039c073000601da04dc09b000e0272542c3fd080e1204541c0d114cd) (ReplayFast.packedGroup 6 0xb64535425584aa29ca35dca790d7629fa01dc03b14d5136653d8a7d09b229fa329c65314fd19463288a7e8caf195c53746598cb229ba327ca7d0c9e29ba318c63114f517be2f78a7a8c871cac21f85db0c8511b62368a768c7318e453b466f8cde29f22d3ca7d0b4e29ea2f9c5f314f5168e2d18a7a8b5716ac53d45af8b5e29d22d2c5a514e902160428a668e3b2cdc538407f80fe299a20dca770836299a040c08114cd00a60148a66805729d40158a6680b329a402c8a668c6f18dc53d46358e3a2a02217c42f14ed0c3e31a8a7684ef09dc18a8351061d0186031808f00c12a365468a7c848f018c2ed82468e031cac2ed865d0e011c0e39583150cba176c38145d58baa29ea2e9c5d314f50f0e3958315034a0f0a1bdc37b14e50cfe19f8a7086570cac53843c18e5606941a883c0867b0cf45384329865229c21ddc72b06a20c541dd41c3838629b21d6ca73075a2a021d2ca71074a29ca3afc75f15010cbe1978a70877306941a8831507710ef639581a506a20c541de43bf8e560d4418a81a5077d0d061a08a70838f071c53643a994e229b41d48a7287632a041d88a70865b0cb4538437f86fe29ca0e6c1cd14d907460e88a6c839f073c53641d383a629b20e5c1cb14d912162428a7688f711ec53b447d88fa29da3b9c77315011c5e540871714fd1bee54086fb14e11d6e3ad8a808acf2a042b38a78876f2a0453683b714e11906540864114ed1bde5408a7b0dee29f235fca8114f21afc53e46c195021b0453c471994e62a0438c8a7e8d6f2a0435b8a788c672a043198a7a875f2a041d78a7287572a041d58a7095272a4c540472595022a5453b4563950229e42b18a76817b02f453444b794fe12dc53c471b8e362a02385c72514fd12e653c84b914d5065e539819714d5062e536818b14d50656535819514d112fe53584bf14fd156e536855b14ed155e53c855714d910ce2198a768ab32a042ac8a768aab29e42aa8a76898b043c33d84c909891c26395865d062a176c38547078e56176c18a8706884f176c18a865d0e110f2e1e580630bb6109a211c3cb00c610fc21141c5838a29b2053c0a714d102860508a688147028c53441bf837e29b2073c08f00c6069407340ef834a10fc04780ee81d30694031843f011e03a2075c08f00c610fc075446f88de29da071ca7701c629b223cc47914ed037e5368a7701be299a541ca69150629da06dca6701b629da03cc07914cd034e53b80d314d10e461c88a72872f0e5c539417380c60c540d2817286230c541a8831086270d4413b8312861b09dc1a883150619196e33d82770cba196a21cc43914d110ee21d8a68887b023c21f843c816302c453440a9815229a2052c0a514d102ae0558a68886329a42188a76886b29dc21a8a68816f02dc5344291852229ba145c28b14dd0e4e1c98a72954b2a045528a7a817302e453446718ce229f2336c66d14f919de33b8a7c893f127c53e448b94f2122c53a449394f2124c53a449d893a29d2248c49114f9123e2478a74891b123453c4495892a29e2251c65d07961324251449b94fa126c53c46798cf229f224bca7d14f2125c53a46a18d4229fa34dc69b14fd1a3e3478a7e8d271a4c53f42c794fe0b1c535438d871a29ca590cb2114fd04960928a6a825704ac53542db8cf60d4413b82da85bb19ec087827705b90a1e1438a6e858b29fc1628a72858729cc1618a6a859329cc53582c914dd0e0e1c18a72859f29fc1678a6e85ab29fc16a8a7287130e24539438b871629ca3b5c76b1501095e539825714d110de534843714ed00fe01f8a68807300e453442df86a219ec08782de8487018c18a8242876729c41d98a6c84a7094c53440d594da035453443a794e20e9c539425184a229ca31ec63d14ed037653680dd14cd039653680e514ed036653b80d914d1033e53380cf14d10ed654083b514e1038653380e114ed1db63b68a8095672a045598a7a869b0d3453845fb8bf629ea300c60114f517de2fb8a7a80fb01f4533423594e208d4533423d94e208f453d423794f608dc538423994f608e4533423b94e208ec533423f94ce08fc53d40ed81da29ea122c5db062a0912151c2a314dd0a9653782a514f90a865388a7d054229ba14dc29b14dd0abe13b865d062a0aba33ac67514f90cc61988a7086870d0c5384345868a29c219dc33b14e10aae53e82ab14e10a9e1538a7085530aa45384339867229c20c6ca73031a29b20c2c18514e50596536816514cd033653680cd14cd06ee0dd8a6c82d329c4533816914d92c9e5938a708ac329dc2b08a6c8ad32a04536856914ed15965368a770aca29e206bca6d14d2035c53b407794da29ac534807714ed2a6e5388a8114ee2a6c536412d825a29aa097c12f14d51b2e264865d0cf61b2a250c4a114e92a1e5438a748907120c53b43d587aa29d22ddc5bb14fd193653e864d14fd0b461688a7e95f32be453f472794fe1c9c53944bb94d629fc25d8a7885af29ac53982d714fd1ad653e86b514fd0c16538830514dd0a66538829914dd0afe53582bf14dd0b2e53f8a73059629ba17fca7114de0bfc5394a8994e629ac5448a6e8bf317e453d45ff8bfe29ea2fec5fd14f512062408a7681a329a453380d114ed2a165348a8514ed11fe23f8a7688d311a453b446788ce29da235c46b14ed11d623a8a7688e7)) (q (ReplayFast.packedGroup 6 0x4823e1c449134513e6074807e889714b4051800f111604dc557812712b205ec0d481a711a224e428a856d0ade11bc23a83e30c6a0f542c185850c75028e05187c3155e112c4d2852d0ff6112c23cc1211349112e05187c3155e234408a84a912b215940d8c0b102ff112c4d140a382fe269405184cf0ac905fe007888b0a5a048424384c1014611bc23a847907c6135c2dd83d5135616143488618814707140e0895902fe268c00c888b08562abc05180cd022604544cb89a50a5a13e40d881210fcb123c26144f989f2176426383fb0b761a6c586417f809a0064007852f014a10f42ec83f313422d4420180eb02fd1f0e00c800f11a21f943e180c512b2021c04888d7934614bc3fec3f308791f96468855b0aca1f944d1809112b2133c4d281270ff7121c26147e58aca15a42b088d10032003c445846d08ce26a44d0808700ce0f8c49c83d5160a16b42ef89ad0e122c9a3e1c019001e06f40e088d1018a020a3e0c4cd123d1cae18e834e8cfb134c48f467b8e6226ba301c7590ece26bc33e89aa874709cc23842e5934a182c16ec3d71345096e326869c8157247c4ac81a7127214540d4862508aa18d449c88d1134201fc1f9842501d201cc21185d301561e4c58285fb072621143708a9305ea1fac19141b585ae2d4a0d8c4011342108c288851f039905fe4d085fd08022c120a3c635135d042e0bf810b028d05fe10282090d8e1aac0d881b5074e192c490817f028d06d610281ff052e0abc4ca41b1840a07dc15b82db133105fe01780290046041c4d5893b069e1b843014147840a082436386ab12420b7407c81ff028e266415b817f055e0e9c4d581b5127606c40c481cd16a6121c090852d098106d61a28b27138e06d43a388d704e627020bfc921021a265414b8279074e2c9c4cf89ab03560cdc4af89c7070e1ccc4e44147840a082436386ab12420b7407c81f705b6051c0868995052e0e9c59389ab035606d44af88d7071a09cc4e4873d1381051e12d820503fe0abc1d389ab05ca19ec49d81b103120e8c4af87fb0ffa051c43988290f861f040bf84e302b119ee1a28b27138e06ac399895f071a272216ec20503ee0b7415d89988c0716840d8866310a2211440383d10802019c07288d6851f29f41478a6e858329fc1608a6e834b29bc3018a6a811f1cac0d2867b011e2d72144ca7314d60a245374131826229aa18ac72b062a06943f246a58d4a29fa538ca6b169e29ca533c31516a9090653a8a67048229ea045ca710116299a534ca73156e29aa427c84f14d51c863908a76815b02b4534403d94d629a401e8a66815f02bc533463b8c7629da536cadf14e91a26537868914fd059e5368a8102ce29c2568cad114e121065378a7f162a29ca2edca71162e29ba279ca7f14de2ca453844c994e229cc58e8a7e853f29bc53f829f14e110fe4208a7680c7132403185db087e1cac2794afd94e629ec5388b2b14fd2bc639584c9087e2cf2577c4c90e5610fc589465594fe29cc32a8a6e95cf29b45858a7695c32bf45334471834a023c238441194ea10445334acf94de2b3c53f46f9950229c453d86f914d92b1e5708a7495332a645374a9594da2bc45334a7994da299c5838a688ec32bbc53a472994e62b1c53f434b94e60d2c53846c994e22b9c53945738d9229c20dec1bd14d907060e08a6c831329b4539818914d5064e5358a73032629a20c3ca6d14d6061c53445718e5610fc0d285708ad71324395843f0ad515be39581a5099215ba1a8c1a509921cac21f8572833b1cac33d83510e51043e0d2810f06a206722b6c4c9034a10fc2b641a3821e0d4404781a283370694087808f033506860d2810f06a2023c0d0455f94ee157c540455d94f2157453b41c9839229b23acc76115011c8e3ac8a80870f0e1c539418f94d6063c534419194e60644535418194da0604535418394da060c53447158e2a2a0238fc71f14fd1b3e3918a7280b7016c533405f80be29a202ec05d14cd0c1e538830714dd0c26539830914dd0c06539830114e10c0e539830314e112f653f84bd14d504a60948a6a8d331a6453f44b394f212cc53f46978d2e29fa348c69114fd131e33d810f098d137626e8a78896b29e425a8a6a824f049c53544c1899219ec26044c3821e1324261438f871e29ca32ec4c90cba1cac36746c78e5619ec32e86c68d9b1cac33d84c90d991d763ae8a808ec71d8c54047678ece2a0234ac69514fd1b16264865d0cf61cac362468d8d1a29fa26fc4df14f1136e26d8a78951729bc5458a7c8ce719cc53e46c395021b0c53c46bd94f21af453f46b994fe1ae4540429d94fa0a7453742ad855a29f212cc351011e09620adca6d02b6299a0b0c16114e105b60b68a6682bb29c40ae8a6c86670ccc538417194e205c4533416f82de29c20b1ca7102c6299a03dc07b14cd1d563aa8a808ecb1d9454047578eae2a02379ca710de62a02378ca810de229ea382c72b0cba0c543824337866e29c237fca710dfe29ea1a3c34714e11bf65388a7b0dfa29f237aca710dea29ea19ac33514e102360468a668113022453340838106299a043c08714cd18fe53e8a8114f618fc53b4101820229aa07cc0f914d5040e535810314dd0d261a48a70833f06940478351033d06660d2810f011e0d440cc42cd94d60b3453742d394e60b4c53542d994fe) (q (ReplayFast.packedGroup 6 0x149c2a68825104e219c4248817108e0fc41e685b50cc6212c434882d0b02177407541838a9e1ef43ff882a8093013423689a708d22b8c187860d0c1619f446889a1134e26bc4c2852704ba1414024804d038a153c0c1882503e2219c3dc8145123d07160db891e83071414024854f104a209c4338849102e1e9c1f88407019505fe01b83de82870fcc21141158a3a1092085c9ad07f224e2074c02b007902060078019010501361f0810b123e020408a88d101d2133c4d2804d070503a608589a101d2050a08ac4cf134a01340bf410b822a00ac48f8081092e124c0c189a50216269c2b3855709be26ac35583d713460714468845708c626844d4841f0c12182c172869d135a194438041c5838a033421e83f30881042e48f844703de042a0c1c121134e01344d1891f0102110c22789a10706234208ac10b009a060c4d08403160a26844d2891f0102006c44583d508ae114c00988d1134e07044ac8115025d060e02689a5123e020400d8889111607bc1f989a70a2214bc2128b05099e159c1e984970916137c4d586ab087a174c2dd85990ca2140402f81830042256408a810085cb013426f89ab0e5a0b944d740e9934201344d280e9135206c422c89a70a5e144c2b5891f0ec613444d540e9809a2694074852f089103a602689a501d211263e089a687f31cac4c840e98a1e26942b587671356134448f404d8a6a013446880e907f212c44d0845d08b6019c20189a9134e24e428a856b0c650fe6224802b009a14d4258808700b20fe421e44b181d214d402688d108c2118c4d389a915de1d9c23cc9ab08e3135c48f444987de03a6224804d11a2116c07444498242269a074c9a103de247a026c91f01d2269c026844788a62682220c3f916a10fd600e812e870702c4085c9a3088e269c1eb89a501d30fa409040b1934603a423a84771352268c4d3891f09a602c43a5810a868b03a44d142e188ce11a417083f309121402170c9a9134e1b5436d89ad0e8a2c220f7c04d08c22342026c46b0a86013400d85350a7a26944ac811503db03e409741e78c0a1662058c9a70a4a02c448f40eb8c5207bc31640b195ee26a44d385c10096134c2a88825104e219c42487b9108e18bc0f68144814b121c260404d934e0204223845f134626a41f9804d019a02a40e6851f084a17bc4d6860b0cf618ca026c9a7088e0132051c0250931020604088d10146269c0d68453088e25644d089a3015214f43fe40a38102234405289a9014602c422488d6814b006c0f389a30882268428880a501d5079e00d852f0a1e02942b8812109be1d643b289a5135626bc4d686030a560b9c2e186d10d66218c43988710e21020600d8889111606bc06380c91272016422b89a10102041401041438882268a092c0f9005200f2075c3d708f102c600d89a9014614440528449134602a41f98959034e24e403f84230931029609b856d01f214b4299812e814724844d4404d8ffa268a00dc01b0146269c2308453088e117c46889a1134626a40268273014a0fcc075847100fe0734055c53d08790286374866a8037028c4d3801b014202ac0588127024a062c0c489a5132e148c170804b02861ed43de88730ffe206c41585510a9e139428384b1135a1c3c4d786d30339038e3bc800c816302ac00d80a3068a2694257811907ae265c4d181e7016214f402180e303a6052c0d182cb0706266c17d8b26868b0d141fa452995ee120a1fac0ab0142006c05189a71356138417385c30a72121c26383f509c6149c29289af1346112c3a5860b1351112e225855287eb170c17383f50aa2112e359882510ce21921fac4870a720b9c025874b0e861cdc4d489ad135e1b4c34b869907ea153c41288670f7205121fac5191112222c2848505127226840a585ef0a021c041fa86770b310d1605084da8157006c051895903a2013406b80ab0226265c0f380428217136c4d540ab8146006c0e889a712b214a405080ab134a012c1eb89a308d62684282854f104a219c3dc813c81df212442340ab8036028c0e889a712b214a4050812b132e0b8426d89ab0096050c3de87ff105615442a7874b0a0a26a423b89a08143028c26989a68037028c4d381ad12b2006c09b84cd024e269200dc0a3134e06b44ac81b31272052c0db88d10142013400d80ab0a3e11ac03f847701ce05cc4d48265021603bc16ec6210b16187a085c14b11121cec3a289af135a14fc1a283370336067c14487270216126a055c0a3134e06b44ac81b31272052c0db88d10142006c44480ab13462b8c29e89a90336067c28d8127024a26942708997036219c416e873b135e0e1c369899b0e0a0d144c8827905110b7635b87550cfe26ba0d8c9a9134226b42ef85fe8157028c21480ab15ee11ea077c71b033e18d2055c4290146269c0db88d1035a2564050804d036624e423d827301ce02ac09380e987ae2692055c51b0296066c24d871d09ea1c1437489ac8147112c4d281b1014611bc16e40a38ff606c402680a30032003c07480ef04e609944d48985015614cc49d8b510ffa1f0a49dc07f124311544d040ab92b205ec0d380931272268c28a852f0ae202aa3fdc1b10896269455780a1022a25620d8c0a311a206a44ac87fb018e06c23fdc0a311a206a44ac844b134a006400787fb010e030c05882dc8ff7119c16e444b8896) (ReplayFast.packedGroup 6 0x1d7659d828d05220a4c17a83248eb72abc09947598f1200323abc86b107519f633e85808eab058c042438380b200a41c14743805229e2396c1870782064a395c0290c0e0212391c2d70d410406557818f020204ba365c1930259044e35684ab05361b2c494897d0226285a388c16503951b6e43488568daf21a43f746d586020542058c6ab01611b461d58b088d7f0ebc58446b385f61f4c3ef82828d330ebc3b84697875e074233ec85d106119ee37b81408c0b03e430245bf805216fa33bc0210b32016c33b467990d61e3a33bc5d70a01149e17e852709b9177607e8b270bb901fe31a807e8ceb2b24425466d8a2615aa32dc2930b7d18be081862d8c9e2cec2e683f905ea0be415089348c53053c0cf46219676193c545415f82ca057c0cd461f818e18460bb80968c1f1bf40a0460d8c6a186a304c6fd0bf5181e0af816d0a0118160c4812e8c070a4c33445ef805203f438e85dd95fe04322e3c05b088f125422345c596760c2c32b82908b87078c12c820505bd16fe38e810c8b5303e4086458b83c6096410282da8acf08743e785e489b3174c26c45178a2e10922afc2510c35155e33a810c8aa714bc57745518c920a5c561454d82f6030c04d45078476141a29ac3a9164e0722295c0551555149e3e987df050914962d48afc8a3f01640434507846a0842281ca93156508f611b823d042113c602b824f04311396593810c89c70bf426ec5cd07f11356288856c89a3143c2b644b1876e0712249c4f10945122e27684fb09451226175865c8163192414b86e9016111060148440868b1adc17d834488f300a454c4471967600cc0be8057049e027c3cf88450fea0ddc17a82f901fa2bfc49a445b829e0fd222cc17d006603cc17e8057049e0a1404f8abf0fb908ee154823b03bd112e3748668889308e411f8210888f123428044418e3a03b45a8443d81da17fa211c783012d0fe602b824f04410fde42e880487eb1b7418943f18462100c4d843d38ca216a4579438d85560a9c32e43838e3a02121a2c6a90d6a192414b86e90b422ce414142ef8b0e2bca173c7810019017e02f850085cb03c4079813283cf211440341b182d202220a5c01d010905062d385f88163199442582fb10d21f6c13f40a58d6e1c64350407f875e0e52039caaf07ea01da00dc01b02162224445891f05ca01cc25d812109b6269c4d5874b0e861aac4d489ad0cee19b430381e680e7121c085853709ae26ac26086908037042c03987230eaa269c4d5801b09aa247a00dc10b00e61d544d5891f05ce1d5c4d485bf0036209443388650d661ee4391804b09c214dc24384c70281006e48f801b0092268c08580730e46269c29286d3009a222444581ef0a9a06b40d985030a0a256449c89a1029614fc083848d020a00841fb850080e7013403f856300e62bdc3b9407f88f201ce085875b03620ff43ae89a70d521c3402489a3009a120c05f83d707b2269429b8691014a1afc323891f01621a040d9885f1272211403f879300e5042e17282ef0216269c48f84d3009a136c57b877085df26bc08589a70e6e26ac48f84d309b5071659381d2835321a4416858082170134085855f0ab215a42b1804911162bdc16e80eb05ca0f8c24384c1098616ec30c85d90bae1404543810100920134444888b08ea105c1e988d1018602b4557805f0169042e085812105c9042e02681a9135211cc187847907c60b94296888b038a16b433883d50a1e121c33a800f002615bc26084c302161a540de812c838b222c37289ad0a2615bc38084fb038906a64d78049009a18943978735135a26ac28981a905ca13741f184150ce21b1438085bb0dae1862172c049068906a64d7872f135a1cd44d581a90ce1097638e80888353012431289af01d61cbc4d685130e6a26ac024888b09be0d1424384a3150d03ae2c185850c310236308860f0b310126075804913520134046825d134e1594233846f0a5e048426f81b111a2269448f89ab003606bc0d48735127225644d7814b05ca0e344cb811905de0e1c09986791336040c13c899085df03ac02489a9011a09744d384df13561cd44d7804d08de23442b2891f0352256429781af1272052c17286ab0e4d0b960cf843684bb03ac02489a90e961d1439d89ab135a26bc338825d05ca0bac363869285cb0234075804913521d2c4d5891f0036136c4d2899702320b8607c813284bb0234075804913521d2c4d5891f00361d144d685190ce21cec4d786d30e02136c4d2853b009a222444586bb0b8e17140ce85d3095e16642fe848905c2196c0c88a88811b023433e89a6811b11c44d580eb0092013444584670a5e143c2b781b1038a121c4d284cf123d022604480110119071633884a3150e1694582865d0e021c2417786d9164e0d220a3c8370b0103ae02489a9009a247c07589ab09ae158c4d381c5123e03ac4d584d7009a158c270848700921dc429d870d134e2684242850504ba06b40d98959127202a40a5819f028d0976025804d0ac6269c17389a90b7e112c0f7882510ce1ee4263813a81d7012402680eb0cfa269c2338763036107c643387b881d701342b189a7123e01244d4804b01d6071623588d1036e07140f7c55309c615420e2c25f0b82209c42488470c5d03ae4d485c10d6e1afc323804d0ac6269c35489a1036214143708755135e)))) (q (q (ReplayFast.packedGroup 6 0xeec207818d06f606142e285008eb717bc2da875b0c8e044c2d086ed142e1aac52bc6630f02212a50bc9a70eb61bb432381130b422bdc2b1847b07fa214e2e6885302d9271e33189af909616d43c0475b934e191c08985a1005203f42e9841d061e204c23f847b0d56036c2a185ef0dd20e84331880310ee1d4c386870f05ba186407582550b7217f403e844905360432318c5a30c6217220c7c113031e26944d5875b135e03340b285ef07c2270649c856503a6120c13883ba9363079c42883f7107a1bb454786688eb703f416884bb0eb526be2f7818f1356269c5418939073e269408986e9062a0ef438188f7146e0f5c4928a39036e048452049ab8b762be41658727106e26a626d8af2934f0f8408949a595f203f414d8b210519063e02c818f019a269455781870169063e02c8113005203f459d89a5007a2abc2f783c707c22a0c49c8779016e02d437483a10e1e094c0ca818f077e111c45486d3115926962da864700b2044c2d084af07c22a0c49c86ab134a212c33186e50dd2107422049a58db61a1c34082bd0e1a095c16e8781061d268635586e90cc514a62b48528862b26641d086e90ba616ec4d0817707c20c3c20e861908f611fc385871f0e4e157418a81a113471c144ba49a187c22a0c4cfc30f083a11fa4ccc5d30b7618cc38b8618932f1f4c10e49818ba618cc30c861d0e1a18d4126839b057a0dd434588190fe51c2638483de90a706a441c48138e4a158c23d47099026214a381c70909da1c0a49ccaf71257158c24148058b1a1862351c2570c6a2a9229cc5d30c6218642e4870d0d521a02296c70d01d5104611785e482db173455e4113893205b412084a1005203f40898385082e0f5424e848f0b0616142c385a5082214e426282d10d621b94296829f051a20dc351869f0e120a6c1ce84bf0e3e292c40283bd01bd14e6014841707aa090425084a70b6a17bc35686470b0a160c2ce86ed0cc6212c36d87950e1a188c30c824d0c4a24aa1c2c3e90931044e12084a1005212a41f4841707aa127424785830b0a161c2d28113070a131435886e50a5a295442487008a5b03f432e82eb05360a32262c7170c750e164cb84c30e1614b429c863b08fa1b9438080df02ee15244c041138b0e12a42ce80fd0c8e1ab42da84c50226217c42c87d51006199c33182930dda24e2089c6ad0c8e161c2c2858301fa1e54343870d0e420ac4311828d05220e14089499789ea13ec261492b80ae1734117856682db05b424c44798c8e1a1c33282b105260a320b6c0fd167603a402c8241094200a4254847907d22a0c20b8743010a11fc09b816d091e2bdc26283830dca1c2449548458c8e1674422447987d211e24cac62304ce18624c8c6250c4e1c5c0754241883e090223ccaf9078a016423c8039005203f45418417010a0f5423f81090b4a16bc31e895f85820a3249dc649052e2ad249cc7f9107524d625d82d116a520ce02980c3106524be31a86988c23014c0618610925301541168865043d231e061819f02f6231a490c04103d51f062dd87c0923f1c5c30d485d8c920a5c42e48d781e60aec14048d1806a12a4445c13716ad1f06126824f0f8122263248b1a90e70ac41c74871895216d415d80ba90db1c5c35b869c90cf03f457c815310ce0592435c57b07f121a65628ac10431219e3ae881f07360b2a432c2f505f2218e1658ace90bb1ba4332485b885e2012426c165011121262dd86510e3e1a72422c80d106b1734417483382f6025a414c17502ee1c4207dc30901f5208e15e868a90430adc2a8481d80da2074037481f86460c9c17a82931075207611183fd0bf91fe617a84dd05fd1fde3fc87f68fdb1fe43f6400d90460032409c82310251606422858085cf211417341e1908a07823bec85d0ef9206642e885a81c721ac071480390d621323ffc86b10051dd643487748f7b1ffc3de44e9905213a23d4c8290f511e1642487848f9321b43e447cd90da20623dfc86d0f7d160641985808f9720d42c0450d90421432274c81f09d11f2640e84e883e71f240f947c78f9a07ca3c2c7cb03e507863e381e0801b1e14006477d8efa00323bac7750019141e01485068f2708c43c94807900e1dca316c4e30c5901ce0c38072811f14fc047434b8dda0d2a1ffc3ff15091d8e2da87628eab016c3aa423b805a08ea26cc5bb09b10a26081828890af174c54e408b804a022a390c70d0e41211e2e6892e8e731d3439c483795f220da07dc0fb15c10a4659d82908d932cec556428b96760a2a146cb3b051909061e28240851f0bf414743d5878a0f520efcb3b0d9107560ea81de83d7075c0f543fb878e0fea41dcb3b126920de2dd82cb0fdd20c659d8935051a0bd4158836e905b1b740ce48278c962c243b483ab0d520adc343467b8c6619ea40dc22f00ae1734592467b8ba619ea40bc2510421201e5238a410e96292a402c50100b61caa3fec5bb05621fec25d86a28ff716ec15882b50fdf1c9c34f460f8ba6183a3eec70d0e7a295a3edc0c300d9017e2cc80210bae017a3e1c6d90e0d1f06393861a8f73147438347b584620e02074c3c501d11e9e38786828f3f1bac31385e88d972abc16486ca8f27173402a82fd165d1e3e42287928f13075c2de81ea8f0321a44168adc8ef32abc0c9825701651d9638c87228ec7192c25782bb0d15) (q (ReplayFast.packedGroup 6 0x1c3412685c3071615ca2e1c179073e0dd22adcad115fe03f40ef883b0e1e0bd40b5406b861e044c0128565103e0ffc03583d082d705e41cf83708143044c0498ad107c212bc02a80250c8e16d44098a930e4a29e41fe80bf014216342c985870bf6088c038878d0db61a2c386863a814302fc3928a9315a200943238aff01fa077c146883b05ea028411185d31566160c390861d0d1609342e1886101ae1fdc0b540a180aa01c436b878c81272a04049855b05a2028455e8ab487370e6c0cf817b12ea29f44b04abd8b3a044c11986ed01fa2be414682930b9a24a43e98ac916961f9c41c875d02da17940aa83fd0806189423d85690d6219aa55ac093156a2ade1e28b05153316ec54c4ab587c60282556c5190e092aae2b2848287f710341fd4a9d89fe1c124dbc6b70ac613823f2c0bf0129156e04989a502260154432822d014212a41f1802f07d21c6c376859d0b9a24a43e987d715921ebc00287e7107205b42f283fd0c4a0f5423d847f091e16942d780bf04961f944db81550ad2156c06b81c10d621974261817d12f926de036832300020e742b447e5893a1bb42548af901fa0b2c2e2875d084e05544db855b0fc92a662e986888143126404981130b42028437684070f9f17340b687cf1251028608980a10126219454c81550b420094116805507c22a142b287d307ee0dec187847a953300941f0822d00aa2a143eb8ac9000a1f9c03a83fd10261ba41ce8322950b0864126824f10ad028624c811301262a143e98b4b01fa2be4165828d0526028441b4a8b81ae072a050c5a10d52028435b4a898b622a1e39385d3061e1862542c22d10ca015449482190b9609343944a81894229fe1f1849a89ef13d427b831094fb09a41dc4093812612841f18a7c863f16d402a822d043e08642bf824d07c21a2c187831e94fb024c24d4a7b80aa1734566807494e721843fb837093030f8c16fc02f05bd024e04983e3005e1ab432385b5130129be0c3812c8127024c24c4387870e17aa52bc5a1004a0f4440481e70f2e2144333866306360c7403a481f8aca044c0128a568daf191c56486db04321a1c345824d0d561c3455243ff804a11ec24183fd017e1b5c03740938126044c1ff83e10aca014c2d080250c8e16d4116881f14af0c3c23d848307fa02fc4e0c6d700e1207e2d0881e87ff168432385b507c2159406b848308fa0ff44e0830e870f14e441e40938c8e16d452b809285bf0fa438d409385be044c0aa8499004a024c25283ff01860e1c02982f9045a093c0368acb04310e1e01a85b505922d4c0ba83e1070d0ffe08985b50c8e0b7c24c8093094a055407e86cb07360f841ff46d78f2214e61fb83d087ff16840898025103e03f4557812f02ea0b8415886cb02260c3c02a82f9045a0ffc3c687e700da0c8c05f86e912710ffe56486d7043229bc1b8431f8e1a0b72049c11302aa16d41f0809307360c7a049c2df0592044c2da815507c216840128a73018600d432380fd07fe05d409680410076207c18785d3006a044c02985b501fa08b4036878d10162b2436d83df0126086417a86c9052216342c3861d0a7209440c64a73822616d407e82df0d9612640aa839b07c229ca53cc5630e4a120a53ac7d9028d29ce07e84990d96044c18fc5a1004a191c18f881f061d0c7e116805514e629d417c86470f1a1e3c56486db0fd60864191831f06ce19843404a7380aa0be41168a7314eb01b403a80bf07fa11fa539c6470f1a1e3c36d87eb0d0e0c8c330831e85bf191c2da82df14af1ab41f1802f13030fa438d859d0dda295a38dcb05082a0f52294c62505b90b7e25780370b6a044c16f852900a6030c0bb8a1708560ffc15e8a7287ff044c24c83878186055432380250b420ffc4d386e9074229d407e85d3061e0e1c30e8205041629da294c499022614a415e817905be12bc32385b50b420f8438d893901a6036453b881f130129de07e858d0b7216f40c6828c8a53044c07e85290931207e3768a748a53168425781550c8e16d412b83e1134e1aac37483a1045a29d42e9830f0c3a0b742c6870d103e14a43404a75880e214a1c3c9a70d56174c187861d05ba16342dc82910d8e0de41c3897285bf044c15882df14e712642da8037095e014c0618177142e10ac0aa8647004a1c6c57b856308f60ff4037878d0db61e64345809514df1c34535c24d05b9285e1ef8afb012d0ffe029824d012a08b43cd867900d90b7e1588a6b09320ac425786470b6a16841f0871b15ee158c16f83ff13811c6e2d08647142d0b7e1878179095e16d42b189810b7a0b7c36182e909c21dc4246871b098d29ae24c85a1095e191c2da825707c2269c50bc6ab0dd22c0c34349c18dda214a4d3c63515ee0b72294c7ed10c106160b2810c82270614089849a862b0b4457941a18dda198a0c2c18502270f8c089418f89761d920c2c185134a044c4d5818f02ca17bc1f080df1381063e0c289ab134a063c0898529062a06642f7817b07c2068435b871715ee24e42b1877101c20ee20d0c6ed07361c0c1de89748333068427b8198862b063c0c289ab0a52269408983150bdd1d6e02e83fa8a5316ec57c82d109762b3c5798b53029e1c2c0cf437b87fa0f420c6c29b054608420c2c9a7091a125401480fd0eb6059406f85650a5217bc08684830e22074c23e829b0c7a) (ReplayFast.packedGroup 6 0x34c42f86830d0e1c3453580a681a701543c78581042e01b2050c04f017a000402a869b058e16d42d085d3061e01dc07c8101014102f618783ab1526158c31a8b088143174c2da80f90c921aac047803b017a04340508b26817b0a9c05e40a181861aac2e980250b6a0154324810d02a60284126861d05ba160c386881d05821a0a050c0c30d56015432480a7014102f614982a904fe2d34569870d10b21a0a053c035004a16d40868153014e0f5c04c40a78ba61e743cd88190cf21a0c296881c81431aac01a85a1004a16d402a86490d0e217c42c86db10221f542c082e703c22b4c1ef82190ba2173c07b80f504fe0f941f3842d04520894149829503e604343e481530dce1514202850c811f18140f682e1011e0e2416e407781f22abc12b81930c3a02e40f680bd025a07a42dc80d901a6004416182110552029a027c3e30002192402a85a10ba60bf416382b7004a16d434d83e1061e06540078077006a093c02784a501421aac387868710c21fdc31d836e809f093c00082fd056e01540f682e102ea162c30e82dd03d21c3416d837705d6013a03bc011061e174c00082fd056e168401280550c9201cc03b84a507fe02864098a9307fa02845ad43ff8022003c355870f073e0fd4343817510c202f43fb824d06dd079e35587a6832b000417e82b70b42009407c80550c920c3c0808073049e06544098a790ac60ff405f83d11002079c353829304fd065615b86490d561c3c341885910c22b4c3fb827f06de0a4c1cf84e4820316840008649094a029c149827f15a62164343868b0d561c345498563104d029e086815302420ffa039caaf00020adc32481ed020201cc0ba819507ea204c53c840d014e2a9438a844687eb1aac387839f14e61a0a163c1df058e0b7e2dd85d30e4e18641f0830e858f1a6c1fa800f004e00b41f184bb05c20b7c16382d907c2174c2dd830f10ae186412986930c6208421fac69b07c600041fa82df806a0f8412789990ba616ec00082fd00aa0c3c30c861d05be010412c826304ca120c2b280c302f60e7c473845b11890b7e2dd8619097603e409782e102ea0ac434982df009f13843fa85650f06013a1fac4bb01f22abc080812f05c20b1c1f08999030e0e7c2e985bb05fa0c3c42b861904a60fd4396889d113602b234dc0010d36077c25785b5057600dc07980550c92009417387e110be2a7c43887630d0e0f8438686a90d562bdc1d585630ee11a6e00081df006e03cc02a8649004a1684173800d0fc20f8454f8a890f96172c2dd830f0e4e186234ac59d07aa0ff45a185ea8cbf1b94312824d0acd10960388acb04390f1e164829085831e5c43041798aaa111a089c6590b31024e3ec8860809f030c04a40019502024c57f811301fa013c0bc80010b6a129c323859d0b9a20d433e88590fa602ec16082b10d9100060bc83e900010c1e1ea85d9093a1092000c1130126013c07e8aff15f220ec16087d30f5e08c42e6805502f20a7c16884a909920f1c1f1802f109620e43c6859d060e16c42c684c50e2e2bdc2c285d907aa0ff4209848f0bd613cc370855909062c2405f83b7000201c22c6c57d0ae71674238c6b10dca198a183c1130126013c07e8aff15f220ec16087d30b9a05e414f82d109520f1c1f188390b3a19f408980fd15fe2be441d82310b9a0c1c14f802f0b3a16ec23884c50e2e2bdc2c285d907aa0ff4209848f0bd613cc370865f0ab21da458486950656264a238c02f0b3a1ac43728a8f0bca0ff431283d501d6127434d86930e0229521e3cac90db60b04364883b05622be42da838b894e02ea160c2f500aa2c7a0bcc49902f2191c2da804f022616743c0878d107201aa0bcc04f01262bfc08980fd15f220ec17a80550b9a08c410f87d71592001441c816b893201ae11885cd00aa1674012840707c2211c03885eb0c4a02fc372892a809f01ac02783e3156d013e24c806b01260f840b58af9053e0b4415884c90b76174c187861d0c321c343858693071618c454c85ab009e0f5c238404f84a60b0401380d30072013a0b5c11301fa2bfc57c883b00aa0c1c182829f05a2132417a82b10b76174c4cc830f0c321874385869b0d2609340b587f50faa086411184e10aca111c0bc839f021e10344b6832f0bfd05ae30c870d05be05ac0ba817d164e1594545438b81fa2bfc57c883b060e0c141e3844685bf186430e870d049a0dda035c06b03bf0b7c24c406b87c61684323809301fa01ac1c586ab03be16342c9865707c2156c18786190c3a06742aa84b90a7e04c4241812f059a099412c8aae8ab70b242b941df8b6a024c57f80fd03be0a3441d870f05620bd4183868310be21843ea85810fee0f842ad8215106218ee1bb8399073e05d459385650399156e187870f0226015410c881f049a093c1cf82dd155e0dc40ce8175097207b21c5c11300aa1684012809315260e2c2c9858707c2204c3928a7907fa17ec05f822313810e2e2d08113004a16d40498aff01fa0a3441d82b105ea0f8440985630e4a29e41fe80bf07a2079e54980550b4200943238801101206a43cb85cb00e201bc050822302a612942fd834f09c21d7c07540a18db6191c34586d70e1a088c07585fa80d7044c02a85a10c8e16d40498ad1095e0f8405086ab0d0e217c43081e70b021fdc2e5830f00d6156c2c686190c3a))) (q (ReplayFast.packedGroup 6 0xb543c442a780ae087456082da807f017c03582250072015c02780790dca010c2e6859d000219242f58839159206a410e824d0e52175c01f84950e0100fe1ec89b480731c9c38e802904ae2a0c02c80a10e520b7405b85850b2e18e401c803f0a0d089635e83a5058a0a9c179404387c601ac014871d00be013c2e6859d0002192403c86e5008620e441e86a70f3206a45a582250607180c2d442258b761c9c01482230142015c0798225049a084c39482850b260ac4163caf309b61a7a112c029014200d416d822502ee15944144225806a0f6404f40a195062d1a03cc72707562bdc2b186b70ee1010e111806b0e3a00a402f804f00021b9402183fd04522d4400c801d0142088c1fe808901be02fc0148b51003a015c01a87270b3a03cc0bb8079049a084c3948593058e0bac401822485d703cc01a85bb0f5a1e6c04b83dd02460ac44d487fc844b19245698224858f17342ce86490f02160442587e1044b0a1459687fc80f3015c014864905b61e745a582248087013c37285bb00be1c9c035871d0b9a16742f1862505ba1864126825704aa164c2ca85970bb2175c01a8057058e0b6c3cd8ab904420bd402182d709762bca021c0df01b61c74014804305d6106c03c84750e0200841a680ff06fe12dc2a042eb82ee1b945a8847b00b615742aa819b0e0225ea16dc0bf015a025416b84bb02ea2d4a163c0290906020c2aa85c6815b02fc06f8177012901ae02785cd0b3a0004056806b0a561f4c5a58888815b013c02f859d07c200bc0568585060d02b611880550b9a02b43948839049a2b2410e4195908e1c9c294406b858e01ac017804f0462015402f85cd0b3a000432487270b7606541ea83fd0826102c24782db075613144d38af70bae093410e87d315922d2c41c85eb0dc21dac58486a90ab2199c080850105260c041a542db8dca1ac434a42c780d61262160c6b70ed906562c28583046201542e6859d0e4e1ca4262865f01d501ae02785cd00aa08c4035821d049a017c0ca406b8fae2b24002883900d5065601284070b3a269c372838680bf013c2e6859d0002192417e805f0b6a0adc2c081470fc21f6454f882104fe0a1407c82930016087c11885be80bf017c1f48194852b03e4153810c832b065424c405f832a017c014804f0002105c1ea85830b0a16bc24c8295150608a428f847f048b09b4122429585fa17342ce864907f21f4c2628b4b08e108a65418382832b0f840ca422595d219a20cac00105fa013c2e6859d032a08bc0f9821b909622220f9cac90d4e087c005893a832b017c02783e30e3a00a400082fd0b9a1674324819507f21f4c3ef8b4b153e03e425d810d136e0a4c3728668832b1c74014800105fa17342ce864900b22a0c1c1808312720ff411186e50bd620e456486a704362a7c1268aaf016d017e00082fd009e17342ce864900aa08c410f85bb0fa61f5c56487df169619f43c3800510722a7c035802f015a126402f858d052e1bb42a88717098a19941588593032902b62dd84030bce18944c8862707aa1c5c5a4851680bf00bc1e280f90b7612642c68717098a2bdc2c282dd07aa0934209848f00be00d41ec80ac832b1aa434f40ad8a9a026459380bf1535017e38b8af705ba16ec26285d90b2e164c2c28aaf015a017c25f85590a8101ce37285ea80d70f8c035404f80ee01cc000804f05f60a5c32480a70b42034c2da83e3032a107440986ab0dd221744258855100606a43f688770b960c3c23d85430aca0e84190875304461c3407585fc832b0f8c2d08025045a0154114830f03e606541124229845a015417d878d0f222b245a58219049a269c355885c844b01c403683fd02aa159423d41f38b6a192412b86a305ba1aac386885d10961b6c34187630d020ac40c981e9894a2d4a0f0c3e1093105e61f0824080e701cc03bc3e1070901ce000804f061e01dc41087e10f0601cc20e847f017e2a0c06f803500ae093c0b0c17b012901ce000804f00ee208456988590fc21f5415b85b505f6029c02a822d063e086425284a7095e093c0394077814e0f8c03b40a7805e1c6a03bc001009e01dc20e8813073a1ba417d85bb0ba60c3c23d847f0c3215742b280e10e3e0efc13b8705144101de17d82970c9201541168a850fa62b243ef87e7153e12ec55089b6809f013c12083e100ee013c12083e3083a110402d805d061e029c0bc847a81a716ec54340a189760b5c0994077809e09041f1800105fa013c120871d01da192405085b5056e01dc220808900b20f8440980df02f60fd2050c04f04820f8405040bd856a1162050c5d30b760c3c20e861908821c2c38f808f80ba171a03bc3e10839013e0ef83e307c2174c34d804f0b420b1c02a830f00ee02f405380a1001e004404783fb096a12e4069810182c205bc28040d381f2111c0c886d48143013c18780a700aa1a6c16385a10ba601dc07c80a10562034c25c810102c20644180812d00320542080c121088e103423d40d3861e029c05e85d3011e2d4c00c8191032e0fec22340a78ba61bd418186cf100a1b7a050c30f0002192402a869b058e16d42d0804f0ba601dc0ca80bd0d5603e405080a702020a4c01d808f094a034c3434195817e030c55541018ba616842da80f9014e0a4c15482a7169a1c3434180d390b2200c33340a7804a16d402a810d02a6) (q (ReplayFast.packedGroup 6 0x93c0b0879d0f061e4c3fa80fd08f9023e0f085650ede1c9c0cc871f02ee15742aa8563087a1104047878588ce0ae2220c39f0696268a047c7270e3e093c21e8199073e05dc047870112ea25a43c4826303f20962047c08f08811dbe3b78784887b1b8437286e9061e107421e476f857204840f085650b7600d421486110f3a014c3b78af909be1a723c9c0f3003d1e1609081e109be1e123c4c26307811e162ae85550b76212434e86530ef70ae4233846f10b51dbe079876e84b71ad412d476f803e126225bc22300ae03b412782f910d1044604b8111096d1db62b185718a1e15c429782b88ed7015c3ba47638b06161430d418f8d6e063a3afc32b0bf51d5615882b5056e2abc25d82e0837305ec0aa883303721e0c3e240a1806602820b1c05b02c62d4401080310e59158e0f085628e5b088c34080ec8e530f8458247218b06161c34e4713960a17e2373c6530a0113a6274886e860f05d40be83068d2f062434b46e395de1d9a36bc64901e61b5a0eac211047a0aa40ea41a18b3a068236fc4030f9d1b5e15a87928abf0ad42a844ab8c6e174c2dd87270abd00061f184a107d20f8c2da84ab014e21142da803507be10a400046d584460862367c5190a011ae62da82da8d47015c3d082188d37166434085d28d0b093c5ac46818b9a093c02b877b1589197e25484988c771644250463182fe181621482b88b7f16744448aeb127516e6319892e8a0f174c31b8506858b0b1438c86b90d3d16462e68ada8b1f037c0e8458d8cd2222437086e5075618d43b6458b875207322acc5b50351151607987588a8308b4542452d8ba61862294c52b12510a6610881a505320a321c3c3e1070d149e324867c8a1b1e7440783de8a0f09ac2fe41b181da06c2272c057013112de3be879c892f16ec436447d86ea0dcc15882f5052111ee3f3832488eb129c342447382060a32238c59d080e08cc4d883d088270be402a841288b71c942fc4459890611f43128ae4885b00a40414425897626da209c5cd043d03a659d810301d1051e2e68055167e051a206c64b056e0a12205c5b90c610a8632682d105410ffe02a82310acd010e015804287f70ac415b82a182060a8414643f5883a1c942ff43ed8c9229d21f5c78d00e10f9e0a9807487cb054c0e643dd80aa10921e3c76f00e10ef616582ff07790e1e1f18386877b2be4148439387d20f8424b43898d56191c34043878aca07421c1c103078d0dfe126839486ef1b643dc434d8a261c1a1a5c3bd040a0efa02ec0f30066017218fc5d30c66186201ec58f00790c1e1d781cc807b164401e4195832a034a175c3df154e1a0216dcaa907bd0b56298856e858f014c0aa87da8573000415c849a80df014c0a98b27018601ba160c0f300661d62153c5bb05ae1fba0cac0570b9a007c153883d049a093c0ca42b980020ace1f184a0854f08c400f8996847700cc07980a111160ea2114c2d90f110896324857282c3014c0618160843703e427241f38b3a1b940f940a181e602820f9c6b1160105ae1c78393056205d409140eb85da0eea056c27b0ccd01760be805c814305f415a812280f303c455180f880e7027c035cb3506e5017e354885c80bb2b54091404f8a2e0f52021c41707a900e607982b50a4d007e012877c800301dc02785cd000219242ce801f0b6a051c3ec85810fc2017c0218039052e206c46b805c8073010c0008649009e167400f85b5106a21642e6867d00be01ac25386ad07161e5415982b9007101765418059155e064c05a40398e1a167441a880d0f02212c41c85cd00ba00d402b83df00720fac1f6842d044e08ac33187850dc61b9443a871280d70004027801f0b3a19242da8781109620d442c804300521c74035856300be0eac3cd88390b9a017401a8057134e2bdc49c8635049a2c2405686e1060501ae2da859d0c921aac3728303057612bc343405d8e3a00a42ce8257045202844d383fd044601ca021c04f0b9a0004324859d003e16d441a88590cfa017c02a82310086129c3ca870d0071010e02780010c92167400f85b50f0220e43c6816a803f007c1f4849907c2007a01fc3ab0581007e035802900be013c2e6859d0002192400f841707aa126401f8417045200d420b822900ae1c742c28583005217342ce872701d61ca426289950c4a093412a86e50ae6159c42582230f32022406d80ad052a1d8200fc04f0b9a1674000801f007f08bc10d82fb03e5007e1f1801e807317342ce87d3107a087412689a705ba1b9431285e4803f017c112804300d6013c2e687270b7600e401a801f007e036c153824d0e520b742c285930b2e18e428382d5058d00fe01f83fd00d6017c112803900ae013c03c86e500861c7401485cd0b3a11fc042875508fa189402e85550ace093439485d7088d00fe02f806b044a00e402b804f00f21b9439380430e3a00a42e6859d000219242f58839107a1d5c56481a916960874181824d0e520b742c985d7007e02fc06f817705d500fe01a8057009e17342ce86e50bd620e4000864900521c7441e8b4b06062b2410f81a90f5600fc239882901e6192433483db04f2048a01fc6e50eaa11f42ae85650aaa1c040bb819b12f5007e02f806b044a00e401a872700861c74014804f0b9a00fc1fe8b510112006400f80db01c20a9c126872905ba161431c823b0422) (ReplayFast.packedGroup 6 0x5140a7897e827b037420e884c826f037409b813d02af0be40ab814500b6053c0a680810166093c23188de82af118c47441458ba60c4436c86dd0ec617ea09ec2f9137628645138277050e282418d831914b2253c36c815b062104de313822f1375049e2df849a82371b4c38384eb033904662148ac4822f1c7404041118056147a083c16903a504162ce86ed082103be1ee8025161e1674250407b89aa001a025c23100aa1e041f5404792ea01ec0038499092a29044928107009623dc0e281d3008e059408284610212280c17181450f761ef4077882b03de044426d82b91472148c2a78505146211a41f98a470796097c2e0862a8223001c5208a4b0e6e293c24d86ab14060a5c57c828d10761b745334107924a001c520810703662522083c0071482045c47b81190572114c05484f9146101ee4ba8107124a01ec0884117836e2492083c975020e07040258a40820f23dc08389250572135c269846308ae14f45258a41148e1b8c5184107924a041c088c4d71495041e47b8925008e0ae426984cf148228e428781bd08da119c2438949148e28c4033850b04be00a406580850f4a00743df87cd0aae055c25184e7081101ee4928107023223dc0d78949057201ec21b41078a8e290429984d080f7041c28d8925026e03e445488a711ee06dc06380c3148214cc2b782b90ece133c2338a3903b6049c03d802080972494269804b0a86201c0f08134809712644ba81bb1292142449284db057228e4025842901520f8429180bf01be153c0298025104a07c409e81170221046608d8135057211ac0ed826b085202c452089250366252408c807c82370ae4058811b1481076e5188a47135a17842ff413595c60ae208dc0d701521eca08cca3708de2b8c40386a9148211ac51880bf00aa088c2178433026a00d4123824302360464053849b091a12542fc8025079a161c49285db0c92198c42588510f321e3c04b806d02ea06b41f2413583b607741ea84070ba617e208dca3708de290426989248233091c2e940b58f8a1c2c05a817b0c5225d205ac119146e10ac01a86dd0d221f143498a1514721c3417a80b5017e037c029824f00d605d408d8b5280d701ac04a41198f8a1a4c50a86dd0d2214ec30b860b13ce291c1b28975029e067c05a81c11482117c2178118816b23dc3e28693142a1b7405a813506ca02444f38617146d04d636e88f70d2228e44ba814f026a0f5c51b41358c16291c29f8a3908c610bc08c8a41000e133c49241199472132c22340b58d2628543488a39016a25d40c38119124902d650a8a3902ea0d9408d89e7155e04d400e861701691f1636e819d0a760ae23d9c975035a2492348c537033a1a423d3c7a711e223cc3a288f68f4f1e9c3a8874912291e9e4858747121d1e864888751122d15b62b68006830b00a40c24789804a2d6a1bdc007034a04cc09684a502ea0f7c50b880d017e1ffc1bd84848edb195c41d463986360c7403645c98b761aec31c85c889231244280476187de19623adc5bb0c66247a238c02508e11d5612685cd16b11d4e57c883a8e5f1b84372856916111c8e35486b10ad21a62140cac90d4e0874140824d10e51c861f4840e8d130f8c017467f893a1402186c3c50ec21a2213bc30d09fe09da17fc2f516660bfa2e2c0fd0b8919661f180a68c8b17f42ff87050b4d06d625d81b48c8710a404f463187421ba419145ed8eaa15422e2c64f054a20ea2e1c4af0b6a18c22b1c6270462158a2b2c48d0bb5158e201859d0dca17b22aec083152a190c224455587c210da003c00709bf07842074479852e2a82207c43705710df63828a4e867f103c21785d90eb50aee56484dc837316d432587ca8337191457c86ab0ab22c020afc70d0e1e12ec18a41218b6a047e32381e6816311bc15c40078b86126400380350ac6150c28784df0242126c3b6848d057216842aa8429085e11b4233846f0162030c08f8849088e057c1d081b902e71c9c391415f9092030c02984f30202057c0cd87010ba60aec2fe87c10b0e1c84153870d073e05ec0b942bb8ba603e411183430f82043435182fd14d1066e0618053123222f448089151182101c39a874d034e174c48e87270f8205ce17e807282bf1b8437285ff0ba6088c2fc87c10b0e1a8c17e82a6823f030c02984290b4203e43558647117623fc4898407023e057c370872f0e8e17fc48d88f50c2e0ce419f88e3021a093c007837c82bf198c48c884b0dea1e640808097034e22fa08fc1550dd222fc48c8a9d02e502c615c846f08ce10a42a1843d0ef621242da86ab0c8e198c4258803101621dc1ef878101f202c438e80ed011102c635583a10ea61c3c33f80b1011f0b242e2400789320ae401a808f07c21dbc408885f102a1ecc3d1880d100615940bb855d0aaa1e242b1842908ce11bc2da84af057603f400382b1057a2a342e286ab0b4210f43bd865908f1001e0bb8007023e025c0d7819b02be158c26f812109361aac4be419b82ee00a4042805b0242066c49942bb81e60aec0914789806a1e243d181e10aca18143084789811e00d440a876f96be0ae22e1c1e10ac911061278374811f126c0f0856502ee157401a85630ede1c34393871f0332023c3c2878908821e541278161166a170a3cac2b1056a0a7a3c4c053073e05dc37086e5061e174c2fc87130b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec1298137046e041c1d985710a96032402c846304de27c40a2c9bb0426289c196842c828715c42a585d303ba050c23189f11376084c513832f065229643308a088287242c46988df0e82084c487832f11d1041e2e98137046e18dc0ee807b04a6041c13a80d50a960e7c2b88a3d1142227c0a28157147e1aac3a085bb100e187437f87290bfa050c24c415784a618dc2e98209040a1b1c2dd861b0c3a1a34394808c828b082410286b10cba28fa09bc07b04a618dc1ce825f026e041c116804d04d617dc0ab87a7028a0a1e2308a3c82af001c12e8af108760b720a2c4630f4d04de12f82f900f6094c31b834b04d209bc143813702ae08b44678145029e05340e541578632117c0ab431985f22354475822d063104de2308136863301640a2814f029a0204059413780f6094c12f834b04de0a1c1348637026e08b423189ba850f070c12e843b0171097e1ce807b0c6e174c12f82690e5217f212fc2530c6e041c116804d04d606ec479845511d906ee2318457145d041e11c80cf04e901ee31b85d300f60e7417c8107037609941318261009a08b412f828702ba286c22e8a1e850f0e7420f8461050e0fbc003428788c628f212fc2f9073a174c1ee88e7038213dc0ae825d95de001a0ddc10700f60e741278209040e08140fb81bb089209ac13480c511b906ee083807b049e18dc0dd825d045a0314466425d85f2093c12e89d711b6119422e845102ae27440f789d284bb051402d814d085906ee083807b05f20e74127863704de26144e7822d09ee051427781ba820f01ec1ce824f020e09bc070826504d608b44c2410780f60be41ce824f00ae041c131826104ba1074116801b021608640be870d15721fc41b9425d8ba618dc18d82f9073a05744cd822d037b0f5c1a8415d8bfe1b6418884ef0c89041e03d82f9073a093c02b86370ba60824103820503ee041c13a88dd139e088c224827704322b243f3815d13ba019c19186e10dd205020aec63713c6223c10482050bee17d44f38a990e8a1d044f089e50d9a001a083c07b05f2093c31b85d3069609a4083822d119a260c0a284ff09de053c0a6864512ae02444c484670395041e20e8089038e121203dc637046e0574083807b083a03840de85fe80f7041c0ae85d3046e18dc0ee824f050e01ec2ff85fd0dfe1d8c29d81bb037b09d41a0808883770374137854b073e06ea03dc5d30c6e093c11b81dd020e0a1c12f815d084201ec05f80dd04de0c642a5839f13d21c2c0ddc56d13c101ee13a83b302f6152c06388c311be056c03d410784be05742e982370c6e07741278265020e001c12e81bd018e06c40dd85110926107a12ec41d04b9041e132863706a2098c13285d3046e18dc0ee81070379097e0ae85d30c6e1c3438785bb0c362654132826304be07041a88107818e041a1a8c41d0909097e2e982370c6e001c29781bb06a20f8c18d415d8ba608dc31b81dd049e097c132826302ba03140de870d0e1e16ec4ca81c1000e14bc2b58aef0dfe17fa0e0c1c10e761cf447841c192161cfc47941bd84c6099431b85d3041208141ee81bd0f4e070430b861307ca242c482887f10fa1d3c221891311fa1b1c346840887cb0824102874d0ea221e443d890d12061b1c34684450b3217c447d41bd84ca082410280070d6219740de89130c2e2bc4483844511fd0f7647c88f30c2e23bc226844511e223b41accaf1000d057612f826304ca174c11b863703ba093c18d82b90c2e10bc219861507ba0f8c003848508320d640e080c307ca012445588ad1492290c03287451296057452743e587ca1d443a488b9138a298c45b80650dea17c41f5895287cb22d44df88b314b601943a3895114be05760ae86f50be21404329859886b3174c1f284010e660d6439f873d143222bc52c88b10d1e10262f885988803174c024840111e2030c0328b2712891006398873b114622944798a470186019437a85f1128e0fae2cc815d0dcd0f963ee83e5148a1cec51f43e58e6e1cd451e43dd8e1e076c1ebc3e3000d0c6e20a8b050bf9097e2e982370c6e0774127831b04be05ec1eb83dd05ba18742c185bb0bf61aac36989670a7e06721eec39f018605ec12780570c6e174c21483190a9a00d42dd879d0f06186c3fa870d06e60bf455b8af908fa03c400f43d7873e05ec12780570412081436385bb006a186c30e870d0d2610a403982f505fa2b3a18dc5d3046e18dc0ee824f041208140628287063216ec30d853b07ae0c6c346865d000e0f7444988910e5216621eec5d30c6e152c1d983dd0ea21d2444b889513f616642f88b05080227aa1eec45f13c50f5e358800706ca09bc1d9854b11bd0d961b289e10e96278a1b2c74f0e9a27c218dc8e313f209bc4f287510e8e27cc4ff866d000d0c6610482050e1e1b1c35588e313f22804137853b13ca06743a386d313fd0a1e10482050c3a16ec36386ab085627ba12fc0e5076609d20f8c48504de03940aa817b033e24c20f7c553000d07762d3860883b7082410286c70d56298452e8a010ea2098c52641c18382099413182670f4223e20e0c9f711ca09cc13789fd0ea227a20dec209040a1974358891b04ca28020ddc00703622bbc20e41af931e01944a1415b8a7e14f416e4137873a04dc1a589e104ea04f612780ce826f0be406e813d026e055c4f88a2706ca) (ReplayFast.packedGroup 6 0x9b4038839d045e0132038c063009e016406780e50412081c10281f700e205a4014855c80e3013c067825300b2031405b843b016601c4031826d04e20394024839f0a9615c409e804d14862904109870f06ce2874507814f0db2043c18982d0818b018c136804f019e045a038c0e500f61b941c9406384a601ec072862700920b7421d806300e20ecc2a58571020e296c387836306d616ec513897f0c360cbc0a785d714b2043c18986e5054101c6031826904a6013c067807b01ca189c375822f05f2270c4c5899d0f8614740884063809e033c129807b01ca189c13a8235073a1bac17c8a1f11e6291c1bb81ba809f01ec062823104a6039420186270092173402780bf019201c456488390f3e17a41d9806304da0b740a181c680c7100c02687490e6626fc4d98063000d01c602a85cd0826087c10e83b306aa0d8c026826d1491013e02a807b046203942018627009e00941e38846809f01c403d80c50462094c072804901de045416e87630872013a038c05500f6173411880e50806008c038878d0f2e2b24421821f0ac60a3a08ac27104da09cc026835d11b103be02a807b0b9a08c407284030c4e0874564883914d9031603d80e50806189c06285cd049e08c407740e5828a01240f882b9006a03942338429022a01ec0e3817b02ae08d420b871d0b9a2b142cf80af0f362ae426e84e30c5a0bd4372819b0171055e02481f101ca045415c8467028a071c0bd839f006a10a431e807b02ae16ec06181db04c61d8c30d85930b2a165c118869a83b7070447c41c7876607120abc04903e20ae401a84290e1e055c24d870f01ca0ae4233804903e218f412781da82af16d425386af05d6191c1594145809207c4072807b026f0ff42e6822f0d0a2b2441c8b110b3a167c25041158c7a099423582dc81cb01240f8807b022a09bc13580e101ca0e7c1188144822b18f42428287086601240f8807b000e04541ce86eb026e05ec2b7834b09de144c0cf8974826f0e7402481f1006a10a403d856102ae014c11981370216098c2e6824f0fa2261c03381c7126d055e03d86eb073a1734127822f05f21a1456487e70646054c0ab826904c2273c3e189e6822b0a1c08a82d502d20a2a16ac04903e2093c03d85cd076600d4214805304621f443408b2702ea01ec118804905aa098409b835b06be019c4f642d582160d7c4d98067127904560038287086601240f8863d00f605ec2b784ef0a2a144c0cf828b0186231c08a85df11950a2e11a8088850f18f423f425f85420b440ffc65d0d3d07c631e8253086e0b720b8cac9043d055e06e80888093012415c414582f6006c0cc8958827b152c2b889e081ab0b54003408d883605c40444049811a01ec305861701aa012413a813d028a0ecc08383990a7610a4386843700ae05ec01a8ac500e61e0c17a82fd0fea055c32b819d15f1055e1cc8375056211f4145833b015d051606a8617011a01ec375822f05f226344c186d30e0e13bc188413d811a185c305804904ea0e6406a853b00f6051409e83b30dd608cc4c6898b0da6055c383862709de147429081f0828b08c421b8627131504f606182311199012606a86170c16023403d813d046209bc03d898b0092189c1cf80e4827b038406e81078c4e152c2b889f081ab041c09e810704de023403d8231049e01241cf80d4820f041c1278436822b05ec061819f1191041e305808d00f6189c0888359020d04461f8824f07c20442083c07b07e6145c03d8627011a185c3058275049e016408383b30a960512083c6eb045e0a1c4e1408d80f609ac1368269020e07fc0468115046a093c375825f086e189c4798a4703760a1e36987b884bf092c241408d83fe041c130826904da09ac03d89e3111e278444683650c4e1d144f289e70da6097c04684810a3a1c04338408d886602340ce868c84bf19bc380851d090904560ff810704d209b4135807b049e04543d382b9086e189c1434115849e01ec083826904da045415c424b8c4e23cc51a844f1479045621b84390806189c08a8a2e83ff041c130826904da01ec15c8137046a1bac0ab89e7148e093c313843682af1b4c1a6413784c209a4136826b00f607fc1258143049e278c46e862708ce27742ef806713ce0d1c49f40b981fa02e2083c107049e04dc15c8143800e0fa421b4137873a041c1aa839f04d209b41358137068e074a09bc1370666074a09bc137144e1d1c51541378e921d445164107873a0e7c134826b02861b4c1a38137020e067209bc39d02860cd409b874d0ea209840ab89f313aa1a4c1a989ca82af0e740a183350da604dc3a6807b04c2144c380815705fa17120abc67113b1050e09b874d0e8e1d441308209040a27d44ff80070cba1b3438f8693139a0d5c1a9896913b6053c1898620826f01ec1ce85cd044608d402a821d159220e4130826d04d6238409b82230dc20d1c2f48067128104de03d839d0b9a088c11a8055043a2b2441c884704da09844fd86e50941041e29f8531039d01a6085806911f103661cf839d02d102e657f883a80f70824103820503ee174c31b807b04a6041c06c843710ae0b7430e80b90b06056c0ce86dd0da617ec2fc823d04d21e141ce82f9143e28743a28a20820f18dc03d8253026e08dc083826f0766050c2b8854b0ba6077412f887b10f2055c486425f8c6e)) (q (ReplayFast.packedGroup 6 0x4dc12c81f503c62bcc252815708520464118814482af1434562414589fa13b412384070796256a04ec0d102fa13d40d1801d00a600d43288049078a093c2dd85d70e3e04dc05582590b3207f40fa81f903c6166c58285ad013a091c2e682310dca19744b18567000e1cec4ae4137803a01dc311861b08520c3c1188680823316ec187871f0a5903660be836c803b007415c409d8b76194406c404781fe043200ec04702ca01dc06f809d086e00d4214801d0092041c09b817500260724075818480c717341178684808f02741ce806300ee10dc00e804902f60efc37580470e060aca04ec077086e10a404e814502f6046400e414580c601dc0a283e3082d053e56484e2828b05a403b80df086e00d421480890e5a05d400981450391052e168810e828b0ce40c240138026052a063c1750395018e0038077086e027400e8049018e037c06d83a3073e05ec0a286eb00c60efc25d819912de25d44b8874b0e061ad44b94145818e02fc2148077086e037c0bd824f01361e6c55c809d022e00720a1c57b1522046e2f283fd0c4a1212063c007013a01dc21b8035085200740638107023300d4562879b1572045e26e84e305ea2be405c4063813a01dc21b8035085200740318117020f08bc3404063800e012403183ba81b31c7c34f40b58976138204ec077016a0e7c06f80d9073a0e64083809d0052071415585dd021a001c32582fd00f21abc598813c820f041c00e40b581a2093c05a41118e1e1f1452740b5803a034405a811102320d842ce86e50c8e1aac33182bb1095046600e870f016a1aac323811102320dcc17a801d016a1aac323859d0dca0af415b810305621b2414989af0cc904662ce86e516821fca088c01d016a167437286470d562c0c09040b581a2007408881190286193c387804905620af404e84730206045437583bb052202d4526811b1495050e08c849b02220344387801d027a217c43087d50fee11040be862e827b1c3c23a411989360444068870f056e11d417e864b056e21644308ad30fee103413f844101e20a4c0bd8184816b19cc05a8a4e822f001c0ba817b0b1d0456327829d057e11ca088c6af0935041e35586470dca16744e3401d803a034603b840e803b01dc20e801d05ea0bf417c80ed01a202e206ac41d01be06c2068c0770b26161c18785fc813b0adc15e864f07f5007603b830f0ba6007406882b7057a040c158841d013a17fc2fe8587052211cc0ae8330813b015c03b830f0ba6007406882b7057a040c158824f01aa1c3c20e822301da08645648ab90fce1fc404e81070bf21b8419082930309041e2c385a708e60a4c55040d180ee035400e870f049e0dbc3fa87d5083a03442bf83f881ab01dc1cf80df020d034602b8077061e174c3f987f510321f541fc82190af6088c0f385a70bf9007603b80d1049e007405f80df073e05ec01a80d5022204540cc82b512ca25ac0f1804e822b044406a80d1006a01dc00e80df02f60e7c05f824f0b76174c18782fd022a287c02b806b0e1a1cec30c846f1439045608882fd00ee0c3c2e985bb01a200d400e80df02f60e7c05f824f083a015c027827700d6075c076870d0bfe17f430c86d90b1210a418980f90052058a088cb3b01aa034401a8077003a037c0bd839f017e093c20e804900ae02543cd878315721fd408882590b76174c18781fd03f2078c08a819912d6221426c8a99087a25d42f98acf02ba0cc40ec411595f2013408182f508fa0864386815f0446057412f411182f625940cc804d029e067c187815a81ab034401a8077003a037c0bd839f017e093c02483c103f22694027c0770092015c12c82fd00d61c342dd85d3061e186a00ec0d1049e01dc20e8049003a05d40bd817d03620be402780d507760bb417882e916a612ec08782771246135c4ec410f95f211ca06ac04f00ee1074068824f003a05ec0d882f9020e223444789cf0ba60c3c26c827702ba10f454c85f313cd013e03b841d01a2093c00e817b036205f417c8107009202ac12c85bb061e07f40fc81e30776013c1b48a111132283439a84d904ee284c57c865d02bd013e068824f003a05d40bd817d00ee10740d882f9009209640fc83bb03c607f42dd80ab020e035430b8a23115a09dc26c8af903fe24d200ec077061e174c2dd80d1006a00743868619085212dc0de831a803b041c03b841d021e0dcc00e82f5009d043e06880350fea1e0c08c80d580ee267a00ec375056a2be406a801d08f9041e03b841d073e0e740d840d586e60bf417c8af901da11f4009808681a301dc20e830f086e03442dd852d0a1e03543a140ef934a0a7c2ee82cf002e009c0168a9901cb168c10840dd955e29ba038c10308e61b242c9858700e1031e0ba817b0e21031602082288167001c27040ab83ae0962048c3e1078901ee57c831480e30cbc3af40638d7a1382027c2fd009b2be41688103052101260278049073e037406c80e50732074c1f480068093013c031804d049e0394024807b00e209c41338273027a27a40b4870f051616ec58680910856277a048c13d03de02ac0e740718c4e01c44f1826511e6031c0b4828b012207bc0e940918c4e23cc51a824b01220974299897080e3098c08383b280c7013402b824f00f6173407286270dd608bc2b386850b3e2b2441c8ac6809b039403d806304e2) (q (ReplayFast.packedGroup 6 0xae2060cb27129a24244968a51140e1424060806505c604ec4dc87b706561efc512814902b102ae049801b0146061c0ba8005013a052c38780fd094a04a431086c905ea093c1b987f30fea20643ea886b0711028e04e80930436003c593800502961c3c07e8077025e04b425282b10146001c24d81cb0572191c06b85b5085200d416d40a3813a024c10d8005001e03f40978487005e01cc260814a80e7024c00280fd031604bc1f184b880bb0274049800501fa012405085370a7e01741e0821b001e04ba02ec2bf0261006e0028093013a052c38780fd0092006c1dd8115057e0bc437486ab051a195c5568a650262028200dc005012602740a5870f003a0124051801b018a01743578a4d0d8a045436682030485017604980c5000a02740a5870f092a02ac0a9849b018a0014049809d02961c3c07e86e900ba293c41d865700e502ae502894b062e0c7424d80ab06f9031603b80b5814210cc15c40a3845a0072050c005012602740a580fd033a20b43b6409d800a2bfc049839d013a0a8c00e8049045a056a049c0d1049e05f400e8053006e01dc049870d0e1e16ec05080a3061e14b4214809f0f362ae417c85408147012400280930e1e269405083bb073a1c3400e82330492042a050c0930e1e16ec0028af90e1a05f401b80fd00ee012457f829f0f2a02e416782f504b2057409b85850bba009c01686890b92257a049c17d003a014c01b80930c0a027a049c17d006e1e74407876f0f061fd43cd8ab9000a03f40248af908fa0e7c1ce80b90ff203ba03cc30f0ba610543894073873a1c3c38284eb0a4206744a5405d8dd20e7438781110db21c142758521105a252a00ac0bf012d001602e8005002a007436b8015000a007420380d1004a1b942ce8119057210a401a83e300d6129425d870f056e1ae2035c007028a138202ec005002a1b942ce811900ba212c56c849880bb01dc15c8437029e0052027c65f0141005603b840f000a00543c58861009e0adc090404f802a1f8c00e805300ee01743f1806b006a174c03b804e80d70074029807701e601760068025014d001608c801d000a03cc15a82fd050a1f8c068805300ba003425480a2800b0bf40024061800e07340e981750fc900160028060802b00d400a406180c21e2c430806b0b6a01e2006c03500190186030806b89420f8c00386b5016901860688035002a0aac00e82b715ae018400b880109361b6c04940618e1e00741cf817b06e21fd43c186051065005e10d802f0b3e03aa00ac5d3027a01dc0a08015002e013e05380f100ee0c3c024804f02ea018412c81e505b204b2030c5bb0c360f8c00384bb16a61a4c270404f800a01dc187804f164e16ec030824f05fa0074029804900d6096430e861b085210cc217870d00e60e641f18007088e06040e6406b818a079416c82e50ec212ea027c24f05fa00740298049073e030c0bd804f00d607ec0fc80e707820f8c00381c0802f093c00282fd003a014c08c870f056e1aac090827f02ba217c42c886105262c9c10d87d510061fdc017821906de168411183990cc61b841a74015849e001417e801d00a601dc18781190c1e077415583fd082a088c10c87d30fae2b2440c878702c2086c3c48015002e126c2ba815f09b10506127800505fa04f408c8285050610341588293003a01dc32c805309760b8424c800f0281058e2d0849882bb00741cf817b02c22cd41b64141803e086c3ce8160827b046454f407980f2046600e80770af2192408c80050dfa04f4400816302ba00941e883fd061e05020b1c1190ba504f600281190c9215fc00e80771592174c18781dd044604f20aec077082a0c3c3894119800a192425083e3023104f617e83808233007420381190af2057409e883c82bb192c32486b5000e15fc2bc85eb0bce1d043a28747147e26f41958339145209f4505413d880e009429c411984620072030c4ff00c1024e357813c800b0bdc00e807700aa08b400287e715921b6c353852b08262a142bd857f104201e60af849a800b001400e822d05ee11e403b849b0942009403c857f02b901e600e822d05ee11e424d800500ee01e4049815f10be04642c040938d5e0adc00e857b0a56024c09e4079803a08b417b84790942009424d800500ee01e42bd815d8a561f4c1fb83d1080e196203cc01d045a0bdc23c849b000a015403b8147150a1f4c08c867c800b007411682f708f215d42bc85770fa61f7c40c8abb00f2057424d84a10b3e057c0028153021a005400b84d8800b0074012822d0aee1f5c0028055079a01d20afc70f056e1abc341415d803a08b41ce8049013a0ab40adc243003504662e6865881d7101c1e8406180c20342055ca4f0db2288a04ec04901d5018608c809d0bae0f142dd80490e3e056c30d80ab003a13f401780f900c20964020802082b712841278077061e189400e859d0dca17341ff4119813a056c2ea865100ee01242dd871f0231056e2cf801d080e00942dd871f07c612ec12d884900f61b9432481458d521ddc1e84119861e186c08c8af305b2096208cc3e309750276068824f01a213d40d18145013a15ec0be801d00a600d427e84fb09da01dc08c8429013e1e743cd8793157214a4279411989fa13b408c840707960f644bc4145813a03440be84f503461c7c2eb85bb006a194400e80770092) (ReplayFast.packedGroup 6 0x7457f814b057201dc2da8429086e00d401683df102a1e8c40687ff0ab6001457b8007093612642f78647004a20cc16d80170e1a1be2016c01d15fe052c15c80770b6a10dc01a855b000a2bdc219842f0852040c2528069000e123424d84990bde0094032805309c212542b286c10d86195c08084470b520c140078027005a1b24097837b059a05d41da8ac506921e6c2c8823c803b01dc0268659020600c436582c9006a00740298077009a029c01282b9000e023c214842f08660c3c02e84a5097616d41ef880d102a01cc33c87a3049a0264538822d017e030c24281cb07fa0f9a039c03105921884081808f057201dc02680a7085e10cc02e84bb0c8e1b2c01a8065003a0094214880d102a19e440187a314e208b416389a100fd01765a9805b8322111a018c01d009a0ae42148077000a034402d849b084a16d4323824f006a00140538065004a126c00380530e4a00c41ef84a509c21aa452b83fd090a02fc04c879d0f362d2c33c86670c72198a02dc04d130100c64068ab90043014c02e401d809a0ae403b8103167610740108431086a049402c8a830b2a16241e4872b011e0074378845a804301dc05a804d0206174c18780210592023c02d80310b06161c2d1838308e60a6c033818d08920944070827506f2186a033c04104aa07aa018c077061e174c15c8433085e02d420e85fd0bf208e453b80310d9d016e0c880fa80632cec1e4811280430ae403b8035009a0c3c2e9841d0852001412782f9004217f411184b70d4605d40bd80bf02ca15a40e54021809a01dc002830f0ba6019c05a85830b0e168c2d580210c361c54018805b07c6069400380e106a1016e03b80b5009a1074014810308e60a4414d818d06221124070805b010d00c61668920804301342d585a30b12161c03b841d000a19ec1878067016a00a40818b3b00e6069412c82910082008402d82e10622122c0184073883a03842428659000d019e0ef804d80ce0284074803500ee105c25082b90852010c05a85830b0a16bc24e848f01720b4408789a5021201cc02680c10a5e1dea026c04d05ea26941688067014203a415c842900ee02fc070830d008207ac126822f0d4503060448245090901ce03b80670142128437680e9057210a408184f509fe023c00e8073020e037c2b480c681430f8c0508077097626dc00289aa814329fc1f1848d0c8e1bb42da859f00ce00a415c8077020610bc21980a1011e181c3c0884b0605028653f85b50c8e01dc207859f014102d606d884e80cf02d403385b5094208cc59d859d0dda191c0a3878105ea0be442586030511019e05a85cd00aa08cc15c842900ee040c57c82d10a5218843eb8ac90b3a1bb43c387e70f9e1d74033815501ba00d404c849d091e10bc219824f108102d62cf8407016a0b443e786ed0c4102d6203859f0b9a08cc03b85b507c602d400286eb0592214c32386208173191c2da84990d5a129c38481a0816b167c24d86ed0bd620e421286470ab102ae002850315661bc418840a3800a174c31f40a180c6173453a409d883a17f2049c0df0e2101ee312830f0b9a041202ec22d00b901ce081808f0cae0a4436c822f073501c6002872680d3129425385bb0e2e01ea032c5a10935017612782f9043100c6002803100d2001402e812b0082003c0818211031a136c179810d08e61b241d8814d0cae0c42018c4bb0b6a017401884a5057210a41ef880d0b22126a02ec007000a017405f82b900ca0afc09481a50c821b0424283f30932125424d840b079617bc38883b90ee21dcc369842680cb040c032812c80d31b04205406582ea0ae421484bb0b6a129400d840e80bb103c15c8429020612ec2da84a5006a0f7c40a88110f46217c02e8175025a0ac424d86470d160dac272405d897616d415c84290093129400dc03502ad001600e8005012602740a5801b07320e7c1ce821b014600bc0ba818700a60f5c0e280bf009212942da8035057210a450b4049813a006c1ce839f012600140a5870f0146086c007802f0316028403b801d07ae0e640e281350092126c05f818700a605d417082b10b6a00d415c811f0852108c42f40498e7201242538a510ea2294a024c129090e188425186c50a3229743a48a6480370014049809d02961c3c03b801b00ba012459380a30156062c0508a051296249c51d82e300ca290c253800680cb13342918509030604fa024c05d000a024c04e814b0e1e03f400e804900ca171436486ab057e031452686c50d8e001c1078a43124e0ae40d681b712ee23e407380a880cb006c032805d000a024c04e814b0e1e007403b8337066602d4527806914861d145248927026a06dc47c4069816201a405c406580ba0014049809d02961c3c00e807700e201cc4a5806511f2019c05cc785146501ce049809d014214dc29f85a9001e07b2038c05d000a024c04e814b0e1e01dc05880b500cb252c52181b3124d017600d8005012602740a5870f01fa007403b804900ba01cc1e0820b041a07e41008115057e0bc414c86ab0d92164c2c3832f06560cb453289c912aa1b94032860100e211dc48d4073803601740028093013a052c38780fd003a0124593821b001e00bc03980a3030e06040df81c3015604cc16680c101720cac1278259035e239205cc005012602740a580770172195c2538447085e)))) (q (q (ReplayFast.packedGroup 6 0x17340a281470fa61ed401485810fc2042432d827e828f149c54041458b9a2a042ce82fd07da13720a1c00509761adc0594141952e01ba09fc3170aee198a063c5d30c66183205bca75103502d615c8429016a212c1f4849d091e01c41d784a1005e0ae438d842f08662bdc2ce872f10821c8c3248662816b12a4019805310162b243cc817f07d215ec2b485290031008e09f82b9004a16d424c83e908662604250857d0b62008c06385870b4a123c26180b7091202d209fc025101600cc32f8086827b1924540413b90121e5c4008799000a00d4029816100de01861db806081431c340388647014104de2da82bd095e1a1c42f88110b8504d62da82b7000e192400286690cce1b8435487690e1a1a2c099c4a5016504c62ce858c80d71684035412f806a0652095c575028504a61188146824316d4175411f90ce1c7208dc035142d02862da80a0822f018c08b411982ee0c1a037c06f0e390456019861e822708c453d4069861e01a2088c75504ad043e42f8811010d042e32880ba821317b4540410580661842081c5bb098903ee00381ca81e3157c540408b80e2022a06bc02901ad03be2e9875a81d701c412d40e985f6219206ec551150103160388654817701c457940b780e21a7205ac071017501d61698074815f01c4350405f87c6017c05782cb018a1882057c0671501017e2dd82d700e202bc5a580b50b420f8c25d805e816b193415389810d6902be3ce803507c60b7c0da842914e102960128774812f2be416580fd051901c60388716811b005c3ef880f04fe021c15881e88117001c35b87688113095c21b8a83016d017e32a86a100be029201fc00707522c9c0e6401f801e001c00f817502ee162a00fc00f01020f8402b8035007e1494069830f0ba610bc21987c1013e1e7400f877d01da10742e3808a807f003c0408727007d020607880f3077900fe01a803f00ae168404480810c921322044c5cd0462101c00f883d0bd5020601a83e10b9a16ec01f80570b42001c19f80b50f3a20f404b80bf08b20374219822301120204057808d0b0a164c2ca85970052123433b40b5806a0f8401f80570b42003c5a5877d00460ae426480b50cc610cc11186a90b9a015c1f080f30c92168401a80e90f3a1e6c3d78b4b0a4e1df455c875707b60f3c09185e30cd21fec31282790b261f0411040e9867e16ec01a8097011202fc2c285930b2a165c3528081015e023425986768113027c04b824d017e10fc044403f800e1b843728719007d02d600780b5018a0f8404984c9057210a401a80e90e4e03aa049c00702ea05dc04940e981e6015c2e680ef002a03a2077c5a10f3a1e6c293877d0eae0f3c54840eb800e1b8437286b715ee1da2074c5cd07c203cc32485a101ba20e441e87ab03522d2c1ed81230cd209e40b840dd800e046c2f540c5801e26ac07980c5024e0a5c32485a1000e0bec1a282830d4e212c1f080410e321c9434c40c5801e26ac15c842902ee0a5c0798649006a015c17d82830fc21f543c1883f1036187c04f807b0ba61f0205ac00f00ce26aa041c57d0cc9019e24c8053057210a400380350b4200943c982c10f3a21543088019052e010438c86b7075e1dc40f084710e49010614b8649089500661d48b27038a073405f8ab0801f00d400b82d7001e006402080070976029424c85a1057213845a984290d5229c45a2885c80830fa400c8017001e0a5c32482d7006a0ae432c84290b3a1bb411986691096215456487990fda1d545388727072e0e5417a8aec8033005c00782970c920064120859d0dda19a401dc84b1592206a00cc2d707c60f8425d8b53032e16ec19f83d300b9003e16b80b5001e12ec00382e1093200a438e80d7003200ec02084e107c216a435d82a9042208d40708082801f0b5c25d80a5002e1924007859d0dca1264203802500d5003e16b84bb095616ec393806702e602ec35d86bd05c2003c01d81d4816b0f8c1f480c5097e02d405380c18e4e03a406e85850b26030435482a681d308c400b8649005e031c2c385af0b4a0a9c1c6865d0436081410582950a92030c073824702de15bc46940dd8462173439385bb0b3a014c00b80350756131457b84290c361f043aa87d10fa62b2405f80c30a4e20e43978569028502d616b802b0086160c2c385af0b4a037438c82c5016a2bdc03388170ec50376153865d01af1c7414a40c587d20f8c16b80c501ba035c02140dd87c6005c32482d7130200bc06380d78e4e02ea063c6e50d6217341188694818b0fa41f182d70e321d9435480bb0cb2030602183ab002e192415c802f07aa119c2348b090b9a08c437086948177160c17740b99572138a055c59f0b01028e1cc81cc814312bc411409d8936001437b83e307d201e204dc2fb159211ea047c5830b0a1872043c60507bd01d62de806680db01d403683fd00ff02fc2424073800e1b0c27084a50e1219a2034c5d30139013605f809b013205ec02980de8063093c01a8161158a02641db8175017e0e1a016ca930c661da200eca9301da0fd200bc01d15fe052c2ad82b9085201dc0818437006a16d401683df101a2ae400b82b1051a1b242c382f5060a1fe402b824f0daa02aa00bc01d15fe052c15c80770b6a10a421b8035005a0f7c408885f101a2ae42ad80170176171417a87f900ae093c36a80a2802f) (q (ReplayFast.packedGroup 6 0x16a42e6859d0526126405588510042199a01ac04d093200442cf85b5002e192c00885cd016d00ae38e802901f20aac08640218d5204c2001c0110012005c015803d080600d40c98aaf01f206d409682b1007e02fc06480fb0042054c17d8003022500fe01584990056002401a8193036a16d400b864b002200f420180250b3e012a01ec40f006b00ac029803d002200d4061805b093100d6015803500a600f400380110012005c0c4803f09320094203805b017e03ec34b81d102a6050437583990f1a1e3c05287eb064609ec193405b8b3e101c046402b87d200aa01ec231002100ae207800900a6013403882d70b7600d402d803d01860f8c250802b0fa61f5c5a5878700ba2bdc1d58061085218644d385930bae176412680bb012a12fc25e817507220c0433f406180a60024538837f013101760088225002d00ae008804d00b600241f184a10462173416b807100a600ac5918397032e030202dc011002e08cc1f1805b02aa128437682970136206a02dc3e3009a00240388011002e1284324859d0dda0a5c40d87d315922d2c41c866500f61c8a026c0110b6a129c01a8087101a0f8c31d403d964e00240c483a9004202c40e6402b802200241188110802300444c081e08023002400882d70b76260425d810b01a610bc219805c804f08b417d82188023002407c80110052009c0c98aaf04ae016401e80890ef2031c06780cd0a9615c40488125110e04b444082c3034e06ac441889f07861c72013c027002205e2013c981000e00440048075061e107424280e101b6009c07680d700d216ac0724027802e004417d898109360c3c003841d0056121406d80df01c202fc032800900ea0ae421480270c6a01342d585a304221b0c1d68770809b00444c08029005601941878007083a121405f80df0936005c17d82b90852009c14b80350b6a192c2e980690bf208fc03e86e10b5201cc1574027802e0a5c01a80570c9610f4355885d07421dfc425879d0fd2156404c8215064100464c084df00ee01344c080350b6a001c00b864b00120c3c053802500c2004431a8a930da1004602d806f009a1aac4c080170c96001c2da8035061e029c0128061007e030c2d0805501f20ae40088429046e1a8c046824d07fa121401380e70b461d8c105870d0d8e04cc090405b844600464c080170c96001c2da8035009a0c3c053802500c200fc061800900ea0ae403585ab0b4600442ff846b109e1e9c1d283a70421004615c842f0866260400b864b000e16d401a804d061e029c01280610b42002437086f50dfe016c2da80f9002e192c004808f094a12d404381010a020044406406b857210bc21984291302005c32580070b6a00d4026830f014e0094030803f0186168402a80f90ba600242fe85fb07fa106437086f500d6129425a808702360404280880d02ea0046180815110060044181406f809a1aac4c080170c96001c2da8035061e029c0128061007e030c2d0805501f2002415c842900de02341fe8485004e168c051880d0f36021c53884a5011d028e40180ad01c5023e00480b316a60b0c36340278ba617f42fc8507068e0d0c07380270219023601289c080df084c10b80990f0e06e201fc009031200fa030c0550012005c11682fb052e018416381550f1a1e443c78ac90f3202343f5821914e218c41268429134d018600b82970012062404687e900c21b8437486350d7d0186192832102a6028a026c981093500ae015871a80631acc2954021801214d2005c81b0cea2c62004c0090e42005c0048035001600c40108061150200142e68117049e1f4c3eb85270f0e0fa41f183d915ee013420b8ac5090a05ec2b44021801226040478005017215a407b84b101ea10a401084a5002e002403780350016045c08387d302ea1f7c5a982b101b903de07a842900de00d400b80bf05fa093c11886a2817302e407ac01700c204f407a82fd025102e60378035002e10a441980b90f350086004808f004203d44c08429002e01bc01a800b1502001417e824f04621a0408b86a302f62b2405f856910722b9c09540f5802e00240378035001600140478af700a62a044cc824f0462045c3e987d715922d2c3c3883902c215a407a80bf012a05d458c816681eb2b9c24083fd1521008600b800900de00d400585bb00e200140478af700c204f4043880d102a2ae441787a30b96040c30d8429049a01344198569004212c2005c5b5094e043c005408f87d20022037c72100110186540859d00632604004400b95020adc1c540099502058c0a28143002e0adc17e800500121f4c3eb87df0f0e0374206800b09320ae4214855507c200c400e4009828a050c2da8017056e0bf409e8a81000a023c2e885cf00c20fdc3ef880f169603742068ad7001203dc07a8499010e129425680b30d520f841e88663003a101427486ee80c31e7403784df0f162184353884b028a00143198143002e2a0401a849907c2018400e82970269018602b824f000a00840b08b2700c101be0a280050c661e4400b8143056e03e417e813d01ba09fc56b8a930526126426f824f09e2088c2ff83fd00de0434014813b07a104262aa82b8811f05140a185b5002e0bf409e800507f216043f08109081a002c24c821f044218cc111824d0a0615540474145828616d400b82b701f20bf409e8a810b3a) (ReplayFast.packedGroup 5 0x2d2011c00311a22bd40824021800200240178525160a10542e9830f01a601e424e85fd086610bc1a38343008d006601181f2801b0004004800b000612a402984c9010200cc006875905ce1f5c40a87b11302021c11d82310af62c8c088816a802f1284008c0010012000c02984c9010200cc3c9812f0f3a10a408283d70031003e03384a08013003c24c8721001e1264001800902fa00cc0088063020e1f4c40784a907b2021a008c0030016000400785bb0012001404e831f156e10a432480bd070a10da007c3e1081e000c004817d0066003c3028106801f042400580030002002400285bb063e10a417c803302fa2b143ce879b0fbe2ae407883f915f215ec1f18049092d0026000800f1356000c079800f024e0022007c001001603a4004822f0b9a16ec007802900220b2c41b8097018a18843548293094a167437680150fa61fa441e8111043e047c190816d0bca014402b839907fa1894042839501520b7200ac003006e203c5a58083010d0046001800901e616fc1594009800200244d5800100121264008825707c2215a008c001000603cc004800f09320d14003805709360a5c324893b0b421f843538783109600442158115089616e2008c0030002015c2e98037061e034c04987c10c850026004800f8002002c0078863012e0b2c57c80fd00aa08b414982a50022167437682ff0b9a1f3c36f87d31592101c5a587e710721d742f281550c4a1264391866a802300040078ab700be0422007ca81052e1924007800301e61734018400f800600045408649052e03cc02a822d05f60a0c3f086a70faa212c2bb8027049a0104077400b80e200060018037095e16d4043880d0002164454040018006000415e8037095e16d404388150fee027432381370d5a001c00286a91022217c050802d05f218cc3b8839900160ae4059843b091a131a005c003049e0362000c0d10006002c1f080010931002e0058003061e107402b82b9014e10a425785b507c6001c049807f0235002e001830f001600cc25785b5010e20543d1880d100619e455c80570572029c214802507c616840828007003208b40368153001e0ebc08c801503a5003e11686470d561ba409f86648017000c01984af0b6a021c40a80570572029c2178433004a15142e2849f06120c2c248400987c60902001c00f0932002c5578003001201641f08088801f000c004800b155e01641f4808880170084004800f0016000c015400b804216ec00482d70022005c00584bb031e02bc07586eb0d5219242ce829700761992005c3e30022005c00584a08043000c0088009002e192c014804d000e16d401a871d0936))) (q (ReplayFast.packedGroup 3 0x1f7c55c8a9f07c6045c55b400d80120004540800f001a126438e82b90852007a007c0090002000c0058081001e23443d889810f5a200c3c1817709922a043248057001a00cc15c8429013e0f8c12680430ec615cc57b400f80020024001800b095213245408649001a015c38e808100660ea406a80df001e2a6c573859d0b9a072414986b102ea199400a884b0f3a1eac353876b0f0204740918283008a16dc2d9813905620bd41c78281049a08ac113809501961ea43e3400f80121c741d480df030a071415c846700250036004800100061324008800f0c0a002400080030102008c00880170042003426486490032) (q (ReplayFast.packedGroup 2 0xc0f0800080070fa4000c00900060034002800f09360004008801c8003002c00480010006003c006800515ee022c35b80070ee20cbc19e83b70df61bcc0298033057210a4219842f106603fc3ce87530f5e1e4c02740118bde192401c400f80060004006817d00660ae421484a9158a006c3ce879b0afa) (ReplayFast.packedGroup 0 0x2000c24c400180020422001c7210003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok527236 : (runProg 6 (evenMask 217) (s527236,get4 s527236 0) p527236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h35 h36 h55 h76 h106
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u99 := (R u35 Z1765 35)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u74 := (R Z5875 u10 10)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s527236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1013 84),Z5507,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1937,Z2785⟩,⟨⟨Z291,(R Z4102 u76 76),Z291,Z291⟩,⟨(R Z1259 u17 17),Z5890,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2080,Z3020⟩,⟨⟨(R u65 Z443 65),Z4874,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1476,(R u109 Z2328 109),Z3205⟩,⟨⟨Z751,Z5305,Z751,Z751⟩,Z1589,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z5661,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,Z1970,(R u119 Z2838 119)⟩,⟨⟨Z331,Z4536,Z331,Z331⟩,Z1321,(R u106 (R u74 Z2182 74) 106),Z3048⟩,⟨⟨Z537,(R Z4949 u76 76),Z537,Z537⟩,Z1522,(R u109 Z2365 109),Z3250⟩,⟨⟨Z775,Z5364,Z775,Z775⟩,Z1622,(R u49 Z2530 49),Z3388⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z5745,Z1122,Z1122⟩,(R u36 Z2031 36),Z2883⟩,⟨⟨Z354,Z4766,Z354,Z354⟩,Z1371,(R Z2236 u99 99),Z3095⟩,⟨⟨(R Z589 u10 10),Z5098,(R Z589 u10 10),(R Z589 u10 10)⟩,Z1542,Z2433,Z3275⟩,⟨⟨Z812,Z5412,Z812,Z812⟩,Z1657,(R u36 (R u20 Z2647 20) 36),Z3456⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3857,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u84 Z1209 84),Z5870,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u36 Z2048 36),Z2959⟩,⟨⟨Z395,Z4809,Z395,Z395⟩,(R u20 Z1402 20),(R (R Z2293 u76 76) u100 100),Z3158⟩,⟨⟨(R u74 Z703 74),Z5206,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1565,Z2476,Z3298⟩,⟨⟨(R Z962 u17 17),Z5459,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u36 (R u35 Z1819 35) 36),Z2750,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),Z5577,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1946,(R u119 Z2819 119)⟩,⟨⟨Z297,Z4270,Z297,Z297⟩,Z1282,(R u109 (R u106 Z2115 106) 109),Z3024⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4893,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,Z1485,(R u45 Z2333 45),Z3209⟩,⟨⟨Z756,Z5319,Z756,Z756⟩,Z1596,(R u113 Z2509 113),Z3327⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1082 21),Z5699,(R u21 Z1082 21),(R u21 Z1082 21)⟩,Z1977,(R Z2861 u55 55)⟩,⟨⟨Z335,Z4548,Z335,Z335⟩,(R u74 Z1331 74),(R u35 Z2198 35),Z3052⟩,⟨⟨Z557,(R Z5044 u76 76),Z557,Z557⟩,Z1527,(R u45 Z2386 45),Z3260⟩,⟨⟨Z782,Z5369,Z782,Z782⟩,Z1635,(R u113 Z2554 113),Z3397⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3830,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨(R Z1126 u85 85),Z5749,(R Z1126 u85 85),(R Z1126 u85 85)⟩,(R u36 Z2036 36),(R u49 Z2902 49)⟩,⟨⟨Z368,Z4780,Z368,Z368⟩,Z1379,Z2242,Z3101⟩,⟨⟨(R u45 Z628 45),Z5146,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1547,Z2454,Z3280⟩,⟨⟨(R Z824 u76 76),Z5416,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2675 u100 100),Z3509⟩⟩,⟨⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R u84 Z1219 84),Z5874,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2059,(R Z2971 u42 42)⟩,⟨⟨Z401,Z4844,Z401,Z401⟩,(R u84 Z1425 84),(R u45 Z2312 45),Z3171⟩,⟨⟨Z711,Z5220,Z711,Z711⟩,Z1572,Z2481,Z3311⟩,⟨⟨(R u84 Z971 84),Z5463,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u36 (R u35 Z1823 35) 36),Z2758,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1022 84),Z5604,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1957,(R u119 Z2830 119)⟩,⟨⟨Z309,Z4350,Z309,Z309⟩,Z1287,(R u106 (R u74 Z2172 74) 106),Z3031⟩,⟨⟨Z516,Z4897,Z516,Z516⟩,(R Z1497 u85 85),(R u109 Z2357 109),(R Z3232 u55 55)⟩,⟨⟨Z762,Z5329,Z762,Z762⟩,Z1602,(R u113 Z2514 113),Z3375⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨(R u21 Z1086 21),Z5723,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z2007,(R u119 Z2867 119)⟩,⟨⟨Z344,Z4696,Z344,Z344⟩,Z1341,Z2212,Z3064⟩,⟨⟨(R Z561 u76 76),Z5062,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1533,(R u109 Z2411 109),Z3267⟩,⟨⟨Z789,Z5386,Z789,Z789⟩,Z1645,Z2575,Z3427⟩⟩,⟨⟨⟨Z194,Z3847,Z194,Z194⟩,⟨(R u119 Z1164 119),Z5856,(R u119 Z1164 119),(R u119 Z1164 119)⟩,Z2040,(R u113 Z2930 113)⟩,⟨⟨Z383,Z4788,Z383,Z383⟩,Z1383,Z2252,(R u45 Z3108 45)⟩,⟨⟨Z665,Z5186,Z665,Z665⟩,Z1553,Z2460,Z3284⟩,⟨⟨(R Z828 u76 76),Z5445,(R Z828 u76 76),(R Z828 u76 76)⟩,(R (R Z1737 u33 33) u42 42),(R u49 (R u21 Z2700 21) 49),Z3519⟩⟩,⟨⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R u84 Z1226 84),Z5880,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2066,(R u106 Z2984 106)⟩,⟨⟨Z406,Z4854,Z406,Z406⟩,(R u84 Z1438 84),(R u109 Z2318 109),Z3186⟩,⟨⟨Z717,Z5264,Z717,Z717⟩,Z1576,Z2485,Z3315⟩,⟨⟨(R u20 Z1004 20),Z5499,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u36 Z1844 36),Z2777,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z5643,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,Z1964,(R u119 Z2834 119)⟩,⟨⟨Z323,Z4428,Z323,Z323⟩,Z1315,(R u106 (R u74 Z2177 74) 106),Z3042⟩,⟨⟨Z522,Z4901,Z522,Z522⟩,Z1517,(R u109 (R u106 Z2361 106) 109),Z3244⟩,⟨⟨Z771,Z5349,Z771,Z771⟩,Z1606,(R u113 Z2521 113),Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1118,Z5741,Z1118,Z1118⟩,(R u119 Z2019 119),(R u119 Z2872 119)⟩,⟨⟨Z350,Z4720,Z350,Z350⟩,Z1356,Z2222,Z3085⟩,⟨⟨Z575,Z5077,Z575,Z575⟩,Z1537,(R u109 Z2421 109),Z3271⟩,⟨⟨Z801,Z5407,Z801,Z801⟩,Z1653,(R u119 (R u113 Z2602 113) 119),Z3434⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3852,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u85 85),Z5864,(R Z1176 u85 85),(R Z1176 u85 85)⟩,Z2044,(R u113 Z2939 113)⟩,⟨⟨Z389,Z4798,Z389,Z389⟩,Z1387,(R u106 Z2269 106),(R u109 Z3141 109)⟩,⟨⟨(R Z694 u10 10),Z5197,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1560,Z2469,Z3293⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u36 (R u35 Z1771 35) 36),(R u119 (R u113 Z2719 113) 119),Z3525⟩⟩,⟨⟨⟨Z277,Z4030,Z277,Z277⟩,⟨Z1236,Z5885,Z1236,Z1236⟩,Z2076,(R u106 Z2991 106)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4858,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u21 Z1449 21),(R u109 Z2322 109),Z3199⟩,⟨⟨Z730,Z5277,Z730,Z730⟩,Z1583,(R u49 Z2492 49),Z3319⟩,⟨⟨(R u84 Z1009 84),Z5503,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u109 Z1912 109),Z2781,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1015 84),Z5540,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z1940,Z2786⟩,⟨⟨Z294,Z4170,Z294,Z294⟩,(R Z1260 u17 17),(R Z2081 u100 100),Z3021⟩,⟨⟨(R u65 Z446 65),Z4878,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1477,Z2329,Z3206⟩,⟨⟨Z752,Z5315,Z752,Z752⟩,Z1591,(R u113 Z2506 113),Z3324⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1076,Z5662,Z1076,Z1076⟩,Z1972,(R u119 Z2839 119)⟩,⟨⟨Z332,Z4538,Z332,Z332⟩,(R u74 Z1322 74),(R u106 Z2183 106),Z3049⟩,⟨⟨Z538,(R Z4954 u76 76),Z538,Z538⟩,Z1524,(R u45 Z2383 45),(R u119 Z3252 119)⟩,⟨⟨Z776,Z5365,Z776,Z776⟩,Z1627,(R u113 Z2549 113),Z3390⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3817,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1123 u85 85),Z5746,(R Z1123 u85 85),(R Z1123 u85 85)⟩,Z2032,Z2892⟩,⟨⟨Z355,Z4769,Z355,Z355⟩,Z1373,(R Z2237 u99 99),Z3097⟩,⟨⟨Z590,Z5101,Z590,Z590⟩,Z1544,Z2435,Z3276⟩,⟨⟨Z813,Z5413,Z813,Z813⟩,Z1658,(R u36 (R u20 Z2648 20) 36),Z3460⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u84 Z1213 84),Z5871,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u36 Z2049 36),(R Z2967 u42 42)⟩,⟨⟨Z397,Z4810,Z397,Z397⟩,(R u20 Z1408 20),(R u45 Z2297 45),Z3163⟩,⟨⟨Z705,Z5207,Z705,Z705⟩,Z1568,Z2478,Z3302⟩,⟨⟨(R u84 Z967 84),Z5460,(R u84 Z967 84),(R u84 Z967 84)⟩,(R u36 (R u35 Z1820 35) 36),Z2755,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1019 84),Z5578,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1951,(R u119 Z2821 119)⟩,⟨⟨Z298,Z4272,Z298,Z298⟩,Z1283,(R u106 Z2164 106),Z3025⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4894,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,Z1486,(R u45 Z2338 45),Z3210⟩,⟨⟨Z757,Z5323,Z757,Z757⟩,Z1597,(R u113 Z2511 113),Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1083 21),Z5700,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u35 Z1984 35),(R Z2863 u55 55)⟩,⟨⟨Z336,Z4550,Z336,Z336⟩,(R u74 Z1333 74),Z2199,Z3053⟩,⟨⟨Z558,(R Z5045 u76 76),Z558,Z558⟩,Z1528,(R u45 Z2394 45),Z3264⟩,⟨⟨Z783,Z5370,Z783,Z783⟩,Z1636,(R u113 Z2555 113),Z3422⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3842,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R Z1127 u85 85),Z5750,(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R u36 Z2037 36),(R u49 Z2908 49)⟩,⟨⟨Z379,Z4782,Z379,Z379⟩,Z1380,(R u36 Z2247 36),Z3102⟩,⟨⟨(R u109 Z648 109),Z5147,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1549,Z2455,Z3281⟩,⟨⟨(R Z825 u76 76),Z5438,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1712,Z2681,Z3512⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R u84 Z1220 84),Z5876,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2060,(R Z2972 u42 42)⟩,⟨⟨Z402,Z4845,Z402,Z402⟩,(R u84 Z1429 84),(R u109 Z2313 109),Z3173⟩,⟨⟨(R u74 Z714 74),Z5236,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1573,Z2482,Z3312⟩,⟨⟨Z988,Z5477,Z988,Z988⟩,(R u36 (R u35 Z1826 35) 36),Z2759,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1025 21),Z5605,(R u21 Z1025 21),(R u21 Z1025 21)⟩,Z1961,(R u119 Z2831 119)⟩,⟨⟨Z320,Z4352,Z320,Z320⟩,Z1288,(R u106 Z2173 106),Z3032⟩,⟨⟨Z518,Z4898,Z518,Z518⟩,(R Z1499 u85 85),(R u109 Z2358 109),(R Z3235 u55 55)⟩,⟨⟨Z767,Z5334,Z767,Z767⟩,Z1603,(R u113 Z2515 113),Z3376⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1096,Z5724,Z1096,Z1096⟩,(R u119 Z2011 119),(R u119 Z2868 119)⟩,⟨⟨Z347,Z4706,Z347,Z347⟩,Z1345,Z2218,Z3077⟩,⟨⟨(R Z562 u76 76),Z5067,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1534,(R u109 Z2412 109),Z3268⟩,⟨⟨Z790,Z5389,Z790,Z790⟩,Z1646,(R u49 (R u35 Z2578 35) 49),Z3430⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u119 Z1165 119),Z5859,(R u119 Z1165 119),(R u119 Z1165 119)⟩,(R u36 Z2041 36),(R u113 Z2933 113)⟩,⟨⟨Z386,Z4794,Z386,Z386⟩,Z1384,(R u36 Z2260 36),(R u109 Z3134 109)⟩,⟨⟨Z671,Z5189,Z671,Z671⟩,Z1554,Z2461,Z3287⟩,⟨⟨(R Z829 u76 76),Z5446,(R Z829 u76 76),(R Z829 u76 76)⟩,(R u106 Z1756 106),(R u119 (R u113 Z2708 113) 119),Z3521⟩⟩,⟨⟨⟨Z271,Z3881,Z271,Z271⟩,⟨(R u84 Z1227 84),Z5881,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2070,Z2985⟩,⟨⟨(R u1 Z420 1),Z4855,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1443 u76 76),(R u109 Z2319 109),Z3188⟩,⟨⟨Z721,Z5265,Z721,Z721⟩,Z1577,Z2486,Z3316⟩,⟨⟨(R u20 Z1006 20),Z5500,(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u109 Z1899 109),Z2778,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z5654,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,Z1965,(R u119 Z2835 119)⟩,⟨⟨Z324,Z4470,Z324,Z324⟩,(R u74 Z1317 74),(R u106 (R u74 Z2178 74) 106),Z3044⟩,⟨⟨Z531,Z4902,Z531,Z531⟩,Z1518,(R u109 (R u106 Z2362 106) 109),(R u119 Z3245 119)⟩,⟨⟨Z772,Z5352,Z772,Z772⟩,Z1609,Z2522,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,Z5742,Z1119,Z1119⟩,(R u119 Z2023 119),(R u119 Z2874 119)⟩,⟨⟨Z351,(R Z4748 u76 76),Z351,Z351⟩,Z1357,Z2225,Z3086⟩,⟨⟨(R Z586 u10 10),Z5085,(R Z586 u10 10),(R Z586 u10 10)⟩,Z1538,(R u109 Z2422 109),Z3272⟩,⟨⟨Z805,Z5408,Z805,Z805⟩,Z1654,(R u119 (R u113 Z2612 113) 119),Z3436⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3853,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1182,Z5865,Z1182,Z1182⟩,Z2045,Z2942⟩,⟨⟨Z392,Z4801,Z392,Z392⟩,Z1389,(R u106 Z2271 106),(R u109 Z3143 109)⟩,⟨⟨Z699,Z5199,Z699,Z699⟩,Z1561,Z2470,Z3295⟩,⟨⟨(R u84 Z921 84),Z5452,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u36 (R u35 Z1773 35) 36),Z2734,Z3553⟩⟩,⟨⟨⟨Z281,Z4032,Z281,Z281⟩,⟨Z1241,Z5886,Z1241,Z1241⟩,(R Z2077 u100 100),Z2999⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4871,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u21 Z1452 21),(R u109 Z2323 109),Z3200⟩,⟨⟨Z732,Z5283,Z732,Z732⟩,Z1585,(R u49 Z2495 49),Z3320⟩,⟨⟨(R u84 Z1010 84),Z5504,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1920,Z2782,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),Z5541,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1942,(R u119 Z2815 119)⟩,⟨⟨Z295,Z4212,Z295,Z295⟩,(R Z1261 u17 17),(R Z2082 u100 100),Z3022⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4879,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,Z1479,(R u45 Z2331 45),Z3207⟩,⟨⟨Z753,Z5316,Z753,Z753⟩,Z1593,(R u113 Z2507 113),Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1079 21),Z5697,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1974,Z2840⟩,⟨⟨Z333,Z4540,Z333,Z333⟩,(R u74 Z1324 74),Z2189,Z3050⟩,⟨⟨Z555,(R Z5010 u76 76),Z555,Z555⟩,Z1525,(R u45 Z2384 45),(R u119 Z3254 119)⟩,⟨⟨Z777,Z5367,Z777,Z777⟩,Z1633,(R u113 Z2551 113),Z3393⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3823,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,⟨(R Z1124 u85 85),Z5747,(R Z1124 u85 85),(R Z1124 u85 85)⟩,Z2033,Z2893⟩,⟨⟨Z357,Z4773,Z357,Z357⟩,Z1374,(R Z2239 u99 99),Z3099⟩,⟨⟨(R Z591 u10 10),Z5143,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1545,Z2451,Z3278⟩,⟨⟨Z818,Z5414,Z818,Z818⟩,(R u113 (R u65 Z1695 65) 113),(R u84 Z2663 84),Z3472⟩⟩,⟨⟨⟨Z261,Z3860,Z261,Z261⟩,⟨(R u84 Z1214 84),Z5872,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z2050,Z2968⟩,⟨⟨Z399,Z4812,Z399,Z399⟩,(R u20 Z1411 20),(R u45 Z2298 45),Z3169⟩,⟨⟨(R u74 Z708 74),Z5211,(R u74 Z708 74),(R u74 Z708 74)⟩,Z1570,Z2479,Z3304⟩,⟨⟨(R u84 Z968 84),Z5461,(R u84 Z968 84),(R u84 Z968 84)⟩,(R u36 (R u35 Z1821 35) 36),Z2756,Z3561⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3644,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1020 84),Z5587,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1953,(R u119 Z2823 119)⟩,⟨⟨Z299,Z4326,Z299,Z299⟩,Z1285,(R u106 (R u74 Z2166 74) 106),Z3026⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z4895,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,(R Z1494 u85 85),(R Z2355 u42 42),Z3211⟩,⟨⟨Z760,Z5325,Z760,Z760⟩,Z1598,(R u113 Z2512 113),Z3372⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3765,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1084 21),Z5703,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u35 Z1995 35),(R Z2864 u55 55)⟩,⟨⟨Z340,Z4552,Z340,Z340⟩,(R u74 Z1334 74),(R u35 Z2206 35),Z3055⟩,⟨⟨(R Z559 u76 76),(R Z5046 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1529,(R u109 Z2409 109),Z3265⟩,⟨⟨Z784,Z5371,Z784,Z784⟩,Z1639,(R u113 Z2556 113),Z3424⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3843,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1129,Z5751,Z1129,Z1129⟩,Z2038,(R u113 Z2921 113)⟩,⟨⟨Z381,Z4784,Z381,Z381⟩,Z1381,Z2249,Z3103⟩,⟨⟨(R u109 Z654 109),Z5182,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1550,Z2456,Z3282⟩,⟨⟨(R Z826 u76 76),Z5441,(R Z826 u76 76),(R Z826 u76 76)⟩,(R u36 Z1724 36),(R u49 (R u21 Z2688 21) 49),Z3514⟩⟩,⟨⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u84 Z1221 84),Z5877,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2064,(R u106 Z2978 106)⟩,⟨⟨Z403,Z4850,Z403,Z403⟩,(R u84 Z1431 84),(R u109 Z2316 109),Z3176⟩,⟨⟨(R u74 Z715 74),Z5262,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1574,Z2483,Z3313⟩,⟨⟨(R u20 Z1000 20),Z5480,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u36 (R u35 Z1827 35) 36),Z2760,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1027 21),Z5606,(R u21 Z1027 21),(R u21 Z1027 21)⟩,Z1962,(R u119 Z2832 119)⟩,⟨⟨Z321,Z4354,Z321,Z321⟩,Z1292,(R u106 (R u74 Z2175 74) 106),Z3035⟩,⟨⟨Z519,Z4899,Z519,Z519⟩,Z1500,(R u109 Z2359 109),(R u119 Z3239 119)⟩,⟨⟨Z768,Z5337,Z768,Z768⟩,Z1604,(R u113 Z2516 113),Z3378⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3773,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1116,Z5728,Z1116,Z1116⟩,Z2012,(R u119 Z2869 119)⟩,⟨⟨Z348,Z4708,Z348,Z348⟩,Z1353,Z2219,Z3081⟩,⟨⟨Z564,Z5072,Z564,Z564⟩,Z1535,(R u109 Z2419 109),Z3269⟩,⟨⟨Z794,Z5395,Z794,Z794⟩,Z1647,(R u49 (R u35 Z2589 35) 49),Z3432⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3849,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u119 Z1173 119),Z5860,(R u119 Z1173 119),(R u119 Z1173 119)⟩,(R u36 Z2042 36),(R u113 Z2934 113)⟩,⟨⟨Z387,Z4795,Z387,Z387⟩,Z1385,Z2261,(R u109 Z3137 109)⟩,⟨⟨Z685,Z5191,Z685,Z685⟩,Z1555,Z2466,Z3291⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5449,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1761 u100 100),(R u113 Z2712 113),Z3522⟩⟩,⟨⟨⟨Z272,Z3884,Z272,Z272⟩,⟨Z1232,Z5882,Z1232,Z1232⟩,Z2071,(R u106 Z2988 106)⟩,⟨⟨(R u1 Z423 1),Z4856,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1447,(R u109 Z2320 109),Z3193⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,Z1578,(R u49 Z2490 49),Z3317⟩,⟨⟨(R u84 Z1007 84),Z5501,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u109 Z1905 109),Z2779,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5658,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,Z1966,(R u119 Z2836 119)⟩,⟨⟨Z325,Z4472,Z325,Z325⟩,Z1318,(R u106 (R u74 Z2180 74) 106),Z3046⟩,⟨⟨Z534,Z4903,Z534,Z534⟩,Z1519,(R u109 Z2363 109),(R u119 Z3246 119)⟩,⟨⟨Z773,Z5359,Z773,Z773⟩,Z1610,(R u49 Z2527 49),Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,Z5743,Z1120,Z1120⟩,(R Z2025 u99 99),(R u119 Z2876 119)⟩,⟨⟨Z352,(R Z4749 u76 76),Z352,Z352⟩,Z1360,Z2231,Z3088⟩,⟨⟨(R Z587 u10 10),Z5087,(R Z587 u10 10),(R Z587 u10 10)⟩,Z1539,(R u109 Z2423 109),Z3273⟩,⟨⟨Z807,Z5409,Z807,Z807⟩,Z1655,(R u119 (R u113 Z2614 113) 119),Z3439⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1188 20),Z5867,(R u20 Z1188 20),(R u20 Z1188 20)⟩,Z2046,Z2946⟩,⟨⟨Z393,Z4802,Z393,Z393⟩,Z1391,Z2274,(R u109 Z3147 109)⟩,⟨⟨Z700,Z5203,Z700,Z700⟩,Z1562,Z2472,Z3296⟩,⟨⟨(R u84 Z922 84),Z5455,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u35 Z1782 35),Z2737,Z3555⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,⟨Z1242,Z5888,Z1242,Z1242⟩,(R Z2078 u100 100),Z3005⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4872,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u21 Z1458 21),(R u109 Z2325 109),Z3202⟩,⟨⟨Z741,Z5300,Z741,Z741⟩,Z1586,(R u49 Z2496 49),Z3321⟩,⟨⟨(R u84 Z1011 84),Z5505,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z1924,Z2783,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),Z5576,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1943,(R u119 Z2818 119)⟩,⟨⟨Z296,Z4234,Z296,Z296⟩,Z1262,(R u109 (R u106 Z2110 106) 109),Z3023⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4880,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,Z1480,(R u45 Z2332 45),Z3208⟩,⟨⟨Z755,Z5318,Z755,Z755⟩,Z1595,(R u113 Z2508 113),Z3326⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3761,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1080 21),Z5698,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1975,Z2854⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,(R u74 Z1326 74),(R u35 Z2197 35),Z3051⟩,⟨⟨Z556,(R Z5011 u76 76),Z556,Z556⟩,Z1526,(R u45 Z2385 45),(R u119 Z3255 119)⟩,⟨⟨Z778,Z5368,Z778,Z778⟩,Z1634,(R u113 Z2553 113),Z3395⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3829,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1125 u85 85),Z5748,(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R u36 Z2035 36),(R u49 Z2895 49)⟩,⟨⟨Z362,Z4775,Z362,Z362⟩,Z1377,(R Z2241 u99 99),Z3100⟩,⟨⟨(R u45 Z622 45),Z5144,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1546,Z2453,Z3279⟩,⟨⟨Z819,Z5415,Z819,Z819⟩,(R u113 (R u65 Z1704 65) 113),(R u84 Z2669 84),Z3503⟩⟩,⟨⟨⟨Z262,Z3861,Z262,Z262⟩,⟨(R u84 Z1215 84),Z5873,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2058,(R Z2970 u42 42)⟩,⟨⟨Z400,Z4838,Z400,Z400⟩,(R u20 Z1414 20),(R u45 Z2310 45),Z3170⟩,⟨⟨(R u74 Z709 74),Z5219,(R u74 Z709 74),(R u74 Z709 74)⟩,Z1571,Z2480,Z3307⟩,⟨⟨(R u84 Z970 84),Z5462,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u36 (R u35 Z1822 35) 36),Z2757,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1021 84),Z5603,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1954,(R u119 Z2827 119)⟩,⟨⟨Z300,Z4328,Z300,Z300⟩,Z1286,(R u106 (R u74 Z2171 74) 106),Z3029⟩,⟨⟨Z512,Z4896,Z512,Z512⟩,(R Z1495 u85 85),(R u109 (R u106 Z2356 106) 109),Z3218⟩,⟨⟨Z761,Z5326,Z761,Z761⟩,Z1601,(R u113 Z2513 113),Z3373⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3767,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1085 21),Z5721,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u119 Z2006 119),(R Z2865 u55 55)⟩,⟨⟨Z343,Z4694,Z343,Z343⟩,Z1336,(R u35 Z2209 35),Z3058⟩,⟨⟨(R Z560 u76 76),Z5058,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1530,(R u109 Z2410 109),Z3266⟩,⟨⟨Z788,Z5372,Z788,Z788⟩,Z1642,(R u113 Z2558 113),Z3425⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3845,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u21 Z1143 21),Z5752,(R u21 Z1143 21),(R u21 Z1143 21)⟩,Z2039,(R u113 Z2928 113)⟩,⟨⟨Z382,Z4787,Z382,Z382⟩,Z1382,(R u36 Z2251 36),Z3104⟩,⟨⟨(R u109 Z660 109),Z5183,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1552,Z2457,Z3283⟩,⟨⟨Z827,Z5443,Z827,Z827⟩,(R u36 Z1725 36),(R u49 (R u21 Z2699 21) 49),Z3517⟩⟩,⟨⟨⟨Z269,Z3878,Z269,Z269⟩,⟨(R u84 Z1225 84),Z5879,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2065,Z2983⟩,⟨⟨Z404,Z4851,Z404,Z404⟩,(R u84 Z1435 84),(R u109 Z2317 109),Z3182⟩,⟨⟨(R u74 Z716 74),Z5263,(R u74 Z716 74),(R u74 Z716 74)⟩,Z1575,Z2484,Z3314⟩,⟨⟨(R u20 Z1002 20),Z5485,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u36 Z1829 36),Z2774,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1032 21),Z5640,(R u21 Z1032 21),(R u21 Z1032 21)⟩,Z1963,(R u119 Z2833 119)⟩,⟨⟨Z322,Z4356,Z322,Z322⟩,Z1295,(R u106 Z2176 106),Z3037⟩,⟨⟨Z521,Z4900,Z521,Z521⟩,Z1506,(R u109 (R u106 Z2360 106) 109),(R u119 Z3242 119)⟩,⟨⟨Z769,Z5341,Z769,Z769⟩,Z1605,(R u113 Z2517 113),Z3380⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3774,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1117,Z5730,Z1117,Z1117⟩,(R u119 Z2013 119),(R u119 Z2870 119)⟩,⟨⟨Z349,Z4718,Z349,Z349⟩,Z1354,Z2221,Z3084⟩,⟨⟨Z572,Z5073,Z572,Z572⟩,Z1536,(R u109 Z2420 109),Z3270⟩,⟨⟨Z795,Z5406,Z795,Z795⟩,Z1648,(R u49 (R u35 Z2591 35) 49),Z3433⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3850,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u119 Z1175 119),Z5863,(R u119 Z1175 119),(R u119 Z1175 119)⟩,(R u36 Z2043 36),(R u113 Z2937 113)⟩,⟨⟨Z388,Z4796,Z388,Z388⟩,Z1386,(R u36 Z2262 36),(R u109 Z3139 109)⟩,⟨⟨(R Z693 u10 10),Z5193,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1559,Z2468,Z3292⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u36 (R u35 Z1770 35) 36),(R u119 (R u113 Z2718 113) 119),Z3524⟩⟩,⟨⟨⟨Z273,Z3888,Z273,Z273⟩,⟨Z1235,Z5884,Z1235,Z1235⟩,Z2072,(R u106 Z2989 106)⟩,⟨⟨(R u1 Z426 1),Z4857,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1448,(R u109 Z2321 109),Z3195⟩,⟨⟨Z729,Z5267,Z729,Z729⟩,Z1579,(R u49 Z2491 49),Z3318⟩,⟨⟨(R u84 Z1008 84),Z5502,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u109 Z1906 109),Z2780,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5659,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,Z1969,(R u119 Z2837 119)⟩,⟨⟨Z326,Z4534,Z326,Z326⟩,(R u74 Z1320 74),(R u106 (R u74 Z2181 74) 106),Z3047⟩,⟨⟨Z535,(R Z4941 u76 76),Z535,Z535⟩,Z1521,(R u109 Z2364 109),(R u119 Z3248 119)⟩,⟨⟨Z774,Z5360,Z774,Z774⟩,Z1616,(R u49 Z2528 49),Z3386⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,Z5744,Z1121,Z1121⟩,Z2030,Z2880⟩,⟨⟨Z353,Z4765,Z353,Z353⟩,Z1370,Z2234,Z3090⟩,⟨⟨(R Z588 u10 10),Z5091,(R Z588 u10 10),(R Z588 u10 10)⟩,Z1540,(R u109 Z2424 109),Z3274⟩,⟨⟨Z811,Z5411,Z811,Z811⟩,Z1656,(R u20 Z2646 20),Z3452⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3855,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u20 Z1201 20),Z5868,(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u36 Z2047 36),Z2953⟩,⟨⟨Z394,Z4808,Z394,Z394⟩,Z1392,(R u106 Z2280 106),Z3153⟩,⟨⟨(R u74 Z702 74),Z5205,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1563,Z2475,Z3297⟩,⟨⟨Z934,Z5456,Z934,Z934⟩,(R u35 (R Z1791 u33 33) 35),Z2748,Z3557⟩⟩,⟨⟨⟨Z288,Z4036,Z288,Z288⟩,⟨(R Z1257 u17 17),Z5889,(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R Z2079 u100 100),Z3018⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4873,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1474,(R u109 Z2327 109),Z3204⟩,⟨⟨Z747,Z5303,Z747,Z747⟩,Z1587,(R u49 Z2499 49),Z3322⟩,⟨⟨(R u84 Z1012 84),Z5506,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z1936,Z2784,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p527236 ok527236)
