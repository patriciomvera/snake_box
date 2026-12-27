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
private def s529140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841345) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 8855220860888101011472) (lf 123705863954577) (lf 123705863954577)) (node (lf 9445602264933595545776) (lf 9298276011418640646208) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1843297)) (node (node (lf 81000834017453136398098442) (lf 3457297) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768768655502) (lf 1117010363385823256) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912724082829) (lf 1605700) (lf 114912724082829) (lf 114912724082829)) (lf 16175145191)) (node (node (lf 114910844559503) (lf 3440993) (lf 114910844559503) (lf 114910844559503)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (lf 123709085573265) (lf 16577880243)) (node (node (lf 12550643867) (lf 1080953531370700830) (lf 12550643867) (lf 12550643867)) (node (lf 139100905906333) (lf 9150404814656219037748) (lf 139100905906333) (lf 139100905906333)) (lf 12691900403601495359512) (lf 141303956283625))) (node (node (node (lf 1597579) (lf 70926084087873) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 8265042144118633463824) (lf 11745419399) (lf 11745419399)) (node (lf 13758963909) (lf 9298122893429356281928) (lf 13758963909) (lf 13758963909)) (lf 141302345474265)) (node (node (lf 1171471) (lf 3260715) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497320592) (lf 7084387479601361141788) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8707854109071898083468) (lf 13429788191944442740780)) (node (node (lf 1269907) (lf 3162479) (lf 1269907) (lf 1269907)) (node (lf 4228358203) (lf 9298059827641410191404) (lf 4228358203) (lf 4228358203)) (lf 8855446076609772716176) (lf 16980549861)) (node (node (lf 12684861581) (lf 900822190994817082) (lf 12684861581) (lf 12684861581)) (node (lf 69823216672815) (lf 9371810780636921724982) (lf 69823216672815) (lf 69823216672815)) (lf 104576584825608356753915930) (lf 16980598971))) (node (node (node (lf 10134560903) (lf 141303956250817) (lf 10134560903) (lf 10134560903)) (node (lf 1908921) (lf 9371954874934276915216) (lf 1908921) (lf 1908921)) (node (lf 99135754527527676485861384) (lf 9372062994310682837068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1925349)) (node (node (lf 113811198713999) (lf 3277119) (lf 113811198713999) (lf 113811198713999)) (node (lf 8929061900174174208146) (lf 7084333437505344225310) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 62127843434573) (lf 7583948847)) (node (node (lf 30238650343447) (lf 3211639) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 7600878309163263246382) (lf 1548349) (lf 1548349)) (lf 1098999269854691524) (lf 140204444672231)) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117039) (lf 7896107285733515526202) (lf 140200686117039) (lf 140200686117039)) (lf 1810525) (lf 141304224653533))) (node (node (node (lf 122891) (lf 3318163) (lf 122891) (lf 122891)) (node (lf 130304007577741) (lf 1008906378532012056) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 9372026971011221946454) (lf 13893214411) (lf 13893214411)) (lf 7315693637)) (node (node (lf 18143082831885) (lf 3424585) (lf 18143082831885) (lf 18143082831885)) (node (lf 16443154597) (lf 7600959365160463040542) (lf 16443154597) (lf 16443154597)) (lf 62127843385361) (lf 141303419347153)) (node (node (lf 118209782210711) (lf 3211649) (lf 118209782210711) (lf 118209782210711)) (node (lf 95509714830349899516968988) (lf 9298023799943902789678) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 999917878962176150) (lf 2039929)) (node (node (lf 35736342749209) (lf 1144046259834699888) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371806279240076607646) (lf 9298077853035035983936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6510338127) (lf 115457138711704186634616894)))) (node (node (node (node (lf 155655) (lf 70927023743073) (lf 155655) (lf 155655)) (node (lf 864779649745649808) (lf 8855247882485865283600) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 7896125307828606435400) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70925010214945)) (node (node (lf 95118293049483) (lf 3227927) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 1117024657037197336) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 1998964) (lf 130306155323589) (lf 130306155323589)) (lf 16712081641)) (node (node (lf 114910844559501) (lf 3162467) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653869361651826838) (lf 7084387488397454164012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 114912724066449) (lf 66528306159669)) (node (node (lf 12550627467) (lf 837765199141748782) (lf 12550627467) (lf 12550627467)) (node (lf 9298023808194401632412) (lf 9371810779537410097204) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14564384969) (lf 141303956054201))) (node (node (node (lf 4630618117) (lf 141304359002361) (lf 4630618117) (lf 4630618117)) (node (lf 860209) (lf 8855355968876922372112) (lf 860209) (lf 860209)) (node (lf 8412634141899923931268) (lf 9298239987019668127816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123709622460577)) (node (node (lf 43433863667727) (lf 3195187) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439150206995) (lf 9371810766343270563868) (lf 32439150206995) (lf 32439150206995)) (lf 5436465167) (lf 139104396091597)) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8855364991469339918380) (lf 105016045559963) (lf 105016045559963)) (lf 1777875) (lf 66528440377399)) (node (node (lf 1302559) (lf 927848738507571264) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608856891422) (lf 9298086854736732602422) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 2056413) (lf 9372081034555501134010))) (node (node (node (lf 747680011046158471) (lf 9482770506747171569856) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1342104577880981514) (lf 9372062961325334003728) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 128107668906181) (lf 9150548944137946316878) (lf 128107668906181) (lf 128107668906181)) (lf 1925351)) (node (node (lf 96217938911367) (lf 3178821) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447603) (lf 9150368773764572102686) (lf 103916265447603) (lf 103916265447603)) (lf 44535523123217) (lf 201218144714798)) (node (node (lf 30238650327059) (lf 3309943) (lf 30238650327059) (lf 30238650327059)) (node (lf 33539064438813) (lf 7600896323561772761134) (lf 33539064438813) (lf 33539064438813)) (lf 65426915254295) (lf 136905775440055)) (node (node (lf 122608365592719) (lf 1080976071694614604) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866551) (lf 8855364999165921312826) (lf 140200551866551) (lf 140200551866551)) (lf 6241755165) (lf 139104127525053))) (node (node (node (lf 10403045515) (lf 3195149) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 1008911876090232856) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 9372026976508780085344) (lf 13893197963) (lf 13893197963)) (lf 15638241477)) (node (node (lf 82209907356971112272592904) (lf 3211601) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65425170161715) (lf 7896134291938117009438) (lf 65425170161715) (lf 65425170161715)) (lf 101553901283135817486237712) (lf 1153054011597586640)) (node (node (lf 963870386419851410) (lf 900827137522073616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 139101174472891) (lf 9371864819434403758126) (lf 139101174472891) (lf 139101174472891)) (lf 1108007568553951382) (lf 70926621122649)) (node (node (lf 53330676293663) (lf 6420169578360718196752) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583841) (lf 9150512907644345892928) (lf 70922862583841) (lf 70922862583841)) (lf 8523604055) (lf 141304358953151)))) (node (node (node (node (lf 1138821) (lf 70926889590881) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 8855274904083629555728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 9371864833728054919240) (lf 1613893) (lf 1613893)) (lf 106390194929471083827036192)) (node (node (lf 112710479093893) (lf 3408153) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702673) (lf 7084261378811794538524) (lf 11879702673) (lf 11879702673)) (lf 130306960629957) (lf 15906726091)) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (lf 123709085524113) (lf 13724936103172250681396)) (node (node (lf 10478164982626875817996) (lf 1144009973803499566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244527) (lf 9371909858729212428340) (lf 35738356244527) (lf 35738356244527)) (lf 15101272265) (lf 9187586568371679461560))) (node (node (node (lf 1351813) (lf 141304358969569) (lf 1351813) (lf 1351813)) (node (lf 1908903) (lf 8855364976076177129488) (lf 1908903) (lf 1908903)) (node (lf 179225630408710) (lf 8855365009061525962828) (lf 179225630408710) (lf 179225630408710)) (lf 8302034753247350751392)) (node (node (lf 81605370723245044590043146) (lf 3326259) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11289920815357227335731) (lf 8265069172313467502620) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 122059751022794) (lf 9298240007368016167116)) (node (node (lf 1286291) (lf 3482023) (lf 1286291) (lf 1286291)) (node (lf 105015911276699) (lf 9371909854331165917228) (lf 105015911276699) (lf 105015911276699)) (lf 1810649) (lf 69826975260759)) (node (node (lf 34636696838159) (lf 1135012670153392192) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691405495) (lf 9371954895824997842998) (lf 106115691405495) (lf 106115691405495)) (lf 1826971) (lf 70926889492541))) (node (node (node (lf 9731907719) (lf 3162371) (lf 9731907719) (lf 9731907719)) (node (lf 163831125229578) (lf 864785690750451736) (lf 163831125229578) (lf 163831125229578)) (node (lf 1044953874766045380) (lf 9298167932724164952142) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1990891)) (node (node (lf 6420178585566483398790) (lf 3293509) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058227) (lf 7379535385880762466334) (lf 12685058227) (lf 12685058227)) (lf 53331750395977) (lf 8657969261)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723839311901) (lf 9297996778346138517550) (lf 68723839311901) (lf 68723839311901)) (lf 135804250415315) (lf 140204310323383)) (node (node (lf 8191210140627843104910) (lf 1080977171206242382) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015642808479) (lf 9372026955618059157562) (lf 105015642808479) (lf 105015642808479)) (lf 15101304989) (lf 9445872513899808129212))) (node (node (node (lf 24740152582149) (lf 3162383) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 927851479636181016) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 9372081032898448162936) (lf 59928820162629) (lf 59928820162629)) (lf 16443547813)) (node (node (lf 79724190736521) (lf 3178841) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 9150548917749667250206) (lf 101717107957911) (lf 101717107957911)) (lf 114912858317001) (lf 9445818463007429755056)) (node (node (lf 10330428900450345598984) (lf 1080953530431176720) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 9371873826633658515502) (lf 139100906021021) (lf 139100906021021)) (lf 48934106505241) (lf 141303956300021)) (node (node (lf 35736342732817) (lf 6420241635954756255760) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691389089) (lf 9371909865326282195008) (lf 106115691389089) (lf 106115691389089)) (lf 17114603743) (lf 1153061709118619870)))) (node (node (node (node (lf 1204359) (lf 70926889394241) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 9298023783451228373008) (lf 1466531) (lf 1466531)) (node (lf 1459208065542299652) (lf 9150512912042392404040) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 123710025179297)) (node (node (lf 7527046280383705464964) (lf 3391773) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (lf 8117504253868195217548) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 3244397) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688377) (lf 9298023798844391161900) (lf 16711688377) (lf 16711688377)) (lf 8265082710607389065360) (lf 16980582645)) (node (node (lf 10537361549) (lf 1008905283517022260) (lf 10537361549) (lf 10537361549)) (node (lf 35738356146207) (lf 7896071254737473241142) (lf 35738356146207) (lf 35738356146207)) (lf 1117015867454570696) (lf 8523833459))) (node (node (node (lf 1543626759) (lf 141304224751841) (lf 1543626759) (lf 1543626759)) (node (lf 1515697) (lf 9371909838938003128336) (lf 1515697) (lf 1515697)) (node (lf 5436416069) (lf 8855446073854818779212) (lf 5436416069) (lf 5436416069)) (lf 9445746396616225063072)) (node (node (lf 87420906365063) (lf 3277117) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619585683) (lf 9371954881531346681884) (lf 102816619585683) (lf 102816619585683)) (lf 122059683872910) (lf 9298226494919463764140)) (node (node (lf 98966516678788) (lf 3277173) (lf 98966516678788) (lf 98966516678788)) (node (lf 9224227824150620029082) (lf 9298276000423524368428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443482309) (lf 13798705064518622036022)) (node (node (lf 122606352326807) (lf 927851487487967304) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691372719) (lf 8265006138411358617658) (lf 106115691372719) (lf 106115691372719)) (lf 2056395) (lf 139105067245805))) (node (node (node (lf 900799099506311300) (lf 3227907) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234829) (lf 1080959575597105176) (lf 7315234829) (lf 7315234829)) (node (lf 1044953874766045320) (lf 9298276019115222040654) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1990819)) (node (node (lf 7600842271574581174406) (lf 3227975) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12685090997) (lf 9150449838557864919070) (lf 12685090997) (lf 12685090997)) (lf 53331750395921) (lf 70926084186193)) (node (node (lf 84023517546408279848181766) (lf 3359103) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 95509714830349899919687724) (lf 7896071250339426730030) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 135804250415255) (lf 9372063017957968232630)) (node (node (lf 18144022470681) (lf 1080987066810892384) (lf 18144022470681) (lf 18144022470681)) (node (lf 9371810785588751548590) (lf 8265042170506912530496) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16980353229) (lf 8658083959))) (node (node (node (lf 42334217707533) (lf 3293455) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243471) (lf 1080976068271767576) (lf 4228243471) (lf 4228243471)) (node (lf 100344237589254090412032012) (lf 1310752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 135255501365414)) (node (node (lf 88520417992841) (lf 3293529) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015642841239) (lf 9372062969021915398174) (lf 105015642841239) (lf 105015642841239)) (lf 123709085573321) (lf 7986896947)) (node (node (lf 84628054252200188107210760) (lf 1008895937198424092) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557073053) (lf 9372026949020989390894) (lf 106115557073053) (lf 106115557073053)) (lf 66526963769369) (lf 141303956299993)) (node (node (lf 53330676293649) (lf 6862972500923845558288) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 9371954901322555981888) (lf 106115557105825) (lf 106115557105825)) (lf 14967038111) (lf 1153061708849987774))))) (node (node (node (node (node (lf 90117) (lf 70927023808625) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 9150368766067990708240) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 9372062987713613070400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70925010280529)) (node (node (lf 81000834017453136196747268) (lf 3522833) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 104465417232526) (lf 1144031961552699416) (lf 104465417232526) (lf 104465417232526)) (node (lf 130305886871749) (lf 1704016) (lf 130305886871749) (lf 130305886871749)) (lf 16712016103)) (node (node (lf 114908697043081) (lf 3473761) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322647) (lf 9371729710346070769708) (lf 135802505322647) (lf 135802505322647)) (lf 132505178595473) (lf 16846315699)) (node (node (lf 10671579283) (lf 783720904101576748) (lf 10671579283) (lf 10671579283)) (node (lf 7084401006900703232156) (lf 9297978767246163886132) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 103972048137830297584074776) (lf 141303956283609))) (node (node (node (lf 1335443) (lf 116061638510497148659695680) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8855337954478412857360) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 9371909869724328706120) (lf 112713432342661) (lf 112713432342661)) (lf 141302345474257)) (node (node (lf 25840603766799) (lf 3309867) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 7527109337371195686940) (lf 1466419) (lf 1466419)) (lf 1695823) (lf 132507057873069)) (node (node (lf 1466515) (lf 3211631) (lf 1466515) (lf 1466515)) (node (lf 4094124083) (lf 8855355984270085161004) (lf 4094124083) (lf 4094124083)) (lf 1761491) (lf 16980549813)) (node (node (lf 14832345229) (lf 900827140340645946) (lf 14832345229) (lf 14832345229)) (node (lf 69823216607263) (lf 7896107283534492270646) (lf 69823216607263) (lf 69823216607263)) (lf 1827037) (lf 17114816755))) (node (node (node (lf 10134610055) (lf 141303419248833) (lf 10134610055) (lf 10134610055)) (node (lf 1908873) (lf 9150666003643397701648) (lf 1908873) (lf 1908873)) (node (lf 119311039013061) (lf 9372081008709192351820) (lf 119311039013061) (lf 119311039013061)) (lf 1990885)) (node (node (lf 96217938911371) (lf 3326271) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929061901273685835922) (lf 7600842271570151194654) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 44535523155985) (lf 8523472943)) (node (node (lf 47830836387863) (lf 3228023) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064504365) (lf 8264961095818015064110) (lf 33539064504365) (lf 33539064504365)) (lf 1761367) (lf 140204444672215)) (node (node (lf 105014031999119) (lf 1135017070347386952) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117023) (lf 8265042167208377647162) (lf 140200686117023) (lf 140200686117023)) (lf 6510321741) (lf 141304224653501))) (node (node (node (lf 9597722763) (lf 3326211) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 1144014369366392856) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 9298276023513268551766) (lf 15772262603) (lf 15772262603)) (lf 7852564549)) (node (node (lf 44531361898509) (lf 3162443) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 7896107270340352737310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 62128917192721) (lf 141303419347121)) (node (node (lf 118209782145159) (lf 3244417) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115557187765) (lf 9371810776238875213870) (lf 106115557187765) (lf 106115557187765)) (lf 9076798002144061571222) (lf 70926621139061)) (node (node (lf 53328528793625) (lf 1135043458626453624) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 9371864829330008408128) (lf 1581121) (lf 1581121)) (lf 8523620447) (lf 141304358985975)))) (node (node (node (node (lf 155659) (lf 70927023743041) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 8264961079325340647440) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1614019) (lf 8265060189303468556360) (lf 1614019) (lf 1614019)) (lf 106390194929471084095537232)) (node (node (lf 112709673787525) (lf 3277079) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703057) (lf 1135039055815114776) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 2015350) (lf 114912724033677) (lf 114912724033677)) (lf 16175145161)) (node (node (lf 114909770817673) (lf 3195235) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825655833) (lf 7379562415175108132908) (lf 3825655833) (lf 3825655833)) (lf 132506252353741) (lf 68727329300533)) (node (node (lf 6862900449933387776138) (lf 878307492130979886) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 7600959377255090946100) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16711885015) (lf 9445854497302812360920))) (node (node (node (lf 1122437) (lf 141304359002353) (lf 1122437) (lf 1122437)) (node (lf 1450151) (lf 9371864802941729341456) (lf 1450151) (lf 1450151)) (node (lf 5839118409) (lf 9372026963314640552008) (lf 5839118409) (lf 5839118409)) (lf 141302345441441)) (node (node (lf 81604190059559036492267526) (lf 3227955) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 63225878454323) (lf 7600959364060951412764) (lf 63225878454323) (lf 63225878454323)) (lf 647183) (lf 139104396091565)) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (node (lf 138001528627387) (lf 9150512896649229615148) (lf 138001528627387) (lf 138001528627387)) (lf 1728709) (lf 69827109511255)) (node (node (lf 18144022421519) (lf 1008911880586788928) (lf 18144022421519) (lf 18144022421519)) (node (lf 96114251527134608856825886) (lf 8855446061760190873654) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1827027) (lf 2072701))) (node (node (node (lf 1677860873) (lf 9482770506746634698944) (lf 1677860873) (lf 1677860873)) (node (lf 163831125229612) (lf 819741997224149016) (lf 163831125229612) (lf 163831125229612)) (node (lf 119310502109321) (lf 9298122896727891165262) (lf 119310502109321) (lf 119310502109321)) (lf 1990887)) (node (node (lf 113810124955783) (lf 3195205) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622771) (lf 9297942726354516951070) (lf 12416622771) (lf 12416622771)) (lf 62128917192783) (lf 1648386740366983214)) (node (node (lf 47830836371475) (lf 3342711) (lf 47830836371475) (lf 47830836371475)) (node (lf 68723570860077) (lf 8264979110216524578862) (lf 68723570860077) (lf 68723570860077)) (lf 5839151127) (lf 136905775308983)) (node (node (lf 7010483411371519295630) (lf 1080976073842098252) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105015911243935) (lf 9371909862027747311674) (lf 105015911243935) (lf 105015911243935)) (lf 1843421) (lf 9445872513900345131228))) (node (node (node (lf 13624270987) (lf 3260685) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 1080969471201902616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15772246155) (lf 9372063005305799114848) (lf 15772246155) (lf 15772246155)) (lf 16443613413)) (node (node (lf 82209907429036952849072140) (lf 3260753) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 8265069173412979130398) (lf 65424633258007) (lf 65424633258007)) (lf 101553901350691461298487312) (lf 1085497268139327664)) (node (node (lf 963870385950048390) (lf 963859940119330832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021045) (lf 8265069182209072152622) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 113643749955258445950943320)) (node (node (lf 18143888220177) (lf 8855139796094808195088) (lf 18143888220177) (lf 18143888220177)) (node (lf 70922862567457) (lf 9298086860234290741312) (lf 70922862567457) (lf 70922862567457)) (lf 8523604047) (lf 141304358756543)))) (node (node (node (node (lf 1204357) (lf 70926889590849) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 8265006115321614434320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55530505183301) (lf 7896134315027861192776) (lf 55530505183301) (lf 55530505183301)) (lf 106390194929469984315408416)) (node (node (lf 112711552966797) (lf 3424537) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 7526983236581629083676) (lf 16174686383) (lf 16174686383)) (lf 130305886822541) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 3342691) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16711622839) (lf 8265006130714777223212) (lf 16711622839) (lf 16711622839)) (lf 132505178546321) (lf 13724918087124272316468)) (node (node (lf 10478164998020239958042) (lf 837768497676632116) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738356244511) (lf 8264979114614571089974) (lf 35738356244511) (lf 35738356244511)) (lf 16711950553) (lf 9445854497302006923448))) (node (node (node (lf 1613957) (lf 141304358904033) (lf 1613957) (lf 1613957)) (node (lf 1515685) (lf 9150512881256066826256) (lf 1515685) (lf 1515685)) (node (lf 179226167279622) (lf 9150512914241415659596) (lf 179226167279622) (lf 179226167279622)) (lf 9445746397716005191840)) (node (node (lf 81605370723245044590043142) (lf 3178813) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11289920813158069854226) (lf 9150512887853136592924) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 114363102478478) (lf 9298240007368016167084)) (node (node (lf 1286277) (lf 3178869) (lf 1286277) (lf 1286277)) (node (lf 138001528610995) (lf 8855446056262632734764) (lf 138001528610995) (lf 138001528610995)) (lf 16443449541) (lf 69826975031351)) (node (node (lf 105014166282395) (lf 1135014321366990912) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691405487) (lf 9298239977124063477814) (lf 106115691405487) (lf 106115691405487)) (lf 1728715) (lf 68727329366077))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 837765192095219736) (lf 1417261) (lf 1417261)) (node (lf 972891882211803272) (lf 9371954909019137376334) (lf 972891882211803272) (lf 972891882211803272)) (lf 1925315)) (node (node (lf 7600770206283894702214) (lf 3342661) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859460787) (lf 7600923336363444011038) (lf 134702859460787) (lf 134702859460787)) (lf 62127843418185) (lf 7584194641)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570810925) (lf 9371783754641110941742) (lf 68723570810925) (lf 68723570810925)) (lf 119311441748119) (lf 140204310192311)) (node (node (lf 8191210140627843072142) (lf 1117005968225271886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551833775) (lf 7527172407557188288576) (lf 140200551833775) (lf 140200551833775)) (lf 1810637) (lf 9335178535360133824700))) (node (node (node (lf 42332338626565) (lf 3211535) (lf 42332338626565) (lf 42332338626565)) (node (lf 4228243471) (lf 963880277192015896) (lf 4228243471) (lf 4228243471)) (node (lf 44535388872717) (lf 1146892) (lf 44535388872717) (lf 44535388872717)) (lf 15369543845)) (node (node (lf 88520417992845) (lf 3211609) (lf 88520417992845) (lf 88520417992845)) (node (lf 135802102669491) (lf 9371909846634584522782) (lf 135802102669491) (lf 135802102669491)) (lf 123709085573325) (lf 1990771)) (node (node (lf 10330573015638421454856) (lf 107215269134360) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115557138605) (lf 8855446057362144362542) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882073) (lf 136905775554793)) (node (node (lf 53328528777233) (lf 6862963493724590800912) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744817) (lf 8855446067257749012544) (lf 141300197744817) (lf 141300197744817)) (lf 15101321375) (lf 1153061709118619838)))) (node (node (node (node (lf 1335431) (lf 70926621089889) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 9371810759746200797200) (lf 12148121765) (lf 12148121765)) (node (lf 11953940561512800755716) (lf 9298086864632337252424) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 141302345490641)) (node (node (lf 7527046286980976582794) (lf 3162411) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460881) (lf 7084333436405832597532) (lf 12953460881) (lf 12953460881)) (lf 8707800064226900869260) (lf 13429788193594314358860)) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 9371810775139363586092) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 8855378520966094717072) (lf 139104933028021)) (node (node (lf 10805813389) (lf 1008906383028650038) (lf 10805813389) (lf 10805813389)) (node (lf 69823350956079) (lf 8265006136212335362102) (lf 69823350956079) (lf 69823350956079)) (lf 778333) (lf 17114833147))) (node (node (node (lf 122887) (lf 141304224686305) (lf 122887) (lf 122887)) (node (lf 1450121) (lf 8855446040869469945872) (lf 1450121) (lf 1450121)) (node (lf 5973286981) (lf 9371954907919625748556) (lf 5973286981) (lf 5973286981)) (lf 942181)) (node (node (lf 113809185431687) (lf 3326269) (lf 113809185431687) (lf 113809185431687)) (node (lf 6863008549520194945170) (lf 9372062967922403770396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261210) (lf 9372062976718496792620) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1810629) (lf 13798732086666477617206)) (node (node (lf 105014166282383) (lf 963880282359513160) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691372703) (lf 8855301948771138011194) (lf 106115691372703) (lf 106115691372703)) (lf 1663131) (lf 139105067180221))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 1135002771930857496) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 9372062995410194464846) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8929278100447367282850)) (node (node (lf 7600842271574514024582) (lf 3260743) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443187381) (lf 9298023791147809767454) (lf 16443187381) (lf 16443187381)) (lf 62127843418129) (lf 111225898279994892218925104)) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 95509714830349899919687708) (lf 8265006131814288850990) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 135804116164759) (lf 9150697582724241866934)) (node (node (lf 18144022470673) (lf 1117015863829921888) (lf 18144022470673) (lf 18144022470673)) (node (lf 9371810785588751548574) (lf 8855337980866691924032) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14832738461) (lf 70927023792191))) (node (node (node (lf 42334217805837) (lf 3326223) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 1144026463994478616) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 1458226) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8121098345)) (node (node (lf 114908697059465) (lf 3342681) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322675) (lf 6862972516317008347180) (lf 135802505322675) (lf 135802505322675)) (lf 132505178595529) (lf 16577896691)) (node (node (lf 10330573028833030774792) (lf 878307491057238046) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 139101174472877) (lf 9372062977818008420398) (lf 139101174472877) (lf 139101174472877)) (lf 66526426767385) (lf 141303956299961)) (node (node (lf 88521357631633) (lf 7084333429808762830864) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197728417) (lf 9150666030031676768320) (lf 141300197728417) (lf 141300197728417)) (lf 17114587343) (lf 1148555360443547838))))) (node (node (node (node (node (lf 155653) (lf 70927023808609) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 9297942718657935556624) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595480224) (lf 9372081002112122585152) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 53332287299617)) (node (node (lf 81000834017453136398098436) (lf 3162391) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 855780697969049742) (lf 1080987063388209176) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713566560397) (lf 1769560) (lf 112713566560397) (lf 112713566560397)) (lf 15638257865)) (node (node (lf 97317584773261) (lf 3514795) (lf 97317584773261) (lf 97317584773261)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (lf 123709085556937) (lf 16309182643)) (node (node (lf 10671579275) (lf 864785697394393132) (lf 10671579275) (lf 10671579275)) (node (lf 9298023808194401697964) (lf 9371765743541136310324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12691900407449987383320) (lf 141303956283577))) (node (node (node (lf 7158066364012550996100) (lf 116061638510497148659564608) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 7896125277042280857616) (lf 12282290311) (lf 12282290311)) (node (lf 15369576645) (lf 8855446071655795523656) (lf 15369576645) (lf 15369576645)) (lf 123709890896033)) (node (node (lf 43432789811215) (lf 3326251) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 8855301932278463594524) (lf 32439284441139) (lf 32439284441139)) (lf 663631) (lf 132507057823949)) (node (node (lf 1728659) (lf 3244399) (lf 1728659) (lf 1728659)) (node (lf 4228341811) (lf 9371864818334892130348) (lf 4228341811) (lf 4228341811)) (lf 1728659) (lf 9298276040563618513076)) (node (node (lf 14832607389) (lf 900827140743299136) (lf 14832607389) (lf 14832607389)) (node (lf 96111964126363120197550110) (lf 8265069186607118663734) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1810643) (lf 17114816699))) (node (node (node (lf 11208351879) (lf 9482770506747171700960) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009300832780424) (lf 9298239956233342550032) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 128107132035269) (lf 8265105228598277226574) (lf 128107132035269) (lf 128107132035269)) (lf 1876163)) (node (node (lf 113810124955787) (lf 3350935) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (lf 53331750412361) (lf 201219084517454)) (node (node (lf 47830433718279) (lf 3252619) (lf 47830433718279) (lf 47830433718279)) (node (lf 33539064504349) (lf 7084387489496965791790) (lf 33539064504349) (lf 33539064504349)) (lf 7986683991) (lf 140204444672183)) (node (node (lf 122606218043535) (lf 963882481382768716) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911309487) (lf 9371846811632964010042) (lf 105015911309487) (lf 105015911309487)) (lf 8389402717) (lf 139104664527069))) (node (node (node (lf 10403029131) (lf 3350935) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884133) (lf 927847081589604376) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 9150666047623862812768) (lf 13758980235) (lf 13758980235)) (lf 15906709733)) (node (node (lf 44532435656719) (lf 3391821) (lf 44532435656719) (lf 44532435656719)) (node (lf 1499191) (lf 8265042151815214858270) (lf 1499191) (lf 1499191)) (lf 101553901350691461298487368) (lf 132507057660081)) (node (node (lf 819742003734659206) (lf 3277185) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557187757) (lf 7600959373956556062766) (lf 106115557187757) (lf 106115557187757)) (lf 1108004270019068054) (lf 66528440393817)) (node (node (lf 35736342749201) (lf 1008885487810838544) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356260897) (lf 8265069192104676802624) (lf 35738356260897) (lf 35738356260897)) (lf 6510338079) (lf 141304358985919)))) (node (node (node (node (lf 1161938600137375748) (lf 70927023611969) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1008911880453079196) (lf 8855256889685120040976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1663171) (lf 8855355999663247949896) (lf 1663171) (lf 1663171)) (lf 106389051217826615441096736)) (node (node (lf 95118293082253) (lf 3326231) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702701) (lf 1144046255204073496) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 2097280) (lf 121510062301325) (lf 121510062301325)) (lf 16712016073)) (node (node (lf 114910844690577) (lf 3228003) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825639449) (lf 7527136367765052981292) (lf 3825639449) (lf 3825639449)) (lf 132505178579089) (lf 13724936103172250681444)) (node (node (lf 1286173) (lf 1008901984982138926) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 7896107282434980642868) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 123709622509769) (lf 9445854497302812360888))) (node (node (node (lf 1155205) (lf 141304359002337) (lf 1155205) (lf 1155205)) (node (lf 1515687) (lf 7896134284241535614992) (lf 1515687) (lf 1515687)) (node (lf 179226167328840) (lf 9372062992111659581512) (lf 179226167328840) (lf 179226167328840)) (lf 141302345375905)) (node (node (lf 81605370651179753903570950) (lf 3277107) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 63225878470707) (lf 7896107269240841109532) (lf 63225878470707) (lf 63225878470707)) (lf 114912858300559) (lf 132507057627309)) (node (node (lf 12013756563) (lf 3342703) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 9298086849239174463532) (lf 103916399648923) (lf 103916399648923)) (lf 2007251) (lf 69827109511223)) (node (node (lf 34636831121431) (lf 1008913531800387648) (lf 34636831121431) (lf 34636831121431)) (node (lf 96114251527134608588390430) (lf 9150593966940080570422) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1827019) (lf 70926889558125))) (node (node (node (lf 4899086345) (lf 9482770504547611443392) (lf 4899086345) (lf 4899086345)) (node (lf 163830319906826) (lf 864777994168942616) (lf 163830319906826) (lf 163830319906826)) (node (lf 128107668971721) (lf 8855446074954330406990) (lf 128107668971721) (lf 128107668971721)) (lf 1892547)) (node (node (lf 113811198697607) (lf 3227973) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702591025331) (lf 9371729702649489375262) (lf 134702591025331) (lf 134702591025331)) (lf 53331750412305) (lf 201219084238894)) (node (node (lf 47832446984211) (lf 3375481) (lf 47832446984211) (lf 47832446984211)) (node (lf 68723839311925) (lf 8855274920576303972398) (lf 68723839311925) (lf 68723839311925)) (lf 7986667543) (lf 140204310421719)) (node (node (lf 8191075032088930599054) (lf 1008919577168183374) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866543) (lf 8855446063959214129210) (lf 140200551866543) (lf 140200551866543)) (lf 15101305037) (lf 9445872513900345131196))) (node (node (node (lf 909811796654784651) (lf 3293453) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1062952877965025444) (lf 1135012667535654936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634004080183119200394) (lf 9372063014101892137072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906676933)) (node (node (lf 82209907429036952849072136) (lf 3293521) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65425170161687) (lf 8855364983772758523934) (lf 65425170161687) (lf 65425170161687)) (lf 101553901350691461298454544) (lf 1153054011597390000)) (node (node (lf 7896026205551422750854) (lf 1008895936393117712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916399599773) (lf 8855364992568851546158) (lf 103916399599773) (lf 103916399599773)) (lf 66526963769431) (lf 113643749955258445145505848)) (node (node (lf 35736342732825) (lf 6420178585559972954128) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421857) (lf 9371873836529263165504) (lf 106115691421857) (lf 106115691421857)) (lf 15101321431) (lf 140204578889919)))) (node (node (node (node (lf 1335429) (lf 70926889525345) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 8855301925681393827856) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 8265069196502723313736) (lf 42336097181701) (lf 42336097181701)) (lf 123710025179345)) (node (node (lf 6346382602072256233604) (lf 3473689) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 9371657643955939688476) (lf 12953460909) (lf 12953460909)) (lf 130306960629901) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 3178861) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (lf 132506252353681) (lf 13724936101522781798452)) (node (node (lf 10478164998020239958028) (lf 918833290969448500) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 69823350956091) (lf 9297996782744185028662) (lf 69823350956091) (lf 69823350956091)) (lf 16711885001) (lf 9445854496202495295672))) (node (node (node (lf 13221798021) (lf 141304358904001) (lf 13221798021) (lf 13221798021)) (node (lf 1351817) (lf 8265105194513416765456) (lf 1351817) (lf 1351817)) (node (lf 179226167328774) (lf 8265105227498765598796) (lf 179226167328774) (lf 179226167328774)) (lf 9445746397716005126304)) (node (node (lf 81605370723245044522893318) (lf 3195197) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11289920815357093109778) (lf 9371909845535072895004) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 999913480378728590) (lf 8855504637150434525356)) (node (node (lf 1482909) (lf 3195253) (lf 1482909) (lf 1482909)) (node (lf 855787295844221082) (lf 9371954890327439704108) (lf 855787295844221082) (lf 855787295844221082)) (lf 1777861) (lf 13798732086666477846614)) (node (node (lf 88521357582479) (lf 1144021520621748288) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405471) (lf 9372026953419035902006) (lf 106115691405471) (lf 106115691405471)) (lf 2056403) (lf 141304224768245))) (node (node (node (lf 13490004101) (lf 3195139) (lf 13490004101) (lf 13490004101)) (node (lf 4094009357) (lf 864786790262095896) (lf 4094009357) (lf 4094009357)) (node (lf 1044949476249731208) (lf 9150666037728258162766) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1925283)) (node (node (lf 7600842263877932630150) (lf 3162439) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170917) (lf 8265006123018195828766) (lf 12148170917) (lf 12148170917)) (lf 44535388905489) (lf 8657969233)) (node (node (lf 84023517546408279848181778) (lf 3219847) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 68723570810909) (lf 7379562416274619760686) (lf 68723570810909) (lf 68723570810909)) (lf 135804653084887) (lf 9372063017957968363734)) (node (node (lf 8191210140077751713934) (lf 1117005970372755534) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 7600959383852160712768) (lf 140200551833759) (lf 140200551833759)) (lf 2072797) (lf 9445872510601273245884))) (node (node (node (lf 24740957921293) (lf 3244303) (lf 24740957921293) (lf 24740957921293)) (node (lf 516143) (lf 1008916274136809496) (lf 516143) (lf 516143)) (node (lf 59928820162573) (lf 1163278) (lf 59928820162573) (lf 59928820162573)) (lf 16577798375)) (node (node (lf 97316511015053) (lf 3227993) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 9298239963929923944478) (lf 135802102669463) (lf 135802102669463)) (lf 132505178595533) (lf 7986913395)) (node (node (lf 10330573028833030774806) (lf 109964249595928) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 106115557138589) (lf 9371954891426951331886) (lf 106115557138589) (lf 106115557138589)) (lf 66526963769417) (lf 136905775554777)) (node (node (lf 35736342700049) (lf 7084324422609508073488) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744801) (lf 9150593972437638709312) (lf 141300197744801) (lf 141300197744801)) (lf 14967038159) (lf 9445881521099733975230)))) (node (node (node (node (lf 1204363) (lf 70926621089857) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259681832964) (lf 8855401035659521736776) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 123710025113761)) (node (node (lf 7527046286980775231620) (lf 3195179) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174817457) (lf 8855220867485170778140) (lf 16174817457) (lf 16174817457)) (lf 8707854109071898132620) (lf 13429788193594314358828)) (node (node (lf 3422740499) (lf 3309933) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 7600959372857044434988) (lf 1531963) (lf 1531963)) (lf 8855446076609906966672) (lf 16712114405)) (node (node (lf 12684894365) (lf 864793393975787578) (lf 12684894365) (lf 12684894365)) (node (lf 69823350956063) (lf 9150449851752004452406) (lf 69823350956063) (lf 69823350956063)) (lf 761939) (lf 16980599027))) (node (node (node (lf 188423) (lf 141304224555201) (lf 188423) (lf 188423)) (node (lf 1908913) (lf 9150593946049359642640) (lf 1908913) (lf 1908913)) (node (lf 5973352521) (lf 9298239989218691383372) (lf 5973352521) (lf 5973352521)) (lf 23757471844)) (node (node (lf 96217938927759) (lf 3211583) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929061901273753084066) (lf 7084324430306089467934) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 44535523156041) (lf 8523751503)) (node (node (lf 30238247673875) (lf 3342709) (lf 30238247673875) (lf 30238247673875)) (node (lf 1126003273486450842) (lf 6862999539014284247086) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 2007261) (lf 13798732086116386258998)) (node (node (lf 122606352326799) (lf 963880284506996808) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200686117047) (lf 9298023806540972556346) (lf 140200686117047) (lf 140200686117047)) (lf 2056347) (lf 141304224719085))) (node (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 1144009971319816216) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302231115) (lf 8855446079352376918102) (lf 5302231115) (lf 5302231115)) (lf 1876069)) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (node (lf 12685058213) (lf 9371810767442782191646) (lf 12685058213) (lf 12685058213)) (lf 62128917192777) (lf 141303419347177)) (node (node (lf 100615985488007) (lf 3506559) (lf 100615985488007) (lf 100615985488007)) (node (lf 95509714830349899919622172) (lf 8855301942174068244526) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 135804653068439) (lf 9372063017957162926262)) (node (node (lf 35736342749213) (lf 1144037461594194016) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588751483038) (lf 9298059838636526469184) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16980353181) (lf 8658083903))) (node (node (node (lf 80999653353768227677749252) (lf 3408145) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 1008919572671741976) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 1540156) (lf 114912724082885) (lf 114912724082885)) (lf 7584161865)) (node (node (lf 97317584773263) (lf 3490139) (lf 97317584773263) (lf 97317584773263)) (node (lf 100617327796375) (lf 7084333445201925619756) (lf 100617327796375) (lf 100617327796375)) (lf 114912858284177) (lf 16443662515)) (node (node (lf 3959660571) (lf 900827138461597726) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 9372080992216517935150) (lf 139101174472861) (lf 139101174472861)) (lf 12691900407449987498056) (lf 136905775456473)) (node (node (lf 123705863954589) (lf 7527055287578597376016) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 9298239982621621616704) (lf 141300197630113) (lf 141300197630113)) (lf 14966972575) (lf 2105473))))) (node (node (node (node (node (lf 90119) (lf 70927023808577) (lf 90119) (lf 90119)) (node (lf 123708011454621) (lf 9371729694952907980816) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 7600977402648716738632) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 70925010280481)) (node (node (lf 112709673787531) (lf 3211543) (lf 112709673787531) (lf 112709673787531)) (node (lf 104465350049934) (lf 1144037459110920216) (lf 104465350049934) (lf 104465350049934)) (node (lf 130305886871693) (lf 1933420) (lf 130305886871693) (lf 130305886871693)) (lf 15638241481)) (node (node (lf 114909770817677) (lf 3539297) (lf 114909770817677) (lf 114909770817677)) (node (lf 7010591510958326464662) (lf 7084369473998944649260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 132505178579145) (lf 2007157)) (node (node (lf 12550660251) (lf 878307491996762156) (lf 12550660251) (lf 12550660251)) (node (lf 9298023808194401697948) (lf 9298023803242437673012) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101272279) (lf 141303956185305))) (node (node (node (lf 1089541) (lf 116061638510497148122693696) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8265060158517142978576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495621) (lf 9150593976835685220424) (lf 13490495621) (lf 13490495621)) (lf 141302345441489)) (node (node (lf 43433863553039) (lf 3162419) (lf 43433863553039) (lf 43433863553039)) (node (lf 63225610018867) (lf 9298023790048298139676) (lf 63225610018867) (lf 63225610018867)) (lf 5436465167) (lf 132507057823917)) (node (node (lf 10403111059) (lf 3260783) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559987) (lf 8265069181109560524844) (lf 105016045559987) (lf 105016045559987)) (lf 16443449555) (lf 2023543)) (node (node (lf 8117414157133615939724) (lf 918841539252813888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96114251527134608856891438) (lf 8855364996966898057270) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 1810635) (lf 16846250171))) (node (node (node (lf 11208417415) (lf 9482770506747171700928) (lf 11208417415) (lf 11208417415)) (node (lf 3959808045) (lf 9372026932528314974224) (lf 3959808045) (lf 3959808045)) (node (lf 114912455598217) (lf 8855401038958056620110) (lf 114912455598217) (lf 114912455598217)) (lf 1876131)) (node (node (lf 113811198697611) (lf 3547567) (lf 113811198697611) (lf 113811198697611)) (node (lf 64325524299827) (lf 8855220868584682405918) (lf 64325524299827) (lf 64325524299827)) (lf 62127843434569) (lf 201219084517422)) (node (node (lf 47832447000599) (lf 3277175) (lf 47832447000599) (lf 47832447000599)) (node (lf 68723570860085) (lf 7379535394676855488558) (lf 68723570860085) (lf 68723570860085)) (lf 5973401623) (lf 136905775440087)) (node (node (lf 122608365592727) (lf 1008918477656555596) (lf 122608365592727) (lf 122608365592727)) (node (lf 105015911309471) (lf 9371864826031473524794) (lf 105015911309471) (lf 105015911309471)) (lf 6510321693) (lf 139104664527037))) (node (node (node (lf 13624254603) (lf 3178765) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 963875879145439256) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 9298240000213807661152) (lf 15772278987) (lf 15772278987)) (lf 16443580645)) (node (node (lf 44532435656717) (lf 3178833) (lf 44532435656717) (lf 44532435656717)) (node (lf 34638307680279) (lf 8855355976573503766558) (lf 34638307680279) (lf 34638307680279)) (lf 101553310987325458780586000) (lf 141303419117745)) (node (node (lf 963857191810515078) (lf 878307490117713936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115557187741) (lf 8855355985369596788782) (lf 106115557187741) (lf 106115557187741)) (lf 1108007568621101206) (lf 70926621139033)) (node (node (lf 53328528793617) (lf 1080943082922508304) (lf 53328528793617) (lf 53328528793617)) (node (lf 70922862583869) (lf 8855365002464456196160) (lf 70922862583869) (lf 70922862583869)) (lf 6376054863) (lf 141304358953183)))) (node (node (node (node (lf 1106053) (lf 70926889590897) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 7084387473004291375120) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 9150503904843137646664) (lf 1728707) (lf 1728707)) (lf 106390194929471084095471648)) (node (node (lf 112710479126669) (lf 3375385) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460911) (lf 6420178592157042720796) (lf 12953460911) (lf 12953460911)) (lf 130306155323533) (lf 16846266603)) (node (node (lf 6493974569610265067656) (lf 3260771) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 7600923344060025405484) (lf 8120639513) (lf 8120639513)) (lf 132506252353737) (lf 112434676557187077582389300)) (node (node (lf 33537319477261) (lf 1080959579020197934) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564735) (lf 8265069185507607035956) (lf 1564735) (lf 1564735)) (lf 136904298930391) (lf 9445854497302812229816))) (node (node (node (lf 13221601413) (lf 141304358969585) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 8265069165716397735952) (lf 1368201) (lf 1368201)) (node (lf 1468220762757857286) (lf 7896134317226884448332) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 9445746397716005191888)) (node (node (lf 81605370723237347941498886) (lf 3309875) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11289668611578937106450) (lf 9371864809538799108124) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 122609573945487) (lf 139104127393965)) (node (node (lf 14161436819) (lf 3457393) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 9298122878036193493036) (lf 138001394393267) (lf 138001394393267)) (lf 16443482329) (lf 66528440148023)) (node (node (lf 34636831121423) (lf 1080969474624847936) (lf 34636831121423) (lf 34636831121423)) (node (lf 96114251522628260181950494) (lf 9298167919530025418806) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2056415) (lf 70926889558077))) (node (node (node (lf 4899151881) (lf 9482761497348356702400) (lf 4899151881) (lf 4899151881)) (node (lf 163831125213194) (lf 1080950779503951896) (lf 163831125213194) (lf 163831125213194)) (node (lf 119311039013001) (lf 9150593980134220103758) (lf 119311039013001) (lf 119311039013001)) (lf 1892515)) (node (node (lf 113811198828687) (lf 3260741) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995749) (lf 7084387480700872769566) (lf 103915996995749) (lf 103915996995749)) (lf 62127843434513) (lf 1974385)) (node (node (lf 30238650327047) (lf 3424633) (lf 30238650327047) (lf 30238650327047)) (node (lf 68723839311917) (lf 9150422825756193669166) (lf 68723839311917) (lf 68723839311917)) (lf 103367511432038939215151126) (lf 140204310323415)) (node (node (lf 8191210140627843104918) (lf 1008919579315667022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 9298239979323086733370) (lf 140200551866527) (lf 140200551866527)) (lf 16980386013) (lf 9445872513900345000124))) (node (node (node (lf 1155085) (lf 3326221) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 1144019866924613656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 9372081028500401651824) (lf 1679437) (lf 1679437)) (lf 16443547845)) (node (node (lf 82209907429036952849055752) (lf 3359063) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015777091763) (lf 9298086841542593069086) (lf 105015777091763) (lf 105015777091763)) (lf 101553901350691461164236816) (lf 1153054011328954544)) (node (node (lf 48930482233367) (lf 1008913528579162128) (lf 48930482233367) (lf 48930482233367)) (node (lf 139100906021037) (lf 9150512897748741242926) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348761) (lf 113643749955257345633878072)) (node (node (lf 53328528777241) (lf 8855148803294062952464) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744829) (lf 9298122889031309770816) (lf 141300197744829) (lf 141300197744829)) (lf 15101321423) (lf 140204310257855)))) (node (node (node (node (lf 1138823) (lf 70926889525313) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 9150449830861283524624) (lf 1368227) (lf 1368227)) (node (lf 1459221259950293061) (lf 8855365006862502707272) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 141302345490649)) (node (node (lf 7526974222789667537028) (lf 3522841) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 7084324429206577840156) (lf 11879686289) (lf 11879686289)) (lf 8707854109071898132676) (lf 62129722466349)) (node (node (lf 7674638256168252850312) (lf 3195245) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 9150449846254446313516) (lf 16711622837) (lf 16711622837)) (lf 8855446076609906966728) (lf 13724936103172250566708)) (node (node (lf 10805813403) (lf 927840490224205876) (lf 10805813403) (lf 10805813403)) (node (lf 35738356211743) (lf 9371783759039157452854) (lf 35738356211743) (lf 35738356211743)) (lf 136904298930377) (lf 8523849851))) (node (node (node (lf 1105927) (lf 141304224751857) (lf 1105927) (lf 1105927)) (node (lf 1908901) (lf 8855401004873196158992) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (lf 9445746397715736690848)) (node (node (lf 113809185431691) (lf 3244349) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920815357227327506) (lf 8855446047466539712540) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 122059751022734) (lf 9298240007368015970476)) (node (node (lf 1482885) (lf 3228021) (lf 1482885) (lf 1482885)) (node (lf 1126004373065261234) (lf 9372026947921477763116) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2007257) (lf 13798732086666477846582)) (node (node (lf 105014166282391) (lf 927851485340483656) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117051) (lf 7379562422871689527354) (lf 140200686117051) (lf 140200686117051)) (lf 1728667) (lf 141304224768237))) (node (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 7315365933) (lf 927837185984806936) (lf 7315365933) (lf 7315365933)) (node (lf 1044953874296242312) (lf 9372026966613175435342) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1990851)) (node (node (lf 7600842271574581174410) (lf 3211591) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443154611) (lf 8855301933377975222302) (lf 16443154611) (lf 16443154611)) (lf 62128917192781) (lf 8657969201)) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 95507501207548606221221916) (lf 7600923345159537033262) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122610110881943) (lf 9372063017957968363702)) (node (node (lf 1318945) (lf 1008923975214694486) (lf 1318945) (lf 1318945)) (node (lf 140200551768223) (lf 7896107289032050409536) (lf 140200551768223) (lf 140200551768223)) (lf 1810589) (lf 2089087))) (node (node (node (lf 42333143965709) (lf 3260687) (lf 42333143965709) (lf 42333143965709)) (node (lf 385039) (lf 1135017065582231576) (lf 385039) (lf 385039)) (node (lf 59928551661581) (lf 1228822) (lf 59928551661581) (lf 59928551661581)) (lf 16577781927)) (node (node (lf 114908697059469) (lf 3277145) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 9372026940224896368670) (lf 105015642841255) (lf 105015642841255)) (lf 114912858316945) (lf 7852679219)) (node (node (lf 10330573028832560988168) (lf 878307490923020316) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 139101174472885) (lf 9298239972726016966702) (lf 139101174472885) (lf 139101174472885)) (lf 53332287234073) (lf 136905775554745)) (node (node (lf 53328528744465) (lf 8855211853688846254096) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115557171361) (lf 9298167925027583557696) (lf 106115557171361) (lf 106115557171361)) (lf 17114587351) (lf 1153061709118423230)))) (node (node (node (node (lf 1335435) (lf 70926620958785) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 7600959357463881646096) (lf 12282355879) (lf 12282355879)) (node (lf 1459221259950268420) (lf 9150548940839411433544) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 123709890961617)) (node (node (lf 7527046286980976582788) (lf 3244331) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 9371729701549977747484) (lf 16174686353) (lf 16174686353)) (lf 8707854107422429315212) (lf 13429734148748914294828)) (node (node (lf 1237139) (lf 3342701) (lf 1237139) (lf 1237139)) (node (lf 34638710399027) (lf 7896107278036934131756) (lf 34638710399027) (lf 34638710399027)) (lf 8855446076609906933904) (lf 16712114357)) (node (node (lf 103914654638221) (lf 878307492936286266) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576148511) (lf 9298023804341949300790) (lf 34638576148511) (lf 34638576148511)) (lf 614427) (lf 16980599019))) (node (node (node (lf 9597689991) (lf 141303956250849) (lf 9597689991) (lf 9597689991)) (node (lf 1515657) (lf 9298167898639304491024) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 9372026965513663807564) (lf 48933703852101) (lf 48933703852101)) (lf 1892581)) (node (node (lf 113810124972175) (lf 3244351) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929043885775664726162) (lf 6862972508620426952734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53331750412365) (lf 8523751471)) (node (node (lf 47830433718291) (lf 3162487) (lf 47830433718291) (lf 47830433718291)) (node (lf 1126004372998078618) (lf 7084369475098456277038) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2007237) (lf 136905775538391)) (node (node (lf 87421577519247) (lf 1008916278633300040) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691307167) (lf 9371810782835944980538) (lf 106115691307167) (lf 106115691307167)) (lf 9224371956932425629850) (lf 141304224719037))) (node (node (node (lf 106507) (lf 3293443) (lf 106507) (lf 106507)) (node (lf 130304812916909) (lf 864791188308672536) (lf 130304812916909) (lf 130304812916909)) (node (lf 1486230763086635018) (lf 9371954913417183887446) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 7852630117)) (node (node (lf 9346855575561) (lf 3342663) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 7527172388865490616350) (lf 16443220149) (lf 16443220149)) (lf 53331750363153) (lf 132507057856721)) (node (node (lf 118208171532423) (lf 3178881) (lf 118208171532423) (lf 118208171532423)) (node (lf 95509714816837451367415836) (lf 9150449847353957941294) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1108007568621101266) (lf 9372058511608756486326)) (node (node (lf 18144022437905) (lf 1144046257687216240) (lf 18144022437905) (lf 18144022437905)) (node (lf 9371810785588483047582) (lf 9371846814931498893376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6510338135) (lf 8523800639))) (node (node (node (lf 81000834017446539126980612) (lf 3440913) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465417232550) (lf 1080977167783411736) (lf 104465417232550) (lf 104465417232550)) (node (lf 130306155323595) (lf 1556542) (lf 130306155323595) (lf 130306155323595)) (lf 8121032777)) (node (node (lf 114909770817679) (lf 3318163) (lf 114909770817679) (lf 114909770817679)) (node (lf 135801968418983) (lf 7895990184446622285868) (lf 135801968418983) (lf 135801968418983)) (lf 132506252353743) (lf 16846348531)) (node (node (lf 10671595675) (lf 1008895937332641822) (lf 10671595675) (lf 10671595675)) (node (lf 139100905971869) (lf 8264961099116549947444) (lf 139100905971869) (lf 139100905971869)) (lf 12691792317210438467608) (lf 136905775325369)) (node (node (lf 106113677910161) (lf 8264925050528321617936) (lf 106113677910161) (lf 106113677910161)) (node (lf 7121298999747529801888) (lf 9372026958916594040896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 17114587295) (lf 70927023841393))))))
set_option maxRecDepth 524288 in
private def p529140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1022097c12d025e16fa6ffc31d1b9132e610c86fd0cb5214e4298cb8914f0c8c42988a7056937f649f88531bf723c42be4857815e21cc42b889d049937e619182b6926f232c4aa88f28a7f10fc29f43ef87de31fa42dc85b126e1c526fbc945126d3566432887a90ef229c4298d5890bb217443b4df598e631d403180949be706c463a4df190e224ca6f7c9191bdb216c49b870c9bd7093c452c865114937a633587c705be1c926f3c005058a0b5c63d831f055d0f262f88dae82471bf416b8123043232a41e482c09bcb22744aa89229bc71dc437d82df0f7e1c920cec3fb033a08326e6c21918f5036637b832501b2373c6e44199833231ca530c16f14c134de17282ed05d61e3e63f8d3718f51e2e3c582410f1d0cae19587bb1b99378610c8ca881a7034c63a4ddf8e1a233c49489389a97048c63d46ed84321bf46a546e98dda08f4374475f90a6229a380c7010ebd06ce0d98c789bbb24fc4a988c89157251445541a1834231ca6edc8771bb324a44604dd78006375612b824e9afb35f449f4dd390ba246a29fc53f1901374669c8940914321744504dcf9156251444f4dcd8dfe1a3c3d44dcb8e020cb26e4c2751ac1371e0ce8c78997f086465f4dc58646093a6e1c31d049d370612c869e9b7f09641274dbd98f60bec69b4dbb84ea0942168c21902461c0416882be9b731bec3b887569b6f1ecc16387149af705bc6bd432d8246086416882c1065a0cbc2df4db585f634d419883330b7d36ce13980b4910b254c4424db181e631d26d7c5cd0c5d36b612b86a09b5705bc30385829b53198c20b4da78dea1d9439a4d0d8dea34326d2c4a50daa33c26d1c6d30d89368618e8321064a31f463d819d05a20e2a06cc00519bd035e06b801701b121b647f886c9b3f0014000816f035a054a68bc31f1a2d212e12a824c8f871f0c1fd884a9137226c4a98914998b1eb43d98c8d18fa06746624d9d8c061b642724d9b8da61b2247ccd9b190d218643088f89b371a3c32d4d99909632326cbc6cf0ec221364268c8c9aa3354446c4d259a4a31fa6cac06301e6066c04b45358a6a32026a2ccd91215124e24584931906321c2528d4519da10c26c9c95311a923ae49488ea9b2333b4273412585ca0ada090c125024216fa661c2191985363e670888a8eeb1dd46424d8d86861c42438c95310e1362e13b80ae9b13197c31e4d878b02361646a895311e1360e3368c869b03151430287650b0535fe46e863d10c224426bec85312661c326bdc6050afd35e663e82d118f535162458d449aef12ac3664169823e05a2242c40b090a019c23645038a06045a6bac8751ae7251446c4d718e6a35be6a986cc9adb02bc365887990f223fc4954d6b8e0231ea6b4c69f0d36094c3d5838c9acf0c8c68b4d6590e6358e25580ae9a6b08640918d349a8b320c3698d449ac3000c1284d5f863a09423afc2fb0ebd22264a28888911b21944464d5d8ebe322a68bc0051a2d356e34584fb08b1356649987149aaf15340ab4d558cd219cc1224d53928635464a289249a2f1bdc68b4d4f858a04e26a6cc7b1a97048c1688327058135262a684329a8f140c6414d419a8232026a2c46f091613a46414d438006094c1274d418a9214d46424d3f8dea197c69ec857121618f269dc0050df20ada69cc955115134de091821905a20c9c15d4d358e020b0a699c8671a63254c44d4d2f84ee2bf2695cd2b114534b61918ce69a5702bc694c86110f1349e1638d0e9a4b1f5c3f486c50daa3232691c2770d9134861398d1f80c202d268ec31f0561341e01b8d071a1231d268dc63b0a8a1cf2685c63b063e342a68cc2ed02b5345e16382b49a2b0a5c0894d13913a34464aa88729a1f14fc6444d0d8eca1ce2685c11d19bd342621e84a70861341e01b804318ee151c682c43d086533de67b8c769a07255444e4d018e020afa67ac63b071a0e24162831d064e33d267fc63b19fb0c8c15a4cfb87ea31e23bcc779191512ce25985ad096d33e60d480ac99ef010c63a4cf5856a31ea679c7630e71218e432886299e310c42728ced99da2352677c29f022533b64a988e699d733ac6768c4f103a2f92676c81b10422fa2675cc55189a207c5f34ce9857631ea673c255049d339639e8ce3928e338649488da87bf0f7c63f4047808e31da315c62b18f1333608e8ccc99bf0b9c15b4cdd8862336e44e8cd992aa235a66bc0e3015d335600b800f09260262669c49318e533461298269049e017c6394ccf87ce1ebc1ac4ccd85ce332e19282b6999300a46578477198f234c041886f90ca21ba370c66b0dc21ef43594cc58c5a0fec1094cc382460092660c6e1190d32fe380865a997b123c370851c99771bec335865a9973232420b4cb7804e10720acc587190905560aa800902b132d664387c318f932ce2538cb1807610c2657c02908ee198420d4cad8c761a82655c2e505d631ec10c86fd19530b5c09182be994f0be4094816c994b198c651c473082d328613a832104aa092a647c6d3191d03de07b851c993f0b1c63d8219024600b40124751858a0b1c63d87010246196c3a882be993b09d43664c9b806610a264cc3e5035e0eaa64bc04301fe06d40694c9584ae021613a83210495020604080030109324e06e80f7020e31d463c8279016706bc058c0b1000e02ca648c0f718e5323e33084710d35) (ReplayFast.packedGroup 6 0x1c863908c888e3b1c74644452f991214bc6424539991214e4640453d8a7a322229dc53b190114b62968c888a5714ac64045298a523212298c5311909150638384110ad61502213c427190114de64485371909149e644852719091c8e3918c88884b10946404533991232142998c808eb31d6464547538ea6322a3a2c74519150bd664582f518ed1d263a48c8a87ab0f5463f4e2d9c5a322a0aec15d18ed058e0b18c7687630ec463f42f998fe31dc17c8c7a878f0f1c63f42ff99160bfc63d43d187a231fa1e2c3c518fd0f4e1e98c7e87730ee463f4847908e3232078cc7501e231ca0ddcc7f18f206ec63a4045808a31d201fc03f18e90c261c7872702760c22183c13b071e0a8c183426b80de0d0413543fd991a0ff463c43f3991a0fcc63f46e7991a1b9c64146e3991a1b8c64343f998fa0fe463c40fd98f203f463a46e5990e1b94641410598f20414639410d98f2043464141019906040463a40f598e603d463a410998e60424641427b98fe09ec63a484990923232392c72519110e261c48c7c870f0e1c63e4385870a31f2359c6b3190d1ae635c8c8699eb31f467a8c7e8d471a8c64346ab8d56321a357c6af190d1ab63568c869a2b028425d806f1a2902360468c7284bb31f412e8c7284cb31f41328c8684bf321c12f8c7c84c3321c1308c7284c731f41318c7284cf31cc1338c8684d309a4643426d8d260d0413642cf98f60b3c63e42d585aa31ea16bcc7b05ae3222169cc7d19120b4c63d42cb859631ea171c2a30e0e0d04171471f8e3e32221b5c36b18f90dfe1bf8c7c86eb0dd463e42df99120b7c63e42d985b231f216ec2dd18f90dce1b98c7c836706cc63f43f798f20fdc63e43f198f20fc463f419b98f2066c6394db198f236c463941fb83f631e20cfcc7d18e6067c63c4dc79b8e31f2312cc830c4a31e2316cc8d18f218b4641462998f2320c3148c8481ff31e463a80ff1905325e63c8c7718ea325c641416582ca31da0b3c16718ed1e462b587070e4e1e4222cc56b0976116222ac4110976115222bc56b0822115a228c56b09761044228445b8ad6104425d845a9a1f343c6404c9b9936320228fc51f190510a62148c808ceb19d464546778cee322a37dcc890df6322a180c301191535ae6b58c8a8ab331dc645855919090c0e63b8c7f0606322a3bacc890eea322a164cc7d059231ea178cc7705e231ea17dcc8b18fe0bec63d432798fa31ec1938c7e85730ae463d4ca798fe31dc6538c7a8d631ac464346b78d6e321a35ac6b5190d147628e8c8281ef31d463980f71905146e28d8c828843108464044f589ea320a279c4f3190513de27b8c8289e313c4641450b8a16320a286c50d190512466408491190d120e6408483190d12266408c830912321a352c6a5190d12566398495190d11fe641847f190d024e0498c728a131424641449d80de1a4c25d849c89431044037869309761282045c08b18e5121e643848718e5120663984811905125e34984110976125a247cc8718e6123c6414cd39902334c643448b9902320c2458c728a0f141c64145058a0a320a137c69300de0d0413747f98ffa1c9c1c787f88cf31c9c33c44b3814212ec25940498276028402444538ad612ec20884529b07360c640442388463202019c033190119be644866f1901102e2058c808a6b14d464242c18dfa0054009831d06420b041698c7c9c9b00f471b4e4b8fbe3272724c43b0a8a3902723c5210a3a391621b84a31c6d087e10f827e85ef1f7c36342ef85ee0bbc1224e4384e203460688c7485e70bcc17f8244985b310463584d11859390620e8e3307e90c0663b830118f538fe5628ac710362b2271ec8c9083d05b60b68c769c77107471cce33085921164228c8c9c6f107471ac4311c67364c464486590ca237a2ccc599190938c6030824c866731ec1998c7e857f0afc63d4e2f8356054a716c2f318f5366e2528d9a9b7336e46454e2b883e1074237843b0a32189c642438d871a31f210cc2e5043138a6368869a90a3254c42847578eae322a1dbc3b718fd1d563aa8c8a9c4f1b443d8869c8eb71d6c6454e25858231ea711c6f90c790f2e1e58c7e82d705ac63b4cb1895632c21d9c3b318fd388617882fd04890e2e1c58c7c8fdb322c3f68c7e9c3f00e40064d6d8d0e1a2c35a466d805e19b421446bb80c209dc6b6426998fa09a46394115822a08ec08846b78d76190435b4e1d8026007404a4df38192030c0124d0185ca0b9c6a582188087010c031802485770be415d475d8c9219443aa47598eb2192c3ae4a9b896216cc2af4a958cc211dc6e043f5894610b2079c1a90336083410583f501e637cc63f421985ce0bb463d8c8b04323402292c2190a4a1c1415f41698bfe17dc0b44a8f8dfa1c921ccca9b151e2a7c1cc8a94951f0e6c1ce8a8e95372aa454d83a3152111f6205847d095a11b270dc187078e0cea70cc237047a09b270bc235047609b270ac219025a06041604e1382d231da2c3cc8518ee161c0b4480d9c2231b44068c649c23207c4038c68814706a406b8c75014628040548a30814702940518b6c9c1f06a406b8c751c1e28cc0548a029c1f028c0528b6e813b02746394e0d91660d62705c1a9038606dc63a8c7900ba03840564e0980be093a703c2e90e6d381614a8408876b0ed463f4e038056010402c4e018536)) (q (ReplayFast.packedGroup 6 0x19c639432f98fa0cbc63d433198fe0cc463d432998fe0ca463e40c9819231d21ebc3d718fd0f361e68c7e8187030c63a40c7818e31d22adcc8b0ab631da0b0c16118ed1d3e3a78c8a8aa332142a88c8a8e9b1d3464547438e86322a2b4c727027615a22c7c58f190916362c68c848aa732142a98c7682bf057c63b455f8ad61c9c2af45638e4e15ac09d85628ac304ec2b585608acf15ac09d87270acd0f661ec8c7e8e0f15ac38387fd0f291e363fe87270e0e1e323c9c7fd0e4e15ac3c948319062323241cc839191920fe41f8c8c8e8f1d1c645474b8e96322a3a0c74119151e2e2b587070e4e1ff43c5473f8e7e322a2c9c5931909165e2cb8c848b17162c6424ca998f632a4644471b8e3632223c4cc8d0f1232123bfcc850efe322a3bdcc8b0ef6323216dc2db19110b3664482cd18f51e16644878519191dde645877719110b861708c88806b00d4640427f871e09fa377c7fd09761bba142c0a1071e0a12140c0a105010a0e1c780a10505065e0cb8c788347068c639436d86da31f20d2c1a518f902260448c72905320a4646483b90763232415c82b19191ede64687b7190d1f3e3fe870706821f3a3dacc8d0f6a32223dccc890f72321a3e2cc870f8a32221b8c37118f91efe63e8c8d0f7e32223e4cc7d0f92321a1c0c38118f91f1e63e8c870f8e32223ddcc7d0f76321a1b7c36f18f9027e04f8c728137026c6394095812a31ca04cc09918e5327e6438c8119aa31ca370cc89191a321c3708c82825b04b463d412b825631da093c12718ed047e08f8c76825331dc0948c7a87070e0c63e41d183ae02841c781d08397075c09d80a1071e072a17ecc7705fa31ea182cc8b060a31da3becc850efa322a3c0cc8d0f0232223b9cc890ee6322a020c04118ed13e627c8c828b23164464245898b123212288c5111905112e642844b1901113e642844f19051136642844d1905112664284491901143e2878c82888f320c2238c808ea3321c6448cbb19151bfe37f8c8a8e071c0c63d47058e0a31ea37ecc890dfa31ea354c6a9190d1ba63fe869309761ba2378c7fd09761a4c37844fb89f6320a27fc4ff19051b7e64386df1905199e3338c888ce319c4644466b991219ac64346a78d4e321a332c665190d19ce3398c808cd319a4640448d8ea2322a04bc09718e506860d08c7c811f023c639433d990612346394337993e31ca048c09118e500b60168c72805f32040178c7280c731d40318c72850f0e3c050828685470a8c1a0833c80df0a8c1a0838f066d01b603780a100d909f663f827d18e932ae6558c88888b32042228c8288873214641844319011bae34984bb0dd51f2e3fe86930e0e1f2a3e6c7fd06821c1c34987cc8d231a44643468f8d1e321a668cc7d19a2321a204c7fd0682075c20443bb877631fa1bcc37918f90dee1bd8c7c86cb0d9463e44078ffa075c1c7840690832104646437786ee31f21b1c36318f90f0e1e18c7e88031ff41c783410801080e1018c78877b0ef463f436986d231f21ffc1d7071e0d041ff44038ffa075c1c78341080510163fe838f0682075c202437d86fa31f2103c20718f10fb663e8c7907da31fa1b3c36718f920d641a8c8c877f0efc63f48439086323241ec83d19190f061e08c7e841b083463c4211842231e2107c20f18f1084e1098c788417082c63c45218a42320a28bc5171905146628c8c82909f213c64647c1990e1f04646482f905e3232315cc8d0c56321241bc83719190fee6468c7907f631f236ecc8d0dba321a3b8cc8d19161dc464447bd991a321c3de8c888f073234642878319111e1e646878719091fa663f8c8d0fd2322a3bccc8d0ef23212660cc8d19f631fa1f7cc8d07de31f265accb5191932f66418c8718e632f464647ef991a33046414627991a32143138c8281b7036c63a45559916155464247e7991a1f9c6454557990a155c63b41c798fe071c63b41b998f206e463b41c598ee071463a455d98ee157464547eb98fe1fbc64541c998fe072463a461d98fe1fac646461b98f218746414619990a186463c41bd98f206f463a4617991a186c6414615991a185c642449b990a18546414411882201bc25d86930935159609d87270ad615923eac7fd0e0e0d0434987d48fa31ff434983410fa11f4e34983410e0e1f4a24fc41100de1a4c24f4499882201bc25d8498840b081463c40bd817a31d205cc0b918e907fe0ff8c78821f028403781d7021d045e0eb84bb0142045a08cc06f0976075c08c411583ae01bc25d80a10229044605084bb00de075c0884113814212ec037811299df028403784bb19dd14062808c8281f331e407c8c748217320c0858c7889fb13f464145158a2a320a289c5131905041e63c8c83020e31ca648cc751922320a081cc730206320a043c08718e502de05b8c7481f7320c07d8c7487b70f6c63f43e187c231fa0d3c06f0682075c0d3433b86820e3c19d433f871e0a8c19f433585460e3c1a0833486730e3c1a082a3067112de05084bb096d033e0678c748973028425c44b5814212ec25a40cb819631d2258c4bb096102fe05f8c74817702ec63a40c5818a31d2060c0c118e903360668c74895b31d42568c82895f320c2578c7481ab035463a42c3858631ea15ec2bd18f50f761ee8c7e81af035c63a4c939906324c63945958b2a321238cc7191911) (ReplayFast.packedGroup 6 0x2a5c586817f0d5216fc3e584630e42196a110c0a90b15058e39984b7157a084402880ff02c6050458382250091058e25b873304222c4c55e85e50152058c5888221009e10ac58784f7161a170c306890112a2224c0b9422181fe2c2c27e8e2a82c71ccc25b821116262af42f280a902c62c1c18582209c2b336442a42218b16162458b8b0b009e05e444b88c7120e1844306881b0b862c542868b0c81531ccc25b8b130032003c4c285770af215bc5858b171622014c346852308ae10842128de7157a084410680ff021a144c27e85d70d2a2c3c38c80a915fa04d46e38221160a087466a80490ffa33a415f87a10ca21f4c35a4de78bf215840af4733896e2c4c0f18abd0e6605bc2b7815f16211cce25b8b1303c62af40f78a9703ee27d405c80510e6613dc047850d161e043c58a82910d822bf2399c4b71626078c55e81ef152e05fc0fb89f5017200644c28de7161e13f46a385fd162a07340e885d702be05745888599160e1a5438c873310122c6c1e7879b16121f3c1bf8b05054a0aea399c77910521ccc58d4695962a2c3458c86950d6d379e25b8b1303c62af40fb89f5095602e2646c42b162112de70a8b11191a12dc28085111bcd12de7298c8d00a212dc00b800f022a045c14f8291162a2bf463d85f31caa0274727c5cb0c6216445858e1b1c9d39562e8808f0c622c342c884d3161531ee55e81af03b202a454b8b0f0ba217bc31a8c7a9ca7323470a8b1119ee02e40a18abc991b12dc4fa81eb03be2a5c55e85d10be6394c07286311919394e25b89f503d62a5c0ef8abd02fe17cc70a8b11002e003c729809901c233dc06580c9028e04ec5878afd160e0f543618b1a9ca714142798de79bce2c2a70ace1502b1393e2638b0e9c8f04540474e158bda12dc0b78cf702be2af40ef81d913ea2a5c2e886311c8d12de25b8e1519ee393c58885ed1c32393c728c1591621393e25b8e1519ee27d40a18547157a18a4646c0cb161e132464644b79c9e2c4425b85110c5215c45854e4f8bda05642918561096e33dc723c5011c5712ac58744b7896e38862528b0e9c2f14ac2b044b78bde12dc05d4e15802e003c4fa8e171c2a038c55e8099014a387658785ef1c37118425a4e1793ea005c007861b0c52385c58780a5157a07f454b809500ee2c342828b0b0ae22c440af8e198a46158270bc6290c5a18944fa8017001e261c27f84f309f22c545868099161601dc21d8a970852360c337869516321f546e34e15802e003c0fe820113ea038c04a4e0b8ade2942702c3550719380e2bb8a509c032c54324863f0fd21d0436a86d1162e1ad440d84f3162537ce14f81189bd320b441f8b1b0e562c5a6f3c42b161d378e1bf8a969adb23fc4684c8d8b222c2a645c03d0861322655e85ef03b231ec54b8b150ba220b441f863116362c5c0ac8abd19122c4263dc5ef14a22af40ec8a970ba218c463d8b0b09a631e45864c7b94a22af40ef89f50bde16342cb8c7b16222c5c58d8c8982861cac641c3031c2532062398b0d093217342ed820c98ff11cc6c14c7b8d9e078c58987fb0a021b4c35b8c7988c212c263bc1c3163631d61eb8d2e98e717b42af42c199120b0463d438f9c8e320a179cc8b05e631ea10fc38f043d0bbe63f82ef18f51ff663d8e2118ed149670a8c7a857731fc63b82bb18f503ce63c8c8d01e631ca1a0c52518f505a60b48c7683af1ff41a081d71c011d763ae8c8a88fb320c63a847d1901321e6b68c869bc331dc7058c7e9b970d0470d4dbd8ffa075c1a08e048cdb3204639866d190d1a4e34983411c3136e61a086931c2d36d67018c76953737cc63a404398ee31d40218c72951f32245478c7a8e4f3874639456b991a38ac64144bb8ad612ec3938a9a997331ec65c8c88997f31ec65f8c8a98fb32246dc8c8c833b31e4646819d18f934de69b8c7c9b5f31ec6458db518fd0cb663e832d18f536866458c7b1b9631f26cacc7b1bc232226b4cc7d18fe36f464542d198f6322c1688c7c8ddb31f463d8c890dda31fa6adcda118f10cae63f8c8718fa0cac645412398f632240918c7e87931ff42b584bb079104be0978c7a9aab15ac3fe84bb1b5d1c066458c7f0e0231ea6a6cc7d191237a46434d3598fa32246458de3191914fe29f8c88998b379c644450398f2331464140a183ae02842814d278ad6356a242cc81090a31ca692cc7b1a6a322a67dcd2519151f0e6468c7d190e1f0c63c4cc3998631ea66acd271901124e640849318e532ee63c8c731b2a31d2642cd55190120ce6b48c7c8feb31f46a68c7e8f1f1e3c63e46398ad6075c3fe84bb0c7107f60fe8c788403080463c41b798f231fc0db8c76838731dc63f81c318e906d663c8c77036a31d231ac7fd0976075c31a462f8ad61ff425d862e8c671ff40eb856b0c6518de0eb856b0ffa12ec31b41cf8ffa1c9c1c787f48277075c09d838f039d18c62b581d7097618c20eac13b071e02840ea41cd83ae04ec05081cc83a7075c09d838f0142074a311cc830c463232310cc850c42323230fcc850c3e320a104c20918f120b64198c8c8ff720b464647f38ffa0e3c39387f28fef0e3c39387fa8fe31ff41c787f68fcb1ff439387f0879f0f3c63f41bf98ee06fc63a41c198fe070463a47e3991a1f9463f479599161f8c646406580ca31ca035c06b18e901a60348c7480cf))) (q (q (ReplayFast.packedGroup 6 0x8161028db1096a11844a64c8994a232344fa8c890e9f2c342f484d10e9e2c2a644c2251911323626c84cd161a08945874c7b82b22c4c0548b0f14a2014425f84cd161a16744fa414398f62c340a18c8988421312264c4c9190310845854c7b828617a658784bf1626130c4fa84bd1616130458a868b00ae11642c84143815231ec58684751b06050c229874f13ea13642f44143961a2c4452880510092261c585842909aa134400989f51626080455e814302cd31ee528822508c22c4c2f784b092b329444ac8473161a31ec11284611626173424c4c7b93ea2c3c26484cd16162c4c228859092b32944028802d0336025404f82130412018c232895909522c3a4acc5f309691d3e5288051161a114c2c8853508e636c4016819b041a02742fe895888a72c340548b1108a62c5434a84d7162617bc2e7862f14a220e42b98b1688a702a458884530bde1d3a41dc15102d9114e0548b1108a61d3e7058b128a9f381458244538b962c44317883f162e15cc52840a98bea02a44fa854f08a631ec3a78b0d09b6136403b8475162a2c4c54b8d830ba218bc41d86b908ce12c263dc453005e02a42fa874f0132256e031895988d212d23a7c9590e9e2c2a4acc54f0bea02a44fa84df09c22c4c58a8d5511df20fc58b857b14a11d3e21084538a9e10fc585845188a2090c229454f8e9e02a44fa84d90a9d02a6054805114a11d3e0ac8b128a9f2c341128a50815329442a78b130e9e02a458684d11616015c69385888a9f153c10285f500ae163422c8d2708a6108411e86950b9e18bc3fd8427163623bc25a8113129b11a404e48ef962a030435f8afc911f06d40688883803a059a3cbc143023d1d3e5898b1509ae2c3427189f5015229422f4c5911625167626e84c500ae2c3c2f48b1309962c54345859d0b111cce47f891c8bd3137426280570b1a114c21045db810e119424c459d88b61082262cb0f16161314589842b1622153e585843d02b1137671580fe89a72c2c6468b0e898f1b3c3f7869f096f2454231c9530513242431e42258c0202a44fa81f70426118426f8b0b0842176c24c819a815313dc23084a30c02089425a80a8844b01242fa85fd16222af40a181d9823e059a0b1cb0b162611bc0248985130e14244fa81f7042606340cd8421026604c401480250832016c663415d8a46157a08accf7008a0c22054c0511b6202a45858b0f08c202fc640842081532c4c2628c79161d0246014853480a302444fa805100ae2c2c0548b1303c613442628abd161a2c3c05f85fd1c3502a604889f500a2015c585815d162a02a408a84c71c390576024809113ea014402b8b0b02c62c3c25e8b0d0b9a04440ae4163812227d40288057161608bc11d80490bde07642e581110c6a05642c9882d10762c4458b8b1b163237a42f4830f0cfe1e5c3b6894d12b625643f082851a5d02460248985130e07ac0fb80e501ce2a5c58980630ba204442c88b0b09aa2c3404881310049014602881631626078c0f78abd152e02fc58784bf09962c3458a8df3011d058e0288985130e045414f811902c62c340ec8b0f097a2c2c2c8816f0443047c016804283b304542f780bf01822af457e81d9152e174431a8c89105a0e8c58d4163809217340478111152e16440ec8b0b157a02fc587815d8856394208ac049162a02a42e681110b222c2c2638b0f017e118455e81d9152e023c24c8534822305bc318811f0bda17cc0b340a9962a2c3434a84c109a6173c5878b0b0bde0442028c115022e0a7c1488b1515fa01445898c7b0be602a4586869509a6173c58581118c621642054c5f31c9d01460f784d7152e023c5864049896e2c4c05480511616014c02481f703c607bc4fa8abd152e02e40888117011e0a7c58684d71629028622a868b162901260508049015233dc25384b3161d042e2ca8b0a814301445858053015212dc589857908b21a3458b404980a22c2c11080511616014c05484b7044a0284108804901763882050c22500a22c2c02980a9096e2c4c0508b0f099a27d402480b88143014c02480ca80a302a425b8b1309be134426284dd13ea2c345878b1500a20a7c05d846119de0284047820d0bfa12d2064c7af0e2d02a625b8b130e6602a40b180c902be05740dc81b716222c1c2ef830b02162c2c0278179111e225c4ad88c711de241c308860d0b3a17142a78b190fb62c6c3cd81ce8217058c064815d160e0c2c0af8b1101521ccc25b8b1302ea177c447889712b6231c47789070c1a16742a7872f0b2a2c5a064c16301521ccc25b8b1302162c2c23180ff019603244fa8b0f15fa012c14485e11106231c483860d0b862c3436085071629118e054810b1616113c024822504432c1c0a38589162104f642a800c8217058c39984b7027a2c442a6814708562c1c5878225019617f4024810b042605fc0ea82fb078e2c241918dc6827b088409e4289819203b41448afc827b10dc0b180a90e6612dc5898037002e003c58b8599061e19fc2a185f90a4615a4231859b0bc6178458d8b0f0ea6032c583813d0e42206c58a84f51a8e2c344fa809900e6017421a874d9c2a0032390c5e50c25118e33f830f08c618442f2c76d120225444a744638a4617e4187804f103620444028b1516322c6c3cd874d0e9e118c306890112a2224c0bd44638baa26144c385c70b86) (ReplayFast.packedGroup 6 0x20bc34a846f10622c4c3b087d702162c3c02884370a3e03742158b110bee1d0c0ae87830dea294426e873503de251c54b8929011e21ac04040eb8c1e17a42698b1301d62c2c528857702162c3c58d85eb00a2162c58b884d109219fc18787ef0f561b6c30c865f122a246c4a98929121222e42a7863d0b9a1c242e38b0506c2378a36dc4d3162603ac5858a510aee14da307c0eb070517a658d84d31626201458b80eb161629442bb858a8aeb371c10945678b56159a114c8a5049903ae028810b161e2c6c35e8b150aea1fbc2698b130a0e2c342e1851313ea17ac52881f70c1e08444818931110217a43ef86db162e15e418784430b9a11dc255822901d51b6e02887ef106e2c644fa8a5103ee014428187708aeb01440858b0f16361af458a851313ea134c58987dd0aea08442f4c4ab037514560b18a508a17060419d44d382162c3c58d805109a6143c35e8b1489a7014426986271636042c5878b0b0d7a23bc58a44d380a2134c58a850f0a1605641c1450b80a2134c58a850b0a2a027c2e8850f161627d458d810b161e1f641c185ed0c6607f45288abd009215ec05280d3162e0074291874b0ac2059204fc9f5013e2c32269cb1b02161af458743838216134a185c1a10135042e085830b162a01441c185e9162618a427985010bde05642c9869513ea2c445288b170092077c4018abd16361e6c3f883d5160e051c36d83cf02d61c8c5848129054a2c1236dc10b06162c541c185e91626164c58b88031636014428089f50c5229440ef8abd0bde07ac54b84f30d2a1e6c3f883d5160e172c0ac87630f9e0dc41bf8b09160a38043ad82a51ad517a6085830b162a206c40a8809162e2c6458d87190bd21b6c189878d0e891b6e1c1810b06162c5440d8b1714a201242c58b11160e051c33ec11f02d517a61c1810b06162c5440d8b17102a2c644048b1b0f3617ec3f2877c870719f458b83830bd22c4a1c1c67d162e042c1858051130e13cc2f784f90b9618cc34a8b0b0706148c588857114a1027e54b80770137026c008809e87071c642a08c9b0cd2360c38387cb0faa0c5c3d08dc7070519f633e8a508d3306d40b64611922618f2085c30b162a0144528810b162e19f43138b13109a17ec34c8b0b009e1b6c27b846113ea07dc30846db94a2042c58b867d00a2189c34c85990a462c2c185884d0bf61f5c5898b0d0a42170c36d81e303de2af454b80bf02fe07440e68c768db7013c028862716260c3c58a867b0e42166c4808951112615a40b8469980a229440858b170cfa189c589830b162a19ec27884fd08862c344fa828b03ee012c2cd89031262220449780ef08ee1b6a33ec0510af215ec58984f91615042e1858051021617a458984f310721a522f4ca51061601444c289870c0215dc2b78b0b02c62c4427e86950bea148c2ea89f50e32157c2a081f70e7e1d1c21282110426196c0bf84670f3e16fa085c5e90215184e4a888928bd301443138b1314a20c2c58a804f0bd213dc23089f503ee08442fe86118cfa166e309859b0c2119f614589031262220425c80ec8bd32c5433e87790f061bd4028862716261d8458686950b861eac4148b1b0bc6182c480895111c2110420985e58e1a114e23189328617128c0288d4709ea13ec27f89f5161a2c2c589845306161fbc417883716362c6434c8a5103ee15dc10887830ef21bd43ef863d036e242c4aa854d11ae176a185c45300a213d458684ff1626170c6a389f509f62c2c0268e030bca17ec58989f500a229440fb82110bd22c1c39687431622177c185876b8c1a1d3e44b88c7120d1cb63fc8c75037517a61ea87f90e890c2e0a3830b02f1179602884fb161613fc58984531c06351c4fa8b1b0fba29440fb8211036e06ec2c58b11028e2c1c1e88d2e8aeb07dc528445380a213ec5858b1709fe2c4c2ba84530b3117362f2860a88a72c5c22985cd0a86128c3a785da8b9b014427f8b1309f62c2c2ba8d470ab217343b185e90e5a2c1a3a7c45300a213fc36784a311aa23644a98945122a249430c87298fae1b1230ccb1716261b3c0288b1b100a1fbc424865f0b3b1eac34e454f8ec61bd46c487ee88a7014427d8b0b162e19fc27f8b130aea13d458685c31a8e1b3c25184530bea153c2ce85e90e5a2c1c2e685230ad117a602887ef0a8613fc27a8b0d1a8e1b3c2518b1b0d8a20ac4928b19128a1a6446c890d0c7a1ca458385cd0bb700f421a45cd962627d40b08a5103ee08422cec5430ab21dac01e894f086a254446c8901128a182c49285e30d89153e2a1880510222c6c58c879b0fca1564264c03d086a131646c8945124a1b12229c05109fe2c4c27d8b0b162e15d42cc422588c212620a1c0bb016e0092054cb190a9e2a5a050c02f0085022e0078017012901460a18959044a028458985cd02863884230849901522c445288051009226144c382010bb6022c55e8797004908960a1822508722c2a112cb0d0bd2028458984530b2102865288c8d13ea1d3c5288c8d13ea050c1128b0f098a132c02b80a0840b1a2c22a41438286294402884c913ea18641028b110152167230cc143161a114c2f444c989922c342618453161d13261028b110152132458742058ae232020a1c143005e29440288c7b1622322458985910c561864585842b161e08144fa84d509c22c3458a86e919a5)) (q (ReplayFast.packedGroup 6 0x9ac04b4eaf847608f422b4ead85ca0c0c3ee83e7063e0e9a755c6f90ece1f642a2873519c610b2754c31f05ce0aba753c02d125e025a752c3030eb122c667b81bf024e059a432c8b110ca10c2750c7d90cc21b447118e5b9cb61b1200ac4510816005402a8ea108b13a8e68889149d431a1c33a865a9d3f12c42dc87f09d3b08ec6934e9b85ca1ce225dc5f50975317636a860318b93a660e18164911f33dc715888f0772084274bc7bd10893a561348c749d2714dc2288d0e9d23018413b8251049a0c8c747c25306153a363308e2291df00a4477428992a61bd41444e8b8fbe18f472d8c9c9d13066c1054e8790e602d2742c2e502d5329e0e18ca68fc71a3c38183330f6e1f8c3d4493f92a624fa741c86d01053a0623188c89bb337644934e7f925a22941254e7d961e0c8c5864e7b9a622c3a73cc6d51cef1f643624e7587da0f72739c01d01a139c61388e6f8d92017c12c8229845224b2736c3ef1b3139ae4a680989cd309dc1264e678646399644f88ab0569398e660884c9cc333041084e5f8522084272ec8a912aa248c64e4e5b924a24364a2890c90f721ec4628e59925a327272bc9471252249c64e4991805a37a2417c275064a20bc4c84e5584a60e2a434c95510d1394e1928b0d114d394633084169c03352c6e38e009c9f04a437e8dcd114e0c7419082d31c4938ae0db8e129c43373437e8ca8816703940594e1f84b201fa70ec0e51c3706ac0564e158f8e1aca705c199034616fa702c2c50e29380e0168d4b034238066bc8138923714c448d4df39b9a0ccc38182c29bd3068409c4de3825205aa6d9c11f027136264398d1f015e06a40d5862b129f066c4a74d2f8f7e0fec4274d2d849a226c34e45158a2a1bba68ec05f04ea058c6f286ca98ef1bec3eb87dd18ed34464a98920991b094c04a452f8a5e149c2df4c8985261bba38fc71f027132064aa889d157931ee49588ed91fe23b263bc7710ea931d63e386b692b300b44ac48ef823a23ba58dc6f7058e347258bc05b1b6525666e68d4b1986016c13980b510e6255444e88a7063a0c844ac4b138dee0acc15b82c5058e0c741f6838696230fb46e38208961f017c6964b0d913e22ac15b48f9845608e418340238046048437f88f890ef0b1c43b432b8fda0caa585c06301312c1e3ee83a684cb097c1328244960b371c09c4abd864a229a43bc65f0dee0c7c3d9887705612a5e02f816294d3172c3184a618f561ada489c02d122529466d8819b0376082a4fac7ad1c51261e13c86d50fba1b2a4c2c02d198525666bc8e24905f20bc4c4426385ba098c10e49518f5e1c524a7c0dd01ca082a4a6c26104ce0912497c1990346246e29485be92270684134809c92131b5430484ec919b25144668416920706ec10848ef80ba387a470c1c302d9233e13483889173217405648a780c209cc1284893928a2332428c40714d120e613b86cc905f1e9419f41858bfa03140c281d090531814016803308e6039c652879f89ce1e7c46547f7922e1e7e4aa88e88f2f0fb40dd820c8edf344c05a476d80aa116c019474f8342025a396c3ed04251c8e18e872184ee0942384c00d10a2232236dcca300ba038c4658d1101591a5669888c88cff0a74377467b8e26229c49946198d9e1b22307c2530495182e0c383388bd7190c6ae45e9858e085417189988bcf181453045e190ee0aca2e6c6fb0ee21d6a2e2ccb50d61170608d811d02d50ca619485be8ad324a4467454f833e026a28ac29f0526034226ec66b0d61134e2f784c78b9618ba232c1870b7d110610d82e2870717542a041798ef21fa43ac417799820f7a0b1c275064a0942074c547007a10ba054ccf71106325a04fc68f0fe101460da8210809303a40758a5102c617dc02480510ab205642c58b13162e204458c879b0fc90146585852301d617dc2bd80508093058c29180eb0bee29442c48049162615e4028cb170abe1d0a024c1630b1202a429180eb0bee294402480e902162c3c0288985130e18cc282850f0a221a544fa809f0f3607f455e811f0266065c052802500d616fa0b1ca5101d203ac0288b110706058c2b7857316262c5c2f885cb0c66141428785110d2a027c3cd87190f9e371a0b1ca51070610dc0858b0f1622179c07480510b2a16440b18b1716262c3440d830f0b862c5428989f503ee012c306874f02f102a607480eb0b96175c2ea8b13163202a44088b170e861e2c38f40e981d603a43fd882916262c5c0bb857914a105de02880eb01d220ac3fd810b02ee145c4148b1714a20c3c58a867b088224044a8894f0eda01243cd858916221cbc2a68b07023e059c2ff87f707a905de07580e910522c5c528830f10562c5433d8441120225444a7876d11261fec0288163086e013c2cc85f70a4615a40bb444194a201240858b0f01d603a43fd8b130bc21e6c0288985130e166c30581e303de17042e18abd152e2c340bf85ff026614a4098802508ca16fa074ca5100a213743138b1302162c3c2f08b190b8a182c4818931110224044a8894f11c2134c42787ef162e0c3c07484370cfe013c3b7876d08821bd432f84ab098e11bc23b8c910a3103a6589810b161e014458581630886144c5868477095627d40fb804b01d113762698b1700a229442bd857916162c4c282850f0d29134e0758051105e20c434a851501d6) (ReplayFast.packedGroup 6 0x1682440c9311101238e4ab88e49133255c44c463d921e18f242fc9110c79168647e85a088bf238c22f400d90be003242cc85900193b06129826900be09324a7c0e3129d3ab67568300911f070c4474c9b8816326a6c0c43d1b013aa6765884e884f109c1344b17962e018a054c1b50151331666282de9aaf00f46ab4e118dfa3b0268dc7d91a3537fe08e8ea884c700c413145e98bd237324c3c4a9130d27d632f89f498ef1f7c63b482f905e373215dc1290575207640e8e109a1337fc1934ca5887e3292198c03b1a1104b60968330858737341614ce99b9a33a215ecdcd05790afe6e682be88fb01ac23e466d881619b2160c325058110a620584288feb37343fa421d842a0872113c217044d11b6206846c9c4b37347124ed591be22340ad4ed39b9a389415f831d05ca0e9a768c7a5039d3b3e37c8d99108a0fbc3b082e90e713b3636788449aaf04741758d569b8b095c0308dc49d972ff45fb881b18013b261f383a680cb16fc0328eb0846b09ac11a845699bb33741274ec78bea17ec3aa480b8fae202c4064ec581c201f2761c06900493b061698de29b2b08ec6ca4ebf8df6353275dc23f0482115275ac2591c11028620580a09d4b1f6c39b48d5836a0762429c43110a623523e2c7b90f8a16fa74ec29704d53a560948e8d99ee0be474c4e778cb200926cac23d08a921ae494886a9a33063c0738080997711bc20c4cb788a214da654cdd708352bfe2ac8758913b06c468c44fb8da239da00ac437002a32c427d88d712aa227437e8d4b1b9a0b5c712890b863a23be030872091b706ac0aa48d98ece1f6439d44fb89f6343a42ac7e91d4913ee00a84b309e213f421b8cb111ae255444e84fb11aa254c4648caf1d2119c604b809b00b6094c73444fb886e005465888d712aa227425984fb09e2234433885f50972119c26e8b0f0f8d19c600a84b309e213ec21b8cb111ae255442a889d11a223bc08f85370ce21bec46c894510ea00ec55e84a306063784485816d0d1a236a485c4a3060637843ad816d0cea236e029845691a3018474a87b586461c82399c6d10d8919c66878437002a32c446b89551216227425984fb09e213e42518e8d0a6e3aac3de86b704a601846e288d0884f094c6e241218df21534175873c802b14dc00a84f10047114421040158046005429b87b50dfa373425184370ce2150c2fa842d11ae255444e81210e66102c70c8301025233dc15f82c305a60c742138043004a096c02d824e8e67128c21b8543085a23544a988c908a23abc75b8661195e13e427e84fb196e1dc437e8d950e9e32ec3a982fb07fe21321afcdcd057e0b0c162831d06bd19c66878023002a14dc21b845109fa12bc25687330a6e114425684af09f613e40118eb71d5e005409087710f6a21143f486fd05ae3654296853d0e4a0c0417f8da10d0e19c42a3824504fe36e412b827515fd048601185370f6a128c21b8545085a235446b895312aa232444e8d0f086e114465784fd0e9e1bf43308d4b1b9a0b5c712831d1bae3922011cd0f002a14dc22884f109fa13ec25784ad0241005601187b50dfa14dc46d8015095e37342918561060232a262ec12902c9008e0118d0e87033734180812919ee3aec0b640238f6a1bf429b88db002a13ec27e84f109f20e0429b87b50dfa236c00a84ad095e13ec27e84f11d6e3abc37e8d9500460c0417d87c70f72151c3ee83e708021fc45f840159b9a11442058c5d0bea12c42d9846708d2158400a812919ee009262ece9d09a631742a383011d693a763458e9d0ddd236e29b87b5094610dc3b387d90a8a10b446d8929128e1cec1728e209d6b04a4749ccf702d50cc66e683309cdb0bec0bc4ca799ee329a72dce5b0c79388e37e866b0f7a0b5c3924de38cd61f1c2ca872490c7218c006491792aa245a6a2c037007a0c046f149218252248268dc7d70fba336617d875894f31a2c53c433185f60cc41614c67837e05b261ec925121b243431e4a798dde08ec22a492199ee059a468c6f90a8a04dc21688db1252251c46887610e6a1f5c3ef8e6c91a3211442787d707de0ba468d48a999b222a23daca790a6e3a4c25684af09f613f427884371a1e048449087338f561ed43df873300c614b475847338cc232bc23b825b11a21ccc350492194f210dc25185371d2613c427e84fb095e12b40908d0f0cc204dc3b884f9108a1f5c3ca852d0a7a16fc0348eb1195e00a44648e411c6e254c2a38037124206fc61cce430d9904de2a28e231a8a10b2090cd0f1d5e19ac3de86b10d6e194432986550d1e14b429e85bf024204da53cc5371d2613ec27e84f109f23ad41c0c6d1094610dc6878eb70cc20e0461e87b10e9e00a423b8e3b187215bc53c474f80c600b43a743818f563afc031802d1616025c63383809d7f1984657847711a21ccc34d4c67805a2c2c65d8dbd0c0e0fac5f94c3d987a319c23b86071d7b00b465d4ebb818a009275cc03d0e9a03a275bc23f0482115a75ac437094614dc7558e93095a12bc27d84fd09e2343c296853d1d5e008c3dc87c70b7e04840348eb11d6a33dc0df80d102ca087c1814eb5894603a4759c8d712aa22745874eb1805a382c04b40239a1e3abc29e852d0cd61bec35886b70c92194c32a868f004616fc09bc069026e1a3422b805300aa009209bc66b1a9a1c9409a82e1026e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd40bb86631dd218a42478a5104261ecc57482950801176603181770cc600b46a58dcd12c6010c67b8e031372324406a80d304e2070c2ec87b31e36164c31387630f9a278a78dc51f0a321b3c237869b1d460bda2ecc5d9047208b413f496392c6380a631c9190d3d258e0bb86630dea3ba4648854d005a258c247893b1616146428d87630f5e05642c986ab18c53ba625284391dd13c662b48939112624643d98cad0e293a4e6a583010ab23a4a78bcd6b1a960b2c71682be9e2b105c71984329e2711bc6d445cf8f42173c3e74f11863a025412983589a3f12ac21c8d1f1e1f35d465844658872129c2324f0d8f9e2b6a5eac3eb0872129c0728bd503ae287a785c8a111dd3c2613b8d3d00c221cc0554f07921a227c1264f059a7a2502781c471087e36a24dcc4a5087226e26f3c06301a5312e21d86d3094a11c43028cf0982f09c40d480d6980f338c21947d58faa10d259cc6f50a9a2bbe6bf843492c71ecc37a854d15d21d8c36887d907d61cd441188e512c52ba63138a818a32147c23786cf096e1a6a49dc7ef0c4e145a2ecc48f19222c2c28c851b04a6189c35586df0ec61ebc3c685d88fab237449d47cd8faa16a43e645d987d62ce46de8c00890b189c28f446588e2301c3d98c1b0bb2125c2dc87d282ef102c0bb8037130a00ec031433184ae1a720bbce031a1e3bf40bb84ab0a6a00b4198848b0852190c5408641090a18fc295853b15de2ba41808d251aba05a43d284651c252ba63d9854718961f4c2d785bd1b5e07540d88ae895df343c77e8177095614d40168331091610a43218a810a5614ec2a1843511ae340c577890b8602242c6924aef8f660bcc2b087d30bda17e428c8aef0356041a540c65f0dea15143b2843511ae338446589470e1a369c3d987df0fe90cc629a81771dfa0cc46b9892504ee366a179c5af0b6a15820bbcefd081600b46a58dcd00c602844c2803f0a6a2a046b5852b02ee32442458099012e10a428d8299026a19a433982f282ef151c21e86d3094a03a46098c171ae615846f386e9124a1f9c2f68ae11b46366c60a83a304e2181417d81769503352c6e680a10a6a151c2058063130a011401f8d0f1dfa197c01686f50eca3c04648848b01323af404b84290a3605bc09a852b0c860a6415f8565190a0c4c5404f01887a3bfe2528edc9dfb334c33642f385e60afa67ec6f7058e33f266accd31226335467e4efb8cc63be637a8e8a9dd732c4218842d007a39162a181b51c25386e2ac83011c25250e02e80e11c3513c62788943007600a400a86631c893b6e01e85591a89250e4a1843709463b6c77c88d7085a3bac2184ef992863b6c2788ef79a06357e6b58d4b00be3bb46b48d7904ea357c7124eed80be09547764edb92860054331843709461bd47748eda9deb224c20e4ee38dee0b1c7714e499d02328a720ce81195d321e08e82eb056525164598356925f150c21649279dce375a278c927128600b4497845109e213f400a84370946251472080010862235c68188b51c92321c779c1a10ce13926016806316161d3c04b82530f6625ea717c16f1c5d0d066a586630dea15143b2843111ae338446589470e26343416282e502720d042eb8540924f24bc2288927128600b427884fd086e128c7248e410002000c21888d71a063bbc5858ef19dce23ba777c2531ddb3b9c1274e419286005433184370946390471b8eeb8a863512724c92f002a198c21b84a30dea39240008edc9b6f1bdc6db4ee9807a3b72735c7ab1b31249e0d08269124d33762a382eb1a1924be4a289431c0624bc18085590cfa33dc64389431a9625146b5892f06020afc16585590cfa011c67b8053002e00b425984fd09e211347354c87802a1ecc0168437096632c427e84f111ae095c68188b50ce225ee6a58d6b031a25ec0cd492f925e00f421b84a3190e13f427c80611dae32c413b88df1ab202d2643c4b3125d255602b8116925f00f44a18e031a9625146b5802d002a10dc251806312aa13f4278844f089a12bc256809701323af40c682530862235c68188b5125e1ecc4bdc35f120a0f9417d492f84a6352c133826105e602146f9892e92ab018c4a18e031a9637340168015190e1ecc4aa418787fe0f940d6899f12f6061c09d4c87990e11bc01e80150cc610dc2518852990f250c6a58dcd005a33746434ec79d8e12c2643cc871616194c0a14cdd807a250c7018945002a198c21b84a304a63b9c66e80031c6d3b9e18e83211dcb0bec6924ee38f5e1c3a770c19b0135250e00a86f712853b7e31e88ac90cb047401e886505693b766bf84309db73a2c74a4ed99afe176a4abc7df12ad227601d854d11392556647895511ba247276bc1a903563a22765cd4b1be6246a643cc87161603c422a4d6d8b12059a4abc2ed0e7925562598437094610c42168037007a150c012816712a710340e284b0928b005437a89438cc610dc25189359a7a217c46b8d6d086224c6000841c92530ba458d492789fa13c404d49119962243e46b8d0311dd24161ae8361063a0b1471248ff88e61062462c31d114e0c9a461c8c5118522ee46288ba801b23fc00648dd91fe237231ec9290c7923f6494892690b3251442c48f5928a23d2472c945128504f64aa813c9197255449a48c792aa232a45ac9551169117e4a9845e912f231c44b45a1920a) (ReplayFast.packedGroup 6 0x5dc498854d007a198c68449318cc61bd4498862901fe270c0c6820b167206ea4e1c51908de198c01486f51385346e6ba89189387017c12a89c299e7118c43349318cc61bd477448fb8dea05dc49885450eca33cc0198cf3031e09545698d83150210a4302843d01ce11bc2be808110de23ea679c18f0052198c21d8a7703a61c4c386841d06a6232446988c71b2621bc47984330afa001c0fb807c926324c40bb818f0a6a00a468d854319e60384741805d06420954139807d1a660922741c0e10076198c37a82f91c2606a478446db8076129c21c86da9b1f2ce47464d759126107a68dc66319e600ec684c6f515df12ac5774cf382ee1bd46a589311d1a14d43318b3897ab189c3f7851e967332844abc8a50c2124c60bb86f5007a15344ab876502de29dc019893115022b4e32f87b30bc92a066c18489085124c621e89311b0129de01486630876107449b858092af15340bb818f0dea14d401486631dd2255c53b8d3d0ec61f644a0873492af1bd429a866302ee1ecc4ab4a779276017c12a846f13873a0c42f495788ee12da46dc4351aea02b20c3c0290a9a00f437a843311ae3384463894719e6061a1c1cf0512ad061e3318caf1946106c237893a82ef380c0c382d7005a352c28181870a6e05dc21d8e2105ca0e0c18082fb0a8e00f40b781ad0866363c0aa4503833604e21c1c1870a6e05dc21d8d4b0dfa0b5c712831d1c420b942a28383007610cc46f888d1186123417c83e5035e09cc1d2448d82de236a1c1c1870a6e15140bb843b0a5a38840168d4b1b9a018c1c1804319ee0be417889bd07ca05844d280db051e0ffa1c1c16f0aca29ca0c3c1871c05075e21d8547007a10cc46b8d03118e358420e4187830e05dc331843b03ae0e0c3d983410a0610ec0168d4b1b9a3af4021846f0a8e00f478a438383ae066c0c38177087600b41c182771962123446b848f020e340c338438382ee198c0318ebd08de123c4dc856b006e26120ebc18702ee10ec0eb87b30706140e2558c1b0baa15042da87d283af061c0bb843b03ae140c65888d71a063bc2281c1d71ad6061c0bb802d1a96373403183830f5e140c1808043057e26e409a848f12c7324404b4503830e05dc21d81d70cc6151c01e8f1512c611bc6488502904f0c046ae438388760d040168d4b1b9a010c0b7854714ee29cc2ea85230a810d0620783831385075e0bb81870a8a209c3b286f50cc600b421d834103a6075c4acc7b30e19209e37a86631a9635e44138d3d19d225041728d0c926323c4442cd930865209e33186f50c22229423188c91a7a25041938d090fbe3a2c20e842b1b4d0d0621d84ab00760d020ebc1870eca1bd40bb8663005a352c21d854503a61c343d781d71922123c281c7ef0a35075e6e689b91dd2010a0e9c9331272364c2b489310865061e0bb8663005a061c2818f1703ae066c70181d308ca1ecc08386290426147c54083e3053a100444241d384ee074c246c4ab0076198c21c856b196238dc23788d711be000c6818d590ce2037405741d7830e140c25581d705a235a418082ff04f2209a0ebc1d7030e140c2558f1702ee198c23287b3091a1f341f58beb08062212246c4ab00763c5c6b585290a622a04084848d04f206bc1f283ff13522d5c5698959050a072c023448d8ef235ac17d848d0fd2120403387570c9211b2540c627095614a429885190a3e11bc24086cf0d36123448a82791a221b220ebc1870a0612ac13b81d705a235a418082ff104f06bc0e582871585075e0c382770a0612ac78b85290a6205dc540848f12761ebc1f5882703ae2fac3e785af0b721e6c6d787dd17d9209e28c851b0c0205642c986cf1a361b2c413896591fa2592540c03b17aa347c3bc81ab035e17662ac885483a7123c08386290a31072e0e985b10395140e0bb86630dea176459c81070c521464247850315012ce659c8e029db711bc20f4b399a9605dc3318531030e2ce476d4ba985960b541224b398dea00ec2558b3917521f7c13c8c3d0d992ea63d986f505f237cc3e9863d175224e469e870d11ae1cbc21a4edb8bb21bd40bb8663091e24ec3b187d91c061ebc1f5870d1196258441188250d9e2ba63008516896f12dc6d645d9830e05dc37a85d890a709dc12980611e0d17662548663007610e476e418782ee198c0168d4b00c6176476d81871b623af40cd846f1c0604e404a82d50ad618a42478213052a09b22b5c4a50872214a0c3ce0302ee198c2ec8edb1d26258c6488f1700c6061c3d9856b07d61f3444281ad0fba100c56d8c050bfe04ec4f1c5bd0fe122166b58d4b05f6349415f831d058a095c71386a786b222ec48f456b9db614a42988177005a1de4313851f0a321b3c23784810d36245448c891f110a224c45d856b000a12340d683e50b32150c0ad82e51a02349416281351e21123617d81790aaa36ba0c3c1770cc6176476d8e9312c6324478b80630a5214c40168dcd091e24ec58580970a32146c3d783eb1b7a1a8c130813502b2164c24d86ab0d4e2e1c2368ee71a3636bc0c3848d1809258e6b5806302ee00b46a584a5087226e42188e37130a235c0018d03118e105c237847112263bbc585809d017204d457082bf035a0bea2ecc06302ee00b46a58dcd0bb2258c02189b9192d258e6a5802d0bb2066c09c82cb1b62018c04a8e031d7a)) (q (ReplayFast.packedGroup 6 0x1d2c3a487450a8e31dc6114187819235e40bb8d4b030e221417f8545165b1bd432f8d3d121a250444f8d0d143e0b9467442ff82ee061c4428d4b019235e46b582d10602389401e8547143e227c6b98d0505fd2aae32f87690f5a1c3217fc1770192061c6a58d791ad6389450f8d03117a227c6b98259110a0b44180854705ca0bfc6b48f17155623245568033122a197c2ed827509562c8459686bd0d3e11bc214853b0a56190423e8da10c2e145c28c86e701f63212596cd4b1af2389418e83af1da606a40d683e31b8e18b407f820e9643197c3d686d10d392ab621d8cae955734c449f8a1f19d238941728d6b14ef15146864a1f863a3ad2442c535110a1bd40c3807f02ed23ee463841e80ff197c23188671192245403f4885830e03246bc81771a9635ac712831d00be0964127889f114634c4449886d122a14d403fc25900be197c01484771a122a5403f86a10d9e03743d68484830f03240bb818705a20c0401e8a1f0a8e22140198a81087a23ec6af4a1f8a6a03240c38663143e29da02cc02b01f600fc02c4a7782ee352c6bc8d6b1c4a0c74168830105ca35a46af82751a0622f453b8779196a189c3f78b1f0ea6211253bc7dd04de0e9c1d78dc70c520f8c0d4820c943f05dc21c8ca3127723246988d5e830f061c29a8033150210f42a280c908ca1e3c3ef84a51b4e354c7254525894a3a2a232cd37007a3bc20c3c0c902ee352c0148663030e15143b28ee9087629dc20e816f11921e3c49f87df1b4d061e33186f50192061c23287630f1e1f6c74584ab1a7a33dc4a085248f1f0be43c745258e6a1cdc2a182e50cf9119633181770052119449d846f083e198c37a8e8088cb198c37a842b887239221c1c3e30749061e33186f5019234dc2a681870ec63c1439c4359835a0fa41d6426f835a0fa41d4418782ee032469b81870872153402f866300521bd449d8cb50fde2f5423780dd04de194432186b304a633cc03f426f8cc61bd41c187f48193149406481771a1e35ac16b85370876388418085471a96389418e803d143d032629280c9060209bc1ac865f02ee096c3d98d4b1ad60afc1628eed113e34c46fb88b3122a0d7c6d6869d031e11bc23a86cf0a2e18b43b4871686b309bc6a585251ad6032418082bf06b200cc540843d026a14940bb8d5f094a227c5558d73031e3baa1acc26f0a4a05dc014866308762ab420e426f9a9614946b580c906020afc16a81771d260d6429a825b0f6615642328b1f0f9a09bc5908b2f08562cb21acc5350a4a032418085591c2606a474981770052198c36d83588cf317543e743598ab22c7c3d781771a9635ac18082bf058a349418e82551dda34c433c88b3031e0d641f38e2a99cf18a428f4cc7835206c407f8210978b11fc2364b1f8ef2189c2cc4af1836202aa064c03d0a4a3c5c0bb805f1dce09540648547110a00cc58f843d15021ecc32f8eed113e228c698888910da22cc48a8dad0d3a11bc36784290a2e146c29586690ce603741378bc5198e063c316861b01fe08043b487070ac206c45784cc780fa0d746cf83e70c592f1629d87b30a8e35ac6a582fb1be60d7c3e9818f165e186c70b4b1f807a03242a381770a4a3bb447dc89f1ae610ca442c0290cc610ec44240c98a6a14940bb866301921ecc23b889b9b5a226c77640c98cc605dc01480c904aa149477388fb010a2b4e77a889e955b23246988eec91f723ec0c786630052095421c80850c52227c45188931a523b6c01e851901fe06c42558d20910b2214498c8c9083923ee331802904aa017c498843911f524c612a805f010a228c698886d1166020c237893b0f5e0f9c1ae48fb805211cc6638ca2819314d40bb85251dda34c448a866301921ecc23b8dac819305dc33185251dda227c4498d09005237dc6b98d4b1ad60bec15f82c50cf206340c786290d0623ec2a180c90b3123ee25585da8d0718a40dd80ff04150326331876101921de233cc25500be228c698886d1166020c1af846f0f5e24ea292c8fb1a1e05dc49885370876151471082f91a960b5c37e8e2500be095456886791992149233ccd0f0876063409c852d001e157c0b38b8d1b960d543d08c208a4b23ec3358d4b05ae1bf47128e2112620be45688d0f0a6e10ec2a282fd1b9a14b42af89bd155a149419d87a70f42196c54786830cf12b462d785b1067524c66a588fb05ae1bf4712831d02ee343c01e854d126210ec50fc43311ae340c02f8ce6926314dc47dc6f512621d9456988fb163e352c0bb89310a8a3ba40198a8115a2095450f4ad19a963ba4019852b150210f42058cf71d1a06d4661832102ca059c02f825500d20b942af8d0d0b5e17dc4a3833b178a228456883a304912c7e6a5817711f624c42a28ee9163d287e3b2843d094e287c60c823f04861e4250fc0e3087a129c50f8d1516393bc62198eef99c6343258fc03d00661d942a286f504aa2b4c6c18a81085210f429584330aca364c6098b1f11e21ab42be84cb18393ba60148663087610744648d93127e10cc6868037007600f41728e83836a0592498c9310a69346e68d86a09b1f198c014841f11a615a443789390e261c341a98355010524c6498866311f61bd40bb8d4b1b1e00ec59c8aef05f2150c7154e358076129c21c8e351a11363e37a86631b1d342621c8ca293871f6439a493191f6) (ReplayFast.packedGroup 6 0x32445854f2b9e4622a46ff4f2983620b9c0ad4cdf8236337c08f4f279bb60eaa792c543163d3b263ee8ec88d0706340c786828aab15442aa85be9e4700f42a384329e431f5c3ec87b70f513c7e331843b1c6d3c761d581a902c93c6e3318eda9e2710f40744f118ba61502784cc3d0d913c0624584288ce3041c33846dd823a0b9c729448582de054a092c02910b101fe06486f7024a197c2428463119201fc36e843d094a04da66ec4390a691b7629a865f08721246238841680ff049406486f70cbe121430888a50c7a22b4248807f0dba0b1c6e28c871a9d1b7603f80c90dee049432f84851a7a250424886dd0a8a33746a78ef180762bba6a7cc9119fb018c67b81c301a51b7603f81a1005a032437b81250cbe121469e89411246118c49989150dba189c67e806104ee358c25580dd0d921b3c28f4cfd834200b46488e851bea147c23782530d9e1a7a36ec65f0dee1d8c3d68f1b05d6153439c407f824a032437b865f090a18444528d3d1282124402f8259049a093c138831d00fe151453b8cdd1b4e0b943eb83e104ee070a242c4851e2200b4092865f01921bdc36e843d19fa102c2528f01136e00ec01e8ef099fb197c06486f71d023c0a36ec535090a049432f80c90dee10e423884a51a9d16761f786dc890b3c44092865f01921bdc242859d091600b432f81a11d0a01843088d63114a03743384485824a197c06484850b3b095c784832319f9121678881250cbe032437b8485087624d423184ab11923c4c7424485890a1244092865f01921bdc231891516421fa41f786270ef2213442486cf0b39121678881a1005a049432f80c90dee094c6fa803b00c209dc2558d3d1dba358c491843b01ba1b2436786d109093c6e7028db29beb32446fa4f11824a197c0648f11161e227c6fb8db69e23049412c805f0922197c06486f700fe34f42318611110e24544528b21049e09343f483ef063a09c41ec83dd05ca0c0c0d4811d007a32362a3815a80ff01fc29a46dd8ef2212203fc1250cbe032437b807f1d022ab203fc12501921bdc03f449181921bdc092865f191a1b7421e849085b3047c16c81388dbb1b7429a4f07853209b2742cc910e9d1b7606481250cbe1bdc36e8c8d9e0e00b40648325024a197c37b827519ea3a14308805b00c20b1c4528c91034232341254f09926636da67ecd310ebe093c0058cfc9e0f0324092865f0dee3c1602f8cf49de3047c0214b1d823e070c67b816490cb037406b41259de203240928323058e1bdc58e802d1dfa198c21c84a51372219476e89b7023e00ec0214b1d9de2032409282c704aa3c1429a843d094a2e2c58e8441043608e41354f058cc6342473d88c89de3032409282c70dee2a043318ef09deb150c7094ef1864618f430888ad114a0ad458788ef001600b42478c91084e2c2a767c1af01552a060198a809d0b33d431e800b115a0ad26b2c46f01ba026a6b1c03b1a7a09dc6b24c73807612ac76e4125824a3bf433180c90dee31cc21c8d630076129c76e4d638872018c48984a508de353e2318edd1192339e000841a98e70684134848f1226026c69e805b00c60374439803b04ee358a60fc11f1a9d306e02d8cf4983322b467084328dbb10e4248ccf5094a11960038edc824b04942328033150214d42a2852b092232d421e87650192129409b8c13183210b460d855f19c21c2c2fb85ed128e2e2c76782d90dba1e42248c43d0eca1e2c3018c1f18e6309a232c0c90dee00a4331846508763a0420e44659d0a198c092846500be032437b8d3d08c6248c4a0887311923424248803b095609dc36480af0d9e339a248c11f0dee33dc0e181d902ca150c17287390e7a1d8c3eb87ef09213a6e2a18e9a99cf03740708ce69dd71bdc75ac05f0cc633d2752c7631d49124665a86271d9d0496232811f00be3ad420580331b062a0429a8429087a1244241852b024a0cac25289b71a0e00ec658827701c63ba646f8d59015d341e1818cf7038600940b68b6580d215742df4125887a047c02f80c90dee0c9413a8163094a227c4db8b651ae622ac6838cb1085a10c454d8543001204940b64eb588ca032437b80290cc63a1469e846310e6232475a8edb8876107275ac3030ab219f4709803719ee12ac6f04e858cc6017c0648e498dee33d270bc5431d0933d64ab816288cb032467a854d1bde00cc5408535087a119267ac03d0192047402f86f71bde00cc6c18a810a6a10a421e85470a56385c2528edd0866304c46b85611a721fac2f68c150c0618141f78cb50f86371c3568cf49b0b15f46c280e89c2f1bdc66688ad1142058a6f7c03d023a017c37b8d538052198c006885e9a37343c6a586fd05ae389423b86610052287c6ba889e9a2b197c214846f1bde1a82682c25b0f66197c01484771a350bfe3ef82751b4e0bfc1264cf3928e15a420c4c238cd61f7c13a8251113e239446c873b0f7a1d843924bd585f20b0a597c7df19420bfc6d3486790e2219a442c703039d1d261a3824e85ff22944a54187917a0eba0bbc1ab01c202aa064c1771a9603246bc81871a1e1bf471282ff143e227c4498aad0a6d0bfe0bb80c9030e1bf468780291c420b943768d4d0ec214dc21d82ff0a8a1d2446488f1083a10642be863b08de11cc30087390a2e251c36788fd05ef09d417b4749927e1f7c39d42ff8602))) (q (q (ReplayFast.packedGroup 6 0x343c0648485063e0b9c21d8547007a3c8c46b88df1a722234794870895c311bc04b448580fe343c242843b14e332c446b8d030152304c06444858192047439c802d015201fc687843b0a8e00f479188d711be340c463888d090a0c8c679863b14e2324406b82711ac2092c20d825308de2c2a538c0c90e72151c01e807f1a1e10ec79188d71a72237c4468709094a2b840a08a7099e7032439c8547007a01fc687843b1e46235c69c88df111a02a41918709023a1214681802d056a0b146798c9101ae09c469e824b0cc2094c2478b0a99e701fc687843b1e46364c47888d7118e151c0bb86fb094a2b840a08581092215fc3b0866b0c061ef43924709823a0abc0ab82c502de066c384417780fe05dc29b4ce583ca077c53249b984e203520bbc0c913720ba4054831f0a8a1be40bb87df0e7930563268d9c82ef01fc68780c9087605da4dcc0c9015201fc68789b9087632c446b8d0318270c8c47749b99372032439c80a900fe343c6a7843b19c92c761758b1c937301fc296807f0a7e15144dc84a918261ce40648eab0abe17b42fc8c150c0a066c660820c937301fc29f8cf3136f1ce4016807f1a1e047c4dc84a5136e010a6cec64f008533ce03f853f019202a4672c2eb06462c7239cc07f0e7214da645c4351833338c39a4b8b99ca10d258ec6f9023a00f42a68c19056d2c360dd80d685531be41544b0788721294645490f87ca0eaa39cc73900fe343c21d80a901923acc65848d599ee235247fc5f10c6512160d4848503751ce603f890f0df6343c21d8029015203241918b0f113e340c6b98893117a3c8c5568cf70cd61ce413a8b070ee21ef439282e111fe10643f7846f0d6e3a7428d4b07823e0f9c3ee8ead1e391ce603f8d0f087602a40648b0f113e35cc7918cf7023e1ce4487c07f1a1e10ec2a2890f007610cc46b8d0301522c3c0644ae980120ad228bc6f9063e0ba428b490f80fe032468780a90a8a243c67b811f0df210ec587889f1ae610cc0048b071cf923fe014853f11fd270e02e818f1d89243e37c890e93231d9c4e1490f823a0bac73e40a980fe02a429b487980c209dc3648879016923de3048da490d71b4436346e1823a00e443145178fbe0aa639e8177928e25046708d390dc102a603f82df1a1e03240bb811f015210ec09e8990834b12444878416827b32bc46488d3112634c443789190cc2017c12c847700522a540b1824f01061a84368831d031a1eac6fe40a982ee047c03f82df1a1e02a421d813d004e00a46f4413d80fe0b7c01d8061019232c446b8d03027a12ac47782a9171502a603f8177023e0b7c4c8807f0cd6069437d8d4d0ec2343c21d853d1a6a00a402f817719ee047c06480a905ca2c7413a87dd02c6227c6818d73112623d449184190d8e11bc367886b08e6146c2a1851701fe05b40e2863290d710b42be84a515d102a603f8d0f087600a402f811f019221ac2a188e1064a09d43ee8163113e340c44988bd08320e9c23983e90151238667b830311c121ae435832504ea1f740b1889f1a0623d449188bd0afa1b1c41083a690d733dc432c11f0e730c0c74c46e1856e002421941a58a8a017c0bb8cf700fe047c68780c9161a06346e381a5160e10ec37c802900be1f1c37080090866235c6708d03118e251c0b188d90e721cf41f787610fae211c47f87ee8dc310ec37c805f19ee1f1c6ce86e111ee251c46c87390e7a1d843eb8849108e18043f781110afd1b8621d86f90052017c3e38ce1114221ac2168163094a070c66887ef10ca1b8435b865108de33ca6cec6f91b3a22b44a382b711b20c941f74d9d887622840b18cd107dd2c36687843b0df21f1c16f8b0d1b3a39544a3800911b21cf421987df11ae0fbc6818c4a9cab1be46ce88ad128e0adc46c831d064a37f61f783869b3b22840b18c4b07de0fb4668c76711b2181c6fe4c4b870e0e3418e8cd0961b33dc08f8b0785ca0ba474c486584a63b0403e827110c9243e2378e848e13018c016815702b605bc0d481391b62006406944ef80be00a43848aac8923198429f849082ef032403f82df1a1e05dc33084ef007210ec2a384ab15de3c8c5c582ab121d23ae3f48c7c89df01fc687866105be10ec01e85471e46235c6c988c7122e239c55681a109de3a142378f1489df10ec33086d308e2129462588331b3a0fea0bbc0c9023a01fc16f8d0f0f8e13bc0bb81a104d20e2c1c6831d11de227c4448547007204747948e2f07d905de01c827700c2049443a889f02ee23bc1268dc7063a3952277c07f0cd613bc37d8d4d0ec234d468780c90876151c79188df1b26230c478857d1b5618043018dc701fe15d43cb83e3064a09d41738b0689df01fc3e380c9023a0b7c68786f905d613bc47581a104d20e2c18e8b0d11dd23ae01c827700c2049443a889f02ee23bc7608dc7063a0e2a277c4ef11d63ae62478e8491d7032408e807f1a1e017c014843b007a1d3479144ef81920bac2a286f900fe1f1c08e82df0a7e3ae401681a104d2018c04a809d071603746d8846f063a181415b88ad1a7223ac4a084e709de1af439e4eb980fe14fc064811d1a1e017c01484a51d7133ce6a6876119e61ce2767c05d01c23b3a582c11f16093cd601d843d094e10ba794c11d1e513cce23b8029083d3cc618a8400913b047444e4f2f81ba041c0d580b09e5b) (ReplayFast.packedGroup 6 0x30c0738a0b13fe0e84520496b84fe0352062c0a10b2a1a343b08437002a13c422c840b047e014c02a87910e961d0c4eb8a2512d6047c0b280c5019e06d40e180250c0a266c4ee83a1131928962fa84a300763cd425a88df1b2616cc6ac88f10ac2047c0b281a91a4215f430281b693af02843468595002a116411f87910e96014c3b084370c02275c2fa896b023e059453481b492d717d470c40a18b2a1d8421b80a10c0225ac25185ef144a361453488d4944b02842ca86010ec210dc4ebcf351b2637ea4b5c5950d1a25ac4e2c05708b125ae2ca8451014216543468459047625ac2528421185e136c62386ef107d25ae2528a2c8143165434680a108b2114402b896b144a133425f89d692d71654228840b0d1a116402b805500a602843018605084227144eb896b09ae30d451b49c58c06181427184d9186e271461ac8410426084409885fd004a11a425a80c4944b28b426c8421185d275e2108a24814316543b084370afa23c46c989d70d1a30d425184f101d2116479a88d5023e028402b80e7146930d62ca868d188a11642288057084228d42618c349fa7047c0504dad85ce2c6a384c6630f661c246d64fd185ca06a40a08e129f9f17743e547358dea1f7c39a4fcd8876343a774c4a700763ba27e5c0611a560922665c6f719953f261298f4511ae340c0424fc780ae045c7e2c23d08b138c61398e309db334fc6874cd5894602a2213cd0f1db23bf421b801d023600bc7e286f7122633540988323115a027404b88a119c2109c47780071e8a32427e2c01d003200bc2058cc29f3b09dc7ce4ed99db2343a7e1cc9101a53b6629a811f003a0064017840b0cbe3b640548cc30dee3f0a76cc01d003200bc20584a319861bdc2a38ed89f8710dc6bf8f229f83129401e84370862235c6b989251b461f5c2c485330b2a336632f8edd1a7e1bdc66c4669805e3f047e1866908513f0e3458fc18dd60a6414f80989f7b15147de4fbf8d161bac11d84589f7b32c42168fbb894612946a74fb99ae6249441c4fb7996235443664863823a218a4f1c4ab19623544365482f8fae20bc2d889e29f6b32bc4648d310df6017c776824f05be0c7409e8fb39a963892776cb0f1dd90a1e143822b0505335e02e8cd69f6334a44958e4a9f5f01dc20f42c9848a1ff416482be8e6312ac01d827704ae3e9444f8d311a0635cc4868915124610d471386cd0a861cc47364fad9c6632c27d5c0611ac53ea6681884a9f4f1bdc4864fa580c209dc12b824c9e7b017412a8f3d1095153e134854e825b35ac0964fa384e21b2a7d0c05d1f36212e02e827710953e7e3d98f929f3b01840574f9b801a228a7ccc0611f2f02bc42cc85910e93e560648ea39d4621aa0c3cd03030d3e4e238866f1e913e4612b808504ea340c4918d9a9f1f19bc7804f8d875a0eac172831d0585321e37c8c86961b03740738b0c9f17011413f4d339942017c12a8d329f1310e47a24f8785da3e162a2873a9f0704a415f4f818cbe11dc12d8f19083d3dfe10680bd04253df612b83211c113dee3f786b0928b34c44a2486b8fba21aa7bcc43b1e453dde01680949eeb09d45b18bff052609fa7b9c54d19ee04a40da8dd69c8b1bd43ed8ea519520b941768e44978b1a440358bc48ff31fe42d787f29aeb35d44924f71864a09d47b5cf6b07553dbe0d481ad19ee034a7b6c559163d3dae6ec86c69ed317c43f84f678df20c9476f8f5e9ecb0c947af4f638fb61d9c39d4a7199ee06d45384f619b9a04a40504deb80be37ac3084f5f8df20ba415b4e9b82ce3a6c0b24f5d8d121bba7a3c6fb06023d1a7adc7950fce16fa7acc7dd1e2b1b4478a4f578dea197c3ef84a5187a368a7aac823122e2582699cd330105385e70b87369ea717443184f5184ea366a7a7c05f193a218c4964f4d80be09646964f01805e3c0278ac2751e293d2e17282e91e8d3d262378475005e10a27a3c12905a60afa7a2c4a508613d0e2478f418fde1ada79fc6f908c53cf6699807c9e771bdc4ab45d39b0610a42e984830b7d3ce61938bd49e6f192431f87ef09121ac2794c30302c9395617d83271ca93c763ba8756855b0ab40ab4ec1894a3b046cd4f1584b23b1602f822889931b642a687d9094a1322760cd510bb53ace18185591c553aae007801101a53a761938e999ad62f5272acd6b058537f62a185470eb21dfc3be82449baf150c0b34d9d85ca059263fcc7f1ac311bc239842899e710e42994ca98ec61bd439a4c8198f639e263ec1c31c2508a611486c6982719842994bd582522f52538c0631b62034a4dbc6631a7926962428d0e8e73123c04d47098cc2245448c8d31112632a228dcdd70839121621d85368807100c11c8404815301fc05485368193095c71340a980fe343c064843b0e1202a465881779902235a054c0a901921c2418f807f1a1e05dc242843b023e1ce4016806319ee30544db8c9719220f9406a80d3035206fc0e2851b14e2304c17289a500860cd44d049a587ca103420789a3134a382c14787a5080a31f2609c27107ca0e9446088a1192929c633082711922018c6fa809704a611bc538889f1a62340c6b98893122a22f420d869f0756000435e843094e3094c042451b8e7200b424780970a32146c0d186330fdd1c2603f8d0f087629c403f8d0f090a10ec39c89b71a9d121639c80a900fe)) (q (ReplayFast.packedGroup 6 0x16342aa806304a601fc206848702860262315c439160e3e242168cb1023e070c01b8dd6897b14dc05986270c56180425e800500121294331874308e624dc20f474387de198c0d088f31192239c420841f0e8611bc467c063122512f605983ef0a6e198c3138601097a000401481a1094a10e43b68cb504d23b741c486f7064d1d0e0728277018a1d0c18e8cb5119d12f633184bd0f1e1bdc25284391269256621c8e4c926f23cc46444bd8cc623cc4648841083a107c26a846f097a11cc489806304ee00e47cc48f39b2622bc3bc8b070bb122be331828890bb16cc25848418cc211c420f476d8872129423886d319e11b6e2c880a88c2b22f41d440b3816614da273c003015910ae073847309cd0e6e1b286b28167164436d80a9073602cc30a86270c561804215876d0a6a2104421883d096210e4206846108ce11a435886b710ba039c3cf485d9226261401b8fc8908314d42588439081a11842348bd308e609d44c280cd16a920de234840d1a1226123b6c6010c56189c1cd86db106e24ac49188ed122e1db241bc62707361b4c419c2750d9110ae37b87fb106622bc48e8b1b0856197c3b6846311cd10ae37b80a90a6a198c258842b08c211a4489483391ba20cc0048f890a6920ce3fd8ccb115a179c29a47fb85ca0b9c1748cf70fef156433e45e78872179a3b6c6d30eda018c3fb84eb01ba1f0a3fbc4710a691f0e016865f0d361a7c3d98253034202523b6c0e70f851b6e2c8876c892f14d43318d088737164466a40b38b22335405943958da61a6c3fb84ea86df344436240b38db618ac1f2839b196a1fec2c886270c42180403f80b308c2125c29a40b387ca0684016853508e20dbc0f881dd106609cc059887111ce10e4273436f87ca2abc1ce839515262a8c0c2836f01391b6e31583e5073632d432f87fb0b22189c23a807f0a6a0f6436d81e1073a29ea36dc62708ea18ac07383d90db620ce21c8a1d017e2b7a3d3c46f08e23d24213840b005e191c0a18b0a873716443b686010c56189c30a87a700c602a41f284b108c2244c1f2839b01ba1d3a1cdc0630736368c49588ed0f871d0c29a439b87c61f5c3ef839b0ef2366c423892b0cd223b43a147a78152039c258846708c21e9c369847509d6239c6888d9b0736368a3d3c79f0d621ae43c886cf04a60e6c1ca8e7f0d911e7e32e8d83087211cc3cf8d088f231ac435c86cf04a609d4762476d8c4e1d1e25980a88e871b4c23884ea8e5718fc32187548d7f120c33dcd830d61179e4508ce11e8a001c0b1442380aa11542114567807a15341768c070e79159675d8d9507fd14e63ac8ba1173a1cac5cc44cb886e198c6518e0289431e9c19f446b85f23172220c5390c5d06de0db8e60884b157c3a344119aaa20fa1efc2c5190e0b5a1ecc4a10b4e10421d2c5670ac90dae036836b1a1d0e86253896a86d711442ca42e38c06098e2be89370831085602f8d5f02c60f6c1ef831d036709c41284189895203160308d2b04a10286122826505ba0872036c59500da1a3405087908187197c4ac40a18d1a282a036c68d0b2a031405087610e860e844eb8a2d0ef6030c302818900da085c10a81b307f615d402b8245053e03f414b8291020a1f0c13b8259130506ce6e6821505c611041638997084212fc4ca418988a21092089c475113501b64eb85950186181451687610d1a028406287470e860e841a8873f0cb627743a5845100da06241fd857500ae371c37b877b0eda044c4568939199a1e5c0d982c5027210842138cef146e1f0a0d9c3fb0dee1c4c32f81b30f85044e0ce81a91b8e0fec2ba88a110ba374c131805f0226058c3cb411381ba0fec01c8cef022602ac05687c31b320a4413984cb097e197c419836b07b1098e06e8db1020a098c01c8061048a02ac13882268313047437b89dd058e062419182b5115a34e445088bd161e03cc0cd821307c6330417388a7074a018c4dc4189858e1bdc19182b5115a228458788ef1b6101b63b6835105a2352c1618cc30f4e0624235833b19822714481821300da066a220c6630dee0474163867a86a3114420540c3945a1dec4eb83a101421d2c39f8595018a030c41b884106a2179c25282c718a22f945c7834f08822c9a2f3c3a10b2a0284062868d0e7e1d2c3a189d7145a030c41b884106a2179c17381b302de129453e41b38aea371c0ce8057053e148c3cb85f90366116c08986eb0a76334c489832b00ce16fa2f3cba50bce2ec42548575033a1b0c05e8b4286a30b446a582bf05aa129453e8c5117ca05bc3d98351069e1b8c5588b2704d6066a061c9d7074202843a1874b0e7e1a342ca876d13ba03144798d4b05862a1425289cf174a314c6268cc302821afc0c48aeb16d617e41e581d501852a1653e8a850d7a2a1a479c9d7018a165434688f314fa2a1426789c513c923ce51689d7074202843a185950ec210dc0b786f70afa23c4479875f119628dc3e182c71bfe1c446608e6a946f1bdc32f8db70e1a0fec7354a2d8d1a1654512c707141708fc22c49dd80a611624ebc0a10bda0e8470c8594874302843a1874b0d1a16540628761086e157408f8459047608bc029805702ca0e843008a690afa06d44788d931e69266e7a981fc874306a41d0803b1e6a129c46f8d5912d634840db496b8c0a039451743a1836a070c302896b00c6) (q (ReplayFast.packedGroup 6 0x1e8418883e086c32b2c35b87af04d10ace006861f093618a403f8279035e0d843fc87f10f4a16d42dc85bd0dfe0744280840305662afc196c3250659149e2558ac28a0307440d783e904f2149a1b0c07f0fba18a41f4800d0b1a0acc1b0850109562fb21b0c07f0c5200342c682b309360d840e8817f0fba0fa4441458d801a126c314807f06c207440bf87dd04f22a7c2c68a0703d629722c6c00d00fe1f7413c850109562dc2293c28715810d860d787dd07d209e456e8acd05672164147822d05090aae19282d2801b003429b4181831a1ec433080c9122a247c45d836112f60d741558462827f0bec710412b9dda017c7cd400d8a4e04ac01e813f03020bec37b811d056614d4331802910be017c00642b3825604fc293818105f6047417289d7126e18a403f80630dee3a1401683eb0f5e0b1c58580970566094c0c6875f11660d820c0c93713ae01fc24d86290256173c09d85bd0fe216ec2db87dd07d204fc293861f0302033c2c6827516c516361888403080e23e46d0418180fe126c314812b0b9e04ec2de87f100d205fc3ee83e9027e1b6c29380a90b1a165c3ae872b11060c440c0840701aa0a540458f150d69220e5378a1b03d62aa236dc50f09fe02a22e7c13f0256149c24d862900fe1644054850109fe1f741f481ad0b9e2b5c56e87450fe22b643cd880f15b5173e0d683110806060420383ad11f20a546b585510d6e1eb43688af48aa30ddc1b48e2483030c4442c413f8db601fc2a887dd0c5204ac0d6849b027e0604525813b0b7a1fc45314181827e1404279807f0aa218a4095852709360b9c1f481ad12d63494201831d0b9e018c0168097030204ec526413f8a0213cc25185510256149c314807f027e0b9c4b58d01028e349416285db063a235c2e788b5005a2ac4585413f8c5204ac2518551035a149c01e849b00fe220c08e813f1daa176a441c7dd07d234941688403174217863d287f0827f04ac09f853509e6128c03f85510fba00f42f08e8500523d3a2f0c07f0aa21f7472e8ba48aa304ac03f88830a6a198c2a886f7023a26dc46b86db094613cc2ed8a65028e1ebc16385e08aa318a42a885270c3e126c03f812d1a9635a46928df307d61ebc3e78ecb095a02a45e285970a1e1b443ac83b717f9220e293861f0936297c05484ad110614a46d7488380fe220c29a8a5f0152128c2798a650f5e18a41f584ff0aa2198c293861f0c021bdc16389b71246258439988250ec21d643f687cf0d6e094c23183231c1929963318527025600f46b48e850dee00a402f851094bf15444eb85350256149c314807f0b2e141428784f90eb2297c1f58d691bde3a1252fca6501ae0f045268a6702a2297a532c3d70786295453286c114d52e761f587af06b9220e0ac88828aa304ac29385430b1a02a425185db11ae12b42a8861f093636bc29a89b78dee26da441c5270fae164c3ac451190c618421d6c0191ce504ae293807f0ab204ac3ee8b9c8257149c2ac8cf70c5201fc09584a30152144422186630cfa128c67b82e506060c041f488830dee306c06a8271075a34f445e412b82561b6a5ccc79b0fe104ae293855919ee187c24d862900fe12b45cc876102560fa408f8bb10eb205b43f887a50f3606a406786ff058609d47b88325101e2d425d8c52706021bdc24d861f0ab212b45cc8761025613cc72e8ba50a6a3ad4742412b91c20c0c093812b0eb21fb42df4b9989e613fc29385590c522e645cec1c319052e6603f860107d22e645ce8c9c974b1fec58d4b9d92463444681895f104a1eac3d786b704a609a402f827504992e663d6873312ca2092293c07f0fb2164405484a30a4e14dc3b186f516aa33dc0948e8d1cae385c6544b55807a153464545878dfa0b5c71245278b2202a428084f309fe12b4251807f0fb2187c24d812119ee2d5429385331d42161c5c7894700d206fc47e8c388b0f01fc3ec8591015204845aa85270df213cc27f84ad0946187c24d8ea10b0e1cf42a188b1171f19ac2df87c50d1e1ac22c3c2e505d2070c2c34b5580fe1f6409086f90ec62d5465487370a860b941748c7c96ab01fc3ec85910152128c4a388fd0e662d543318a8096ab250437c8d3c82432c9c671812096873064593c54d007a352455185da9543156446a4935837639d22e7c3e70f5e06b40c784030b9e17440d385bd02fe24d22e7c7af154e173c5504aeb8a520cb2558c253199d220e67b81a911063dba2b3c03d0a9a159c1768b8b154710dc66a4a93858e333a543c6571ced2a163e78c0494fb09cc7674a7b9a62229a530c6f910bd28de3238024945b1bcc505c4530e29277637a8ea493af144428080a8939f0d5c1ad825304ae29824e2c1a104d2026a4dcc2f91be5265e0168e010a6e1ebc37a87630cc61c3224bc4970a6d26562c88efc930709cc1d643599d9e376c1ac496b85ca0b9c168493789e61414054493587d2100c78648f3823a049242cc28f080d210608e8cca815b02b409f88588fc71dd475f476d886e3bf23a1c65f1825189e0c680948c4333dc310407f80fe14d2310c1c303b112f60548c79085102ce172816c80ff189c21c85370cc602cc252862b11ae231c20e85370cc6189c05984a50c56235c4638d09005a340c69c8439097a1884300800100061db46b38dcd0fc6352c76e86f51dce39b409688ef049e) (ReplayFast.packedGroup 6 0x47c0c285450eca01b20c2c60513ca061451e8573146a15742c984690961164e3028592830b005c302836b0a8605ac0b38303030a164e2528a2e80db01b451e459188a200ca2c7c1af035a010a281c02d0a05105e3308f19082d163604a85090139161e3818e248a730c741df450186a60d5403e44dd9a9604e410982d70c4a150224dc0291f0110be6b58e2488131d843b4862d1cc50fc608e8547007a055c445888719c234e415b86f71f9a3c8a19ac40b190a32fa037c3350b7a01ba1eac0a9086e095c6828fb487a332bc34a8a1e864f0c746ea8326877f352c2c343bb9b8e0fec3df8386876715241768f62856700f46a442818016054a111c43708762a020f6c43d0cc6114465180a91192128c6c9842e83c310dc21d843d1501077e00683f10421076e3ef82790d9905660308e68828f19dc33a8244801b1644006407f8d161bba006c07f028e02a42f7800d0962169c31a815908c23af20acc5350b2202a42f784a300fe003436a860108e612c421c815919e2169c0ed88e7007a18d46888eb30fba1b120edc4730daa3204272417f89ca01e4276415988e610e427241478b221d1c00641278002215a03dc6d518ae32245b8400d8c5200344eb807b024e10dc27c8cb111be356413b803b095601841b08ce5015d049e49b86db001a126c3148127028e05640a3812713ae24dc4e2800d0076051c33586430cba14d409382b30152128c314805d01c205fc79c86f71ac505fe02e894310ea23cc3fa415981520564134817e82b3128c02e80e102b21ad40e6c25304ee00ec42b417f8d6a056634884b8828f049c03f86d10566275c03d86db001a126c314807f0b2605640a381db12e2279c52181e103da201c40989ef13d6291c522817f07aa0f3c1bf81cd141a284415d82a51411076e0fa81e504ee293c52c8a8907ae201c5464147942a29ac0ef827715ae2d741eb83d117fe1f643ac412793ae01ec36d862900fe0fac09386d10f622ff43e68536824f02a42518147024e003413b82b30c52164c0ac875906060bec01c81ab064601840c5c76f11dd049e0a3800d0c52049c13b807f07d60acc4eb807b0fb22d8c2c9815914de300c5f881df0e5e2b741e88538828f18a4006812701c2265449b86db0c3e126c03f81470fca16d42dc85bd0f362e3c35b86630dea214a0a3c147001a18a4093827700fe0fac15989d700f6187c3f6818b0356293456081eb07a60f345488537026a34943d787cf058e2e1a0c5c1470566060e2ac8c82828f0034314827700fe0fac15989d700f60f541eb83cf167e2d14191859302b229545af8b590e5e051c74c41278c5201fc1f589d700f61b6c30f8a150b26285c401880f143628643cd87cf0a6d01ee006862900f603840ed407b80fe18a400682b30db624dc09383bf0786062c03d83b50c3e09dc0c1864b0ca2190c32b82230df632e43ec832316a5060e006818b04ee01fc31482b30db624dc09383bf078601ec1da83bb0c3e126c14087d916a60c8c1618bd503060732140c3bb07860a040e685590eb235743bf863f0c9236f435a42818b7a16dc2dd806483b701fc314800d05661b6c49b8127077e0f0c0c5807b076a126c13b89f9140e0c8c3ec8d6b17aa04b40e6407b83b60a041be837b0136038413b809b13d227c403d89fc85031adc134827701c228143ff8a0683b7076c35b826904ee038450041db86fa0dec04d80e1145227ac03d89f68317003413b807f0da20acc09383bb07860efc36d800d093618a45008b790fb229640f58a9d02fe07342ac87590eea062c3e6837c824f24dc36d800d0c5201fc09382710766076c32f87ad0da20a040308f4d1d1e34b2140c7ad0f9a2bd452281df1515076e093828f001a076c14042238c861ac435a879d0f9e0dea0edc3b3024e0a3c15983b9078224dc36d862900fe08c41168223081214040ed86430d620dec35a41db80fe049c1478629045a1024111823107660acc1dc83c1126e1b6c00684dd0eae1f643b18a4915f203840ed826915760df435b4501801a126c03f86510d2213743ab87d90ec6292457c80a50972316a26ec07f0b1e1e346ae43b3824e0a3c49b86db001a18a403f83b30cd60a0411684090f8e31d426e83730ca2164c39243b38566049c14783b307720f0403f86d104e21b6c00686290502088c28081ab15ee1f6437d8f1c8a030acc299866100fe1b4400684ab1e121bcc5ea8ea10eea2bfa093c1270a6d0ef601d80ae86c3018413b84ab007602d2093c00d04ee0acc49b86db001a187c24d862900fe0d840d585010b7a16dc2dd8127077a0384032418b8f5a1b445bb4127824e16f43e7837d06d20ddc0c580111b65140603f86290c3e003415986db06c224dc28087ad0da228045bb858d0f9a0dea280c00d0c5201fc30f82b30db60d840d589370a021adc1de80e103be09a43d78a5a877b0acc36d807f1402281440787ff1406281c2c783bd1c2514061598937001a187c314807f0b2e0dec28081a701c2063c4f44597801a18a403f861f05661b6c1b081ab0b1a27c44fe85970f9e0df44f4807b0135165e3cd87a1140e0f843ec83028b1b0034314861f093601fc07080a503be026c1be87cf0b7212e452b436193da038456386d1091e0d84280809b06fa1f3c3cd87a10d1e1e7456683e1157e3c8419182fa8a0309a43e78dbd0f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b244478271011a018c06840898a6600462288d0f0022114404384370da6022467b81190a8615140988f45000e04cc7b081290602023434c41338cbe3922098c011094a03be36980ee811b039c0464119894a10b4077cd73124a20ca044c0110a8e09d47604011810e129421b8089002a197c0778da30fae0044074803d0a8e235c1b58cd90bea21742b04011894a1b4c21b80870112005432f80ef0d9209c47df8351003633dc0e180d1075a004400f806b00c612c423a85a30b5616bc2fa849d1a0e151461b40ef894a24944918d73085a03a42a18d3d0dee329a044cfbf010e129400d84370da602241388e711b3624946b980e919f9022606b81bb038605bc53f401b8036021e25484370da632c46b989251a45006e00d846f01ba10dc3698087125623b407740879ea2006c044808701ba04644738d111b2611bc21b86d30262124c0568d9b006e3d840e1827101b6005432f86f708c504c6252862a8233006c23780dd086e1b4c077c4a509d102e61f7884e8113022400d40ad894a00f42748ced1e89029e63d84e880371b4c00d8475015a0a5c14f80a680371b4c07a804f003611c427884a51861006e05c801b01ea013c0318db10816109c01780250da6373406e8437094a274400a80bf0cbe1bdc4c0863d10be24e44768db7121213b41f781e9135d02e600d80f5009e36c406e84370da600dc67b80bb1e8a12946c98c3111ce11c427686051f81006e07a804f00c636c436980ef08e2102c01784270232006c05c80bb0b1e12945764119804a09d410b827f131d03be07a804f00c61b4c4e589c9094a30c427880bb01db00bc2138024817b197c68740ad809e1b4c23a80dd086e12942748c3111ce23a400a80bf0182364c68889170cbe34fc5738b6708621b14231869f074600f437b825b1d39029e12c8b22811b11d436984a509d2239c4748d9310d210c400080071c3d02261ec8420809f1a2c375404d836a386a025cf1f007a2352011cadb0046003429b853517ee198c5368089009e28642ba82130096066c0988029011a04d45c3830d02f6225444b8881120e166c05385950b1602a45f785df0c1a170c5f0841f09ea23245fe8d3110960132053c00d17ee30044028c050a6e1d8c5c382c71ad60afc71287a51b95023626684df17d613c45ee408994da00345fb808903de2a9a044c00d17ee029c50c808d0a6a02245ee80a909a202fc7238be0811300345fb80570b2a13c47548beb053e12fc08c808f17c1008e56d89b31362008c076808d1432029c5fb8a6d017a05bc0f58c01023e2a9c2bd857302662f745f785050a1e13e40af8bfd0c3e2fac012808901c22a6c2f440a783ee29b2011cadb004608040278bf6804728640538a6d00462f74054857b0aee138426a85fd18022fdc5fe841117c1008e50c80ad17d6130c0118be0815b28642fe84f1084200cc5f084d917ee266c553807712b6025a053ca1914da012c0568c01061e15e42bd857317ee2f745f7850503fa18b428784f90a462f8455387690ece2ff45f580771a1e0a2c4018ebd005a03bc26e8c05014e21fc3a98b610c262e7c1eb82e702e102b650c8a6d009602b45ee80a90aee15c45fb8bef0b9607f427f84f30a462a9c5fe8be100ee1724145802d01de025c43e801d1132238c38f81910a82167c23c40bd94da26cc4d8816f023e03b40468a1903d62a9c09980bd1536070c13a8b6081db18145fb85f314d102f609985d714da05bc08f89b3136228640fb80e501c22fdc05685f30c662f74054883f0ae213cc5f7861f02be022401240ad943229b405681f717ee17cc28784f90b9e2ff45f588310d7a3012056ca6d1432012c0568bf703fa143c27c8505154e2ff45f58be10c3e0a2c03b845d0b9203bc75e802d10fa029c04b889911c62d8400e819508f60a3409c821b04d902b650c8a6d0c0215bc2ba821317de065c09881350bf2148c21280ad0abe2e1c4d989b10e7e1d2c15f8b9f058e0a9438e8015177a196c5f584a1014e0f2c5b040ad8bf206d40dd85631a021d2c5cf404f94da013c2bc85770ade30045ee836b0179013e3008535009e3aa426080ad17ba015c10240ad8c023aa466e84c0809f14d456d81fb154e171c53685950b162f740548bef009e128c05f84390bbe0374083860d00ba00a4480861302e60514056408d839a130405e80a909ee187c25189d717ee29b40f78aa701da02320e6c0bd0152275c0e68bf68c3f2f845fe8b190d2e1ada2f4c6c116c113066a38513015102f628984fd17fa2fac3608b610956275c5fb80ff017a13020e6c0ff017e1302076c0dd00be0732026cbdd01fe286436b804d01d9173e0fb81eb17ee2a9c00685d10c65164e2c984ab17d5165e79380aa8b271e942fd87f08b231e943f944c195b6078c53643a18742284c50a881514310e861d08821103229121d0ca3b102e28fa19bca411042291a0eec6310019061667b8de680db01b402b81851f8a04620c2c06d1f8e01b402b859106a2047c302804308a21164120868b0d1a276c0c28015017e03042f4876912fe26340d0897903ba26ac13a83ee830b27644e684c10842271a036c59100da03941a8811f01ce010c0318cf70c0a11442108d0f012e1d3c09a8337133101b608f860512de25b40c2859100da009467b84b307410616302843d144101b62288d0f0c0a) (ReplayFast.packedGroup 6 0x79608683f90541076e3358e14839b300c1478b7a832f12cc25c847f0a4206562788442832308f411c87690e0e31b46358b7b10420a3c601417b82f60a441478293066e286a0bdcb75140e0a7c14d8b7910422d8a0b9c23d04721c1c3b48a4905222dea0afc6b706e2026a099c7a51ed104c65818075153d04161f3810508062d6c150827301e9041608286d504ea2dca082c105091e3b8208cc4a7077902e601c8af0811b1e6c3e885a3039d01ae69f88d680a316c419c404b8c5e0032008c119094602e400886d3096610f402580dd017604c427488e711d2364c43484310002001c0288e1f1b61014605c8119094610f402580dd0da6004425980bb026213a44738d93085a15142a18d111b46366c05680bf00a2181403584b10bde3094572829f07461bac34488548097014405c843d023200440af804b0c0a01ac25885fd0bde2b9451081e517b101ae05c86050232004436985ad0b4e11840ee8c0b184a11d4238813280a302e421e811909a605ca025c0b9087a046425984a3002205ec02886010bde20b441f84b108c201ac0468431085a00042a1854500961cac64d406b817210f408c84b3094600443698f9319e2139401e88e7036a364c497819080a305ec05c843d023212cc2518011032a12c42d9846100d601447c98c0b032e10b46048d730ac2249467b81b51c86366a0cbc5450ada1dc46074051823202e421e84b3011a3c8c028408d8cbe02e436988d7118e245c781808d0265065608c85fd0421064605c843d00223e4c5e98c1115be30241ce85450a8e1dc442a417b817210f408c80110da6288c0bd8c2509b2303423084b10b4616bc2fa85fb0bfa127460e884d1b32083c2a287710fa6067a0bdc0b9087a046425980110da617bc2588461181a11d475e415f817210f408c80110da6057c2f784b10b4e11840ee862f07f620f44218c291f3e30320afc0b9087a057c0b98cc11f220fea0b9c0b900221b4c37486031849057e05c843d023212cc0088605138226fc51080e7044205bc53a413188ea018c09840c584ee0312099c11908c211a43344119802202a2065cd6b060204a446282c28173004405484b3009902de79f8e3c809f19840ed86f51879013600880a909461b4c026800f002e00dc67b803f008a02ec0278743016e11bc23887a71e923e4c33480970c7e02e448a8d931a22118c21a8b270d92368c37b854304ea1f5c38040b984a6003434e8b2101121eac12e8379190a1e2442740b78022013c3a1804d015202ec36980b70d3e094c12b81a1011502de0088743009a02a40658cf7006e006425186d3122a02e46c98d1108c614cc21a8b270d921bdc2a182751cda395417d86e90f5a1f345d9815115e9013e02680110152033406584a30da611d412c805f1cde1d0c13a869f122a013c05c8d111a62118c6d1824f0fae0c741f082fb010f1bdc687404d802202a4369804d01ba02fc05b80c1026204cc13a811904b2057c043805f04b2004405484a30da6245448e804f1a2234c44768da3049e13ac3eb831d0c123bb449a415f8232017c12c813304ea0044054804d016e04c406080bf01ba128c36987430d3e245448e804f1b263444698846308be23b443687790bb2368c12784eb0102176c2a585e30f321f840be85c70b422572043ca95010e1a7a08cc0110152013405b813101ba36c408c80110e8602a4251800d0da61ba43048c25072a1eb46794119809a03d40088743026609d405480b70262037425186d302321a7c34d817304ae1eac27483ef11ce057c68887d71b4504663a1891508c6013400880a9016e04c43a180a9016e02e408c4173809a03d40088743026609d405480b70262128c369869f0d36095c3d583ef02be1f5c3f48da3124634fc679415f801a21246cc87870dd504ce00880a9009a02dc09880dd09461b4c6cd8e6f124a24ac3a188ed09d2243421c8119881614cc37b8984809b004405484a30da6013413880c7019e39bc6cd89251246245c6b98011026202a425186d3023210e4583892f03b104663e18532809b0044054804d01a217f43698131023204cc63c85330cbe1a7c1298259028b00bc5854133802202a42fe86d30cc22a5434f8257096211843a741198022013408c813188de11d42388f49005e109c2058a36823314d433080b9887202e2026c04d0a69021e32f8532809f096423a8915123a3444698886d09f6368c725824f0fae0c741ee83ef1a323302026c0630da6198454a89191126342200dc5430a8e2352008c01b086e1b4c2528087009a19842388d9509e2013c61883d900c602e43e180108173245448c8d931126339c7a24011809a13c43698471094a36540278c3107b2006c5188661002200340438c8f0d3e1eac05c81190f06213c42287d70d8a249409885651ae62c1c5384131801a1e0c6268d2f03ee29fa08cc4a50da600346268609102229c462a84c90ee902e63d5800d189a046405c860910320fb45f340b9801a1e0c05c41198f5600341a7834b0f622f9c5e48783076e2112077c35b04a6189a046c4751b810136046804d00223f02046c4a5086e013401e80ef1e89022632f87b3066101360088087086e022408c81311ec202347ab804c8263197c25286f708ca04ca08cc0890cbe021c67b8011001a129400d84370da63a540e186f710be243446e8925125e)) (q (ReplayFast.packedGroup 6 0x245207ec259003103ae07580791435033e00c86d100221f7403d80c7053e0a6414e822b019d034e7e78718819f026c7ba80cd87d20f9c0cf40c7801a2de413c81010a42065428e407b84ea1f7400c80110da201ec5bc809f8a0e13d4054407b8032004449b87dd051e0064368829317fe0f9c1f4828d166e0964143819f1efd006611e822b0fba09d400c86d5013e034c06785af0b6203f4148828f05260a1c5238f7513c2277c1f481bd15ee0e5c1c98bb517a20cfc15c807b0bde031c0668c69004a137c2118c2a80f709d43ee84a500f503f63ee82750032027c06980cf0daa08f41158b790cfe1aa47ba8b7d10322dd42f785f30209034e04f812f00321b5413a87dd047a08ac07e8b0316f22da433f829f061e3dd40698a0681fb027c09780190daa1f741158291051e0a4c5238f75187e2cdc1f483e700f2153a067c23d0daa033c63c807a819f033c102817b099a31a41498b74819f033c1488293148e130c61f40cf96f22da414f84c3140d027e00c80fd0fe216e425880cf01fa1fc43cd812f003208f404f86b91b0608ec22a80a8825f08f411d82390456099414a828d061d03f606780190daa09d42ff85f10bf6041407e8291051a0a1c75584a516162ca451880791861041600c86d504ea1f7409740cf80321b5413a87dd019e17fc2fd8105025f0a4c14f80d7015210dc4f14105819e17ec2ff801904021fe436a827501fa0a3c2528aed17ce33ac1cb8745174d03f636a8b73158e2db430480a3095203f2067c01904021b542f0809f0fe216a42dc879b019e0414148828f051a0e843598d83093209b41c4819f0c120fa45f9410580321b5413a8b4d16e62ddc190860910320fe45ae40cf8fe21e6c3d185b90b52027c2f0801904021fe413a823d0d5a19fc14986a5061e0e2441780cf07d2067c24c840b0cb61d0425884a516de207c5b540cf96b6262c5b0865b10221d045af40198dca0064067825f020a036c49b86b6820b006449b80cf04be006400686e504ea1f7411e823918ea05cc383876901ba2cec62081cd01a701e41f4854e819f006437287dd07ce0c840678291051e0a3449b86b701a6095404d80db177e1e8428540db8be22e62069c0eb02662c22067c321003209d43ee830f052a0a6c201861b040e1ce412a8afb0bc22c0a00cc6e504ea1f74067828f052a0a6c00c817b16ea2c0c5bc881516fa034c190825506622d4a069c28f07f20df40f98a9e8033033c14d8295051e1b9413a80d307f200642f0812f0bfe17ec06b80e1035e27b200cc0db064a1fe46b58019020a0dd47d941059af20e2a00cc7f91ad61f743dd837d06ee15443f882bd0032007409487270bfe0b94068803d06b1036e5a58b4d13f220540f98b5106fa2a62069c0cf05360a5414786e504ea0c8406982a515f62d3412a8815091e026c5a8851d0a4217743cd87cf0029034e13a8b0104aa0412067c7dd019e034c1f3832117f20a945dc40d3819e09d43ee825f01b6123c069817b17f22cd403a83e91b8e2ae2069c2750dca033c12f815f050e036c2478489005211bc3ee80d3094612bc04f81db193a198c6ba40d38ff21b94067825f01b6123c02f8489005211bc054843701a6027c0ed86630836232469881e582c6357a069c2750dca033c12f815f050e0a442ff85f701a608441f48ad51ede06b400b816682bf2d6c1f481e481b7097c37282750fba1adc0af87bb0fe217fc2fd851d02020a4408681af1589033e3728275066e033c18e81e90ff21e942f085b10bfe17ec19f80db0a3a0404148810d035e0fa456040db84be1b9413a87dd08de1224247802900be094444f88a51a06224c49688bd01b6208436340db9ad609d406d8ed305a6198c20f41e9819e0c7419b825f0dca09d43ee817b01ba04bc02f8251113e2294449892d02be11bc2448029083e198c36387c71042064640a8c0482bf05ec06e825f0dca31d428e852103220652097c48f02bd033e19b825f0dca09d43ee823d047207a40bd80dd05420a1c0f58bff177e206c40a8325180630143e487bb0f8e1e346b5812f019e06f40fb8a6e825f037456e81e70421033e0678bc5025e0d6a0f5c2870fba09d40bd80dd0dca208440c880d17a231bc1c987c715ee064406781fa83d30cdc12f86e503d217fc1a783e903d607921a7c6e5066e097c0f485fb0bfe1fe406d834f17760c946b5835b9af238921a7c6e5066e097c0f485ff0bf6036c3fc8275103620541a7835b064a2d145678291141e079c0f5435b9ad60b0c712874506020dfc5af8ad9052206b410740db84ea006400e80d303ca2b040d780da81a7007400c8291050e034a1a7cadb18022ef41cf8745173d07a63fc87f10b5216d42dc87a30f360e240f4832d87d2371a0f4c1e9065a2eea0f4c81b102a30045de874503d10cde37287dd07ce0c841878291051a0a1c19b8bbf17762c2440a8255177a123c07b879b095e1fc219bc3e70fba2b442f08bff01d6205412a8c050663123c3d0850b01350c3e19083e704ea1f745b18b45054b2b442f0428b801a18e42d1863684db0c841f3823d0476334c145826d001a081422d843f15a22eda145c4cd09c6137c5f384f117b509b65f984e1099e2f642788be4840b35540064201879200320fec80b03fa2fec4048bf483fb20144018bf283f7165428f41eb851e397a0f4c3251a49) (ReplayFast.packedGroup 6 0x2f3a0bdc0c700a204cc6d880ed006a01e4006817b033e084c0e682e7006a04cc06380511b6205ec0cf8079001a084c0e6806302e606f4016819f012a09a41b283250f5a2e520e6cd6b039a0d8c1b28727057d073616182bd06e61c9a0dec37b1eed05ee0638051026636c403c800d003205ec0cac401032905ee0638051026636c403c800d02f606560cd821282f701e401a877f02e6003406383151e2e1fec16385310f5e2e045bf8b83100a1f3c3cd8b8482e701e429b413380f203b407c88d7118e125a07ccb070a6903b603c80c7006a0144550403580a2031c01a80ed19ee06d470981650a8604a4174813281db00d43ed8051018e04845938ce1128e391471040358fb6014403c80c705ca00d42a68121164e235c67088c71196251c722873d0c7614cc6848996806b01e407c855705ca150c09982fd02e61f6c03c800d0032004436a87f9096210343488461006a03b437786890cca1a0465c8763185903b66348c3f09a230aa01ac0110d22169c2dc8019002a13c403f80350f9e1afa01ac0ed00a201e406380191c2200d46ee8e4482e701e42c480a8806b3844265844b089232141228265006a0b3c10e41338fb604cc25180a9064a10dc15441338fb61be439e89411a722e2c0048f6481f3031c02888d481db014403c80c701da2c9c67089471c8a14da076c0ed0622014403c800d018e06d4178820d0a6e39144a08d39174a371a076c0510fb6031c07c80ed0242388207cc051018e39144a38ce1164e03b608f80d399ee3a0a028c0510c120fa403c800d00321f7403f86ef015209042038bf90bf63a7a028c60900f2003400c805101a6101c18a83110daa34045d540d38c120fa403c800d01a5014630483e900f2003400c8051080e034e36a8bf280a3034c03c80c719ee18241f4800d17e60144076831703fa2fd45fc880f02d23aa43cd81cf0fed03b60068b9b06361dfc3ed82e917f23e0c0b4888480a30fa403c800d0c122fcc1198241047e03b400c87fd06260bd419281fd17ea1d8c5dc8bf9101e1e9475481cf00a21f1a069c0ed0c120fa403c800d00320c5420283190622036c07c8bab175a203c19280d3175d03e607683150032101418880db00f2031c3fd40db82523e0c67486510c86036a076c60907d201e400680190db22fcc2038315047e090418c831118ca2eac68080ed184a166421c85330ec61562076c4550a6901e6252801900f203b43b4843d0c061b5407c8c271eba309207cc6d50ed2180c099807f18c903b6301843d00f2006407686d50dde03e20afc351138103e66128015189903b603c843d0c0603b4344868d0daa3092076c43d0c0603b43b38c4f002a309a076c667087a180c37d867501da02a44df89c10cb6119c76340ed8c06005434586d5189901e606380ed09a602a407c84590d1a1a1403c87670df6131c2f885ed0ea903e6063801901da134c0548451051608bc07c8441037a09fc06b40ed81da04cc26980a882671a3451240ed8ed2134c03cc0a908a201e422c868b0daa315203cc9d313aa02a414580f9146603b42108c3309b611d403c807718aa2cac55986ab0ba2081c62c862f17d220042f88c5a81db0a2c07c803f00c6379c07681bd0409031e25980c7003201fc054412f9a96140a086c01908020dea082c23f0486112c38387691479040620584f10872270207ecd6b104d036e1b4839a81a72e4c1b48b9a818f12cc06387d700221b542548279130e24ac69489e3007610dc21c8cd71df9033e6b5830102520b0a063c7dd0daa12a462b40a38cc2343a045c8ff001901ee6a5835a8033006403d808b07ce3d6412e408b80f60a3414a829900321b4413a8b5c80f701ec00c80110da2022c06380cf0bfe17ec05182790202035a051c0d305360a740518ac681a72d745608b57053e035c05289fa819f031c045807b0ff2006436885e10fe216f43cd827501b6033c06987ad01fa0a741c282ab168903f65a683251e8e04ec0d68ac681a7034c5b040db80321b4418787b101a70a745bb40cf87f20e2457e8259033d031e045807b003200441f183e907ce04340678dc7018d033e1f483e30ff216bc2ff85f10bf6083c06b8279019e207c40c80db1596034c56440db84f20e5c707874509562d02067c0d713fe2b140528b6a811701ec148828f01160fa41f380cf01160f9c196408b803201ec148828f0526022c36882591629022e36880fd142a022c082819f01b62ff43d6812f0bc22eec1558384825f17fc2f88ad703ce2fca06dc0db0f362fcc3f881e70bfe2b5a082c7b117fa1e6c2ee87d0811703f458a8aa5011604142f080c706922eea082c5ff0be217ec56b820f035e379a07ec3e907ce0334067c0c70bfe17c410740c78bc21fc43cd838880f71f7400c86d100f6031c148828f051a0a4c61f8a47166e2ffc03c80cd0135031e03d87dd0032004436880c701fa0414067809b019a04bc13c8b79053a2d8a097c14508763abc615829d17bd04163ee80190da20a6413a8b78819f033c00c86d100221f7407e8275160601e450340fd82020a7c13c8b78819f01ec3ee827516d1031e03d87dd00320044368800d018e0a7414c829f019e03f45928c3b16d22f8c515807504b60e4440c8aaf178e0dc462140fd819e006436880110fba01ec063829f001a11dc22185330a32128c07e8b2106de))) (q (q (ReplayFast.packedGroup 6 0x2b6a0a4c0a9086e00d40a484431e4635cc0f341eb8fba007401a814f0d1e12246c181e58f761e420a7cf59003905262dc85b50b5216bc00e81e70292368402f803d11e5052600e87dd00520f9c19082751942340c45e81e5075605240a7812a83cf007444f818483cb1f741f38ec9182e0ea20c2c05f03c905ce0548437195e224c48c80ed8da22a52065c1bf030903263ab8d5d0ec2150c2c1408d84ae38c2028c30102f500864538abd063a35ac03d401d804212ac0288035003a343c330802d004209e443589231a06023401d86d11f2a06840668879064a032a010c01d019200544d280208193014401a801d1a1e19840b98cf700c6324436887dd011a035464b827107d23dbc7b58f95064a3d1a010c051003a343c330802102e6023407680a91246128c68189170862032400381631e8d06f62ac859882e7007468780211ef214da010c0511ae62494010401d80a200740b98923122e095c590417382e60074028865f0fba00d443580ed0e6609c413c84370946324403180d5001e0324585891908de23342454173803a014432f82531c4e245400fcd3101090076028801d04a62c8413a8ea2803b00b4028801d003e008613a886a803f014401a8923122e27d423784ab1e59007601687dd00a200d4399892b124634a448b8c9313ea11bc5858099013600ec00e801f00422c5c2c7819e819706c406540ed8fba335439940cd914e092c1298df4811b00d404683e9020e03341f383e301da05cc016857505be380409c800d0df20c9466f87671ba207ca076c1bd00a102360768273011904ce3ed85911809023602880ed011a04cc0f3839f0cbe1eb437a87630e1a29ec49941e780a21f6c04687630dea04cc0f383ab063a014404687630dea197c3d682ed05d204a41728ce9058a114c38741e78cbe1eb46f688be82670144046865f0f5a1bd43b18d7d13b902360768051026607ac0fd86fd0fb6006417282ed02e63e0c09481db0f62100416181e71806023460041fb83d614dc09980ed0fb607cc4a3894b1142230c4c181b11c9d07ce3ed8f8483d714dc09980ed0fb60ba47c283250df20ba44a0894b1a72230c7af82b11306046c16281af0a0507a646283be83cf1c6c2c98c0483b71bf416682f11f05073621b841c839700342cc41338ece14da076c0ed064a014409981bd8ec61bd43d6865f0bc904ce29c80ed80c600d464887db00a204cc46088fd01da09c443540ed918223f445f8d7301d904ce13a87db074e0eac17282ed05d206a467b8c5c81db2c9c67b80d509461cca028c05104a6072a052c1a91c860e9a028c1bd026603b403180351922029402887db04ea02144528d03125a22f472584a3074e0eac1768f6f192d072e01a80ed1922123c0168b0a837b00d424780ed1d0904ce01a80ed19220294028848f063a0c941908269028a2c2c0998013058238943b186f50cc60b1438988af126503b60528051006a123c076831d064a0c84134813300f5065624781070a9d04ce3ed86510c861bf435a86b90ec61b3c3d582f712ca208a076c273014a01443ed8035091e03b417282ed05d21fe40998269032a194432186b50d9e23bc6f282f6832b04a41618f8306c60a1c5b1417385d20bb437e8f4a826701443fc80ed05d20bb41728273014a1f6c00c81330dfa3e0c166840105062d8a099c051014a09cc07682e505da3c2c3ed88c1128e0eac654810d83523bd2076c0a500a21f6c13983a701573c2c46040a5806a0fa408380ec80a300d40288273014a037408383e9035e02ac192803b0fba01842cb40ab821a014401d8035014a041c0d783e901ba09cc00c8061015621cc6818283035e2b040e5890a821b014401d8035014a041c0d783e901ba09cc00c84071e2e018419287dd0b2d02960288273006a123c00c810d035206bc0d8854f064204cc0b98401062a0c641888e130ab205ec0378a5313f22cf45a7857b014a0b1c5a38015169105ee6b58f8282e704cc01a848f00a204340d7830f0a9d04ce02880190505043602887dd00c209e401d84ab10f602d2077c48f0cda0184063c4ab086e00ec03ccf0f0169014601a848f1922018c3ee827501da01440a2825304d202140778d0300f222f40d480c680a30144077c0ef035200d425182750fba018c648848f193a2494491892d1ae6340c461810d06420214764825104a60b940038099086a003c0098543107504360d48063006a3244247801904d2153c04c81ad001e004c068821f02c903be01a84a3192203b413a87dd00c6123c64e8dd9018d03b601a848f07d20f9c2a740c787560c941908d6b04d23e34009809880a300d424780511d7901e60318035192200647e18f8b01ad014605480510d1600d436d80631922123c00c83e91ede01e475c8405005a2c2c35580230f5e14da03cc0a900c600d4648801900f233dc06a8457045e09fa03cc0a902de181c1f480191d6e2142028c7dd00c600d4648848f01ee00342e580511ede022c31985f30bda06142a38af280a300d42478ebc806b00d40b980ed0f5e0f9c0638051026636c40318079063e2e94163875f116600b40778cce806b03b40bd80c700a204cc6d88079006a003400c8e2d032903b60998e0300a2031c0998db100f200340cf821307ee05ec0b9806301da00641838231005a02541348365021a0c9436c87ad0de2) (ReplayFast.packedGroup 6 0x101c582800f02cd04ce17881688093015404180ed00a21f6c6a58019009210040ed82f106321ebc3b182bf0e0619e46388169039d012602a808301da01443ed801d0032079402481eb02661d9c601878b03b61e4c11b826a8267020c0f5805501da01443ed853103fa063429b81eb00aa020c07680510fb6352c3d78133180a3894381821c83fb2e24554834506aa14dc0fe8a8483d7015404180ed0ff201420f2c2550039073e02a808301da01446a581cf1da2161a076c0551af2020c1f381eb05aa007400c825503c9007e00f88b2810703b45938ce1128e020c1d9853681db1f7410283e700aa00640768f170802086416b8239046a1fc211cc7af0cf2301211ac2050f5e006402a8f17080203b41f380350b461f3c60285ff0be22b6c0d68cc6843301546b582351a960864712831d047208143ee801d094607ea102c23500aa352c00e8d79043208146b5807b063a1f740c28239114a128c72c420580aa35e400e8035164e235c6708d73118e251c49280830766081437e81a71bc508d60d8801d00ba00f402a8279095602d411a8ef710e508e600e81851a0622f413a87dd00aa00d400c826f075e3b2407f81a905a2087c06b4235836200e400e805d04f23ec405a421d87ce1f6c3e785a30bba073c55441338f5e0f9c3ed81330f421f3c2d185dd1da22aa2102c0a903ab128c725410b9126042a0a7c1a70886224c23b8c6281071f6c3b182ed0a9a1cea02ac055003a3bac01a8083150202a402a865f0505021e1028924810700cc3ee8055010e007401a843708861da40a7823503aa017c192808304ea33d444f88a51a0608e44558d7311ca23d449688bd0e16087436382b1056a205c40a8009075616141188fd08277003409d8598840b37dc55541e788862a0202ac05503ab021c0f38234837b198472041a7886e32bc221410b8cc23cca07dccaf155a10dc00687750379015600e87dd0216007454b889f1ae601540d38cb080ab0074687802900aa11bc3ee8a97113e2294449892d040901560a78d0f010e00d400c87dd03aa020c11a82750ca20b7c44f88a51a9a14f4472892d0a6e3274363821d09461b3c3b980a908ae08bc07d805504fe147458280d70be618ca141c08709461f743688e5a84db13dc28480a8847b198c29a42318a861564111843283ab020c0ea41e79b9e33320eac01d03aa23246988a9683ab00d40ea81e71b0608c43d580331502110c11cc7690fba021c00e8a97113e34c44558df712be333438882c5160a0fa4303882483cf07540438eb5003907563ee801d0cd61f1c3c8823108de00a40f387dd003a042e251810a810f021c21b801d04ea1f7454b88a5125a335436640878472232431d801d03aa021a11ccd31046b2a5c00e4231806a122400e87dd0f2108ae13c820f89563eda103c6f70a6d03b62de80ec810700740418e7b1165020e041801d04aa0c7c54980350a6e343c0148b0f113e224c20f841d08ee088a041c01d04aa0c7c549806f006a006431d8e09113e224c4558d7311ca342c66f82070a6e343c014821d010610ec0c6818f083201dc09c803104d632c407f89f281071bec00e802904aa3824451886d0cba017c1f3801906ba020c3d58413041e1c940248bb70ee608d210ec7db05d21d9c39b4207803a09541f3801903d60b840f2c26b00910756014841c8217017c0f9816281db007400c85af0b6a16e437f81e502160f9c3ee81d501da1f14335820f0d1e0c3c190827f040e085c33b8750841f006420081eb0eee1c92103c7dd133e17844da4173831a063c0da820a81db05cc07684a3122a344439941d583ca042c2dc85b50b5216bc3ee801d006a017c13a814f04aa122411486cf171d042e0f2810b0cde053c3ee801d006a12240ea410b82161f740f28f47003a00a402f814f02c619ac44f88a503aa224c496846f040b327425181e7815210dc20c41e58216079433181e683fb30143d08bbe83d7006479841e7803a017c13a8e490602033c0bd831d065e0b1412882551a6222cc66741e582161f7400e803504ea053c2448d8303aa328419082551a62340c45988bd199e2a4c75682c502f5075634781e4834f10dc054413b8ec2377c20f410b821606c42d781d5003209cc2dc85af09720a0c293410b803a04ec25187dd02161b3c2dc85b50b5216bc0fd8d1d1b4106463ba85988217053c37f813b03d6042c01a803d0fba128c2dc85b50b5216bc00e80190d1e06445c786b70cf600a478f800d0a4203fc05f83e9035a079c2028365034d06463478035007a1f7425186ff0b5e0074237848909e600a40c885e1034e07ee65081f39bca32720d3cf4f023a01ea0c8c01d005200f43ee86ff0f520644197811d1e9d06461f381a717fe06445fc41a7803a00a401e86ff003210041888315047e08b411983190eae37f431f84350e4a235c33188fa821700d401e87dd094616a400e80190f421e6c0f9802903f61ee43dd8f1f07ce00340d385210d5e042c2008311062a0af4173831f172d042e12a810a834f007401a801901fe030405f8405034e063c1cc41fb8b7216a423b849f0da230fa0f9c14f006a2a020f5c13b007a128c00e843709e210c446b81eb0293340c650413b8b5e00d400c80a90292275c07f851307d206b409d87dd03ce101c116827504fe0c6471f41e795ba2b5456b879b102a)) (q (ReplayFast.packedGroup 6 0xb5c1df831d184503b603a82f906021f7c17e80a9086e00c46e6822b19ee08840318fc314e232440df80d51c0609fc19083e5051e267c4da87a5067502ae13983210156326206fc62d00fb041c7444075815201d403e80df0062110c014803b006a10dc2c4841d0cfa2324469800f1a6221c443780ed0f1e38ac12a89c281db017453e8e010093095402440df80ea14a40548e210252380c06f85af0b62155c33e8e13002e011c0e380ed026a0cec67440df80fa00c40548075089a113c0068e210252162433e8e13002e011c06f80ed026a382c15f84810ca211b2076c02d1c0600c4221844d089e10dc6d9858d058a0b2c5d48253052e253404b846f082d037e01881290b7a26e4381801d03a23e0c083819b04260ff45d4407d815201d467b85890cf901d671080a9086e00c46e6807500fa033c18e8911019200a449d8f1a819308842078063019216a42a040c999ee08846488fc3081a103c0e28f111d6101f671086630252151437a876503a61c4c16282bf0e0a3bc40948cf702d605940e2855e80eb01d40548e21086e32c446b8ce11a06232c4a3890b0a8a1bd43b287350f1e020c477834b1b1901d671080a9086e00c409480d31ec2017c03a80c91ad6033c0bd82d11abe0c741628255031e227c4518d311ae623d443688b308662e7403e835e81933d8403a805f1c4200c40948e9500322cbc17f8d79165a094c3f78489196a1ada03ec35700021eac3d983e500fa3cdc3f481f503f2032203ac12901a6150c2a28ca7019e05ec1688d5f063a0b141f28255031e2512018c129006201d407680df01b602a2076c4a5006210f417c83010a8a10b46b980eb924a392a06fc4a500ea33dc018843d02523884069882901be150c2a2816d12a60e0206fc4a500ea00c421e842d11ae35cc4638d03124a037c0758f611c96357a075c031025201d406986051c4233dc21e8dcd0cc6329441b8221096217bc0af40df825201d4746404f99ee01b40278d810b46044206dccf701a601b402785f30bda05b2047c2e506023bbc2164075806201d4228874680eb004403a80e501c6066c06e8031087a334c04d8253010732c466d815880eb00c421e8cb111be356413b80610231013e534806c8063013c018874680ab0034072894e809f14d46e68031009e11cc01a80a9094610e468488c91b2624bc46a89210a62039c05f82251439013e054800d0442040421c8975009e06d46d88e88809f078c0fb897d017e25a2018c5350062013c01a8e34809f16246538e93006a14dc37a8524806b198c29b403189e216240068dcd1c0600c465388d5044215941f289a9135a25cc25f81f703de269c4b3808f12ed00c629b8663086e00c401a404984e60c841244035894e00ec0068cb104ee237c68f8e371ab206a4001894f015d00c607284f1001a3654253803112aa28ba018c4a70076365407285370cc613c42c484370062010422a81170d1628c426b856a8063129c01d812902ce32cc0d488df1c6e3564273402b8a6a3bec29b4019806a007402a808301da01443ed804907c60fa41f38dc7160a07940138033035206d40dc805d039e013c2ba80dd098201d400c85430b1200ec05484a311b50066076804907ce0fa46e380830032015402887db03ca2c14007802b006200cc0dc81cf006a0074013804f07c615d426080750a6e03740da805d035219f417287fd089a00ec05489dd094622e44a34075903a01d42a28c5f1042318203ac1610a4638842a0878b0baa31ac40c8c70809f1804006862513ae1d9c02781610a461504710404f8a8a10ec51c826300ee2ad2024c055010603b402887db006a012402780751b8e07940fe81b9039e2e245548a6f17e20c3406d8bf90a8a003206dc56f0bbe171c3b5817480eb013c02a808301da01443ed8d4b003a00d400c8075077e33a43b182f103d6300c3c5878d001a090c2268bf914de02a40f181f715ba286c08780be80eb012403a804f00aa020c07680510fb6007401a837106da1fe460280db17f220545ff8a6f098207dc50d40db93ae03ac0984075809e015404180ed00a21f6c00e803501b6037c5548075143601dc098c93717c5037e04180ed039e17dc2ff8db3001e076206dc04f00aa020c07680510fb600d44eb87f900eb2aa45fc81ef14dd013e0248055010603b402887db1a96007401a80190266013c203823f048208b411981db05e20c64164876319d21944321836906ca0d9c6388b3b15761eb403a86b901b61434524404f809204cc02a808301da01443ed8d4b003a00646e38b05001e00ac018803302d207940da81ff040607f40b582fd0ffa037c027836504e60a140988a06809f015404180ed00a200d41df8545089a02a42cc84a30d12013c0cb40df9b8e2ad451c8a8318be2e442e380df00ea0c340b88b3111220d9444c8bcb02fa064a0fec083009207940da81a900aa03b402887db1a96150c0b08e2119d20c7413983ab117e239465441e581da020c58280310056003c6e3805500a21f6c6a580350032059c0b2854305ca1ff40f2800d089a14dc10580a90dea03fc251803b171507960768083160a01540078d4b1b8e059c291803302d2157c02841698106015407680511a9600d40dc861b02ce059410585430aae0b9407f8f63087600ec603413381da020c02a8d4b0032073c2fb85ff0266) (q (ReplayFast.packedGroup 6 0x34c4219842d000e128c25281631a9d010e016843b0df61dc408f8c150eae23ac3eb8795008612940814043823e018c6488eb1081a12b423686550085049e245801119a503f62ae8543003a03f401d84ab086a235c0938d0f1a063abc01680a9096612e408486e708c2019c46880971b8a0682093c4ab0a8600ec21a88d71a06231c3b886fb003a3f346878caf021b2c3c6a640fd803a03f4687877108763abc05484a3085a235c4638d03195e1ef43718a970fd20fcc42340fd8df61dc407e875711d61f5c687843b1d5e02a42518103885a04066b98925193903f6326864f044103be0d980d081db128c21d843081d7324465e40cf80c63f0a061c46f0832107c21c8661091d02c621a8aa30865014636486cd0d9e1f640284077886e10fc77e407584ee00ec65884ab1f1202bc364848f01ba1b3c21b843b01dd01463168521002a1472024c4891e8100ae06e80b1015e06bc02e8106803f32d41348f42803b01d4251801d1af21e3c028801f0a8a00aa00fc01f05ca00746bc80510f1e01d43ef84a301d635cc47283f50e7a1bd44d2401f803a35e4028878f00ea128c0948dcd057e33a432b831d04ea392c4918d03114e094402f8220803b007c74a8049003e0be400e80750946150c6538e2b04ee095402e80e1031e049c79e4049807601d400e84a3086a00c67d488d6803f007403b8075094600c400c801f018614dc0f384f11eda1bd4139803b0032079c01a80290a6e003402e87ef009210d42a185990ec2363c237852101ba02bc43a88731bee21a438985010e19030e00f801d00ea128c0618029109622944968e4b060201a471040c3803e007403b8031150210dc658808f8292235a024c8d71a060174024406980763c7a00fc01d00ee01d42518031003e19746c1866b005201a41118f1f1c76150c2a28d4480d301d42518ef91d25007e0618075006201dc00c87ef003a04a4047806909ee03fc35a86b1031e0f9412987ab003e2412061c0750062007403b84a30c9232840fd889f0fae1f7c6b980fd0ab2150c11183f4811f01d400e84a31ad61f7c0fd406980ea00c400e807700d216dc29480c3006201dc03a8223019e00643f784a30d621ef4076808f060103b6094833b058501a6067803100ea12bc2568cf700ee00643f7801d01da1ad435887c10b7e01a40df80d1051a087c7c182d504d503be006852081db01d4018801d00ee030e23784f301861222067c03100ea01dc00c87ef003a1a3c3db86b108de13cc244826d018700a40b98d32803b01dc03a80310252373424780c3095a12bc11080631922194c322840f1d6226e400e87b71ef5030e01880cf020e030c71082f906021f7c05540c3819e037406180750946198c030803b018a358c37a8ee6819f01d406184f100ee00c424784a3019e0be401d80ed113e228c6b98d29086a04341b040ed80ea01dc0618031091e13c406782f91c42198c4778159063a0d0c1a58a2d17a9033e030801906421fbc3908521114618b469481af06c1030e03b803100ea2a047b0843709fa09dc658808301de235c12981a91a06327c477832108d501de01880770186343c3d98f61091601d425180cf086e13f40998257060203b425c802d08d232c404b88d7116a25ea076c0750bea17f470940cf80ee030c7b0803b0062122c687802d00ea128c78081010c7e19043398131060205ec09a80cf012e03b403385ef0971033e067831d1e2e0c0403b80c31ec201d4251803101ba042419a8047044e09c412b8fca81db026c78385208187030c076843b06023884067831d1b9a01dc03a84f10f660d04488822081db030c330807509e200c42ac8e93163e006439840c38cc201d425180ed0dea3a2c07680c30cc204a43988e8c81871bd4330843b0eca15140e980c28203040c6da408f8a8a023a076c0750a6e388421d854505f20fd46b9892503aa01d203bc0ed00ee343c12d8dcd0cbe1ecc37a8deb08c60c7419089331c0a0aea03bc25b00ea128c0948d6b06023b9c7768e211a62197c3d988b311360d7c03b818f01a600ec06240ed8cc211dc076830111361ecc71040ed88ee198403a84f104b600c4076843b020200643d882f9096e1bd47104133807604c637a85350eca15143ea80c28203198429b87b30d4224541448f6c81db096c2518caf1192364c1fa8431000e00ec664818f1ee501d603a82e505f20c04076816902020efc18e82d70dfa02a421b853707a2151402f8c22820303b40b48029020201d4178830105fa0b9405480310266113c226816b026209920b5c075060205a407686630dea2ce417c4169820203b403a830105e20bf417c82e5015200c42218445088e1514687810f165e09920afc25b031e3322099c5451a1a377478d410181da01d418082f9015200c402f8101088600d429b86f502be04cc6bc415f80ea0c0417c8019020200c405480ed026214dc37a87ef088600d402f812902be389432886430d6632d4099c3210265057e03a830105f2040401880a901da14dc37a8443006a017c18e813384ea255c1284131888600d40d388c908c61bd429b410181da017c03a830105f20b940548437006215140808259021e0efc18e824f113e224c088caad1a1d043e6868d3f128104062a2805f00321fbc0808d0d128e15a44508ce10866000478d84890d6e328465a41018dfa) (ReplayFast.packedGroup 6 0x4cc46b81719a0606120b6c16b0fd21f5c0b68eeb003a352c6bc896b02e210bc0c28275063a061a0b8c00d035206b40ce416d82d605b437b86631e0a1fa20b6c16b0cc61fa400e8d4b1af210bc13a831d03ad05ae3f4801b006e346a0b4c1331c662ab20b1c4a91a41058613c8d7682bf1fbc2e2402f805e049c214413d801a1de4422413b834200b404e40df81ba039406f41398cc60d8443a8fa71ad104a608d811d1ca9045648c86a0822300343d587ad0fd2167203ec00d035206ac03e4109801a1a8434e846f082a1b3c1c740df801a1cb2062c061001a093404388a301ba34a476b80b4810f018442b408180c209dc0c54047886e02a4251800d002e00ec0208d691dca35ac17d8d4b1dce095429a82bf0052011c09a80c501ba084c1da820a808f250c43389c2808314d402e80a90946003401d8663005223cc3708875127a234c4a18041058e011c3f487791982213424b849b0fdd011e16386f712a101061f68dc70aea083406e8cf8802f00ec21b801d0606005c0208047001a15640bc85350cc602a42cc8e1309461d846f08df11dc5011e21e801d002e0b1c37b82230cbe1ecc5054041803a005c16386f7086e010477e865f0f661c544998d311b89010600e8017058e1bdc1818663087615640bc8e1303521ebc42d887506c1005e18184370102037c2ac800d086e19f429a802d0342021c00b8041008e166421c8db30efa0b74122825d0212025206fc3030ab205e400e86f701be197c3d6853508ee00a409d40df815212cc75980e100ba007437b8a810cc6358a052c8df1ab237847094081886e10ec21e80810a862a0400e86f70076197c577408783420b62040c43b003a1bdc21b80a501023bf432f84531555020621d801d0dee0c0c21b81e1015200cc25180df01021f5c043873281bf1eb43b482591a29029621e843b060610dc3f488550ec202040528222819f094c0ac40a59e020fbc00e86f7015200cc21484f309ea366412c87ab1a29020631f85ea80db14dc687843b0032006c01b806d01021e143c0801d0a9238841df8309022a0f44117802d00c6115c1d289bd1985020616987bf003a2a3c337843b027a23246c98b2680db00dc16980190f7e006c3b88a8f0cde10ec1df83d11c05016e099801c806f14dc00d80370032058c7e680cf00b634d468786450c8e04f411088c91a62061202dcd0f00da058c06788d507ca0c7c0888cf71f9a00dc00d8661025222f406f8aad08ee06f40af825b031e234c449800710de22ec48c843101020d5c34f80dd054e1af402d80a481bf047c67b801b003200440168063192230542e68c7701bd04a66818c94822301b40b180cf11aa047c67b8fcd003600dc00c801111ae237c46388c31a1e2ab40168063192230542e68c77027a0c7c1f280df85ca029605283a8819f006c00c8011023a0b9c2a3803d0266235c46f88c7111a056c0d6862d022203ca036c53702c6006c7e6832500da343c0b480cf00be04a455640cf823e0c9401680cf00de0b7c6f440cf93462684110406d9f9a058c00c80370036005406f813319ee157408f80d302c205ac067813900c629c47e181a303ba01b209cc1391a1d05ae0168033027309647da40cf802a04e468782df08a20f5406740df864a150c0b18019006e006c46b816b05ce037a0b5c8c7002a3f3467b80d302c2343c6578451019d037e46f888d11ae231c7e6811d007a0fc40ad816f0352343c657845101bd05a605485f50a5a15820b1c177134a32c209eccaf0cc2069429b4037806e14da098c6610c7904a64648d311b7d00de192854500360ba468786611f9a00dc46b843300123d9a01bcd0f0cc2231c69c8d3b0839006e094894702c6006c3ef86f905d21cf42a28536803705a40b1813d025222b400c87bd0cd61bec6878d350e4a14f429b852d058a0b6c6ff8fcd006e0b9415782b1198a002431d8e37083a128c25584a5119202a43f78bc51b263abc2198231003622c41ff8f5b108d00de00c85370cd634d40b18129115a04f43de86fb0e4a0b146ff8fcd05b60b8468781691182034c3ad87590cfa384c33a86770fae1f9c3ca803719ee010409881a90c1609e412280a91a3e2d1c64c86e70522010c316852082d30c940b1c13d0032388a0a4c89f1ae604ca09ec129128e00643b087830ee21f7c09e8f87003904f637c8e06825314dc67081290267151c01e80b08253007468788a100321ef42f38275064a2a5c12582531e8503f621b84a3002a197c09b40d38a8603f401380fb01a6343a086c7bf0c5a34bc1fd86cf0e522122069c43b021a2ab44648d930866001c21d801d023e034c0af82df0279043621d8029021a11cc2528e390831043637d87710cd61ef439287ef021a1adc10d826b05bd04363f786fb0ee219ac3de8725126e3a5c427811f01a6353416d83ff0fd103ee3b886fb0a86007401d84ab1a1e10d446b88c71a0603ec08640279a1e009c094843b1962237c6ac88d71a0612ac01d801d00c209dc05780dd1d2104c621d86fb0ee2010422b86850eae23ac3eb822a825310ec65888d7118e1574237804302523944247412988a202a2081c4810022121a021c4610971009e687843b0df61dc42ad855d0a86010c013811f182a1d5c47587d70f2a040c67b84a3094a033c240833d037e16fa013c43b003a009c06188c91b26))))) (q (q (q (ReplayFast.packedGroup 6 0x24944918d73122e04cc3e185368113000400c80430046123c368833d126e040c3f587ed04e2035c0e081bb07860f3c04483a114761f2c303852e811302245f981f714d502260fc81f1179a2adc12380931665019e3688066810b000400c80a9086e008c24786d10fae353c033c27713c5010e00080190046049c24786610da211bc3eb84a30086018c3998923122e27d4714869f0f561ec41298067038633dc06883cd07820b7c1c240678002008c247846f0fae128c3998923122e27d44928d73026614da021c0010032008c3f5804280a71484278851c805735dc6a881328047008c000801904ee00ac02988ef063a0c8c77240538fae22944968d76804700ac00080190fae018c0448c91004600740e18d4f19ee0c8c25180d104e21b3449289231ae6340c125825104a6001c0a28b0b01da004c02d40238002006402984370152008c04480ab192212b421d806300cd014e0008019011200f464880630fd61fb43eb80530152128c25684311ae6249436286cf0a423af475885a50115014e0008023011202ac2788bc500a6021205dc1bb03bd02160448c9100c6000400c80678fd61fb475340539922018c00c84f100ce025c042805308ae1a2c75e81a3011603da055cefd086e110c09985471b2623c468787691b563af2044c00100461f5c36a84a50d8a24946b98089007a2c1c3b684308113000400c802300561f5c25286d50d8a24946b9892b11da248c68180890133070c0c14089894a1b5400c80630c0601dc09984ed086200740e18cf701ba001c19180ee810b018c06a83d71bcd00ae011802b119d019e0078eab07ae0352015c4ab0002008c13482770fae00ac36786d518ea065436680010032018413b803b0fae24ac69480b50356019600b8fb68057008c134806104ee00ec3eb86cb125634a405780dd0615008e00086d10fae00ac36389231a06008c067800100561b443eb802313c6019421d800d086e12ac36389251ae600ec21a85430322000400c80230fd600ac36887d713c610dc05484b900ce12ac363892b1a52004400b8f2f005a0262032c0010032008c01586d10fae278c21b86c7124a35cc0088f8f002e04cc29a405b8ab22382015c277004700b400086d100221f5c0318ebd19223a1404b87b107d6095c0c085351a1e1da47aa808880031f5c3f487e70f2a00ac01680230152128c02d8065000202ac3a78b0b04a607cc04240ab80c602a464880c10176004413a8913064212c421c840d0b762d1c19c8984800300ac02d80230fce1fa43eb8275020602a425184b10d9a24944498d730156000406140ab815202c40768f2480cb016c01180a900561f9c3f487d7008602a403280ab1226007c03384b4815702a425987ef015618b4083852080cb004401d822b02c210ec4928d731e4a02c202dc023015200ac3ca87e70fd21f5c68781270a6a3bf401780110cbe1904323853b0a5601940b089251ae63e9c02d4065884e102c016814308fa0192011c02b0fd21f5c21b8023024e343c29a80cb02020c7c1638f2b04563f4c75e821707ca09d4037899d13120a3c13f4101824e10dc066822b00c503360d0802d0276244c04b82530022020c64840cb8056008c3f487d71c06007429a813311be230c46b8d03024e09d4190816d11de3af2011c02b0fd21f5c011801b006e380c29b86610022032c6dc869308ad032e00e8437005a08ac099854700c632446fa88d711be02640cd88c7111a11bc6cf841a804710dc01587e90fae008c115802d0342380c192866309e210dc03180c9002232d4134809501e21154343868b0d66194c32a8101044103260d0802d1f4e09d444f80cc80f700746b5807b063a023e13a808e804710dc01587950fd21f5c0118173019200ec65884ab11ae3c7c69c8d1681930c7c22882c709e210dc6488eb71d5e3cac53880cb07ca03241ff8339133905ce278843702f6061c0b98ba5115203e20c3c6f70cc600ec25484371db905ee37b866318e6003437b80eb174a04c445640239dce1f5c3f4802b02f61ecc008801d09e210dc115817d004611bc3844023801a3af407b81ad07ca20ac41a802282fb007409988d7118e340c4938f1a82f700742788437064204020b6c1ad121d040613a822b011e003407580f9094a0402047c66303ad01e625580788057023c29a802b007a05b43f487d70052061413a83210256227c6818d73117a02c40a6814b075d05e6331800d1b5a22b42b48ce10162150c0e6859880b3113c02c417781f238cc684408f805605b43f4808f026505ae0148f1a805705b40b587e90fae007408f86f7063e0b1c0158cf702e605dc0c28f0503f6227c32f84a3094a22ac6b98bc505620ad429d82e5001214ac1188c671eb505de00e86f70cc600a47408f1a82e733dc00e831f0ab21fec5d281d911aa34e40d483e50c2900ae0b5803b095600ac331802900d200343bc85590b3210dc71b402b895600ec3f4827902d605b400e82c70dee1f5c0bb805d003a0c7c7678cd7016a18b401581a90422082c1f18835031a05cc45b89cf06ae096c2444173803a22ac6b982b101620b9477a416d82e605ac00e86f7023e1f5c3f4816d0066102c0c28f05114a197432f892d196a058464e8cf7094612945e284890f2214ec29586551d863d6a0bbcd59125a05820bacdc7070d05ce3f4816d0a6a) (ReplayFast.packedGroup 6 0xdc33180190cbe22ac6b980c911ca03ac65883250cba04140158009056e0b9406d80330a5614ec67b8cb5023e102c01f8f3702be194432a868f00ca2d94012402b996a10dc01980b11e8a150c222844700923cdc0af825f0ca200ac032877b060a0282037c01d006e197c06482c7028601bc44f88ab1ae604f467f80851962129400482e519ee08c42e0406f803a00dc03782c704ea198c01983250cbe229c54b824b00c63f4c6698253013a04d44c941438a8a145a09ec8ab1ae633fc004843081d700dc1748a768193007401b823d003a00dc79d80c9003a0c94082863d115a3d7c0058dba819300741928105006e00642ac8779006214d40e582e50cc610dc0648e53114e001456940c9803a00642ac877900620b9400680370a6a198c0e5843709e203ac09e804d864a041401b8f05009a0322075c105003233d469e8f05000e018446b8f4501d504f643b803682771dc400e803710a904ae33186f5121a227c31e894712721d9408087130e1a34dc1a98748824305bc53940b78cc202dc682812111922ab2090cd311e7e046e1df805f064d02de23b80290cc202dc20f88c9127e3cfc00e8d37020102de23b80290cc202dc376410784fa09ec12241038206371c62541058dee00da081c53f0c0a10aa080c5491a1903a607485471b0d03fe4a38ce1164d03ee01e817881f31f6409040f78ee203ec42a40db823e036a077c001042903b62988aea81cf0acc7de40d984b237aa046c97b034101e601d80788043023401040d584ee0622069cf030921033e01c8e2e819700e470e40c381a61562060c13301f102fe16f83ba817700dc16b40ad8072250a055c00d14a1029606c8036813f000409e40999a6e25aa049c3231dcd022e4948036810b2c6c01b406580023572021c0010ead00fe2568bc4806300043ac402b80021d72011c023095600a401d82551f4209dc425811b023a021c44f8d311ad60bec710889311661ebc3318faf06bd008e009843b006232c2009c4ab060600ec0008559014a1d6465880170ee9003e39183ed02e900060078043001e00fc00080190fae12ac13b8064801f00fc011800100321f5c00784ab04ee3edc0158046801f00fc0118013001e0004042808b1246245c0f382591641022e000800f0026021422180a909461f5c39981e6810b00fc011800f000200643b481330a8e021446b8d931a0623c46af86f71a7a197c1118dab011303fc0dd8b10810b008c03fc13311ae340c776405b84ee35da01fcd0f0027004c0008019007e10ec01180470046017c009843b0002006402d809880cf35ac17d8d4b057d016e01e80010032008c00984370152003c256803f0cc610ec01487eb0fda012c096891a80971bdc288403f890a004e3eb8013196212ac7dc40138026008c0148043007a04cc46b88df1a0600fc011404399ee000400c88648027004c0218559000200641818023007632c425580a48087004c00080190131004e0118029007a004c21888d711be340c01fc05f10c6357a009c001094602a4007802300261b443308259029d004e0008019002600f40118029007e37bc6b58d5f1ad2352c698818f04aa0fac3d788b3120900fe011800100321bec3ba8d4d024604740954013801a003c00080190026128c25580ff037600fc06b4013807a008c014843111ae231c65d803d000200642188d73124a003400787d7002613c441c80ff0376147406b86cf1f45004e011803d086235cc49288df001a003c3eb8043009603fc009404b9ab200f402e8d8a808700f42188d73124a003c3eb80dd0027148436786c4801f008c00080190fd6129403384b10b4e1184025800f01ce004c239843909e2302c3018eb3160e35cc4928cfa8027000400c80670966008c00780e7037603743f584b108d2129436a87d70026010c67b8eb301a2180c138805f0d9a08a449588ed02fd004e21e8534801f000400c86d50046003c00986091d66016c29a4043807a1294021405b88e60212009c0130872003c29a40138002129436a87d709da0dbc473400f80ce000400c84b30fd612c42d3804b001e02fc25286d50c0610f427688e71b2603a421683031de9003e033800100321fac25884610daa008c0078a3b144e11cc009843d144200540828d268027003c00080190fd6019c2588011094a008c3cf8461144e1b5451d8469096601fc0118473000200640e18cf700b6145400984491ac101fe25287d70d8a354407c400f80ce000400c87eb096211a425980230fda180c3048eb30376003c068803f8782240a007c0190966180c30480bb0962118400886910b66169c2dd86d5001e011401f808909e2005403f8d830d7e112435a87cf04c9022600885d318fe021621c80ac80ff182400c807f053a240a033c0010032129401180a900ce01fc345823b05260a7c22c800d010a2c3406b8a2f0c1206ea042c001094a1b5401187d70076038c35d40678002006425286d50fd6019c30184c71899019e0008019094a1b5405484370fae003462686091d6600f4021c4c51e89008e00080190fd6008c09381030086019c2588a790151019e00080230086006408187eb0962000400c80a90086008c10086d5024e1f5c2528451189a1b1430489251d6635cc58340438046027c1368043010a000405484370046123c368846f0fae019c03180890d8e)) (q (ReplayFast.packedGroup 6 0x94c367831d18ea0c8c1df400f800e32ac13b848f0072152400f87bd1e86094c0ac8087113e229406e8889125a12340284009800e003c37a80390a9a02c46b9892511be356446b8d03095609dc02d884b015a1f641f78008801f001c01c854d0162237c6ac88d71a0634e41ef800700c212ac42580ad0f8e003a00fc0070a9223643ec8d6e803b25640034013886e10ec77e40098fde32d4316806e800f001c00981c3003e060c0048011003e00340098cf7000e070c00e86f9023e05940178063004a324429a8ea101a21d0c098827107a60ee44a38f091b2e3a6a017c01f003a1be4004806b003e14da004c01f000e004c0e18183005e0024012801300c6007c0068cf7000e070c00e86f9023e18840168a870aae154c0b280490c56235c01a8d3c809300b40318c91007e123c0688b0b1d62014c1e283d30d461aac3d4402f8012007c0098cf7000e070c77e8cd3084e35b2004c01f0026001c0e1801d03061be400489470c7a00d429a4009803a004c003801f0c42150c0e181830df233dc08f816505ca0024006873d1d361f5c3ec876107de32d44244009961e39f444f80091ae602c200fc01319ee001c0e1811f1e52004c0328007003e00446a78025003a03f4017843b0cc204da017c06500263f4c323802e803f004c08f8cf7000e070c00f8f28804b004c0038fba803f0784032802d023e004c67b80070386007407388d71b26338468188f1128e0094024801f00d211440278d0e80d3019404e8013015212ec4de89bb0441007e0318c91091e007c0688b0b064609c43074065800e004c0e1801d01060214032830300d21bdc32f84630c2223244528aad0142029e1f780ee80cb021400380b71a1e001c041801d0026027404286f9016e02841f781c31a7e197c087894101b20b946d3831d00c9028619180bd01b10216041809d000e004c0e1801d03c20214252842d11ae340c58783ef01420c0c07740a18106007404284a503c2027421688d71a062c3c65a800707de33844a38d9311ce231c08f801319ee070c37c80a11a1e1d9474d40a182d60b7c081409d823e004c00385430a8a2382042c083023e001c00981c3007e1fbc04283ef196a02740508001060623841958d9907b6156c31183288143001c04187ef010a0fbc65a809d0026047c67b81c302ba059a04ec61d0c2e3662042c083023e004c003801d161e0c8c44f88ab1ae6021403488e10dee0b1c5748230810b0074587889f1ae622ac1918013000e078408f8cf703861be42a284330012367415b4083823e004c67b800703863ca4041811f000e009405b8ed91281020e041811f002633dc00381c31e52078408f8013000e15143b38025129221842be86010c0e371c3cb4083823e004c67b800703860074587889f11ca00947944069800e0c0c06140658fae0f6a024c0070386066c6d88cc1041100ee7338b0e804b007437c801319ee001c0e187d90ece264439b85430165004e003801d002610dc0128011095209dc030803b1962020c46b88df1ae6094c6818d59124a23bc08c86c9063a0c8c07286d5033e3304024403b804a018413b8013086e038c7748cb0804f029c3644025802610dc00e8025088600ec2558035040e3b72012c013086e001c00e809d007612ac6588d73124a00940348026804b12ac04e8007004a021404e8013086e32c446b88c7155a3b62012c4ab002610dc658803b013a235c4638aad003a00940328d0e813b004c21b801d04ee018401d84ab196201e446b88df0352340c6ac88ef015e0c8c06e809d01c201d62478074813b001c58840278606019404e80270275005e01d874d1961004e05484b30152128c00b80a10026019429b40138026005c0508743007600b400e86f914c2118c29b88dd126602c42a181cb1b6e1d840d08c1f0e25028600b803b000e02a4251801d00d20c0c0328fcd196235cc49280a10187030c09d40a1894602763688d2280d31be42a2843511ae34fc0518d3c802f00ec00980070152128c00e848f00d201d465881e1002e14da03ac02d11ae237c6818d5911de3e7419180dd1de501a60308a81002602a4251801d0df201a401a8a61121a2374694892500e901a6030803b0a8a009421a801f11ae340c3da4013815212cc0094049996a0e22009c049000e007400986f900d214dc035c65f08c62324799853480d30074003804900261be40068a8100d21f6429b86631f56037407081b680d309dc02d820f124a243433189a4809302a425980070152128c034803b009201ac042c06501ed01ae00380a90946151405b843500d6343a037cd99109e1f5c3b08d7080d302a4251801d0076009402480651a1e3f347d68aac80cb00ec003801d002e1bdc32f8edc809300ec02e80070152128c0f08a8104ee32c4041802900d2235c46f825505be1f1c6818d59001e038405740258df21f643b385451915001e01280c9003a001c21d802b820a33d423180031261001e08f802501920074082840b00660c9467a8d3d1e0a002c00380610c7a235c4a08221182a22b405880eb0cb20adc2a182e500c9009600e8037064a198c32f865d019200cc01280a9150210a424181e1096612c42d785b10bde17d419f88d50c0a2f0a012c437003a00dc19286630cbe01bc012889f114e2a5c0318cd30199009600e80370cc6108421b806f003a) (ReplayFast.packedGroup 6 0x1dc412d8d0f0cc211dc011800d0015008e00380031a1e05a400d400b803e003a001c0090002000c005801100460bec6b580671e2e095c0498e21058a0b5432f8035001a1cc4055805900761de402181470dce00c201dc7b307d61a9c5904035800e0024001802305f638843d9865f04ae0044005802d026600bc46b8d03116a245c7d2808d195a018c6488ae08047001c0048003023a008c32f82c70dee024c01a402f805e001a011c0230a6d00c61f9884c8047002400380930006343c330843b0266235c4638d030a3500560ad862d01e5000e0038009000600f4005802305f604b46b5803101263b940338f171c42005419982c505aa02ac01d803f1f12129446b8d93116a239c024804508de1254243855511ee39b2024c00901ba03d40788909028e1de4021404580120004031802d001a2c2c04b8253031a02345ce83570f561de41f18848807f00240168031001a123c648805900a62c2c37286df129a051c0838045044d00ee21b8439015200fc257891a8063002477e85890b2a00c2011c00700060474191853500460b1c37b8663006b3b7c15a4023800614da00ac007007a23bc255889f010235cc315807c800700240038035002a002c016809300ce00ec03185470266235c6c988c71a0623c40018cd3004604d44b14003800e151c009802d1e3636a4001846f049e008c1298f2c8077001c0048093029223ba01ac009027e005600a8007058e0c8c08e86f7056a22b467081328047001c0098022802b001c00583231a1e151c0f0813311ae340c477801508a202a401a8ebd090e12c42d785b10bea0a8c5e04035800e04cc6c988f103c2151c6bd40158002001c00583230266235c68188ef00c6237c44681e10a8e00f4016811d091e324475e8b0b012e05bc129819907e2054c12582e5035209c406b83e1002a0a8c1798120804735ec75e400b801200040058ee500ce0bec6b58d4b00be095416282d70046197c3d983271136044c44f8d3108ee37dc459891506be1a740c786cf0a6a102438b4023800e0024019803d0016019c16b82551a9635ac17d8d5f113e34c46b988b3018202c40f385431cda1ebc011868306bd00ce003800900fd0096003803d09dd002e00582c70dee0092017cd7f02650096003811d0075007e0858918801f0004350869f0f563b32005c537000e05245874001800200260038009007a153405888d71a7e001c007800b007a153405888d71a0600dc0f4806c801f001c005803d0a9a02c446e88d7001234fc019400b800e00f42a680b10016235c69f80088017001c01e854d0162235c69c800b0116352c176800f11be223405d8503035a00940aa400b800e00f42a680b111ae002469f8007001e00f42a680b111be223446b8d031a72002465583df003e352c1df8503064e002c0ab802582de14da00fc007007a153405888d71a720092007c007007a153405888d70012003c00f802f1a7e01b2017c007003e00f42a680b111be223446b8d030012227450f802e803f001c01e854d0162235c0048d3f003d00ce37680a314c1003e0038009007a153405888d71a063df4003803d0a9a02c446b80090066001c01e854d0162235c69c811d05d6003a019cd3f000e00f42a680b111ae340c08d8008805f34fc1df4025823a003e37c8df88013001c004801b0dea1f7c2b34009800e00245938d9311e2235c2a6800f0dea34f43318025086e00bc29a8cd30eca3af40b78580805f001c00786f5164e235c69e8663118e00bc24b81e6805f001c02f8025086e003c0048b2711ae33844a38d030a9a1d940808da705ca34dc3eb8255049a382413886c3063a0f840dd816f01d10096003800f0dea002459388d71a7a198c019865d19c2251c2a680a9150214d425184bd0eca10f41d2810103922b8c0a080e8801f001c00f8d0f001e1ef40048b2711ae237c69c888d07be14dc009802f002a114424787ef1d7a00940b78d56805f001c2a68cab074a2e8c6108b8d005e1bb41df834d07622f5a017c0071aae2c740b7831d068e02fa00fc01f1a1d00960918e21077e0f141e383b101ae275c6cc401f800e00a402f803d164e235c46f8d0310c6007a007c00f0ec61f6400386f50a9a2d0a007cd0f001e32dc0038025005a32ac00784370012123c648854d1d7a2c2c133826119a2016422680f905de3882007c00f000e1d8c37a80a909461f645aa400f801e14da00fc6ed003e0efa012c00700be2c9c07c88d70dda0efc681801f84aa370a007c0070a9232ac07f88d88013001c012800f001212a400f85351dfa35043b2836b09660e94624401f800e007c13b84a90dea018401c8663025634f46c4401f800e12a401c87d90daa39e400f86bb10f224940d4815111ca369c02a4025801e343c0048cb7000e018401c80a90946153405888d711be34e46ac83df004a032c0974025800e1be408e8cab07be0adc18e8323034209a43e3838a803f001c13b84a900721f6436a801f0d7621e40d48054801f001c00480e300c200e4254827701aa021c057831d04a6095443a8d59115624b473c83ef196a0e141628c871af100260048007091e00b4030803904ee003c21b854d016201e446b81ab1a06066c338400f800e003c37a827700c200e40548a810946198c0958d3d00fa3a1a007c4ab000e09dc2478039001e01f406288790102))) (q (q (ReplayFast.packedGroup 5 0x14d2002c007003a09cc00b801501ca001403080b8800b0024002801b006a007200ac001000e001400e8d0f002a00b401d8e008037001c000801d0362006400a81a1002e00e41348efd196a12a4669809b0d6e020402b86e3022e356a002c009003a001401888c91a620082002c001000e005c21f801d013206c401c801b0952198c69088751126222420e8005191900760038001002a068400b801d01be018401c8277095214d405788751ae618aa018c0d3002d007600b801100020054134801700ee0684254801d0c061b54018887111ce00cc6b284e48063001c000801d002e12a400a827700c200e405780cb01ba153c2378da4803b001c0048001002a09a46b48061025206841f78cb5071a0e2416282df063a1c8c37b8e64802b002400e80170062005200ec0090002001c00e8129002e038c02e8039095209dc0488f968067180c36a84ec802f00040038017006600dc701803b8dee1b7201bc001006e380a01acd13004100ce003805d002e06c413c80c70012001c00b827900ba06c401c80a9094602d4018c17110e5005e0048001000e005c01880330a6a01f409c4033801200040038d6900621bdc2558017007204cc017865f00e900c629b800700120004255801704ee35a409480390a8e04cc46f8d7300ea223449280cf0d921b443b8810c802f000400480071ad2005c00e84430082343a00ec0090002001c255805d025200e4005813311ae237c6818d59000e017401c8277049a01c4057401780020024003805d025200e4014800b002e011c4d24015800e06c401c81628017001c3a6813280073c4c0034001800e005400081270a6a000c190827500163af40d6816f007a151c09988d711be340c446828104a100560048031003a00cc3d9800b00220004648800300c600b400a843704ea0c8412b8709049611bc69880971166023200ac007003a00cc3d9800b000200446488661002a00f400180a9094609d419082570496227c6988d73122a042421840318012001c0198015000600643bc80308067005429b401d800e002c00a8003003200f400680010642006c33180331f12129446b8d031b920072019cc91091e1fbc0294031814a03ea00ac0090002000c01980110cc20054018817c802b001c00c80bb1a0200f42a3813311ae237c463888d1db600146cf80148067001c0018321011e006a018c00700060b9c43b400b800e00f4003800303620c842558080800300cc29a80011a0a002a000c0090002001c001801904ea0c8402f8ca1113e340c6b988bd0046003401e8779018202c40f387ef024a21340a6814b0705008e09980068017002400180190036) (ReplayFast.packedGroup 4 0xe00a80050002002400b801b005a000c0088c9100c6068404a82531d0a11bc6b48661001604447d381148037002c29a4017801614d40008009000e000c6b4803d0052198400a805f0095005629b800b8012001400080070a8e00f4001800b034200b46b48129002204cc0098e851bea235c46f8d0f1f9a11bc49b88c71a06223433080150836350c017816f0559002e0008009001635a40018d0f0027197c37b802e801700240008007000604a40124003800e000400280091ad2000c01e800b0dee004c01681a104d214d46fa866308723bfa009c0030a6a001c004800100be35a4001800b0dee00f40948d528017000400487e280070004002800b00c6004c01681a104d2244c04a8df508de334c06e8db10c0a114405484a31b22000a005c0090002001c00b801b1a1e10f42a3803d00be04a4060800b11ae364c69c8d0311ce23c40108cb50039008600384a5087a00f4301803300e6369200dc0070a8e00f4014847303da006a00ecd7b000e000400280091ad204a41f68dc7037603bc1728b1280370024000843b0df619ac6a68d350ec20b8a00bc00700120004094803d0a8e078409988d711be364c681888d11e2005c0b7815302ae15fc0d482e50c0e029a00bc001000a022200aca51000b001c00e800504e606c400b80391a3e)) (q (ReplayFast.packedGroup 3 0x14000800f086e005c09988d71a06004c6af8063024e0332009c001000e0054001813311ae34e404c8840801f003c29a80030012003c00980111dfa061444f8d730045004e00280150002002400780a9150214ec25784ad002614ac6d0400f802a001c00280030002002400580a90946198c00b800f002205dc21c8cb500c600b40d0826904ea033404f809508de1b3c06e8026801f005400180050012000433184af095a00640268d6b01d90036004800b002a1de4006866308ee007c00740198002002400587ef196a027a007c259001d005e004800100060054331843b005601ea00ac00300020014036400b8032) (q (ReplayFast.packedGroup 1 0x140078013000e110c00c8663001a01347014007800e000400180090016004c01e800f086e00442528f45196a35cc13a809f124a1862009c0070012) (ReplayFast.packedGroup 0 0xa80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529140 : (runProg 6 (evenMask 217) (s529140,get4 s529140 0) p529140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h35 h55 h76 h106
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u55 (R u49 (R u35 Z2587 35) 49) 55)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u74 := (R Z5875 u10 10)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3268,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,Z4809,Z812,Z812⟩,⟨Z1654,Z5750,Z1654,Z1654⟩,Z2435⟩,⟨⟨Z271,Z3395,Z271,Z271⟩,⟨(R (R Z1178 u85 85) u119 119),(R Z5044 u76 76),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z1954,Z5882,Z1954,Z1954⟩,(R u84 Z2661 84)⟩,⟨⟨Z389,Z3760,Z389,Z389⟩,⟨Z1383,Z5322,Z1383,Z1383⟩,Z2065,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z654 109),Z4238,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1546,Z5518,Z1546,Z1546⟩,(R Z2266 u42 42),Z3089⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z968 84),Z4863,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u106 Z1749 106),Z5777,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2473⟩,⟨⟨Z300,Z3522,Z300,Z300⟩,⟨Z1232,Z5127,Z1232,Z1232⟩,Z1976,(R Z2759 u53 53)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3818,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u21 Z1449 21),Z5380,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2082,(R u106 Z2989 106)⟩,⟨⟨(R u74 Z714 74),Z4474,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1571,Z5607,Z1571,Z1571⟩,(R u45 Z2312 45),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3308,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1020 84),Z4897,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1844,Z5815,Z1844,Z1844⟩,(R u113 Z2507 113)⟩,⟨⟨Z336,Z3610,Z336,Z336⟩,⟨Z1286,Z5211,Z1286,Z1286⟩,Z2033,(R u55 Z2797 55)⟩,⟨⟨Z518,Z3852,Z518,Z518⟩,⟨Z1500,Z5435,Z1500,Z1500⟩,(R u106 Z2183 106),Z3030⟩,⟨⟨Z764,Z4572,Z764,Z764⟩,⟨Z1588,Z5666,Z1588,Z1588⟩,Z2329,Z3198⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3326,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1118,(R Z4986 u76 76),Z1118,Z1118⟩,⟨(R u109 Z1899 109),Z5859,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u49 Z2528 49)⟩,⟨⟨Z355,Z3654,Z355,Z355⟩,⟨(R u74 Z1334 74),Z5269,(R u74 Z1334 74),(R u74 Z1334 74)⟩,Z2049,Z2880⟩,⟨⟨Z557,Z3888,Z557,Z557⟩,⟨Z1526,Z5462,Z1526,Z1526⟩,(R Z2237 u99 99),Z3052⟩,⟨⟨Z783,Z4720,Z783,Z783⟩,⟨Z1605,Z5723,Z1605,Z1605⟩,(R u45 Z2384 45),Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3272,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z824 u76 76),Z4822,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1658,Z5755,Z1658,Z1658⟩,Z2455⟩,⟨⟨Z281,Z3425,Z281,Z281⟩,⟨(R u20 Z1188 20),(R Z5051 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1962,Z5888,Z1962,Z1962⟩,(R u84 Z2672 84)⟩,⟨⟨Z395,Z3765,Z395,Z395⟩,⟨Z1392,Z5352,Z1392,Z1392⟩,Z2069,Z2950⟩,⟨⟨(R u109 Z664 109),Z4322,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1550,Z5541,Z1550,Z1550⟩,(R u106 Z2270 106),Z3097⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3291,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1002 20),Z4872,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1761,Z5784,Z1761,Z1761⟩,Z2479⟩,⟨⟨Z320,Z3555,Z320,Z320⟩,⟨Z1241,Z5147,Z1241,Z1241⟩,(R u55 Z1987 55),Z2774⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1476,Z5393,Z1476,Z1476⟩,(R u106 (R u74 Z2166 74) 106),Z3003⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨Z1576,Z5630,Z1576,Z1576⟩,(R u109 Z2316 109),Z3153⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3313,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4902,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1858,Z5825,Z1858,Z1858⟩,(R u113 Z2511 113)⟩,⟨⟨Z343,Z3632,Z343,Z343⟩,⟨Z1315,Z5219,Z1315,Z1315⟩,Z2037,(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨⟨Z524,Z3856,Z524,Z524⟩,⟨Z1508,Z5446,Z1508,Z1508⟩,Z2199,Z3034⟩,⟨⟨Z770,Z4606,Z770,Z770⟩,⟨Z1592,Z5683,Z1592,Z1592⟩,(R u45 Z2338 45),Z3204⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3373,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1122,(R Z5007 u76 76),Z1122,Z1122⟩,⟨(R u109 Z1912 109),Z5865,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2551 113)⟩,⟨⟨Z375,Z3690,Z375,Z375⟩,⟨Z1354,Z5286,Z1354,Z1354⟩,Z2053,(R Z2887 u119 119)⟩,⟨⟨(R Z561 u76 76),Z4012,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1530,Z5480,Z1530,Z1530⟩,(R Z2241 u99 99),Z3064⟩,⟨⟨Z787,Z4753,Z787,Z787⟩,⟨Z1616,Z5729,Z1616,Z1616⟩,(R u45 Z2394 45),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3276,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z828 u76 76),Z4845,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1712,Z5760,Z1712,Z1712⟩,Z2460⟩,⟨⟨Z291,Z3433,Z291,Z291⟩,⟨(R u84 Z1214 84),Z5062,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z1967,(R u113 Z2713 113)⟩,⟨⟨Z401,Z3773,Z401,Z401⟩,⟨(R u84 Z1425 84),Z5367,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2074,(R Z2969 u42 42)⟩,⟨⟨(R Z693 u10 10),Z4366,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1555,Z5576,Z1555,Z1555⟩,(R u106 Z2279 106),Z3102⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3296,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1011 84),Z4879,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u51 51),Z5792,(R (R u35 (R Z1788 u33 33) 35) u51 51),(R (R u35 (R Z1788 u33 33) 35) u51 51)⟩,Z2483⟩,⟨⟨Z324,Z3561,Z324,Z324⟩,⟨(R Z1257 u17 17),Z5167,(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R (R Z2024 u99 99) u119 119),Z2781⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3830,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1485,Z5407,Z1485,Z1485⟩,(R u106 (R u74 Z2175 74) 106),Z3011⟩,⟨⟨Z741,Z4546,Z741,Z741⟩,⟨Z1580,Z5646,Z1580,Z1580⟩,(R u109 Z2321 109),Z3173⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3317,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),(R Z4941 u76 76),(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R Z1865 u99 99),Z5830,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z347,Z3639,Z347,Z347⟩,⟨(R u74 Z1320 74),Z5248,(R u74 Z1320 74),(R u74 Z1320 74)⟩,Z2041,(R u55 Z2842 55)⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,⟨Z1516,Z5452,Z1516,Z1516⟩,Z2218,Z3043⟩,⟨⟨Z774,Z4634,Z774,Z774⟩,⟨Z1596,Z5704,Z1596,Z1596⟩,(R u109 Z2359 109),Z3208⟩⟩,⟨⟨⟨Z259,Z3382,Z259,Z259⟩,⟨Z1129,(R Z5013 u76 76),Z1129,Z1129⟩,⟨Z1936,Z5872,Z1936,Z1936⟩,(R u113 Z2557 113)⟩,⟨⟨Z380,Z3725,Z380,Z380⟩,⟨Z1370,Z5300,Z1370,Z1370⟩,Z2057,Z2892⟩,⟨⟨(R Z586 u10 10),Z4034,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1536,Z5487,Z1536,Z1536⟩,Z2251,Z3079⟩,⟨⟨Z791,Z4784,Z791,Z791⟩,⟨Z1638,Z5742,Z1638,Z1638⟩,(R u109 Z2411 109),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3280,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4857,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1734 u33 33) u42 42),Z5765,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,Z2468⟩,⟨⟨Z296,Z3452,Z296,Z296⟩,⟨(R u84 Z1221 84),Z5090,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z1972,Z2751⟩,⟨⟨Z405,Z3813,Z405,Z405⟩,⟨(R u84 Z1438 84),Z5371,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2078,(R u106 Z2984 106)⟩,⟨⟨(R u74 Z702 74),Z4402,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1561,Z5602,Z1561,Z1561⟩,(R Z2293 u76 76),(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3302,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1016 84),Z4893,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u35 Z1819 35),Z5807,(R u35 Z1819 35),(R u35 Z1819 35)⟩,Z2487⟩,⟨⟨Z331,Z3602,Z331,Z331⟩,⟨Z1273,Z5186,Z1273,Z1273⟩,(R (R Z2029 u99 99) u119 119),Z2785⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z3847,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1496,Z5415,Z1496,Z1496⟩,(R u106 Z2179 106),(R Z3023 u51 51)⟩,⟨⟨Z757,Z4560,Z757,Z757⟩,⟨Z1584,Z5658,Z1584,Z1584⟩,(R u109 Z2325 109),Z3189⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3321,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u21 Z1086 21),(R Z4962 u76 76),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R Z1869 u99 99),Z5835,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u113 Z2519 113)⟩,⟨⟨Z351,Z3645,Z351,Z351⟩,⟨(R u74 Z1326 74),Z5265,(R u74 Z1326 74),(R u74 Z1326 74)⟩,Z2045,Z2854⟩,⟨⟨Z537,Z3880,Z537,Z537⟩,⟨Z1522,Z5458,Z1522,Z1522⟩,Z2225,Z3048⟩,⟨⟨Z778,Z4694,Z778,Z778⟩,⟨Z1601,Z5712,Z1601,Z1601⟩,(R u109 Z2363 109),(R u55 Z3216 55)⟩⟩,⟨⟨⟨Z263,Z3388,Z263,Z263⟩,⟨(R u55 Z1149 55),(R Z5025 u76 76),(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1946,Z5877,Z1946,Z1946⟩,(R (R Z2626 u99 99) u119 119)⟩,⟨⟨Z384,Z3730,Z384,Z384⟩,⟨Z1379,Z5311,Z1379,Z1379⟩,Z2061,(R u49 Z2908 49)⟩,⟨⟨Z590,Z4170,Z590,Z590⟩,⟨Z1540,Z5505,Z1540,Z1540⟩,Z2261,Z3084⟩,⟨⟨Z797,Z4801,Z797,Z797⟩,⟨Z1646,Z5746,Z1646,Z1646⟩,(R u109 Z2421 109),(R Z3262 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3269,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z813,Z4810,Z813,Z813⟩,⟨Z1655,Z5751,Z1655,Z1655⟩,Z2452⟩,⟨⟨Z272,Z3399,Z272,Z272⟩,⟨(R (R Z1179 u85 85) u119 119),(R Z5046 u76 76),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z1956,Z5884,Z1956,Z1956⟩,(R u84 Z2663 84)⟩,⟨⟨Z392,Z3761,Z392,Z392⟩,⟨Z1386,Z5326,Z1386,Z1386⟩,Z2066,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z657 109),Z4254,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1547,Z5519,Z1547,Z1547⟩,Z2267,Z3090⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z969 84),Z4864,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1751,Z5778,Z1751,Z1751⟩,Z2475⟩,⟨⟨Z308,Z3524,Z308,Z308⟩,⟨Z1235,Z5129,Z1235,Z1235⟩,Z1977,Z2764⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3820,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u21 Z1452 21),Z5386,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u109 (R u106 Z2110 106) 109),(R u106 Z2991 106)⟩,⟨⟨(R u74 Z715 74),Z4476,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1573,Z5611,Z1573,Z1573⟩,(R u109 Z2313 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3310,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1021 84),Z4898,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1855,Z5816,Z1855,Z1855⟩,(R u113 Z2508 113)⟩,⟨⟨Z340,Z3612,Z340,Z340⟩,⟨Z1287,Z5214,Z1287,Z1287⟩,Z2034,(R u55 Z2807 55)⟩,⟨⟨Z519,Z3853,Z519,Z519⟩,⟨Z1505,Z5438,Z1505,Z1505⟩,Z2189,Z3031⟩,⟨⟨Z767,Z4584,Z767,Z767⟩,⟨Z1589,Z5667,Z1589,Z1589⟩,(R u45 Z2331 45),Z3199⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3327,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1119,(R Z4990 u76 76),Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z5860,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2530 49)⟩,⟨⟨Z357,Z3661,Z357,Z357⟩,⟨Z1336,Z5271,Z1336,Z1336⟩,Z2050,Z2881⟩,⟨⟨Z558,Z3889,Z558,Z558⟩,⟨Z1527,Z5463,Z1527,Z1527⟩,Z2238,Z3053⟩,⟨⟨Z784,Z4724,Z784,Z784⟩,⟨Z1606,Z5724,Z1606,Z1606⟩,(R u45 Z2385 45),Z3238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3273,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z825 u76 76),Z4833,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5756,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2456⟩,⟨⟨Z286,Z3427,Z286,Z286⟩,⟨(R u20 Z1201 20),(R Z5052 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1963,Z5889,Z1963,Z1963⟩,(R u84 Z2673 84)⟩,⟨⟨Z397,Z3767,Z397,Z397⟩,⟨(R u20 Z1402 20),Z5363,(R u20 Z1402 20),(R u20 Z1402 20)⟩,Z2070,Z2964⟩,⟨⟨Z665,Z4328,Z665,Z665⟩,⟨Z1551,Z5543,Z1551,Z1551⟩,(R u106 Z2271 106),Z3099⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3292,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1008 84),Z4875,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u35 Z1770 35),Z5785,(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2480⟩,⟨⟨Z321,Z3557,Z321,Z321⟩,⟨Z1242,Z5149,Z1242,Z1242⟩,(R u55 (R u35 Z1996 35) 55),Z2775⟩,⟨⟨(R u65 Z447 65),Z3824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1477,Z5394,Z1477,Z1477⟩,(R u106 (R u74 Z2171 74) 106),Z3005⟩,⟨⟨Z729,Z4534,Z729,Z729⟩,⟨Z1577,Z5643,Z1577,Z1577⟩,(R u109 Z2318 109),Z3158⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3314,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),(R Z4924 u76 76),(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1859,Z5826,Z1859,Z1859⟩,(R u113 Z2512 113)⟩,⟨⟨Z344,Z3633,Z344,Z344⟩,⟨(R u74 Z1317 74),Z5220,(R u74 Z1317 74),(R u74 Z1317 74)⟩,Z2038,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨Z525,Z3857,Z525,Z525⟩,⟨Z1509,Z5449,Z1509,Z1509⟩,(R u35 Z2204 35),Z3035⟩,⟨⟨Z771,Z4608,Z771,Z771⟩,⟨Z1593,Z5697,Z1593,Z1593⟩,(R u109 (R u106 Z2356 106) 109),Z3205⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3376,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1123 u85 85),(R Z5008 u76 76),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u109 Z1917 109),Z5867,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2553 113)⟩,⟨⟨Z377,Z3692,Z377,Z377⟩,⟨Z1357,Z5287,Z1357,Z1357⟩,Z2054,(R Z2889 u119 119)⟩,⟨⟨(R Z562 u76 76),Z4026,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1533,Z5483,Z1533,Z1533⟩,Z2242,Z3073⟩,⟨⟨Z788,Z4764,Z788,Z788⟩,⟨Z1622,Z5730,Z1622,Z1622⟩,(R u45 Z2396 45),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3277,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u76 76),Z4854,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1724,Z5762,Z1724,Z1724⟩,Z2461⟩,⟨⟨Z293,Z3434,Z293,Z293⟩,⟨(R u84 Z1215 84),Z5064,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z1969,Z2734⟩,⟨⟨Z402,Z3774,Z402,Z402⟩,⟨(R u84 Z1429 84),Z5368,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2075,(R Z2970 u42 42)⟩,⟨⟨(R Z694 u10 10),Z4374,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1556,Z5593,Z1556,Z1556⟩,(R u106 Z2280 106),Z3103⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3298,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1013 84),Z4880,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u51 51),Z5793,(R (R u35 (R Z1789 u33 33) 35) u51 51),(R (R u35 (R Z1789 u33 33) 35) u51 51)⟩,Z2484⟩,⟨⟨Z325,Z3598,Z325,Z325⟩,⟨(R Z1259 u17 17),Z5169,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R (R Z2026 u99 99) u119 119),Z2782⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3842,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1486,Z5408,Z1486,Z1486⟩,(R u106 Z2176 106),Z3018⟩,⟨⟨Z753,Z4548,Z753,Z753⟩,⟨Z1581,Z5648,Z1581,Z1581⟩,(R u109 Z2322 109),Z3176⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3318,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1076,(R Z4954 u76 76),Z1076,Z1076⟩,⟨(R Z1866 u99 99),Z5831,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u113 Z2516 113)⟩,⟨⟨Z348,Z3641,Z348,Z348⟩,⟨Z1321,Z5260,Z1321,Z1321⟩,Z2042,(R u55 Z2843 55)⟩,⟨⟨Z534,Z3866,Z534,Z534⟩,⟨Z1518,Z5453,Z1518,Z1518⟩,Z2219,Z3044⟩,⟨⟨Z775,Z4638,Z775,Z775⟩,⟨Z1597,Z5708,Z1597,Z1597⟩,(R u109 (R u106 Z2360 106) 109),Z3209⟩⟩,⟨⟨⟨Z260,Z3384,Z260,Z260⟩,⟨(R u21 Z1143 21),(R Z5015 u76 76),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1937,Z5873,Z1937,Z1937⟩,(R u113 Z2558 113)⟩,⟨⟨Z381,Z3726,Z381,Z381⟩,⟨Z1371,Z5302,Z1371,Z1371⟩,Z2058,Z2893⟩,⟨⟨(R Z587 u10 10),(R Z4080 u76 76),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1537,Z5499,Z1537,Z1537⟩,Z2252,Z3080⟩,⟨⟨Z792,Z4787,Z792,Z792⟩,⟨Z1641,Z5743,Z1641,Z1641⟩,(R u109 Z2412 109),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3281,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4858,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1735 u33 33),Z5766,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2469⟩,⟨⟨Z297,Z3517,Z297,Z297⟩,⟨(R u84 Z1225 84),Z5091,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z1973,(R Z2755 u53 53)⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨(R Z1443 u76 76),Z5372,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2079,Z2985⟩,⟨⟨(R u74 Z708 74),Z4450,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1562,Z5603,Z1562,Z1562⟩,(R u45 Z2297 45),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3304,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1017 84),Z4894,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u35 Z1820 35),Z5810,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u49 Z2492 49)⟩,⟨⟨Z333,Z3604,Z333,Z333⟩,⟨Z1282,Z5191,Z1282,Z1282⟩,Z2030,Z2786⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨(R Z1497 u85 85),Z5416,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u106 (R u74 Z2180 74) 106),(R Z3024 u51 51)⟩,⟨⟨Z758,Z4566,Z758,Z758⟩,⟨Z1585,Z5659,Z1585,Z1585⟩,(R u109 Z2326 109),Z3193⟩⟩,⟨⟨⟨Z194,Z3322,Z194,Z194⟩,⟨Z1096,(R Z4964 u76 76),Z1096,Z1096⟩,⟨Z1870,Z5836,Z1870,Z1870⟩,(R u113 Z2521 113)⟩,⟨⟨Z352,Z3647,Z352,Z352⟩,⟨(R u74 Z1330 74),Z5266,(R u74 Z1330 74),(R u74 Z1330 74)⟩,Z2046,Z2866⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,⟨Z1523,Z5459,Z1523,Z1523⟩,Z2231,Z3049⟩,⟨⟨Z779,Z4698,Z779,Z779⟩,⟨Z1602,Z5713,Z1602,Z1602⟩,(R u109 Z2364 109),Z3218⟩⟩,⟨⟨⟨Z267,Z3390,Z267,Z267⟩,⟨Z1163,(R Z5028 u76 76),Z1163,Z1163⟩,⟨Z1948,Z5879,Z1948,Z1948⟩,(R u20 Z2646 20)⟩,⟨⟨Z386,Z3732,Z386,Z386⟩,⟨Z1380,Z5315,Z1380,Z1380⟩,Z2062,(R u113 Z2921 113)⟩,⟨⟨(R Z591 u10 10),Z4212,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1541,Z5507,Z1541,Z1541⟩,Z2262,Z3085⟩,⟨⟨Z805,Z4802,Z805,Z805⟩,⟨Z1648,Z5747,Z1648,Z1648⟩,(R u109 Z2422 109),(R Z3263 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3270,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z818,Z4811,Z818,Z818⟩,⟨Z1656,Z5752,Z1656,Z1656⟩,Z2453⟩,⟨⟨Z273,Z3422,Z273,Z273⟩,⟨(R Z1180 u119 119),(R Z5047 u76 76),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1957,Z5885,Z1957,Z1957⟩,(R u84 Z2664 84)⟩,⟨⟨Z393,Z3763,Z393,Z393⟩,⟨Z1387,Z5329,Z1387,Z1387⟩,Z2067,(R u113 Z2939 113)⟩,⟨⟨(R u109 Z659 109),Z4270,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1548,Z5520,Z1548,Z1548⟩,(R Z2268 u42 42),Z3091⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3287,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z970 84),Z4870,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u106 Z1752 106),Z5779,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2476⟩,⟨⟨Z309,Z3525,Z309,Z309⟩,⟨Z1236,Z5144,Z1236,Z1236⟩,(R u55 (R u35 Z1983 35) 55),Z2772⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3821,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u21 Z1458 21),Z5389,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u109 (R u106 Z2116 106) 109),Z2994⟩,⟨⟨(R u74 Z716 74),Z4516,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1574,Z5627,Z1574,Z1574⟩,(R u109 Z2314 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3311,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1022 84),Z4899,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1856,Z5823,Z1856,Z1856⟩,(R u113 Z2509 113)⟩,⟨⟨Z341,Z3613,Z341,Z341⟩,⟨Z1288,Z5217,Z1288,Z1288⟩,Z2035,(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨⟨Z521,Z3854,Z521,Z521⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,(R u35 Z2197 35),Z3032⟩,⟨⟨Z768,Z4598,Z768,Z768⟩,⟨Z1590,Z5671,Z1590,Z1590⟩,(R u45 Z2332 45),Z3201⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3328,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1120,(R Z5004 u76 76),Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z5863,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2549 113)⟩,⟨⟨Z362,Z3672,Z362,Z362⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,Z2051,Z2882⟩,⟨⟨(R Z559 u76 76),Z3890,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1528,Z5465,Z1528,Z1528⟩,(R Z2239 u99 99),Z3055⟩,⟨⟨Z785,(R Z4746 u76 76),Z785,Z785⟩,⟨Z1609,Z5727,Z1609,Z1609⟩,(R u45 Z2386 45),Z3241⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3274,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z826 u76 76),Z4834,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5757,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2457⟩,⟨⟨Z287,Z3430,Z287,Z287⟩,⟨(R u84 Z1209 84),(R Z5053 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1965,Z5890,Z1965,Z1965⟩,(R u84 Z2674 84)⟩,⟨⟨Z399,Z3769,Z399,Z399⟩,⟨(R u20 Z1408 20),Z5364,(R u20 Z1408 20),(R u20 Z1408 20)⟩,Z2072,(R Z2967 u42 42)⟩,⟨⟨Z671,Z4350,Z671,Z671⟩,⟨Z1552,Z5545,Z1552,Z1552⟩,Z2273,Z3100⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3293,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1009 84),Z4877,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5787,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,Z2481⟩,⟨⟨Z322,Z3559,Z322,Z322⟩,⟨Z1248,Z5151,Z1248,Z1248⟩,Z2007,Z2776⟩,⟨⟨(R u65 Z449 65),Z3825,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,Z5395,Z1479,Z1479⟩,(R u106 (R u74 Z2172 74) 106),Z3006⟩,⟨⟨Z730,Z4536,Z730,Z730⟩,⟨Z1578,Z5644,Z1578,Z1578⟩,(R u109 Z2319 109),Z3169⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3315,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),(R Z4926 u76 76),(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨Z1861,Z5828,Z1861,Z1861⟩,(R u113 Z2513 113)⟩,⟨⟨Z345,Z3635,Z345,Z345⟩,⟨Z1318,Z5221,Z1318,Z1318⟩,Z2039,(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨⟨Z528,Z3858,Z528,Z528⟩,⟨Z1513,Z5450,Z1513,Z1513⟩,(R u35 Z2209 35),Z3037⟩,⟨⟨Z772,Z4630,Z772,Z772⟩,⟨Z1594,Z5698,Z1594,Z1594⟩,(R u109 Z2357 109),Z3206⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3378,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1124 u85 85),(R Z5010 u76 76),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1920,Z5870,Z1920,Z1920⟩,(R u113 Z2554 113)⟩,⟨⟨Z378,Z3694,Z378,Z378⟩,⟨Z1360,Z5288,Z1360,Z1360⟩,Z2055,(R Z2890 u119 119)⟩,⟨⟨Z564,Z4030,Z564,Z564⟩,⟨Z1534,Z5484,Z1534,Z1534⟩,Z2248,Z3077⟩,⟨⟨Z789,Z4769,Z789,Z789⟩,⟨Z1635,Z5731,Z1635,Z1635⟩,(R u109 Z2409 109),Z3250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3278,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4855,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,Z5763,Z1725,Z1725⟩,Z2466⟩,⟨⟨Z294,Z3436,Z294,Z294⟩,⟨(R u84 Z1219 84),Z5072,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z1970,Z2748⟩,⟨⟨Z403,Z3810,Z403,Z403⟩,⟨(R u84 Z1431 84),Z5369,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2076,(R Z2971 u42 42)⟩,⟨⟨(R Z697 u10 10),Z4386,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1557,Z5596,Z1557,Z1557⟩,(R u106 Z2282 106),Z3104⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3299,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1014 84),Z4889,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u51 51),Z5802,(R (R u35 (R Z1791 u33 33) 35) u51 51),(R (R u35 (R Z1791 u33 33) 35) u51 51)⟩,Z2485⟩,⟨⟨Z326,Z3599,Z326,Z326⟩,⟨(R Z1260 u17 17),Z5182,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R Z2027 u119 119),Z2783⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3843,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R Z1494 u85 85),Z5411,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u106 (R u74 Z2177 74) 106),(R Z3020 u51 51)⟩,⟨⟨Z755,Z4552,Z755,Z755⟩,⟨Z1582,Z5649,Z1582,Z1582⟩,(R u109 Z2323 109),Z3185⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3319,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u21 Z1084 21),(R Z4955 u76 76),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R Z1867 u99 99),Z5832,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u113 Z2517 113)⟩,⟨⟨Z349,Z3642,Z349,Z349⟩,⟨(R u74 Z1322 74),Z5263,(R u74 Z1322 74),(R u74 Z1322 74)⟩,Z2043,(R u55 Z2848 55)⟩,⟨⟨Z535,Z3868,Z535,Z535⟩,⟨Z1519,Z5454,Z1519,Z1519⟩,Z2221,Z3046⟩,⟨⟨Z776,Z4640,Z776,Z776⟩,⟨Z1598,Z5709,Z1598,Z1598⟩,(R u109 (R u106 Z2361 106) 109),Z3210⟩⟩,⟨⟨⟨Z261,Z3385,Z261,Z261⟩,⟨(R u55 (R u21 Z1144 21) 55),(R Z5016 u76 76),(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨Z1940,Z5874,Z1940,Z1940⟩,(R u113 Z2603 113)⟩,⟨⟨Z382,Z3727,Z382,Z382⟩,⟨Z1377,Z5308,Z1377,Z1377⟩,Z2059,(R u49 Z2895 49)⟩,⟨⟨(R Z588 u10 10),(R Z4084 u76 76),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1538,Z5502,Z1538,Z1538⟩,Z2259,Z3081⟩,⟨⟨Z794,Z4788,Z794,Z794⟩,⟨Z1642,Z5744,Z1642,Z1642⟩,(R u109 Z2419 109),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3282,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4859,Z934,Z934⟩,⟨(R (R Z1736 u33 33) u42 42),Z5775,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2470⟩,⟨⟨Z298,Z3519,Z298,Z298⟩,⟨(R u84 Z1226 84),Z5098,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1974,(R Z2756 u53 53)⟩,⟨⟨(R u1 Z420 1),Z3816,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,Z5374,Z1447,Z1447⟩,Z2080,(R u106 Z2986 106)⟩,⟨⟨(R u74 Z709 74),Z4470,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1563,Z5605,Z1563,Z1563⟩,(R u45 Z2298 45),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3306,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z1018 84),Z4895,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u35 Z1823 35),Z5812,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u51 51) u53 53)⟩,⟨⟨Z334,Z3608,Z334,Z334⟩,⟨Z1283,Z5197,Z1283,Z1283⟩,Z2031,(R u55 Z2795 55)⟩,⟨⟨Z515,Z3849,Z515,Z515⟩,⟨(R Z1498 u85 85),Z5419,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u106 (R u74 Z2181 74) 106),(R Z3025 u51 51)⟩,⟨⟨Z759,Z4568,Z759,Z759⟩,⟨Z1586,Z5661,Z1586,Z1586⟩,(R u109 Z2327 109),Z3195⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3324,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,(R Z4965 u76 76),Z1116,Z1116⟩,⟨(R u45 Z1873 45),Z5853,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2522⟩,⟨⟨Z353,Z3649,Z353,Z353⟩,⟨(R u74 Z1331 74),Z5267,(R u74 Z1331 74),(R u74 Z1331 74)⟩,Z2047,Z2877⟩,⟨⟨Z555,Z3885,Z555,Z555⟩,⟨Z1524,Z5460,Z1524,Z1524⟩,Z2234,Z3050⟩,⟨⟨Z780,Z4706,Z780,Z780⟩,⟨Z1603,Z5715,Z1603,Z1603⟩,(R u109 Z2365 109),(R u55 Z3220 55)⟩⟩,⟨⟨⟨Z268,Z3393,Z268,Z268⟩,⟨Z1172,(R Z5031 u76 76),Z1172,Z1172⟩,⟨Z1951,Z5880,Z1951,Z1951⟩,(R u20 Z2647 20)⟩,⟨⟨Z387,Z3739,Z387,Z387⟩,⟨Z1381,Z5316,Z1381,Z1381⟩,Z2063,(R u113 Z2928 113)⟩,⟨⟨(R u45 Z628 45),Z4216,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1542,Z5508,Z1542,Z1542⟩,(R Z2263 u42 42),Z3086⟩,⟨⟨Z807,Z4804,Z807,Z807⟩,⟨Z1652,Z5748,Z1652,Z1652⟩,(R u109 Z2423 109),Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3271,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z819,Z4812,Z819,Z819⟩,⟨Z1657,Z5753,Z1657,Z1657⟩,Z2454⟩,⟨⟨Z277,Z3424,Z277,Z277⟩,⟨(R (R Z1181 u85 85) u119 119),(R Z5050 u76 76),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z1960,Z5886,Z1960,Z1960⟩,(R u84 Z2670 84)⟩,⟨⟨Z394,Z3764,Z394,Z394⟩,⟨Z1388,Z5341,Z1388,Z1388⟩,Z2068,Z2946⟩,⟨⟨(R u109 Z660 109),Z4272,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1549,Z5540,Z1549,Z1549⟩,(R u106 Z2269 106),Z3095⟩⟩,⟨⟨⟨Z35,Z3288,Z35,Z35⟩,⟨Z988,Z4871,Z988,Z988⟩,⟨(R u106 Z1753 106),Z5780,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2478⟩,⟨⟨Z310,Z3553,Z310,Z310⟩,⟨Z1239,Z5146,Z1239,Z1239⟩,(R u35 Z1984 35),Z2773⟩,⟨⟨(R u65 Z443 65),Z3822,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1474,Z5392,Z1474,Z1474⟩,(R u106 Z2165 106),Z2999⟩,⟨⟨Z721,Z4520,Z721,Z721⟩,⟨Z1575,Z5628,Z1575,Z1575⟩,(R u109 Z2315 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3312,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1025 21),Z4900,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1857,Z5824,Z1857,Z1857⟩,(R u113 Z2510 113)⟩,⟨⟨Z342,Z3620,Z342,Z342⟩,⟨Z1295,Z5218,Z1295,Z1295⟩,Z2036,(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨⟨Z522,Z3855,Z522,Z522⟩,⟨Z1507,Z5444,Z1507,Z1507⟩,(R u35 Z2198 35),Z3033⟩,⟨⟨Z769,Z4602,Z769,Z769⟩,⟨Z1591,Z5679,Z1591,Z1591⟩,(R u45 Z2333 45),Z3202⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3372,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,(R Z5006 u76 76),Z1121,Z1121⟩,⟨(R u109 Z1911 109),Z5864,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2550 113)⟩,⟨⟨Z368,Z3689,Z368,Z368⟩,⟨Z1353,Z5281,Z1353,Z1353⟩,Z2052,Z2886⟩,⟨⟨(R Z560 u76 76),Z4008,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1529,Z5477,Z1529,Z1529⟩,(R Z2240 u99 99),Z3058⟩,⟨⟨Z786,(R Z4747 u76 76),Z786,Z786⟩,⟨Z1610,Z5728,Z1610,Z1610⟩,(R u45 Z2393 45),Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3275,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z827,Z4838,Z827,Z827⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5758,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2459⟩,⟨⟨Z288,Z3432,Z288,Z288⟩,⟨(R u84 Z1213 84),Z5058,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1966,(R u113 Z2712 113)⟩,⟨⟨Z400,Z3771,Z400,Z400⟩,⟨(R u20 Z1414 20),Z5365,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2073,Z2968⟩,⟨⟨Z685,Z4354,Z685,Z685⟩,⟨Z1553,Z5561,Z1553,Z1553⟩,Z2274,Z3101⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3295,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),Z4878,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5790,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,Z2482⟩,⟨⟨Z323,Z3560,Z323,Z323⟩,⟨(R Z1256 u17 17),Z5164,(R Z1256 u17 17),(R Z1256 u17 17)⟩,Z2012,Z2780⟩,⟨⟨(R u65 Z452 65),Z3829,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,Z5406,Z1480,Z1480⟩,(R u106 Z2174 106),Z3009⟩,⟨⟨Z732,Z4538,Z732,Z732⟩,⟨Z1579,Z5645,Z1579,Z1579⟩,(R u109 Z2320 109),Z3171⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3316,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),(R Z4933 u76 76),(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨Z1862,Z5829,Z1862,Z1862⟩,(R u113 Z2514 113)⟩,⟨⟨Z346,Z3637,Z346,Z346⟩,⟨Z1319,Z5247,Z1319,Z1319⟩,Z2040,Z2840⟩,⟨⟨Z529,Z3860,Z529,Z529⟩,⟨Z1515,Z5451,Z1515,Z1515⟩,Z2212,Z3042⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨Z1595,Z5703,Z1595,Z1595⟩,(R u109 Z2358 109),Z3207⟩⟩,⟨⟨⟨Z247,Z3380,Z247,Z247⟩,⟨(R Z1127 u85 85),(R Z5011 u76 76),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,(R u113 Z2556 113)⟩,⟨⟨Z379,Z3716,Z379,Z379⟩,⟨Z1368,Z5290,Z1368,Z1368⟩,Z2056,(R Z2891 u119 119)⟩,⟨⟨Z572,Z4032,Z572,Z572⟩,⟨Z1535,Z5485,Z1535,Z1535⟩,Z2249,Z3078⟩,⟨⟨Z790,Z4780,Z790,Z790⟩,⟨Z1636,Z5741,Z1636,Z1636⟩,(R u109 Z2410 109),Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3279,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4856,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1733 u33 33) u42 42),Z5764,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,Z2467⟩,⟨⟨Z295,Z3439,Z295,Z295⟩,⟨(R u84 Z1220 84),Z5077,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z1971,Z2750⟩,⟨⟨Z404,Z3811,Z404,Z404⟩,⟨(R u84 Z1435 84),Z5370,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2077,(R Z2972 u42 42)⟩,⟨⟨(R u74 Z698 74),Z4390,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1559,Z5597,Z1559,Z1559⟩,Z2285,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z88,Z3301,Z88,Z88⟩,⟨(R u84 Z1015 84),Z4890,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,Z2486⟩,⟨⟨Z330,Z3601,Z330,Z330⟩,⟨(R Z1261 u17 17),Z5183,(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R (R Z2028 u99 99) u119 119),Z2784⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z3845,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R Z1495 u85 85),Z5414,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u106 (R u74 Z2178 74) 106),(R Z3021 u51 51)⟩,⟨⟨Z756,Z4558,Z756,Z756⟩,⟨Z1583,Z5653,Z1583,Z1583⟩,(R u109 Z2324 109),Z3186⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3320,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u21 Z1085 21),(R Z4958 u76 76),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1868 u99 99),Z5834,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u113 Z2518 113)⟩,⟨⟨Z350,Z3644,Z350,Z350⟩,⟨(R u74 Z1324 74),Z5264,(R u74 Z1324 74),(R u74 Z1324 74)⟩,Z2044,(R u55 Z2849 55)⟩,⟨⟨Z536,Z3875,Z536,Z536⟩,⟨Z1521,Z5456,Z1521,Z1521⟩,Z2222,Z3047⟩,⟨⟨Z777,Z4674,Z777,Z777⟩,⟨Z1599,Z5711,Z1599,Z1599⟩,(R u109 (R u106 Z2362 106) 109),Z3211⟩⟩,⟨⟨⟨Z262,Z3386,Z262,Z262⟩,⟨(R u55 (R u21 Z1145 21) 55),(R Z5019 u76 76),(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨Z1943,Z5876,Z1943,Z1943⟩,(R u113 Z2616 113)⟩,⟨⟨Z383,Z3729,Z383,Z383⟩,⟨Z1378,Z5309,Z1378,Z1378⟩,Z2060,(R u49 Z2902 49)⟩,⟨⟨(R Z589 u10 10),Z4148,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1539,Z5504,Z1539,Z1539⟩,Z2260,Z3082⟩,⟨⟨Z795,Z4795,Z795,Z795⟩,⟨Z1644,Z5745,Z1644,Z1644⟩,(R u109 Z2420 109),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3283,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z967 84),Z4860,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5776,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,Z2472⟩,⟨⟨Z299,Z3521,Z299,Z299⟩,⟨(R u84 Z1227 84),Z5101,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z1975,(R Z2757 u53 53)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3817,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1448,Z5376,Z1448,Z1448⟩,Z2081,(R u106 Z2988 106)⟩,⟨⟨Z711,Z4472,Z711,Z711⟩,⟨Z1565,Z5606,Z1565,Z1565⟩,(R u45 Z2310 45),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3307,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),Z4896,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1829,Z5813,Z1829,Z1829⟩,(R u113 Z2506 113)⟩,⟨⟨Z335,Z3609,Z335,Z335⟩,⟨Z1285,Z5210,Z1285,Z1285⟩,Z2032,(R u55 Z2796 55)⟩,⟨⟨Z516,Z3850,Z516,Z516⟩,⟨(R Z1499 u85 85),Z5432,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u106 (R u74 Z2182 74) 106),Z3028⟩,⟨⟨Z761,Z4570,Z761,Z761⟩,⟨Z1587,Z5662,Z1587,Z1587⟩,(R u109 Z2328 109),Z3197⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3325,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1117,(R Z4980 u76 76),Z1117,Z1117⟩,⟨(R (R Z1894 u33 33) u53 53),Z5856,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u49 Z2527 49)⟩,⟨⟨Z354,Z3651,Z354,Z354⟩,⟨(R u74 Z1333 74),Z5268,(R u74 Z1333 74),(R u74 Z1333 74)⟩,Z2048,Z2878⟩,⟨⟨Z556,Z3887,Z556,Z556⟩,⟨Z1525,Z5461,Z1525,Z1525⟩,(R Z2236 u99 99),Z3051⟩,⟨⟨Z782,Z4718,Z782,Z782⟩,⟨Z1604,Z5716,Z1604,Z1604⟩,(R u45 Z2383 45),(R u55 Z3229 55)⟩⟩,⟨⟨⟨Z270,Z3394,Z270,Z270⟩,⟨(R (R Z1177 u85 85) u119 119),(R Z5032 u76 76),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z1953,Z5881,Z1953,Z1953⟩,(R u20 Z2648 20)⟩,⟨⟨Z388,Z3756,Z388,Z388⟩,⟨Z1382,Z5321,Z1382,Z1382⟩,Z2064,(R u113 Z2930 113)⟩,⟨⟨(R u109 Z648 109),Z4234,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1545,Z5516,Z1545,Z1545⟩,(R Z2264 u42 42),Z3088⟩,⟨⟨Z811,Z4808,Z811,Z811⟩,⟨Z1653,Z5749,Z1653,Z1653⟩,(R u109 Z2424 109),Z3266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529140 ok529140)
