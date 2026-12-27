import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s530012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783967) (lf 57349) (lf 57349)) (node (lf 1515685) (lf 109964049014848) (lf 1515685) (lf 1515685)) (node (lf 9445602263833815416992) (lf 8265069182209072152622) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1876163)) (node (node (lf 81605370651179753903570950) (lf 3244303) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 133603213615283) (lf 8264952072126085890064) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609573945487) (lf 8855446063959214129210) (lf 122609573945487) (lf 122609573945487)) (lf 132507057627309)) (node (node (lf 84022336846697872777953286) (lf 3293509) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124083) (lf 1117010363385823256) (lf 4094124083) (lf 4094124083)) (node (lf 1098999269854691524) (lf 8265069198701746569292) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16309182643)) (node (node (lf 87421577519247) (lf 3219847) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576082975) (lf 9150548917749667250206) (lf 34638576082975) (lf 34638576082975)) (lf 8389369885) (lf 141303956299961))) (node (node (node (lf 873787397950750854) (lf 70926889590881) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1342130966965354506) (lf 123158725681248) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 179227241136206) (lf 8264961099116549947444) (lf 179227241136206) (lf 179227241136206)) (lf 15906709733)) (node (node (lf 96217938911367) (lf 3375385) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 1135017066924834832) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078771788) (lf 9150503900445091135552) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16175128751)) (node (node (lf 48930482233367) (lf 3359063) (lf 48930482233367) (lf 48930482233367)) (node (lf 1126004372998078618) (lf 9371810766343270563868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002144061571222) (lf 8855446074954330406990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298276040563618513076)) (node (node (lf 35736342749213) (lf 1008895936393117712) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117051) (lf 7084360466799689891884) (lf 140200686117051) (lf 140200686117051)) (lf 15101321423) (lf 16980599027))) (node (node (node (lf 1677860873) (lf 141304358969537) (lf 1677860873) (lf 1677860873)) (node (lf 11142112670088899641358) (lf 1144027568137027662) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1044953874766045320) (lf 9150422830154240180278) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1892519)) (node (node (lf 11879456911) (lf 3244331) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669491) (lf 9150593946049359642640) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178579145) (lf 9298276011418640646208) (lf 132505178579145) (lf 132505178579145)) (lf 1144042963649282222)) (node (node (lf 12550627467) (lf 3260771) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187765) (lf 7084369466302363254814) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709622509769) (lf 9372026976508780085344) (lf 123709622509769) (lf 123709622509769)) (lf 140204444672243)) (node (node (lf 123705863954577) (lf 864785697394393132) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751483038) (lf 1135017068803883052) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 106389051217826615441096736) (lf 141304224768237))) (node (node (node (lf 13758734475) (lf 3162371) (lf 13758734475) (lf 13758734475)) (node (lf 12953460909) (lf 1143993478645219344) (lf 12953460909) (lf 12953460909)) (node (lf 13758980293) (lf 9371954895824997842998) (lf 13758980293) (lf 13758980293)) (lf 2056427)) (node (node (lf 1466515) (lf 3326269) (lf 1466515) (lf 1466515)) (node (lf 9076626847213796245654) (lf 837768490630152216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 1008923977697722454) (lf 16309215443) (lf 16309215443)) (lf 16174948529)) (node (node (lf 18144022421519) (lf 3195253) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697948) (lf 9150449838557864919070) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1810635) (lf 1933420) (lf 1810635) (lf 1810635)) (lf 9150697582724241866934)) (node (node (lf 12282355879) (lf 918833290969448500) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744829) (lf 9297996778346138517550) (lf 141300197744829) (lf 141300197744829)) (lf 9445746397716005191888) (lf 9335178535360133824700)))) (node (node (node (node (lf 155655) (lf 2105473) (lf 155655) (lf 155655)) (node (lf 1450121) (lf 927848738507571264) (lf 1450121) (lf 1450121)) (node (lf 1613893) (lf 9371873826633658515502) (lf 1613893) (lf 1613893)) (lf 1892547)) (node (node (lf 81605370723245044522893318) (lf 3375377) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8929061901273753084066) (lf 8264979093723850162192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999913480378728590) (lf 9372062984415078187066) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104127393965)) (node (node (lf 84023517546408279848181766) (lf 3227975) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105016045559987) (lf 1144037459110920216) (lf 105016045559987) (lf 105016045559987)) (node (lf 65426915254295) (lf 8265105227498765598796) (lf 65426915254295) (lf 65426915254295)) (lf 13724936103172250681444)) (node (node (lf 122606218043535) (lf 3506559) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216672815) (lf 9371954882630858309662) (lf 69823216672815) (lf 69823216672815)) (lf 15101304989) (lf 136905641238745))) (node (node (node (lf 1543626759) (lf 70926621089889) (lf 1543626759) (lf 1543626759)) (node (lf 7315234853) (lf 138551888470140) (lf 7315234853) (lf 7315234853)) (node (lf 1468229559387799558) (lf 7527109350565335220276) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 15906676933)) (node (node (lf 6420178585566483398790) (lf 3195163) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058213) (lf 8265060158517142978576) (lf 12685058213) (lf 12685058213)) (node (lf 12396716473473078771728) (lf 8855365002464456196160) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17114685647)) (node (node (lf 10330573028832560988168) (lf 3277145) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738221977645) (lf 1135017067730141212) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777753) (lf 9150666037728258162766) (lf 1777753) (lf 1777753)) (lf 69827109511223)) (node (node (lf 18143888220177) (lf 102265520603160) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911309487) (lf 900825490133614636) (lf 105015911309487) (lf 105015911309487)) (lf 17114587351) (lf 17114816699))) (node (node (node (lf 109960827576454) (lf 141304224686305) (lf 109960827576454) (lf 109960827576454)) (node (lf 11745419407) (lf 1117015863829921888) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 9150449851752004452406) (lf 15772262603) (lf 15772262603)) (lf 16175145189)) (node (node (lf 114910844559503) (lf 3359023) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841255) (lf 9298239956233342550032) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 963882483865796684) (lf 132506252353737) (lf 132506252353737)) (lf 13577380161132188991568)) (node (node (lf 1279055281669775386) (lf 3195245) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 103916399665325) (lf 8264961087021922041886) (lf 103916399665325) (lf 103916399665325)) (node (lf 16711950553) (lf 9298276037806919712880) (lf 16711950553) (lf 16711950553)) (lf 140204444672215)) (node (node (lf 123708011454609) (lf 864786796906020910) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356260897) (lf 9298239971626505338924) (lf 35738356260897) (lf 35738356260897)) (lf 141302345490649) (lf 141304224719085))) (node (node (node (lf 13758734493) (lf 3252619) (lf 13758734493) (lf 13758734493)) (node (lf 16174817457) (lf 7526983229984559317008) (lf 16174817457) (lf 16174817457)) (node (lf 14832771277) (lf 8855301948771138011194) (lf 14832771277) (lf 14832771277)) (lf 68727060930605)) (node (node (lf 12013756563) (lf 3277119) (lf 12013756563) (lf 12013756563)) (node (lf 8120705081) (lf 927843783054671896) (lf 8120705081) (lf 8120705081)) (node (lf 16443400389) (lf 1144031966519083094) (lf 16443400389) (lf 16443400389)) (lf 1990771)) (node (node (lf 17044242358287) (lf 3342709) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 963880282023968798) (lf 1564735) (lf 1564735)) (lf 1827019) (lf 70926621139061)) (node (node (lf 466983) (lf 878307492667850806) (lf 466983) (lf 466983)) (node (lf 141300197744817) (lf 8855301942174068244526) (lf 141300197744817) (lf 141300197744817)) (lf 9445746397715736690848) (lf 14093889002893577470014)))) (node (node (node (node (lf 1204359) (lf 70927023841345) (lf 1204359) (lf 1204359)) (node (lf 1908873) (lf 1135014321366990912) (lf 1908873) (lf 1908873)) (node (lf 178127595151364) (lf 9298167915131978907694) (lf 178127595151364) (lf 178127595151364)) (lf 1925283)) (node (node (lf 96216999387271) (lf 3490065) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 7600923328666862616592) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 1008916280579457088) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368015970476)) (node (node (lf 118208171532423) (lf 3391821) (lf 118208171532423) (lf 118208171532423)) (node (lf 138001394393267) (lf 7084324429206577840156) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748119) (lf 9150593979034708475980) (lf 119311441748119) (lf 119311441748119)) (lf 13724936101522781798452)) (node (node (lf 8191075032088930599054) (lf 3277185) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96114251527134608856891438) (lf 9372062969021915398174) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16980353229) (lf 9445854497302812360920))) (node (node (node (lf 10134560903) (lf 116061638510497148659695680) (lf 10134560903) (lf 10134560903)) (node (lf 15906250925) (lf 1008918477656555596) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906181) (lf 963880283500363828) (lf 128107668906181) (lf 128107668906181)) (lf 9003074085041038983332)) (node (node (lf 7600842271574581174406) (lf 3473693) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339772796951) (lf 8265069165716397735952) (lf 31339772796951) (lf 31339772796951)) (node (lf 132505178595533) (lf 8265105220901695832128) (lf 132505178595533) (lf 132505178595533)) (lf 17114652847)) (node (node (lf 3959660571) (lf 3440993) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 7084324430306089467934) (lf 68723570810925) (lf 68723570810925)) (node (lf 1549304248956297302) (lf 9372062995410194464846) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 69826975031351)) (node (node (lf 53328528744465) (lf 878307490923020316) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551866543) (lf 8265006130714777223212) (lf 140200551866543) (lf 140200551866543)) (lf 17114587295) (lf 2072701))) (node (node (node (lf 1269899) (lf 141303956119745) (lf 1269899) (lf 1269899)) (node (lf 3288719377) (lf 711647907975200784) (lf 3288719377) (lf 3288719377)) (node (lf 15772246155) (lf 1008916279908368438) (lf 15772246155) (lf 15772246155)) (lf 16175145161)) (node (node (lf 14027071633) (lf 3277107) (lf 14027071633) (lf 14027071633)) (node (lf 135801968418983) (lf 963856087935844376) (lf 135801968418983) (lf 135801968418983)) (node (lf 8265082710607389065360) (lf 1135019269706186828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16175177961)) (node (node (lf 1286299) (lf 3342701) (lf 1286299) (lf 1286299)) (node (lf 106115557138605) (lf 8855274911780210950174) (lf 106115557138605) (lf 106115557138605)) (node (lf 778333) (lf 1228822) (lf 778333) (lf 778333)) (lf 136905775308983)) (node (node (lf 8265006124671624773776) (lf 927837191689322542) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862567457) (lf 8264961095818015064110) (lf 70922862567457) (lf 70922862567457)) (lf 141302345474265) (lf 141304224522429))) (node (node (node (lf 112161730035850) (lf 3350935) (lf 112161730035850) (lf 112161730035850)) (node (lf 32439284441139) (lf 6862972500923845558288) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906611405) (lf 963880283903017018) (lf 15906611405) (lf 15906611405)) (lf 110016824881924623630630956)) (node (node (lf 1482909) (lf 3408193) (lf 1482909) (lf 1482909)) (node (lf 16711622839) (lf 1144019866924613656) (lf 16711622839) (lf 16711622839)) (node (lf 1810649) (lf 1144037464077221984) (lf 1810649) (lf 1810649)) (lf 16577896691)) (node (node (lf 88521357615247) (lf 3252619) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211743) (lf 1135017067864358942) (lf 35738356211743) (lf 35738356211743)) (lf 2056403) (lf 113643749955258445145505848)) (node (node (lf 860209) (lf 864793393975787578) (lf 860209) (lf 860209)) (node (lf 106115557105825) (lf 918844286823923758) (lf 106115557105825) (lf 106115557105825)) (lf 942181) (lf 17249067259)))) (node (node (node (node (lf 1335435) (lf 70927023743073) (lf 1335435) (lf 1335435)) (node (lf 7181131823) (lf 113263120769102) (lf 7181131823) (lf 7181131823)) (node (lf 15369576645) (lf 9372026949020989390894) (lf 15369576645) (lf 15369576645)) (lf 1876069)) (node (node (lf 113811198713999) (lf 3227927) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025331) (lf 9371810759746200797200) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 1144024269400817728) (lf 62128917192781) (lf 62128917192781)) (lf 16175161551)) (node (node (lf 963857191810515078) (lf 3178833) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004373065261234) (lf 7527109337371195686940) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804116164759) (lf 9372062994310682837068) (lf 135804116164759) (lf 135804116164759)) (lf 139104933028021)) (node (node (lf 8191210140077751713934) (lf 878307490117713936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251522628260181950494) (lf 7600842279266732589100) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 6510338127) (lf 9445854497302006923448))) (node (node (node (lf 747680011046158471) (lf 141304359002353) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 15906349229) (lf 1080977171206242382) (lf 15906349229) (lf 15906349229)) (node (lf 1044953874766045380) (lf 8855446060660679245876) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 843815)) (node (node (lf 82209907429036952849072136) (lf 3457321) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 9371873810140984098832) (lf 65424633258007) (lf 65424633258007)) (node (lf 114912858284177) (lf 9298167925027583557696) (lf 114912858284177) (lf 114912858284177)) (lf 1144046262452797614)) (node (node (lf 10671579283) (lf 3539297) (lf 10671579283) (lf 10671579283)) (node (lf 95509714830349899919687708) (lf 7084333437505344225310) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1549304248956297240) (lf 9298276023513268551766) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 113039213253971786519461942)) (node (node (lf 88521357631633) (lf 109964250300446) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200551768223) (lf 9371810775139363586092) (lf 140200551768223) (lf 140200551768223)) (lf 53332287299617) (lf 70926889558077))) (node (node (node (lf 10537279627) (lf 9482770506747171569856) (lf 10537279627) (lf 10537279627)) (node (lf 11879702701) (lf 109960826650640) (lf 11879702701) (lf 11879702701)) (node (lf 12249052440094493458500) (lf 9150548930943806783542) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 893035)) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 864785690750451736) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855446076609772716176) (lf 1080977173689270350) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17248952553)) (node (node (lf 1548445) (lf 3457393) (lf 1548445) (lf 1548445)) (node (lf 139101174472861) (lf 7600923336363444011038) (lf 139101174472861) (lf 139101174472861)) (node (lf 778267) (lf 1556542) (lf 778267) (lf 778267)) (lf 140204310192311)) (node (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288176160) (lf 7600896323561772761134) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345441489) (lf 9445872513900345131228))) (node (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920813158069854226) (lf 9150368766067990708240) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12322848423588720623630) (lf 1144024268998164538) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139104396091621)) (node (node (lf 30238650343447) (lf 3178821) (lf 30238650343447) (lf 30238650343447)) (node (lf 1116998273120780468) (lf 123158724870168) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443482309) (lf 1135043458961997944) (lf 16443482309) (lf 16443482309)) (lf 16846348531)) (node (node (lf 122606352326807) (lf 3424633) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956063) (lf 7896134291938117009438) (lf 69823350956063) (lf 69823350956063)) (lf 9224371956932425629850) (lf 136905775554777)) (node (node (lf 1515687) (lf 1008908582051905594) (lf 1515687) (lf 1515687)) (node (lf 9445602264933595545776) (lf 1080973873409556526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1594336947366314084) (lf 17249067199))))) (node (node (node (node (node (lf 90117) (lf 17114783935) (lf 90117) (lf 90117)) (node (lf 1351817) (lf 109964250579008) (lf 1351817) (lf 1351817)) (node (lf 1614019) (lf 8855364992568851546158) (lf 1614019) (lf 1614019)) (lf 1876131)) (node (node (lf 81605370723237347941498886) (lf 3260687) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816619585683) (lf 7084387473004291375120) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448463) (lf 9150593969139103825978) (lf 14027448463) (lf 14027448463)) (lf 139104127590605)) (node (node (lf 84023517438318590189256710) (lf 3342661) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094124059) (lf 1080987063388209176) (lf 4094124059) (lf 4094124059)) (node (lf 1761367) (lf 8855365009061525962828) (lf 1761367) (lf 1761367)) (lf 9224480056519836713138)) (node (node (lf 105014032031895) (lf 3416479) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705583) (lf 8855446048566051340318) (lf 69823216705583) (lf 69823216705583)) (lf 1843421) (lf 136905775456473))) (node (node (node (lf 4630585349) (lf 70926889525345) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370890) (lf 131954818703472) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 179226167328774) (lf 9150404814656219037748) (lf 179226167328774) (lf 179226167328774)) (lf 16443580645)) (node (node (lf 113810124955783) (lf 3408153) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443154611) (lf 1144024266179592208) (lf 16443154611) (lf 16443154611)) (node (lf 12396644407632502292496) (lf 9298077853035035983936) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114734799)) (node (node (lf 48932092846103) (lf 3178841) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 918844285615964188) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068054) (lf 9150593980134220103758) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2023543)) (node (node (lf 18144022437905) (lf 1008913528579162128) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691372719) (lf 7084369473998944649260) (lf 106115691372719) (lf 106115691372719)) (lf 17114603743) (lf 16980599019))) (node (node (node (lf 9731907719) (lf 141304358772929) (lf 9731907719) (lf 9731907719)) (node (lf 12819243183) (lf 1008923975214694486) (lf 12819243183) (lf 12819243183)) (node (lf 8560262142083443753096) (lf 9297996782744185028662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121098345)) (node (node (lf 14026940559) (lf 3260715) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 9298167898639304491024) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 9372062987713613070400) (lf 114912724066449) (lf 114912724066449)) (lf 1974385)) (node (node (lf 6862900449933387776138) (lf 3309923) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187757) (lf 7527091324072197799966) (lf 106115557187757) (lf 106115557187757)) (node (lf 136904298930391) (lf 9298276029010826690656) (lf 136904298930391) (lf 136904298930391)) (lf 136905775538391)) (node (node (lf 123708011454623) (lf 878307491996762156) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588483047582) (lf 8855446056262632734764) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106390194929471083827036192) (lf 141304224768189))) (node (node (node (lf 11611119761) (lf 3187075) (lf 11611119761) (lf 11611119761)) (node (lf 11879686289) (lf 6420178585559972954128) (lf 11879686289) (lf 11879686289)) (node (lf 15906480331) (lf 900825491073138746) (lf 15906480331) (lf 15906480331)) (lf 1925323)) (node (node (lf 1728659) (lf 3162431) (lf 1728659) (lf 1728659)) (node (lf 9076653869361651826838) (lf 1008905279020367896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 1080981571735781462) (lf 14430134419) (lf 14430134419)) (lf 141303419347153)) (node (node (lf 34636831121431) (lf 3228021) (lf 34636831121431) (lf 34636831121431)) (node (lf 9298023808194401632412) (lf 9298023791147809767454) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2056413) (lf 1998964) (lf 2056413) (lf 2056413)) (lf 9372063017957162926262)) (node (node (lf 11745419399) (lf 927840490224205876) (lf 11745419399) (lf 11745419399)) (node (lf 106115691389089) (lf 9371783754641110941742) (lf 106115691389089) (lf 106115691389089)) (lf 8302034753247350751392) (lf 9445872510601273245884)))) (node (node (node (node (lf 155659) (lf 70927023841401) (lf 155659) (lf 155659)) (node (lf 1908913) (lf 1008911880586788928) (lf 1908913) (lf 1908913)) (node (lf 178127595208773) (lf 9298122879135705120814) (lf 178127595208773) (lf 178127595208773)) (lf 1892515)) (node (node (lf 87420906365067) (lf 3408145) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 8855274904083629555728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 918844288031883328) (lf 1712209) (lf 1712209)) (lf 9298240007368016167116)) (node (node (lf 84023517546408279781031942) (lf 3260743) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 900806797361922076) (lf 105016045559963) (lf 105016045559963)) (node (lf 7986667543) (lf 8855401037858544992332) (lf 7986667543) (lf 7986667543)) (lf 112434676557187077582389300)) (node (node (lf 122608365592727) (lf 3539327) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216672799) (lf 9150666011339979096094) (lf 69823216672799) (lf 69823216672799)) (lf 1810637) (lf 136905641107641))) (node (node (node (lf 122887) (lf 70926621089857) (lf 122887) (lf 122887)) (node (lf 7315365933) (lf 139651399835774) (lf 7315365933) (lf 7315365933)) (node (lf 119311039013061) (lf 9150449850652492824628) (lf 119311039013061) (lf 119311039013061)) (lf 15906676901)) (node (node (lf 7600770206283894702214) (lf 3375389) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 8855355968876922372112) (lf 16443220149) (lf 16443220149)) (node (lf 12396716473473078755344) (lf 9150512907644345892928) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 17114685615)) (node (node (lf 84628054252200188107210760) (lf 3293529) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738221977629) (lf 9371864809538799108124) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332287348761) (lf 9298239990318203011150) (lf 53332287348761) (lf 53332287348761)) (lf 66528440279095)) (node (node (lf 53328528777241) (lf 107215269134360) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 7527136367765052981292) (lf 105015911309471) (lf 105015911309471)) (lf 14967038111) (lf 16846315707))) (node (node (node (lf 1138699) (lf 141304224555201) (lf 1138699) (lf 1138699)) (node (lf 12819226767) (lf 1117015865977405536) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (lf 16712016101)) (node (node (lf 10805715081) (lf 3162419) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 9372026932528314974224) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 1008918480139583564) (lf 123709085524113) (lf 123709085524113)) (lf 13577380161132188991536)) (node (node (lf 1279072875734867994) (lf 3244397) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 139100906021045) (lf 8855256897381701435422) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711885001) (lf 9372063014101892137072) (lf 16711885001) (lf 16711885001)) (lf 140204444672183)) (node (node (lf 864779649745649808) (lf 878307492130979886) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862583869) (lf 9298276000423524368428) (lf 70922862583869) (lf 70922862583869)) (lf 123710025179297) (lf 141304224719037))) (node (node (node (lf 94568470151306) (lf 3260675) (lf 94568470151306) (lf 94568470151306)) (node (lf 16174686353) (lf 8264852992934283558928) (lf 16174686353) (lf 16174686353)) (node (lf 15906513101) (lf 9298023806540972556346) (lf 15906513101) (lf 15906513101)) (lf 62129722466349)) (node (node (lf 14161436819) (lf 3326271) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 1135009369000722456) (lf 8120639513) (lf 8120639513)) (node (lf 1728709) (lf 1080987069293920352) (lf 1728709) (lf 1728709)) (lf 7986913395)) (node (node (lf 34636696838159) (lf 3162487) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356244535) (lf 1008916278297755678) (lf 35738356244535) (lf 35738356244535)) (lf 2056415) (lf 66528440393817)) (node (node (lf 303113) (lf 109963377926198) (lf 303113) (lf 303113)) (node (lf 141300197744801) (lf 9150449847353957941294) (lf 141300197744801) (lf 141300197744801)) (lf 9445746396616225063072) (lf 14093889002893577273406)))) (node (node (node (node (lf 1335431) (lf 70927023808625) (lf 1335431) (lf 1335431)) (node (lf 8560118009300832780424) (lf 1144021520621748288) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1459221259950268420) (lf 9371954891426951331886) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1990851)) (node (node (lf 113809185431687) (lf 3522833) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325524299827) (lf 8265006115321614434320) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192783) (lf 1080973874617516096) (lf 62128917192783) (lf 62128917192783)) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 3457357) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911276699) (lf 6862972507520915324956) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653084887) (lf 9150666036628746534988) (lf 135804653084887) (lf 135804653084887)) (lf 13724936103172250566708)) (node (node (lf 8191210140627843104918) (lf 89619861536784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608856891422) (lf 6862972516317008347180) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 14832738461) (lf 9445854497302812360888))) (node (node (node (lf 10134610055) (lf 116061638510497148659564608) (lf 10134610055) (lf 10134610055)) (node (lf 12684992677) (lf 963883580894396494) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 1008916279774150708) (lf 119310502109321) (lf 119310502109321)) (lf 1892455)) (node (node (lf 7600842271574514024582) (lf 3490077) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638307680279) (lf 8855364976076177129488) (lf 34638307680279) (lf 34638307680279)) (node (lf 114912858316945) (lf 9298122889031309770816) (lf 114912858316945) (lf 114912858316945)) (lf 15503843503)) (node (node (lf 85231410240267290920763402) (lf 3473761) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570810909) (lf 8264916051025648255006) (lf 68723570810909) (lf 68723570810909)) (node (lf 1549291054346977304) (lf 9372081009808703979598) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 65427854778423)) (node (node (lf 53330676293657) (lf 1008895937198424092) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551866527) (lf 8855301941074556616748) (lf 140200551866527) (lf 140200551866527)) (lf 9371954918370892693662) (lf 68727732084845))) (node (node (node (lf 1663115) (lf 141303419248833) (lf 1663115) (lf 1663115)) (node (lf 7583703087) (lf 783705503086870544) (lf 7583703087) (lf 7583703087)) (node (lf 8634004080183119200394) (lf 8265069186607118663734) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712016073)) (node (node (lf 14027202705) (lf 3309875) (lf 14027202705) (lf 14027202705)) (node (lf 135801968418967) (lf 1134992876326060056) (lf 135801968418967) (lf 135801968418967)) (node (lf 8855378520966094717072) (lf 1144026468960944204) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17248952557)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (node (lf 106115557138589) (lf 9150422816960100646942) (lf 106115557138589) (lf 106115557138589)) (node (lf 761939) (lf 1310752) (lf 761939) (lf 761939)) (lf 140204310421719)) (node (node (lf 1008911880453079184) (lf 927848737299611694) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96716463925156082222497824) (lf 7084387489496965791790) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123709890961569) (lf 139104664527069))) (node (node (node (lf 112161730035856) (lf 3416479) (lf 112161730035856) (lf 112161730035856)) (node (lf 32439150206995) (lf 7084333429808762830864) (lf 32439150206995) (lf 32439150206995)) (node (lf 8707854109071898132676) (lf 1008916280176803898) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016382146554406048989228)) (node (node (lf 12080873618) (lf 3506497) (lf 12080873618) (lf 12080873618)) (node (lf 12953526453) (lf 112163608428568) (lf 12953526453) (lf 12953526453)) (node (lf 16443449541) (lf 1117024662405972080) (lf 16443449541) (lf 16443449541)) (lf 16846332147)) (node (node (lf 105014166282395) (lf 3277175) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956087) (lf 1144024267119116318) (lf 69823350956087) (lf 69823350956087)) (lf 2056395) (lf 113643749955257345633878072)) (node (node (lf 466953) (lf 878307492936286266) (lf 466953) (lf 466953)) (node (lf 141300197728417) (lf 927851486078681134) (lf 141300197728417) (lf 141300197728417)) (lf 876647) (lf 17249067255)))) (node (node (node (node (lf 1597579) (lf 70927023743041) (lf 1597579) (lf 1597579)) (node (lf 1342104577880981514) (lf 113263121031246) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 15369609413) (lf 9298276001523035996206) (lf 15369609413) (lf 15369609413)) (lf 7852630117)) (node (node (lf 96217938911371) (lf 3277079) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058227) (lf 918844284810657808) (lf 12685058227) (lf 12685058227)) (node (lf 53331750395921) (lf 7600977398250670227520) (lf 53331750395921) (lf 53331750395921)) (lf 16175161519)) (node (node (lf 963870386419851410) (lf 3211601) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804653068439) (lf 8265105228598277226574) (lf 135804653068439) (lf 135804653068439)) (lf 16712114405)) (node (node (lf 1318945) (lf 109962102702096) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 8264925065921484406828) (lf 106115691405495) (lf 106115691405495)) (lf 6376054863) (lf 9445854496202495295672))) (node (node (node (lf 1122313) (lf 141304359002337) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 1080977173353726030) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 972891882211803272) (lf 9298167918430513791028) (lf 972891882211803272) (lf 972891882211803272)) (lf 1908967)) (node (node (lf 10035389090458612408328) (lf 3506473) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 65425170161687) (lf 8265105194513416765456) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709085573265) (lf 9371954901322555981888) (lf 123709085573265) (lf 123709085573265)) (lf 1080992568866095278)) (node (node (lf 10671579275) (lf 3162467) (lf 10671579275) (lf 10671579275)) (node (lf 95509714830349899919622172) (lf 900815593589293086) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101272279) (lf 9372062999808240975958) (lf 15101272279) (lf 15101272279)) (lf 113038991888536552793096246)) (node (node (lf 106113677910173) (lf 927848736225869854) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084410014100092207262) (lf 918844286689706028) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 70925010280481) (lf 70926889492541))) (node (node (node (lf 11611021451) (lf 9482770506746634698944) (lf 11611021451) (lf 11611021451)) (node (lf 12953460911) (lf 927820693310210064) (lf 12953460911) (lf 12953460911)) (node (lf 12249124504285802504266) (lf 8855446061760190873654) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1007723)) (node (node (lf 3422740499) (lf 3178813) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 1008901980485435416) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761491) (lf 1117005970708299854) (lf 1761491) (lf 1761491)) (lf 16175145169)) (node (node (lf 1810589) (lf 3482023) (lf 1810589) (lf 1810589)) (node (lf 139100905971885) (lf 7896071241543333707806) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007643) (lf 1605700) (lf 1007643) (lf 1007643)) (lf 9372063017957968363734)) (node (node (lf 1466531) (lf 837768497676632116) (lf 1466531) (lf 1466531)) (node (lf 106115691421881) (lf 8264979110216524578862) (lf 106115691421881) (lf 106115691421881)) (lf 123709622460577) (lf 9445872513900345131196))) (node (node (node (lf 43433863553039) (lf 3383707) (lf 43433863553039) (lf 43433863553039)) (node (lf 11289920815357093109778) (lf 9297942718657935556624) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 14027448523) (lf 8265060181606887161914) (lf 14027448523) (lf 14027448523)) (lf 132507057823949)) (node (node (lf 47830836387863) (lf 3195205) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 138551887888408) (lf 1531963) (lf 1531963)) (node (lf 1810629) (lf 1144050658216755320) (lf 1810629) (lf 1810629)) (lf 16577880275)) (node (node (lf 105014166282383) (lf 3449251) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148527) (lf 8265069173412979130398) (lf 34638576148527) (lf 34638576148527)) (lf 1810525) (lf 136905775554745)) (node (node (lf 1368201) (lf 1080966176089964602) (lf 1368201) (lf 1368201)) (node (lf 9445602264933595545760) (lf 1135017068938100782) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1892581) (lf 17114816759))))) (node (node (node (node (node (lf 155653) (lf 17114587327) (lf 155653) (lf 155653)) (node (lf 1908901) (lf 918839888039215168) (lf 1908901) (lf 1908901)) (node (lf 1663171) (lf 9150512897748741242926) (lf 1663171) (lf 1663171)) (lf 1925351)) (node (node (lf 81605370723245044590043146) (lf 3293455) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 133603213631667) (lf 900822189719633936) (lf 133603213631667) (lf 133603213631667)) (node (lf 13893197967) (lf 9371954898024021098554) (lf 13893197967) (lf 13893197967)) (lf 139104127590573)) (node (node (lf 84023517546408279848181778) (lf 3162439) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4228341811) (lf 1117015860944044056) (lf 4228341811) (lf 4228341811)) (node (lf 7986683991) (lf 9150512914241415659596) (lf 7986683991) (lf 7986683991)) (lf 2007157)) (node (node (lf 105014032031887) (lf 3359103) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 9150593953745941037086) (lf 69823216705567) (lf 69823216705567)) (lf 15101305037) (lf 136905775325369))) (node (node (node (lf 4630814725) (lf 70926889525313) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 136352864952440) (lf 1417261) (lf 1417261)) (node (lf 179227241070598) (lf 9297978767246163886132) (lf 179227241070598) (lf 179227241070598)) (lf 15638241477)) (node (node (lf 113811198697607) (lf 3424537) (lf 113811198697607) (lf 113811198697607)) (node (lf 12685090997) (lf 7600977371862391160848) (lf 12685090997) (lf 12685090997)) (node (lf 12396716465226540220432) (lf 9371864829330008408128) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17114734767)) (node (node (lf 10330428900450345598984) (lf 3211609) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860085) (lf 927851484870721564) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108007568621101206) (lf 9298167932724164952142) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 69827109511283)) (node (node (lf 35736342749209) (lf 1080953530431176720) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691372703) (lf 7084387488397454164012) (lf 106115691372703) (lf 106115691372703)) (lf 15101321375) (lf 16980598971))) (node (node (node (lf 13490004103) (lf 141304224751857) (lf 13490004103) (lf 13490004103)) (node (lf 11879702671) (lf 1080987066810892384) (lf 11879702671) (lf 11879702671)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (lf 16712016103)) (node (node (lf 88520417992841) (lf 3309867) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505339063) (lf 9371954874934276915216) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 9372081002112122585152) (lf 132506252353741) (lf 132506252353741)) (lf 70926084186193)) (node (node (lf 1286173) (lf 3342691) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 7600878300367170224158) (lf 106115557187741) (lf 106115557187741)) (node (lf 136903762043081) (lf 9372063005305799114848) (lf 136903762043081) (lf 136903762043081)) (lf 136905775538359)) (node (node (lf 123705863938193) (lf 837765199141748782) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371806279240076607646) (lf 9150593961442522431532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 106390194929469984315408416) (lf 139105067245805))) (node (node (node (lf 13758603409) (lf 3219847) (lf 13758603409) (lf 13758603409)) (node (lf 16174686381) (lf 7084261372214724771856) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323589) (lf 7527136375461634375738) (lf 130306155323589) (lf 130306155323589)) (lf 1941613)) (node (node (lf 10403111059) (lf 3211583) (lf 10403111059) (lf 10403111059)) (node (lf 3825655833) (lf 1008906378532012056) (lf 3825655833) (lf 3825655833)) (node (lf 16443449555) (lf 1117010368754810966) (lf 16443449555) (lf 16443449555)) (lf 141303419314385)) (node (node (lf 52229017165847) (lf 3277173) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298010295745849426076) (lf 918844285750181918) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810587) (lf 2015350) (lf 1810587) (lf 1810587)) (lf 9372058511608756486326)) (node (node (lf 12282290311) (lf 1008905283517022260) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744825) (lf 7600923345159537033262) (lf 141300197744825) (lf 141300197744825)) (lf 9445746397716005191840) (lf 2089087)))) (node (node (node (node (lf 1161938600137375748) (lf 70927023841393) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1515657) (lf 1008913531800387648) (lf 1515657) (lf 1515657)) (node (lf 178125984538628) (lf 8855446057362144362542) (lf 178125984538628) (lf 178125984538628)) (lf 1990891)) (node (node (lf 113809185431691) (lf 3440913) (lf 113809185431691) (lf 113809185431691)) (node (lf 8929061900174174208146) (lf 900825488254566416) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412365) (lf 927851487286640704) (lf 53331750412365) (lf 53331750412365)) (lf 9298240007368016167084)) (node (node (lf 118208171532435) (lf 3293511) (lf 118208171532435) (lf 118208171532435)) (node (lf 138001528627387) (lf 7526983236581629083676) (lf 138001528627387) (lf 138001528627387)) (node (lf 103367511432038939215151126) (lf 9150548943038434689100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13724936103172250681396)) (node (node (lf 122608365592719) (lf 3178881) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216607263) (lf 9298239963929923944478) (lf 69823216607263) (lf 69823216607263)) (lf 2072797) (lf 141303956185305))) (node (node (node (lf 188423) (lf 70926620958785) (lf 188423) (lf 188423)) (node (lf 12685025453) (lf 139651400097918) (lf 12685025453) (lf 12685025453)) (node (lf 128107132035269) (lf 9298023803242437673012) (lf 128107132035269) (lf 128107132035269)) (lf 16443547845)) (node (node (lf 7600842263877932630150) (lf 3391773) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759972) (lf 9150503874056812068880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912858317001) (lf 9298086860234290741312) (lf 114912858317001) (lf 114912858317001)) (lf 15772278959)) (node (node (lf 10330573028833030774792) (lf 3342681) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 68723839311925) (lf 8855446047466539712540) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526426882073) (lf 9372026966613175435342) (lf 66526426882073) (lf 66526426882073)) (lf 66528440148023)) (node (node (lf 35736342732817) (lf 13423370264) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200551866551) (lf 7600923344060025405484) (lf 140200551866551) (lf 140200551866551)) (lf 17114587343) (lf 16846250171))) (node (node (node (lf 122891) (lf 141303956250849) (lf 122891) (lf 122891)) (node (lf 855780697969049742) (lf 1135030262339436640) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15772278987) (lf 927851486615552054) (lf 15772278987) (lf 15772278987)) (lf 15638241481)) (node (node (lf 14026940553) (lf 3195187) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322675) (lf 9372062961325334003728) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178546321) (lf 1080976074177642572) (lf 132505178546321) (lf 132505178546321)) (lf 13577380161132188794928)) (node (node (lf 1279072875734892573) (lf 3260781) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 139100906021037) (lf 900822190659158046) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904298930377) (lf 9372081028500401651824) (lf 136904298930377) (lf 136904298930377)) (lf 136905775440087)) (node (node (lf 1008894837821505680) (lf 109962841055278) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 70922862583865) (lf 9372062976718496792620) (lf 70922862583865) (lf 70922862583865)) (lf 141302345490641) (lf 141304224653533))) (node (node (node (lf 112160656195722) (lf 3285391) (lf 112160656195722) (lf 112160656195722)) (node (lf 8855301943827497320592) (lf 6420241635954756255760) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832738501) (lf 9371810782835944980538) (lf 14832738501) (lf 14832738501)) (lf 68726792233005)) (node (node (lf 1286291) (lf 3350935) (lf 1286291) (lf 1286291)) (node (lf 12416639157) (lf 1008911876090232856) (lf 12416639157) (lf 12416639157)) (node (lf 2007251) (lf 1117015866312949856) (lf 2007251) (lf 2007251)) (lf 7852679219)) (node (node (lf 52228882882575) (lf 3211639) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823350956091) (lf 1080973872335814686) (lf 69823350956091) (lf 69823350956091)) (lf 1826971) (lf 70926621139033)) (node (node (lf 466993) (lf 109964250497078) (lf 466993) (lf 466993)) (node (lf 106115557171361) (lf 9298023799943902789678) (lf 106115557171361) (lf 106115557171361)) (lf 843877) (lf 14093889002893308837950)))) (node (node (node (node (lf 1597575) (lf 70927023808609) (lf 1597575) (lf 1597575)) (node (lf 3959808045) (lf 112163609141324) (lf 3959808045) (lf 3959808045)) (node (lf 13758963909) (lf 9150666020136072118318) (lf 13758963909) (lf 13758963909)) (lf 1990819)) (node (node (lf 96217938927759) (lf 3162391) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 8855301925681393827856) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 53331750412305) (lf 1117002671636545600) (lf 53331750412305) (lf 53331750412305)) (lf 9298240007367613317292)) (node (node (lf 118209782145159) (lf 3490125) (lf 118209782145159) (lf 118209782145159)) (node (lf 138001528610995) (lf 8264925057125391384604) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610110881943) (lf 9298239989218691383372) (lf 122610110881943) (lf 122610110881943)) (lf 139104933028069)) (node (node (lf 8191210140627843104910) (lf 783715955024183312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856825886) (lf 7084333445201925619756) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 16980353181) (lf 9445854497302812229816))) (node (node (node (lf 11208351879) (lf 116061638510494949099438144) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 1008919577168183374) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 9298077846437966217268) (lf 128107668971721) (lf 128107668971721)) (lf 860263)) (node (node (lf 1187857) (lf 3178785) (lf 1187857) (lf 1187857)) (node (lf 65425170161715) (lf 9150512881256066826256) (lf 65425170161715) (lf 65425170161715)) (node (lf 123709085573321) (lf 8855446067257749012544) (lf 123709085573321) (lf 123709085573321)) (lf 17114456239)) (node (node (lf 10671595675) (lf 3490145) (lf 10671595675) (lf 10671595675)) (node (lf 95507501207548606221221916) (lf 9297933719155262193694) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1549304248486510616) (lf 9150593984532266614870) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 113039213253971786519593046)) (node (node (lf 87045020344130017658339344) (lf 878307491057238046) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015642808479) (lf 9150449846254446313516) (lf 105015642808479) (lf 105015642808479)) (lf 1843297) (lf 70926889558125))) (node (node (node (lf 10403045515) (lf 9482770506747171700960) (lf 10403045515) (lf 10403045515)) (node (lf 4362477585) (lf 837748699420622864) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 8855364996966898057270) (lf 1679437) (lf 1679437)) (lf 9150666052579048063176)) (node (node (lf 114910844690577) (lf 3326259) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015642742935) (lf 864777994168942616) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609906966672) (lf 963883583377424462) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175177937)) (node (node (lf 1319069) (lf 3375473) (lf 1319069) (lf 1319069)) (node (lf 139101174472885) (lf 900825489194090526) (lf 139101174472885) (lf 139101174472885)) (node (lf 761931) (lf 1458226) (lf 761931) (lf 761931)) (lf 140204310421687)) (node (node (lf 1008911880453062800) (lf 963877534318641198) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96718788228421268288241712) (lf 900822191732899886) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 123709890896033) (lf 139104664527037))) (node (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 11289668611578937106450) (lf 8264925050528321617936) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1695823) (lf 1080973874214862906) (lf 1695823) (lf 1695823)) (lf 110016824868412175078228012)) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 113263120072728) (lf 16711622837) (lf 16711622837)) (node (lf 1777861) (lf 1135039060915486832) (lf 1777861) (lf 1777861)) (lf 16443662547)) (node (node (lf 88521357582479) (lf 3309943) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356146207) (lf 8265060166213724373022) (lf 35738356146207) (lf 35738356146207)) (lf 1663131) (lf 141303956300021)) (node (node (lf 89464347826477860477239304) (lf 109963646361658) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 141300197630113) (lf 963880283097710638) (lf 141300197630113) (lf 141300197630113)) (lf 942183) (lf 141304358953151)))) (node (node (node (node (lf 1335443) (lf 70927023611969) (lf 1335443) (lf 1335443)) (node (lf 1342130966965370924) (lf 117661167542358) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1026932878649893058) (lf 9372062977818008420398) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7315693637)) (node (node (lf 113810124955787) (lf 3293463) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460787) (lf 927851484065415184) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843418129) (lf 8265060184905422045248) (lf 62127843418129) (lf 62127843418129)) (lf 17114734823)) (node (node (lf 963870385950048390) (lf 3244369) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004373065261210) (lf 8265006121918684200988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101266) (lf 8855401038958056620110) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 16712114357)) (node (node (lf 18144022470681) (lf 109964250185744) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691405487) (lf 8855220876281263800364) (lf 106115691405487) (lf 106115691405487)) (lf 8523604047) (lf 8523833403))) (node (node (node (lf 1140924421) (lf 141304358969585) (lf 1140924421) (lf 1140924421)) (node (lf 1433647) (lf 1117005968225271886) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 7084387493895012302902) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577798375)) (node (node (lf 9731956873) (lf 3162411) (lf 9731956873) (lf 9731956873)) (node (lf 105015777091763) (lf 8855401004873196158992) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595473) (lf 9150666030031676768320) (lf 132505178595473) (lf 132505178595473)) (lf 1144046262452601006)) (node (node (lf 12550660251) (lf 3195235) (lf 12550660251) (lf 12550660251)) (node (lf 95509714816837451367415836) (lf 9297942726354516951070) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14564384969) (lf 9150666047623862812768) (lf 14564384969) (lf 14564384969)) (lf 113039213253971785714155574)) (node (node (lf 123705863954589) (lf 1008895937332641822) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751548590) (lf 927851485944463404) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 70925010214945) (lf 68727329366109))) (node (node (node (lf 13758505099) (lf 9482770504547611443392) (lf 13758505099) (lf 13758505099)) (node (lf 11879702673) (lf 963849490866044944) (lf 11879702673) (lf 11879702673)) (node (lf 14027432139) (lf 9150593966940080570422) (lf 14027432139) (lf 14027432139)) (lf 1941739)) (node (node (lf 1237139) (lf 3195197) (lf 1237139) (lf 1237139)) (node (lf 7010591510958326464662) (lf 1080959575597105176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 1135020369217814606) (lf 1990867) (lf 1990867)) (lf 17248952529)) (node (node (lf 14832607389) (lf 3506545) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971869) (lf 8265006123018195828766) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827037) (lf 1704016) (lf 1827037) (lf 1827037)) (lf 9372063017957968363702)) (node (node (lf 12148121765) (lf 109963243708468) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 8855274920576303972398) (lf 106115691421873) (lf 106115691421873)) (lf 141302345441441) (lf 9445872513900345000124))) (node (node (node (lf 43433863667727) (lf 3162383) (lf 43433863667727) (lf 43433863667727)) (node (lf 11289920815357227327506) (lf 9371729694952907980816) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 114912858300559) (lf 8265069188806141919290) (lf 114912858300559) (lf 114912858300559)) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 3227973) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638710399027) (lf 1008919572671741976) (lf 34638710399027) (lf 34638710399027)) (node (lf 2007261) (lf 1144052857240010876) (lf 2007261) (lf 2007261)) (lf 16577880243)) (node (node (lf 122606352326799) (lf 3539321) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148511) (lf 8855364983772758523934) (lf 34638576148511) (lf 34638576148511)) (lf 6510321741) (lf 141303956300009)) (node (node (lf 1908903) (lf 1135009371618508858) (lf 1908903) (lf 1908903)) (node (lf 9445602264933595480224) (lf 1144024268192858158) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1925349) (lf 140204578889919))))) (node (node (node (node (node (lf 90119) (lf 9445881521099733975230) (lf 90119) (lf 90119)) (node (lf 1515697) (lf 918841539252813888) (lf 1515697) (lf 1515697)) (node (lf 1728707) (lf 9298086850338686091310) (lf 1728707) (lf 1728707)) (lf 1990887)) (node (node (lf 81605370723245044590043142) (lf 3326223) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6863008549520194945170) (lf 7600896307069098344464) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972559) (lf 9298239979323086733370) (lf 14966972559) (lf 14966972559)) (lf 130307497500845)) (node (node (lf 84023517546404981246148614) (lf 3211591) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840795) (lf 1135030259721961496) (lf 3959840795) (lf 3959840795)) (node (lf 5973401623) (lf 9298086866831360507980) (lf 5973401623) (lf 5973401623)) (lf 68727597867061)) (node (node (lf 105014031999119) (lf 3383707) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307647519) (lf 9298167906335885885470) (lf 34638307647519) (lf 34638307647519)) (lf 16980386013) (lf 141303956283609))) (node (node (node (lf 1105927) (lf 70926889394241) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 136352865214584) (lf 7315267629) (lf 7315267629)) (node (lf 179227241136134) (lf 9371765743541136310324) (lf 179227241136134) (lf 179227241136134)) (lf 16443613413)) (node (node (lf 113811198828687) (lf 3522841) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443187381) (lf 7896125277042280857616) (lf 16443187381) (lf 16443187381)) (node (lf 101553901350691461298487312) (lf 8265069192104676802624) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16174932143)) (node (node (lf 10330573028833030774806) (lf 3227993) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 68723570860061) (lf 1008916278163537948) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108007568553951382) (lf 9371954909019137376334) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69827109511255)) (node (node (lf 53328528793625) (lf 1080971122617221136) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691307167) (lf 8855274919476792344620) (lf 106115691307167) (lf 106115691307167)) (lf 14967038159) (lf 17114816755))) (node (node (node (lf 13490069641) (lf 141304224751841) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 1080987068958376032) (lf 12819226791) (lf 12819226791)) (node (lf 13893214411) (lf 8855301946572114755638) (lf 13893214411) (lf 13893214411)) (lf 15638257865)) (node (node (lf 114909770817679) (lf 3326251) (lf 114909770817679) (lf 114909770817679)) (node (lf 135802102669463) (lf 9150666003643397701648) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085556881) (lf 927853686846767180) (lf 123709085556881) (lf 123709085556881)) (lf 70926084186161)) (node (node (lf 33537319477275) (lf 3178861) (lf 33537319477275) (lf 33537319477275)) (node (lf 139101174472891) (lf 7896026205547059920926) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272265) (lf 9372081019704308629600) (lf 15101272265) (lf 15101272265)) (lf 140204444672231)) (node (node (lf 123708011454621) (lf 878304193596047406) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (lf 123710025179345) (lf 139105067180221))) (node (node (node (lf 13758734481) (lf 3227907) (lf 13758734481) (lf 13758734481)) (node (lf 12953460881) (lf 900806796556615696) (lf 12953460881) (lf 12953460881)) (node (lf 14027432133) (lf 8265006138411358617658) (lf 14027432133) (lf 14027432133)) (lf 68727060930637)) (node (node (lf 12013723795) (lf 3244351) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 864793387331960856) (lf 3825639449) (lf 3825639449)) (node (lf 1777875) (lf 1135024767264325718) (lf 1777875) (lf 1777875)) (lf 9445818463007429755056)) (node (node (lf 34636831121423) (lf 3309941) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808193998979228) (lf 927851485004939294) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827027) (lf 2097280) (lf 1827027) (lf 1827027)) (lf 2039929)) (node (node (lf 8486322024707295297670) (lf 837769597188259894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691323553) (lf 8265006131814288850990) (lf 106115691323553) (lf 106115691323553)) (lf 9445746397716005126304) (lf 70927023792191)))) (node (node (node (node (lf 1138823) (lf 70927023841377) (lf 1138823) (lf 1138823)) (node (lf 1908921) (lf 1135012670153392192) (lf 1908921) (lf 1908921)) (node (lf 1459221259950268420) (lf 9150593962542034059310) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1925315)) (node (node (lf 87420906365063) (lf 3457297) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929061901273685835922) (lf 7527136352371890192400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 963880284305670208) (lf 62127843434573) (lf 62127843434573)) (lf 8855504637150434525356)) (node (node (lf 100615985488007) (lf 3342663) (lf 100615985488007) (lf 100615985488007)) (node (lf 103916399648923) (lf 9297870667660967264284) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415315) (lf 8855446073854818779212) (lf 135804250415315) (lf 135804250415315)) (lf 13724918087124272316468)) (node (node (lf 7010483411371519295630) (lf 3211649) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96111964126363120197550110) (lf 9372026940224896368670) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1810589) (lf 141303956054201))) (node (node (node (lf 9597689991) (lf 70926084087873) (lf 9597689991) (lf 9597689991)) (node (lf 130304812916909) (lf 963882481382768716) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 918844287226576948) (lf 114912455598217) (lf 114912455598217)) (lf 15369543845)) (node (node (lf 7600842271574581174410) (lf 3440925) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 7896134284241535614992) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 9371873836529263165504) (lf 123709085573325) (lf 123709085573325)) (lf 17114652879)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 9371954881531346681884) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769369) (lf 9298276019115222040654) (lf 66526963769369) (lf 66526963769369)) (lf 65428660084791)) (node (node (lf 53328528777233) (lf 123156241842200) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911243935) (lf 7896071249239915102252) (lf 105015911243935) (lf 105015911243935)) (lf 14966972575) (lf 9372081034555501134010))) (node (node (node (lf 1171595) (lf 141303956250817) (lf 1171595) (lf 1171595)) (node (lf 4362477615) (lf 1144037461594194016) (lf 4362477615) (lf 4362477615)) (node (lf 13893197963) (lf 963880283634581558) (lf 13893197963) (lf 13893197963)) (lf 16712081641)) (node (node (lf 11879587985) (lf 3227955) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 927827290380009496) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906966728) (lf 1117004871196672076) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13577380161131920359472)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (node (lf 139100906021021) (lf 8264979101420431556638) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117015867454570696) (lf 1163278) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775440055)) (node (node (lf 1008911880453079196) (lf 109964250431534) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862583841) (lf 6862999539014284247086) (lf 70922862583841) (lf 70922862583841)) (lf 123709890961617) (lf 141304224653501))) (node (node (node (lf 112161729937546) (lf 3318163) (lf 112161729937546) (lf 112161729937546)) (node (lf 1466419) (lf 7084324422609508073488) (lf 1466419) (lf 1466419)) (node (lf 15906480325) (lf 927851486883987514) (lf 15906480325) (lf 15906480325)) (lf 110016824881924623630630988)) (node (node (lf 1482899) (lf 3375425) (lf 1482899) (lf 1482899)) (node (lf 12953526455) (lf 1135012667535654936) (lf 12953526455) (lf 12953526455)) (node (lf 16443482329) (lf 1135030264822464608) (lf 16443482329) (lf 16443482329)) (lf 7986896947)) (node (node (lf 88521357615255) (lf 3228023) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356211759) (lf 1117002669354844190) (lf 35738356211759) (lf 35738356211759)) (lf 1728715) (lf 70926621122649)) (node (node (lf 401417) (lf 1008906383028650038) (lf 401417) (lf 401417)) (node (lf 141300197728441) (lf 9371810776238875213870) (lf 141300197728441) (lf 141300197728441)) (lf 876645) (lf 14093884496544902398014)))) (node (node (node (node (lf 1204363) (lf 70927023808577) (lf 1204363) (lf 1204363)) (node (lf 7181033517) (lf 112163609403468) (lf 7181033517) (lf 7181033517)) (node (lf 125907840344261) (lf 9298239972726016966702) (lf 125907840344261) (lf 125907840344261)) (lf 8929278100447367282850)) (node (node (lf 113810124972175) (lf 3211543) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622771) (lf 9298023783451228373008) (lf 12416622771) (lf 12416622771)) (node (lf 62127843434513) (lf 1135017070146060352) (lf 62127843434513) (lf 62127843434513)) (lf 17114734827)) (node (node (lf 819742003734659206) (lf 3359055) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 9297942725255005323292) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804250415255) (lf 9298276018015710412876) (lf 135804250415255) (lf 135804250415255)) (lf 16980582645)) (node (node (lf 8191210140627843072142) (lf 878297594512916496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608588390430) (lf 7527055302971760164908) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6510338135) (lf 9187586568371679461560))) (node (node (node (lf 11208417415) (lf 141304359002361) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 1008919579315667022) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013001) (lf 8265069185507607035956) (lf 119311039013001) (lf 119311039013001)) (lf 974951)) (node (node (lf 44532435656719) (lf 3277089) (lf 44532435656719) (lf 44532435656719)) (node (lf 30239992635415) (lf 9298086833846011674640) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178595529) (lf 9150593972437638709312) (lf 132505178595529) (lf 132505178595529)) (lf 1144046262452797646)) (node (node (lf 12550643867) (lf 3514795) (lf 12550643867) (lf 12550643867)) (node (lf 95509714830349899919687724) (lf 6862972508620426952734) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12691900407449987498008) (lf 9150666042126304673878) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 113039213253971786519593014)) (node (node (lf 87046201075363972919787536) (lf 109962102816798) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200551833759) (lf 9298023798844391161900) (lf 140200551833759) (lf 140200551833759)) (lf 70925010280529) (lf 70926889558109))) (node (node (node (lf 13624270987) (lf 9482770506747171700928) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 864770297587499024) (lf 7583703057) (lf 7583703057)) (node (lf 59928820162629) (lf 9371873831031705026614) (lf 59928820162629) (lf 59928820162629)) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 3424565) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 963857187447488536) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609906933904) (lf 1008919579651211342) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175177905)) (node (node (lf 12684894365) (lf 3441009) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472877) (lf 7527136360068471586846) (lf 139101174472877) (lf 139101174472877)) (node (lf 761883) (lf 1540156) (lf 761883) (lf 761883)) (lf 135805995245751)) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241696) (lf 7527109347266800336942) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141302345474209) (lf 139104127525053))) (node (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 11289920815357227335731) (lf 8855220860888101011472) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436465167) (lf 1135017069743407162) (lf 5436465167) (lf 5436465167)) (lf 110016824881924623227781164)) (node (node (lf 47830433718291) (lf 3547567) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711688377) (lf 117661166649368) (lf 16711688377) (lf 16711688377)) (node (lf 2007257) (lf 1144046260170244208) (lf 2007257) (lf 2007257)) (lf 16443662515)) (node (node (lf 105014166282391) (lf 3342711) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956079) (lf 9298077834343338311710) (lf 69823350956079) (lf 69823350956079)) (lf 2056347) (lf 136905775554793)) (node (node (lf 1450151) (lf 109964250529850) (lf 1450151) (lf 1450151)) (node (lf 7121298999747529801888) (lf 1008916279371497518) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 942187) (lf 17249067231)))) (node (node (node (node (lf 1597587) (lf 70926889590897) (lf 1597587) (lf 1597587)) (node (lf 1342130966160048138) (lf 123158725419104) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 6912925775) (lf 9372080992216517935150) (lf 6912925775) (lf 6912925775)) (lf 7852564549)) (node (node (lf 113811198697611) (lf 3326231) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170917) (lf 1008916277358231568) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192721) (lf 8855355995265201438784) (lf 62128917192721) (lf 62128917192721)) (lf 16175128783)) (node (node (lf 7896026205551422750854) (lf 3260753) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126003273486450842) (lf 9298023790048298139676) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 999917878962176150) (lf 9371909873022863589454) (lf 999917878962176150) (lf 999917878962176150)) (lf 16980549813)) (node (node (lf 18144022470673) (lf 963859940119330832) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115691405471) (lf 9297942734051098345516) (lf 106115691405471) (lf 106115691405471)) (lf 15101321431) (lf 17114833147))) (node (node (node (lf 1677795333) (lf 141304358969569) (lf 1677795333) (lf 1677795333)) (node (lf 4228243471) (lf 1117005970372755534) (lf 4228243471) (lf 4228243471)) (node (lf 1044953874296242312) (lf 8264979114614571089974) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023655)) (node (node (lf 10805715087) (lf 3195179) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 8855446040869469945872) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 9298239982621621616704) (lf 123709085556937) (lf 123709085556937)) (lf 1144046262184165550)) (node (node (lf 12550627475) (lf 3228003) (lf 12550627475) (lf 12550627475)) (node (lf 95509714830349899516968988) (lf 9371729702649489375262) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16711885015) (lf 9298240000213807661152) (lf 16711885015) (lf 16711885015)) (lf 113039213249465437307715638)) (node (node (lf 106113677910161) (lf 1008913529518686238) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548574) (lf 1008916279237279788) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 106390194929471084095537232) (lf 68727329366077))) (node (node (node (lf 11611119755) (lf 9482761497348356702400) (lf 11611119755) (lf 11611119755)) (node (lf 16174686383) (lf 1008885487810838544) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871749) (lf 9298167919530025418806) (lf 130305886871749) (lf 130305886871749)) (lf 16846266603)) (node (node (lf 1269907) (lf 3244349) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651925158) (lf 1135002771930857496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 1144027568472571982) (lf 1728659) (lf 1728659)) (lf 17248952497)) (node (node (lf 1302559) (lf 3178869) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 8855301933377975222302) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1810643) (lf 1769560) (lf 1810643) (lf 1810643)) (lf 9372063017957968232630)) (node (node (lf 1026919682631049378) (lf 109964250480692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691421857) (lf 9150422825756193669166) (lf 106115691421857) (lf 106115691421857)) (lf 141302345375905) (lf 9445872513899808129212))) (node (node (node (lf 81604190059559036492267526) (lf 3211535) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 102816619602099) (lf 6862999522521609830416) (lf 102816619602099) (lf 102816619602099)) (node (lf 14966989007) (lf 8855364999165921312826) (lf 14966989007) (lf 14966989007)) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 3260741) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228358203) (lf 1008923970718318616) (lf 4228358203) (lf 4228358203)) (node (lf 2007237) (lf 7896134317226884448332) (lf 2007237) (lf 2007237)) (lf 16846315699)) (node (node (lf 122608365609119) (lf 3187075) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216705591) (lf 9298086841542593069086) (lf 69823216705591) (lf 69823216705591)) (lf 6241755165) (lf 141303956299993)) (node (node (lf 1450149) (lf 1135014320964337722) (lf 1450149) (lf 1450149)) (node (lf 9445602264933327044768) (lf 8265060175009817395246) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1990885) (lf 17114816703))))))
set_option maxRecDepth 524288 in
private def p530012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4be0978d53026205140b485570046356c201803d007e00ec0028003000208f411f8d590e66051c1578101112e226444d886510d221b445f88cd1102242c04084751c1a35947078d5509ea357c2848e111c16355a708c3df05360c241af4e0f800a1bbc13e4e0d855e07cc0f58005000618fc40182cd0d82355432b827504fa0884376832f052a053446b897b115d051e399823f1ab204c40a281690046356c201803f007600140018001028e35543f784f51aae357c7028d650a12040c44b889b10ca21b445f890b1c17381c110822b1ac218a4237865d0d1e107436a8e098da21102703c0010be6109a702c7ef1aae008c6ad803f000a000c00086fd0c7e200c3b28dfd0a063584081865904562274110886f1189051e0988169007e0014000814705721bbc0808e0384fa225c397c9811199051e399823f025e04c40a281690046356c01f81f303de001400180011aca051c31f8d571bfa358432c822b04421cbc700c8c50ab204026fec4030c5211bc32e868f00e21a4c36984fb09fe00643ee87a10c2d1cce11f8d59026205a40118d5b007e00140018001044a1ccc1578101112a225c4318865124622fc46682210bee09f46aa82cd09ea38046b24733844a08fc11e812f026205a40118d5b007e001400180011bfa040444a889710c6219449188bf119a08842fb827d1aaa1ccc27a8e0189fe37fe6af8d630a121dac29a4dfd844a08fc6ac823d025e04c40b480231ab600f401f8005000600043978d5503b603843998d7d1ac61bac3f78d570e5637f4145829109ea357c284876b0206225444b8899113a218c432886910de257c45f888112ea088404085ef0be6196423a870b0e6a35843dc87e51b5e359a6fec6eb047e356411e803d007e001400180010c0e37f404084750d821f943fc8d670ed2142c0818897113a219443788bf12ea08842f987349bfb00fc0028001110221a444c850b02051cae37581db0006183432b865d051608846b08291117a230430d87bf10c621a44af893f0e161cac2fc47ef81c2076c14d8309050d1cce07081db044a356409880231ab6100c01f81f303de35940a386fd0c7e200c145855b053e1ae430b82650c5208ea397c23f1ab208f4097813102d200f401f81f303de001400180010572359431f8803028e355c2ad86c108ea020443f888110ca21a445f88cd1132088408185f70a0609ec3b282930de2358a2adc0050006000430686570eca088428188c502061566437889c828f35646b288031aa6156c2ac855706460f7c0a688ab115a21ec439898511e21fbc1e98af0825f051c6ab813102d200f401f80050006000409782250472358432c8221117e2304432886910fe225c49f808100fe04040818475047a08fc15785031ab237dc6b287331afa1cbc2fc861b1ac504be0cd8131028a05a403a80231ab600f401d8003000204bc03f887f10ca22fc11186570cb23584314846f0d1e01cc36a86d701ad04be0a38d57028a08f411f8d59025e3554070829b01e504be0a38d57026205a401e803f000a000c000812f05220aac6b186ed04f62334432887f112e0204080810308ea0abc15c85031aca37de31f88031bed04be0a38d57026205140b480231ab600fc0028001025e040444b8865119a37ee13e83dd8dda376a097c19b02d204bc07a80750046356c201803d007e00ec002800300020abc15c8d650c7e200c6fc83c3078e0f841ee83db1ace37ec23a808110fa22044318869116a22640db81030b7a16ec2818d5d1abe1d94233842b0bfe10726fdc63f0d7e1b042fe860d0c2219740ef875d0c9e084c37381e708ce003c0384df98c7e06442d585af1bef1d9430686c09beb1bf41474df392fe22f26f7cdef118937c61f58d669bdf020c442c86f110937b640186c09bd70a4c6ed4de9847e379e02680889bcb0bf413b4de38a0e041a140c28101e53786149827a9bbf22fc6eec98110fd376e27f8d629bb31dac39d4dd78a0e109a6e0cdc11aa137562db876d0a61374e4c088be9ba31bf41454dcf801e11bc03845f18be23736180827a9b9717bc11f82ff044536fe0198d4f004e004405b808102be059c6df4dc987d6354a6e3c77f1ac9371632e86d30d19370e0af80809b8300cc6a74dbf82360b2c6ac4dbd884a12846ddc90512fe2462655cdbb1956348c4158ca6995720a44178caa9b7734a4690882d195136e61438d549b6f1cfc6dac9731b67254c4854db1878635626d7c65d0da61af26d6c0371aa117762ee8d529b572a7424f8cd69b53216c2a688569b3b036c6ce4da7856609f26d2c4251b4722fc6d0c981120d0a8614c82a10425367e1e587b9066d36761598d9b860a09f26ccc63f09061b5435d46e38c4e1b8c3e4868c9b2f00b444a89050206108c0af8475016536562ef83f303a9364e3718d609b231bf430b4d8f88d61b8c26a4d8d8de2189c30b473d91f2102a29dc53b1abd0426003800b02150416082800902111ce639c85f50e79362e6b087cf1aad362631b8d8788ee00ac2124d858856357c31b802b1b0714142134d818bda17cc33a4d7f8be217dc33a4d7d855e0ae46aa81db0dee35ee15180e1051535e616580e7023d35de1498d759aaa35ce0ed80e1004135c61e48167072935be01980c702ea02aa043c167010b021400380869adb11546b5c0c309a935a630e84570cdd) (ReplayFast.packedGroup 6 0x21dc0ac815502a2355c6ff8d5301ea00f401f80050006000445882af116e359470f8103112a226444d886310d221b445a8881121606d40408e2307a211d436087f91acd22de6a98075007a00fc001800110060dec6fc8475078602041e38883036a21b445b4877922621dc11e83291bfd2b4e14880f28ab718b430b43298046356c01e803f000a000c00088b1055e386c70a8d5510ca13fc3f7855b117e25846b18d571aca387c3758103112a226444d889d10c621a4436886f131a220448589750102388c23a86c10d761f943fc86c31ace1ee43b48735106217b42f9870b06520882489c877029608f401f80050006000430686110cae19743308d61047e356448981591aae08ac11088bf10ca225c70a82af0201244e6b080231ab613ec00189131aaa13fc6b18e311aae1f8411587bf161e088458d83ab117e260470a49139c1a386c43288cd1bf521de0a5823d05f608fc10c82151ab221dc45882af122605646ab83011aaa076c07080f1050d244e45882af05f6008c6ad803d007e001400180011c5635540ed80e109fe1fbc1478d631aae181c37e86ff09f6359470f8103113221a4440808108ea1b043fc8d670fba1ee456948b1807a00fc00280030002040444c889b113a21a4436886f1102242c4ba808108ea38ba43bc2fb0c1a184443b81591aae0c046aa80e101e20a3243bc6110c1a0bec43b82af1c56389a43bc65d1ac2184430682fb0046356c01e803f000a000c0008101112a225c44c889b10c62194434886d128e2334440890b010211d41958e25064e355407084ff051a358c14d87bf1aad0c9e17d8301064e355a195c65d1ac218142fe84030d861afc3fc88031ace35943628d5d08ce361420e43278046356c00284ff1ac61bb42c0829104f1052e11e812f0046356c01e803f000a000c000832b0202225444b889911362274431886510d221b4437894712be2334440890b12ea020423a8e3305f608fc10c82151ab238bc30686110cba35840a58d5501c213fc146828f1ac60a4414d82cd0c36355c6b283270dd61c420a5c65d1ac217f417d81450046356c00283011aae052c37782790522376c201861b0b0219d47128455091e10746c28d5c8b031ec43da836107c2359a0a5c65d1ac2181423a80231ab6359440186bf0d8638942c0814b116221dc48984ff1ac6186c339844508ee116271ac7691bb538ce0028001007e0cac080803d000622644348881010211d444e886f12ea226c436890b112e219446688bf047a08fc6ac8e2f0c1a184432b865d044235841158d571bf63554718c0e105360c241464dfb8046356c0028dfa9c5f008c6ad837b1aca13fc6b18e230d82142c3f287f90e721da46b34e23800218cc6f6c50b084d0dee31f8dec8657051411e803d007e00140018001055e388c17d837b1ab2385443289611c5635540ed80e10fde0a1c1478d570546181c30686fd1ac6359470f8103112a226444e886310d221bc4c6888112ea020423a832a9c570bec15780f500ea008c6ad803d007e001400082b9060235946ab863f10060ef41e283c707c20f7c6fc8d671aa6014471585fd0c1a1d943ae85030206225443188b5124606dc71085bd1c5b119c6ae4e2b8046356c01e803f0006000435c86c10d8611d4040887d10c622d448c81b7060616f40368e29897a3572713cd5501c20a3a712c6710c36376a711cdff055e051411e803d007e001400180011c2a21944b08e1b1aaa03843f78d570ab635946be8d631c3e040c44a889911362274431886910da21bc4c68881121625d404084750e560cac31984268e570abc32e872b04563582195c6eb0d821aec3f287f90d86359c3b487b90e6a20c42f6832b0e15387e0118e191ab5381632c85f88ab700f401f80050006000437e863f10061d9428181031c0a226411288690ab6220436084750101386e1578e1510ca233445f80231ab600f401f80050006000415c8d650c7e200c70d85030206225444c886310d2248c440808108ea1b042fe860d0eba387c710c7670a06100c20e85450a6a357a70fc4671c3b11dc6ae4e1b900618fc0118d5b007a001400180011bee1d9423a860d0dd21bc404086b904f6358c43e86c305220a4c4318d57123205a418188a980e20c1e00b80f28607115423384a51ab905a6001822504720884099c6591ac104be0118d5b007a00fc0028003000205a409783071aaa076c070830300fe21fc440886510d222a444c81330202040c17d82af051e1bf46b28e198a12385e27a8d5e86070c0c6ffc23f1ab10c0e1838d5501c2076c09781690046356c01f80050006000470b82af059a04046b28895112e218c4328923115204cc17d83031aae0a6c14686f709ea37fa70bc23d060e35540978169000a000c3f78d571c2a219445483030265385601e803f000a000c000887f112e020408184750a0637dc2858d649c271bac30d8e1190ca24f42fc4307825e05a400280031c1a219445483070265383601e803f000a000c000887f112e020403f8101020611d411e82af05720acc2818d651bee3562705c63308491cce00286e91bd609ea098c0d108ce01b2097c13102d2008c6ad803d00060004097807f0aaf21f443f886310ca257c45f8223043617bc2fb86570cb208946b0862908de1a3c34986d309ea13fc3d88d67028f357c6b1876f0e11)) (q (ReplayFast.packedGroup 6 0x58403f887d1102218c43489191246226448481030a061cac6b287311c4629f45fe86b9099a09ac06b472b880618fc1bd87630d721d9423a87670d8617fc181841d09ea12dc6af8d5d0b7214e22adc871113d0a061938149116205846a9815f025e008c6ad8403007a00ec001800115d6355443a82fb1156359431f837b12260a0435c8475144a355c041887f10ca23340da87330657156c6b1428186f611d444e41498c1a18440a488031aca0a0415782b91afa35546b180e10fde0a3c6ab82fb0e550a060118d5b0292200c6b286a90a161a5c097803f000a0004083889b10da242c1958adc829319746b080231ab613ec330860d0c0a04bc01f81f302be05846a98149055e0f0c1ef83eb1aae359c3ef87bb15bd0526302860d03e605840af865d1ac2195c09780231ab600f400180010292355c115821f117a22fc27f886310ca358c4a3887f120e1efc0418e2508ea0caa0a4cd530cae184430680031c620f7c6aa83c105f6052411141f3825e00f401f80050006000403f888110d222640808103055e140c70f814b8eca3592097c075029605ac0b0807d025e07ca0dac005036907ce6a98d5902be08f407a80231ab600ec0f982af01fe22bc6aa84ff0fde13d46b18d571abe0f9c3fc88030ffe20146b38d650eda1ee433f8acf09f60a043ee863b0d5e1e446974acf9ac6355c6b387b91aca357c3b686250c521e443ed85251a710a060aa80e103b6100c14086168cff358c6ab8d670f7235946af876d01c2076c14782870e020a5c27d85210f2a1f7469c43e782aa038427a8d5f09fe358c3f781db078a0f0c567831507c60f9c1f58d650f2a1dac33f86070c8218ec145829f042519fe6b18d571ace1ee436086b916361f6c33f8dfc963733e4587c651096e1102457c2af02aa008c6ad803b0572359431f880306f6244c35c83c50786289417d83c707be0f9c1f588af0bfe1894316875d09ea1e6a457cd671aae1b0c31f80231ab6100c01e80050c2e1ba43788d6305261ee413d88cb10c6236c48c83370606089420e8dfd0ca212dc37341f39aa6356411e80231ab622bc6aa84f51abe2bac3f287f91006359c6b2850903e52bae0118d5b09ea357c27f8d63007e00140008acf1aca1dac2848107112a2ba643189230a692b3e0ed84030dfa0b3431f89130c2e1d741e1862507d61e6a457cd531ab208f40118d5b007e00ec0028001064e21d417d88ab1aca18fc1bd889d0d72355c4898a25115e17fc30c86290c5a35846b187bf0dda0a4c13e88cb119a218c432895f112e1c2c08387670a061d6a512c1550032075c0ec88d709ea084c4788d5e915f22bc6a9497592be1c42489c2c507c60f0a478c6510c9e1b6427f8a251ace1dbc6b148d7819e22de132806a915f09bc0aa80231ab6100c30b86f9063e15b42ba805102621222455c0231ab600fc00280011c1e233443288971c32041a44ec32707be0f0c43a830b061a0bec0aa80231ab600f401d863f06f60b5c16286b90d86227431286290c5a18bc1098d611ac608b406786df00e6359c23684170f6a1f64550489d8c7e05540118d5b080600f401f8005000213ec44e8617003213d46af8507020e225444b886310ca246445f830302d201c244ec1550046356c01e80050dd21bec13e88cb119e218c434891911820c0c0b4891300e2014c2bc48758046356c01f803b000a00041e283c107be355c18088751aca383c4668865112e21ee285810690eb0fac1f383df05de18fc16b86b910ea21cc43bc6250c5e084a439c40309f621cc30b487583ae27d4328821290e7359c6ab86f10df2358c3ee87b915d50c9e0118d5b0fca1fe44018d671aca38640f9c0231ab600fc0028001020e227443789751c6a1ce2097c60d0c22052c0b58d59025e35547188d570046356c27f8d6301c2195c0af823d000619746b0822b0f7e07cc157828b051e0a4417d82210e5622f46b288631006236c1e183c7066d07ce3068611029605ac6ac812f1aaa38c46ab80231ab613fc6b1865d1ac21efc30d822b01c213d46af8657007e0014001800103e60bec11088bf10ca225c6f141f3800a0004146828f05220b346b286eb0a121dac083870b112a05b64bf895e825f195c30686050bfa052c0b08d5302d6356403e815f047a008c6ad803d007e000c32e8d61025e0c041158221117a218c48c892302da0abc15c8d6510061d943ae83c31c420fac23383031ace07ae3628d5c82db000c32b83010cba358411582210293230443488cf1bf504be0a581611aa605ac6ac807d02da057c11e812f1aae0f7c1938149055e0ae41e188031ac905266ac8d57007e354c1ef88770616198c33080231ab613ec0aa81eb029207cc48983d389d615e20f9cd5302aa00fc56741eb9ab2355c01f803d1aa60f7c43b830b0cc6198432e80231ab613ec302815503e607bc0028001115622b4457887b10e621d44c288f111ae0f4c0f588cd10ca225c08384eb0af2244c40288b6922716840e748b7995e323454886bf0a161fb413580d10ca2202437341eb83e607ac002827504fa1bb414a487787821aa457443278cba358432b814b02c2354c0aa816b1ab2057c11e80231ab600fc002800105f608541dd83c1055e200c3548d650a16041c44a88971136218c432886d128e23344858327065638920dac6ed1bc1052e0a5823d1226) (ReplayFast.packedGroup 6 0x220443488990206140c1f382bb1aca0acc6aa86fd055e18fc3b24149910221a44848422826704cc157814901ea008c6ad81eb07621fe440187ff100a359428582b91afa35543f784f50cfd07ae099812f01ea07ac6b282b91afa3554194815f02c203fc6a98d651ac6008c6ad84f51abe1dac157803f09f607cc17d8ae9000622f44828a2483e735946b18d5f0ed61fbc6ab80e103b60a1c14783bf052e1c0437f83eb0f2a359c3ee87b90a4634e20f5c149048e090c09982af0046356c01d863f07ba055443983af073a07ac2ff88770eca1d743c28781039e072c2cf80d109f617820f5c14910e60e741d782fb03d60f7409981f31152294e37e8d54915304cc0a483dd03d621cc17d83af073a07cc3788d63025e000c4548d570e662334467886510d2241c70688c101fe28967038222915304cc0a483dd03d621cc17d83af073a07cc3788d630dd2008c6ad81550c7e04bc01e803f000a000c0008a2501fe294c45e88bf1182218c43288691246251c43f88cf010609ec23a82910d6e1b0c57588a91ac2196458d48a982aa11bc11c88a89637186c5674aeb89ea357c29a85330ede123456fcd670dba3572567c6730cde08943d8836694a7008c6ad8155080600ec001822302d219646b084f508de1074039868f01a23822512c155025e00147068865117e2334512827b002e2b4a0f9c1550c7e0abc09780231ab6100c001861703e61d7400c80ff0ece13d46af8a530446086c5128659044a37f46b04a5382aa00fc45e8863124614dc2da81ce944b008c6ad8003044605a432c8071116311bc6b0487387ba18fc0a48247048604cc15780231ab600ec43985ff10ee07cc1f1815f077d21ce09982af122635540f583dd0c7e008c6ad803f11620efc1ef83eb10e6279e1808d5690e726a443948b18046356c27d83dd02aa18fc09982af025e100c01e803f00760014001800102be05fc0b9807f03e6220437c86fb10d215e444c846100a6040c20e81310a0613d43b18653088107ae1ee863f02660abc09780231ab600fc00185fd0c1a195c32e81f30eca1d746b0815f01fe1d9c0f584f5077e357c17d822315d222f20f5c0231ab600fc00183df07d6355c6b3822b0f76087c45e88631246251c7108e2508ce07aa1eec63f0292091c1218133055e04bc07a80750046356c01e803f000a000c0008d5302c201fc0f9887d10fe22042ff860d0c2a1ba437e86f110c621944348d551ac622d4491895f117e233444c81030a061d8c3b387331aae056444e83dd05f6088c13d81690bde0a441b387b10e110f7631f80231ab6100c01d83dd077e1adc01c88b0913b100c1e383e1113a06da458c5af03220144457c13900410f766a9803b064e0f72399c30103690f763b3803f11621e143c08d5f1ace16ec29c43278c9e0bdc4278401042608cc15481de82670c9c0998d650046356c01f8005000213fc70c84f51ac6041c6af88950ed62ba2099c149048e090c45783e702c2354c0af812f0046356c201803f007618fc09983dd05f61ccc6aa81db01c21bf430b875d05160bd443b47338c7e0f9c0b08d5302aa04bc01f800500021ccc23a86b7028e22fc460886510d2225c467810704fa140c3748764828f008c6ad80050006088c10d85ef0bee1964112827d1ac2232c314846f0da637f443186931ace257c3d887d509ea051a1eec3bf07be0f8c1f58d5710ee0f741808d551227076c0708df487bb279c43941338c7e091c12181550046356c01e803b000a000c00083a307520b341628d55026622f445f88c110c62194434894710fe233c04184750d6e1b0c512832b04fa09e418082911aae0d841af87b1044a08e46b086591c4904ce31f81550046356c01e80030002244c35b8475010621fc43288cd07ba04ca489c03b0046356c43b8155144a22c631f80231ab6100c01d84fb0c2e1bc437c88b10cb235843688213046e077c1548dfc916300ec001821f044608941808d5706be0d8c15482130da21b643ec432b88061ba4376832a82670014001827d04f20c041488d5706be089411c8133043d22be1f381611aa6057c0a4812f0cae1844306815501ea008c6ad803f000a000c00082470cba35844578d651c32041c44b8865117e087c111822504560bec6ab83df1c620d7c1df82ed05c122be32e8d610cae1834302803f000a000c00088af0eca140c083889710ca22fc10f822304560bec6ab83df077d22be32e8d610046356c32b8155007e0014001800107460ea41668d55115e041c44b8865117e233410f82250456355c1af8291055609e43768d62915f13d42838d5e915713fc3cd489f8dfa382c3b2489d9ace16f42dd8d5d1abe119c215841c90eb0b343b24733807a00140018001010621fc43288bf119a09f42fb822287cf04bc01e803f000a000c000807f02022204140c9711131052609780f50046356c14082af02921fe440187ff100a359c6b282b91afa35546b187ef1aae1ee41f380ff09ea13ec3ee852518150f9e0a488031aca0ca6097803d007e0014001800100fe220443488991c3e040a0a4c281055e052409780231ab600f401f803b0e66055443a8d55113a0bec194815f07cd22761de83c5037e294a43ac1550502052415c8d6506f611d4457815f1c560ca2399c281055e052409780750046356c01e803f0076001400180011aa6))) (q (q (ReplayFast.packedGroup 6 0x86a478c0231ab6055401b8d4f009e04c405f84031ae635546fb8d650c7e00f401d802109ea184430a899b1abe110447886530d6e11d46cb48998fca00fc00280011bee359440187f31ab2359c0b182b3060a0f3c0808393113225c447345819aa6354401b8d4f0046356c201803f0076160400e80e101be35546fb8d650c7e378c2438485090604cc09786170c4a13d46054d97807e0014000875b0eba140c15784231bea041a605c0e31aa2357c28f84410a0e2bda2c0cd530b02354401b8d4f009e008c6ad84030042076c301860b0c22355427d841d09ea13ac6af85071816121c24185e30a3e35742dc8a42981700ec35b86c10ca2302c22086590dab1b546b045819aa200dc6a780231ab6100c22a846708de11846ae8d610b02007407180e101be35546fb8d650c7e378c23a8487026607ac30b86190c5a358c6cb86591815365e31f80371a9e013c01e803f000a000435c86c3094a246448d886310ca24146cb8949084a140c28385f30eb6357c337877f0f6a359a6fbc03f000a000431b850b0572041c2138df59b66226a6f1c0e11aaa00dc6a780231ab600fc00280010c7e37846ac81630566040444b889b10ca21b4466890b060a09f42fa86e90dda109c6b185030a0e1d6c3bcc7791abd378606f80e3009e092c1bd80b3031a07aa2c0c0231ab611bc6b084671aba11546a880371a9e013c201803d007e0014000802103b2076c30586110c2a19646aa8c0b0d821ae423a86c3094a246448d886310ca232c4828d97129210942818e190a0e17b42fa8d651abe19bc33987650eb608ac15782f10ef2355c13c827d05ba358c0ac829105f61602605c0371a9e00fc0028003000208f41258d59060a058c1598e0104452c6e45f8981112d2bae0418ae9923229564bf887c806f00dc6b280231ab613d46af84ff1ac628963b5803f000218dc282842713cf14d4496c905121325fc49148ab8ff23562454c6291ac122764828863124613fc6b18e170a0a16e43b585368aaf24342fc886f128512f620186030c16184420e86b7099a264a193c8630293257c384412f89d607aa08dc4270a0a385a01bc11b025e354406e814902aa03cc01b8d59007a000c000823f01060c9c17f83050763355c14d8d54823704bc6a880dd0292055407980370046356c01e803f0236057c25e800f076112f66ac811705a6355418284771aba04c40688051039629541a08316876304c470e4149806e35646a98167023700dc6ac812f1aa200f40018001047e01fc19382fb060a35541698912806f04bc6a880dd0046356c01f82d9006e05dc0aa811b022e13d4281800f1abe13fc0988d631aba11dc439890510c6248c29a85330ede16d46b383eb039d00de01b8d53025e354416c80231ab600f401f8003000218fc401814905f60c9c03f808302be11d41e185030a2e146c28c8d5f08ee357423383b10d6e1b5436e8d611ace19642dd8223117a218c49185328763200c31f80231ab600fc2fe860d07621d744638e2110e224b21e1c0dd02350c9e0118d5b0006155a0a4c803006e04bc6a882d901ba008c6ad803d0076000c00081490486091c1e1815f077e0f9c1938083110221a4484887302350c9e31f8475064e145c28d84771aba12f435b867f0db61b74099875d05ee22aa1f3c05102a2050a193c63f0eca0c9c30686b687870524121812f1aa20b644898d55100618fc01b8d5300ea008c6ad803d0076000c000807f10fa21fc440886310ca21a445a88cd12120f0c43987650c1a1bc41f38d63077e1ccc0c1818b1aae04cc0ac846100a619fc036847b01ad21ce000872b8a06108a1f3c0231ab600f401f85ff0de222746b187331aad0f0e01e8003006e000403f887d10c6248c401863f1aa604bc6a882d90046356c01f847507860efc0c1818b097a1adc33f81330eca1d7428185170ece357c23b83e70a6d04ce37c86fb026519fe201846100a6114a25ec63f0c1a07ac28c8764878711d401e8003006e000403f887f10ca22fc43e8863116a05241238243025e354416c89131aaa200c31f8d53007e00ec1e381b707861adc19385171abe11dc1f3c5bb15bd0c9e3b287630bfe185419343c38046356c01e803f000617f432b889d13ce088a0a4c803025e354416c814902be0f1201bc12f1aa20b640118d5b080600f401f803b000208f431f88030292057c03e83c5078600dc28185170a3614646af8423120a241c43188651232248c45f83b106f61ae43618303161e10742ff875d0ece14d21eec4bd01ad0ec617d80231ab6000c32b865d03d608846b0830b0456355a0a4cd53025e35440118d5b007a000c00083b107ba140c28d85190292200c31f840308ea11dc1bd86bf1aba17f40f5846700a204dc03684cd08390f76401863f025e354416c80231ab600f401f8003000237dc3b284750c1a020443e88631232248c39543b1900604bc6a882d90046356c01e803b000600041de83c50306062c01b85030a3207ac1bd8475029305240404329910207ce4b8890883d71984331813389f615e201bc63f0eca1d8c2ff860d0c2a1ae41348327006e079a097c03d0006000409781331ab205ac03f83e711060abc15982bb10da35546b288e903b6038437e891305160bec14d8d5703d61f941ca83cb0fe6359a0f5c03f026635640b58005000200f4001812f00fe) (ReplayFast.packedGroup 6 0x12aa715c53111f6260449243e187c23562713c87511f1258e17d8df890d321a44b187109c4725c44b1488790e2221a4bac8cb10c625d2436c86d1105112622484470d6d38866a7804f00d5387e0b58d4e82db05b44654e1d94aa257a70dc94b1c3321a44b187089c2f232c431895f0e1d231e43888c69c2b29243a589ee9167168c44e43ad8e821d5462e40e18dee0a8c07081db1af60eb4146415787e6055c0e7487990f222ca706c1db1aa938260908ae48fdf0abc15d82b90f2b35643f78d548f231e4410787949c0f0c343e3865e815702ac6a74e0181c235526ffc875128d24260ed86f71c612256484889490eb218c46546fd8dfa21d26fec8d50e1621c44b4417382e6354a467c971119d37ee441895311d137e60018df78cb208ac1104327864e25aa27fc4ff11292536436894c9be31cbc4b64de390da230a6f0c8cf12e223026ecc61b128e257c6bf870a9b771d9c3844d978f7e186c376893c8cbf1be432f87ae9b23055c6a94d7383b63642605c3010441298617d822094b30014376829304f128966aa82cd0fdd0a6e0ed80e10dfa0a6c14549a985f609ea4cdc6f10eea1d724c9c7bf127b0a4c388492b82e60c2c1f3410182c20402188c0e103b60a6c146830f062215e248fc23f011123c64bf8894917b02fc6a7489d8b0a178244cc7bb10e708ac33a486f8d8212c435c485d824216ec29b485b8c3e102a3fcc6eb0ed61cd23e7c6590ce91dfe3758dd88163120c36e863f0d7d02be057800f01611d963e783f310b5160645e84ff92fe251a27ac449088e1b0225ec7b50f7e359c6ab81571b2911be00186b70d7e195c11e821e88cf16dc1e9c6c5094104be0978d60826321bc495412f8cbe185a08dc85b1acd024642e8d66807f013c05f815500d900f627a8d5a8077368449e403792fe2412011c0371a9e013c0118d5b007a00ec08d80331aa204bc6b2809110061fcc4008d591ace00fc6a980bf02aa04c403684f51aba11bc2368d5f0b6e35842f08a9f0d8a226455f403f8046356c0b183cf1c2e00f401f80050002141c2dd8103036e22544bf88b4828f254c48f4091806e353c08d80331aa204bc6b2863f009e008c6ad803d007e00140008091017e055403684f508c211b46af8507028e356423383d308ea108c485886d1136041c081838b070e29f2233c0231ab6055427a8d5f006e353c0198d510a0e051c6ac80bf009e01b42378d6100d6089401e803f000a000c000823d0cb2087c45f8865112e041c081838b14c10f4e36080af0cc205c40be83d2828f00dc6a780bf009e055403684550046356c0988d5d007a0004125817b015e11d4211890510c6246425185b50b6e37c40e8412f8046356c01f8005000218dc2858427121621b444d81071afa358c27a8a251abd02466a980371a9e046c0198d510046356c01e803f007618fc0978d5902c6051c04884670979051e01b8d4f023600cc6a88d53025e35640b1803d007e051c233c093014629420a3c0371a9e046c0198d511aa604bc6ac8163007a00fc0a3809181220284528412f8c7e354c01b8d4f023600cc6a880350026013c0118d5b080600fc01d824b08ce12f423a8093090e1214241806d00de0544099812f1b2e185c35c864f0c5218bc13282130f021b9a25ec4ff1ac6100c36086bf0bfa197433084fb083a358427a86511abe110436e84c91ace1f643da85bb160d119e01b8d4f0496354c0198d510046356c22a84671aba051c23a8e17007a000428385b908460c0e6dd84a2828f008c6ad863f006e353c0198d510d821afc30686c31c2e008c6ad84671aba115401e803f000a000428385b90956246448e886310d2225449381070a6e0abc3b3875c823700dc6a7804f0046356c201803d007e00140008d731aaa160406e802109f60c0c0a3877f0eca359431b86ef097a356418282b504fa23344328907023512f66ae8d530ff2201425e8d668ecb1fcc40087648eff030c4c947659aa6359c6ae84bd8bce16f44d74303817e264a0a3c0231ab6100c01b8d4f009e160406e80211ae600fc0008d530606359431b814708ea120c212889d1ab9051e308860b1aaa00dc6a7803f0d821adc11e824b1ab20c1415a8e0f119e21a4460814702b2054418b89a88607354c0118d5b080600dc6a7804f0b020374010860309f61854308860b1ae6355401e803f007612f423a8487090635743bf8d59060a1d9443189190606107427a8d5f0bc62c3c2dc86b901322682181c4750c22182c18186c30d7202644c94765800a00044658905084a21cc2fa8765055e09f23bfc0dd05b2061c08b44bd8046356c20180371a9e013c2c080dd00421854308860b0c0635cc6aa803d007e00ec36086b7047a092c3618d59060a1dfc20e84bd09ea226632884408eff008c6ad803d00061154233846f1aba358432c8223117a218c48c84ab0b7216f46af8d670a2e1dfc3ad45818046356c20180371a9e013c6b98d55007a00fc6a88df71aca160444c87fb1002354c05f815500da118423689930042038e07180df0af116066a880231ab6100c01b8d4f009e35cc6aa8df71aca18fc01e803f0b0202fc0aa806d00d6118411288f1003a038c06f899b090e04cc0f58617082e29624cdc0231ab6100c01b8d4f009e35cc6aa803f000a000c0008de1015a02ac6ac823d02be0acc18281011636)) (q (ReplayFast.packedGroup 6 0x24e0498d4e813b02746a740998132353a052c0a51a9d11f66a7847d1ab912066ae84811a9d02b60568d4e851f0a3c6aa4289851235521e0c3c11ab136be6b38daf1ac102be0578d4e8a97152c6af47178e2e358a274cd6309d2356a38dc71b1ac513be6b184ef1abd13e66b184f91ab513f627e8d6289f713ec6ad44ed89da358a275c4eb1ab5139e2738d5e89e313c46af45018e0a1024294850089ef358c27b8d5e89cb358c2728d5e8e3f1c7c6b144198832356a279cd631abe13cc6ad475f8ebe35923acc7591ac91d5e3ab8d648e8b1d146b2474b8e9635923aac7551ac90b1e6b282c71aa11d3e3a78d64876f0edc6ac4e6b9cd63592087c10f1aa1045608a8d5085bf1c8c1b4826f05bd0b8639180f504de0b8213fc27f1aa90e6e1cd8d58850b0a146aa42bd9ab20af46aa42c59aca0b146ac42c39ab20b0c6a842cb9ab235441658d5487570eac6ac42c99ab20b246aa42d79aca0b5c6ac43b5876a35621d4c3a91ab10e8e1d18d5890af215c6b340bd817a353a0bdcd591aa605ec6a7424b9ab2092c6a744839a9e120c6ae4035806a353a017c02f1a9d0b8e1b4872301ea0b8a16ec0f506d209bc16e43f59ace0fd46a943e99ace0fa46ac43f19aae0fc46a94245848a353a121c2431ab11b863708d5c819f033c6a940d59aa603546ae40c99aba03246a740c18182353a069c0d31ab9373e6b08dcf1ab5216642c8d668e431c846b14dc59ace37146b0436386c6355a1b0c3611aad1a363468d608d271a4c6b046898d123582340c6811ac108b61168d56846b355c11a8d60845f35841178d56846308c46b042338466355a11bc2371ac108e611c8d6084771994191823a853f0a7c6aa42a39aaa0a8c6b1429d9aae358c14e8d548543358c1508d54852f0a5c6aa42ad84de1c1419182ac8e3b1c746b1434b8696355a1adc35b1aad0d761ae8d5686a70d4c6ab42ab9ac60aac6ab42a5854a355a154c2a91aad0d461a88d5686930d246ab417f9ab205fc6a9417382e635621f6cd5307da355a1f1cd5307c635620aac1551aa522f645e8d52837306e46a94d919b22355a2eacd5d0baa354a2efcd671aa6177c6ae45db9aa635742ed8d5e818f354c6a780c71ab935be6a98d511a9e35bc6ae4d959aae359c6ae8d951aa5045e08b8d50823304646a847978a521c143918796888314a42458440887b1024245843c8c631c1433284090c6110fe2948409087d10e6294848b081210e2221c5290812122c2214ddb9bb6356a26bc4d71ab9107620e8d5a8c7b18f46b2463f8c7e3592378cd630de23592169c2d31ac9294e5298d64900735944018d588a2f35446b285171abd0b666a88d5905b235923bccd630ef23592187cd57061e355215fcd51057e3552166cd651ab20b346aa43099aae35541848d5885070a0c6aa4d799ab235446bc8d548d171a2c6b043d987b23582347c68f1ac1135626a8d5c9ad7353c6b58d5c9adb353c6b68d5c89a7134c6ae4415882a356a258c4b11ab912be2578d5c896712cc6ae44ad895a3572263c4c71ab913162628d5c88db11b46ad446188c2356a22fcd5b08be3582232cd5b1aba11946b0447188e23582343c6871ac1106e20d8d5a8d071a0c6b044c389863572231c4631ac1117622e8d5c88e71994204848b08e511ae6b0846b1ab922c64588d5a882f105c6ad4e2d9c5a356a260c4c11ab912fe25f8d5c807303d403a8038887714a42458409087536fe6a88dbf1aa922a64548d5a8c5b358c3168d5a8807100c6ad403d807a357a6cccd611a9e35946cc8d5c9cfb141473d42d185920af410940a98152353a160c2c105a2084a73dc4111ce60faa169cd5105a6355208fc11f1aa12f1640c88131a2219ac5e24e79882239cc210485590aa359a73bc04d044539d620884251ce700dc47c487190e2243a2a7c54f1abd39c6026821e862b355418a8d5885170a2c6aa4e6f82c2040a736c58b088e11ca735c2c11aa90f4e22b83d28cf719ec373499b933635921b3c3671aad39a632c889883b70abc0ed475d8eba35921d0c3a11ab1399e026807b043d3996249848d19991d6e3ad8d648ec31d846b24e638c6e1092730c65904390a361468d549cbf1bbc2fc4e5d8bfa17ec3f386dd8dba359a1d7c3af1ab1047608e8d50873b0e746ac4e5b857e0b3c109436586ca355a3fecd650ffa356272cc15900e11a5632686510d1d18a6314841c847308e46ab46918c8e194435c43d98d2a17f434843d7802e01aa0f6c3d703da0f6270fc0a1013600826e8c2af056638040ed40338066013c010428785960a1a3b1c6050c1a1d6a3afc75f0c0e1d8a36ec6dd0d6d0fae23a84230056120c6a740bf82be05540e781cd07d602fc70f8d5883b70acc15d8d551aca076c6e844df83b6137c380828a878716c42d483c29caf111c2d6857890830bdc42083f89cab1bdc3904e53827a0eac18e4e51840a082c11d4e4f8406082411d4e498a9a3922726c3c31aa1392e7258d4b103a34f2725c82d102e3502724c4b50bc1391e19b8e45919625fc46d410180520402721cd590d6e1af431d86b70c82090c1094e4184c210021cfc39f1ab138fe01880489c7b099c20040eb81d203ac2bc4e3b83b61bdc30b486390c61cf271cc30110c6232c13d4e37924614c271ac08310cb21fc43288bf043d38ce43888d49c630c0413e4e2f8d86) (q (ReplayFast.packedGroup 6 0x17aa0dec1bd1aa507060e08d5282ef354c6ac81771aa1061e6a88d59030e353a0bacd531aa205d46a745e79012122c0cd85e68bc314a4404848b0bc11796404819b0a5217922f4c19b0a52202424585e8832720243918369100d03d60cd80f506d2064a2f1c5290336122c2f1419981ea0da403a81988323066c07a80750321065e0cd80f506d201d40cb45d79ace175c6a945d39abe174c6a945d19abe17446b345cf9abe173c6ae41cb8396354a3ffc83b1acd0ece1d98d58830335440c08d4e830735640c18d50830b35640c28d4e82df354c0b78d5082e3354c0b88d4e8fe31fc46b347fb8ff635923cdc7ff1ab1015e02b8d4e80ab01546a743139ab20c4c6aa430b9ab20c2c6ab430d9ab20c346ab40a18142353a1dcc3b91ab1026e04d8d4e813f027c6a745199aca14646a8411382263542287cd5f0a1e35923a9c7531ac91d263a48d648a4f1c8c07a85268a87150c6af45418a82357a288cd5f0a223542088c1111aa1147629487230a391486391852901ea148228fc0f50a52147a292c52901ea1c8c29243bd877a3562382c5290e0a20243cd479390121c8c38287928f33202439185290f3120fe41f8d66908f211c6b3484d909a359a3a6c74d1ac91d463a88d648e8f1d1c6b247918a521c1439188090f211d0e3a18d648e831d046b245498a92357a2a6c54d1abd14fe29f8d5e8a8b15146af4d7b9aaa35ec6b146f38de6358a37ac6f51ac51c6638c8d628f1f359c3c78d5e8f0b357c3c28d648f0335943c08d66854f0a9c6b142999ac60a646aa477b9aca1dec6b1478b9ac61e2c6af424d86d201d4126414f829e354a0aec15d1aad054e0a98d56906f20dc6b348499092359a41cc8391acd1f0e6ab87c31acd1f066b387c11ac11f76404870506461f723e2cd630f8a35823e9cd610fa6358a1a7c34f1aad1f2e6ab8d670f96358a3ebcd570fae35823eacd571ac21f546b147c79aae1f1c6b0434d869a355a371cd631ace35843718d5c81d303a46aa410d821a3542072c0e51aa1037606e8d5081cf35440738d5486bf0d7c6ab4195833601d41b48194831f066c07a807506d2063a167cd51059e355216acd5905aa354216dcd6505b63542124c2491a9d091e1238d588f07357c3c18d648f13357c3c48d628eef358c3bb8d64806300c46a844b5896a35722a3c5471abd14f629e8d5e8997132c6ae44339abe10cc6ad44379abe10dc6ae44359abe10d46ae44319abe10c46ad44c989923572217cd5d085e356a6c2cd5d1b0a356a455cd611ac636346b246fb8df6359237cc6f91ac91bfe37f8d548e031c046aa46f79ac61bdc6aa46d18da2358233ec67d1ac11b9e404848b0cca1b9a25bc4b71ab91b6e36d8d5c8e2b1c546b146798cf23582311c6231ac5189e6b186271ac11a163428d608c4318846b0462b8c563582317c62f1ab518963128d5a82b305646ab446988d23572027c04f1a9d1b7e36f8d668daf1b5c6b046d59156359a23dc47b1ab90c7e36a8d5c84df09bc191831e863309bc1918369063135f66be8d62885b356c2168d5c8857357c6ae842b1ab51f6640486650e0a1f623edc80906461c1433287da8cbb19746b0440190120c8c0cd8400874b0e946ac435786ae355a1a1c3431aad0ffe404819b06d20ffa427c84f1acd21464288d6686ab0d546ab43418682355a1fcc80906d20c8c1fc41bb8376354a0e1c1c31aa50f966ac83e51acd0f6e6ab83db1ab1210e4218d66868f0d1c6ab43f783360da419183f687f720240cd836906460fea1fec80906d20c8c0cd83fc86b30d646ab41c7838e354a1efcd571aa60f7c6ac41c98392354a1f7cd6707de355a1a2c3451aad0e9e1d38d5890a7214c6b3484b9096359a0e7c1cf1aa5074e0e98d5283a307446a941d583aa354a0e6c1cd1aa5136626c8d5c899f133c6ae44d189a2357242fc85f1acd1fce6b387f31ac91f466b387d11aad1f366b087cd1acd1b6636c8d66907b20f46b345dd9ace17746af4845908a359a1f9cd671aa60fcc6ab46e59ace1b946ae47759ace35943ba8d628f93359c6b087c91ac51e1e6b38d5f0f0e358a3becd670efa35923c6cd670f1a357a3facd591ace1fd46b24dc79ace371c6af46d39ace1b4c6b04dc99ace37246ac43e19ace0f846ab4d8b9b16359a6c7cd5d1ac2363c6b34d939ace364c6ae45d99ace357c2ec8d5c87770eec6ac40b38166353a289cd650a26357a3fbc7f71acd20064008d648a2b357c28a8d50831735640c58d5082f3354c0bc8d50831335440c48d4e8a37354428d8d64900b20146ac418d9ab206346a745cb9abe172c6a9417d9aa605f46a7447f88fe35722e6cd670b9a35722e4cd670b92357a2e3cd5f0b8e3572291c0f50e4614a429147e390121c1419186650fc51f7e404866506461f7a3f0c66506461c143f041c5838a354a04ac0951a9d023e0478d4e837f06fc6a940d78336122c03a80d6897712ec6ae40cb8196354a062cd53018a353a25cc4b91ab9022e0458d4e899b13346ae40d19aa603446ae40c39a9e030c6ae40cd819a3572046c08d1a9d36a66b38da91abd0efe1df8d58878b0f146ac431d86460da418e432186d209bc190431784de0da419183168e071c8c13787050e050c6e1b4832304de0c6a242c4851a9d121e2438d4e814f029c6a7448980ea122c24440a38146353a04bc0971a9d) (ReplayFast.packedGroup 6 0x35665d481c50b4e011c2a0843b082a22f4244844f00e103ee07d80dc82f32ec45d984991756127c537817915b124862a38bb0914322845d48047175a35645d8849317661944490853c9abb24bc4a74d5991422ea4023854108761052490c4430829122e324848a91432b6426386be912712bc2588893088e13742bc489397662ec43d087a7176e208c08d45978b6a05e42cb46f38de615e20bcc4b3088e224c24481789127010c2d385af11132ebc59880fb0d9b037408c46c98b2211ca35fcba91762130c2cbca6f036215560aa81d48aa725c447e840e83e31b240f886cc83cb370401a82e282f322f405cc17914de02e40238ba882f3010c0d481b116222ec42c481e4817305e42a98bb1034e06ac5988b11012e2eb424680b88aa705e44e089c31752151c286c12104a3037401941e59ac204842f180dd0373167c2d2811882f3035c135825d17662e540bc8d5d176105e60d58499162202e60328baa8087010c5d880b9175201140bc81b1034e06ac5378b311622023c06b806504d62eac24c8bb282f309445d480450172010c5d881e51b8206e45378179093e0b9621e8651176506e612881e50172370423b8bad008606e4223806505c906e62868bb504a2079405c8dc108ee2eb40218bb1001e2eac24c8bb30d461a9c0388bb9172a06e411f8db1022a3562286c25106bb152c5d4417988ee2eb45d88a6f03a6126c0bc8bab08c21222128cba9008a02e40218bb10a5e11043298bb483cb2ea41288ba9008a010c0f2835d03a600e445e435d83ca2ea402280b900862ec41ae8bad092a29bc01c808e86bb011401c80a285cb073c087c5af091102e65d48e3d0172043c5d182e502222ebc35f835d00862ec409385971142229c4c388f7124224e42e085530a1a1cb42a58bb4817338f435f835d00862ec472780c7014629bc5d68041017216644448893130e23dc48b89390b82155423c4e4f8d7e2ea421b803903ca09465d180fd0a7a2eba05cc0a1017209445ca4e4995be135a720c97b12f138f6021835d1c2b03440e946bf86ba010c5d88011138214bc2958ba9176a2ebc022865309b610fc20a84190d7a2cc40e981cf018e035426684b90b1e199c5d6871700fa2e540788d9103c62e840ef8877007220246dc828b0f4a18343f0868e8d7b16ac28f811086bb010c5d881a716620d74090852b02222eba1aec043176206ac58881b114de01941ae46058d7e181435e435d80862ec40d38b3103562c4409a81b114de023c00889c11c2a2eb425c8e290b5e2ecc0c881950b1e04440878baf0a9e2e8c33387171c7a20645dc83b30f3e2e943ee835d174209c41434e3d9b8e20dc3988bb88ccf2ecc5d58bb70cce0f6270ac0431762069c59881ab162204d40d88a6f08ea385471e8adf099d38f604784cd1c7a2ee40488dc70a8a2ebc2858731021e2e8a71ec7f7032a1b5270ac043176206c45378ba9099a152c5d988291769010e71e8e491c8238f40218e1501ae09745ca8d5d9aba16942c18e4e9abb2cc40b3819d00fa2c445d685890b42179c6ae4e419c7a39045d78dc1011e03ec5984e3d9c2a29bc0d481a316222cc42c485a51c7a393e2f18d609c7b003c71e806e9c8314ec2cf8e150242044459881a3033a29bc58885890bc6392270ace411c2a37047278baf0b3e38ec727853b175d393e7208e151b82141c6b04e419c8239262658ba89c8307147208bad08ee22f2720c00f0b42024c2448e3f888e01c270ac00f14de38fc70a8b3100de01e45d685a1088e122271fca6f001e38945d68079166206f40354e3d897e2ea271dc4db0a3d389625a8ba89c3f1f8c6c84e15801e06f40e0806a9c0f14ac56c433386660d9a03ac26b00e9359e49789009acb1bc43ad4d618a8e2ea26accb311ab22eba6aec5a115b22cc40ce8b110b12178c36a8bb9175215042a68baf176a356607d87271aab0b647264d538b3e1472451c8ad1306228a6a8ce7d1ab90b066b282c11aa90b466ac82d11aa920266aa8e5b1aa1137e73d8d5c850f35646a882871aa902fe6a980bf1acd0f0e26f8d5486470f0c6a8419b90120c8c0cd8e3c8ec71d8c6b246958d2a35826f5c3231ca5356e404819b06463902314cd5b0c5235826abce591aad199633283231ca1363619186651c9d19ee71f8d5089172024245867a9ac739746ae4d4f9c3e353a019cd510066353a1f5c3eb1ab921066b18e551aa91026332848b081239b21b4c32306d221026b9c8091c911b7636e8d5c9abf355471d8d62961f35546b98d649337358c4cd8d6682af354c6b381571aad1fbe3f78d568623355c1888d54944b355c6ac8a251ac90a6e6aa8d650536355a484cd571aaa358c4848d5890df21bc6ae40b19ace35946ae80b11a9d22ce6ac8d611aae381c6b2465f9aca197c6b040e19aaa358c0708d588a532024294848b116503ae0758d54913b14a4404848b113924ae6a98d57125635621d6c3ad1ac91bf66b28d590dfa355225ece151ac90f766a984bd1ab901d60cd807507b92b3e2948b0e8cff19fc6ad49139aaa244c6b247659ace355c6b087651aa504ce6b281331ab507ae0f58d5a91af38946ad489f91ae354a43bcdeb1ab500fe6a9803f1a9d20ee43b8d5a86f735641bd8d6486570cac6ad4807959e355a3cacd55113e3592391c7951aad05a60b48d568bd714a40cd88090916))))) (q (q (q (ReplayFast.packedGroup 6 0x88a4acc97111f925163d48320926b16bc04e813b032924ce4a48981123524c62d085e292430aac1528704922f0564036491587be075247fc7670ef21bb414987b90c3e37f413d48cb8bd212d2452c70f1c72257a450c5ff029522266e483be90d71684223858501c520f62dc8e089073160c280483790d600323d1c0550af11e7602780208e3f254c47f46f59b2201ca379c2390d251b3e00b806c8d7f1bb430f870f12be25944bf8953119623fc13c8667800a10422e0c6270d1516fe2d0859b8b0617822ccc1dd055915f62c685008af71c2c4af830112fe232c13b4479930e2612225cdc70fea1d7a172c155039507be6e48db08257141c01684228253052c3ad82f100af194c3824043975204ac26d81f10b522b6429e8043176214bc5da851d0e91010e095853d03de136c0f885a915b2010c094835d175a02e44e089c30bca12fc26484cb0cce29bc039879f037a2cc406e814f00f2008402b857882572b6409481f101722ebc5d4812b0a5614b45d88bb50b46160c2f284bf0992132c33380730f3e1c5c3ee8d9082572b645d4835d175a2ebc2cd81290172152c2a386bf176a2ec45d5882905d615f45d984cd14de06c402085c1111204aa0f7c12903e2160c2c7858d17622edc1728821176a1d243c8871c825307c423c87ff106e2ec45da81290a5e2b62094c0b903e211e441c87ff06ba15ec2678837176a2b641758bb30c86112c498897b12f21dc4499895b12b2229429e8baf0a1604a40f786ce8af707c423c8ad90ffe02e435f444b95b2010c1ae8bad03e211e43ff8bb10b321e7c05c89c11386170c2df81a7035615ec2be8b3116222eac09a85b109ce03b4010844b0af111e605c86f30bb211e456f885e8de711e45da80b915b214bc5d48bb1097e1324333447983e202e441e883f08f2199a0f8c1f1175117366c881d48a4b159c292443b92fe24ec2fc41f188762ec45dc80b903e22064407881517662edc5da84c1099a0c7c53780730de6165470f871683e310ec05c81f108f31afc56c41f1887602e456f835d09aa07c406844598bea1c220f8c43b176211e458881f1026a116223cc43b176206ac56c41f188762ec40f884599662069c56c41f186ba02e456f843b09aa011c3028bab0122194c08d8bb317622eb45dc859d012a116449b895d131207c423c81950ad6165438b87e102b111e61ae8bad0b3a0ebc3f5879d17491166222857d126a24542df843f08b110ee1ae8bad1772167405c86f50bbe17345d484bf0992132c5d58667176629bc0398445108e095c5da86050c861b3c4aa8987122e261423c8079166204d40ca83b508761fb237ac0b90dea2ecc2648ba88deb2ee44068bb710262ed437a87168e07056403946f586ba1b0c5dc880d176e161c4098bb5175215343c8863f0d6e1e8c354c7d90cb90ede2fd85fd0d6d0ece35786a90c2d0d761ae86f5176602e445087031762176c25784bb0b4214ec2a4866714de2ebc56c8bb5008606a40d1881316222cc45dc813512420edc5d180fd128a0ecc08e871f174a039c1388ba0928b0d7437a8bb311421c0c5d88549176a204c5dc80b9097629bc2ed8ad903462cc42d081a9162204d44908769100524860ca84828e070d7437a8bb31052208c40c8bb5176e2ee438b870312420bc43c9874a924322841ae86f5176620a45da8ad9008614fc5d78ba301fa224e06e811c8e0722841ae86f5176620a45da8ad90086208c5db858d0e2e20645dc879f0fb214fc5d785ad017227044e187830c9619140c9865d0a16185c34784dd11261c0c0c18d78914324845da894511422ec24a2c0b91c4924864908ad8911f25142fc435d975202e456c835d176a24842ec8bb10dea2ecc25c8a6f04ae06c402085c31266256c44780ba924302e42978e2517610d7637a80b906ba22845d884af108e199a450cad90dea02e44e089c30b6a14ac5d486bf175e12e433385a709b6163453787170a3a14040d887430e9a10640e981d50c2e04d422687a30af117164bd88a48b8717142a885c29113229c47b89388deb02e425b8ba88de706c456c443b8e522e8a199c02d08510236049808d00410b965db8333162105e637a86f281f7003c03540b99c7a248421d82e5176222240bc8baf15b202e402189c11386070402e8b3101f60082444c43b05ca2ec456c80b90086393c0e088a11111393e4908e3c8b2f05ec05442e588762b647278a6f1c7a165c5d68ba90926011c1724e538ca210f221dcbab0876394a727c49b092a2eac2cb8bac9c7b393c71e8baa9c9f393c729cbad091a2ec42488a6f1752123c5d98651008e394622085469c9f38f421dc43b175138f620a8ba8924329bc56c80b902aa01ac03981d50396013c22585830b4a11cc4908bad092e2ea45d98547113a1b4a490c5a5091110ee5d5843b12422ecc2a38bb10a962ed401e84570d461b4c40a8bb89c0f011c21e49218932248221dcbab02f22ebc21d8bb30cce12645d885a10b0e178456c88470a5a2ed221dc179175e10ec2d08e06887705e45d7843b1c0f381c5d8433386662e8221dc583175e17844268bb50a5a2b620bcc1790b4e10ec0378d61809e3566227848888772ea420a8d59175210e621c8211087535666b0817914de126c6ac417982f202e456c4d618a762ec26accbab0b2e2b620bccd5902f22ea40238acf0a79) (ReplayFast.packedGroup 6 0x302e115804d0cb2302a7b0c02b08ea140c2118f5b1216254c44d851701b6042c0b080be9ddb1b4c7764f5b8a8210e425a4f4f8fa611d431b84f7087212b425b8f4f1dc319747704bb1888e11cc2ae84888fa713dc21c84b9095a1f4c155830782b20c1c03649058486084a3e9c7d309ee10e425c84ad096a3c0477e89050ca610fc1158d8d00e605542dd83d108022ec2482c7d309ee10e448286f11eb638127afccbf197220a46604f5b8c7e11d40268659060208ac1108f5b117e260448388e507d6140c3b0875b055e0b643f2823f07960e423e9c4f70cba10e425b84ad0b821f4c3e2847b08fe3d7625c84ed1b4b15e40288efe919b17dc2fa8da50441230e46688d11302254c48388c3084a17cc1104f5b81b63d540958907130222fc46682210bee09f27acc63f055e3d5428b87609eaf051446d833a9bc317d413e4275809a1964180822b0442378413a4f558c7e0abc1598f5390061d727a8c6510dcd3d2e2d385ad0eb5241623a863709ee10e425684b7120a3d3c764c65d1d91241627b8439096a12dc23a8e05005618dc212890b12a625cc377876d0a0a1cd47808f4d1e921cec15c84ad120a25fc46d8f4b1e9f187432c803a9e97197431385c10d1e1ec406e822506023d2a7a6c6530f313d2e19b833b052205140794f498fca206c7254f4795b2252a7a2c54714193c861048f209e87005c08b47a38c2e008433087a29e831e943ef4f3f82ea3c0c1e78a0a9e7b200c35c4f3b9006092c35c4f398b221f7a79bc48308ae00b421c863f08ea200c3ae875b055e140c2a08423120a242c4bf89531232226c08581071bfa069c0d184a29e6b0834107843c9e6707ec0fe843c9e6318fc00e801f1d293cbe20180329e5b1f9c39b4f2b82ea1b32794c6010065218e43189048f0f1d9c3c387e70e713c9e0738eef9b820b2c7774f25808a011c0544f238c2a0082790c20b08793c760ec864103cd381678e8dda927725fc49d8e049e3f37040c3824b0151103622a840c9e3b120c78dc43909ed3c661e483f7140d3c5e6fc840e9e2b1bbc31b80db057200b4438827c9e27145c3af4f1182c2041246ac7f511a93c3e377850b05721cfa786c43908293c2e706828b051e0a4417d833c9e1322f40364f0781ce045a751cdc1023936867068da088970b342254d799b8235e24a4c9811291397e1698ea29b430b34189828e927f24fc2fc4d5d9b422332480c9011aba19d201dc5051cbe00ec2104f0582a601b248bc04f122d3c0e0ba83ff030d3c06106820f087d3bfe75d806c9dfb0824105843e9df7141439a8db508413be617e82b304e93bde0f082de91ab0b643af40e59b820604072811890e3235443884249b7b10f422084f28aa7187422b83d31b7a247400085529deb193431e86169de70abc39d4ef1887a13ca777c187022d3bb63e48854970310e46ed4b018c5a357a07cc76b0a120a5c3cb8b01170203e462c4eeb82aa0732774c2af023935e60c38d7892d725fc4b54597917a165a471c5b90a6f048429b430b92fe238a0c2c04f030a054c18581428af71da42bd4ee79b92046a772cdc9012124fe4b8893e9dc70e6413e88cf11cd3b863e485c09d6f037475b4edf9492008276ec0210c2e014433085789db71bbc15a8e83860a3a0c72a43bb87761ad41df4aff8b7204842f18afe9d5338046c88ea883df1b540f74ed99be6257a76bc5870bc13b561488ea49da7039c768c6f71c1a19644ae82fb05fe0a741464ecf827a0652766c1771c9935ee70686f71af523f60aa81510321021e05b80869133196430e85470816073c47e83df12e237244a588989d9702dc0b080809d931f542e04ec7808e297a762c6d50d713b0e3ea87209d831f543464ebf8fa611c42e04ebd85220d7a75dc15102b615e275cc4fb00a215e275bc17702313ad63d887b90da61a2a759c36306be3ac63d88eaf85221c42756cdc90bba217a755ce0102b23aa61d880f29d4f01445d0c4f117410c5670683150dfe0a3a752c15901e53a8e073811c9d430ed435c4e9f87c2362c1b34e9d81ba03ca74dc15517513a660f0824d040e0b7a74bc21f0b0219c243ec97f10fa37a274ac65d11553a4e12186b889df162c23944e589de13942bc471d8e3a03ca748c5a111393a3e11f8c0c9d1b1bc43ba87f30eb5137626e875a9bcb1bb41498de49d171054036488392a6220c6f4491f8096247a6eece0d1c0235d4025823f0cb2022443f8981117e257417d82ff1bb939fe5d78e7e9d130f7c6c881ca9d0f075c1094e8589462ba40404e839182233c13e48b383ee081c16e412f803a038c37c812e8ffb1ff44594e81809e01ba73fc22d042539f66c58dc49cf702d46c883d6846b08bc11a82129cdb013411f821a9cbb1e943f04e5b9b2203ca72cc3051cab19644ae4e4f860a09da71ec5850bc538e62c185e29c4b08e40354e1f8ace140270ec5631c1315c4280457b8dda0a4c3dc857a91ff371c18088fe9bfb22f40aa817b039937761d8828c9773089422a8070976b04f44a24bb382d600a406d8305009a08fc13e80891bba23325d7c2a90466077a5d5c7b90e212ea605a80b703992e96118823704252e8e0a8815b1743139c2bc4b1182b208e40384ad992e223f420549c387c202424e0c23f010926160c3811e92f708e41ec48f591ee23d24bcc0811c3a1c3a4aec04d047e)) (q (ReplayFast.packedGroup 6 0x56c31f8487090a013c32e887102b208e4588806b08e202f404c88bd012610f43268691003e200c3f985bd0bce0ffc1e78a0b141a0082438c4831e423cd40ad830110e2037428b8dc10d9a03940ba818707ee0f2418b89f113e600ca438c0e905260c04376861f01b609ec468871f12c221c24c1c2050879260631f86f90ff61d6a4a1c225118521c6074829306021bb406d827b11a21c7c6f18475059217cc32e84830c3e25c411282210006104219ac33d066a1ec43dc83c70fe61b4c6d447d38bf22342164c0db005a21c413d415b8fa603a437586370c3e11d4755815b0592120c0158863884a1f3e48385118cb23842164c7d31d56056c074861f08ae0b244318d8885931f4c755815b08ae3c8479a80e90c3e11d411584091d561efc164803f1d5638047068f271e3200ca164c6370a160ccc48389490f9d0af60b18b4282b71f4c31b80e90c3e11d40ad84b9090611fc23d84ad096a10dc21a802b084a243c44382bd0a2201b4039800f059214f40af86cc8a2305544a1806f001e14440b3891e8a23380416583151126144475d494382aa054411b8231101226040b38de8857b18dc0158425121e156c44389070dd6142c15e806d00e60b2447ec15f02c23baa164c231046e0144700891f05a2250a15ec04d02a2055447e8161011202046f48e11042e260415782bd059204145d281b1166526067008943862a2e820adc7d301d2187c79a8f211286241c47b815b12c3115420543e79d9636fc366431386260f9a0adc7d31e6a3c844a1890f110e241c47d865d1c0203a4375861f12c2056c02380d7087a0554326865101e63ac4345495b8f621c420adc02b1c0203a423a804d12fe02dc76580810106057c0b3823d0596045c007804500da10f40ad895a92ff0554036854700a6043c0e649618cba25844b8c6951d0202f421e49618fa63cd479089431b6625cc32e8e011c1a03a44b080bd0132025c049808d087a1804328868b12e214f408c49718cba1a443f286eb0c6e142c39a89710ed21f324b0c0e90c3e1bac31b87d31e6a3c844a189071c22089401f804f1b6625cc487855b11ee23746e9865d1c023834036814512c23c9c79483c905fe3ad419d4961809e01b40a8815b007e121c2428e011c1a18dc074861f005a142c4b08411000a000c10d823d12e210f40178f250042057c07a840702163bfc157831492e31974375869112b61f944b7c2bb0e7d258628582ff0432092c4ad843d005e0084203852713a9256e32e864d0ca21a44345879b0fba1b524a1ce011c1a18dc23a842508423624013802d0a06013c0108f270d9a025c0ba83c907ee26ac4cc81b11e891f4e07486eb0c6e187c23a87d30cb2250a4a9c44708e5250e70888b9120e359c2128937800210423e9c7d302b208e4476823902b21974074861f126e25046c4845510c5250634a8e0700e524de11c81590cba03a40278485090e2c440358471017a22f4049843d0c9a1944329868d1b161f1c3b485bd0bce038c5258ede8fa703a431b861f08ea0c043e98483005624dc21247d38c3e3ccc79a87d31b1224de483872f11ee06d420847d39e2a1f4a485c2b51bc923b625c84ad00e51f4e29e8dc101ba1b3408e82df030d13a619d833f05f60a4414640e98fa61bdc70288ed0c7e24dc25c847f08f612b448584f916021ab433084e90af2014477c80e900da0bfc11f814f026e04d40b38b369217242c30e893711da13dc702802b0fa611d46bd82af059a0b4c0b585070256137c48780051ec524de476863f09ee242c3e986f71c1a381421c84030c5a2c041d986630d321ab424485a70b4236e437e86c50b6e3a3a476c8ed1bb524be17d8e55061123b623a8e05005613dc2828423120e374c31b890b0fa61bdc21c847f08f613b427e831105461bdc700828d05f618746fc8e7491d723b447548e191da2382486c92f121917e64a985f8906f254c41b400d92e20032493c971124d24464b8896e91f726044b048f7930223ea46ec98111b921864bf8860914f23dc4534891926e2242433c95b10cd23264c18910915b260c45648bb930e23222fcc9410bf122e64a185f883eb22ec0fa4867917207d2006c86700192186430800c825f3cfc0c3401f803e04ba01dc63700753ae60298eb89e1f3d7c42f47878f0e1de2768ce591da1247e48f804e9adb115c6b6487b805a21ea379c6270de53c1631b8f0e9df301447824e9581b63be2465c5a1119539ee05b8e7a9d1b18fc74a428781ce0a1a6ccc65d1b3102c63f980b09257037c4954d638fca358a6b9c5a11ae5372e0268dca9b43294c7ae40e981d23682580c403160136e631f8e8c87cf037c1f3428f9c1a0a3a5d6ce0d1b710a267068288851738341454629880618a220ec40308390d761ae8bac83bf075c0ef41e783b2079a229c40508a50a36706828c9ec7156c0854f5d8c7e0b347a9490b921611ec23f865d096e3afc25685c10f8a3d72485c4f70cba1f4c702802b08ea10e42018b01116218cc31f88bf084a14144858dd512a624a27b0c04502313d6e157802b0256109416c85f51d053d3e42a88590d860fcc05b84a49dc31b0c42a487b81b60ae443d48bf8da63b823e9c7d31bb51bce3ea86f28fa7381401584750fa63d3c378863f0fe61dd4746875d0a060abc2118907130222fc7ad8eed1ec210e425b88550f96) (ReplayFast.packedGroup 6 0x224a0dac3010aae05b40da427388ea03a430f801f087212e425684e90dda120c015803b0252137c2088e750a0623e438f85f31be625942ab815911da01b4112804b04423964430827310060b6438787670ebd155e37689928077196401d44e9803e10e425b84ad01d2187c23a88cd09060d2414983010aae13a426f84110a0623f22abc6ed10ea155c4af895b07b123f638f896511f221d4376829306021c4438782770f721d9c15787f30ebd2336074801f0872187c6a8850509d235741f5412981d21bb400f8439096a12dc30f84750a0e04ac26f89071b66000c6e9872f11f625cc15e84e90c7e120c23f890302b223b411281690cb20c1410f8803047a1ae43068e3b0251230e15783bc82531d6c094876707c21c2443ec7b1023513a607487330693056411c88ec857b141c31b82b90efd080e3628d6882b71fcc6e3875a803f056c00f8a531d56080c16985171226393409e863f0692052c3fd831c8407007c755815b14a603a423a802d057a230c3df834902d6080c25c84ad045613a4036800f00363772274c33510fa236a101c2bd02b6007c75588c3069205ac31f802d14a611d47998f351e42115c5d884e90406011c21e80390ca637747a5840509110cd67008a53028a0cd40aa48c3857a00b400f8eab02b611d446684b9095a12d447e8349118601bc48f833d1283220443f81f31ba610942f9895c919b0af4016801f1d56056c52984751e6a3c8431f865d069205ac27488c31282118c244854b1e95230e112804d067a08fc44ccde91bbe086a274c16b02a2055405b818f07ee0f245328409808e035a15ec2bd09050cd678584e907920b3215ec01f1d56056c79a8f21057a115c1a48409009e00fc1fb83c902c62d5c50380a31ae90af67908f35003e056c15e83351d56380470684870692230c45e808d067a2262461c3490cba18fc2438471009e3aac529806b0d0e0cf458784071132152c29e85470eb6260477581711cad22661fb83c902c627cc4da813d01e90cd60aa81511e423cd4027801f1d56056c5298e0d090e197419a83498c7e200c6d085450df90af67908f35009e007c7558e0102b6383401f8349057a01b405e8097011a10f43298da107ee0f240b189b4869325c4740860f01190af6016801f1d56056c074861f08ea089419e82bd0bea23340018e74857b056c00f8eab067a08940a88f211e6a013c0168e0114a63834074861f08ea1214243865d057a0a4414582cd066b0fdc1e4816301ea26d46ba8ef5005e10f215ec145057a0cd219ec2fb05fe0b3448942bd91b6237c01b8e230846140c5d189810ece371c049c7b90e15007e0ad80e908ea1bb400f82bd01260cf406e85171d4a152c2a384f109ce0a444c08349097212b423f869188f636921a4c61f08ae102c47b871f1236259438887b10f6a1fcc7a7433d8126056423a80e90dda007c015815b01b60cf425c84ad086e10d4476806d044a08b4119804b002e3a9414882a506a20d241098691060a200c16b824707791a46461827a867b024c0ac82bd003e056c7998f351e42115c5d88203016a011c06b843d0ca61a440388053067a1222348c65308ae3cd4799847501d21bb4015815b044a1964026833d0912198c44c830510061a4411e8e349133013406d802b0442230c46088c504fa07cc442842301fe020219ec5a70b5a16bc3af82dd1131080e036805312fe122405b81610b5e29a2049c0e90c3e1bb400f82bd02b60a4c3df83011206145c10184b9095a11fc23d822b012605145d1833d1302237c3b389439c461c2a049c51700da0144049420381d20a4c79a84571762250c15682031305250e3df8c29186a13c472e490381d21bb4180829301b609ec46888719bc6302a15ec01f01d21bb40ad861f0cba0af40ac823911da2504438845508c6037428b848901e6152c2d6829108161d7c47c82af05b221d47274871857a08e40ac801f0cba00ac0ad84751e663cd4790894108aa118c24485a70b5a16bc2d08871008e035c21e81cf0ca60f7c16e875e90e305645d4823900d63bac02581611d9629ac52a85bd1232371c6c58f4e857b03a400f865d02b618fc23a82bd0a2e240c25c84ad096e11fc23d887100de01cc1ec800f02aa2e8c3cf86cd112624d475048718a2e037414983010dda155c43882770f0a0b1c7ac89811c9a1bec77f813b1741240e15e815b0a2e037400f865d1e663c844818463091216b42d78f611c9a10f416c824d0d21240e23a80e902b6007c15e80dd1e6a21c428b82930602197434a8941087a05541018045008e3d8405b82ad112601bc49a83ab14fd21c614983010c3e08942cc855701e606d40a28411066a238448142bd81d20a4c18086ed003e00ac0ad847501b623fc13d88d11b66108c28189810aae0af425c84ad08fe11ec5d18072857b234438f80e90c3e007c32e847512c2155c15e86951c0d155e015804d12850af6468886d00560134765894301cb0554039401f82b61214243801f0a2e0394049c54b13022e8200fc15b003e11d4074848308ae024c20482bc8593155c21242bd81b6120c22b8f351e66245c01f809705920b7415982bc8593120c05e843d0ca602644018f370c1a1a42049c6ed05261efc11583010126145c6e086cd112605d40c382af0792391c13b409381b60b2413d8dff1b01007e2418f211e6a))) (q (q (ReplayFast.packedGroup 6 0x36fe1f386eb01f2187c700865d08d60c7c5a184d3099e1da406685b51d561ee41e8870911f6263c41987e50fce181435b83b7048e18ec3478063174a0a5c07943e79c020f9c0aa80f305223aac69c8dbf01f1397631086d10ca9392634086870ca936fe375861f08ee218c6c4890711ee23ec20587110f7217743698cd7093233621f3cd3901f2187c05b80f9005618dc23b8d891cea243c00188870102057c1f38af50a76069c66b495191c2254269cc04f01f238046df8dff1cae392469c88bd007e055475580f300d60a4472e4e6f94d6176c0ea84d704d20fe272ec22508aa187c2058d7f186a1a2411883cb0f720fe464b4d7f8e3e25944ac894b0f7e35fc3884e499c020b4c28b8ea29a733aac6df8d39018629ac6ff8e011c91395e31f8a53059a200c6d08e4f8a7e052a69ccdbf1bfe380469c8eab1c931ee40cd8e358fc6356a6ffca531c020a5c735828a9a7336fc31f8a5301f238047068dc70fe630d46d0875d02c639ac75587bf1a7136fe0278dbf117a37fc6e08e0582ea02aa6ffcdbf007e115431b80f90c3e3776285802d1b9b102c73984269b7f013c27880f91c0238346df80331b823aac2028dcd018629ac78f80ad01561ee41e887e7048a06240c083fd174228443cf8a129b9b285c51187690b7a289c2a48a20942f10142398457142d288e50d860f0c12240c36983c90d6e288c5018493108628826dfc6370dd6013c07c861f0a1636bc0618a6b0ed236fc4af87090f6a1ee42358b109b7f25ac39d873505761f94125860512760c7a6d7c02d0a161bac027861f084e241c48788f711f6156c205841108aa115c0028b111b52240c3b487b90e1136a615d8163021535a62ef8e489ab708ac6ad486388ee218a6aec24b0c09356e1e88bc11ab6325a69cc3c908ae34e436f83f71406325c5aa8c8b1a9e164427a84729a730f2435b86050c1e09146a783f716a9066e61a83d10f72197431f8d3902c2357418f846b0d6e133c26988010ff6200c2e7819b032e358e3ee8b629abb0f4423b80b7191a066c54e4d5181860c7c23584d29a7330d41e8865d0c7e383469c86d70802280c64b8679161d34e661a83d10cba18fc49786bb07f6058c5018d4f16a930d632e863f0da61fcc35b4c2988ae216a5d8c92711012ea632e86d30daa1ada5d1c04f01552d9e6da842694ff29fc2144b578876251a5a1cd930bb2133a580c24b015d2a862b585710a4d29fe48689668fc71f8c2b187da94d72b7c2ec84d693e3181c35b4993809a01fa481c24b10e71b546d7486388ae331c3df8cdd0b2211cc2b987e081f3100c07c80271aea00ac02747cf8cb221ca07cc03d0f9e18a46ed8e0101f2218c716841d09f613ac2fd85fd0bfe189433f890314960b4c3b787b514d20a6c1458da10ec21d743f182970796146c3fd8cc11b4a0fec06849039c5a10743148ddb0a0a18dc755876b0dd617f42fd861b0f7e1c244af896b0ff21f9436086b7047a1b0c4c948638f9e00f407c86291bb611dc27d886305a60a6c48987bf1cba3372431c4770c361bac31b886281f318a46ed850713e238b420e84fb09d617ec2fe85ff0c4a03e44818a4b0ede1ed45348d3913021f62534ce010e0a0bc414b828a94971fcc36e490393aa147c400859f0b561b7426887b50fb203440b085bb170d03e62ff85070c363804375876b0c6e148c07c897312da378c47d870f0e120a443df890281f31dac37585ff0bfa17ec70087f90e761f946b182af0d820a2c14783af01f127c6283847719aa13ac28f859f0b56335c5b385b90b6e02fa4eac56b0ae2147a4c9c04d0cb208ac74b47cf8f9e00f24bfc6df048a1aea4b8c29105151f3e7008e0d1e5e18a46ed850712e218dc21386eb0c361f3a4b8ceab12e218fc7008e0d1e5e141c4bf86291bb61efc27d84eb1326339c3f187e10fe619844c088450d6d264e3df851f0ad6167c3f08cef0b72125445e8aa0930f1b0412f86b693071b0c36287f3076d25fe7008e0d1e5e00f4314897f1d5518a6458862892ff141c66a8ddb0f7e337427d84eb0fc215ac28f497194a6100c0278d75005e38040618e2d00da107426980f10c4a18bc37082c10515256e37682931b9924be31f8f3a923f140c0ba8e4c920724bc14648fd8a2e0b4c72648cd8c6e39d23cac6d51dc90f0e6d681e68693256420842738c7e0f0a049c7f30d71015e3768293012500ee06d82b904f1007e00f8439095a12e478080e908ea00ec1a48483005604a41398057120e243c6e988870f2a056414d8a2500da0b4c0b5891e8f2b0cf46fc43498076007c21c84b7095a12e478080e908ea0d24241847f08f600ac026812904e6001402b8907121e374c2ad84df11da01bc1ec8155001e163c169891311261e9428c8eba8b1f00ac28384e9824239ba26fc63f0cba089419e821b078708f411f8f3c80af294c31f8483005603a423a812b07d60b4c281805684e7294c31f8439090600ac0748f010c3e11d426f84110a06141c47c82d3006e015e3ca876100ae1fca094ce010c3e18dc37585050ed610944838db311f625cc387877f05220abc07983c30b1e140201dc01f087212b425c80e90c3e11d409480dd09d2120c01d8273000a000c0da815911da01b41128659119a241c6e98169043e396417d823d10060b641de835101e52336007843908ea120c1f58f5b0a06) (ReplayFast.packedGroup 6 0x240c588806b08aa02d445e85bd061a1b0c2558b2595b22472186c04f1622118c238824b061a181440280e3030a2e82451c67d0c6e049c314861f047203e4376846b063e228c1ec85050ed61ec41d28708914711ac588805100a60c7c1868f5d099d19f609381590cfa2bd445184770c7e197461a88031eca1dbc35b80dd19b61b4449080f295eb18fc73b467d824e18a40ac823901f21bb46a98e090056013423b863f0cba30d4401837b0d6e337c11e86c315ea19f45924b278a2e0b6408e467d8cfa017466e8a9d102202dc1ef8c8c964b187c03980b50106220452a8e23123212a440a880f0e112bd60ac8239162201ac22a80b515d612923dbc8f90002103a093c1590c5203e437681270f6e0ad43b583cd0d7e037456947b78c52049c3db88a308ee30d42db8cd70b0614042b385e0914718a40ac8239009e2c44035845508e202d445e885b0b7223dc48d892509561b0c31f865d186a1aec3b785eb012a14e4593819d16d51ede0ac823908d601cc068863f0cba30d418f86b707b2133c40087d70bc9049e07c83050c52187c0ac82390dda049c31b82b50f6e2c44039804f047e228c23b8bf31d323132451cb4301a2059c6ad47b7856a0c1422a83cd01ba03cc148840b1c4e09da1e6c637005a367428583999ece2342093c0f9060a05643768399186a354c23b8b2518de2ecc06e80f315ea0d2c1a08cdd191a1edc1e783cd029a228c0934bb385662eca6a9c65d0c7e0c7c23586b7162220043fd89f180a63a9a1ccc1590472013c588806b08aa11c423580b5117a030407c863f0cba30d42de83cf0732037428b8dc101e61b3415281891e06179c6484399860a0acc6ce816311a21cbc0a388e507311ebe3b587910b6e33946a98cec8f37140c779430d8cba1f1c186879b13e21eba7b3cdb3084d3cb63b48f2c9ab71da43f383cf1ab61cda774c90f110e020a717c5031dd10e6671783989ecb141c61a8e090b6e1dbc23b892d8a6224b40954f638b6e1dbc2984f5f85960a3a7aec5c717413d6e37f81929e9f1c0430b4f458d82261c1264f3f8c363cf63b787b50e113cee282877e809300bc02443998d6e1aec3f2823d07311c8e16587229e6f058c1e783929acf167c28f4b35879206540b38b631ace2cd2794c76f0e253c9e20188a91d6b18fc75a4f258b1a1f8278ccdc70bb2153a788c0b500fd3c2e0b5807e9d6b197458743498692230273bc8031c6b197418f86b69c1318fc401865d04961b026d7c56b0ada0c726b3c26107ed356e4bb88eb072533e66da877e95ef05d408b4a6988ee2c924b8c8c7111d258e45484650839253e30d851090c73804303863b0c8236fc14548398fca1f6e11e86048afb10a4194808082531b5456f860481f33aac07c8e01054604a40cbc15501e504a607c84f71c021bdc151828d05f635ec157812905a60b34283802d02420f240b18105113623c41408db31bc6248c47384270a6a14cc1c783930be620542dc823d0fca356c058412981f213dc70086f705460a3417d8d7b055e141431b81290056109c487855b11d6065c16583c902ce08fc1c7419782423c42094c0f909ee14142768d7b1c02383402781290066370416582bf143a0f240898a030166096c1fb41298242148c57b40f99d561f6c0948dff14a6065c07c88390f7e15f44a7886301a235a43b787e319f229a411586651781253e3df861f1c02383401f822b00661154283802d10b637346c08d67129d20e631f865d186a1dbc3dc857d161e18843828cf90b1a38243ee47db9d5604a431f8dff14a6065c07c88390f7e36bc43187db1c6a25c44b185030a0e39be169814a92e3294c30f8e010be617d46ad88c11c46199c38882d312e138d63df8e349ab72b7c302823d067a39da333c28112b2199c2c747db8f7e1fec3f987db1ab5258e015861f084e241c4878dd311ee156c20880050b1e0b4c4b189129b5f15f47008e0d006604842838afb15ee16346a8c4db0a0115f6203857d145120e631f865d186a1dbc2dd83d110722c3c31087051b420fec64a4839880e20e45104d398f7e1c22094c1970a0a1dac37580f90c3e3804094863702aa0e9449bcad30e1d04a675586eb032e1dac07c861f0c6e14141d287090f7e04a21d2c95f12ca00dc38f8937084d04a60cb80f90a0a18dc3b583a5005604a4213846b063e00dc2678923144716d42984129805611dc09443a59aa2065c07c86370ed638047068daf0066288c3c88a268337145c46a4197874a37fc5298d3909e203e47068e57032e0554755819b10c60344737419b833611ac06885db09a1066e61a87b90cba18fc23b8a1b19ba185c3ee86790ff60eda0cbc3a51cae37fc69c80f91d6a066c0c78eab02ce218c0cb8dc70fe62b7c53585d90122034c1fb41978f7e0f243f183fb16c5063e0cb856d031d066e69c83a51cae3ad46ff8e0103363aaa76fc05308a53ad631f8a5305a6145c489814b1c9a04f440081949d4711542094dbf852e0a7c10943e78f720f4438488fb131e20c441986c30b6a133a1d2c3e709ce13c47008dbf02aa03442ed8d691d5603cc26b8eeb03aa134414b86e107f211740bf83a502e60c542bc4dbf9d5618dc6df86eb01f2187c3df8ea31d631da4384893b12bd3a8e1f38dbf0f7e1bac07c861f15be176426784550cb22d5c3e74ea18e1239ce4af86371275)) (q (ReplayFast.packedGroup 6 0x200c31f83db009a211c71183e71e7e033406880d3149604a433385fd0c1a184412382d91d322ebc109877d0eb9211e32c861b1182252c10f823d025218143da86c30ce10f9e4ac8e2310b63cfc22a8adf09a50f6e401824b07ce19b417d83db058a0ef21d3c7db074e01740938659100618fc336802b108e36ec0668bc1047a0dec30285fd0c1a184436d8e7f05ae2c9a6ddcdbb08aa1f6c1d3866d009a049c2d987b500ba056432c861b09a601b477c84d10d86014c2e38e97047a0dec3308ba09b771f6c2d9805d024e196430d87b51e8e19d2423c7db074e19b4015880300ba05640938659108e11540388073001e006406680d3178208f41bd86050bfa1b6c5d7821305ae3c725e0c04d043e377c7b348478fb60e9c336804d024e16cc3da805d0cb2186c33a89471be6087c11e837b0cc22f0427887d88cdb200c0ac824b0186013c569837b0c0a02b42fe86110db600bc01a8e7e874f1e141ed82c5054a0be202ec159044a2b4c02687db024e186c07c86ed100618fc02e83a710b6104422a866d0cd600140388073001e005c0688dbb14962b7c2678cf50b06211c28084db0ec536ee3b78f3f0b76257c4b388f10262163c29882d90a0604721d3c6590c3623e438f8df312ca3cfc1f08129047a088c17d8eb280bb05641128ad30fb6049c30d80f90dda16cc3da805d129625647118b77074e102a5bbceaf1d392c9e0a5853f0eb92b4e0618e208b67200c1f08adf0bb2371c048405d844a05643ed812701f21ed402e8455114601c40078017074e2c9a263c51702390e9e112845500e6034405a8071002e013401588030c36036c0b083a7047a08541bd860d0b662b4c47d84c695a7036c015863f112e21fc040841f02160abc7278f58898f1bb439784c68b67196430d86ed127617e44af88d1098f09f46dd8f58874f01343768f671102388c569405d824e1ed431f87db1006056432c861b0cde1b0c30286b7047a092c123860d0c1e18443318661005601347b28f6710fe374c11182fb00ba0b6428b814a80bb0344066815900722ddc234805d098e1f64010836301c60e9c28985b296ef05843da8071099e01442e785c703221f645bb4f67816a3d7403f82d90a2e057c7264f6589ae01ac2e38ea69ebb02d4068816100fd3cf671185569de7141c0854ad99b8e21623edc1270cb2186c07c86ed060a1f6c31b82b50bf223446ce890b12ff09dc06e8ed48fb703e418281270cb2186c3ed8ad912fe1efc11588e1128e1f3c33884551ab7260c20e497f95b203e418281270cb21bb40ac897f0056013411f847712ba2ecc63788c501ba22146f480870106057c05a81cb068203ca4bfc0f90dda049c56c81591ab618fc3ed8403009e386c3f98e7701ba00cc30881d903ae25fc35b86d91d32084c05e867a9d33037415280f29cef036c01682b31b3a141c4698559020e042c090815f07e6389e45e81ca9c37196430d87b50d8a1dbc70d8bb98cde2ee43384e1b8dda386a6adc7db00792b663ed812701f238b420e85fb0bfa18bc01e8ad90186228c74084d31aa7099411d4ad9860a196430d86ed12ba23045258e231e79228e06189168fb703e418281270cb2186c45184570fb61efc11587cf11c2251a3edc1591146049c22b80f9060a196430d86ed15b2216c47c88f712b21c7c6f988751236252c4b28e551b3a2d0c06e87f3189a19cc10e86c30fb53136027861b044a01ac05a88bd0b7212ac3348ad395a61c4256cc1591146049c22b86590c3603e43768f471686371c3f98d5315b23134112835b06a219cc361885695b30c144ae8ad91181313631f80f9009e01ac62680dd1b82145c08c8763012a1b026a9c1591d3a31366ce88d10e3e102a5a1c7b50405228e07c8305024e196430d88a3045623844f5c95f0aad23866f988750442002c4ad48a381f20c1409386590c361bb40ac83e712ba230446789591b3a104406e800515a609ea1f3c1590cb2186c02780c3122e01ac22a822510b623e44ac8df30876252c10e8d81047a1ed4058430d8f6a19d2093c0f9024e0c3445186290c3e27ac07c8127114618a4470861f1b12241c39788f707cd27ae481857b055e0ae406e8969830e370408b48e1861a03e4093830105261bb44b1861f15ea18dc4f5846b16861da43dc805712be25a447d843b11c2263c32b831f099e16d42ed83d1066e20cc11287e5076e1a3a4f5c6370c3e14143b583a50e1d0c3607c812706021bb418688a30c6e0ad448588d10e5e36cc4b68f3b007a187c1e68d890cba03742bd86d313ba00cc30489f70d6e1fc418c49dd8526075c4f589dd05da0ab2451c0f9024e18a461a87b90cf91ebe18c8c628cfb187c14986ed0e22257c4b288750e3e0f9e3998410861b03e4093831f061a242c468886d08d6134c05a80c301a200ac026823f02ce01fa186c0f90dda049c4b1861f061a11ac31f865d186a0c7c35b876f09a61f941f380d0861b03e4093846b16860f2c3dc83010c7e197418f84cf09a61adc2e785db01a61fec1fe83190fba31aa093c0f90dda18a411c81590c3e049c33e863711460c34282876b074a1c3c38482910f620d9c1f087910f5e136c672430d8c52228c33e81270c3e056411c80f90dda0c3431b802b009a362423b8907121e2ef416488f7110e085c205808308aa02d4039430d8c52187c0ac8239009e) (q (ReplayFast.packedGroup 6 0xca646c429189b36d439a4a239b6e10a21ccc6ef01b600b4285839904f92176377885c943318fc00680f90602017415b865d08ee2bd418f86b70ff60c644fa89f71d1926166e08f2a9253168c2f248d9854e1c8245bc3e91b6122d60bb8116801b017400684f690cf0dec1238904894b2464252485d8e7e06de4b9896d1b661cbc0db4807801209f2363c6170cc63b72336c63f05b23d4a268ccc7116e102a006c05d001a131606e82e985563a9215bca1b14323a3214acdc105b226120dbc27d0012109a012c1310a61003602e82ab1bb603e406d8c4d0cb2187464686f105d2013401481590a0e06dc15982b1056e3d543b38775098a226c46889290b1e2f0433680d110ba0d841b382fb044a08844608df303e600344a38847004600942fa863504f60a5446c88670d8e201c22a8a2309a1217602e87168cdb187422b8a690d8a241c4a48806898b1d9c28381590052036c1558de3106e19b4478892310ba0f7c262466d8a0e05641558bc1098b1c5c1b0836705f605a20dbc50701f201746ed80db189a3234174802902b206dc44d858f1782042c262815f1772073c26d8d66836f141c06d8159009a19641558db31bc621b438f812b14d2211c72c85f5098a225c478872f116a09f417d866d06ca0d8411283c707c20f7c733812102c216ec0db466d8c3a036c0ac84c5112e1cbc13e82fb10060aac01486f10c7e03cc2768717002e102c3ad84550a3e355c03685ab06ae3d7411e83c0898b141c01480db0b1e2f0408580d102be072a174cc8d00ba376c626861d0cb203e406d82ab005a141c0ac84c50cda226c38f82e9081e331c45bc455114519b60278107021604840af80f3117a004405544c5809e056437882b31eaa200c12587770eea1dec302866d0dce030445b42e982b201746ed863f0c3a03e46f1871f129a331c4518ad305d208940b484c5060a200c2374c8d80ba376c62680f90dde3232663c61d0319323630e86370a22241c4234c4d80ba0aac6268f311d49313632e805d0faa03e415586ef0a0a0ae46268c8d1b661bcc6c4846a991b00a406d889b11a22f04274827d1b220bec1b04c4d81f20ae428286ef0c6e211c1e68db3120625cc3b6873a98531fd44cd4bc18052036c49984e907bd2ef617d8364977311dc66a4b278006104a57fc2a904252bae4b2871f0fb52b663da86b71a561fec2c887d8953b1e947924a6b81ba396a534c02b08ee108a499c0db126527ae30d8f3d129526a63be865493070bcc1fc477182d61dc24bec1550bba073a499c16b0566042a48dc0d91b4e0372470c089118f37ec1ca45138a1e144c2bc488f830e02ca423c02d1bad1f6e30f84108ee3380c08546bd8b161402312c13303d6185a2a8c27d04f2135e17d8ebc874f186c3da86c50ede1c244b2894d17710af6716841c824f03447ae812102c22204140810280cf036c1598e8280bb03e437681270c361f6c02e86371276144447c890712da019c1d386371b0e0af402784ab9b82061c1f3c24b01650e9e614803c831b115c2054067824e196407c86ed0c36017431b888f118e17e446887db00ce0a4c605803b074d019e07c86ed024e017431b87db031a141403343a78186013c6e081870155019e30d8511120e24ec4a3865900ce0c36015842685d3056406188a315a6135c22a82250d8619ca0c6c0f9024e017430d86ed0c6e24ec4af851112da05640c685d90fb60f8443f89470cb2019c015804d02522b7c53586d5047a046c7ae87b116ed063631b861b0dda1da43da8b770572142c39d406782b2186c12588a315a604a422a82250619017609386590c3603e402e80670f7e08ac1d389470f9e19c422a84571ab5019e09386590fb6017417483e702b2200c31f80670056013423b8a6919be063422a841d0bfa18944c183b706f6261c373823d07c2323423385b9016e2bac254418d9006337c0c683e1191a119c2dc80b703423a12233c1ed11de23cc23c88790fda15440a6418d8c361ed43628467126619ba033c80307ce100c07c824b009e0dec30285fd0c1a184436184fb083a115427584ab00ce3c7c05680af0a0e1af40bd818d15fd12ae02781590c361bb403580b5117a16e42558919123a246c43a8e2312923cfc33783e10f62201c1b1829101de0bec387827700661d9c7aa43e781f2115c61488f911ee256438f88751236252c4b28b4310060f841f38477198e162c280856f08e50f9e0ac861b0dda092c30286c30cde19cc40387b1044a3134148836301b226a2174c03d00ba049c22b81590fb6196417483e708ee2ef46638067153a02dc1ef81d50b6a17741e987b51266080a1f3c80308ae186c12586050d863d1c33942e980ba05643ed81270cb2186c07c86ed044a089c1f3802b08ee0b2431a8847016a23841f08dc7191a336c174877107aa23d44be48e188ae1ed4362820312661292423c457198e01ac02984f108e50f9e401824b009e0dec03580710cc622f423985850b220f9c333c3e115b10f9e3da83db8b7a33ba02ec7db024e196430d80f90dda0174716841d007a0f6c71688a3005638b4451804d02b217f42fd86590c36200c1db837b1496261c361823d048e1ed479f8e9712be089452a8073019a3d7474c883a80bb049c32c861b01f201741edc22b13d60e9e18088e080bb0e9c02e81590fb6049c30d80f90dda) (ReplayFast.packedGroup 6 0x37428f85a7001a138c06e85230a3e169c2d583e701de167c2818d8d1753013431f802d002e036430286b7047a183472184771752194c3ae83a31ee9390e09384d49b1b138c06e851f0b4e16ac1f3850301de005c3288ba9099a1e525d4c04d005a11dc5348441121e011c443806d00de3b2c6c68d9087cf005c00883e695c701347654ae184863dc435c416d8c36155c0b6895a81df005c077879581da01b2102c6d30f2903be01e8629008e197445480dd002e0364008840301de11d40748acf02561a3c48382390e5e256c6ba40ef81de22f40688629008e0374283865d088229a4102820f0c8e194401b8e431752248c6ea880281df18a406e80d901de10ac25c80c30b1e2bd444d8db31b0903be06e80171ef603b40388239060221dc01e80df09f603bc09085b915c22b8c137856b0bc53dee00b8011080635d27bcc0c301553dde0748f2a9eeb32ac3fa80909ee70b143fa87810eb93dc6132826b00dd37ee36a83e11b1637ea7b7c6591c253db631b8d89084211d42554f6b8e22155c3d887b507c21b5442c443b8c6e10ea236c46d08c215e27b4c4031ecf07ec0fe843e9ecb197435b4f5f8dda24fa37ac88103e610a20a1c2390de901a62368069028615e27a9c04d0105398611e8e609e7b18fc0ad4f2b88ae18b46ad4f29872e0e5415782fb051d00ee377803a9e3b004c00a8e8c9e2f14146ea4ecd82f6389a75ec5050e713ace073828a9d63073c04a81d49d5f364c3454ea5857635a2742c6eb0f6a3ac246cc50b1b82039c0ba88d8923f1bac3f38f2d100e0abc15d891e9ccf08cc1094e5b82be058c6e080aa9c9f006400d8e8c8fa71bbc18286590fa63782710c61b0f6a3ca2701cdc102ea0da26fdc6d310ad37e670680e71e5d378637782b504f9137626d84dc9baf18ec72e479b82321e6c08b4c6f8de20b4c6374dbb8b12178a187c30f051d35a615782b518dd356e22a841c821b013c797810d015531be073829d051530a62358d9307b12ee6377843a8b171bb44b8445f915210742c5845f0af12d3616c811694330b341848a189637186c3374b0185b2145c7664a1994a60a3a2a8c6ef0572154246cc5030231201e3b486eb0e6913be30e84f2873b039c7af4369809e22f405540f980ba376c1ce836909de03e46dc850309fe29a448388f7198d13fe27f80f901a235a22c0c7a51e7103e600684ef06d203e472c8581100d0036277802b00ba0e741b4800d01f20c0431f86f1181623046f981f3119e251c40387751b7230a43368503055e036c6f0842689df01741ce84ff1bb60da430e800d01f20c0431f803f117a08ac22a8659116636dc3f98d690ce61b0c22484ee916718746db8e6890e305ec5804807801a0da4115865900ba376c30e84ff0f7639a4338820308aa1b0c06884d286d30da41ce8a188d1311ac03943698cba0e7461a805d0c4e13fc0aa863f0de20034027803f117a382403583cb04621a243408c6f0d6e0fe41b488d889ff0e7431f800d00ba03e427f8d5b100e1fcc6dc899b0a060abc45985170056036c0b08871021522ce02e839d100e36e4281863f0fe6266c3ba8d5b09fe003407c83010de200ac58d8167116603740898115136e2d344dc802100a20c5a459c1670792063c4598bb916a92c6e3368c0b01b62c6c274487190e2226a403c05d09ee00346ad87bb07a203e418085bb100e00346ad87bb07a201746ed861d09fe03e4180839d100601346058659045623146f9888511b6251c19b833b040639a43388291028a115436184d30c0a08f474e8d6780523d726adc39d143213fe02e84f7073a18fc02e8d670fe6266c1578db90a061dd40068d5b045603e418086f11bb613fc1e48dbb149602c4330824506322ee46314dbb8cb236e43f987750c3a115c6db87cf0ce61ec4361885509fa167c2f14db78c3a251c4a58df312b23c5a27fc7f30cb21874125866d0162181406d802d0242115c361810709fe19ca6b3c05d09ee00346ad87bb07a20e7407c830100ba376c2dd8d67100f0fec64b8c63100e32426d3c5870fbd359e3dd822b0c3a200c12586590c0a1b0c3388947129637cc4ac8df90821356e1ce805d001a30d470483d118de0fee1fd820707f931be5008a031d192ee617783f6900f161c7a0439d80ba0e7427b44cf847a02b21cec0f90dde003402e8ddb0a0a0e7417e82b5099e00ac31b885d036e109c3f287e70e76241c3b3872f11ee383c13b8291100e223e30e8410900f189c3e488730c0e1c823b8c0db00521dc2267c0f9073a0ad400682fd0a0a1bbc02e8ddb0c6e133c39f87e50fce0e6406e860b10e618742888659120e17e421388d1100d21ce32e86d30d6d182e304860a899f06dc07c439d8a0a03e4006888f005618dc21389071ba6302c282888f177200ac31b805d084e36cc4b989071ba6003407c8301073a1bbc32e831f08d621cc75f84cf09a61db4068873b0bca0abc2cf85a51c992ee6447800d01f20c041ce85050dde036c15c802904fa234c397855912da13a40688d690eda18dc39d439d8a0a03e4006805d1bb60c044478a69177211dc483803718de23dc491839c90e7189c32e86d310e61f24346823d044a013410d439d89da331c6ea851d0f921b4c36a88730b3e0e7408d488f801a03e4180804f0c6e092c1cc8dc1111d0e6615c839899ab37240e7460b8c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36a2422c637005a142c15d8b670e7d20f606b825d04d618123f6c8a91b891ef679a87bc8fd31bb4149890b04ee0abc3af47bd9e420fda270c4e10a3a1bc23d9c87500751eb63088d4e8f33194c220478182be05ac66a47718a96194c4cf474d83b23a1a2cec7ad0641114601084510c2d155e27c85e08a4b1bbc31b82b505fa06dc39d45238a3a1d32267c29100760a8a1eac5250a4509560b982551bb50ac623b8a4284ab10e42a541eb842608d415481de82e7152c0b9865303d61e5a0f6c61b1a7107ae3298d1a82e7194c2a5892d0f321d9c3a6874914662af471b878103da16e40f581730c2207640eb825507e6173402389870425095670681d7055a095414989e3082a12344f041eb887210620b9cabd0a9607b42dc8e370ca61e64496874d0e9228cc12787430c2e342c3a8843905620f541f985cd008e1bb43c084cf11a236740ab81730b56136c0f544cf82ae057c1f985cd10da02d445e80cf175e00a4026821300fe08f40f343d581b61bb432b8d0b05260f54180827b11a21cbc6f188e5017e05540ea83c71b920acc4ae838f009e133a1eac2930dda0c0413d88d11bc622f460588728563093c14d8e01051e35d43d68141063a37244cf855484ab187c37680db05262292127c439080507b62a587990ea228cc55e892d0e861d343a48e370aae2114427887d049e1bb43c088730dbe2bf412a81ed056620f46308d91188a0ddc1b68bd10ee23ac212ac59d1a4907b63de87b303d9093e158812315c907b612787e9161232ec09081ed1b2223cc59788790299093e4c4898b10f223d40f68aed024236440a68b1c83db07b41ea8121049e095456d8a5f0812092a2cecb0718be351c65c8121056616740f687ed08f223ba57ec2930f7e30ec2cc822b178d21f614d8e0105160a7c43986df0f7e08ac11d8bc68aaf38dc51987990e921d343a887430ca6152c685892d0ece155c14d8e01051e0a2c14882fb10e6181435b861b0f7e08f430786570cc208ac6ba821d009605046f98e97063a376424e824b091e00a46f74557957a24b42a586530aae2bf45818497133e297a2abce37157a28cc3cc87490a961d9c09086ed0a62248c492887511f6155c3b282931d2a1c346e4887c8aaf1bb430d85570e120fcc43e4e378ca6152c715c7051a3708342204d0b808a1102684c4070a3d33fe715885a957b1e642cf8a331c76152a519c7990e921d343a886530a9624b43b3851b01ba110421c820d008a011c2018705022e28cc2da8e390a6205d4491803714d12a9e6dd81bc9467057c519802b14d211dc4878887148637a40bb4a438b7202dc5584a3382ea061c2dc804f004218444f78a4f0d6e0dcc4278a0a925b1e642a586530ece03a400f84410806083402287970ea21d245198a43125a037408b809d014e05d40c380210b7227bc527838913ad290e2d38475005629a4244890f006e15bc44389230a3e037408b815f1bd214c42dc817694671e64329854b01d2110410687970ea201143b385b51466169c49680dd022e38e40ba492d8b4e38ea3ccc54b0ece290c2da879908ea1684553892d1c722612553ca430a9616d43b38a3394d228be01b8e368f33152c3298799133f011c22047998a9610e43cc484d82aa3a2a3ccc4031486152c329844104120834426899f1466105467f849d0f3234724cfc84d0a96194c22084031486125c2488415041a08246858a2f0f3121362a5865308820834104840314862abc4cf8415154e123c55e8799909a1b9c3cc87051d19290e2a586531486110421c80471f0a346c24a848d1a113e162a584390806194c2208047008a290c2db85b9082a3e1c684899f09323e1455e4f878b6e16e424f849b1a1628bc7c2c84f03aa074c07685af0042113c244809c9a372abc24d841519fd342620a8aa69487152c3b38531124600dc5218d0908ea007c0958a691f0534262a586531a36110421c8047082a2aec2488d089f0703747974f81856637927bfc61f0f7e3df66db87ce9ef718dc01682bb084e1ce66da87389eeb1d0430b4e938dae197431f88031d253ba6534847700563ba27b8c5a709113c2609889669cef16342bc4def809a37bc10d4e1b9b223c226cdc3c9066d36363768d9a81df03bc01e4ba98c7e1d823cac575091103be00b80ef0f292b86378872081df03bc06e4993808e035c105844081df03bc06c85071326030c45e8163024216e4299892311e200b408149938022141c05a80ef002e100c014816b15c2226c436823f13252b8601489331ae9007606e803d083a18b42fe85fb0c5203bc00e801701b200442018d7501da03e4195816d00ce120c70d8e7690cb08fc73843e78cb208fc02688651bd103be00b80d901ba00b41f38d8d100618fc07785fd0bfe2b840a582d7058a20ec076806d0196033405e804d08ee3b2c44082810b1e00f2077c0dd01de141c01e40ef883a005c06e8d8d10060f9c31f86fd01da01b40238071044a03640778ddb02da08cc32c802d175211d425c8423120e374c01e8441159e194c3b1892f04e639c25d4c017100603b403680471c862ea42a5875f0ec60b144334ba9808e11045d44e438c7e194c32887630d6d2ea640184cd0186132c5d44d8d81ba00b4077850b0c6e109c4838f6f1bb519fe23a80f889c7198c33f43e781ba138c1f38803100a149a1f3c03d09c6) (ReplayFast.packedGroup 6 0x1ee418f846b12f513be2a4875a89bf14ec006854907a5135e12d83fe87a7173c2e3863f13021d6c3b186fb07a611e607c84af09761a421e9c4b509921ada120c7791ac9003601e800d02ca11dc07bc45700ba16d459283d2801b14ec1a685cb001a05ac01580f7016a05542a380f908ee07246ac806a839308940268239047e0bfc44c40f78a8e0d342e5800d02d600ac02e847703d227041208881119e03dc1e58ea90566071606d8d8c81ef00340b5834d0b9600ac23b81e9048219744e08881119e174c31f854909ce260472e8479038a070406581c9019e26d45ad80fd01ee36345a08b0f0c560b020e2c16b08ee299c0b581c5138221fc6e981c3033204f42ba805115063694035830511ea013434084de88f311e452881c314ad11e60e081c915a907160e281c7037a2992239c04710790d3602e85830a8e179c2d080f8801b0d3402e85830a8e179c2d0800c869b14ec01e85cb056e036c74988030c7e00ac02e8547001a05542a484f71cba22943af89810c3e0abc16b82c5009a0d34239892b03d62e840658447089e01b2239c6ed052629643dc8974869b1bb441b886111a223e44ad827904fa0d341ef84d6856f200c31f8da10a861bf2129c04d10c1090632e863f1156101424482b683d305ac7068305176637a42fb887f1ba625720c6cdf50665056e2fd815a82cb186c277415b8bfa1ae20a8c5030842108c31b802d0a2d017602e86d50bb217742e885b5007a1fa400f818d090a059430e845708e6285c669815b0a862bcc00f8a1504a2013c00f8ccf0a06121423a802d0846241c487803711ee156c48c840f0946001405a81a300da2d94085815101461ca42898d750df23d620adc03d0fd2063424285d90ba205942398457003e017436a85c90f5e33242858dc71b7218fc0ad89810df61d8c49780e30af2212466887bf0309059601e818d00ba1fa423a85dd0cba1b4c497853b0f5e00b42858e63120e1524027872f0da6007c671824b17ea094c36a8ce90f5e197435c8609125e18dc6fd8ce50c861c94365895512ae11e445d8e41048207a43b9861f10963844051865b16d205943f5418d8a760632425cd77007635d2421c14500d5112e1818d88831b16d42ee85d90b92017401e87e9031a13dc22584a7910207cc6c4444b8c3e00ac05b847515c6362431b84891cea241c223844f000623dc39780810816057c22b8e4d16221ccc165418d805602dc23a86d51b8e36e431f844b11aa1d8c30f8161031a1ae436186d308ae129c48c891d14aa25645938eca831b036c30f8475047a02144408959119e256c0c68dfa8fd301742a3800c8e4f0a4401d419b8daa066c3d780b708ee20f455c8aaf0e4e2ad23d7cdc1030e1b32334c4031c1a03ac010455181b6154232fc455009e2c42209c46316210d361a68238879b371c0cd434d8c3a115c20941a18a8e03e202ec05d09ed0236001808080bb00f42a3805d01f212140d085d90ba2023422b847319162144429884b199e333466887070f7e19a46178351177502362a3805d0bb206842e485dd0ba20234182834d1b16212c3e087ae869b017422686ed0da6151c1a681a10b9217742e8865f1402280c52183cd04a1197e3768305009e1b4c32e80f9090a214442188f312a21fa406c80e301ba037c435884f0cbe0c5c58849518c0228a451389ed0d1a1c1c17782390b32277a435c0d9123621ac06e884f11a226040168db30e5523ce30189f513ba1ffe1a1868c8fd3013c0108033014a3c5431f86b8811b1b4c32e80f9011a11543ff884b0fd11ffe7008e0d009e280c6ba80330146058c5aa47e981f2121442888430fd2182430984071452289c35c83110e0e096c4ef829707ed1fa67008e0d009e187c07c8d750066009c05280a302c61ae45b78b730c6618fc3938dcc811b3804706804f0da61974046884310961a2c2fd86010d7202946ba408d9916280c649808d093a2a3233fc9510ce1113615782b3056a37041bcc51711250db622b803c80bb17740b3834d005601746f441ad8526391c4ad405d8bba17640d0834d0a8e06b402e8881119e0db414982fd12163a546e387f30a2e1fa21b6c5d9110207cc2e485490a7612246c48405089a18fc1b641ad82ce06b411f886d11d23aac182838f072a0abc15982b50fca371c789436d8fe62294587434d8a8e19fa0d0c5470cfe06820d6c0b702ce27020a9c05102a601c4010802711e906862ee83c911e6362c3ff85470bb217442da805d0342111c239803c83430f240ac803d08ae0d340d681a1131608fc0438a551232128a1a6c3c916560de41b68b0d163224d41a6807093172a6c04b8b6491e716d42ee85d90a8e262c1e483c713c61b4c314823907b2187c22a8a430c6e37741e386d314861bac1e4823907b211546e286030c0218a40278dc110b623e443a88f29487371c3f9885693c716d42ee85d90a8e262c07c84850ba219644f1803c946714ec3ad49e38c36115c23989e30dd61ede31b843b0f6e0b224f1c3c71b8e1fcc42b8cd30d4e0ddc5f8498b87920f1c05b8167005608fc043887f14aa374c48c88f5131624b40ac836293c318dc709498b8da60f644c4c455094524b617d8e5491eb08941f3823891e735d40108305123523be22b84a6914b17ec2ff875a90fb22a434548799c0236fc146484f8c6e00b428584271bea)) (q (ReplayFast.packedGroup 6 0x6821b0cd9107e61f2c1b0453b998e376a277c03f08aa22c421c885b01f223e423a80370845139602682731dd1106e0748a1d0b4e3422207c7b90e12015c3758da087c700a40958a690ba211d457a43d3860209bc4fa4333808a011c05643118d1e0f643ee8626861f145c6aa42e18056020a168c47501110b16182831085830b346bd42b795e22a640d48b20846711346f241a18dee0a8c1464179828e36d47824171989a051a0b4c7e50fce35720a3c02d0ba103de28b898480bb185c77a843d082d00d614983051d2a39146cf400d806a003402e854701f2120c2d0857a81d718dc016850b057217446da873a8093200c162875e806b151c00688bd0b96174c2ed804f00ba03e40248475090a00d4103820f040213dc0b4863f0f0a055407b872500d601b436281650f6a089422a8677128e00dc0b881471bf2294c1608ba90eba140c3fd833301d6144c277830e82e305ec1f181ca81ef03e423a85db01ee19740aa8169006a003445e804f1bfe00fc03581470d0224ba0b4c4f7006a003445e816902f60f8c172403581f211d42ed8179006a13cc0b880f782ca03da01ac1790a92003402488bd0ba6013c02e81a1006a08cc6c88e24846722f402783cb05fe103c3dc8c9718c61e943ee40358cba003445e85db009e01740bd892f01521b4401a81550a8106860bc800d117a176c02e86c502ca1ed40d085f3046605ec15b8e89045627ac3384233834200342ed80f908ea05e40b280f700ba1b1431f8049117a172c2e9804f028e13bc6c8806b046608b416882e10a860f4a170ca5314650b465298e0d080612143fd83b30cd200d441d41a1801a176c07c847502f2059407b840300ba1ed4362863f009222f402782d1028e38346fc8a53005a06842fb82e11b22386c2ee806b128e08cc11680370852140c1e9841b07650f4e529875b02961e0c16042e18bb601743da86c509ca19fc2a642d1801a176c0bc816500ba1ed4362804f056e1bb41e989eb0bb905e607c84750bb601742da863702f205941688e8509e50b46362855282f3003431b80f908ea01743928179028e2364210890711f61ca20bcc00d01f211d42a487250d5a14ec32e8485009222f42e585d3009e05ec78f80a90026005401a8773029e071c0bc8617076618ec34f83c11b622e94170826d05a209fc0ef477380d601b45d286810f1218ec32a46ad8bb6003431b88bd009e01740b4861f0ed21bac78f850b0666241c1e988fb00ae1ca229dc00d117a013c02e86270c4205a43b487931e3e14ec3d74549801a03e42ed805d04961ad435386ad0d66051c70685490fce05a437b8a2d19ee185c36286268a930034125814701f21acc35a8a530a9228ca2a0c06b113e1b9c5d24049917a0122277c7b50be617b417f822b0cfe13ba0d0c00d005a068423a84830a82168400684830af601722a0c00d00ba0f4c2a0854d85fe051c02e84e509dd150646d8037084913be3dc83cb1b3e0cec14881451c0203ca272c00d117a013c112815500d5103e0e383f904c201aa1e9cd91117a013c03582390d8a1ed430d865916ae17720b4c05d0fce1bac42286eb00ba1f9c0068637028e370407381691e5a38bc4034169801a37e44b5898d12da23ec02e87690b6a3aac39483d10f7220ca0a3c05d060a13dc37681470c6e0ad4796896d0e5e378406d84e4828f13dc376800d060a017427780db056609f439788e5028e176c2418f3701f21f942a0854d07a5051e006830509ee1bb427782b301b609f439788e510ea236c468894d028e378c38f863f009e017401e861f0ee622f401f815508aa01ac207822502d221ae1498d9e8ee70f3c0b18f37071e1f9411e87730d861b1432e86b88ee7013c2da886b0cba1b0423a85a1094212a43b98455016a01b2435c659168513be28b800d1b8218fc27b8305009e017422680dd130a1b341e7815f09ca1cbc47283930fca13bc2f3c6131e4513963768de512fd05c629d800d01f212142d087790de23c7431f865d009e01744c0875b0d6a1a8c75f85e7117a02a40b884e490c3117423d86631dbd214e71680ee90a31bdc28b877905a62ea2427cdf31ca9212631b86ef117120f6301802082931ba4529876908760522398c7e50fce145c73745c78a2e3c7479881188af7160c2f344ff8c6e1bac79644cb85a6294c5d4434d899612ec27f400d907a00f4006802b00ba160c2a385490a7613dc1a684e70c3e171c27f84bb095e11d42da85c908f2260431b87690dd61c244af88fb006e263c214893b01ba15ec0ac823900e515ee3b483d110661f9c398857b062b0b2c18a483d807a00342ed85cb08ee055474e85470a9214ec27b80f90c3e1224223844f00e201b40ee81c10196033c3668e4d1b5a0bb4109863b01ee39723f5c0db0572042a006c00d00ba151c2a4853b09ee1da43d747e99c2e00ea3d7c50b19c91dce2c485e702a91ca675484f70f721bac3b4861f0e111c962a386288df704f40cc46cb847e0e5a348c6270c2d177632c866f0ce21154112822b1b2201c22e8c6371bd9173e36288ee801b003427b44df855e0acc14d400d801a176c26f8803031e1fec0b085cf0b8e01742e485dd0ba2196e2578643897e13fa2eec3cf07f6358a2e8c8030ff608fc2e4818f079e05842e887d916c62cf426b825b0bb307e412645d193e22c422e4c7b10f6a) (ReplayFast.packedGroup 6 0x31cc198c01f11610cbe32e831d0f4a1ea40ad868c829f0bfc5e18c5b19020c5c13f8c3906620cbc69f8b2d0f4a053c18e452b8d8a08ac5e1452382da13da170c47705c114860148f0a899b15cc2b584890c09132611f8c1689871e7c3ef855d0325116e5298309051d06362858637031a1faa222c5af091215d40cc441f8aba158424444179ede3dda1dcc2cf05b61bbc16a82af047e3b6c72c830501b2230446288cf110a09dc14884770673021c0cb42eb8ada0c6a173c5e100190a1e22b80ec803b013c00e425788ea37a20e9c15901f5007622a84571ab60074201883c833f0954283819f1c05053620a80ee825b0ce41128842824b048429941118f622c6c3e540ed81de008203dce3d0019017e313829d1d8501065b1805f001a00f465c8aef00f6130c54b85cd03aa0104076811101e230b4173812d114e24e42e1841f001a32e46608815198a13dc3b48c2d0526294c145828d0f5237aa088c495195a007c64b407b95de003465c807b03562c7a03dc00d1972049454b81d3007a325c0068cb9003e32b424680651945017e5b18a11141e01ec22d81d3152e049465c8aef029a04840d48cc101ba2c7c2968c97196612fc2648111082e017c010412583622bba03dcb6300f607042618cb880f701ec64b8a97024a32b42488f0d1945049654b85af003e1054651849b19722a9c6b0806c80f72a5c5778041050e3304175852f0a5a32e464b8cb3097e06f42ef84c9096a136c3b7876d197e32b46ed8257102600fc05d8677198a01ec446875917da171462583b9056604920a6c45b03a6053407c84450905116e2dc8cb90b4a38e2222ca97016e0a1e64b814d952e2bbc5088a0f029a06a40d88121163e32e406e813501e2169426484b501fe20fc3028d4f032a0ebc0ac8c6b06020a1a0a6caef152e01042668cb9037a132425a84bf163e32fc6568ca3082e095c222857f017600fc445807b00da22b44648bed002e053422d825901e6077411d44cd952e2bbc2da852b0b9a0754659814f01da03c42d584db0a46133428e8c2d1422283c3a187510516312c14982710e3603a46358617195a167403d83af17d913362d5817502f614846e887511895130e57784c30a5e14ac6608c9704aa1062261c5b5007a107c787832b192e011c729441f8a96325a0e9c41903a603e220cc32b0986105c1a68cb901a2018c58f81ab15dd105e6518cbf176e19ac1ec432b9c52133407c41d38972325a07fc1b1035232e458f800d018f16242f2407d80fa200406381671d9e2d8a063c0ff195a11dc06880c6823f231c03f40ff80fa1d2c62587411422283c2d686b507661a8c5f68cbf070e2d8c09e8195018e325c07ec4b9003e1b1445440c7952e01f43a58c4b0f52031c07e838700f22fb435a8cac81fb1ea403e80c7152e1d043a387e505f61d9c5088a0f01fa32b403d8477192e2fb41ca86ab0d4a239c185861712b2263430c88330b6a135422a840b082d03f63a08a11141e0ecc64b801f0831031e3a58c4b0f1232cc0638b6302ea03f457740c7989632cc0af838701fe2fb46e0811f002e1ad4055407d8f52064c2d185b119721ebc0e987a90f12064c2d685b10b4632e43d78b63195a32cc3f28767141e1e8c65f88310c9e1a7434b86a5131a2fb44b5838700fa031c06280f9087a107c46c832b0e6d1ebe5b181a715dd1e8e3d481930b5a32b42d18cb9092616c45b18789018e03540b5807d17da1e76726879983c209323c4c5a903261d223b9c23f07211c963928a93152a208c54b47258e4a20bc4138ac88e4b2afc4128ac28bc72b144178aca88a3178c00642b18ac6159419041b989262a6c00f8aa4833f04343cc4173821a03740498e390b4216942cf81191b82110423b80b71326194c55a8aaf0a5a296a086c045021a037404981b91c71043602381210a0e04340b98e390b4a167c5688a5d033e2b5a0b9c10d0b7204840238ec7016e013c786806c821b04840228047049e16e4076810d1d8e26bc05b879c821b141c0908dbb021a167c05b8a5c821b36ec2d085a51745024e0868993021a011c12780dd0b72182c0198611087211043288653149205cc07480990ed61dbc0494173948a28d424784151461043608680b7049e0374019804f1b8216e421c84151bb601b448b80f11aee2792086c0dd0b72268c4d08173021a00840228dc1088210e4158820b041e194432980e915821dbc3b587f310aa024420a806f00da0d5c07883f7150221dc6d041738b722a7a086c4391bb616e427d841909d6037408685050ed605ca086c5b914be003c2288ac10a5a2aec28d8d610b722684392810c88a3003c2dc89a113460954281811d02320b643a2874f126a114439281890f4505ce0b98ac08e4b264c15846df8c3a35fc20546ad80d6130c038468185f6068233fc76b0dd61fe40f687e51c6919de70080f303aa0a8c2ea85008cd318fc3c186db086a19522eec63f0da6024a2edc76f0e0a33041308bca8ba718fc3f986df0d71174611e86591ce1172e22a88b31c5915ee6f98875043e09e411e88c28af3141c3df8c7718e2275479242038cb21eec1018dda8aa711a42bc454d81f2194435b454981b6141c01681071136225c6d9872f04fa17d44234547890603e22a1c40310762c3a18cc63f0cc21fec7a24317862e15dc18c430985f637dc18441a19c02))) (q (q (ReplayFast.packedGroup 6 0xbfc5cf8b930f3e1f7c2cac565063915860ff86b50d4601ec2aec0d3019e14ae36285bd02b630320ffc52b03fe08fc24141ff818e0cbc43b81fe865f08fc74041ff80f61b1406386b50d4609b411f804f03fe0fc42de856083ff1eec11585951791031e03d826304ca098419780c703fe08b411f87bb05fe157424186c5152a32fc23885958f3e3ce22aec3450b9613520ffc0c7065e0964130826504c601ec105820703fe2fa44e58be7139220c4362882317d62fb43cf855d0b2a13542c887d90e2d165623f83b303261d022aec7150c621c143ec842b0b2213621a2c6c5152a32a424a8cb4818f0cbc12c826104ca01ec063822d0f760d145f68cbf047e1b1424143458f3e369a063c07b0cb20cbc12c826104c608943f280c710ca08fc6e98be514e6239403c839505fe08b2063c5a3001a0964131820b041202bc07c804f0882196c03680c70379032670080c8865f0f2c11643118b6216b405742358f3e0d8a117c3cf079636420edcbdb17ba29c441181af17c20d64589414f8f3e1f7407440c987620a3203dc20b0412081c0fb865d0dae01ec122814f0192120c6cc86050d7602bc2fd857f03261ea43cf868d0d1608d4130865b07960bfc6348c67104631aa0a7c6d700f609140a7822f0622099c1f8855d02b616f432e875904160824103832f157e2b043c981da865f1b5c03d8245029e08bc188826707e215740ad85bd0cba1d641058209040e013c2ca849d092e076c3c98ced1a220cc469141db8cba18fc19786b90d1a0f642ff86010c0601746768bf7177e1d243a5821518a214b41a0834507ae03ec0ed88928b2b099c606856197860854640834500d515760ad85bd0cba1d643b4863f0d7611446068bc3042a32041a383411a7e1c1c61c44518cba207c197868d0e8e33ba197c04f06b201aa188c6d700f60914228415b801a17ac2ae85e8829f01ec12286d708a2056c03d82450dae0fec13082670622053c2ca82ff116215841978493150a007c543459585fe0cbc545414f84ce09840ad82ff00f6091436b814f092a127c458832f18fe007c63a432f809e0cbc09e813701f602a20a7c07b048a056c1fd82670622098436b814e8623070c2c28487015d056e17f807b048a1b5c32e859504c2099c1ec868f0a5217ec454815b0d761e7c00f83110b0e31d4542849f18e5165612286d708a111c6105820908e2327c24d8cb51ca2324a238c20b0412127c24e8c9d1ca2322a228c231018209b203dc6d70cba01ec1e582ff08e2114412e825b04b216542e2852918ca127463445c585fe0f2c1058209116217142ce800d0b0a110c6d78c628b8b125424f8ca9003e324a2ceccb5092e324400f8ca68b2b0bfc1e5865d11162a0c2e18daf0a52161644e800c88a3082c104820703ee2e94238807b0dae114417f823f0b0a2f74538849f093a125c2b08bd70f462f622c2c32f00a204dc035445188e201ec17f83cb047e1b5c1338bd31b5e0cbc2b2845088e3034c03d847104b60964235865d0dae20f41ec868f0c4e01cc2ca83110f3e0edc392801f107e0032294c3d90f4a0c742b2831088e31b5c1058209040e07dc2388ba504d911c603d86d707f6098432e846b0d1e01cc2fd81c70f5d01ee36b822f0a5201ec23580d308e20f6203dc5290cba08bc36b8759047e1f2c03d83d90d1e1f5c0ad85ad08a211c6136835900e5114606782670b7a0f3c228407b8cba1b5c11f822f0eb214a43e585c508e201ec05a80cf04ce1fac2de83cf17de2004228c45117cd01ee13683f102ce16f405b8a6314ea15fc03d45298b8a197411786d70eb208fc12e8751001a1c0c29480b7028616742c28e1f11611c0e23587028ea3097411786d70cba1d4423588458e4a13523a8c25b04ba197411786d70eb21d4429445c58cba08bc36b87e50fce18fc35c898704ba096c2e285c30e4a1d4605b85cc8e4b11ac3a845c58cba08bc36b8759001a16842ce88cb107d170e2e1881910362a4a2e1cabf103a2a52294c25b04ba1b5c32e820b040e222c29487250b8a1ad435885c3157e2acc4d389a5105a12345638aab0f261d0442245c38416081c415882f1342268c5608ab10f261d0424786170d062aa2294c25d0416081c006876f0e0a170c56386b50a522ad42478aac91172a6454a86b51522124c2478a93151e21de294800c908b1a0c30b48439e92210c65e8819196d210e40a8813196920fe10582070ede1c1464a8cfb103633ca41ec46511521a3a418c83117ce20a45f44831905a20ac60647eb8416081c3f387930ed229e460a8c1d04ce16b45f58193104a1e7c60d47cb8416081c35d863f0f261da423b8c0481ab03541f8826c85c7046410381f705c51ebe3a886ba85c7142c17182bb02d62d1a3d1ce9100191d663138ec08ea313643478747803e22a23a1c01f08551c6e5ac8b7b105e2df22f1c16b1c9917162e2825d04b6097c2f18a988b8b304c53e826b04ce30644178bee8b87082c10387050ede2b3412e8c1c869f0f641a780728b3b00340a1889d08d515fe2d885af0c09053e1e5814f07f62f9c136852b847e03020a7c2ff019e14ac0a78561181a32041c3832f027a2e0a295c0cf08d603920a7c0cf0a56053c2b0c2ff0a5a197419785770aca014409e8137062203ec45880a9047e29d424b8c010a5f007c5fb452d9512125c24e8c7d18f6) (ReplayFast.packedGroup 6 0x74c0b7830518fd05be0218477017234842db823f180606a435580390b7a074c28b81f102de39320f8cd2100860b1c3a58cab1a520fe41a388211a55074e28b863f1476214458782d30996039c56c862b0c421e1408e81e30062084a0b7c16f12890746182813b94a60b4c073828e807306a423b823f1806200451c8a3b02d62df40cc813b027200e40104045860a3c9a01cc1e30072011466c41a9817206a423b8d211a5a16dc3f3880f102a18fc6958d291eca1adc2c887790cc21f620d4c0430d8a3d9431f863b0fce11dc6938829104620bc6988d33195e0bdc3c983f90fa9052623b8d20817300342c28877015316942cf8605008611dc03d863f1eca1adc362860d16fa052c126816b077101ee3f385051a3d010e104820b00f6010c0a486c5015202e40d483cf045e033c0ff81d103a607c40068477088233620f8c4771a42207469641d3878e07c20e8c1a9079e033c05c822f03fe0f1c054823f0292097c0f883c7041608240ea800d08ee11045f941a9817202a411f8149008601ec0d4826904be09ac0ed8bef1b221f9c0ff863f09ea074423b8be483a3076c3d1810f03a106a636281a917d2097454a80b71b2207fc0e981f18f4607520e9c6c5152a32a41a280790b0a16945af41a984b614ac1f840b98152013411f807b0cb2052436287bb04563a5c432861d1be6251c46b40a9829201ec0d4826904ca02a41e5822b017102a60d4804f018205241058209040e07dc0548d910a8102a60608245009e074c0568487015207c40d4826504d2052402183cf0b7a056c0ed80b9197632e410a87e70712319c622813d0f4a03d419082d283a706a413280c103a507c60d482690292010c03d820b04121ed40f88dbd01f107c6060848701d2087c0f8858502b608d210fc80f104e32620f8ccf1102232420d4c24500f6052436280430c0a121c0d481f107e216f40ad852b1a821f9c1c1838d0c7e32045c186b9068e04f43308d3f01ea0c843da8c6e83e306a41308245018201ec0a486c50f7608ac17f8bc9173a2e9c7a08591065d06a6060824500f60524362826d045a0f2c3dd82ff18d22a5465f858108e105261a98043018e07c401581a9095e11d410f807b06c6059c1168e2d02b219646f4861d07ae21fc6e98e551cb23b4417d87b5029203221b1c3f10b990d4e02180c7035201ec188c4550cb208ac4328df3128e39a4171c61b056f18746ed41f18dc2010c03d860504b6096415b83cb045607c215bc1a904161b84021860504b6096417180f9097e087c2e6815907ae0adc07988431242152a171c1a901f212fc37080430c0a096c10f83cf0b99087e370825d096618120d4c0d30dc2010c03d820b040e06a410f84d9003e03a4215876f0e0a0b8c1888f491c9620bc6a2431186220d4c1b18cc304c22f321b1cbc504c2210a1aecd11103234621a9c2250cd62f1468c43119a7a32f42dd83f085c7081c10587050ede01ec3da83cb0fc6176c68b866b1a91087e0d4847f0086031c03d800d043e0f2c3dd82e302ce17941fd85650b0e06545b142e38086031c2ea807b0f760f2c32c823f04560bfc4328df311b60cec0a2855d04c209645e98f4117d9087e10f82359b2207fa10fc00d035211fc2f2858903ff08b403941a980861b8403d860504b60964039822f03e208ac0ac413598de0b4c06ac7050eb9031e370824509061812021c043047a07fc063807b047e013c06080af015a0c446e080fb00de08bc09a859301ea364417181bb0f760d4c5db404383fe031c03d81a9008608d42ae80cf01aa1b1443b85c504560fc410f826d03a21a7434b85b103260d741b18367027a125419087b5053912566038a7b092a30421aec5910fb21bc41ae8997132a29cc53a8617105a1c5453c435d8de2082c104835d13b2275c30b862d087a2fda1aec49513a2274c02e8bf281ab11a406a87bb04560d722e2cb99173a2e6c135849514d915760678072846b010c0d480c700f60b8c11a85931b221eec1aecb9f06a71e7c3ef42e38456364211ac043035207fc0638b99172e08bc5ca826704d2071c536849109a9035637080d4843f1ea411a404380860f2c12d825d035207fc063822f00e6072c2d880f90b9a161425f4043848a013403d865904b6097406387e505c60d740218a6f043e01e46e98b3111ca16c40cc8395072e04e418282bb14a63ca2171c25f04b609740d481ff018e01ec1158d9100e60b8c32181d485c721dc1a241a983fe031c03d83cf0352097412d825f048a0b8c115835302b60d121a9c167079e031c0ae856106a62d7453281b115a90d4e03d80c70b6206542bb813d026a0d8c1af87d905550b8e0b38043031e2cc20d4c3cf018e01ec0d481db0dc2157413641db8b7a056c5f341a984ce031c0ed80fb07ae06a42d885a910020b8c18841db87f605620d4c26704d20fec03d852b018e05742b0835307ae076c0d488230b89076e063826707f601ec134852b02ba15843cf834706aa1f640c981db0de20c1414645c594f606bc58b41a98ac229d458a81a915b51586494800c82bb11a40ae807286a729dc60681b115b907fe063807b0d461ad40ff856104da17141f8852b078e16b423a87e5090601340b3802b1bd2238443682fb060a23a41a986ff0326294a1a9c3c7072e0abc794828906a60f5a2e2c1ff0d6a031c03d87bb0456)) (q (ReplayFast.packedGroup 6 0x13411f865d08ea00e42948317044a086c4628df3110a236c04382650b82367c138c29104d738040cb42659b5e1e943ca831c81730174362865d08ea00e405a80b904c322a4347823f044a08e401582ff1bdd02e602e801f04c233c435a80b884c3010c40d8813101a32446768cef05ee0ffc1fc81bf068e2dac1c28c7283e3010c1fc8356821f083410884330e0a1dbc560405d8072343c523804303ee3a3c35a8d41049a07e40f081e318b60e2c1b9810f170632d42b48575089e06541fc81bf050e050a01cc0390f4601740f882610d6a3a3a130c1f100ba00e43d18d411d1e07c401c87a300ba111c0878c5b00861e62087c38b021e2e0a0f8c05d00721e8c36281f10fce098435a88b1003e33c2130c1f10d8a010c01c87a300ba07dc11f825f8fce276460985ad03261e9c3cf83b31822189c3108825103e2f9c60782f70f2507de0ec823f049a275a0f8c6c50cba017401c87a3088e11d4021863f005612242d685af0b4e1ae40f88207041607dc11ac1d90499082e201801f1441081e5298e6e83ef00e43d1805d0d8a197431f841f088e12242b585ad0b5e3a340fb85a70ada081c157838b06fa0dc40a58c85197617fc18d8209868e1ffa103c6c51d1a00e43d1805d0cba18fc20f8447091215ac2d685af03ee059c23a802b03e2169c10386170eb6052c3108767058e1c1403b42078072111c24485ad00ba1e8c1038209101a207c63087451a89082662f8d470e8a204c6a1420780721e8c02e86c50cba18fc20f8447091215ac2d685af1d1a07dc35c80430fba081c3cc8c60840f206c409838503fe1d1465b8347190507fe61f8347188907de5c4881b102620345ae8b85170e1a0c3ee83470c2e2d3c3a2837f169107c60b581e9137e2e24409880d170a2e1c3418617161e1d141598b4883a73c9c45482b3075a0eca05cc23f17ed017601c844700ba16b4244405d847e00e402e86c5103220a441180b903a60cc45fe86b30d8a1974417849f1046206401585bd088e11d40218a2d19fa2a8c5158c990d0606fc30b8b730f4205ac1048f7103e1074e0748cfd0e2e33ea05cc05d0d8a197441488190b6e00e423a80430c7e1ae405c81d301d21de467d40b982be05ac05c41d3905e127c4118829103200ac103808505f6220443681f31c4623a40fb839680bb16dc02e84cd18321f9c40788150c7e305c60a86b90b221aa43bc405d8072111c087805c83531e142a7405d80ba2054407881d0fce16dc02180b902d62d7c5c68b8b0f0a0fe41a38b5106fe1e645a540b98a2e1e7203bc1551d3a00f414886be80bb00e42238043091216bc2d38b8f02d61e7201cc1a9017200e4362865d00ee18fc3fd823f0d7611dc0e9805d18fa082c3a581ff18a60df45bd420b946a28dc4558cab1a46207c69285910fba1a0c1aa8617161e30dc3aa827118a507fe31f8a350cba28dc4558c7d0e821d2c30b8c530d0e1a0c1b58d25194e1ee417b84d7037e2ac473d8305051d017631f86c50cba1f942db88291046127c417802b00ba081c042888110da07cc71188e9072e07dc79886f10ef23d6479441f7855e07dc159891283ef04ec21286ed04e217b4385405d82be05ac28b8e4d0e961d5451e8a3f19b62ad4023805c83a702e40d4803900ee18fc11f86c50cba11dc40087fb0fca074c0fb815f03fe16dc41488230b8e145c726874b1956082469741ff83ee059c03b80b903521f9401c86c50cba18fc400823f08ee074c3fd8a35146e22ac0ff8ca719560dc43a58c5283ff082469287b903fd08262c887dd068d07de17d80b9035200e411f84770fca081c51b8a3503ed081e24f882f118e02120fbc0b900721b1432e80770c7e06a411f84770fca20040e988ab03ee2ed45bd41ff9a4a2094653834114d507de3628b0f14a60b4c3418eb303ee349441287b90682329a0fbc5bd0b6e208c24f882f040e23f20e9c2fb02d600a40f486fb137622ac5bd81d310462c3c3418b7e83a70acc06d86ed1dc505be15989ee80ef00e40d480b900ee05bc23b81ff032615dc3cf81d3032a07dc411849f105e081e55b81bf195907de6928825103e329c69181bf05ee36ac7a6854a83a7074c0ff81930f3e1e9c362865d0fca00ac31b81f70a0610a46d98973100e189c10388291046127c6978ab70ee23372103ca35146e31f430b83810d6230020fbc02b0fca010c0fb41ff8fca010c2d885a90056074c0fbc1f118fa0e047268799180107c631b86c50cba20a47268e63055e36cc4b987370dd21bac37786271c1a039c1678119051a005401886170c760a820e9c02b16f6127c0ccc9c10652398a0b7c16b08ee05bc2d885a90a162de20b7c16b032615dc3cf819916fe208c5bd4077807206a43f280b90f52064c2d885a900ee05ac15d847700862dec38d8b4510460bbc1fc834716fd01de23b82fb08aa05bc5bd81671c9a0abc6c4844b121e02d403b88eb039a08bc1c8416f80560bec4178e4d1cc60abc48788eb0ee500e60d480b908ee34842de803903a605bc3d481930ada16c419181f10636364411f81cf18060bbc77b41f1850609fc0cb41d382d6142c5be8d1d0b622a840c9416f98fe00ac3f2816f16fa16c40c987a70f3e34ac4138305047e398c0738f2911d6243a0b7cc7f00860e041be8c030f32315201cc0b908ee34842db81a9008608fc60186ab0072) (q (ReplayFast.packedGroup 6 0x3ccc79a8047037e010c0cc81c900a608fc12687690f2630120dfc05d08ee010c1e780b707fe2a42029c155047e093418c806b1812014c0288801174106660af81671dd50526021803900ee1b9c32e87e500ba1f9c31f86c1017214f42a587990ebd02e602e80f880ef017401c865101f1016602e84770072010c11f80590dce02e432881490d4a1a6c11a8a1b00ee337a0a4c47717e50166313823f00ba11dc01c86d10cba02e402c86a513a2274c7468d5f0c2e0c143d38bd9032615b44a24059807211dc02e823f0172010c3608235029201645208a1b049e00343bc8a37102a28fa0a4c05d005611dc3f386371482357c15a86ef18ae288c0f085030a0a0b7c006820d0f163bc42a740b98c7e1a8434e87e7181101de3f3805880bb08fc01c805d0da2193c35386a3029e107c03b87b50fb2306c60f876f102a003460840778072017432886a70d46010c03b87e717f901de35386990d3e01da02ec0390d4e1a6434f804301720174074823f00ef27344e7805880bb01dc0b3815f0172010c01c86e700ba06e435386990d461a7c0a786c3047e01340cc800d0a2e23f4726830502920c844e38bdb17c6203c40a8be117be19e43a28616837315b43ca4199829e107c23b85b70ede06640dc84a915d20b820dcc0b502861e8c29788b083331ee43ee8bfb183635cc60840778172010c01c86e700ba1a8c34f802b08ee1b0c03b85b70ede37a44408a5503e6388c48c8a691b0e12a425085030bda02d405b8455040e015c0a140778172010c01c86e700ba1a8c34f800d0a2e081c1828077055e39342d784890aea065422380390d4e1a8c0a7823f06422f6c5f18bd7103a126c5e981bf14e101de353869f0d46145c1038305029e01dc2b685af047e0c8459b40778d3e1a8c28b8207060a12242ba869f0d46145c10386a7029e01dc0a4c23f0642271203bc69f0d461a6424481490ece15d42028517040e066430b87451c9a065403b41998aea1a9c0a788a9003e08fc1908bd48293145c006854f003e00f205cc04300721b9c02e86a3005611dc3f3863701721da43758c8d0a0614140068149037216bc244844703c634646a2849b0331078e23b802b0072010c373805d0fce02e437586370ed2323428286a30a0605240dc85af001a1a9c361879305ee0bc42a581e303d226446098c6106de20d20f4c4890ade15d401c87e701721bac3b486a3029e078c4b2845f0c3e087c38441e388ee00ac44141b98ed22e443c982f11c99052601586eb0c6e1f9c3b48c8d0a06057c72682af1e5a25cc6d98e6281731a9c35180e90171017601c86a70d4605ac222805d0fce08fc59f405d805611dc0f4844502d600e4353804302920174793801f047e2cea0a4c6990d3e03a44dc805881fb168c2f08563032502e611f8bfc815314cc44a810280bb1bb45d940598de23a3430b86490dcd00e605c805d00b200e407e8e650152333466c8f2b0cba3b242e0826505fe31d207ec039017202a466680b90152017402c80391cca336407e87b919ea16340a787dc81fb017402c80b9015216f401c81491b2203f20a4ccf50f6a25ea07ec0b90152017402c80391cca33642db80430b1a03f422b865d0f8e08fc11c8bf90d1e1acc35a85ff19ee01c43f3805300a2144c12681e1029503f605c8629017202a402e80590072399466c814f0fb102e6054805d00b216dc01c80fd029207dc0dc81e3017212342c6853d0a961f646948769130102e601c80a9029202e20f1c14901fa02a402e80590b6e00e40f180b883ef16dc41087b503c6152c68941e388ae13ca0dccd2b091a34520a4c0fd0152017402c85b701d21ed420f814f0fb205246a686b50991052640a854b1a9103f632e80a900ba016401c80fd029206e405c41498072017402c80a901fa05240dcc01f01d222a420f868f029e1f7411c414f8ad615cc244414980ba0164246849b015200e45598261008e00e40a482390d2a10f20a4c0a900860f2c6548f3507f103f61ec85c110fa007c05c848d04721ee469540b988ee340a054c05d00b200e436284991046124c32e80a910fa334400f8d06815300e402e8059093220644148823105e124c05480b90d8a197424f87c70292322c5028a07194232945478c9b0b5a1abc0c980fd1ee90526362803900ba016424c88191052208c4178493015202e43e38ec90cba127c2de835707da1a3c31088a9037206fc0a48793029e334c5b287890e96178a0a7c03900ba016424c849f0d8a22a40dc86211c0d052666780fd1a0902e602180b907f20bdc1ae8d17199e053c68240b99946322c652814f193502a602e80590b6e13c202ec00d0b3600342d185a10151016e2d08f6480b300e4021805d047e01641e5805b01720fe40fc824d1802123c5ff40b9994e123c64e405b879608fc0218c0d196a09340fc83f880b308fc021803900ba07dc02c82390d8a34845238d0f181a124422b824d017203bc0f1805b0041016601c805d00b211dc680405980ba0164362814880b300e402e805900e60524247865d19ae1a3c0238695087a22a202cc043007201746c880b70172035c0318059008608340378071019608bc1ff8477194d02e655f8ab1091e2aa202ec05d05fe0a0a02ec0b900ba1b1401c823902860f6403983cf016e0d6454942838172017436280390a5a0a0c11c834e8507) (ReplayFast.packedGroup 6 0xb4c3f38cbb01ce32d401c8dc10026017465b881f0ed23c3c3e281930b5216c408c405d802200342de83cf00860ffc16987e71976039c32e8a0b141a00e46e08059023206240c987a90f4e319c14682ff053a1e4c32586450c2d0166008800d0b7a0f3c3f38cbb141615143c4811301f21ea45ae86b504be0e046334053879e004400685bd008601141ff80391b82004c157844d01ce014c02c811d0a8a324202cc00d0fce32ec65a8cb7103e1cb43b48f0f19621f1428a819280a7039c2634045808a004401c8dc10b7a0f3c0068cb500a6016417a8843196e32ec40f83231e1e1e7c0c9837880b3003462282f90f0a1f9c15a8cbb00ab3acc1918f5a80a70f3c008800d0b7a32d4100820f041a004c021880905e20b1c1828843196e1da46338cbb103e1ea4787819305d61f52022c0130b7a0f3c008800d00860bcc1fe82f705de01140298c5b18ba207c18281ff18bd014e00982f300860ff41778045002200e4226404581ce3acc5d6860d0bfe0822009c5bd079e004400680430d8a32d41ff820d041e33ac21e803c8023010c2db804508ea03e400986c500b23d44008815b02422c0a008c039117a013c02284750022014c055815501f5014e01c804508ea03e40298651117a013c00986c50b6e0174035405380ee011423a80b8802301dc009804508ea03e400886650881004601c88bd00ee011423a801300aa1b1407c85b71b2201ec107864d0ca202cc008803f00a6072a008cd91117a013c0e183510156004407940b39a7a17343b7876d06a207c4570407b809e03e422184151c3501de0218039008a11d400980550d8a03e42db8211005e011c373804f06d205f402e806d0b0a34f43b78b8080bb06f411781bb19690166022847500720164701804300260844373804508ea03e4023820d079e056c1ff834480b3011423a80f900ba0164220405d8072011423a8e0280b3011423a80f90ca2083c00986c50b6e010c1e7815b07fe32d202ac19f01f1004e01c804508ea03e412785b70086004c12a8503087201dc28285071d1a3cc478e877b023213e409781890bc1004e32e804508ea03e412785b700b2015434e805d002603f452485051a6a16a40c987a700f61a42009c04508ea03e421c805d00b20154352869d0072011423a80f90ca2197412785b711523c9c18280131b82110402380af02ea056c09f40138072011423a80f9049e16dc15980130c2e1d4c3aa850718b1004e0098019097a02cc056815b0381017602c80550d4a00e4022847501f219443b7876d1c9e0ccc2204055808a11d407c80590ca2197412780550ede1db43138e8d1c9e3c74378863f161e1d6c3ae84390072011423a80f900ba267c055405d83b21dbc2db85ab0226155c16e8a4f05de205c50540558072011423a80f900b2194432e824f0b6e017431f86c1049210e422088a91e4e08340178047060a04fc0ad80550eba185c16e80191c0901560ad8039008a11d402a817d09f6178202ac6f90156005c02a832119122d4c1c58c410eae0b7408c413f9492320c30b87ab064204f40a080aa80bb16dc3f38d4500ba167c2f0855f0a3901762828d3a80b31974022847501f2016435b863f0c761f9c3b684411a96011c24b8acc80b301642d1859a80b3016402285b71a7a123c02e8d10821f04fc4a2407b8ac615c42b9879f0f521e9c6a18c830f720b1202ec04508ea3c3407c40598cba011423a80f9049e16dc3b7876d0c4e18fc7468801161e0c1402c882b103e166c4fc8a0b149a0c5c1a340598b6e29144fd82b10bc1011602e876f008a1f9c31b86eb1df50116021805900ba1dbc2db81bf007201ec21c80771a46074c22081fb041a011c08781e31a8a011435386e7181e3c9c1c4838d06ee31745c28cb705ba3c0a022cd3d02921b140228c8283c71a8c69e849d082a34420e9ca490072010c10786511a7a1b1432e8f271dea0c1464181491a8a1ad41d681d3181e0e1c1b78b851e0632da0a4cd3d008620344218d4307f20d1a03dc63f0ede16dc0df803901f233b450f807b19d61b1432e81490e0a192c30b87410e8a33c435c8c51014e0e2c5b5414985e20bdc6288c9106e60dbc67886b517ed01ee3b78ced0c9e1a8c353870519e22fdc178838918a101762db8059037e010c02e807b02923a3451a80e9143d06fe1278a2082931b143738ceb01d2348203dc5b70c6e14143b68a2f0841017602c85b70c4601743bb86530fce141407c8a1f144233c467085ad09c20eca02ec5b700ba1db469180e919d9017631185b70de218f402e80f9143e288432a86990c2d017637885b7049e03a43288a351a423bd4362865c80b300e402e85bf01f201ec22086530c8e01643b686f10b3603162d1859f0eb501ee01c805d0b7e03e421c815b005e03142ab85a302fa167c055807b002e1bc408c85070c7e09543ad405d80ba01dc2df80f880ef194c715405d8ede16fc02cc0f90872016422086510c8e34a4362865d1eca21dc2d18ed710f9016651e8a3f02b60314017804f174603b4029c17d0b0900e6021803908ee017402c80770dce014c006815b0ede052466d8441087207ec10680471162050c1e583f9047e09345f541498e0a083405cc44101f1014e03b805900ba11dc02985b70ede348c7158cd680a700f40a480b9008600e403b86e700b201740158477087a))))) (q (q (q (ReplayFast.packedGroup 6 0x17245b18685122614a41a58dd08117294c09d80e705f63ca410d87e50e620894294813480f3059c59c818f027604f40ca831f0afd017e009802b002200e40688167079e02d411f804307fe07e46ff805d8022010c026824d060a047c3f2863f0cba0c7c35c4039802608fc008846b008600e40b3816b02860bfc02e805f07f20bcc177807b062e29c45e7807905262f540748bd880f7294c759405f80ba00442358013047e00e40b3814305fe014c4e489cb17a6197418f8e8d062e14a42e48eb50d0a2fb202ec01108d6004c11f803902ce050c0b582ff00a6010c11a824d0c7e0c7c0fe81f903c20fe402e838b188e27a461e88131d1a0c5c6248a530e0a1cc202ec013047e00e40af816702d60044235814305fe013402f8225043637cc4c68043049a07e41fc81e103fa18fc11a805300ba1ad46368a13062e3a3452980d511f9017e008846b002608fc01c816701c900e6008831f0cba18fc029801308d600ac01c87e50d6e11d423f81c900e620f43928589003e00342f281c7037a2d5201cc053002211ac02f839500720bec0e8405f802600ac474830b10da263412b805d80220c7c32e863f00a6004c23580430d76134c26a8235001a01547468f690499015600685b50b921dbc4194039872e0acc5298039002e3ca2029c01108d60f3c1e5814280730e5417f823900dd004e008846b063e120c6b5863f1eca160c2b0803e8023014c02e80550f720f2c01c8013117a013c00882fd04660a4c43a88db025a367a029c05500be00e400988bd0022014c00680431cd601ea02aceab002600e445e8011001a36440ea83ed00be0174027805500860b740fe806b04720d0c0f883050d8a1ed43738c8680bf00e400988bd00aa014c008800d00be36440ea808f0566014c01c8013117a017c6c88011001a0754047804f00ba022c6c8806b04720d0c18287b51885023e529808f06820d0c1eb828a811f0a3c144835107ad022e1ab806a80bf00e400988bd00220034021805f00f70fe42aa405f8072004c45e8011001a155400880530f0a0174006803905e637fc226829309e2017a03bc00d1dd5017e3dc8c231842309440a87dd0f3e309a02ec01109ed0166310821280ab004401c8053002603da029c0130072014c02a8dc102ea393408b850301ce0ad402c405580a618dc3f38013007205e40a38db312e6247c6bd40538c6e1f9c00980110072014c0bc8147120e36cc47d8973123e1ca427940538c6e004c008803900aa017423a805301d205446da891e80a7004402a8515055e017423a805303261ea428180590c6e004c008803902a236cc4b9891f0341014e02982af00aa140c02e84750fce00440068cf702a233c4414873880a70154157850300b2017401c801302ea1f9c34f86a30d321a9c0298e0d00862ff45b98cd3145a0e042458c79050a185a029c2af00aa140c02c805d00221a9c35184750072004c0ba805303ca18dc3f38043003a2ff40a88b7307020dd46d98c79193225cc14283f9123e1e1c02f405d802214f407c40598c6e1f9c182885c80ab00e4009898480a7004c00880390c6e014c0a38db312e6247c27b405380a60bbc31b80130022003401c8175057e073c27b891f12da1cbc1198d9080a7004c3f3803900a601140bc8d7a80a718dc0098039123e25cc6d98147008b03746e08af68027016402282ef05ee010c1fe82f30026083c373865d0b7a0f3c008800d0072014c02a80770cf201745298305089a07fa03bc23900ee22a4458869280ef3cd46768c330e0e33ba02ec63f0cba00343b0875d0a2e1a8c07c8f3508063c9c0b7861680ab189c3788ec280a7016402282ef05ee010c1fe82f30026083c37385bd0022003402987690faa13cc31388411e6a0ad462840538fce317402e8d45056a0152022c0590b7a0f3c008800d008a03e479a805309e6152c3b48cb680b300e40218011001a0f3c2de83ff008a03e402780131ea219445058a0d00a61f9c65d86a500b237040f282bb1889014e02180130072011407c8f51002200341e785bd009e19445058a0d007a10f40178333008e1a9401080ab00a604e42b58d7506420c14633405981f20ccc03b40538c7e19740068a0b141a1b04029816316ba026c050805880a700340294077887a22c407640539416283412840458b7a004400683cf141628340098039090e1a8c3538cbb03b60e0c1c68c6716ba04f407a82508027010c02983ff07fa004c32e804501f208e479a88a911621a3a022c011001a16f4022804300a60ffc17982ef011600e403d80768117374462d407b82c6025c6e88b4880ef004400685bd008a010c02983ff05e60bdc177805d07fa004c01c823908a101766e88c5c80a701140b185bd079e00440068039141a282c5ae8053090e028c04e8059915e03d2029c16316ba282c5068cb5194e125c549808f012a022c010857f027203d2022c5bd079e004400680390086370402283ff141a282c02e830518ce014c4218cbb009e043c0104053808601141ff83cf002200342de8053188a004c32e8a0b141a00e402c874f0e961d1435b86b91976185c04c85c30b3a22a202cc5bd00220034021804507fe0f3c65a803900ba0c146338053188a004c32e8dc10fce0b7c02c8cbb0c8209243d486bb0d9a16bc0c9405d802200342de83cf008601141ff8053188a) (ReplayFast.packedGroup 6 0xce28380a8802705ac1c74011802602ac3dd83cb008203e401c8011008600cc6ff83f90166106401a40b38fc6068427e8f40806b010c0558039006637fc1fc8e01002608ac17f87bb079631ac5778a97176e36bc07f823b03ba065a019c013015608ac17f87bb07960c5c05980c90fc606b401a89fd13fe036401940c98166013c00880c301560c5c17f83cb0026010c6ed88b308aa01bc01f823b07fa075c4f98ae70a1a13da059c013015608ac17f87bb07960044015823f009a01546f988db10d60cdc19d8ddb0522051445980f308aa036400b80dd09ee01b42838126815700e400981590156005c027807d1182388c75580f305220aac3da861b0dda1c42055c041002619640088095044a02cc22a8e2d0c3a02ac7a386750ce6207c41184f70c3a0aac0ac840b11ee249429880f30a0e0372055c011002619640208095044a02cc3da80aa81670564451806d005608fc0268865016a03444628167110a01fa055c61b08aa38b4480885a812b056435680f8811f1b6c21f4075900216ac3af40538c7e1be402940418082055400880d1011e120c01584750026010c02e831102be1b3c0e58983032d015632c822b10c9010604783cb00ea0154008847f0906004c021816707fa16ec3dd80411922161c2f2408f8022120c23a8039012a059c0478012812b015401c8011090600ac23a8013012a115471680ab016602e60b5808e81671874637873d090637cc72c40ab8c3a1ed43b7885b11f21c7c01b896508b2109204acd9100220344241802b08ea01cc47a815f0d9e02540e540a185a601ea04ac351032d01d602a8011090600ac23a80e9003e12e425684b5085a01d404a8d9100e623d404ec15f0399025600884b9095a007c02a80e9096a10b403a8ef9096e120c015847f08ea004c0b385bb032a23d45c18b750cd62cca03ac0130f6a010c1e587e300ea16ec1fe8cb880eb004c11583cb01de1dbc021805f00ea01cc11d820103ba0fe43828c2a80eb1ed40a2833f11be388c710405580221d0c0068011090600e40098043012a03440668075079e059c04e87bb00aa0ff428b818f16ba2d8c5af88290fc61de45b0409d812a02d423a8011090603440b3823f010a21fc6e9803900fa004a04dc5f31b0219c422a86c309b1025600680390022120c01584750026066402e808f805637a443f8dd300fb395472c82fb14a6032202ac0390022120c01584750026015404a805d84560f9a02ac00d008606a41fc40538ff61d7201cc01100720f3c068822f07960f1c029805d0b9a0aac75480f3001a1bbc182891b0eda37c404e405380aa004a01cc039047e004c01c805300fa023c1be861b0f6a1bac3b48709109e257a047c0130fce014c3b486eb00fa023c1ca82fb0026014c3b486eb0c361ed415d82b501ce0abc5d682911ce61c2a047c61b0f6a3864473407d8026014c30d87b50dd61da419384fe80a700e400980530136028437b87e700860abc15d805d1d66039c04787bb07f20a3c03e8cc309863302050c09b09ee014c01c87e7002602744b989771bc623ac365816b1da502763f38ebc813713dc02980390fce0ad475e83050dde0ad44b689770e5e23ac6f082770d9603641488167032d01f638c807d19890256006815f02ce3852047c6f705320afc7594079801a153a029c76d09ed00e601c83050026014c02ac7690dd61ed430d8ea080a71a0401cc04f0022030c009803911ce23a44728959119e0a040f98de300a608f42418e6104561964111800b1bc2278402a81471b8101560278f7902be000c37b8ea500aa142c0844055911e37e2029c8e703e6014a01cc01101861f9c02a823d0072370415d839302be120c0574039807201563f38391072a0abc15d82b502be370478340398022030c027823d0071014e0a38dc10073120c05640138026089404a4013811e01e401c804f0022030c02980130fce11ac18f84831ad600343b6806d028a015404d823d015a37042858f7a81370e441ca82bb1cb635ba02ac31f0cba11ac472830b11ba263419d80550f62170204ac0110072030c2358e80811f00442358039114501e60088039018611ac17f82391d0100e6008846b00720bec18282ff047201e4064408b88d603440a14079802218342ff831f0d1d017615a82bb0dee35a201cc011063e19740098039056a0aec07382af08d601741ec868f0bfe0a3c7598529069501760268011063e19740098039056a0aec07382af047e014c3f3846b044a08e410d8df31ba6236c4728d7100ba1a2c3d8833700bf0a440cb405d8bfe189c75982911b3d00e6008805300261f9c11f839111d2378c23580390bee2572029c011079e03440294039809a004418f865d11ce23a44888de312ba086c2f982251e5a189c34740138022004c11f8039016a03441e781670056017c03c808b031e0acc59c8b4103c20172045c07900be004c0158011007203440b383cf016a08fc31f865d063e0c140458c69009a047c3f288190d6e12ec633408b80f20c14008831f0cba18fc009802b007203440b383cf016a08fc235804d00ba0c5c08f81d904721f941ec868f0d6e1e943008475064203740a940799c1a017c009802b002200e40688167079e02d411f846b0086013403f887f10da374c4748079049a18fc32e831f03fa07e40f0808b031e2d044da8e8d1d6a)) (q (ReplayFast.packedGroup 6 0x109c4838db31ba625cc10d877f0d0100560088adf10c203e400a86090c1e006c20386b70d761fdc3f88ebb0d5a09641268f79018606042a98efe825b11ac34741278bbe04760688eea80e301c427380f91af6039c755811d0ad615b428a88931c9a003c6d6818b025a03c418e8bac823b047401c80f900e210d421b800d1af6039c29e88931c9a003c6d68127025a03c475d828b08ba1834229412d9d5600e42158435086e3a743568291052e36fc1128263174a01b422a86de824f00e40738577062a1bfc00881951d6603440aa81d507ea36fa08fc0e7062a1bfc14787a504562cd208ec0f900e2370429e889280e335ec038861f0072039c08f86370a0a1bac3b583a50e1e0a4414586070e02047401584271b6625cc33f8eaa823b039c6e0811d022e062428e411f81f201c47808d7b0c3e00e4706813b00f60a6c17d8291024e183c08f8250824f18fc5258011100636842a68704823f013401586570cba1efc115811e80e335ec01c8df9005601c409d807b1e4e0a6c17d82910c361efc026822b0cb2047e0878221120e23047118e210e2204642fa8426814318fc4338011149501c66bd80f90c6e14143758d85120e36cc4b987f90fca253c07c842f08ca0c7c32e88a90c0a1a3c7b2825910c500e601c80e71dde00e40388df8810f0abc169863719f21082038c0710022046401c8e0d087203e424380871af60b4c12884070a3a2872043c071087203e423a8011023200e430f80870762028431b84211cf2241c0008f6f0cbe3732043c03900e2383417f843904a2021620389f70a02158c2ca403980e2039c23b8085087203e40dc841f029e047c48788870072004411f8119010e0ce475482a3063a0bfc6a88c70807301c4042811f006e248c48388fb11ee039c16587231af6187c087885b0cba00e408c86d3024e1bac3b5870f0a6216e402f41279b4213943b3849b0a6100e616587b90ede103c38987910071047e01584771b12382c21185030213046410380e58022200a042c109010a02dc6ed8ea9005611dc038804d0456196408789071b12361c211833d0bea04640728220821f196402680e71ba6278402a82d308b504260738085016e055407982911bb63aa405a80710c5221340078f271b1218dc375876b120e36cc6e988fb12e61c3c3cd8dcb02ed021603881091bb6043c0388109002204645348db312e6243c4438477010a01c40848011023229a44838dd3125a04ea08cc5030a0a18fc3f98206810b18dc3bf87f907160e24042410f805611dc7938d890c6e1414375876b121e36cc646888712e627041c5877e821301c407382cb0e460c546bd810902ee393402685031dd229a411e803703de248c7b141098b7205cc07c841f126218a43df8f2519dd03fe71c809280e313dc755803d011a03fc03280f908ea0034073841f029e0424038804d021e393408b85170a2a054401886370dd61224483890f0a22198c47d888702320b8411e811f024e1b543698db10d720fa443141278f721f741ed411f8e5207ba08cc00d022b02dc74d410f81fe019407c8071009a00ac23a815f02ee02dc040888103e6362472b407181fe00ac01e806501f206e427b8eab08ea039c087815f0b5e06546b0848902aa017c2238071044a072422b86de821f042407f803d00ca03e40468475001a393428a81510912241c487844711f6221c0878b6b022a2d92087c4f71c9a145c37580e7022e36b401880111d5600340b3819902aa065c4be82670a7e2ddc6df88630f7e1b6408f410981fe019407c84f71d5600f4046800d01ce0b2c16782d3002236243758907121e23ec443810f0232059c0cc8155032e25f4065826716ee36fc3df8108823f188432a411980ca03e407f82cb05a6362448788870056095a08ac49b1381043e015847502be37a207fce0d00ca03e40068251041626b407f8175117a3baa07fc1a7036226e404b899c80cb019401e408d8c3e13da032c01f0a7a00347068eab011a35e44c282510f7a0f245048a0d135612340d881ab140e266403289b0811b13dc30f8eab0a7a02340aa854b005611dc26586eb1b1218dc4838e7511ee374c47d800308161ca45bb845508ae1ec436983d91d5a089411f82ff0435023605b801f001a3c8423b808d08122ac2046c4771e4202dc27b861f1d56007c29e85bd01fe023401880d714b606cc54887bd0335023623b802b01ce397c08c8d890c6e057c4878e75110e023207fc477005614f4073878d1b8e10f46c480311ec2243c449815f110e37a41654035805611dc2be40278a7a00440138109002200d408a8dad01ce084c6df853f05f203cc7598bad07de04dc37f831c804f145c31b8035004e140c07c84750852241c7b784f6806b003400880ff016a14f401a82bf02262024372878d09e213dc6eb8eab1dd60fdc048885f0f3e1f8201ac0e7006a045a084c78d1bad00d60af80f908ea145c31b8503006a151a07fc53d0a8e03e423a80e70a2e18dc281802b0852243c6d9888712e603fc0af8117055e13dc375873f071a3d4a07fc5170c6e03e423a80fd8a0600d6015803481ef0c7c32e846510f903d6281810681db0a9457f40e59182388c79f40d58d761814319863f0fca0ad4282885c819310ac4b140b382be3c42055c31f1d91010e30f803c808318ac0ef4039852201ea01ac6f51bd1) (q (ReplayFast.packedGroup 6 0x22920d6c0e50ebd06ae07287628353056c0908b04834f294c1668e010515039607287f2833f136400f84d48337145c14a41578216057c0b18156833300346e38854815b092c24180c30159065611282390c361964362867083272524036806b08aa089411c8d81129d063e05a80b702a506264018161001a0564028854b01f2060423f819116e62c2c5b58819035e2db41958a66830316f46b085af16d505f600683df1b22073a06cc0d901b628620aec8610c7e00ac040817d016a17f4306860f0c221d8c07d83d702ba143c76e417d8112020411e80b510de01ca0bac00d0f621ed43fa8666823b00340af8161023905be56f89c282a7003448a41498bea1c2a0a2c2930dda2eaa0a1c3df1b2217340e780b51b8505064af8df3181504fe0ac8e98827317ec45041139d56000e00180111b7213dc09c8113027e03741828135062e0ba209ac9f713ea0942089c1390022000c3ba86f1026a044c18285030022036c159802d0a92211c090863f0bea3674469855909b6042c28f80c5017d04d6182850302720044001811305660502089c0e91b8204d40898ddb087204620a0c90f0ab6036c0168549021604840af8ddb0872049a09fc0f90b4e04ee276851e8273000409c89071ba6396209cc003005600443ba86f1000236e409685031cb2230414089330a2e0b6c0088db90a0629a456f87f307d603e43028ddb1dfa0932032c61d09a1000e00184f6800f18742fc40038c6e0c142828001056a376c30e8003120e109c00487d28007376c30e88f70e5e383c20840019bb6004400388d1000223e401b8003002a04e431b83051bc200246c184f68007000447c80370022051c3788775186a18fc3f98db91e961374776851f0019000600888bf08aa1f243138dc5044a001c468813b000a0004001846b04720bfc20585ed0bde088446081f3084a109c23a8c3501f2051c6f0850500c904ee008840d117d0356285896e800f13dc6d980110f92189c6e286d30cba089406a8007028e005206ac0111b6604ec61a801b88ea04aa003c6370a0a36cc6f18421084e11d400383050036035209dc01102731f2431386f10eea1c8461a8dc50c7e1fcc09686d30cba22fc2ee80e903ba39247a58eed08920b6c1638259095e122410980990cf504d63788775025904be21c80f8825b18fc3f9875c823f120c0618d8e821f00440874119809e3de2087c85910aa09a41fb410982be05dc05b8080813b190404e403991f61c343d887b9007103c601584771199039e006878f0a9e140c53f8710810f18dc186407b8cba04b2038c2391cf901be6c586d310a900e632e86d310f9009e6c58239185100567558071002a00e40738e0d08d6009c23e848104a2013c061860f0c02101c77f831500221f0475740278072005403d801f027a01c4073865d063e009c1658315010e01bc2fd85ff0c420e747598297013a36fc5d2824301a609b41d086b8813b36b412381e680df00e418f865d002a11fc23d813d08d61a3c345823110c601bc73b408783060c4a037ce0d080e3d3a013c015007200ac038831f0cba11ac23a8011047e0bfc013868f044a07246f7815f02ce02d40aa85df0399009e038803908d6004445f831f0cba005403d801f027a11d42fd85ff0c4218ac01386b90bba1fc404e806f057e021c4048ba5001a034c392406f8072005403d801f027a01c423580e71d660a3c14b8dbf063a2e94069805100dd027616783c2804f01c431586210c0217fc01c846b002222fc00a831f00f6007c09e80e71c1a0274404824d051e36b4010805111260c7470e8026813b004423580d304b2096c26c806f0bbe24d40b383c916a901ee03884eb09f600e400a8963097211ac073847b08fe03dc6d2831500221f02038c0390212376c6fc803d002a11d40158071085a04d452982d31bfe18fc08789070846140c08c87050ec101c60848df9005600e47168ddb002a11d415e813d0bf617f431784fb09d601c4169807b1bfe03c404e812f023e168423c412f82760bec6ff82d3021237e400a8475007202d406985431b5a079c11e822b1bdd047e0398d5309b1027601c81091bb61efc6fc801508ea039c2b58577062a004408f805d01a2177c04e4109825e00e409c82d31af604ec00a801f0f7e18fc03d80f1027e15c42af84db0fc20424673413f8f7e007c28085630aca160c2c68b2919de2bec0d580d10cee073418e839e827304bc00a801f0072145c78c80111cad04be09c813f09ce1bac3df86370c3a005401c80e708f611fc09783151d7624ec4af8b76827f1bac31b861d0ed614141d281ec825f04e431b86eb0072005400f85470c3a04ba09ec0cd0cf5021e28280868273005400f803909ee35ec0d0850505960bec1f589071ba639542a34135805601c63758637007a1dac2828a7f03d9006e11e821a802b01c416986370596004416782af0072039c706801504a200ac00d81350a0a109c4838db31ba625cc3bf8ed10cba1b8a09ac01b1c1a00e403882cb059e0054128801115be0b4c31b80f9001a10dc21a842b011a3aac27b82ff0dd604d449f88c112b904d616580110cae19642358d8f0d1e034c3158808803701c41658e0d00720b3c00a8251047e013401582d30c6e0afc15780f9044a006c21b84350856023475584f7174a1bac097c0550cb225c200dc6370a0a) (ReplayFast.packedGroup 6 0x1da402b83d110d2257c44088df0876020c10b8336804b0374004809d010e03fc012813f02b206d4049819702ee0f7c02282a9039e032c06785830232084c173863b100a016a0dac13f047200246fd8e7d0c421e5a012c0ff0ed6021c00a86ef0a0a36240128907116206da012c01505261dac37780090c3e19f438787b10f72259c36a86d304ca009207fc087002a189c6c480371246376c21c80ff04723c5c73e40ff8602141407c81b9029e09bc63885a701fe1222043c0150dde11ac0da876b0a0a021c4838037124614c40db80270b76022a0dbc72f11ee0a4c39987db007106d62358861063e013406e80150dde1974004809d0c4e22fc37985c100f61db418087c5044a18dc282802b010e059c483847508fe03a46e98233027a086c3f2823d0d7218ec5d282a701e613b475d4167884e241c6d98dd312e6086c41c873481271dac2db879102b6024c676413592be00dc6c441198012027436b86d1042503fe2b7851c80e3056c57c404580123a22021cdd3181500866058ed91b2d002600a80110086037418280091b82013c03880e5008a03fc08c824f087204d401084410c2207da08cc11903c602c430787ac81ff011400a8043060a002403880e501ba182c027801f0906121c7978611026a2b3c35c809901fe213209ac04f017a04344264045802a010c182800900e20374305804f1b82011400880f90a8e04d40b3813f0562079c0108603036a273412286a7013219ec4d4874c836b010c0048015060a01c4072804f01ba37042a38045026a059c15881e7004228ac308813f01f2182c008823d071a1ae42e989b70db2025c33d874c82cf0c5c00a4127836a2bac6cb40098012005400180450cb2010c01581b700fa23047af8df3128e236c31f80e5060a03741338011024e11d423b86dd0c1a059c0e081591c46233c079829104ee1c3c15787670259070600182930f7e08ac6cd416780222b7c0228015000605542ef80d1038208ac6ca4127808a0054021802b036e01f44628885118207cc467830501ba099c0b384231bd2065c281815f052239341578276808b0054182804300221b4c32e807101ca30d423a80451b1608e4013868d07b21804301846304a212240b385a10ec90116008801500860c1403881db047a30d423a8045016a026412e802b009a09340418dad03c2220444981f30e55011600a83170022010c1828071186a11d4022812702cf00ac0b389411bd1049e008801500860c140388c350906121c07f8134808b004400a8043060a01c40ed8c3501ba000c0aa8197024e08c42cc81c905da0112118c06b00e6358445885670d79072600182310bb21662093c15508ea004424181270d1200ac0af81c883e31d9c49b41c187ba135422a8d80836f18dc2828b67038101c613382b50c6e14140db81c08013010c00a800300e200243b585050a4900260018293060a187c30d85ef0022076c61a823d08ea0024460895d043a026445882251d0100262f688cf03e617c4004842480e30054001861b0c32004403841c180060ad479d4043802a000c0218289002a0ad418281c1048623020e0c1c103e1090e4ac88cf1c1e104401e41c18516004432b81c111a221d4719871f12be25dc14782950486013c11c8b1112c21fb2121cdc10516004436982890c6e0374006801504ce000c1498243023e182c14b87e510aa3d9435c8767014e1e6a14bc2890c6e005415a800d04ce004439b873f0ece140c42f89850f7a00f214ac28b0022005413380030f6224f46c5428f91a236cc14580110512005418280031cda00f46c48225004e30a4146c7b10cf9070600a8289056a0374182826703820a320f8c28b051218dc00a82b5060a099c008895d177217e447c88d103e237847078d8b001600f411086d3044a3a8c1ec428b851218dc00a82b501ba0c1413380030c36196414585f911a207c4146ced504ed0a2e32c80030c360c142c58e548513005418282670006004428b8dc7035a00f403c82af0c3e007c144828b1d06395400283488517004428b8dc7007a01e400f81ab01ca03746e086cd0c7e3cf436086130c2a353a144c01118690a1e2c182e6850b19743698ec48507142429b426d92e2302a134c0370255099e376800284cb16d42dc8ee684c714243bf42618256141c4f3425f88ea30d212dc29f008109660078f4281ab1f9407286eb01a9095e31b82bb0a161cec4b98db3028d090e31b82b5001a1bb400887110e1e1ec43b388550fca1cfc281807880d3100c312406180c201a2120c61b1ed5026e2f6809a8477051c7b641098212061a11ac50707c508ce31b8c8c845f3d7406141b58c3606d2111c33502b1087e015857c81ab18dc06a407d80aa01f2088c1111b1508460b08780841b00a427442099ace030a103c0291d9501ee18f807a8403037445a41ff8ba2092a0fec2ab06c107ee00182a283f31be40a541f78c7615320c6c02d031907c6119800281d71bbc07541ed81ca390a0f4c6370731079e50b840283cb0ae47aa41e38c7e292a0efc00d1bf907767c08002833303940cc41db8cba17720ecc33301f1075e072824083a71fbc26f41d186020cf20e3c90b0005070e0eb8bae8383379400141bf81ca1bf20a5c0e5029506f6072899a837703943ae41b38bca00320d8c0e50eb504e60728138813b0b5404e41af81ca)))) (q (q (ReplayFast.packedGroup 6 0x1bac010850b063e197423584b50972007c42280c910a608e43b585350072048402f4025800e0c7c23580ab01d2007418081e88043001c18f846b009a00a407c896308ea142c31b8427120e23ec012802b001a0474010402b800e187c375876b04c21c3c075812104e10096003802901f2142c31b8427120e1cbc23f847512c60c7c430865d08d6013445f8ebf0b82133c3e280e3032e05840d98021843e02d40cf401d81c235ec0d083a90c0900660278596802b1944220400f805a001a004c6d51111001e0048007030e003c187800f000e00240278f1f017a03042558dc1030e037408b82c3002a007c218874d1f050056007803d000e3704004804f015a009400e800f02ca005437784ab08ea19643db400f800e00246e0818701ba2d3400480071b82013c0568f1f117a16e42558475016a009431b800f120e00dc48c84170945003e00380091b82013c05685050475001e004800705b218fc01080190a2e06b40fc87850f060c3c0ac88930316060c2a5800f00622e8407c80631c7d006601280210cb200240268007005618fc16c80e5002a03740ac80570dda010c00c8477008a0144281851b0a3229a412a890f00a606ec44381091d720e9c2f383e11a160efc32880f30696215a028c00905b206b432984410062043475b4045800e006423b8043002a015c376802102b2009432c8009009a00ac16c80f900b606e40a780450a06146c534846d1ac2241c4878d57074e374c443822507c2042453083ba808b006400380f9029e06e402d804300120b6409c841d08da062c7264019808600840ac813f000e18fc004809d10c238b402c842d085e011428d851900c61ab4039801900a2034c41d806880c7002404e822d1ccd01160218059085e10b402b802102b204fc003863f00120b6404e81390296021c30a8e7f11d9010e02b80430872018c07c404380ae001c00480150dda008409f80dd0c7e0b640728025008a016400f80870a06146c28c804315be078c1db860d0c1e18443368653087e00c406686c708d2160c26a40878c7e06b40a581ed0c1a1c140f14059804201140038057004a186c00a86ed02b2037407c80590a06146402183eb120e23ec0f8800900420f8456f80f908fe001c16c80e500a6215c04887d108f1016607c8475027a008409f80070c7e002416c80e5013a06b409c814b0386183402c8adf0efa241435c4059800e18fc00482d9029618340d687670042011402b80150dda04fc026802b004a16ec3828f3f0db6257c4b3827314aa04c40448083034614e202bc0210989010e3b780588043001c31f800905b2009400a80210a2e0f340d681d70f761d9c376861b0526050438540218086009400a80211bb5010e003863f00120b640128015024e1bc40de814b0f76140c28d805701f2010c20f814f09123ddc3ef844719a1015e0038015004a049c00486f10cda1ddc31f82d9037a1eec06e8301087e00c4605822b04021c746f983d11ead010e012801501f2010c1f54007804a002400a86ef010e003431b808d02b213dc74e86590c360a4401e800712ca015c387408d810e00f4012861d0c6e005437780250cb209b2043c0150dde009401586370a0a109c48385111ede0ada02cc5bb1e7e3c2429840438086241a02bc767048101166c8800902ee0f7c022834d039d0096004809d002a009416c863f1d26015c06e8059001a2c0428b83cd061e066c2de80b7035a04e40fc889303061e143c1803103d6035c180826f1511016606e8009004a0b644b4805901ba015c004802505b20054043843902e622c40aa819702ee080412c8dcf1a162c441078598810f016402b80f90c52018e20f850100b7159c2b7848880b3015c012863f00120b6432e81bd1e3a376c2db82010872056c5108a1f1155015e012800915ea3a4c04e8057047204fc0ac807b11da18ac310813d0425015e02b846b004a002457a847b08fe0c7c749863f05b2197404e801506020a4c02c896301ee22a427d883d085a10bc27584b9046e084c6d2857700a61e9403482f513b5016602b802508d6002457a831f1d2618fc32e809d002a007c33e813d0f621ee41ec868b046e17fc3108f730425015e012800915ea3a4c04e86270de203a403d866d027a08dc3bd87770425009600480dd004a061c6e0824b009e182c05684ab1e3e0a1406088bd0b7a056c1058251137a045c4d782c3033a06944d98a0b08020562012c0150dde00240268025001a18dc01580571b1211dc483890f0e5e221c084811505c2016402d81591d3a0a4401e861f1c2203c410c800504f5016e02c8057004a36244878887009a003400484770056042408a82e1047a241c47d872f002a1bbc180829304ee0abc726853d0012005401e80f90c3e06e40a7814504de1b541e24059804a13da02bc025001a002404e831f08d603240cf80d3019a015c11c813f00f618ac02c4057804a13dc18f846b01921974004801500ae007c02d86d5076e0a34345405b802a13dc06485c90cf9015e00a8301004a13dc18f800d08d603240cf80cd01a2034c05a808d0012027407c847500ae1b5402d862b0c42084c3c783e50121016e01280c9011a0c7c006846b033e02d406884f7002a0c0407c847500ae0a4c01586370dde197403d868b046e018c3d88e9d01ce0ab202bc015052600ac02686ef0b92) (ReplayFast.packedGroup 6 0xb40f98e230292109a01ac0070032036c0b680070026074400c86f10a0e00d401d80410eea09541018ddb1e5636da020c007002618fc0f281b10a92048445e84db10e23d2c28f4035804a376c01a804f0496151c241860503b2023a01ac0070026376c28386f101b6074400c8c0b11820a040f9858f07d6055406880f9006a1dd438e88b308aa1b3a01dc019181623044ac853a806b004c003801918162304140802901b618fc0f281b104ea00d4281829102aa034408581970d9e057c25f81cc807321d44af8d96806b001c09081008037004c00381bb03620abc07a40198026006472b8007004a004c00c803d001a036c47f801b0496077c70481db1b3216f400f8cf119da288450f880b0cfa3a3200dc013000e036c00c803d11fe003402684f705261bb44ad861f11a221d4436895f003611dc1038bab0409006e0038013009a1974016831f15ea047413982d08033004c00c801b1b4219746ff8035049624bc0ed86d10e0900d60098007004a006400d8f27034e0a4431f81bf0a06187c6d087670062241c01b88fb12461c4c29a85310f621ee409085b50da63b9a00dc01305820066009800701b60c0400c82930dda09ec4688db3006a006c7044035800e0064149830101b61bb413d88d11b6600c611a80068033004c0038e4f1e3a00c41258e09015a076c00c80e90b6e04840384031800e004c6ed85070cba189c1808031006a03e40dc841b029e0f4c7464035804a004c31f86f101d209541bd81f70376110c1d183b5021a011c17240318026013432e807b063e2bd4112827307d6368c10d402b804a19d433987b11dc100960728013800e004c016850b0c6e109c4838f6f00560094089402b800e0094016850b0c6e109c4868907002619647b7802a804b001c016850b0c6e109c01289071ede004a012c007005a142c31b8427120e1cbc01281c71c020aec487855b03f6065c0b1803102090096003802d0a1618dc213890700263dbc003802d0a1618dc213890f0ab6241c6e9872f002635f426780251c0206840cb83090016041c018c12109ed0096003802d0a1618dc21389070e5e0092015c909056e2122012c0db0dde38c2010c48f0ce100760a681968027001c00e801105760004375865d0da600b42858637084e095c483890f1b661d9c3b5872f11d625cc0068d9d01aa3834700806f01220bfc1e38013023e008401e801f0f7a1adc30288bd00ee18246a74021800e007415d802d0a1618dc213890f11d6000437582570ed6003400887671b6625cc06a806f05fe1b4c04883c7002603e403c848709ce149a009c007047e004a00ec0070042007401580250a16051c01b89231b6625cc48184830062003412582850c76190430486d50da6241c39786eb009e00d43b38dfb0122212c1f483e5005e2e9410980410e4e096a01ac007009e182436a824b028e36cc4b9850b01d61cec6ba82af005e028c45b88628063001c125876b04c6238c157817b03dd00ae00e80210c66092c1424025800e376c00e87c90042051c483890f0e5e156c26784f7005603a421c846b1b2600fc012812110f500ae003850b1afa0f546278ce7186200ac48481a1065a0e6c647402b800e21ec0f4812105f60c940fe402581c235ec0d083a907560e6c057834d023500760038021004a007437587690056142c0a38255006e248c018800d03be16f429e8d348063001c01688e309dd00ae00384830a160c7c0b4863702e100760128ddb1e36001c010802501d20c7c0b48179003900960038021004a1da42a3802b0a1600340ef85bd19da14fc670402b800e142c3b4879107aa3392012c00701f200842a38487028e241c39784cf004a24247008d7b034213f40cb839b05ce16f41e88c908043001c0268021005600d436986d50062051c23b890f110e081c01c850b1b92003412a80908073001c0a38037124614243b5825508720f544588d371a1a12642984031800e00d401586eb0042013407c862908ea187c01880391c0200ec25382068077001c00686d50da6013401481551b923b9405f81d50ece017c05a89788073001c07c8475006a00ac3758021009a036c15c8039040e2204467895b007609f40ac82391b160a445de4039800e00c400680f908ea00d405f818c8063001c01586290c3e03e423a80350dd6008402685090ed600c470080070072238c5d882068073001c30f802902aa065c148870f12be25944b38a550e3e04c442d85310b6a126c1088080806300d4015803105220a4c0ac82391d3d00d6003802b00420134021803902c202dc2858637006900e601c803d026a1ca2021c0070ed203aa01cc0070ed216dc3c880390352001c70085090ed21bac0cb8eab05221ee43868f091ba900e600385b70a121da406d8039041a22541414039800e14240aa8039116203bc6ea819712460a443d94039800e14243b4861f1baa00c4491829311e221d411c8bc10aa100c600386eb0fd100ae6ed80211e36001c026802901f211d42858637084e241c487872f110e133c012820704d5009600386ef01b635f4267827d05f60c040ac82390faa0d92010c007009a00a4235831f0042142c01286eb0c6e109c483890f006e221c491802b0062003406484d50c3e0824708823d042e0864094876902cd00c6003846b0ed614c429a85b50242034426a402b800e)) (q (ReplayFast.packedGroup 6 0xbec1578455042a01cc05983be805f005c097802b88ea00ac0174031998e005a017c007000611d400b804d02b2009c10385a1125600c405a802f1ac2053c02d846d00d900be0038017009a002c23a8027040e00bc2eb801f08ae254c012800300260f7c0ac8cd31646119c6454031800e00940018013002e01340058475004e081c1ef85b5144a03640148083010208f40af8db107820abc17d80311bb61bb413e88d11b660102018c00708ea115c2518269123100be00b85a1050d002e009865d00160dec11e802f006a22040f98030806b001c00b802908ee379a017c0250026001c001865d00160dec12381f701f23a4c0ac801702be05841ef81cb008e03b4221801c801711d40158003000e004c23a8239009a056401385b50b4200bc05a806b00e6141c72784551162002c67f402f800e00940098003002e013410383df004e3a4c32e863f047205640148083010208f4139815f050a36c436881cb05ce0b5c06587d701da0d9a015c88103e60102013c0070006005c01482070285005e0018007002e004401380211d56008e37680668043000c08940199bbe01f200bc019002e00f400f8437086a152c29e8003002606bc02481ab0386028200bc0070006004c00b8019007a03e423a85b30b92187c08e8a250dda01340148021016a03340698081110207cc71181510e121d9c0d681af00920b5c0e186690425008600380250026000c00b8019007a056407c84750046196451280290c3e1bb4164847f004216cc2e4811d001a01340158151120e243c4a48193110e026c0c4822502b900ae00980070006005c00c815901f211fc01085b30b9204740178ef900e60644015835b16e100be00380030026005c00c803d08ea16cc2e4861f023a2894376804d00521154258840b11f21c7c52a896501121c241398767035500ae00183068047000c00988610ffa11ac57a8b1108fe3a9a010c00302b203440a940198026000c0038a25002e1bb406c80290a0e00640b0858f113623c46d989230062004c0038003004a048406c8535015200843b385b502dd00660098003000e00942838a25002e1bb4026815901b200a41ef808b01a200646ca83dd0c3619640e582910ede057c385803b12be2204478887504a624ec081810b04f6008c31c863502460abc17d83bd0af608f4114822700fe02ec44881f4802f13dc0098003000e0094155801902c2013431f815901b200a428381210b1e226c6f18db3106e0fac0798017012a02a411285bb15be11ba00cc00302b20f7c0688019032e173407c84af0d9d008600381210ede16ec79f8f090a710066001815907be065c06881d5097e1b3a005c0030ece1dbc6fd4003805600f40038025003200d417f8043045600ac2018003005a141c32c8039009e35d401780211cc20884005804504aa110401f8651113618146d98475084501160038025008600d4115865900320bfc010821d0056100c001804b0f7e013c6ba80f90af22a7467e80a3071a2dc2010c0070072010c32c8507005a012c30d87bf045623046f981f3128e108c01087ce807f001c009863f0006294c0d889d50032004409682af0056100c01a804f1aea141c0168e01020e042c090815f017e05540cb803f117a031407d84eb04fe11840304039802600940018e0114a600ac00c80350c7e004456f84830a8e031c05886b7085e10b4124866110f236fc18e813701e5005607c860503b2005201ac00700860064014816b008a00d2001c007008600640ee8039000500d6015803d000e00640088adf02d600a40218659045608fc02a804d00ba23044628df308ea07cc4938885128e01fc05a8507084e17b402587bf0cea115401a84d4809700ac6ed4043800e0094009802b0c7e006400888731e4e11d40ee88d11b6600f4020c12b000d00ae00980190022010430e822b05fe012c0068dc70086115c32c8db70055010e009804b001a006402182ff008218740088adf090606646b687b11ef9012e009800700320bfc02080110096115c7bf8003034236e46d7813a8097001c00980250032010c17f8041045618fc0088adf0906151c05886b71cc2013c061860f118237cc46788db03ba37fc6ba802f087e19943be86ad1d020554111865b0f62043a021c00700820064014816b008a004c0038043001a006401480410c3a004456f81990f621964115823f00aa01344628df3110a251c117867508aa067a021c007003205ac01480410086011623b805c8087001c012801902d600a4020801115be017423a80f90c0a3bf47b3824c80830094009863f003200440ed86d310e6010404c809f014a09140538487090a010c0068dc7033202443e087cd01c601dc2f383f705de04b2021c013004a001c00c80110c7e21cc020801f03b6029404f847505fe00040958085120e35d439781dc8083009400380130032004431f887308ea0bfc014816b1bd2220443f88cf1ba607744ae8a530be6010407e8f3c8083004c0128007003205ac008863f10e611d40148de911020bfc43f8dd312ba17cc0f98846806b16d409285de8033004c01a8e57000e036c01a8523003100d6009802503a2006411586590c7e00d41668da1034e06fc6bd87670522140c30d87bf0076230446f894b03fe088411183370f9e19c4025804d078e1154361806d1b62025c302403b800e) (q (ReplayFast.packedGroup 5 0x2400280070002141c01681d301b60c14005854911a604842ac8d9107e6042c0af8e268017001c00281c500420012004c011000b005401e80250002092c00c804f000a007c30281d91ca5001600080130496006400a800d000a002c2de8dc70002009400183e101f212142438009002a003442c87c31741002e0018013000203e4242824b0032002c22b8015002e05d40068cef0d92332a00bc4f7002b000c0008013000e002c06c8009009e00b4283863f0496006400a8475090e12140208907121e00dc47b855b1246006c099801d0242005c471401d800600040ac83df1d99006e001800100c900660018001004a228c24185470982181200bc7670035005601280010029002e001800100261ff4004800b009e2c442318e09090e2e82005c0030002013c0ac8239162201ac5698455116202d445e85b9087203e423a830300810026000800301be0612002cdfd0003005c23b80070006004c00080b90011000601280030026002400880011b8e00340374001800e002411f8017001602dc000804d0a4100060098001000a0064004400b8006001c00080050012376c0118ea8800b000c00480110472362c3f6400180260024000803111f237cc03e40018026000c003800903a605ac00880290002097c30f8de9110225641408411000a3bca004c0250006004c00b804d0012003400583e11b8e37ec04888590cb21b0c00e802710fe25241b68110803b11dc00b400b801200f400b84770006005c00e85bd00160564004818f001a01340138ae90b9d007600180250026005c00584570d8a18fc004815902fa054c067801d01f23d4430286b7076a18340a58545037500760018159002e00240c7800d009a11d40138a550949002e001802502b2005c004818f001a002c2de801d01f211cc23b8ab0803b000c00b800b0b7a0564004818f001a013423a802714aa246400e898916210076003801f02c200340c080168017004c01280031d26197411c800902b20f7c0be81530196002c1bd81f7048e0ebc076835e8017000c004817d02fe005c2448d610825002600180070026005c00485b902c2048406c802900650026001800700262894005802f1bb61bb400b802b09c603e406c892b003a0a44283847700820954483872f04f609e417d82af03ca002403a81328017004c001802b01f2002c512802f0072007401a8291055622043b787b50dda186c4a14039804a001c00b85b701f2048405b847302b6297a01ac0070026000c012802f0016005c362802b01f219640268a2501b2056401483df003a0a44155876f0f6a1bb430d870b12be259443a894d04f609e43378671032a) (ReplayFast.packedGroup 2 0x80031d550006001800d000e001400c800f0022005400b80010026002406d800b11a2234c38f855902ae140c01e81ab00f2102c00f845703c50066003800303a6001200bc2e30001005600880130012371a006c00d0023000c0088eaa800300240098001000630d40ed809f0132056471240118006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok530012 : (runProg 6 (evenMask 217) (s530012,get4 s530012 0) p530012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  intro h6 h10 h21 h35 h36 h55 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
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
  have u70 := (R Z5873 u6 6)
  have u74 := (R Z5875 u10 10)
  have u119 := (R Z5887 u55 55)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s530012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u119 Z3254 119),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1013 84),(R Z4514 u36 36),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1658,Z5483,Z1658,Z1658⟩,(R u113 Z2509 113)⟩,⟨⟨Z322,Z3385,Z322,Z322⟩,⟨Z1268,Z4821,Z1268,Z1268⟩,⟨Z2012,Z5698,Z2012,Z2012⟩,Z2776⟩,⟨⟨Z533,Z3639,Z533,Z533⟩,⟨(R u21 Z1452 21),(R Z5044 u76 76),(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u106 Z2183 106),Z5791,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u113 Z2939 113)⟩,⟨⟨Z761,Z3868,Z761,Z761⟩,⟨Z1567,Z5300,Z1567,Z1567⟩,(R u45 Z2339 45),Z3085⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3276,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 (R Z1048 u17 17) 21),(R Z4572 u36 36),(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5516,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u113 Z2549 113)⟩,⟨⟨Z343,Z3432,Z343,Z343⟩,⟨Z1323,(R Z4866 u36 36),Z1323,Z1323⟩,⟨(R Z2051 u36 36),Z5722,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u119 Z2820 119)⟩,⟨⟨Z572,Z3716,Z572,Z572⟩,⟨(R Z1499 u85 85),Z5147,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2238,Z5828,Z2238,Z2238⟩,Z2994⟩,⟨⟨Z780,Z4030,Z780,Z780⟩,⟨Z1583,Z5329,Z1583,Z1583⟩,(R u109 Z2410 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3297,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1154 u55 55),Z4648,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R Z1869 u99 99),Z5595,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R u70 Z382 70),Z3521,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1371,Z4895,Z1371,Z1371⟩,⟨Z2068,Z5750,Z2068,Z2068⟩,(R u119 Z2839 119)⟩,⟨⟨(R u109 Z664 109),Z3771,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1527,Z5236,Z1527,Z1527⟩,⟨Z2273,Z5865,Z2273,Z2273⟩,Z3026⟩,⟨⟨Z812,Z4270,Z812,Z812⟩,⟨Z1603,(R Z5380 u36 36),Z1603,Z1603⟩,Z2457,Z3186⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3317,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u84 Z1219 84),(R Z4750 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u70 Z1957 70),Z5646,(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3604,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1391,(R Z4967 u76 76),Z1391,Z1391⟩,⟨(R u109 Z2121 109),(R Z5774 u36 36),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u119 Z2876 119)⟩,⟨⟨Z729,Z3843,Z729,Z729⟩,⟨Z1549,Z5265,Z1549,Z1549⟩,⟨(R u109 Z2315 109),Z5886,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3049⟩,⟨⟨(R u84 Z967 84),Z4386,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1636,Z5452,Z1636,Z1636⟩,Z2482,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3264,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1017 84),Z4524,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,(R u113 Z2513 113)⟩,⟨⟨Z326,Z3392,Z326,Z326⟩,⟨Z1283,Z4844,Z1283,Z1283⟩,⟨(R Z2025 u99 99),Z5706,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2780⟩,⟨⟨Z537,Z3645,Z537,Z537⟩,⟨Z1474,(R Z5050 u76 76),Z1474,Z1474⟩,⟨Z2199,Z5802,Z2199,Z2199⟩,(R Z2967 u42 42)⟩,⟨⟨Z768,Z3885,Z768,Z768⟩,⟨Z1571,Z5306,Z1571,Z1571⟩,(R u109 Z2359 109),Z3092⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3281,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1083 21),(R Z4584 u36 36),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5523,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u113 Z2554 113)⟩,⟨⟨Z347,Z3443,Z347,Z347⟩,⟨(R u74 Z1331 74),Z4871,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2055 u36 36),Z5728,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u119 Z2827 119)⟩,⟨⟨(R Z589 u10 10),Z3729,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1511,(R Z5155 u36 36),Z1511,Z1511⟩,⟨Z2242,Z5832,Z2242,Z2242⟩,Z3006⟩,⟨⟨Z788,(R Z4074 u76 76),Z788,Z788⟩,⟨Z1590,(R Z5363 u36 36),Z1590,Z1590⟩,(R u109 Z2420 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3304,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R u119 Z1174 119),Z4698,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u109 Z1905 109),Z5605,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2667 84)⟩,⟨⟨Z389,Z3536,Z389,Z389⟩,⟨Z1378,Z4899,Z1378,Z1378⟩,⟨Z2073,(R Z5755 u36 36),Z2073,Z2073⟩,(R Z2861 u55 55)⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z3811,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1531,Z5242,Z1531,Z1531⟩,⟨(R u106 Z2280 106),Z5869,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3031⟩,⟨⟨Z823,Z4326,Z823,Z823⟩,⟨Z1609,Z5413,Z1609,Z1609⟩,Z2467,Z3195⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3322,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u84 Z1226 84),Z4775,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u70 Z1965 70),Z5659,(R u70 Z1965 70),(R u70 Z1965 70)⟩,Z2749⟩,⟨⟨(R u65 Z449 65),Z3610,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1412 20),(R Z4994 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u106 Z2170 106),(R Z5778 u36 36),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2893⟩,⟨⟨Z735,Z3849,Z735,Z735⟩,⟨Z1553,(R Z5271 u36 36),Z1553,Z1553⟩,(R u109 Z2319 109),Z3053⟩,⟨⟨(R u20 Z993 20),Z4428,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1641,Z5460,Z1641,Z1641⟩,Z2486,(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3268,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1021 84),Z4548,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z5501,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u113 Z2517 113)⟩,⟨⟨Z332,Z3397,Z332,Z332⟩,⟨Z1288,Z4851,Z1288,Z1288⟩,⟨Z2034,(R Z5712 u36 36),Z2034,Z2034⟩,Z2784⟩,⟨⟨Z556,Z3672,Z556,Z556⟩,⟨Z1480,Z5077,Z1480,Z1480⟩,⟨Z2219,Z5808,Z2219,Z2219⟩,(R Z2971 u42 42)⟩,⟨⟨Z772,Z3890,Z772,Z772⟩,⟨Z1575,Z5311,Z1575,Z1575⟩,(R u109 Z2363 109),Z3099⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3286,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1118 70),Z4602,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z1858,(R Z5545 u36 36),Z1858,Z1858⟩,Z2574⟩,⟨⟨Z351,Z3455,Z351,Z351⟩,⟨Z1344,Z4878,Z1344,Z1344⟩,⟨Z2059,Z5738,Z2059,Z2059⟩,(R u119 Z2831 119)⟩,⟨⟨(R u45 Z628 45),Z3760,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,Z5197,Z1518,Z1518⟩,⟨(R (R Z2263 u36 36) u42 42),Z5836,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3018⟩,⟨⟨Z795,Z4148,Z795,Z795⟩,⟨Z1594,Z5368,Z1594,Z1594⟩,(R u109 Z2424 109),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3309,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u20 Z1188 20),(R Z4734 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u109 Z1917 109),(R Z5612 u36 36),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u70 Z394 70),Z3559,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1382,(R Z4915 u76 76),Z1382,Z1382⟩,⟨Z2078,(R Z5759 u36 36),Z2078,Z2078⟩,(R u119 Z2867 119)⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z3817,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1537,Z5254,Z1537,Z1537⟩,⟨(R u45 Z2297 45),Z5876,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3035⟩,⟨⟨Z827,Z4338,Z827,Z827⟩,⟨Z1622,Z5438,Z1622,Z1622⟩,Z2473,Z3200⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3328,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1236,Z4801,Z1236,Z1236⟩,⟨(R u70 Z1970 70),(R Z5666 u36 36),(R u70 Z1970 70),(R u70 Z1970 70)⟩,Z2756⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3615,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u84 Z1429 84),(R Z5011 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z5782 u36 36),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z752,Z3854,Z752,Z752⟩,⟨Z1559,(R Z5275 u36 36),Z1559,Z1559⟩,(R u109 Z2323 109),Z3077⟩,⟨⟨(R u20 Z1002 20),Z4470,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1646,(R Z5464 u36 36),Z1646,Z1646⟩,(R u49 Z2492 49),(R u119 Z3239 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3272,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1038 21),(R Z4558 u36 36),(R u21 Z1038 21),(R u21 Z1038 21)⟩,⟨(R u106 Z1752 106),Z5505,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2522⟩,⟨⟨Z336,Z3425,Z336,Z336⟩,⟨Z1318,Z4858,Z1318,Z1318⟩,⟨Z2044,(R Z5716 u36 36),Z2044,Z2044⟩,(R u119 Z2816 119)⟩,⟨⟨(R Z560 u76 76),Z3689,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1495 u85 85),Z5129,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2231,Z5815,Z2231,Z2231⟩,Z2985⟩,⟨⟨Z776,Z4008,Z776,Z776⟩,⟨Z1579,Z5319,Z1579,Z1579⟩,(R u45 Z2384 45),Z3103⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3292,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u70 Z1122 70),Z4634,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨(R Z1865 u99 99),Z5577,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u49 (R u35 Z2591 35) 49)⟩,⟨⟨Z378,Z3512,Z378,Z378⟩,⟨Z1357,Z4882,Z1357,Z1357⟩,⟨Z2063,Z5745,Z2063,Z2063⟩,(R u119 Z2835 119)⟩,⟨⟨(R u109 Z657 109),Z3764,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1523,Z5211,Z1523,Z1523⟩,⟨(R (R Z2268 u36 36) u42 42),Z5860,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3022⟩,⟨⟨Z805,(R Z4216 u36 36),Z805,Z805⟩,⟨Z1599,Z5372,Z1599,Z1599⟩,Z2453,Z3171⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3313,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z1209 84),(R (R Z4741 u36 36) u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1946 u6 6),Z5640,(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z406,Z3568,Z406,Z406⟩,⟨Z1386,(R Z4941 u76 76),Z1386,Z1386⟩,⟨Z2082,(R Z5764 u36 36),Z2082,Z2082⟩,(R u119 Z2871 119)⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z3829,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1542,Z5260,Z1542,Z1542⟩,⟨(R u45 Z2305 45),Z5881,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3044⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1630,Z5446,Z1630,Z1630⟩,Z2478,Z3205⟩⟩,⟨⟨⟨Z309,Z3337,Z309,Z309⟩,⟨(R Z1259 u17 17),Z4810,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2001 u55 55),(R Z5671 u36 36),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2771⟩,⟨⟨Z518,Z3632,Z518,Z518⟩,⟨(R Z1443 u76 76),(R (R Z5016 u36 36) u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u106 Z2179 106),(R Z5786 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u113 Z2930 113)⟩,⟨⟨Z757,Z3860,Z757,Z757⟩,⟨Z1563,Z5286,Z1563,Z1563⟩,(R u109 Z2328 109),Z3081⟩,⟨⟨(R u84 Z1009 84),Z4494,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1654,(R Z5469 u36 36),Z1654,Z1654⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u119 Z3246 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u119 Z3255 119),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1014 84),(R Z4516 u36 36),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5484,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2510 113)⟩,⟨⟨Z323,Z3386,Z323,Z323⟩,⟨Z1273,Z4838,Z1273,Z1273⟩,⟨(R u119 Z2013 119),Z5699,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2777⟩,⟨⟨Z534,Z3641,Z534,Z534⟩,⟨(R u21 Z1455 21),(R Z5047 u76 76),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2189,Z5792,Z2189,Z2189⟩,Z2942⟩,⟨⟨Z762,Z3875,Z762,Z762⟩,⟨Z1568,Z5303,Z1568,Z1568⟩,(R u109 (R u106 Z2356 106) 109),Z3086⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R Z1049 u17 17) 21),(R Z4576 u36 36),(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5518,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u113 Z2550 113)⟩,⟨⟨Z344,Z3433,Z344,Z344⟩,⟨(R u74 Z1324 74),(R Z4867 u36 36),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2052 u36 36),Z5723,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u119 Z2821 119)⟩,⟨⟨Z575,Z3725,Z575,Z575⟩,⟨Z1500,(R Z5148 u36 36),Z1500,Z1500⟩,⟨(R Z2239 u99 99),Z5829,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2999⟩,⟨⟨Z782,Z4032,Z782,Z782⟩,⟨Z1584,Z5341,Z1584,Z1584⟩,(R u109 Z2411 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3300,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u119 Z1164 119),Z4674,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z1870,Z5596,Z1870,Z1870⟩,(R u20 Z2646 20)⟩,⟨⟨(R u70 Z383 70),Z3522,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1373,Z4896,Z1373,Z1373⟩,⟨Z2069,Z5751,Z2069,Z2069⟩,Z2840⟩,⟨⟨Z665,Z3773,Z665,Z665⟩,⟨Z1528,Z5238,Z1528,Z1528⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,Z3028⟩,⟨⟨Z813,Z4272,Z813,Z813⟩,⟨Z1604,Z5408,Z1604,Z1604⟩,Z2460,Z3188⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3318,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u84 Z1220 84),Z4769,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u70 Z1960 70),(R Z5653 u36 36),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3606,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1392,(R Z4974 u76 76),Z1392,Z1392⟩,⟨(R u109 Z2122 109),(R Z5775 u36 36),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2880⟩,⟨⟨Z730,Z3845,Z730,Z730⟩,⟨Z1550,Z5266,Z1550,Z1550⟩,⟨(R u109 Z2316 109),Z5888,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3050⟩,⟨⟨(R u84 Z968 84),Z4390,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1638,Z5453,Z1638,Z1638⟩,Z2483,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3265,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1018 84),Z4534,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u42 42),Z5497,(R (R (R Z1733 u33 33) u36 36) u42 42),(R (R (R Z1733 u33 33) u36 36) u42 42)⟩,(R u113 Z2514 113)⟩,⟨⟨Z328,Z3393,Z328,Z328⟩,⟨Z1285,Z4845,Z1285,Z1285⟩,⟨Z2030,(R Z5708 u36 36),Z2030,Z2030⟩,Z2781⟩,⟨⟨Z538,Z3647,Z538,Z538⟩,⟨Z1476,(R Z5063 u36 36),Z1476,Z1476⟩,⟨(R u35 Z2209 35),Z5803,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z2968⟩,⟨⟨Z769,Z3886,Z769,Z769⟩,⟨Z1572,Z5307,Z1572,Z1572⟩,(R u109 (R u106 Z2360 106) 109),Z3094⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3282,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u21 Z1085 21),(R Z4586 u36 36),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1855,Z5539,Z1855,Z1855⟩,(R u113 Z2555 113)⟩,⟨⟨Z348,Z3451,Z348,Z348⟩,⟨(R u74 Z1333 74),Z4872,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R Z2056 u36 36),Z5729,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u119 Z2828 119)⟩,⟨⟨Z590,Z3730,Z590,Z590⟩,⟨Z1512,Z5164,Z1512,Z1512⟩,⟨Z2249,Z5833,Z2249,Z2249⟩,Z3008⟩,⟨⟨Z790,(R Z4080 u76 76),Z790,Z790⟩,⟨Z1591,Z5364,Z1591,Z1591⟩,(R u109 Z2421 109),(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z194,Z3306,Z194,Z194⟩,⟨(R u119 Z1175 119),Z4700,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨(R u109 Z1906 109),Z5606,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u70 Z390 70),Z3553,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1379,Z4900,Z1379,Z1379⟩,⟨Z2074,(R Z5756 u36 36),Z2074,Z2074⟩,(R Z2862 u55 55)⟩,⟨⟨(R (R Z696 u6 6) u10 10),Z3813,(R (R Z696 u6 6) u10 10),(R (R Z696 u6 6) u10 10)⟩,⟨Z1533,Z5243,Z1533,Z1533⟩,⟨(R u106 Z2282 106),Z5870,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3032⟩,⟨⟨(R Z824 u76 76),Z4328,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1610,Z5415,Z1610,Z1610⟩,Z2468,Z3197⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3323,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u84 Z1227 84),Z4779,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u70 Z1966 70),Z5661,(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2750⟩,⟨⟨(R u65 Z452 65),Z3612,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1414 20),(R Z5000 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5779 u36 36),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u49 Z2895 49)⟩,⟨⟨Z741,Z3850,Z741,Z741⟩,⟨Z1554,(R Z5272 u36 36),Z1554,Z1554⟩,(R u109 Z2320 109),Z3055⟩,⟨⟨(R u20 Z998 20),(R Z4430 u36 36),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1642,Z5461,Z1642,Z1642⟩,Z2487,(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3269,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),Z4552,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5502,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2518 113)⟩,⟨⟨Z333,Z3399,Z333,Z333⟩,⟨Z1295,Z4854,Z1295,Z1295⟩,⟨Z2038,(R Z5713 u36 36),Z2038,Z2038⟩,Z2785⟩,⟨⟨Z557,Z3675,Z557,Z557⟩,⟨Z1485,Z5090,Z1485,Z1485⟩,⟨Z2221,Z5811,Z2221,Z2221⟩,(R Z2972 u42 42)⟩,⟨⟨Z773,(R Z3974 u76 76),Z773,Z773⟩,⟨Z1576,Z5315,Z1576,Z1576⟩,(R u109 Z2364 109),Z3100⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3287,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1119 70),Z4626,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z1859,(R Z5546 u36 36),Z1859,Z1859⟩,Z2575⟩,⟨⟨Z352,Z3456,Z352,Z352⟩,⟨Z1353,Z4879,Z1353,Z1353⟩,⟨Z2060,Z5741,Z2060,Z2060⟩,(R u119 Z2832 119)⟩,⟨⟨Z639,Z3761,Z639,Z639⟩,⟨Z1519,Z5203,Z1519,Z1519⟩,⟨(R (R Z2264 u36 36) u42 42),Z5837,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3019⟩,⟨⟨Z796,Z4170,Z796,Z796⟩,⟨Z1595,Z5369,Z1595,Z1595⟩,Z2433,Z3163⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3310,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u20 Z1189 20),(R Z4736 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1920,Z5627,Z1920,Z1920⟩,(R u84 Z2674 84)⟩,⟨⟨(R u70 Z395 70),Z3560,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1383,(R Z4919 u76 76),Z1383,Z1383⟩,⟨Z2079,(R Z5760 u36 36),Z2079,Z2079⟩,(R u119 Z2868 119)⟩,⟨⟨(R u70 Z705 70),Z3823,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1538,Z5255,Z1538,Z1538⟩,⟨(R u45 Z2298 45),Z5877,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3037⟩,⟨⟨(R Z828 u76 76),Z4340,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1627,Z5443,Z1627,Z1627⟩,Z2474,Z3201⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3331,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1241,Z4802,Z1241,Z1241⟩,⟨Z1971,(R Z5667 u36 36),Z1971,Z1971⟩,Z2757⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z3618,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨(R u84 Z1431 84),(R (R Z5012 u36 36) u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 Z2176 106),(R Z5783 u36 36),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u113 Z2924 113)⟩,⟨⟨Z753,Z3855,Z753,Z753⟩,⟨Z1560,(R Z5276 u36 36),Z1560,Z1560⟩,(R u109 Z2325 109),Z3078⟩,⟨⟨(R u20 Z1003 20),Z4472,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1648,(R Z5465 u36 36),Z1648,Z1648⟩,(R u49 Z2495 49),(R u119 Z3242 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3273,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1044 u17 17) 21),(R Z4560 u36 36),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u106 Z1755 106),Z5506,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2527 49)⟩,⟨⟨Z340,Z3427,Z340,Z340⟩,⟨(R u74 Z1320 74),(R Z4859 u36 36),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2045,Z5717,Z2045,Z2045⟩,(R u119 Z2817 119)⟩,⟨⟨(R Z561 u76 76),Z3690,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1496,Z5136,Z1496,Z1496⟩,⟨Z2234,Z5823,Z2234,Z2234⟩,(R u106 Z2986 106)⟩,⟨⟨Z777,(R Z4010 u36 36),Z777,Z777⟩,⟨Z1580,Z5322,Z1580,Z1580⟩,(R u45 Z2393 45),Z3104⟩⟩,⟨⟨⟨Z141,Z3293,Z141,Z141⟩,⟨(R Z1124 u85 85),Z4636,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R Z1866 u99 99),Z5579,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R Z379 u6 6),Z3514,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1360,Z4889,Z1360,Z1360⟩,⟨Z2065,Z5746,Z2065,Z2065⟩,(R u119 Z2836 119)⟩,⟨⟨(R u109 Z659 109),Z3765,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1524,(R Z5212 u36 36),Z1524,Z1524⟩,⟨(R u106 Z2269 106),Z5861,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3023⟩,⟨⟨Z806,Z4224,Z806,Z806⟩,⟨Z1600,(R Z5373 u36 36),Z1600,Z1600⟩,Z2454,Z3173⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3314,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z1213 84),(R Z4743 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1948 u6 6),Z5643,(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u49 (R u21 Z2699 21) 49)⟩,⟨⟨(R u1 Z420 1),Z3598,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1387,(R Z4961 u76 76),Z1387,Z1387⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5765 u36 36),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u119 Z2872 119)⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z3830,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1544,Z5262,Z1544,Z1544⟩,⟨(R u45 Z2311 45),Z5882,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3046⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4374,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1633,Z5449,Z1633,Z1633⟩,Z2479,Z3206⟩⟩,⟨⟨⟨Z310,Z3341,Z310,Z310⟩,⟨(R Z1260 u17 17),Z4811,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u119 Z2006 119),Z5675,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2772⟩,⟨⟨Z519,Z3633,Z519,Z519⟩,⟨Z1447,(R (R Z5019 u36 36) u76 76),Z1447,Z1447⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5787 u36 36),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z758,Z3861,Z758,Z758⟩,⟨Z1564,Z5287,Z1564,Z1564⟩,Z2329,Z3082⟩,⟨⟨(R u84 Z1010 84),Z4498,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1655,(R Z5471 u36 36),Z1655,Z1655⟩,(R u113 Z2506 113),(R u119 Z3248 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u119 Z3257 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1015 84),Z4518,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5485,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2511 113)⟩,⟨⟨Z324,Z3388,Z324,Z324⟩,⟨Z1274,(R Z4839 u36 36),Z1274,Z1274⟩,⟨(R u119 Z2019 119),Z5701,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2778⟩,⟨⟨Z535,Z3642,Z535,Z535⟩,⟨(R u21 Z1458 21),(R Z5048 u76 76),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u35 Z2197 35),Z5793,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2946⟩,⟨⟨Z764,Z3880,Z764,Z764⟩,⟨Z1569,Z5304,Z1569,Z1569⟩,(R u109 Z2357 109),Z3088⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3279,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z4578 u36 36),Z1076,Z1076⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5519,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u113 Z2551 113)⟩,⟨⟨Z345,Z3434,Z345,Z345⟩,⟨(R u74 Z1326 74),Z4868,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R Z2053 u36 36),Z5724,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u119 Z2822 119)⟩,⟨⟨(R Z586 u10 10),Z3726,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1507,(R Z5149 u36 36),Z1507,Z1507⟩,⟨(R Z2240 u99 99),Z5830,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3000⟩,⟨⟨Z783,Z4034,Z783,Z783⟩,⟨Z1585,Z5352,Z1585,Z1585⟩,(R u109 Z2412 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3301,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u119 Z1165 119),Z4694,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u45 Z1873 45),Z5603,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u84 Z2663 84)⟩,⟨⟨Z384,Z3524,Z384,Z384⟩,⟨Z1374,Z4897,Z1374,Z1374⟩,⟨Z2070,Z5752,Z2070,Z2070⟩,Z2854⟩,⟨⟨Z671,Z3774,Z671,Z671⟩,⟨Z1529,Z5239,Z1529,Z1529⟩,⟨Z2276,Z5867,Z2276,Z2276⟩,Z3029⟩,⟨⟨Z818,Z4322,Z818,Z818⟩,⟨Z1605,Z5409,Z1605,Z1605⟩,Z2461,Z3189⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3320,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u84 Z1221 84),Z4773,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1962,Z5654,Z1962,Z1962⟩,Z2734⟩,⟨⟨(R u65 Z443 65),Z3608,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u20 Z1402 20),(R Z4986 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u106 Z2165 106),(R Z5776 u36 36),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2883⟩,⟨⟨Z731,Z3847,Z731,Z731⟩,⟨Z1551,(R Z5268 u36 36),Z1551,Z1551⟩,⟨(R u109 Z2317 109),Z5889,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3051⟩,⟨⟨(R u84 Z970 84),Z4402,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1639,Z5456,Z1639,Z1639⟩,Z2484,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3266,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1019 84),Z4536,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),Z5499,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩,(R u113 Z2515 113)⟩,⟨⟨Z330,Z3394,Z330,Z330⟩,⟨Z1286,(R Z4849 u36 36),Z1286,Z1286⟩,⟨Z2032,(R Z5709 u36 36),Z2032,Z2032⟩,Z2782⟩,⟨⟨Z551,Z3649,Z551,Z551⟩,⟨Z1477,Z5064,Z1477,Z1477⟩,⟨Z2212,Z5804,Z2212,Z2212⟩,(R Z2969 u42 42)⟩,⟨⟨Z770,Z3887,Z770,Z770⟩,⟨Z1573,Z5308,Z1573,Z1573⟩,(R u109 (R u106 Z2361 106) 109),Z3095⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3283,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u70 Z1116 70),(R Z4588 u36 36),(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z1856,Z5540,Z1856,Z1856⟩,(R u113 Z2556 113)⟩,⟨⟨Z349,Z3452,Z349,Z349⟩,⟨Z1336,Z4873,Z1336,Z1336⟩,⟨Z2057,Z5730,Z2057,Z2057⟩,(R u119 Z2829 119)⟩,⟨⟨(R Z591 u10 10),Z3732,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1513,Z5183,Z1513,Z1513⟩,⟨Z2252,Z5834,Z2252,Z2252⟩,Z3009⟩,⟨⟨Z791,(R (R Z4084 u36 36) u76 76),Z791,Z791⟩,⟨Z1592,Z5365,Z1592,Z1592⟩,(R u109 Z2422 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3307,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1176 u85 85),Z4702,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R u109 Z1911 109),(R Z5609 u36 36),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u70 Z392 70),Z3555,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1380,Z4902,Z1380,Z1380⟩,⟨Z2075,(R Z5757 u36 36),Z2075,Z2075⟩,(R Z2864 u55 55)⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3814,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1535,(R Z5248 u36 36),Z1535,Z1535⟩,⟨Z2285,Z5871,Z2285,Z2285⟩,Z3033⟩,⟨⟨(R Z825 u76 76),(R Z4330 u36 36),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1613,Z5416,Z1613,Z1613⟩,Z2469,Z3198⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3324,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1232,Z4784,Z1232,Z1232⟩,⟨(R u70 Z1968 70),Z5662,(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z2754⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3613,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R u84 Z1422 84),(R Z5007 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5780 u36 36),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,(R u49 Z2902 49)⟩,⟨⟨Z742,Z3852,Z742,Z742⟩,⟨Z1557,(R Z5273 u36 36),Z1557,Z1557⟩,(R u109 Z2321 109),Z3058⟩,⟨⟨(R u20 Z1000 20),(R Z4432 u36 36),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1644,Z5462,Z1644,Z1644⟩,(R u49 Z2490 49),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3270,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1025 21),(R Z4554 u36 36),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u106 Z1749 106),Z5503,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2519 113)⟩,⟨⟨Z334,Z3422,Z334,Z334⟩,⟨(R Z1314 u10 10),Z4855,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2039,(R Z5714 u36 36),Z2039,Z2039⟩,Z2786⟩,⟨⟨Z558,Z3677,Z558,Z558⟩,⟨Z1486,Z5097,Z1486,Z1486⟩,⟨Z2222,Z5812,Z2222,Z2222⟩,Z2983⟩,⟨⟨Z774,Z3990,Z774,Z774⟩,⟨Z1577,Z5316,Z1577,Z1577⟩,(R u109 Z2365 109),Z3101⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3289,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1120,Z4630,Z1120,Z1120⟩,⟨Z1861,Z5557,Z1861,Z1861⟩,(R u49 (R u35 Z2578 35) 49)⟩,⟨⟨Z353,Z3469,Z353,Z353⟩,⟨Z1354,Z4880,Z1354,Z1354⟩,⟨Z2061,Z5743,Z2061,Z2061⟩,(R u119 Z2833 119)⟩,⟨⟨(R u109 Z648 109),Z3762,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1521,Z5206,Z1521,Z1521⟩,⟨(R (R Z2266 u36 36) u42 42),Z5854,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3020⟩,⟨⟨Z798,Z4212,Z798,Z798⟩,⟨Z1596,Z5370,Z1596,Z1596⟩,Z2435,Z3169⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3311,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u20 Z1199 20),(R Z4739 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1924,Z5628,Z1924,Z1924⟩,Z2675⟩,⟨⟨Z399,Z3561,Z399,Z399⟩,⟨Z1384,(R Z4926 u76 76),Z1384,Z1384⟩,⟨Z2080,(R Z5762 u36 36),Z2080,Z2080⟩,(R u119 Z2869 119)⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z3826,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1539,(R Z5258 u36 36),Z1539,Z1539⟩,⟨(R u45 Z2299 45),Z5879,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3038⟩,⟨⟨(R Z829 u76 76),Z4348,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1628,(R Z5444 u36 36),Z1628,Z1628⟩,Z2476,Z3202⟩⟩,⟨⟨⟨Z300,Z3333,Z300,Z300⟩,⟨(R Z1256 u17 17),Z4808,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1977,(R Z5668 u36 36),Z1977,Z1977⟩,Z2759⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u84 Z1435 84),(R (R Z5013 u36 36) u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5784 u36 36),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u113 Z2927 113)⟩,⟨⟨Z755,Z3856,Z755,Z755⟩,⟨Z1561,Z5280,Z1561,Z1561⟩,(R u109 Z2326 109),Z3079⟩,⟨⟨(R u20 Z1006 20),(R Z4474 u36 36),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1652,(R Z5467 u36 36),Z1652,Z1652⟩,(R u49 Z2496 49),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1045 u17 17) 21),(R Z4568 u36 36),(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R Z1761 u66 66),Z5507,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u49 Z2528 49)⟩,⟨⟨Z341,Z3428,Z341,Z341⟩,⟨Z1321,(R Z4860 u36 36),Z1321,Z1321⟩,⟨Z2046,Z5720,Z2046,Z2046⟩,(R u119 Z2818 119)⟩,⟨⟨(R Z562 u76 76),Z3691,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1497 u85 85),Z5143,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2236 u99 99),Z5824,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u106 Z2988 106)⟩,⟨⟨Z778,(R Z4012 u36 36),Z778,Z778⟩,⟨Z1581,Z5323,Z1581,Z1581⟩,(R u45 Z2396 45),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3295,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1129,Z4638,Z1129,Z1129⟩,⟨(R Z1867 u99 99),Z5587,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u70 Z380 70),Z3517,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1368,Z4890,Z1368,Z1368⟩,⟨Z2066,Z5747,Z2066,Z2066⟩,(R u119 Z2837 119)⟩,⟨⟨(R u109 Z660 109),Z3767,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1525,Z5220,Z1525,Z1525⟩,⟨(R u106 Z2270 106),Z5863,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3024⟩,⟨⟨Z807,Z4234,Z807,Z807⟩,⟨Z1601,(R Z5374 u36 36),Z1601,Z1601⟩,Z2455,Z3175⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3315,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1214 84),(R Z4745 u76 76),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u70 Z1954 70),Z5644,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3599,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1388,(R Z4962 u76 76),Z1388,Z1388⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5766 u36 36),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u119 Z2874 119)⟩,⟨⟨(R u70 Z717 70),Z3831,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1545,Z5263,Z1545,Z1545⟩,⟨(R u109 Z2313 109),Z5884,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3047⟩,⟨⟨(R u84 Z920 84),(R Z4382 u36 36),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1634,Z5450,Z1634,Z1634⟩,Z2480,Z3207⟩⟩,⟨⟨⟨Z320,Z3382,Z320,Z320⟩,⟨(R Z1261 u17 17),Z4812,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2007,Z5682,Z2007,Z2007⟩,Z2774⟩,⟨⟨Z522,Z3635,Z522,Z522⟩,⟨Z1448,(R Z5031 u76 76),Z1448,Z1448⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5788 u36 36),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z759,Z3864,Z759,Z759⟩,⟨Z1565,Z5288,Z1565,Z1565⟩,(R u45 Z2331 45),Z3083⟩,⟨⟨(R u84 Z1011 84),Z4506,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1656,(R Z5472 u36 36),Z1656,Z1656⟩,(R u113 Z2507 113),Z3250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3260,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1016 84),Z4520,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5486,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2512 113)⟩,⟨⟨Z325,Z3390,Z325,Z325⟩,⟨Z1282,Z4841,Z1282,Z1282⟩,⟨(R u119 Z2023 119),Z5703,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2779⟩,⟨⟨Z536,Z3644,Z536,Z536⟩,⟨(R u21 Z1464 21),(R Z5049 u76 76),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨(R u35 Z2198 35),Z5794,(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z2959⟩,⟨⟨Z767,Z3881,Z767,Z767⟩,⟨Z1570,Z5305,Z1570,Z1570⟩,(R u109 Z2358 109),Z3090⟩⟩,⟨⟨⟨Z88,Z3280,Z88,Z88⟩,⟨(R u21 Z1080 21),(R Z4580 u36 36),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),Z5520,(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,(R u113 Z2553 113)⟩,⟨⟨Z346,Z3439,Z346,Z346⟩,⟨(R u74 Z1330 74),Z4870,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2054,Z5727,Z2054,Z2054⟩,(R u119 Z2823 119)⟩,⟨⟨(R Z588 u10 10),Z3727,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1510,(R Z5152 u36 36),Z1510,Z1510⟩,⟨(R Z2241 u99 99),Z5831,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3005⟩,⟨⟨Z784,Z4036,Z784,Z784⟩,⟨Z1587,Z5359,Z1587,Z1587⟩,(R u109 Z2419 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3302,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u119 Z1173 119),Z4696,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R u109 Z1899 109),Z5604,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u84 Z2664 84)⟩,⟨⟨Z388,Z3525,Z388,Z388⟩,⟨Z1377,Z4898,Z1377,Z1377⟩,⟨Z2071,(R Z5753 u36 36),Z2071,Z2071⟩,Z2855⟩,⟨⟨Z674,Z3810,Z674,Z674⟩,⟨Z1530,Z5241,Z1530,Z1530⟩,⟨(R u106 Z2279 106),Z5868,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3030⟩,⟨⟨Z819,Z4324,Z819,Z819⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,Z2466,Z3193⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3321,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u84 Z1225 84),(R Z4774 u36 36),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u70 Z1963 70),Z5658,(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z2748⟩,⟨⟨(R u65 Z446 65),Z3609,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1408 20),(R Z4991 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5777 u36 36),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,Z2892⟩,⟨⟨Z732,Z3848,Z732,Z732⟩,⟨Z1552,(R Z5269 u36 36),Z1552,Z1552⟩,⟨(R u109 Z2318 109),Z5890,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3052⟩,⟨⟨Z988,Z4422,Z988,Z988⟩,⟨Z1640,Z5459,Z1640,Z1640⟩,Z2485,Z3218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3267,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),Z4546,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1735 u33 33) u36 36),Z5500,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u113 Z2516 113)⟩,⟨⟨Z331,Z3395,Z331,Z331⟩,⟨Z1287,Z4850,Z1287,Z1287⟩,⟨Z2033,(R Z5711 u36 36),Z2033,Z2033⟩,Z2783⟩,⟨⟨Z555,Z3651,Z555,Z555⟩,⟨Z1479,Z5071,Z1479,Z1479⟩,⟨Z2218,Z5807,Z2218,Z2218⟩,(R Z2970 u42 42)⟩,⟨⟨Z771,Z3888,Z771,Z771⟩,⟨Z1574,Z5309,Z1574,Z1574⟩,(R u109 (R u106 Z2362 106) 109),Z3097⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3284,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,Z4598,Z1117,Z1117⟩,⟨Z1857,(R Z5542 u36 36),Z1857,Z1857⟩,(R u113 Z2558 113)⟩,⟨⟨Z350,Z3454,Z350,Z350⟩,⟨Z1341,Z4877,Z1341,Z1341⟩,⟨Z2058,Z5731,Z2058,Z2058⟩,(R u119 Z2830 119)⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,⟨Z1517,Z5186,Z1517,Z1517⟩,⟨Z2261,Z5835,Z2261,Z2261⟩,Z3015⟩,⟨⟨Z792,(R Z4102 u76 76),Z792,Z792⟩,⟨Z1593,Z5367,Z1593,Z1593⟩,(R u109 Z2423 109),Z3153⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3308,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u20 Z1187 20),Z4706,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u109 Z1912 109),(R Z5611 u36 36),(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u70 Z393 70),Z3557,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1381,(R Z4913 u76 76),Z1381,Z1381⟩,⟨Z2077,(R Z5758 u36 36),Z2077,Z2077⟩,(R Z2865 u55 55)⟩,⟨⟨(R u74 Z698 74),Z3816,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1536,Z5253,Z1536,Z1536⟩,⟨(R Z2293 u76 76),Z5874,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3034⟩,⟨⟨(R Z826 u76 76),(R Z4332 u36 36),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1616,Z5419,Z1616,Z1616⟩,Z2472,Z3199⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3326,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1235,Z4788,Z1235,Z1235⟩,⟨(R u70 Z1969 70),(R Z5664 u36 36),(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z2755⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z3614,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨(R u84 Z1425 84),(R Z5010 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 Z2174 106),(R Z5781 u36 36),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u49 Z2908 49)⟩,⟨⟨Z751,Z3853,Z751,Z751⟩,⟨Z1558,(R Z5274 u36 36),Z1558,Z1558⟩,(R u109 Z2322 109),Z3064⟩,⟨⟨(R u20 Z1001 20),Z4450,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1645,Z5463,Z1645,Z1645⟩,(R u49 Z2491 49),(R Z3237 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3271,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1027 21),(R Z4556 u36 36),(R u21 Z1027 21),(R u21 Z1027 21)⟩,⟨Z1750,Z5504,Z1750,Z1750⟩,(R u113 Z2521 113)⟩,⟨⟨Z335,Z3424,Z335,Z335⟩,⟨(R u74 Z1317 74),Z4857,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2040,(R Z5715 u36 36),Z2040,Z2040⟩,(R u119 Z2815 119)⟩,⟨⟨(R Z559 u76 76),Z3680,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1494 u85 85),Z5100,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2225,Z5814,Z2225,Z2225⟩,(R u106 Z2984 106)⟩,⟨⟨Z775,Z3992,Z775,Z775⟩,⟨Z1578,Z5318,Z1578,Z1578⟩,(R u45 Z2383 45),Z3102⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3291,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1121 70),Z4632,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z1862,Z5561,Z1862,Z1862⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z362,Z3472,Z362,Z362⟩,⟨Z1355,Z4881,Z1355,Z1355⟩,⟨Z2062,Z5744,Z2062,Z2062⟩,(R u119 Z2834 119)⟩,⟨⟨(R u109 Z654 109),Z3763,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1522,Z5210,Z1522,Z1522⟩,⟨(R Z2267 u36 36),Z5857,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3021⟩,⟨⟨Z802,(R Z4214 u36 36),Z802,Z802⟩,⟨Z1598,Z5371,Z1598,Z1598⟩,Z2452,Z3170⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3312,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1201 20),(R Z4740 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1936,Z5631,Z1936,Z1936⟩,Z2681⟩,⟨⟨Z404,Z3566,Z404,Z404⟩,⟨Z1385,(R Z4931 u76 76),Z1385,Z1385⟩,⟨Z2081,(R Z5763 u36 36),Z2081,Z2081⟩,(R u119 Z2870 119)⟩,⟨⟨(R u74 Z709 74),Z3828,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1541,Z5259,Z1541,Z1541⟩,⟨(R u45 Z2301 45),Z5880,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3041⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4350,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1629,Z5445,Z1629,Z1629⟩,Z2477,Z3204⟩⟩,⟨⟨⟨Z308,Z3335,Z308,Z308⟩,⟨(R Z1257 u17 17),Z4809,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u35 Z1984 35),(R Z5670 u36 36),(R u35 Z1984 35),(R u35 Z1984 35)⟩,Z2760⟩,⟨⟨Z516,Z3620,Z516,Z516⟩,⟨(R u84 Z1438 84),(R (R Z5015 u36 36) u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z5785 u36 36),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u113 Z2928 113)⟩,⟨⟨Z756,Z3857,Z756,Z756⟩,⟨Z1562,Z5283,Z1562,Z1562⟩,(R u109 Z2327 109),Z3080⟩,⟨⟨(R u84 Z1008 84),(R Z4476 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1653,(R Z5468 u36 36),Z1653,Z1653⟩,(R u49 Z2499 49),(R u119 Z3245 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3275,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1046 u17 17) 21),(R Z4570 u36 36),(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u35 Z1782 35),Z5508,(R u35 Z1782 35),(R u35 Z1782 35)⟩,(R u49 Z2530 49)⟩,⟨⟨Z342,Z3430,Z342,Z342⟩,⟨(R u74 Z1322 74),(R Z4863 u36 36),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2050,Z5721,Z2050,Z2050⟩,(R u119 Z2819 119)⟩,⟨⟨Z564,Z3692,Z564,Z564⟩,⟨(R Z1498 u85 85),Z5146,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2237 u99 99),Z5827,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u106 Z2991 106)⟩,⟨⟨Z779,Z4026,Z779,Z779⟩,⟨Z1582,Z5325,Z1582,Z1582⟩,(R u109 Z2409 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3296,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u21 Z1143 21),Z4640,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1868 u99 99),Z5593,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R u70 Z381 70),Z3519,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1370,Z4894,Z1370,Z1370⟩,⟨Z2067,Z5748,Z2067,Z2067⟩,(R u119 Z2838 119)⟩,⟨⟨(R u109 Z663 109),Z3769,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1526,Z5221,Z1526,Z1526⟩,⟨(R u106 Z2271 106),Z5864,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3025⟩,⟨⟨Z811,Z4236,Z811,Z811⟩,⟨Z1602,(R Z5377 u36 36),Z1602,Z1602⟩,Z2456,Z3176⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3316,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u84 Z1215 84),(R Z4746 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,(R u113 Z2712 113)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3601,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1389,(R Z4964 u76 76),Z1389,Z1389⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5767 u36 36),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u119 Z2875 119)⟩,⟨⟨Z724,Z3842,Z724,Z724⟩,⟨Z1547,Z5264,Z1547,Z1547⟩,⟨(R u109 Z2314 109),Z5885,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3048⟩,⟨⟨(R Z934 u66 66),(R Z4384 u36 36),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1635,Z5451,Z1635,Z1635⟩,Z2481,Z3208⟩⟩,⟨⟨⟨Z321,Z3384,Z321,Z321⟩,⟨Z1262,Z4814,Z1262,Z1262⟩,⟨(R u119 Z2011 119),Z5683,(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2775⟩,⟨⟨Z531,Z3637,Z531,Z531⟩,⟨(R u21 Z1449 21),(R Z5042 u76 76),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5790,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u113 Z2937 113)⟩,⟨⟨Z760,Z3866,Z760,Z760⟩,⟨Z1566,Z5290,Z1566,Z1566⟩,(R u45 Z2338 45),Z3084⟩,⟨⟨(R u84 Z1012 84),Z4508,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1657,Z5476,Z1657,Z1657⟩,(R u113 Z2508 113),(R u119 Z3252 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530012 ok530012)
