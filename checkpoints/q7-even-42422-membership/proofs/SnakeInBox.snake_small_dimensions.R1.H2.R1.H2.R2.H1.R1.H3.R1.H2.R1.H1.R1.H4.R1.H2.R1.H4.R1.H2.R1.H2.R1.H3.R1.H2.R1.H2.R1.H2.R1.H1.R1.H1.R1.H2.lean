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
private def s529960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 57349) (lf 57349)) (node (lf 3959808045) (lf 1117005968225271886) (lf 3959808045) (lf 3959808045)) (node (lf 178125984538628) (lf 918844286823923758) (lf 178125984538628) (lf 178125984538628)) (lf 1892515)) (node (node (lf 87420906365063) (lf 3293455) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864371) (lf 927851484065415184) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966972559) (lf 1080973874617516096) (lf 14966972559) (lf 14966972559)) (lf 132507057627309)) (node (node (lf 84022336846697872777953286) (lf 3211601) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 8855301932278463594524) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038939215151126) (lf 9372062994310682837068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13724936103172250681444)) (node (node (lf 8191075032088930599054) (lf 1008895936393117712) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96111964126363120197550110) (lf 7896017206044386557996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832738461) (lf 9445854497302812360920))) (node (node (node (lf 1335443) (lf 70926084087873) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025444) (lf 1008885487810838544) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 119311039013061) (lf 9372026949020989390894) (lf 119311039013061) (lf 119311039013061)) (lf 15906676901)) (node (node (lf 7600842271574581174406) (lf 3490077) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 9002857885867424759972) (lf 8265105194513416765456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298487312) (lf 9298122889031309770816) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114734799)) (node (node (lf 48932092846103) (lf 3440993) (lf 48932092846103) (lf 48932092846103)) (node (lf 95509714830349899919687724) (lf 9371720695450234617886) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66526963769369) (lf 9372026971011221946454) (lf 66526963769369) (lf 66526963769369)) (lf 69827109511255)) (node (node (lf 35736342700049) (lf 878304193596047406) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200551866551) (lf 8855301941074556616748) (lf 140200551866551) (lf 140200551866551)) (lf 14966972575) (lf 9372081034555501134010))) (node (node (node (lf 11208351879) (lf 141303956250849) (lf 11208351879) (lf 11208351879)) (node (lf 7583834161) (lf 7084324422609508073488) (lf 7583834161) (lf 7583834161)) (node (lf 15772278987) (lf 1008916279908368438) (lf 15772278987) (lf 15772278987)) (lf 16175145189)) (node (node (lf 936836693155233928) (lf 3326259) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135801968418967) (lf 864785690750451736) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556881) (lf 1117004871196672076) (lf 123709085556881) (lf 123709085556881)) (lf 70926084186193)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 8265006123018195828766) (lf 106115557073053) (lf 106115557073053)) (node (lf 778333) (lf 1458226) (lf 778333) (lf 778333)) (lf 136905775440055)) (node (node (lf 1008911880453062800) (lf 109963646361658) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 70922862583841) (lf 8265069181109560524844) (lf 70922862583841) (lf 70922862583841)) (lf 123710025179297) (lf 141304224653501))) (node (node (node (lf 1206988891270283268) (lf 3260675) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 32439150206995) (lf 7527082309176361648144) (lf 32439150206995) (lf 32439150206995)) (node (lf 8707854109071898132676) (lf 1008916280176803898) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727060930667)) (node (node (lf 1286291) (lf 3547567) (lf 1286291) (lf 1286291)) (node (lf 12953526455) (lf 1144037459110920216) (lf 12953526455) (lf 12953526455)) (node (lf 2007251) (lf 1144037464077221984) (lf 2007251) (lf 2007251)) (lf 7986913395)) (node (node (lf 88521357615255) (lf 3309943) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823350956091) (lf 9150593953745941037086) (lf 69823350956091) (lf 69823350956091)) (lf 2056395) (lf 70926621139033)) (node (node (lf 1368229) (lf 112163609141324) (lf 1368229) (lf 1368229)) (node (lf 106115557105825) (lf 8264961095818015064110) (lf 106115557105825) (lf 106115557105825)) (lf 9445746397715736690848) (lf 14093889002893577273406)))) (node (node (node (node (lf 1106053) (lf 70927023808577) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 1080987068958376032) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13758963909) (lf 8855355985369596788782) (lf 13758963909) (lf 13758963909)) (lf 1990851)) (node (node (lf 113810124972175) (lf 3162391) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622771) (lf 7600977371862391160848) (lf 12416622771) (lf 12416622771)) (node (lf 62127843434573) (lf 8265060184905422045248) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007368016167116)) (node (node (lf 84023517546408279848181766) (lf 3227987) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224227824150620029082) (lf 9150548916650155622428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116164759) (lf 8855446074954330406990) (lf 135804116164759) (lf 135804116164759)) (lf 13724936101522781798452)) (node (node (lf 8191210140077751713934) (lf 13423370264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608588390430) (lf 7084387488397454164012) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 8523620447) (lf 9445854497302006923448))) (node (node (node (lf 73733) (lf 141304359002353) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 9150287701274697891856) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 9371810779537410097204) (lf 128107668971721) (lf 128107668971721)) (lf 1892455)) (node (node (lf 2214731791) (lf 3457321) (lf 2214731791) (lf 2214731791)) (node (lf 65425170161715) (lf 9150593946049359642640) (lf 65425170161715) (lf 65425170161715)) (node (lf 123709085573325) (lf 9298167925027583557696) (lf 123709085573325) (lf 123709085573325)) (lf 17114685615)) (node (node (lf 84628054252200188107210760) (lf 3539297) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187765) (lf 9150368773764572102686) (lf 106115557187765) (lf 106115557187765)) (node (lf 12691900407449987498008) (lf 9298240000213807661152) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 113039213253971786519593046)) (node (node (lf 88521357631633) (lf 109964250431534) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200551833775) (lf 918844286689706028) (lf 140200551833775) (lf 140200551833775)) (lf 70925010280529) (lf 70926889558125))) (node (node (node (lf 9731907719) (lf 9482770506747171700960) (lf 9731907719) (lf 9731907719)) (node (lf 11879702673) (lf 7895981161854204739600) (lf 11879702673) (lf 11879702673)) (node (lf 1679437) (lf 9150548930943806783542) (lf 1679437) (lf 1679437)) (lf 16175145161)) (node (node (lf 936845490254913672) (lf 3277117) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 7010591510958326464662) (lf 1008906378532012056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178546321) (lf 1008919579651211342) (lf 132505178546321) (lf 132505178546321)) (lf 13577380161131920359472)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (node (lf 139100905971869) (lf 9371810767442782191646) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827037) (lf 1704016) (lf 1827037) (lf 1827037)) (lf 135805995245751)) (node (node (lf 12148121765) (lf 109964049014848) (lf 12148121765) (lf 12148121765)) (node (lf 96718788228421268288241696) (lf 9150548925446248644652) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709890961617) (lf 139104127525053))) (node (node (node (lf 1207006484530167812) (lf 3326211) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 11289920815357227327506) (lf 900822189719633936) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1062970472097464516) (lf 8265069188806141919290) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129722466349)) (node (node (lf 1482885) (lf 3260741) (lf 1482885) (lf 1482885)) (node (lf 16711688377) (lf 9371657643955939688476) (lf 16711688377) (lf 16711688377)) (node (lf 1777861) (lf 1144050658216755320) (lf 1777861) (lf 1777861)) (lf 16846332147)) (node (node (lf 105014166282391) (lf 3187075) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356146207) (lf 9298239963929923944478) (lf 35738356146207) (lf 35738356146207)) (lf 1810525) (lf 136905775554793)) (node (node (lf 1908903) (lf 117661167542358) (lf 1908903) (lf 1908903)) (node (lf 141300197630113) (lf 8264979110216524578862) (lf 141300197630113) (lf 141300197630113)) (lf 942181) (lf 141304358953151)))) (node (node (node (node (lf 1597573) (lf 70926889590897) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 13490495621) (lf 9150512897748741242926) (lf 13490495621) (lf 13490495621)) (lf 7852630117)) (node (node (lf 113811198697611) (lf 3293463) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170917) (lf 9150503874056812068880) (lf 12148170917) (lf 12148170917)) (node (lf 62127843434513) (lf 9371864829330008408128) (lf 62127843434513) (lf 62127843434513)) (lf 9298226494919463764140)) (node (node (lf 118208171532423) (lf 3227993) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 9372062967922403770396) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 9150666037728258162766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104933028069)) (node (node (lf 53328528793629) (lf 1144003926154002462) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200686117051) (lf 9150422824656682041388) (lf 140200686117051) (lf 140200686117051)) (lf 15101321431) (lf 17114833147))) (node (node (node (lf 1613957) (lf 141304358969569) (lf 1613957) (lf 1613957)) (node (lf 12819226791) (lf 900806796556615696) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249731208) (lf 1135017069340753972) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1908967)) (node (node (lf 82209907429036952849072136) (lf 3260715) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 9298239956233342550032) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178595529) (lf 9372026958916594040896) (lf 132505178595529) (lf 132505178595529)) (lf 17114456239)) (node (node (lf 10537361547) (lf 3260771) (lf 10537361547) (lf 10537361547)) (node (lf 103916399665309) (lf 8264961087021922041886) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709622509769) (lf 9372081019704308629600) (lf 123709622509769) (lf 123709622509769)) (lf 113039213253971785714155574)) (node (node (lf 123705863954577) (lf 1008913530592428078) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751548590) (lf 1080973873275338796) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 106390194929471084095537232) (lf 68727329366109))) (node (node (node (lf 13490069641) (lf 9482770504547611443392) (lf 13490069641) (lf 13490069641)) (node (lf 16174686381) (lf 9297933711458680799248) (lf 16174686381) (lf 16174686381)) (node (lf 7315497029) (lf 9371954895824997842998) (lf 7315497029) (lf 7315497029)) (lf 893035)) (node (node (lf 5570453523) (lf 3211583) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 112163608428568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906933904) (lf 1144027568472571982) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175177937)) (node (node (lf 14832607389) (lf 3228021) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808194401697948) (lf 8265060166213724373022) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1810587) (lf 2015350) (lf 1810587) (lf 1810587)) (lf 9372063017957968363702)) (node (node (lf 11745419399) (lf 963877535526600768) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 9150593961442522431532) (lf 106115691421873) (lf 106115691421873)) (lf 141302345441489) (lf 9445872513899808129212))) (node (node (node (lf 43433863667727) (lf 3244301) (lf 43433863667727) (lf 43433863667727)) (node (lf 133603213631667) (lf 7527136352371890192400) (lf 133603213631667) (lf 133603213631667)) (node (lf 6376005711) (lf 9150593969139103825978) (lf 6376005711) (lf 6376005711)) (lf 110016824881924623630434348)) (node (node (lf 30238247673875) (lf 3211591) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228358203) (lf 9150359765465805717532) (lf 4228358203) (lf 4228358203)) (node (lf 2007261) (lf 9298086866831360507980) (lf 2007261) (lf 2007261)) (lf 16577880275)) (node (node (lf 87421577519247) (lf 3383707) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705591) (lf 7084333445201925619756) (lf 69823216705591) (lf 69823216705591)) (lf 1843421) (lf 141303956299961)) (node (node (lf 1908901) (lf 136352865214584) (lf 1908901) (lf 1908901)) (node (lf 9445602264933595480224) (lf 900825490267832366) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1594336947366314084) (lf 140204578889919)))) (node (node (node (node (lf 1597575) (lf 70926889394241) (lf 1597575) (lf 1597575)) (node (lf 7315365933) (lf 783705503086870544) (lf 7315365933) (lf 7315365933)) (node (lf 179226167328774) (lf 9298167915131978907694) (lf 179226167328774) (lf 179226167328774)) (lf 16443580645)) (node (node (lf 6420178585566483398790) (lf 3424537) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443187381) (lf 8855364976076177129488) (lf 16443187381) (lf 16443187381)) (node (lf 62128917192721) (lf 9298086860234290741312) (lf 62128917192721) (lf 62128917192721)) (lf 16175161519)) (node (node (lf 963870386419851410) (lf 3359067) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723839311925) (lf 7527046288075924013086) (lf 68723839311925) (lf 68723839311925)) (node (lf 1777753) (lf 9372062995410194464846) (lf 1777753) (lf 1777753)) (lf 16712114357)) (node (node (lf 53330676293663) (lf 864785697394393132) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117039) (lf 7527136367765052981292) (lf 140200686117039) (lf 140200686117039)) (lf 14967038159) (lf 17114816755))) (node (node (node (lf 188423) (lf 141304224751809) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 6420241635954756255760) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 9298167918430513791028) (lf 5302231115) (lf 5302231115)) (lf 16577781927)) (node (node (lf 114909770817679) (lf 3195187) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015642841239) (lf 9372080975723843518480) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595473) (lf 927853686846767180) (lf 132505178595473) (lf 132505178595473)) (lf 1144046262452601006)) (node (node (lf 12550660251) (lf 3195245) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021021) (lf 8855274911780210950174) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711950553) (lf 9372081032898448162936) (lf 16711950553) (lf 16711950553)) (lf 136905775538359)) (node (node (lf 1008894837821505680) (lf 927840490224205876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371806279240076607646) (lf 7600977387255553949740) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 106390194929471083827036192) (lf 139105067245805))) (node (node (node (lf 111061010333835) (lf 3195139) (lf 111061010333835) (lf 111061010333835)) (node (lf 8855301943827497320592) (lf 8264925050528321617936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510062301381) (lf 9150449853951027707962) (lf 121510062301381) (lf 121510062301381)) (lf 15906726091)) (node (node (lf 1728659) (lf 3350935) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 1117005965339246616) (lf 4362543129) (lf 4362543129)) (node (lf 1990867) (lf 1135024767264325718) (lf 1990867) (lf 1990867)) (lf 16174948529)) (node (node (lf 34636831121431) (lf 3211639) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 8855364983772758523934) (lf 1564735) (lf 1564735)) (lf 1826971) (lf 9372058511608756486326)) (node (node (lf 466993) (lf 1080971125838446656) (lf 466993) (lf 466993)) (node (lf 141300197744825) (lf 9298239971626505338924) (lf 141300197744825) (lf 141300197744825)) (lf 9445746397716005191888) (lf 70927023792191))) (node (node (node (lf 9961593105864873607183) (lf 3162383) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 8929043885775664726162) (lf 9150449830861283524624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027448523) (lf 9372062984415078187066) (lf 14027448523) (lf 14027448523)) (lf 139104396091621)) (node (node (lf 30238247673863) (lf 3342663) (lf 30238247673863) (lf 30238247673863)) (node (lf 105016045559963) (lf 8855220867485170778140) (lf 105016045559963) (lf 105016045559963)) (node (lf 7986683991) (lf 9150593979034708475980) (lf 7986683991) (lf 7986683991)) (lf 9224480056519836713138)) (node (node (lf 122606218043535) (lf 3277185) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638307647519) (lf 8855220876281263800364) (lf 34638307647519) (lf 34638307647519)) (lf 1810637) (lf 141303956283609)) (node (node (lf 1515657) (lf 963883580894396494) (lf 1515657) (lf 1515657)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (lf 1876163) (lf 17114587327))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 155653) (lf 155653)) (node (lf 7181033517) (lf 1117005970372755534) (lf 7181033517) (lf 7181033517)) (node (lf 1459221259950268420) (lf 927851486078681134) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1990891)) (node (node (lf 96216999387271) (lf 3326223) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299827) (lf 1008916277358231568) (lf 64325524299827) (lf 64325524299827)) (node (lf 999913480378728590) (lf 1117002671636545600) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104127590605)) (node (node (lf 84023517438318590189256710) (lf 3244369) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 138001528610995) (lf 9371810766343270563868) (lf 138001528610995) (lf 138001528610995)) (node (lf 119311441748119) (lf 8265105228598277226574) (lf 119311441748119) (lf 119311441748119)) (lf 112434676557187077582389300)) (node (node (lf 8191210140627843104918) (lf 1008913528579162128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608856891438) (lf 9150395803058917769260) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16980353181) (lf 9445854497302812360888))) (node (node (node (lf 1597587) (lf 116061638510497148659695680) (lf 1597587) (lf 1597587)) (node (lf 129754184655012) (lf 1116971880478343184) (lf 129754184655012) (lf 129754184655012)) (node (lf 128107132035269) (lf 9298276001523035996206) (lf 128107132035269) (lf 128107132035269)) (lf 16443547845)) (node (node (lf 7600842271574514024582) (lf 3359007) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 8855401004873196158992) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078771728) (lf 9371909865326282195008) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17114734767)) (node (node (lf 10330428900450345598984) (lf 3473761) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 95509714830349899919622172) (lf 7084333437505344225310) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1549304248956297302) (lf 9298276023513268551766) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 69827109511223)) (node (node (lf 53328528744465) (lf 864786796906020910) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551866543) (lf 9150449846254446313516) (lf 140200551866543) (lf 140200551866543)) (lf 17114587295) (lf 2072701))) (node (node (node (lf 11208417415) (lf 141303956250817) (lf 11208417415) (lf 11208417415)) (node (lf 7583703057) (lf 900814493138124816) (lf 7583703057) (lf 7583703057)) (node (lf 13893197963) (lf 8265069186607118663734) (lf 13893197963) (lf 13893197963)) (lf 16712016101)) (node (node (lf 936845489248256136) (lf 3178813) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642742935) (lf 109962705862680) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178579089) (lf 1135019269706186828) (lf 132505178579089) (lf 132505178579089)) (lf 62129722499121)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (node (lf 139101174472877) (lf 8855301933377975222302) (lf 139101174472877) (lf 139101174472877)) (node (lf 761939) (lf 1540156) (lf 761939) (lf 761939)) (lf 136905775308983)) (node (node (lf 1351843) (lf 109964250529850) (lf 1351843) (lf 1351843)) (node (lf 70922862567457) (lf 8855364991469339918380) (lf 70922862567457) (lf 70922862567457)) (lf 141302345490641) (lf 141304224522429))) (node (node (node (lf 1207006483456327684) (lf 3285391) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 11289668611578937106450) (lf 8264952072126085890064) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 990906280989769924) (lf 1080973874214862906) (lf 990906280989769924) (lf 990906280989769924)) (lf 62129722662989)) (node (node (lf 12147990661) (lf 3178821) (lf 12147990661) (lf 12147990661)) (node (lf 16711622839) (lf 1135043453861691416) (lf 16711622839) (lf 16711622839)) (node (lf 16443482329) (lf 1117024662405972080) (lf 16443482329) (lf 16443482329)) (lf 7852679219)) (node (node (lf 88521357615247) (lf 3342711) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356211759) (lf 9298167906335885885470) (lf 35738356211759) (lf 35738356211759)) (lf 1663131) (lf 70926621122649)) (node (node (lf 1450151) (lf 112163609403468) (lf 1450151) (lf 1450151)) (node (lf 141300197728433) (lf 9297978763947629002798) (lf 141300197728433) (lf 141300197728433)) (lf 9445746396616225063072) (lf 14093889002893308837950)))) (node (node (node (node (lf 1138821) (lf 70927023743073) (lf 1138821) (lf 1138821)) (node (lf 163834346455084) (lf 1117015863829921888) (lf 163834346455084) (lf 163834346455084)) (node (lf 125907840344261) (lf 9371864819434403758126) (lf 125907840344261) (lf 125907840344261)) (lf 1990819)) (node (node (lf 113811198713999) (lf 3211543) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025331) (lf 7896125277042280857616) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523155985) (lf 8855355995265201438784) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368016167084)) (node (node (lf 84023517546408279781031942) (lf 3359063) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004373065261210) (lf 9371909845535072895004) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068439) (lf 9150593980134220103758) (lf 135804653068439) (lf 135804653068439)) (lf 13724936103172250566708)) (node (node (lf 1318945) (lf 109964250300446) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 7600896322462261133356) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 6510338079) (lf 9445854496202495295672))) (node (node (node (lf 565253) (lf 141304359002337) (lf 565253) (lf 565253)) (node (lf 4228243471) (lf 9297861653864642740240) (lf 4228243471) (lf 4228243471)) (node (lf 119311039013001) (lf 918844287226576948) (lf 119311039013001) (lf 119311039013001)) (lf 860263)) (node (node (lf 5435957263) (lf 3162411) (lf 5435957263) (lf 5435957263)) (node (lf 65424633258007) (lf 9298167898639304491024) (lf 65424633258007) (lf 65424633258007)) (node (lf 132505178595533) (lf 9371954901322555981888) (lf 132505178595533) (lf 132505178595533)) (lf 17114652879)) (node (node (lf 2080612379) (lf 3162467) (lf 2080612379) (lf 2080612379)) (node (lf 106115557187757) (lf 9297942726354516951070) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272279) (lf 9372026976508780085344) (lf 15101272279) (lf 15101272279)) (lf 113039213253971786519593014)) (node (node (lf 106113677910173) (lf 927837191689322542) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200551833759) (lf 927851485944463404) (lf 140200551833759) (lf 140200551833759)) (lf 53332287299617) (lf 70926889558109))) (node (node (node (lf 13490004103) (lf 9482770506747171700928) (lf 13490004103) (lf 13490004103)) (node (lf 16174686383) (lf 8264916043329066860560) (lf 16174686383) (lf 16174686383)) (node (lf 59928820162629) (lf 8855446061760190873654) (lf 59928820162629) (lf 59928820162629)) (lf 16712016073)) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1008911876090232856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906966728) (lf 1080977173689270350) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 111225898279994892218925104)) (node (node (lf 103914654638235) (lf 3506545) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905906333) (lf 918844285750181918) (lf 139100905906333) (lf 139100905906333)) (node (lf 1810643) (lf 1769560) (lf 1810643) (lf 1810643)) (lf 140204310192311)) (node (node (lf 12148056197) (lf 109964250579008) (lf 12148056197) (lf 12148056197)) (node (lf 96718788228421268288176160) (lf 9298122878036193493036) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345474265) (lf 9445872513900345131228))) (node (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 8264979093723850162192) (lf 102816619602099) (lf 102816619602099)) (node (lf 1062970472298815684) (lf 8855364999165921312826) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 110016824881924623630630988)) (node (node (lf 98966516678788) (lf 3293509) (lf 98966516678788) (lf 98966516678788)) (node (lf 1116998273120780468) (lf 6420241642551826022428) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2007257) (lf 7896134317226884448332) (lf 2007257) (lf 2007257)) (lf 16443662547)) (node (node (lf 122606352326807) (lf 3219847) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956079) (lf 9372026940224896368670) (lf 69823350956079) (lf 69823350956079)) (lf 6510321741) (lf 136905775554777)) (node (node (lf 1450149) (lf 123158725419104) (lf 1450149) (lf 1450149)) (node (lf 7121298999747529801888) (lf 9150422825756193669166) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 876647) (lf 17249067231)))) (node (node (node (node (lf 1138823) (lf 70926889590881) (lf 1138823) (lf 1138823)) (node (lf 499757) (lf 1144046257687216240) (lf 499757) (lf 499757)) (node (lf 8412634141899923931268) (lf 9371873826633658515502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693637)) (node (node (lf 96217938911367) (lf 3326231) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 9298077826646756917264) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 8265069192104676802624) (lf 62128917192781) (lf 62128917192781)) (lf 9298240007367613317292)) (node (node (lf 118209782210711) (lf 3277145) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738222026805) (lf 6420241643651337650206) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108004270019068054) (lf 9298239990318203011150) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16980582645)) (node (node (lf 18144022437905) (lf 1144021518340046878) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691372703) (lf 9297996777246626889772) (lf 106115691372703) (lf 106115691372703)) (lf 15101321423) (lf 16980599027))) (node (node (node (lf 1105927) (lf 141304358969537) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 7526983229984559317008) (lf 11745419407) (lf 11745419407)) (node (lf 1044953874296242312) (lf 1144024268595511348) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16577798375)) (node (node (lf 88520417992841) (lf 3309867) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015777091735) (lf 9372026932528314974224) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858284177) (lf 9298276011418640646208) (lf 114912858284177) (lf 114912858284177)) (lf 1144046262452797646)) (node (node (lf 12550643867) (lf 3309923) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021045) (lf 8855256897381701435422) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (lf 113039213249465437307715638)) (node (node (lf 123708011454623) (lf 1080959579020197934) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751548574) (lf 1117002670294368300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 106389051217826615441096736) (lf 68727329366077))) (node (node (node (lf 900799099506311300) (lf 9482761497348356702400) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953460881) (lf 9371720687753653223440) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082885) (lf 900825491073138746) (lf 114912724082885) (lf 114912724082885)) (lf 876619)) (node (node (lf 1237139) (lf 3244351) (lf 1237139) (lf 1237139)) (node (lf 9076653868811560468630) (lf 113263120072728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855446076609772716176) (lf 1008923977697722454) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175177905)) (node (node (lf 990895282853224602) (lf 3277173) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401632412) (lf 9371864810638310735902) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1827027) (lf 2097280) (lf 1827027) (lf 1827027)) (lf 9372063017957968232630)) (node (node (lf 12282290311) (lf 1008911880586788928) (lf 12282290311) (lf 12282290311)) (node (lf 106115691421857) (lf 9298167914032467279916) (lf 106115691421857) (lf 106115691421857)) (lf 123709622460577) (lf 9335178535360133824700))) (node (node (node (lf 9961448981879765196806) (lf 3260685) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 133603213598867) (lf 7600923328666862616592) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465167) (lf 9298167921729048674362) (lf 5436465167) (lf 5436465167)) (lf 110016824868412175078228012)) (node (node (lf 47830433718291) (lf 3227975) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094124083) (lf 9297933718055750565916) (lf 4094124083) (lf 4094124083)) (node (lf 2007237) (lf 8265105227498765598796) (lf 2007237) (lf 2007237)) (lf 16577880243)) (node (node (lf 105014032031895) (lf 3506559) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 7527055302971760164908) (lf 34638576082975) (lf 34638576082975)) (lf 15101305037) (lf 136905775456473)) (node (node (lf 1515697) (lf 138551888470140) (lf 1515697) (lf 1515697)) (node (lf 9445602264933327044768) (lf 7527136368864564609070) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1892581) (lf 17114816703)))) (node (node (node (node (lf 1204363) (lf 70926621089889) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 918813493921251344) (lf 130304812916909) (lf 130304812916909)) (node (lf 179227241070598) (lf 9371954891426951331886) (lf 179227241070598) (lf 179227241070598)) (lf 15638241477)) (node (node (lf 7600770206283894702214) (lf 3522841) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058213) (lf 9150512881256066826256) (lf 12685058213) (lf 12685058213)) (node (lf 12396716473473078771788) (lf 9371873836529263165504) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 17114734823)) (node (node (lf 963870385950048390) (lf 3473755) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810925) (lf 8264916051025648255006) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526963769431) (lf 9372081009808703979598) (lf 66526963769431) (lf 66526963769431)) (lf 16980549813)) (node (node (lf 18143888220177) (lf 878307491996762156) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200686117023) (lf 7600923344060025405484) (lf 140200686117023) (lf 140200686117023)) (lf 17114587351) (lf 17114816699))) (node (node (node (lf 9597689991) (lf 141304224686305) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 6641602564839673528336) (lf 4362477615) (lf 4362477615)) (node (lf 13893214411) (lf 8264979114614571089974) (lf 13893214411) (lf 13893214411)) (lf 8121098345)) (node (node (lf 114910844559503) (lf 3227955) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802505322675) (lf 963856087935844376) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085556937) (lf 963882483865796684) (lf 123709085556937) (lf 123709085556937)) (lf 1144046262184165550)) (node (node (lf 12550627475) (lf 3244397) (lf 12550627475) (lf 12550627475)) (node (lf 106115557138605) (lf 9150422816960100646942) (lf 106115557138605) (lf 106115557138605)) (node (lf 16711885001) (lf 1163278) (lf 16711885001) (lf 16711885001)) (lf 140204444672215)) (node (node (lf 1008911880453079196) (lf 1008906383028650038) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (lf 106390194929469984315408416) (lf 139105067180221))) (node (node (node (lf 3020136465) (lf 3219847) (lf 3020136465) (lf 3020136465)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 9298023806540972556346) (lf 130306155323589) (lf 130306155323589)) (lf 2056427)) (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 1144031961552699416) (lf 8120705081) (lf 8120705081)) (node (lf 16309215443) (lf 1144031966519083094) (lf 16309215443) (lf 16309215443)) (lf 141303419347153)) (node (node (lf 34636831121423) (lf 3228023) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356244535) (lf 9298086841542593069086) (lf 35738356244535) (lf 35738356244535)) (lf 1728715) (lf 2039929)) (node (node (lf 401417) (lf 1135012670153392192) (lf 401417) (lf 401417)) (node (lf 141300197744801) (lf 9372026947921477763116) (lf 141300197744801) (lf 141300197744801)) (lf 8302034753247350751392) (lf 14093889002893577470046))) (node (node (node (lf 9961593105864873598982) (lf 3211535) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929061900174174208146) (lf 9298023783451228373008) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14966989007) (lf 918844288031883328) (lf 14966989007) (lf 14966989007)) (lf 132507057823949)) (node (node (lf 47832447000599) (lf 3359055) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528627387) (lf 9371729701549977747484) (lf 138001528627387) (lf 138001528627387)) (node (lf 5973401623) (lf 9150666036628746534988) (lf 5973401623) (lf 5973401623)) (lf 2007157)) (node (node (lf 122608365592727) (lf 774708755769425936) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216672815) (lf 9297942734051098345516) (lf 69823216672815) (lf 69823216672815)) (lf 2072797) (lf 136905641107641)) (node (node (lf 1908921) (lf 1008919577168183374) (lf 1908921) (lf 1908921)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (lf 1876131) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 155655) (lf 70927023808625) (lf 155655) (lf 155655)) (node (lf 7181131821) (lf 1144027568137027662) (lf 7181131821) (lf 7181131821)) (node (lf 178127595151364) (lf 1008916279371497518) (lf 178127595151364) (lf 178127595151364)) (lf 1925315)) (node (node (lf 113809185431687) (lf 3375377) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412517) (lf 1080973871396290576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1144024269400817728) (lf 1712209) (lf 1712209)) (lf 130307497500845)) (node (node (lf 84023517546408279848181778) (lf 3293521) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 855787295844221082) (lf 963880281889751068) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610110881943) (lf 8855401038958056620110) (lf 122610110881943) (lf 122610110881943)) (lf 13724936103172250681396)) (node (node (lf 8191210140627843104910) (lf 1080953530431176720) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856891422) (lf 7084369473998944649260) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6510338135) (lf 9445854497302812229816))) (node (node (node (lf 7158066364012550996100) (lf 116061638510494949099438144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129754989985965) (lf 1134986279256260624) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912455598217) (lf 9372062977818008420398) (lf 114912455598217) (lf 114912455598217)) (lf 15369543845)) (node (node (lf 1187857) (lf 3244321) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 9371909838938003128336) (lf 31339772796951) (lf 31339772796951)) (node (lf 12396716473473078755344) (lf 8855446067257749012544) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16174932143)) (node (node (lf 10330573028833030774806) (lf 3490145) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 95509714816837451367415836) (lf 900815593589293086) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1549291054346977304) (lf 9372062999808240975958) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 66528440148023)) (node (node (lf 53330676293657) (lf 878307492130979886) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551866527) (lf 9298023798844391161900) (lf 140200551866527) (lf 140200551866527)) (lf 9371954918370892693662) (lf 70926889607285))) (node (node (node (lf 747680011046158471) (lf 141303956119745) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11879702701) (lf 7527046280379342618640) (lf 11879702701) (lf 11879702701)) (node (lf 15772246155) (lf 8855364996966898057270) (lf 15772246155) (lf 15772246155)) (lf 15638241481)) (node (node (lf 936845490254913678) (lf 3195197) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 135802505322647) (lf 1116987273641295896) (lf 135802505322647) (lf 135802505322647)) (node (lf 132506252353737) (lf 1144026468960944204) (lf 132506252353737) (lf 132506252353737)) (lf 13577380161132188991568)) (node (node (lf 4093911069) (lf 3375473) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472861) (lf 9150449838557864919070) (lf 139101174472861) (lf 139101174472861)) (node (lf 761931) (lf 1556542) (lf 761931) (lf 761931)) (lf 140204310421719)) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 96716463925156082222497824) (lf 9150512896649229615148) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 123710025113761) (lf 139104664527069))) (node (node (node (lf 1207006484530069508) (lf 3293443) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 11289920815357227335731) (lf 8264961079325340647440) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1062963875027697860) (lf 1117002671233892410) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 68727060930637)) (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 12953526453) (lf 6420178592157042720796) (lf 12953526453) (lf 12953526453)) (node (lf 1810649) (lf 1135039060915486832) (lf 1810649) (lf 1810649)) (lf 7986896947)) (node (node (lf 105014166282395) (lf 3424633) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356211743) (lf 9371954882630858309662) (lf 35738356211743) (lf 35738356211743)) (lf 2056347) (lf 113643749955258445145505848)) (node (node (lf 1515687) (lf 113263120769102) (lf 1515687) (lf 1515687)) (node (lf 141300197728417) (lf 7084387489496965791790) (lf 141300197728417) (lf 141300197728417)) (lf 843877) (lf 17249067259)))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 1204357) (lf 1204357)) (node (lf 163834346553388) (lf 1135030262339436640) (lf 163834346553388) (lf 163834346553388)) (node (lf 112713432342661) (lf 8265069182209072152622) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850)) (node (node (lf 96217938911371) (lf 3227927) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058227) (lf 8265060158517142978576) (lf 12685058227) (lf 12685058227)) (node (lf 62128917192783) (lf 9150503900445091135552) (lf 62128917192783) (lf 62128917192783)) (lf 8855504637150434525356)) (node (node (lf 118208171532435) (lf 3178841) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126003273486450842) (lf 9371954881531346681884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108007568621101266) (lf 9298167932724164952142) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 136905641320629)) (node (node (lf 18144022470681) (lf 927848736225869854) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691405495) (lf 8264979109117012951084) (lf 106115691405495) (lf 106115691405495)) (lf 6376054863) (lf 2056315))) (node (node (node (lf 1122437) (lf 141304359002305) (lf 1122437) (lf 1122437)) (node (lf 12819243183) (lf 6346391609265000529936) (lf 12819243183) (lf 12819243183)) (node (lf 1044953874766045380) (lf 927851486481334324) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 974951)) (node (node (lf 44532435656719) (lf 3195179) (lf 44532435656719) (lf 44532435656719)) (node (lf 65425170161687) (lf 9371954874934276915216) (lf 65425170161687) (lf 65425170161687)) (node (lf 114912858316945) (lf 9150666030031676768320) (lf 114912858316945) (lf 114912858316945)) (lf 17114652847)) (node (node (lf 3959660571) (lf 3195235) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 9371729702649489375262) (lf 106115557187741) (lf 106115557187741)) (node (lf 14564384969) (lf 9298276029010826690656) (lf 14564384969) (lf 14564384969)) (lf 113039213253971786519461942)) (node (node (lf 123705863954589) (lf 927848737299611694) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551768223) (lf 963880282963492908) (lf 140200551768223) (lf 140200551768223)) (lf 70925010280481) (lf 70926889558077))) (node (node (node (lf 9731907717) (lf 9482770506747171569856) (lf 9731907717) (lf 9731907717)) (node (lf 12953460909) (lf 8855211853688846254096) (lf 12953460909) (lf 12953460909)) (node (lf 5436448837) (lf 9150593966940080570422) (lf 5436448837) (lf 5436448837)) (lf 9150666052579048063176)) (node (node (lf 3422740499) (lf 3326269) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 1135012667535654936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855378520966094717072) (lf 1117005970708299854) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16175177961)) (node (node (lf 12684861595) (lf 3178869) (lf 12684861595) (lf 12684861595)) (node (lf 7084401006900703232156) (lf 1008916278297755678) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1810635) (lf 1933420) (lf 1810635) (lf 1810635)) (lf 135805189939383)) (node (node (lf 8412526040113556504708) (lf 918839888039215168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268019740704) (lf 9371909854331165917228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 123709890961569) (lf 9445872513900345131196))) (node (node (node (lf 43432789811215) (lf 3178765) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816485367955) (lf 9150422809263519252496) (lf 102816485367955) (lf 102816485367955)) (node (lf 1695823) (lf 9371909862027747311674) (lf 1695823) (lf 1695823)) (lf 110016824881924623630630956)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7084324429206577840156) (lf 1531963) (lf 1531963)) (node (lf 16443482309) (lf 8855365009061525962828) (lf 16443482309) (lf 16443482309)) (lf 16443662515)) (node (node (lf 105014166282383) (lf 3416479) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 9372062969021915398174) (lf 69823350956063) (lf 69823350956063)) (lf 8389402717) (lf 136905775554745)) (node (node (lf 1515685) (lf 123158725681248) (lf 1515685) (lf 1515685)) (node (lf 9445602264933595545776) (lf 9297996778346138517550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 942183) (lf 17249067199)))) (node (node (node (node (lf 1204359) (lf 70926889525345) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 1144046259834699888) (lf 7315365933) (lf 7315365933)) (node (lf 6912925775) (lf 8855446057362144362542) (lf 6912925775) (lf 6912925775)) (lf 7852564549)) (node (node (lf 113810124955783) (lf 3375385) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443154611) (lf 7896134284241535614992) (lf 16443154611) (lf 16443154611)) (node (lf 53331750395921) (lf 8855365002464456196160) (lf 53331750395921) (lf 53331750395921)) (lf 17114734827)) (node (node (lf 819742003734659206) (lf 3293529) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064504349) (lf 6862963501421172195358) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108007568621101206) (lf 9372026966613175435342) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 139104933028021)) (node (node (lf 35736342749209) (lf 837764099630121004) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117047) (lf 9371783753541599313964) (lf 140200686117047) (lf 140200686117047)) (lf 17114603743) (lf 16980599019))) (node (node (node (lf 1543626759) (lf 141304224751857) (lf 1543626759) (lf 1543626759)) (node (lf 12819226767) (lf 8855148803294062952464) (lf 12819226767) (lf 12819226767)) (node (lf 1044953874766045320) (lf 8265069185507607035956) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 2023655)) (node (node (lf 114908697059465) (lf 3326251) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505339063) (lf 9298275985030361579536) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353743) (lf 9372062987713613070400) (lf 132506252353743) (lf 132506252353743)) (lf 1144046262452797614)) (node (node (lf 10671579283) (lf 3342691) (lf 10671579283) (lf 10671579283)) (node (lf 103916399599773) (lf 900822190659158046) (lf 103916399599773) (lf 103916399599773)) (node (lf 136903762043081) (lf 9372063014101892137072) (lf 136903762043081) (lf 136903762043081)) (lf 140204444672243)) (node (node (lf 123708011454621) (lf 1080971124630487086) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751483038) (lf 1135017068803883052) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 106390194929471084095537184) (lf 141304224768237))) (node (node (node (lf 10403045515) (lf 3162371) (lf 10403045515) (lf 10403045515)) (node (lf 16174817457) (lf 7084333429808762830864) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323595) (lf 8265006138411358617658) (lf 130306155323595) (lf 130306155323595)) (lf 1941739)) (node (node (lf 1269907) (lf 3277119) (lf 1269907) (lf 1269907)) (node (lf 3825655833) (lf 1144026463994478616) (lf 3825655833) (lf 3825655833)) (node (lf 1522279351986053138) (lf 1080981571735781462) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 17248952529)) (node (node (lf 1302559) (lf 3342709) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 7896134291938117009438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1827019) (lf 9150697582724241866934)) (node (node (lf 15503646887) (lf 1008913531800387648) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744829) (lf 9371954890327439704108) (lf 141300197744829) (lf 141300197744829)) (lf 141302345441441) (lf 9445872510601273245884))) (node (node (node (lf 9961593097067841052678) (lf 3293453) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 6863008549520194945170) (lf 8265006115321614434320) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6375989263) (lf 9371954898024021098554) (lf 6375989263) (lf 6375989263)) (lf 110016824881924623227781164)) (node (node (lf 30238650343447) (lf 3260743) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341811) (lf 9371720694350722990108) (lf 4228341811) (lf 4228341811)) (node (lf 1098999269854691524) (lf 8855401037858544992332) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16846315699)) (node (node (lf 105014032031887) (lf 3539327) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 7600842279266732589100) (lf 69823216705583) (lf 69823216705583)) (lf 16980386013) (lf 136905775325369)) (node (node (lf 1450121) (lf 139651400097918) (lf 1450121) (lf 1450121)) (node (lf 9445602263833815416992) (lf 7600923345159537033262) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1925349) (lf 17114783967)))) (node (node (node (node (lf 1335435) (lf 70926621089857) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 927820693310210064) (lf 130304812884133) (lf 130304812884133)) (node (lf 179227241136134) (lf 9150666020136072118318) (lf 179227241136134) (lf 179227241136134)) (lf 16443613413)) (node (node (lf 7600842263877932630150) (lf 3375389) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220149) (lf 9298086833846011674640) (lf 16443220149) (lf 16443220149)) (node (lf 12396644407632502292496) (lf 8265105220901695832128) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16175128783)) (node (node (lf 7896026205551422750854) (lf 3318163) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723570810909) (lf 8855211861385427648542) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287348761) (lf 9150593984532266614870) (lf 53332287348761) (lf 53332287348761)) (lf 9298276040563618513076)) (node (node (lf 35736342732825) (lf 109962706837548) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309487) (lf 7896071249239915102252) (lf 105015911309487) (lf 105015911309487)) (lf 14967038111) (lf 16846315707))) (node (node (node (lf 10134560903) (lf 141304224686273) (lf 10134560903) (lf 10134560903)) (node (lf 3288719377) (lf 6715389541134645952528) (lf 3288719377) (lf 3288719377)) (node (lf 15772262603) (lf 9150422830154240180278) (lf 15772262603) (lf 15772262603)) (lf 16712016103)) (node (node (lf 114910844690577) (lf 3277107) (lf 114910844690577) (lf 114910844690577)) (node (lf 100617327796375) (lf 963857187447488536) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178579145) (lf 1008918480139583564) (lf 132505178579145) (lf 132505178579145)) (lf 1144042963649282222)) (node (node (lf 12550627467) (lf 3260781) (lf 12550627467) (lf 12550627467)) (node (lf 106115557138589) (lf 7600923336363444011038) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904298930377) (lf 1228822) (lf 136904298930377) (lf 136904298930377)) (lf 140204444672183)) (node (node (lf 8265006124671624773776) (lf 864793393975787578) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356260897) (lf 8855355984270085161004) (lf 35738356260897) (lf 35738356260897)) (lf 123710025179345) (lf 141304224719085))) (node (node (node (lf 5167620113) (lf 3227907) (lf 5167620113) (lf 5167620113)) (node (lf 32439284441139) (lf 9150368766067990708240) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960662733) (lf 9371810782835944980538) (lf 130306960662733) (lf 130306960662733)) (lf 1925323)) (node (node (lf 12013723795) (lf 3506497) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 1080987063388209176) (lf 8120639513) (lf 8120639513)) (node (lf 1777875) (lf 1080987069293920352) (lf 1777875) (lf 1777875)) (lf 9445818463007429755056)) (node (node (lf 34636696838159) (lf 3252619) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356244527) (lf 9371909846634584522782) (lf 35738356244527) (lf 35738356244527)) (lf 2056403) (lf 70926621139061)) (node (node (lf 860209) (lf 1144019869408149568) (lf 860209) (lf 860209)) (node (lf 106115557171361) (lf 9298276000423524368428) (lf 106115557171361) (lf 106115557171361)) (lf 9445746397716005191840) (lf 14093889002893577470014))) (node (node (node (lf 96216999387275) (lf 3244303) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929061901273685835922) (lf 9371810759746200797200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448463) (lf 963880284305670208) (lf 14027448463) (lf 14027448463)) (lf 139104396091597)) (node (node (lf 47830836371475) (lf 3490127) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916399648923) (lf 900825489059872796) (lf 103916399648923) (lf 103916399648923)) (node (lf 65426915254295) (lf 9298239989218691383372) (lf 65426915254295) (lf 65426915254295)) (lf 68727329415221)) (node (node (lf 122608365592719) (lf 878296495001272336) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216672799) (lf 9371729710346070769708) (lf 69823216672799) (lf 69823216672799)) (lf 1810589) (lf 141303956185305)) (node (node (lf 1908873) (lf 1008919579315667022) (lf 1908873) (lf 1908873)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (lf 1925351) (lf 2105473))))) (node (node (node (node (node (lf 141838207991812) (lf 70927023808609) (lf 141838207991812) (lf 141838207991812)) (node (lf 163831125229612) (lf 1080987066810892384) (lf 163831125229612) (lf 163831125229612)) (node (lf 1459221259950268420) (lf 1144024268192858158) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1925283)) (node (node (lf 96217938927759) (lf 3522833) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447603) (lf 1117002668415320080) (lf 103916265447603) (lf 103916265447603)) (node (lf 53331750412365) (lf 7600977398250670227520) (lf 53331750412365) (lf 53331750412365)) (lf 139104127393965)) (node (node (lf 84023517546404981246148614) (lf 3342673) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004373065261234) (lf 9150512887853136592924) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804250415255) (lf 9371909873022863589454) (lf 135804250415255) (lf 135804250415255)) (lf 13724918087124272316468)) (node (node (lf 8191210140627843072142) (lf 1080971122617221136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608856825886) (lf 9150404810258172526636) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 6510338127) (lf 9187586568371679461560))) (node (node (node (lf 1089541) (lf 141304359002361) (lf 1089541) (lf 1089541)) (node (lf 129754989961380) (lf 6346382602065745772560) (lf 129754989961380) (lf 129754989961380)) (node (lf 119310502109321) (lf 9372080992216517935150) (lf 119310502109321) (lf 119310502109321)) (lf 9003074085041038983332)) (node (node (lf 1140973577) (lf 3277089) (lf 1140973577) (lf 1140973577)) (node (lf 34638307680279) (lf 8855446040869469945872) (lf 34638307680279) (lf 34638307680279)) (node (lf 114912858317001) (lf 9150593972437638709312) (lf 114912858317001) (lf 114912858317001)) (lf 17114685647)) (node (node (lf 10330573028832560988168) (lf 3514795) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 95509714830349899516968988) (lf 8264925058224903012382) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1549304248486510616) (lf 9150666047623862812768) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 69826975031351)) (node (node (lf 87046201075363972919820304) (lf 109962841055278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015642808479) (lf 9371810775139363586092) (lf 105015642808479) (lf 105015642808479)) (lf 1843297) (lf 68727732084845))) (node (node (node (lf 1677860873) (lf 141303419248833) (lf 1677860873) (lf 1677860873)) (node (lf 12953460911) (lf 7600833256674315042832) (lf 12953460911) (lf 12953460911)) (node (lf 8634004080183119200394) (lf 9371873831031705026614) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712081641)) (node (node (lf 7674638256168252850312) (lf 3244349) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968320663) (lf 1008901980485435416) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085524113) (lf 963883583377424462) (lf 123709085524113) (lf 123709085524113)) (lf 13577380161132188794928)) (node (node (lf 10478164998020239958042) (lf 3457393) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100905971885) (lf 9298023791147809767454) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584825608356753915930) (lf 1605700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421687)) (node (node (lf 1466531) (lf 1080966176089964602) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 9298086849239174463532) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 141302345490593) (lf 139104664527037))) (node (node (node (lf 1207006484530167824) (lf 3318163) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 11289920815357093109778) (lf 7084387473004291375120) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1062970472298815690) (lf 1144024268998164538) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 68727060930605)) (node (node (lf 1482909) (lf 3227973) (lf 1482909) (lf 1482909)) (node (lf 16711622837) (lf 7084261378811794538524) (lf 16711622837) (lf 16711622837)) (node (lf 16443449541) (lf 1144046260170244208) (lf 16443449541) (lf 16443449541)) (lf 16577896691)) (node (node (lf 88521357582479) (lf 3449251) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956087) (lf 9150666011339979096094) (lf 69823350956087) (lf 69823350956087)) (lf 9224371956932425629850) (lf 141303956300021)) (node (node (lf 1368201) (lf 113263121031246) (lf 1368201) (lf 1368201)) (node (lf 141300197695649) (lf 7600896323561772761134) (lf 141300197695649) (lf 141300197695649)) (lf 876645) (lf 17249067255)))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 1335429) (lf 1335429)) (node (lf 163834346553390) (lf 1144037461594194016) (lf 163834346553390) (lf 163834346553390)) (node (lf 15369576645) (lf 8855364992568851546158) (lf 15369576645) (lf 15369576645)) (lf 1876069)) (node (node (lf 113810124955787) (lf 3277079) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460787) (lf 8855355968876922372112) (lf 134702859460787) (lf 134702859460787)) (node (lf 53331750412305) (lf 9298077853035035983936) (lf 53331750412305) (lf 53331750412305)) (lf 9298240007368015970476)) (node (node (lf 100615985488007) (lf 3211609) (lf 100615985488007) (lf 100615985488007)) (node (lf 1126004372998078618) (lf 9372026939125384740892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 999917878962176150) (lf 9371954909019137376334) (lf 999917878962176150) (lf 999917878962176150)) (lf 139104664576181)) (node (node (lf 18144022470673) (lf 1008913529518686238) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115691405471) (lf 8855274919476792344620) (lf 106115691405471) (lf 106115691405471)) (lf 8523604047) (lf 8523833403))) (node (node (node (lf 1351813) (lf 141304358969585) (lf 1351813) (lf 1351813)) (node (lf 11879702671) (lf 7084261372214724771856) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211803272) (lf 963880283500363828) (lf 972891882211803272) (lf 972891882211803272)) (lf 843815)) (node (node (lf 5436088337) (lf 3244331) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 9150666003643397701648) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573321) (lf 9298239982621621616704) (lf 123709085573321) (lf 123709085573321)) (lf 15503843503)) (node (node (lf 10671595675) (lf 3228003) (lf 10671595675) (lf 10671595675)) (node (lf 139101174472891) (lf 7600878300367170224158) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711885015) (lf 9372063005305799114848) (lf 16711885015) (lf 16711885015)) (lf 113038991888536552793096246)) (node (node (lf 106113677910161) (lf 1008901984982138926) (lf 106113677910161) (lf 106113677910161)) (node (lf 7084410014100092207262) (lf 1008916279237279788) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 70925010214945) (lf 70926889492541))) (node (node (node (lf 13490004101) (lf 9482770506746634698944) (lf 13490004101) (lf 13490004101)) (node (lf 11879686289) (lf 9150359758868735950864) (lf 11879686289) (lf 11879686289)) (node (lf 7315529805) (lf 9298167919530025418806) (lf 7315529805) (lf 7315529805)) (lf 1925227)) (node (node (lf 3422773267) (lf 3162431) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 1144019866924613656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966672) (lf 1135020369217814606) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17248952557)) (node (node (lf 12684894365) (lf 3195253) (lf 12684894365) (lf 12684894365)) (node (lf 9298023808194401697964) (lf 1144024267119116318) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2056413) (lf 1998964) (lf 2056413) (lf 2056413)) (lf 9372063017957968363734)) (node (node (lf 12282355879) (lf 918841539252813888) (lf 12282355879) (lf 12282355879)) (node (lf 106115691421881) (lf 8855446056262632734764) (lf 106115691421881) (lf 106115691421881)) (lf 123709890896033) (lf 9445872513900345000124))) (node (node (node (lf 43433863553039) (lf 3195149) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816619585683) (lf 900825488254566416) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465227) (lf 8855446063959214129210) (lf 5436465227) (lf 5436465227)) (lf 110016382146554406048989228)) (node (node (lf 17044108140563) (lf 3162439) (lf 17044108140563) (lf 17044108140563)) (node (lf 34638710399027) (lf 900814493943431196) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810629) (lf 9150512914241415659596) (lf 1810629) (lf 1810629)) (lf 16846348531)) (node (node (lf 122606352326799) (lf 3359103) (lf 122606352326799) (lf 122606352326799)) (node (lf 34638576148511) (lf 6862972516317008347180) (lf 34638576148511) (lf 34638576148511)) (lf 6510321693) (lf 141303956299993)) (node (node (lf 1351817) (lf 131954818703472) (lf 1351817) (lf 1351817)) (node (lf 9445602264933595545760) (lf 9371783754641110941742) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 942187) (lf 17114816759)))) (node (node (node (node (lf 1335431) (lf 70926889525313) (lf 1335431) (lf 1335431)) (node (lf 892973) (lf 774698303697911824) (lf 892973) (lf 892973)) (node (lf 179227241136206) (lf 9150593962542034059310) (lf 179227241136206) (lf 179227241136206)) (lf 15906709733)) (node (node (lf 113811198828687) (lf 3408153) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685090997) (lf 8265069165716397735952) (lf 12685090997) (lf 12685090997)) (node (lf 62127843418129) (lf 9150512907644345892928) (lf 62127843418129) (lf 62127843418129)) (lf 16175161551)) (node (node (lf 963857191810515078) (lf 3342681) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570860061) (lf 7084324430306089467934) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108007568553951382) (lf 9298276019115222040654) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114405)) (node (node (lf 53328528793625) (lf 878304193461829676) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691307167) (lf 900825490133614636) (lf 106115691307167) (lf 106115691307167)) (lf 15101321375) (lf 16980598971))) (node (node (node (lf 122887) (lf 141304224751841) (lf 122887) (lf 122887)) (node (lf 855780697969049742) (lf 9297870661063897497616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8560262142083443753096) (lf 9371909858729212428340) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1892519)) (node (node (lf 97317584773263) (lf 3162419) (lf 97317584773263) (lf 97317584773263)) (node (lf 135802102669463) (lf 9372062961325334003728) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085573265) (lf 9372081002112122585152) (lf 123709085573265) (lf 123709085573265)) (lf 1080992568866095278)) (node (node (lf 10671579275) (lf 3178861) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021037) (lf 8264979101420431556638) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272265) (lf 9372081028500401651824) (lf 15101272265) (lf 15101272265)) (lf 136905775538391)) (node (node (lf 864779649745649808) (lf 918833290969448500) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9371810785588483047582) (lf 1144024268058640428) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106390194929471084095471648) (lf 141304224768189))) (node (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 7600842263873569800208) (lf 16174686353) (lf 16174686353)) (node (lf 130305886871749) (lf 8855301948771138011194) (lf 130305886871749) (lf 130305886871749)) (lf 16846266603)) (node (node (lf 1466515) (lf 3326271) (lf 1466515) (lf 1466515)) (node (lf 3825639449) (lf 1008919572671741976) (lf 3825639449) (lf 3825639449)) (node (lf 1761491) (lf 1117010368754810966) (lf 1761491) (lf 1761491)) (lf 17248952497)) (node (node (lf 18144022421519) (lf 3162487) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808193998979228) (lf 8265069173412979130398) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056415) (lf 9372063017957162926262)) (node (node (lf 8486322024707295297670) (lf 1080969474624847936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389089) (lf 9150666019036560490540) (lf 106115691389089) (lf 106115691389089)) (lf 141302345375905) (lf 2089087))) (node (node (node (lf 9961593105863934074886) (lf 3326221) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8929061901273753084066) (lf 8855301925681393827856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12322848423588720623630) (lf 9298239979323086733370) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139104396091627)) (node (node (lf 47830836387863) (lf 3293511) (lf 47830836387863) (lf 47830836387863)) (node (lf 105016045559987) (lf 7084333436405832597532) (lf 105016045559987) (lf 105016045559987)) (node (lf 1761367) (lf 8855446073854818779212) (lf 1761367) (lf 1761367)) (lf 16309182643)) (node (node (lf 105014031999119) (lf 3178881) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 8264925065921484406828) (lf 69823216705567) (lf 69823216705567)) (lf 15101304989) (lf 141303956283625)) (node (node (lf 1908913) (lf 963882481382768716) (lf 1908913) (lf 1908913)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (lf 1990885) (lf 17114783935)))) (node (node (node (node (lf 1597579) (lf 70926620958785) (lf 1597579) (lf 1597579)) (node (lf 103365905588388) (lf 963849490866044944) (lf 103365905588388) (lf 103365905588388)) (node (lf 1468229559387799558) (lf 9298239972726016966702) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 15906676933)) (node (node (lf 7600842271574581174410) (lf 3391773) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443154597) (lf 9371873810140984098832) (lf 16443154597) (lf 16443154597)) (node (lf 12396716465226540220432) (lf 9150548936441364922432) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16175128751)) (node (node (lf 48930482233367) (lf 3375457) (lf 48930482233367) (lf 48930482233367)) (node (lf 95507501207548606221221916) (lf 9150359766565317345310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 66526426882073) (lf 9371954913417183887446) (lf 66526426882073) (lf 66526426882073)) (lf 2023543)) (node (node (lf 53328528777241) (lf 837765199141748782) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309471) (lf 8265006130714777223212) (lf 105015911309471) (lf 105015911309471)) (lf 17114587343) (lf 16846250171))) (node (node (node (lf 10134610055) (lf 141304224555201) (lf 10134610055) (lf 10134610055)) (node (lf 4362477585) (lf 6862963493724590800912) (lf 4362477585) (lf 4362477585)) (node (lf 13758980235) (lf 8265006136212335362102) (lf 13758980235) (lf 13758980235)) (lf 15638257865)) (node (node (lf 792721505079378056) (lf 3309875) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 135801968418983) (lf 837764092583575576) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912724066449) (lf 1080976074177642572) (lf 114912724066449) (lf 114912724066449)) (lf 1974385)) (node (node (lf 6862900449933387776138) (lf 3309933) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472885) (lf 7896071241543333707806) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117015867454570696) (lf 1310752) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775440087)) (node (node (lf 1008911880453079184) (lf 878307492936286266) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 70922862583869) (lf 9371864818334892130348) (lf 70922862583869) (lf 70922862583869)) (lf 141302345490649) (lf 141304224719037))) (node (node (node (lf 5167751185) (lf 3252619) (lf 5167751185) (lf 5167751185)) (node (lf 30240126951443) (lf 9371729694952907980816) (lf 30240126951443) (lf 30240126951443)) (node (lf 130306960629957) (lf 927851486883987514) (lf 130306960629957) (lf 130306960629957)) (lf 1941613)) (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 1135030259721961496) (lf 12416639157) (lf 12416639157)) (node (lf 1728709) (lf 1117015866312949856) (lf 1728709) (lf 1728709)) (lf 1990771)) (node (node (lf 86441664369572614550798358) (lf 3277175) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356244511) (lf 8855446048566051340318) (lf 35738356244511) (lf 35738356244511)) (lf 1728667) (lf 66528440393817)) (node (node (lf 89464347826477860477239304) (lf 1144021520621748288) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 141300197728441) (lf 9372062976718496792620) (lf 141300197728441) (lf 141300197728441)) (lf 9445746397716005126304) (lf 115457138711704186634616894))) (node (node (node (lf 113809185431691) (lf 3260687) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482805) (lf 918844284810657808) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 1008916280579457088) (lf 13893197967) (lf 13893197967)) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 3178833) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 8265006121918684200988) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986667543) (lf 9298276018015710412876) (lf 7986667543) (lf 7986667543)) (lf 68727597867061)) (node (node (lf 7010483411371519295630) (lf 963859940119330832) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216607263) (lf 7084360466799689891884) (lf 69823216607263) (lf 69823216607263)) (lf 16980353229) (lf 141303956054201)) (node (node (lf 8560118009300832780424) (lf 1080977173353726030) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 178127595208773) (lf 9371810776238875213870) (lf 178127595208773) (lf 178127595208773)) (lf 1990887) (lf 70927023841393))))))
set_option maxRecDepth 524288 in
private def p529960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11447304dbb88da106401b847d1a75071e15382ad1a8235440e38dba8233168c2cd81189d77153c2a486350ff52ba6376871c95cb3aec5728afb06d22ba2572c36b06da2b9275dcb0315ee0dfc5734eb982720e7c1854277857609da75bc1c701be04cc13d4eb5823234f2759ceb11a6a203c6934eb1903e202469548b7916e25a44614eab9a8a1acc35c86311d553abe40087ff19b93ab60aa817702d234ec69f80a900e93aae3598637045a07fa754c5e704193a9e154872a9d4b0e6c1ca8114871f0e3c6a24ea3805a00f40294ea1838e1bb4306485785e6215c45b82669d3f255c42b88c1921a148a456c07710b721ec42d88ad041521ae43588c09d3b1afc2524e9b8a463a66472896b121d0f561ea8d449d2f25744a8488390d6220a73ac8bd042e39d2431c86310fd10f621e843b0d6539de73b826890bf24ec42f89510e013a5610688b590d622d2749c61d0f8e0a7438e4e9194161cf44dd4e8f8b2a39321d0c7350e8e313206bc6ed052a035c0e38d5d074209ea746c7670dce0a743df871c829f0f940a781ba9d17071c6a04e89915a25ac4684e87823e2b226f0c2a3055a0aac3c2cd451bc235023c0c78103f61e12735c2fb0f7639aa04dc09b1a753a163808e8391d2250c4a94e8181ae350270fc5730bb215542334df5838e1bb46fa48899c3e2222702c857116d1bce3798e0482cb059469f4e7f92ae25a447148bb92ba22ea73ec87f1286235273dc651042a083270cce1912ad24f6431893c9cf3194410a82f31bca39de738820c9ceb0834739c863116139c645d895d115d39be3088937129a35843814e6d8f6618443718e549cd71bbc32b87a09cd31bcc7294e67829e34fa6b9c1c71ae53996179820c9cc70bb41064e61842e19ba72fc6511cbb085c1064e5b9a820aec6f0428d838e035c379828d04f1396637387670ea1395e3d98e5585061c22729c0d7038e0a3413d82fd05fe159a728c2bb1bba0c0418185669c9f09fc3834e4d8ae61762725c7af1c9308543394e478d7a12ac35a4e45823e16b42944e438c2a0ffa720c6e10ebe1ca26e2c6e11b8938fe23e86d5014138f6001800106fe0dec08540a18c6a1aea04fc09f0026028271dc93f10eb247443a484f8006000408f815902051f063e083e5109d38e6328820b0cde38de4558969126d38d621e843b0d7938ce2d4849c9c631ea43d98d531a86053c6bd4e2f8d661aec3278229041538b62d489158d82126a433c867122937c66f8866e9c57213c6a9485190a2354a274c4e91a8d24b66c7892c9c5325a44774e27854609a206cc0d901aa159a6bcc1c71af11b463688d4c8ed71dac6a54e2580ee388e47f887992d221e2710c8ef1c3f25a448647ed8fda351230fc61f1a99387627c85ab0ebe14a270dc8f70be2219c4994e1990ae25343804e1789be383a70acd43051a350208cc0d30231384e43e8e1192ba23ca707c65b0cba13bc2b34e0d8de63502705cd530daa3522704c66f0cd608443d183569c0f1e8c3804dcd85e637326eec1c701ae37726fdc3f70dbe1b8c6fd47598de637a43ac4e0585761d62701c87d111b2574446489390d6224a6fdcdfb1a9d38063ac8d509b9b000c6e64dff8c9212c421a4dfd8c3618940ff4dcd8dc637326fdc6230c1937e63d187a906a20f546a94df79a8237d606b828d05ee09ea6f9c4ff0839374e31a8dd2897312e46a44df18c2213ca6f7c6510be137b637086111bd7216c49685f09bbf35446ef8d449bd318a420d4de78ec61c026f2c0030dca09a2445c2691116378e4b588b89bc3035c0e3828d05ee09d2448c8671121377e31a87f70eb2180c35e4ddd8de609f26edc20d1bb321b46ebc969115537566ea88b29b470bcc6d14dd580ee220643388809ba71fdc35e4dd1850613ca6e7c22b00f537061778264807f1794019803f1b8234ea6e1c5e905de370a6e6c28304cd372e12780c29b9322b46e3c96b10f513ce2798d4e9b8b1d7c3974dc3819a364a6e0c473083500fe2f28033007e34f46dfc4fb083936c66d88d3c9b7b25ac4564dbb8de609e26dcc5e91b6f0bcc13343db87b634fa3b7c76f1aa136d632a86cf0d1536ce0aa80749b6300fc69d4daf8eba1cba434c86b10d136ae20d849b1b5623ba6d6c257018536ae4b488fe9b5336a46d58d0b103a324a6d5c81b1042325a6d4cd111a12207c64a4da784ea35026d2c169072206fa6d1c21304193686477841a9b3f1ccc6cec95f1b37250c47a43b7876e35126ccc6550d9e1ae2021c0431a7917562ea8d3e9b2b09246ca4d97950212646644d958092020c0614d85819a36126c9c2a704d136464568d8f92d623c26c6c0ab00ed362e00c80170c6a35ca149c28b052607fa6c4c5e7042208326c3c3bf0f5a0c826c2c2a71b070bd41344d818056359c2288d7f91da01a443bc86b10ed35f631a847d0da21ada36dc61d0db61ef43454d7b8bae0f940e04d7981ae00926bbc21900d135d636d8d4c9ae71bcc30647318f4619ca295c6e70c3a1832084c52b1a950416082800502111cb639685ed0e6135c66a687c11a8535be3168d6d88e600dc20d4d6b8842352c31680371ad313e420e4d678056359622886130805358e2f285eb0ce535862f485ef0ce5357e15182ab1a82071c3768d5d852a035c13c4d5b8572037408e4d598c2a355e22683fe9aab00fc05c81670135) (q (ReplayFast.packedGroup 6 0x1f423e9c65f06221bec3e9446987fa197c234446387fa12142314087810e34ea040c0811a75020e0418d3a835f06bc69f40bf80d6062c05f40c78316121403580c6819312140c580c8818b062c242806b01890306035848503160302061c06b090a030a6d6c06b090a36b225bc4b71a9136562428d94816734fc0598d3a896712cc6a444c98992352203fc07f1a7502d66a480b51a750ece1d98d4487730ee46a241538622062c0a9430b86220d64185430f86b2096c187430584b60d6418883048df31c7c12d86fb0df10c261ac831104b60c2223fc47f1a7512062408d3a812f025c69d448380d612142414095812a34ea044c0891a7502160428d3a811f023c69d408b811634ea04ec09d1a7509f613e8d40876b0ed46a24d999aa636646a6409f813e34ea29dc53b1a951c4e3898d4e8e2f1c5c6a744e39a9e138c6a544ed9a9e13b46a344f189e2353a277c4ef1a8d13862708d4e89bf137c6a344dd89ba352a272c4e51a9513d637d83fd0a3213d2208c4111a8d13ae6a784eb1a951c6e38d8d4e881f103c6a344e79a9e352c2738d468ea71d4c6a8474b8e9635423a6c74d1aa11d263a48d508e731ce46a8473d8e7a35423a3c7471aa10ade6a882b71a791d063a08d50859b1c7c076825b06b20b321d5c3ab1a893b7676e8d50821f043c69e42cb8e3e0d6412d82ca859f1c7c076825b059d0b4e07683590e3e096c169426b84d635021c6c38d1a8909c61388d40856b354415a8d44856735141598d3c8573351469e82b91a810e7e1cf8d44857f354415f8d40874f0e9c6a2439d873a35121d4c3a91a89212e4258d5282db351469f816d1a7508d66a282351a7511f669d847d1a9101060208d3a807700ec69d42d186b21c7c07682d0859303b41ac825b0591087e188821e87d3354c1f48d3e87c3350c1f08d3e845f08bc69d40b79a7e02dc69d43d19a860f446a2422d845a351236cc6d91a9102f669f80bd1a9102ee6a480bb1a750f8e6a983e31a8521364268d528e3b1c746a74db59aa636d46a6435386a6350a1a8c3511a850d3e1a78d428d171a2c6a646918d22353233fc67f1a991a1e3438d4c8d031a046a64dcb80d612146e5421d9a8608746a6421b9a9a086c6a142218cbe0c44110470f8e1e353a148c2911a810a566a082951a9d0a3e6a18d4f051e3502149cd4f05263502144c2891a810a8612d86fb06220a8238cc7191a9d0cce1998d42868f0d1c6a143498692350a19ec33d1a850cc61988d42853b353c14e8d42852f0a5c6a1429b8536350a19dc33b1a8509b61368d4082cb05946a243dd9a7e0f746a143d79a7e0f5c6a241a9835234fa733ce671a85173e6a485cf1a7d175e6a98d3f0bae35222e9cd3f1a92174c6a540b99a7e34ec05c8d489aab34fc69e8d3b1aaa35226bdcd431aa635246bd8d3e822b045469e4117822e34f23c3c5190df61c7c3c344358a32121421a443187fa121421846278df6197c1fe8626886714641fe8432885b146424283fd085910de28c83fd090a10da279c4f31a8d13462688d488827104c6a346338c66354231ac6351aa118e631c8d508dcf353c3738d5085830b046a84e0d9c1a35423fbcd510fee35126c5cd511b163502283cd3d1aa2141c6a542c59a7a35141628d508ed7353c3b58d5085fb350c17e8d40850f350c1438d40855f34f41578d40857735446a282bb1a810bde6a18d4105ee3512137c26f1a81356e6a28d3d1ab63502344c6891a990f261e48d4c8d1b1a346a644cf899e3522266c4cd1a9110262048d46895712ac6a444a989523522256c4ad1a91129e2538d48898313046a444c38986352222fcd4708be353222ccd4708b2352222bcd4708ae3532229cd4908a6351a22dcd471a92116c6a6467b8cf6353222ecd4d08ba352222acd4908aa3532342c6851a991a0e3418d4c897f12fc6a444678cbe1214233446b87fa197c242846a88c3197c1fe848508c1102e2058d46897b12f46a444bb89763522113c65f0622089a112c65f06220892022c0ed00d60112217c519090a0ff4217461f8c3e351a206c40d1a8d00c60188d468c47353c3118d4687ef0fdc6a344e989d2352a6becd4d1a7635446be8d4884f71bb4007800d05da0bc413d828f1a853bc627c8eea9ddf133c776c46d1dc5026604c8d3a85630ac415f81fe9dd7101476f8dba858334f41608d409dd30eac3fd856503093b9e4718406823b047469e4bd19016201467c866917a13b962028edf082d21264248d529dc71014770c41b1dbf38a4471453f8a7e352a181cd410606351213cc2791a81040e0ab81029dbb0ac46a049158896245276dc67b0db9396672c8d509db31ebc10a867486af0d5c6a14e4b8ca2392a0e3c2a3038d3b5e006800902e6045a76ac2c3056607fa769c96910a91d463a88d5087230e446a24ea59a8a3a9469e4ed1891a121c65f4ecf8ca219b23a7c74f1aa11d563aa8d509d9b18b420d4ecb8ca20822764c27b1a813b1e69e8155022d3b1637285f09d8717d42f987d90dab1b546a9411b823634f23f8c2af057a07fa1aac3551a851a4e6a887f11a891a3e32286490d190f2e31f86490d69031606281f501810f2634985f50d1d07661e481d907953b0613582c89d7f024c04680249d7b0a8c1538e81038d09d615c82748eaf17f4301874e8ea71d4c2ff87568dab1b543594e618c26) (ReplayFast.packedGroup 6 0x1bcc6a04e179d223542707cd431a9e3a4c6a64e099a86353c6a88e8d1aa537fe69f8e311a9137f628c8dfe9bbb35046ee8d508f83354c6a18d4d0f8234fa6fdce0f1a8d37e670b8d469af335e46a04dd19ba2351a6fbcdfd1a8d374e6a28dd31aa136966fd8d469aeb38246a14d6b9a8a37e46a147599a821d646a84d4b9a8637dc6a247858f0a350a2f1c51903161ff424285e2835b06b469f41b1836234fa0b4cd3f1a8a05a469e41779a7a35140bb8d3a82cf34fc69e81671a75177e3fe84850316177a2ecc5190ffa12142ec45dd8ffa062c28c85dc8bc3062c28c87fd090a17823fdc7fd0e3e0d643fd4183831603b41ac81828bb714640c584850bb50626076835900d606220c0c18b01da01ac0c04187831603b41ac806b030d17366a585cd1a7d172e6a585cb1aa517266a585c91a9106de0db8d3e905720ac6a943a5874a35120b8cd3d02e234ea0b9cd4502e634f20bacd4502ea34ea0b0cd3f02c234f20b1cd3f02c634ea3f2c7e51aa51fbe3f78d508fe71fcc6a2405780ae34ea02ac0551a750bfe6a182ff1a811e2e6a28d3f1b4a34f2180cd450602350217ccd4505f2350a17dcd4505f6350a049c0931a750eb61d68d4487470e8c6a2408d811a34ea048c0911a7501f603e8d3a8a1335442848d3c8227044c69e47458e8a354239dc73b1aa1145e38f80ed0a2d14ce2998d4a8a6314c46a545039a96140c69e4111822234f2286c5190e3e1432288c71f0a3203b4288450f81da146428745158a3203b438f851487630ec46a246fb8a321bec3fe878a8f071ff438f86fb0f051e263fe871f0a321e22418c8311aa520de41b8d52908321046a9473f8e7e35423a1c7431aa11e0628c86fb0e3e1ff43c047378e6e354239ac7351aa114e629c8d4a8a7b14f46a5452f8a5e352a29ac5351a9535766a08d5d1a9d1ba63748d4e8dd71bac6a747158e2a353a386c70d1a9d1dfe6a9877f1a951dd66a587751aa11dc66a887711aa50a6614c8d4e8517353c1458d408edb35443b68d4e8ef7353c3bd8d4a853f0a7c6a7423786b201ac11b4149829234fa0a6c14d1a85052e6a1814b1a7d0cd619a8d4282a305446a14827904e354a41dc83b1aa520a64148d528f6f350c3db8d528f6b354c3da8d4c8f9f1ff437d83110f9d1ee66a787b91a991f166a687c51a9d0ce619c8d428f7f350c6a987bf1a9d1f266a187c91a990d2e1a58d428f8f350c6a687c71a9d1eee6a187bb1a990cde19b8d428db7353c6a98d4d0db6352206fc0df1a8104360868d3c81b7036c69e40d381a634f206ecd3d01ba35021a6c34d1a8506160c5806b06b206120bfc18b01da01ac1ac817e857b34f415e8d40858735141618d3c858f35441638d3c846708cc69d4231846235123b9cd4b0ee635423bbcd530eee353a3b4cd4f0ed2354201ec03d1a7912be2578d488a6f14dc6a5452d8a5a352a263c4c71a91109e6a584271a8d10ae6a5842b1a9110a66a584291a9113162628d48884b35242128d468fdb35246b58d468a5735346a7852b1aa11bc63788d508ddf1bbc6a846f58dea350237bc6f71a811bb66a786ed1a8109ce1398d408d9b1b346a646778cee353233ec67d1a991b763fe84850cbe1b72258c4b11a9112d625a8d488e231c446a746798cf2353230cc6191a9d18766a7861d1a99185e30b8d4c8c4318846a646258c4a351a30dc61b1a8d1b5e36b8d528da71b4c6a646d18fda354a23cc4791a910c363688d4884b7096c188830c860f096c1888359060d016603580589abf357c6a744239a8e108c6a444219a9635242108d468447197c11147cb8ffa197c37d87ca8f9b1ff418886fb0cbe1f3232cc6591a99195e32b8d4c8cab19546a643f58ffa0c440c583f487270e4c6a243418682350a1a1c3431a850cae1958d4287e71ff40c5835907e5210e4218d52908b21146a9433f867e350a194c3291a850e6e1cd8d4487db1ff41ac831107d906ae0d58d3e836706cc69f4395872a35121eccd4507b2354a1e7cd43079e3512419c8331aa50cbe1978d4287d7062c1ac831107d50fbe3fe818b06b20c441f743f18ffa0d64188818b07e10d161a28d42836b06d469f43d39a8634fc1e98d4487bf354c1ef8d42865b0cb46a14397872e3512416c82d1aa50f9e6a983e71a7d211e4238d52907f20fc6a948399072354a1ccc3991a8906ee0dd8d3e837f06fc69f41bd837a34fa0e0c1c11a7d06e60dc8d3e89a7134c6a444cb8996352241ec83d1aa5214e4298d528fcf354c3f38d508f87354c3e18d42905f20bc6a945d59aa617546a54835906a354a1f2cd531a7e0f946a147679aa635443b38d4e8f7b354c6a687bd1a9d1de66a98d4b0ef2353a3becd530efa352a3f4cd451aa61fa46a8476f9aa61dbc6a546cf9aa61b3c6a643db9aa60f6c6a243d59aa60f546a14d719ae2354a3fccd531aea35222e8cd531a9617446a443af875e3512051c0a31a75171e6a985c71a7d1fae3f58d528feb1fd46a845059a96141469e417b9a8a05ec69e416b9a7e05ac69e41799a7a05e469d450b9a7a142c6a845c58ff235120becd4502fa34ea2e1cd3f0b8a35222e0cd4b0b8234fa0b7cd3f02de34ea23dc47b1a9116fe6a985c31a9116f66a985bf1a9511966a585bd1a910ff61fe84850cbe1192289c0ed0e3e146428947d58ffa1bec188865f0fa91f463fe865f0622))) (q (q (ReplayFast.packedGroup 6 0x12c02281a3032e290458b80c1010101160418093008a36c40888ac4834310c43248ba08223020c02280931b6211cc5cd8b970096028411e843b0342044211ec083008a024c6d88b97009602845cf8b99092636b45d041d38a762e5a0d0c0a5028211cc01984490876160424184671b2a36b4033859f0caa21b435a89690c523682041cb970096024c0508b9f0a4210d43258ba2808b2e5c11e8b970096024c0508b9f0026266c0e981a1162e06fc0dd80f7173a14d45d18045010a020c05b8b9b090e12345cc8ba10b02192416a86cf08ce155469e41a183a62e5c025809301422e7c0d08b9b091e2904022808085ab1b7433e8813174906860258045012904460dd810f8b42120a074c7ad0e15024e5cb86b90126043c5c282d502222e740d080e901422e7c0928585112a226c4b888e1121624a42d985430a021c9429d8ba281271ae40d080e901422e7c5c380b9012a29045cd80470126161c442888712e2238447d89290b66151423b4b8783422e5c215804503a608f65c280fb0a5a2e72058c859000d024e04980b1047a2dc22fec5fd000d1aee4b389648d73028407481bb028206fc5cf8b170b1606845cb84210a7612fc2648d8117462e645d0863b0ad6206c2d986c5124625244a345fd9b1e21620d0c0e901422e7c00a80091332148428e8b9717462e74025864b09ae10cc204840f03422c5c0df81bb017202f426484b30afa35045cd871300e22dc40738e6703a22dfc0e68dd1008a1c7c6d382790f2e180c3e9868c83431674287811081d302845cf8197162e03a408f851d02222e72074c0a1173e065c58b819f15da04bc0d18a410102012400a81a10b0212b426180bf02a62e8412480e9170e0d2635d85fd0d7103a60978999101620545d38ba50b460d2419c8181030a09d43fb80e909d506860508b9f032e2c5c0cf8aed025e068c5208081002a26640d08b9b096612e42d08ba1030206142be8111021e2e7429f8b851a821c4c6a2880b174e0e943c88b890f9e0d245bf825d04e935163b788270e4e2e9a6a0cba117322e945ebc665079106860508b9f032e2c5c0cf8aed025e068c520846d03422f5c70584ca97af02042648b87174e21443b78535173a13fc393810f17092e1e3f581850da106860508b9f034629045cb84c90a762e8440d8ba2814302846a08bd7014201245c380c704922dc40d085970ae235120d0cb1702b606340388aed173615dc2c985df03412f5e0508bd7173a36c404080f7162d02865c38a410336064c5768b170aee165c0508d458bb60b3a050cb871482066c5768193162e04bc2cb8bd7173a02a46d88095012613fc07d8183170a0eac5cb84c501412f5e0848591170e047c0888b17032606345208aed0aee176c6a04b8797ae2e1c6d88d45173a16445c18d4502122e726a2cbd7170e36c427d82ce97af2f5c6a0c4c7172d2f5e0d88b1717ae2e6c009899b08e636c404180f501ee2e145ce85911a7a057c08484df0a1d34f62ad865d0a2e111c31a874b1c692f5e0248593010a120c32e843b1732113c6d6812a970f29040558a41163e2e6c0368b17035a2bb402e8b9909762e5a5c1c4d70a1d2c7e2578b9695e31f547334ac58156290246ec51d1581228e18e83569143095c06443c58dce1d3a167c537172d06862c98ac1162e063457685770bb61b445d38b970a6214f45ce8ba301ee1c840cec2c51d69057e2268b9908c615cc2c081ba82572e64346844d0c3d03a60af80e90255057e0f981f70f061d740ce81a107a21b94562815f025506860f981eb05060a845c1419d83e6078c15482cb170d057e018802701ca2e8c57883570f4634f2095c1f303ee1e0c3ae8ac5059e034c0f5812b170e0aa40af82a107a22e8c0d08af1033a05a40dd8eb509ae042411cc5910a1906861a48e6717ba068440b8a4f04ae2f5a0afcac501d62e0c141825d07a2399c5c88ba3032a0ce458f8bdd074a200c5ef412b83e607dc3c1875d158a0b3c06981e3059604ac0758b8305060f447338ba3032a068458f8a4f0756095c5ef880d17ad04ae11c81f303d60a841e88ba305b23504578819d02d20f1458f88db11ba04ac4b88927114622840af8541028d35061a48e6717ba06544018b1f07562f7a167c1f303c60b3c1558b869a7b18540ce870112a6250c4748407089a017405e8a4e84f7353c13d8d408ffb3bc46a447f19dde3522158cd510562350238fcd410fe234f20c5ceeb1a9101ae3fe818b0e3e01ac77443599d6e350213acd451a7a09d46a040ed81da0d6476042779aa2351413b8d408233046469e47578eae35426a6c7fd06b23aea347c68f1a9939a669e8ead1a890c461888eb89cb7351476b8d3c9cb33a8c69e4df19a8a3b5469e44858ffa121476d4dbb9d86352269dcebf1a7535ce6dd8d4895d3353c5748d408dab1b546a44d479be2351a6a9cd411d42353a6a1cd411ae6354269fcd4f1cb2354a0a7cd3f1aa6053c6a14de19bc2350a728cd411aa239446a24e539a86394c6a04e479aa235047348d429c7f350c6a28e5b1aa10a366a08d51051a350a6facd431a82353c6fa8d44814302846a84e1f9c8e352232fcd531aa2352471f8d3a8a33146432f84850ffa387a735cd451a9a350c7358d5081af35046a780d71a8939363fe8519090a3a3a718c5190ffa121472643a187423542379cd511a8a) (ReplayFast.packedGroup 6 0x2e7c5d281a110262e8c39d87810e31049e0d482cf1056209c5cf8ba3024e14845604127810206a416788291056064c2b484cb104e2e8c56082dd174218ec21f892112ce25943b289231292251c44c852d173a13fc09381db0d9115a60d482cf158220ac0408500887f2b040228193173606a4167882b173e161c3c880811332266c2a085b1032e067c2b4856b162e2bb45cc812f0b46039426e80e1004a10fc2b342cf810216042e882cf1c16214a2c0c2cf174602045608521172e2e7c25d84c51a810b3e0d48081105e20c41678d40835306a45cb45539cce070228ac5530a2915164b4892b0be1090e39b860c8353090c5cf8ba7010206a44058801100e2e845d28ba3097a13241868a410cfa16042c18af10e2506a6121808103520b3e2808ac08353090c0408e0b1c561e8c0c98349045221443ad8ba1173e2e6c5d3858f1732133c2b580a50a8a02e42db89231292251c0ee80370cc6114421081a9059e05540398ac110fa14744ae88f312a21c4c20e84118bda1c02167c243037506a604081931c16090c267854517322e845cf8b9b174e163c2b585b7124625244a381dd08a2108448f897112de02e40288349049221443258e2b03a626640d48ac1008a14745ce84d708221c4c07080e7059e399c5bf81cd022a0a0c38f454584862e7c2a28b17032e2b022a2c1930102382c12184cf00a20d2412480bf010d090e0c98b9b174e163c04085b90bae16fc5cb84bb098a131c5cc8d411742290433e8439106e090c5d183490c761b244a2897111f625bc23b806d162e04bc0c283a70a8a1f8a33eca410d962e622dcc0810b722e842628b968b732e9c3ff8ba5100a2e8c38981930d7e2e9c3ff8ba50aea20145d18b970a7a1e0431a86b30f2a11063e5865483a717cc2fa86b283371aac353860c8327074c33e8ba1010211042dc8b9f0ba612a425b8593021214e46a08a41173a2b045d180450336064c4028aed162e2e9c09786f907562e1407d8887074a046c38d8b8901ba09745bf488783a619f45d084410b722e7c29c8ba3100a2e9c04084b71482174c5608193162e164c0cd8aed025e1be43ae87f68df3061423e45b983a619f45d0881b102a202c5d18ba5174e1c4c2dc86f905c61e0c39e46f98882074c33e8ba110362e8c56080450a5e2e745c280fb0d73034c08d45b98882074c33e8ba110362e8c5608045102a2e942bd871310162e9c3c887cb0a5e2e742cf80811332266c3b986430c7a1fec32a84ff0c1a1a3426c86b90df205cc6ad44418b722e8c4438441173d221e0408b1e8d97017457645b98b722b022ddc9350be1074e5cb80811582074c5d185b90ba22e7c33e8ba10c76129c25984211732290412181a30a82248c4a4894708a21b2a2dcc0810a422c7c5cf41d38cfa02040e98441173e12a441b8d4088832b0433e80811332266c2d3851d172e14045ce84b31a82166426b857b14821c4c28684f503461cdc39f840f037e0704306812f08821e542b345418b7615042dc48858b661c3e44d88e1125119f604084b1172d16060d18ac08a8b1c8c5c244c18072107a042c57f08cd01fe042807f004906865d2870f15d90446375867c810304440d08b9f0ae62214040842f8876118a040c11103422e7c5608081008a10bc0d884c10a8910be2178884834304445608887148222142c08b9b172e123402881a082232e6408888a0910f12542478b990b022e6a442c887110a2e62443c88711432e6c2438b9f091629045cb8489174219240288895886a14da443c885022304445cb488588122e5a217cac1089a2e64217858108762e7c2b98462885f29045cd848f172e2e7c216853682232e64088842f174214dc5cf853b174613a422586a10d9e201c5d346c580a210c2217c4930d8904465cc8111173a10bc5d08d4109262e7c2c985750bb22b0441b851f174510be0888b9d085e164c442442f82222e74217888591ba2e7a387c8a316fd10be2b88b9d0bb221045d1851f158104462cc811114821c3c2178b99092e125402e844f17422e7c57685770bb21b3a217cb9708121c3c5cb842d885a07f4217470f910a044452084950e1d22160848b9e8e1f2e642c08ac082571c3c3064111825604445cb80511bfa14b2095cb9700a214c46fe842f08122e64227865502551b1e00d811682232e7c5d0849317321264520811115811b1629b8b9e898313045cb805117361b1c5cf848d17421924362852c8dd3247449f46c789822e5c0288531085e1022362c43708111216320848489832b0426085008d7312a425586b9087613642b346b997422e7c3c98799174a205471545818b4e044452081a3038210ec5cb84090b02118a33ec6e90acd0446256843b08da19f424181108cfb01142cc85a10a8b2e7458b80f70a87034c08b4501972e2e7c22484bf1482068c0e08141081200ac6bf840085ab25744738402859f144c28787e30b3a057458b41dd8d8a0774363423d89ae14320afcdb100820b42088c081172e2e6c21d808902be1022060c02b09d102060608a41010201445cb40c1808a066c0d18aed173e15dc0604081818a02045cf8197162e02245cd848d11422e82040c8a1008a02042b980c181260b3a050c46309d1024e08f85db01a6020e2c88597022d02065d08b991a8212242ba8b9b172e164c2ed8536808b02845cf8093172e)) (q (ReplayFast.packedGroup 6 0x12cc23d84791156192c219804f053a1c5c73384510b5a02a4546471781d613c438b80210046036432d860c915713ac21688590dd2138c30986350dce37bc0158d670316238c27b84fb12d21d5416288ab1581138e271842d094e12c447a44e38c6a1b9c3b584e30a5a1d3c35088f5085e129a374cf5d0f5e19443744f5f995e32a440d8cb29ebb13ac32a842d0962129c30e868f8d1a195421684a71e221a3c45cc21f03de10ca458c8b9117a25ac4a188f11162106c2f5820c9eb718d41518f590a0e1d527acc63505460a9c7a9c7f70ea13a3e2cc859f0e9d2166236862d09d610b425384b110b23d5c47ac6551d1d2166275842d095e12c42368def006e18b420d88f51286257c372876109f21ca47898f551ea21cbc15584a711e225ac42c88ef12d2230c7a98f578c2619444964f53806e195430e858d0d1a1e8c069821105e63d4a7aac64b0f113d4e190832304fe097c0a08007004e03aa7a8c7d7101a3aca7a7c0a900c1198e30680250cb6198a7a6c7970fa13d2e0b38f170782274a7a4c6e71c1d3d1e3fb86b49e8b1fdc11a86b49e8715fc3e84f4183f207ec2184f3f83ce07a42184f3d8c6a00840118d4e9e771f643954f398f5e1b043384f3782ce150a79ac04f08611f163dc87c50acd3cce127821e8ef31d6c3bc87d90e593cc66d882b91e0939de32882f51ced21ce4a188728d1f07dc0f8821f0d1d3cbe015862d019a00e42fe841a816325ac0584f29838a18dc0eb4def9e5213ca495c969125637ba796c8e31e5711242004f2988fa3b1621684ea925f184c32882f31d8a24bc4ae88af1cf53c9e3f481709e4b11b41628e691e4e04743258f249e4f11b41628e690eaa04743198f25809610ca791c6e509fe0aac3994f21885a102278fce8b04f209f413f82ed06493c766d8811a9e370aec21f4d5b9b62356a78cc61d0f8e14ec38e486990d2001a49cc96b12713686019803905823682475c0dd11d53b5e76b85f091d736c408b46e98c26359c228821911d61ba4339492d89f23b1449684168cd7184c6b3845111d61ba43354f1782ce0fcc0bb4f15807217f40ed4f1383f207ec2194f1183ea07dc2194f0f89f21ca4786cd9d082d098e17782a704c505c6162875281b736c40b880db022d36ae309844b122a36ac481800105a93c2e32286330c193c26151872e9e0f10c42734f0582ee0452781c7bd0ef22122780c7bd10913bfe2758efd885a13ca77dc6231aa53be64768ef790ee019277ac2a30235356e0bb8d5a92af25a44ab45298b56047c29448cf92d2233a779c2f9027d3bc61e983b49ddf0f547154eeb87b638aa774c3db10a13b6e1ed81be9daf25744974ed5871609a445d88d29da715cc2174ec38f7a163271ac0d31c693b0635f86b490df25ac4374ebf8dca0aa45c2c2f5170a266a75bc27f1d6e0a726e3ce811cce371a75dc6d1059d3ae62ba85d89d6f0bcc1324ead8dda3a2c32888fb05da0bc41478ec881bf062406f813904f93a8e09c81849d4305a475a4d5d9d161bb46ae48e791ce2574438821700c93a4e0568e9182ae01d2747c7c70b193a360288a2085a71b4435a42cd859a07941694e878f8e1c7273ac7c70d1539ae032820104d138d60b481169bfb09fc3844dc79c2a03aa49ac4e51269370674583030dea09f26d0c0dd0235365606980ea9b1f073c11b81f3059535461058e370cd9353e32a852a9a9315e42334d45845a1ad26a0c2f5041934f61f5832c974f164c7184905923a24125d1c22b18292e8637387670fce1d3a26cc4d90e9d2e7637182831b812e660ad80a900f121fe4a1887f1b9d2e5e17682690ca239d25c4c3d3170f399c0db4b85915e22ec13446938d2639aa5bfcd711b692c7e10d821d03fd2bc6115820695db399c0754ac5928622c4560c2f51337194447d49998ae6176a4b7c5710bb5259e1f2855292cb1e8c1e44951827223724a3c6ef0c1925160ae8035019a0bd4115826900f6371c45c493f8f5a1c2249ac4dd0acd24a64ae88e707fd248e0b681be923f08ac03c48e1806a057441348df91c2237a485c86300e923ee115820e91e7257447348e98ec61c1a46ec79b061d04de2d0808f026e0612451c49d1137226c47248a1913624e2443cd57089a221c472489b92d6240244cc3d302da06ea443c96b1202126a430c0510185215e2c985da9063085c2278bbc886f013c21b8030905f0a7414b86fa9053001c76988e2904f355c05588e51b8e01d238ccdd711c51c3e383885712991be62fb8e008d9716ac74346a790c2001a33ecd710d11198e02a85668b73032c066811a8b6f250c47445b382da06da2c6c61d0d1116062c9857d8ae217622b4c1c9054114064b8896e887f1dbc3f48752859f0f6c1db41db89f600e420c41a19b621b1c6aa414985c604a632586fa808f059c0df4045972e011c26b81a90b362b042968045173e14845d1850d0e750116023852d0342135c0d4859b158201140938193173602044cc899b0bba12ec26284c71a82290433e8791035a2c5c06980e5029201b401280570acd011e5608127035202045ce8b97008e147428f8b9f174616542b885dd097613142638d410cfa1e4438987cf1ccd011e5608b9703262e6c5ce858d024e020429d85370a022e8c5cf8b9910360b742b58ba1099229040d180470b661c3c09441a1824e06a42b8857d0af6) (ReplayFast.packedGroup 6 0x1b84316841d11e2366c472895f1ace1cbc3ae8f789f4f1b4470583489f4b3a241c24fa3858238027d0c7631edd3e7e4868e29083924c64a689531c5216dc0c3c931083905fe0c3855902fd3e76224840685130a2414881fe9f371c04495894c9f0319447c08e489f33185c366864c9f2f1a04342864c9f2b16dc4a988f312761ecc6b087089e3b3a0416085071e393b767068e8105123b7413c4f9382ce026a7c8c75d0f5a1c027c7c2ad02b2042a65cc47319713e3611a83489f171f3c5a34f898caa18d436787e70d653e1e457820a9f0b17d435e4f839b3a10727c0c545126d1f563fc85d10995145e2ab855d0a2d1f363ea854f0f993dfe7058f7d8ba213427bdc5ff0d653de611a8f778da236627bac6550d9a1acc32687d70eb61ca27b9c7d703a532e62258cb90f66333c2bf84610ac21f4a7b8c2150cd939263288e489edf1f9c36a4f6b845e1ada7b1c6e10e5e1c0c151827f04f13d1635e824b0d653a4635f86c10fce074a6dbc2b104f128ce37182831b6d286631a8f448ffb18b420b443f89ee059c75a41298056138c30a843f143210b43fe8128943310fc2368a19146625b401b8e911b9e05540ae8f258a0e0b0475a4e919c1a00dc740887d10f638446de841b0bd61a3c47d8e1505da3b226d0c8e11ed128ce50c80370056138c30a846d0c5a3b8a4a1c0a91285286e0548e90943310fc271861508da11f423f84811aae238c7148dd71432286c01c85071b41286e7068e81083617ac3478e151d920bf417f89349433138c30a8d5711ca2404476887711c638a4226802b08da18b43708417083613dc27f80330a861514044809702ce02bc032849d00c6067c1018a188d1f084c4b5820c89630844032443f8056138c30a843f085a062c27d80d309621a3a458c0a9030a056c51944b188da138c0158615085a11f401b8ee30bd6101447188791bae062c27d84f70ffa12c410b8ac104163c9430187588d1f138c30a802b087e10142db895311c621e421687fd095e12c4259846d08fa195401b868f0eb23daa347c6e305061c2438387a30f5a1d6c3f38848887f00ac271861508da1a3c50d8037116211446b388e311e638a46eb88551276106c20c80cd0bd613dc10b8ac10ce60b143d4843e9163286c01b868f09c618542368f631ed212cc25884af0a0e195401b802b0c2a1d644588f6b10fa3db647984049ed701dc03d80a902aa399c0dc48b1806e1b8c141821305e622c41328207054622cc75a888102aa01ea7b4c5071aae209c05588e302aa21e475a807704560b127b1ca1b006e00ac2718615019a21a447684048eb318d43ac4a1b8d1e00ac271861508da11fc23e844d1aae23b4472887712023da410b83fd1ec636c428385430112059c057849d00ce067c50d4f6989c6185423e8d5711ca2404476844d0d1e18d4015846d0caa3d8c6d885070a86025c0b380af093e127435f85af1ecf1f9c35a4f6380723cbe06688688d1f00ac271861508da18b47b3862d09c61854236847d1e5e3cfc7a08d570d1e3d8c4714f67806e3b8a4aec6e3050625727b2ce0511860c7a7b1ce2909ee105a7a3c03709f6040e08f81028eb308a41158f468253383431a842d08fa00dc2718f130c2a11b40c5840509ee13ec47182c11c521d643aa81290fcd395e3718e569ec31e8c7154eff89f618b41558dc49c371f9c3b7874e9bdf17ac47d497180a2031a4b6c6350fee3d7429a86f292d70bb41788969857637724aec7ad0e05256e70d841a929f18d437787ef0e9d25263288dea9287056c03a4933855a1cca498c0010809249e1548b9c8d1f36c4069854302360b2c0bb44e388da138c6f7868f09d600dc6ae82bb0582076c0ae892591f2220c6e7468f89e63bfc25884a709d611b46f780370c5a106c47888e51ace187432a868f11e9247603080630422112434648d985da266c17b48d791b2235a466c8d91199001e48e800691ef247447b45f1928617c2353c9430d4d21764ae885c89ab257426a491192ba244248dc95d12b524264b5894e91cb25ac47248c592d6231242ac96910a923f649388fc9153249c49241df9292077a44fc96d113d17c649885f090cb24cc2f845479236151a26ac90909a9077e45481de800f2194003485d90ba001a42ac855000d24664b889190a8d3d2e7a58176972f2e5c17b4e77842e39da496c62d1259037e74580de9ebf3d7c42947798ef21daa75bceb705293ab65608eac8343059c0d0406b8b4601aa6b5c7b31ad53c8e3168f2284c703341314d4f8c6a353a13bce8b04ed09d606e82749afb19546be465f8fce197a076c2df01d936ee3eb8dba9cc319447304eb1903a3ac27aece0d1eb93bee1fb8efa974318d45d0427d9d1609f26d3ce8b1b4d09e6745827884f70bd413d441387ee104a6a5ce8b1a952e6e0c98b9a839b070c0e641d7838a075a223c3f9088d3b267458ec89ebb18d415d8f529eaf3a2c764827905da0a8c1c14f018f361fea761c04b022d23be3fb8e0090b31b94715884907aa1d6c154872e8e2f1afc42446e98d9e1ba2271c4f31bde138c38b86350fce1d9c5d0885911de22aa732c2150ca23992477c03708da13dc20c88ef12d2238c6b348ab8d9e3c0242cc531085a12ba38bc4e308da18b4275842d094e12c47ab86e98caa3b0a271cdef10b21b9c31a86e909c613ac21684af094e)))) (q (q (q (ReplayFast.packedGroup 6 0x3efe3b785d10a7d3eee05280729f43057403940e9872200e407484fb1f7600c41098fb7121a24dc7df87b30c221944724866d0892113c35f8413099617cc2fa85a71f42148a7dfc3f709f600e430f8fbf115e384420e86291f8719546a14fbf8d1e193c31a8d429f7700ac30a8fba81d313a41c8861501d21ecc22886818ca2392471b868e81d3185401580e904260e444b580391f7e1a047b6cfb115873db445746818056084c4b5844d1aae238c6eb88550d1e081c079864f045218d435b8ac30d022b427e0c30d09953efe30a802b07223eee7db88e308093ede7148dd7083a17ac3474fb1840e08a41158d7c9aff00ac2268d7f1aad03a62748391175a22bc74b8e811c1a0aec13c827f01d23d727cdc5d302da376e05c81b881d318543ad80e90edd336e3148cd98fee195418686b2975b084c4b5868f040e193c1148dd2960b084c4598dd710ea230c0348f1f08921eb43ea4afd8c6a1fdc32a82350d790e461c884f3175a13ac27c8d5d05723a0414a86ed1d92084c6e58b051b022bf2582c14101d61384004850d022e30bc188831d0f2e336257ec3911d020a543768ec91aba2eb415c8dcb055e13cc27584f915fa0af427084f10a1a30bc5828359061615843cd879719b633643ec83191b321ba463e824708c608dc0d04dcb8aae15641854afd84261bb414a814509e22bbc1ac815295df0ef45778afd049a0faa5d6ce8107220a543768ec905da13cc6ae82a30c5a00e427f841d11e2366c6de88e512be359c5d5c62d042608341038ea90bde08a46ab8733061a3eda59ac6511bb601a248bc96311ae0e121c8c62d0dc2245c3af8f9b07222eac740891709f23eac0188fad166a084c5404b359d023eac01884df07ee18b46d88f3102ce35e41788115022e084c02a82a30a1a37142ab859b12be0c2c6338e73166a0dfc1034bab9d020e4448b84f91f562eb2540c75f08e62a0466681f903fa1e1a540c0ab08e62a046e58baa99ab1074663cd9d1b892eb601c80310ebe13e4370862d04263e6c30f8fad0826137c20e85131c52331c5d6890d0d02148c2468cd49f5718b40158615080a238c7148957083a3714019803700720a8c7c7c1670229245e48b84e885ab0b543394b458c2a00ac20388ed0b6e21dc4a987070e020c6c18e8068922f245c30a83910dc218b47408213168a3e3c7708f638ba600ac7b14ee1806e11cc7708d569f1f18b43708b45042618546d88f3102ce0bc408a8117054613dc7bf88e31aae174c05c830d09a13dfe3708dd712ae081c397873304521d743eb8d989d0718542038e830e112b4e01584cb09a211240528f8e922f0e44740891715a6174c30a802b0dc218b41098b451ec70c3426584d10892029470ccfb100c92d1630a8faa95a718542398fb915a603d46d742d585aa24ea48bcdaf1ec60ab411a43918dc218b41c884f90ebe2d140188b45028a084c7cd861f1f5a104c2d580af0892148c0338877122d2d160a2802b0c2a3e0449887070e02101418d88ed11ca21dc4878523034601821c8ce19028a13a40158b4509ee3dfc054839105e2084c11580611bb2081a1c8c0370c2a18b415c8eb502aa0e447dcc03708e6209a7bfc62d0dc238642748b4509ee18540a28e811e620ef47da8f7e9f630b544384f7f8c2a00ac7d58f7e919721d44654f7f9d0236c408b81550d720a8c798830d05e2084c7d8886d1186018419180a50f5a3dfa7d8cdd7119e081c7d883849f6f1f5c1a44fb5805605140578fb4968b05143168fb7168a0ef47dc4f75845236625a2ce19057218b40a28fb70c2a00ac7dd80a9006e1b847408b4502aa0454021803d1f560c3432a80370c5a3a04109806110da38a46eb8957083e01c410382ed1b4e09f42ff85f70d6e3dd411682889f7718b47408e191e6213a40a283bd1f6e3eea7dec5d10ff213427ddce8109d23cc47dcc61500561b847dc8fab06193ee61098fb91f760bc4370886d10e6375c4ab88c9040e0c8c18f837b0dfe1ca27dcc2f104263ee47ddc06100d2029422484cc9f731b84436887312ae232439783230dfe0c7a7dbc0af005618547dac44d1f1f100c476887700c53866370862d007213fc70c875f023e3e040188f8f1f5a3e6e30887b31f353eb630f845b08253ea635f83489f3f18444a44f8f8c5a3e7c70e4f81805618542028e990a4d386627f80390c5a3ea47c080a902ae3ebc2398b45055a38625a2c4e9072302a40a286e1005618547d68fa70f5a0f0c5a28e810caa0c341c886b703e607e47d94f819f020ab47c74fb39d0217fc3188637051209e27c0ce811f0213a27d5c7b316893e0611a8f62968b11447c043919f4e1d7432a830d0d6e0d242ff863104fa1e0c1c883a516893d8e30a802b09fe00e4316841d11e2366c472890912be359c7d58d570caa0c343ae87ad0d6e17fc7b14fa985463ea470cc4e90c5a00e427f80a902ae3ebc23981450dc200ac70c8e0b0ba2132c224806310da255c43c873300e63ec63eb822906913ebe20f8e1300e93eb61148073042621ec43780609b5f00ac27f80390dc218b420e88f11b3623944af8daf1f553ea61518fa905463e3a70cc6150dc238627c7c4ff00721b84316841d11e223e46cd88e51126257c7c7873300061f642748fab8c2a359c6ab840308921f527d4cfa909d138663ae87ad1c321cba7d4c4ff0072) (ReplayFast.packedGroup 6 0x39227bac7a91bb71afc1148d509bb301946ec820a9ac31bd43fd4d23916a258a07ec15701e702a403940e99d0203a470a80f309e61bb476480fd170326244f4c8af11e6359a07ec0e91d02385407986ed1d920bb4279802b1aba0a8c6fa8e0f0eb613ac07e862d09f20bfc471890d0802148c224844d0b4e3f0217fcdd712ae1cbc39685ef0fae1f647ba820e81fb3a2c160874309f627a46a740f381d2385474080f301fa0bfc31684f915a31b84308865112923b5c4ac88af1b8a26241518da685ff03cc07e8e8101d2385456888e31ace00c44a689370c22383414682c11d9200e427d89890ca2085c4578e1105fe113c20e866f0c522cfc35f8e910fce1acc427c4130cba13bc23342ff81d203cc7408e151c1a3b244c488af111a085c32880fd051a0b0427d8e3f15a2238c6b38031129a24dc436861105fe18a459f8f6f0fce382c2fa865d0826112422c84df0ce6391c3d185bf09a238ac05283e5109e019259fc5ed0dfb18443b187a90e010bfe07480f31d0238547068ec9131222bc32880fd051a0b0427d8ad111c6359c49b86111dae3a0470a8e0d1d92085c32882ff051a00c43088635167e3dbc3f38e0b0bea1974209844908b2137c3398e470f461bf42df88491c561d0c1958b80967f00c430887630f52358433684490d7e104c0e984ef0e961cf43e58d2295a3375c4ab89891b4e3b241518e0d0c5a27be27c8dc493130bb472f40fd89d22624370862d01e61844495886d11c624dc07e498981e603a470a8e811c1a3b241768651042e083445788b31bae23cc43a89370cf713a407ec2170ca2184401584511aae398403286730d7e02943d48f7c81e703a470a8e8113de38341468e3f1d920b04176803901e613ec65c802b0c2a101447188e51c52375c487841d0bd63e2447d820f0ec608a429185a91af903ce27489ef0c2a03a40798ad100563a0470a8e0d1d920a34160803905da0a8c71f86350caa3e2418686b713121acc11488d311aa1fd439e88f310ba39cc431867b1f3203f41038bb50c422cfc039805f08052cfe11782b1005a02d401d805295a33a0470a8e0d1d920bfc17e828d058238fc17682a30c6a19547c4830d0d661adc3fa874b0e7a08a44c488d51ce6081c108853f0ba624d40ac83c10306115459f832f0791262635987d71a960e440aa815d1cce174c6ed467b9d0238547068ec905fe0bf41fc893481e700ac0748e811c2a3834764828d058200e41768e3f089a355c4718e291bae233c42a86350caa03cc20e85eb041e08a435b86bd0e9627a465d867b176903ce32a8635089a0b0415180fd01e626245da8d4b0cf62b426a5c6b30d6e1f5c114838a93df27bc27484df09f203a466a87851a9635fe3af87810fb2335c674859b0a19352e4f7803101d2187c27484f90caa137c209845708be18b46a585ff0dea03a46b889ef0c3e13a40188fad09f2335426f841308ae117c1fb86cf1b6a1acc10887eb1502159c6d880551af1352e6b8875f1c2a3a0413c8ec91ca60a8c6e2896110ce148c3678db50fd6169c1958e2a99ab18b46f0803919a927be31680e91d0200ac30a89ef09f21d7c7d58f81080a047c47188ed11ca1e144ab8877121e390429185ab033e068c32a830d1b7624724f7c6150dc203a474089ef1afe1d746a585ff0c061bd47bf8785061a1acc35b87fb08ca14142d1811909a2045c15e8249046e36c23c2c2b90f093dfe3168e811aae3b844718db11e62255c3ec87290e5636be27b82a30d71352e31680e91c2a3a046a582791d921f6415182ed05fe1cac4af89631ce616dc2f888d71aae36bc1018f571ec70e2c1dd83c102aa399c2e981ba9b5f0c343ec82071ec608a411583c1069236c41c287fb02aa14142a14d7f8c2a00ac0748e151ae236bc2ff86030bee35fc3ea87f91f7a112434580a5042238626bfcd71005611346ab88e311da375c43b86cf0d6e36d41148211040e35fc03282ed028202bc1f283509b5f27bc30a802b0c5a03a470a8e811a9609e476482a305da2c143ea85d10ff23ef422480a5080e36466b8861500561b8447188ed0a8a21dc327806500c627c4108814109ee1a2c1ab853f1066074a582cd710c2a00ac370862d089a355c77088e311da36c4467854510ee193c36789f109ee150c0aa8167015e01940318211040605041ab83bb070127c64ab86e10e663dfc3eb821103a61a2a4f7c0e91bc236ba4e5c15907820e221c8c15907820e12074c39101d22c123a6c3bf0e961d343a1852b13e2272c4fa880507da09544f74b0589e6383414a84eb1aba0b0427d8e811d920bb401c802b04263edc471840511d317947548d91083903a61c880e905822c14474861104321ecc7408e0d04f209fc328868f115e375c74b88c3126e3c7c724866d028a112422786bf0996175c78ec7630e1523a61c888e919730fdc30f8bb58c6a3f0a474cb051d020e4470680e9058209e413f802b0c2a101447185b71bae254c34785ef11d23e22582ce810722383407482c104f20a4478e8b0509d208643d9850719723efc3e6822717692c16274839101d20b042838eb502aa3c7401586151f722c125d6c57b0f9d2c162838fbf0f5a3a0470682c104f209fc6ee82ed04262eb46eb8b051186051419083bf1d412eb61098fb117593f2e2e984d09f9311542234fc78aca1f3a7e2c15315cd)) (q (ReplayFast.packedGroup 6 0x249c45e8de30b6e25644f789179ab213a23eac3bf0c6a0bcc35b86b3045e1fbc1f8830718a5090e0d0806b01d21f541fb80310c3e13a4209845f08ae137c12184fb1f811f5610982f3050618546ab88ed1f1223346c347a582b601ca0d0c0e900d61e944938de312b222f42db8e73055218b4179865304262eac10384f709f213fc11581a08f4b03a403582f30ca61854109802b1ed9194e0188fac88ab24a4481438b8c6a336217dc8e30002100a0eac62d0072361427f80f383aa22f2067c2a7128901ae067806b0062187c7d684e909f2137c07982391ae236d47bc8211150108e63af87810b52335c11c8cde81e701ac01884df1f5a13a4067875f09f218b466a80e90dc60aa417a82ff1afe1cbc486895f0a46366c2d385ab1ada059c0a7406b819e18b466a80d300561854079806b09f21d7c2028fab11c62394714890f083a148c01b85ad1ef101ae66a80f30c2a033c31680d301d21b8c0358ee11aae36c47bc817711c61d742a1811512ae02d627b8f0880d7195466a80f30c2a033c18680b50ca60bec1c58009001601ac7e485030a0a11543d0c14d02a2159a22ac0d3126a05cc779438b81e60c3417d8cd5019e185432a80b501a60e2c15187a10a0a11540a6817305f20454009813e88ab042449a845509951e8618682fb0ca619540358eb5002605cc0bd8fc912690bee32a87bb05f61fcc7bd87a087170c3407486e319aa033c316861501e6195405a889d0ca61d74069838b0faa09fc01e806b09ee1e94397489d814a02a47e547d58caa185431680d3071609fc14d82971d561f5c39587a592b224243834653861a0f546b885d10da238aa1c5c655005618b40758141080a238c476895710ee1cac7b9891c83ab366c20e406b9c6a150c35c806b074e0d2205ac0d31b6208d40bb86b7013e150c051811503aa18c405d80b500160acc0ff829b0ca503ce30a802b019e18b407482a905ea03cc27c875f080a0bfc47140f381d21b8c30a865505ea033c154802b0c5a335444e830d0f4a002448b8037045603cc27b87d50eba1f64397896311ae3d8c1c140f3845603a417a82a90a861ae40aa8d8f0d6e0d240ea87d705960e2c17180f2922f002c186865501d20bd4154861500561b8c0d08d5509ee245c3eac7d51ae211244f88ee6922f002c004875d0fb20f041aa872f02aa258c05188d704520e0a44ec2f50552185431686e31aae238c4ab8e0504ca09fc58287ab8eba3cea3d2c0e905ea0aa430a802b01a61b8c18687a5034208ac3d587d51f7a174422480a5080e238c6c88e0504fe09923d5c2a90dc61d743ec872b12b2258c6f188d704ca0e0c13f83c115d91e9630a80e90dc613dc329827f04ca378c4ac872f0e661d743eb8d710ba22162329c0eb0282042456941a19b6203a415486e30a86036c0d0815502f20d543ea8fbd08aa021c6cc87e512690d563ae87d90782245c39540cf99aa033c1fb80310c3e3eb427484130892117c22b84df04860d5223ac8f9110601da1aac6551f122bf46e985a9006e11cc055822906a90d3e27b80051c4e0472121c44901a618d432a8f890ec616a4121834f006e08ac23980ab06ab389424e42438b52142c71889eb0486337a1a7cdb10b52036c08b816702f2178c2b389eb128d033e30a80cf01a318d432a87f715fa374c359803704520c346ab84730156238c43c8076819f18540158cd501a603a437182f50c6a19547c480cf0012002c016802f069e1d8c20288e30b6e38a46eb88cf12a61c1c068803711f621542f5825f1dc2107418684f71d8e352a068c02b080a239448788e3119e3e241aa85a90a4613dc08d80d1022d0d567c486550c6a0c346aa8d7d0d660f042d682290fae148c1c184f71de90d3e07482f501a6141c35c811702aa034401b8fb9145d03460aa82b7058e0a8c7c486550c6a059c4df86550c6a0c346be86b3045e1cf47cc81fe819f03a437186151f12195431a82f50056335406989bd0ec6101447188ed0b6e375c467887712a61c0438387a30f561e9413f8355061a1adc114820f040e17ac3298211079211241a7803710aa3b8c06880cf04be11d448c8d4b113a01b40ad814700c50d3e6d8834e86ab00ac22680eb0282399c0578062869f3e2432a863505ea0c346be86b304521fd410382110d160f242fc85fb08ba009402a807d11ba13441aa834f0bba06d24dec0e9137a00dc51784731b4128be1158f890caa18d407482f5061a1acc35b8cdb008608dc123824909a2174c054815b0782299c4a88a2e99b718d4359850701a6045c35c815505461cf46a580f38a7e23542e9886301e526f67c486550c6a141c17a80d31b62036c08b86b902aa059c15182b7137a26fe2268d57015e16bc47188e5119e240474e8d4a937b3e240b383c10caa18d417a830d1afa1acc11788dd1e2e26fc4de8d3a99ab03a466d84ff1dfe33542744eff89fe18b41558039019a1b8c01586150d4e21a445e895f11da361477f8f230e5e355c3eb875b0eba382c1ea85d110a1336e0748cdb00623eb427484fb1f8213ec7c48afd0b521d8c2398e218a4638840ed4fc18dc6361445f88671f123ede2d487630a45336e01c80cd0dc600ac30a86a7000e21a445e88ed1aae361466d88650c9e18d418687f70d65217e30884130892217c3394f7f84321ecc308802b08a20b527becdd7126e) (ReplayFast.packedGroup 6 0xbcc31684f90dca1bac15481d50e5e1ccc3ad87610fae1ef43678f7b0e391bae32a806b0c3a36c406984f9030e03a40bb82351ef2028c3b0801d003e015463286b70d7a183436685c50dd635ec2868cd698cb1d8430e85ff0c6235ec632871c9af71e24171811498cb0bcc38987b904b631926aac62d019a00e42fe89bc986711742c64c31878616b405481a6985f05a408a4c2d828a3d3a0c3c06b030e13aa4a4c1411cce02a40314913819a00d443448f78e6607564af89591b36378c6cc418780d613cc07481d5030e114a42cc635058a3d4a229c651042e359c47188f31bae24ec106820b1cc20bd41148452830f01ac27981d50c2603a437284f90c5a252449588f111c6061a0eac06b09e6075442c802b00d618743e384f301d219544f28473061a0e2c47a87590d160bd4224821108021c6638c820690b313e407486e503aa01ac3e3829d09e600ac3168037083a23c46cd80b112be364c154825f186230b4617847309ae143418685c50b2230cc757885883ab07546d8806b0f8e1874069829d09e603a401588f70dce3824707875b0caa2bf417a8d551afe23544898d7b1b5e148a6bdc6350eb636c46bd84f70236045c39e815502ce1af41e08229070135fe73985b7080210142248d890d2127964f389e51a9d35ee29189131af616dc2f284049aab16b42d48d5500162bb26bdc90d122638a470285b7083a10140028d7a91ef075403580e90dca13e43168d7f1b2623dc4af896112b2399c6cd88671bc61074002826905ea3de43b085ad0a4535fe6d880d31afe03a247bc6e5053a364c4b089591bc6364447b8d9984d2001420e4d9185ea36426c9c6550e5e1ccc3ad87610fae383c3678f7a9b2336c40698177046a028c00580ea9b1f16b474f435186a20d5c1768d889aff0a8c1548f0488b319440d08d7f127608a4115845883ab01ac27981d501d20334540c039105300ac4148d6683ab01ac27980e903aa363c27d8035019a00ac0d086a710d2240c44788f91502042c1c54d8f80d6075407480cd09e62bf401c82f5054e00ac42a86a711c622f42028d7b8bd209a20eac06b0f8e03a4066829d09e61b9427c82ab03aa00d41408035019a223c45e8d7b020609a473382ed06a1075607482ab09f21b9431689bd03aa366c7bc895f0ec21cba6bfc21703423e1a6bdc035019a042c08183d29ad70f3c17183b299b716dc48c4cd98f521acc68987ef0afe1f2a66ac2c71e51317e37186fc8f4b02a43d24aed81a62bb2142c03708e61062140c02b0d4d042e066810a83bf0a1414081de967f0b941f64b05806e11cc7b44ad384c21c1a540c44d015611cc6b78e331f11299e015886911da2462445c15d1115042e0ae82a7021528be0658d9301a527c603d89bf9cfa0e1a4dec0391b7d257630a8ee29233185420243df87be214a45ace7f0809222e445810a8cf715e427a42399a92104a0d0c02b10b901ae07486e300d6184432881a1047218b449585bb126e22d448c867a928f36c40bb8235014525162f98f8487ff112c1ff49198ca2184410b844f0ce619bc10587a90d7e08a444ec6d10691213e01b841c8cf701ac32880e90dc6184411c862d1292256476b81a1042e19ec27c8e410fae213a33dc06b01d21b8c30882390c5a24ac49b88e310da19ea426c3d51099213e3288611115e24ec10582291f4e0d243d486bf0cd9132e6fe8d9485ab141c08d423980d6194430880e904720b546d188af1d2e395a11cc06b034218442658031047217d44274239842e194411c8dd3126e08a46eb820a8997085c32886111aae27a4479820b127608a422cce6108a71fdc7d442d5913a0b54018806b042e0684328861101d21b8c3fb86350996104c224845908a6137c48c83d51ede3e9c705865b0452082c4578dd71d2e24dc33987a3109638ac3ad85bf0e0e1e842b3827f05f235aa48cc7a90ec6217a44ec2d509d121363b7884c899717d42f982170ca218443fb8dd31ede3dd40e942d580d6194410b89e9041608a40d0802b08a218447d387a905a9068603586510c2203a437182f5034218b42dd88b51cb90a5e069829701d5068607482f500d6194430886e3042e083431a88af1166375c45d88f312223a5c76b888110ea24dc6c28d67006208e427481a1167e0a0c3d98b9d0fce3dbc38182a30c06227211cc635089e19bc35f8e910d82104c3f3843d1a91068601883f701a618d430880e90dc613a459f87e71ede382c2fa86030692104c114844908b2137c33981a1006e08e420a84cb04ca1c1c151889d8eb61d42265c27f0dfe148c2d384d101d602940a0806684732e6403b8e67014a35ea0d0c7e71c160d2431a8f6f0cba181c30185f51b6234ec331850b0b7e1692035c89d0c5a132c0d0806b0426246427484f91502137c11c8f78925339c4132491984261854015844d1aae3b844768fb510ee05b40328235014a027a44ec4cb034203a403582f315fa3e2423987ad18be333c3cb87cf0aa2096a265c1a101d201ac329838b0dc60a0c44e86150056084c49484ca913b18b430a84f90ebe24c438344cb861a246444e84ca9253084c179886d10e2375c74b820704523e9c3ae895c899701940308449028a174c26549198c5a1b8c11a8f7906921d743eb895d129a255c3958f230e520a8c0bb824389ee3ad20d0c0e900d60684121862d0552))) (q (q (ReplayFast.packedGroup 6 0x122401a8dd4921f2a8c245853b0c96243c56b8add092225fc510490f9c422a8c4fb80e10e7614ec3ad811f0dc6148c486890f1c0a242472187c10506098c38283db1ec1390e37186111cae1c041f28f609c43192c29d8cf58df633ce0fc843499d7012c21a4b839d36390a551c0e10b2227dc5c1853a93ef038439d873f0e86192c29d843709161d6c28580d3086a10b40fc804b00a20fdc37d811513ee169c4b7852302ce2434714828493ef05544fb8037050a11cc47c888313f2373c0b449f98b5602b454b49f782ce05dc2d589f7011a02bc5328a5906f62ab24fbc0250c0e26ec50786b306ce210c4e9448b81c214ec325875b09c604a421a83f703f2012c02787870e861cec4fb89f90916034c08a808f012e059c0bb80250b5626ec507837b135d27e62cc846d006e0a1424188f91c52156c441890d0a1e034c08a81551b9e148c2d5816893ef0384325853b09c610d40fc87870e86012c3ad85a713ee166424580d3022a25bc0b3448b8b322e0a070c53b0eb603842d3848b08da164c4fc8e21151725bc49749f981c214ec2d3875b13ef0a14460ce291181122e29d864b091625fe0288434891714ec216848a9083113c7c4448b87ee038429d864b086a07d40fc897f091627e42048ceb092e2104682448b92fe14ec325843507ee0384248848b081207e40fa8cf513ee21024bfc53b0c9610d40fc81f507ee038454a897f08122a2c2448aa31083210436e87890df6353a070c53b0c9633cc21a842d00a203847ea848f090e3f4a070c53b085a0fdc325843500a2013c0258cf30b5216ac2048fd71fa625fc24980e115453f5e2d485ab0932125467a89f701c3210c0e081bf01c2168401284430906023a7eaca95092a10246754fd388122a2a679c53b0eb6148c4868e290c9633cc23681db086a0a144978051015e2a82679c53b0c96340c21a842d00a21024550848b19e53f461538b9c9c9318543d989c31c913f3e3168039055a10747e6cd9d0e593f2e39a860c9ed71b4c32a846d08e63daa6a2c6d30caa18d43fb8d449f9308441034475850a11cc01b84749f8718b43754dd59baa081a7e0c5710bb9360e3718d829f7f183442d86549f7b18d43aa4fab8ac6120a7d4c6291379031e02880c71f3307dc21a4f95806a042c6bc4f878456082a42dc6510456216c6e74f8589f613a27bdcf6d09e53dd623680e89e6f19543698f369ee70aac372872e87b30acc1ec83b69c671b441ea8d711c653db63288dec8a8b18b42a24f6983ce07a42194f6384263ec27a9c6550d65114e6b388e31bae1b9c328868f041a0a7417684531d023b22347cda30d1d0a1e0ff871f050e09e27a7c6e31dad3cee43e8e11083d3cde127868c9e67175c0df4f29800e219278ec59d0375217603b885d10f93b663608ed89d9708a47654e1b8c6a386a784c389070e0a8c176827c9e0b005c00c8d4e9dff11243444ef591860c92771c4f90e593b1e06e82789d6f184422882191f2a101a755cdd71d3d021e0dd808703813a7e10a8e2785e2389a44ec6bf0d822272020c23300823ca274ec4ff1b6203740b38c64887f1b843ec87ab18660a8c156843e8cb3196402b8fc89d2b05540ac8db101353a462838fbe803f007400f8d4e9ce317943374e3b8fb21d843964e358c221ea478e4e338d9e212a713c651041916ee3288e950b75389637282a904d1136626b84d8816b045c05a81149b3f1b9c1608d9e9b7f15dc2ed4daf927219ba6d0c2171aa1367e06e828f04f1366637285449b27187c209857908ae159a034c14100d1364671d80649aff0b1408a4c7d85760bdc63e4d7b90aa21b40304d558012002c04d4c7d9c1a09f2632c4f7022d30ce3ae86e10e512ece30984e695df08a41db49c98aea1f424e1c9371bae39ea1f7c3ef03e60fc2445c0cd006a222a4e0c6550d9e1aca074c06b01d213aa4cec459071523de3e28c330acd23a620f87d59b3a1ca2375cd9f083d03ce37280cd007213fc079826885331b9447b40e985321bac03584f3030e03a43a68635030e03a4179806b13ca1954239838b061a1acc3f783071382270c6a7429980d613cc0c380e905321d366b3865111c6375c6d1429981d201ac27981870dd623a41798f8915fa19541df829909ee24bc3ea874d0da6153c2a883f104b6314a497cdb11e6d1d360c38afd1f120efc32a80e90faa16b4369830d07e2178c63f4299830e1bac57e8f89077e1954074806b09e623a46d880d3042618d44ce8299125e059c08a81170e961d347a283ed139124be03584f30dd603a40c3821311d2267414c8afd1f120efc0a285ad125e0fbc577857718fd267632a8afd1f1201ac30e8db101a618d4373818709e224bc0b38115022e0adc3a1874b0e9a1c74359867f133924be32a8afd1f12061c07487d50da624ba474c03909f6033401582f3042620a443481a111d22bf447688af1aae3ec25d5c5950bb924be1df85ad07e231fc63e85910bb91bae27c862d0dd600dc20e88f11b7a239403584f30056061c07482f304261c3675484048dd703a403584f3030e00ac6aa862d09f21b94179892f0dd61c3415481d51d6e22f473985b717551c3603580e909e6061c0158d550c5a24bc3758299053e195430e82131b6205dc11a8f790146027c3b0801d003e3ccc5d9870d0f1218c430646eb8caa01ac30e818701d2) (ReplayFast.packedGroup 6 0x69c3fb81708683253c0548e470f420d0451287cb0caa28a434687590bee20d442c87d70782056c5114a298caa034c10883470eb203ac6ea82f51cb528960548ab5144a2a4c5588a2b08a2201440e818d0caa2ae43fb875914470bd44f843418f461ea41e4865504221a243ac85f71baa0bd442c433b815211b430a80d30eba1b845118a91155e114456a8a290f461ffc40b83c9156e29e4358833b06822974075822b00123a92514c701156a25343dd88790f4201d40c68a2895ab05143d68a29156a3f1c0a94acb85723702564c4e9006e169c2e98ac788e61134055849d11fe240c71488f31547106c2f28d56832b065403585370a720424275875d09fe335a519c91709d527e62c985de939704e40c449b7889e01922e4c61d0c1911563168df2832b13ac0ca85d302ae172401b806b08aa1f5c3fb87ef02fe27944fc89b7146208ac3d28e7d139528c615182a7051927e61e081570f461ea418686550d121f8c2fb822b0f4a21f4431895b11aa27de7408f0893cb12a44dcc4bb01d126de1e083ef1f1511560ca863502121154074853d12e31d5c2ea4455821206542e98635006e11b450d887d08aa383429c874e92b703340d04915848e0fca2eac4af098a1aca22ac0cd08a90f163b583c488ab0684274419589d206542ea8473089601ac2d384551229065605585370329211e15384a1819a360a0cac4a102ba226c2e0803708e621144238195123d226e03585710a6e177c2c980e8910f1dac7a444a189d2221c06687f70caa18d401b85a708e602ac0d0844d0056240c42e84a104523b02443c7f70c6a3d7429986f2908f195431a852b07f2120c4f2484582ba3a2c17a80cf1b9e17bc43d8dbd11f517462f985d08bab18445d945d18bea1ad21ffc4f7082e106431680390a0d01ae2e885d50b4e13a417d846d00d6028444d8d6680d713a42e883ff00d60bec23685d50b4e19543678a190212172c01c8ecd1c5223fc05043ff8212169c2ea85d100d613a417d83ff09d618543168ee087ff00dc056846d0da21dbc5d086351e363c9c3ab815707fe1ad435f86cf0896128447f88791d250ffe066861508da08a403c887d11e622ec51983ff1c65199e3ab8dd28b9736c40bb854285f714dc07440f38c5a0aa416580f31b621ae2035c06b09d50286057844d093901ae274853705f603a423f806b0ba2172c050844b08c231ec4228847107e330465f8cc30dfe1ecc3338c2b06762ea2050c5370ba203a4050806b0baa172c32a86cf110d229e195868a910f169c057842f11461134344883f18f5198615182a7055236c42dec5070d710bee2ea85d101420bea0d3c15b028a250c0d38863114d0bee01b8943032b21f44798916830f00d408540a18a6e3dd2035c5371eea17541de80a11ae2184441585370ba2113c03584e907fa061c0ca836d15a9061e2e8844f0baa02bc1fe8fb914fe02245a540a18baa14dc2de85d10b96169c0c380e908fe0284308844f08ce13a44438cc30cc20bea050c0af01d211fc32a86cf1146028434442fb8c22112c23089710dc218b42a282fb12b525c61dd876f0fce212c66286a506d630020c3c3bd030d248e3168dec921f0bb44cd418782b602b40628a31030a158c24181869147183c30f844d1146355a41ac5f30bee1d3a3f1c61f0d111f7637885668f3f3a041448ec88ee33cd469d440d809e10c4206470f8c5a00e427f82ad1f061cca36bc61f1b6916ce1ed85b289b7136c28686e68d9714ec325897e8ad3375c6a04445804a1114306451589da1762289c6e50c5a0aa417781d50e5d11ae0b48eda87fb11ac2a683fc886f10dc5de448b8a2a144a21bc5a90a321b0436e8bce8537021c14d84f2854b11cc4fc429b885a14ea104c5a903b3148c74c840082cb1b8c066820881c307fc58f829b0399021e29d80870c961e1c3258cf2810f192c29d848b01c21d6c39f873b13ee2a8c7108771010e16ac15281650c0e07140e181d907ca154c0288f4503fd076674581c30542076414189b90812121c4db42a5885a103a11fc44f0d0108261538e7682cb2a8c29d80870b56388432580e109161cfc39d89f702421cdc3068ceb0e8610b4104823f07ca154c02886e30c9e0a9445e8d85029e05942ce84d71bf50a960a781551cce0f942a980cd0dc6218c49e82a511320a9c73b89c0854b02941f280351b5a030c03980750f8238ac124822b091a121c3088d7506660ec211fc0cd05061b8c327822185e6099c45e8e731b45082621b8121051a3a0413e8d790f3e04f4222830b07b625fc02c892283b3185437180cd05061c3a090c42d07ed021e29d80e10e8627dc551848b0e6e1cfc39d8e21041220d4421822102421b8c3b889c10dae15a411f81d9054e1b2c6288e67187e0dac1b08be11116021a11fc7e31a1907663d381d882430a940908ac883b307643ee823f15c107664ba88df03b22b2c11fc11f0aa6399c02880c3113107660ec83c7023e08ec11f8ac7144225c411a47e395be313c6988ca9023e0a9c2c781d90fc6140446d456985061ecc61c8569042a2f4a110c28d1d0209e414889c10dae1ecc10a822117a5082671089f701c21cec39f87430e6e192c29d843719d6122c3ad890f051a3a0413e827904fe0bb44e083490d6618443d982290c0a193c32d82151af2082409e8dd71aa20c2c7378497046a)) (q (ReplayFast.packedGroup 6 0x16542d18ca90e7606fc3cd84430ff6167c2d1859519521cec5a38c9919421f5c3ad89db0cc632bc41186470d361a54351897717fa255c1bc8071017202cc0748431082a3a746d2872a8e772d1c0cb8acc8cc71e6c3fd859f19321654654848d0b462d1c22180b9017a05740388bfd0bb73ad4222c1cf046d110e2cd87fb0e75103e1158382854b0a9453a8a77102a29ea152c2a51042206455842a5954e205c555418f955a208455941378bb601aa063c54f0aa20c3a056c48d14fe04a454440838096034c043896f0b26165c2c881171b6210d423980ad018e192c54d8a950a3e2872025c04b026e034c043808312dd04de028811f09f604dc152896f0b2e164455d8a1f031e2af2152c5ab023e0a9209bc11f00a216ac09b82a5815e3a3209bc4fb023e36fc2c880af143d021e04380511f320322043c0af0027034c2d589831302021c6ba8013004a012c6d88435054a07c40fd86490c96138c55487630ebe1f9c42482a509c61d7c3b1842d0b563c84546844f197235c41508dd114c5021e2d58a82802710b427985ab08122a34277840f09be034c00984f90ebe021a009c5ab1442004c554851f0ec62a8428588410886120c22786cf0c6a1f9c0488a248027002c00985ab1302260c14d84f70236045c16287390e8204dc2228c3902f2198a043c087155135d6216803099e702bc4f58a83018a01fa675c1f303ee1e1a61cc0c7054930ae0158ee68fe301ac38f811b022a13dc0aa841f1f5e23c405288e51f3a1fc218dc6f51d91018618d831d00c13006015803708e611346c6887d11e6384420185e50835209e015846d104e062a5eec4e10acd2ece76f83fe95c318d43678f6695bf192435b4add80563ada56bc7630df632cc1268bdc95ab08a4328820a957310cc2794a939c1a377415f879e9447383476449f98f461ea42eb8e2a93c71d6c3b185d71dd1278607486490d6526de23e80e8916f2e040184307860e02e244dc4ef0acd1f561fb8df71a850c1e00180a5136d0c161828565060d114e10a86511efe114a17bc2ed1cf60bda24dce8109351e4e176823505e617f233ac4fd055a38ea333c615085a355c07488e308da38a420c4639806a076c142845508da0e2a2efc6390c6607fa2e9c04b00a202722e6c68d07921f3c30e419d8a0e06722e0c5f70d121a343c987cf068515ce01b80768a730bd472945338576357225ac4c5096a03a21e1c3c30f5a0c8a298c6611739126e37682951d910eb630e85670f8a195c34442fb81e6367479141718faa03ca035c17100d6288a084c7d70fb23e32035c10900d603cc088c8f111ca28ca079c03908a901ae035810902e203cc06e8f310fb218b42d381111136173449785310a6603a4274846d089a10bc55c8cc5198219543fd87910d421d742c641118a0a165c47540f381e614e417d40f381d214c40b88db102120444035892f0b96150c17a80f302f23cfc27785de85f7042437281711b6218b403585a708da17042e68167125e034c27b8531022a13a4151844d085e0ffc6608e291b3623fc4af849b100a1cca084c06b05f6164c0b8847d075a05c4084853d8a0e24ba1c8c60d1e1610c420542b180a20322131c57308cd0426084863502e201ac27582b104c615c41c885d30a6f033417a86e313c10e4606682f50dc60a9c1348de311a205641e0839107021f5c114853713f211f229bc6bd02ca1952131c26302e201ac11a87f70a7a164c23e853705da0eb42fec16d1de114de29b853d0b83164c549453d8fee05c411a80e90a7a199a29bc26302e21fdc11a84eb05621b8c06685d302da0f4c1db82a30bf9098e27582b10dc603340b8806b05061eb4109826305e6099c70288c3064a05040a28f9b05061b8c2e0826684c70a0c17a8263116e361a260c6c1042e19d2158ce0d09d605c403585710a6e14e4074894f0b2611fc15882b589ba394a158c0e908fa1eb43e784e9089a10bc661411182e20ac456a85d30222130408484eb0dc603343ba82b505ea278615385fd84d2170645e85b7146513062838ad6822305c429b80e908da2b54158806b02221d7426085c109ee24ba2e0c0e908da1d7426086e50c5a3c340b3875d03da07ec0fc81f3087e1ca411a8df107ae1f5c1db44c18c5a13fc2608d9d1ee50446084877b02e218b429b80e908fe11b456a85c10b9a174c158806b0b4e139c231802b089a2ae42fe89e113c632ec660861d01b61c84088819b198919d622786110f5219d256bc167056e3ad24b8c63512e11b1e6d881550d8e3a522fec039019a17f422a43558dca18b43ae8ac91b62150c35c85cb02aa0a8c17a8354856305c4511853709d205c4074847f11361734231844d0a7204241588e9d19752b560b8806b0a6e03a423e859307592b26316803909fe0aac22a8d9d0e5d0ad63fb82b50ea50ac60f681fb03f207cc70682b11f792ae63608daa95270eb40354a2b8f5a0efc6c3832304fe050474080ea94530a0c6c34a258caa1ad2511c47d05f521963e78cb6906b08ac3d244c78dda141c3b582c11f7912de31686e510c911962838f051e7a045a1d6c5710bbd0ea631683418dc21eaa19dc2c11c1a3ef20d3c4c7096e03a20cac3a9075a3ad20b8cac909d2065401b806b0b4e15c429b8539021213ac44d84dd01d211942368479096a12a425b80a90676253c49a83410786) (ReplayFast.packedGroup 6 0x35d43428983130217845544685831e173405783e08bc7117c2d780af154e292c52c881104022aac1978a6a8b9b19540c7821b0da635d40a5822f04b2029405b85af0782117c65289d513a617342f08ca70eba204431a8f5f0d6e3dac3e488a30d1a10bc27445e1845e1b4c32a81f703e61e0c31a86b50d6e3dac39a88a3033517360fb81f30ec61bec653445f80d6178c2a485e0831f052c11786d3077e063c22f82130102093c3438685054a17346528caf091e1eb464a898589c63202342c06b130e393424083488b9b0a9424c849118fe32a464987ad09c5117e0c782f1029608bc36983ef049a094c4c2845f042628fc55e8139026606e222fc24d031e052c11786d30d0a123c24c821305e219545e18b8f176204a42718abd0c3e117c2b285cc8d0b052c117818f07de094c4c2824d0da6084c5e784910d0926160d989870902027a342c2f1029608bc369865504262ebc5c68bc1157a04a427185650aa2187c2e6c7cf0d15063e17883bf029608bc3698655031e093412983c90d1a1a142f9861f0ba21adc3c881290b9a15d46318a69093231820c7c6d303ee07d41098081049e063c53b8a71092629d444a8a6e831f07dc0fa818f1916125465288951901063e0fb81f50932125c644889518f5052e0a583bf031e26141238245042602024d9cca5092231fc0948c92930f38c40354985831e052c1df822b130a093c12680ab14a926160c7814b0456261410980ab147126160a583bf0456094c4c2418f82960efc115818f04a60924127898584262dc20c7c14b05e20efc115818f048e091410980450352081c0ae87d71b7a23441c3468587921e5c18585510b99063e0a582f1077e08ac3698655031e096452a8be504220c141038dd711861a145f9805d06461e8c3d6858c8d0b1b4c5fc89a503ee07cc343868517fa2ed440a881117ee2fec3c4806a831f052c178822b0da619541f7824d042628e45b78abd0aca154409c81330b9a2c4c0368b75095206e20a5c65504361b4c6ba822b13660924123814b0156063c3eb87d90c6a3d143ee806b0b26176471887c907911f763ee880b101a29d23eecaa7101e29da0c7c24704921b4c32a81f703e61f744da82a5031e1ac435689d7154e2a644c38985103e121c5578a8f0f061cd44ec49d783ee07cc40e88211302260c5548a970f061cd4244860d0d062a324dac24903ee07cc03587630df62df455786b11c9a2a6c2448a908fbb29f453b86b114e612342448a7514e21bc6726806a829726cc12382490caa086c3698d750456297401589b5025211b4358847908f61abc01b89f1165201ac650845d13ae063c05486f1032627744ef8cb11956016c40a8b03029632da378c6f11042206450a8bdb1a6e284c02d87bb0d061f7458746f194222f545078d2b00b6205c5868d310297052c3dd86830ace1bc430649d78caa2e644eb880306ce203c4068c4b140e34a4504873913b31a0c30649d78caa064c4eb8a750152016c7338afe93af200440589d713b229dc65780a900b61eec3418b010fbb18340a587dc97333d445cc8cad1016329a5ccc807100a3292594c1f703e61d8c37d8c8319d2203467149f18c5a25724dac65504361b4c6ba89b3049207dc0f989b50df601ac29d84d0936b26cc32a821b0da635d452e86150056091c12489b50ec601ac26784490806238c115803710f21e9459449b58caa1b4c10d8a5d1366091c12489b513e22ca6035855294bb116c30f868c93e33c4407449b581520f0453c49b38caa086c3698d75045626cc6c1815b136a27c41a486b70be618d4345875d0f222ca42d187fa93e30f04054815b04561b4c32a846d184a2e6401b863510fa218c35a88d50fae0e1c17a8cb91c1a3c2406581a0936b0f040ad822b03ee07cc3c18635006e1ad435b87d70e7a11b44f882ed05ea37724d9c65504361b4c6ba822b03ee07cc0558c1108da309431a86b50b3e36ac52e87350df601ac4d989b1135e228c30649b38caa1b4c35a821b0b5e0f8412c8bf1104220644da89b3183e1834341861f089a30225f8c9a3134a2fe40cd84b317e136ae3b1806b1b4a094c1f085af14b136966d28bf710362fe26d2c81f103a305252eca5d183a094c5fd8821102e305c6118eb900d530960fb81f30fb21e0c3ae8a5d183a3094129859f17f61fec40b8791184530460fb81f30d6e18d43c1875d08e630426c1c0bd07c20962573c4d304a602f40a2815b030a2b9a5d3cba700d535d630e8e74987307dc0f987830eba30e2650c4d30d1a04a430f4c399a6a34bc6128821048e32d259ecb3d16ae20845ac4bff82ba3ad20c7cbff0492091c125818f14f92ffe60d8a5f04ae094c610882117fd2df60fb81f30df61d8c55b824918492bee5be805b15f52b362d185a106912af632a830b0f2e1e6c2e8868a8ae711cc2b94abb806a3e82558c5610aae120c1a44aa18456307a54ace0d05ee09f2544ce010ea2143c3b74a7b8b42120c2b181888a9b15242a68482944b0af416382c304563afc5608005116622042398d8c943f15641844a1d8bb201aa223c65d07fa111a4edc6110f663dc2292c11f0a4926666ec802b1c7218442794977842e2ef2465c99900d5210630e828f1d0d208e03388cb064d1cee112821f0c421cea25cc4b9099203a239dc6550d1112ce25981290d82187a331c79b0ff6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4a011c00d045602da010c021004600341148193010a052c03682590db21a6c34a83fd07ee08a4115809f01d2059c369809d08161fec00e860d1a860594373406d801a08a40c9808500da052a011c00d0452064c042814b0042008c12c806d87c21ebc10c8bc714a201bc04f816305e20c2c5c94023801a08a40c9814b03ee07d436c869507fa08ac04f80e902ce1b4c20587fb086a362c0b284e6804311240068229010a052c3d1857f0f961f441f0801504b21b041fe8651042e1a6c34a86711df615a449b400d829602140c984d1001a008401180150f5e08640f58b7a8047052c042819309a2003401086c10de2085c5ba8b7916ee095c2478a388043008c227802080471b6405e84cf002a26043d7821916f5008610b8b72802b1b646c1400d89a201b41df8e67026a008c00d800d002a01b41df822f0296194435686a90496091c12484d10326021410b820b1bae24dc0958021035a04ec1878e80835b0efc1a9834d035a184438d41ad8f46194410b820b1bae24dc4578e11111a354433986c108a2133c26687ed00d60cc427d8f9482571e6c2f140218892008c0108651025604ec187827304da18341ab860f0e6104ae2248353069a1e8c2bf86730f96183c0954135829619441178135042e3e1a09ac14b042e01b4123824909a204d40d64333867206da0d6c1ad036d0cc61df86c1103a173c3e58d9f0e2a0bd45c841ad877e399a09ac06d077e092c12384d1010a168c09a87fb0f361e441a981ad06be208440b8bd2826b168c0aa8dbd11a201b41df81f703e608bc0a586510d5a1aa4125824709a2064c04287ef026a0bd46a582a702c20c3c4ca8b8f132e208440b881d171a2e4c5c8806b0e6a1bec388860c826b05546eb893711662204706813503120b046cf827d04f200dc30887a906660cc43398af300ba01ca09ac551027204bc1a9834d0f960a3a036c22f029619441238249010a1f5c44a8b9b008a2904105806d1b7a2c5c46885a303120e1c1c4813505ea0ab47068f08912b085c0a548319bae3ab2268c08502960f042688249048e20c4117417f82b601140bf8b169063085c0548a4089a30f04042814b09a2085c5b846858b5e117c5fb44d18782064c04287d70296094c12a84d11a9a1adc301864f042e28e410580a91b7a027c4688155070e0bd44fb44d1829609544188253032602140de84cf09a21a144e48469084216b410b8b768d0b06f42aa85a308d21a142d68420837b2eac0354193810a1ac4350819304b20eec0de859f0296261444a83e10f5e08645bd8b790f2226043e687d10d82138c2a8857f0b062b9a4c2c21708fa1b045bc48958152085c51c4193837a1ac435080850296085c129814b16f2064c36083c1017920c636085af08be30520dec1bd045611f2313c15b0152061451a41bd8d4202140a586c11062052c21d8d48810b02140de41eb8f223d0a0dec895037a09141268251049e052c0fb81f303d62fe44d28bf713463694360881517f62ff43c88627130a133c2bf87cb0e25261623d819b0ff61cd2313c7110c4e1bec3e584210afe134a042c1bd049a09440a5822b010a26d423e86c1195e1ea44c249b5849e091411586d3029622540de824d04a226d426789c90af226e24e4c5610cba1fec31a86b69373094444a824f029609340de89b5099e26e40744085849e091411586d3029622540de824d04a21e443fd8635010a1adc074865d136a133c2bf89b988d210224dac6c114ee32542478ca4810b11f423f844f0d8202146454895837a089c44a49818f222722113c245049a0944127814b03ee07d40f5822704c608ac5fc8a550d8212a44c04895829606f4122824d04a2093c44a822b17f22fd452a86c100da2c8c05481ad15ee01744dc8bf293032fcc332805d17fa0d2c57b4895829607ac11386510b2a01ac0de8245049a094412782110fae07dc0f988950ff61e243b084f90aba143464f4895813e055403586350d6e180c44a8fc102cd2256518889505da0bd40c7ce81031d22567d2820c837b0914128824f0422052c0fb81f5078219440de822b06ba083445788f31c22246c369898100d6098c04f80e902ce058c33a8d671f521fbc35b865d112a173c4c1c4df0acd098e035847d08fe113c13186c1086a32fa4c0c3bf037a0d741e0824d04a2093c4c0834b038126064c08335038126064c08c6f102e31ca4c0c819104231da369c5a30b3e027a0dec3bf0782093412789810f220d2c36981bd0ff51b4e1df8981066e1b4c40e8821048a260c60b8be90e7a0d6c5f04983877e260419b87910da620740a582450aea1f2c4c182f50935260e3898bea93031b4c40e8817104209140fb81f31832308c03586fb0f121fbc39e8be306ca0d6c5958bed02720c3c6ae46d382960efc32882110416375c49b824504a2093c52d86d304221e8c1a5867100ba2be2369c14b0ca208441058dd7126e39841288245183e1ea42794685813e2964593806d18190d7e1e08b8f17b20d7c40c8b1d035a2f3a0dec5a30b2a06f22f1c79106a517860d4805f14f917363c887cf09c5063e70a8ec8829707dc0fa81f303c61954369814b045e063c05d847d1afa0d2435b809f0be62b343fd879b0f221a2c3448b1f049a27941df82f118ae315440a8c5a831f1b4c0a5822f031e086c2e6825307c2178c22f85af0caa) (ReplayFast.packedGroup 6 0x11cc3eb822713fa27ec0b14227893220844df807882c702f409d86c10caa006431a810b045611cc3eb87f5009214ac0b1895116ad07ae360868b035b300430f41638d82350c70682c10d063b1c0b18d0d102e1eb41948c9282c716bc2d48815093220840f58f2480930bb40ae8035108a272c4c6852b16ae012440a8d430d062d6a024c2a7019a1b8c76a403d854e26ea00cc13b021602f4024816308e600f43fd85650f2200640c281ad102a126441081eb953a06bc64c41ad9a1a205c4088c931a1606bc1748d9703273d5429d4019832600f43fd87910f321b0432a87d7006e18b400c84f7083e366c4af8c330c3a06b440d88150932345c54e86cb199d06b64fd89fd18d218341b986ad1819006601b87d7001a006201ec7d7001a168c2cd80370326006600c8c6906e63ad42228c0c803318b4360865510363ad476682a31b36257c39586df0dc21b9430e8e8b01ba0af408b8ec9003200f430686310525064e01b8b57093205fe48f8e131d99058e0ae847302c6168c2cd84ff16a9058e0ae87fb0aca1e440c48b5b102a2d5a024c13b02161f5c05e879b0ff6168c2cd804902ba0ab4239800d16ae2cf4597881505c20fb41978b5a809311cc00681631a063ad40558049152d058e01b82ed10423ad476682a311f2235c207413b821602f400684731a1204ec0bf81630f361fec2d1859b023234140558a990093030c0f381f900920b2c1378c6482ff057427f8b591a0a168c28b87fa82c731ac01b87d702c62d642d187fb0f321e44689881905ea08ac76680dd1e12235c47c416398d600341b9836f181e1114622413b817a11cc68485a9021600341158c0f0d5204ec0bf816305ea31aa0b1c00d08e602f468485a90456303c08586a9027616bc0bf85070326058c75a41939a12003415b873d1b5234441f6832f1026344a0bfc5070c6a27fc2638d4305820cec06e8cd90c42185c3ba811b03a200f40ff416382c223720a5ce0d0582037413e413b821611cc3fa815d16b206242a88563027231ac2338463026b0bd465c410b817a042c2398d091a2a16a43ec8801100e18d46898d111ea61acc2bf876b0cb61f2a085c00d0d823d4c31a86310fb211cc687881b102a208468c8d1b19360ba43c183ed0f8d02f603589870de202162cb859106920034239806f0c6a3d4c35986c10c062d64700823702ba2892037c7d909f2341a036c80110323212006c14b00de085c117806d089e1b0400681f703ea194404280a5015e02f46eb89371e7219c41f0810b04a20d2413181348217113c040881910062f545df851900d502f63288e27041a082c1f0835d06ea02041288cb0810b052c10b806d089e1b04042802b1b223982042c13b029601bc10b822f00da003404280bd0692174423f810b047104ee0a58651042e01b4227802700ca21b443b8dd712820834260827a821711b422786c109c6127c45084c0817b0954128825701020dac52940858296194410b806d089e1b041058dd7126e351a037c14b00da113c36080ab0ca208ac10b899880db003400a806d00de021425480bd026a056c1e0803708da1b640a5810b0c6a02a409d82470ba21ad430186050c0e085c7df413b8fba29f209ac3e10aa5042e006808500da129c0fb81f30fb2042c27587d900da0214254800d002a1b641158c3882171e243b08ce8817b003400a806d0296112432882151f0e375c49b8e4b016f184430984f2810b1b64006814b0692091c1228085077e08540d4408582961b640068349048e091404282170351021603680e909761b640068349048e01bc1e0855280df1b6412484ad069101b60068015029601b4129824f017a0f0410b817e80db1b64006814b03ee07cc036806f09a604a427184210ec61bec04280b71ea23acc4108d2e816f02dc0858135196a09345ef413597a209345cc412b99f2202c680410b842219a45e88d00816f349c65685ad07c102160f981f70df61d8c0a587a9077e1f3456b8cff0cd234ca037c06d08f6003400a814b00d601bc1df87af010a056c2ee83ef0aa215d40c28b46810b0efc0068015006e11b40a58219044e06a41238651045622b45b9805d036a2baa037c06d00de003400a822b029619441f0803708da085c456885b1cce05540a58217001a0214122822715ca0db402e8c0a810b06a41b68bbf00ba2bd2037c06b00da11ec00680150db2052c0ad85dd0aa215d40c280a91162189c3328a3680db1b6401184cd00d6003400a81f703e61b641a4814b0ca20914123821703523e1c1e083bf115e23cc4468e111d2e359c3f686350d66180c036806f18be13ca037cd9f05821bec3a8406d806e13ec08580218062371a00ac6d9045e11f41a4400d804215c400a800d032602140a5806d0d82113c4bb8257042e2ee4522848f177501b6011822b0175008600a800d0452064c042814b0456085c01080b7013e1b4c036844f177229142478a1d177501b636c802303660962011c6d9099d00860a58217001a08ac00a8193010a0f040de80210b5e1b6405d84ce80432eec5cf844f04a609542674015801a08a40c98085029600541e080210b5e117c2bc84670046095410b8b9e8043003411481930db2008c2bc8020804715544e44021829611a40c9840901d100560068229010a052c01180210a9e15843cd879108ce005410b87af05e2)) (q (ReplayFast.packedGroup 6 0x1343ec80850dc218b43ae88e909f21a8427b810f0256168403586a50d7e1e0c17482e30a7604ec0368979183631441b1882480db120c2ad856308e600dc00c804d0fb20214370862d0eba23a427b86a104ae04ec4a980d3023600246c9861500da1c0209dc473006e21fa095c75d16da1e0c1718eb4821f00dc370862d0fb21d7447484f702aa3ad415187ab12be366c76640858d4a1a842718084809b006435286a102ba29ec02687d904562cb2026c03708e6211453d815d00321a94006810f009a32e4094822b1649043e34b869d09c6262c02440cf8b2a1764056c54f0ff502161158c06809b1b8c06740498dce353c30686410db900660248085009a00640878ed1015a32fc665844f0caa23d42c6813b05e2318a087c019009202b465f8049015a00640878ce50f52195422687e2821f15ec2268085009a12540568049150a0064006810f009202b4042804d00323b4466582570f9501260568085009a16a400c8049049e096412882530256121c2bd852d0a761f2c688875d129d04ae00c80ad049e04aa129c24f009202b4042804d0b520064129812a84b316a440987a904a614ec67d42538896139a128cd13090e33f2127c049015a021402685a909c61ea42a682570f96093c69b86b11541093e403853b1a65012632a80ad00320034127812b0252187c0558049151d093e0068019010a01340568251092a094c09484e30c3e153434682570f9e0d0c024822b0fba093a12bc5570ac2120a129c085009a121c24a80ad001a218454c42518fc604a4226812b88e633b2056c085009a00643608493102a123432a80ad0fc6330c0948cf0815b0064042804d0926202c40d881510421234128812b0d82195424c87bb015a31ec4e689cf191a32445388c870b3e1aac3fd84b31f9502b63608019010a0134249880b10362054410848d04a204ac3dd88f50caa12642d7834307ba1a3430b861f015a06bc129878304ae33145a584430e7a2ffa12bc019010a013424984990d82187c05686170d89094e66084b319dd04ae006825307da0ba40958cff198217346774253991e31ec64885cd190d0946042804d0b521392042c06b010a15f2127ca5b0d622aca042c06b0b2a164c042424b99261224644404d801a006402680ab0496030c02884731991092e5538a9709122a3209dcdcb0f2e3eac185404d80320034055804d151a030c0288cbc821f187c024404d815601343608655001a04ec00c844d07ee187c3f1868d00922a0c271854d021e0d0c2e087cf033618343578ab0821f29d41e083bf0aa5042e0fc81fd084e1bec3b18aa8809b00640068cf7089e1134055861f154e0126061804d00a2104a00cc019174e0124085810f0d622e8a087c10b009200645d38d2b1746042c00c8ba7009210ec0878c4b001a1112087c37d021e2d7a085c04900322e9c006810b0fb2092c358823703ce02ac0618aac8497042c360800d00322e9c024813b0456089e3ec89b11836167c3fd87990f22066c60c861d0c2e205c4088bf7182e0ba43c1413b838a08ac11b89ae82171b0432a804900322e9c21d846d001a18d401b84830b3e16842cc86b5021606b4113813b0473071411b422787ee04a44f641ad9c1a3e8a09dc019174e012436086550c6a153421d84830aae167c2d08d4f027616642ac81ad05460df41b783651c0231d465585f7061207ae19788a6835b1b0400c86550c6a10ec241859f0d6a08a40f581ad0c1907ae00c843b0906167c0248ba703d6089c3ff881118a21ce46974227989e34c439c88051a5907ae00c8ba700921b0432a86350a9a10ec24185570b3e16846a7813b0d6a00343e781eb088a31420f5c80d100a0ddc0b18739194e0cbc638416398760cbc61f413b96ca203440287ff16822d845b186830f9e0cbc3068b370e720dc4598410b82ba21144c78b65100a1ffc5b08b630d0618346a18739054e2cc205eccb90c3e0a9c1d0819a8093006421d80490b3e120a024c22b006e0064024846d1d9a384c6c6404980921b0432a881b101616a400c846d001a18d435a80bd0216138c3b58ce8817b05540ae80bc8217208424c88151036202c01b822700f20bb443e88631c223a5c46a81eb071101262d48049156230843ec8801100e18d460f8c1d0d6a15fc220876a8093006421d810f0092201c400880f0fb216a400680bd02ba2d0c5b48b670eea0fb41978b3906e2111459940bd8a0e176a024c0190876003424185a10b322dac0ae85da8033042c05e813b0d82195400c86350fde08ac35b84730092058c634824b0e7a08e4621836f16ad092e4fd89fd0a5636a468588111a1a15fc3e78683067e18346a18c350e8e0974621423998d21cf4621835b19260ba448a81af01562a5a0b1c6350d8219543eb85a91036205424c8821006e058c113807910fa218c7088e9711aa0e240f58f3d0dce1dac7ad8f0883d70a8c0f582a71bb907ae0a5841b0dc609742f2870282c705540ae85071d6a1cf43a38a011406333454d80510721012605e810b0276006431a822b0d82195423987f50fde1f5c024816302aa07ac2d4881b102a11942838eb50e7a36a411c8d1683d7058c00c80bd021604ec36086550c6a08ac23987ef13f627f429581eb192636a41b2873d188507ae11c8d0d0f5a0cac0f542398afe1f3c197416385da02f4085813b0456) (ReplayFast.packedGroup 6 0xbac3ba87d9055232ac026cec702323582024c3c1002e01ac2d78ca503da07ec0fc801d001a1c7c17182b705ea2e64653875d18aa32ac408879b1ebe1fec50f87c6807700742d783c1002e01ac00682e507e20ba4170801f0076312c626881105ea058c627403b803a0b9400683f105c2007c00b80190cc1007e06e8ec71b4e180c2fb81ea803b16bc1e0801700d600343608ca507e607e40fd8cdd086213a200dc63f15bd005e00b86c1001a006c0f781fd0dba113c10b8223086d006e006804908da005c0748217086a113c36085a903e219241118bbd0a322f3a00bc019009211b407481210b52003400b829b09ee10b402f84f909f6353c79e8f050eda045c2768f4b02f2176200bc655009211b407481210b52013400d869b003e005c0678a0b09f234742cd87fb0f3201bc2e44017809211b4074842d003e013400d86a30d360064024846d01d2192432a81210b52187c65c82f5002e36c421a8051013e059c22f8084802f0064024846d01d204842d482a7002e18343a2874709f6312200bc017003a385c051809d08be06c200fc04d00361a8c00c804908da03a432487630ec2007c2e984348037012423680e9009a192432a812100361d8c3b0861d1a9e007c78286e70c6a350c3a78751085a0064024846d01d200ec4bf809a807707143b185a90b3a044c28a82c9141e0b8440489d280370064024846d01d201343248655024216a403686350d7a08cc21684350c3e32e40fc803b00a20bd4042845f00361d4430682c9003a3e4a00dc45f00320124236801b02de13bc2ec401b8dde026c00d8055061e31e459d837d187a1d241648116810b282c638860d0f3a0c3c09c813d013501b62d487d91a5e01b42c885d90a961432036c4f91a49013632a804908da03a402686b30c6a18c43ec8761086a34d40288491156d013602685950af9013602680490b52349c244806d19f101be2a7855d0ac21e443cd87991a5a31c43d6853880db01242368f2101d1013632a804908da03a409085a90ec61d8430e86351a9e1fd46a182f5009a2074408857d138a274c5068305065d01362d48a07138e031c2ec4049809a1d8c02487d90c5a1b847874049801a012402687630b52021400c806d085a017c68580b3086a079c0fc8051021602f4697806f0d4a1b7460b8cb906f60dfc1b58c4d16c2329c1648f1680df349c03786c1026a31c205ec6a11a4e125c2048cf88167282c00c800d03f6192469386c10caa32e478582f518e201bc69786b1074202f460b837906c62d8478b8ca680df349c00687ff173234b41f6832e80db18d43b185a9010a00640748cdf13d601b466e86c10caa01bc37d86430c1a1cd439c8ce10d6a310404b837d169901be17182e9188231fc1b3836319c21ac4602406d8ec6337c32386a10d4a1bec6708c0505c60dec620404d8b520124042800d009a01b40378d4f13f6138c4f54085824227b2037c6c10dba33742718d0880db16a431684f90ec2230420b404d809216a430c804d0ed2192c3ec84f901d227ac4f68ce119a6167c26d819a809b16a402687611a16138c66f404d8c3216a43738633009a03a44f589ed0c9a1a5c306404d8dce16a409084e30c9227ec6848f0b0d821952024c019009a1604074806d086a192c31f80490ec21b9c2be85950b221d3a036c019009a1604074842d08be00ec05985150b2a05bc2c8809b00de006c373811709f618d414d874e809b013402f858101d1017e3258cf4809b1d8c2c0804981d210b402484350c9218fc68886c10caa3d4c37885951d721f8a024c0e908be02cc54d840919de125c227805f00ba34445e28b070cfe15dc0da8d170bb2325c40185951a310066239804d009201b400c806b0ec60214666843500a202ac54d40858df607e421a80e8803301b4024804d08e600642d487631a1633d46644019809211cc00c86151f7223840878b04803302ac0958085001a00640268473084e030c54f86a30456295a095c00d003201b436e86550fae01343ec86350d7a0214296853b088a1d4a042c04d01d101b602680190c9203a2024c04d08e60064006822b00921b74042864902561a8c34c823913ce01b4668412b88e6300a024c61d0456013423980190d9a195404280490d4626ac4d68d4f1aa6183417a879917ce1fec2ac88dc80930064239804d0456021400686bd047204ac0248a0513ce0484035876b13fa201c501412b809a00dc23987d90c5a28146a982a90dca311c37581cf09ee13e4165806b03f21dec783853e810b18d434f869b0fb2304a036c7d9009101361158019009a1b3432386a50d42095c2a6806d0f521f2c6118c270ec6201c0358c1880db006402686490d4a1a84006806d0fb2301a036c6a50d2e1a74042404d80321a9434b869d001a01b402684e3045602164d389a900910136042815500da003400c86dd009a093c35286970d421a7412b86bf045605fc03585071e4a3ad417a812b061e26845f48bef1002201c5f68beb0cf21ce4306424f8ab23eaa0bfc4730b5202ac2518e230ae5021600c803708e61afc04285a91b9e21e447f80ab094504ee0218cd4825708ac187899e810b13a430a8fb880db003400c86dd009a1a8401b84730fb218b4042875d0dc223a427b84f900d6043c09585a1090610ec0368d011a5e12540bf406d88e600dc00c800d0dba))) (q (q (ReplayFast.packedGroup 6 0x62600c87ef0cb618a42f2802b0dde005c0068163061a1ad40d881891c0106c627b818a83130b1c11b417f8fde196c31484f71ace238c4798e29127635cc0bf4019836208ac0d88557031207ac0e280190bd6057401b85610aba153c00b824b08da01ec43e887b12b636f43478e468497196c3eb85eb0c5215842a781630d66114423486bf169619ac2ea880116a10066314815d006e1bbc2b0854f002e196c3f7899313220064306806b16ca094c11482510495094e70f85d116a61144186425188da0574596807b0d4a21f44318b6b12b6235441089f68497058c228846916a507ae0e281b102ba155c0c487ef0cb618d401b86ef002e00340da823703c2073c70084f7044e11b40b1821703d5089e79d8dce83d715842a7822308a211a458c41c5836205742ab8189006e1bbc00683f7045618d432d87ef036a08e411b860d03d207840f281cf0c1e187c31180c30446194410b87a90df62c846a8806b10162c6a0dac0170d7a1ad4236830d042e216a00cc55d0aae143c00c41b1802e11f4074855d0aae005c00681b10842109428786ef0c6a196c3f7894f0d7a3804171823305921f520d8c19b002e058e31a81628337359c479893b0c6a196c3f7817f8d661afc730416f8c52058e18687ef1ea5030e31a86ef018504f606c80ea8257194410a8f868243375c560410f85820122085c5eb1ac619b422486bf09a5033e4cd8ac105da38340c740c7842a216a061c7ef0ea102f63ec8cb70cc632ca059c4210825028e3ec8ee281371bb414582af1d8d0216035853e80df1d84275405f89fe3f3a024ce0d1d8d006627d8b5c802f006400b84ea803b070c10f89948033006400e84c1126e381442384c1126e375c0248e0d00be26240c7405f89823aac49b401d8092017c65c86151aae23b4466801d001a3b7403683bf05e2084c51583ed010200bc10f406d9dba0a346e382bf002200b40178bb50c2e07fa02fc0170a6e006600b80190092007429e4049803a0064024805f1b62059c75a811509ee0374154806c80bf012431687d9003a006417d80f31b36257c21f8d5c809318b43ec801d002e0064151804909fe03cc4788d9b11ca257c21f87330bd2355c27340498c5a007400b801900be01bc236804909c60ffc6ce843e8093005c02f8505054601bc23680490ff61e6c27b806d0c5a007400b801907fe366c4af843f0935012602482a300be13dc037846d0fb2005c0358ce707fe338440d8fcc8093017c15184f700da01bc00c801d02ce1f6434e86a10d2e1a940248e8b001a301c5a78cc513ea0dcc2428c6704e21832024c2a300be13dc036806f002e1a94350846d003200740b380490c5a1f64006844f180e0ffc5a7837306d2366c6338c8512be09c41f6843f0ef22102037c0170a5a03a2036c62d0fb20bd414c405f803200744974049803a005c00c862d009203cc6cd895f087e13aa024c04905c218b400e801700d600640b382af037613ac21f89591bc614c47334049803a1f6400c8049007a0bec6ae40498c5a007400c843f12be366c079803d81a600ee6d88f8e803b00ec03682e105d200341f882e5003a07ec36e85af0782005c03580190092013402f8679007a383417a866102c5017e0fc80af01922aac53186ff155100f631a865500d61d543a885070d4203a47a083f7197200f4306404d8c3a1b9c7434049807601b417082e9001a0fc4172801d03f61b742d7801700d601243ae87c709ce18745748f4105523102024c7d9189a017c69782a9009900ee006801700d60f042d783f300760124074406d801a00ec074801700d60f042d78049815e026a01dc5af002e01ac1e0801d00321a843528cab0d0a0dfc0248b40803b005c03585af003a003401d83f305ca0b8404281f900da032475e8a650922310a036c01700d616bc00e800d00760fcc17282e1003201bc03640859d7a312a037c15901123af4598406d801a00ec1f982e105ca00742d7801700d602bc75e8a6480bf3af4626403b803a05642d783c1002e01ac00c800d168200ec024c089015e29d201dc0a31949007600e85af0782005c0358019001a00ec1f98ca513aa274c0248c3f00da0bd462a805f1732329c65588110f363d7c0378085014703a4649849101370ac453a40858902066c3fd874680df329430f86831366092c63f84b314e9017e006803b07e60f0400b806b0b5e012461f801d0caa274c4ea801900be1d0439e87390d661ad4655860d01161f744d9861e80bf16bc00b806b001a00ec1f983c1194a006403682f518aa012461f801d0caa36c43ec82cb00be32ac31b82330f361adc2a185a10ff501b600b806b0b5e0f04006803b07e6012461f82c10fb232ac06e8ca5003236c400e806d194e20443ae8f5f0f721fec2cd85a3022d01b600b806b0b5e0f0400683f305821f6465580dd0caa274c4ea80191b62017c08b81790ff61e6c3cc8c551d920bc414787830c8618f4306405f802e01ac2d783c10fb232ac4e985350886044c074879b16821ac4113837318a901261e0801700d616bc006803b07e600646d8801d0546198406e804900be046c29a8c7e80bf01ac3ec8cab194a329c40887250eba3d7c64e87b90a0a1fea024c0dd05a900ee01d8017003236c42d783c100d63294024805f05ce2e646538cab102204647af87910ff616f202fc06b187e) (ReplayFast.packedGroup 6 0x4002803305ea0c3402c8257027609a471282a30cc235f40698273123208a43d188e31bae081c108868b0bf217ec30b8433009e074669d811482770164007800119b622f2007c017000e11f407482f5061a195402c81e9117a003c06682810caa005c186800705ea11f4074805903d2381445e894d1ce6095c158400f80b207a4702894d117a39cc12b801703a20ac2003c2f500b2003c4358963000e0aa41d44007801e38144a688bd05aa22fc00b813b000e009c0158fac827722fc14980370caa005c09d865285ab39cc2db8017061a195402c825705aa246415842d580560ac630f845b14ba108434487630f460a7e6c487008527224400b80cd030e001c27d802b04a31084329405984ae016406682a705ea09a445f82511116001c27d80c080b30bd402c428b805602a470c425f9ace1082051c06b037607040aa8fba80b30164051400f806e003a051c251002e028c45e85b71ce60a3c32a830d1aea08445784007806e001a051c251053a00dc00780a30c9e23ec11588af116623cc44087a51ace00c457640a384a200dc00780a3105213ca051c0a30c6a094401b800f053a000c065828b04be238c147cd6709e5097e0ad80a90782005c43c88cf0f4a250c114846d0d6e1af407484b9097a1f5c279838508a2097c530428b84de20c447140a384a200dc007829d05523794145826f11c613ac4ab80a285171f6400b83c102b60e1446988d511e63844431894308da03a46b387ec84df2bb46b28030801f1954007425189e609bc224802b04a2238c2004251802e13cc13e830d0caa01646ba821105ea095c6eb8957040e083411485eb04a235f2137c4f304de09f617a826284df005c02c825284c7085c32889e90419096625684bf01d1094e18688f483d3003c00b847d01d20bd4131830d03a2116c52e84230fc6108401880590ec60d1c13e41d183d208a40e841e9802e11f417a830d0d6e0d246be86290fae0aa414c84f706aa24ba0e8c6150056074415488b50751079e05c84ce83a3005c23e865905ea0c3431a86b30fea1f5c00c81d10a0e036c49a41d18c2a00ac12b876314ce246447185b71c52375c4678953041e1c1c2f5825f04b20e0c1e0892e8343116c52e8423084a1f8c1a58b1f00620a5a007c263002e0c3400680590342003c129813b08b629740188653084610943f1834706960d0c14b842115da1d8c37d83c1015202fc53c413b801e032c00182f5002e0c34006813b02aa079c11b81d1058e04520f3c6350d6e11b448c895d11c617ac6eb88fa8277005c1868003001e18d4115800d027608dc35b846d04de01ea09dc61503ce07a409d81d1058e16e427b85070866209c074426f90fa23cc48c42538456016417a82570fb20aa43ae83a904ca09c44af895912c609fc7338aed1ce6242446b8031040e0e0c30a821107761c043d18356801f08ac02c82f5002e0c3412b88f51aea0a74224845b0422081c45788b31bae246c44087a515da30ac007801109d617941298d4e834308ac02c82f504c6005c186825704d2099c71282a304de23d46ba845b04220684457820684df09fc00b830d04de1d8c533845b14ba00c432984230fc609f61a58343066e2bb414b83c10df63162137c5070d7213a4004826e84f7185427442738c2a1d8c742891884e30f040ad87a51cfa0e02137c1a115da21f43d2426384ae361212cc4f7083908e630a8238839b188401781cc84af005c2f486e304ae01643e3826311c609bc12c802b080e1124186858c84df095c32a426380b2095c37185ef002e375c32a830d1aea08446a04259802e116c18687e284af1b8c27982170bde359c2b488e28033159400c40a38ec2028a02cc2ef002e084c02c88c31bae255c7028da31c4e3ec42f585ef124e094612984ea83d7084c7138e371c961144279405980b2084c1778a2909e600ac0f585ef04ad07ae10982ef145213cc01584eb00b2094412c825312be16dc0f585f084b31d8415485eb1b46348c051425184260bbc51484f30056016412885eb04af2b0c6d1425184260bbc51484f30056016400b85bb1f6222bc47981eb1dad016610982ef14520c142f285e91d5222bc45d891b1b8628bc12884eb09e6184c1298059028203ac00780111a9d016637382130c1e0efc00683230f46016438e804518a61da445c42538fb20aa43b0872a84a3084c1df800d02fe0a7c125c21f008908e6015840483d7179c20241c58616126a0e1c6e7001a0efc02c819a82c7195418681630d16070c10f419b84321ebc1128ba482c719546a7830d07f20fec47b4059801a0fb40bf876d0e39006602c8019002e11f40b1819b09e5016600c801700b1062665b879718b905fe0068b3e80b318d432d87ef08fa058c35e86b3042e18443d486511bb500660bf80190cb60fdc31a800d0fde062435a82390ac200c40698059046e010c012418989e608ac00b830d0d7e18443d486511b4105fe0e28449003205fc0c4802b006e15842ae854f0aae005c0b1830d08da25741d641c5803205fc0c48657005600dc37785610aba153c2ab8017001a18d43f78163061a1ad411c812908da106c47888e50806183c30a860d0f8a0eb44fa89f309523aba0d8c75b1d0a101a0c4c7ef0c6a00dc6b388e31c52375c20e84f7158206b20bfc019002e18a43f7818902fe06b46b3812111c5)) (q (ReplayFast.packedGroup 6 0x97c00480e0808b013402d8151003e001c0078019021e1f647408017001a0ce419a8045042e017c02c81bd08f61954186859b0b4601b4074868b1d8601bc21485f70c421c7c763405f996e017c655881519622b3c25c81a314f9017e0d385e10135016e00f8007001e006408787d9002e017c03d8b0300b629f402e809b93ca324203dc00f003201642cd85a31b2a00242a1405f803e001c0078019021e1f647408017001a069c02d805908f6166c2d180e91d8602fc02f406f8ec216b47aa8ca680b72c0c655819f159d007e0268007001e006408787d91d02005c006806f00f60fcc0fc81fb03ca07b404d82af05d20a1c3ae8da70c0617dc197832b065a34e45ef8b110f52016c348801f09862ada03dc04d00de001c0078019021e1f64740800d1cce2bb4004802d005e01ec056816702c206bc0d980b302360af438f80a7017a0cac115823715f6297a05ec007001e00640878017031e1bd427c8429126a11e407440a79cce2c2c5528adb1a3e30dc2b780a700b60b5c0918bcd112e0cac44f8c6d025a051a059c00f009a02b40b38155000e006408787d91d0213dc0898d5d1b4e0bb4115838711a6235448d8e731bde30ca056c019001e2bb4017802d0012399c003810f0fb23a0400b800d022e045427b82a30e3e02b4035842909d606e407486e1017218b423680370dd502b600c800f15da001c0048e811cce045c26b807b0a1a043a03dc00f000e00640878e81002e05ac2e18117022a06e427b8505054602e471d862d006e3e0a037c019001e001c740800d00b2166c2d1806d07e62bb4004811680db0abc08c404d800e003c00c810f0fb23a04006804d07da026c15782e90f5a1d7413c86f5175a34e408c8058809b001c0078019021e1f640068213008a01340368761196a1e0404d878903e2087a036c00f009a001c00c810f0fb21394036814109d60134003800f0032043c3ec8e810f5a02cc65b8ec90dea02f2036cc2916060c5418e84eb03122192026c00f00b2166c2d1804d00bf36c42a1404d800e003c00c810f002e016423d80e902320abc0c9806d000e003c00c810f00b2166c2d18595002e11ec074804d0ab2017c0df84b9097e06ec0a08557042601140068c9f0e7613e405e84ea80bf05140ad8fc480b3001c0078019021e3a043fd8f0106350136003800f0032043c2a480ac8033001c70a800f077e05fc148800d0426092a007c007002e01341788213001e09fc14a8d87118638a46eb80f300b23ec2007c04d00be084c00b847d05e20efc0038e81001a003c7068edd0c6a0fb400c806f1afa0c341148f530fae3ec47448f5680df1f340cd4019801a0134003800f1dba0fb47408e0d04f2017c00b847d077e01bc00c860f03d5006600b8007009a0efc02f847d001e3a047068279001a3b741f6806f1d9200640e18f4d0aa20712037c6351d160c346a784eb1ea613ec3a589d080db1d74037400f81e6366c4af800f0cea13aa026c06d000e01ec14682bf1dba383470a805f1d02005c00689b7009a10a42158db7163e0732026c06d00f6001c65c802b002e0c3432a863500be11f40268e0d031e0bb47408e15038e00e427d891914ce1d8c4718f81119e03bc6a5406d809a001c03d8e0d031e0bb402f80171312098c30887a9136e22bc2108e111d2e26f43b18410809b001c03d8e0d031e0bb4026826309e5013600b800700be01ec0d888af12223854006804d110e1d6c27d8e4500d906c6706818f051a38544c4847d0c6a0c34026873d1ea501ee0038e1500be005c07988f11b3623944af800f0cea26dc376825f1e31017e115815d0072005c02f87d70fb218d40d881b5061a3d4c236807b10f636f41788f62836b0034003805f0fb23b740d883ed077e1f5c10c8225035106c602f87d90c6a001c70687d702ba00e4006828d1462063c15f82ed046e09c40da8655116e371a02fc15d0072001c00681e901fa01ec23680e900be38340d8818f1b8e22dc03641b1800e00e40f4815d00f611b4074805f1c1a3a041df82f11e123a240d8405f800e3a0400b80f30e1e017c47888f90dbe1b843b088e511ae3c2414a825f077e3c620f4c15d007221f4708845510c6235443d8dbd000e3a040068e0d1e120f041df818f11b201b20d8c035000e0034115899b040e03f4109806c834311742b34187861a195422d87e2817b0efc3ec87cf0a92160c3fd8b0281671eb41df875d0fb202f43cb87cf0a92160c7808b0280b300341df87cd02fe066a007c7d90eba0ab427f872c800f016400b80070c221ea40c3800f0bea193c17a8217041a22bc6eb8e97126e19cc018844918be02ca0c3c27d000d048603581b10a7d003e02c80070f52184412b800f024225346f384e88243005c074847d0242001a083c4f7020d04ee7c28186801f001c00b8421001e2b1402c87630f52184412b89530e01003e02c80170842001c12b821705ea11f400780331d9622bc74b86fc80671adc1a486290c6a1f5c15484f90531003e35f8017000e085c02c84210f5218440078953127a3b3a007c05904ae1bf2003c05904ae005c32a830d000e0bd423e80e90066116c52e84210fc61d8c3d1800f117a3814739894d053d003e0198655002e001c23e80e9001e00e400282f5061a016412b826904ce0a8c1418041034100ce32a8017000e11f4074800f0072) (ReplayFast.packedGroup 6 0x23544af809b004608ac5618206804713dc31680071b623a7406d88eb077a05140aa817906460e1401187a30fae0fac715409b800e1fe4399872f0fae1d6c1a4884910a2091434383eb046e079a049c0630056336a031c0010422009c160862d055e0af415c82a301d200442108423084a13e427986e100c637143af8b1f12be25641788e7312123aa4703818680f318b427c8dc51cfe2462000c02705820ae400380e900220004035806d0ff201e413f8e1504d60bc41098b8d171e2afc5c5858703ba252c45485410b620ef40d181450ada15ac4114079804e0b0415c800700020044074806d0ff2108400b80dd00f23b242ff86030bee1a2c3468d7108920bc41098c2b0d6e02366eb807b8452081a03cc02705820ae40038001002203a403687f90842005c214842b00d6195403c85f30c421adc38f82470492133c341853b10a501e632a80070ff203a4210806b16fe01bc3468213026604e422484bf1b2a06e41458d5480df001c5bf8db50f6a0c2a036c421002e097c32888e30a8a1b842754001804e0b0431682b90546004427c8001042e1944031849b05da083445788f3051d018e6e28f6d12b1000627c862d000e1fe402f8dc512be16dc6cd841d0002246432a8a5c80bf001c32a86da809b1e6c1854049828a24ba022c6bf061a19444ed402781d2009c0228011084200ac01b80170a5a101435c88e311da00246eb887910ee01243c28ea1042630b2024c8351b8e003e109800e808b03a40138db10a5a1ae2011c0bb045e0054011809d0fca16ec02b81a0804f3574013861501ba011431684f90dc21d7c498870704fe09e437b8049006e107447888e50471012606e8db1023604540bc850c808b03a40138f131aba0044146804508a61952022c6351ede001c3fb8f5d13c21bea013cd5d0022009c01b804d0296012465c828d05da09fc30887b3042a1944022820d11e222bc74b8e350e1201642f6841c809b3574074862d09f21b843f688f11b36257c72087d71f3e03a4212845b061a195430f83490d1a3d4c1228fb2804f009c745803107ee03746d8802500aa00ec00880e9084a108c0268f3109f218b46ae800700be38545688d71030d017e6ae875f09f201041788213028a0ef402f830b1b96153c2ae81530a1a2c2202fcda718b22e441268288809b052c7ae828d01860c2a013c01101d210942118d5d0082009c0248edd05121bec3f38014804f0104745803107ee03746d88025002203a421284231aba1e046758e0b1f660a2413c81150c06023435b4011804e03747988027002203740038059009a00c4279805f01d2018c15182c10c5a37144b0886700da059c6e382f1042625643168dbd1eda1954367820704521adc04f863112fd01b66d88087003e38742a4809280c736c401d8087003e165c2c8811c80bf3a2c0268031004e36c406e83f7004a0044003805909e611b4047811505460b043168cc7082d0136008800700b210b4074846d00be3574160862d082e23c4472842d01d2359c278804c80bf004421680e908da001c02c861500be3854087862d00563b9202fc011000e016430a842d01d211b46ab802b11c63b946eb85eb0c5a1a3a013c02700be08ac600405f8022009c02f88f111ca0ae46ac8d5c80bf00dc2398d6f1bd2106427b8059035a016e00387f6809b10bc37440458ca203746de892302560b0454a40278156004401384f3008a0044013800700b20a146cd895f11f2220c239804d0022009c0038059050a23c46de890f0295016627b84f90c6a1f9c0d6404d8c5a3714720837d06f601e2022c03708e632e46b7862d09f21b843af88f91b3623a4441895f123e0df46e240278022037415c8d5d004e05a475a84f708ea0a141148e291d7624347db402780620fdc2d5808301d2153442b8cf2803f25bc043401189d2005c00c84e90022113400b80e908da355c4718e2907fe24bc47584e5015e02242178a7e802313a4008801700333b843168b04802314b406e8d5b125e23ac06d8179002e02bc226802b1aae3ed44768e1510ee0044075814100c5004600380171aae23b443b844d005604a40058011005a10c4322863f00321bd449a844709622dfa00cc4e51d160ad432e860c802f1854275400f84560bc4103400d89ee00dc1134007802e001c0078019021e1f6400f83bb07820efc7338aed015a009c018815502ce05ac02c80450aa6029425c804d001a13dc296862d006e03a42368fae801b006400f83bf0782399c007800d000e043c3ec80ad15da0024016802f006205ac02c8017004e01141dd85530972013427580a502ce055435c82a30e3e10a4316803701d20d04236890b12bd0136758804d09f2347c4108d20809b044c26b8d5d09ea1e042bd8d2f103234e2022c5a700d6173c0d38761008a044c26b84f51ab9011627c8aa503b20174585401f800e003c00c810f0fb2005c026801f008a399c05680b302d601646148b03159e328c16b805b195613e4035405b8a3a16142b788850249011600f8007001e006408787d91d02005c00680450936369c3ae82af00b632d43c0878300d607f42148cab159e03a40cb81a3169229f405f808880b7003c0038e81003201146d382af057a0a8c026818f0bee126c02d8151003e043c00b800d00b206f423d83a90b36168c074895f1d8601bc21485b70a86)))) (q (q (q (ReplayFast.packedGroup 6 0x16c3ab416f997200dc02d821305e619540a8838b061a061c279846d0eb21e8c14186e3040e375445780a91d2e278c38241518426195401b80ab08e63754114875915c21afc2d484a311fe38a46eb8d6d0bd61a3a08bc151022e05ae01584fb0c7223c447c88e5122608e429941179a8a18d40a8803704fe016c03581631eba0aec4b68d5d05221bcc3ad80e90f5a185410f821312d613dc2368baf176e045c40788c70641058e31a802b006e016c79788f902c20e2c2368129021e0ffc1e2416191da23e42398aa282a300ac0a888f31c2224646a2863501a60b1401b805b0dce187478288591c02045438a84f70a1605cc20e82851ae605bc0b1415381a60b1461782391e09054606982c510fa22940a98f0502a205146174153800200ac01b87ad0c2a1b8c13980d1033a11b4734415181a60b143738f0510b20454617876b02aa30c20a5c02b10a9051e70682bb1d0209e202dc05b0fcd04e62698129099d04b600088bb1c22099420e81258546090a091c7f90cf90476035876f1091046e03583d31cce06ea065c0cb019a31f208cc06b0f461ea43f4884c822f384474b841f0bda1c0a087c4e901d211b403580370c2a00ac4ad891310fa25544768a1b01de0a0c08587e90ede0f6c4288a3315ba1fe2085c2830dc624fa077c3d31cce154c0dd80a51b6503863fb80ef021617d430180e10eb62162077c21700021b8c01880ef0bee189430d8859105e1bec57681f303f20a5c2d680a9017e088c0a885dd1495042e10b86510fee18d43088001006e0f547b78e0b08da1ad43ac8ad5115a22bc6eb80a501523d3c49b89f90bae042a077c7a90ec6194410b885e81c30f5400086e301d200c420984a9095638ac32882170f46217a06ec5f30df1036e279803301662e0424d40b38066194417a84f30166359a061c4e10a1d02f66de8ac08177238c714803a8167238c6eb8e5c814f0eec0dd409d8dca3a9a019c4f3000e00cc45e809d11c638a40538001016618b417a8e25000a35a427540b38dd21d9c7c487e7115602b676984a8814f02744718e29000e03cc37387671f1218d43f38ba11d1e1364455850f00d5027601580071e561ba204dc4ff126500ce01984ea812700ac27940339b36001c3de861d1b6a1b3c32a8211012600cc07980008127001c6cd80931f1211b40ed40338c5a13e46cd8e73082e11b417a807b0065024e00387bd0c3a1b9c3b3871d1f1236d431a87e700c21b3c32a86e915c2138c0e48f971d1e22ac21e82c7056e0914254848303fe022c72c407988da138c037c611125901b623e89b7046a1fdc04f84c90691017e179805e80c318d43f3875080bf375c77a40598be617d435b40278c6e009a023c68b0d1a1e8c2248e82807718b4427402f814a01da008c211089a0042011c6cf1ae22dfc3448211089200460088064802f35c43678848802301ac05280af07ca011a004c3e50172059c7994001804638540878785000211b400880dd08fa00dc3168009083e23c46de8017054609e46d385f705da0bf446c822b1f9201ba00bc0231c2a043c00080110c5a11b423e80370012107c6cd895f11e236f43c280171b8a126c17688d904563f2402f4017804638540878001002218b4236847d006e002420f88f9110623c44728785000e382c03584eb09d21b8401589430dd609bc3eb87c08013008c70a810f00020044316847d006e1e140038e0b08f611e423680dd09ee016403584dd09d613a4094802b002e14fc27282b50efa1dfc37a87a1126a365417e8009005a00bc6d381170fe20af40aa83e31b9e0d3443d8f6d163d008e01d82b900c2008c27b84f91c1a18d447740238022008c030800108fa00dc23d803b057235742368d7311f2220c73480631972137c2868eb480c700ac30a818a80c3037401d8f31057200dc008802304a200ac000812900d62b2c236847908f60c3402e84f70a0e18b420f88f111f201844378883045201dc7348213014a02a426981b9089201a2030c03b0572357406e8acb00020044011825108f211ec02e85070dc23cc401b8017005611b447888f910de24244418e69042630b47c88eba80bb3ad4021c173126900ee011800108da0044003803b00ba13ac12881291d2218b4370822b006e001c1288017005613ac03587f90086107c27b853f0eb62d1422484d3014a01dc43e887b1d2e21bc38380610e01017601d8007000211b402c80370832010e4788dbd001d00ee000801108f9009e021823103ad008e01180270c5a13cc10c8e8b0c221ecc37085bb12560bb4178894d1bfa09d2013c0230ca20864000846d0022037470682c10d1e35744598dd70c221ecc44088c30d023c7c02e8145007600dc03b84ef09be11e423d822b1ca1008e309845100460b0434087b31ab9008e00080110c5a08642368d6711c638a46b9841b006e36040a28e9c8003004401382a305720b04000821100c6008c03680791ace238c6eb8e2680f3004401382a305720b04031802300da0a543768001000e03a430e87bd09d61c747888777117101b624d82ed0dda00ac31684eb170213e4420875b04a60bfc796402380c600ac0008027055e0b0415e82a301d2004403c842b0852008c0368b1e8047009c15182c100c600ac03c84dd00d618543708001042218b415c8007055e0af4074801100da0bc43fc80931192) (ReplayFast.packedGroup 6 0xe6c0478a5281c729240718081149628b40cc819101fe05645208a27147a0e541c68a53147e04dc17984ff057504de0408a4b07aa0d144008a5081c72924073813701c60eac1c9839f074e294c5208a3f147208ec27d84ff04a9038e5248a3d01f6285a038c59d00e1023e2ce81a1147a0204525811f034a067c5208a27071e04bc51f8181011e03a429a8a4f024e1c8c7ae408f947e28f44be8095011e049c7408da701c635e20d0ca3d0102292c0008a17034a067c5208a27071e28fc093c25d14760bcc19e40e7826e29240408a4b03c6294c0938a3d0e4e039c0bc4127826e0904093808114960a8c0d08001142e067c5138247065a0bd451f42478166068c14182ef1ec906860388081149606840c141e38102292c123805b026e29240408a4b105a20cc5288a4f0e4a28f417084ff000202cc1658a170dfe078c0cf8a3b07d60cf451342558f1e02045258a490b0a3c6c3ef876f05e625d452788df05b60f1a120c0810482292a0d0c12f144e067c50b4137949202045258007026e09e45298801100e202c4078a51149e293452082e904aa0e4c1c783f5147a28fc19f8727147609740d04279800e0204525839b148220843508a4c826f02045258007026e294c1cd82468483069450b4137800e29240408241149501c65248081149604dc00380710b4616845298241901e29041c98397147a1c9c6ef40718102292c09b85af000e28b40cc8a4108f628b40408a470b4a0e6451c8071013d04de3f58a4914a604dc1208a2d0102292c0cb8a1684831c845278727147a0b8c0408a4b0b42291c120848d149a210c123ca17034a2902120c4ff000205ec1658e0b039e2b3209bca490102292c09b80e781ce1dba09bc179026e090451685a101d205cc2aa85491f12070c14f82c084830204525819903220ddc1bf8159024e289c51f8a39056e091c69e413782e605e40408a4b057604dc5168199024e0f540dbc38d02b70bcc51f41378b420e9c6e940e78a3a285a040c06b05620abc1588081105620ec41b815b0aea0aac07381b3026e16440b986350d65039e04082b1055620dc527883f00d6171c50b851f1492135c2878241036e039c7338279147509061588081107e29044158a5302d2044c1b38a3c8103056c158806b0482293c040878105710906158806b0ec60aba0d4c007149e1d8c3b086e710b1056e52184af148e12ec5228439098a293415882c314a60d242c7815b046a11dc00388fd106e20fc4a58a4f148218ec12086c882b7290c2628a4d00d6056c2c885970b8616fc51682bf02ae293c0698ec30c9606a455c415b82b60ad2161c2b100d6016c41582bf149e1e04157415b8562001c415883f0bae294c520815b06c228b47518a3e856b290c25d8a45095e01ac16182c709f20ad426b8a48858f11441c542c3948612bc26282b10aea01ac27984df006e0ad402d863507161acc1a486030f2a08a456a87cb116620dc2eb888101fa216215ac4f90a1a2922158ca4300d60ac421682b5058310242278a44856b0ac40358efd0ae20ac4528806b056a1b3c0038a1d08be1eb42cb8b88856b3c845268a5117ae29120d4c06b0f02016c52984b5149a20340d482e90df6192c5214081856a29442ba805b14a601ac003845f143a155c2cb82b90f9e0f4c040880d149a191c37d83331ad50ae6157806a856b016c529806b12fa25ec3ff8803149a06a4323825505d21bec15a86dd1a9d0ad602d8a530ffe29342628a428563294425d84c5148a2f5c52642af942e0abc00082b1056a292c15c8a490b2215d4521871b14760b0450e87bf085a3742160c71b147612ec2628a45149a0afc3de87bf08a2374215fc761100a0af602d8a52855f285c15a8a4b057229242c88575055e28743898a4f0ec2016c5218a53098a201452642b98a3e0ac2157c11f056a292c15785d6856b1484158c713149d0abe3de84f308960ff4522429f88961184522427985063a04000827f1446051c7068279055e294414f857b0fa60c2c188855f06b228b40ac81bd09ea32e2157c27f05063a047068279028e001c00086ff149e1dbc3a184fb14910aae03588370ebe293a14fc6f50f2e3b2214cc6550d9e0b4a092c8bd1cd501d6372862d08e600dc76688f91c52366c44188ff12be01d424e849f02aa202c40d82fb0e52049439542938dc602ca147c5ab01410a362d385ab1dd50a2e22684f2850f05a4167428189fa371213ec0ab157509de0038229036109d6476887711c621e400380370f4a2524051c3e5014509ce3eb805b0dc2026a138c62d055a13fc397895f1b3603ca137c4f7010909960bb8db11afd048630a812084c700dc4ce4257806e1162126c05b1511092e545806a849305643634243842e16ea118c62d11d1089e01b8fae813718b404d40cf8256033a0fec05b12e1040e01a810283f700d474941f1842e2cd206fc0df000107ae0698c2e83d31bbc0c941e78c6227820f2c2f50f2505960b280b283bb14c405941d78dca2b220e6c037158d07260358f02838f00d450d41c585563d620e1c6351edd06f603581b8836b3f44059411d80b604720d9c85700d506c632a8ae0835f016c1e241ad9bc228c20d1cb9d0165068670682768337016c379419380b638020c5c05b1a7d062602d875082ff016c3a740dd80b60372013c2c3004d05e602d875282e7)) (q (ReplayFast.packedGroup 6 0x137c27784090ace16fc267404985260aa431684f903aa008a01fc6d70362084403d400581a6002400080b3007e00143af84f90a25001605982830c22179c0038f8908da0014457868e800b179445d8e111b72001420d403f800202cc17a86150c22183c2f280090526001c6b88b7f030e362445788bb1c22246c6b6803f004606c47c4809708da106c1a78416804702cc15489ee80130004059827b00c2000415482f50012008c457400980c2000415482f501020024011c8f311763794008c40509d1002646988c710fa01c4030862d00020aa417a8293000e193c3678011117a381443585b7129a258c0478099009228cc4db842108fa00240158023080608442248207024608a402c404980e2001c367800101660a0c030862d05520bd40358293000e084c103809d0eb6212442987d707761ccc18f84f700910276109800101660a0c6d880610c5a034c17a8293013a02d41b58167028a0c7a04cc071000e000414980b30f4639546b8408f806e08ac003800f0f4a399c051401180e2001c367800100c20aa417a81a31bca35c4274801104562bc410883c9089209d420340118002018415482f509d23894002800700e2068c6b88de50c9e234c3168db1002216dc6cd841d09ee150c0aa808f08da3b32047c0070d9e352c2f98eff08050046000829300c20aa417a84e91c4a00140038071034635c46f286cf0c9e234c438862d00d6257c77680e9002210a4215800900460844103822906921adc3eb86370e562c7c3ad83de8047001c6b886cf07922dfc12c85f31b76352c39984f7049100460748db10002018415482f509d2001c03881a31ae23794367864f01a600440118f411e7e0f242fc85fb0c2e0164165840d03a1020603880610c5a000415482f50526001c47d8d990be2238c45e81dd1bca35c4274820d0d9e08447ce83c880e30184316800105ea02cc308865100e222bc72e40719e9e02ca030c00105ea0a4c05980070a0e1dbc0bc84e9010a0a8c30a812900c201c45c2899b00062b0a038c0070a0e1dbc2748085025205cc02d80d31b62150c31a8e1b0386079c35e86090c161dc2030c0071f11013e6bb8948809b02045258a1700e2013402780c114a6162404783db148206fc16c839f074e28fc0308a38811f020450b8071009a013c0608a530132293c171808f14962004405880f14a229345208647072628b407b8a490e861e0c38940c187560e540df4099809e01340408a4b0132207c4038a41072a294a04cc0811496285c16e804f009a01c41ed8a41037e0eac1cf83a714a628fc51c858900c31e3c11d83cd11b614043f0404f809a023c50b8071010228f407a8a2d009e018452081c10aa602640608a4f0e461b4452940c1809e285c0478a3d01ea28b407d8a490b3a135c288852e81330204525880f103e20645298a4f14a20e942c18791147e1f3c1898715147501860278a17011e28f407a8a2d009a01c40408a4b07b60f5c1e9839b071e06ac5298a3f144e1c8c400880b062a293c5288a4d1476191c3c18714809f285c0478a3d01ea28b407d8a49009a01c40408a4b12fa25ec02d8a53009e0f6c1e9838f0356201c400880b147e289c5278a51149a0c5439f873714761c543e686770cf21832027ca1700e2023c51e80f101f202040e081411af6285c0408a4b00b6294c520880f011e28f407a8a2d01f629242ce80c10a42293c39f873709ae0932026c08f009a29040278a3d055a0d9c15e404f8102285c038804d0aa601840268a41011e013c51f835d062628e451d81cf05be0b42027c08f00c20b340408a1700e201340df8a4104d6013c51d4061809a285c03880810aa6023c0268a4100b6294c1b08a3f06d628e40e780ed1476285c0388081037e013e18c80e6809b001c0478a1700e2020452583e507ce013c51681b90b1603dc07a8a49147a01845278521009a016c5298377147e04cc02d8a53000e0204525830b0f1a1e5c3ed8a5112e615b445485b4809b28b40ae82d102be073c51c809906e60dfc0988a3f009a294a030c00710661d0c52982d106fe073c51c404f811e285c038800707ca0f9c07183e912fa25ec0d58a2701ca28f407d82ad1492016c706859d14a6037c1b8837b147e28e404b80e900c2294418e8a3b04da34ec02781cb0bbe062c3d98f8880c320e403040e5942e01c40d58a27011e001c1f283e701c6039451f826b14760c74073ca510f2e0c42072c081149615bc50b8071000e0f9c1f2808f062e294441c883d105a293c5268a5305ba148431d858906ea16d451c8921039e1aec168876481c702cc1538283147a28ec07182c8811f285c0388001011e03940b48113000e28f4154805b14a60d9c1b88a41147e0c141f240e58002285c0388081145a06e40df81410776039400383e5048e0df415482bc81cb020450b8071037e06e40008a4b08d60f4c0728a3d024e28fc3c58a5310022944099879704b503960db8000811f000450b80710102023c0b48ea1037e0e340ad83d281c70784150408f8002285c040800700e2259c1778305147d01c60408a4b011e06940cb8a41145a01c40738393034101c60408a4b033e289c0cb8a2d025e01c4047800112fa25ec0868113147a06840c282a900b6294c1bd8a3901ca34ea047c0811496038c50b81a5032e067c5208a2d144e01c409781830726) (ReplayFast.packedGroup 6 0x12fc20188e311da21e42a2887704062474039818d03222882005c01d00021b94035862d006e007c18682510056008c01280a90006009c07480510c42185c00583c9095a396415283cf07a207fa005c0e908f211ec00e80010dca01ac3168037003e0c34128802b0046185400187a30f761f24021862d01a600043728003009213dc281841d0f42159c00588f080a303a423c847b08da007400086e500d618b401b801f061a09440158023004a02a430a80d30caa000c346868b089211743d187bb024213dc281841d044e1e842b388f102aa002e17c813f1212002c2654029803e1d7400e80010dca01ac3168037061a09440158023004a02a432a8003004e00a4094842b085201440268783163e01845278059045a02fa026c0a903e60f3c05f82a5009a1a1c26740618eba1e0c58f8a4f097e1a32028c6150dca084410285451e52238c4a6826108061c0c22489648053007c3ae801d00021b94035862d006e0c34128802b00460094054861501a6000c074846d005200bc22481390076185c02888f110f6107473484f7009101464848ad30161012600180851d6a0acc3c1403b8caa1a343448f3706960d1c05f802d01d500be0158e18805308041028077110212da012c00302d2046a011c0030002084c1798283004630b40a2886d10e221cc6eb8879025a23241038e69078608a42368fa680470004141800302d204b446380230f461eb43688eea80470c941908141014d007e275801d80021b94001801d004613e4012875f0052007c01782f303ca399c36885c5113213bc50e401f80021b9400e802309f200943af802900620fdc001823502ee034c057803b0da23de414c83d909021804318807f0f0e007c543403b8ebe16a43c0845f010e337a017c62d1b62000c0bb80d300021b9401e80b505460752014c003089a2e0c5a285a70b5616a436886cf0f810096279801d004613e4001823502ee195400d846d09021ff411e8e29125e23fc1474023803a000437280030156008c3af862d09f200dc2398d6f08ea08c411388f11b3608a43eb81551bc621bc462895f1b8a0a8c1db83b905da00941ea83d3018a117c00940258776000c00082130506373461683210f5a0f6a011c4f3003a0a2c05580030002008c3e38075039a1b44367828c804700ac10982f300ca21b44388dd711e63aa46ab401d80021b94001830d003a05dc11a847d09f23ddc04f81090c5a1d8405c8d8f0e51007618680010dca195400e875f0046194c0c38a5d0c5a13e43f687a3042223c46cd8dbd1212257c38287010e5e09747544023803a13e405d8238803b13cc1868655000600ac00e829d04a61f1c6ba8449042213e401d88f111ca36f4437840300ca25241a880a907a5007600082f3042600ac27c803b11e223946de870c803703a404f8051003610c2007c0551de500266d182f31ba224a2002cb890007002400080b3000e000c01b801d1c16008c00780050caa3e240d8827705ea11b420d85eb11f622bc45988f3110208e43d2802f14ba175c4b38245043e078411b4005803a001c01485d70092259c002846d004a13dc0008009000600dc01180cf018e22bc0aa88bb1d6a0a8c0d14049800a11b400180370002029417a822b042e3752014c049000b0004002829300520bd41214049800600dc000846d128602f443d4025801e00740128d73005300040048003006e008c003801d1c1602cc7c4822b042e033c45788b31bae3a5c44089370f4a175c01480a500e60554736814e805337fc26784491ac5003e0008009000600dc011800711e236f4007846d15823e22007c8f9110623c40018037000e00744a185d71b9e36f40038155001e053a012c0010012000c01b80230c6a016c003801d1c160014149841d11e223e46de8deb1106193c0e186b508da08a401789430bae003c4b340238c5a13e47c18022803b000c01b800900020a4c23980ab003a0aa431684f900923f0c1bb8226803b000400480050006007400380290d9e19546b882771802009422487e28053000c227822b004b00040048005000600740558473006e0a4c0598c011b1a11d4018887d10f23a5c47f849d0b56146c7278aec803b02cc177804900c20542001c0d3000a002400080b3000e0bd402480030506084c014802500620072012cd5715ba238c04681b0803b000400480d305ea01240018029042636c400280b3000e0fdc18280611f1206c41178091003a0092030c44f0f663df474f4029842618d402d82f5000e11f432f80150daa3e2422986050c0e3a7c1128305006234ec4578b15172a22ec1be81a28007000400482f50092001c03080030d9e19547c48d71036211b4240808b00520f942d580af0026228c46586888053001c000800905ea01240018f890362025c045848108da35c4367806100b6212c715875b0b4e00a44578903007e02845c340298b4e0024488852309ee092a001c0610002002417a804900b6001414980b3000e194410b8243089e397445788b31bae241443a89370cde358c35f86c30f461e9c3d88003007a24bc1f287431095000e45d862b0c5e16ac057806500ce1274001802902861054237847104ce13540ef854680c3000400482f5009236c406980b3000e382c4db847d0cbe070c7c482290c0a181c32d865d042e081c45788f3047200c4012805500fa))) (q (q (ReplayFast.packedGroup 6 0x239427f862d1b36257c3978de10caa30cc3eb83cb1466000410984ff053610d424581f503de087c5e4400b800211f427f830d021218b40b84005801213cc762800100060024271830d02120bec00240098006002400089b701e623c44728917000213fc3ae87810916335a004c00309d6000427980e909fa26dc145848b197613c421740038002000c01a80ab0012004c37084ff0c5a107423982270536002c47c8d9b02aa055c018888312be15cc114801d0eba075c3978e81054603d46e08ad90a9a006200ec0010d9e1b4475d8ee905460a040354019800218b427f86e10eba075c3978dc701ea1eb43e78ae2802700040048003015600d414584e309fe18b420e847311f238a444188ff1b1a127c11486bf1eee01d400240098002000c055803501d211b400484ff0c5a10741138e291b3624344af800b09d21d7c6e280f50a4d002e30a8ee080130004074846d000602ac01a8d5f051613cc01580091bea084c77b8160801300040158035019a1b944ad86a710ba21c40924003800200d427f862d083a23c46cd8dbd1212257c00186e10caa0c340048251030e29743af8dc50f4608440eb82a30e021c147408ea904fe0bb46d34009800200d427f862d083a23c447282390007000401a84ff0c5a107447c830d0006138c00280931225001606b8d5d09360e741a44003800200d427f862d083a23e4074865308f211ec0158f2f093613c4180830317b9000600580030002002400c844f002605dc6d880d3033a0454151801d014a02bc0de800502820bcc73c81f0803b002401784e8803300ec004800b0006004c0bb823508fa26dc04f8421014a0072009c0090076002c00980a9003a13a2009c009006e00ec035800b000600040b4802509d200ac228801d014a06f423581bf0282013c3d783bb10da21cc0a588c90646098419340098006004c0bb8db101a635fc00c80130016085c001823502ee00043288009015e00740138079009610d404f81f70191009e005800101d213cc236806e8013004c001800900021b9400c800b042e08d40bb844f007a24bc7338005004e0a8c44c80a5060e164400e8b9709de17f450e86d080130064009800b042e000c11a844f001216ac057814500ce21dc48380430939002600980010dca002c01e82a3008a19440044045802600f4151800105e600640058217089e000c01586131ace238c47688f31c0a21dc49d82691db20c1c03485b280871294236889c804f21b443b8dd712ae250402140138016006422780030156009c02d82c5008a020c062801301d215340d9404588e6002c00181691d6a13dc14284751c5208a447f8e2d050d010e00086e50016000c0b483d30ca2398c1da83af0fae1b4415186c10ec239c4395403b842e002a00cc00b000600640bb823508fa085c4a3809f00aa015c05284b9069217143f9801d005313bc4c1401d8056114477c8d668033000c013805b058a18d401b8029003a02a401d84f3003222bc4598e971102010c70583d5008a11b43598fa70c06196c32e8229032601cc285850902aa0ecc17c889a808b000c7348aef00ed010e0058c5f000100660058027005200740548003007613cc10b8651058a016c00c8e6307720ec40bd83d507a20f3c07087630f52108c21286fb017e06a41a18ab4807700a400e80a9005f002c015845111ce359a014c00b00020864014802f028a13cc3d9828300be3992017c029004e000c02d800b000213cc37186110f660a0c73288af1bae3a5c49b8703008a278a014c00b0e9a0002013c00b0c5a13e401b841d11e2008e4728d671ef50076733800302d20f4c00281a703750066005821715a9002e00e8003001618d40118507035e172c00c84e880470074001800b1a8a000401180270052020c0b48861000900a6005801d004600a4018861f000600040138693058a03a42a6824f0826137c22b856702f6142c75a40299802073411485a90361009e17981508047034c001800b04c90076001800b058a18d400e850703d20e2c23c847b00b90076005865500060c3450c80370eb20e2c6a282c5004e00040118029005e194c0c3803114ba108c212821d06960072017c6e308da00ac48c895d00c6238c2f584f71bae052c105820f01ba098410880468053008c0058003071618d416286e703163c1470784e304a6064c0f5875b0ca6112427b85ad00560762011c00b0caa000c1868a19006e1d641c5846d0002084c0b782f3003e375445780a911e6054a00fc21305e6081a00ec29703fd002e32a8003003a002c0bb82350b96008c00f84e9003700ac226801b0c2a100c2368bb28047000c2e5852d136d002e00e800b022235ba00cc6150031002e00f801d006e18b403580010dca000c18682510056008c00586d11ae23bba005c01d00021b94035862d006e007c18682510056008c01280a90caa000c013875d0052010c0058129085610a40268783163e01845c880590746074a005c0430052007c3ae801d00021b94035862d006e0c34128802b00460094054861501a603a4005846d043637540178229089204e401d80bf0c2e17440fc87d70f0609bc11840438052007c3ae801d00021b94035862d006e0c34128802b0046009405486150caa000c108800b025210ac021805903a608b40ca83a3017e14d45364043842202a4015868d0892) (ReplayFast.packedGroup 6 0x8d401c8e3f019623c447c8dbd1272224c72f8e63098207941ea811f0021003e0018015046a003c23e806d1ba605f46fc401980060034000801b0196006200dc01d09d20004001800d003a007c01c80cb029618544718d570035007e0068003110d00760068003002a003c349801b003a2bf4240847f0051007600084fb007200ac22686670039003e00a800d01aa05340ba800e803b000c00686e70c3a383c704875b0411006e001801508fa2bf200ac0030036005400f822b019e372400e401f801a000c00d8007002a00cc13b8d71003a21f443d88f31b7a356409a803e803700040068003002a00d400f806b0c6a0084227821708e6006c43e887b1c2224e420d83ff1ac604640d74021803e13a400680010006007c0b18e3e803f000c00a80ab003e00847c4844f042e11cc0008009001a000c7c48651002a00d44568229128a2274704849f0c2236bc480402180020034001801f0196005405585a90042113c10b865104ae1b0425288a11a8d00860018009002a16a400f86350caa3d4c6e986bf045211cc0008015015600d42518e231b19007e00180010c6a0054055846d09f61534011847511f238a4114888311fe006c2d38593093a28742278298803700040068015006a07ec0774015801200340018001002a006c003876f00d6382c00b811d10a20f8c197801f085210ac210825f152600ac48988ec803f002400680030002006c00a80071c1604743b7806b10a20cbc19f83e50f861edc01a80e908da11ec23c894301b221f4511888d12b604ea00dc009000600040068015000e00d431a801b1f1208ac36a8165019e180c459818f11022e0407e8020803700040ae803508da24940ed4015801a000c0008e3f003600540018001001a002400d86351c7e032c27d801f0dc6009410b8611004e11b401683d51c1638bc457888d1d2e040c4f189f90e0100b600680030002009c23680e9003e13ec00d80cb0ec600b47a388891c8900b6000800d000600943d487630846085c27d863507a600b401781490df607a40f981ed044613bc3e58bca805f00240018d25193e07f44078d1c805b00340008e6709be143c2e18f1c804f000c000800d0036007c0128e3f019600d401381db11e223e4484888301de317c2eb402780023d1c70181c6804b000c00680310d26187c22d8655061a0e2c0c384ef0d1a11ec23c834b068e04f200fc4f30037000c00680011c7e032c01a802b12b6098c434887d08da23e40e380ef03b601aa00ac421021e13ca008c00900020ec41da82a302aa0402006c003004e006c01687b30c2208fc001800900363a04706800d0062004400f8635000e382c23e89b7002a197c3598425084608cc32d879f05120c2c09980ea803f00040138011006a0574012801e803700040138011036a006c059401f801a13a40008011000e382c0ae8035004e194410a822b0256031c45788b31bae11b47088911110224dc03980a509f610742f2802d0f6619cc224801f099d00b600684f2804f00040048003001a18d40088007138232e423681b5117a366c274802383b60002006c0030022001c0068613042a0bc4013806b0ede008c22586511386002a013c00300020044178800d000e008c2258e490166126c5d08dcb0185008e0018023001a11f4229402380020034008803502ba009400080230022057401a800d0256031c457846d11e6097c0744023800200440ae8035001a008c012c473018d008e00080090022057401a800d000e382c063846d01d20d247888f69046d003600180090022001c31a89c1001a04a44db81b1045200cc30a82f104261c646ab400d801200040018011000e18d44e0846d05e200d40ae8dcf10fa21ec45d8dbd036a23ec70685eb0046003470d402380060024000801102ba001c31a89c108da00d46e7887d05e221ec6de88fb0bd638444de401f8b4e14942eb401d84fa000200dce05129a39b2009c003000206240bf82a3020d00460018009002625a40a382bb1c1a3a04109827f052a004430887b305ee1944340823f115e375c2288e97118624dc78f866d028a1afc27489e30e1500460018013028e0a4414a8edd0576004431a8f5d0caa351465c896d03361dbc3b9861501a2045c11a89b70082006c0ff8095011200b402940118006004c0a38291052a084c31a8f5d1a8a32e40cd821f09ee004414d844d1752135c33d40118006195418680111431004e00982830dc6007400080cd0ca2088200ec0010006004c3718283019a084c1798267117a3814739894d1d52007c114810b0361006654080008027004c3a684f2802713ac0018001019a004457e846d01263c52008c001000605ac0b7400b801219cc33787a30e2d002602d8003800200e427f862d083a23c40118002800b39cc49e8ad5113a19ba001c0010006001c01986e1007213fc316841d04e2366c3ad875f12be01ac139809b002e000401c841d05e223e444988f11b7a239410982071d5238f400840038002000c002800b001213fc0798e291b3624344af8f7908fa004c27480010006001400480f31ef211f447888e51ab1004e00082350ebe0a0429482a302da3aea005c005000618a411a82988013000400287bd00063de436786d10dd2138c23e81c909fe122c279828d015a334a002c00100060024002875d0dc208d400580f311e2)) (q (ReplayFast.packedGroup 3 0x4c00680110012001c00b4013801e000c003876e802301ac007c003000a003400081ad09f60044706818f001e00c465c8dc702b2047c082888f1ce62622007c00d00060044706818f170200040038003002a003c27d80391f12199c23e4011801a00440038009000a00040d68013117a366c0ed846d02ca2702009c001000a12840074011800618d2007c0db0009001e0038005803213a40068003000200540048e3f0036032c01c84fb003218d411a82170ca2003c22784f30c221b8c00881db08da03a46e980050536180c44788bd038a004c134811f03c900460018015001200340008019001e13cc00d8651042e) (ReplayFast.packedGroup 1 0x28001000600340098007002e00540088009001e085c0b28e0d031e26246eb89370016114427440178ca2002200ac0b70013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529960 : (runProg 6 (evenMask 217) (s529960,get4 s529960 0) p529960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u70 := (R u6 Z247 6)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u74 := (R Z5875 u10 10)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1025 21),Z4638,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z5464 u36 36),(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩,(R u113 Z2514 113)⟩,⟨⟨Z331,Z3388,Z331,Z331⟩,⟨Z1292,(R Z4860 u36 36),Z1292,Z1292⟩,⟨(R u119 Z2023 119),(R Z5713 u36 36),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z2776⟩,⟨⟨Z533,Z3690,Z533,Z533⟩,⟨Z1485,Z5144,Z1485,Z1485⟩,⟨Z2212,Z5815,Z2212,Z2212⟩,(R Z2967 u42 42)⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,⟨Z1574,Z5334,Z1574,Z1574⟩,(R u109 Z2364 109),Z3099⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u85 85),(R Z4746 u76 76),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1855,Z5505,Z1855,Z1855⟩,(R u113 Z2555 113)⟩,⟨⟨Z351,Z3456,Z351,Z351⟩,⟨Z1336,Z4889,Z1336,Z1336⟩,⟨Z2054,Z5741,Z2054,Z2054⟩,(R u119 Z2821 119)⟩,⟨⟨Z575,Z3760,Z575,Z575⟩,⟨Z1522,Z5207,Z1522,Z1522⟩,⟨Z2261,Z5859,Z2261,Z2261⟩,Z3005⟩,⟨⟨Z794,Z4324,Z794,Z794⟩,⟨Z1592,Z5369,Z1592,Z1592⟩,(R u109 Z2423 109),Z3153⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3307,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1200 20),Z4788,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u109 Z1911 109),(R Z5612 u36 36),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z401 u70 70),Z3561,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1383,(R Z4941 u76 76),Z1383,Z1383⟩,⟨Z2071,(R Z5758 u36 36),Z2071,Z2071⟩,Z2854⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨Z1540,Z5263,Z1540,Z1540⟩,⟨(R u45 Z2297 45),Z5879,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3034⟩,⟨⟨(R Z829 u76 76),(R Z4474 u36 36),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1616,Z5392,Z1616,Z1616⟩,Z2468,Z3199⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3323,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1241,Z4817,Z1241,Z1241⟩,⟨Z1971,(R Z5667 u36 36),Z1971,Z1971⟩,Z2736⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3620,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨(R u84 Z1425 84),(R Z5050 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5782 u36 36),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,(R u49 Z2895 49)⟩,⟨⟨Z751,Z3856,Z751,Z751⟩,⟨Z1557,Z5304,Z1557,Z1557⟩,(R u109 Z2325 109),Z3058⟩,⟨⟨(R u84 Z1007 84),(R Z4554 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1646,Z5438,Z1646,Z1646⟩,Z2486,(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3271,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4696,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u106 Z1749 106),Z5477,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2518 113)⟩,⟨⟨Z335,Z3422,Z335,Z335⟩,⟨(R u74 Z1317 74),Z4868,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2033,Z5720,Z2033,Z2033⟩,Z2781⟩,⟨⟨Z537,Z3701,Z537,Z537⟩,⟨Z1496,Z5180,Z1496,Z1496⟩,⟨Z2231,Z5828,Z2231,Z2231⟩,(R Z2971 u42 42)⟩,⟨⟨Z776,(R (R Z4084 u36 36) u76 76),Z776,Z776⟩,⟨Z1578,Z5352,Z1578,Z1578⟩,(R u45 Z2385 45),Z3103⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3292,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1129,Z4765,Z1129,Z1129⟩,⟨Z1861,Z5541,Z1861,Z1861⟩,Z2575⟩,⟨⟨(R u6 Z355 6),Z3512,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨Z1354,Z4895,Z1354,Z1354⟩,⟨Z2058,Z5745,Z2058,Z2058⟩,(R u119 Z2828 119)⟩,⟨⟨Z590,Z3764,Z590,Z590⟩,⟨Z1527,Z5219,Z1527,Z1527⟩,⟨(R Z2267 u36 36),Z5864,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3020⟩,⟨⟨Z805,(R Z4332 u36 36),Z805,Z805⟩,⟨Z1597,(R Z5373 u36 36),Z1597,Z1597⟩,Z2452,Z3169⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3311,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1214 84),Z4793,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1924,Z5640,Z1924,Z1924⟩,(R u84 Z2673 84)⟩,⟨⟨(R Z405 u70 70),Z3602,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1388,(R Z4986 u76 76),Z1388,Z1388⟩,⟨Z2075,(R Z5763 u36 36),Z2075,Z2075⟩,(R Z2865 u55 55)⟩,⟨⟨(R u74 Z698 74),Z3830,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1545,Z5267,Z1545,Z1545⟩,⟨(R u109 Z2313 109),Z5884,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3041⟩,⟨⟨(R u84 Z920 84),(R Z4514 u36 36),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1629,Z5405,Z1629,Z1629⟩,Z2472,Z3204⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3327,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R Z1261 u17 17),(R Z4839 u36 36),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1975 u70 70),Z5682,(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2750⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z3637,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨(R u84 Z1438 84),Z5072,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5787 u36 36),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u113 Z2924 113)⟩,⟨⟨Z756,Z3866,Z756,Z756⟩,⟨Z1561,Z5308,Z1561,Z1561⟩,Z2329,Z3080⟩,⟨⟨(R u84 Z1011 84),(R Z4568 u36 36),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1652,Z5449,Z1652,Z1652⟩,(R u49 Z2492 49),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3275,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨(R u106 Z1753 106),Z5485,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2527 49)⟩,⟨⟨Z342,Z3428,Z342,Z342⟩,⟨(R u74 Z1322 74),Z4873,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2040,Z5724,Z2040,Z2040⟩,Z2785⟩,⟨⟨Z556,Z3727,Z556,Z556⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨Z2238,Z5832,Z2238,Z2238⟩,Z2983⟩,⟨⟨Z781,Z4250,Z781,Z781⟩,⟨Z1583,Z5360,Z1583,Z1583⟩,(R u109 Z2409 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3296,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u119 Z1173 119),(R Z4774 u36 36),(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R Z1867 u99 99),(R Z5549 u36 36),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨Z378,Z3522,Z378,Z378⟩,⟨Z1371,Z4899,Z1371,Z1371⟩,⟨Z2062,Z5749,Z2062,Z2062⟩,(R u119 Z2833 119)⟩,⟨⟨(R u109 Z653 109),Z3771,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1532,Z5242,Z1532,Z1532⟩,⟨Z2273,Z5868,Z2273,Z2273⟩,Z3024⟩,⟨⟨Z812,Z4352,Z812,Z812⟩,⟨Z1601,(R Z5378 u36 36),Z1601,Z1601⟩,Z2456,Z3175⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3315,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1221 84),Z4797,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u6 Z1943 6),Z5646,(R u6 Z1943 6),(R u6 Z1943 6)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R u1 Z426 1),Z3608,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5012 u36 36) u76 76),Z1392,Z1392⟩,⟨Z2081,(R Z5767 u36 36),Z2081,Z2081⟩,(R u119 Z2869 119)⟩,⟨⟨(R u74 Z716 74),Z3845,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1549,Z5280,Z1549,Z1549⟩,⟨(R u109 Z2317 109),Z5889,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3047⟩,⟨⟨(R u84 Z968 84),Z4532,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1634,Z5409,Z1634,Z1634⟩,Z2478,Z3208⟩⟩,⟨⟨⟨Z320,Z3375,Z320,Z320⟩,⟨Z1274,Z4850,Z1274,Z1274⟩,⟨(R u35 Z1982 35),Z5699,(R u35 Z1982 35),(R u35 Z1982 35)⟩,Z2758⟩,⟨⟨Z515,Z3644,Z515,Z515⟩,⟨(R u21 Z1449 21),Z5085,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5794,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z761,Z3881,Z761,Z761⟩,⟨Z1566,Z5316,Z1566,Z1566⟩,(R u109 (R u106 Z2356 106) 109),Z3085⟩,⟨⟨(R u84 Z1015 84),(R Z4580 u36 36),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1656,(R Z5454 u36 36),Z1656,Z1656⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3280,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1096 6),(R Z4736 u76 76),(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z5501,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,(R u113 Z2550 113)⟩,⟨⟨Z347,Z3434,Z347,Z347⟩,⟨(R u74 Z1330 74),Z4879,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2050,Z5730,Z2050,Z2050⟩,(R u119 Z2817 119)⟩,⟨⟨(R Z561 u76 76),Z3733,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1513,Z5199,Z1513,Z1513⟩,⟨Z2242,Z5836,Z2242,Z2242⟩,(R u106 Z2988 106)⟩,⟨⟨Z787,Z4270,Z787,Z787⟩,⟨Z1588,Z5364,Z1588,Z1588⟩,(R u109 Z2419 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3303,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1182,Z4784,Z1182,Z1182⟩,⟨(R u45 Z1873 45),Z5579,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2616 113)⟩,⟨⟨Z388,Z3555,Z388,Z388⟩,⟨Z1379,Z4903,Z1379,Z1379⟩,⟨Z2066,(R Z5753 u36 36),Z2066,Z2066⟩,(R u119 Z2837 119)⟩,⟨⟨(R u109 Z660 109),Z3811,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,Z5254,Z1536,Z1536⟩,⟨(R u106 Z2280 106),Z5872,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3029⟩,⟨⟨(R Z825 u76 76),Z4390,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1605,Z5382,Z1605,Z1605⟩,Z2460,Z3189⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3319,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1232,Z4808,Z1232,Z1232⟩,⟨Z1961,Z5660,Z1961,Z1961⟩,(R u113 Z2713 113)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3613,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u20 Z1411 20),(R Z5033 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5777 u36 36),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u119 Z2876 119)⟩,⟨⟨Z730,Z3852,Z730,Z730⟩,⟨Z1553,Z5288,Z1553,Z1553⟩,(R u109 Z2321 109),Z3051⟩,⟨⟨(R u20 Z1000 20),Z4540,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1639,Z5413,Z1639,Z1639⟩,Z2482,Z3218⟩⟩,⟨⟨⟨(R Z324 u5 5),Z3382,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1285,Z4856,Z1285,Z1285⟩,⟨(R u119 Z2006 119),Z5706,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2771⟩,⟨⟨Z520,Z3651,Z520,Z520⟩,⟨Z1476,Z5098,Z1476,Z1476⟩,⟨(R u35 Z2197 35),Z5808,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2942⟩,⟨⟨Z768,Z3890,Z768,Z768⟩,⟨Z1570,Z5323,Z1570,Z1570⟩,(R u109 (R u106 Z2360 106) 109),Z3090⟩,⟨⟨(R u84 Z1019 84),Z4626,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2509 113),(R u119 Z3257 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1027 21),Z4640,(R u21 Z1027 21),(R u21 Z1027 21)⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z5465 u36 36),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,(R u113 Z2515 113)⟩,⟨⟨Z332,Z3390,Z332,Z332⟩,⟨Z1295,(R Z4863 u36 36),Z1295,Z1295⟩,⟨(R Z2025 u99 99),(R Z5714 u36 36),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2777⟩,⟨⟨Z534,Z3691,Z534,Z534⟩,⟨Z1486,Z5147,Z1486,Z1486⟩,⟨Z2219,Z5823,Z2219,Z2219⟩,Z2968⟩,⟨⟨Z773,Z4032,Z773,Z773⟩,⟨Z1575,Z5337,Z1575,Z1575⟩,(R u109 Z2365 109),Z3100⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3286,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1125 u70 70) u85 85),(R Z4748 u76 76),(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨Z1856,Z5506,Z1856,Z1856⟩,(R u113 Z2556 113)⟩,⟨⟨Z352,Z3460,Z352,Z352⟩,⟨Z1341,Z4890,Z1341,Z1341⟩,⟨(R Z2055 u36 36),Z5742,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u119 Z2822 119)⟩,⟨⟨(R Z586 u10 10),Z3761,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1524,Z5211,Z1524,Z1524⟩,⟨(R (R Z2263 u36 36) u42 42),Z5860,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3006⟩,⟨⟨Z795,Z4326,Z795,Z795⟩,⟨Z1594,Z5370,Z1594,Z1594⟩,(R u109 Z2424 109),Z3158⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3308,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1201 20),(R Z4789 u36 36),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u109 Z1912 109),Z5627,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u84 Z2669 84)⟩,⟨⟨(R Z402 u70 70),Z3598,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1384,(R (R Z4942 u36 36) u76 76),Z1384,Z1384⟩,⟨Z2072,(R Z5759 u36 36),Z2072,Z2072⟩,Z2856⟩,⟨⟨(R u6 Z673 6),Z3823,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1541,Z5264,Z1541,Z1541⟩,⟨(R u45 Z2298 45),Z5880,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3035⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4476 u36 36),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1622,Z5393,Z1622,Z1622⟩,Z2469,Z3200⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z3324,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R Z1256 u17 17),Z4821,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z1972 u70 70),(R Z5668 u36 36),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2746⟩,⟨⟨(R u74 Z502 74),Z3632,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u84 Z1429 84),(R Z5054 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z2174 106),(R Z5783 u36 36),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u49 Z2902 49)⟩,⟨⟨Z752,Z3857,Z752,Z752⟩,⟨Z1558,Z5305,Z1558,Z1558⟩,(R u109 Z2326 109),Z3064⟩,⟨⟨(R u84 Z1008 84),(R Z4556 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1647,Z5441,Z1647,Z1647⟩,Z2487,(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3272,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R (R Z1046 u5 5) u17 17) 21),Z4698,(R u21 (R (R Z1046 u5 5) u17 17) 21),(R u21 (R (R Z1046 u5 5) u17 17) 21)⟩,⟨Z1750,Z5480,Z1750,Z1750⟩,(R u113 Z2519 113)⟩,⟨⟨Z336,Z3424,Z336,Z336⟩,⟨Z1318,Z4870,Z1318,Z1318⟩,⟨Z2034,Z5721,Z2034,Z2034⟩,Z2782⟩,⟨⟨Z538,Z3716,Z538,Z538⟩,⟨(R Z1497 u85 85),Z5182,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2234,Z5829,Z2234,Z2234⟩,(R Z2972 u42 42)⟩,⟨⟨Z777,(R Z4216 u36 36),Z777,Z777⟩,⟨Z1579,Z5355,Z1579,Z1579⟩,(R u45 Z2386 45),Z3104⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3293,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 Z1143 21),Z4766,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1862,(R Z5542 u36 36),Z1862,Z1862⟩,(R u49 (R u35 Z2578 35) 49)⟩,⟨⟨(R u6 Z357 6),Z3517,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1357,Z4896,Z1357,Z1357⟩,⟨Z2059,Z5746,Z2059,Z2059⟩,(R u119 Z2830 119)⟩,⟨⟨(R u45 Z622 45),Z3765,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1528,Z5220,Z1528,Z1528⟩,⟨(R u106 Z2269 106),Z5865,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3021⟩,⟨⟨Z806,Z4338,Z806,Z806⟩,⟨Z1598,(R Z5374 u36 36),Z1598,Z1598⟩,Z2453,Z3170⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3312,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1215 84),Z4794,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1936,Z5643,Z1936,Z1936⟩,(R u84 Z2674 84)⟩,⟨⟨Z406,Z3603,Z406,Z406⟩,⟨Z1389,(R Z5007 u76 76),Z1389,Z1389⟩,⟨Z2077,(R Z5764 u36 36),Z2077,Z2077⟩,Z2866⟩,⟨⟨Z700,Z3831,Z700,Z700⟩,⟨Z1546,(R Z5268 u36 36),Z1546,Z1546⟩,⟨(R u109 Z2314 109),Z5885,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3044⟩,⟨⟨(R u84 Z923 84),(R Z4516 u36 36),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1630,Z5406,Z1630,Z1630⟩,Z2473,Z3205⟩⟩,⟨⟨⟨Z300,Z3328,Z300,Z300⟩,⟨Z1262,Z4844,Z1262,Z1262⟩,⟨(R Z1976 u70 70),Z5683,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2755⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z3639,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨(R Z1443 u76 76),Z5073,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5790,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u113 Z2927 113)⟩,⟨⟨Z757,Z3868,Z757,Z757⟩,⟨Z1562,Z5309,Z1562,Z1562⟩,(R u45 Z2331 45),Z3081⟩,⟨⟨(R u84 Z1012 84),(R Z4570 u36 36),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1653,Z5451,Z1653,Z1653⟩,(R u49 Z2495 49),(R u119 Z3245 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3276,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u6 Z1084 6) 21),Z4718,(R u21 (R u6 Z1084 6) 21),(R u21 (R u6 Z1084 6) 21)⟩,⟨Z1761,Z5487,Z1761,Z1761⟩,(R u49 Z2528 49)⟩,⟨⟨Z343,Z3430,Z343,Z343⟩,⟨Z1323,Z4874,Z1323,Z1323⟩,⟨Z2044,Z5727,Z2044,Z2044⟩,Z2786⟩,⟨⟨Z557,Z3729,Z557,Z557⟩,⟨Z1501,Z5193,Z1501,Z1501⟩,⟨(R Z2239 u99 99),Z5833,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u106 Z2984 106)⟩,⟨⟨Z782,Z4252,Z782,Z782⟩,⟨Z1585,Z5361,Z1585,Z1585⟩,(R u109 Z2410 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z88,Z3297,Z88,Z88⟩,⟨(R u119 Z1174 119),Z4775,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R Z1868 u99 99),(R Z5550 u36 36),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u113 Z2603 113)⟩,⟨⟨Z384,Z3524,Z384,Z384⟩,⟨Z1373,Z4900,Z1373,Z1373⟩,⟨Z2063,Z5750,Z2063,Z2063⟩,(R u119 Z2834 119)⟩,⟨⟨(R u109 Z654 109),Z3773,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1533,Z5243,Z1533,Z1533⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,Z3025⟩,⟨⟨Z813,Z4354,Z813,Z813⟩,⟨Z1602,(R Z5379 u36 36),Z1602,Z1602⟩,Z2457,Z3176⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3316,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1225 84),Z4798,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1951,(R Z5653 u36 36),Z1951,Z1951⟩,(R u49 (R u21 Z2700 21) 49)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3609,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1393,(R (R Z5013 u36 36) u76 76),Z1393,Z1393⟩,⟨Z2082,(R Z5774 u36 36),Z2082,Z2082⟩,(R u119 Z2870 119)⟩,⟨⟨(R Z721 u70 70),Z3847,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1550,Z5284,Z1550,Z1550⟩,⟨(R u109 Z2318 109),Z5890,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3048⟩,⟨⟨(R u84 Z970 84),Z4534,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1635,Z5410,Z1635,Z1635⟩,Z2479,Z3209⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3376,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨Z1280,Z4851,Z1280,Z1280⟩,⟨(R u35 Z1984 35),Z5700,(R u35 Z1984 35),(R u35 Z1984 35)⟩,Z2759⟩,⟨⟨Z516,Z3645,Z516,Z516⟩,⟨(R u21 Z1452 21),Z5086,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5802,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z762,Z3885,Z762,Z762⟩,⟨Z1567,Z5318,Z1567,Z1567⟩,(R u109 Z2357 109),Z3086⟩,⟨⟨(R u84 Z1016 84),(R Z4584 u36 36),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1657,Z5455,Z1657,Z1657⟩,(R u113 Z2506 113),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3281,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R Z4742 u76 76),Z1117,Z1117⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5502,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,(R u113 Z2551 113)⟩,⟨⟨Z348,Z3439,Z348,Z348⟩,⟨(R u74 Z1331 74),Z4880,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2051 u36 36),Z5731,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u119 Z2818 119)⟩,⟨⟨(R Z562 u76 76),Z3738,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1518,Z5203,Z1518,Z1518⟩,⟨Z2248,Z5837,Z2248,Z2248⟩,(R u106 Z2991 106)⟩,⟨⟨Z788,Z4272,Z788,Z788⟩,⟨Z1589,Z5365,Z1589,Z1589⟩,(R u109 Z2420 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3304,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1187 20),Z4785,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u109 Z1899 109),Z5593,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u20 Z2646 20)⟩,⟨⟨Z389,Z3557,Z389,Z389⟩,⟨Z1380,(R Z4915 u76 76),Z1380,Z1380⟩,⟨Z2067,(R Z5755 u36 36),Z2067,Z2067⟩,(R u119 Z2838 119)⟩,⟨⟨(R u109 Z663 109),Z3813,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1537,Z5255,Z1537,Z1537⟩,⟨(R u106 Z2282 106),Z5874,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3031⟩,⟨⟨(R Z826 u76 76),Z4450,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1606,Z5385,Z1606,Z1606⟩,Z2461,Z3193⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1235,Z4809,Z1235,Z1235⟩,⟨Z1962,Z5661,Z1962,Z1962⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R u65 Z443 65),Z3614,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u20 Z1412 20),(R Z5046 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u109 Z2121 109),(R Z5778 u36 36),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2880⟩,⟨⟨Z732,Z3853,Z732,Z732⟩,⟨Z1554,Z5290,Z1554,Z1554⟩,(R u109 Z2322 109),Z3052⟩,⟨⟨(R u20 Z1001 20),Z4546,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1642,Z5414,Z1642,Z1642⟩,Z2483,(R Z3232 u55 55)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3384,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1286,Z4857,Z1286,Z1286⟩,⟨(R u119 Z2011 119),(R Z5708 u36 36),(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2772⟩,⟨⟨Z522,Z3680,Z522,Z522⟩,⟨Z1477,Z5101,Z1477,Z1477⟩,⟨(R u35 Z2198 35),Z5811,(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z2946⟩,⟨⟨Z769,Z3986,Z769,Z769⟩,⟨Z1571,Z5325,Z1571,Z1571⟩,(R u109 (R u106 Z2361 106) 109),Z3094⟩,⟨⟨(R u84 Z1020 84),Z4630,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5461,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2510 113),Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3269,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1032 21),Z4648,(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z5468 u36 36),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u113 Z2516 113)⟩,⟨⟨Z333,Z3392,Z333,Z333⟩,⟨Z1297,(R Z4864 u36 36),Z1297,Z1297⟩,⟨Z2030,(R Z5716 u36 36),Z2030,Z2030⟩,Z2779⟩,⟨⟨Z535,Z3694,Z535,Z535⟩,⟨(R Z1494 u85 85),(R Z5151 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2222,Z5824,Z2222,Z2222⟩,(R Z2969 u42 42)⟩,⟨⟨Z774,Z4034,Z774,Z774⟩,⟨Z1576,Z5341,Z1576,Z1576⟩,(R u45 Z2383 45),Z3101⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3289,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1126 u70 70) u85 85),(R Z4749 u76 76),(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨Z1857,Z5507,Z1857,Z1857⟩,(R u113 Z2558 113)⟩,⟨⟨Z353,Z3471,Z353,Z353⟩,⟨Z1344,Z4893,Z1344,Z1344⟩,⟨(R Z2056 u36 36),Z5743,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u119 Z2823 119)⟩,⟨⟨(R Z588 u10 10),Z3762,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1525,(R Z5212 u36 36),Z1525,Z1525⟩,⟨(R (R Z2264 u36 36) u42 42),Z5861,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3009⟩,⟨⟨Z796,Z4328,Z796,Z796⟩,⟨Z1595,Z5371,Z1595,Z1595⟩,Z2433,Z3159⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3309,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1209 84),Z4790,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u109 Z1917 109),Z5628,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z403 u70 70),Z3599,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1386,(R Z4949 u76 76),Z1386,Z1386⟩,⟨Z2073,(R Z5760 u36 36),Z2073,Z2073⟩,(R Z2861 u55 55)⟩,⟨⟨(R u6 Z685 6),Z3826,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1542,Z5265,Z1542,Z1542⟩,⟨(R u45 Z2299 45),Z5881,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3037⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,Z5394,Z1627,Z1627⟩,Z2470,Z3201⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3325,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R Z1257 u17 17),Z4833,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z1973 u70 70),(R Z5669 u36 36),(R Z1973 u70 70),(R Z1973 u70 70)⟩,Z2748⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3633,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨(R u84 Z1431 84),Z5058,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z5784 u36 36),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u49 Z2908 49)⟩,⟨⟨Z753,Z3860,Z753,Z753⟩,⟨Z1559,Z5306,Z1559,Z1559⟩,(R u109 Z2327 109),Z3077⟩,⟨⟨(R u84 Z1009 84),(R Z4558 u36 36),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1648,Z5443,Z1648,Z1648⟩,(R u49 Z2490 49),(R u119 Z3239 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R (R Z1048 u5 5) u17 17) 21),Z4702,(R u21 (R (R Z1048 u5 5) u17 17) 21),(R u21 (R (R Z1048 u5 5) u17 17) 21)⟩,⟨Z1751,Z5483,Z1751,Z1751⟩,(R u113 Z2521 113)⟩,⟨⟨Z340,Z3425,Z340,Z340⟩,⟨(R u74 Z1320 74),Z4871,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2038,Z5722,Z2038,Z2038⟩,Z2783⟩,⟨⟨Z551,Z3725,Z551,Z551⟩,⟨(R Z1498 u85 85),Z5186,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2236 u99 99),Z5830,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2976⟩,⟨⟨Z778,Z4224,Z778,Z778⟩,⟨Z1580,Z5358,Z1580,Z1580⟩,(R u45 Z2393 45),Z3105⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3294,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u119 Z1164 119),Z4768,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨(R Z1865 u99 99),(R Z5543 u36 36),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z362,Z3519,Z362,Z362⟩,⟨Z1360,Z4897,Z1360,Z1360⟩,⟨Z2060,Z5747,Z2060,Z2060⟩,(R u119 Z2831 119)⟩,⟨⟨(R u45 Z628 45),Z3767,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1529,Z5221,Z1529,Z1529⟩,⟨(R u106 Z2270 106),Z5866,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3022⟩,⟨⟨Z807,Z4340,Z807,Z807⟩,⟨Z1599,(R Z5376 u36 36),Z1599,Z1599⟩,Z2454,Z3171⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3313,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1219 84),Z4795,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u6 Z1937 6),Z5644,(R u6 Z1937 6),(R u6 Z1937 6)⟩,Z2675⟩,⟨⟨(R u1 Z420 1),Z3604,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,(R Z5010 u76 76),Z1390,Z1390⟩,⟨Z2079,(R Z5765 u36 36),Z2079,Z2079⟩,(R u119 Z2867 119)⟩,⟨⟨(R u74 Z703 74),Z3842,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1547,(R Z5272 u36 36),Z1547,Z1547⟩,⟨(R u109 Z2315 109),Z5886,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3045⟩,⟨⟨Z934,Z4518,Z934,Z934⟩,⟨Z1631,Z5407,Z1631,Z1631⟩,Z2474,Z3206⟩⟩,⟨⟨⟨Z309,Z3372,Z309,Z309⟩,⟨Z1267,Z4846,Z1267,Z1267⟩,⟨Z1977,Z5697,Z1977,Z1977⟩,Z2756⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨Z1447,Z5077,Z1447,Z1447⟩,⟨(R u106 Z2179 106),Z5792,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u113 Z2928 113)⟩,⟨⟨Z758,Z3875,Z758,Z758⟩,⟨Z1563,Z5311,Z1563,Z1563⟩,(R u45 Z2332 45),Z3082⟩,⟨⟨(R u84 Z1013 84),(R Z4572 u36 36),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1654,Z5452,Z1654,Z1654⟩,(R u49 Z2496 49),(R u119 Z3246 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3278,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1085 21),Z4720,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u35 Z1782 35),Z5499,(R u35 Z1782 35),(R u35 Z1782 35)⟩,(R u49 Z2530 49)⟩,⟨⟨Z344,Z3432,Z344,Z344⟩,⟨(R u74 Z1324 74),Z4877,(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2045,Z5728,Z2045,Z2045⟩,(R u119 Z2815 119)⟩,⟨⟨(R Z559 u76 76),Z3730,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1506,Z5196,Z1506,Z1506⟩,⟨(R Z2240 u99 99),Z5834,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z2985⟩,⟨⟨Z783,Z4266,Z783,Z783⟩,⟨Z1586,Z5362,Z1586,Z1586⟩,(R u109 Z2411 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3301,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u119 Z1175 119),Z4780,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨(R Z1869 u99 99),Z5561,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨Z386,Z3525,Z386,Z386⟩,⟨Z1374,Z4901,Z1374,Z1374⟩,⟨Z2064,Z5751,Z2064,Z2064⟩,(R u119 Z2835 119)⟩,⟨⟨(R u109 Z657 109),Z3774,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1534,(R Z5248 u36 36),Z1534,Z1534⟩,⟨Z2276,Z5870,Z2276,Z2276⟩,Z3026⟩,⟨⟨Z819,Z4356,Z819,Z819⟩,⟨Z1603,(R Z5380 u36 36),Z1603,Z1603⟩,Z2458,Z3186⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3317,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1226 84),Z4802,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1953,Z5658,Z1953,Z1953⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3610,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u20 Z1402 20),(R Z5028 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z5775 u36 36),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u119 Z2874 119)⟩,⟨⟨Z724,Z3849,Z724,Z724⟩,⟨Z1551,Z5286,Z1551,Z1551⟩,(R u109 Z2319 109),Z3049⟩,⟨⟨(R u84 Z971 84),Z4536,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1636,Z5411,Z1636,Z1636⟩,Z2480,Z3210⟩⟩,⟨⟨⟨(R Z322 u5 5),Z3378,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1282,Z4854,Z1282,Z1282⟩,⟨(R u35 Z1995 35),Z5701,(R u35 Z1995 35),(R u35 Z1995 35)⟩,Z2760⟩,⟨⟨Z518,Z3647,Z518,Z518⟩,⟨(R u21 Z1458 21),Z5087,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u106 Z2183 106),Z5803,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u113 Z2937 113)⟩,⟨⟨Z764,Z3886,Z764,Z764⟩,⟨Z1568,Z5319,Z1568,Z1568⟩,(R u109 Z2358 109),Z3088⟩,⟨⟨(R u84 Z1017 84),(R Z4588 u36 36),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1658,Z5456,Z1658,Z1658⟩,(R u113 Z2507 113),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3282,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1120,(R Z4743 u76 76),Z1120,Z1120⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),Z5503,(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,(R u113 Z2553 113)⟩,⟨⟨Z349,Z3451,Z349,Z349⟩,⟨(R u74 Z1333 74),Z4881,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R Z2052 u36 36),Z5738,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u119 Z2819 119)⟩,⟨⟨Z564,Z3756,Z564,Z564⟩,⟨Z1519,Z5204,Z1519,Z1519⟩,⟨Z2249,Z5854,Z2249,Z2249⟩,Z2994⟩,⟨⟨Z789,(R Z4274 u36 36),Z789,Z789⟩,⟨Z1590,Z5367,Z1590,Z1590⟩,(R u109 Z2421 109),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3305,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1188 20),Z4786,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u109 Z1905 109),Z5595,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2663 84)⟩,⟨⟨Z399,Z3559,Z399,Z399⟩,⟨Z1381,(R Z4931 u76 76),Z1381,Z1381⟩,⟨Z2068,(R Z5756 u36 36),Z2068,Z2068⟩,(R u119 Z2839 119)⟩,⟨⟨(R u109 Z664 109),Z3814,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1538,Z5260,Z1538,Z1538⟩,⟨Z2285,Z5876,Z2285,Z2285⟩,Z3032⟩,⟨⟨Z827,Z4470,Z827,Z827⟩,⟨Z1609,Z5386,Z1609,Z1609⟩,Z2466,Z3195⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1236,Z4810,Z1236,Z1236⟩,⟨Z1964,Z5662,Z1964,Z1964⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R u65 Z446 65),Z3618,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1414 20),(R Z5047 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z5779 u36 36),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,Z2892⟩,⟨⟨Z741,Z3854,Z741,Z741⟩,⟨Z1555,Z5302,Z1555,Z1555⟩,(R u109 Z2323 109),Z3053⟩,⟨⟨(R u20 Z1002 20),Z4550,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1644,Z5415,Z1644,Z1644⟩,Z2484,(R Z3233 u55 55)⟩⟩,⟨⟨⟨Z329,Z3385,Z329,Z329⟩,⟨Z1287,Z4858,Z1287,Z1287⟩,⟨(R u119 Z2013 119),(R Z5711 u36 36),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2774⟩,⟨⟨Z525,Z3686,Z525,Z525⟩,⟨Z1479,(R Z5138 u36 36),Z1479,Z1479⟩,⟨Z2199,Z5812,Z2199,Z2199⟩,Z2953⟩,⟨⟨Z770,Z3988,Z770,Z770⟩,⟨Z1572,Z5326,Z1572,Z1572⟩,(R u109 (R u106 Z2362 106) 109),Z3095⟩,⟨⟨(R u84 Z1021 84),Z4632,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,(R u113 Z2511 113),Z3264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3270,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u21 (R (R Z1044 u5 5) u17 17) 21),Z4694,(R u21 (R (R Z1044 u5 5) u17 17) 21),(R u21 (R (R Z1044 u5 5) u17 17) 21)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z5472 u36 36),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2517 113)⟩,⟨⟨Z334,Z3399,Z334,Z334⟩,⟨Z1315,(R Z4865 u36 36),Z1315,Z1315⟩,⟨Z2032,Z5717,Z2032,Z2032⟩,Z2780⟩,⟨⟨Z536,Z3696,Z536,Z536⟩,⟨(R Z1495 u85 85),Z5169,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2225,Z5827,Z2225,Z2225⟩,(R Z2970 u42 42)⟩,⟨⟨Z775,Z4036,Z775,Z775⟩,⟨Z1577,Z5349,Z1577,Z1577⟩,(R u45 Z2384 45),Z3102⟩⟩,⟨⟨⟨Z35,Z3291,Z35,Z35⟩,⟨(R (R Z1127 u70 70) u85 85),Z4752,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨Z1859,Z5508,Z1859,Z1859⟩,Z2574⟩,⟨⟨(R u6 Z354 6),Z3472,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1353,Z4894,Z1353,Z1353⟩,⟨Z2057,Z5744,Z2057,Z2057⟩,(R u119 Z2827 119)⟩,⟨⟨(R Z589 u10 10),Z3763,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1526,Z5217,Z1526,Z1526⟩,⟨(R (R Z2266 u36 36) u42 42),Z5863,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3018⟩,⟨⟨Z801,(R Z4330 u36 36),Z801,Z801⟩,⟨Z1596,Z5372,Z1596,Z1596⟩,Z2435,Z3163⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3310,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1213 84),Z4791,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1920,Z5631,Z1920,Z1920⟩,(R u84 Z2672 84)⟩,⟨⟨Z404,Z3601,Z404,Z404⟩,⟨Z1387,(R Z4961 u76 76),Z1387,Z1387⟩,⟨Z2074,(R Z5762 u36 36),Z2074,Z2074⟩,(R Z2864 u55 55)⟩,⟨⟨(R Z694 u10 10),Z3829,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1544,Z5266,Z1544,Z1544⟩,⟨(R u45 Z2312 45),Z5882,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3038⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4498,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1628,Z5395,Z1628,Z1628⟩,Z2471,Z3202⟩⟩,⟨⟨⟨(R u6 (R Z271 u5 5) 6),Z3326,(R u6 (R Z271 u5 5) 6),(R u6 (R Z271 u5 5) 6)⟩,⟨(R Z1260 u17 17),Z4838,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z1974 u70 70),(R Z5671 u36 36),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2749⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3635,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨(R u84 Z1435 84),Z5062,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u106 Z2176 106),(R Z5785 u36 36),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z755,Z3861,Z755,Z755⟩,⟨Z1560,Z5307,Z1560,Z1560⟩,(R u109 Z2328 109),Z3079⟩,⟨⟨(R u84 Z1010 84),(R Z4560 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1651,Z5446,Z1651,Z1651⟩,(R u49 Z2491 49),(R u119 Z3242 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R (R Z1049 u5 5) u17 17) 21),Z4706,(R u21 (R (R Z1049 u5 5) u17 17) 21),(R u21 (R (R Z1049 u5 5) u17 17) 21)⟩,⟨(R u106 Z1752 106),Z5484,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2522⟩,⟨⟨Z341,Z3427,Z341,Z341⟩,⟨Z1321,Z4872,Z1321,Z1321⟩,⟨Z2039,Z5723,Z2039,Z2039⟩,Z2784⟩,⟨⟨Z555,Z3726,Z555,Z555⟩,⟨(R Z1499 u85 85),Z5189,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2237 u99 99),Z5831,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2979⟩,⟨⟨Z779,Z4236,Z779,Z779⟩,⟨Z1582,Z5359,Z1582,Z1582⟩,(R u45 Z2396 45),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3295,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u119 Z1165 119),Z4773,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R Z1866 u99 99),(R Z5545 u36 36),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u49 (R u35 Z2591 35) 49)⟩,⟨⟨(R u6 Z368 6),Z3521,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1370,Z4898,Z1370,Z1370⟩,⟨Z2061,Z5748,Z2061,Z2061⟩,(R u119 Z2832 119)⟩,⟨⟨(R u109 Z648 109),Z3769,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1530,Z5239,Z1530,Z1530⟩,⟨(R u106 Z2271 106),Z5867,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3023⟩,⟨⟨Z811,Z4350,Z811,Z811⟩,⟨Z1600,(R Z5377 u36 36),Z1600,Z1600⟩,Z2455,Z3173⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3314,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1220 84),Z4796,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u6 Z1940 6),Z5645,(R u6 Z1940 6),(R u6 Z1940 6)⟩,Z2681⟩,⟨⟨(R u1 Z423 1),Z3606,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1391,(R Z5011 u76 76),Z1391,Z1391⟩,⟨Z2080,(R Z5766 u36 36),Z2080,Z2080⟩,(R u119 Z2868 119)⟩,⟨⟨(R u74 Z709 74),Z3843,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1548,(R Z5276 u36 36),Z1548,Z1548⟩,⟨(R u109 Z2316 109),Z5888,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3046⟩,⟨⟨(R u84 Z967 84),Z4520,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1633,Z5408,Z1633,Z1633⟩,Z2476,Z3207⟩⟩,⟨⟨⟨Z310,Z3373,Z310,Z310⟩,⟨Z1273,(R Z4849 u36 36),Z1273,Z1273⟩,⟨(R u35 Z1978 35),Z5698,(R u35 Z1978 35),(R u35 Z1978 35)⟩,Z2757⟩,⟨⟨Z513,Z3642,Z513,Z513⟩,⟨Z1448,(R Z5078 u36 36),Z1448,Z1448⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5793,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u113 Z2930 113)⟩,⟨⟨Z759,Z3880,Z759,Z759⟩,⟨Z1565,Z5315,Z1565,Z1565⟩,(R u45 Z2333 45),Z3084⟩,⟨⟨(R u84 Z1014 84),(R Z4576 u36 36),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1655,Z5453,Z1655,Z1655⟩,(R u49 Z2499 49),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3279,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u6 Z1086 6) 21),(R Z4735 u76 76),(R u21 (R u6 Z1086 6) 21),(R u21 (R u6 Z1086 6) 21)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5500,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,(R u113 Z2549 113)⟩,⟨⟨Z346,Z3433,Z346,Z346⟩,⟨(R u74 Z1326 74),Z4878,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2046,Z5729,Z2046,Z2046⟩,(R u119 Z2816 119)⟩,⟨⟨(R Z560 u76 76),Z3732,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1510,Z5197,Z1510,Z1510⟩,⟨(R Z2241 u99 99),Z5835,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u106 Z2986 106)⟩,⟨⟨Z784,Z4268,Z784,Z784⟩,⟨Z1587,(R Z5363 u36 36),Z1587,Z1587⟩,(R u109 Z2412 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3302,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z1176 u85 85),Z4782,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1870,Z5576,Z1870,Z1870⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨Z387,Z3553,Z387,Z387⟩,⟨Z1377,Z4902,Z1377,Z1377⟩,⟨Z2065,Z5752,Z2065,Z2065⟩,(R u119 Z2836 119)⟩,⟨⟨(R u109 Z659 109),Z3810,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1535,Z5253,Z1535,Z1535⟩,⟨(R u106 Z2279 106),Z5871,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3028⟩,⟨⟨(R Z824 u76 76),Z4386,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1604,(R Z5381 u36 36),Z1604,Z1604⟩,Z2459,Z3188⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1227 84),Z4805,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1956,Z5659,Z1956,Z1956⟩,(R u113 Z2712 113)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3612,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u20 Z1408 20),(R Z5031 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5776 u36 36),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u119 Z2875 119)⟩,⟨⟨Z729,Z3850,Z729,Z729⟩,⟨Z1552,Z5287,Z1552,Z1552⟩,(R u109 Z2320 109),Z3050⟩,⟨⟨Z988,Z4538,Z988,Z988⟩,⟨Z1638,Z5412,Z1638,Z1638⟩,Z2481,Z3211⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3380,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1283,Z4855,Z1283,Z1283⟩,⟨(R Z2001 u55 55),Z5703,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2762⟩,⟨⟨Z519,Z3649,Z519,Z519⟩,⟨Z1474,Z5091,Z1474,Z1474⟩,⟨Z2189,Z5807,Z2189,Z2189⟩,(R u113 Z2939 113)⟩,⟨⟨Z767,Z3887,Z767,Z767⟩,⟨Z1569,Z5322,Z1569,Z1569⟩,(R u109 Z2359 109),Z3089⟩,⟨⟨(R u84 Z1018 84),Z4598,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2508 113),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1123 u70 70) u85 85),(R Z4745 u76 76),(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5504,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u113 Z2554 113)⟩,⟨⟨Z350,Z3452,Z350,Z350⟩,⟨(R u74 Z1334 74),Z4882,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R Z2053 u36 36),Z5740,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u119 Z2820 119)⟩,⟨⟨Z572,Z3758,Z572,Z572⟩,⟨Z1521,Z5205,Z1521,Z1521⟩,⟨Z2252,Z5856,Z2252,Z2252⟩,Z2999⟩,⟨⟨Z790,Z4322,Z790,Z790⟩,⟨Z1591,Z5368,Z1591,Z1591⟩,(R u109 Z2422 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3306,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1199 20),Z4787,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u109 Z1906 109),Z5603,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z400 u70 70),Z3560,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1382,(R Z4940 u76 76),Z1382,Z1382⟩,⟨Z2069,(R Z5757 u36 36),Z2069,Z2069⟩,Z2840⟩,⟨⟨Z665,Z3816,Z665,Z665⟩,⟨Z1539,Z5262,Z1539,Z1539⟩,⟨(R Z2293 u76 76),Z5877,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3033⟩,⟨⟨(R Z828 u76 76),Z4472,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1610,Z5389,Z1610,Z1610⟩,Z2467,Z3197⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3322,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1238,Z4812,Z1238,Z1238⟩,⟨Z1967,(R Z5664 u36 36),Z1967,Z1967⟩,Z2734⟩,⟨⟨(R u65 Z449 65),Z3619,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1422 84),(R Z5049 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5780 u36 36),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,Z2893⟩,⟨⟨Z747,Z3855,Z747,Z747⟩,⟨Z1556,Z5303,Z1556,Z1556⟩,(R u109 Z2324 109),Z3055⟩,⟨⟨(R u20 Z1006 20),Z4552,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1645,Z5416,Z1645,Z1645⟩,Z2485,Z3234⟩⟩,⟨⟨⟨Z330,Z3386,Z330,Z330⟩,⟨Z1288,(R Z4859 u36 36),Z1288,Z1288⟩,⟨(R u119 Z2019 119),(R Z5712 u36 36),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2775⟩,⟨⟨Z531,Z3689,Z531,Z531⟩,⟨Z1480,Z5143,Z1480,Z1480⟩,⟨(R u35 Z2209 35),Z5814,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z2959⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,⟨Z1573,Z5329,Z1573,Z1573⟩,(R u109 Z2363 109),Z3097⟩,⟨⟨(R u84 Z1022 84),Z4636,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u42 42),Z5463,(R (R (R Z1733 u33 33) u36 36) u42 42),(R (R (R Z1733 u33 33) u36 36) u42 42)⟩,(R u113 Z2512 113),Z3266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529960 ok529960)
