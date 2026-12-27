import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s529665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808609) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 1143993478645710864) (lf 59927477723149) (lf 59927477723149)) (node (lf 12101532535098593320968) (lf 9372026971011221946454) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16712016073)) (node (node (lf 13892722827) (lf 3211543) (lf 13892722827) (lf 13892722827)) (node (lf 103915996995733) (lf 7379562415175108132908) (lf 103915996995733) (lf 103915996995733)) (lf 44535388905489) (lf 70926084202605)) (node (node (lf 10256777044239291924486) (lf 3408225) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 1126004372998078618) (lf 8855355988668131672116) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 103972048137830297584173128) (lf 69827109511223)) (node (node (lf 53328528793617) (lf 1008900885470511148) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115691405487) (lf 9150503900445091135552) (lf 106115691405487) (lf 106115691405487)) (lf 106390194929471084095471648) (lf 17114816755))) (node (node (node (lf 1409392645) (lf 116061638510497148659695680) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 7896026204447548293148) (lf 7449468967) (lf 7449468967)) (node (lf 1053955576194228362) (lf 1540156) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 110016824881924623630630956)) (node (node (lf 82209907429036952849055752) (lf 3195179) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309043) (lf 9150503889449974857772) (lf 4228309043) (lf 4228309043)) (lf 132505178595533) (lf 141303419347177)) (node (node (lf 10671595675) (lf 3244397) (lf 10671595675) (lf 10671595675)) (node (lf 68723570810909) (lf 7896125297933001785398) (lf 68723570810909) (lf 68723570810909)) (lf 1117015867454570696) (lf 136905775308983)) (node (node (lf 15100813469) (lf 900825489529700416) (lf 15100813469) (lf 15100813469)) (node (lf 7084410014100092207262) (lf 8265060189303468556360) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9445746397716005126304) (lf 141304224719085))) (node (node (node (lf 106507) (lf 141303956250849) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (lf 8707854109071898132620) (lf 8855504637150434525356)) (node (node (lf 172051) (lf 3162431) (lf 172051) (lf 172051)) (node (lf 1107989974220161190) (lf 837765193840148526) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8265082710607389065360) (lf 16443662547)) (node (node (lf 88521223397517) (lf 3228021) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472877) (lf 9298167919530025418806) (lf 139101174472877) (lf 139101174472877)) (lf 2056347) (lf 66528440393817)) (node (node (lf 12282355879) (lf 7084324422609508073488) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744829) (lf 8855401037858544992332) (lf 141300197744829) (lf 141300197744829)) (lf 1892515) (lf 2089087))) (node (node (node (lf 112709673787531) (lf 3350935) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061901273753084066) (lf 9372026940224896368670) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1695947) (lf 110621361574202983892762670)) (node (node (lf 83418980840616371454885892) (lf 3359055) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094124083) (lf 8265069182209072152622) (lf 4094124083) (lf 4094124083)) (lf 7986683991) (lf 112434528969722038816768052)) (node (node (lf 8117414157133615939732) (lf 3416479) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356211743) (lf 8265069188806141919290) (lf 35738356211743) (lf 35738356211743)) (lf 15101321423) (lf 141303956283625)) (node (node (lf 1450121) (lf 8264961079325340647440) (lf 1450121) (lf 1450121)) (node (lf 1459221260487196744) (lf 9372026966613175435342) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1892455) (lf 140204310388959)))) (node (node (node (node (lf 155655) (lf 70927023611969) (lf 155655) (lf 155655)) (node (lf 103915460010125) (lf 9371954874934276915216) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 9298240000213807661152) (lf 15638143177) (lf 15638143177)) (lf 893035)) (node (node (lf 11745353867) (lf 3326231) (lf 11745353867) (lf 11745353867)) (node (lf 134702322573461) (lf 7896071249239915102252) (lf 134702322573461) (lf 134702322573461)) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 14564139157) (lf 3514795) (lf 14564139157) (lf 14564139157)) (node (lf 68723839311931) (lf 8264979114614571089974) (lf 68723839311931) (lf 68723839311931)) (lf 12691900407449987498056) (lf 113039213253971786519593046)) (node (node (lf 10625756950164884652048) (lf 1008901984982138926) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691307167) (lf 1080969471202066496) (lf 106115691307167) (lf 106115691307167)) (lf 141302345490641) (lf 2072701))) (node (node (node (lf 10000375941) (lf 116061638501487749844697152) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 9371810766343270563868) (lf 16040468655) (lf 16040468655)) (node (lf 59928820162573) (lf 1933420) (lf 59928820162573) (lf 59928820162573)) (lf 110016824881924623227781164)) (node (node (lf 14026940557) (lf 3326251) (lf 14026940557) (lf 14026940557)) (node (lf 7986470967) (lf 8855446056262632734764) (lf 7986470967) (lf 7986470967)) (lf 132506252353743) (lf 9445818464107210014928)) (node (node (lf 12550660251) (lf 3162479) (lf 12550660251) (lf 12550660251)) (node (lf 95509714830349899919622172) (lf 963870381587464246) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1827037) (lf 140204310323415)) (node (node (lf 15100813457) (lf 1144024267454660680) (lf 15100813457) (lf 15100813457)) (node (lf 9371810785588483047582) (lf 1117002666804412488) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 876645) (lf 141304224653501))) (node (node (node (lf 1269899) (lf 9482770506746634698944) (lf 1269899) (lf 1269899)) (node (lf 16174686353) (lf 8264961087021922041886) (lf 16174686353) (lf 16174686353)) (lf 61028331806795) (lf 1957999)) (node (node (lf 12013707411) (lf 3326271) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 9150422825756193669166) (lf 12416639157) (lf 12416639157)) (lf 8855446076609772716176) (lf 16577880243)) (node (node (lf 103914386186381) (lf 3162487) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971869) (lf 9372026953419035902006) (lf 139100905971869) (lf 139100905971869)) (lf 6510321693) (lf 70926621122649)) (node (node (lf 466953) (lf 8855211853688846254096) (lf 466953) (lf 466953)) (node (lf 106115557105825) (lf 9298239989218691383372) (lf 106115557105825) (lf 106115557105825)) (lf 1089999768121016482) (lf 69826975227999))) (node (node (node (lf 112710479126669) (lf 3244301) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 7527055302971760164908) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 3260753) (lf 99516339626131) (lf 99516339626131)) (node (lf 105016045559987) (lf 1144009971320127534) (lf 105016045559987) (lf 105016045559987)) (lf 16577650899) (lf 139104933028069)) (node (node (lf 4228128799) (lf 3178881) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705583) (lf 8855446063959214129210) (lf 69823216705583) (lf 69823216705583)) (lf 17114587351) (lf 136905641107641)) (node (node (lf 1908873) (lf 8264979093723850162192) (lf 1908873) (lf 1908873)) (node (lf 1459221260487196676) (lf 1080987063388209236) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 1908967) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204357) (lf 70926889525345) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 9372062961325334003728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044953874766045320) (lf 9372081019704308629600) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 15906726091)) (node (node (lf 95668115996810) (lf 3211553) (lf 95668115996810) (lf 95668115996810)) (node (lf 103915996881045) (lf 9298023798844391161900) (lf 103915996881045) (lf 103915996881045)) (lf 101553901350691461298487368) (lf 132507192107241)) (node (node (lf 118757994430600) (lf 3228003) (lf 118757994430600) (lf 118757994430600)) (node (lf 33539064438813) (lf 7379562420672666271798) (lf 33539064438813) (lf 33539064438813)) (lf 15101272279) (lf 113039213253971785714155574)) (node (node (lf 10805829789) (lf 900819991971561526) (lf 10805829789) (lf 10805829789)) (node (lf 140200551866551) (lf 9298167925027583557696) (lf 140200551866551) (lf 140200551866551)) (lf 123709890896033) (lf 68727329366077))) (node (node (node (lf 73735) (lf 141304359002305) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 8855355975473992138780) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 2097280) (lf 130305886871693) (lf 130305886871693)) (lf 130307900154029)) (node (node (lf 14027071633) (lf 3277107) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 819750795330633774) (lf 105015642841255) (lf 105015642841255)) (lf 132505178579145) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 3285391) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 1135007169977679926) (lf 139101174472891) (lf 139101174472891)) (lf 1810587) (lf 9372063017957968363702)) (node (node (lf 1368227) (lf 1008923975214694486) (lf 1368227) (lf 1368227)) (node (lf 70922862583869) (lf 8855446071655795523656) (lf 70922862583869) (lf 70922862583869)) (lf 942187) (lf 139104664395965))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289668611578937106450) (lf 8265006123018195828766) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 12322920488879407095882) (lf 69826438324303)) (node (node (lf 945853788618653843) (lf 3178821) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1515701) (lf 8855301942174068244526) (lf 1515701) (lf 1515701)) (lf 7852433491) (lf 66528306159669)) (node (node (lf 121506840682637) (lf 3277175) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401697948) (lf 7379562422871689527354) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980353229) (lf 113643749955258445145505848)) (node (node (lf 1450151) (lf 8264925050528321617936) (lf 1450151) (lf 1450151)) (node (lf 9445602264933595545776) (lf 1008919572671791182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 893029) (lf 141304358985919))) (node (node (node (lf 6346382602072256233604) (lf 3457297) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864341) (lf 9297942734051098345516) (lf 64325255864341) (lf 64325255864341)) (lf 44535523155985) (lf 140203773452495)) (node (node (lf 810733704834072708) (lf 3227993) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001394393267) (lf 9371954891426951331886) (lf 138001394393267) (lf 138001394393267)) (lf 53332287348821) (lf 1135043461982863540)) (node (node (lf 12819112095) (lf 3309953) (lf 12819112095) (lf 12819112095)) (node (lf 69823216607263) (lf 7527172407557188288576) (lf 69823216607263) (lf 69823216607263)) (lf 17114587295) (lf 9445854497302812229816)) (node (node (lf 1342130966965370924) (lf 8265006115321614434320) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 126458200178888) (lf 1117024657037197396) (lf 126458200178888) (lf 126458200178888)) (lf 2023655) (lf 9445881518900173848766)))) (node (node (node (node (lf 1335443) (lf 70926621089857) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 6862972507520915324956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13893214411) (lf 1146892) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 113261375897738) (lf 3375401) (lf 113261375897738) (lf 113261375897738)) (node (lf 6936804533563976614036) (lf 8855337969871575646252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 101553901350691461298454544) (lf 141303419363561)) (node (node (lf 972878685320413320) (lf 3424615) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738221912093) (lf 900819986669961270) (lf 35738221912093) (lf 35738221912093)) (lf 136904298930377) (lf 140204444672231)) (node (node (lf 12953329823) (lf 1080963977066709046) (lf 12953329823) (lf 12953329823)) (node (lf 105015642808479) (lf 9298276011418640646208) (lf 105015642808479) (lf 105015642808479)) (lf 141302345375905) (lf 141304224768189))) (node (node (node (lf 1187977) (lf 141304224751857) (lf 1187977) (lf 1187977)) (node (lf 12953460911) (lf 9372026939125384740892) (lf 12953460911) (lf 12953460911)) (lf 130306960629901) (lf 139104127590605)) (node (node (lf 114910844559501) (lf 3211577) (lf 114910844559501) (lf 114910844559501)) (node (lf 855785096552530086) (lf 9371765740242601426990) (lf 855785096552530086) (lf 855785096552530086)) (lf 132506252353737) (lf 7852679219)) (node (node (lf 33537319477261) (lf 3457393) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021037) (lf 9298122883533751631926) (lf 139100906021037) (lf 139100906021037)) (lf 1728715) (lf 9372058511608756486326)) (node (node (lf 12148121765) (lf 1144037461594194016) (lf 12148121765) (lf 12148121765)) (node (lf 96716463925156082222497824) (lf 9372062992111659581512) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1990885) (lf 9445872513900345000124))) (node (node (node (lf 81000834017446539126980612) (lf 3260675) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920815357227327506) (lf 8855355976573503766558) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 131406606508239) (lf 110621361578709332567834670)) (node (node (lf 10182836931262867980292) (lf 3293509) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2039993) (lf 8265042160611307880494) (lf 2039993) (lf 2039993)) (lf 64327403610133) (lf 68727329169461)) (node (node (lf 121508719730837) (lf 3449251) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564735) (lf 9371810782835944980538) (lf 1564735) (lf 1564735)) (lf 6510338135) (lf 136905775554745)) (node (node (lf 1450149) (lf 7084369458605781860368) (lf 1450149) (lf 1450149)) (node (lf 9445602263833815416992) (lf 9150593980134220103758) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16443580645) (lf 141304358887615))) (node (node (node (lf 7527046286980775231620) (lf 3277077) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447603) (lf 7896026213243641315372) (lf 103916265447603) (lf 103916265447603)) (lf 53331750412305) (lf 9372026984762365821102)) (node (node (lf 1252047977422405638) (lf 3359067) (lf 1252047977422405638) (lf 1252047977422405638)) (node (lf 1126004373065261234) (lf 9372062977818008420398) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 53332287332425) (lf 2023543)) (node (node (lf 999903581619609754) (lf 810742501865848876) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96114251527134608856825886) (lf 8855337980866691924032) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 70925010280481) (lf 8523833403)) (node (node (lf 1417261) (lf 8855355968876922372112) (lf 1417261) (lf 1417261)) (node (lf 15436792014) (lf 8855446079352376918102) (lf 15436792014) (lf 15436792014)) (lf 16175145189) (lf 70927023841393))))) (node (node (node (node (node (lf 90117) (lf 70927023808577) (lf 90117) (lf 90117)) (node (lf 103915728511117) (lf 8855446040869469945872) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335817) (lf 9298276023513268551766) (lf 14564335817) (lf 14564335817)) (lf 9150666052579048063176)) (node (node (lf 11745353873) (lf 3227927) (lf 11745353873) (lf 11745353873)) (node (lf 134702859460787) (lf 7527136367765052981292) (lf 134702859460787) (lf 134702859460787)) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 10805747849) (lf 3440993) (lf 10805747849) (lf 10805747849)) (node (lf 1548349) (lf 8855446060660679245876) (lf 1548349) (lf 1548349)) (lf 12691792317210438565960) (lf 66528440148023)) (node (node (lf 35736342732817) (lf 819750800632234030) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200686117051) (lf 8265069192104676802624) (lf 140200686117051) (lf 140200686117051)) (lf 106390194929471083827036192) (lf 17114816747))) (node (node (node (lf 106501) (lf 116061638510497148659564608) (lf 106501) (lf 106501)) (node (lf 7449600047) (lf 9150404801462079504412) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 1556542) (lf 1679437) (lf 1679437)) (lf 110016382146554406048989228)) (node (node (lf 9731940489) (lf 3244331) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161715) (lf 8265069181109560524844) (lf 65425170161715) (lf 65425170161715)) (lf 114912858316945) (lf 141303419347153)) (node (node (lf 10537361555) (lf 3260781) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 9150503894947532996662) (lf 68723570745373) (lf 68723570745373)) (lf 778333) (lf 140204310421719)) (node (node (lf 123705863938193) (lf 1008911880586788928) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371810785588751548590) (lf 8855355999663247949896) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9445746397715736690848) (lf 141304224719069))) (node (node (node (lf 1155211) (lf 9482770506747171700960) (lf 1155211) (lf 1155211)) (node (lf 16174686381) (lf 7527091324072197799966) (lf 16174686381) (lf 16174686381)) (lf 1062970472097464460) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 3211583) (lf 3422724115) (lf 3422724115)) (node (lf 3825655861) (lf 7896044228741662457902) (lf 3825655861) (lf 3825655861)) (lf 8855378520966094717072) (lf 16443662515)) (node (node (lf 103914654638235) (lf 3277173) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 9371954895824997842998) (lf 139101174472861) (lf 139101174472861)) (lf 9224371956932425629850) (lf 66528440393785)) (node (node (lf 15503646887) (lf 7379472327789397770256) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744817) (lf 9150548943038434689100) (lf 141300197744817) (lf 141300197744817)) (lf 1990891) (lf 70927023792239))) (node (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 9372080983420424912926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16040845519) (lf 140203907735787)) (node (node (lf 10182981059645553156100) (lf 3178833) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094124059) (lf 9298086850338686091310) (lf 4094124059) (lf 4094124059)) (lf 14564384979) (lf 112434676543674628493180980)) (node (node (lf 8117414157133615939724) (lf 3359103) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823350956087) (lf 8855364999165921312826) (lf 69823350956087) (lf 69823350956087)) (lf 17114603743) (lf 141303956283609)) (node (node (lf 1908913) (lf 9150404794865009737744) (lf 1908913) (lf 1908913)) (node (lf 1459212463857270788) (lf 9298276019115222040654) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 7986864231) (lf 140204310388927)))) (node (node (node (node (lf 155659) (lf 70926889590897) (lf 155659) (lf 155659)) (node (lf 130304812884133) (lf 9150666003643397701648) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564270217) (lf 9372026976508780085344) (lf 14564270217) (lf 14564270217)) (lf 909419)) (node (node (lf 13892837515) (lf 3359007) (lf 13892837515) (lf 13892837515)) (node (lf 103916265447573) (lf 8265006130714777223212) (lf 103916265447573) (lf 103916265447573)) (lf 53331750363153) (lf 111225898279995991999184976)) (node (node (lf 14563942537) (lf 3539297) (lf 14563942537) (lf 14563942537)) (node (lf 33539064504365) (lf 8855274924974350483510) (lf 33539064504365) (lf 33539064504365)) (lf 12691900407449987481672) (lf 113039213253971786519593014)) (node (node (lf 10625756967207516225564) (lf 1144009973803499566) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 140200686117039) (lf 1144019866924777536) (lf 140200686117039) (lf 140200686117039)) (lf 123710025113761) (lf 70926889558125))) (node (node (node (lf 11074117765) (lf 141304359002361) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 7527172387765978988572) (lf 12819226791) (lf 12819226791)) (node (lf 7315496973) (lf 1949806) (lf 7315496973) (lf 7315496973)) (lf 139104396091627)) (node (node (lf 10805715081) (lf 3162419) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091763) (lf 9372026947921477763116) (lf 105015777091763) (lf 105015777091763)) (lf 123709085573265) (lf 9445818464107210014896)) (node (node (lf 12550627475) (lf 3211631) (lf 12550627475) (lf 12550627475)) (node (lf 95509714816837451367415836) (lf 1008906378532257846) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1810643) (lf 140204310323383)) (node (node (lf 15101075617) (lf 1135019267223158860) (lf 15101075617) (lf 15101075617)) (node (lf 9371806279240076607646) (lf 1135017065582329928) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 942181) (lf 141304224522429))) (node (node (node (lf 1663115) (lf 9482770504547611443392) (lf 1663115) (lf 1663115)) (node (lf 8855301943827497320592) (lf 8855256897381701435422) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 61029271347279) (lf 62129856897071)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 9297996778346138517550) (lf 12953526455) (lf 12953526455)) (lf 16309215443) (lf 16846315699)) (node (node (lf 88521223348365) (lf 3211639) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905906333) (lf 9298276005921082507318) (lf 139100905906333) (lf 139100905906333)) (lf 15101305037) (lf 66528306077785)) (node (node (lf 860169) (lf 9150359758868735950864) (lf 860169) (lf 860169)) (node (lf 141300197728433) (lf 9372026965513663807564) (lf 141300197728433) (lf 141300197728433)) (lf 1876069) (lf 69826975227967))) (node (node (node (lf 112711552868493) (lf 3260685) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834773) (lf 7600842279266732589100) (lf 33538661834773) (lf 33538661834773)) (lf 44535523156041) (lf 140203907735727)) (node (node (lf 10537312389) (lf 3293521) (lf 10537312389) (lf 10537312389)) (node (lf 105016045559963) (lf 8855446057362144362542) (lf 105016045559963) (lf 105016045559963)) (lf 16577716439) (lf 139104933028021)) (node (node (lf 6375858207) (lf 3211649) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 9150593969139103825978) (lf 69823216705567) (lf 69823216705567)) (lf 14967038111) (lf 141303956185305)) (node (node (lf 8560118009300832780424) (lf 8855274904083629555728) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 14430101705) (lf 1117015860944044116) (lf 14430101705) (lf 14430101705)) (lf 16577847527) (lf 9445881521099734106302)))) (node (node (node (node (lf 1335429) (lf 70926889525313) (lf 1335429) (lf 1335429)) (node (lf 1062952877965025444) (lf 9150296715071022415900) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1663051) (lf 9298276037806919712880) (lf 1663051) (lf 1663051)) (lf 16846282987)) (node (node (lf 113260302041226) (lf 3244321) (lf 113260302041226) (lf 113260302041226)) (node (lf 134702859460773) (lf 9371810775139363586092) (lf 134702859460773) (lf 134702859460773)) (lf 101553310987325458780586000) (lf 141303419363565)) (node (node (lf 118759605141652) (lf 3260771) (lf 118759605141652) (lf 118759605141652)) (node (lf 68723570860077) (lf 7896071254737473241142) (lf 68723570860077) (lf 68723570860077)) (lf 136903762043081) (lf 113039213249465437307715638)) (node (node (lf 106113677910173) (lf 100066497560630) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911243935) (lf 9371954901322555981888) (lf 105015911243935) (lf 105015911243935)) (lf 141302345441489) (lf 114852675792886373586534460))) (node (node (node (lf 319495) (lf 141304358969585) (lf 319495) (lf 319495)) (node (lf 1071961176731410598) (lf 9371864809538799108124) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 130306960662733) (lf 132507057823949)) (node (node (lf 14027202705) (lf 3309875) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322675) (lf 7896026214343152943150) (lf 135802505322675) (lf 135802505322675)) (lf 114912724066449) (lf 9445818463007429755056)) (node (node (lf 15944730714125) (lf 3309935) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 8265105215404137693238) (lf 103916399665309) (lf 103916399665309)) (lf 1827019) (lf 9372063017957968232630)) (node (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 70922862583841) (lf 9150593976835685220424) (lf 70922862583841) (lf 70922862583841)) (lf 1594336947366314084) (lf 139104127525053))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289920815357227335731) (lf 8855301933377975222302) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 14027448523) (lf 69826438291535)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 9150449847353957941294) (lf 16711622837) (lf 16711622837)) (lf 5704933397) (lf 68727597867093)) (node (node (lf 121508719763613) (lf 3309943) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 8265006138411358617658) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14832738461) (lf 141303956300021)) (node (node (lf 1515687) (lf 9150368766067990708240) (lf 1515687) (lf 1515687)) (node (lf 9445602264933595545760) (lf 1080977167783460942) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 958565) (lf 141304358953199))) (node (node (node (lf 7526974222789667537028) (lf 3178773) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524299797) (lf 9371729710346070769708) (lf 64325524299797) (lf 64325524299797)) (lf 53331750412361) (lf 9372026984762366017742)) (node (node (lf 3691241479) (lf 3277145) (lf 3691241479) (lf 3691241479)) (node (lf 105015911276699) (lf 9298239972726016966702) (lf 105015911276699) (lf 105015911276699)) (lf 48934106603593) (lf 1117027414004498612)) (node (node (lf 14966595743) (lf 3342721) (lf 14966595743) (lf 14966595743)) (node (lf 96111964126363120197550110) (lf 7600959383852160712768) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1843297) (lf 9187586568371679461560)) (node (node (lf 1342130966160048138) (lf 8855301925681393827856) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 14362984648) (lf 1135039055815114836) (lf 14362984648) (lf 14362984648)) (lf 1892519) (lf 9408965512754617893054)))) (node (node (node (node (lf 89070240874628) (lf 70926620958785) (lf 89070240874628) (lf 89070240874628)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1212436) (lf 15772262603) (lf 15772262603)) (lf 68727060930637)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 7600977387255553949740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 101553901350691461164236816) (lf 132507192074449)) (node (node (lf 2080612379) (lf 3539303) (lf 2080612379) (lf 2080612379)) (node (lf 68723839311917) (lf 7896107283534492270646) (lf 68723839311917) (lf 68723839311917)) (lf 15101272265) (lf 140204444672215)) (node (node (lf 15100813471) (lf 1116992774085738550) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833775) (lf 9372062987713613070400) (lf 140200551833775) (lf 140200551833775)) (lf 9445746397716005191888) (lf 139105067245805))) (node (node (node (lf 13490069641) (lf 141304224751841) (lf 13490069641) (lf 13490069641)) (node (lf 11879702673) (lf 7084324430306089467934) (lf 11879702673) (lf 11879702673)) (lf 1062970472298815690) (lf 139104127393965)) (node (node (lf 114910844690577) (lf 3178813) (lf 114910844690577) (lf 114910844690577)) (node (lf 1107989974287311026) (lf 7084387489496965791790) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 123709085524113) (lf 7986896947)) (node (node (lf 33537050976269) (lf 3482023) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 9371909859828724056118) (lf 139100906021021) (lf 139100906021021)) (lf 2056403) (lf 2039929)) (node (node (lf 15369347237) (lf 6862900443329807499280) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421881) (lf 8855365009061525962828) (lf 106115691421881) (lf 106115691421881)) (lf 1876131) (lf 9445872513899808129212))) (node (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816619602099) (lf 9150503881753393463326) (lf 102816619602099) (lf 102816619602099)) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 10182981046450943836164) (lf 3342661) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 9371846805035894243374) (lf 1531963) (lf 1531963)) (lf 6241820693) (lf 112434676557187077582389332)) (node (node (lf 121508719730829) (lf 3187075) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738356244535) (lf 8265042167208377647162) (lf 35738356244535) (lf 35738356244535)) (lf 6510338079) (lf 141303956300009)) (node (node (lf 1515685) (lf 7527091316375616405520) (lf 1515685) (lf 1515685)) (node (lf 5704884297) (lf 9371954909019137376334) (lf 5704884297) (lf 5704884297)) (lf 16443613413) (lf 141304358756543))) (node (node (node (lf 7527046286980976582788) (lf 3293461) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973740181) (lf 7084387488397454164012) (lf 101716973740181) (lf 101716973740181)) (lf 62127843434513) (lf 9372026984762097385646)) (node (node (lf 1252047979033116690) (lf 3539291) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 9224227824150620029082) (lf 9372080992216517935150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66526963769429) (lf 69827109511283)) (node (node (lf 1318945) (lf 837764099630121004) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 7600977398250670227520) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 70925010214945) (lf 17114833147)) (node (node (lf 4094009357) (lf 8855364976076177129488) (lf 4094009357) (lf 4094009357)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (lf 15638241481) (lf 70927023841377))))) (node (node (node (node (node (lf 155653) (lf 70927023743073) (lf 155653) (lf 155653)) (node (lf 130304812916909) (lf 9150593946049359642640) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077641) (lf 9372062999808240975958) (lf 15638077641) (lf 15638077641)) (lf 1925227)) (node (node (lf 13892837521) (lf 3277079) (lf 13892837521) (lf 13892837521)) (node (lf 99517816152213) (lf 7600923344060025405484) (lf 99517816152213) (lf 99517816152213)) (lf 53331750395921) (lf 70926084202577)) (node (node (lf 12416458901) (lf 3473761) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026805) (lf 7084387493895012302902) (lf 35738222026805) (lf 35738222026805)) (lf 12691900407449987498068) (lf 69826975260759)) (node (node (lf 53328528777233) (lf 837765199141748782) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691372719) (lf 8855365002464456196160) (lf 106115691372719) (lf 106115691372719)) (lf 106390194929469984315408416) (lf 17114816699))) (node (node (node (lf 172037) (lf 116061638510497148122693696) (lf 172037) (lf 172037)) (node (lf 12819243183) (lf 8265006121918684200988) (lf 12819243183) (lf 12819243183)) (node (lf 7315529805) (lf 1704016) (lf 7315529805) (lf 7315529805)) (lf 110016824881924623630434348)) (node (node (lf 10805715085) (lf 3260715) (lf 10805715085) (lf 10805715085)) (node (lf 3691405351) (lf 8855364991469339918380) (lf 3691405351) (lf 3691405351)) (lf 123709085573321) (lf 141303419347121)) (node (node (lf 12550643867) (lf 3309933) (lf 12550643867) (lf 12550643867)) (node (lf 95507501207548606221221916) (lf 9371864823832450269238) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1007643) (lf 140204310421687)) (node (node (lf 123708011454621) (lf 1008916278633300040) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751548574) (lf 1008916274136907848) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9445746396616225063072) (lf 141304224719037))) (node (node (node (lf 10403029131) (lf 9482770506747171700928) (lf 10403029131) (lf 10403029131)) (node (lf 12953460881) (lf 819741999237611550) (lf 12953460881) (lf 12953460881)) (lf 1062970472298815628) (lf 9298226494919463764140)) (node (node (lf 417811) (lf 3244351) (lf 417811) (lf 417811)) (node (lf 4362543157) (lf 8264979110216524578862) (lf 4362543157) (lf 4362543157)) (lf 8855446076609906966672) (lf 16846348531)) (node (node (lf 86322065875085) (lf 3309941) (lf 86322065875085) (lf 86322065875085)) (node (lf 103915996946589) (lf 9150666024534118629430) (lf 103915996946589) (lf 103915996946589)) (lf 6510321749) (lf 70926621139033)) (node (node (lf 1035927981531652258) (lf 7527046280379342618640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197744801) (lf 8855446073854818779212) (lf 141300197744801) (lf 141300197744801)) (lf 1925283) (lf 70927023792191))) (node (node (node (lf 95117487743109) (lf 3178765) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061900174174208146) (lf 6862972516317008347180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1827023) (lf 132507192090799)) (node (node (lf 10537312403) (lf 3211601) (lf 10537312403) (lf 10537312403)) (node (lf 8254890043) (lf 9371873826633658515502) (lf 8254890043) (lf 8254890043)) (lf 14967054551) (lf 112434676557187076642734132)) (node (node (lf 8117414157133615890572) (lf 3383707) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356146207) (lf 9150548933142830039098) (lf 35738356146207) (lf 35738356146207)) (lf 15101321375) (lf 141303956283577)) (node (node (lf 1515657) (lf 7379535378184181071888) (lf 1515657) (lf 1515657)) (node (lf 1459221259950292996) (lf 9372062995410194464846) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 13208400242012188368934) (lf 140204310257855)))) (node (node (node (node (lf 1161938600137375748) (lf 70926889590881) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739076749) (lf 9298239956233342550032) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 9298276029010826690656) (lf 128107668971721) (lf 128107668971721)) (lf 16040960235)) (node (node (lf 13892968587) (lf 3522847) (lf 13892968587) (lf 13892968587)) (node (lf 134702859493557) (lf 8855301941074556616748) (lf 134702859493557) (lf 134702859493557)) (lf 62127843385361) (lf 111225898279995991998988336)) (node (node (lf 14564139169) (lf 3162467) (lf 14564139169) (lf 14564139169)) (node (lf 33539064504349) (lf 9150422830154240180278) (lf 33539064504349) (lf 33539064504349)) (lf 123709622509769) (lf 113039213253971786519461942)) (node (node (lf 10625756967207516225552) (lf 1008905283517022260) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309487) (lf 8855446067257749012544) (lf 105015911309487) (lf 105015911309487)) (lf 141302345474265) (lf 70926889558077))) (node (node (node (lf 11074183301) (lf 141304359002353) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 900805693018800156) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 1998964) (lf 130306155323595) (lf 130306155323595)) (lf 132507057873101)) (node (node (lf 14026940553) (lf 3195187) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669491) (lf 9298276000423524368428) (lf 135802102669491) (lf 135802102669491)) (lf 132505178595473) (lf 8892402629997261095088)) (node (node (lf 12550627467) (lf 3244399) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187765) (lf 1080963973643927606) (lf 106115557187765) (lf 106115557187765)) (lf 1810635) (lf 140204310192311)) (node (node (lf 8265006124671624773776) (lf 1008919577168183374) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 1144024264971288648) (lf 1581121) (lf 1581121)) (lf 876647) (lf 139104664527069))) (node (node (node (lf 1155085) (lf 9482761497348356702400) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9150404802561591132190) (lf 1466419) (lf 1466419)) (lf 12322920488879407095882) (lf 69826572574799)) (node (node (lf 12013756563) (lf 3375425) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 9371783754641110941742) (lf 1515703) (lf 1515703)) (lf 14430134419) (lf 16309182643)) (node (node (lf 103914654638229) (lf 3228023) (lf 103914654638229) (lf 103914654638229)) (node (lf 7084401006900703232156) (lf 9372062982216054931510) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16980386013) (lf 70926621024345)) (node (node (lf 89464347826477860477239304) (lf 6862972500923845558288) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 141300197728417) (lf 9298276018015710412876) (lf 141300197728417) (lf 141300197728417)) (lf 860261) (lf 115457138711704186634616894))) (node (node (node (lf 95118293049477) (lf 3293453) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325524299827) (lf 8264925065921484406828) (lf 64325524299827) (lf 64325524299827)) (lf 53331750412365) (lf 132507191861423)) (node (node (lf 12147990677) (lf 3178841) (lf 12147990677) (lf 12147990677)) (node (lf 138001528627387) (lf 9150593962542034059310) (lf 138001528627387) (lf 138001528627387)) (lf 1108007568621101266) (lf 1135043461982863588)) (node (node (lf 10551960982613844549658) (lf 3244417) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 34638307647519) (lf 9372026955618059157562) (lf 34638307647519) (lf 34638307647519)) (lf 17114587343) (lf 9445854497302812360920)) (node (node (lf 3959808045) (lf 7527136352371890192400) (lf 3959808045) (lf 3959808045)) (node (lf 15503843529) (lf 1135030259721961556) (lf 15503843529) (lf 15503843529)) (lf 1958119) (lf 9445881521099733975230)))) (node (node (node (node (lf 1204363) (lf 70926889394241) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 7084324429206577840156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302231115) (lf 9372063014101892137072) (lf 5302231115) (lf 5302231115)) (lf 16040943819)) (node (node (lf 113261375783050) (lf 3293473) (lf 113261375783050) (lf 113261375783050)) (node (lf 134702859460757) (lf 900814489111822380) (lf 134702859460757) (lf 134702859460757)) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 118759605043336) (lf 3309923) (lf 118759605043336) (lf 118759605043336)) (node (lf 68723570860061) (lf 9150449851752004452406) (lf 68723570860061) (lf 68723570860061)) (lf 14564384969) (lf 140204444672243)) (node (node (lf 123705863954589) (lf 963870386754863158) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551866543) (lf 9298239982621621616704) (lf 140200551866543) (lf 140200551866543)) (lf 123709622460577) (lf 141304224768245))) (node (node (node (lf 4899086345) (lf 141304358969569) (lf 4899086345) (lf 4899086345)) (node (lf 7583703057) (lf 1116978477548601372) (lf 7583703057) (lf 7583703057)) (lf 121510062301325) (lf 139104396091597)) (node (node (lf 97317584773261) (lf 3326259) (lf 97317584773261) (lf 97317584773261)) (node (lf 135801968418983) (lf 8264961095818015064110) (lf 135801968418983) (lf 135801968418983)) (lf 132506252353741) (lf 1990771)) (node (node (lf 18143888187405) (lf 3342703) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 8855401025763917086774) (lf 139100906021045) (lf 139100906021045)) (lf 2056415) (lf 9150697582724241866934)) (node (node (lf 3557072901) (lf 1117015863829921888) (lf 3557072901) (lf 3557072901)) (node (lf 70922862567481) (lf 9298167929425630068808) (lf 70922862567481) (lf 70922862567481)) (lf 1892581) (lf 9445872513900345131228))) (node (node (node (lf 80999653353768227677749252) (lf 3227907) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11289920813158069854226) (lf 9298023791147809767454) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 131405666967755) (lf 69826438094895)) (node (node (lf 29139004465157) (lf 3227973) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581241) (lf 9298023799943902789678) (lf 1581241) (lf 1581241)) (lf 7852466261) (lf 68727597867061)) (node (node (lf 103914386137229) (lf 3342711) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298010295745849426076) (lf 8855301948771138011194) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16980353181) (lf 136905775554793)) (node (node (lf 1368201) (lf 9297942718657935556624) (lf 1368201) (lf 1368201)) (node (lf 9445602264933595480224) (lf 1117005965339295822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 827429) (lf 141304358953183))) (node (node (node (lf 7527046280383705464964) (lf 3195157) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (lf 44535523123217) (lf 9372026984762366017710)) (node (node (lf 5838921759) (lf 3293529) (lf 5838921759) (lf 5838921759)) (node (lf 138001528610995) (lf 9372026949020989390894) (lf 138001528610995) (lf 138001528610995)) (lf 66526426882133) (lf 1135041812513980596)) (node (node (lf 12819095707) (lf 783715955024183312) (lf 12819095707) (lf 12819095707)) (node (lf 96114251527134608856891438) (lf 900825484228100160) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 70925010280529) (lf 9445854497302006923448)) (node (node (lf 1342130966965354506) (lf 9298023783451228373008) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 15436726472) (lf 1144046255204073556) (lf 15436726472) (lf 15436726472)) (lf 8121098345) (lf 2105473)))) (node (node (node (node (lf 1089541) (lf 70926084087873) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 9371729701549977747484) (lf 4228259887) (lf 4228259887)) (node (lf 13758980235) (lf 1310752) (lf 13758980235) (lf 13758980235)) (lf 68727060930605)) (node (node (lf 44532435656717) (lf 3522857) (lf 44532435656717) (lf 44532435656717)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (lf 114912858317001) (lf 141303419363537)) (node (node (lf 2080595979) (lf 3178861) (lf 2080595979) (lf 2080595979)) (node (lf 33538661785629) (lf 8265042165009354391606) (lf 33538661785629) (lf 33538661785629)) (lf 16711950553) (lf 140204444672183)) (node (node (lf 123708011454623) (lf 1008908582051905594) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833759) (lf 9372081002112122585152) (lf 140200551833759) (lf 140200551833759)) (lf 8302034753247350751392) (lf 139105067245757))) (node (node (node (lf 1646729) (lf 141304224686305) (lf 1646729) (lf 1646729)) (node (lf 16174686383) (lf 8264925058224903012382) (lf 16174686383) (lf 16174686383)) (lf 990906280989769868) (lf 9298240007368016167116)) (node (node (lf 7674638256168252833928) (lf 3195197) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107986675685277862) (lf 7379535394676855488558) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 132505178546321) (lf 16577896691)) (node (node (lf 51129237020685) (lf 3178869) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557138589) (lf 8855446061760190873654) (lf 106115557138589) (lf 106115557138589)) (lf 1728667) (lf 70926621139061)) (node (node (lf 12148056197) (lf 9150296708473952649232) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421873) (lf 9150512914241415659596) (lf 106115691421873) (lf 106115691421873)) (lf 1925351) (lf 9335178535360133824700))) (node (node (node (lf 81000834017453136196747268) (lf 3293443) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100617462112403) (lf 8855446048566051340318) (lf 100617462112403) (lf 100617462112403)) (lf 16040730831) (lf 110621361578709332567638062)) (node (node (lf 10182981059645553156114) (lf 3424585) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 34638710399027) (lf 8855355985369596788782) (lf 34638710399027) (lf 34638710399027)) (lf 7852433429) (lf 112434676557187077582389300)) (node (node (lf 6936696433977169445004) (lf 3219847) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244527) (lf 8855337977568157040698) (lf 35738356244527) (lf 35738356244527)) (lf 8523604047) (lf 141303956299993)) (node (node (lf 1908901) (lf 819734302656217104) (lf 1908901) (lf 1908901)) (node (lf 6778626121) (lf 9150666037728258162766) (lf 6778626121) (lf 6778626121)) (lf 15906676901) (lf 140204578889967))) (node (node (node (lf 10671497355) (lf 3326229) (lf 10671497355) (lf 10671497355)) (node (lf 134702591025331) (lf 8855274919476792344620) (lf 134702591025331) (lf 134702591025331)) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 1252047979033018374) (lf 3318163) (lf 1252047979033018374) (lf 1252047979033018374)) (node (lf 1126004373065261210) (lf 819754093865517108) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 66526426865737) (lf 66528440377431)) (node (node (lf 53328528793629) (lf 864785697394393132) (lf 53328528793629) (lf 53328528793629)) (node (lf 96114251522628260181950494) (lf 8265060184905422045248) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 106390194929471084095537232) (lf 16980599019)) (node (node (lf 7315365933) (lf 1080943082922999824) (lf 7315365933) (lf 7315365933)) (node (lf 5973352521) (lf 9298167937122211463254) (lf 5973352521) (lf 5973352521)) (lf 16712081641) (lf 70927023841345))))) (node (node (node (node (node (lf 90119) (lf 70927023743041) (lf 90119) (lf 90119)) (node (lf 130304007577741) (lf 9298167898639304491024) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 9150666047623862812768) (lf 14027399305) (lf 14027399305)) (lf 7449976939)) (node (node (lf 13892968593) (lf 3293463) (lf 13892968593) (lf 13892968593)) (node (lf 134702322573477) (lf 864785692092792876) (lf 134702322573477) (lf 134702322573477)) (lf 62127843418129) (lf 70926084186193)) (node (node (lf 14563942549) (lf 3490145) (lf 14563942549) (lf 14563942549)) (node (lf 35738222026797) (lf 7379535399074901999670) (lf 35738222026797) (lf 35738222026797)) (lf 12691900403601495457864) (lf 69826975260727)) (node (node (lf 10625612834976808796176) (lf 900815593925050414) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372703) (lf 1008911876090396736) (lf 106115691372703) (lf 106115691372703)) (lf 123710025179297) (lf 9372081034555501134010))) (node (node (node (lf 9463472261) (lf 116061638510494949099438144) (lf 9463472261) (lf 9463472261)) (node (lf 131404458762415) (lf 8855301932278463594524) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436448781) (lf 1769560) (lf 5436448781) (lf 5436448781)) (lf 110016824868412175078228012)) (node (node (lf 11879456909) (lf 3309867) (lf 11879456909) (lf 11879456909)) (node (lf 7986405427) (lf 9150548925446248644652) (lf 7986405427) (lf 7986405427)) (lf 132505178595529) (lf 132507057660081)) (node (node (lf 10671579283) (lf 3342701) (lf 10671579283) (lf 10671579283)) (node (lf 95509714830349899919687724) (lf 9150512902146787754038) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 104576584825608356753915930) (lf 135805995245751)) (node (node (lf 12953329809) (lf 1080973872671359048) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588751483038) (lf 1080973869248577608) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 843877) (lf 141304224653533))) (node (node (node (lf 13624254603) (lf 9482770506747171569856) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 7896026205547059920926) (lf 16174817457) (lf 16174817457)) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 8855274920576303972398) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 8855446076609906933904) (lf 16577880275)) (node (node (lf 103914386186389) (lf 3342709) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905971885) (lf 9298239977124063477814) (lf 139100905971885) (lf 139100905971885)) (lf 6510321741) (lf 70926621139001)) (node (node (lf 860209) (lf 8264916043329066860560) (lf 860209) (lf 860209)) (node (lf 141300197728441) (lf 9150666036628746534988) (lf 141300197728441) (lf 141300197728441)) (lf 1990819) (lf 70927023726655))) (node (node (node (lf 112709673787525) (lf 3195149) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 7084333445201925619756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1958095) (lf 140203907735783)) (node (node (lf 12147925139) (lf 3244369) (lf 12147925139) (lf 12147925139)) (node (lf 4228341811) (lf 1135002771931168814) (lf 4228341811) (lf 4228341811)) (lf 16577667287) (lf 139104933028083)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 9371909862027747311674) (lf 69823350956063) (lf 69823350956063)) (lf 14967038159) (lf 136905641238745)) (node (node (lf 1908921) (lf 7600896307069098344464) (lf 1908921) (lf 1908921)) (node (lf 1459221260487163908) (lf 1080981565829988436) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 16577798375) (lf 140203773386943)))) (node (node (node (node (lf 1138821) (lf 70926889590849) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 9372026932528314974224) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013001) (lf 9372063005305799114848) (lf 119311039013001) (lf 119311039013001)) (lf 16846266603)) (node (node (lf 13892968607) (lf 3178785) (lf 13892968607) (lf 13892968607)) (node (lf 134702591025301) (lf 9150449846254446313516) (lf 134702591025301) (lf 134702591025301)) (lf 62128917192721) (lf 111225898279995991730552880)) (node (node (lf 101165808386184) (lf 3195235) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723570860085) (lf 9371783759039157452854) (lf 68723570860085) (lf 68723570860085)) (lf 136904298930391) (lf 113038991888536552793096246)) (node (node (lf 10625756967207516209168) (lf 837769597188259894) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105015911309471) (lf 9150593972437638709312) (lf 105015911309471) (lf 105015911309471)) (lf 123709890961569) (lf 70926889492541))) (node (node (node (lf 738671712145571973) (lf 141304359002337) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 16040452263) (lf 9371846795140289593372) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 2015350) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639757)) (node (node (lf 11879587985) (lf 3227955) (lf 11879587985) (lf 11879587985)) (node (lf 135802505339063) (lf 9372062976718496792620) (lf 135802505339063) (lf 135802505339063)) (lf 123709085556937) (lf 9445818464107209818288)) (node (node (lf 6862900449933387776138) (lf 3260783) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 1116992771199762486) (lf 106115557187741) (lf 106115557187741)) (lf 2056413) (lf 9372063017957968363734)) (node (node (lf 1351843) (lf 1117005968225271886) (lf 1351843) (lf 1351843)) (node (lf 35738356260897) (lf 8265105225299742343240) (lf 35738356260897) (lf 35738356260897)) (lf 942183) (lf 139104664527037))) (node (node (node (lf 24740957921293) (lf 3162371) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 9297978755151535980574) (lf 32439284441139) (lf 32439284441139)) (lf 1504253957957607498) (lf 69826572574767)) (node (node (lf 14161436819) (lf 3547567) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 8265006131814288850990) (lf 16711622839) (lf 16711622839)) (lf 133055269986450) (lf 2007157)) (node (node (lf 103914654638221) (lf 3252619) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697964) (lf 9372080996614564446262) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15101304989) (lf 113643749955258445950943320)) (node (node (lf 1368229) (lf 7084333429808762830864) (lf 1368229) (lf 1368229)) (node (lf 7121298999747529801888) (lf 9372062994310682837068) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852630117) (lf 141304358985975))) (node (node (node (lf 112710479093893) (lf 3326221) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412501) (lf 8855220876281263800364) (lf 64324987412501) (lf 64324987412501)) (lf 62127843434573) (lf 140203773485263)) (node (node (lf 12147925125) (lf 3211609) (lf 12147925125) (lf 12147925125)) (node (lf 103916399648923) (lf 9298167915131978907694) (lf 103916399648923) (lf 103916399648923)) (lf 1777753) (lf 9298276040563618513076)) (node (node (lf 10805829787) (lf 3277185) (lf 10805829787) (lf 10805829787)) (node (lf 69823216672799) (lf 9298276008120105762874) (lf 69823216672799) (lf 69823216672799)) (lf 14966972575) (lf 9445854497302812360888)) (node (node (lf 1342104577880981514) (lf 7600923328666862616592) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 15503909071) (lf 1144037459110920276) (lf 15503909071) (lf 15503909071)) (lf 16040911015) (lf 9445881521099197104318)))) (node (node (node (node (lf 1335435) (lf 70926621089889) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 9297933718055750565916) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12175328513094859710474) (lf 9372081028500401651824) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 1126030764565946570)) (node (node (lf 113261375897744) (lf 3178789) (lf 113261375897744) (lf 113261375897744)) (node (lf 134702322458773) (lf 8265042159511796252716) (lf 134702322458773) (lf 134702322458773)) (lf 101553901350691461298487312) (lf 132507192107185)) (node (node (lf 118759605141640) (lf 3342691) (lf 118759605141640) (lf 118759605141640)) (node (lf 35738221977629) (lf 9371810780636921724982) (lf 35738221977629) (lf 35738221977629)) (lf 16711885015) (lf 136905775538359)) (node (node (lf 10805829777) (lf 1008906383028650038) (lf 10805829777) (lf 10805829777)) (node (lf 140200551866527) (lf 9372026958916594040896) (lf 140200551866527) (lf 140200551866527)) (lf 141302345441441) (lf 141304224768237))) (node (node (node (lf 13490004101) (lf 141304358904033) (lf 13490004101) (lf 13490004101)) (node (lf 11879702701) (lf 8855446047466539712540) (lf 11879702701) (lf 11879702701)) (lf 130306155323533) (lf 132507057627309)) (node (node (lf 114909770817677) (lf 3391797) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802505322663) (lf 9297978763947629002798) (lf 135802505322663) (lf 135802505322663)) (lf 132505178579089) (lf 7986913395)) (node (node (lf 33537319477269) (lf 3375473) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399599773) (lf 9150548930943806783542) (lf 103916399599773) (lf 103916399599773)) (lf 1826971) (lf 9372063017957162926262)) (node (node (lf 10773348927599370608644) (lf 1135030262339436640) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 70922862567457) (lf 9372026963314640552008) (lf 70922862567457) (lf 70922862567457)) (lf 1925349) (lf 9445872513900345131196))) (node (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289920815357093109778) (lf 9371810767442782191646) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1712335) (lf 110621361578709332567834702)) (node (node (lf 46732801187861) (lf 3260741) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 9371810776238875213870) (lf 16711688377) (lf 16711688377)) (lf 5973385237) (lf 66528305913909)) (node (node (lf 121506572181645) (lf 3424633) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 9298023806540972556346) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1135030266232406172) (lf 136905775554777)) (node (node (lf 1908903) (lf 9371729694952907980816) (lf 1908903) (lf 1908903)) (node (lf 9445602264933327044768) (lf 8855446074954330406990) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15906709733) (lf 141304358953151))) (node (node (node (lf 7527046286980976582794) (lf 3227925) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 7084369473998944649260) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 1252030385236361222) (lf 3342681) (lf 1252030385236361222) (lf 1252030385236361222)) (node (lf 855787295844221082) (lf 9298276001523035996206) (lf 855787295844221082) (lf 855787295844221082)) (lf 66526963769431) (lf 1135043461982748852)) (node (node (lf 14966841503) (lf 819744752043212816) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608856891422) (lf 8265042170506912530496) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 53332287299617) (lf 9445854496202495295672)) (node (node (lf 1342130966965370890) (lf 9371810759746200797200) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 15436792008) (lf 1144050653250650196) (lf 15436792008) (lf 15436792008)) (lf 8121032777) (lf 70927023841401)))) (node (node (node (node (lf 73733) (lf 116061638510497148659695712) (lf 73733) (lf 73733)) (node (lf 7449485359) (lf 819740899725983772) (lf 7449485359) (lf 7449485359)) (node (lf 13893197963) (lf 1458226) (lf 13893197963) (lf 13893197963)) (lf 110016824881924623630630988)) (node (node (lf 10035389081661512712200) (lf 3162411) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7986421815) (lf 8855355984270085161004) (lf 7986421815) (lf 7986421815)) (lf 123709085573325) (lf 132507191877809)) (node (node (lf 3959676955) (lf 3195245) (lf 3959676955) (lf 3959676955)) (node (lf 68723570810925) (lf 9371846809433940754486) (lf 68723570810925) (lf 68723570810925)) (lf 16711885001) (lf 136905775440087)) (node (node (lf 10805813393) (lf 1080966176089964602) (lf 10805813393) (lf 10805813393)) (node (lf 140200551768223) (lf 918844280784126024) (lf 140200551768223) (lf 140200551768223)) (lf 9445746397716005191840) (lf 139105067180221))) (node (node (node (lf 1138699) (lf 141304224555201) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 8855220868584682405918) (lf 12953460909) (lf 12953460909)) (lf 1062963875027697804) (lf 9298240007368016167084)) (node (node (lf 1204243) (lf 3244349) (lf 1204243) (lf 1204243)) (node (lf 1107989974287311014) (lf 7527109347266800336942) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8855446076609906966728) (lf 16846332147)) (node (node (lf 51131384569869) (lf 3195253) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 9150593966940080570422) (lf 139101174472885) (lf 139101174472885)) (lf 2056395) (lf 66528440393833)) (node (node (lf 8412526040113556504708) (lf 6420241635954756255760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421857) (lf 1117004865827668044) (lf 106115691421857) (lf 106115691421857)) (lf 1990887) (lf 9445872510601273245884))) (node (node (node (lf 81000834017453136398098436) (lf 3318163) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6863008549520194945170) (lf 9150593953745941037086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040714443) (lf 110621361578709332299202606)) (node (node (lf 10182981059645083369476) (lf 3293515) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228358203) (lf 9371864819434403758126) (lf 4228358203) (lf 4228358203)) (lf 1761367) (lf 112434676557187077582258228)) (node (node (lf 8117288054694580748428) (lf 3391869) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356244511) (lf 8855355991966666555450) (lf 35738356244511) (lf 35738356244511)) (lf 15101321431) (lf 141303956299961)) (node (node (lf 1515697) (lf 7896026197850478526480) (lf 1515697) (lf 1515697)) (node (lf 6778691657) (lf 9298239990318203011150) (lf 6778691657) (lf 6778691657)) (lf 16443547813) (lf 140204578889919))) (node (node (node (lf 11745239179) (lf 3162391) (lf 11745239179) (lf 11745239179)) (node (lf 103915996995749) (lf 9297996777246626889772) (lf 103915996995749) (lf 103915996995749)) (lf 62127843418185) (lf 1974385)) (node (node (lf 1252047979033116678) (lf 3375457) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 1126003273486450842) (lf 8264961099116549947444) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 66526963769417) (lf 69827109511255)) (node (node (lf 35736342749201) (lf 900814494413422636) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115691405495) (lf 8855355995265201438784) (lf 106115691405495) (lf 106115691405495)) (lf 106390194929471084095537184) (lf 16980598971)) (node (node (lf 7315234829) (lf 1116971880478834704) (lf 7315234829) (lf 7315234829)) (node (lf 5436416009) (lf 9371954913417183887446) (lf 5436416009) (lf 5436416009)) (lf 16175145161) (lf 70927023808625))))))
set_option maxRecDepth 524288 in
private def p529665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35f46168d858d7a1d4c2ed87a10dd9360e11181f69afb0ff400e85d31a47351c4688851121a33fc6bb4cd18d9217c41598cbf0e720bcc17a8cd099ff1ae46324cf9984a17c42118c3b185a1af43a9872f09be309400280010846358466ac6070d06174448e86231afe33e261dc3fd1a8e23444288d78878b17c46128c27084635f461686bd0ea635bc39784eb187630a42ed84390d261e8430685c90dde210c42281b103660a3c2ce83c5057130ee2f886bd0ea61cbc26f8005000235842f886bd0ea61cbc26f8d6f184e309400e8423111e23446bf8c211a46308c67f8c1d029630ec66a8c1e987717446138c2507fa35fc30c824d008602942338c3b012a08dc0e0821303b60ae267fc577075e05a40c6809b0086119c67f80949a47174430c8c2507fa17c42118d23183a0f146c0843b0a9615444234d818846106c20c8d270ce6086c33f81fd1a5535fe14a87a50de1348e2f8804308ce08c404a80990136059c6914d7d87fa17c46a388d110a235e46148d7b8d26183423386729af300746ad8d779ace307a6bacc1f1ae706cc06486c90502098a6b8c26905b6095a6b7c6bd0ea61cc26b6c851121a34226b5c005000203f426f83f69ad303240d9828104ca0bbc17885429acf010c63b4d658b9e001430f86230f121e440fc8c21079a0d5c1a9826905020b6c60f8251188a358e4588931122535864288d5f90fe03f26aec043014a119c0494d5b921a355a66eccdd0dc935664878d578c1231126aac95b10fd354e23383f89aa3152c2cd4d4f8f1e35360fe86269a9719f425086749a9315e42844d4789aa174c1f04d458d6e1d043844d438b9e24746a0c6090c4d34fe35b8ca91a7b252c429890f1a11325e64b887e9a771bb437a873b05121c3c35d8c1e99531adc6544d39800a34de00080fc9a6b1a0c30386569a63117434e8d309a670b6c16f82e71842307c0a6828106a9323e0028c8e99ff010c10d801d000608c461186091a5a220442988a103e607e40fe8cff00e134c62f5867a90db23f44364d2f83fe34aa696c005000205a407c4d2b8c12000c0f986231a53227c4ad891c9a4f106c20c867c9a4b001400080f89a470014000857701f221fc42888e30926126c223867f0cf534862ba8d1f8d0e1242525c683149523d642f88f49a3b045c15782d90e61346e15082e71993332407e4d1981fa1c4c68bc88711fa254a68ac2a101fd344e021846705ce02541188c229a2321246184d0f909630c265accb51845343602180a5029601ca685c93111d134262e78cd29a0f032c063854298ef06cc63b46958d2a30a23abc757184d34163a086b70a0e23b4477885110a6252449f87090b4e1b82681c95b11d934063ec8c2299ff05546104cfd984233ee1408c1e99f307f46104cf782ce03e267ac6c9183d33ce34e8c2499e3188c30f81f90f120d5a677c2e1195532fe0d980c9197d33ae0018cea99db0b6c0fb4ceb8c1607da674c2b30e71339e4a7888299cb255407e88611111338e39c8c2e995700146554ce192b624f266fc8b3198203f2655c6b9195533763c88c2099b71e243c58351078230c2622c5cf1889336660f8cd781920a04174826499ab032414480f0996f17ac65b44ad895a3092669c6090b65334627484eb0a85333e00181f9041e07d43048c28999b214c48785b29997001435d825899930964663c881198b25744564cc3819206cc14082e904bd330642f8886997f1b241334cbd90ca32ee4ad889e99730b8464a4cb78fc619f265ac5a90b4e1f043eb86570d0a30c2659c0c504d6037a658c62f0b9132be061826b05ba095a656c2dd04a5329e2d582dd194d32ae136825699531d043874ca7818a323a652c5750e8a1402651c5c30dd932864ae88a0993f1b241314c9d8b56038e170825681bb038c00280dc99370f1460e475d8eba30ba64cc60d0d2618fa64bc95b10c932560fd81f49927324c61543a98752308a649c60d0d2619e2648c6ed1859165e2cb8c1c820f041c60d4c87818a321a647c2a104b1323613e828703d5322e2d481f9041e07d40208c1899130ec43c68326990f0a84642c2e704b1320e1fd84471903137c1f94c7f8046316c2158c7d91b60174437c86110dd31ee2f5845d0d2a19da63cc0230182135c09a80da98ef032400d46a38d4630a263ac6c90b9131ce1fd85f10046316c6148c71185a174c61f4c718d7a176c2e44c6f89ae036a636c01d00520f9c26b8c1a98d719fc32c4c6989be13841f98403184d319e13580d881ff0df446280fb90ae220c004c0fb001203fa632c60b0b651c3638685af0e21318e3c484d90db61b7c2e7827318c330a43d48c2098bf119c2f683f498bb17842f18c2b08ce0fd262dc023085617441f24c598b5616c43134c57853a0a9c60f81b30d86315614480c904c5314e35b874109c21c32628c5d309aa109c1f04c4f8c16088c16f81fb03e1313636481b304ce0ad4364826704ca0ab413f81ea9897181c3418c32815302a42624c4984da09cc60f8c1b03660324014801a8e5709a41368273183e306c36480c90b921cac1314c478c16088c3304c458d7216ca621c0010be230fc620c45707e930fe1fd8403184e13541f34c3d88ae025261dc3e107ca135c00e8c1b029601c261cc22305be07c202dc05b0006017a61bc4230856131461ac0a9183130ce2e884250c3d) (ReplayFast.packedGroup 6 0xae26f1c62907e9375e35e86e91bad376e6138c2507fa1af46188c290d0e15d46ed86f50de2176439086b3163a07842084dd99862309461486871bb61aa420d8d271bb208f42ec86b29bbf1af42f887390e5e1d643aa8c3b057236ae06480f09877075420883f6878f0f146128c29184e108c6168c3b186230a4616878b184a1a1c61385751ab60f1c357c54b0b3614cc22043c7984e30c46168749181a30245a082cf0d5d0c161e28c31184e0f1c61783051bbe3082182c74509c2309461486870aea00143c78dab183e1aec3878949129621444298969115a20a412a83051995377e2118c27186230942ba8c290d0e30bc2708d3f185a0ff466b8c1f1bbe154421d85330a7235442768baf984e30c46178745175e2ccc5fc8bfb0bfe0b3c3ba4cd783661b0c66b4ddf8e8a138435d870f1292364442883bf11da352460e4d039a0621fa1e3c3c71b39356e2a884410a7e1ed2357c5fd0eed0f1e6148c25184e1abc61686bd078e06cc1598c54878f0f141e38c210be2356c2758d511bbe15443dd8de18a7e10ea6efcc290ba2309c61283fd18621e3c34385751bb62ed435485ff1b02371c21d4ddd85c226726eac6bd16821c8437646af884630ea1e3c5f1078a30c46128c290d0e309c2ba842302aa355c60f8d5b078e13ac6168d51052a0ff46ea8c2b0d522cf45d88c0b0e420fac6038bd7100619545c6838515d51aa635781e30d51376e59e8c0918161c843fb8c069bb31af43778dd78b921c844cb4dd5984e30941fe86bd186215d46ea85510876106c20c8d270ce6089c35985f90bfe26942e44dd5984e30941fe86bd186215d437a86f10bb21c843148b1c9ba71af420d84191a4e19cc11386b30bf21d543774dbf90a222aa674c6c919d1356e2f883c5186230946148687184e15d460f8d5b18421e3c6df8c2d0d7a1cbc3aa85d11b8e10ec299853f1b0235443dd86a91811371e6138c2507fa30c461486870aea152c2a88bb5181210440f086b29b7f1e3c2e78d8904da1d2435c8dbd916a1b7443089469ab717c41e28c31184a30a43438c270aea108c0aa83c7185a1af43978d178eaa33e62f883f70c5300f420843c78b9e33e46ad87490f161ae4428891d127a25a431486dd105207e413483ad06990f166128c27078a345c6df8d9d003a359c6178c230552309c27080050002307c35d83c718420b7466588ad10a622044a58d2d02021c4c60e81670f96357461543c7983e108c6138c2f09c2308c15483fd1b8e30b43d085db041e36f464c83cd078e30ac15d87cb163e00f408b4dbf984e30941e28c2f09c2345c6df8c57185a37463a0842307fa13546a38dcd91a6214c47785069b7f13846df8dcd183d373e002800119c9373621183fd1b8e30b42ed87a11b970a2436186f49b9317b4349860d0ce9371e6548d471b8b25244ad88d09b87253c4574dc185c207ba6dfc4e11b7e3084002800105c2337c6654dbf88460f043d48dbd183e06cc14082e919ae0d44361814d02aa30b460e8c19195202744aa886f19b936f63d484230d763644654870f185a1cec2ed82950ded36a60aa8c189b231aec0028949129621444298865115a364412a8ccb183209a416d815506a1345e6178c291a2e308c6d48db3984236cc6dc8c1e9b7724c44634db99b3a00746b34db7800636d630481fd03e936ce1548da49b5330bc61182a909c200740018da9183e06cc06482811a722204443885310be22844a98ca9185a1b0c13282db0c1236c60fa81ff1b5f359c60c4da9985e308c6b6c4e10d760aa40028003000218241738ccb115a22bc42988571102252c45181010e260dc40fb4d179852108c68b8c211b52307c6d58c57185a1adc6a1cd6d0f2207f46a14dab9b5630a242dc85b124536ae2708dad1b5630b26d6c0c903660014001800105121b0c13282db0c1207f4684c1f51a1222826d5c4e11a7d36a66148d1718420a9c6d2430b8d76001412a8ccb061e0c2c3124da790a6220469c4da5800618240fe82e11996368e6cd81f49b3f33144a54d179b3a138400280011b3e307c0d98cc319ae0a743618c2d01fa345c6544d9f82aa0f042708003054e367c61682950f4a0d441ab82db03f2332c458860903ea368642d88a49b3f32a46ac895d12950f161e28d9d8046306264accef192a366e457894f114532561708c949b33364c0ba85429b2f1b1430787869b2b07fc0f94c958006182c64a4d938be213ac23283f899d7088c6754d91800a096412a82db04d233741a8809d1b1f053460e4c75836631d2622c6070d06173c6228c210402188c48e8851113e22ac6c48c1f1b1e313c6114d8f80060acc65f8d8d85b607d2622c5cf00063634428889f121a31142d98c1f0d6a06cc064828104ca0b6c6be4d8d8b9e24746c5c1ff0c4506361e6818d02d230726b1cd6304a9362600286b904da09526c3c6091afb07fc0fa4d7b983e355e1598cc299bb33741a8418d875a0f3460e857703193426429888101f933e635c800505b6096445a8d0910c2245a66ec34f026207e402d43c58be200746128c2708460ff41e2829d1ade30b426a85d31a8e234446b885110b624344a18cdd185210c421c8d7b185633e467fcc23054235da67cccd119fe307a66ec29d19ba355c60f4cdd8366032436482630e6209a4140873b19b90f166138c2508460f146158cf91852)) (q (ReplayFast.packedGroup 6 0x24a469a844707f130163a986bd1afd300e3e987cf0836185a600c5510dd90c5600280010aee0ebc0b480f710fe220c4288857111e2474462818b06ee0c54188862497fb1d4c35e82950f4a1bba1e2cc25184e30b41e28b3b985e13846e8498d8366307a1e2c305003a1f5c61183c507970a8460f80231b5d0f1618287d718461f4c61587cf0be2108c6138c25185a0f1461487c1131a2cec1e58c1d105e30045fe801d0b96008c1fe8d23183130063188d3319d62284429892b07f226c62238c46931b30b4396898c879730941828423184e0f1461487d70faa1f3c3e98c2b136217c43e083cb18021c944c64c01984630ac2f8801d0e6a2ff42eb86390c6630ec4268023059630646b382b897fb31d45b2c6eb183d2cee0028001084605a407b887f10a223441fb8aa787f6351a1e5cc231856170c2e2862f0c5a1cd442682230dd60eb460f82b50796308416f8ceb147b0dd4450895d11850f2e0648c231856088c1e683cb0502307411982650aee05a41778179147926c638e898d984600743758c1f1ae632fc17e812d18ed1bae35c82e7191e17b66cd8cea878b1f041e28c2f09c21adc3a08d3d0e110f162e787d30fae30ac61186830c0e0f1414e82a1183e35cc65f8c2105b61e4430f891d10a2227c6db43c58c0e1a0c2e7801d000a00046228c191af2214448e861f0f2230840aa8d65183a05a407b888110a635646bb4305984a309c1e28c31060a374c16b8c210ffa30bc270874518ae1bac4c685610abe26c459d8b37180a1f0c3e28c2b184617b4339867d0c6e18d41c68aa718060c4c5b24b3b96760fc43008dea967730bc61885e90bda1dd461582cf0f862cea4d8c60d0c5a30ac34287c3180126366138c31185e1d142ed8575131a34ec6138c31185e1d144d88c0f136a1f0c5fe49b1936232c42e44d3b8d6a1b0c3878c1f1296214c4568d1785c2332a658cc2f186217a42f6877518560b3c3e18b42936306c40d98997059e0af24c6c60d0c5a30ac34287c318151bae6138c31185e1d142ed8c250aea00746a8898d09da14ac29c80cb0d8226c431786350dd6301c4da868517fb17244dcc5ed18551bae37580f105b21dd40f48117029610f24d8c6c1000a37a469d82690512252c60f88530d7622b412a498d984e30c461787450bb62fec59989b117fa0b3c31786e70eea17a42e447fd8bb6309c6128c310aea17c435e87fd0e621cbc2758d51131a1e243178635196231c44d987ff1371263635e85db0dd91ff635e85f105ae176c6138c25186215d43ac87551a2e13ac27487211aa2350c60f87fd1bca18bc31a86eb18e2375c4d9898d13720a843428807049e308c61589a3133a0e0433a47fd8d7a350c60f8c21186229f463881af036226e43fc87fd1366268c12381eb02060f6253ec60f0c222c742a98a7d0a8605160a28c1897ff307c29b8535184218343168c2b05fe1a141708b68963b1834318862d18561a1451b8323155129f6306860f0c6218b461585430d0a07ec170812514f90b5e2ed8c27184a30c42ba87af052a379c61784e10e8a315c5ff82d717f6303c60686ef167e37a43e187c50ffa16fc2e184ed1856308c5c78567070a19f216bcc271bce30bc2708c3118ae2ffc14a87af0bb630942ba8bfd1bd213b42948533087a0ff40aa820f06aa0d5c16b877503ae180458e837f057d37ae16c87749bd31b0437a4bff852a1ebc2a5859b0b4a14cc0a6843d041e06ac1ab4bfd98622ffc5998bfd0ff20b3c5fc85fd0ee9379e14a87af0bb61af437a4cc3853a0aa415387719846330c60f476d8eda079c3b84de5936e1724306862d18561a146044cb18e4e1c844da8cb11819374e1e28d819b0230926e3c2ed0f3e365a6c0cc27186230b43a48d5b8aea108c1e3c3fd09aa351c469885311de142a182c3c5060a0a741e38c57185e17c46558cfe9a8706cc62a4cff986230a4610878f0be21af439c84eb1aa21cc43aa8c250d0e309c2ba8dc70ba210ec29f8d810f761aa46044cab98ae30bc14e86bd0e621ce426f8d9d052a1cec6148c31184a309c211815510530ff43438575003a001400080f1002a142447688f110a2215c43f88e701f2348424d8167088e026c04946af984e30941fe8755186230a434385751ba61aa4314c62917610f1e18283c5003a1abc67f83c5185a30a4182829d08460f1c61782a70d6e307c6618d4318410f1e6188c29185a1e2c6138749053a30943438575084617c46ad8c211052307c3648ce9197e1cc427582f5078e35443db8c0890531e2c2e786b904da1b7449e893f128221444298857115625ac4908cab10520c1c6a04d5b986230a4616878b184e1d242e78c250846355c60f86b91bbd1abe6188c29185a1e2c6138749184a1a1c2ba8d5b0d5e30341e38c089bbf0ff426a8d470db6376646b893112850f1e2fe86b303be1dda182c3c51862309c1828c23078e30bc27087450f8a373c3884dd58192307a1e3c305078a00741e38b919b3a17c46148c27184a30c42ba8ddf18421e3c6f284eb1aa22e442a88dc70bb237525c8cc23186230841d88c290f1e3094343843b0a7e1eec6ec8c0917220a3c12383d09bcb1af42f887390e5e1d643aa8dc7187610ec15c804718ed377e35e85f1184e30946188575052a05546ef84eb1aa2376c2a8843b083610646eb87311bc6075c0f385d918ea) (ReplayFast.packedGroup 6 0x323e6148bff8b5a169c6128423111f187c444c92110ae235469946298b5e16b4002800306ae0d440fc82db0683368c12c43059b2616720c6cc29036a00746128c27084618a46118189060a22241e68341183a03dc43f8851111e063404d809d17f3306402180709113108c6128c291846062418287890b5e169c17d80f7183a2fe404d88890cfe212c39d8bfe988b36ac60f4bff8846377c61248898bc216b42d380050002187c48f885311ca126c24b83fb088e0fc4441c4df01f90bee17d887e831304c40a68155183a30640b480f7013a220c0c4885711250c162d7801d000a0c141e68c1d01ee21fc440885110a6223c456818d013a30646b38c85183d0c162d785a7000a00044248847060a19fc39d82690502307c12a88ab115a214442988e3127a220437080f7183a2fe404d849b09e603f207bc005000205a407b4629985206d42f085af0b5a169c0028c25184e108c1e08d57183e18a43c4855114fa222439d884b0cfe187c48e885110fe22ac12a825904d20b6c1a682430e9a1ab42ff8d6a8e9b30a42d684230b4e187c48e885110fe309444d8c1d17f201ac60c874d08812fe60028001035a2c760b380f6913716bc00285ad0b4e187c48e88511156096444d809b013a344c60c48898b5e169c4444a7d8aa21e2461485e1184a108c0a68155183a3064220809d0836106444d867f0d0622de3398c2a913717842d685a70c3e247448f885110a621fc4728d6b07f6126a444c4231bbd218e2d785a7000a36f412a485f99c222aa314c3c1185206d46128c271092211c33f875b0ebe18a40a6855302aa3064220874d0d5a078408b474d8bc2169c2118d27043634ba314c3c11aae307c2d7800508460c141c8c2690617095445582fb90a2234469942cb985216b42d3800500020bec610879106162474165885109ee357a185c7910846353217dcc250aee30742b98c290b5e169c211814d079a0e44185826905020bec60f42cb8b5e169c0028001123a2484428885710fe250416543918ae616b42d3800500021cec27b884b108e03f433f87891112187c430892685970b2c36d430b860a1e246ef4305909219fc16142fb8b5e169c002800104aa22ac456885110a624f444086e1059713c407e42c38b5a169c001835706a233c40fc82db124e07d4127c861115106d60028001184e0c143e082fb1862217c127885f036a176c18282fb110e309c6128c310aea17c435e8277053a350c60f82a118461f8c3f28c2b0d0a0b2c61080e918e226cc31b863505c226046f2899d06360e0c4d140e98d7a176c318862f0c5a0b0c5548de50e360c7c58e8a7d160603a426742cb90be379c0da42778d7a176c6188277054a30841858c2307620e446388c750362265c4d182cb05710e4615285db18621e0c306862f0fde1bbc1448bfe86171af413b82a51842348c60f82c318e2265c1c88ddc8587176c31786ec854b176c3d782950ddd09de39d871d188a31c4306862d18561a1459e41b590be0c1417d8c2718621f040028001036a093e61784e10e8a315c672870c836b217c18282fb110e309c35e801f803e308c6018c31184a30a43438887184e15d43e08423049e30843c783b1104a25a44b5885110a622ac48f8277036a172c1854277800a09a41448c1f05ba0942127cc31184a30a43438887184e15d414a81b50bb20ff431485f10d5219a46f141b58d7a17c40da873b0de506d66188c2518521a1c62285c9036a198c35441b5991e2cf200fcc31184a30a434385750fc61f7c3548d3b167a007c610878f181215443dd401f9a46307c15287e318561b3c069801f06060a5458181b50586093c13b8b69116e0e541cb886315d6297444d821f01ea07345fc874d0e36301a69dcc250aea30a4343872d0e3a2fe460384f517d134ce1fe8d469a330a741508d74991f1c746034c45936a1c744cb43c5984e30c46168749184a15d43e083c4910f158c6a8485f85f63602392c7491ab630922f6c7150e4a2cfa1e2c42318521a1c2e7878b103e25ac429891f0617182430f42fb860a1f0461383c505f6176c3d0830b184617b461784e118ae217c61088871b96307a443c6bb05ba1c4c6cf8c8e90bf315c27087a10bb60a546228c1f0d8634e437788870e76217c4a98710988b0a5462b84e10f421aec01187131832252c107815510a60d5445682db199517b63d085db000a1af43e9875317fa30ac3778c2104d20a2460f82a105ba17b4128430b8f8200140008c270fae348c6178c1f09c2315c35d8d1885f70f141828c25184e108c61482fb185e138462b830b184631143618d6d183d31162118c25185230bc2708c570616308c6d98c5709c2007400182951ada307c0d980c904ca34e416d888110a618244508db086171f043ec8c2b0d06181c6228c210616307c691c6c3051203240d98c5507220992185c6bb0e2625244a5885110a62474456830a988b0f0466b87a5183e1aec6c8871285f70f1418286bd0fae308c17d8c03853a0a846a18c1e85f730a418287d31856181c61286830fae308c3e783c50d7a17c43e0801d184e108c6018c450e5a350c60f8c0518420c5416e8c1d196217242ec80231832052c052804300e2006c06382fb1616335612186ac9963308c60f8c2105ba0be44c74c45860a1f4c61583c50ea61af42f88c290f8230942118cd510a2))) (q (q (ReplayFast.packedGroup 6 0x3672064cc27184a30b459d8c27185a03243928c30819306d42d7801d184a309c06487d7184603dc61083cb031903de68c80f6819306d42f08c25184e108c0c4829d050230841858c230542307c0d980c90d92098c1828730861730942118d9d086210e466883fd1a8e307c18588d08503062414e81b50b5e309461387a91ae6307c1508c23078236740028423041e05541ab835307fa351c13482db11b6053412b4189984a309c0c48c21031b367400e842307fa351c14088d0831306d42d78c25184e0c5461180f79b3a06243d48423041e0ff46a388d110a221fc07b8c1d079a063467d8356862b1ea40da85af184a309c1e08d57183e36740c6c0050846083c0aa839106ad053643088b4803f30946138c29031a0ff40a6801f185e138462b83151862221c2ba8687175e15a4276852b0a7210ea18ac01f185e315c6148315078e308218ac1b5003e30bc2f18c2b029a1f646118c57184e309400e82950d5d007e0a68c270d7a0c54443801e862b1af40a687c1185206d46128c2708461f4c3eb8c2b184630146108c030d0616b418a8c1d1b3a00740a58d770d0616bc2d685a7003a001416e8259115621440528043123a01c41e2c1f90c4505366138c25185206d42d685a7000a0004211814d18420f1461886870f1e187c48e885110fe1ce461784e118ae03f239ccc2518520f146188687184e0ff42118575036a16b42d3814d18421e3c30f891f10a623bc2f086bd10520a7439c873110c7137c39d8508905300745c88423184a30a461886870b5a169c610878f0c3e247442888ab0b5e001467f82b3183e18a61708258878f36e46d28c1e878b0f146178c27029a30846148c5709c236946d68c1e878b05346108c291b3a0f1461186bd036a17843a9872f1ade0a742d7801d1aee137c002800105ba33221e2c001000a06d42f08d6f053a1af43a9872f09be108c1598c1f01fa16bc002887f11022144429891d115a0f1c12a830f04b105360da85e1029a0a7462b8c2f1ade32aa0a6c295184e30941fe8c2908460f1461784e10c5230c42ba86870e8a20a40a6855302aa16942208baf0a6614e427648578a02212e469874d92ba23ba314c1b5078a30bc2f18c2b184e0a54612801d0c52308c357c1891b3a31146118c2f09c22224663888e8c531e9414a83c11096335c60f86290aa6055422043c5803a30145c88c050d7a0a541e2854b0aa21bd42ec8ddb19f10f166ab8c1f185230946028c310d0e309c2ba829507fa06d42d685a708460f143c48a7d0c3e247c42988e51a421abc2cd853308751abe6148c2518621a1c2ba86af18561aa43298c0a878b0f140aa84448d5f16bc0028c29184a1a1c2d684230b4e187c48e88511156096416d8575113630741df874d06990f166ab8c1f0d7a0a542f08629077e169421d86af1bb61cba17dc3c11845063661481b50b5a169c6128c27084630b40c683c505f630843c8886310ae30bc2f182a91683340461548578fae215c61182a1183d218e3c885ad0b4e218c60f8857185e13845a04857803a1f4c3eb8c2b18461a0c30f891d10a2227c6b38c4f18310bee3e08c2d184e0bec61784e10e82330c6e7870c85f730a461283c50fa630ac3eb8c23185a06d42d3842316ca1a0c00e82231a5e36ba0c4c14d031215dc60e425f9b7e23420c6cc2d185206d42d785a7184e108c0c68c2f09c21d0417d8c210f222e9414e82a7183e0f1c0d980c9123a24844288857113e250436e826904be0b6c6db4ba58b4e1e442d68b419a9a00140008d6112390bee6178cc305f5223e6118c2f05ce332a444cd2d1a4a30740b38d5c85f7309421182fa909717842998539083213b41fc484984d2337c12a42fb985e309c2708c2d05f634e20c6cc2d185206d42d785a7184a309c211818d18621d243c58dde831b30b461481b5184a309c0c68c210f22108c44483c78b5a169c6a6430b90a222ac67742c39242253c4a0418d831a30b461481b50bc216b42d38c25184e108c425854b05861e2441e843b19c230ac341888e8587152c61381b5053a35cc60f82a118460c2c1e08c290b5e169c0028c2508462d04299859d029a0ff41e38d470e76234442288510cfe22ac1618d7110912d062a5843a9097309c0da8c2d031a0a746b98c1f0542308c18583c108462d045ff8419185a309461383fd09aa0f1c5d28bd117de1cec01e86531096104434cc69918552ffe2a8843a9683309c0da829d1ae6307c1508c2306160f046128423108e1cec1e3484986a60e8c0fc821b1a550c2e1e08c290bc230942b9830b0cfe1a0c4248c2b0aa23392185cc25185216b42d3842306161e24447430b984a15dc60e814d0ae60f0461484230586211c182c2690e7616bc2d383fd09aa351c165cdd90dc106366168c29036a178400e8c25184e0b2c0c68c210f220c2c2a583050cfe1a0c6158ce1088235dc431c5af0b4e0014000826d1b12218c45588ad10a2214c49e88810dc613d407e430b985a30840da8c27061615446f087bc861730a43c885e1184a2d04182867f0d06210c61587211aa50c16614879117fd0a064288d671156362460f418d984e06d41658c290bc230940c6854b060a323c2a58c290bc23094140867f1a250a061e6814d0b5e001421182c304d20a041858c1e991f1e2441e8c8f1a271a0c6158ce58876338620d84190ce5) (ReplayFast.packedGroup 6 0xdfe1bf8c228557308c1558c1e855f30bc1578c22871f0e3c61142b5985e0ad460f42b7985e0adc61143998732308a1c6c38d18450e6e1cd8c22870b0e146114845908a30c2631cc631861317e62f8c2a8147028c60c4171984605c460e4231984608c4615445d9856117461242bf86b21be415f411789de05ec08b42b986b2093415c4299849a0c0c0698298821f05ec069810e823305ec27780d30231044e0bd84ef01a6044a08ac0d309de0452108c04d06060842017c0d3009a00ba1e1cc310786308a352cc310d4a30a21e4cc2107923072114c229185502be0578c1c877b30841de8c22844f308c1138c2a8d3f30ac34f8c248d4f30a43538c24816b307405a8c188177307405d8c24816702cc61240a7814e306205ccc1901723092112c2251845211e4238c308ddf1bbc61646f58dea30b237bc6f718591bc63788c2c993330c46158c9918510d4e1a98c2086a30d44610434f869e308231fc63f185119163228c288c7718ec61446378c6e30a2101cc2104063062105cc21041630a2102cc29040a3082103cc29040e3062104cc2104123062106cc19041a30a20b2c1651851084e30c8303042509fe60f827f18410a1660f828518350a2660f8c1b051230b2141cc21185a0a0c60f4c8d985a323460f427b983609ec60f4335866a30821a3c34718410d261a48c20867b0cf461043338666308214acc2d18420a5460d4345868a3082145cc1b05163082148cc210522306a076c0ed1835097612e8c1e81cf039c60d41059836041460e4191832230720d0c1a118390436613810d1839052e60e8c1b02963062052cc1d014a30620cfc19f1839053e6108c19029e3072664cc211b1e306a083cc1d020e309a2c8cc250b2230722cccc31183a16646124595983a30942ca8c26816330740588c248ee713bc36786f90ee531366178c21189a307a208c4ef08d21042263c4c7184914862908c268bcf179c61745eb985617ac61745ef8bde30aa621cc2f1886309235ecc2d0d7a30ba663ccf5185d1f8e6178c230fc630aa3abcc2d0eae30ba273c4e7184d0bbe61082ef183d09e66108279183d0ace6178c230566307a174cc21183e0ba46114cab99fa306a651cdd5183519de33b8c2a8c7b18f461446438c8630a2320c641185113162628c24815330640548c24986f30dc61244c389863092316c62d185118c63188c288c5f18bc61444a18942309224fc49f1849128e2518c24893b127461244b5896a309225bc4b7184918ce3198c288873306421c8c28886730a42198c24885b30942168c288c7318e461444b389663092220c04d0c3211a42204445809a1864234844480cf019c60c4431985210c460c442f983210bc612443b8c3211a421d44379852306421b8c24896312c461244af895e309210cc619009a0c0c10c4217809a186418182168fe31fd432486f906b21fc263dcc29185e309463d8c2a84cb1b0c009801105b60b7c13282831841327e2f187cb188d323e2f483f6988b07041194c058bc61f2c32c42b185620aac0f54c0384360242156c2ad056a07aa5ffc0c304de2fb45d780e085370b2414d4bef90be1b8a5f6c0c30d7209bc12a44e789ce30ba43ec0df10c3218443e4bd184d209bc1314843908630c25d7cdbf10e50bd660f82f518452e9606080db01fa2e466aa887284c7098c60f4b658bc634d259dc2ad183d29f62128d1e944b35bc617435786ae30824c0c6091a9d06ce14e81b29137181c340861e911f1ae4061826f0dc6217c12b47318e6230ba1c1c383184522260b380928e5f1cbc617487f894e335239ac735185d214e30481f08fbf099460f46738bc63192323c6bb0b650e4e615867318610e061c98c2286ab0e04611420f86aa30820aacc2f0fbe308a03cc01d004a01e40aa8c1a82cb30841078c1882bb0594298815c8c87191c2db86428e6f004400a80708e67022400d469d8e6616fc39b46738d3a19ca428c4df09c217c41fc48298ba210ac6c541b385420aa460f8c2f0366327a404c4190ada150a401c52f0a521fbc2f587ec8ffb1b0c37747d982520e3c17e47a9808a0bfa39cc2b304c11c960ee81e304251bb616681148d9306cc066812504c917c62f88c2e8d5f0f2c60a8809180d0f2e40d880318150f1e0b3809687832594445439180f2306218dc327062b22ac4ad88ba861717c4273845707f10c162d482d7808207d20dac23f07b106364098bec831309141ec40f7994618f2064c0cd019e150a00fc0c9003d03a637686f505a61dd2064c1b50bc203242ed80e9185e178c615860d04ee307c61380f718420624618874518ae13840c68d1684ef06cc36185c8831b309c612857507fa063445540e9984e30940da80c901ee30840c48c310aea176c1fe85e10d7a1ff44438277053a350c60f82a118461f8c3f287df18561a140748c71134a26cc31b86350bfe0b844c08de50d622674191831b048e0bfc0928a248313176c61385ad0f42361461784e10bc6315c6158c9903121f6461181f909c20014001800105be34220c4c1f90006372410d81f31b4e228207bcc27184a03241fe81b50bc203dc61882d70aea1f044438189185e138462b87450e1a0a064a4818d90a223b42844189852a1ebc35e8277053a350c0118c1f18320a84107815518460d5c1c1835481ef1ebc2ed8bfd185e178c6158c99041e)) (q (ReplayFast.packedGroup 6 0x1dba3bac7f50df213bc3ba4835906a30c241dc83b186121064208c308e3f1c7c61747218e4230ba38cc719185d1db627786cf0df21fd43b645178a2e309a38ac715185d146628c8c268a27144c613483d983e306c62a8c2c8d7f1afc61646c18d8230b23afcc2f0ebe30c2147cc1b051e30b2146cc21051a30b213ecc2d04fa307a3b2cc2d0eca30c23accc2f0eb230b23b4cc2d0ed2309a149cc2d0526308214bcc2d052e306a143cc1f050e30b2016c02d183500ae0158c1884670d6432482328d631fd432484690d61050660e8141183105160a28c1a828f306c0a38c2082af306c0ab8c18828730840a18c1c866f0cdc61041539842054c60e4151983a054460c415b9842056c60c41599836056461041499842052460c40eb81d6306a415c82b186120b641e8c308f7320b4618479998421e64618479798621e5c61447b38fea1b3c18187b88f3b30843ce8c2c8f2b30c43ca8c2c8f3730b43cd8c288f5b30a43d68c2c8dcf1b9c616433b867630823d2cc2118621e9461647b1985a1ec461047af98421ecc614434b869630823cfcc2118521ebc61646f398421e7c61443398672308203dc07b183101de03b8c1880e301c460c407580ea3062067c0cf183d03360668c1e818f031c60d40cb8196306a1a6c34d1841057e3798c2c81e303c460d404d81a601340bd815e82bb034c026830302f6057228dc51b184d147628e8c268a3f147c61345158a2a309a084cc1b0212309a077c0ef183503960728c1a8223034c0bd84ef022108be1178c2a845b308c1168c2a8ec330c43b08c2c8ecf309c3b38c2c8eab30b43aa8c2e8207306c0818c1c821730740858c26804f009c60c4405880a3092252c4a5184912ee25d8c24881f309c2078c2488131024613440d984e103461244b989723092638cc29185a31c461746c78d8e30ba362c6c5185d1b2e3658c1e8d9b1b3460f46c3985a1b0c60f46678cce30aa348cc2b0d2230a2315c62b185118d631a8c288d571fd432486190d551aa63fa861908d2192435446b38fea11a430c86b2894f129c61244a98952309234dcc2b0d363092374c6e9185917662ec8c2c8bbf177c61645db985a176c61445d78bae30a22eec5dd18511cae3958c2e80e701cc60c4cd1983636a4610406980d2306221acc25086a3062624cc491831018e0318c1880df01bc60c406d80da3062636cc6d183100a660d8029183101960328c188087010c60c469798561a5c6144b41968230c222acc2b08aa3092332c6651855198e3318c2a8d2b30ac34a8c248817102c6134407880e309261fcc3f1849100e613840318490bfe126830305fd0be6126830306b20be2115c22b1845315e60d8c571859034612680d301a130f661e8c2498d331a461246ad8c32192423486ac842b013430c82148f6b1fd430c86cf0f691ede3fa83030d9e18643db466f8cde30aa30ac615185518463088c288c1f183c61446138c2630aa306cc2b0c1a30a2645cc21191630a2639cc2518e630ba1ecc7f5060605ec1ec4387870e308a1ebc7f502f60d641eb433f867e3082196c32d18410f463fa835906060f420c9c193183906660cc8c1c833b067460e43bb98420eec6114331866230821e7c17b06b20c0c1e743d38fea05ec1ac830307a50f563fa8359060605ec1ea4343868630820d5c1ab183906960d28c1c877f308460e83bf18450cbe1978c2087130e246114831906230c241fc83f18610e2e1c58c22835b06b460e44c98992309225fc4bf184913062608c24909b213461847d3986230ac3e98c2e8f5730c43d58c208f4f30a43d38c308d331a646184833906630c22cbcc310b2e309a41cc83918610f366188c1d079a3082350cc310d4230a23a9cc31185e1d4c61647a1986230a43d08c2c8ec730c4613876318591e8e61887a318591d6e618875b185d1dae618876b184d1f5e6118c310fae30ba3aecc310eba309a349cc3118561a4c6144c9b9862326c61142fb98620bec6104c6198c230c2351cc310d463092665cc3119e630aa2c9cc31184e164c61243a18742308a275c4eb185d1f5661887d5185d1f8661587e1185d1f9e61587e718451f9661187e5185d05de0bb8c228fb7308c3ed8c308b1730742c58c248b0f309c2c38c1c82e705cc60e44e589ca309a22ccc2b08b230922c4cc310b12309221fc04d08d2186421f47bf8fea1b3c18186190f7d1eee3fa861906061eea3dec61906061b3c3de4443809a1864221443d809a11a421e41a3834630720cbc1971839069e0d38c1c835306a460e40bd809a11a40bd80bc895712ac61240ab81563072035c06b183112f625e8c24816f307461280b7183101860308c18815b02b461243a5874a308a1d5c3ab1845058e026830302f6058a17ec30306b20bf2180c359049a0c0217bc24d06b20c0c17b41618606034c0bd81608c2f186432486168ce319c461546698cd230aa22fc45f185519b63368c2a88c7118c615446788ce30aa229c4531849115e22b8c2488b7116c612426784ce307a130c261183d0e9e1d38c22992730c46498c288ceb19d461546798cf230aa33ec67d185519ee33d8c2a986b30d4612469d8d3a30ba396c72d185d1c9e3938c2e8e2f1c5c617471d8e3a30ba15dc6f9049a0d6415d439d873a308a59dcb3b185d0af637c824d05790b061ac86f9049a0b0212dc25b183d) (ReplayFast.packedGroup 6 0x122428f8a80985b0c0c01c8c2d0a3a147c5458a8109122a341248c41033e02f40344c41985a1474545851f1502122454685fd060609242398a8505b21c0c544803912fa285441b8197147603d453b8081003606f40f581c307ed20de0be8836985b1c0c5448c2d150213cc5434c2d860600e4611c60108211c0e181803902662a143818a8b08e611dc5408a8d0bfe104428a44fd952213f450a47038a22152c2af859d03510c0e4e0830302662a1423c847508f61bfe5458a81151a3104288430393820c0c5458479150a106423386ff013a10f42a981ad011e30b40b846ff93820c0c5458479150a122c540848f151a0fb45448c23150e147c547897d0dfe10e431986350c5a2a442e4880d0da61b0435f86bd108e1c0c2b6880914ee1fcc02481750736024237fc419084610ec2e886070aa6188c4908043129e01c446a801d07c90c0e4e0854b060602740cd86ff1a33106421e46ff95122704542809708ea11ec5408a8d0bfe08f41fc85f113721ac437f43038606270468c8a8508ea11ec5408c41151934762ff84109a330c0c2a585610b3a068468c802917f1346618184d7150d1a36360868c8607152c4e0851b0a3a2a045438475091a2a145468561060616840838419087613741fb86330c6a345e2df8c909a0f05c40484cdd8906146c5454c45950631045468483090e2a2c4e0847f035131062ff8c21807a104227ecc2114e904f64208a8709fa2a3a099c13307fa0fac5404133826614445454133826627042458515150104ce2b38133007204f42bb8a8b0b3a15342a5854f0c362a1c12480bd01020e4426b8028827b04cc01c85150a222a04545847d09122a0c5468249017a02140348a3b02fa2852099c13303522a2a099ccdd1882139c622867f07d62a0404d844708fa021c0528085033e041c5338a3b142a0084099813d0ab7156c2f180410446182c02c816d10ca22344ad88cf1252242c32b87c30afd33761f58c5e988b06a46174c4187d62a040d48c1f151530be5458a8d09062a0c24789c108321224540803b185e104430083eb151e13dc5444c2f951a2a2c2418a8309122a0428f8107151e2a1c26e8817109a154421d87a0985b088c5334c2991fa249246ec7a1108910062be890312b22374200468d8d7e150a345c26901c1071e34581c70d1911fe5468a830c3611bc23f854d150a2a042b0859d0a351d463598635101a2a4233dc751120625644ab46798cf616f433c461b951a2a0c548861b0c85309e27a8a86984b2a24611c4f1150d30861908356983f13e45434c1995062a041ed8a86906f021451d46ff906e210454986ff151d200e334866707e11fd648a83e50fb323f446c4739951e2a2454986ff0bd61b3e35e872e8c932a3c5438a910da6176c31f83598b863242181ca8f15122a1c416883715222a4c36986ff0d7a1cbc2da8c9084cb30b41328c1e855b30bc1568c1e856319241ac8c448537308c1588c1e81a70c0c36780d305351b263648c1e831330bc6118739183d05ee3fa830302f606223d4c7f506b2200a07bcc2d01ee30a2392c3030fb1093612683030f5230620dac7f502f60c0c0da4079984201e460c46198c320c0c392430b984a309c1858c2e90ff1864324887e8ffb31046124737985a1ff460f46ed8e6e3062277c4ef01a61bb21c9c393184931d666e8c2084ef307c13b8c2c9863307c63a8c2e9837341c60d4a25985a28946184cc39842330c60d4d13983630846b48c1e9a1b308460d8c231af630ba684cc1b183e30bc6b98c2099af306c6108c1f185a335c6114c2b985630a46e48c309a0330946a58c2a99ff30c46178c2b1a62309267ecc2f1b32308a67dcc1b1aee306267ccd53185530766158c191aba307237ccd93185d03a637c87f5185a13bc0744ce199c230aa67acc23185230846e38c2e99e730bc6cb8c28910f307c60d8c2d1a46308a234c7f509de11a444340c98192307a678c4ef0fea11a46a84c01980230b22f6c5ed185d33a66178c2319d2307a672cc1b184230c46bf8c2c854b306c6108c2d054a30a261dc46909de30ea5fecc21185a30bc60d8bfd186132c61ac8303049a32c200fcc1b09de11a400f4cbf9836307c65f8c2e996b32d46174c77983631dc60f4cdf82f630bc61184ef1a39336e60e8c1b1a1a306265bcc23185e32dc6154cd999e2308266acc2319b63082667cc2118363364611477198421dc460d4c559832333c61045a589de05ec3fa84690b49066e0cd8c1c832b065460e45a18fea11a40bd85a08b3713bc3fa84690b35167e3fa817b09de167a2d1c17b09de1fd423485a28fdb1fd437c83590fd905e60bd835902f11676277817b08d216722c7cc270b1e30722c6cc270b1a30c241bc837186120be4178c308fd71fd432483590df21faa3f9c64906b21be43f947ef8fea19241ac87ee8fd31fd432486f90fd10e5e1cb8c2282eb05d4611416f82de30723e8cc310fa2308a3e7cc2f0f9e30c23eecc2b0fba30ba022c0451831011e0238c1885e330841788c1e85e7308c1798c1e85d7308c1758c2085db308c1768c208cd719ac615439f873e308a1cac39518451ca63948c2e8e471c8c617471b8e3630ba287c50f184d14462888c268a1b143461344ed8df213bc27644e389c6309a274c4e9185d0e8e1d18c228eef13bc36787f50eed1dbe3fa86f90d9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c01e8061066a2a143268a8d097a270432a8a67027a2a2c0c08a3b073229dc3808485151d022601e81cb027a2a2c0308335150a2a4c050864d151a12c45418547097a11ac4e0865514ce15744be808901d6060451d838114f61de43e689671212241c2be80e582220392075c089039604f45458061066a2a1454980a10c9a2a342588a830a8e12f4235855d0b02064447f8a3b12ca222c4b1816d0a4a1f32044c03d00c20cd45428a930142193454681cb096212f423589c10caa299c11e813d151602243ae875f01d6064451d836f056229da075c97d0302046451d80e581d60394399408980c20cd45428a930142193454681cb096212f4235865514ce04f44238555038e04840c880f50112058a07ac13d0396211c5478061066a2a1454980a10c9a2a3435184b1097a11ac32886530f4a0d2407a85cf14ea2474368823592b624342d9416382c605840758074838f071c51d41cb866a2a1454980a10c9a2a3432a8a67047a17fc09e8a8b0ff620043e186ab15222a3c315897d0a3e0b643bb8c71150e1c7c23940a1827a2a2c549833500c225f405088050ff620045468a91151e12c425e85ff08d6072c28f82d903221ddc3ba86e70dd217ac2e48665012d072e2bc851e814304f40308ccb1a1e147c01e82d9022e018409e8ccb1a220cd433c8a930142064451d8231038f0dac53d877f0676049609282fc8143018409e852319962a3425989c1046a34442a88a8b066a2a14549855d142a15242c088ff120a259449d88e110e224e40e3868f0396028422184130899148e09e806119960cd45468a8b150a2a4c2ae8a83098a151c29180b70b02241449d89390856071a291c33500c2332c09e84c5007604f40308ccb1a1e121628f845185b2045a09ec335150a2a4c2ae8061090a04f425784b909762a0c30d8a8d1382105441d864d046a2a3c2fa868f126e25944708450827b0184242859315260cd45428a810a46193409e8a8c890b01842428a8d096a12e460c455b866a17c41f8446b938211ac541455985b21dda242ca93066a2a14030864d090a12bc291c3350a3b26e41fa44fd866a26e41f84485866a19fc5428a930c9a1fe4548854d0ffe2a3c0308a83150e306425d86010a320b643ba85eb116e1df430687bb0856135c668807688ff16d42db88b688e713c4544446d8ce219bc2e4446b942a014403bc077001e01ea19ac06108ad0c0e48b85b2833f16142918582826709bc53a41238cf615f207aca8f151619fc0308a9310021a8c42386070b9e1e24310406180c22a0c091819f1502311466e851b020e147c5468a8b150e17fc24289c10492137421285db01ea1ac43d0813281eb048c1818a8500c2067c5408c45020e2a1c26e8a8301ea3374546851f0cd21ce20cfc12300c22a0c23e8481033d0c0e0918061150611b4238819f951606a44e04123833e048c545419f80c22a0c4be857708da1214241847d0af62a144e08a8d150200e4124851f017a20dc5438a1500c630b407284dd084a1e840bec5db026732442e186448247018460c806108fe00f468e851a81eb01845418133150a11b4237846b0dfd0186181806101ea2a2c0d48123142a1924543851b15021474547854b0e062a2401c819f01ce320c53a84fd150a1b5c2b08419183616843ca40f58c921c0c54483030ab203d4620851f142a2a0468f848908e6065c0838d25151a2a1453a8249066a28ec08d8549014a021c09d817c866b17f441986b1100505f65338a3b15260dc40b683a7111a0cd44678a9112161fec2bf40f580c21c0c1818039151e03d42bd8123142a05f451d8085150a11cc23b8a81151a17fc1248a87033e039c53a84fd0dae18d43dc86ad0e71067e08780d705a229d2091c55300d2048c02680e481eb15cc54780f5185e19fc2238303032e28ec0cf8a150236152432481070e06026c21180a5010e008453384670ea20fdc2ad85f08ea3119c181808714ce192408380a5004215cc61782490cfe111c0cb8a3b033e285408d85490136108c4be85ff07da2a1c35684dd0c5a34aa07ac6490e062a241818197147603d453b819f142a046c2a48107021a15640308015150a11cc23b8a81151a09242ff8a870ea2035c2bf8a7511fe09744b2888b013205b40e082b88c9319246128a8a8c931c0c54483030a9606a42ce856110a101863818a8910722a3c61380611516146c540854b0e062a241818c830c922a1468c80668c9325f46418c2d15090186181897d00c20c0c3248a8508ee2a341248839151e348c2ff8751150e15143818a890ab200e44be80bd033e041c2bf8a1501ae240453a896112be349c3c9841d00351e4e1818039049202f40cf8a15020e04ec3c98a869a5b15442204793887a10fc26e85510f262a42693c1bd005d19266918a870a8a20e454783030136108c4be84470832349c0428087185a28ec533801d087a10fc2a98551142a2a44324817d02362034369867f0c5a0fb43498d2b8ab631c2693c30312fa018603080670035348e2b988390e061482616c081003520e61818c2d0aa2348c5458c250a3e2a042448a8d049217f441c86b30c6930963818c249a4b041c06b8a869a4706a428e85a5107530b66208c2d09f9347e2bb851f150211cc41b8a8498830c0c01c809b084604c40cf806900b602f4433824912ba2a34448818f0aee) (ReplayFast.packedGroup 6 0x1f5a2a3c8b30a8b037c292c8fd10f50eae01e854482430eac227803d089a115c1f58121020e14942a2cc230d39149609e844f07d6115c22683ab0242041c27b84f1165e11343eb87d3027a13c422b852390661512090c5310a5215dc0e5875d02d21a7409081790fa629343698a4f0f72292c3d343ab889e00f41f583ed089a14941d58457027a151c66386c70ab215740e5875d020e1a7429181690ada118460d801b0052109c21e809d148602144ed412182d229140bc8121010a287c0c289dc8abb13c420884f70c022cba2adc859001915661fd825e8a8f113c2268457027a0fb41f58ce30e6a1f4c3eb88330a3e13c42a2cb2d091e277411180871561113e22783fb0a8a097c6634545807a115c1f683eb0e6a1804208851e8a4b1f3c3628ce2883f107c23284fc8a47107c39a869d0d8a15b427ec0490a85113e01e844d0756115c1f683eb089e158428d841109aa18042ff85fb165e1cd434e8b2d0b861b143e9882f0d062cc431e86d50832152c57e8c1b1a3203bc021801a889f2cac26a81cb0eba041c0b4869d167e29242b686d702f22bfc04580c701de006a226c3ab08ae0fac1fd844d089e13f435e8cc704be147c083869d0af617b459586d715fe039c077801b008630b404e89e089ff0924358425f8ba613740128bed04be0f9a27ec44f07da0fac1b744b780460f92227c45707da0fac22784130e69113e22b8575089a1af43a48b3f0c021562226c3ed07d6113434e8ce30c0214642ac86bc889b113435e8715089e146a242c93111ad11ce0a7807688d711cc33486a908d61912239c63d084a1a1c3c58bc888d719a412186b088a30594322444f8e921354597444d88ae0fb41f587350826146220ac249047a0242209c6011841100600a80728757115c1f683eb0b8e338c39a856d0c020eac20089970a32168c4c984d702061042200c5750a3d0eae0d885bb0b8a1f4c3eb8835106620ac11189971332260c341848f046618fc1208976866b1ae42e986e1127a250c4ad89311156235c12a800507cd0b3e2e9840309aa0fec31e86410f121b6c49e894312b624c445588d718e60f9c6778164833f176c31e413d88ae067c1f5899507da04f4167857516661584678859b164214bc59484d50d7a338c3f7866f084a31c2167c13d033e0fac1f68335059e0dbe28f8734866b147c34e42cf8d8a15b40e4c7ef19f1067e1f683eb03921cd434e8b370d7a1f5c0cf83ab06de2cd41678b1310620cd21d5c7b906690dbe599882f066b2ce43698b28833f067c20142cf891e277c043808515660d9452341c98ea61d740cfc3eb09aa2ca20cbc6dd127a0b844ad88ab04a5058e01d8410827b0fb41f5813d032e071c0b14197839615ec28d8b32827b0fac233813d08c20fb40e481cb0d0a065c59a8225015e090c0cf89df14f2010c0298b21009e10f42a98a2083971d743eb869c839307240b8819f0092020402189df03961f5c2ba8685032e2ccc59a846904862c840298a78839733a467183a907561b1417f83be8393058c0b8821b044a065c30587d70ea6326c67483a50d72031416d8259115a22c44ae8931110222940fb800701f9071e01e8450833f05c404880af032e1f5c64d83a8832f1a143588b3482c71cd434e8b370d7a1d243eb413d8c0217fc34e8b350d0a1f5a099c60b04460b9c0fb412399c61cbc08cc2cf0c021dda07ac60d0c1e1fba04fc05d011332f40f94035813e0224540813d15160cd45428a930aba018407a8a8f0bee13fc01a8a870a8a048c0e48400806b2a4c19a8a8500c204f407a8d0f19961954533808915162a3c01a870114ee1f2c1cc8a3b0302270425b8c1881eb02245408335150a03d46418a8881eb0224540813d01ea2a2a01ac089027a2a4c19a8061006a065c263809f199604643e581708233018409e8a8b066a2a14549855d006a064450a85490112027c2c0890312b2255c5408119151e17dc27f81070e9e1374543411981122a0409e8a8b183e1d7204fc089150204f45458a931002046454780f50ab500d60448a81027a2a2c54980350ab604cc04f880101ea2a3a099c33500c204760588096813f022401a855b027a2a4c19a8a8500c2027c54684c71a1e344425f864d016e1c7c2a8839319c2110c306409f8436047401a8089027a2a4c19a8a8500c219fc66586a30ca2027c26081ad084604cc1d282db03e222a446589270c4618942e787890ea6211a099c0890ab62a0409e8a8b0e420acc1c68a8f108e29ec27f82e1020e1e941a48132823b022401a855b147604f4549806106de29dc39088470162071c0d64035947604f45498061023200d41b887cb06de299c6658a771a1e0b3c0e082be806b046419a811d013e025c08c811d013e00d44e0409f80c2027c05b411d82320224540813d1516018427e8ccb01ea343a08cc089150204f45458a9310021f0c54784fd01eb307c28b409f95260cd454280610c9a2a3425b86a308562a0a01aca3b01122a0409e8a8b1526018411887c3006a307c0cf403580c20cd4044813d0136131c5498a8504621f0c35186510cfe2a0401a821b0aba23fc48289651276222c438816d013e0474050c1f31152232c4938828811304f45458335150a2a4c2ae80610142193454684b11506151c20a81cb0112160447f896511c2113a075c24f03e5022654980a10112)) (q (ReplayFast.packedGroup 6 0x306c2a186c7099d19961f583ed0c9204f42048403088e0fec21286830922199466881570f7a1e4460d843b1356006a332c57300e601c421d887f0aa2041c2bd87d71085194635c88e311ca256c4ae88ab123e096412a82db04d209b4668807102ca335462545f780861ae412f85f70846109466d86510c9a238c4ad88ab04b20b84329ccd102ca0e42328c6490fae1cbc2e3801b1836055c3d3858d0aad1936342857b0931192636281550e5d17de35c825f0bee09b412a88ad12ba239424a84930cfe1a1434185730fae1cbc42185c70d8a1e9c60d801a8bef1ae412f85d319a217dc47188e711ca256c4a7895d1156235448f825904aa0f8416d82690db203c462581650722083c21c86f3183517de24a84930cfe1a142b987d705f6343a0e4c0c50d720fec12f85d3084e129c46888d311aa256c4ae894f11562394434825904aa0b6c134826d0c9a1254324868505f504f62e984090816100c090829d07da0fac22383fb027a00a40168427094e234446988d512b625744a788ab11ca21a40e486b90bee0adc15780c503d6096412a82db04d209b41de84670c92193604e81068c93125463a86850d0631822fbc029053a03142c1c4a711a2256c4558c848ab3027466441c98052129c468895b1182004c008829d198e0acc3978467039203bc3ef41c98f820724186c169020d072616d822306f904f60098011003a174c2018121053a0fb41f5844707f6097c26e8cc705660f9c39788d10ada256c49488c1027a09a413987df05b61e1467c87c10fde088c305837d0cba0dd40b4867f0d060eb42cb81b598c2213209ec3fb0c9904860da83ed07d6072439a8cc702421af40618011002604f4169c3fb0afd072609081b503921d641868756859704c406d41c98a3e0b2c0e481210022004c0da826305a60c3601b8114859706d40908011002604f439d83fb0d720b2a0e4c1b502420044009813d0e760fec35a82ca827b09bc6638bd0824306d409083ed07d60fec012813d09ba174c1f388d71262250c18685590b061cec3248ce30ada17dc4c6864d04d209cc130878503920ba2326c0c10afd17de35c85f68c931ad466385f784de1b822c1c0c10e6a160c66345598eba072c2fb8734861b06d41fd813d01820fb41f5857f04de331c2ac8734827b06d406083ed07d6111c35e813d0e6a1cec30087590eae0c34315c4070229186e0b28642861b135c01283fb082215d401d850b11da23cc477895b1262257444f88e911ae21d453e83e307ce037c06d8423084e16a4098807b00e607e40b2803f061a07d22fbc2a1198d17163a688748a8b15144a242cb89ba00942e982cb07cd16ee4a788d48b0709bc2bfc4dd004a174c06f844d87ce1066242887886df1e1418041b5824206d468482a108ae0fb41f584190e6a180461083eb07da0dbc20cc3eb07da106422b81b5088e0fec2e185b90b8e1af4363844d0e2a1f5c3f186850b76102408385d30af617d42bf878b084a226c53e85c5123d15fe2c184390afd17d62538427096f12dc46945c592ba23922ddc7d70fc613543a486850b7617fc5f845bb89aa1d24342841103c216163588bf08b0733440b2864109fe01da2bfc56d101201241d5444d87d61a74226851e896f25744728490889f00dc208444d87d6156434e44198d8a055467143a199a201ca1c1c79f0de90bfe1508d08836b0fb41f581b5131a331c41e8ca3197e338c39a82630f0a180416982ff0eee1f5c20c80ef18ed0bfe0da83eb07da331c1b742cf99762342126c02919f506d609083ed07d60fec22680c505420b3c201844f0fc605540da82e107061cd42e185b90b8e1ad435e872b04ae1e342e988ad11622574498892b11ae248c2538c4b00520e84126801b018e0bfa1d0c0290d8e1f8c34281550f82111c305865d0436010c1d08461010a33f40ab843900e50e0e39d87570d7209b43c685d31b7a095a0dac44d059e100c09082a107d60fb4062844f0fc61a14204838b0706127408481070a3606d42bd8aa915d607b45b4444f8d3a338c39d87570d6a09b43c685d30dba113c49e44a7884e12da252c93f12ba25aa24ec2470d610b3e09082a1089a0fb41f584470ab21cd434e85c30b72171c35a86c50d7a1f8c395878d0afe127425382cf05aa0fac1f6844d088e048415085590d3a1cd435a86bd0b86171c2dc872b0f1a15fc24e87e30d8a129c167856d094a04122bfc7490fc61f042ba8685103e25a44b6895b129e24a44a08cb50db915f626785428ab3104c22b42cf880a1ae43c687490eee1cd42e185b90b8e0b3c34087b7182512961f683eb0af20edc252803d022e0b6439a8b8f0e921af2252c5a3094913c62bc85310252167c5a9444d82420fac22682a1039511361f583ed027a048422684f10e761d7c15087d70ab1157610d82db03f207c22acc0c504da1ae422383fb007a045c64d852305b6095c45688b512ba232c49588ef128e142c37086df0ae6169c2d485cf0f12344433f86930cb6086c0b883a88a4705c41d244f187d6048434e82a10fad11361f583ed0899113e4ad88ab01c5113626a813c82430fb41f5844d024204f220cc12d05f90eae20c8d19183600a400d413d8d7a1d4c39a4121889a0fb41f583fb024204f43ae825f198e1cd209ec44f027a13c427b8b2f08ae11341f5844f027a13c41d587d30a46) (ReplayFast.packedGroup 6 0x19c60a783568c2f04d402b44b78e82138459b86010ee60794208407b80f6115a236c7a502ff0f34426412183e634a4310407b87f617d423686070d0601ec62d88d5129e2484414407b88da174421285f50d060fac1f6807b024205fc15984b7088e0fec126802507ca23444ad892904461972236c07b0d7a176c3fd812102fe01ec35e83eb07da0acc2ed846d0f2517d61f683eb19f113de3068c70882b1054358417f88ce0fac1f6807b09ee1ee4342846102fe111c1fd84270c2e316c21f85d10d5223542fa894f0aea24843ab8c4b101a2f1a30bc17f084e119c1f583ed00f613dc3dc86850242031435e829d088e0fec2ed860b0c2e15d424885f511c616ac4ad889f11561c0412a879f0c9309a437a461782fe109c23383eb07da01ec27b87b90d0a1af4090844707f61d5c3978649073a0e6c30b80910136125447188e712b6253c49488d5196a129a30bc07b0eae176c35e83eb002a324426787ad083d13de233817f00f60fb41f5844707f612dc02081331142228c4ae894f1256235462385a7094d12de35e87c10f8e1d7a113c2270ce90abe4ad892882ff01ec09083ed07d6111c233846102fe12dc3dc86830c0e010c1fd84250ba20abc69088e711ca253c4ae88d5123e0f841f28c4b0c46135c3c781f9003e01e2157c2af056e010c35e840b08121d5c3978649073a0e6c04880a703d606bc2ef861689eb010c052814100e512de33883eb00f61af43a9877d08ce05fc3418461088e0fec21285d10f4e12dc21d8c010bf6308225bcbc7178213d427b84b707c11e9e2ff87a70d5919c63be846702fe119423085750d521f1c34184250ce22f2c6788c0a8efb119c0bf86830c0e010c230807b0d7a0fb41f5844707f61d5c21285d10e5e1f043be843b0aa6088c32e892d126624a44a788fd12b62354475891d07ca1254311801d013607e4038477d87d6048403d846708c211940bf84090eae1af41f6872f0ce21f3c3e684250d06111c3be857304460b9c56e8b5f056208e417c87a510991df63e083fb04461df23e6c6d30d5919c621286830d521fbc297878508760b9c5af417f88ce01ec09083ed07d6111c0bf867107d60fb403d8121055e010c35e84130e5e0e741cd80910076045c0524671818a1ee415782b70bb6010c35e829d07f6102c20487570ce21cbc1ce839b0122026c05280a70c9a07ac47181af005606fc4ad8269052622ac170825082ff0fb403d86bd0bb611942338121053a0fac22383fb04460b9c3e6817f0ff71d4c3fc477d8cba1df4248417f8c161f1c34285750cba24cc495892f11fa257449888eb1142231c248849903e20df41ba8423013605fc0fc83b108e51f3635e82e70bb610243ab872f0f9a1fe63d08c908f9b1a1407a87ef18e21e144cf89850f7b08f435846178c2e17223dcc6bd0ea61f5c39747a783c210423c9c72f08261d5a3c1c56119e11df6499877991fa23aa3afc7530e5d1d463cf864280f701ec22b474f8412080c156474d8d7209b465647398f12318439ac7490db51cae30587008e3f1ae412a825904d209b416d83bf06a11c0e073801a8e03010465c46ff835e07aa373c95b1156096236fc8a31b860962369c1d103be0ae2363c15519e91a7602180748b0b0e4403884230136124a105c205041607aa19ac5cf0d720b743c88bef04a504f62a5859c82470104099411998c2211203dc3350bfe18040f381d703d204642e9813d02420a741fd811702461ae406282b90fae326c4228d0f0f1206840d4807b04aa0964134826d05b631841a6842503f2351c46a894f1242350203dc6b909aa174c45888b51262232c46b89471a8e31443718423084a31b403d826d02c9048e19a81e9027a079c08a812107da0fac1fd8cc7056633e412685f711a2256c44f8122866b308409e4123931a328c111860b0082313c0fb8cab05b61f7a08cc13d02420fb41f58119066a331c159812308da17ec20881e119f21d2426a86850b0911b62b68cc7131a30c423687830fdd0cd609e85750e9213542e98121053a111c1fd86b9066a09b401e850b082223cc47785ff1262257447488d7127e29f46a38c510db6108c0b287890c8504f628f813c832f1ae4136878d032d194e01486528cbf1e2c44d45f78ba617da32ec65d0b5a197a337c02918ed17de253824d0b070094186c4dd07cd04f62e9840b080604841f683eb088e0fec09e830d198e0acc59d872f0f8215b423384610446182c2c184a7008223444ad8929113e197462781f303ee19fc342868318c207e416d86431a32154c10783531956043c1e645838c16088c3e0898d0ba633ec021802509ba006c1f380cd019e23444ad8929113e197433f86850d061f3c2a184390f4e190c0fc8c3902c90c3609083eb07da0fec14e825f0bee100c09e846108ca119c2e986b90d3a00540628583018a1ae412f85d305ce1bac111860b061a09643e088b10e5e24c436288a511ae19bc0f883e503f2108c1c8469d818a0b9c18682590f8222c439789310b8e229400d803f02650c3606282e704460964456895d11860c341be468f86de26122fbc3ed07d617dc67c4665852208240df4651852208241a645f7888e048414e840303920fac1f68649018a0abc15b83fb04be04f4204840b08c2119402185f701361944332866f0cf701c4338c207041a07aa337c14502ae))) (q (q (ReplayFast.packedGroup 6 0x178c1f683eb07f6102c2c28023084e111c2ed82770c1e1df468c85570f96088c3f98adf164a0ac40e0875e8efb010430286c30bb61eb40ab86f50ec60a24141864d027607ec49986df90da01722abc98d019213fc2ab804905120a1c017801a8a8f1194230805f0bea01ec1f683eb088e0fec12685f70292151a33dc1e70229151e20584090a8d17de2f185858d6e174c2fb88d10afb256c4868c648a8f010c2f185db04ee183c2a380a50afa1f2c1118c47125e24c44638809014a010c4c680c909fe006c0b7814104ca04bc1ba82ef075a0ec42cb81ac8afb1b0c2ed8171012208ac1128c8d0aae1eb437a45578d86263406484ff05e61f7a2a3c5db04ee183c021898d0bc6147c0ab80c900c6006c3e5822302d2311c13283c386fa0d666dd892e82af1eb41ac40638bb609dc30786c30086263406484ff003605d4179802b02ae099c097829b00c601b411283c289ff1b0c25bc0c90af9017e03d85f507f60314153820f00bd0a4e0528d06841f1a0c30386bb0bc610942e887f50c8e008c012890d1226256c498891d1162312c311825504b21e240fc831f04d20b6c668820e839315dc28441c78a8e09520a2c6bb19221bd439d82690e1e04266cf825480bf042403d82a707da0fac213805f09c21fec5908d190a962ca459984fb007a308c59b405f80f603142fa844711520fac1f6807b0bea04242308465088e051402f85db054e031435d817102fa0efc0e38015002e0204024841f11fd071e084844700f617d40a2805f0816041c30580410d760314153817d03920efc3cf81710bb610240e384b71a32154c298852b083e0d5c06880af0526349c00d81b103d512de3cf85db0ea2191420a85c3068b1d8c64841c9877e1e7c0b884090816119423085f500f6111c1fd81f90392026c086820b036208ac0488049083e1a341a2441f8b1e054c0d64345802a1e7c2ed83ed07d6172464886f5099e183c3188519068a155c20f41c98046109c02c886510ce256c4ae892911ca193424a87630cfe1df20e3c769051a1bda0bec72b05c21b7a0a2c2a7018a22a40e4405f82120274204846500f603142fa844707f6238404e8023084e017c2ed879f052a1bdc37a87630a321afc3f484fe80bf07ec02f412b92b6230202fc13900be21944ad889f0e55042603d82a707da0fac2308465021213843fd8995096e04ac0a28149807a04540f38410828b02942ed80430052052c66d801b00e210e431880c7100504ae2ed81c710e21eb401e811705a21bda084c04308ca118403d85f511560a9c06286bb0bc6111c1fd840b081204ac05281710122086c11582250212097c2e980290296242403841098c16029402186bb021205140a4802b120d05262ed86bb00ea01c421c814f028209ac3468255115a2574495864d122105160fc816504d60b8412a8d9b03e10426014814b021219ea095c40908161194230807b0bea22ac15380c50d760fb422383fb0b0a176c0a28025122e1e7c0b2812b0022004c0be876302920d64418880286b3176c1ac4149808605d40a4888b85d604ba0bec165121605f2352c60b0c9905f63a886b103be043a095c07b0d76031415383fb07da17d4455846108ca10240a28025122e059422385850f3e176c352876305f605f421c8c910d1a222c095814906a505f60b2879f02f91a962ed8409008611942fa807b07da0fec49188e90a321a92491c1650086111c04280751217108c48588e30c16256c494864c922f09ac09b8255175e03620a2c4470b0a176c02186bb005205140b282e10c160964456895d125619343b187a119221bdc381c5c70e0519362f1868507571f0c32b4145888e16142ed80430d76248c0a2843902ae1d8c3d08c910b8e1afc1d541578b4223a20a2c917013600a42ed83910ca605140ab82e10d1a0964456895d11ca193448849178052176c0388075028a245a491c0290bb6010c2238175010a01c403a891799a2055c21182e10d1a0964456895d11ca242c488c7630ff1242e342857b0921161602186bb0bc6097c2e989090ce600a4487891312ba24c447288b104aa0964134826d05b633441a685850af60bea484c16504da358c6324907821a07aa0cbc73d032d22ae06288aa920b0efc1d340eb81d624d2480c26b01c523fe34684cf0b9223ae307841e91c3010447047f58bc6181c21285d10fea191a352c5db0086168420a87ad087203da1e1c3c30d4a092a474c6850af61f0c20a89b318161fa430787810b9123862ed8427004a04d402b886710d225744a788e510ee19343b187a10dee235e13480d889ff1a142bd87c3181613fc50448b5925a22be4a789109157111c454c2a30d76327c496894f115e3212452cdc31189226e2a58d188d1f088c173868f131522363d286f69117171c34680450035220639d87451682326c423487f92ba219a43dc14b01e12126062884901e121661348859052921c62bb859d166521661708252907b0a543d28ce5107716e437b4839931a1b0c41e483780020f9241ac79f033d20ce5a08674858318a43cf42bb8576074c16048318bb61eb421c864490571e7c37748098f5a10e40a8858f0aad200e34685c890031e7c31f47fb8ff6104461d81e505791fee0eb81e705791f36134834c8f7305140ab85428f273324078477d9936165c42647738d9a133a3afc1df057d) (ReplayFast.packedGroup 6 0x19f25e1c5350a6e0bf25d7c0410c12017465e81f49673174c1f48dd90dc52cd63e187088dbf174c36f4b338b262cc635184c6965f093c1814b2d8846130a595c67f0cf128566e683e68dbf1e4450a44bf897e01040fd860b08461b7c44b4a1588562852594c5d318b6129c1f28423097d2c865a08ccb0cf12c4e2e9806295ff0b340ea82bf15fb17c41fa47d98fb22492559c0b700ed25be46f896e808f011c210427b84f60a140f54a158c122854558c6091a992a4e2eb86910c052a3e2a087ee951324843114a87890a250c2dd89210f2231643714a858fc205e2541ccc7194609ec59d826295030aa40b4810094f317c453c4a7d8d42180a53cc4e707e129de21b84c294eb18342f586930fa622da527c7910db608d449e4a4d9aaa0022525c8a1114607ca524c0631295291e2128d32948b16dc33e4a438c1a1a4c5a088b69477233c4624a218086024a1e3c21b078d25b641088cf12d9287e26084c7084619fc30f8a15846a247225fc6a30b2612fa4f0c231012d1efe15480088f6f1efc29787b692bb08c45a08c9291d3174435b88e892b719f411e88b681c71ae413680e2925317ac4944617813a185a4acccc719460104305894f1a1a32ac1118ced0fbd253e02081fb122a07d24a6c7d30ce924fe62d86070fb2225a498c0c5054e0952497c8bb0649246e35c826d0f221b8a165c0c1059524660948178922b0b6c16f8913856632fa47ec78d0db923ee2d988b091e31f2c478489f994632ac44f48f185521c4a465c2a30e9921c6361828910e1232646588c8801b23f4006441791fa105a44ac8fd112916ce49885b28ab724c42ad48df926224ba42ac94f10a9234e4a788f090ef253c43b48cf929e253245ec95d127d22e64ae88d2913b257445e487592ba21d2427c95b109d073646781cc9133256444c45e59236179244cc9190bc916ce48985b2912f24542d9452791f6149a20bc8df082d0b1e45c82c6839b22740e6485d913207320dbc897036d003642e800c90ab2154006484f909e00322d4c1f902ca01042d481f292cb17c447cc3f700be0fe20c8c96511f2149a072c0e503210d060ff83409007012c40144f18a6e13c20e3c0c3038d243e48787568e23178c38848d591aa059242cc8590511277e65a87e281ef176c07b49dd884a30da4b1c5db12c5245e36189168757178c1d549db818a1df2332c02d0cc9197e2e7865e8d1f1a3c4c6465199a2194227bc5eb09ed06264c681889383183463d49ab8fa633fa4ccc60b187101e60118078932f32c44c648298c1220a21e5c8190795264e1fe8c5092af331c4ab42f3819a0bca133c98d04cd09864c6826084c72634131426585ce09924c5c98d199d06fe0d781be838b06c40e247df931a1f7a4c2c9b919f1260e14186c302bd255e2f582b312ad25f64c687df04c60b6c14e83748ed31b0c13e876902bd25de21285d1004a0f924b3c57b076e063a4b1c79f08a10b6634982d8913f334444f496187620dd24afc5eb053a0a844abc7e30e6125262ff86b2906b183441a49418c021dd2480c0c3120124ee35e815e89fb172400d861309f924e63bf87ba926f1af464849298fc608c433a49278d7a176c3cf8c90924715443dd40198bd6006427b491f8f8a1c2a48bc283070524463cd87ad0a85243e39d87630f8a1c32486c0c119ed0d06304804105ce0d022e3c5c70035200e00b8049100521ae498886a80b704e404e805a921706c42f781c4921315dc281490792b6243466948ff9b6e0f92474c95d121e334a470c1fd029d0eae303868107551c463a287c30e21191e061864691b31a0432b48d583f20b8430581f491831b0c64848bf8ea6324245ac0a500e522be3d286f085e7263417941cb8566072a456c6c30ff3176c3fc43838bb60e0a455c95d123d0bce15982f304cd22a649688a1915e16ca44fc02901e121c628f815e90cf21dc4a788be901305bc0d643a1808600a41d047fb8ba2316c21588d91852187a3e8c02919b51e9e01487b900e51e5e26b802519651df616e86cb85420942323c13718cd17ee3e186070ba21a0432388b50cad17de06189168bcf0abc48e42d18bf6179c2e4429985a20a622fac26b0276008406c43eb8f421d8c42142d98f42210a02fc05f08ad01ee16c811480c725744878c6480bf01ec23085f709c217d4031868300be0fac21287a7178210fc12684d717cd17de2fa806300be01ec22383fb0812174436588d10bee19ce4ad86b7121a19ca365c5d1084a316c1f28025049917de21286830c0e178c46888d311aa256c4ae894f125223944908d350c9a124462587c10ec615cc3c48843108e091c35645858d6e155e2e985478f96178c33988b5188d0fb646d886f00b10776495804112ba22840fb41578c1e1b2c17a879702931f443c3412f89b2141a031c46508c2017c2fa807b07da0fac22383fb03ba17dc1548c570292176c13b860f004a102c2048063084e1df42ab40638bb609dc031851f02ad018e02185db04ee183c27f8063019205d40a082f3025d077603d85f50bc60fec2a3858509c207746288dc519511d7e4ad894883bb01ec2c284e10a8e109c02f83eb0ebe308436185db0c0230040ee475f80be01ec2c284e10a8e109c1f58d19184207762ed81e303ba18042ff8bc30e8a1e8439b864304220a0a2c2c54708ca118402f807b0bea)) (q (ReplayFast.packedGroup 6 0x26404a81670136002464b805481d7182c075865899ef1cf435b85cf19061c2267ac5e30d760a9c389894b0ba2018a589cc5f07ea0fcc5898afc99df010c052809297db09a406f4b1389be16fc2da8bed16261e7c676c2830de92c4e3e185e30e7a1adc3848b1312952fb626f87c30bc604fc06186bb054e1c4c4a58cc517da1e7c0a24ce58ba223fc4c049e182e22782670c43700ed23fe2e8891d124232ec2dd88fe99bb15343dd4c8184d2336a1e9c3d303be0f52628c6070ba210943418c4b0646188a09fcafd027e317a59ac7cb0546317435d80c504b233141f9894b09be1c4a09fcc5d0232314409f83f519020a9c06286bb0b6a16fc0a282e104b222c4662894b0e261f0c3d085d10c0e16ca065c13f01960a8c62882dd09c21aec62e8b350e261f2c62f4cb38c1a1a4c45b4b35827e252c66280c504b1032e59a8cb3186a010c01483f50b82024c1f9801b02ee032c2764b3598be178c08c83fd09c204fc35d8c51018a0a9c10785db05c2096466283f5129616fc59a87a10289336e39d815e99ab05c404b4cd384b2333e6cf871299730b3c62d4cb58c12234465d87008b3f158c2cf4cb395fa317c09f8c5102fb1aec06282a702f92cd63a28b3498a3046414a8c5107ea0fcc2da85bf0a2e057a649c6810cb12cae304804103fe316c46888db0b7632ec437892103ea07cc4148c9305ce086c5954c938ba2182402081ff0856008c414813303ea0174313868105b604c43c48c929963109c1f14c9385f60d42140c7450e2215e41404c8b86a20d5c16d8c8a912f086c44b43e18ba20ff421283e098a3317c57e811918a21744305813f018a0a5435d85e309c20a9c6178ccd120e0c0c4a5891d029a1c3c388871304b21cec3d282fb0f820b6c42283510cfe20a46684c51823231443cf85db052a1bd24b0c29103d51b9e37388d08f9b008c2ad4799884622c442d86268587197c16187348daf137c478451d8f8e258208cc11918bd0eee12c825505b61f3208cc119027e1ae430586d70b9e1a0c1dd879103fa2bf431085e3078b241c48e43bb95fa178c08c86d70d06173c305851d027e1ae42128235077624741e246d78c1604fc35c85d30dae09b465846d78a3a174c09f86b915fa05941ddc60b027e178c2d988b119a200a402183f507e601c42da85c10be617a426f80a70146199400d81eb017e0a2c1538c2f04b20eec16d834c8a3b0fcc26f83f50be2178462f8119027e0bb6153860b0d72174c011842700c616cc11a894b1162234438789310dae0fa208cc13f0d72046401482ed0c12147413682e103fa30d402183f5187a024c2e0821b0e6607c405f86d88a3b147409f82ed15fa178c30485cf0d720a9c649851d027e046401482ed19a22bf42f185cf0d7230d45948043165a0fd41f98c3d0126108c2178435040616f42df85c10be6139439982331836241c1cf83810f0e247432f879885db046409f86b90ba60bb41368c5f0c1632c657e85e3195b0c0c0a689308db3366c12b42ed886e2ca208cc6d9023204fc35c851d15fa178c656414985da0522656c5cf0856008c26a8907195323441f44c93988a320e2d9895090ab008c42a46d994f204fc15380c50232317c2f181ff0c12173c35c842b0046241c2d988d1123a22c41f486270db2095208cc041027e1ae42e98afd02320314153817d18bd31ee0fc81f482331ae41538c7b18be178c031894b18d21c3c389873b0e7a1f0435182fb023131ee64388b11b4204cc62f4c7584620262522c5b5148931965a086789803109455847358b9e1cd2596cc3517f12cae3f18b2a8203137c08047358f161cd2594cc350741292e33f884492db1354083491f9b7e321a44bc09b012d21764518dc3190d1f262f58c0082b3051c0ac85428ee308bc0f546df8e7a247a09fc13f049a1b7c21585d119461b0c14487df188218240ff8cbb123a0fd431385b50f121bd23a1c2010f22173c011842b09aa189c39fc7d907d11b7e57e8c5f0bc61adc09f824d03fe182402085cf0e7e314436f898a8e7f178c1118a4a8cab19fc59644d18f421bd209fc13f097e182c126804115fa328c14486c30fbe0b6c41c829d0bb61bd40af879f0f421cec0fd87c303ea228c4678c810e1912fe2ed89b90c1a09da20bc08900b10ffe64d81ac836f19fc349873d0f1a1f141d8896d0e1904fe57e86b70ba61dc4126804103f604fc26a874118be178c3058235114224f445186e10db6064618781f4827f1dc412681fb00822bf435b85d30046328c62f85e30c16018c11a88971142252c43288d1114607d40f982db05c60b9410f822107ea0fcc2df84df0fbe099c134829d036e1c3c38987430e7e1cf43e48655165212fc21383ff00ba0fa420b885d027e13440c844bf897e2ccc09c80b08ee331942e98afd09c21adc62f85e300c6252c6548d45053a1f2c3b84c6599023192633c8c306f9319653c8c5d0ba629e435b8c5f185e262c628c5bf07e9311e2e7878b0d021882622c4e11951310616d80411b0d30ee6e2870a987305a41d9837a986f05a41d98376985f29244784c298bb61d4c613c7a10e6d30963ab815e98471d24372442d8bd6308a210c42d0841308e3068c3098431e442158c1f8c122ac4694894e983307bc4cc821b1381304e011842718fa129a600c7e30c1a1a5445b4bef8bd61f8c3068be78462) (q (ReplayFast.packedGroup 6 0x94017827303f20c8c03b842316721adc57e4d5990e61d7c36b47eb884e1fac62746d795fa0fcc62e86b70dad31f661c817119de04fc26e85d3004a00bc213813b03f60fa40208c7c9a8300bc09f813b00420104213805c94ef30d453b4d3783fa287e16f8041143d32f643b80dc9927313c16f81fb125f32ec4974c658cfe1a1c632431586560c5412b4c39827e0304017813704e6317c57e8c5d0d6e00942e980d90afa21ca589c0c112620a9c45985f7198234da3f8c6070f8e324a3f5c2cf07d114d61118ad7172e08f41194451808234aa210c53b0fd90526308804b084101be3f885350fd500be65e802f18be2bf41fa83f318ba16d426f806f08a205246b18599016213042118d60829311441fa85b515fa31740178c5f02920fca228c06f07e6137c1fa85b515fa31740178c5f197a2c4c6308b310112356467f40898b7a16d4211842708a101be1f984df07ea16d457e8c5d18be32f40178089187235046b18c351aba1f2c09f8d59084613042b9806f0b25358e26f84251ac335646aec7a519fd356609f84dd1ab9350662f8d4101130fcc26f83f50b7a16d457e8c5d18be32f4017813f187231846a9808902ca19142118d60811304fc6308d530b7a16d401281351ac61a8c3058223008218fc6ac81f90111358e26f84271ac333fc6aec13f004a174c35b83e911a21d7c4784c3987e6137c57e802f18be1f2c0b482a90012088c67388c5187132f665e8afc86b30d641bc4d41885604fc012802f026a17021acc3590cb10a3614686ee9a73158c3f74ced802e13da47dc6bb05ce182447d895c997b00bc15186bb18ba04fc0618c5f07e61f2c26f871312963314631c2e712b931662d3862298671f143a2870c9847173c3c58c22974f1d7c4764a1f8c1207d24b8c2d507ad257635d82a304b1243e26c80de914b229412c48bf8bfa1ac20dec7c70d0206f244bc7331013063c0c5809b11111cce449889510ee25c4345c6490f122092181c6b904de0c0c43080d88b83181c111804103fe027a2ceccbd00b913363b18520883f153c2ce43c58eba1482176c1f90d390aae35e88be8287050c4044121808207fc09041bd844634e20a4c2a909be1f2c34080d1125a233c47887110e12243c35d8982821f059c04c40d18446182c602406f8e820aaa036c17119dd00be037802f0086043c17d813f18be2bf41fa83f318ba16fc2e085e90292024c04a817707320e7c1128381004a174406881bd1aa60bb41e2801100da099c1a886bb054e09a40e343c58036133427685930a2e211a176c353069e0b2c43989070d6e1aec14141bd8ba2182409f87890f4a1adc4838a1f127a164c3a08c6281a31a0c35680d1108a34446a9850f07fa2e9a0a4c3f515fa317462f802f00de182408782fb027e30d434180250ba210940688d5307d223442dd890712421adc35d862305060ba40fc834e81a3174430487890f4a30cc35b83c4815710dc351864280df00bc0b2810f18c2010c17d813f07ea0fcc2da85bd0b7e17043228149087210c40558093012a05dc0ba83810a860d4c266806f0e6502ae033806900360d4c26680d0805f00bc21585d118b205c409f8021021e317c1fa8607008207fc6768d5307d2234446d8cbb10de07cc44b8058805f043c62c8b31021e2574305804118c231640b8813f00420bec21382ed001e34bc10d809b0156105c01781f9037a0d5c1a7813105b6015c65e81f685db109c09f80c107ea16f40878c610b7e0fcc26f8d530b8216d457e8c5d12ba010462c802105f61a2c098841f01360bb40fc805910ca21a465d88770b760fa45f68c8a85db0d4c17482ed173f0a9c0a2441f884e31640b8810f05f6024c20f81ad009610f42cb83fd173d1a2e21380c112ba182c0208c6102e20bec345809701363502345c427008205c4010821b0d16024c025841f087a19140fc809e883f14a429584ed083d1a2e10d80c10082008404d807f082e015c00d81f910d21334068834f10ee1a2a676c5d10f121e9431384dd0e7d31666ae842b0ba204fc09a802115fa0fd462e85b50b7e01040ff805d10ca21b4483892518b21adc35d878919d9357e35d82349abb01040878c61027e04d401083f51aa6349c43488771ab7030406d4d27826a00846ac8d270d4535662de85b50c7a18fc2118d5783f201726a9c5bf0b6a135c26e8344966316640588b309aa321e40fc886b00a9105e020841681a30ba417580d09a8300846a080569a9f16ec4908828801f003c04c4d2385660ba46914bff804a13745ff4d4d81b209a40af4d4b843608c43e18c929a8b0ba41418d438d861f7a6a0c0db1a7b21dc4344d3b8d0e20a269cc1ff1a6301040754d2f801e024a695c0211a4f109c30b4d2589ae140a691ccc704cd34861598d1f85d2331c1304d078d760a9c1dd47098e7a1adc3844cff85061b0c37a4cfd88461d4267dc5db192133de2ed879f1a2d192632480d899eb174c2d94c9785d20a0c13042ab9a8a13644a988f50a09043e09f8c5f15fa178c3e18b130d02043c0b88cef004201040ff80eb0436025c04d80b10852016443689251051043e62f8b130d020fd430583f309be16fc57e87c30bc604fc67a82e919ee0a0c3ef8261002a0a741558c9719f60e64087809499f7098415587df002a33e6049810f8146043a64bc021008204d40ff80eb0436) (ReplayFast.packedGroup 6 0x2e4407c400d801a229a191c0c1121d0c1e134826f05d20d32056c0ad18bd03fe134887c815b00bc183813f01fe04ec09b80a5008602b2183c02f027e03fc09d830681ff03fc62f43098436214a0c3c025018231ba0b0c5bb12ed03fe07f804302c2061c61a80ac850f179c3f840ad815a00bc57e87cb0552024c0fe82df1332088c0b38ca118cd061e0b080ff0086061c05684250126059c0568683005e07f4111830915f9061e0b080ff005e02941d781870b6a0fd20b0c0ff02c20a1c21280ac850f03fc1f98161986a010c0568323005e04fc57e83f5187a31a42df8093044a05c40ba838107321304133826100220a1c1098160898309ac35d8b1282c330d4596869d0aa605821f9c0ad0c0e03fc0218323005e04fc34185d10982188c48e8921124a355465d8877112a0fd41f985b509be130c04a80930436243400381f289870094060809b014a356c06c86470202135c13486c30ec1130636b80ac81ff03fc62f437384d60b741924345818209ac3be40ff815a181c2158041027e030407f802f015a08040108323175e017416d82e115fa219443486c318d2355465d887703e6086c46b43098c0e1f2c60282a9125624d445588c90c4a0dec184837c862f1aec498415d8136027466a40ff815a10a40178201027e00843048041175e0174434886d10ee249462f86830c4a0c3c4a340ad98be03fc191802f027e22440568131027604dc0218c35086e2cc426180730cfe34bc305809502ce05c410d83b10f8e09941ac40ad912203fc017860b015a088c16f815d186a10dc261867f0d460ec43e38359031f059c0b48cee82bb088c09f802103f6010462784d1114e108c43680550136130c33f86a30f8e03aa056c0ad02e233bc07f80ad016205c404b821b027e0094598860b112200bc0fd804103e6229c650886d1256017457e84230f8631ac26140ad81fe00bc0ae83b70d4629dc020802f03f605741db813f0c1603fc1918afd07ea17cc2f4817d062e31a4056415d827e030407f83230bb605740218c35086e009426184c10cfe1a8c2b98323027e2bf41fa87c30b7e024c39981670315057609f802f0646176c060860b004207ec02085450d860d1416d815d01fe2bf41fa85f30bd231a405683170f86063a1a2c1f5114632ec43b88bb0c921e241944317827e2ccc3d08c791a7a349a0c7c18f062e30f400a8267070e0e74514431787120e7c514418f8126025c00a826707360e1451440ad8d860104010809b015a02cc02a8c8d10ca355465d81f503e60b6c10d8b3881ff03fc62f4101826e259a07fc18f0d42088c021813f004a0c8c2ed802f10121b0c07f83af076202943d08345062e04044394317805e0ec409f80c106460dcc18b80de868b135c1a243738f421b0c2ed859d027d040601782df0c1604fc0608d55197607dc0498afd07e6001c0b382a9020103fe0c7802f05be182c350813f06e604dc05288091122088c0218323012a024c0b3889301fe09f401782df0c16224457e83f50be61f2c1548233057e0d6411c8b11091a276207fc7a10bb630a439b87cb05521d8c27080fe86e70c8c2ed818f0d42061c0218889031e00bc16f860b064620243618891044604fc01285db11261e841b9859c91271f1c3428358912317841fa437390e604ac1b982a915f9202601782dd166a2bf20c3c13f0182010c0128323005e026c0528169030e224c43b86471ab6036457e86c309ae09a444b87618ec6057a350c18f027e00940178427027613422cec0c10c911346627804103f616721f5c87301b1063e017813f0c1624bc617818f060f04dc036418f8c1624bc617806d031e182c4978c2f00860c8c361813f018200942ed802f076e1e84268864910e6355465d830707d60fd41f985f30bd2137c48680070d4207da183c02f027e010c191830707d60fd41f985f30bd2137c486800703e61a8610d8095014e028c64643eb864609f409f804319f1063e305892f185e00bc09f806d026e2024134813f0182009406c88751122182c4978c2f00860c8c3618c39031e059c0c581870136122c23c809507122dca0c7c0430126026404d80a7014608ac0c78c8d0ae615dc2bd86a10ec221341c583ea987304fc06080250646176c3d0889715f92026305892f185e010c191802f027e01b409b86c30bb613442bd8c3910ea22444044c39818200946ad84d702be225c3ab44d18d86176c26848978d0a15ec3e18896985f0c8c361813f018200940178427027607ec020805d10ca21a46aa8cbb10ee07cc0fa83f304360b6c26f88d791ae2ce63ef8261002a0a7404c8a8782ce0022497c13f004a00bc170892f10ca21cc323817119de00bc0fd8d40925f00bc09f826b018236fc12b86bb15f91516170826b027607ec497872a8647317c61c802f027e09cc2a2802509ba2a1c19185cf15fa317435b8c6919de30bc0b84a878b9e10ac1008a8707d1251e06080d88daf07f401745958d0631922a2cc39027e00bc139832301622cc43c680250ba6137436b8437018213042ca87490a8a1b92433c861128d1b5e61c8323005e2cc409f8c5f0276137405882730dae0ec464947eb90ce038236bc13b02e207ec04b821b0c1601040f98cbd11450c8e62f8c7d027e13742e98025005e09cc3f580c11ab2038419189991146233c36b4323826230e4052813f09ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176a3dec68517c21ef457244b985ce0a0a1ecc2d507b1003630586a10082003224fc4af093e02b2254c4b9095202b219fc33f06621f7a633c7850fdd3196134827304de347a62cc77b0fdd2f0628d8b7388ae02b2547c5db0a862444307863c920b176c0af48fd87f602b2457c54b0881215635e87570de120be0b889048fd70084060827302761fac64447f5861a041a37ec5970db511561368c8886ef0a8c3e2837712b9011e21784550c2a011a0d1c391034601d225dc6b70dbd0c36012830c895712ec255813e8dc709a447e8caa8d9f008c1f28c5b0ba612fa30dc9b907e311741f8430d8ba60c3217fc29d05fd165e3c4878b0f1a1a5421b861a8b27031442a458d8eae1b3a1d7c93d0dc5097e150825e800b00145984307916217442d94255804a137437e41cb937216dc33a40dd84d20c5a002c3af0b26165c2e980dd000a20b44328119049a09b45c8860b09a1046604e84270046010409c805681131adc35c84e7039500160448005115d022641780dd075e09542c985970b1a15cc044882d05f6182c48e88e311a221942e98b910d6e178c2d988b1060e0fec1ed811918ce31843fa809d0082016468c849703f22a3a3facb9119a209340b28585818a341a183c3e5094e108c2128306811303741d785d304aa164c2238585015a2e442df83fb13161fd44168c6111a202241f2482f81ba0ebc2c98b73000a20ba5b9c0dd075e164c41788af8006008c45749db8d720ba2457c0dd075e09542c988af0bc62e42457ccd105f6174c305882d123a2e4412686b70b66228445888a31a0e07e446a84250d06188a417c5d3105a234437e83e90846109c183c0430ca503761d785d304aa164c2cb84dd004a20bc21286830c0e1bf446d85bb10c2248406e862305f607e4183482f875e09542c9859708a31144416887288a3009426e80dd05f620b4432845102ca0c1e06082cb060e037a416cb910ce7174c33940dd84e604dc06e46fd8ba210941f443af8ec6164c2c68b91105e02b423083af0bc62cd41f78789105a1e8462585d1084a1a0c303843b123a2f045e386fd046920be3b183fb00be143441783f9111b1e8459a483f907e1aec15384d10bee09a4457483f8b721ad435e86c3054e13442fb8269111920be2c98763105e05862e886070b6a16fc59a85f102be1e241348c4b09a224840b08288905f164c21286830ec615cc2c2882f092116162238585015920be21285d10c0e1a0c47388e50b7622ac4bb862303fa20f21d7c3af0b0b017c28683f8875f14441fb42558b0a1d8c2c9859704aa111c59880ad172214343e588f9166a1e9441687a1105e20fc1d78683172d124e28d80ac879f1e94599425584aa0fec62f8593079e10942e8825507f6165c2c685730d06181c5c887cb09262d9409f893312561de44558b730c46026c04e81f90052010c230843b00e9124e21285d1004a124c1f487cb16ca24b44958ce71156312c3c48d5307ee05a415485f389be0022249c8d1055e31921e7c25507f616143b185970bb61e8462f83cf166a324435e86c307ee137c2f943cf8dee3244134829505121af41d782dd13b60a840b487cb06ef3314461837684ab16143b185930b2e15cc12a8c590bb61e8437b8c9104d20a54144828f0d6a1af435f83af05460b7412988b111be342c2498c9f1932081c1e782f90a362d4262cc5930ae61094637859311c60abc5c88c59166109562c2876318ea176c3d08b3118fa324437b86b50d8609a406182a304aa22c446f8c9e98fb161463a87a10bb61d8c49b4c758b2615cc212897711722394637c4910d062cc22c2c51b0b0a317a249c09d084e124a2c2cc390b09319e341860718ce010c2128497013631ae01485cf0c3e188c3c881f919a201c2633c09d16e531965c88c598f962d9218dc26d0636038a61cc51b185f111c0564c298d7209bc06182568b0b16145c84c1f8c7a191433f81f9044634c25c8c4e712c92dce3418425092d09ee651827b0fbd160e1fd85d3094e160c44f4b398ba6129a59ac5b51a2d2cce14186c30de12cc662f850d13092c4e26b80251b9a0f8a588c6f50c5e17223dfc1670f7e05c2547c67f0c851bfe0d886fe94ef07fc2148bae888b09a418b8288887f1114296843e94531f7c0e082bf0719276601e811692cf140442583e2874b0104305895902660e941d482db043607da498c6b9018a24c24a7ccc5190d0a460f5820b052206fa4a3c429183d24c6150834090af135442b8d46925f135442b89929237107c0ca44138826147a3a6c2a10e99243e6cf8316921b174c3c888ff1561089e34b860d0bd61f8c11348d98e761bdc0af87a50e8a1af246bc4df130922d6306867f01a1225e09881371169224e35c8c8491230ebc05245f38f96178c2f9488989be13844b2487d8fc61f9c276485f802a31d2429c5cf1236217c071480985661cc2387c2a70d761c3a089cc350125044608881e502251df609880dc8d1f181c46c45378f821a3c29b8a8e85930b240af47618c1a22da39bc5bb1b860f9c2d58c868daf316c4688cbb0d7a010430486a103ea0a5416d8b2b19461f7a350c701129d191e353824a8be7030c17382a30d76333c4ae43038186009418145e782ca11ca2cec42300ed0bce66382f28a8b0a0c1a844d18bc61aec65644c184d209cc6a143f398b2196a07cc0c101b2) (ReplayFast.packedGroup 6 0x142c37186db102a25f21edc8d1127a31cc37e431980be29d43a4888909aa141c48f88ec860717ac0d1860d020a040c08381b1131a261415e830305720a844c8805f14ea0c643a4871b13350c0e2f587e3044e1bfc348876100be11744d489a715261d6c2ba8807134a06ac4d042bd87f604fc1fe845c8537031468d41a38c1a041408185db053617ac35e82bd04ee17240d882b903450af614d84f71072041c14d88890d7a17ac306810502060af439887550dfe089c4ad82a106050af641c87e305420af44ca4319916e256c2ff86fe857b1af43ee871b132e0a9214dc105020e138462b84bf018a0c640d8801705360af4173895d060622cc0a6813f198225543df8c3301261a4c3d080b1082606a40d3884c8633176c30689b90632172415d82bd03821b044c284ed10fa118c33e431998ae13842ed860d1372172436086bf0632118c02f845d09da0ff458d43199372138409f8319130a13b42b48cb312821f143a28b4d166e15a43f6431989c21834521874512822cdc276887d0abe22dc59f85750d290a6e25f89b918ae041408381b1057a0a6c181813f1282290a181c05f08ba0ff44c8429b93361d145a08693193623720d1c5db13721f8c27b82270dfe1a443aa876100be180a0cbc0430462065623380948217108c21b83fd003e0f8a031c0250ab500160028b31178211ac02181971722124c22385610606163c05283db0d4a24ac65080630bce06540fc82071332182c0b88091043607c4170898d08c2042c27a801b019e0324547860f0d6217a41fb410b832e11ac18180a507b6018c2f38b31032a182c0028bc11722124c22386a5125632840fc804300be26640b88091043607c417086c30aba081c106810b0022099c14d8511191d06560ca806387b6018c318863b03461052031c3dd1782124c2b08b3107b611ac21880051722111c35282af12d224ac181858f032e017c3e186850ae611cc3c4879f0f3618bc3f48bb717ea2aac1ef83f707de018c27f882502820c6451c40638d76178c03143f7832e0f6c2ed80051662124c02f8b910f86178c1fb827709be1aec06282a705c2334a239c19707b6176c249805f0c7e16f42e183f70a1e33ea20ac19707b6176c23580051662124c181810b014a111c5c88043178207e40b2820d040e182c326892b194226640b88091043608ac0f881eb05c21da21eecbc116620f6c2358303000a2e443e180430c6a18b40d186b1082a07440ef823d02e201bc1548223057e2ae20d1c19707b6176c0028b310926017c5c887c30bc617a43b383f704ee1bdc26f86bb054e09a44878712832b065c2358303014a01dc0a084930ac2163c230868d0086068c00883db032a244427184ce832b0c0c23580a500ee065402183db032e2f0459880050c8633ec3b3841487b711ac18180a50b1e00145988493088e2e445e086850c0e10942e883ab12561184455843b1896188c3c781f908e50c0e0028b31092615845c887c317821a1418185a10a960f6c354842517950f6e00284930ac22f042d0854b0a9e14b4295852f16622e44181805f088e1f0c23580430d0a15cc305864d12661de447583db145e0f7424c48eb892e28cc1eec09b0f4e01dc09b816487b72cc40028bc10d0a2e443e181970926017c18185610b42152c2c3844708d6182c326892b0a9a178c1ee83db0902333450086b5014e33ec3b386b08b0f2edc5fa83db1795146e2df88f88a1b2cd447c44a58f021e6c67d43038ac61fa429785a0832f2f045988005032e137c28680ad088e2e442f187c30e12254446f86a4832f2e440028b3117821a142b981970f1a2b943398968832f11ac2b9800516622f043428b91032e0c0c26e85d30d6e1cf43e185e3113e0a9c524870a8607174c35b873d0f86178c25287890f1a1e2c0b28673127a25a4370882704d20eb41d98357069e04c466882e90c160c0a252c6b70e7a2b9425286da832f00145988bc10d0a2e4444d85d30d6e1f0c23580430b1e161c0528493088e017c23083f70a3616d42de819709ba009418683e90902108c50787e90ef6095431e489b8ce623420cbc0a50ba6010c3e880290296093421d8071054e065c0b2451b87ee17a420a854702e114662ff86b088d72f0428d80ad1136109c2b08447166200143428b9108c2178c3e1846b0a1e138c28c8bcb178e1fa439e852f0a821dec5478bc90bf61e3c59945198a3602b423583ef09c6137c59880051782109c3548b31000a2e443e185e30a3602b42b084470a32086c5e086850ae6182c111864d125a24cc46787790e12125c2ed809b013a163c0b8809111d6200a235c51b015a11845c88bc11136109c2b084470a322cc400286850ae60fdc2da85bd0bd21a94499892b055e1de465088ab12d2125c04e858f08d61aa435882430c16088c3228c3902e21e24380841515ca01243cd84fe88d71f0c213868517961fa43bd882908d6067a637c03b0129318e0618c6295cb1f0c39e881e8a330104598860b15ca07cc0fd81ff03f200145e086851722178c3e18659125a24cc49585bb0ef2146461cc05f088e2cc45c885e3000a2f043428573084e125c04e858f1a3230e42e986b700c530e62ed879f0c8a16f42e183f70a1e324228ccbc1015a0fec2868519094e0fe42e98cf695cb093c49a8c39166200145e0864d17211ece32086430f66)) (q (ReplayFast.packedGroup 6 0x40c083896508ce317c209895f01da0b9c07787d30e5a1a1c68e8b0a81df01fc007846701da0b9c00b8c5f020e04140818d1d01dd03b63f18171046227840d383a681cf0fec2118ce4802f03b4007801706d6031403f81a3020a041c058845d027e039c4f083fb0542261426f830304a209a407784b10fa2032c59540ef854217ac33c822f057228945878b0b100a201c07740ed80fe005c35e800f06d617ac08281030fa61f8c15082e708ba04fc4c284050e5a1c6c4c78b0d01da2c2c40c881701df2c140d58b0881db1a7c3358663038a17242ef81ea802f068c2e7800f00fe17ac0828103020e1824077867f0d361a7c66586ff0f161ddc13d83a90fc603b41df82b707461cc410d822d0b72048400b42b7877e182415b81eb0ca20dbc090427b998e32fc15a827a81df003c03f81a3020e0c3c1d783a9195632fc48a80ef0f221f4c38e87490f6e2dba077c30f075e03bc007807f195632fc14282b500fe068c0828103020e02c422e867905f20f6a1d7c00f00fe0ea46518cc70fbd0ea60d181070d7224c464387d11162317c2118485154d0c3e0d1800f00fe041c3f1891301da332418783bf0d7203142e783a903f20d341a982690f12095c6df84d5075d0ea61df86b9018a18241d488a31b86096414e8522875307c41b7c21b105d03b603f800f12261ae406281a30c1209b41708257116236841d4845d13c1003e23380ed13c20dbc0d1800f01da01fc304813f0fc6040c08381a9034e0ea465d891d0ba210942088ab1130218043c4884687531a84052436f8346003c076807f020e032c05b89e0802f19940f5400f81da0efc03f87e30bd6068c0b882310752261462f84670df213a439387210132278442f800f0cf2291400b804b015e02c40d485ff09fa1acc3d5884681db0b6c03f81a301da0bfc24180c506de1ae412c88b31982261423384df0012059c4988cee86df041c03f80ed090617ac0d1810502061af414a82bd0926317c23384130822075c15c873116560dbc0b78c1c8927041c03f80ed09060af414a81a308ba235c06282ff05b60c0c12c85b1092622140048167165633ba249ccc9090a368462d8029016e010c596855d1879120e0d18c5f049a0fec23543dd85a2104217cc6190196052c5fc40ed80fe0bdc0d180ed020d0bde17b854105f103b6233824d019704fc1fd81fd0c121d0c36b407f8346041c03f80ed07ba032c239c24d08d7316c1678c40889f2f0c276853b0a7a0bf21efc2db1b6a0ba21eec07f020e032c076836b0d6e041c3a0807f09c2068c26a850711e623bc24288bd18b6351c39a80b70846166422e8ccb09890dae65186c305121f7a076c07f020e13840d180c50d760a9c22e813f07f60c0c0768258860722c445984851982316c00480b7025b059c51040ed80fe1174073c0b105ce278203fcc5f020e13840d183fb00fe1d142ba850911da23cc477875f1b7e121407383ef0606031435d82a704b21c343e0830e80ff041c0d1807f12a2252c2428cc501ce03b406286bb054e09641738b41061d03b61fd830281cf22f46628269088a0c5c2e787410d6e32ac3c886dc80ff0fec08384e103460f7c2e787410d6e11ac03f826901ce03b4077812d19561e4436e8943128a216c47a85090c1207f455884830c4104b635b81070e8213840d182a70e1e0c5c62988490b5a22c445980071b4233043df836b1afa307203fc10707be11ac35b874109c20fec03f82a718a604b4476896d0a0d04b60628d551b7e0dac12c407f820e0f7c235805f1372040c651807f089e04b43ef838d07b9113e6518263025b170c5f3407f9946041c1ef846b0e82017c4dc84e108260aa40968b27166e098c2e184cb116e19f427686990abe113c59f85c708f201fc4f1412d9946041c1ef846b00be26e408282bf03ae07042278c770cfa170c30987df025a0bf43c943df80be041c0d1810502060f7c5a084cf08e620e415f81d7082111ce62b810709c2068c06286bb08e6096424988b2899f315c08384e1088a0a2445980c50d76124e66087bf099d0f7e0838103020a124c1ef44cf868233ba239c2db05ba11ca1efcca3051220e43618a2907bd124e62b810709c2068c35d8493088a0a5445888b31b4233043df8c1d093318243804493818a017c0d18103020e0f7c249825911663304004816719de0d04118449385b611cc16e830e88e733241e683f78f4a0d421efc05f07bb19e434c8410861f0b6c187436b85b600241b5830f84620b8441743039946316c014887a83470f7408381a306060c3c1ef88ed11e6355424283f688d71f045a082a918a510562cd852b09d90fde27084670f7e264c67743ef89c20aa461943df89c21d0426a850687bb041c0d1830307fa0c3a18ccb4118550c3e18780cb87f61174065430f89aa1a5427086b70e82183428388ed11e623bc65d875f090a22f44dc845d0ec219dc3e0821b0ba60f9c6298d050db6000c661831f061e07ba181c107057a040c083830308ce1f8c2f5860d027e1f2468e88b686070c0c2f5860d020a040c0838c5f00be0c6435a85c905a2177420886950cee08bc1edc22903d50c662f5860d0206041c02f8319116e347434a4319820e068c02f8a750e920c0c2f5860d02061f0418c8ca3085a331c2e984d50bae104434a867704360f6c095824d18e622e424288ef1286) (ReplayFast.packedGroup 6 0x21c042811b088e181c48e82af046a34d43e0806505f603941d389db0f4901960258013015a0204212808d044604f408d8447123a0abc69a81fd00d620b45c8846508c21d8c3d187950d761bec064843b131a2a84032801a80d724744168b910ec61bec556806b179904f6009811b015a111c48e82af1a6a1f044928895124221dc05280a7000a1e2407282fb0f221d8c4218b910d5a1aec2fc824d026e130a044c04b014e004c2e8808d044602b4212811b088e1a0c30386230c3e07e40fe878905f603943e087d716ca24b404488a081cb00144238d110ed61ab2044c2fb01121aec14182e9069d023600980ad0096109404d811b088e1a0c303817701ca24b4499892b0ba202943bc88ab092e188c30f857b03fa1e244508b910d6e1aec045c7631665012e00980ad0116086c0468425002602b42308b910d06181c22380e50ba205dc49588ab0c3e1e2431181fd03f224d4464892d023604f447488a100221ad435d8d4505061f2c15b897d0ec60eb41d9804a82ef004c05684470d06181c32d811b98ba2e42072c60703fe01040f98cbb049e247449a83f28117022c048842502361a0c30385d11052188c0fc81fd0ba2004c056856f0116111c00286831722118407288d1027a0074008802907ca09540c18077087614bc0cc817702e106663e582230fe6275c2458af0830700a4008801d02ce053c0bb80d10f96088c13282a9078505de2f185d10c0e35142fd8763107d04f6038869d02b610ea08dc08b012224745c880e58ba235541578167002602b422386070bc62d9411a87050e0e002202dc1ff0852181c48e8925055e32ec43683ab16ca327c0fa87c105b60e9c17d805b1935022e02181ff0852004c056808b007e111c00286830c0e008c414891d124a0abc65d886d03e6016402e82231722027409883ab07fd004e341811b00be04f42dd892101ca004c09e85bb1242312c3c486070ba21094341862311a20abc5c885e3041e086c19b8c051a9607f40b6413d80260fec62d83a881cb025441480428097181c0a78cd9172209a42688282802705dc02f811b00260c3c19b8243012a010c025842902ba07fc1118a6914d622bc23c8a6c802705dc02f8683002611e41e08bd28027017c08d868301ca2f5c09e84291776004c457841d012504f602f811b1442109400940e582ee017c08d868308e204f45e289b3039e08540218095033200f44ec82d5171a060c0728a36833305dc09e84710d062f140e7820f02e605c42098c0703322e3410b846d101e1abc62c8c08842f1a0c5e283fb171a0ec4426878907b61f64625421582ee04f42388683087e2f120e7c05f02361a0c5108093012e027402581ff08822aa42a98237042a06b410b81cf04660efa09ec17708e2017c08d83fb0c0e004c5108093012e00fc10d81ff197207ca009c177041e017c08d83fb0d06181c2b2891b0ba20ebc021809504360ee42a5813d087605c420d83db11a216ec1578921180a188c35e81f900e2004c01b83dc87b717444bb801f07c90ee603b807303f231b43ec8622875f17443418607087e316c51885bb009e2a220bbc11b0d060ebc0bb84251406017c1ed80930aca0ee44fc43db8086012c21488af13f105de02f811b061e0cdc1218097012a010c21483db03fe05c40bb89c5027a271a1d7c05f02361a0c1fc8043012a0cdc1d743f98aee017c08d8683075e0cdc1ed8cd4875f27ec1d789fc87b7046c1878337048607fc11189be878313ec2098bdc877304f40cd43af88f213ec2098a0a866f08f4187420f87f60cdc49085bb18b625dc523820e866f109408d83fb0d06181c6258337008631ac012897711a2236c45c886111de19cc1d1c3fb12ca2e4426f83230daa04ba19bc68310510b16021809482db00143b183368237046c211809b07f61a0c16280a502da24b449985bb0ef2126c2bb83a882db0e8c11182c5014a046c0b686830c0e301437c8b9102d204f42bb8a5d01062baa1d1c2c50746239c2dd83af014a00ec08f43af87f60ea64bb820e87470b14052811b084605b404d83fb0d06181c24d85730aee15ec10785d112ee23442dd882d12421d8c62586230f1207f419bc2fb10990b1621f811a82db09241874161888e026208dc68302c210a408d824104920dba0b0c3fb0c0e029c052830f0ba2017c0b685770af62e442f1820f12ee234411a86b70ec614540b083f8841f2e4412682a7018a083a0b6c683084a00ec5e28005023f10440f381168237026c303842903fe046c10d8023082d046e214830f0d0600ec05e81ff153e017c5dd844b15ba0e8c0b88a59043e085c10a83bf03722dfc58082c5077223341e0816d023e046c5af833714610e8e341822315b90e46396896486df07fc54f413d827a0012187c5ff0d590c0e2ed828310550be621385d10d06181c1008622856f20ec378429b8ad21fb438d422d845a27c44f9881113e908b6116881d102a2832116ca031026281a0d5ca09103a283a0d3c52f0a620c020d1c29506ad041603884b30721040e1fd802318b612fc077c5d3187d03b62f586931299005e2ff8676801f003c076836b0346328c03f8cc70fbe32ac3c885cf002e251c12640ed801e01fc0d180ef0d721824233898501da137c173829b190e24c400388b10052052c02180a500e2368463d40ef80fe1af400b800f0346))) (q (q (ReplayFast.packedGroup 6 0x6660d5809b0d4e06620b7c437042d023e0e782050d4e011411187c7065a06ac04d824b02de2e5c40b881117362e743cf82f907f2023c1d343f994ae060408384dd171505be02287c70d4e078c0ef83b3103a20543578b6d182e0d7c1ad82e70f5e1bcc3cf8a6116921dbc0b9808f02de1c5c3908149096d0cb602286a7039e081419683c380de1be2196c06f01ea1fbc189852f0a7614fc3c0877b06a60cb41d9881d102a332426e8bf2865b0cb45aa82e71a2613745c4432d902e20445cc81ed8e3625920e7c6a7008a1f1c1d882df034608ec11b81cf16b22d5453d881103f62d5c21b80a90ef6116c3f741cf87621f1c5e18c67172e00d440881fb173a072e21b877f024a01da0d1c2df0762088c3e38ad7157601965e18c66808b078c0f081df03a2183434b8229008a02cc22e89c10cf219dc04b85b5041e1fb43c2877b0c7e18f4105823f093e0ec416f8b5516a620445ab404584521a5c30681e303c2077c02282050626019412283c90af601840e581a30eee2814603848d08222eca0d1c697045201141028065048a0f240e580610af6183418981e303be073c0d18a04839f1a5c1148045040a019412283c9039601842bd860d0626078c0ef809d0086073c246847b17221dbc5d9805f17b1073e12281e303be2bac55489b3180e07b43b78b690bd60cb4197867516061bb403887150e3a2f4401441cb80c215ec30683130e7a17ac33b81cf013a072c5758aa903da2da4198832d18121b5458141cb8c1a0c4c39e880b091a072c02f8bb483970cc41a181cb00ee0b9c31c842c839f280c4e389d1101607b4503833113d101963068045040a1a5c1898229049602bc2bd83b300c201940e78b8f0e7a17ac33b808502d229420e7c1e303be068e3b78b9080cb078c0ef87490eee2e3a030c0050b4a14a42d1404584521a5c1d88417008a068c0fd8061048218ec0c1822d00ca2e3423c83f8830700141e0846908c619e2032c22d091e0f0a022c41704521a5c1e9823f048a10740328183008a07ec4e38575102e12244e5851f138501160c182df039e0114244847713ca017c4f3418385be27244f581fb00890196122823f05be08a434b818308f2123c245806503f601145b1805f16b90196552805f00c9060e114841707a6091420e823f0d2e060c0fd8aa9091a11ec20d441d833a0f042318096883708a434b818303f62a5c02f8aa2882f0ec411486970c1a105c11f86410b6a119c33b441784521a5c0d181fb00c2090410389f313da11bc23389ee840f081c5bf847108ce2e12103c48d090e11ec5b8805f16f5068e10381a287ff0b7c1d881e303c20ffc1ed8005078210441fe8bc316a10ffe23c848f07f3122c5c283f380be2de21edcb8d0787123423d8b7700be2e0a1e0ccf100090bf6321877f05fa14c43d943af89aa2fda1d5c46900090ea64dc88b6874f147c263436d880629e219dc5710fd90cde05d83c904950c763c180048627176c400430f973608e457c425b83c6077c3b7873d04b50be60f181df0e921ddc12dcc15181e2be440e8239173506ae12d823b047208f40d589f684b72bc44eb8249048a2bd440e8ad684ab078c0ef87770e92284411d8af8842f190c19d8076842b1e1469c420f8ae215bc33c418383060f4c0d1c0a70495060e16f80b5041e060c0e78aeb16d2088c1b681a302522972107c0b503d310dc0ccc4c900be13120c1c0b5030606640e7c68505be072c022c1a3008a04a404841cb93d211ec2468b6100be2d6a0d1c60d05fa1dfc3c281cb0c7d066616f8aa9167a2da417b825b16060c7c18e8c09146e1dfc0a082fc83071a1c0fe8aa882ef166c002413d8c2a14e4299898508be13b4396867c81cb08ac0e2408d8aea2ec2044c1e90cf50206274896480d709a415b40659532122c4e4404b83b6084a009c08100261094032844700961a0c30385d107fa01ac52388b90b7623944908491092a312c31185770f22022404687d11992013c51540898096019422384250d060ff40358a47117223942488577011216ec4908c4b0f220f3430385d10c4607e43c488db10c2009409e835704d20c8a035c04b07fa174400984250112019422386830c0e039426b806b11a222e42dd8dbf11ca248424884951896188c2bb809b0f1207e409e8a2d18a20f341a98357035a0b6c134828302e2030c365413d827a109402583fd0d060194223806b1172239424885770c0e17442dd892111c2188a09ec04b0d06353c03540e580960ff42e88013084a02243418607011a2e842bb87d118b61fec2dd87891242188c17c81f9079a33240d1408d80960ff42e8842500ca11843418607087610fc2a980430052039403881f90c46023449040e580960ff42128065088e1a0c04d849511ce02362dd83da810310940448065088e012c34186070ae6020442085d107fa124447188e711ca32ec2dd88ab12ee291c1f28c4b0c4620f41898db68103019423080810a9610ea044c06508ca012c354808919e2020602580130d060202044c04b0aea1aa4009868307fa2ec2040c42507fa2e8a035c3fd12ed019600980ac80b72e442de85c311f2137c5cf404b80ca010400980ad0096021c04284470d062e4402d882880cb012c212809b014a019400980ad088e1a0c2bd849711c60abc1d58b9080cb022402580a7002617440468223015a) (ReplayFast.packedGroup 6 0x72e3bd8cdc835701142334183846e09041628065046e08fc1218045006a06ac214868703062dfa0d5c0350c12127c05683fb00ca08dc11f824303f2011401a89b9130a19dc2e8842b18b6184c5bf85bb053624845c0880b0c4d068e6518cab0fbd04f60cd809680cb07e401a83b10c12080c020806506ba07d465d891d114616ec0228125015a34ec22e412587f6316a047c3b107661dec1a587ed0ae206b2032c3b1076608fc120808f0ef60d2c03281250fd901961d8808f0672019440c881d046e04f45768ac50e3a0d6c55a413d808a1f842f583b1011e0d2c1a383390ef6019440c80350d0e080c11b8241000a15343da86bd03460b9c3ef8261027a03220d1c0050ef62b244e68a19053601445608ac3157e13cc2578abc811f019440c8813103a0ecc11b81e303be2bbc57b80050eea1c7455b836103362902032c035076218240fc808f0405011601a86070d0201140fc80650762080c111808f80820282032c045046e08fc12180350d02088c5684045808a00d4009808f00ca15c42b680b3012d0196032808f008a00d43408c670fde15043bd8223034606ac0e5878b03ba091c1a784b9157507760bc8169147d072e0e58ad4834700d434081a30f1e072e1238af283570f241a98a67030307fc0a74065811e011401a8013075a0ecc1d880bb0396013c0ee8064811f011411d823903020ecc1d881ab03020ec41d98035008a08ec11c823d011e07760988cc90042074621585c0830300d4022823b047208f4047868103fe2a32047c681039627cc0e881dd029e023c5ca878b0302319c5aa84b9069d06062b8856314a606045c6408f811e1dec5c687ef030215c452941dd8f1e2e543bd85550f7507460e58a8d144e0744633806506222d520e8c5710ada28820e5c3b3076201340d5c065024b15c42b181ac80cb319c3f780538ef60d4a022c7c7006a1a040228065047608e411b823d1796283c5558b9700a6013403b4065806a004c059812500ca06660218c3c824b1f1c01a8681048601ee1118af480cb019401a80130f8e02cc1118a7300a6275a032c0450f8e088c56f404d87660ec40a7404584461f1c01a80130d02077c0e8804515ea12d425884a115e206640268a79057e0aa455c404d89f22ba2022c0350026127c3e38239006a1a0411e8b9707620ecc11b8aab0476004c0f086af008a131c0ff8043029e01c428f807b005101163e380350d0208f411c8b97181620542118607088e197449588ab0ba2187a01ac1d1008a1f1c11180350d0a013403281ab024a08ec11c823d0a6a0ecc0b98a6106be119434282230c161be451081dd1809049602287c7044600d4026806503561a140f181d115ea127431a853515f6205457885610aca0492032c04d0396011401a868504461f1c0f181d1042a29cc57a8adf093a09240d1853500ca275a10ac04d0396011401a86850f8e074411d8239047a283c29a8bcb15560ecc1d880530bcd06ae0f18685042a1ef41e081ab00be06642458216842b08541e081ab08f2085e605823d15e1085610a823b047a283c2388bca842b2bd456f824908e2275a0cccadb047a2eda026c1cb008a00d434282230f8e01bc026819901ea1fbc3bd86450bb60854223865d12ca2e4449684df0aea0ff43a484d511a6140210ac045006a078c03781e1015a08162088b90839701140f181e103be0744105823f046e068a092c23d0492025a026c199006a0eac022868518ce1fbc297853f0ef60134092823b047208dc116843d07fe0d4c0a7857b07662e32092c045006a1a141118ac715d62bcc16f857b102a0f24568404d808a1fbc3bd87810a7e14bc07a8c67006a0eac037822303c618dc24e823d0c66068c1a98537009a0ecc21e814e809b2b3c56a85c9101a1c645694035808a1a9c0268035040a0494047849f0c850496026849f006a081402680050d4e011411187c703c6077c3a882550eee1d2404d8aaf179e0c3c032c0530766179a01ac04d0d4e01143e383b105be019411d8239046e127c321803503f601dc0478b5902371dfc092408f8ac6316201ac035042a29ea032c2df009a011411187c7034608fc12283d30b16069467081fb14ca319c539404d8d4e011411187c7011e08e411f8245009a06ac5788a7315ea204457d806505be07ec0e58acc80cb08e41e48343030a2872026c08f048a08fc11c8045044601941e4811b009a085c536411b98ce013e2b8856d012d0136047806507920114037824504721a9c111818d05ce331c10b89d1023610cc21b804f009a286a10bc57903d1013619e86c90fbe013465141e980de2e420c6cac5158e2734408818515960d0c50c4065811e091411f82390d4e011411182df00ca29940fd81e8811f01143e3808f031a0ec416f8b9300ca2d4a0c6c08f0d4e011411187c7031a2e4c605881318221e7c17c825b1721063622b804500de1a9c0478205023610dc0208023084602b41fd819901ea1fbc189877b0ba60f944688cbb0266256426e8b87031a2fa20ccc3c30089046e10286a7008a088c3e3864303321bcc3f7856d039d023e022808f023601bc37c8c66839f02cc262411b811e0b6c0e782050d4e011411187c70c1606ac04d816f008207dc451824f0b7624d40cc84230046085c1f283e907f613e4263811b1361085e2d385d30cb21e7c40e88111739)) (q (ReplayFast.packedGroup 6 0x268c4db82f7066103d62cd83c101ed03a62ba89b3133e069c2cd40bb808a111c2ba80350f8e1a140c080e901ea17c44b286f901761fbc297859b03c61d240d540bb808a1a1401a8447030203a407a86f90f8e15d405d8c150b360f043a480f78a9a03da07ac7c70e8a01bc60a40e9808a111c20980ac808b03a4009804481d303d40d281df08ce013c0e5404581ea06940ef806f008a072c02f81ce808b03d4037868503be07742ba803501d21ac402280bb17c21eb4232859a81d31a142f485fd0c0223e405d8be10b0e159c1e0404581ea01bc0ee85db0aea00d407486b10b7e170c05d88f9008a18f207ac1a503be077401a86bd12ca1be407a859b078215340ce820319f6104c38d8c5f0d0a1ac42c3420380261a1c3598467009e2f720d2c1dd0e761d1435e86f901ea01842cd83c10a9e15346488cfb0b96004c343860907fa02e42128043014a0ee207ac6f903ba17c40ef8575006a06942338013044606ac35881d704662bc44c480f483571a1400989b301ea02ea0d2c6f90be2077c0ee8575006a02b45ed89ad07f606940d580f581ea31c20efc1dd0aea00d43e387c508ce317c02786f907f6077c3ff87f7040626b40d281ab09ed080e35e859b0a9a2f7c0ce86b319f5077e5ec89af078213dc2128bbc83bb1d240ee87c708ce013c26a8bd483bb1d242ba81dd0df2077c02f841317b22f942cd83910a9a2c9c5f18bd505421e3426c8d0883bf1be44b285f10e9215d401a8c5f03be078c38d88bf0175078e3428013006a26d46078c070e4603d435885f90b91077e34280ad0e9200d418e859b0a5e1fbc2c386b10bfa0eba0eec7490eda072c233805f00de073e1fe8bb8839715d45ec819317c906ae34386b31762017c5eb41a58d7a15d402f85ff135a2f5c16886870d0a18320cec6bd0bb21d546484195807a02b20c9c5630b3614bc3f641818a3202b209ecb8308de2df2094c2a1018a1ae4452837c81771f1c3428c0a809f26e420983f4808b157c1e04035806a010c05380450452065201ac045006a013c34380b98ba220a449085bb094e02d61fd8c5e813f027c0d6406584d2308c141404f808a013c029c69f0452117433c404f8356014c10d804f0a5214c405d80650b2202cc0bc809680cb02ec05c80b500a6086c0d58065006a1a1c030842906de092409e40bb817202d40d58065008a00d4094868708520dbc12481ff1536271423c8a9c809f02e405a8053043606ac0328045006a07fc05d80af012e013c0c084291536271423c81771539060634f8181033a092a0c0c69f098902ee01a80b503fe02e40d58065008a0ecc0c180bb0af604a634f81ce81772a745458429048a091c26240b9806a02d421f80b900a6086c0d580450d3e02cc0948097009e02ec2988178825314cc10b40bb806a110c05a40b9816a014c10d8065008a00d405780b90a5e14fc3c2877b0882080c0ff878f05be29fa05cc0b500a6086c0d58065008a00d405c80bb04960f243c78201012e064c50b813b001d02ee05a8045006a10fc34f40b9816a014c10d8065008a00d42a887bb087e080a05ac053043606ac02180a70129014e0d58065008a00d405c81df030202ec0e580b503ba1a1c1d581a503fa0f24029824b035a199c33185710fda078c1a983570252081c180878b0505081e57189d508f22bba0f1c5510f6a1af40f18975139e27442e4881b0dd2274a0f1c1e303c2081c5708475040a2b62103c5751721077621a82030f1e07f410341cb806a011403281ab0172077c0c080bb0396080c3c7820103ba29c20e5c035008a01940d580b903be060405d8687075607fc0d2ca6b14de29b41248479137d02ee10a80bb0d0e10a40d240bb8d3e02ec262820303961e3c1008a70842b02d403b41a594d22b740ff824900ed06060ef80b900ca00d43048181034a108c2a9809f0f1e081e538877b0f75027e098814f19920104010809e830307f40c041a583be02e40d5806514d629a41038a67048a091c0d289bf08e21312103c045006a0ec4026842904071a7c19b41df808a08a2029c78500a5039e08a800e8173011411483b300ca011401a80e714ce063434f824b03fe02e20c6c57b00c22b3a073c1ab008a00d4123818d01ce1ea433b860503fe01040f981d9914602b42dd812481cf063401a824701ce09140d58045030613140ec8217088507662998442831b00d412380e707a609140d5806502b6060c2638403006a091c0738245035601941e9815b030601142bc8a6d15d626e430e867715de170c1988343031a1bb4173833e8307167c002415b886a056c03b40b9817202d4073c6870af601845754065808a00d41208243047e01940c181d904061e3c16f80e708ba1a1c4f98b95040e07763bd892281cf077c26280e7098d07660c18065047e090c1208045006a077411681d908ba1a1c5c6848b07e507660ee8241046e07640278041006a18240c18065047e090c0fc8045015a077c1fd84c50846085c10a87a90cee174462d85b711a216ec65d892103ea189c173878b19fd085e29f86150fda17ac33b42158486060c1208035047e01940ef8443098907761208237009e00d40c18065047e090c022877b0fda17ac0ee86770c2a077c26285510885077e34389f3170a11e45c641dd88ba117c21486871a5a2dfa0ecc03503b208620c1c1ab0305) (q (ReplayFast.packedGroup 6 0xce403b86ed04c6039c0d680a901a5039e01b849e81a70b3415f81d50bde07042778d010b6e05cc4c1851709fd023e1d882830d860ecc1d687c5006e0d343ef8351019a033c3ce87b10a8611642c58c69035a023c2b58b668177011c05b82db05ce1b0c14187df06a20334067879d0f62150c2c581730359021603e87c5008a00dc39e86b70f16173c05d84dd010a1b6c1ad893d0ebe0fbc36f870d0bc2137c20183f0817701f41d9807e810b011401b86b7010a173c3c584dd111d02a63bd833a810b115c12680ad07f6100c26b830d1bb21cd203ec043006e30d43e282a908ae288461e80ad02ce086c201837b14760fba037c5e30fe1011601b8437008a1f1403e8c350086039c04281f90d3a01bc01482a318c6030c66283771186059c6018374810b03a4073807d008a1f1404282231332328446180d2810b03a40738043006e30d403e80450f8a10dc34a845d015215cc0028745017601cc098808501a603d610d8c3c81a70aa41ba40858d2a183421b88c3025622744b48329010a1e240cf40bb815a0fec02180291a5e025446b84d702ce086c2808379119223da037c0e9006e30d403e8045086e1a7405d8011005600a4037860d0d2a0bf432082670fbe034c2ed406f806e30d421b869d0022011403e80bb00ee03a407387c5006a01bc11180f50cfe190c08d826705622b3207ac223008a03a407380d1126a2324154851c81d300dc21b8c3502ca01dc0988b29008a03a41518c6317fe22c44b1875111be22d2074c037186a10dc0b2869d002201dc073807d008a1f1401a80bb01d205bc19783330d2a098c037822305622b5a074c7c5006e1f7c1a4833d0c862d64037869481cf00dc61a807d008a10dc16d82e705be2ca40b2869d017601dc00882650fbe1cf435b85d309ba09a41a486e10c8624f4339869481771f1401b85c30b721b0c32086450e7a19fc34a878901a225bc410407d806e0ecc05b807c810b00142b985970e92208a022c045010700dc22b407d806e10dc1d983b10bcd0116056807d0cfe17fc0428167008a088c3e38043006e30d421b80350c16020c0b285e700ea0ecc008802701760b6c1738c4c81770fec1bc8359118a169c2dd8c6d0805020e1fd87c7006e30d41d882df01060de42d388c5118e100c2dd8da118da0bb44cc4085808600dc08940838c160b7c1ac407d806e10dc0548c3500fa066c510407d806e10dc0548005008a1f1c0218035076601f41ea82df02261be4278817880fb001461a84371652059426b815b00ee190c0c183431715011601b84370d2a117405485eb0ec21f742b18c35008e0014021896509d228843d38111033500de01b8045172101ee26e87ea808b00dc0028035055201ec02280130d0e26142338c5f09ca013c4a48082808b01ec15480450f8a00dc0028035010a18344dc898508ce317c272804f0812102c03e86ff07a202ec3f687810b9217740f5822f121502ee5a18b4d0e7a20343cf8b4e810b1f1401b8005006a1a140378b4316921ac428c85fd163e2d3423e880d164a18d45a7407b855201143e28035057e0aec0eb81c10386021405d86850d6201bc03d40bb91f2137c3e2860d08ce317c25f86770e7a06dc3868dc50b05021601b88f909ca00d400986b308ce19dc33c86130fd9011602280370219020e3e28b49167a2d143f6880d0ef62d1a03ec7c5008a00dc002898518be137c27282a907f601f415d84bf0e7a1c344a884850fe901f63e2807d16862c5c40d8b4c80fb1fb43bd878119f61cf459f8b15102a2d2a022c08505aa0112033c5db0d7a20aa022c07d006a011404281e70d66019c2bd83b3006e0014041408580ce01142bd83b3006e001401a83d700fa02b44a480839722261402787c509ca2e3c5c987ed0e7a129203ec57b006e00141d98067008a118c334866d172606341b4837116a624645284067808a15ec1d98037000a00d43e386b103ce0f5c0f48b92808b00d44b881690af60ecc01b8005006a2e345288685008a02141ed89f0808b05a452889a3171a02b409e8b8308f627c401d80bd00ce020c03e801b041e049c0bc4037806a15d40228447015a00dc343894901760ecc0308971171902ee05d8045088e00dc00980e903ce039a074c411015902ee0228447032900de0228447015a104c2ba803701ea02ec0c984e117f615a421084ec817703d407480bb006e19ac0228447015a17fc1fd8575082231bc4448043125e33b207ac0e9017600dc3358045088e02b42ff87490e8a33b46378410806f011422380ad01d217fc05d860d006e1d243a285db09ee1af42f58c3103621cc420881e5057100de05d8045088e03d405680e90bfe0fec2ba898509be00dc4da84f702c628142388856806f02ec4c284df0df2011422380ad01d217fc2ba859b0782153c2a680370bb624da01bc3fb0822215c21380370076010c03940f58aea1f1460789850abe1052074c0bb0c1a011422383a9008a03a407b83ab0ac603d426a8bf108de2efa07bc0e90176183402284470aea301c23d8a05034e03dc2b4898481ef15d44da80f7034a1fb20d3c0ad007626d41ee8cc7054217b20d2c52f0a7614fc3bd87850f0230345b5878d05ce344c26c8bea81ef02ec2ed84f70fda1dec3c08c9081d302ec30685750e921d142ed85eb09ee1f8461882e701d2206440580f5133a) (ReplayFast.packedGroup 6 0x35e07880e7003a07ec16e8455076201bc020803701ee035c4688cbb0ebe1c0460c85ad01d103de01b8403006e00741d8806f08ba04fa078c0e7003a07ec16e8455076201bc01b85b10d761c044518cbb0b76247407880f501ae2e4207ac42b1301035e15e869501ad03c600e83b1008202163e3808481d31f1415187450e15039e00e81fb05ba0c144518dc3194d035e01185db0c1a07ec1f284230c7a1e2419480d58272003a05bc01d03f6010416e80370e02287c0f786050d2a086c054c45d0ced01be0fd806f117632ec6df87010b6232ba042c22305420b9c51e813280fb1af43ac828c80eb1d5c26b829480df04ec1b940658c120482026c04102662562022c67f105100be18688b911de2e444b2874909be04ba00ec03700de007403e802f008a0a8461a85d106da011e01280ad07f6135c4b28a2107ce137c0b38a4d11a1007601b8c35008603d401b802f00de021405683fb008a174403e8025009a0b6c0238789003a165c141807507ce234465d8d55186a0304304806503ee0044697800703662c7203ac4d710a9019601285d10c120f9c46888db19762184165807e809b00bc663808500fa0114037801d006e013400a85d1004a01d461a80ad022602541fd8167045e0f9c05488d1090a21446aa89430012019414e826080eb00bc663808500fa137426b828300ea0982054c037010a00bc663807504c209fc13c806f006a02b4206840f03d501d6026825d005e2cec15a80cd002a0044042806f003a00dc01a8c35015a044c206840f0e9e07ac03a8b2d037e12c40a78a8508fd013603e802f0182331c042806f0fbe09a414182d30159011e02681f9005e02140378037008e004400a80cd165a044c0a786f902f1011e02285d1009a07e40178cc7010a01f40378037003a011c01a8c35015a056c0548485128602dc26b80650fbe0bbc17880d392ca02ee37c84e90a8502de017803700de0db2054c3fb186a0094663830d07ce0f9414184d70846098c206840f0d3a00ac156404d80fa011403780370c1230d402180ad07f602a401285d1114632ec2dd891d07ce0f9431084d7084619fc026408580fa01bc022803707621e3c16f81fd010a30d405d40a9861230f2042c1fd05be18244518cbb0b7622ec48e83270652035406b8137016e17441f386210c4e0fec32a407d80de00740178045006a00a409f807d07621e3c16f81fd001e00f41ea80a90f6e1af404282f714f6084c0ed81b90376045c61240858f6e328c1b58289010a03c2054c1fd05be17ac5ab8a9105ee084c6638ca3037206ec0b4826318622954309872480fb010c03e408f8e62218c671407d80de04fc1fd80450c1200740178037006a01f40fc8b29084612c42e8808f052a02a431386230f12202c4088855027e0fec06988a311a6222428440d38c1217440fc813f07f602a4313878904120a5435e813f0bd6227c37a82b7033a0b9c01e847f0eb21c740f58309038902a648e8921197616ec1f28c5505ce227a047c0450b9e1e2c01b806f00fa07e4304889f0d72321c3cc8b28810b155449c407d80523344082813e80ef0044200406f803a00dc22e404d800a131200ec01d008a1a043e3802f006e00d40268c350086115c61e86f915fa0ac41198405080e074c3558115049a0a841738b4918ce2c2a026c037000a1d5c20184e70a410076022860700de00740fc8c4704460a1a00ec06f008a007402682230fe1013622380450f161a043e3802f006e24ac15788ab12d2197c211804d10421d241b6401d80de00743e38045006e1a3c49588ab186a197c211869c80df00dc22b85af008a181c017803706da135439a806f128607e442d8c4680df01143c586810f8e0b0c3a48735084622f4026896b1041007602285cf0d021f1c0178037003a00a426e822300de17842d78b910e6a24f44a182af090a197461f844707e901be1118045003a00a426e806f0846173c3c586810c0e1f1c01b87f1125a24ac1578877114222ac4b48c4703f2013441086d1186a1df403b404d806e0ecc0268ab280df173c39f865e805f011401b807d075a0ecc1d8804d016e00bc340808500de023c2e884dd0e7a1adc3c586db0ce624f2047c6070bc6174411180d1125a24ac4508ca111561aec0f8828303f2167466c406f805e178c03e835b008a0d74037892d119e12ec16d8037076602dc1d8803505ce1b0c14187df04c200541588c3c810b011401786810c0e178c01b807d009a0ec4014822301a224b449588cf194201fc16d835b05ce068c1b586b50dbd01fe0f881f9165900be03e83b300fe01f41d88085009a0eb40478789005e0b6c1738544805f01f401b8045075a0ecc1d8804d010a0aa40478789016e02a4141835703f200bc1f789511b4202ee1848198805f1174201802e815300dc054408f80fa0ec404282a9009a0ecc1d680370176023c054c6bb018609640a6845d005e25541f78402811f00dc022807d075a0ecc1d8804d010a02ec3048047016e1f14141808f05e202a41ab81f901a606b4002858b07de1fb44a88a631b420d940f840d3806e01f41d683b30762013404280bb015201f40268037076602dc1d88047010a023c17882a90f8a034c5a781730fd9034e05b82cd057e0704021845d012902a603e83b1009a00dc1d980b7008e021404782ef05e20a0c36183ad0f62))))) (q (q (q (ReplayFast.packedGroup 6 0x400586bd0ea606543e9847f0cf2070416482b88097002c0d384e909d606942f880010ea61af403581b101f60af43e981951996117406886d30cf2043404286130c2a07043dc82b900962cb207dc00b034a069c26f81b1054201ac22b819303fa02144cc81131146059c07d41b1868a06ae45985250f2d069e0058964834b002c5c8410d805202160ff86d68017002c04280c300d60b9c4ae88b1090a05e408641a3800a13320bcc0b512ed043603580011996117408683fb0ba200941f283e713ba135c002413391a20f9a081c2a30d7604ca042c2a30d7601ac000810300261f2c2f1808502670694389408589be138400287630109040e062806b0ba20b9c47d806b0002235c0818c5d107a1d8c3b289d9001d040e062895d116633044588da1090a174462e846703fa0fec1848c5b008602540528c35150203be212883680170b9c03585d10bc6181c35d830712ba002c07740d188ba0e4a035c0010f4203444588103026605e40d186bb054601aa0bcc2e70267040c00088ac824f176c4604103820603444a880010e761d8c3a987cb05521384386406b80d6094a081c0010f42176c25f82e701a222c406282a112ba094435e875304d21bba06ecc91056e037436140d180021e842ed81030ec6230408188df1b4200043d085db05ce049c3058223026607c400581f91722178c068867f00b618fa093c2e70002040c3b180050f421a4c30682d9109a1f043e983ad0d760a8c4dc8467190e19dc662821b11860dd2081cda100021e842ed8103193212fc0fc860d00021a4c4dc82e708ce29d433b81270436002c0f7412785461aec4dc82e712ba05344aa846711ae22dc33b87c104361c4c2d681f08207237c0bc8c9f185e0fec0688223034e1b0c6d0848500021e8409382db05be0dac18184130205049e111860b1b4212140008ceb024e07c401f804103f219bc055846f09ae0f8a0bcc1a70d8605e20d3c0010f42176c15585e30d76138447881a5929e252a0d1c0010331067e330865b0f82292a0cec021013602c409a8054833710bc009843083331d4c35e87f8832b17ac3e9873083270fec1fe8b72831b174c61f8b72830731fc22b88fc82f300043a987f882e721ac02e848100a9044e021811282df1e2415b41638bb6309a0adc57512cd00de306803680af016402b81f902620d3209ec6c305061d8c37741278c16360a092c3cd0ce1048e0ff8bae81eb135c2838b1311e6108c242830d01e9048663081650155046e26c87410a0e23cc242830c8207115c05683fb004a0c3426b83e707c6174421186a30b521d42077c2230c162cbc0fb40838d860a243b18904806f10dc320403588d6068a017c4030d6e1d042e98c3b187d00762bb84d50a050006000802f02062a0c01b803508ae02b4203840504f60b6c041801d085a27042ee8770803b00d401b8457015a1014081802f0002101c13d82db003a008c02688a30b76046c14e80ef1071046e00e802f009a328446182230f8e000401b8035186e0df428e80b102ce3424158809682070074011802f000200dc0818457015a100c020860b04460fbc4a884851b4207dc16d80ef06d5040e0178001003a00dc22e813f0806040c6e283ee805f00dc22b802e81c309cc26e80e081cf3234130407b864a0ca413487890ddd00be03d80ad003a00bc09d80370806313c050c1870a4a229a03dc02f0142000400e81fb05be01ec25f402f8142000448b80e7005e00dc074c45715f900be1fd802e81cf00dc0738951090a237c074810d185e327a073c2a90d6e1f1401b8c530806039a078c5d309ba19cc65440e987f60c32050c0a101e203a449085bb024a0072074c0a1003a00dc30481ff0ba210ac41486271022202c08683fb18b622e447780e90805028600e86070d0201040ff82230141045e2158b1281e300dc08640e7806e1f1439e82a90e1a1c2c26f85e30c350006073800080df0a2c4b04001806e1174056811700020fec037803701e222c4201848509aa174c1f34117803a03c44588041018a1f32037c06f018a0a84073811705ce09644588cc51b42230c01b86950c1a00744dc845d015222dc10d87c106ea0ec402081ef03f20c4a08bc2a1018a01bc1a0801c821b117405640e780de217407340d78ba2035a054c9b90151020e00e804103fe182404181d903e903de25184b3015903d634a883481e301bc64340b7818617d2042c4030a4101d635e807480df007401b85ab0b5e1ad435d86b9010a176c037879f01e2234407a802300ea0fa421180b7033d03d607a83fb010a16bc2d8801d0c1a088c3e38123049e24d4617866081eb03c446880850d7201bc3cf85db0d761ad42d5801d004601d41f340f180de021435c85b1003a00dc65d80f50c1a1a5418981f901e103d665d80e78246007203acc9100ea1bd205bc6950f8e307a042c08501ce02da078c2e705ad039e00e85af037a007421586b90d7616c42d5803701ce189c311880b1022035c45c88ef08ba02d436b80e989ae142a06bc42b0046035a073c42b004624842dd80d787d2316c26b82bc816f1aec01b830a810b07fc00e406f85ba0ec400e8037008207ec0378085117632ec3af8dbf13321c0450f8c19016e16b42d887c50546232c38585b50b7e216466d4085803a0ec402080e701d2021406b40e9803a07ec50f8d2901e9) (ReplayFast.packedGroup 6 0xde34a8036827b1e9409e416d8f4a05b20f2c60b1151078e005828883c324c400541df84be002a0eec03d15fd076e375800a83b31d3400540ed8c1a03b20ebcc6f0159075601c858c83a7330c17f41cf84d613020e5c41f0009070617089148313331c0c441bf807233a20dec03919c506a601c8a24829300e4398411d807233ca050c0390e5d02762298148811b033c3b9403b8076021e2338bee807709a4060813b00420fac0608021007232ec2f88b9112ca135c0c984df00ce06dc35e873b0e56202201cc08700021f8c3f2803b0be200e435e809d00420304046813b0352176c050860b04d203644398cbb0e020bcc13b89650102184438d811c83530234043878f0379028601d809d011a04ec5c880a1007602340fd8041010e00043f1860b00721af438081f505660b6c130408d835200ec04380010fc603a41fd808d12ca1c6c01c8926835300e435e808700021f8c009879f12ca1c6c67d409d80721af404380010fc606a4009809d03da0a9204ec08700021f8c01d8039110e1af40d480130e56228c6e185bb0082176c5c883fd018a164c253809d190232720d4c087000200e44438b910d7a00ec3f287e312ca2224040845703261c6c04285db054a05240fd872b05c2228c65d88d3117601ec0b880b10126012408ec91119f500e65c881bf010e00ec3a481c100021f8c34289650e3600e42ba87e5023a06841e081a909aa27fc5df80511469068626a8bea823b021c01d8749038200043f1868512ca1c6c01c809d023a03146648c9500190276043857500021f8c342803b0fca25941c8871b007205c40e580f3167e068404e41cb94be0f040d481a114b626f40288a12813b2cfc51183c103522c8c02889e2807315d404e8061180e281412480390179070e011884e8383135404387490076259407484df07f6008c2e98dcd187d047601d808700021f8c3e08b910e9206fc4ac8d0d1226055465d81fb0f1a24541cb839504d222ec4b4832b0272070422b811c83831a142ba881e837f259426f808717221d2401d8001004202fc06084d9064606dc43083fb11ee03a42ba8504837b021c00087e30d02181c009803b01d20fec3fd41b78a0e171406f4155998e0acc651826280f7352409c83b70e7601ea046c6811a9e316a033c0bf0afd00ee04380010fc606dc01d8067015a06042ff81e10409019e04380010fc606dc0098067007618cc31683ab00be2e444b281930aea26940aa403b810e019c0db83ab00021f8c342803b00be2e440c9808c8077021c00080fb015a06dc01d80a5023e2e420dbc0870002066a0d9c02501b1069e09b8d5a82ab1ca439185c880cf010c033808700021f940aa819b172202041fe888900f203ec22384610f4e021c2ba8001004a135c28188ed11e60abc24289df07cd03ee02180fb012905ee1db8bb116ee091c1ec407987fa15d405180a500c20edc08f8b7705aa05ea033c0870002066c5c883fd034e010c3298165010e00040cd8b9112ca022c2ba84df0e3601e426b850311e623bc2428875061a037c1348066834f021c00087e30026066e0218457186a30f407dc39f1441021e3e087d70fa6069c0db81b3010e1f440cd83a101f6004c07440fb80d6088c07d419b8fa2010c61a801300d6088c32980fb85be09340b48128810f069c0d9813f036e00a43e987cf0faa1f5c0cd80fb186a021c0098b91044610e41fe8987183630b207dc0fb0fa606dc02181a7036600a43eb8169029601c4074801302ca09345c8839105be0a8417b83fd160d03ee3e981b7034e06cc3e787d50fae1f041118043005206f403885f101f60934035816505ba04a20dec19b01021ee20d9c1a70fae06cc0d381b70fa61f5c3e0824d05ce017c111818f025106ee42e804c836f2e440db84d50ba6069c3e987d70046064c0dcc3e711a232ec02641b7834e1f5c0d9c00b072220e20d8ccf51161069e5c8896501821f4c3eb87230e5a069c1fd805f004a135c0d880130c0e17441f3822311a2236c65d886101be036c1348131036601046ca41b3808630d404a8047054206cc130855d0dd906c626b802507f60304035830d04be15fc46888db117209a41398cbb10c223bc1308c6107460b6c111860b15ce07dc2ae8111008204920d3c0ad018217c401287d700be069c26b89650e3606c406f84d701f6064c03582731752318436a8baa836317c443c848501f6064c186806a834f001427383c4834b08c422e8c35012902fe13782b318c9022e05f80c51a45012e00580010f4a012c04540fb98be004c3fe409f8026317a025c00100d6002c02583cf0e7613842e88193013e135c0128a14813f064c035800b08e60daa025c00b00021e943a98b32801701ac000800b0ea60a840d2804b12ca137c04f85d1032603ec0098457149a234441e8c5b034d03ee0d2819300d6174404f800b12ca137c000804b05421d4c2338a4d11a220f462d80fb034f30d402340fb92ee20f204fc00b013e0e44000804b0f4a1d4c035816702d20f3442288470cfe12a400980b91839027e025800b00021d4c35e806b032a181c0098457044603ec0b38169022616641e680b1085607fc04f40fb8002002c35e8753032a088c17385f1144a1f044b284df1a29012e035804b00260b740fe80b501f619fc086c6090ba2109447f862281f701ac025801308ce)) (q (ReplayFast.packedGroup 6 0x59462f80e718c2082409240e783ca1a92046c07709ba009406080df18be19cc43940778bb62dcc056844718ba001c0028c5f0c1601dc3cf80cf011a1d8c17d816d01f204f2046c0cf015a111c62e86a50f8624b46e188cf01b633fa03bc0ad08ca118462f80b5004a2dcc223800700ee1d8c3d088ad016a317c3058025015a111c62e82a70d76039c2fb88b101e2326c46f824080ef176c00380050d4a1f0c342892d055e370c43b896901ce1b0c08780a502e203c403b8115035a04c404641158d860452046c171014a1b0c2ed8005018206b40a08d4d0c92145c046891080ef05c405280c1071a0e6c1c28077035a073c09881b2822b0d541c5807704cd043e0608137076e15ec34540f180860a4a073c6bb120102d65b9809f16e6317c05a8021084e03c205ac0ad088e317c3058c5d000e00142ed80b50ec61e8407382fb02da04f406780f9908e19fc3e08657125a03d66e188cf01b5039e3d080070ec605f409340b596e6109c2ed80ad088e010462f860b0042317432687c3125a24cc6e188cf10da07a4064879f077e033c06d82e90169036e35d83170e261c2c13484df0e76146c37740cf853a0a9c3618c9681930104010813b03f6017205ac2830452355c1a740078326046c003403f8082008426c80c104e604ec0fd8323036e05cc43c40378326109c589401b83260634425812e800f001c00d806b007e004c05a84e10552010c02582df03fa00dc4688976806f32ec1848036807f001c00d806b05520322003c01b00d6012c010813b000e0b7c53b4007803601ac02582010276008415484e1000e135c5d24007800e060a01bcd550012119c087401b806e00fc00980b50036135c0bc884b049d00fe01b801b0bb61e7c67f86bb054e0ff426b8025038e09a415b873b0826317401f40cd828a02462df86c109da23e201bc01b006e024406686c305d20a0c130829d0191033615380c9986a138426b802508ae064c2e883e711a228846aa8a86812300dc00d84e1012203240c9811681931cec3a283ce81231aec22b81930ba2316c46888db10de21840ff8041120e31e40ce85e313c100de00d85db0122059461a8437024200dc34e87450bc6135c0c98011007e3512048c01b0f3e0304010804108ae135c04886c305d20a0c6a28261002a036c0498399012902460c984d70042138415386bb038e09a404880f50bc600fa048c5db11b100fe2708507174e1c3a00dc03f0036004c05a80e7016a138426b802501f205c460e401b807e06ac27084d7004a064c073804301f202940b88a210192024402f801b071a2c6200dc03f0326039c27081ab0d86135c01280f9014a05c40218091044a08ac10d8a2108ca017c2308447097e176c4c680c1033e0e6c03b801b039e1f7c01381b7191a1cec3a285e914f901de36180cf019a01dc488860f0f0d032614e8171014a010c361898d097e2884048844708c2119410d819f05ea01dc131801b04fa009c08a40778192054421c8076833f182c2f186c309c203041338261019e0334134891101be06dc439873b0e8a0abc0cf40f9921217140d340e78276084c20c8186807f00fc031c4d7004a115c0c985d107ce236c4308187034e04ec036403f83561b0c27084bf0c1600fc5b98457080a101c0318043186a044c12a8095045608941cc80e680c7010409d81fb030e21cc43c8d55197621ac00481f3033a0f1a01fc29d032606ac36184e10c16094c031803f008210dc07c8b7300be095661a8a21070230f207ccc35004a099c130801104d207b407c84570259094e3618b7308ae10142038253008630d40898095045608941c080e684a7115c003813b03f6061c4398879197621ac0f981f5033a086c16d8095002a099a0d5c26b03560c5a127c4e10a0e140c65289090ae61e94440419f9936067a08dc4e10235018e27080c109ae0094031887911e6037c28382690e761d140b1424b804610ac1f68c5a84932694638420b83f63702059c023008207ec170805910ca21a465d85bb060a129a016c02d04160ef405982250c8d091e38485d3190509163ed85891a21090e024888a82f715d4030817a8483086c0cf42138042135c65841358e0203de17086d8805b0a4401681ea81b7026c05880f7042604d43218d5101b504ce2be813283cf09b40f3423f89c2100a11ec60d0d2620ca0c8c5d30d6e228445185b312a2250c3a084d5188a1b8436d8cc3063e064211dc5e309c208cc6618d3e8467174430385e30466174430385e318ae08ec35d80c50b6622c4314423b846e093211cc6bb19061c3a11bc5d10c0e178c11b8743047223440c98c5a847332ec6af836b00820f7a11bc42b004617442f1823709aa0fa4468875f1986311211bc5d10bc6335c35d8193127d08ce3a086b709aa293a061c0c30f121e7c09d82e104d607ec18a422d845608940f54229826204ec174835084331bd414480c518ae31740a240bd812a075c04c80bd02e1085e1fd8b3882130424385421589ce17c466381bf014200043ae4213895a12f4056420f818204ec070407f8c1201fa02dc5b700b508260098450811f00e4047420785c20c6a102c0390749080e2ed8b1083df00e466f410d83fa04320cec19d1869038601280e08173004c05c41298252002a0f6c13b112d07a6010861683cf0cd40054179802605e2068c9b901a1) (ReplayFast.packedGroup 6 0x3a017c0150c1a005c0008693137222dc3e08007027e00bc2d3806b0552100c0118c531b8a30fa017c0151372005c00086930c1a01ac35b82a9000e00bc02b805f116e1f041268985190e137c6674057802a317a017c0151372005c00086930c1a01ac35b82a9005e317c2338985116e137c3e0871312a2121410b402f802a183400b806b0552000400380d108ba1f0409f8023005d005630580170bc601ac35b8007002a09340d88c86802b015c00b806b00ee005202bc01700d61adc6178556802b010430585e3002e01ac00a8b72802f005c034800700ae093430580590d6e018400b80070ba616cc26888b104da33440b282fb0b09015e305805900c201040548059002e001c09f8b7308c2119404185d3004619cc213886500ae055c04c82fb18c232ac4c582e90d9a05641a840998232041a02bc0590d6e182c03085b31162010400b8007018a0a9c0be84d104b20bec630826905b6015c2ac83508107001c020860b00b201840c8405980b2018600b85e10bc608c411e4059800e018402180170f42176c62b824d0d76016402f806d0106024400287630812102c44682b701ba23e41478297029a137c11689550132025438980a70f8207ac42383870389024601e811e8107017c02187a1186a1a8c0558405080e066c0898095041a0e241168765108901660038061049a03140148043002e1e842ed8c5700b2020c3b181450e060ada041c007027e119400b805900c2093406287a10bb6315c0664061802e0184034c231063101862ed80170f4201a403080070106104c04f817d05f60a942df809111f21f6c2af8846813f0a240b140838bb6005c3d0806900c2017c00386a30106221c41c836b071a0e3c1bf809709563442041c007002e1a8c03484e10bc61e842ed8c57018a05f417d824501990186270806080d3001c041876302fa20f2030c007027e11940488218802f01a400b873d015e02cc118860d013e08c40218007049a26e402f804f00da0a9c33e809900c215ec1ce8b3e816701a400b80af01661a143e185e30e7a1adc003824d00be01b406282a7021215ec385826d12961d7c6688165198a25a41dd83ad104d02ce3e1860b0bc61adc11f8246815f005c39e8069015e08c404f860d046226e402f8985009e19f428a87e70aea21f429581770341027e306809e815f01042f1860b0153005403bc89b042d005e034800718ae017c03b8043016608c430680a903ae005c083857b000a1834118804300be09344dc80990cfa0e5c1ce8b0905c202ba00bc4111372005a059c00700ee01a402f8c570bc61f0c0598685016a041c057857b076e09340038c57018a1aec17082591b7e05344b48955104e2094389873b0f12137c28640b587f61384140806c8167001c03b8c5700d20fec21b823f0fa20a04201407780d2017c0038077046202a40ae80b5084e0fec25f80b3015d02d603b80a900d2017c30682310bb626e44c286770cfa1a5c3f3887d017a14ac40140a98c1a08c404fc695015101de034805f0bb6001c62b83fb0c1601dc213809f015e05f443840af8f3e0a541c182b70a26146a04fc6850f86178c27087110aea254446f8d0b0cb2126c10d815c80ef182c2f1804100d2017c0038c5707f6100c11f87450e2225444a9894b1b4223d46628d49088a05c40588097043607dc0f982db03f60dac3cf8cc9077e322c11c406980d21adc2e98c5f000e04fc2238c5d01ce2dca034c06918be176c0038c57027e111c62e87c316e61a944968dc3119e093406286bb0582036a034cc5f0082001c09f844718ba182c3e18b730c9a24b44958dc3119e328403b8cd700d20daa03bc5db000e315c0be879f01b501a60fd8d8c80b3137c27081a2802b001c0c88402800f005403b80070806004c02c405b8b2a02e200ac01500d60aa4000807707f6001c002840300be0c3446888db025619cc43788610c1a26e402786930ec219dc3e0821b00b6063c000837d06f60b7c1d681b480b701041078d2b18c205fa00ac01500ee0fec003830d11a219cc02c401580ee001c00a805b00b314544c2401580ee017c00a806d000e176c00287630f4201640b282fb1922211c2e187db01f6258c418843100d21a34175835280b3001c3b1802500b222b202dc60b0bc601dc02f801500da010c00384030bb60fec3e186850af6016c0b289170f3e033c07a88e7125a196410d80950136029c24d818119f9016e03b8007080615ec012805f018204dc1db80590d861ccc080818b013604b202cc2a70d7617da00ac00700ee100c2ed805f07f60054118860d097e26e44c2804f0cfa0a9c35d80c309be1f0406e88b1029a12144aa84a70b4e1c4a00ac00700ee00543b187a10a2a143200ac60b0bc6001c03b8403084e010401285db00be03043e18685002a245c3cf80cf01ea21a44968d2b0cb205c410d815d012e016405781f90302016c189401580ee001c20186850f86182c2f18427008200941fd80c1027605f40fd80c90d86304c075886510d221bc43f85d50b9a086c110821f055e32ec0e185bb10ee25cc32681f500620f8c08781710892112c16d82e505c6136c26981610a4e00540e681cf053e0ed43a382c680ef01dc046c09f16e501de03b80ad088e01ac35b85d30a8e317a03bcb73013e02d45b980ad088e317400380770d6e174c046826904e6))) (q (q (ReplayFast.packedGroup 6 0xee0178011002600e6003800d0d7a17c4074845700da101c0f7401f800e02ea00ec007018200442e88025003a02fc26e879110a600e200ec007004a00442e8801f0bd600744ab81bf0e761d5c26f84d70326285200ec007002200745c8401f800e2e44008801300c500762e8879709ae064c012844c8037001c0a480a1053a220a008c00700222e4200ac0070035004600a800d049a001c008801b8182064c0334011800e005415982f3001a001c0c98043107203042ed8cc70be2259404086f91862052426f860f0c221cec2a1802509ae10e40db850704d223bc1318875002207b40c34015800e003400d8087000709b417080c50d72095c45988f5116236842428889002a00a4001801d084634ca00ec193003a1f42001c437186a063434e800311a9006e003801b19da1834006823117de24a40c981a501da03c402f867f02f5006e003800d002a176c35e82e1018a17c400d83fd007a228c2dd8dc30076108c00f83e5193a0664134868502be1bd410184130c6a269a01ec0070df2020400685f10d7a00ec01f805f00da00f40f7403f800e003c218804307fa00a430586bd007e013c03881f90c6e18c40f88c71134e193c4d4404f800e029405181ee807f001c1fe814b03961ee42bb803e807700343e88091000e00343e885770df2020402183fd0be204fc230803b000e00a403987a7039600fe3078248807701e40cc401b800e10dc02180810df2115c04e8c350f4e09543cd811c802b09ac06280250f2e135c43988791b7e121464e819307cd00360038015001a0554144801b0b9e308200dc0070036003410a401b800e003400a8155050a0a240fd801b12ae089c10884d500760ff42098a948077001c00d845d0f91006e003800d002a05541448959114616ec00cc02313260632006c01904da1ae400680c50c1204d2006c00700321ae4136800d018a005402081fb05c2095c4588dbf1b4222ec105821b01da1e3406a832a803300bc00c800d196a035a00cc02f05c2003400a82bd000e07ec113860d0d7a17ac27b81af042225ec4bf805f0f9232dc027838d02910036006801784da1ae406280f70e5500360178007001a004c00a8457019500360038b910046001c00d8139001a09a439588a30be232ec45d88a70ef2234c17086bd11f2064c00c81a90292005c21384130aea1a146178490802f001c2f886f9010202c404e8457002d006e003800d04d21cac45185f1197622ec453886d11a60b840fd804100ba0154213809b11f2020437c809d08ae064c00b8019800e176c35e872102bd005e003888903f6176c35e81a900f605c40498049002d0036003872b1146234c6e185bb05c21af40628015193a094414e800d01e6006409c800702e204c42f88193094e0f940478457016201442b98097035a0d544dd4019800e1cac4518dc305c2031412885f10d7a0a740de84df02921cec0d48cbb1176229c43688d303f6010402e832b064a109c40a845711fa142200ac0070042006400d8007002a006409d803f12ae1d5c01d805710f100ee01080c101b209a401d4057890a035a01fc019016e21cc65d8498802b001c00c8021002a006e05f85cf0f22006c01cc2b3000e331c2f8821502921364191873b10ce1b9200ac0070032008409d8015056600ec0038607040204ec2f881a90d021e3c01c403b800e062416d842b024500e601080c104d20364215887910b61892017c0070be2139c0ea4019800e008409d80c10082006405f801b0ba603844398879109e121410a89931885006e003802105c230a4459852506462e4200cc0070036089c35e8019005e0acc01d8262805f001c13581fb09ee06bc108829912f1006e00a802f000e331c15980210be208540df814909be1cec01f801a805f001c2ed86bd002a0bcc2f881bf186213ac27486110076005e48886f4802b04ec060872b04d6228c43b81b2801f00e4003c015000e005c01782a918be119c4c283fb09be003c12680c50d76002c17382590b9e22c44598dbf090a368466088bb00ae016407780fc80b33344021802918be041462a818c80af010c0fe8c490f220c2419388910129003e00b8c5f130a145402c801700ae00bc025898509be317c1fd82a9000e1d0400781690392340c0044059802e015c020802f009600540ff898509be317c1fd800708061354011842b049631fc3a08967030a003a02bc01718be0fec017801500ae10a402c8d37114616ec3674059802a07840174057802e00bc16f8c5f07f6261400a8007080610ac48681e1089e0daa017c017130a317c28a801708ce015c036802f0122317a02bc0170462119c00a805b005f005c4c284df18be0fec2338231002a2c842018745005e07fc0208c5b049622e404d88ef1a922782017cc35032d005e00a80070bc6004c00b802f0f96093422b8c69020500be00b80150026001c021824d011a115c61a811304aa01b463482a707f6100c119802f187a0e241408cd1052a0fda017c015000e08ea00bc0150c0e005c04683fb18b607fc0208223059e07ca00bc01500262dcc00a8013000e08dc2014015802e000400a86930c1a001c4dc802f049a119c17388b70cee1f0410d812902ce05a460e402f802a26e400b80010d26183462f8467130a0fec45b802f09be1f0428a8015002e01ac15480070e82314c4a988f50392) (ReplayFast.packedGroup 5 0x234465d85d10046017c303804103fe021441481f309aa1ae432581328017003c0058043000a023402f800d002608c400cc67903ae3472006c003000e0014046805f001601b41fd85f10086022c61a8113012a00942e884d700ce0e641f386bd035222e40a4857911de1cec285400b8006001c002808d00be0fec010808b18b6135c03388db001621845f68b2a800b001c5c880070006001400886c7001a010c32984390862005600380d2801b001c4b284df001a001c04340118006031c0a38175048500360038003001a001468681930046109c008899309aa174c35c88d11172121465d8dbf11de250c00a89090006001c0028d0d01160efc6648171040a0a7438f401580061ce2008c0070006064c35e85db0f3e0a945fe80750e76056a006c0070006003c04e86c712ca064c01184df002213540c688b911de003428185070ae615e439d82fb0d46343a006c00700061be40408457077e05c40588093001a01242c885428023000c0038b73080e10144b285f1000a1af42ed879f00fa0a94016872101c900160038b910222000c003800502ca010c052814f00e20224078802b004e005411685db0f3e01f2006c007000625940a181ad02a6007a002c003000e259426f8021001a022c0c984d700ce00dc10985db0e76236c07f8004801b000c003808b0326019c3cf85db00fa18ac5b9400b80060a0c00180071a410016003893a8007001c5c88007000a0b7c00581fd0ba200040c9800d0006109430488ff121a189c3a981e302dd000e003800d0006001416f800b03fa000422e89ab01960c244518dc303b20932006c0070326000c00282df001607f42e880010182009426b83e711a2236c2dd8cbb10c22484184818701be26ac1908c008017001c0078003000a00042f584671965000e0038b910022003400280030016135400c824c8017002c126400380220034002806b0006093200cc0050542079a008c0071722004413980178182064c2bf4011800e00140058215000a01ac009800d000e001403585d1000217c40d4829d186a115c023400d800e00440068005189e228c2dd801904290046003800d042a001c008800500d6004c22b819301090046010813b000a0744035400d800a005c0054005800e003410a800f001a001400881fd0c12031400e85cf0f2209b435c80e3040e22c46df83ad10b624f431086dd0cfe1cec1e58d0e803b00bc006c01d001a093400880c5007213544294039800e00ec00e82bd0382004401c823108ce1654086403b803a00ec006824c8077001c0088607003a031401d85cf0f2209b435c81fd0382095c4588da110b607c4310864b0b65)) (q (ReplayFast.packedGroup 4 0x8bc037821b07f6119c65981d3018a0b9c35c8b2b04b200a44588da100fd0026007800b0026001c0068001000a064c18688db10c2061c45c88ef11a235540ef8cc7002e09c413a80250ba603044b2846718be0e8c26f8cb3025e3494304873b0e961b442a48195003608d414e80330062002444c85e502ce05ac0b48903039a30742c0821d0d120192009c9b9001b001c0068b9080230314449400d8006001400584d50026074c00683fb0022002c002800709aa174c009800d07f600541268023037100560058007000600040028223001a0fec35c81db0e6e0b9c0dd88a30052334403f81208027002c0038005001a0fec02f81df061a331c45c88ef0be2259426f812f0e7605240ee84ee801b001c5c88003000a002c05684d5032600340e984570023004c0088043049a194c06282e70d721b9c08540118016001400385d3009a0b3c253400d8016003c0018001000e00140c984d5061a2eb446881111aaa0f345ba896506ce0d8c2f9400b800a000c0254001800200160038b91001e00340218005011a017c005823100320692005c003000e0014046805f001a01b42f8800b0022004c5948407085e10d400a86c503dd00360038003001e0014046805f07f6002c6868c5b0b7624840068231008a19e2006c007011a0fec62d85bb1242) (q (ReplayFast.packedGroup 2 0x2e42000c005001e0004009800b000e00340018c5f07f6119c659800903a6135400a83e111a236fc0088cc7002d0046002801100150056009800f000200340018c5f07f6119c65980d10b86005400bc035113d00560098001001e00340058003000e001404080d10c261be430a815918be101c02984051356) (ReplayFast.packedGroup 0 0x1000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h7 h11 h21 h34 h35 h76 h106
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u71 := (R Z5874 u7 7)
  have u99 := (R Z5883 u35 35)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3270,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z4888 u106 106),Z1096,Z1096⟩,⟨(R Z1843 u35 35),Z5859,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u71 Z330 71),Z3424,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1320,Z5363,Z1320,Z1320⟩,Z2043,Z2842⟩,⟨⟨(R u11 Z538 11),Z3759,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R Z1499 u85 85),Z5555,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2263,Z3006⟩,⟨⟨Z786,Z4294,Z786,Z786⟩,⟨Z1581,Z5722,Z1581,Z1581⟩,Z2459,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3286,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1142 21),Z5121,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R Z1920 u97 97),Z5880,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2756⟩,⟨⟨Z379,Z3519,Z379,Z379⟩,⟨(R u11 Z1353 11),Z5387,(R u11 Z1353 11),(R u11 Z1353 11)⟩,Z2059,Z2877⟩,⟨⟨(R u109 Z648 109),Z3813,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1519,Z5619,Z1519,Z1519⟩,(R Z2289 u106 106),Z3035⟩,⟨⟨(R u76 Z816 76),Z4514,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1600,Z5756,Z1600,Z1600⟩,Z2485,Z3195⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3307,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1220 84),Z5220,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z1974,Z2783⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3606,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R Z1393 u75 75),(R Z5447 u106 106),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2078,(R u113 Z2927 113)⟩,⟨⟨Z699,Z3845,Z699,Z699⟩,⟨Z1541,Z5645,Z1541,Z1541⟩,(R u109 Z2327 109),Z3055⟩,⟨⟨(R u84 Z967 84),Z4788,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1636,Z5803,Z1636,Z1636⟩,(R u113 Z2514 113),Z3211⟩⟩,⟨⟨⟨Z277,Z3328,Z277,Z277⟩,⟨Z1283,Z5309,Z1283,Z1283⟩,(R u99 (R u71 Z2016 71) 99),Z2813⟩,⟨⟨Z484,Z3680,Z484,Z484⟩,⟨(R u21 Z1452 21),Z5483,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u11 Z2199 11),Z2970⟩,⟨⟨Z720,Z3875,Z720,Z720⟩,⟨Z1559,Z5682,Z1559,Z1559⟩,(R u109 Z2410 109),Z3089⟩,⟨⟨(R u84 Z1017 84),Z4833,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5834,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,Z2575,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3274,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1119,Z4897,Z1119,Z1119⟩,⟨(R u99 Z1852 99),Z5864,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R u71 Z340 71),Z3430,(R u71 Z340 71),(R u71 Z340 71)⟩,⟨Z1324,Z5367,Z1324,Z1324⟩,Z2047,Z2856⟩,⟨⟨(R u76 Z607 76),Z3763,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1504,Z5593,Z1504,Z1504⟩,(R Z2267 u12 12),Z3020⟩,⟨⟨(R Z799 u12 12),Z4350,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1587,(R Z5734 u106 106),Z1587,Z1587⟩,Z2469,Z3158⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3290,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),Z5147,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1940,Z5886,Z1940,Z1940⟩,Z2760⟩,⟨⟨(R u71 Z383 71),Z3525,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u11 Z1360 11),Z5408,(R u11 Z1360 11),(R u11 Z1360 11)⟩,Z2064,Z2887⟩,⟨⟨(R u109 Z660 109),Z3818,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1524,(R Z5632 u106 106),Z1524,Z1524⟩,(R u109 Z2313 109),Z3042⟩,⟨⟨(R u76 Z821 76),Z4586,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1604,(R Z5771 u106 106),Z1604,Z1604⟩,(R u49 Z2491 49),Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3314,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1227 84),Z5242,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z1980,Z2787⟩,⟨⟨(R u65 Z440 65),Z3612,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1422 84),Z5451,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2082,(R u113 Z2934 113)⟩,⟨⟨Z705,Z3850,Z705,Z705⟩,⟨Z1545,Z5649,Z1545,Z1545⟩,(R u45 Z2333 45),Z3064⟩,⟨⟨(R u20 Z1003 20),Z4795,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1646,Z5812,Z1646,Z1646⟩,(R u113 (R Z2521 u97 97) 113),Z3228⟩⟩,⟨⟨⟨Z288,Z3375,Z288,Z288⟩,⟨Z1288,Z5318,Z1288,Z1288⟩,Z2030,Z2821⟩,⟨⟨Z491,Z3692,Z491,Z491⟩,⟨Z1474,(R Z5493 u106 106),Z1474,Z1474⟩,(R u99 Z2229 99),Z2983⟩,⟨⟨(R u11 Z730 11),Z3887,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1568,Z5698,Z1568,Z1568⟩,(R u109 Z2420 109),Z3094⟩,⟨⟨(R u84 Z1021 84),Z4844,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5843 u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 (R u99 Z2604 99) 113),Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3278,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u85 85),Z4902,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z1870 u98 98),Z5868,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u71 (R Z347 u67 67) 71),Z3470,(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,⟨Z1331,Z5371,Z1331,Z1331⟩,Z2051,Z2867⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z3769,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨Z1508,Z5598,Z1508,Z1508⟩,(R u76 Z2275 76),Z3024⟩,⟨⟨(R u76 Z804 76),Z4430,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1592,Z5745,Z1592,Z1592⟩,Z2476,Z3176⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3294,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R u71 Z1175 71),Z5161,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1960,Z5890,Z1960,Z1960⟩,Z2770⟩,⟨⟨(R u71 Z388 71),Z3559,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1378,(R Z5436 u106 106),Z1378,Z1378⟩,Z2068,Z2891⟩,⟨⟨Z671,Z3823,Z671,Z671⟩,⟨Z1530,(R Z5636 u106 106),Z1530,Z1530⟩,(R u109 Z2317 109),Z3047⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4674,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5779,Z1610,Z1610⟩,(R u49 Z2499 49),Z3203⟩⟩,⟨⟨⟨Z262,Z3318,Z262,Z262⟩,⟨(R Z1256 u17 17),Z5263,(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R Z2001 u7 7),Z2801⟩,⟨⟨(R Z455 u75 75),Z3632,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5460,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u34 Z2144 34),Z2950⟩,⟨⟨Z712,Z3855,Z712,Z712⟩,⟨Z1549,Z5653,Z1549,Z1549⟩,(R u109 Z2363 109),Z3077⟩,⟨⟨(R u84 Z1008 84),Z4808,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1654,(R Z5818 u106 106),Z1654,Z1654⟩,(R u49 (R u34 Z2528 34) 49),Z3241⟩⟩,⟨⟨⟨Z294,Z3395,Z294,Z294⟩,⟨Z1304,Z5325,Z1304,Z1304⟩,Z2034,Z2830⟩,⟨⟨(R Z510 u106 106),Z3727,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1480,Z5502,Z1480,Z1480⟩,Z2243,(R Z2995 u106 106)⟩,⟨⟨(R u71 Z758 71),Z3891,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1573,Z5708,Z1573,Z1573⟩,(R u109 Z2424 109),Z3101⟩,⟨⟨(R u21 (R Z1045 u17 17) 21),Z4854,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z5847 u106 106),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u113 (R u99 Z2615 99) 113),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3282,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u85 85),Z5090,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u109 Z1899 109),Z5873,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2734⟩,⟨⟨(R u71 (R Z352 u67 67) 71),Z3508,(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,⟨Z1335,Z5378,Z1335,Z1335⟩,Z2055,Z2871⟩,⟨⟨(R u76 Z617 76),Z3787,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1514,(R Z5610 u106 106),Z1514,Z1514⟩,Z2285,Z3030⟩,⟨⟨(R u76 Z809 76),Z4454,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1596,Z5750,Z1596,Z1596⟩,Z2481,Z3188⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3301,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1213 84),Z5189,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1970,Z2777⟩,⟨⟨Z395,Z3582,Z395,Z395⟩,⟨(R Z1388 u75 75),Z5442,(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2073,(R u49 Z2902 49)⟩,⟨⟨Z685,Z3829,Z685,Z685⟩,⟨Z1535,Z5641,Z1535,Z1535⟩,(R u109 Z2322 109),Z3051⟩,⟨⟨(R u84 Z920 84),Z4706,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1627,Z5787,Z1627,Z1627⟩,(R u113 Z2508 113),Z3207⟩⟩,⟨⟨⟨Z270,Z3323,Z270,Z270⟩,⟨(R Z1261 u17 17),Z5281,(R Z1261 u17 17),(R Z1261 u17 17)⟩,Z2011,Z2809⟩,⟨⟨(R Z480 u12 12),Z3639,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5468,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2152,Z2965⟩,⟨⟨Z716,Z3861,Z716,Z716⟩,⟨Z1553,Z5662,Z1553,Z1553⟩,(R u45 Z2383 45),Z3082⟩,⟨⟨(R u84 Z1012 84),Z4827,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1658,Z5829,Z1658,Z1658⟩,(R u113 Z2550 113),Z3246⟩⟩,⟨⟨⟨Z298,Z3417,Z298,Z298⟩,⟨Z1315,Z5346,Z1315,Z1315⟩,Z2039,Z2837⟩,⟨⟨(R (R u11 Z534 11) u12 12),Z3733,(R (R u11 Z534 11) u12 12),(R (R u11 Z534 11) u12 12)⟩,⟨(R Z1495 u85 85),Z5507,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2253,Z2999⟩,⟨⟨(R Z773 u75 75),Z4258,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1577,Z5713,Z1577,Z1577⟩,Z2454,(R u45 Z3121 45)⟩,⟨⟨Z1076,Z4872,Z1076,Z1076⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5853,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,(R u84 Z2667 84),Z3266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3271,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1116,Z4894,Z1116,Z1116⟩,⟨(R u99 Z1849 99),Z5860,(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2675⟩,⟨⟨(R u71 Z334 71),Z3425,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1321,Z5364,Z1321,Z1321⟩,Z2044,Z2843⟩,⟨⟨(R u76 Z602 76),Z3760,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,(R Z2264 u12 12),Z3009⟩,⟨⟨Z791,Z4318,Z791,Z791⟩,⟨Z1583,Z5727,Z1583,Z1583⟩,Z2460,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3287,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u21 Z1144 21),Z5124,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1924,Z5881,Z1924,Z1924⟩,Z2757⟩,⟨⟨(R u71 Z380 71),Z3521,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1354,Z5392,Z1354,Z1354⟩,Z2060,Z2880⟩,⟨⟨(R u109 Z651 109),Z3814,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1520,Z5622,Z1520,Z1520⟩,(R u45 Z2297 45),Z3037⟩,⟨⟨Z818,Z4534,Z818,Z818⟩,⟨Z1601,Z5757,Z1601,Z1601⟩,Z2486,Z3196⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3311,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1221 84),Z5238,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z1975 u98 98),Z2784⟩,⟨⟨(R u1 Z414 1),Z3608,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1396 20),Z5448,(R u20 Z1396 20),(R u20 Z1396 20)⟩,Z2079,(R u113 Z2928 113)⟩,⟨⟨Z700,Z3847,Z700,Z700⟩,⟨Z1542,Z5646,Z1542,Z1542⟩,(R u109 Z2328 109),Z3056⟩,⟨⟨(R u84 Z971 84),Z4789,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1641,Z5804,Z1641,Z1641⟩,(R u113 Z2515 113),Z3216⟩⟩,⟨⟨⟨Z284,Z3331,Z284,Z284⟩,⟨Z1285,Z5312,Z1285,Z1285⟩,(R u99 Z2020 99),Z2815⟩,⟨⟨(R Z485 u12 12),Z3689,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u21 Z1455 21),Z5486,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u99 Z2217 99),Z2971⟩,⟨⟨Z721,Z3880,Z721,Z721⟩,⟨Z1560,Z5683,Z1560,Z1560⟩,(R u109 Z2411 109),Z3090⟩,⟨⟨(R u84 Z1018 84),Z4835,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5835,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u49 Z2586 49),Z3255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3275,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1120,Z4898,Z1120,Z1120⟩,⟨(R u99 Z1853 99),Z5865,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨(R u71 Z341 71),Z3460,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨Z1326,Z5368,Z1326,Z1326⟩,Z2048,Z2861⟩,⟨⟨(R u76 Z609 76),Z3764,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1505,Z5594,Z1505,Z1505⟩,(R Z2268 u12 12),Z3021⟩,⟨⟨(R Z800 u12 12),Z4366,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1588,(R Z5737 u106 106),Z1588,Z1588⟩,Z2470,Z3169⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z5148,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u34 Z1943 34),Z5887,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2762⟩,⟨⟨(R u71 Z384 71),Z3553,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1368,Z5414,Z1368,Z1368⟩,Z2065,Z2888⟩,⟨⟨(R u109 Z663 109),Z3820,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1525,(R Z5633 u106 106),Z1525,Z1525⟩,(R u109 Z2314 109),Z3043⟩,⟨⟨(R u76 Z822 76),Z4614,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1605,(R Z5772 u106 106),Z1605,Z1605⟩,(R u49 Z2492 49),Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3315,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1232,Z5243,Z1232,Z1232⟩,Z1985,Z2794⟩,⟨⟨(R u65 Z441 65),Z3613,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1425 84),Z5452,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u109 Z2121 109),(R u113 Z2937 113)⟩,⟨⟨Z708,Z3852,Z708,Z708⟩,⟨Z1546,Z5650,Z1546,Z1546⟩,(R u109 Z2357 109),Z3066⟩,⟨⟨(R u20 Z1005 20),Z4796,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1647,Z5813,Z1647,Z1647⟩,Z2522,Z3229⟩⟩,⟨⟨⟨Z289,Z3376,Z289,Z289⟩,⟨Z1294,Z5319,Z1294,Z1294⟩,Z2031,Z2822⟩,⟨⟨(R u76 Z496 76),Z3694,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1476,Z5499,Z1476,Z1476⟩,(R u99 Z2232 99),Z2985⟩,⟨⟨(R u11 Z743 11),Z3888,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨Z1569,Z5699,Z1569,Z1569⟩,(R u109 Z2421 109),Z3095⟩,⟨⟨(R u84 Z1022 84),Z4845,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1796 99),(R Z5844 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2612 113),Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3279,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1124 u85 85),Z5070,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1871,Z5869,Z1871,Z1871⟩,(R u113 Z2718 113)⟩,⟨⟨(R u71 (R Z348 u67 67) 71),Z3471,(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,⟨Z1332,Z5372,Z1332,Z1332⟩,Z2052,Z2868⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z3771,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨Z1509,Z5602,Z1509,Z1509⟩,Z2276,Z3025⟩,⟨⟨Z806,(R Z4442 u106 106),Z806,Z806⟩,⟨Z1593,Z5746,Z1593,Z1593⟩,Z2478,Z3184⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3295,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨(R Z1177 u85 85),Z5164,(R Z1177 u85 85),(R Z1177 u85 85)⟩,Z1964,Z2772⟩,⟨⟨(R u71 Z389 71),Z3560,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1380,Z5437,Z1380,Z1380⟩,Z2069,Z2892⟩,⟨⟨Z676,Z3824,Z676,Z676⟩,⟨Z1532,Z5638,Z1532,Z1532⟩,(R u109 Z2319 109),Z3048⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4694,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1616,Z5780,Z1616,Z1616⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3204⟩⟩,⟨⟨⟨Z263,Z3320,Z263,Z263⟩,⟨(R Z1257 u17 17),Z5264,(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R u99 Z2004 99),Z2804⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨(R u84 Z1435 84),Z5461,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u34 Z2145 34),Z2958⟩,⟨⟨Z713,Z3856,Z713,Z713⟩,⟨Z1550,Z5658,Z1550,Z1550⟩,(R u109 Z2364 109),Z3079⟩,⟨⟨(R u84 Z1009 84),Z4810,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1655,(R Z5819 u106 106),Z1655,Z1655⟩,(R u49 (R u34 Z2530 34) 49),Z3242⟩⟩,⟨⟨⟨Z295,Z3412,Z295,Z295⟩,⟨Z1307,Z5326,Z1307,Z1307⟩,Z2035,Z2834⟩,⟨⟨(R u11 Z529 11),Z3729,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨Z1485,Z5504,Z1485,Z1485⟩,Z2244,(R Z2996 u106 106)⟩,⟨⟨(R u71 Z759 71),Z3892,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1574,Z5709,Z1574,Z1574⟩,Z2435,Z3102⟩,⟨⟨(R u21 (R Z1046 u17 17) 21),Z4855,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z5848 u106 106),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R u113 (R u99 Z2617 99) 113),Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3283,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1129,Z5097,Z1129,Z1129⟩,⟨(R u109 Z1905 109),Z5875,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2748⟩,⟨⟨Z353,Z3509,Z353,Z353⟩,⟨Z1340,Z5382,Z1340,Z1340⟩,Z2056,Z2872⟩,⟨⟨(R u45 Z622 45),Z3792,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1515,Z5611,Z1515,Z1515⟩,(R u76 Z2286 76),Z3031⟩,⟨⟨(R u76 Z810 76),Z4458,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1597,Z5751,Z1597,Z1597⟩,Z2482,Z3189⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3302,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1214 84),Z5197,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R Z1971 u98 98),Z2780⟩,⟨⟨Z399,Z3598,Z399,Z399⟩,⟨(R Z1390 u75 75),Z5443,(R Z1390 u75 75),(R Z1390 u75 75)⟩,Z2074,(R u49 Z2908 49)⟩,⟨⟨Z688,Z3830,Z688,Z688⟩,⟨Z1536,Z5642,Z1536,Z1536⟩,(R u109 Z2323 109),Z3052⟩,⟨⟨(R u84 Z922 84),Z4772,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1633,Z5792,Z1633,Z1633⟩,(R u113 Z2510 113),Z3208⟩⟩,⟨⟨⟨Z271,Z3324,Z271,Z271⟩,⟨Z1262,Z5282,Z1262,Z1262⟩,(R u71 Z2012 71),Z2810⟩,⟨⟨(R Z481 u12 12),Z3641,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1447,Z5472,Z1447,Z1447⟩,(R u34 Z2154 34),Z2967⟩,⟨⟨Z717,Z3866,Z717,Z717⟩,⟨Z1554,Z5667,Z1554,Z1554⟩,(R u45 Z2386 45),Z3083⟩,⟨⟨(R u84 Z1013 84),Z4829,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u34 Z1723 34),Z5831,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u113 Z2553 113),Z3247⟩⟩,⟨⟨⟨Z299,Z3418,Z299,Z299⟩,⟨Z1317,Z5352,Z1317,Z1317⟩,Z2040,Z2838⟩,⟨⟨(R (R u11 Z535 11) u12 12),Z3741,(R (R u11 Z535 11) u12 12),(R (R u11 Z535 11) u12 12)⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,Z2254,Z3000⟩,⟨⟨Z777,Z4266,Z777,Z777⟩,⟨Z1578,Z5717,Z1578,Z1578⟩,Z2455,(R u109 Z3134 109)⟩,⟨⟨(R u21 Z1084 21),Z4879,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,(R u84 Z2670 84),Z3267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3272,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1117,Z4895,Z1117,Z1117⟩,⟨(R u99 Z1850 99),Z5861,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2681⟩,⟨⟨(R u71 Z335 71),Z3427,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1322,Z5365,Z1322,Z1322⟩,Z2045,Z2848⟩,⟨⟨(R u76 Z603 76),Z3761,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1501,Z5587,Z1501,Z1501⟩,(R Z2265 u12 12),Z3011⟩,⟨⟨Z792,Z4322,Z792,Z792⟩,⟨Z1584,Z5728,Z1584,Z1584⟩,Z2461,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3288,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u71 Z1163 71),Z5143,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u34 Z1936 34),Z5884,(R u34 Z1936 34),(R u34 Z1936 34)⟩,Z2758⟩,⟨⟨(R u71 Z381 71),Z3522,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u11 Z1355 11),Z5393,(R u11 Z1355 11),(R u11 Z1355 11)⟩,Z2061,Z2881⟩,⟨⟨(R u109 Z654 109),Z3816,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1521,Z5624,Z1521,Z1521⟩,(R u45 Z2311 45),Z3038⟩,⟨⟨Z819,Z4570,Z819,Z819⟩,⟨Z1602,(R Z5769 u106 106),Z1602,Z1602⟩,Z2487,Z3197⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3312,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1225 84),(R Z5240 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z1976 u98 98),Z2785⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3609,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u20 Z1405 20),Z5449,(R u20 Z1405 20),(R u20 Z1405 20)⟩,Z2080,(R u113 Z2930 113)⟩,⟨⟨Z702,Z3848,Z702,Z702⟩,⟨Z1543,Z5647,Z1543,Z1543⟩,(R u45 Z2330 45),Z3058⟩,⟨⟨(R Z988 u67 67),Z4790,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1642,Z5807,Z1642,Z1642⟩,(R u113 Z2517 113),Z3218⟩⟩,⟨⟨⟨Z285,Z3372,Z285,Z285⟩,⟨Z1286,Z5315,Z1286,Z1286⟩,(R u99 (R u71 Z2021 71) 99),Z2817⟩,⟨⟨(R u76 Z486 76),Z3690,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u21 Z1456 21),Z5487,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u99 Z2220 99),Z2972⟩,⟨⟨Z723,Z3881,Z723,Z723⟩,⟨Z1561,Z5695,Z1561,Z1561⟩,(R u109 Z2412 109),Z3091⟩,⟨⟨(R u84 Z1019 84),Z4839,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5836,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R Z2600 u35 35),Z3256⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3276,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1121,Z4899,Z1121,Z1121⟩,⟨Z1861,Z5866,Z1861,Z1861⟩,(R u113 Z2708 113)⟩,⟨⟨(R u71 Z342 71),Z3467,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨Z1327,Z5369,Z1327,Z1327⟩,Z2049,Z2864⟩,⟨⟨(R u76 Z610 76),Z3765,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1506,Z5595,Z1506,Z1506⟩,Z2273,Z3022⟩,⟨⟨(R Z802 u12 12),Z4402,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1590,Z5743,Z1590,Z1590⟩,Z2473,Z3171⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R Z5150 u106 106),Z1173,Z1173⟩,⟨Z1953,Z5888,Z1953,Z1953⟩,Z2763⟩,⟨⟨(R u71 Z386 71),Z3555,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1371,Z5415,Z1371,Z1371⟩,Z2066,Z2889⟩,⟨⟨(R u109 Z664 109),Z3821,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1527,(R Z5634 u106 106),Z1527,Z1527⟩,(R u109 Z2315 109),Z3044⟩,⟨⟨Z827,Z4630,Z827,Z827⟩,⟨Z1606,(R Z5773 u106 106),Z1606,Z1606⟩,(R u49 Z2495 49),Z3201⟩⟩,⟨⟨⟨Z247,Z3316,Z247,Z247⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,(R Z1998 u35 35),Z2795⟩,⟨⟨(R u65 Z449 65),Z3614,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5453,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u109 Z2122 109),(R u113 Z2939 113)⟩,⟨⟨Z709,Z3853,Z709,Z709⟩,⟨Z1547,Z5651,Z1547,Z1547⟩,(R u109 Z2358 109),Z3069⟩,⟨⟨(R u20 Z1006 20),Z4801,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1648,Z5814,Z1648,Z1648⟩,(R u49 (R u34 Z2525 34) 49),Z3234⟩⟩,⟨⟨⟨Z290,Z3378,Z290,Z290⟩,⟨Z1295,Z5322,Z1295,Z1295⟩,Z2032,Z2823⟩,⟨⟨(R u76 Z497 76),Z3725,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1477,Z5500,Z1477,Z1477⟩,(R Z2238 u75 75),(R Z2993 u106 106)⟩,⟨⟨(R Z748 u7 7),Z3889,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨Z1570,Z5704,Z1570,Z1570⟩,(R u109 Z2422 109),Z3099⟩,⟨⟨(R u21 Z1025 21),Z4850,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u99 Z1797 99),(R Z5845 u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 (R u99 Z2613 99) 113),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1125 u85 85),Z5077,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u45 Z1873 45),Z5870,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z3473,(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,⟨Z1333,(R Z5375 u106 106),Z1333,Z1333⟩,Z2053,Z2869⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z3773,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1510,Z5605,Z1510,Z1510⟩,(R u76 Z2277 76),Z3026⟩,⟨⟨Z807,Z4446,Z807,Z807⟩,⟨Z1594,Z5748,Z1594,Z1594⟩,Z2479,Z3185⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3296,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1201 20),(R Z5175 u106 106),(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z1965,Z2774⟩,⟨⟨Z393,Z3561,Z393,Z393⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,Z2070,Z2893⟩,⟨⟨Z682,Z3825,Z682,Z682⟩,⟨Z1533,Z5639,Z1533,Z1533⟩,(R u109 Z2320 109),Z3049⟩,⟨⟨(R u20 Z897 20),Z4698,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1619,Z5781,Z1619,Z1619⟩,(R u113 Z2506 113),Z3205⟩⟩,⟨⟨⟨Z268,Z3321,Z268,Z268⟩,⟨(R Z1259 u17 17),Z5266,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2006,Z2807⟩,⟨⟨Z476,Z3635,Z476,Z476⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5462,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u34 Z2150 34),Z2959⟩,⟨⟨Z714,Z3857,Z714,Z714⟩,⟨Z1551,Z5659,Z1551,Z1551⟩,(R u109 Z2365 109),Z3080⟩,⟨⟨(R u84 Z1010 84),Z4811,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1656,(R Z5820 u106 106),Z1656,Z1656⟩,(R u49 (R u34 Z2532 34) 49),Z3243⟩⟩,⟨⟨⟨Z296,Z3413,Z296,Z296⟩,⟨Z1308,Z5329,Z1308,Z1308⟩,Z2037,Z2835⟩,⟨⟨(R u11 Z531 11),Z3730,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1486,Z5505,Z1486,Z1486⟩,Z2245,(R Z2997 u106 106)⟩,⟨⟨(R u71 Z764 71),Z3990,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1575,(R Z5710 u106 106),Z1575,Z1575⟩,Z2452,Z3103⟩,⟨⟨(R u21 (R Z1048 u17 17) 21),Z4857,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),(R Z5849 u106 106),(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,(R u20 Z2646 20),Z3264⟩⟩⟩,⟨⟨⟨⟨Z35,Z3284,Z35,Z35⟩,⟨(R u21 Z1131 21),Z5101,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u109 Z1906 109),Z5877,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2749⟩,⟨⟨Z368,Z3515,Z368,Z368⟩,⟨Z1341,Z5385,Z1341,Z1341⟩,Z2057,Z2874⟩,⟨⟨(R u45 Z633 45),Z3810,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1517,Z5612,Z1517,Z1517⟩,(R u76 Z2287 76),Z3032⟩,⟨⟨Z813,Z4494,Z813,Z813⟩,⟨Z1598,Z5752,Z1598,Z1598⟩,Z2483,Z3191⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3304,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1215 84),Z5217,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z1972 u98 98),Z2781⟩,⟨⟨Z405,Z3599,Z405,Z405⟩,⟨(R Z1391 u75 75),Z5444,(R Z1391 u75 75),(R Z1391 u75 75)⟩,Z2075,(R u113 Z2921 113)⟩,⟨⟨Z689,Z3842,Z689,Z689⟩,⟨Z1538,Z5643,Z1538,Z1538⟩,(R u109 Z2324 109),Z3053⟩,⟨⟨(R u84 Z923 84),Z4781,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1634,Z5793,Z1634,Z1634⟩,(R u113 Z2511 113),Z3209⟩⟩,⟨⟨⟨Z272,Z3325,Z272,Z272⟩,⟨Z1264,Z5303,Z1264,Z1264⟩,(R u71 Z2013 71),Z2811⟩,⟨⟨(R Z482 u12 12),Z3654,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1448,Z5477,Z1448,Z1448⟩,(R u34 Z2156 34),Z2968⟩,⟨⟨Z718,Z3868,Z718,Z718⟩,⟨Z1555,Z5668,Z1555,Z1555⟩,(R u45 Z2396 45),Z3084⟩,⟨⟨(R u84 Z1015 84),(R Z4831 u106 106),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u34 Z1724 34),Z5832,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u113 Z2555 113),Z3248⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3420,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1318,Z5359,Z1318,Z1318⟩,Z2041,Z2839⟩,⟨⟨(R (R u11 Z536 11) u12 12),Z3756,(R (R u11 Z536 11) u12 12),(R (R u11 Z536 11) u12 12)⟩,⟨(R Z1497 u85 85),(R Z5514 u106 106),(R Z1497 u85 85),(R Z1497 u85 85)⟩,Z2256,Z3002⟩,⟨⟨Z781,Z4270,Z781,Z781⟩,⟨Z1579,Z5720,Z1579,Z1579⟩,Z2456,(R u109 Z3139 109)⟩,⟨⟨(R u21 Z1085 21),(R Z4885 u106 106),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u34 Z1829 34),Z5855,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u84 Z2672 84),Z3268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3273,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1118,Z4896,Z1118,Z1118⟩,⟨(R u99 Z1851 99),Z5863,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u71 Z336 71),Z3428,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1323,(R Z5366 u106 106),Z1323,Z1323⟩,Z2046,Z2854⟩,⟨⟨(R u76 Z604 76),Z3762,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1502,Z5588,Z1502,Z1502⟩,(R Z2266 u12 12),Z3012⟩,⟨⟨(R Z798 u12 12),Z4330,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1585,(R Z5733 u106 106),Z1585,Z1585⟩,Z2468,Z3153⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3289,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1164,Z5144,Z1164,Z1164⟩,⟨(R u34 Z1937 34),Z5885,(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2759⟩,⟨⟨(R u71 Z382 71),Z3524,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u11 Z1357 11),Z5405,(R u11 Z1357 11),(R u11 Z1357 11)⟩,Z2062,Z2882⟩,⟨⟨(R u109 Z657 109),Z3817,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1522,Z5629,Z1522,Z1522⟩,(R u45 Z2312 45),Z3041⟩,⟨⟨(R u76 Z820 76),Z4574,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1603,(R Z5770 u106 106),Z1603,Z1603⟩,(R u49 Z2490 49),Z3198⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3313,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1226 84),Z5241,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1977,Z2786⟩,⟨⟨(R u65 Z437 65),Z3610,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1417 u12 12),Z5450,(R Z1417 u12 12),(R Z1417 u12 12)⟩,Z2081,(R u113 Z2933 113)⟩,⟨⟨Z703,Z3849,Z703,Z703⟩,⟨Z1544,Z5648,Z1544,Z1544⟩,(R u45 Z2331 45),Z3059⟩,⟨⟨(R u20 Z1002 20),Z4794,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1645,Z5811,Z1645,Z1645⟩,(R u113 Z2519 113),Z3220⟩⟩,⟨⟨⟨Z286,Z3373,Z286,Z286⟩,⟨Z1287,Z5316,Z1287,Z1287⟩,(R u99 (R u71 Z2022 71) 99),Z2818⟩,⟨⟨(R u76 Z488 76),Z3691,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u21 Z1458 21),(R Z5492 u106 106),(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u99 Z2223 99),Z2973⟩,⟨⟨Z724,Z3885,Z724,Z724⟩,⟨Z1563,Z5697,Z1563,Z1563⟩,(R u109 Z2419 109),Z3092⟩,⟨⟨(R u84 Z1020 84),Z4841,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5839 u106 106),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u113 Z2603 113),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3277,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,Z4900,Z1122,Z1122⟩,⟨Z1862,Z5867,Z1862,Z1862⟩,(R u113 Z2712 113)⟩,⟨⟨(R u71 Z346 71),Z3469,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1330,Z5370,Z1330,Z1330⟩,Z2050,Z2865⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3767,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1507,Z5597,Z1507,Z1507⟩,Z2274,Z3023⟩,⟨⟨(R Z803 u12 12),Z4422,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1591,Z5744,Z1591,Z1591⟩,Z2474,Z3173⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3293,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u71 Z1174 71),Z5156,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1954,Z5889,Z1954,Z1954⟩,Z2768⟩,⟨⟨(R u71 Z387 71),Z3557,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1374,Z5416,Z1374,Z1374⟩,Z2067,Z2890⟩,⟨⟨Z665,Z3822,Z665,Z665⟩,⟨Z1529,(R Z5635 u106 106),Z1529,Z1529⟩,(R u109 Z2316 109),Z3046⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4638,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1609,Z5774,Z1609,Z1609⟩,(R u49 Z2496 49),Z3202⟩⟩,⟨⟨⟨Z261,Z3317,Z261,Z261⟩,⟨Z1236,Z5245,Z1236,Z1236⟩,(R (R Z1999 u7 7) u35 35),Z2796⟩,⟨⟨(R u65 Z452 65),Z3620,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),Z5459,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2133 u97 97) u106 106),Z2946⟩,⟨⟨Z711,Z3854,Z711,Z711⟩,⟨Z1548,Z5652,Z1548,Z1548⟩,(R u109 Z2359 109),Z3073⟩,⟨⟨(R u84 Z1007 84),Z4802,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1653,Z5815,Z1653,Z1653⟩,(R u49 Z2527 49),Z3238⟩⟩,⟨⟨⟨Z291,Z3380,Z291,Z291⟩,⟨Z1298,Z5323,Z1298,Z1298⟩,Z2033,Z2827⟩,⟨⟨(R u76 Z499 76),Z3726,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1479,Z5501,Z1479,Z1479⟩,Z2242,Z2994⟩,⟨⟨(R u71 Z752 71),Z3890,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1572,Z5705,Z1572,Z1572⟩,(R u109 Z2423 109),Z3100⟩,⟨⟨(R u21 (R Z1044 u17 17) 21),Z4851,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u99 Z1808 99),(R Z5846 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u113 Z2614 113),Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3281,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1126 u85 85),Z5086,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z1894 u33 33),Z5871,(R Z1894 u33 33),(R Z1894 u33 33)⟩,(R Z2731 u85 85)⟩,⟨⟨(R u71 (R Z351 u67 67) 71),Z3488,(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,⟨Z1334,Z5377,Z1334,Z1334⟩,Z2054,Z2870⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z3774,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1512,Z5607,Z1512,Z1512⟩,(R u76 Z2278 76),Z3029⟩,⟨⟨(R u76 Z808 76),Z4450,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1595,Z5749,Z1595,Z1595⟩,Z2480,Z3186⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3298,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1209 84),Z5183,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z1966,Z2776⟩,⟨⟨Z394,Z3564,Z394,Z394⟩,⟨Z1385,Z5441,Z1385,Z1385⟩,Z2072,(R u49 Z2895 49)⟩,⟨⟨Z683,Z3826,Z683,Z683⟩,⟨Z1534,Z5640,Z1534,Z1534⟩,(R u109 Z2321 109),Z3050⟩,⟨⟨(R Z908 u17 17),Z4702,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1622,Z5785,Z1622,Z1622⟩,(R u113 Z2507 113),Z3206⟩⟩,⟨⟨⟨Z269,Z3322,Z269,Z269⟩,⟨(R Z1260 u17 17),Z5267,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u99 (R u71 Z2010 71) 99),Z2808⟩,⟨⟨Z478,Z3637,Z478,Z478⟩,⟨(R u84 Z1438 84),Z5463,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u34 Z2151 34),Z2962⟩,⟨⟨Z715,Z3860,Z715,Z715⟩,⟨Z1552,Z5661,Z1552,Z1552⟩,(R Z2381 u106 106),Z3081⟩,⟨⟨(R u84 Z1011 84),Z4812,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1657,Z5828,Z1657,Z1657⟩,(R u113 Z2549 113),Z3244⟩⟩,⟨⟨⟨Z297,Z3415,Z297,Z297⟩,⟨Z1314,Z5341,Z1314,Z1314⟩,Z2038,Z2836⟩,⟨⟨(R (R u11 Z533 11) u12 12),Z3732,(R (R u11 Z533 11) u12 12),(R (R u11 Z533 11) u12 12)⟩,⟨(R Z1494 u85 85),Z5506,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2248,(R Z2998 u106 106)⟩,⟨⟨(R u71 Z770 71),Z3998,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1576,Z5712,Z1576,Z1576⟩,Z2453,Z3104⟩,⟨⟨(R u21 (R Z1049 u17 17) 21),Z4858,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),(R Z5851 u106 106),(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,(R u20 Z2648 20),Z3265⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3285,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u21 Z1133 21),(R Z5120 u106 106),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u109 Z1912 109),Z5879,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2755⟩,⟨⟨(R Z375 u7 7),Z3517,(R Z375 u7 7),(R Z375 u7 7)⟩,⟨(R u11 Z1351 11),Z5386,(R u11 Z1351 11),(R u11 Z1351 11)⟩,Z2058,Z2876⟩,⟨⟨(R u45 Z634 45),Z3811,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5616,Z1518,Z1518⟩,(R u76 Z2288 76),Z3033⟩,⟨⟨(R u76 Z814 76),Z4498,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1599,(R Z5754 u106 106),Z1599,Z1599⟩,Z2484,Z3193⟩⟩,⟨⟨⟨Z194,Z3306,Z194,Z194⟩,⟨(R u84 Z1219 84),Z5218,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z1973 u98 98),Z2782⟩,⟨⟨Z406,Z3601,Z406,Z406⟩,⟨(R Z1392 u75 75),Z5445,(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2077,(R u113 Z2924 113)⟩,⟨⟨Z691,Z3843,Z691,Z691⟩,⟨Z1539,Z5644,Z1539,Z1539⟩,(R u109 Z2325 109),Z3054⟩,⟨⟨Z934,Z4784,Z934,Z934⟩,⟨Z1635,(R Z5799 u106 106),Z1635,Z1635⟩,(R u113 Z2512 113),Z3210⟩⟩,⟨⟨⟨Z273,Z3326,Z273,Z273⟩,⟨Z1282,Z5304,Z1282,Z1282⟩,(R u99 Z2015 99),Z2812⟩,⟨⟨(R Z483 u12 12),Z3668,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u21 Z1449 21),Z5480,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2189,Z2969⟩,⟨⟨Z719,Z3874,Z719,Z719⟩,⟨Z1556,Z5676,Z1556,Z1556⟩,(R u109 Z2409 109),Z3085⟩,⟨⟨(R u84 Z1016 84),Z4832,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u34 Z1726 34),Z5833,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u113 Z2557 113),Z3250⟩⟩,⟨⟨⟨(R u71 Z329 71),Z3422,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1319,Z5361,Z1319,Z1319⟩,Z2042,Z2840⟩,⟨⟨(R (R u11 Z537 11) u12 12),Z3758,(R (R u11 Z537 11) u12 12),(R (R u11 Z537 11) u12 12)⟩,⟨(R Z1498 u85 85),Z5516,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2259,Z3005⟩,⟨⟨Z785,Z4274,Z785,Z785⟩,⟨Z1580,Z5721,Z1580,Z1580⟩,Z2458,(R u109 Z3141 109)⟩,⟨⟨(R u21 Z1086 21),(R Z4886 u106 106),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u34 Z1831 34),Z5856,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u84 Z2673 84),Z3269⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529665 ok529665)
