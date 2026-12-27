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
private def s525267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 7315365933) (lf 3178881) (lf 7315365933) (lf 7315365933)) (node (lf 9445602264933595480224) (lf 9298239971626505338924) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1990885) (lf 1933420) (lf 1990885) (lf 1990885))) (node (node (lf 148439304486928) (lf 70927023808577) (lf 148439304486928) (lf 148439304486928)) (node (lf 64325524299827) (lf 7084261372214724771856) (lf 64325524299827) (lf 64325524299827)) (node (lf 6376005711) (lf 9150666020136072118318) (lf 6376005711) (lf 6376005711)) (lf 132507057873101)) (node (node (lf 118759605141640) (lf 3293455) (lf 118759605141640) (lf 118759605141640)) (node (lf 105016045559987) (lf 8855247889082935050268) (lf 105016045559987) (lf 105016045559987)) (node (lf 12470512451469814947858) (lf 8265006138411358617658) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 111225898279995991998988336)) (node (node (lf 123705863954589) (lf 3260753) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956087) (lf 9298023791147809767454) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956932425629850) (lf 9150593976835685220424) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 113038991888536552793096246))) (node (node (node (lf 106501) (lf 141304224653533) (lf 106501) (lf 106501)) (node (lf 401455) (lf 819749701120606252) (lf 401455) (lf 401455)) (node (lf 15503843529) (lf 7527109347266800336942) (lf 15503843529) (lf 15503843529)) (lf 1099008067021611172)) (node (node (lf 114910844690577) (lf 116061638510497148659564608) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915996881045) (lf 8855220860888101011472) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523155985) (lf 1008905279020630068) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368016167084)) (node (node (lf 85835946946058649289785356) (lf 3490077) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 1008892084881096732) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577650899) (lf 8855446063959214129210) (lf 16577650899) (lf 16577650899)) (lf 8892402629997261095088)) (node (node (lf 1368227) (lf 3490145) (lf 1368227) (lf 1368227)) (node (lf 106115691405495) (lf 8855364983772758523934) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114603743) (lf 9150593979034708475980) (lf 17114603743) (lf 17114603743)) (lf 9372063017957968363702))) (node (node (node (lf 10403029131) (lf 70927023726655) (lf 10403029131) (lf 10403029131)) (node (lf 12953460911) (lf 900819991971561526) (lf 12953460911) (lf 12953460911)) (node (lf 14027399305) (lf 9150449847353957941294) (lf 14027399305) (lf 14027399305)) (lf 7584161865)) (node (node (lf 1220629) (lf 141303956250849) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 7527172381168909221904) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192721) (lf 7896107283534492270646) (lf 62128917192721) (lf 62128917192721)) (lf 110621361578709332299202606)) (node (node (lf 121508719730829) (lf 3326251) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 7084333437505344225310) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12691900407449987498068) (lf 1080969471202066496) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 16309182643)) (node (node (lf 860209) (lf 3244399) (lf 860209) (lf 860209)) (node (lf 105015642808479) (lf 9372062969021915398174) (lf 105015642808479) (lf 105015642808479)) (node (lf 106390194929471084095471648) (lf 1117010363385823316) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 113643749955258445145505848))) (node (node (node (lf 112709673787525) (lf 140204310388927) (lf 112709673787525) (lf 112709673787525)) (node (lf 11289920813158069854226) (lf 1008919577168183374) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6241755149) (lf 8265069182209072152622) (lf 6241755149) (lf 6241755149)) (lf 15906726091)) (node (node (lf 5838921759) (lf 3293443) (lf 5838921759) (lf 5838921759)) (node (lf 16711622839) (lf 9150593946049359642640) (lf 16711622839) (lf 16711622839)) (node (lf 132505178595473) (lf 1135007169977679926) (lf 132505178595473) (lf 132505178595473)) (lf 140203773255855)) (node (node (lf 1318945) (lf 3326271) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 819741999237611550) (lf 103915996946589) (lf 103915996946589)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1135043461982863588)) (node (node (lf 1908913) (lf 3211639) (lf 1908913) (lf 1908913)) (node (lf 96718788228421268288241696) (lf 8855274919476792344620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 141302345375905) (lf 9150666047623862812768) (lf 141302345375905) (lf 141302345375905)) (lf 9445854497302812360888)))) (node (node (node (node (lf 1204357) (lf 68727329366109) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 3309953) (lf 103915728511117) (lf 103915728511117)) (node (lf 6778626121) (lf 7084360467899201519662) (lf 6778626121) (lf 6778626121)) (node (lf 1925283) (lf 2097280) (lf 1925283) (lf 1925283))) (node (node (lf 148439304618014) (lf 70926889590897) (lf 148439304618014) (lf 148439304618014)) (node (lf 93091568025198314593222676) (lf 8855148803294062952464) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448523) (lf 9372062977818008420398) (lf 14027448523) (lf 14027448523)) (lf 130307900154029)) (node (node (lf 12550643867) (lf 3195157) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 8855274910680699322396) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852466261) (lf 8265042167208377647162) (lf 7852466261) (lf 7852466261)) (lf 132507192107217)) (node (node (lf 106113677910161) (lf 3178841) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576148511) (lf 8265042151815214858270) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 9372026963314640552008) (lf 15101305037) (lf 15101305037)) (lf 136905775538391))) (node (node (node (lf 10000343173) (lf 139104664527037) (lf 10000343173) (lf 10000343173)) (node (lf 909359) (lf 1008900885470511148) (lf 909359) (lf 909359)) (node (lf 126458200178888) (lf 8264979110216524578862) (lf 126458200178888) (lf 126458200178888)) (lf 7449927719)) (node (node (lf 936845490254913672) (lf 141304359002361) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 9002857885867424759972) (lf 8264952072126085890064) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192783) (lf 8855446060660679245876) (lf 62128917192783) (lf 62128917192783)) (lf 9298240007367613317292)) (node (node (lf 103914654638235) (lf 3277089) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 9150548916650155622428) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287348821) (lf 9298276008120105762874) (lf 53332287348821) (lf 53332287348821)) (lf 1990771)) (node (node (lf 12148121765) (lf 3228003) (lf 12148121765) (lf 12148121765)) (node (lf 106115691372719) (lf 1116979577060229150) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967038111) (lf 9372026965513663807564) (lf 14967038111) (lf 14967038111)) (lf 9372058511608756486326))) (node (node (node (lf 24740957921293) (lf 115457138711701987074490430) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 1116992774085738550) (lf 11879686289) (lf 11879686289)) (node (lf 1663051) (lf 7600959373956556062766) (lf 1663051) (lf 1663051)) (lf 16712016101)) (node (node (lf 10182981046450943836164) (lf 9482770506747171569856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 9371846788543219826704) (lf 135801968418983) (lf 135801968418983)) (node (lf 101553901350691461298487312) (lf 918834385179476022) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507192090799)) (node (node (lf 1302559) (lf 3227955) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 783713202218582046) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709622509769) (lf 9150548936441364922432) (lf 123709622509769) (lf 123709622509769)) (lf 66528305913909)) (node (node (lf 89464347826477860477239304) (lf 3342703) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 7084410014100092207262) (lf 7527055302971760164908) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345490649) (lf 1117024657037197396) (lf 141302345490649) (lf 141302345490649)) (lf 136905775554745))) (node (node (node (lf 112711552966797) (lf 9445881521099734106302) (lf 112711552966797) (lf 112711552966797)) (node (lf 100617462112403) (lf 1008923975214694486) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306960662733) (lf 9371873826633658515502) (lf 130306960662733) (lf 130306960662733)) (lf 1941613)) (node (node (lf 152837888065566) (lf 3416479) (lf 152837888065566) (lf 152837888065566)) (node (lf 1581241) (lf 9298239956233342550032) (lf 1581241) (lf 1581241)) (node (lf 132506252353741) (lf 9150548930943806783542) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762365821102)) (node (node (lf 35736342749201) (lf 3506497) (lf 35736342749201) (lf 35736342749201)) (node (lf 7084401006900703232156) (lf 9150404802561591132190) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2056413) (lf 927851480038883400) (lf 2056413) (lf 2056413)) (lf 1135041812513980596)) (node (node (lf 8560118009300832780424) (lf 3309943) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 106115691421857) (lf 864785692092792876) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746397716005126304) (lf 9372063005305799114848) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9445854496202495295672)))) (node (node (node (node (lf 1335431) (lf 141304224768237) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 1080953530431176720) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704884229) (lf 819750795330633774) (lf 5704884229) (lf 5704884229)) (lf 7852630117)) (node (node (lf 5436088337) (lf 70926889525313) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995733) (lf 7084324422609508073488) (lf 103915996995733) (lf 103915996995733)) (node (lf 131406606508239) (lf 7896026217641687826484) (lf 131406606508239) (lf 131406606508239)) (lf 139104396091597)) (node (node (lf 12550627475) (lf 3326229) (lf 12550627475) (lf 12550627475)) (node (lf 1126004373065261234) (lf 7527172387765978988572) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7852433429) (lf 9371864826031473524794) (lf 7852433429) (lf 7852433429)) (lf 141303419363537)) (node (node (lf 106113677893777) (lf 3293529) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672799) (lf 9371846796239801221150) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832738461) (lf 9298086866831360507980) (lf 14832738461) (lf 14832738461)) (lf 136905775440087))) (node (node (node (lf 1368199) (lf 9445872513900345131196) (lf 1368199) (lf 1368199)) (node (lf 104465417232550) (lf 918829992434565166) (lf 104465417232550) (lf 104465417232550)) (node (lf 126458200178822) (lf 9371783754641110941742) (lf 126458200178822) (lf 126458200178822)) (lf 1908967)) (node (node (lf 3422724115) (lf 141304358969569) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8264979093723850162192) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 8264979114614571089974) (lf 62127843418185) (lf 62127843418185)) (lf 69826572574799)) (node (node (lf 88521223348365) (lf 3408169) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 7084324430306089467934) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526963769431) (lf 9371846814931498893376) (lf 66526963769431) (lf 66526963769431)) (lf 16577896691)) (node (node (lf 1324114369164197927) (lf 3178861) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 140200686117039) (lf 9371909846634584522782) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 8855446074954330406990) (lf 1843297) (lf 1843297)) (lf 66528440393785))) (node (node (node (lf 9887652997286160605188) (lf 141304358953183) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174686353) (lf 1008911880586788928) (lf 16174686353) (lf 16174686353)) (node (lf 15772278987) (lf 9150485876150976970798) (lf 15772278987) (lf 15772278987)) (lf 16712016073)) (node (node (lf 12147925139) (lf 3162371) (lf 12147925139) (lf 12147925139)) (node (lf 1107986675685277862) (lf 8855355968876922372112) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709085573325) (lf 9298077847537477845046) (lf 123709085573325) (lf 123709085573325)) (lf 140203907735727)) (node (node (lf 516127) (lf 3391797) (lf 516127) (lf 516127)) (node (lf 139100906021045) (lf 9150368773764572102686) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384969) (lf 9371954901322555981888) (lf 14564384969) (lf 14564384969)) (lf 112434676557187077582258228)) (node (node (lf 1368201) (lf 3482023) (lf 1368201) (lf 1368201)) (node (lf 9371810785588483047582) (lf 9297942734051098345516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709890961617) (lf 8855446079352376918102) (lf 123709890961617) (lf 123709890961617)) (lf 136905775456473))) (node (node (node (lf 7527046286980976582794) (lf 9408965512754617893054) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6863008549520194945170) (lf 1144037461594194016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1062970472298815690) (lf 1144009971320127534) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 68727060930605)) (node (node (lf 14563942549) (lf 3244301) (lf 14563942549) (lf 14563942549)) (node (lf 34638710399027) (lf 6420241642551826022428) (lf 34638710399027) (lf 34638710399027)) (node (lf 132505178546321) (lf 9150593966940080570422) (lf 132505178546321) (lf 132505178546321)) (lf 70926084202605)) (node (node (lf 53330676293661) (lf 3260741) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298010295745849426076) (lf 8855274911780210950174) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 2056415) (lf 1080973869248577608) (lf 2056415) (lf 2056415)) (lf 69827109511223)) (node (node (lf 1342130966965370924) (lf 3187075) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 141300197744801) (lf 9150449846254446313516) (lf 141300197744801) (lf 141300197744801)) (node (lf 876645) (lf 1146892) (lf 876645) (lf 876645)) (lf 16980599027)))) (node (node (node (node (lf 729663413244969092) (lf 139105067180221) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1062952877965025444) (lf 864780749256523806) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1459221260487163908) (lf 9297978763947629002798) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 16443580645)) (node (node (lf 88520417976457) (lf 70926620958785) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573461) (lf 7084333429808762830864) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 918833285667848244) (lf 1712209) (lf 1712209)) (lf 139104127590573)) (node (node (lf 18143888187405) (lf 3277079) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078618) (lf 8855355975473992138780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804250415315) (lf 1116994970223018042) (lf 135804250415315) (lf 135804250415315)) (lf 132507057660081)) (node (node (lf 15100813457) (lf 3318163) (lf 15100813457) (lf 15100813457)) (node (lf 96114251527134608856891422) (lf 9150503881753393463326) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6376054815) (lf 1117004865827668044) (lf 6376054815) (lf 6376054815)) (lf 135805995245751))) (node (node (node (lf 13490004101) (lf 9445872510601273245884) (lf 13490004101) (lf 13490004101)) (node (lf 130854635823270) (lf 918833290969448500) (lf 130854635823270) (lf 130854635823270)) (node (lf 5973286921) (lf 864786791604420654) (lf 5973286921) (lf 5973286921)) (lf 2023655)) (node (node (lf 14161191059) (lf 141304224751857) (lf 14161191059) (lf 14161191059)) (node (lf 3691405351) (lf 8855301925681393827856) (lf 3691405351) (lf 3691405351)) (node (lf 62127843418129) (lf 864791189650931766) (lf 62127843418129) (lf 62127843418129)) (lf 110621361578709332567834702)) (node (node (lf 121506840682637) (lf 3195179) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661785629) (lf 9297933719155262193694) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526426865737) (lf 9371864829330008408128) (lf 66526426865737) (lf 66526426865737)) (lf 16846348531)) (node (node (lf 12282290311) (lf 3309933) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866551) (lf 9150666011339979096094) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332287299617) (lf 9298239990318203011150) (lf 53332287299617) (lf 53332287299617)) (lf 66528306077785))) (node (node (node (lf 9887797121271134789636) (lf 140204578889967) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 63225878454323) (lf 1144024267454660680) (lf 63225878454323) (lf 63225878454323)) (node (lf 5167996941) (lf 8855355985369596788782) (lf 5167996941) (lf 5167996941)) (lf 893035)) (node (node (lf 810733704834072708) (lf 3227907) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11511308769138242404404) (lf 9150512881256066826256) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 132505178595529) (lf 963870381587464246) (lf 132505178595529) (lf 132505178595529)) (lf 131407411798191)) (node (node (lf 122056529404058) (lf 3162431) (lf 122056529404058) (lf 122056529404058)) (node (lf 106115557138589) (lf 7527082316872943042590) (lf 106115557138589) (lf 106115557138589)) (node (lf 16711950553) (lf 9298276011418640646208) (lf 16711950553) (lf 16711950553)) (lf 139104933028083)) (node (node (lf 1351817) (lf 3277173) (lf 1351817) (lf 1351817)) (node (lf 70922862583869) (lf 7084369473998944649260) (lf 70922862583869) (lf 70922862583869)) (node (lf 123709890896033) (lf 9298239994716249522262) (lf 123709890896033) (lf 123709890896033)) (lf 136905641107641))) (node (node (node (lf 5301854225) (lf 70927023841377) (lf 5301854225) (lf 5301854225)) (node (lf 8929061901273685835922) (lf 6420178585559972954128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1062970472097464460) (lf 8855446057362144362542) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 110016824881924623630434348)) (node (node (lf 101165808386184) (lf 3162383) (lf 101165808386184) (lf 101165808386184)) (node (lf 8254890043) (lf 8264925057125391384604) (lf 8254890043) (lf 8254890043)) (node (lf 8855378520966094717072) (lf 9372062982216054931510) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 70926084202545)) (node (node (lf 10625756967207516225552) (lf 3359055) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244527) (lf 864777995511398430) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 8855401035659521736776) (lf 1728667) (lf 1728667)) (lf 69826975031351)) (node (node (lf 1417261) (lf 3359103) (lf 1417261) (lf 1417261)) (node (lf 141300197695649) (lf 9150548925446248644652) (lf 141300197695649) (lf 141300197695649)) (node (lf 942187) (lf 1540156) (lf 942187) (lf 942187)) (lf 17114816747))))) (node (node (node (node (node (lf 17314234372) (lf 70926889558125) (lf 17314234372) (lf 17314234372)) (node (lf 7315234829) (lf 3211649) (lf 7315234829) (lf 7315234829)) (node (lf 9445602264933327044768) (lf 9372026947921477763116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925351) (lf 1949806) (lf 1925351) (lf 1925351))) (node (node (lf 148439304618000) (lf 70927023743073) (lf 148439304618000) (lf 148439304618000)) (node (lf 64324987412501) (lf 7526983229984559317008) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449747535) (lf 9298239972726016966702) (lf 7449747535) (lf 7449747535)) (lf 132507057873069)) (node (node (lf 972878685320413320) (lf 3326223) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105016045559963) (lf 819740899725983772) (lf 105016045559963) (lf 105016045559963)) (node (lf 16309215443) (lf 8855301948771138011194) (lf 16309215443) (lf 16309215443)) (lf 111225898279995991730552880)) (node (node (lf 10805829777) (lf 3293521) (lf 10805829777) (lf 10805829777)) (node (lf 35738356146207) (lf 9371810767442782191646) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 9298167929425630068808) (lf 6510321749) (lf 6510321749)) (lf 113039213253971785714155574))) (node (node (node (lf 172037) (lf 141304224653501) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 837764099630121004) (lf 7449485359) (lf 7449485359)) (node (lf 13893181575) (lf 7600896323561772761134) (lf 13893181575) (lf 13893181575)) (lf 1892455)) (node (node (lf 936836693155217544) (lf 116061638510497148122693696) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702859460757) (lf 9150368766067990708240) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412361) (lf 1080962874132299828) (lf 53331750412361) (lf 53331750412361)) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736230924) (lf 3178785) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 1080949679992766492) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577716439) (lf 9150593969139103825978) (lf 16577716439) (lf 16577716439)) (lf 9445818464107209818288)) (node (node (lf 1466531) (lf 3514795) (lf 1466531) (lf 1466531)) (node (lf 106115691405487) (lf 9150512888952648220702) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 9371954907919625748556) (lf 15101321375) (lf 15101321375)) (lf 9372063017957968232630))) (node (node (node (lf 13624254603) (lf 69826975227967) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 918834390481076278) (lf 11879702673) (lf 11879702673)) (node (lf 15638143177) (lf 9298023799943902789678) (lf 15638143177) (lf 15638143177)) (lf 8121032777)) (node (node (lf 29139004465157) (lf 141303956119745) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 900799095949033488) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901350691461298487368) (lf 8265042165009354391606) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 110621361574202983892762670)) (node (node (lf 8117288054694580748428) (lf 3440941) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899919687724) (lf 7379481342685233922078) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12691900403601495457864) (lf 1116998268757901376) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2007157)) (node (node (lf 466953) (lf 3260783) (lf 466953) (lf 466953)) (node (lf 140200551833775) (lf 9372080983420424912926) (lf 140200551833775) (lf 140200551833775)) (node (lf 106390194929471083827036192) (lf 1080987063388209236) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 141303956300021))) (node (node (node (lf 95118293082253) (lf 140204310257855) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289920815357093109778) (lf 123156241842260) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 7315496973) (lf 8855364992568851546158) (lf 7315496973) (lf 7315496973)) (lf 16846282987)) (node (node (lf 152835740385298) (lf 3318163) (lf 152835740385298) (lf 152835740385298)) (node (lf 12953526453) (lf 9298167898639304491024) (lf 12953526453) (lf 12953526453)) (node (lf 123709085556937) (lf 1144014369366638646) (lf 123709085556937) (lf 123709085556937)) (lf 9372026984762366017742)) (node (node (lf 18144022470673) (lf 3350935) (lf 18144022470673) (lf 18144022470673)) (node (lf 139100905971885) (lf 7896026205547059920926) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827037) (lf 9150503904843137646664) (lf 1827037) (lf 1827037)) (lf 9298276040563618513076)) (node (node (lf 1515657) (lf 3228023) (lf 1515657) (lf 1515657)) (node (lf 96718788228421268288176160) (lf 7379562415175108132908) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9445746397716005191888) (lf 9298240000213807661152) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9445854497302812229816)))) (node (node (node (node (lf 1335429) (lf 68727329366077) (lf 1335429) (lf 1335429)) (node (lf 130304812916909) (lf 3342721) (lf 130304812916909) (lf 130304812916909)) (node (lf 6778691657) (lf 7896017207143898185774) (lf 6778691657) (lf 6778691657)) (lf 1990819)) (node (node (lf 1187857) (lf 70926889590881) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 9150296708473952649232) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405666967755) (lf 9372080992216517935150) (lf 131405666967755) (lf 131405666967755)) (lf 139104396091621)) (node (node (lf 10671579283) (lf 3227925) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 8265006121918684200988) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385237) (lf 8855337977568157040698) (lf 5973385237) (lf 5973385237)) (lf 132507192107185)) (node (node (lf 123705863954577) (lf 3211609) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216705591) (lf 8855337962174994251806) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980386013) (lf 8265069198701746569292) (lf 16980386013) (lf 16980386013)) (lf 140204444672231))) (node (node (node (lf 10000375941) (lf 139104664395965) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 819750800632234030) (lf 7449600047) (lf 7449600047)) (node (lf 117661570236550) (lf 8855274920576303972398) (lf 117661570236550) (lf 117661570236550)) (lf 7986798631)) (node (node (lf 7674638256168252833928) (lf 141304359002353) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857885867424759956) (lf 7527091316375616405520) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412305) (lf 9150593965840568942644) (lf 53331750412305) (lf 53331750412305)) (lf 1957999)) (node (node (lf 86322065875085) (lf 3293473) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 8855446047466539712540) (lf 68723570860077) (lf 68723570860077)) (node (lf 48934106603593) (lf 7527172407557188288576) (lf 48934106603593) (lf 48934106603593)) (lf 7986913395)) (node (node (lf 15369347237) (lf 3260771) (lf 15369347237) (lf 15369347237)) (node (lf 106115691372703) (lf 1134993975838146590) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587343) (lf 9372062994310682837068) (lf 17114587343) (lf 17114587343)) (lf 2039929))) (node (node (node (lf 42333143965709) (lf 141304358985975) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 900822190994817082) (lf 16174686381) (lf 16174686381)) (node (lf 13893214411) (lf 900815588623450158) (lf 13893214411) (lf 13893214411)) (lf 15638241481)) (node (node (lf 10182981059645083369476) (lf 9482770506746634698944) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 7600977371862391160848) (lf 135802505322663) (lf 135802505322663)) (node (lf 101553901350691461298454544) (lf 7896125297933001785398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203907735783)) (node (node (lf 270367) (lf 3277107) (lf 270367) (lf 270367)) (node (lf 106115557187757) (lf 7895990176750040891422) (lf 106115557187757) (lf 106115557187757)) (node (lf 136904298930391) (lf 8855446067257749012544) (lf 136904298930391) (lf 136904298930391)) (lf 68727329169461)) (node (node (lf 1368229) (lf 3375473) (lf 1368229) (lf 1368229)) (node (lf 9371810785588751548590) (lf 7600842279266732589100) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123710025179297) (lf 1135039055815114836) (lf 123710025179297) (lf 123710025179297)) (lf 141303956300009))) (node (node (node (lf 6346382602072256233604) (lf 9445881521099733975230) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133602945179827) (lf 1080987066810892384) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510062301325) (lf 1080959575597416494) (lf 121510062301325) (lf 121510062301325)) (lf 62129722712141)) (node (node (lf 1252047979033116690) (lf 3514795) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 16711688377) (lf 9372026932528314974224) (lf 16711688377) (lf 16711688377)) (node (lf 132505178579089) (lf 9298122883533751631926) (lf 132505178579089) (lf 132505178579089)) (lf 9372026984762097385646)) (node (node (lf 53328528793617) (lf 3178821) (lf 53328528793617) (lf 53328528793617)) (node (lf 9298023808194401697964) (lf 9297978755151535980574) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1810587) (lf 8265069196502723313736) (lf 1810587) (lf 1810587)) (lf 1135043461982748852)) (node (node (lf 3959808045) (lf 3342711) (lf 3959808045) (lf 3959808045)) (node (lf 141300197744829) (lf 7896071249239915102252) (lf 141300197744829) (lf 141300197744829)) (node (lf 9445746397715736690848) (lf 9298276037806919712880) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 8523849851)))) (node (node (node (node (lf 1204363) (lf 141304224768189) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 918823944650850332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1459221260487196744) (lf 7896026214343152943150) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 893029)) (node (node (lf 5436219409) (lf 70926889394241) (lf 5436219409) (lf 5436219409)) (node (lf 134702859460787) (lf 7527046280379342618640) (lf 134702859460787) (lf 134702859460787)) (node (lf 16040714443) (lf 8855274923874838855732) (lf 16040714443) (lf 16040714443)) (lf 139104396091565)) (node (node (lf 12550627467) (lf 3162391) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 900805693018800156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1761367) (lf 8265069188806141919290) (lf 1761367) (lf 1761367)) (lf 141303419363505)) (node (node (lf 123705863938193) (lf 3342681) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216607263) (lf 7600977379558972555294) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353181) (lf 963882476215369804) (lf 16980353181) (lf 16980353181)) (lf 136905775308983))) (node (node (node (lf 4899086345) (lf 9445872513900345000124) (lf 4899086345) (lf 4899086345)) (node (lf 130853696299174) (lf 1008901984982138926) (lf 130853696299174) (lf 130853696299174)) (node (lf 1646665) (lf 7379562416274619760686) (lf 1646665) (lf 1646665)) (lf 16577847527)) (node (node (lf 417811) (lf 141304358969537) (lf 417811) (lf 417811)) (node (lf 7986421815) (lf 7527136352371890192400) (lf 7986421815) (lf 7986421815)) (node (lf 44535388905489) (lf 8855274924974350483510) (lf 44535388905489) (lf 44535388905489)) (lf 69826438324303)) (node (node (lf 103914654638229) (lf 3424553) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221912093) (lf 8264916051025648255006) (lf 35738221912093) (lf 35738221912093)) (node (lf 66526426882121) (lf 7600977398250670227520) (lf 66526426882121) (lf 66526426882121)) (lf 16846332147)) (node (node (lf 12282355879) (lf 3195245) (lf 12282355879) (lf 12282355879)) (node (lf 140200686117023) (lf 8855446048566051340318) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 9150593980134220103758) (lf 53332690018385) (lf 53332690018385)) (lf 70926621139033))) (node (node (node (lf 9887797112474236461060) (lf 141304358953151) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8855301943827497320592) (lf 918844286085726280) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893197963) (lf 9298059828740921819182) (lf 13893197963) (lf 13893197963)) (lf 9150666052579048063176)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287311014) (lf 9150503874056812068880) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 132505178595533) (lf 9371864823832450269238) (lf 132505178595533) (lf 132505178595533)) (lf 132507191861423)) (node (node (lf 105014166282395) (lf 3211577) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 9297942726354516951070) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711885015) (lf 9150666030031676768320) (lf 16711885015) (lf 16711885015)) (lf 112434528969722038816768052)) (node (node (lf 1908903) (lf 3178869) (lf 1908903) (lf 1908903)) (node (lf 9371806279240076607646) (lf 9371729710346070769708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 141302345474265) (lf 9150593984532266614870) (lf 141302345474265) (lf 141302345474265)) (lf 136905775325369))) (node (node (node (lf 7527046286980775231620) (lf 2105473) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929061901273753084066) (lf 5829873768000938803216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 990906280989769868) (lf 8265105211006091182126) (lf 990906280989769868) (lf 990906280989769868)) (lf 110016824881924623630630988)) (node (node (lf 14563844233) (lf 3260685) (lf 14563844233) (lf 14563844233)) (node (lf 4228358203) (lf 7084324429206577840156) (lf 4228358203) (lf 4228358203)) (node (lf 132506252353681) (lf 9298167919530025418806) (lf 132506252353681) (lf 132506252353681)) (lf 62129856946257)) (node (node (lf 10625756950164884652048) (lf 3293509) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9298023808193998979228) (lf 7379562407478526738462) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826971) (lf 1117002666804412488) (lf 1826971) (lf 1826971)) (lf 66528440279127)) (node (node (lf 163834346455084) (lf 3219847) (lf 163834346455084) (lf 163834346455084)) (node (lf 141300197728441) (lf 9298023798844391161900) (lf 141300197728441) (lf 141300197728441)) (node (lf 942181) (lf 1212436) (lf 942181) (lf 942181)) (lf 16980599019)))) (node (node (node (node (lf 1089541) (lf 141304224719085) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 1008895937332641822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1459221260487196676) (lf 9371765740242601426990) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 16443613413)) (node (node (lf 97317584773261) (lf 70926084087873) (lf 97317584773261) (lf 97317584773261)) (node (lf 103916265447573) (lf 7527055287578597376016) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523156041) (lf 8855355988668131672116) (lf 44535523156041) (lf 44535523156041)) (lf 130307497500845)) (node (node (lf 33537319477269) (lf 3293463) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 9150503880653881835548) (lf 1548349) (lf 1548349)) (node (lf 14967054551) (lf 1135009369000935482) (lf 14967054551) (lf 14967054551)) (lf 141303419117745)) (node (node (lf 15101075617) (lf 3375457) (lf 15101075617) (lf 15101075617)) (node (lf 96114251527134608856825886) (lf 9298077834343338311710) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8523604047) (lf 1144026463994544204) (lf 8523604047) (lf 8523604047)) (lf 140204310323383))) (node (node (node (lf 1187977) (lf 2089087) (lf 1187977) (lf 1187977)) (node (lf 7583834161) (lf 98966985932852) (lf 7583834161) (lf 7583834161)) (node (lf 12101532535098593320968) (lf 7896071250339426730030) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16577781927)) (node (node (lf 12013756563) (lf 141304224751841) (lf 12013756563) (lf 12013756563)) (node (lf 7986405427) (lf 9150449830861283524624) (lf 7986405427) (lf 7986405427)) (node (lf 62128917192777) (lf 7896071254737473241142) (lf 62128917192777) (lf 62128917192777)) (lf 110621361578709332567834670)) (node (node (lf 103914386137229) (lf 3244331) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 6641611579735509680158) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526963769417) (lf 8265069192104676802624) (lf 66526963769417) (lf 66526963769417)) (lf 16577880275)) (node (node (lf 15503646887) (lf 3342701) (lf 15503646887) (lf 15503646887)) (node (lf 105015911243935) (lf 9298239963929923944478) (lf 105015911243935) (lf 105015911243935)) (node (lf 70925010280481) (lf 9372026966613175435342) (lf 70925010280481) (lf 70925010280481)) (lf 66528305946681))) (node (node (node (lf 86321394720907) (lf 140204578889919) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284424723) (lf 1008918477656555596) (lf 32439284424723) (lf 32439284424723)) (node (lf 7315529805) (lf 9150503890549486485550) (lf 7315529805) (lf 7315529805)) (lf 909419)) (node (node (lf 3691241491) (lf 3252619) (lf 3691241491) (lf 3691241491)) (node (lf 12416639157) (lf 1080943082922999824) (lf 12416639157) (lf 12416639157)) (node (lf 114912858284177) (lf 1008906378532257846) (lf 114912858284177) (lf 114912858284177)) (lf 140203773452495)) (node (node (lf 999903581619609754) (lf 3211583) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139101174472885) (lf 7084369466302363254814) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711885001) (lf 9372062987713613070400) (lf 16711885001) (lf 16711885001)) (lf 139104664576181)) (node (node (lf 1908901) (lf 3309941) (lf 1908901) (lf 1908901)) (node (lf 70922862583841) (lf 819749695819005996) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345441489) (lf 9372026971011221946454) (lf 141302345441489) (lf 141302345441489)) (lf 141303956185305))) (node (node (node (lf 5301985297) (lf 70927023841345) (lf 5301985297) (lf 5301985297)) (node (lf 1482805) (lf 6641539514444890226704) (lf 1482805) (lf 1482805)) (node (lf 1062970472298815628) (lf 9150593962542034059310) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 110016824868412175078228012)) (node (node (lf 118757994430600) (lf 3211535) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228341811) (lf 8855220867485170778140) (lf 4228341811) (lf 4228341811)) (node (lf 8855446076609906966672) (lf 9372080996614564446262) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 70926084186193)) (node (node (lf 10625756967207516209168) (lf 3178833) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356244511) (lf 8265006123018195828766) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 9150548940839411433544) (lf 2056395) (lf 2056395)) (lf 113039213253971786519593046)) (node (node (lf 3288702989) (lf 3383707) (lf 3288702989) (lf 3288702989)) (node (lf 7121298999747529801888) (lf 8855446056262632734764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1594336947366314084) (lf 1556542) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17114816699))))) (node (node (node (node (node (lf 1106053) (lf 70926889558077) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 3244417) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602263833815416992) (lf 9298276000423524368428) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1990887) (lf 1998964) (lf 1990887) (lf 1990887))) (node (node (lf 1216014783430770704) (lf 70927023743041) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 64325524332597) (lf 711647911599128592) (lf 64325524332597) (lf 64325524332597)) (node (lf 7449862223) (lf 9372026949020989390894) (lf 7449862223) (lf 7449862223)) (lf 139104127639757)) (node (node (lf 2080612379) (lf 3457297) (lf 2080612379) (lf 2080612379)) (node (lf 138001528627387) (lf 7896026204447548293148) (lf 138001528627387) (lf 138001528627387)) (node (lf 133055269986450) (lf 9298023806540972556346) (lf 133055269986450) (lf 133055269986450)) (lf 132507192107241)) (node (node (lf 12953329823) (lf 3342673) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956063) (lf 7527172388865490616350) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 9371954905720602493000) (lf 6510321741) (lf 6510321741)) (lf 113039213249465437307715638))) (node (node (node (lf 303109) (lf 141304224522429) (lf 303109) (lf 303109)) (node (lf 516143) (lf 864785697394393132) (lf 516143) (lf 516143)) (node (lf 14430052487) (lf 837765193840148526) (lf 14430052487) (lf 14430052487)) (lf 7986815079)) (node (node (lf 936845489248239752) (lf 116061638510494949099438144) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322458773) (lf 9297942718657935556624) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434569) (lf 1116991671688134708) (lf 62127843434569) (lf 62127843434569)) (lf 9298240007368015970476)) (node (node (lf 88521223397525) (lf 3211553) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064504349) (lf 1116978477548601372) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108007568621101266) (lf 9298167921729048674362) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445818464106941382832)) (node (node (lf 3020201989) (lf 3162467) (lf 3020201989) (lf 3020201989)) (node (lf 106115691405471) (lf 9298086841542593069086) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967038159) (lf 9150666036628746534988) (lf 14967038159) (lf 14967038159)) (lf 9150697582724241866934))) (node (node (node (lf 1155085) (lf 115457138711704186634747966) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 963870386754863158) (lf 16174686383) (lf 16174686383)) (node (lf 14564270217) (lf 9371810776238875213870) (lf 14564270217) (lf 14564270217)) (lf 16175145191)) (node (node (lf 46732801187861) (lf 9482770506747171700960) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 8855337954478412857360) (lf 105015642841255) (lf 105015642841255)) (node (lf 101553310987325458780586000) (lf 9371846809433940754486) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203907735787)) (node (node (lf 8117414157133615939732) (lf 3162419) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95509714830349899919622172) (lf 7527055295275178770462) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12691900407449987498056) (lf 1135012667535818816) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 66528306159669)) (node (node (lf 860217) (lf 3285391) (lf 860217) (lf 860217)) (node (lf 140200551833759) (lf 6862972516317008347180) (lf 140200551833759) (lf 140200551833759)) (node (lf 106390194929469984315408416) (lf 1117015860944044116) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 136905775554793))) (node (node (node (lf 112710479126669) (lf 140203773386943) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289920815357227327506) (lf 131952334995540) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 114912724082829) (lf 9150512897748741242926) (lf 114912724082829) (lf 114912724082829)) (lf 16040943819)) (node (node (lf 152837887868946) (lf 3326211) (lf 152837887868946) (lf 152837887868946)) (node (lf 1515701) (lf 9371954874934276915216) (lf 1515701) (lf 1515701)) (node (lf 132505178579145) (lf 8265105215404137693238) (lf 132505178579145) (lf 132505178579145)) (lf 9372026984762366017710)) (node (node (lf 35736342749213) (lf 3375425) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 8264961087021922041886) (lf 139100905971869) (lf 139100905971869)) (node (lf 1810643) (lf 9298077857433082495048) (lf 1810643) (lf 1810643)) (lf 1135043461982863540)) (node (node (lf 1908921) (lf 3252619) (lf 1908921) (lf 1908921)) (node (lf 96718788228421268019740704) (lf 7527136367765052981292) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8302034753247350751392) (lf 9372026976508780085344) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1138823) (lf 114852675792889672121417788) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 783715955024183312) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704851461) (lf 9371756733043346669614) (lf 5704851461) (lf 5704851461)) (lf 1089999768121016482)) (node (node (lf 2214731789) (lf 70926889590849) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025331) (lf 9297870661063897497616) (lf 134702591025331) (lf 134702591025331)) (node (lf 14966989007) (lf 7527091336166825705524) (lf 14966989007) (lf 14966989007)) (lf 132507057823949)) (node (node (lf 10671579275) (lf 3277077) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610995) (lf 8855301932278463594524) (lf 138001528610995) (lf 138001528610995)) (node (lf 64327403610133) (lf 8265060181606887161914) (lf 64327403610133) (lf 64327403610133)) (lf 141303419363561)) (node (node (lf 10805813393) (lf 3227993) (lf 10805813393) (lf 10805813393)) (node (lf 69823216705567) (lf 9150485867354883948574) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304989) (lf 8855365009061525962828) (lf 15101304989) (lf 15101304989)) (lf 140204444672215))) (node (node (node (lf 11074183301) (lf 139104127525053) (lf 11074183301) (lf 11074183301)) (node (lf 131404458762415) (lf 837765199141748782) (lf 131404458762415) (lf 131404458762415)) (node (lf 126457663258758) (lf 9150422825756193669166) (lf 126457663258758) (lf 126457663258758)) (lf 16040927463)) (node (node (lf 1204243) (lf 141304359002337) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 7896026197850478526480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843434513) (lf 9298167918430513791028) (lf 62127843434513) (lf 62127843434513)) (lf 69826572574823)) (node (node (lf 103914386186389) (lf 3326241) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 9150666010240467468316) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526426882133) (lf 8265042170506912530496) (lf 66526426882133) (lf 66526426882133)) (lf 7852679219)) (node (node (lf 15369412773) (lf 3309923) (lf 15369412773) (lf 15369412773)) (node (lf 140200686117047) (lf 8265105202209998159902) (lf 140200686117047) (lf 140200686117047)) (node (lf 14966972575) (lf 1008919572671791182) (lf 14966972575) (lf 14966972575)) (lf 70926621139061))) (node (node (node (lf 42334217707533) (lf 141304358985919) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953460881) (lf 1008908582051905594) (lf 12953460881) (lf 12953460881)) (node (lf 15772262603) (lf 8265042160611307880494) (lf 15772262603) (lf 15772262603)) (lf 16712081641)) (node (node (lf 83418980840616371454885892) (lf 9482770504547611443392) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855785096552530086) (lf 918813494458548240) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 101553901350691461164236816) (lf 8265060179407863906358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507192058063)) (node (node (lf 4228128799) (lf 3309875) (lf 4228128799) (lf 4228128799)) (node (lf 139101174472891) (lf 8264925058224903012382) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272279) (lf 9150593972437638709312) (lf 15101272279) (lf 15101272279)) (lf 112434676557187077582389332)) (node (node (lf 1450151) (lf 3441009) (lf 1450151) (lf 1450151)) (node (lf 9371810785588751548574) (lf 8264925065921484406828) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345490641) (lf 1144046255204073556) (lf 141302345490641) (lf 141302345490641)) (lf 141303956299993))) (node (node (node (lf 7526974222789667537028) (lf 9445881521099197104318) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816619585683) (lf 1117015863829921888) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306155323533) (lf 1116988373153251374) (lf 130306155323533) (lf 130306155323533)) (lf 62129722662989)) (node (node (lf 10805747849) (lf 3178765) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 9372062961325334003728) (lf 2039993) (lf 2039993)) (node (lf 132506252353737) (lf 9371909859828724056118) (lf 132506252353737) (lf 132506252353737)) (lf 9372022478413690945710)) (node (node (lf 35736342732817) (lf 3195205) (lf 35736342732817) (lf 35736342732817)) (node (lf 9298023808194401697948) (lf 9371765731446508404766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1827027) (lf 8855365006862502707272) (lf 1827027) (lf 1827027)) (lf 2023543)) (node (node (lf 7181131821) (lf 3424633) (lf 7181131821) (lf 7181131821)) (node (lf 106115691323553) (lf 8265006130714777223212) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746396616225063072) (lf 9372063014101892137072) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 8523833403)))) (node (node (node (node (lf 1335435) (lf 139105067245805) (lf 1335435) (lf 1335435)) (node (lf 130304812884109) (lf 89620667334684) (lf 130304812884109) (lf 130304812884109)) (node (lf 1459212463857270788) (lf 8264961095818015064110) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 958565)) (node (node (lf 44532435656717) (lf 70926621089889) (lf 44532435656717) (lf 44532435656717)) (node (lf 99517816152213) (lf 8855211853688846254096) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845519) (lf 7527172400960118521908) (lf 16040845519) (lf 16040845519)) (lf 132507057627309)) (node (node (lf 6862900449933387776138) (lf 3211543) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261210) (lf 8855337961075482624028) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 7986683991) (lf 8855364999165921312826) (lf 7986683991) (lf 7986683991)) (lf 132507191877809)) (node (node (lf 123708011454621) (lf 3440987) (lf 123708011454621) (lf 123708011454621)) (node (lf 96111964126363120197550110) (lf 8265060166213724373022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1135030266232406172) (lf 1008918473160163404) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 140204310421719))) (node (node (node (lf 9731907719) (lf 9445872513899808129212) (lf 9731907719) (lf 9731907719)) (node (lf 130854635831471) (lf 1080959579020197934) (lf 130854635831471) (lf 130854635831471)) (node (lf 5973352521) (lf 7527136368864564609070) (lf 5973352521) (lf 5973352521)) (lf 1958119)) (node (node (lf 10403094675) (lf 141304358904033) (lf 10403094675) (lf 10403094675)) (node (lf 4228309043) (lf 7600923328666862616592) (lf 4228309043) (lf 4228309043)) (node (lf 62128917192781) (lf 9150422830154240180278) (lf 62128917192781) (lf 62128917192781)) (lf 69826438291535)) (node (node (lf 121506840682645) (lf 3457321) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311917) (lf 8855211861385427648542) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332287332425) (lf 8265060184905422045248) (lf 53332287332425) (lf 53332287332425)) (lf 16443662547)) (node (node (lf 11745419399) (lf 3244397) (lf 11745419399) (lf 11745419399)) (node (lf 105015911309487) (lf 9150593953745941037086) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555800657) (lf 9298167932724164952142) (lf 53332555800657) (lf 53332555800657)) (lf 70926621122649))) (node (node (node (lf 9887797121270329483268) (lf 141304358887647) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 1008916278633300040) (lf 1466419) (lf 1466419)) (node (lf 1053955576194228362) (lf 9371846805035894243374) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1925227)) (node (node (lf 12147990677) (lf 3195139) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220161190) (lf 8265069165716397735952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 114912858316945) (lf 8265069186607118663734) (lf 114912858316945) (lf 114912858316945)) (lf 140203773485263)) (node (node (lf 122608365609119) (lf 3178813) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 9371729702649489375262) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904298930377) (lf 9298239982621621616704) (lf 136904298930377) (lf 136904298930377)) (lf 112434676543674628493180980)) (node (node (lf 1450149) (lf 3195253) (lf 1450149) (lf 1450149)) (node (lf 1581121) (lf 6715425585324827770924) (lf 1581121) (lf 1581121)) (node (lf 123709890961569) (lf 9298167937122211463254) (lf 123709890961569) (lf 123709890961569)) (lf 141303956283609))) (node (node (node (lf 7527046286980976582788) (lf 70927023841401) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8929043885775664726162) (lf 6420169578360718196752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062963875027697804) (lf 8855401021365870575662) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 110016824881924623630630956)) (node (node (lf 14564139157) (lf 3293453) (lf 14564139157) (lf 14564139157)) (node (lf 4094124083) (lf 6862972507520915324956) (lf 4094124083) (lf 4094124083)) (node (lf 8855446076609906966728) (lf 9371954895824997842998) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 70926084202601)) (node (node (lf 10625756967207516225564) (lf 3342661) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 7527136360068471586846) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1135017065582329928) (lf 1728715) (lf 1728715)) (lf 66528440148023)) (node (node (lf 163834346553388) (lf 3391869) (lf 163834346553388) (lf 163834346553388)) (node (lf 106115557105825) (lf 9371810775139363586092) (lf 106115557105825) (lf 106115557105825)) (node (lf 876647) (lf 1310752) (lf 876647) (lf 876647)) (lf 16980598971)))) (node (node (node (node (lf 73733) (lf 141304224719069) (lf 73733) (lf 73733)) (node (lf 1062952877763625100) (lf 1080953531370700830) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 11953940565911115726852) (lf 7084387489496965791790) (lf 11953940565911115726852) (lf 11953940565911115726852)) (lf 15906676901)) (node (node (lf 114909770817677) (lf 116061638510497148659695712) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702859493557) (lf 7600842263873569800208) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412365) (lf 9371864822732938641460) (lf 53331750412365) (lf 53331750412365)) (lf 139104127393965)) (node (node (lf 33537319477261) (lf 3326231) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 9371864809538799108124) (lf 35738222026805) (lf 35738222026805)) (node (lf 135804653084887) (lf 9150548933142830039098) (lf 135804653084887) (lf 135804653084887)) (lf 9445818464107210014928)) (node (node (lf 8265006124671624773776) (lf 3440993) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251527134608588390430) (lf 9371864810638310735902) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321431) (lf 8855401037858544992332) (lf 15101321431) (lf 15101321431)) (lf 140204310192311))) (node (node (node (lf 13490069641) (lf 70927023792239) (lf 13490069641) (lf 13490069641)) (node (lf 7583703057) (lf 1008905283517022260) (lf 7583703057) (lf 7583703057)) (node (lf 14564335817) (lf 8265006131814288850990) (lf 14564335817) (lf 14564335817)) (lf 1892519)) (node (node (lf 14161436819) (lf 141304224686305) (lf 14161436819) (lf 14161436819)) (node (lf 7986470967) (lf 9298023783451228373008) (lf 7986470967) (lf 7986470967)) (node (lf 53331750363153) (lf 8265006136212335362102) (lf 53331750363153) (lf 53331750363153)) (lf 110620845065368920025317422)) (node (node (lf 121506572181645) (lf 3260715) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810909) (lf 6715398556030482104350) (lf 68723570810909) (lf 68723570810909)) (node (lf 103972048137830297584173128) (lf 8855365002464456196160) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 16577880243)) (node (node (lf 8486322024707295297670) (lf 3162479) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866543) (lf 9372026940224896368670) (lf 140200551866543) (lf 140200551866543)) (node (lf 70925010214945) (lf 9372062995410194464846) (lf 70925010214945) (lf 70925010214945)) (lf 70926621024345))) (node (node (node (lf 112709673787531) (lf 140204578824383) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289668611578937106450) (lf 1080976071694614604) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436448781) (lf 9371864819434403758126) (lf 5436448781) (lf 5436448781)) (lf 16040960235)) (node (node (lf 5838725139) (lf 3260675) (lf 5838725139) (lf 5838725139)) (node (lf 12953526455) (lf 1116971880478834704) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353743) (lf 1080963973643927606) (lf 132506252353743) (lf 132506252353743)) (lf 140203773452463)) (node (node (lf 122058542678175) (lf 3244351) (lf 122058542678175) (lf 122058542678175)) (node (lf 139101174472877) (lf 7527091324072197799966) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117015867454570696) (lf 918844280784126024) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104933028069)) (node (node (lf 1515697) (lf 3342709) (lf 1515697) (lf 1515697)) (node (lf 35738222010401) (lf 7896026213243641315372) (lf 35738222010401) (lf 35738222010401)) (node (lf 123709622460577) (lf 9298276023513268551766) (lf 123709622460577) (lf 123709622460577)) (lf 141303956054201))) (node (node (node (lf 5301985311) (lf 70927023808625) (lf 5301985311) (lf 5301985311)) (node (lf 64325255864371) (lf 6715326490739862650896) (lf 64325255864371) (lf 64325255864371)) (node (lf 1695823) (lf 9298167915131978907694) (lf 1695823) (lf 1695823)) (lf 110016824881924623227781164)) (node (node (lf 118759605141652) (lf 3244303) (lf 118759605141652) (lf 118759605141652)) (node (lf 3959840795) (lf 9297942725255005323292) (lf 3959840795) (lf 3959840795)) (node (lf 8855446076609906933904) (lf 7379562422871689527354) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 111225898279995991999184976)) (node (node (lf 10805829789) (lf 3211601) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956091) (lf 8855301933377975222302) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 9298122893429356281928) (lf 1663131) (lf 1663131)) (lf 113039213253971786519593014)) (node (node (lf 3020201997) (lf 3408255) (lf 3020201997) (lf 3020201997)) (node (lf 9445602264933595545776) (lf 9150593961442522431532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 1704016) (lf 1892581) (lf 1892581)) (lf 16846315707))))) (node (node (node (node (node (lf 1138821) (lf 70926889492541) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307602444) (lf 3277185) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704884297) (lf 9372062976718496792620) (lf 5704884297) (lf 5704884297)) (node (lf 1990891) (lf 2015350) (lf 1990891) (lf 1990891))) (node (node (lf 1216014783430770704) (lf 70927023611969) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 64325524299797) (lf 8264852992934283558928) (lf 64325524299797) (lf 64325524299797)) (node (lf 12322920488879407095882) (lf 9298276001523035996206) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 139104127639725)) (node (node (lf 10671595675) (lf 3178773) (lf 10671595675) (lf 10671595675)) (node (lf 103916399648923) (lf 7527109337371195686940) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852433491) (lf 7600959380553625829434) (lf 7852433491) (lf 7852433491)) (lf 141303419363565)) (node (node (lf 15100813471) (lf 3277139) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148527) (lf 900806792530427934) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321693) (lf 9298239987019668127816) (lf 6510321693) (lf 6510321693)) (lf 140204444672243))) (node (node (node (lf 9463472261) (lf 139104664527069) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 900814494413422636) (lf 7449600047) (lf 7449600047)) (node (lf 14430101639) (lf 7896044228741662457902) (lf 14430101639) (lf 14430101639)) (lf 7986864231)) (node (node (lf 936845490254913676) (lf 116061638501487749844697152) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 6936804533563976614036) (lf 9371729694952907980816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523123217) (lf 1144013269855010868) (lf 44535523123217) (lf 44535523123217)) (lf 9298226494919463764140)) (node (node (lf 88521223397517) (lf 3244321) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860085) (lf 1144000075715477532) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 9372026955618059157562) (lf 1777753) (lf 1777753)) (lf 9445818463007429755056)) (node (node (lf 3557072901) (lf 3195235) (lf 3557072901) (lf 3557072901)) (node (lf 140200686117051) (lf 1080950779504394270) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587351) (lf 9298239989218691383372) (lf 17114587351) (lf 17114587351)) (lf 9372063017957162926262))) (node (node (node (lf 15944059559941) (lf 115457138711704186634616894) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953460909) (lf 1008906383028650038) (lf 12953460909) (lf 12953460909)) (node (lf 1044953874766045320) (lf 7527172397661583638574) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 16175145189)) (node (node (lf 10182836931262867980292) (lf 9482770506747171700928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322675) (lf 9150485859658302554128) (lf 135802505322675) (lf 135802505322675)) (node (lf 101553901283135817486237712) (lf 7600977392753112088630) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192090831)) (node (node (lf 8117414157133615939724) (lf 3195187) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714816837451367415836) (lf 7600842271570151194654) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12691900407449987481672) (lf 1144019866924777536) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 68727597867093)) (node (node (lf 860169) (lf 3309935) (lf 860169) (lf 860169)) (node (lf 140200551768223) (lf 7084333445201925619756) (lf 140200551768223) (lf 140200551768223)) (node (lf 123710025179345) (lf 1144037459110920276) (lf 123710025179345) (lf 123710025179345)) (lf 136905775554777))) (node (node (node (lf 112711552868493) (lf 9445881521099734106334) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619602099) (lf 136350381572180) (lf 102816619602099) (lf 102816619602099)) (node (lf 130305886871693) (lf 9298086850338686091310) (lf 130305886871693) (lf 130305886871693)) (lf 1126030764565946570)) (node (node (lf 152837888065554) (lf 3350935) (lf 152837888065554) (lf 152837888065554)) (node (lf 16711622837) (lf 9150666003643397701648) (lf 16711622837) (lf 16711622837)) (node (lf 114912724066449) (lf 8855401025763917086774) (lf 114912724066449) (lf 114912724066449)) (lf 8855513644349823500462)) (node (node (lf 53328528793629) (lf 3408193) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 8855256897381701435422) (lf 139100905906333) (lf 139100905906333)) (node (lf 1810635) (lf 9371864833728054919240) (lf 1810635) (lf 1810635)) (lf 1117027414004498612)) (node (node (lf 1908873) (lf 3277175) (lf 1908873) (lf 1908873)) (node (lf 106115691421873) (lf 7600923344060025405484) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005191840) (lf 9298276029010826690656) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 9445854497302006923448)))) (node (node (node (node (lf 1204359) (lf 141304224768245) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 1008895936393117712) (lf 103915460010125) (lf 103915460010125)) (node (lf 6778691661) (lf 7527091332868290822190) (lf 6778691661) (lf 6778691661)) (lf 1876069)) (node (node (lf 5435957261) (lf 70926889525345) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 6420241635954756255760) (lf 103915996995749) (lf 103915996995749)) (node (lf 16040730831) (lf 819754093865517108) (lf 16040730831) (lf 16040730831)) (lf 132507057823917)) (node (node (lf 12550660251) (lf 3293461) (lf 12550660251) (lf 12550660251)) (node (lf 855787295844221082) (lf 9150449837458353291292) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852499029) (lf 9150503897146556252218) (lf 7852499029) (lf 7852499029)) (lf 132507192074449)) (node (node (lf 15100813469) (lf 3277145) (lf 15100813469) (lf 15100813469)) (node (lf 34638307647519) (lf 9298059819944828796958) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353229) (lf 9150512914241415659596) (lf 16980353229) (lf 16980353229)) (lf 140204444672183))) (node (node (node (lf 1122439) (lf 9445872513900345131228) (lf 1122439) (lf 1122439)) (node (lf 131404458746023) (lf 864786796906020910) (lf 131404458746023) (lf 131404458746023)) (node (lf 126458200129670) (lf 9297996778346138517550) (lf 126458200129670) (lf 126458200129670)) (lf 16577798375)) (node (node (lf 172051) (lf 141304358969585) (lf 172051) (lf 172051)) (node (lf 9002857885867424645268) (lf 7084387473004291375120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 9298239976024551850036) (lf 53331750395977) (lf 53331750395977)) (lf 62129856897071)) (node (node (lf 103914386186381) (lf 3162407) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 9372062967922403770396) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332287348809) (lf 8855337980866691924032) (lf 53332287348809) (lf 53332287348809)) (lf 7986896947)) (node (node (lf 8412526040113556504708) (lf 3342691) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691307167) (lf 9150548917749667250206) (lf 106115691307167) (lf 106115691307167)) (node (lf 17114587295) (lf 1080977167783460942) (lf 17114587295) (lf 17114587295)) (lf 66528440393817))) (node (node (node (lf 42334217805837) (lf 141304358953199) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 900825489529700416) (lf 16174817457) (lf 16174817457)) (node (lf 13758980235) (lf 8855337970971087274030) (lf 13758980235) (lf 13758980235)) (lf 16175145161)) (node (node (lf 10537312403) (lf 9482761497348356702400) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974287311026) (lf 8265060158517142978576) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 114912858317001) (lf 9150503894947532996662) (lf 114912858317001) (lf 114912858317001)) (lf 140203907735759)) (node (node (lf 4228128799) (lf 3326259) (lf 4228128799) (lf 4228128799)) (node (lf 103916399665325) (lf 8855220868584682405918) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762043081) (lf 9298167925027583557696) (lf 136903762043081) (lf 136903762043081)) (lf 112434676557187077582389300)) (node (node (lf 1515687) (lf 3457393) (lf 1515687) (lf 1515687)) (node (lf 9371810785588751483038) (lf 8855220876281263800364) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025113761) (lf 1144050653250650196) (lf 123710025113761) (lf 123710025113761)) (lf 141303956299961))) (node (node (node (lf 7527046280383705464964) (lf 9445881518900173848766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133603213631667) (lf 1135030262339436640) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306960629901) (lf 1135002771931168814) (lf 130306960629901) (lf 130306960629901)) (lf 68727060930637)) (node (node (lf 12416458901) (lf 3195149) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 7526983236581629083676) (lf 1531963) (lf 1531963)) (node (lf 123709085524113) (lf 8855446061760190873654) (lf 123709085524113) (lf 123709085524113)) (lf 1974385)) (node (node (lf 53328528777233) (lf 3227973) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298023808194401632412) (lf 7379535385880762466334) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1827019) (lf 1008916274136907848) (lf 1827019) (lf 1827019)) (lf 69827109511255)) (node (node (lf 163831125229612) (lf 3449251) (lf 163831125229612) (lf 163831125229612)) (node (lf 141300197744817) (lf 8855301941074556616748) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 9372081028500401651824) (lf 843877) (lf 843877)) (lf 17114833147)))) (node (node (node (node (lf 1335443) (lf 139105067245757) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 783715955963707422) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1459221259950292996) (lf 9150404811357684154414) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 15906709733)) (node (node (lf 82209907429036952849055752) (lf 70926621089857) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702322573477) (lf 6862972500923845558288) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065200842) (lf 900818887158333492) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 139104127590605)) (node (node (lf 1286173) (lf 3227927) (lf 1286173) (lf 1286173)) (node (lf 1126003273486450842) (lf 918820091528314908) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384979) (lf 1080966172667183162) (lf 14564384979) (lf 14564384979)) (lf 141303419347153)) (node (node (lf 12953329809) (lf 3473755) (lf 12953329809) (lf 12953329809)) (node (lf 96114251527134608856891438) (lf 8855355976573503766558) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6510338135) (lf 1080976068271833164) (lf 6510338135) (lf 6510338135)) (lf 140204310421687))) (node (node (node (lf 1122439) (lf 9335178535360133824700) (lf 1122439) (lf 1122439)) (node (lf 1071961176731410598) (lf 1144009973803499566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7047159881) (lf 7600923345159537033262) (lf 7047159881) (lf 7047159881)) (lf 16040911015)) (node (node (lf 12013707411) (lf 141304358904001) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161715) (lf 8265006115321614434320) (lf 65425170161715) (lf 65425170161715)) (node (lf 53331750395921) (lf 9371783759039157452854) (lf 53331750395921) (lf 53331750395921)) (lf 69826438094895)) (node (node (lf 103914654638221) (lf 3162411) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 9150359766565317345310) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526963769429) (lf 8855355995265201438784) (lf 66526963769429) (lf 66526963769429)) (lf 16443662515)) (node (node (lf 15503581351) (lf 3260781) (lf 15503581351) (lf 15503581351)) (node (lf 105015911309471) (lf 9298167906335885885470) (lf 105015911309471) (lf 105015911309471)) (node (lf 70925010280529) (lf 9150666037728258162766) (lf 70925010280529) (lf 70925010280529)) (lf 70926621122617))) (node (node (node (lf 9887797121271134814221) (lf 141304358887615) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 32439284441139) (lf 1080973872671359048) (lf 32439284441139) (lf 32439284441139)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (lf 7449976939)) (node (node (lf 12147925125) (lf 3219847) (lf 12147925125) (lf 12147925125)) (node (lf 3825655861) (lf 8855364976076177129488) (lf 3825655861) (lf 3825655861)) (node (lf 123709085573321) (lf 9371873831031705026614) (lf 123709085573321) (lf 123709085573321)) (lf 140203773485231)) (node (node (lf 104464343359642) (lf 3326269) (lf 104464343359642) (lf 104464343359642)) (node (lf 106115557138605) (lf 6862999530218191224862) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101272265) (lf 9372026958916594040896) (lf 15101272265) (lf 15101272265)) (lf 112434676557187076642734132)) (node (node (lf 1515685) (lf 3228021) (lf 1515685) (lf 1515685)) (node (lf 35738356260897) (lf 7084360466799689891884) (lf 35738356260897) (lf 35738356260897)) (node (lf 141302345474257) (lf 9371954913417183887446) (lf 141302345474257) (lf 141302345474257)) (lf 141303956283577))) (node (node (node (lf 3154370577) (lf 70927023841393) (lf 3154370577) (lf 3154370577)) (node (lf 8929061900174174208146) (lf 8855139796094808195088) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8707854109071898132620) (lf 9298122879135705120814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110016382146554406048989228)) (node (node (lf 14564139169) (lf 3326221) (lf 14564139169) (lf 14564139169)) (node (lf 4094124059) (lf 7084333436405832597532) (lf 4094124059) (lf 4094124059)) (node (lf 8265082710607389065360) (lf 9372026953419035902006) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 70926084202577)) (node (node (lf 87046201075363972919820304) (lf 3424585) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 7600923336363444011038) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 8265105225299742343240) (lf 2056403) (lf 2056403)) (lf 69826975162455)) (node (node (lf 163834346553390) (lf 3416479) (lf 163834346553390) (lf 163834346553390)) (node (lf 141300197728417) (lf 900814489111822380) (lf 141300197728417) (lf 141300197728417)) (node (lf 942183) (lf 1458226) (lf 942183) (lf 942183)) (lf 17114816755)))) (node (node (node (node (lf 1409392645) (lf 141304224719037) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 810742501865848876) (lf 1433647) (lf 1433647)) (node (lf 14430101705) (lf 7379535394676855488558) (lf 14430101705) (lf 14430101705)) (lf 16443547813)) (node (node (lf 114910844559501) (lf 116061638510497148659695680) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025301) (lf 8264925050528321617936) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434573) (lf 8265069185507607035956) (lf 62127843434573) (lf 62127843434573)) (lf 9298240007368016167116)) (node (node (lf 33537050976269) (lf 3391773) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 8855364982673246896156) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577667287) (lf 9371909862027747311674) (lf 16577667287) (lf 16577667287)) (lf 9445818464107210014896)) (node (node (lf 1351843) (lf 3473761) (lf 1351843) (lf 1351843)) (node (lf 96114251522628260181950494) (lf 8265069173412979130398) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321423) (lf 8855446073854818779212) (lf 15101321423) (lf 15101321423)) (lf 9372063017957968363734))) (node (node (node (lf 1646729) (lf 70927023792191) (lf 1646729) (lf 1646729)) (node (lf 11879702701) (lf 837769597188259894) (lf 11879702701) (lf 11879702701)) (node (lf 15638077641) (lf 8855301942174068244526) (lf 15638077641) (lf 15638077641)) (lf 8121098345)) (node (node (lf 945853788618653843) (lf 141304224555201) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015777091763) (lf 9371810759746200797200) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843385361) (lf 7600959378354602573878) (lf 62127843385361) (lf 62127843385361)) (lf 110621361578709332567638062)) (node (node (lf 121508719730837) (lf 3309867) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570745373) (lf 6862972508620426952734) (lf 68723570745373) (lf 68723570745373)) (node (lf 12691792317210438565960) (lf 9150512907644345892928) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 16846315699)) (node (node (lf 466993) (lf 3211631) (lf 466993) (lf 466993)) (node (lf 140200551866527) (lf 9298275992726942973982) (lf 140200551866527) (lf 140200551866527)) (node (lf 106390194929471084095537232) (lf 1080981565829988436) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 113643749955258445950943320))) (node (node (node (lf 112711552835723) (lf 140204310388959) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289920815357227335731) (lf 1144026466477916236) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 59928820162573) (lf 927837186387722286) (lf 59928820162573) (lf 59928820162573)) (lf 16846266603)) (node (node (lf 5838921747) (lf 3285391) (lf 5838921747) (lf 5838921747)) (node (lf 1515703) (lf 8855446040869469945872) (lf 1515703) (lf 1515703)) (node (lf 123709085573265) (lf 1116992771199762486) (lf 123709085573265) (lf 123709085573265)) (lf 131407143362735)) (node (node (lf 122058542669978) (lf 3277119) (lf 122058542669978) (lf 122058542669978)) (node (lf 139101174472861) (lf 7600878300367170224158) (lf 139101174472861) (lf 139101174472861)) (node (lf 778333) (lf 8265060189303468556360) (lf 778333) (lf 778333)) (lf 139104933028021)) (node (node (lf 1450121) (lf 3162487) (lf 1450121) (lf 1450121)) (node (lf 70922862567457) (lf 7084387488397454164012) (lf 70922862567457) (lf 70922862567457)) (node (lf 141302345441441) (lf 9372062999808240975958) (lf 141302345441441) (lf 141302345441441)) (lf 9445854497302812360920))) (node (node (node (lf 148437157003280) (lf 70927023808609) (lf 148437157003280) (lf 148437157003280)) (node (lf 33538661834773) (lf 6862900443329807499280) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465227) (lf 9371954891426951331886) (lf 5436465227) (lf 5436465227)) (lf 139104396091627)) (node (node (lf 118759605043336) (lf 3260687) (lf 118759605043336) (lf 118759605043336)) (node (lf 8254873651) (lf 9371729701549977747484) (lf 8254873651) (lf 8254873651)) (node (lf 8855446076609772716176) (lf 7527136375461634375738) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 111225898279995991999184944)) (node (node (lf 88521357631633) (lf 3244369) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356211743) (lf 9150449838557864919070) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 8855446071655795523656) (lf 2056347) (lf 2056347)) (lf 113039213253971786519461942)) (node (node (lf 4094009357) (lf 3506559) (lf 4094009357) (lf 4094009357)) (node (lf 9445602264933595545760) (lf 9298167914032467279916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925349) (lf 1769560) (lf 1925349) (lf 1925349)) (lf 9372081034555501134010))))))
set_option maxRecDepth 524288 in
private def p525267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c223815f06262dba4e6c6130cd237f421a863908ae06c46fa83f1125e11c42c4858f119124be22b844d08963ce4371821f0dde080479f47b98546207c3b241b18b723d1a049c6ab086a009431c8873003a142430a8f5b12d625b44b888d311ae237c47c8913125e25f44c589d91f023804383865d0dca1b8c10f847d03623e1404180891bea022c049814902a204c46fd83f1033a16c42a384c30f761ee437f81c9139a27bc4994f81922618e47b98df7034602dc39e8f9702a237ec1638ead04ea1e846fc827b0f563e027cbc00101c53e566fb8f93834602dc39e829104e93e4613d82ef04c53e3e39887c30f413c060a983031e013e3646989a51e313e2e0078f17092a10c27c4c5b90122133426286ef08fa1b8a7c3c2290d793e160008f838296038a7c0c80b0ead3dfe05b81a3052209dc18383090b013df61638ea906160c342c04f7b82a208ac0444f7991a63dde48980e69eeb05440714f73934a3b2a769ced30ead3dc60ce806706e53dbe4d38ecb8cb23b2a7b4c001029602440718f6909993db6000814b1e8e3dae0718f6992f63d9e4f889129e8f00040a5809101c61314266891708fa1bbc46d8f4711fa3c2a7b2c5890bc53d8e4038f61840219ea7afc6ed09a61b927aec5bb0a893d6e284861508253d6639587af0ef53d5e30889b11eab196433d4f538e563a144f088d7134e3c62735ce6b12253d463b087690f560a643c0872f1bed3a163958e849e9f00040734f4d822e04cc02b82051bf13d2e37986570d713b3633b86790c1e184440088071c0a37e43988ecc9e93196c0f94e5b8002396a7a3c6330dd53d164dc88f5933223d27a1c2031e7d3d0632d81ff03e53cfe32c8f3d83e619dc79dc93713e226c279cc44d08961bb279bc00101c93cd600080e51e673b9c0444f319dce0202797c5b71e5b1bec261499191c62642795c10105860bb43d04f299d6a039a793c0e70f0a3c9648d899913d13c8e4658e089e431eac78fc8cd1c113a6e74d8dfa925724ac4cc8a089e3b05e448989f112453c6e4e289809e3318447604f17817202d42c04e4b8346392a78ac91713ca2572384c7091c011f1e3e38dfe9e2724e44f989149e2325ec787c9f111f13c363d7872b0a8626244c588d311ae277c4ea877b0bde1d4a785c21f00fd3c264f889889e0f215c6fd4f059bf23c0e1488df69e030104095811489c313840544eff840237e277ec77b1daf3b5c3614efb81061afc77cc9011332271a77bc73d1bed3bd63888dfc9de719dc33981f910020dca778c2f51d153aa60d180b71d513bbe17781f69ddb196c0fb4eeb858e1ea2774c0e31dcf23f4772c9e5122d3b8e4f580e71dc3239c48e4edf8f52381a745c0011d153b7604d824b00d53b6e4898ed993e2274a76bc9e313ca270276ac94d1d56039a745c72d1d153b4e4058df89da32004401836d07d63822767c6070bfe3b3615187689d97184470c4ec99bee3b1e05b8291060209da762c4570ce53b0e05b829901b13a763198e9c9d8319642fd4ebf8a42148c2c04ebd8e56184475dc8d7134e17ea75cc3e905220c041b44eb780021cbc1324eb584ca3ace48a8eb193e6251a757ceab01c53ab605b81a305220c041384eab91c6246a754c73d04f13a9e4768ea593e224da751c229178d3a86750893e9cc30bd47304ea181063a7e47189009d3b21843764e9b8be217bc41d88530d721bdc7044e99816609fc0654e9783fe015274ac6850c193a4e058827f05e2098a748c22501113a3e178825e9d0717cc1788e829d1b004400782b1057a09d439e8e069d170a041314e8992723a1e4f988fa9d0b1ebc3c04e838166396a740c1f903e539fe1128e7d82a201fa73dc9f3127139e639e82749cdf17cc1b9836f04f60bbc1808e6e9cef0c1440c836e9ceb0bd41314e7387e237d23e6c7cd1c0d39c632e87070d4139be1318df69caf197472b4e6d91ce2392735c9f111d939a612880a49ccf23444f8897a9ccb39947338db3112e34ea733c895113634fa732cdb71b62226469e4e6384e237da730c1ff03e90f461e88dfa9cbf1d8470245df8bbe37d21fcc7dd0bbe0fe44664e5d9196155446340f181e237ca729c0b31ca5396e15a82649cb3023c0414e57802218cc7234297851a0a5c0f44e5587b220141a14e53856a394617d8264808f011c0014e4f92ea016447bc8e711ed1c5e30d871710361a82726c021015e142c08c80c89c9702dc00c4e498e2e3802723c73d0c19391642083d90739390e400867a9c8311b438b84fa9c7f10cc31c80211c5a380471e8e050c2a385271ec7310c36183271dc50b019138e600d802b0832142c6f94e378a261454215843d1bfd38d61cf895d11b6245c0744e338cb617ea3bfc77f0bee1e0a718c8010a1a1d343a88611050e38be70088231bf138b601084630c26105a715c2b1057637dc0d187371c530a6405b82749c4f03243a480c69c4b1cac3d785150efd388e30a850908ba104a710c65b044e0bcc0ff81f09c3f1cf40d1827905921cf413c827705820a3c0f44e1d8cae1bcc705479b84f60a041438df71be61cf405b860d0f3609d270dc65b044e1b0a70cc72d0bf5385e219843d082614246ff4e15886610f46ff85090831384e20984170a16006c6f9813100d538461eb814f0735383e045809d1bea08ac706c14f0109382e309845b0ce5) (ReplayFast.packedGroup 6 0x29327f6c73119e61e4c3b0472388ae06c21f9c639012638246fe8e010df637fc2db845702763dec6fb867d07e6148c7028f65054610d47f68e030e3a33bc6bf8de50f26107c6f08db111021adc6a583a918f11c7639181e10e3921d66778de31bca1e4c43a8de09fe31cc43b18fef8c1a1e4c5234fed9bfe37f421a87311c1216dc7f6858f08e211342258f390dc608b439386470c9e29543064fed9bfe37f421a87311c1216dc3b487650c321e4c5b78cc29fc31cc4226844b1e721b8c11687270c8e1f143b14fd78c1a00442184f7391a625123ebc91d0fae1d32775c73d1dd519f631c80931c1237f470086fb1bfe16dc6fb867d1bf2201c7b98e050e621e7c3e286131f4211c42b7857b125e3d9441a871d1bc53e866ff8dfd086a382470086fb0b6e16242c78d831bc6111c0ef87269ee7201c3088f9705021ed43968f71929e1d3c3ebc8e713b919f631c80931c1237f470086fb1bfe16dc22b813b07e6381439882a30f3e1ea43e487c50596184c3eb8e030cae33146fa83e90cfa3bcc17789b111a624dc792c22903ed33166ff8dfd086a38242db84571ed12dbe01f84468faf37f421a86390e621ea4165879f0f8a1f24151813b08ae3db46fa83e90cfa0ed41db8f3908e216242c78f708cfb0a8c09d83690412083c07681e887e718445b78f730f6a200c39688d31362274c500867d0e9e229c0fc827b07aa0da2049cdfd1bfe024c7928fd71f56381c6fd82bd1bfe14540008457086a3f84702861b10360fcc0d182990e6e38a43b181510fae03ac16989170366236c7f188fd1d96380a1f9ce071bf60af46ff8515000237dc1f98df905e23adc4a388d7122a054407543f39bee115c6ff8e070a2a37ec15e84351fc2381440d861b042a3e8473883f707e6380c1678843198a00fc0804fd79bfe37f40498e070a2a3c947eb8e2b1c0a3fae3d78fea82a7054c6fa4feb88ae10d42848f5b12da3f9e46b898b0a853f5e28a8fd71fce37da7f4c0011dc53f9e22b84351fc2381430d881b1fcb0a6439b87689fc718d4383865d0dc93f867428f5b1fbf277c7eec9f112d53f6e4f289489fb30bd40f74fd78a2a3f5c6fc800105ea3b5475b4fd788ae0fac4118fa11bee068c14883011d8e0db439b8133027638146fa8df11d0a02544f588f713993e8641184570e5e3dbc74287811c0a1eac30d82a30ed53e3609d8df09edf1cbc00089df13c2234c46b88ed128e3e841308eb71be209ec177813b06d93c967038e011ede37ec15e8f8d1bf23f246fb8f251f9e38127eac22b1d9605441cf8fd391fe3f464e2895e9f9f380414c80b703461cdc13b82ef1c0e37ec15e851500023f360a880eb122a235c49c8fcb8cb208040fa4f258a2a00047924fc9857a3ed27c6ce071bf60af428a8f8d1bee068c05b82911e9e245448d88d711c624e44f48e851c0a1cdc13b82ef1f8f19647ddc22503ed3e367038dfb0727145439782bd0002196417d8eb7128e252446b88db122a278449d80eb0f0a0e4c0fb4f6f9c02115c7b78df91f7637dc7de8e2b1c0a1cac7abcf8d101608047ab4fbd9f7a38024dbc8df136d3ef628a8fc31f7a38127e2c9b10ce53f0e05b81a300020a6439b827705de19641008fc183ea3efe76989389f7b14547a94fbb9c023dbc6fc82bb1f693ee6397800104c23adc19383230cf13ede46b89151e9d3ed632c820105ea3adc7d9cfa903e93ec675889e09edf3eac28a80011ede37dc0d18ead1d8e0ac439b8e051e4b039c7928e849edf04ec1f5851505763dbc70282a3103e0db41b982ef03f23adc4a586591f5f07d47d6c8df12793dbe7428f6f13e62782049c0931f5700846f84fa99292279449d4fa78e72197c3ff4fa5840607ca7d1c73d1efd3bb61138eec9f430004132826105de09ec4e6836d012a3e7e0998df49c8f068c7234f9d85ea07d27cdc2030ced3d1e1fb8f47029a37d27ccc9c512953e5e000872d050209827c4c659040607d27c0cdf71ef70b1c75649cd939a0db27a3c3d507ee37d42dc81789e33246c13088e312993b4e46b8ec3922a039a5b7c72d00020bbc132894f1e32239c4d749cd86d6045c0fc8056812718e46fe8dff08ae10d404982b11f1e381428486151eb625ac4b6897111a6235c46f88f9134a25f44c589d9139a3804233846f1d862dbc7014ecb89063dea761c7070cba1b94371821f08fa3e240448df501c205442a1853f1bf61eac2d883f11199273615889cd1d9637da4e6c1a3016e1cf413a87a104f60a443d58ed2812737fc6fe84570126380c4e68e0108ce11bc7618e051dff1cc43e1861b10361d82761c4350c2a3d6c4b588d311f226945b7cb6f1bee120c75f8f7b1bf53afe39e8639058e3aa43d4830b061a3afa5b7c72d1c6527366fe863908ae06c470287310f861e7c2898dfd0002115c7bc83138cae1bcc30989b10cee1ee477f41b18c2610d42848f5b12d625c446988df13b23e02049c6391bfa37fc22b80931c0a1cc43e18f8f0f3e148c0d88e010c3611bc383881b0cba18343b188c5118e06840d1829f0bca0fc416641b18c721cc43e1879f0a2600047bc86390e621f0c3cf85230a2637fc6fe84350036115c4bd87b91bf227340d88df502620c4c7618df6862704c43dc8df91bf60bc412a8dff1bfa10d400d800102a203ac48a88d7128e097413d876701b21d9430c80ed016a)) (q (ReplayFast.packedGroup 6 0x29c66ff8e091c0e1ecc30d85b714e23fd46ff8e091c0e1ecc6ea8de914da20f474a4dd59baa3d443064ff58e521cdc3c08df713c2235c4a38fef85ea3ada7a8ce071c1218c431a87e71c060b8441e8cf49bab06840d18a4705c20b42538c65d0d02380c37b883d1bc929a66ff8e091c0e1ecc30d8dfd0b6e006c7b28a690a4a15942ba80b90e6a29c434286911baa378453686f71d2b18346ebc6351c0537563af80d905da1f9c0f38101026211ca538c735000240247a8827b053227846fb88d70e5e251c1304a699bfe382470387b30c36374c6728a691baa0b8434287590fce18c43064a3d8c3637fc6fe8e090b6e18e43988a3d0f421e7c2918f651bae200434286911d2a38f4535887d14e1375e398861b0ec128f639886391986186c6ff8dfd1c1216dc3e487c51bae148c29087931eca3e846fb8ff514de1a14348875f1c7a3fbc5358a3d14e20ad437b888504ae37ec7018a51149a0e8c3724ff58e623e846fb8df91c12379c71e819f034229c443b887b14d6294412781e901da10126f3c65f0cc22cac2c88de70b0204ae0958df09baf1f1431c8cc31c12375c7fa859f1ff710a47fd84309feb15cc2b886391bf2186c6ff8dfd0b6e3fd434e86850ebe38f47238a3d14520c8c18b8a4c9feb15bc2b187310c721ea41588df90c3637fc6fe85b708ae29bc7fa8473086a04c46fa8f6d200a3da2806cdf70ae615c46fc865d0d02380c18b86f705ea34826ebc7310c721ea43e287c9198637e430d8dff1bfa38242db8f65201a1a74342875f1c7a391c51e8011033e068451482cd085e0cb401f8dd714a140367b287310c721ea41588cc31bf2186c6ff8dfd1c1216dc22b8a6f004210d46f88ff5026237d47b68e030dee33127facdff1bfa1f142db8b2b1fea38f2595c65d0d121a0470186f716560cfc5fd4de78cba197c34486811c06160437b81ff05ea04245f04dd7859607a41f68f2a9987186c6ff8dfd1c1216dc41482a3200e381c28a87b31c56375c6618dd31bd2379c3b18cf1201220f441f887b0c0a181c2928e031bf635342d283a90dd9330e6ff90071c0e14547048e2b1bae0a8c414861b1bfa16dc6ea90090a4a158c2b78473086a04ec10a837106e60bac3f381d30ca2330c1d082d2a0170bb43f350098e6a1da26ebc2a3105216242f185ed0ade04cc239821503360dca6eace091bae33946ea887705c2374432687e6a00f0a8c414861b0e621da2756c2b1057a0aec3f1cdfb1d5a37da3efc7df03ca1f8a537ca6f0c1a19743408e030dee378a802c6f71c053a563cc879314da3a546f35003812640068008dfc9f4f0c1440c8fa6a00337fc7048e050f6a3ffe2db845707e710d42848f5b12da235c4c585468363024c0d883f31c56381c31c8fe09f43068c714492f9c1238046fc88070c721cc43d485231eca1e843e28dfd0df637fc2db8fa10c2611c42bd892f106a1c746f14fe19c56381c15887310f421ea428987ab1c0238246fe8dff08ae3d5e21a86fb0b6e00042a28989131a234c46d891312fe0394797807909993a2e6ff8dfd086a1f147048e010df616dc7f0871d16df2dbc6bf43f383620ac40498e091bfa380437d8dff0b6e3a2c6fd82bd056a381c6fb86390e7a3aa43d487a10a460fcc0a88f651766043c0af4e8b8126381470081b10562115c7458e0705761cac6fb8ead1eae37e2745ce091c0238144018dff0f6a0ac46fe86fb0b6e115c31c8fff1bf23a2c6fb873d1dd63aa43d08523061a0fcc7b288311bc53a2e40186110e5a0a043a789d313aa275c46988d711b6251450189b51d16229c18f8f549fff38247008e05100637fc3da86111bfa115c7bd8df70e5a3ff621a85091eb61d347f8c971138a27621f9c64d0e4e07743f441b1812638246ff83f31bf606c470385150f6620fc7f487829fdb02dc6fb41b187e6024c00d81b11a9f353c7d54fbd9ee626c26a7c6391c0237fc6fe8e090b6e3ef46fc88071ffa148c7b28d4f0b1e3e8430c8fec9a9f37ec7048df907b238044038dfd0df611c42bd88351fe2378c6a7829f049e0ff27fec7310c721ea43cf87c90f8a3e843918471059a010c2258e4b08523fee01784469f7b1cc431c8dff1bfa38242db82a302763ef42918f6510ea163c238844d08963fbc3d08ff903a6079430c8e4705993fe606c800f16de10b27facdff1bfa10d45b78a549fdf1cc43ae8fee90eb37fc6fe84350e62382470086fb0b6e21d43b487650c321e4c3938cc303be111a7f8ce091bfa380437d88750e3a113479c8ff1048a18643934fbd8e6218e43d4879f0f921f1439182cd1e1302dc06c472383a206e4223842e836337f47008dff08ae06c470243f3812638246ff83f31c0e3c243918df89e131ecc28a8dfd1c021bec2db8001100e3ef46fb872f0f02277c4f088d311ae28044a388a704c20c7475b472388ae37fc7048dfd0b6e380437d8e070a2a3d4c70284351d8e37dc391858f08e215bc2ba8f650a4a35de6ff8e091c0e1ecc6bb8ce51ba2374c32782e10fcd3b1e0d187371d8d1c8e3d985150e5e1e044ef8f6f11a60fa44c48f5d1be919f6784891287e73eac7008dfd1bfe1c8c702873107e6068c1638e2887e7024c1f98df90c7219f42918f651fea163c41a8ff78af611c27face010c2637fc6fe84351c12201c37d85b710ea360c38e864f125e3e842384ff385ea) (q (ReplayFast.packedGroup 6 0x20042fb85ef0d123c9c6fa8ee301163ec437788cd0f563ee2784cf091bed3ee622b8ffd1bf93ec631185f50bde000433989b311ae25f426684c9086611f42148f778a26039a344c68912253d1e08b8133027637d46f8814d1e4e025448bc91702e6236c49347618ec23d0e1fb8df51e4e244c469892301223d1a3b0c5f70bde000446588c90ec21bbc3d5827b052237dc1308945128e234c46b897b13a624543a98f271bea3b8c04584cd0a56039a793c00116df053407149519c02024c2fb85f50bde00046fe8dff08ae0fac7bd8df712a220042c78ed916de1eac46686ef0ce626c44698913128a0984132827b05de0da41258a510e42076c7c28df51dc6019c10d4a519c0217d422b85ef0ce626c446989131bce37d477180671be2294423b4ee3800206740a480e296df17dc2f78b6e9db3163c4008e010c4637f422b8133027637d423b844d0896379c37786f31cb71b8c7014de78bea17bc33989b111a6244c7c24b6f88ae3ff2595c5f70bde00047b8826094db3b644a2495187d638040498dfd1bfe232c46486ef0f961f3c4a881330b2204ec6f8847714a21c840ef810094a3188c2f784571e72087c7a1495187d63dec6fb85f70002115c3b0893184f623a613089450d13234c4b58f94877338042fa85ef00021a246fc880b11d226c41dc88d30a623dda474c80b08ae3d82344cdfd0b7237d42d88e010bee17bc22b813307ee24c4474827b05221a246fb43b98bee17bc00089b1136a234c46d891313ae0ee2498c5b10bea17bc00087ab0a62233446480e70dde200448e867311ce26ea1dcc3b90e9923a63b088011ff91d8646586ef06251a262fb85ef000209844a2894711a6235c4e989150ea60ee629480e6862717d42f7837306da3bcc0fc82ef057326ec0fa828991ce2502049c0011bfe024c41d83131c12396c15c8e5b0512186c04983131dda37fc6fe8e090b6e18e4398839305623e846fb82b51bf621844318e030dee0ee46fc80d31c7a29ac34a869105ea28a45378a4d066a0e9c52840d38e62186c34486850d021d845fd8a6f0f1a0cec5958de71952034c28243b99cb6401c14443938e62186c70483930f7a37e41dc8dfb07b223a471e8e470342291c52882dd059923a63de861b1c121fe432e868510da1d8c14c900c87731cc41c987bd1bf240446fb87611c7a291c1dc8ff28ec3186c34287608f7b186c41482a30ec50e4e3d5878f14da38f432e86811c061bdc67742899cb6024c1898dff1c1220ec00082890573381c28a87b31c563b8c3bf42899cb6024c1898eed1bfe1cc40d3c1a71bf6402c7048dfd1c021bec7768dff0b6e20ec22b82b91bf2201c1ec88a31402280c46988d7128a26cc3de82890c1e0e4a3dec00104f60a646fb82f104b90ae67048dfd1c021bec7768dff0b6e006c15182890c32008421a8df116de04ec15186390e3a1b3c7fc42898e6218e414487ab0ecd0a267048dfd1c021bec536860d04461b1438e42239e4e33ba0d3ce091bfa380437d85b710c2216c38e8fb119de069c6fc88071bc6163c41a41a7a02237dc15c88611c061d0c060801d06360a8c65481a705ae095c1448d2112a20ef41df88e918f22ecc498822301c207246e887bd0f1a37827d8cdfd0b6e380437d879d0f1e37446f0852d1b853e5621a8f5a9edf0ac415a8f949e4f1e3c6f04a6d94da1e3c52348e39bfe382470287b51bfa16dc41d88e29ddb16847b24e5b862640026eac7b51ffe37f248dc7870f2e33c2471c4571c021bec3088803113a280c46b89b3072719643394313812620ec6ff8eed0626186c40d83931bf6375470385151c56238c6fc891b1fca37da48dc72f05e21e147d88e5a91c738ac28a881b0c360a8c7938df70e6e3d3c3b1891b0f56238c4f487829e4f0a8c715851510361cbc01087851be2278410a813b11ae0dc44a382ef1d6d375640d861b00021cc442787c31fd6380c3b18df904f60a646fb82b505e2375412e4393907600046ff88532022381c6fb85151c561cbc79343139dda024c6fe8dff08ae38041898e070a2a38ac7b78dfb1f721cdc1c98df69f73115c6fe8e011c0e14547158f6f1bf63ee46fc8fc91f9e37da7dcce2b0a2a0a8c1c98df7034602dc13b8f4f05de245446b865912723eea7b7c83b10ae380c37986571ede37e47dc8df720231cdc14c80b7034638a4807c3b904ed3ee6397878513be278446988d71362251c7dc4f6f87d63b1c40f8df70e5e3dbc3c2500b85620ad47d08df69fab0bc47ea4a3f9bf637dc6fc82f1062228fa189c09310a637ec4278e031dda1f0c3988e011bfa115c5348312a01327cc4df50038f861cc43dc4ff58b1e1d827f5c7c30e620a8c40f87629ddb37f46ff8e051dda248670385151fd523ae47589209ea3068c6fb4eed8126214c6fd884f1c06115c6ff8dfd1c0a3a5621a8f5b12d629a64698a689bb337646fb4de9872e377e49c89f312b537761778fd49bb31cb417d8e5b1bab3ea47764bf99362234c49b8fca94e3378c6ec85291b9529a647c8eca836314a466e40939bfa37fc0498e090362400c6618df9147a381c28a87b31c5629a4538859f0b3a37546f48ce91bbe20f441f8e031bf618d437186ed0d2a1a441da8bf91bba0cac68e4de99bd210a4328900a9bd3381c70486310c6a1f9c70182e1107a33b26eac65d0d02380c37b883d1bb5) (ReplayFast.packedGroup 6 0x3d6c4b588d312263c9c6fa83f70d123c0c1b9470d9046024c2fb8dfd1bfe0fac7bd8df71f561a260008457042a04ec498837284e3239c4a741a79bfa37fc7008271086a1c340d38e070a2a38ac3448e091dda16dc37d8d770b4e14942b2857508e11a2604981a71c0e189c7018e2b1bfe1c3470088570d1229a46fc46898126069c70386271c061c3442b8dfb1c5637fc6fe801b0546238a0d3c70d1bfe1cc43448eed034d1a26398870d107637f442788531c0637ec8018df920163f546fb81a3016e0a64344470d9bfe37f470080930bea17bc00084570e1a37e443a8e090df6201c33989b111a6244c3d48e070a2a38ac07347a99bfa380443a8e090df637fc21a84570b6e024c2fa85ef0e1a37e440386731366235c4c586230e6224bc15887a90f42144c3d58544925f006c6a784571bfa380470486fb0bea17bc6fc88070ce626c446989450bee000449782c71bee2cae17a826494d33f3c7da8df690eb21d47038dff0e1a37e47008e2b0a2a3ed47e18df690eb1c346fc88751c0123360d0860c90eb21d46fd87310126188c3e1879f0a263e3c15885f7000223346fb81a3016e0a6413b82ef1f992336289800105e23ca243ac0010126188c7c782b10e621f0c3cf851308ae0b1c6fb80e70bee0004489891511a6235c4d88947119a098419382648e1b024c311870d056238ac7038f8f1fc11c366ff8dfd1c02115c43a8e070a2a1c3470487b31ead294629e896d13e6262a386c09310ea37fc1518dfd00361c346fd88e382663c246fd8e070a2a2cac7598eb68e1b207c15183eb0e1a3b1c6fb8f430b2204ec23b48758036400c6a78e011bfa400c70486fb0546024c7bd8df710ea16442c78f4307d233146fa48759ef637dc7008dfd2006382437d8dff054610d404985f50bde115c43a88011db219cc4d988d712fa3cbc47185e30ade11c2471ce011bfa382437d85b711c6380c38e86b51bc921d643a813b08f5238e2fb80011c0237f437d85f508ae17bc33989b111a6251413282ef1bce37d41f48a5106d121d67bd8df70e620a8c3118f4307d217b42388e8b10ea1e7a148c3eb1bf509c670080930bea17bc6fe8dff08ae381413888e3052237e44058dd914d2381c31382bd1bbb3c1c7014dd9901617d42f78a691c0e14547a74a69909e214c7018dfb0de619cc53489b0852320ec7028dff0522381c28a87af1d5a3fa43bf429191c6214c6fd8f6f1bfa238c4278e0310a637ec41d8e051bb2068c05b873d05221a266ee8276826704cc7a385b91be90c4e7b9896a84e3381470080930bee17bc6ff84570626381c28a87af0d1237e44058f6905620aec6fb88cd034602dc4d889b511a6236c49b89d70e9e09ec13882ef1f953da62f7880b0bea3d3e7b080011e6f3de44d846899c0e3ab43444eb79bf6381c17d8eb69657054479b46899bfa115c344470d9c0e189c70186230ade15d4225844d0a4a1c347fd495184f63b5413046899c0e37fc28a8e050d123d3a189ce051c02024c2fb85ef1bfa37fc22b83131c121ed44018ffc8627381470080931bfa37fc1898df91016115c7b488cd8bea17bc7b048cb91a6251477843f3936a0ee64f289d686270ee47028e010126188c2fa85ef1bfa37fc22b88cd0b120c4c40088bd08e2113470186f31ed90c4e2c48dff01260ac47c98df7056a37ec46583eb1c0217dc2f780011bfa115c595856f0bca04cc21a83f31eb61eac4b588c711a61bbc4a283131f2225425dbc8e712052cae2c48470919b37fc0498e0507720ac47c98df7056a37ec46583eb08ae2cac5db844b1c0a37f46ff84350a120fcc6b78dad1b8e1eac01f86b5119a111c7c2c70d1c052ede2c78470965737fc04982b11f2637dc15a8dfb11960fac6fe845711921eac1f9495186de0f2c0fc821f1e7d232e1f58e010c4637f42d889510dde1bcc4658e030b1e3ee24a8cdfd1c0217d42f7845712a220047b649519bfa16e46fa81330b620fac7008457062623243b0c27b0f561d82474c94b04063eba3b0c5f70bde10d42848f5b07e33fc43a943b99c0a380404986231bfa37fc22b83b90ec237e440588e90b1225447c286ef0de6380c2268b2b1bee1cf41f88ebf117620dc6fd879f0fe6054428986e30dca11f410f8f3487e3202c2c4800108ae0fc46fd8151176e234c48980e2976f202c2fa85ef13623d82595c5f70bde00041408f97165625144a388d311ae274c48a87550a5a039a1f8cebf07e237dc7d888c691d338146fc80931bfe23a45db858f1fee20da7d8c2810f562caa5dbce0110163e1437788cb07e237ec0a88185176d3e16700880b1f6123a67028e011bf2202c04986231bfa115c6fa88e90b1e20dc3f98fb30dde1bcc70186e30dca11f410f8f8502963cca46fc8df11fd3ece4058de691d337d42fa85ef19e60b7c080803f00763e146c18ae3122612fc4698fc48ec337fc04983b91c02188c6fe84570ec216244a88fb30b1238043118dfd11d21bbc7e448e987ee04cc2fb800108ae0c4c13d829111d237da7d9c801117a3ecc7e4c6f31c063ee6238844d889a112c3714fb39c023ec62fa85ef1bfa115c7b6c6731ed326d446d896f1f293d0e2fb85f500020dcc1b681f905de3b8e7d9826492a337f46fa85e50a46167c21484331ed23db43798e028ec3024c6fe8dff12a237ec7a184571bfa38046fd8f470ec2)))) (q (q (ReplayFast.packedGroup 6 0x11bc70044699c0211a46fe406980d237c234dc69b1c011a5e34b8e0089cf139c6fe4477808a19a424c847688f70114334849908f501860308df088cf38042338df088cb37c42328dfc88e319a424c847088db38046f8846d1bf913962728dfc89c7138c6fe421d8cd2011418d821c90df21cc355876d06ea21ba13bc7370016002417782f304ee0a4c6fc4cc58c4e330e4218e1a994f1064489cfdd1225325605780e3192a03225b7c0af16dd18d60028635086132960578f829947189c42186ba99430b1415f81e891b7236c46c813a85830b0416481e8922302c4396828304c1147e28f8e0691cf239c4884c9d84f60a0c13a4c9b878a21ac2bf815a918b23147044c6598ca032a64ccf73120d0c366fb830d1bf5325e05780c901ce32567b3890698cb0cf433a427584ea37da5d4c0af164f052c0724b258c4e3d2a590c2c11bed2c6e22d8f2c962f1a343934b139f1e381a1b9c3731bf12c2e32c8f6283470ac40d14b0987b605340ba4b018cae1bc43394a6f93e223423d0c7a11c0d0e9e1d38dfa94d312a424e8d608f3f1e7c7034a678cae1bc440386748f4b1e947034a6584ee37da531c6271c65296e30786010bfe17f4372879f1c06381c313872b1c65294e39785fa8dc7380c3718e0887770eec6fd4a4d87aa0e5a1d1c3a31bf528f632c86270de63e1a1b8c3711bf1216e703885b1bf504ee057800280e7006c0118073027637ca51dc9a911b624ec7a44a398c96193c3514a298b56169c21446a98452196c77d42159bf208546f840a7814e077c05146a58d5217fc35243e18012004c03541bf87c206fc1f147a785620ad47f681a28f47180c303879e8e231e8c30287a68dc71c443714a158a26145431c84309427184c2318f9a83470ad415e8df71c0e068c73c49318ad2158c436863310d5248639b87629103043c1db8314881f0b1c13941d983b2077c10c440b85be03fa204c1a30176042413b432f8c1e184c30a8e011c0a209c349869d0d0e206c4148e091bf2102c204840f065e22044988887113637246e68d7114ca2482498ce09065e22041ef8df5031e370c4428dc51ade371c53189218eb20bb4529488187be37d40c78899112e370a3d4c9311bed0cbe70483df1bea0f646fd832f1132225c4408dc3030e06646e68d71174e2c8c2d085570642178c68b84d7077a215a197ce091242226c3d4832f0ebe3712197cca1065e2c82490c92119460cbc59149218ebe37223d4ce0907be37d40cc818707b237ec4428a130eb61d7c6b98dcf164a2ea453383210c1a346449087a89427284c592832f1949284e2ac875905da284c1978b27142a29345894a139476329c5268c968817184c70086151c0a206c70488291bf20f7c6fa88270c1e28a40c78a130816365c44b8d990ebe2c5c1978c98942738241ef8df5031e284c51c8a5d1ac228f46d285570eb637fc30687b30c7318e47034a399c120f7c6fa8199030e063c1ec8dfb110a225c6d58b1b1732358c2d083210aae178c68784d70f530ef43d44a139c120f7c6fa818f0ab21d64176875f147a2214509832f147232745268c949427284c58e8b11149b29343064a3d99360cbc58c4a298c26380430a8e051036382430788e30eb20bb4514840b14b629746cf8d610c1a221c2ad8651147a36a252dc2ed1c12221444d8da314b6357c529c60d0ab629363288a3d8f161f9a514cd9711363652498d00f04e924be529860c9243135c36d90051bf9238e4718da51132367a471c8971136368246bc8d31bda221c6f048d3913222046f248cb90ea2c041908c9290eb0c741978b0890af208c550807d15ad208e03c807718c51ea63d48ad900fa2a8a3d4c07700f231923b0c0731be11cf61a1894513e22552344c87910ee35fa1d2c5f103e90cfe1238404834f0e946fd40d3849a101205bc0bb017a1602049c1a70126188c05b861b01a6381c3138e030cba0e4c6fb8dff0d1237e439e8e090f6638ac28a833f1fdd0e4e0d187370c190cfe6ff8dfd0b6e10d43b0894481a737fc6fe8093016e1a246fc873d1c1216dc30d84350c461cc451e8eed07260ac47d08df7056a37ec430886310b6380c37b80d31c7a295453586950d22193c17a8a2914de1c94526833f066a093c18b810916151cf630d8dff0bea206c77f8e070a2a189c7158e031ce21cf442b8dfb03f2145400082f31f811cf60fc8fe3043e07cc7db89388d1337fc6fe80b7086a024c31186891c12330c2db883b1dda1cf470385151c561ecc3bf89df0ec3234c4c485448e7b0a8c414873107260ac47d080211bee37c415a8215027637ec1b983a706e11a26414861b1fd6381c3138e031ce208547d540b79bfe37f470280b712410fae041813391f6235c49c81f2816f37fc70280b71baa382205bcdfd1bfe115c05b884f10a6380c74a8dfa816f024c3118dfd1bfe115c09982b107d637e43448dfb056a37dc0d180b70e7a09d43b087a08d1337f422b8fab08ce11bc75f84351eb637dc465896a87d704cc15880930bee37f46ff88231f2637dc15a8dfb07d63eac0008457042a04ec1b9836f086a3d6c13d82ef12ea09c413141339bfa37fc0998df90d1237ec0008457086a3d6c4b5870d91a6244c7ba46899bfa3eac22b846708de3afc21a8f5b1bee25d41388f968267024c2fb8dfd1bfe1c346fd8fab0266208c22b8215086a) (ReplayFast.packedGroup 6 0x380a32ece030cba380270bce171bf938fe6fe8e3f1c0d1016439831b02c210121d5c3ab1bf50d761ae8df886970d2c6fc440390e605841ba84029187230c704435b86b637e21d9c3b31bf50ff6439837506360ff20c2c1851be90eb61d68dfa916722cc704434d869a37e21fdc16106ea0c6c1fd43ff90e605841ba831b07fd1006439837506360584200435f86be37e20cdc19b1be906560ca8df487d337e46fa83e91bf522de45b8e08875f0ebc6fd48bf917e38221d8c3b11bf506760ce8df489ff13fc6fe44f589ea37f227bc4f71bf9233e4678e08909f3824701884f1c0d209670488251bf1208670088211c1139067c28e08915f22bc70445df9c12177c6ff48b9917238221fbce091bea0fdc6fc47c39c12381c3e18e0490373824700881b1c091f567048dff0faa381240ece09103a38123e5ce090f96381a3edce090fb637fa429cdfb1c12214c70347cd9c121f346ff47079c12380c3838e009c6338247398dfa852338241488df89c5f38bc7044e1f9bfa38046f88e411c11384e7048e491bf9383e7048ef51c05176e7048dff0bb637f21e4c3c91bf51476703851d1bfd148e2918e0690a338244288e0690ab382442a8e0290bf380c42f8e0690cb380c4328dfa90c737ec4318e068b9f37d42e78dfc8b9737fc2e58df48a37146c6ff44919c0612446fe45cd9c1217346fe45c99c1217246ff45c79bfe171c6fe4475808a12643348474907321cc3a1831b0cd220e241ac8730cd20c6c41a48378cd20c6c3a1883688f30114334847888e7011424c8472832306446fa4193832637d20c4c1891be9060e0c18df4832f065c6fa4199833237d2054c161093202a2055c0450932058405540a782c2011424c80a68147126402281610145029624c8045014937b602284991cd1137e26f8dfc813337d404c8df089b7136c6fe406780ce37c2279c4f31bf913c62788dfc813b37d46fe809d1be1017602e8df09bcf382472e8dfe879b0f346fd43d387a637ea0a3c045063605840a3431586360dd418a431986ea095418c430f84aa0dd418d830e828b0c6c06081610289199e33486ab0ccd1b6e36d8e028d9f1b3c70146cd8d9a380a249c4931c051b863708e028da71b4c70146df8dbe380a24ac4951c05125e3558499092d123e701848f1bf912262448dfc891b12346fe427984f237da139c2731bed0f3e1e78dfa8dcb1b9470146e98dd2380a376c6ed1c051bae3758e029bb337f47078df08e231c44703479d8f3a381a3ccc7991c0d1e3e3c78e068f2f1e5c70342cf8eda09541ba82ce878b0f146fd4b219642381a168c76d04aa0b4216ac3750eda095416a426784ce37da1d0c3a11bf509be1378df6857f37ec15f8df68587381c1618dfa876f0edc6fd42c59bf60b146fb42c99c0e0b246fb42cb9c0e0b2c6fd43c1878237ea1dac3b51bf50f0e1e18dfa87530ea46fd48c7918e38226eace311c110b4e1ba876d05a50406293816102010b361ba825505990a9e12a831b01820a9a156c0c10e86095415640f982c2030407c410382c2149c060810281fb058429380c101f903fe060852701fd0aae12a831b0e8603041554217808a0c6c10b43ef9c120fbc6fd471b9c121c6c6fe43ed9bea0fb46fd43f59bf20fd46fa43e79bf20f9c6fd422d9bf608b470147159c061c546fe47199c021c646fe409b9bea026c6f840a19bea02846fe409f9be2027c6fe48c9919238223b1c7631c091da63b48e048ed71dac70247658eca38126e3ce091c0639c4700436f86de37e21b6c36d1bf10dae1b58df88d431a8470046a78d4e38026e2cdf91cde37ea343c6871c011a0e3418e008d271a4c700469d8d3a380234ac6951c01018e0318df0841337e41048df0842337e41088e00841738041058df8841b38041068df0841f37e41078df0842737c41098e00842b085470042198cd20c6c10c475b8eb63812147cdf7051e37e214acdf7052a37ca14ccdf71be60a6470242939bf238141498df6852f381414b8df684d709ac6fb428b9be60a2c6fb42a984aa1d0c18d82a886a30d446fc436386c637e21b2c3651bf10d661ac8df8855f0c6c0608743055d0a8e7028df9054637ca1b0c3611bf10a6e6f9829b1bf10a866fc82a11be50d5e1ab8df8869f0d3c6fc40d581aa37ca134c2691bed03460688df281df37cc0778df482fb05f46fa418f831e37d20aacdfb02aa37d20a9c1531bf503de6ff80f71be904c66fa8df3026237c20bfc17f1be906360c68df4826f37e46f881371be936666fc8f9f1be503c66fa80f11bfd17666fe85d91be917867048df50bc237f22eecdf51bfa17746ff47e58a4e1d0c3b687e49aef381c6fc8e1f1bed18863a186690c41111e2938499088d13f627e8dfc8abb15746ff462f8c5e381a319ce030c66381a31dc63b1c0d18de31b8e028e6338143988e069a9f3bdc70348619c0e37ec4308e028f8f38143e38e068a3f147c6ff43079bf20c1c6fb42c79c0e37ec1638df6860337e46fb83011bf534667828df29a2f3fb46f9426d84da37da373c6e71c050fe66fa8e0907f237fa34fc69f1c011a963528e008d471a8c70044fb89f637f227cc4f91bf9343e6f88e131be91a063408e008d0b1a1470044d389a637f2268c4d11bf9135626a8dfc899f133c6fe44e989d237f2275c4eb1bf9017e02f8df08d1b1a34700446f9be2)) (q (ReplayFast.packedGroup 6 0x102e70289211bed0f861f08df08183149c060840a8dc71b8c6fe49cd939a37e2766ce071d9a37ca111c2231c0d0e4e6fb83931c09391e6fb8e471c0d3bd66f98f8b1c05382678b8df2962738145898e089d5b37e47568df29de737cc6fb8e071efa37ea776cdf31bf23dfc6fb4ebf9bee37ec7038ebf1be53bae6f98e071bee3e8c6fc4edd9bf237cc6fd8f811c0d3b666f98df71c0e3e4c6fc4ec79be637e46fb8e051d8e37ea768ce031c023f8c7044ecf9bfa3d7c701444d889a380a764cdfb1c0237e47d38e069d7337dc6f98e05202237ea75bc8730a4e126477640b7816e37da754c52710e612647b24e9d9fea38126facdf51bf237ec6f88f011be5246e48d8e069d37381c6fd8eeb1bed1ee66f98df91c121ee470247bd9be637e470287bd1c011c8e24c85270e4528fe6fc8e051c0e37cc7f58e0884ab0dd418d8255147d3a566f98f4d1be9024e6f985270932024a746cf391c0513860b084e09d1738146fc8ecf1be539e66f98df71d52381a73bce9b1c0d392e6f98e4b1bed39ce6fa8edd1be139c60b08e071bf6149c7954e6f9bf6381c74e8e029cd33bcc6fc4e579bf63b446fc4e299bea37cc6fd8df71d7237e26ffcdf91be63b246fd47e39bf21f8c6f948b59bee380c7038e571c0117b6293816110e612642f64187830e37d20c0c1811be9062e0c58df48bd321cc24c81610bd1178e29388730932178a2f3c87302c2149c2f345eb82c2149c43984990bd521ae439876d06ea21aa2f2c52702c212642f2415f86ea057a0acc16102b105760b0837502b9175e6fe85d71c1117566ff85d51be9174e6ff85d31c1117466ff85d11bf922b645a8e0890d322b470446ab90e61aac1ba876d10d121c635583750eda21c2436c8730d560dd4436486790e61aac3b68866877f0efc6fd484d9c1221346fd484b9c0e212c70448599c062164703485d9c0621746fd47e99c0237ec73b8df8808301046f84043808637c2184cdf9061237da185cdfb061637da181cdfb060637e2182cdfb060a37e2368c6d11c051b7636e8e02878f0f1c6fd43bd877a37ea28ccdff0a32381a3cac7951c0d1e363c68e068a97152c6ff454d8a9a37fa2a4c5491bfd14963b685270a49145e28b8dfe8a43148470343cb879637ea3a1c5270e8621cc3f447e190e61db43a187e08fcf21cc3b685270fcd22c64588e08917722ec70448c1918238223c8c7911c0d1e4e3c98e068f171e2c70347df8a4e1d0c3b688730fbd1e263c48e068aa7154c6ff47878f0e381a2aac5551bfd153e2a78dfe917b37dc6f98e291c091cce3998e048e6b1cd4702475f8ebe38123eece090fba37fa3e9cdff0fa6381a3e7ce070f9e382214fcdf3053e381214ecdf9053a3812146ce05051a37da3e4ce070f9238123ecce050fb237fa152ce05054a37ca016c02d1be508c61ba82308e4b21cc35584990e4908de3558375046d08ce3558232846b1aac1ba8234826b37cc09a8df4824f37d40938df0824b37d40928df2825704ac6f9412d9be604b46fc413d9be604f46f841299bf204a46fa41399bea04e46f841419bf205046f8413f9be604fc6fc412f9bf204bc6f8405b80b637c2454c8a91c1122ae45e8e08906722ac70448139bf2204c70448119c122044700482d90e61d0c18d8832902f37e440b8e04901f38244078e04902b381440a8e00904f38044138e048eb31d64702435586aa37e240fcdf91c12207c702482b9c0a20ac6fc48299bf220b4700436786ce37e240ccdf91c0220a470247679bf22064700435386a637e203ac0751be101c60388df080d701ac6f8406f80de37c238bce051c12380438b8dfc817b02f46fb40bb817637da05ac0b51be502e605c8df286d30da46fc415b8ece381206cc0d91be5055e0b0837502b5050e0b0837502ad0116060804502c2050a2abc5571bfd15662ac8dfe8ab7156c6ff45518aa237fa07acdf301ea37fa06bc0d71be5033e0678df281f703040b0852701f508be6fd822f1c051f466ff87d11c0d1f1670287c51c0d03b66f980ed1be9009e0138df081e737cc0798dfe805300a46f9443f887e37f226bc4d71bf913be2778dfc8887110c6ff44ed89da37f271ece011c0a38f4703473b8e76381a39cc7391c0d1cfe39f8df68e831d046fb47379c0a1cdc6fb46cb8d96380a382ce030e0a380233fc67f1c011a463488e008e3f21cc35586690e3d1c76439866909321aac38e472790e61264334872689b313646fe44dd89ba37f2387ce030e1e37f23aec75d1c091a2e3458e008c331864702461f8c3e381230dce050c36380234cc6991c011a3e3478e008c2f185c700461d8c3a38023cdc79b1c0d01b60368df09cbb37cc7c68df880cb01946f8446b9bfa11ac6f84e399c7237c2015cdf3005637c2316c62d1c051c4e70187131c111c2e701870b1c0137766ee8e088917380c2458dfc8d931b2470146c78d8e380a362c6c51c051c2670187091bf911162228dfe888311046fe4e159c2a37f221ecdff087a37f211cc3750d5608e218bc25506360c5a188c25506360dd41884e499d1a37da715cdf31c56381205fc255018202fa71bce371bf91c8633486ab09321c8210dc0450cd2086a417c8730cd21d0c417483190e60c6c3a1866910611b6636c8e028daf1b5c70146d58daa380a332c6651c0519863308e008cbf197c70046638cc6) (q (ReplayFast.packedGroup 6 0x2f940518f2d17de156c367888082cf02ac0238be5095e12cc0b3417b8156011c5f2849d0942059e5f68199152102ae0b380ab17d9059e0238be5096e12d40bd8a90817f397c30386a68157011c49880471c0600fc08285568147011c5f2826d17ce127424f849b0b31011e0238bed1be23d7a023cdf10a5a003c3d48beb008e028c055855b15e62f8c7a384bb0946060c0788f4f17de2f9c59880e117ae112c5ec8269017e125c366842e814715b429680470076028c054806504a22bcc5f7816709522cc45f3810b0b5a05622b6cbf10b6237c429680ad001e1ea45f580470116115c0c1818d01e22cc457980e117b215b423e8f010dde05446fb8433098e2fa4011897b12fe03144f889e517ae25144b7826904c217cc20b4df797d610bc6fb863907861dbc5fa4df7885e3a8c6eb456d97ce12a45f78be70a5a003c3d4807b086102fe2b68573017d37c66f88df717d937c6296800f0f522fac0238589033217942cf8a148a5b1ea45f58df117e214b47008bed1ebf155c5f1804717da066401d808b0152052c128817917de248c2528f5793e223e40404e01808e00ec7ab8be709522fbc1288e011e4f02a40784e01808e3d5c5f384a917de09446f88bf11e4e193c700848317d21ea428888810da237741128bc69eaf16c40238f570076028c6f68f009eaf3c9c0238a2500ba018421180189e4f16c46f887a90ab937c60238df10b1e3c9c5f68df70ab62f8c25d8bef04a2193445c87270d2137de3d48df69e9f03c40628be89e4f06642ac85ed117537c60558f271be13d1e2dc855b17c612ec0bdcbef04a23d1a055c0470076022c22b8117031a019402b80ab11de09444f98bef124a05ec2dc84bb0ab62f8a793cf270ab22fb42ad8be309762fbc326804704a22fa417687a917d600ec5128f4701e2060c59880e117b237b402e8061003206e428887c705a20a5a7a3c03b01513c9e3d48beb1e4e2f8c2958be89e4f011c01d8651088d1ea6023803b04da2f9c3d48bed094612a45f18bef0c9e37ce22385509be32fcc6f88af28f5315342c4859d0bca0662023ca91008e09b45f384ab094e12b42cccbed17c62fbc793854c808f2a445f5804717da12f425584c117c62f9c5f78df30ab62fa42cc86cf01221c0444045999522011c5f684ab17ce12f45f184c117de2fac6f9855b17e2112c090869117e6222c79c88c88243112c2388563092d011e548808f008d03762258472808f011c54880dd17ce129c2568be31e4e2fba082c64f088d0376023858917d62a442cf844b0bca3aa40c3818f16622bcc082859901ba038428a8bd900ee125c0a88bc7109e3afc1da8bf517be212417a89ff11d6048206ec0470a162fa2023c58917d62a442ab855917c62fa425384bf17ce2fbc2cf844b0f5217a40c3818f01e22cc457980dd01c203145ec8bd7008e3d1c7a6c005001a01aa7a3c44b08e21444217868d0d223d0e3028e5e808f047c23b80470d2223741b789c505de099c4a5825c9e7316ac24b4f2d896a155c5f64f2b97ca3c9c5f784b509722fb45488e0303313c9e3278f17807e111a784cdf317d937c66f88bd69e0f23045f4853917e109b61368435083e2f8a136c26d0a9a2fb2136c26d152212f42a88be284db1694136803b1e0e16e45f685e50b1616242708dfa9e0f09b401d85510a9a2f8c5f684bb09c22fba136c26d03322fb2136c26d083e2f8c2d284af17ca3c16225849684db3c1428b84271e0e107c5f18a250d9e1b4c5e3819917da12bc5f2803b030603c46f6822500ba01841e783d1003209b408880be9e0f06647804f05883e2f8c0cc8f0399362fb2780cbed17de12d45f284c11522112c25d8be3007a3c042238651083e2fc42988bea9e032fbc5f684b517ca12ec5f1855b01e22fc45f48511112a233c2c7847110353bfe4cc89b89df7206c46344998c8e126277bc5bf1c0f26744f7897708751bf626884d30dfa133c5f184d515222fb422585810e6a2fa4702816b02b22cc2702c5350e03144407846fd97de2fb43f887f717e6223c79141c18dfa07043804e0397de2f946fd849f0962162c5f38be30b3e17942ab4e018e4e1a444458bf29bfb235400147c19c1e13f2375c7c1133a27bc4f646e98dd6180c3744dfb97de2f945f9866f0d4937e65f4840717c932866508bf11bf22fac296c52d17d137e62128be30a722fa2650cca1005e003400282ed0202061c0cc818f16622a440358af300f2023c0258be709a22f92650cbed194237de5f58df38a522fa26f8c33d06e532865f6842517c6326e29a8be8962f2fbc30185fd10a61e2c37b86f117e21a8c44a8a3989a22fb203dcdd7090601ec6eb84830c7a18e45fa883d0d6e1c6c1198bc680f7375c31e807b152213ac278893197ca2f8c2038be880f701ec03c8bc71662091411b83c689c309442704921935a105c455c99912e522065f88beb17ea1dbc31988738e621e7a3d4cbf117d62fa445588ad17e62fd43a3876f0e621e7c2fe8e5e84ef381413b8df68583381c1608df68c6b18d4701476d9bf632846fb416190e605843b68c9a881310246fb47a78f4e37ca207c7a91bf50c6e7038dfb081e37da069c8730636058406947a38f46381a1bac87306ea24c2334ca391c01149e18d8880867f21cc0b0831b067d01ce6fc80731be1076618d866903b112664398499162d) (ReplayFast.packedGroup 6 0x8f604b8be3015608f45f64167812e02ac5fa803317ce011c0b3818309fa071c70786b7178e0d9442183c117b21dc43bc807b085a2fc45f58ca10aa50d9602380ab17da00cc5f38bf50b36059c0be8af30b0e025c0e385c1133a27bc4f68be306ca2fc4321853b01e21efc2888be886cb025c5f180ab17da326c3e641c7812e2f8c0558bed17ea21fc2248bf1047a16620b3c09717c602ac5f68bf5079216640e3816710fe08f45f841c7966200cc5f3807d178d059e04b83c90b3202ac5fa803317ce011c0b38bef09fa3c7c79184f50d6202743c8858f0dc6113423c865c82cf087c24383c9012e02ac5fa803317ce011c3778e0f1c261acc0e384f7033a115c0b383cd05de07c44a08963137619dc33c861110021f0c4644167812e16645f180ab17da1e4c16383b517e223245ef853b05ea03c440f836502cd121e0a88b3087931124598803317ce0f240e380791521071e02381c701390f26224809717c602ac5f680470792383c11e8f1e8893025c5f180ab17da2fd443f883d17e20eee1e4823d9936154a0e3cbf500662f9c02386b117de13ac709846317c905ee0f9894112c626ec509409780662f9c5fa8047012e1ac45f784e509e22a440bd823d038d0e1e14481f2847b2fd404b823d108600fc023803317ce1ac45f784f115221adc5e380ab17da05ac59883c117b21dc41c38bf0847b08f40558bed008e00cc5f38bf5012e1ac45f784e517ca1614278817b15221adc5e3859b0892121c0b58b31020e0eec5ef87ed108e27fc4d189a10b7e01ec65084310b520562243c04700662f9c5fa80970d622fbc27284f102f6071c548444980662f9c5fa80970d622fbc35b8bc7048a08d221dc9f1134a17ea11ec03317ce2fd404b86b117de1adc5e382450c9e02ac5f6887910fe20f438f8bf317e219fc512855b05da1d0c71e8be90f2210ea04bc0ab17da2fd40198be7008e025c441887f17de2fc427284f1152205ec0e385bb0ab5025e05580471c1e3c7c2ad803f05da0404023853909ce2a440198be7012e071e0be8079166107060848314812f011c05585391c1e2fbc2738a91047a3c8c2c78bed00662f9c5fa859b15e6161c2e0899b133e27ec4e88979120a273c0e08703038e025c23c8449090d14e605580471c1e00cc5f78bed17ce2fd42cd8be509f6161429c809d0b82267c4e889cf08c6070229cc033008e383c05584fb007a02ac0238e0f1e3e0e1e2ad82ed020102ae0198be717ea166c02383870bc2173429c84e309da13bc6fd8bef152205ec45d86b1047a2fc4374863f0e06272c4fd89f900f22cc40838157078202ac4244539808e0e1c2ed8bf500662f9c5f185390d623c1c5f74539808e0e1c29c85da870f011c1c38bef09d213b449845998066165e31c842882f72a440bd8be48adb0bb43a1438797ea00cc5f380470d6221f45f8838709c60f242a5853980663284296cdd708590f26019838f9bae10a21c3c0330dde2f9c5fa86b110ee2fcc2c5887d17e2011c5f28be9126213bc328855505da1f9c3198e5b0fe6197441a84630a163974038418d905e1972051c5fd0bfe396a019c04701462fbc019818d17ea220c5f684d109ae24c20c6c38f0066028c5f780470b561fbc1c3818d17da22542968bf105c21e3c433886b0fc21b841e28651178e2cc4498807709aa2a421c7c03301462fbc0238bf31bf6223c51c438797b216ac01987ef031a2fb429683c910da1b845e38387071e2f7c5988533821e057a1e4c0330fde06341e485331262163c41786968a672fa4284803301462fbc5f688950ab62fc21e4c03301462fbc3f7818d17da22545f885ab17d228941e4826d0de2219c58b878d0c1a2fac34285290ab624c21e4c6070a662bcc3f785ab0066028c5f78047112a2fc43c388670dc214e426a858f0dfa2a44416830302de054c1e445398146011c5f289310d46136c23180708a671fbc5ec8be90066164c0c68bed0a5a20b41aa836517be2f5c12b85110fc514b601980a317de22545f887ef0b562fa4512875d0eb209b4433878d0f8e10ee2948bea84db1b6c36a860c831b2fa402384d109ae2f942038be282f72bcc025807180e2001c03a4033806605ec5f88be9008e14dc29c852c82f705ec20f8033008e2f8c0c684d11e0506365f18033014637ec45d8f0282f700cc051804717d605ec5f8818d17c614bc136418d80662fac02384d71e1105ee02385330a6214b2019c047087a011c2ed80a300663c7c2d5817b17da0634598815d008e176c5f6817b014600cc78f818d166237741e38ea2831b011c0b58a9109aa24c2019c0a317de2f8c32080470bb62fb42a98beb17d2165c2c185bf133a27bc4bb893109aa2a44019843a82f72f8c02385db17da05ec3ea8e0517d105ee0788be3008e176c0518bef1e3e233c0bd8be509fe02740c1818d003e2cc4579813b02a2047c47288531bba207c71789630c4e1cac335866d04d326bc2fd417b808e176c5f6826901462fbc26a8a91006605ea296cbed09ae2f8a136cbed09a222ec6fd42698b8a157c2e1417b8c82381a0b3c28317ad02fe37585be81571dc45ec40a3808e13645f184d31bf1011e0238be50156059c5f18f2b1e5a155c078855b17de2fb45f4864f096e2a44128851108b6186c0518725103602fa051c0ab02f62f9c023816717c63cac0788be90a22))))) (q (q (q (ReplayFast.packedGroup 6 0x16b42da8421083e16fc2db84cf091e10fc244815301de05f42d9885b078e0efc2e087310f4a170c2e28257045230722e2c2291811170e068875f0a0a16542c045c18f6a1d0c2848d428b7f06c415a82af0b5a16d4210841f01de16cc43083c7045230f22dac421083e16ec1ef85b5007e040417687a51a9a1ed439845b58bd6135a2d9c7111dbe19443a18730855f06c420f82af056a0eea157c41f084215b40d882af0b661eac3e782b510a602cc140872d08fa10cc01f81011c6216d41778263128e253c4f98963137e262c4ee85470ea61d442d885ef0be218444008f230dde3e1c38345b585021cb423e83cd0796052410f808911fa27944eb86150ea516ce20f81b10e220ad442942af883e1084157459b93e2251473a42af8a1215b20d8c421083e0abc0d8856c8b33043400c45878b3e112c2c48e088b07044c18a456d8e621f0c3d24337929a032c0e2c999121d06c619b803f083e0abc0d881c508fa15b46a785830b0e0eec3e680f10e2202cc0a6884f1f0608ac04880879232237c04345878a52111c298865119bd16164e288dd0005160e21983128adb0cdc15781b1038a108420f8edf0f4a16ac42788af0ab614a466e84b51e0a332219bc337086615b41898d4e8adb00fc0d88421083e1e9432884470ab514ee132844d9f32237219bc03f055e06c4210841f066e167c2ab84470a121944327864b0f4a1c4466e8607109e21a43798f050d3d0cde66d850907761f34078814d0e222d942d5815c855f06c420f8433055e0cdc22687290e62353c189855b01e21c442de80b31236336c3a48261128e27cc48a8f82890f094439243138c2a1444011891106261062226c3370842107c19943e58042105a19bc1b10842107c19b823b0f490cde0d885b7055e1cc43da8cf10ca215b2157c421083e0abc3888edf0ca215542b68730855f0abc3988787066e155a1f1c9c512e10f2609b807086cb085435343378f6a142466f42af8362108420f87a50aaa08ee3288f16838f004c03641b1838a1084211841f09ae133c26c848f091a10f40d8823b038e182c0d082291dbe28ac11c8852838f10f411d81c70c2a14241b28d4f1dbe1e9442987cf115222cc11582af1db2008c6648ce11c2a19bc4b586a513e207e449b8f48855f142419b8287191e3384157880b03521a9219bcd1704ea32e467080d5066e2c0a1b2c43d0476071c2848cdb087a142421f8441086614c418e83650502214c11583c91c5e1a941058211046a06f460b87cf03d10f2628483c90f4a22a4664866f19c10f26284878719bd0d963968615087a142476f86070c020aac32b83650d5a38644d689a5133227c44b989d31c2e19bc3a643658a12338a18ec72d0c2a1d4c4e989d913e227144a2897104c2000420c423b887a10fc11d42ab8c2a10f428484330d3e1a8c400874d13a627644f889c5128a25c471f84191de2085211dc7b50a1215b466f41c78a1233720d8c7311dbe1e943d587c3038e21b43f787f90362088e30d869e838f1f0c3d581c703631bc40d88222838f1f0c11d8e3d148e08a40e3423b8f861eac11481c7182a088c1d883bd197a32c44488cf310321d7c343831f063a2f520e3c52919ba304444d83b11971071620f81c7038a135c26c848f091a339467388831136223c6768cbb19d61fbc43683b1079107160e3841f148a10840e2823b0b6e33942cf8ea90bc6332c2b48cd90a121cc476f886d0daa116c71e423b838a071c20f8421055608ec199c55b0f490aae2ad871084771ce42d5886d0dc2089460941c78842107c11d87a50e2233a4398884f038e0ccc1b28ce70b560aaa199c83306650d966728869066733ac3a38cd8838f071c21e42ab896a3c14665423b8f861f340e3c41f0a1233620e2c421083e071c24a88610e223a6c76f8ced0ca21ca43988365090e1f3c0e28ce50b6616e44248e3113f232ec4fd8965037e0a0464882a9055606a45ee833301aa2c120e2c73110c233b438888c31176230465d8ceb19ce1fac11d884513f227ec4b289cb089a16242f283e307ca202c0e286fe889b339c67586010c0e113466544878b6e1d0c67282eb0bc632ec2c5887b19d50d963d583bb0aaa185467285bd110e21e465d83e9050208f63a789d305ea27c44a2825e838f107c0e3823d07761bdc1b28ce7048a0f261148c12847b107c1e481c7084208f42438ce50b6a16cc2db88531c623a6c76f87390b06125c2b985ad07a20f342c28ce7098214ea2c2c85319da22e41228ceb0e421fac42389fd13ee27d418b880c8b07071c2258ccb096e14ee5568539807a111a275c9fb13f1121e11e859f092e159c228844b0bc6332c42988bb11823b7c6758ce70c021136337869e87930f24224c5b919ca167c2f28567092d0f261dd85bd0aae33921ddc7cd10a61c421b2c6f70e4a339a11ec7a50e2233a439887b510a5071e328864f0e22339c37b88528387196c11382fb03ed059e76f879f017f0b8432887428157197432f886c812f016403dcea703e5011e0e3809717c602ac5f6803317ce2fd42cd804700f62fc4321853b02ce2fa42c180bf03863bda0b3cbf500662f9c02380ab00f63c7c70786b7178e025c5f68bf102ce1dc45ec884307822cc40b58a9109d624c203dc09717c602ac5f68bf500662f9c03d8bef0d620eea03dc09700662f9c11e807b0851) (ReplayFast.packedGroup 6 0x107c2108759000e02cc396843305620c4c0d88443088a10f423e87490426397409882810122052c130859b128d084e16182cb0f52125c2be844b08a601b43b0824903d2083c10981a905ea0a0418b86f30e42324a3d4c59f0b5a16ac0b880f10152052c128824d1e3e1bdc2de8bb282e31e6c078814b150e29cc2de817115020e8414882f514fd1e6e04880f08f23083410981e88ef304ac09e8e090b021cec28247719cba08543b0475f8dee16f426547598e72216c3cf474981661cb421983130c2a11740ed896b12da25bc4f889f313ca25144be88f104ca0984177827b05021d7c26387590dee0a420d8c615087a001c219801b036200ac0ed896b13e223442df87488ebf02540784759898e273437b86f31c5d1d26015847d07e20b1a359c3d701e10fc60a885b48363006c30a84330a221b6a01cce2f119d001e0038421083e00e43d28d4f0d661cc4058800900161bfc21981b080731acc00383f10f9200e43e34703822e03221f8c55b07e21c0c35980090016001c13a82e7007300e407f43f1800e1acc004800b0dfe1eac219872d07e11c0e00386b30012002c37f87ab08661ca41f846ff8506353c64e46fd8e5a0a0c3a946eb842a0dba2e2c7cd077617143d246b3800e008c21986b30a22185436dc4190d9b25ac4f888d102751ace00380af0842107c23e87310ada1e943d586510f921f1c359844101fd1ade10a86a48d67142c0118433088e16dc01e85471312263c4c589f1138a27cc49b898112e2242458d84150832032c064845708ba17c408b807503f20854356c32503e9171615a8d4e87e31444011861507e21062243c9e512dd0efe4b189c8836314440118615019610641f1890c81c31fec18c40078362038476c82b5000d0cce2d6810d02ad04fe262868512d9001e0038421083e04fc3d286511e2e107c2108333027f001c070847d0866181c3008731027e1e1c42988610dee171422180f10c2a16f41df84871006116c5808b1b0b831a144d944878b82121a1dfc1db08ba0efc4b6468593e625f22e2c85310c214243da86f70b8a193c6e445c58a121ed437b844703be1c946e444879cba0854351848700e117062d58f04827f107c388813f0ab50efe4f9897d09850aae4f2898d0a12151a14dce890111096e01c8446827f107c38886511e2e001e0708ed90362108420f84d7099e1364247848d091210f42c1825b027e0054003873b053617041488f23104a1604086811307990a6e21e87310a121ca430086070f0e214c3da82ab0de23722003c41f084206c4070843d0b06096c09f8007002610fc76c8edf0f4a214c14d83bf1cba036212dc73910b63b7a09fc41f084610840d880e1099e136c246843d0b06122421f813f1dbe1e94429825b05370a8c14d874284b7107c21184210362038426784db091a160c244813f1dbe214c3d28ed904b60efc72e806c877f10f4244848d087e136c26b83bf0b8a36641f4836d05da1d0c4158e0901b1171604685bb1562095c55443bf887a123424784db09ae0e9c1df83bd0452033c04685bb153d096e21181b101c2133c26d848f091a122409f8ed90866002c015825b13e225ac71f8e2d0bfe1714336c8190ed1096e00d88d1126e190c12d8002827f3b6439885c5027d19ae17786438cb63c9209fc60b0c0e00640568e09027e01b40108e3f0c83000c31fca6f12d5171630a801b1c2a170e4b589f111a216fe05980028b070ad476c40e18842108c20f80e11ea2353c45e8d171cf23b7c3d282750ff6194417385bf0e86214c2c180d71c9516fe070841f0842353c19945b583b6023c4b6859b9d0e02021f2cea512d50abe0158e4b08a6125a070c1b10842107c15780b3056a038421e83e505ea166c3d286070c02182c39487310f36098c4a389f3137e218437b883b08fa049632d81248b371eac3e3872d0502201430a8f7104c50f963888edf0f561f1c3948281100a18543a782a98b36274a0edc45d07c904d6127872481c306c415a82af0842107c23e80e10f4a1c4430386010c161ca439c873110c21e6c4028135099e136415482e9083e1084157847d03620ad407087110f4a1ca439886070c1618043cd8805026a133c430873909b20aa42d585b501dd04d63da8861107616dc37b889d140228144f889e5137a275c73b874e81c30abc210841f0b7e03843d581db03620ad405982af08fa20ec2d5886110b61e1c2da80cf0b6e1bdc17a865b026a229444e8331066a170c4e2894b04c617dc35c89bf13e624e40fa45c38cb624f40fa41358cb628044f889bd024b08a435f40cf883e135c26d8489033a033c09a81250b6714142c040e183b606c415a82af0842107c17585b310c20ec41d382f50452309c0708b3e83b706c415a82af0842107c0ed83b30e220bac2d941db8b5a06c415a82af0842107c0ed84d70bc6159c24b88610b831c442dfc2ed0b65076e0d882b5055e16b42da81530842107c2df803f01de05f42d9886110b60efc0ed84cf09b2122415487310f4a170c2e285c111961bc441385811c1214122e2c89311220cc465445c18b82226c65682571a49170643a8cae855310fc39688050f6a1d0c3d286070c02182c15586f1106237aa0edc1b1056a107c21082af088e16dc0ed81e50ca2193c32585b30f4a2184303860b0e621bdc3cd82a9195116fe0d882b5055e)) (q (ReplayFast.packedGroup 6 0x1174047847d144a1b543708bd71c5a1bec3424bd788ba1cc430d8e3d044a28c474e80dc97ab1fcc6f14b178c9e2c5c3904b058f862ab251cc6bf1472130a556c81b1cbd2aa612287249183059c210841f08fa10cc4608aa916062ab458285b70cae1bdc22d8613163625ec4bf897d13e227944f9893712de26cc2098e1d0cee142c400880703f20a8c72e866b06e12c1620f842102ce2c0c556871d0dee1cc400387c708b61e7c2d583c3092e112c1148c5896071cc43e188530f3d2ab6556842102ce1cc400382cb083e16dc581859f0b561e7c3288b05162f077c2234b058dee08a4392823318f12c0e2db86f70452125c2b384510bc638f45198a6b15e709141194aad8842059c398800705860b2c20f847d088a110c3e387910f3e20ec2d58853092e1bdc228844b08a61aa471e808b001601ba554c167083e1cc421088c110c2273e3cf823b0f8d23060b380070562108420f847d086623044e7898313f92a062cf8ea894df1afc4df89f31272070a4c1c6f30cae08ac398847d08b6184c53787c30f3e20ec2d586bf092e27044e389bd08a627944cc89f112de260c4d884c3098e19dc2dc808b03f2343a537c5b70d822c6c51cc9c7145b26644c149fd8e62186c17d81c3127224ec4f989e5137e252436087c310361e7c3b1883b04f6386c2fb825e939f23040b380070842107c23e8495144a27f47548a250b6e10cc4e78b1b12f627c449b8a2b85f63f1a4e7ca250b6e19744e782251c7a111c3918a3303be08c24ffc22518f127f646089fd08b627fc78b4a258e621f0c427879e940b1f0c3cf49ff82ce1cc4210841f0ca2193c325879f109e09b437d8a5c93fb23040b38421083e3c5c4e7c65d0e62186c30681a103c2194432782310f3e21644e748c182ce1cc4210841f08fa10cc3e3879f107616ac460822b092e15ec2be84510896114c43689fd08b6184c32b86f30d7e27044e389bd13ca26644f8896f130626c420b84c70cee006c04581f900dd27f6115861b103638f417d83190d4e06844fa8a2c91831cc43e3879f0b56124c42786cf0daa1b8442c88c1139e1bec238856b0b12163c0af815117662eec4458bb8939f186c71e89cf05f608943508a2d06222062460c8c10c361a8c4e7ce3d042a0bec11283111459230622d86fb044a31620b8c8190d49059e003847d086605c40b384cf09b6123c220843f0c2a14244e78d4f058e0b245908151045627f401088c1083127f60a88509056227f40388117020204c40118c9493fb05443c880c1134527ee1078209058127d611f8236939f142430a84410866273c4fa82b1062627e64bb8130939f142430a8433139e27d601085c3083127b639682811d1d275e3da874c939f1cb421982b10626185421f8441005601c403681f9002a08a432d81f3127627944a4896f1c2a00047cb8265042a083c17d862105960b0c48d49cb81c626be48c89c511fe3a424d1cf511a2e089432c808911f627cc49c8fbb05de0bcc68c8a649343196c73048e985de099432c88e89237211448d499f813607a24cec19f03d1266e4f988fb0105260649d8fdb04c925e642d8ec892ef0b7c080494f9e623e0a49ec8010ce5211e23e88469263045c3b0491b841207a2487ce2f1b8d2416045808f11cb04dc1f04211841608440f448cb844a07ba461c5890bc922962dc845b1eb625b44f9897d108f024426241679196193c32881e503a6079c0b3861502e2001c15884330202211c39680b3059a214c71888c71e3e20040c78199114a0984132827b05020bbc717836908b607e47ad896f13ca26d47aa48a58e5a142430a894b129e27144b1897113ba3d6c711875508ae116c71c807505020852423c8cb03ce05c40f280ff0c96194400384210846107c23e84331a9e0b1c723879f118616ac15788a512d627c449b884691973c5c0b848c38cba054422d82251eb623060448f0f12d5211e7a88d17044e196c71081f71a320bbc532416782e2001c1588421083e11f44608d4f058e211c0b347f98b56353c7a88e4704da1fe443648c182e216dc3da85090c2a001c158847d08661cb418e8281007e151c223898f1316193c4e289f3130225c44ea8b1b1eb6388c3a68457042a200435241718ab605c245cc08f0d0b25b434284c6847b1cb4140880504791dc601587709167200c58048a58c2a2292457c3d907291b0611586f710821afe35f85f50d8122a60158e4a914b076c1578881804621d6288841882e3001c1588421083e11f40b88d4f058e1e7c423c83b10673d440a88225011223f447f89e5138a23644af839f05de0bcc3bc8a651a322036011813a8ef302b468b8023000505c6003877902e103860708a2c8ef31cb4158875988fa06c2109c2df059906c60a880b305f6089413280891d0e251a0b8c433000e0ac418981b10c2a110c222843d0842107c23e82cb058602cc3ac8213092a124c43087a30f3e1804305859b0ef220343728833108a07a4128824b07ce1c2c03a84710b1e16241b783b702e12116150820f035d20ce3968313050209844a3894b129e27cc4e2896312fa237449e89dd05021bbc396861505ea000c7e58ed1100a1d5420888258f36131a406c0b30e5a0ac410f83a9045a0ed40f48749050209844a387ed93e61fae47d87bf81121ea60a580f08e930a8410783688b37008432081da8427) (q (ReplayFast.packedGroup 6 0x1cbc05982bb17d716fc46a88d111ba27cc4f889c511f623b44a5808317d301540f58264929f017c32e84210c360e4c24a841f000e11f44a78be90e472fac223872303c60b425f5c1d303ca0b425f4c65d0c360e4c39782bb0a2a06c411d8ce90f663774383881b118a231c5f285e51c612f96413846f04452f8e0788baf9f062ca6048814b1e6129be13d8368929f001c210865d00be186c1c982bb01e2052c048865d0c360e4c059847d129d296e095813d0b0120866cc80d88fcb0adc05981510a2a020477380ea80bf10cc02f86db8c2a0fc6288831d80461b6a157c96b13e2234440641679ea209ec14383011cc5017e0b382af0c2a11f4219805f08ba008404781db0b6a25bc0a589e511e2015402981f9022e07fc714405f82ce0abc20f8423000e108424a849300be19741f887af0a121f9428a8a6f1bba1c1c372831d07520ed45d788c71a9234740a58e2f064204c459443f18056059c157841f0846001c21084950926017c15f82c51ea2197422284430f220fc43d68ddd0e0e1b94116876d0c3a0a540d743f182ce0abc23e841f0846001c24a849300be0afc22182c5088a1e4445480410cba03c42ad85570122052c0ac808115162ed447e80a900ba16f44f2870b045a37744d48a5b0d45017e68b861508661f8c1f8805f08ba008404781db12de27944788e9680bf345c7a886150e56197421988a910421ebc284851517c61d4c3a6827b1002201413a87070c021a8402f869e97c714247f389d4904322a40208d1717ba1604237813d01e2156c2ab814b02b2165441087ad0b7a2ed25eec7410a090fc67a8830d0e7e09e20b3c007083e0fc40b387af0a121f9428a8dc097ab142430a845d0042023c0ed896d12de25c44f989e5138a25f447889d9098a014c02a87530e9a16dc2dc811703f209ec19e880111ff0fdc1b947e58ca20b843f2416787e20abc210815108860ac432e8495000e11f4748822511fe059c4e2895f16c61b9441d8833073e0e7439f82f307aa156c2ab886b00712d8e0d9823103ba0b4a5abc091160b053c1f645c3826e0dca1f8c007083e0fc415e88c087e3185423e843307e2170a3b7c11900a5170e157861508fa10cc1e280230a2210644b589f111f20fe60a88e9087db089404243c5892a107c0038423115201040a882bd02be08945b18b3d0dc22db43b7855b16d10abe30a8433055e00842e181da863b0f141e086e4855f0abc20f800708fa10cc1f682b106260fe43d78509063a09ec14082151cba145453782911c5e0dca537c0bf1b810fe65378ddd0e0e3b4434281b307820ed414082f505a20b6c1fc814b16ad29be222843305620c4c3d682df01e2156c2ab82d1012216f457081cd01510fb615d83ed11831ebc28a8ce90ff319443f281e3088d0fb6059843306261cac1f68ddd0e0e3b4410f8685050209844a389f311f61e6c0414685852238bc6f343ed88660c4c3d680f10ab6155c2de8cf0855f001c395847d056e06c20b3c6cf0da61c1c3d6883f19120b843f040078842107c23e80070562059c39882af09ae133c26d84d9091e110421f8489087a0fb43fc46679d0e02221f6c43307da0ac43428b031182199a51cc81f07ee233a4c1c13702063972333c22b05f6070c49c893b13e627944df895b129225bc70d8397073e38b42fb83d50292053c132819d016204c21f6c68513061bc430987310452199c3c783ed08c628e2333c79f0786320463a853118f10fb611482c305961bc4398878f14de199c30f875d03d22c142dd8879110e0fb46aa4b0598f2378c1d4887b1a9529be6f28ddb0a523732333c6f10cae199c2dd8879149a07e410083c8949b07cc79d86748ccf1bc463c8a6b075218346a5866710f62f5251ccda91b3e316444383a91a6d260e378822b118229ba342c73105621a143fcc2c7118220ca342c22905621fe446082fb03861a1449c87c3103627cc467895b14991fe632d82cb058602cc3fc8021000623644f2893b1cc208440b847f984521e440b8807105ea190c49c893b13e6279447d88d9011220340a581308d0b196c46082fb038624e449d89f313ca26fc4ad89490d860e5c1cf85f707aa0f641ed814904ca06740588d98855f10cc5ee87f90cae1bcc1578e2d12de27944da8a12855f1fe4309845b17ba1bcc20f842102ce001c34282c711821cc4211847d0866260c3e1879f0b560abc011841712d627c44de89cf844e1afa4c1c7f917ba001c34282c702ce108420f843313062f743fc871d08b61bcc20f842102ce001c34282c711821cc423e84330f8e1e7c2d5886d0ad215ec3f784711b4a369c113888b14711fe60b387310c362c14003868502ce1cc420f8421058e186c3fc89ce97bb10840b386851ea22814309845b000e0b1c0a8873108fa10cc4d18023082e25ac4f888f91d21281632e8e3c93fb09ec3b448c18e6220ec4208a048d0b23040b38421083e11f4219808f0d0a2c0c05989fd0dee023c22e8021098e399c2df49fd96061cc421988610f3e1f1c2db89fc97b308b437249fd88ba00840018e6709891a16460808f02ce001c1588421083e11f4219845d0d0a19443e187c70e46111c2db81df007a13144bd897f13e227944de896f0d8238b432e8e3d044a08c450646858e6211f43cf883b0d0a08ac4fe86f31c5a1afc4b58bd793e226f2342c7310f3e) (ReplayFast.packedGroup 6 0x1b0c35e875f1fde20ec377868497cb02cc5f24387870e27224a0c27f1ce90efe4a083bf198532e63c8806e9963189c36186bd107a1bbc40d8cad9c623c8a654c9f1137a28f264ac65b192308a40f94c8d991a38c440d88ce991b1bdc3d985b71bc12486313865708b6184c4908a5298db38c478f4c178c361144225806f0d461a9c04d872510352fb64e089a993ca26a25f2c47d056e1cbc66289c113ca25247284bdd9fb625725eac90312c6272470d4b6b9036088a480c9991202021251bc5ad092e15f40ab44238b62151a070c2291c66021474389a680eb089c17d80e1146d017e219805f00ea108c285861306392aae40f876a91ff0064306804111fd288613d89a383f20dc2477c9f311dd23fe3318580914b1cbc15b884785f626047e346d5844a31b2211c07500be124c24a8007084610cc45289a311fe00ac68b865905323d4439b8a6505de22f422d86d51d8e08040fa893913e625f442389cd8262036247fc08f11fd2546059895101b123fe22f847d1c5a00844b6896f13e627944be88f11e5e211c02a8e9503f20814151881f11fd268e4d1800700ea107c2108722926f09ec49b82a2908f16e442349a3914a01d402f841f000e10cc28a8e2b0166116c3098ccb0126105c769896c914b01d402f800708fa10cc39587af1149264e2c585e292e305242ca493785ea097a452c61108b622942848f5b17aa04c44b5896d12e227c44f989c5126e25f44ec8f2f0e9a1d4c400880b04f60fdc1b9836d03f20bbc31fc65903e90abe39b8f510cb23eec17782f30526299203ac05f08b610cc309841f0846001c03a863f00460abc20b494f82be02ec08782788c7f116c23e863f1c5a023c010896d12de27cc4f2897d11e2131c02a86fb040a1f544a2c2a3103e1ee447cc6010ed518fe2498495005623e431f8f510e6e345c14c8bdd0daa299406c830d14b523e647c891d9ea21cdc45e48f99c5611f40598be28db704c409581588b2b02cc06c827b1e32038a03ac4330db601d21e2c0911c1901d603a805f086603c4309845b08fa02440a585950102000448183c5082d1b560158e4b0082345c22d847d02a208940af8b6313462d1413584710b22036231fc0b301e21656158847d175d10760a58ee9010101d602f845b086601d4716808f004225bc4f288f10406015203ac05f0c26116c219807500461444406863f08390f164b1897480eb11f420f8423000e108402f845b0c2601d430386090caa1b5436386630db2111424984950b2a23e41e28d170fc609e4405820105de0ae433d48f98ad61cac15d81b101e202440a5815914fa2d9c1e880a90df60fba2cac02b1dea006416ac0410b6501d621986db05aa017c309845b08fa01d42ca87e31016237610086590cf626c44f888f90ffb03c43f2c0910eb3052c040459580be116c2498007057603c42ad814b16d22d745b0874708e2163c5b540758056108c24a80750fca392a03ac007092a017c22d8443088a124c15d85950c4207540d681ab00ea1d642384075805632341408e5d1e4e01d22cac4950b2a1d662b587588b2b107c21180070842017c15d82d508b6124c2388a430c1a1e6c521802b092a2aac2ca80190fcb01043acc15901e116562498495016a3bd40ac885d0fe21ff40c5818919a60f2c6688ccd10f21b4c79142d5800e125402f849302a20af416a85110b2a057c5b045958a22116c2b5847119910b5600382bd0e5611f40d883c480bf1084003847d0866197402f861b07261cbc4a782d50b2a023c15d87e5003e02c4285845d082a25ac4b6896f13e227cc4f2894512fa23c41308265098a09ec13f82ef0b7220641f489cc8b2b0b5402f865d0842186c1c9894f0162001c397843305761454073891d122a258c4f98993128e0984132827b04fe0bbc40c821506e2371c09b87b31eb914ee40c8222889b00fc22381e502050b5602f865d0842186c1c9894f000e11f401182d508ba2fb216dcddd0dc90b56222805f0cba108430d8393129e02c4003872f0926125415d87590b2a0b5416d860c85ab197439782bb0a76325416780b10c361ccc39a858100820b7c16880f9036611340938009022201ac406819711ba0f3c4e286cf12960b54350453b8162085440682f50a75165632e861b07260b3c15d80b10e5e165430582db8342203416888dd05c20b6c4e2876312960b565958818859f0b3c0e782d48eb3017c32e84210c360e4c00382bb088611144a7872f09261254211847d0eb228842ad8c1701ee2f943058c9097cb11f4510865d0c360e4c0588be4982f02440a580f914fa07740544be58c1a2f94093844d0222203446e89c51296099413082f504f608541f48368889b02c40208127022a0bbc132844d10192f9639a87330c3619742c08c17104e2f943ec876b0d9e1b4c17183d09443197430d8393016205242ca880d11aa23744f989c511f6252c044826503d60bd410a8a208b2b186c32e860d0b2a054c6528ca19232326e40689c511b9165639a873302b216523acc65d0c360e4c15d872f0eb1325630d882708de1a9a649c8190ec5324630d83930c1a397c0ad819f054e206260bc61b0cba182c3998581104e11bc5f286a70da606f43c845958b02209c23781390baa16524a7c05f0cba108430d8393000e11f44a78c1388ba00845f6c08f17d92fd640c86a097db)))) (q (q (ReplayFast.packedGroup 6 0x2116016884482cf0a0c0b346c189061b02459c611116501d603a8f508e9339743a4490581222412502c63314090c6e7a8831a881f3d442074ddb9b3238a2039c02100e502d605a8df484ab09547a84a138cb2284a469c89711a529a62518a689b9b10d47114ce19a9e338246ac0bb11a928963198a2484f33d4413c4dc19ea2398a139cf5104e509d67a882749b4b0ad4724427785f609da6cecf511bfd2f9e0198be6835f067c0d741bd834206f2532cf5114c93526149873702b5338631982c719c134967a88a6504ea0bbc1588396851b1cdc14687d902b5347622d86130046105a5b5c70716d50d9640c83649a1f16f40784cf3840219647ce4b6b8cba2daa406ce5d101933b674f8e9099d708b40f44ce78b0201042df4ce58cb20bd410081f51f520972671c63305620ad4670c8610f41337632787268a77197429d4cdb8ca21f9a46bc83b110a235a66cc08d00a1334622e8052999702c44a04cc98f8e1cc40ad4cc38532273265ec7f5106932ee43086e49963163c41a40178c66005c5024ca9907e1df2336c2930cd9323640a88270b0131de32c82fb1dc523ce4e288f29877068431b81bc934b27c44d28ec09817246407349a793e6269c7604bed8cae1bc41894aad829603a23c1c7b3107a1e0a531c07103f23242529c6f10d7128ee7a8827504f209ec1778346937b1cdc72f49b38f86397a4d4c81f0ec923567a888d493370b1c1dd49858e6e25ce30d8aac8cdb186c336496f9cda000a4a3c9f3136524e64d889218402299a46ac2c7061609e245ec9c1117326a42fd4833840219d2406c02b01b11fe648680ca8ef3184c7168463040a1a164b98eff0cf519fe097806c8c97184c716846312e63bfc33945bf8056296c03644db8a16008c74c44d98236031a267c2f1056a0972210c83d0cae184c3788a5317da1ae220fc0b10d090efe2b385e2863b2f5c4d842e58c9618bc30642a785ca0a9a186c27f023e007c063405f90762322005c81b0faa2312003c433000e002c26784db09b2123c21e805f061a18543d7872b0a2a08a45318a3b134e07e4101820113e601c44c58c8d1cb90bb617680fe861b10f428487af0c2a1cac1148a63134a28ec4f881f913a61a94400874c827727cc4d38e32819f189c1df81c280bf002c21e848f09b2133c26b800708fa10cc28a805f0276184c067850b0639033e005848f08fa001c26b843d0a2a133c26c805f0276195c39b8f510c4e38ac68b8299117a299417780cf1086054411589210d85033e005843d091a110418683a1076e25dc067413b8c4e196c114813b101a23544f989bf122a330c3618ba91076261209dc2290cb61cdc7a886271a2e0a6453282ef0c8624e44f989bf11f6330c0448eb9029632c202fc6270e5e02cc15d805f13e623544a389a704ca04ec20f86570c26294a20fc93705ea05c209dc0210b7d017e15d80b30a2a3b0a005c05f0016001c20f813b0a2a1082226c14907991086379845b162e04846ce413b80be002c003847d0866110c22d8613027619fc0118417195225aa1f8c45b117238b209dc61308b604ec20b8001004638ac5f1433193e21cac4d28a628277116c37986570c4e25ac4b6896f13e227cc4f289bd12fa26d47a584490986387441d87d50b62200446288c9049e1c82070c09101c1002e09d80070a2a002c00387af083e14243fc8dc08017001c09d85150016017c210841f0c360e4c22884970b5a16ac4cd805f0c36002c210839308a2125c2d5859f0452001c09d8515083e11f43bc8331089a2612198c7371ea20a6445e8ec714ca0ed41d08c73181630ec2db8331103631da09dc00b000e017c2108433027618541f8867e8fdb25d447b80548cff1854395847d0452298c3f689a6827711f430d87370726114424b859f0b5604ec4218667857a20ca09dc2290ef219fc0118667027519fe39b861b1ea20a6445e8a6502b61da41da87d50cfe1bdc41e8c848ef308a468b87790ccf261446a814b0ccd326647d8088909b21343ff4c8d8a1a150a4efc9f113bd305e05781191c4d30360f280fe97cb209c3b44921873e3f444e145b38e6e02dc2d9400b800e017c21980b305762484005499b908605445d849218de6195c397862708b6184c4908a530042008c4d289ab13e227144d8894b1c3a19dc1308265100207e419d827b05de39741b8400b800e11f4609800a9303000c46a8229133525662dc8544866f0cdc13048c18faa397a3afc9a105ea26023adc9f112b11c8e32d84488d0b09fc08d82611932031a224c6270dee0c4e41e86b88017001c02f8be5057602cc3978421083e24dc00585150e46230478b841f00be112430d80070ca2193c6748c8d0f66167c40d849708a21a82005c05f000e1cbc05982bb126e2f94210847d08861a14189875f001600ac3ad859f0b56261632d8229101a32c480488d48eb7186c24b82290af6114422586a30d4e183440d88190eb620f4392886704fe0914606475f8e5e02cc15d893708fa1d7c60b84970b3e16ac32d8229196225264e089e511b220340784937842a0bd4481c2651f52190a3afc2bb0e5e11f40098453092e196c114859f0b5632c44e089e511b22524406893713990c4e23e8685057610cc18980f0847b1eb411e4685857602cc31384330122196c114808311fa240c4f2896311b225244e489850006) (q (ReplayFast.packedGroup 6 0x1fd418a48b5805601946a78e87135a3c4c2848639085210b42918521001a00bc0188101026222d46a2809d00da01ac236846508d6202c7798151045627d46378b49106e35a62bf815e9a8b120c21a8d68916b00ac0328d4f1d0e3c4c28486390852148c216802f020204c40068521135a22d404e806d08da1194235880b1de605443e0883107b22eac0c28d448f8317843e048b58a1210d46ba84f3116a1ed430b87431ae535d6405845b1aea3a746ae4f1380ca3c2e31c851f085128264168b8089e719743198707109e396a032c02b1a2e019427985151412247414c873705620364532813105de052c07489191e133eb43214a0989e6019431389ad0c2a1cac28487af1412195c781c80b0e9a10ec4e94a0989e6145403289ad1a2e28243d785090e561854313802b0262036413d875313a6276c4ef89911eb215042a1883d0b6210d4780c09d1c3d28263d785090e56185431380e1029611b478084f709f216c43778e130a8220f440283df113e264450444f380ca26b40158d1701e213cc14c87371c560364532813d1e063c247858cbd0eca1da42a985fd08513c2e3ea85db02b61d942ae85fd0bfe1fd428b851b085a296c006846508a93c260a586f309063c243ea85590e3a16f46d84f0982b61d942fe8801085238742898f0793623d9c0744f039a2e13cc39b829914ca247407880f500ca26b4114861b02b6154c3ea8429107a0f7c31e82d31d720e841da8c449e03022c77fc229027623ec03f44f3935a019431386150e5613cc32b82011def08a445c8a7d927607ca279c0650e561854078802b01ea189c070846d1d921eb441e84f314fa10a2279c46d1d9220f43d6872b0bfa180c31e86310fc23bdc215855d001a00bc3c8806f09e61a8a77bc62714fb144c3bd89f982762782070c14b0c4e120c07040658056345c6eb842d005e019453e891d053227e406c4a7d80ca375c216800d0852144c4d6802b0c2a1cac28487af14fa202c3a689d313b2276c7b383e3136e264432c8ea31dea04c404e806b00da07e422b867a9deb052c2a080e50b6216ec0008e0f0836115c27a4ea388b63e5253ec0650f5e14246eb84290a26229c384846d09f213d4045809d0b62052c75185411163263447e48a78cba1ebc28484351ae635a43ef87071cb635c445884a91add01966eb842d006210a468b80f500ca247414c873705a6103c5328553076a056c41cc5ff0dd9019677a8dd70852146c07880f5085a00c401789ad1016229c03287ad1062154c41c40659bae10a428d8d1701e200ac07a842d006200bc4d68e0f1d820194045809f01b229f42a982951bba07a40518652914f202c309845b012229f432c82010cf626c44a38ea5140607cc0fa821f05de3bdc3d683df0b7a1bec4534ef79a2e377437486ed0e26390430381e9052a299277acdd71dea197430d83929deb18546eb842d006210a432e89ad01ea03c428d814b1dea1c242368e5b0dce3b2427c84f50f5a0f7c04580d30a9629f41e38b7e9deb345c078814b005603d4395865d135a024453e8eef0f5a20141ef85bd1dea1d3c13d80d90a9a154c36d8bb49deb274c4b68f0f140601fc450821f10761bb2777c65d0e0e377472d4a7d82960f5c15e815d05a62d6c53e824d07f53b8e3c2899512b93b4e21d89b09d93384c2ed84f49073080460240659c1e176c760806509e920c641c8569106130161ef8c05067e3562760ce0f0bb613f2751c65d135a3a8c2fe8f0b0dcd3a8e32e869f0b1601fc10f82250dd2217441688689d2f184c74b4e9d8b1e11c42bd88369d2f1cac4d34e95848608da747cf1301d13a1e68b828b05be09d273bc84f0dc539d61008a4c9cdb1bb41228e5a9ccf1cb41408e748edf02543b74b05811a2c12731c75901e1395e6ee8c6c8eb302343ac4e49823a03c2719cd4f1a2e196c7148edd1a32089c7778a649c5307fc6fb81f49c4f020c711c08d01e1386e02681f2997718cc65d4e19909e1b9270bc72d050227ca706ce2d0cae382e45589349c0f02cc4b74e0581660aec1304cbb843e089465d4e038e5a0a0440587549c030ac41e54dff8cae1b0a6fec6fb1c1537ee058896e8e0702bc38143499a2e353c08b8349026137e67488e8903dd0d2651d834907ae0b1a6fbc2ef05e627de1638e7893e720143a749f18916339a4f7c21f07d5279639682f5050202cc4f1c26313ab252c4e8cfad19e52716319873910b21e7a4e1c5fb129526ae42189aa935b345c68c880c93570af43c24349868a0d244ccc2ef04f629924b1c2ef1f8e0c024b0c96312c1255e4b18956925b258c49640039332000a2fdc9c50bf5265e4e289c291b3279446c498d93ca2632485c9e5121526564f289e2930f27cc6fe496d93e627524a9c9f312d924264f9890891a327c446841c993a20722470c9ef11c1247e4fb891e8bf726ac2fd4935935a17ea2b0c9970ac124ce4ca85608a03261c28042d992a60b620e4c9350391238649981c88007238400148d991b2000a468c8d1000517c60fc85f103e537d631c8df1885e001c218491b8056246a474c8e9060131de1018c76883b023420e494f9ea2253a19bc0b1066d1e0e3138782982f007c60b45c585621712157ca2b055d05862d78160947b120c51e4de79016395a1b2c61b06c919b639b866c97db189c5f6467f808219fa267c0b3099d) (ReplayFast.packedGroup 6 0x10b433d85fd10021da24ccc20508c6184c783867a924b0bbc23180211a2e080c75388ab822e0362413c2051016184401084630a1219ec455841a8f2718440108463167619ea3a0c8270e82036c01b82030cb21844313872b1ded1d06413872b01b600dc10186590c22345c3c989250f5e2f6c22f87411b3a202c4cc8b208e83023c6eb842d005e10a430387410a4a28a472d85091bda10d45614bdb904e24943d7803701b61e4c39582030cb2184468b8bdb1b3a202c4cc8f6897b7375c21486590c22181c3a0852514521b8c72d86ed10062d86377821f149926664d889b51d4a0ee40fa89990e9d249601b80db1bae10b40028429104e080c308802108c624944058b21167726e447a8e2300a9249601085131a2e34647568e231cd5209e06d80370406196430880651e1618e4216802f104e08940a8879303e624fc75281011d3e26c4748807f1f22120c04585e109fa13dc37784570ced209e06d8611006e3dbc76e479384061964308822502a207cc49f8ea51d3e26c403f808b011e02343e088030cea19ec185c6ef1e8d051e30d8be481b71e4c06d88af1a2e0a6439b8a6505de00dc48e82b10c36196c0a38515051a3b1c0ff81f5127626543c1881b0ed10a3632d861b1086089c0fb893b132a1e0c3bf881b0f561d8a0a3c0db115e196c01b87931a2e0a6439b8a6505de24740dd82b10c360a343b4815b05a6209c40c881b0f560c2c0ff883d03ea24ec4ca877f0a2610ac00280d9028e03c2457c61b1bae19741c947939a2e036c14c873714ca0bbc48e82b1006e3d4431c8f7d140a0b1c2148e33044e1e4c73d87bd02a2256c457407b80f6015228dcf0f11d904b639f886a81b7036c3958615025a00dc68b81ff0a3614243d7833d08ba2494313865b087622e44e9893b0ea61d3451dc32703e924967a88dd70cba1c242148e5b14522494292861d0e82183228dc12d006e07fc06d872b0c2a146c313865b1ded146e096803703fe036c39586150042345c6eb851b04f60a54492845d011e015447688f11e1e0ee473f8eef0f5a27ca492c65d03fe1c2472d86e71f362494777885d077a08b413c82170c021a8c350846910592496373821f05e60af40a881ef1bbe3e1228dcdd7085a00c400284290a3600dc0108d1714761174047805511da23c44778f0f090e24940ed80d9022e03c40a58759094605ca51dc65d0e12396c3738f9b04ea370439f8ec10779229e24185b481b700dc31c842d006200bc2148f0b0a12353c30a8021025a345c0ff8df7114e09d459d8e33045224ec49f8ea5090e236474f89551b9a106c22b8b6101b601fc045804b09f228ec4028e1296c318547858509006e04b431c842d005e00c40ff8d171a9e10a46fb88a704ea2cec114829503fe2f6c608823f042d2cee13d8df70cba13cc7b887b5100a185c3ab8e8713a61c2c7528cbb03dd229e0ff851305620b1c11281511d1e07ba3a2c28913d504b674086150e8a1454395812d0c4e04ec4f08e851eb20ac442187e2825b1d1468b8d191d0214246eb865d085a229c002802f0e1203647568e5b1b3204b4514814b02b225dc5b047458c2a345c68c80371a9e18e476c8edd0592299421483070a461e743c9815f044a05447cc8e330cb608e449d8b55168e2d4459d87450d6b1ad445c4f998cba3e5e3768e6d04613a0630a8f0b0e563ab468c8d171d02144c21486050c46375c6ce8a65027608a40a8884305de256c1cf4e81806e00847858ead1a32345c74086230c4e10a4216851b000a00c47cc865d0e12396c3738f971b823e6e5b183c29f2f0c041848ec190d608c41218ec09d031854785872b1d5a34647cb865b13f204ec45c830113c224ec3c087ad1c5e0a441148e8106d53e5e01b80211e163ab468c8d171bae10b40028f971f3311740478e6b81b2045c6cc8053029639ac0744f978cba375c7858ead006e1c2472d86e71076087c3c289e711be03c47c9c14b011a01fa7c8c61110061bc433a4f8f8a2a3a127c4c2ef1f113e367ef877c9f17237c03f4f879dca03c40a680e89f0b396c373883b043e0e7a7c0c37307aa0e527bfc14d07b60e724fcc9f913553df630d87c30817206c2054f5f8f8e056a59cc3d702ae053c5c08f5f16713dee3da87569ee318cc7b84f798bba13f27b8c65d1c8d3dbe40584630cb22c8479d8e289c9f008422e8e4f03b53db64058b209ed3118c5904f6590c219743848e5a9ec7087c7374f618ae215cc18a4f5f848e0fea753c65900b23a9c0fa433d8c2a008420d897507c623dc4ec87530e9a0cec19e80589eab25b44f04f4f8c2a106c7f887549e9720f43bd4f498bb6384c27e4f4788ae13e2796c2bd029a3cb47424f318dde1ba2796c9e91d5603a2795cddd1c1e1ba20ddc1bb006210b2793c639085922ae45589b89e4b1c2427a4f19813a01c2789c80b0e993bce0458082940f265c503415d8bba13da0a1c15d0ae6050a769c04308a93a7622b841a9d0f0a2c14a81e89aeb19647698b218cb23d8250ac6170e0a194a4abc6950d36194a45ac57f10d904ae1a18957137501966a78d1705162c8413a403b88da1dc201bc02b1a2e26b40328d4f1d0e22d448e829905620b1c06c8a65022e04c417783d7029a04ac080803b006e28540748f671dca248c4ae8175072a16c42dc85bb09fa08ac707412b8056036409587c70eca))) (q (ReplayFast.packedGroup 6 0x269411489f91cba00dc0e480b30cb608a44fc802b0c2618e4214842d0a2600340188a7d11d601b4035845703f207cc49d8ee5108e039c79f82b10de23bd64298b1294fb08a421a86f3090635b45798c4893f3080c13e8a7c934b07242f886130cb600dc05982a30e5e189c28a82bb13f23aec4d2826913c226c413887810f061e1413287ab103e0a4441d82ef118e0db43778a131cb93bce0598847164e0fa24d1c2ef134517c60e4861b054620642f88eb38e621da22f8c1c9103200dc05982a30e5e189c15d85f11cba08541b882ef120517c6114865b004209f400188fd127624d47c986430be2366473bc2ef06e1377e2c289191ee9359e3e982cc99bf163c4174c11811a3042423c0b3108d32467b380e487e722cc1f989d689d702cc275423d82a208f2609ceb301d52c460a5808493cb05441cf484782a20ad4075481181121ffe7e9839a8e831eac70b451d8a3214742c044eb83f63812230c83b107a20443ff423d9d6a03aa0e4c0370e5a0724230802b0e82375c216800d005e02cc11e865913ca121472e88471e16218422d8ea3086a25ac24388d1136a024c735806d0ec22c446b38291041234ac05484ea934f3e2c48c4439902610e24b4c26504c20bbc537484788c200dc3a0823d13ca39746eb842d001e211c214479385de379a11ec0370e82375c05984290a2618543c98e671ee6274c11e8f0b09e621363da8e16847b02cc733894d1d560aec11e80eb02a23bba3c9c4610e82375c216800d0852072472e87710f263c2c27985230a1210d475485b71add1e4e3a08dd7085a003c2148461108e00da3a0c0370e5a1d0432d84610056072472e89690c7210b4006822909061e4c0368761011607e41f54793839221344b48639085a120c11480370166003478584611cba00ac22b80930f2623640fc88fd1de601aa4b4c1c9109a184432d80370e5a189c4b2c8bd1479213601b872d109a1d0614082f50e8121362308615039200dc396884d1e1614246a2484d842a397432d80370c4e04ec13489bf0512120c32181c308920bbc717829106dd1e4e32c861103921bcc33b89b11d4a3242230c1c9006e1e4c4268f0b01661182426c1c9006e120c6094793839200dc6eb8429085a023c2898005001e1e4c15d80b30e5a008422e827d11e2014c08b89508f2700dc05981c908c23c2a35ac1530229118630a84350b35072601b846113ca00dc0e4802b08c239743c986b50e5a121411486270cb218444d289a7117209a44d888fb127609c4783866b03e6298c70281f908ae09ec459829106d11ad632c872d1e1618e4214842d0a26003401880b3090a08a4475806b03f208240f98233127608a432c86110a1221344298c710d6a317a475c09d1e0e052c47e8ee501c9213611486590c22200c37889d7149a274c0fc8f0f1e0e01aa3c9c1c91cba00ac01b872d1bae10a42168513001e1eec3c948478e5a144c01587bb857625423c9c1c91cba00dc39684611bae10b424288611e1602cc017800d0852144c32c81c900561e4c73b8f2b0c0e087c3dd81f903e63d1c49f8ee51d3e3c1c59387c08f7700ac0358e7101391e4e28486110f6a275c4e989d913b60ee47b383e313223d1c77a81f9013a01aa242c0b3056a211a230c1c9006e1cb430a846105020bd43a084848ea309a41388e048e8302cc2b0c6430a033ea4131448588da375c32e8709085a1b9c27c8031048608c459d8ddf1ddd118623682150ee2003421685fd0c06188c31c8dd70d46196c09d82290dde384c4df8459907a1aea21cc305109910de4b5841a83fb17ec4f341c983fa072401b80b30c22118c010850905ff25bc4ba841a84fb008446c41fd9e1600dc15d80b3039207f4313827c85fb3b94075427d84061964308872d08c600844d285fb12d626c44a5841b0cf61d2c13041fd806e1cb405981c91e160aec63b82030cb200843c988d9100637747a341c9806e1cb430a8021039207f413e80b305760bd40fd826483fb185439685150f5e14240fe82fd0cb6189c09d85fb087609a44f089d912d60a247428f590e9a1d4c20d883d1002095c22b8e130d4a07e40fa42fd8a121ebc6eb865d0e123bbc72d86e70fbe0f0c15d8cde84fb1cb405982bb03fa09f432d8627000624d213ecdd70cba1c243a084291cb61eb42898987107627843bf41fd8166394c0fdc585129507260108615006e1cb478586390a1210a428980b3130e234446c8585000623ec4b589d31276252c280841b0832394c2308459086e10e459d865b134208a4321866b126a07cc17f82fd0c5207e40fe81fb009a020c03f8485029615846cc83e903920dbc13e87bb10021d4241cc5fd107121266ee86e88abf116c59044eb837e25944b484eb11d621242af81229e8f1964308893b136a07cc10f8f2b0dd2200c37786749e631ed44eb85bb13b626442a349d78c22275a783c08b013a3bde0a5807e9db3284c760c8611e61275e40189d69d5f1bbc4634e819d5e2532735c8031bf937b628480f09bbf0aec11e4ca98c2a0a04396875513a627647b983e31de21062608c14f00fd2f9649d8fdb1ca52f6e22b808b00e12cee3198f6495871ed42a341b1856a06c2514c08b011a3de23a0c709052238bc2ed8ddd1e45036e3d68ca8806f036c01b874108c6184c68b8737053229947c489250cb2080c75280051362) (q (ReplayFast.packedGroup 6 0x8047e047e9806e008c0a987e9045235127a2c0551e8a19da7fbc6110ce93f063798657090607cc7528e7b136226fc35e85ef08b619da28bc5170b013a660578e991e4f23444834d45890600dc0579001012204dc01b80af0906195c800808b1a8a3d340fc8fa09a8b00dc0578fc1147a3c9a3f4c153006e007c047845f0857195c114807a82ab000c49f4153806e054c01180af11b2234449d89c1120e08a401b8023090602bc32d81f30c860bd419483231c76033478585110892186c39b881b1fed054e01b8023090602bc8049007042a260404883e9026e1fa4038846708de3d3401b842b201605540a985811a8a145a805c037033a15346a2c50b1a89401e0479006a01300dc0118483015e022c4c05007806e008c802c483015e26027e6c0af1f99400e13d828306020da2800c08311b223f271dc023015e38ea7ffc921063b0c747b44ffd873a0e6c15882ef04f13fee13f82f1068138163978e049183142c4604ff98faa056a7fbc0af101d3fd648380c69fe71bcc4244fef91ce277231fc2f30c7d212637786fb10913da632b88411ed13b1627e84f70dde3b127f6c45703f201c27f5c2151a0d35ce1138c451aae091411b412d8c0a04b2437c7df1ae51aae43785710d553fa6772895d1efd3c5678a83949fcf3c545b7429d853a1d8a4e1c72f05f619644e18fce9fcb0bec7e74fe38b5e21b27f0c83f0f661dfa7bdc61110063dea096c12d1cb53f764ef89889fab1c1c4634fd185d2100a7e7c72f056e09927e6c50d01952f765ee82649f9318b450a4f9f90821bc47cf4fc58cae089c10180969f871f342ae4fc192de27224d9c73113653ee61018a4c9f3f089c7cf4fb7844e196c651407b840601ea7dac46d1c261a926e2c05500a607e408b8dc488771cbc21d4fb3815e03227d8c1f900b13ebe285851111813eae10188d111da01527d4cea503ed3cde16383011e6d3e9e3e387a09f470c04149873714c93e86001893f03e53e7e101838680a3234447680508edf007c22e876e9e6f353c13c4ef5858e35b61808d4f04e527f639782bb12d124c630d8e5e901f27f406343878cb60e1c35d47c1813a1f020aec61317f22c2a01bcfa1101e18cc2148513006e02cc49881c90e6217c4679893b1d4a3b944d8815d0f86338c073415d8be224c410086590c2627440ae8807161619d46fe84570dde027427c4d0788da01c24e8c80f03923e846838a250a2624c42f88037016627445934d079f42341c78549d193a22462683c5f107be341c1ff814f1f42203c3198037085a0ad40a1802f12ee2d6a683c5f11262201c309803702ba203c7d0886119e61964100893f1d4a3a7c4d88dfd161619d422b86ef09f21ba410f8f069263203c0e48fa11e8d20762c5883487ff0ffc0ee8400901f3e847858037101e0ad42f882f11f4218e42148513108e08f448c85f91f5a3eea407c037016607247d0815d005617c431c842d0852003400885130a4614847cf880f05623bd440e8d070c26201c4988131013a01b422b8b01136232fe752864292631bc44038657029616ec1ef8b2712323d9c4db892314ce19cc0ba81f908ae24c240ecfa102ba00ac0e4843509061bdc2db8d6d1ad61c742f18ea91c7a04f43418760901f3e7c7d08639085214842918513085a00bc008800d006e02cc0e4873102ba00ac2f88cbf1a0e184c79b87c310a639c409885e11c620274464806d033a2074407846502a6160279bc0b30056201c7d18131013a01b422b8f3716013e8e0598aad029616ec1ef8919122a3d9c4db8eb11246299c12e833902e9341e114846d1c7a197c33088eb0b7d32fe7cf8435090632fc6838229076a31227d0cb2b006e1cbc05982bb1f3e09944a68eab1ef93e7e01b82f50be108f6059823c9eb319743838e5a9657145401b85f1057602cc3978ed5165505767ac815d1e15392676c8b3a82bb00dc3978f59004217c405982bb09d61614468894b11da3924132832319b20164028845708ba022c0ae4f9d87ca38b27cdc65912d63a947304f8b8b42179a7acc0210be200dc7ac80b3000624fc4d08037039202cc76c8f469f131cbc2754f598a2a00dc0108f5899b3047466c475f8e5e02cc15d875e9e971ecc7a545f183920a8c2f88f89101a003c7c54ceb9cde08bc6754f9984521af477c80889f1710b421585fd0c0a154c0ad4f89839217c4151803700423e2439887c71ebe1ef43b2860f08c620047c54ddf8166377a7c5c2030cb219ec70389ba9f1300842f8803701660aec4c389151efb3e0c0784f79822e366404680529ed31bc435d4f6590022c0440f4f598166302e15d8c0a9d8319641018e2d12d625d42438ea511ee26d40fa81f314263d6417d821f1d813d6630986590406118c0108a13038607d402c867b0de20bbc08b880105220db2721c3e1101929f610f83ce934b02cc07345f1806e072405985f114fa269476c86330546390a76cc65904fa27e44da821f044a3b62605c585181526960e48a7d0be200dc151872f0a2a0aec4d281c90546375c721c42d001e20324d2c6130cb202cc1018463004209f42c289b51c8626927a3c633085a3ace0088a0494fb072430d82a310323acc2f8865d0392206401b80b305461cbc28a82bb134a16140108365012611b24d2c0b31232252c7798b2704ca3664177836c8be300dc059865b0be2) (ReplayFast.packedGroup 6 0xd4c3b046678bbe0f5c1478e2f029a176c22f85df012a17c623a80a702862a0a1c0ce1d0b8241921b0c72d050602c4131434f83f204cc10a428f8bbe176c2d881430122053c1478759014e23f47878a8d1fb63b9449185f114f60d3c1c08a7b07ae0f541b78a7305de046468c872d056a097a1a7c14f07ae0d841a78a7314fe04641bb8f83016634622f8c74b15090a3e2ef814f0bb602441eb83d50b6208941e28f0f12460a3c13d838106da0dcc17781f920650e0608b8172851f176c2ef838107ae08941e288fd1fb60f541478707042a243c3008559118e20ec4278e050ccd0a3e2ed85df07020f5c11283c51e1e25ec47d8e7b11fa0ee47ed814f0122050c6eb83d50aae174c2d8845b09921bbc83485f1118e396c3d587db0f9a124c83384710c4238141478b588be3116c1e288fd1dca053c4278b9308e2124c2f882bd19492e4e5c986e1168941ae00680430082145c80e5067844a375c833506988b61954332902108e219c45cd50678c2228ac32c81f31c8e19c4395874e8703155c1c04f058d3e1a9c37781f9044e0e1a1c0c5df0bb616c4048822b078a3c3c4bd83811e0a1bcc22f84c89e0b029c115814f01221ad451b823914f10e062ed85df04560f14787897b012216c483285c90bb61ad47828380a0cb1bcc831c45b09910e062ed85df04560f145db89c911fa3b941eb85c90d6a085424b86a508a61bbc3b886bf07023292830c5fd0c021e7a82fcd171d0e29923a3cb7f16f21d1c5c0505d8152090c12886e8a0b70ac43884881886618540ed88811359416630a81da9e8717f47a1505785261cdc3b2505593d61dfa4cec1a11339414e1fb819c88f709ec702829888eb11ec2b38474a0a329940d982d30769413e2b1856f08e140fe39680b3207d41367588e52a0971cb40d8504989063a8632d8ea103ed411e70488fea08b08ac2418b46a08707a410882a1035d3c4e3088f12a083274c3a7503f856a31da154c6150a121cb4059828105521d4a528c50914a23d6a11dc23b0ab527b615a89eca07b18544058bf9164140ee2c9882e97b31c2c32e863310c22f6281cc1f903dd40de2d884faa06b26444ed49a782a208944d39024a0673a840f74e518e5a3942818cf7313a61d4a817c6330f4940b608585ad02bd40ae744807ea05308ac04250278a2614546fa502582a20392811cbb3172e12bc5c55021844a07ca099c659044a04cc74846518c66194432787a31cb5219643088650a49380e3088e0314da399a07ec2bb0e5e1e0207dc0fb03c603f280fc2c310a61f3c3d04fd59bba0a447178fd4a03b375c6f84a538cae294a80cc8e31a6d15ce41d80750ae622d27a4c23902a53cce32e8e5a9dff38b44b58ea50e62196471481f505460bbc7608d1714c938a67308e28847308e40e682348d6b054c0a88a2904563ccc0a98151145208ac35a8f0b1d93022474f89c719891ad601b80af0d6928a60a98a290c4e3bfc7854a29945200dc011848302a608ac057815120323c2c15e8ec91e9239144ae8ee5194a177427b900b08d93b260a98a2920323c2c421815109064074236809d1d92050c1eb83ff0d562e0a80ec08b02a6054401b80af0456393403f501982a63bfe0a8901a945300dc011848302a608ac0578151145211b410a901d1e1640642898e3708520014006860300de0d9404586150e563bfa80ec037015e008c2cb850b11d60394038891512121c0a514c15302a200dc0578023090608ac80d8f0b0cb6261c4df88fb145201fa80cc2bd203203aa80dc037015e008c2cb80e52033161448c501785f608f280ac2291d423e9235cc83b0d71404e05889868207077408150119d4a3e9632b8229040207ca62fcb4900f2317a1e4c215079105d6752865704523e920a9c15302ea00dc192c023015e0c92632c6131f4207e42858613004602bc48389b118ca38ea807c023015e23447d0c50b0046241c4b58e3b0836045c22cc45700e10c9632b822904023e820a9c459045205d43098657006e008c0a980af11a223642c28003120e25ac47e893b12323c1c33583251e16189c49a87290e561cbc7d1829304e6003c1588e3701cd0c963098657006e008c28587030836115c531417588b2054c807846d045200dc01180af11a22364483892311fa24ec78384f909ee384c2d883250bba046c0a583df02e90c9601180af0a1638ec06583250c85403e22c821502a611b41148037004602bc46888d9120e248c47e893b1e0e19ac27b80710b62045c09b8703029614440638175103209ec1ea836a91ab353c46a4459806e02bc011900b08b1403613f8f88a01705543f44f4191a2248a028c1ff00a111667a0845894df0a4c1b6445982a629bc80585dd07d23c2c3138037015e08a432d827d11e224ec4e0866b03e607e4514900d08ae3b2422c84f4a01b008c029811706de0da4400881904f614443958f4e9453189c0458a291e9211663778458a01700dc05782291f26393613e88fc94df00dc01180af14de23441f489071c9929be2858023015e08a432d827d11a224ec483866b03e638ec06581f9022e29ba804c7c70ab93f0600f8119011a3f043ac46b581ca165e28985150b2d04a609486b4a00f007c08c808d1f263f0628d80529e8308a432b8037015e007c1018fa08fd308a47a0415382a635143f447518c4e1cbc3a84d458452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c2a6817902ca248c78783ec8ccf00f482e45d3801e40722c3c65d0bb602cc2e985871c9a199a2c3c65d0ba6199c787892301c200ac0a580910bb62f6443080950b6219fc72e89790dd61cb42c385590ed5161e10a8e5d00260f843b880a90b0e00f401b476b8b2a153482d46eb8f8e1cc43de467f87be05e2333c14b01221f9403f847d1ec5177e4e987548ba703c4070c0e10ba6176a094c3030251176e430863319c2152c74d45d38046218428f901d1d66185428882830e5a17243d587531bf627722e4c72d05061444011871105620cda070c0af01c211f428f8df51e163acc21980230c2a1444267c641083113160a880af07f73a4447e802311b10d060a88f5105f606c474885f911f639ec7dd40e182a202bc07083338a2604fe4d780e481c3054405780e10f8e1cc481782b1139503860a8851101c223f474840e1804602bc772890b1eea032c13d8da51be9025607085db0bbe0d0404a813f0b6202446ee814b1bae3b44777821f045a11f40428f0f0666248c2898173203a045c08c811b000a0034017821507f5103630985fa8683176c22d80e10a9a176c2ef83411e1e10340b287e4881b0d047878095027e03842ed85df0b6210cc0488d1d000e254c4be84cd1092087c77b43418bb602544b58341086634721a0c97b12d6176c2ef80910a9a025409f80e11bba16c40b284c90dde0d0414883990faa207c46343fb815201aa1ccc0230a220a7a1a0c0910c2637744aa86ef136225ac08d865904020d0459089ef1002202c39b8023053e23041c7cdd70bfe1b921a0c27f05ea0d1c1a0880110160f543ea88c686672ca45d4416588fa0e3a04ac54d01c2176c2ef8091066611f409f85c90ba6059410f822d0da61b7c11786d9010623ec7878e7b11de248c249901d02960014006802f0152025422d865908e22a0c0f981590402080c33f40958666001c07085db0bbe174c2d8809501ba156450a80f502e61e4408b806a812b025434f861d0c2e03d40f440958666001c07085db0bbe22ec7178a15012a03d465c41658bbe176c09f80e1066611f42d885d302ca02443f2847d1bba23f447d8f0f1fb625ec6eb84931da211c422d84c9098a1bbc37285ff0c0e0e643ea847b02b50e6630989471d2e0e64206898701663db46ce43999b261ddc6cd4165812211f46ee87cd0c66266c38887a301660ac40a581650dca1bbc383845b1ed613220b2c2b1016611f410f8ee9010903860b2813f0bb6177c30a8399083e038417a822901224122070c0e107f5025604a845d00420474029441f8e561cb41fdc51f13350e66267841f027e176c2ef85b107320fec4bd88ed0522196c048822920ca38bc0a5808511f639ec33581f303f20dbc08b8cd11cb9136605989fc899f008420f813f0bb6177c2d884cf08fa155c0a944cf9cba0a441fd897b012208a4750906505de38bc375441f8046176c2ef809120090fee24180911e1e08a458843318c2a0cc214fc61308b6106a0b2c1650cae1f5409f85db0bbe16c4309829f0866054c23e84cf07f617f43028f430c72056c400881f04f638743a889b50532242c01184d887f7054c23e84cf08b6184c32b86f30faa0fec01186670e7a107c3b5827b0526046c063890d136e21a610086768ed71d9440080910701107e333872f05761d4420f827b13511cf628f8b028ccf180439487310e6e0aec3a8841f04f62aaa1fdc15308fa1f541fd8944899f02b40598fa307f7024480a429f8bb6116c37987d50b620e6414f84c28733120c2ed429f88b6184c32b86f312fe25f424389471a3a19dc100894482cb1f5430d881b0ed6397c13d87310e6e0aec0598e05129a3aac7c185de827f176c09f8483027e11f40b285db0bbe0a7c048814f057a0ccc652891911be089403f43338bbe155c4e8413f82ca0ccc09f829f8a3e289209fc5df0bb60af409f8ca51232237c5ab413f8bb604fc19982bd0bbe10cc0a7809102860a7c22d81650faa174c4e8849308e22d7454182cf014e1cdc4d6829907ae1d9445f8b748667176c14f845b027e10cc2ef85b10de60ccc0b287d50b92176c2ef87310a3e18e4785879f029e125c51b88ad08962e5a199c843164a271c516809120c90a7e2ed81650faa177c30d881b053e199c3b58e5f04f60a8c14c873107ae0bc426782b5029a210c758895b07310a7e457814f01660ad477487e4827f05943ea85db0bbe16c409f873d0c36206c3b58e5f04f60a8c14c829f0e521cc439983d7056e0bc412f894b132e3c6c1998cc51b8e08341fd83110aae33f239ec5db0bbe16c422d8091029e13147ab897a827f176c2ef85b101221cf422d813f1a391cf62ef81650faa186c40d86679cbe1dac39487310e6e09ec05882b704c225347558ca48667025422e84c4851f00ac30886730cee202c0fc8e5d00d505962ef85db051e05942d88332870b0a0439e8e6682ef053c08e8b0502ee237c4944333829e02440bc833312450a3e2ab828f0bb50df612680a882cb155c2ed8165051f11f42418dd70a9a10a20b2c5df07ae176c1478e2f0c22059422d85110046106c4b583339e1e2d5a0e4c041025e0df20b2c6670bbe0f5c1478e2f10d2204c2ab85c90bb6174c2d881c902ca112c238416587ae3974015880108b60ccc0b68165070241ac1bec34f0ec10cce1eb8b1d070a0df45778b070666) (ReplayFast.packedGroup 6 0x1dd600f80af130d1d1e6a7879f1dbe1f4416045d58aaa1d3228cc2811ca9122e232848b0cca3b4a17fcfad055d068e3b0819300dd03de39580da81a7008c0d1408181ee020417f40b981660aec075408181ee02040698557017203c219cd0311c0902e604a80f7006e167c19c80b905761cbc015814b0b2a003c2a6901c81a703dc2ea808101ee02542cf80d3067316342f4813081a703dc3cd859f01ee020407880f71a2e00ac05c8095029617a42ac856b0b1626b407a80d902b20f7c14c87470f5a034c545418f8c2a1d32040c0f7017202542d88021031e14644b5897512a60f8c78788f712fa276417f808f08ba014c02a81f90baa11f43ac80810992054437d8ddb115e201419c872b0f5a18543a745d58aae00da28cc0f7031e025417f845d0a3210cc01b859f0baa03c2386c27b13e634622eac08f0296029c2f4856b0b12056454145198042105c7168615115d063e01080f7017202cc39782bb0ed6161447888fd129609940c7845d05ff123c21e8036831f03dc078808d1f2607ac02a40f7817202bc0c7801f0a3203dc15d90131d8503de0c785b10a3221cc2ee845d003e03dc05787370c2a144417f4519831e007c05785b10a323d042a44519831e177422e808f0172144c00f80f70e52181405780950ab214643d687750e6e1dac809900d02ee23c448a894d00a601547ba811703f20fa44b445198bba117404785d50aae066421480dd15a5063e07b80af017202540c785190b97008c2c2451980461ca43008607015e276428c87370f5a1854288874d1002201410a88d10d4e14764b58e9c8a33252c48c80af1fca0aec4a08e0504ca244465283e9026e09ec177881906d9063e01180f70e5202bc05c80950c26063c28c87370576328465285dd0df6116c2c2894b1282381432c83e9026e09ec46c89b51cd11466309802301ee1ca405c80950f5a1444401874d13a627647b383e3053e177421e86730a262ea20c7c0f7017202542d8883f057a146428e86fb0b961c343d68803031e2272386c2bd02a220fc399873710d60b3c17d8b6d0a6632da35bc65d0c1a192430d87e10a220b9c1708c9d191d19ce6eb84eb891e10a207bc5590b6203dc00f867311e2249c27585490bba023c22e80548a93052c046854889d703dc00f80af017207fc101817711a22534483896b09d622bc30a85110836013c7d944eb8e5e0aec275891104f6186c649467381ee007c46d45db811e117c37d8f448b9308941ce451d82a202441ed8f1d16dd146605c82bd012a20fc2ee8b6f044a3fa20c7c0af0e1a280207bc54d0aae02546eb901d08520014006802f0062167c247849301ee17a407c858d0b120774054806c81ef155c2ea818f01ee0664036806b08e2255c3c842d58cb219cc33a845703f2080409b87608347185443a41778046000a070c6fb20c502e631981770f8e1cc405c88610b9102e616a81770e621f1c07085dd0296174404a83db0286068c05c83ff143228144038b81106a15344e240b9805617442e382a31cba03643b280b9102e155c2ed41a381c2177404a83db02ee1cc43e3814b0c6616c411285190a3a24647b38ee51f5a248c4ae8b090236068c1ce883b0b9315343cf41a385261cc415881a304e6258c00b451d9752329428982b1205d14660a582b505f63c5465242d582ee1cc43e380e10bba18cc04a85190f3e40bc41d8861056222ea0bbc0e10bba052c2e880950b6205dc41d886110b20f6c0a182d5011a172435b87a30a3a160c45dc225115b30447e98f7e8b070ac42c147a387b6052c40088030e12197434f8601044a304447e88df0ed6257c68b8ffc8d6f02bc00f811902f2249c496890b1416305c7d980c70e9622822e4c45709a2138c1129007006d0b5607085dd02ee21840a18859029617442e380950aaa147416a84d109c611b401b882f0a222eaa28ec3db07fe282216ac55510c2050c42c814b044a0b5438486d1105e2d4a16ac2250aaa050c1ed814b05aa20bc5c08b530e7609040e7823085ab089432e82150d4618042e4877105aa010c020851c8b93085405780230a2216144c3890d11f61c0c783807085ab1dc4009804305a905de0bb85c88aab200440188050e1211b435b417781c2177431985b10a3205dc45680370aaa1e8c2df48ad811a052c057801f023205cc49189271ece242c65280c705620a0c6a78ede82ef146407085dd011a052c2e885c70c6616c423e848b0eb23c3c49181770a9304640b941778eb223f43b5808d012a16c46a78e9b1a2e0f6c0bb85051dd5146607085dd011a17442e380950b62144c2a4854b0a3221cc01b847d09161d6447e827d0166338477583db02ed21ce046814b0232245c5d445c98a9a03842ac85c88e77090420145c98ba2171c31989c50f3e1e8c6a7873b0b7e17242edc03709a2137c4f845bf89ae13b472d40e18aae025407086fb0b62147c0b285bf08be023c264897b12fe3c3c04081510bb61dae059827c8dd71f1c439467f8cb229322dfc0e10a3e059480e802f001a0014785849308b6025437d85b10b7e19fc264808b01221754238818f00d919fe057863312f625fc7b3848707321f1c398879f205e21841588f748b7f167c04a80f1029617a42b4856b0aca16242df815909c22e5a2c3c1f9042a08941798df881c30384078858702a202542d8809107b6)) (q (ReplayFast.packedGroup 6 0x11b421a809308290e06057802320010cfe28f8df4863f11f451443178c4e210c1158dfe834718ec31781e8812b193c392408181623f92027c59f092d000e027800308b6020404a871d0c26195c2ab86f70b6208a46a281a305c608e40a9859f092e159c22585e9026e0fa469b8317011601c40fc8f3c862f120c37b838110f61aa2171c45b090631640908c628347184c01082030bb5000e02780810906025437b85b10452000c047845d099205b64bd8f0f0105000e04082290cb6000c0f981f90c8602542ab804f0d6a167c24b85670bd2114c22584510af6068c015816d026e0664038416d83f208a40d382f5063e0cac0b682330c360e4c3228639026a20f44338c44846714444168c6e80070204114865b012a155c02786b50b3e125c229844b09061bdc49d893f05123f6c4e486c10d7e1af4224883b0c46147c74d86eb01661dac0bb80031de21dc20d3c6a30d4a20b430d416d848a1c940e9823282d308a42418043092e3d2462441638dee36ec5548c6881f302bc0bb404f8aae020407c8145122e13742e885c70bba054c0b1804f034e05a40b682150d4a01c43518767025e198428b41a7809e058c04080f9028a245c30d81a7042a01c408b8e5d004614440578f271f65069e3008163010203e40a9847d0bba16c43ac88fd1e1e1dac49185491b3905b60a98169042a1a8c301842f000a0034037416988fa023401081690d4607e432d822903e624fc0a5890082d311f43038229200202bc0598d9c809f020407c8145009e245c26e80950de205a46978d37080e35020b4c08101f2245c0b180950de217740d3808d09ba171c0b6816905c60c5c19f840702b22e9a19fc08101f2245c26e85c70bba05645cb4317810203e426e891702c6025437885dd034e02340b682e302d2171c0ac8b8a85c704bc58c8b15080e2c8a0d3c081012a1bc407c8145122e13745628ad1080e2b6a0b1c5dd012a0f7c04080f9028a013c48b8163034e153411482c702960bd444e83b70782307214dc29b0c85069e0b180810bba02541ef80f9028a013c48b883d1a7234c42038d4682c7058c04085dd012a0f7c07c8145009e245c0a5889c82c702042ee8229012a0f7c07c8145009e245c1e38c33186a101c61c414589de137c0a9404f8bba013c04682e2809f025404085dd01f2137448b8145075e0ecc0b1804f034e1744114833f0c0a181c30083170e620e4c41e82f518610cfe0408163045202542ee80f909ba245c0a283af0766013c0d383ab0ba2171c19f883d18620bd413c810b02b10cfe1d781a702b215fc2bc857d11aa041c67382f502362bd2171c0950102177407c84dd122e05141d783b302c6013c0d385c704522a5c55382f5107a23540ac404f85c60cfc1af835d00e20234114807114ea2a3c0278a9a867f1a9410a8229011a2a9443b8aa685c70b8c35282150452023455042e386be0d74038808d15a229dc0278a9482c702041148081012a1bc407c814507560ecc1d784dd190a20f42a64145810203e448b84dd0bba02540a2821f07620ea412082e302c6195c30888030de222fc7dc8a4d03f201c472e835f06b237bc657883d10e5058e0a282410102058c11943178c021a7c35187f1105a0d720b1c2e3028a090407c83a90762020448b84dd0bba02540e981cf036e101419f81630c021a7c1ae86a282c702540a282410bba073c20281b703a60b8c07c83a90762020448b84dd062e1e8441e87ad15da2f040468163042a2cbc1af86a4867f177404080950c0e0c5c3d0883d0f5a052c5e04317812a152c3f08ede85c7051412080f90102245c26e85dd012a0b8c30d8233039e101440c817104460d5c303876885c703e40a2824107520ec404080950de203e426e85dd046606dc0a58bbd107a1cc47d34145810203e448b84dd012a08a40a286f115422d3c62c882309ae313c2038c6a828b0204114846101f213742ee8095028a0b8c1d68317107a1f1c0a58b4f10fa2d4218bc14b16a90b8e30d80810452196c07c891709ba17442e385dd05c60c5c0f981f902e21a9435182f5102a181c33080b704f10c5e2ee893f1d3e052c040822901f210f40a982e988fa0222171c22902962cfa0a2c08101f2245c26e85d10bba025417783a10c863a944aa8145069605c20a2c61b028a088c3528607067e0b8c3ec8762828b0bbc1ea8801102a0ba4493834503fe01c40848145062e2472493c117023a01c2230c0810452020407c84dd0ba2177404a814b08c10ba6174833e922f138c268815288c329e40468b4f0de211b448b892700e20d7c41687ef0fea197c3f88b5507a62cfc23082f5058d249e10a882d067e1fbc3fa82dd07a5245e5a986a5100a085226ec4ed09ba054a07cc5d10b8e177404080950456053c07c89270d5621b43fd85770af615fc39c815712520ffc48b8b3f05f63bb42888b489253055c0a783db045608e45a049278bba02540408143124d03e62ee814f010208ac2e380950286249c355886d0e621fbc3e383db1cbe1d9430d86190de203e45be8b41048a1c7a07cc3ff01f20a8a493c14f10820f6c1158b8316aa245e39d8241039e08da460c2fb052522fe174840491770d6c1a68a6481f30ba407c81df080522765b98b75080e2de243ac7fb10d921ce13d8287050635b22acc3df100a0d122a6c54d0ab21c423d1c7ef10d9) (q (ReplayFast.packedGroup 6 0x150c4c48f6705c9006e078851500ee0354595847d003602cc39782bb086a116c0738919122a0f8c78d8eb11d463cbc13282ef05ea044c1d8401b9a2e035403b80f1086a006c0de894b07c63a8c7168cc28037116c30984351a2e006c01580d7082e11d46ae896b12ea142475288f70e6e29940478963040a01520dec4351a2e2cac28a825508ea413c22581bd135a11c406c85650b1e11ec292880b1af9095622d8613086a345c6ae850908f6036408b81311b32081472741bd8b2211dc09840d581e2145403b843301aa1ecc2db85451312263c4c58f6707c6044c17281bc81ab03c428a807701aa279c4f489e107c63aac089825505cb02cc12dc2bb01cd095621981bc822725b4758827b08f6381430887af0e563464405874e81ab10cc078851500ee0b9430887af0e56044c13d80d101aa035c12a8d1910161d3c4ec89db136e26442a2865904022c8425a867484ab1cac07885150f75044e07882e50f5e14542198113057609544c48ded0a8509567b389a4822703c417284dd00ee001c6eb851501da345c089840505623a142fa825b14ca0ed412a425b80ee101430880ed01e2181c300826f1cb61bb473686ef1c82087c3b6825b035e07e4526880b1b32379a202cd170c221f8c13a880b0402181c32c8e5b16c21bb2089cd1701e20b943d7851504760af40898ce904ea140c29285a902a22da2089cd1701e20b9426e80071bae03bc16981d3006206cc12d8e4b0dda181c3318a6502260c5441042e581e203bc07682e51bba101426b891d05a6074c22344d79c5603c428a872f09ad101671580f10a2a0a8c14c82f10e5e08f2172c0f101de03b420282e489af08f417782f107610b9668b8299123a1cdc82882e4880b38ac07885150e5e101406880d501ae2542203c6591cc110160598f2900ee0bbc4d2891907623eb41788404876336641fb83b0880b0bbc7188cf31b320ec640f836c85cb001c12ac6e91c82111a0decd171c5a00ac4e6407785ca03c4076825500ee06f428a87af01de375c2028989131e277c78783e309ae101c23e83b1043e3b4426ec83b1bba0af471243b19cb202242848151075a0ec404144d7931625b44c489df1d4a375c28a87af0b6e1f7c26b84dd000e12546c08d7b0bc6159429244dd88c2145439587af0cba00dc73686ed1cb6087c117864f03d2096c30e9043100a137474285ef0bea1d3c0fb832303e5137615882bb1a2e3a1c6e081af05de40e226bc98913be11843ef898b12da145439587af107638943bd8ead0bde14241d944618a2a0af47f044079dde3d6415e883b0efd101628a83af8f5e0c9e284854285cb03c412a8077086a06f2155cddd1da106f60de82a98866123c59541bd8a121c2428a872b0f5e19742a1898913163a944ef896d1bae123c79986e71076087c30a8e251e1a1d34756833b064e07ba03bc0f1078201da082c2cb037901de202863304aa197407780ed01e20b94430810508fa001c24780770dca32ec11783af0c2e28543068f710f561f2c3c485b71bea0aa404182ab11f90aa6078808b011e04c47a682a904290ebe082848f08fa2f64319865d03d21874016860d1ee2410c39480b305ea0a04131894b1f5a237c0f78e59010607e42c28093075d01de38386d30e0a1ed42db87431b0231440cc8187158e01dc5c6410590c218cc32e80371676041472d42e581de03b423084050cba101c39482e50c66183400380f104aa1cb422387090dce087c799883b0a1213cc3a18d170f6a17e40a884d71c7e25ac4a98ea51e1e1d6c4c590211c5201fc7fe85470092366444d8b2c89af1c2407882550f6a04c4236809d0aaa01c427d8699030e2efa230c25501e200dc23e848f02a2185428485b5005604c42c38225011223f42438419075a3cd43b0842f801a409a203c6330cba03b40788007080e396c0828708880f03c412a800709e61ed420286330cba03b441d84071a2e3dc46a786150a12185c22387090dce087c2178ea50eb6118471f895307c6262c4ec85470e1a1d344498d2488c304c4236809d079201c4179845183f2232a217c96b13a638fc2ea440781660ad417d8eb51ee9101631982550cba03bc07680f1002206847a8901d0782101c16682b51482001c27984050f6a1e3452444078c6621845ec899d0e0a3ccc003848f14b2295c50a87cb0b6e221452a819b149d0f06219803705a310d424742558cba03bc076861b05a218cc3988255072618340d082cd078109561688a05123a03c41688eb3204e1cc4319865d01de03b412a87a10f8a26745ec8e6d056a101a12ac91d10c20ad412a8a44880b396c736864f1339095639888590f1a09543de42d181de03c428a8e2b115e1cbc168901708090b4630d865d1bae10bc30682cf05a206cc39a81b9203a149443284950dd910be71585150c3619746eb860d0e6a10bc24a8007091e149421a8cc0885f375c3978515006e405c28a865d1dde1ecc66d8ce90a4a21942ce8e5b19e216dc3844405915e375c71580ef01e206841688405080e00dc66d8eee880f001c24784351481101652487b31bba1c1c7188efa8783186c6eb8861140a2f644ce87050f8a3ccc0038652876720143a68e170e5633821d8cdd7086a3bbc3838b6b000e3d6c25c8d70875f19746eb808b00e204f40988e5d0122123c3848eef1e6621740d343ad88ae) (ReplayFast.packedGroup 6 0xfa42a483cb0f42087c11786011f7213ba2a4c3e9060a02cc32c82b1059607a43a482030cea137c4d843059a9e39e4164905e81a307dc00d807701e2034418282b91a3239e46fb85491016213c3c787b5106234a22a4c0d1060a09ec03b861103ee006c31980f11a9e346473c8df710160ac47e380d51276144c1dc879f0f5615162848756860b07dc00d82b91a2e0ba66a78a64857301dc130c72d0909034603b86590c2207dc00d80f110c227dc059872d055236641f482b901a20ba4182826104ae137c4e985090e99137e7b38ea501c607cc0a48a7c84c31cb41309040860b200440185e11e450ba63d587b50bc231b2130cea51ee607cc130821f1c0103461f48d990e5a02cc30880f103f2080c1b4836f0056027413d80d110023d3481389510a120ac43aa83cd13a6052464842b987d21cb40598611057207e41b4836f04f620041318f730a12177a15cc3e90e5a02cc32c861103ea24ec49f8ea51fb63a7c4d8826304ca09ec1588de7079a0f2c33d8149030e060c10f845705d213ea154c01b03ee27dc39680b300ee0a0417a89e283ef0c1424781f700360aa443082ef00ee0ae422d86130cb208040ae8bf90cf619dc71887c310023aba15cc1f705de01dc32c8201057201dc0fb880b0c22157a182c1f705520bbc00d80770cb2080418281f512763a9477289b1076e184440586751642127c42484b9043e40ca1dbc8610c660d445128b130a260ac44d282c686a319644038dfc864f121c751430580ee006c01b843303ee0bbc0788305064e044c04e432790161844100865903ea24ec752898d13622c8433a84570dde13ec28485b115861782182c07703ee0aa400d82010cb200dc219886105de18cc0788731022604c404e81f512762634182891d16263b7c3d080b302ba144c3d588d90822150a182c3a1076e0ed40ce84ed0dd107de15480770cb2006c76e82ef03ee080c0fa82d58ed624ea0fbc01b0c660aa443082d5056207dc76f87310c0e37d40188011001e0034002871100ee196417780f106a2145c326854919763ea44b541f785aa0ac415480770cb2006c76e80b307d20c0c1828d9910c20bbc31980ef01da03c428985230a42137c19381f503ee07e4101821f07a205240c180e500e2246474683e31d4611ac2c043279dba02cc430893b090e3b944c680e502920f44116822f0ed615143d58549006e10cc19345499d46123a2a2c6330f42181c300860b108a07a428b80070da6194a28bc0370c9e396a26fc2d505620aa400d8edd01660fa46cc886105de18cc03b80f10e62338c15183c116261eac26f893b127e3b944c68e9f01ca15140a485b10b6e0f440ce848f043e3b0478344df854619641f48d9903ea07dc0fc8203043e0f440c18e4285ab0aa403b865900363b7405983e906060c146cc82ef01de03b407884df092a124c16a85130a42039c2c08919122a3eb475881f504ba09940fc827b0e5a20ac1b942d580ee0aa400d8edd016603c407680ef1b320fa426f848f0a2e001c32c886105de18cc6fa8005001a003c008803106a2140c16a879f0ca61ca43988e4104ca3ef473542d58f8a1f2c308872d0df6200c1328fbd05a9140e324906086a30aa41f48d990036218431980ef01da140c3008edf076a0e3c739835103d206ac0d683728a2f023c22f80211f55140e6cc80ef01da211448d899f00d5137e76e80b3060a2184177803709be37d431a8651001e004401885030c0e18043948ceb11d22112281c861006e194476e86330f3e3b7c1da8e6f0dd220e41a88e8b0e5a1d0c474871309df21140f4435186a2036226fc0370cb23b7405988610c66144c2918521084a039c48c89151f5a3ac40fa81f704ba09940fc8203043e09ec394872d06e600ac737883910561824332904689bb25347558f748553006c13385830552135e059807706233dd41888918880b0c4448c884686233eb451542a98036099c6cc807701e2346468b858305de0354813800501b1099e00d82e51a9e345c03b820105de18cc07882a91bea001401881511f8e08940998e7b08fa256c187831502120c4476f826701b10c4641d884f07b20e6a187c6330cc621647cb42e5861e15fc18842a98a260bbc15482010cb205447e3822501aa04cc49f8ea505623a7c4d8891d00fe184440584a10cf50aa66a78d171ea214842898f6105de18cc2478037087e1094089802b091622a406a804105621e9c18a891d052a15a431088fe822700dc21982010cb2209c77f40d582a23a3c7e3401b80ee03bc07885150036035408982a91bae123c17282bd09ae095448e82d30062101421844d792c6054474744059ec214942bb857906290b9600d848f006e03c403b80d502260aa428a83010cb2095448e8eb907420edc1da86e91e5613c42768807033a1de409842558f5e1cac2848543206a3c4a0dec2ef1f960c02089c01b01e20aa406a80d70e5603c43d7801b0a2a01dc2848543131e262c1f1896d1c5a3d6c4eb809d08ae17842478e0f09f5035e68b87370532299206ac01b01e21454059872f0576123c01b843301aa3b54132847b01ae1eac3d985e11c1e135c72b40d781e2006c24780370866035403b8613057602cc28a82ef01ce246448a8f671dc20f8c4db898913d638b42a2877f05ea044c01583b1101a220c43c801305a9035628a87af0a12)))) (q (q (ReplayFast.packedGroup 6 0xa3a188c4831a8a0ab415c897b0622116c30986f3136200a418b808b011e0caa18bc0af00462602043c4830122052c6528229010d0c4614883e901220b8e2de80e08573116c3098d4509061bcc11583e502a20c5c42182bd1362131c4e482b912c2022c0478091073a0f5419542ad8052000c091851f055a0f944b58310855b0cfc00786390a3e00a40118d451e6e0ab439e841f0b8a14441418336855b351419f800f1e6e147c014845b0006048c80480230a220a0c39688031e9d00a622d84f11a8a0fc422d84830de60b8c2a68df10a26169424b84530842392c01482ac88433ab431386130cae1cbc3a880b3084210ec134827b052226c47708e6901d6052c6cc42e388b60b8a2a6cd450c4e184c32b86051b3a1cbc4b243f187ca26c470e880108b6120c0a883f1098e13c607682ac898f184c32b8627062e1cac45e43f19a8a120c00181230de60a8c26f87d50f8e1c7441e86ab1b12379425e82b887cb08ac24186f30cae2f5c7b38f0f19461b041e2851f0c7203c405785c51ee90c461cc900885c700bc156c0f10006048c379809102960b8c24b857d0896056415642e38122000c09186f30b5a413c156ca8309c2408a147c7d520ad05b608b87030e96031a091c48305c6116c21986f302da048c32b861308b61bcc4344123851e048c70e428f85c6116c21986f302db26d44dc8487145a3474412412388b6184c37986570cee0c44278824f051e0b8c22d86130246001c0b684330de60fc4195809105590cae32b867703f204dc7a68e69067e09ec3a882928623200417180030246001c0b686f315ae36c4195854d1082222c6dd8db70d561f1a171c123000e10cc3798657098e120c0478091162e184c22d822905c60c4470e8677100207e411c820107d204dc734836f054619ac1f28d1c862310cc4da89b9090e28b418884128acb195c11481f31f4a07e409b806a898f120c003816d0de62c5c56b4311898614dc11d8db6855b08a454e428f848a13c20dfc1f91929048e21986f308b6048c4da89b9090e28b468e8ea309062092091c4830de6284c09184f103ba07541278b171c3a202c400845b02da10cc3798657037e0a3c68e896b12a63a944be84c70cae1844379867703f2024409b8e6906de0ab44b141bf8cae003419f8a3d0c4e3af44df41238cae184422d86f30cee07e470e880910162004735800702da2b5c6c68475012204dc1fb8b1f1cd20dbc69e8565051e048c68c844f123e11c44b38311037d15962888dae8a9b000c3ea88cf1b6228e40b78b1f06b2137a195c801000636c419583a70b7a224c1f48d3c874f000c3ea854c8657200400183350656201c69e8d150faa0e9c462455f8c22202c419416d8906022c21986f30452116c0b684c68aaf0544814454d8522233a2a5c58f06e1152622381e50201140e461800289e3193c39044ef89060ae226fc8f90ec9135e3ff807e87a7169c435878c879b0f3455b8ab9111e2af21e6c3cd1136224c57443cd95be224457143cb95ca226c57543b78bca000a188c5690ad60c6215cc22b010a3be435f41f7959e2b0427f84bb15a1061625d84a91582001c565417d80d6139c3b041058866008471688af0c2a3852076c02f067d034631987071c3101de00d81f701da27dc0a880d700ee345c6a78a651a32202c30880d10cb237dc100822503ea04cc526893f095a3a7c73f40ed820a1cb403b80b303ee006c078817d204e0014007826110c203b40c282b1054a36641f48971079d0a961408ce481db01dc32c80b3043e27e415c89d9129601dc068810503ee03c40be902704c2087c152822d0036218401885130e5a02cc07780ed1cce1d240f485030622001c32843118c6600dc36986530f9614244eb42b980ee034408282b901e105f6082872d00ee12140788077003607dc0688105016621840be82b101ce246415cc3e31d450aa610f865903e505f630880b3030a087c32c82a5079a05240be80e512323eb446f89b719e607cc03f808903f21284256893d06dd0a9632c86111c620fa440186fb1ce904160598077020a0ad418841058036218405980d103ee01dc32c81051b320fa415183b106d20db40fc88011bfa26c475284df03e60ac410f8184820b33cc49d8ea51dca26c41db40d183ee006c319807701de03b407880d101ae02cc1548105054a123c01b8e5b01461ba43048655043e10fc4fc802b026202741e5893b1dca3dd4073822d045e144c81381e916060034422806d05ea0ae21e5ca2b19e608b411784ee854b041415481f701a2035c059801b0e6218cc03b80ef01da0ac415a8ce316263b7c0c287c50a26196410f822d045e07a430f802d054a06bc0fc81f312763b940728149079a066c1f4819705ea123c27d82b988ae0572082c2a90036034439881f701ae18cc07780ed0e1e1c544ce810505620ad40c2822f0d920ae20c2c3cb030a0f4a082c4d7091e1c5438781f701a2035c059801b0c6601dc07780ed006e13c42728ed905ea0bec015813100e201b4107800d19d607a4364810489af07dc06880d70166006c03b80f1091e00dc27884e50cb23b64015813100e201b40fc800d03ea409c7df42b98c1a187c0f442a983ee034406b801b10c20ad426b40d180ee18440fb801b0c6603bc07680f10cb20344377870f0e2a383c4ce88030e860c1415c88610552) (q (ReplayFast.packedGroup 6 0x1974105870b0ace179404883c908ae01dc30a80230a221b3420d44c781be1974105870b0ace07840ee883b107e18cc3728e6d0486090426385df0c161d0c2a68091026e3d3419f454d88da1532263c0030b3e131c2f5848e81bf1974105870b0ace089406f82430482175404785e5107620fc3198e6d0c16000c2cf85e31d5220a4352460b8c16220c4428ab68c172b7c4438ab88bcb0904121870b0cba07840ee86090c160f341e586e10dba18bc56f8ad71422226424e8ae715a21f843c385e48c5f07840ee88971136283c5708ad50fc21e1c24f860d0d2e2b3a305c24303c2077400187b50e8614bc57386e11d6e2b6424f8ad28c132afc55c86e1156a12a424f8ab71566180e75b80028bab123c2ea45e58d2e18322efc8d70bbe354c4418d4c8bbf21fc43e8d4a8bab197438585d51bae396a2eac65d04161c2c2b380df048607840ee85d50e86000c2ad84fc8bab037c32e820b0e16159c12185d50f6a000c21e84fc8bab175442f865d0e16082c06f82410ace177c0a4815f021e041c1b4836f04f620042f285e9887a3c2a2f2c6150042142480d87571fe238522efc243048205445458b7f166e17a402680031732138c80d45d581be0904121865d04161c2c2b381e103ba1f8439587ad0baa177c2f2886b0b5e168403b85e91cca144403c8adc8bd32ed444d8bb88bcb159c3fd87ef0d4a0dac1b7845704f6366401085111e9e22446e445df8baa2aec5f88d531a7e012403c8b0f16fe06042d78d4d10d6223c3f78d588bab02341ed8aba81bf1974105870b0ace089406f85b5029e175424786e90dce17f431986a10f5a1fbc5a885dd8b5e21aa2eac3db029e08940f081dd0fc218cc37286e7182220ec3c7847d11f6204417782fb0eea39e206fc65d04161c2c2b3822503c2077404785c708fa174431986e50b5621642ee85d50f1e1e1c1e987430006396447e85df18e6305406f827c8bbf197438585bd07ea177c44d8893146a320c306869708ba31622efcc3f0976001c61945dd8f6a000c2ed824d07ea16f454f45db8bb630f444a8c3e8bb7226444b8c788bab2a8c640824d1882226c4488c7b190e264c00145d183c2077441f87e10f5a2a8c6408c89049a16ac620886b11221fbc64345c79bae1b9a2dac0a107ea094a2bac54d0dcd15be54080028acf186c5fa45579ab60904644454d800e13fa2a5cb77173e226c5d043cb8a96090c120824507962afa2a5cc7f154e09441268c8511363112297c1e103ba1d0c3da8aed048632221aac6a506aa01c2278c4d109c61ad2263c00307923aa423644938b5e16b4374447788da11d627f800709f511561128a9f095a12fc63080071899113e55884ad097e344c0038d08879f197418a87f50ff60e3c350421b8cc6375c37241eb844a310a0e5c94f0b5a16bc37640578052015c0188c3a83770034002806f02fe1d82091c151044a2d1a02bc123056206e4014901d03760b14165844f123223cc7d68cf3122a3ac4702827b01661cbc13282ef03d6072c0e881cd08be023c05282030436015c54981170a9611da0f5c1bb058a0ac40dc8029203a113c48c8fad19e602cc0f585cb1cb907ae15881b90052407428981bb058a0b2c32c844f123226dc48a8eb11dc227ac7d68cf3079e02cc397826505de381413d88df03a607440e68455012202a43f2807f08fa07ac42484750e4e1ba40b08a8888eb0a441b688011fee207a22ac0b30e5e09941778e0504f600a41f4836d100237f440f891100ed0f3e059872f04ca0bbc702827b005205240a583e9026e0f3c26c836d107637740fc88010f0a1bec2f78674889f02cc7bb41bb837200a480e8513056205440dd844f0cb2089422a891901d6000405788a908be023c03d4455844a19641f18fad11be4084748807f0406129c68e88a8889f06e4014901d080b144c202442180fe024403b41bb82a206e4014901d0a260ac40dd828f08fa125421084351d22113c47e80af05f9113e0a88e911f0e23f2210c61302a216d4020822502be2d0a0ddc1d303a237ca091c1b9056200a431b81d3039a15bc2be86650246407419f84930a261b9c0dd86ed0e4e10cc6ee845b02a2057c167841f0842113c229c22516891086014866508aa11d4454441f815e347448980ea824706e40148637024319942ba856f203a124c292879d0dd9021e17d8cb2805300a421a845b024207340e9872102461bcc0438d6083cf079c60643f1826e414a1dfc27b09bd0cde398860c86570a4c18d431788b6367a027c59f077e013a090c32b0052048c0438af308b610d418b40878242021a195c0870052048c379845b066e013c24b85a50656021c22d8337092e1bcc014804f0b4a0fc46e8852b1b850fc601486f30a6a14bc6df4337810e00a409186f308960cda1f2c45b066f10d46b0432b9af235fc2948d70862f08a46234311845611f435f8c85138e16ac74f84970aae15f422581510966057c5cb42b98b5a057c2be8496855b16ac438857b092d0a3e018863d085904fe21a8d1c810f00a409185970906054c01b80af02a204fa02fc3e9026e0672014c1230052054c15c8f0a805300a43098657055a189c02f83990e56382a02fc2ad057235142418003010e2f5c5f68b2505221f5440f805e810f0ab4014845b0c26351424186f312f626c47b283110122021c26482bb0b7a) (ReplayFast.packedGroup 6 0x21d40b183291a05082e2d785a10a9a2df20e6c3db07b2037c0e0c16302df16bc2d0819c82c721d443681358fde0dba024c841008a1bc402481350486090411f82451b522bac6018d57009a037c03841358092210402286f102de058c09a807101be08ac642824f1889058e42080450de2092c0b14135826a0114378884102de089c5e9804d154d05be12881638456321209ac0491082089c62e40df87b60f6409b4049844e210402280290de207740e68239190a13a427284d318fe07040248f0b05a60af460d40498a6a31c2022c0df0472037c4208227008a01240b781630dee07840e68c85026a1a446b98c8b112631fc2cf85a3041505be024835901be011437b8227108207840e683b717a6321462e813504a211546b9816f154d0ede024835901be011437b8841039a090c120824515d635cc6d48c0307b60f6402683c882c7078437b83b702c608cc1e58007038212f41e643b7876e08cc1e584ab079b37941228c7e876f0edc121824515d612846d443b7990a317412884a1154d070662a82451b11012606f8045038221b42bd849701be01240e0886d0fde0d64352857f02be082a1acc0df03c2077c0ee81cd0422091c11f84548383037c02282270b5e16ac0e0820b81be0d64022404981be011402485af0b56082c1acc24502a24112105c0490b56011406f8227038308e437b848318c50126022860301be1bdc43a886d0ad215ec3f780490382090c120823f079a11cc1db836f026e16f41ed8d4a8383037c02286f7044e30ac63c8c8305e616f444983f5187d012606f886d0fde1fdc2bd8569015621d402286030d56089c0f08695026a0914346845506de15cc02483db08e604da024cc3d18861834445878b1881011606f8719008a000c024820b0382168443685690bce158a0e0c04501be13c4024820b008a000c38c80df044e21040f081dd02e214bc3a187b50116301c6d5855702df01341ed83c88093037c11c8048823316843d1404985e6011406f822710821154123824d07fe173c0ca8d0703fe2f1443a8bd2808b1c6406f8227108212e41208247049a01141e58c7f17a632144478c8b00920bcc0ff81c11861012612083f506be05bc57f40458972093412382410e32037c11383cf07ea012423b804505f604645e6404990ea17442d7808d029e29e2022c4b9079e0fd406f86ab049a091c1208719044e11dc17d8d4f02322a7c263846908da01240228af882331aac6a785bb0aea1a94234846d023201161ac840914ca011468b411986e2346408c8afb111e2bf22bac6ab1a9e22ec281c00f067d11de6148c2b152e223c0b78c2f06be2bd21e7c4b9049a091c120871901be089c17983cf178a07fc23b44b981be210425c850307b20bcc6a883cf1a01140e25c871901be089c1058239187a0f6c2da44c784161c6406f822710821a942ea876710da16bc2d584fb048602840a78b4c8973037c25c84c70b8e21d42d7820b0e32037c2ba85028b8f12e4105871901be089c42085c68bab0f2c045871908e917462368354898f12e4105871901be089c42084c70b8f0f2c045823904a5131e25c820b0e32037c263857587b6158e11c85b4898f037c38c84b90416131c2d785028a9b05340ce4503844e08e42da814f1681131e11380ab10da159c3f7836f098e08e461f888f1885131e1ed889b112636642888dca8973037c11c8454838311b43fa81c100e1115617983d9044e21046228c1d079f3d8443a426783c207743da87431a99069e00185ed0ac617aa084cd2b000e34ca06fc70b0cba037c1ec82f3034e04241218241047e099c1db849319fe12e468143b785e60f640f081df079e0edc0018233088e10d47b08cfc879f12ac26084bd1a7a001c69743b79a9612fc2568d2d000e34ea133c2f307b219743048aaf0c163d8424982339d52000a084c1a701be0f6411281e103be07740e681090f220924123808f153104260d380df044a1c2c133810903fe023c547410985e608940848c2b152e130425c84ad08aa30842b78c228213089417283cf0afe15ac020810900d600ac45788050465099e0d380df05e60f64112870b049a2f1c60e81ff1ec20f3c2b583b6834f037c1ec8225034e093404f8243049207fc5e341a781be0bcc1ec822504ce090411f81a708da07fc02381ef02a220ec73d895b0735069e32e870b05e60f6435286a309262f7c0ff80710b26069c3f7848f0145124e35287f5062a15ac0d3426781be0bcc1ec82250e1619740f081df03ba07341338253153230740fc879105ca07bc7528955092630d402583451002201411144938e1630fc0f081dd0d3a1a6c6218f71111e222461e8c410fce000a133c0df05e6089438583ff048e124c0ff8bc5079e0424578811f04cd124e32e846d0d4601c42fe81950ae9037e385820b01be1534249846d013e131c35244938a9a037c32e820b0e1608942e384930d4a1a8c414838f0b560edc263c25306be01c21dbc09b049a16f41ed83b68927197438582250416159c2a685c7098e037c23784930116026c12685d10b7a0f6c622885f076f0edc61e449384a60fd40a785bd012229e454f84930a05153626380df0cba082c3858567044a07840ee82430482153400187b50e8617542f2809107923adc2848dce8bab159c3da846d0a120f241ed8d428a9b090c38584770486))) (q (ReplayFast.packedGroup 6 0x260a046c0450cb210cc1018f9d2041012e38a84fa80670894019804b009201140468111012e05bc08c809b1e9a04b437d8603030208041fa813504a6067436586c50b5e21ac0ca836f06e6043c0e0831910060a4a0e0cc67154a12ac63e41958b1e20bc3988195141a2a6454f860d11321d74551419583c2077c0c38c61094e3134223833e830f16dc19f412d88d604b44038201032904660228049009600cc0468111012e05bc0c3812d100e081408c8bd0830f0114024804b00660234088809702de1bec301820303032f2c5e78bcd04a212ac547416f830e05bc37d845f030105be38a80a109f604b40b78807040a2f420c3c09b00e106065e48c590406094403840978222023402580450cb2061c0c084570b22025c403819597a21fbc41a4097822e04dc6cc801f012d061e10081c083030444046803300962f2c5e48181178e09341278195151e128427d4181809201141ec80df08be04b638a85b4822302340228659025a0f64088811701be3664101801f03e624fc47a818682230604056812d07b2011432c82410486012c1f0820303e624ec09a821d02220c6468b801f11b108761ec836f0c26200432c820303e63a944d884630cf504d63fd8134830304b41ec80450cb20904121804b03023f1c157902105de080c06f807106de1fbc66f4181825a012404680450302080c06f8077009200cc12182410dba012c0388f4d043a077c0ee80ff0b5e0cfc125cd6910d5091e22b86130046105c20d84330a16000c27e421d833a1684119821c830304b41208243011a060449f88f5009201140ef81dd048e067400180ff00ed091e1ec811701be366400f818788c601620c0c12d07b20914120808d009616bc0c3886b0ff61fbc1b7818106b2226c4488bfe830f16bc0a48e7b12b604b41ec8049008a1b7436b8245048200cc0258859030e0bec15a8f84830f057c2b5810f020e0dbc1b4882f052504b602286590482090c025883b025a2f9c54881f300f239ec598895b0b5e057c1cd839d02160bec15e8d4f1ff904b602486dd0dae09141208243011a00cc025883b008a0804101813700e23d341f08457030e184c10e84fd033a10cc03b81490b5e008c20b896b1d4a1d6c5158ffd025a353a10ec4e30859061e3018162811b00cc025804507b6061c1218241048a02340ea8201043a069c0b1421d829e0f6c019804b0282073427e814316f62df42dd88950ab62dfa0eac14f02862cc2046c203011a2a420c3c3db0096012402281d5178e07ac38a82530406061a0f5c5bd034e30f20eac04b008a09340ea8203011a2a3a0eac045049e05ec1ff824d0066012c0a081cd09fa10f4022824f02f60934019804b07fe05040e680490b762f3463c8dd70ce21b9c63e8607069a0d7c23b83e105f622ea0e6cf8b00050506235814100e100ce0258049008a1b3c37082250066094c0e683f502f6123a0e6c049044a1b840258045100e08041798bd1178a1fbc41a856b062900ce11280490dc21b3c0258045030e080c1268045179e00cc37d83db0141061e04f809b02f71bec2de81a718f1012e112804a82331fbc658404b8096046411f824704960924024804503c2075461f8c3d145e176c37d888f1882310c3f7817b030e13ec2c78835105e0d4c1b18367183a302457b8c3905f6031406b4187892209b4435878682f718843ae41638df62ae469e84ab1a95012e08c823f048e01140b1804b0412201c0f5816f8fde2072025c23f048e092c124804503aa08741128c3f15321bec268804a82c7011432c8119047e091c12481f9107640841128e7b186e2a644ad807907362d041798209011a061a025cc350cde012c621836715ed055e68b8d1914c90466112811882430f641ed87ef06ce21ac2d7819c82330f641ed82470492055c3f78367023205bc435411987b2055c1a98119112e226c11f812118f630a43c7837718290486024885f0c660f640ab836706c60d4c3f78119112e011437d8209047e0924001858b105e1cc40b182fb14ca09cc0078121016d058e00187ef185a2a5c57a83d3009630946138c210a56138c60f41578232225c448889b07b608fc0f081dd18fa321c00187e70f1e30641bf818716a5046602283d90cb207e40bd82088093011432b86f1009207e408c83d90412089c0bd4119809208fc123824b008a1bc41138c3e8093012402286f10232058c0ab85af0b5608ac0e6824d049e215c5a741cd987e2d0461b825100f22a620abc1630232012402286f110ea21b42bf87ef044e0edc0e6837b1006055c127836b118230720abc157029a2d3a1bdc37b18850ede02286f108aa201c1bdc24f190507361fa836f178e0706101813682c70464024804500520f541ed83d9014207340e0837b02c507061ed83d50d5615c42d785a10b56169c0ce822b02d62264449815114f22d4c5a88b4b20761f1c2948c5e82d72a7c5a6807918c104660248243048205ac1ed83d9038205ac1ec83db008a01241218241048a04641bdc1171b32007c105435987b62f84600837b11262cd40c08bfa8417118c7e2416b808a01241218241048a0464378820317dd046637881cd1572082c1ac813702323554401816b10ea340c460836a82d716bc2d08b7d02d6352a08cc1190fde352c436816b0b5e2df21acc8071aaa1fbc2c98834841707345f78b0d0416) (q (ReplayFast.packedGroup 6 0x12c31986fb0cba018400c856f089611f40198495000e054403c8085097e0fb447e8ee5010e0ad405980e2810f18cc32e8e470c3a10d4076851f0e8d02160a88d8517121a242998d831a121a5c17d8e4680f311f400384950dc2054403384bf044a2d34299815f185215e417d856b010d019e1128c4c80c3012c00c847d00ce16ac0038151068201e437d888f097602144358a05044a0182042c1510afe1fbc0af8b8e80f3012c00c847d0896019c2d580070dc2021443580790a66057c2b58579044a313c61584bd05f6021e17983811dd501e60a886e100f102160a885ab0dc215fc0af8079844a2d3a033c2250032019c00384bb1136130444185bd159234c40c481511721018625d889b0982220c030808505de23f446f848712be02841ce40678b6e012c033821b190a20fc43c887f0c66320c64086e50b1e06343e34067809616dc00c80330db21b7c033883f00f216b4076833f0a3e14cc8168031011a084c15a8086811b353c7238747035a299203cc06710fe21e4443883f0b6e00cc0a88b7d17762ee43e983fd069a2dc41c5805d16cd019e02580190b7a00cc24a80071b12054425e8bbd15d614cc0c48d271aae0ddc67b805d836608c2025c0190896210437b84970b5616b40a88bbc803300cc03c804b00321bdc241822b0d5636c463185b7046e06d419f4019809601e403386fb0cba02343198859044a1b9c00c805d016e344c087878f021633541c48b9e821f298471e8e651b6622246da858f105a1a5c1ad860d1c8e327c3cb825719a9042e3198a610cba38f468987870f1e183466a869b0d2e0ddc6da8d3b100a0bac39d818915aa241417d8278816f1bec41d85b70982226c25d8151010a23f446f848712be0e7405080170e621f1c6718ffc81430ac415a80d31cf1017603c804b00ce023431982250df61974373801910be20ec02e40618982226c3ff808480bb0bbc0a883410a6638f45cf80ff111e391c34b8ba48033217c42c86330df6197441d8033095212b4252815101420bbc2998a1b150e2e2471e803d014a119c237806100ba03fc05b8047003103fe15a80b30e5a2f741cf40a182a2217c01980a1150e2ac417d8d4f129e0b2411840a190be00cc023901d008a0cfc3ce809b0f6a281445782b5148d026e0a886330cba00cc6918d81176a00f40af81430312042c6a682fb07b2391c30b8d76811b019c025807902a20af4046809b0b5e169c2a58b5f05ba0b4c0dc901c81370544435857f0fde057c5d2888f173d023615e81510df619742548dd70dce026c435857f02be023204dc2bd02a216bc046cb6316c9019e03c80671b6216dc0258033044a0544631809b1741019e0258079044a019c2db8c790dae375c0a88bb30b5e057c2bf856b0afa043c085886b08e234845358e3d05f61ed46a782790f1e3782033cdd7009600cc04686e700ce026e2d7815f0afe026a033c0a11bae01e4025808d0dce05440198bb3143a128c2558b8b1512110c22280a500ce03fc5dd86970c1a044415e8b6316cd04466a78797056a2d9a07fc8011126222c3508b7d177218741758045006207a2050c15100f2413c0508bb302be15ac2be84708143413c025808d02a202842b4856b0b1e21ac0af8bbb1006222c3e38bb88143413c6eb86e7009600cc238857b013721ac04bc047067d02360a882250cca1b5c32e8b4f0b5e057c2b58470809700cc02586e900f6375c72d8607046206cc147823b0f4220fc15e8cf680f71bec6eb8f3280f308cc30180498b3a0124025c8410dee120c6dd404980661ba480e8047806208c2022cdd7047610b2019c04b00660f6c04d807b0412037c7a68049008a11f42628076808b077c0ee80771bae407421680ff0aa100ce025807b0412012411280470066011403c824f048a09440f58c45153204dc41f808d1e9a025c61b84ab203a30f42ce8232812f15bc0c38c3c80f31bec04b8c3f1aae090c55c8091026e023403c856f1a96177c25e85b70ab634ba03cc6fb157234f40b180790466168c5be4097848205ec1fa407b844a011432c80470df6201c10086131499012e0228049009619641128203204224fc74f8c1100ed012e023808f008a117c00f8659044a01ea023c049091e012438a8033008a1ba4120823f00960f64100804680970114309804b00921c5401986e9047e090404b80450222011c1018119048e008c4b5897507c63a944ec8fc714560bbc09a82af0142144409b8369020604b209ac0ad12dd02860248033008a012c04b87150dd209040888119048e25ac75280a109c60abc09685bb04cd04b621e80a08233012c02280490e2a00cc3748241047e04440238203012e39741f0880d0546098468c411180920f6c03b803300921c5402580a109c6234c02286e90cb208fc1208097022224ec7e3902105de080c12380df07c60f841b7836913b20abc400827b0a221d5a088c487048d028602480330e2a1ba40258097006e13f40258003008a196411f824108ae184c011850b083625ac24383e31d4a26d44ec8fc71456408458582ef0406040c1b480a1026d040e13d8f7b0525028600181df0205025e38a824309aa1ba2025c04500960934124809f01420f6c10181d48097012c024848e811b0824038404b809200cc38a804503be0774374804b09f2090411f8003011a01c406f80470402) (ReplayFast.packedGroup 6 0xf43988047067e407402287b50f32333a023c0330032009c01e8dd70cba012441d80470dd901260a880330032009c01e865d1bae01243768a5f043e00d402580571ee1012e0198019004e00f46eb865d009205445ce86ed0e0a180430e804b0b4616a46d1843120c216dc018802f0fa607a2025c151173a14cc688823105f606cc4a7404982a21c146eb80330da2217c02586010c3a186c024879d086200bc11282c100af0bec07f404982a2012415a894f08a5012e32e8dd71ee20ad40258fd70c1a1e74521404b8f2e01261128c0e807b00a404a86b4804f0064019802700521c94420822b03a6185c318823718ba28c42d586ab0156183439c886c804f009c00c86cf007a20fc3d68dab0c9a1f8417082bd19a500f600c86d30d8e1b3c6eb8027000e11f4019803d00ae1c9c0f286470c9a391c15a82cd199e1c443da851e807b412c0438225188d009e23e80190066009c6eb86cf0d8e1b4c01e883f068200d201ec22518b900d63988a050c1a191c3934027803200cc0148725108208ac30d81d30c6208dc62e8a310b561aac05583368033006401a80270b7a16dc024803d14d2016c02584af097a29746c68ad100ba00a442083111b523a542d586ab015606dc71e405d892a05445cb818902be406469b857f0f8e221c4358da8809700f400c805b0092358422d804b0cba14ec111807905e6342a02dc0190092016c01a80270b6e16f43808d9680b700d4013803d009212dc2578ac5007a012401a8027003216f40a881832045012e0248035004e12dc420815109dd00f6003803d009200d401385bd0032116c6c684ab15a205440c18b96807b012401e865d090608ac11c800718c500f60248035004e16f400c8033007a001c6c68483044a12ac62c8ad102a22e5c0c4805b203100f60038035004e127425b804915ae00cc01e80a5009200d401385b70b7a006402582150d4617f40a88ba1031206ec732854f1be1012e0248035004e16f41ec81971a79012601a8027003212d444784bb095201246b280071b21012600c8035004e12d444d84bb0952042437d8019006a009c25a8895113612ec254804b0dee197426085bd06ba1a8c0c28189009205445c24049803200d401384b5112a12ec25486fb009217f437b865d0066001c373805b808e0112025c03302120ff417580499ac6001c6c740358032000c02485e30b1600d402586fb0dee1a9432e8223042a1a7c21a8509011e117430b8d5d0a722b32025c035000601242f1858b0b1a069c00c82250096066402d888d10f60174030808f00e20f240fc845b0c263cfa030c2250ad200cc5508ae715d608c41e98375036a10c202ec1a70006013c003805d011e2a843708aea80bb0f941e4405b9b4e2ba425084b31b72001c6c3404b8032069c01a819b033234dc55c808f009500d600180490bc615ac2b4803307b2016c11282f3062a30ac01a8d02809316842cf804880b71bdc37d865d00060064019822500b608c40e7863707fa01742f185a10b3e3cca02ec2f307b215a42b5858b062a088c4028d0480b70bcc37b86fb0cba000c02d859f0bc615a42b5858b062a088c4028c2e80b71bdc37d865d00061ba437385a106ea178a013c01900660174112802707b2016c03083fd039e08c4630849f18ad018669d849f1a69016e1ec8225006631e46a580358462073c1fe40278066006402e80b7004e085437d8316804f00cc00c805d016e00d400680271b3e1bec37b807b0d4a05c43f7901d008a20a42d3805b1b41009e22d8035001a0064019805d016e009c03882250d4a05c4414876700c21bdc24f84b10cba31846b58231007a19a40d9844719aa0af419f4061801a36c4241865d1bae40740228e5b0b4e378402dc7b520d500d601380330032017405b8761005600d422d81710a22370c24f8dac806b00cc00c805d016e00ac1128d9f18ae1bec37b807b0dae0d942888d94804f00cc00c805d016e04dc04880610152018c02d803303c6009c0378761006a026401e80df0806019c69d40b7811e01840528035007a019c6c58db1096235aa033c4830a59018656f8ad5093e2b3a02ec05d05e602da02ec06700c2017437d8019042a0f24352807107b602441af8ab6816f019c030805d0dee1bec00c844f016e08541aa40b7844a197423e8019092607e40f7893f1d4a3a7c4aa83c500f2088c72a80a1850e01da03cc2e50fea0c542b5882d115d019e02e86f7000e01e425880a11b0a1b8403340a18066221443e88771a5a36046c182eb08060ff40c4834d17120e346844079800e018402e86fb0dee197423e8033011a00646af84351bae12540a88b950b0e14cc816815f028606240bf86a31a1a04340dd8d350ec218041bb833f11c61adc0154061803200cc047845d159e02940e881e3007a357c21a80ed057a0b4c666405d80660174115823518f1017601989ff0dc2379411881b3014233ba025c45b0791006600c856f0096018403c805d0dc227fa02ec07900c200642b78de513fe01e400c856f00c20284677803300b902861c8838b176634842d6853280f3018402580190ade00cc03c883f01421b8411881b3057a33d2050c07900961bec01980190ade01840468225107e31fc2d5886b0fee1fbc1368c7d0c36185c4488889187a31ec17587e0811b06841128231146502160d0823080f3))))) (q (q (q (ReplayFast.packedGroup 6 0xc1408b8e3a806b0e7415a8d4f006a004c7fe4047803211b41ed83d9079100d61cd82fb05e6353c10a8ffd001201ba013c61b0e62324a00cc0190066009c24c8047009211f41a080350e4e1c947b8904b140900d600c8049004e112c02580470c7200cc24c81d303ca193402786c71c8e0ad416680350a3e1c42027c0190092009c225804b02a200cc420822b057208dc5aa404b9e721b3a01ac047009211f41a080270ade054431c8019006616dc5b28cf105721ed43638034809301240198019007a011c31c804b0c0e1ca46a786ed090a08c438281b5051e019c19f404b8066006401e80470c72009c24c804b08523f5c32787270cb9012e1128033003200f40238639004e1264289851f0a4616dc119808d0c1a1974364872718c2193c01b8c4d015e129c4d340498066006401e804702a218e4013849910761b1472382b5044a0bec1cf80ff12ba1cc47728fd70a26211a023c83f003200cc0138499044a011c0148725090600f41568239019e1a04318864d07261eb464440479bae089400c8033004e12640a882bd008e180c36286d10d9e012459e8b4d168e285c16784ab094618341c9826f1cfa2d0c59f88fd05e6121c4404047857a05446eb8225107e006401980270932012c023847d000e125436386d30682315463f8b551836183425e85bd02be14cc1678aa70afe15ac0838c31072609ac0c482f306da20bc348404b82a220fc001823300b614542ce8bb0808f375c112883f003200cc02386ed18d231fc32e84a30e4e193c62a4047857a20fc0138019006608c45b181d3036a33d439380450d2233e44458cfa804f00640198027008e0254003804b0da2013c001805d107e0af45b18cf5093a335a02ec04f0066025c025404f8032011c327804f204e00bc223404f809e00cc00c8047012a009c22d804b010a28143da81510b6e001c219823b00ba2ed46d98dd30942148c57085330135019e11881d1088d017602d81510032193c5d184a10a722a2a02dc5a30bc615ac0af404f80660064023809500961b4410f8007004e20fc3d9815108c2279c11d88df1b7a128403f404b80660064013845b008e025432e8dd7000e1bb402785b70096016c046805d10d6169c2d781510a2a2eb202ec7b30fee183430d87df0a121b5202dc5a10bc615a4435404b809e00cc00c8047012a375c013845b0cba001c376885f02a2012c2f1856b02be08945a48a170a122812025c5b70066006404a865d0dda0234502804b0f6a217c32e8533044a31ec61480bf0f0e0bec0e5404f8066006402380951bae009c22d865d000e1bb4219800302a2117402581430b5e057c2998049020e0434033876100da1a3c10a858703123dc41ec82f5093a3402025c22502a2048c24e8b4c809316bc125404780660064013845b009e20fc023804b0e4a08ac15681d30c9a08dc6448c550f6612bc024404b804e116c027804708fa0d0400c802708b6013c02386d30d9e125441f815100961174020822502be2d52025c04f1bae0064013845b009620fc023805d1be2197430681510e52144c23e805b08ba06c4454405d8da61b3c23e8005001a00bc22e81510b0e0894037876116aa13840bf4047803200cc01e8dd7008d013e02580330032009c22d8639009e00f42148f471ee2144c02e404f88fa054400c802708b611742c3804f095e10d400180ed067e0014006806f0ec213840c8817f01be2dea027c47d02a20064013845b08ba161c033804f067e003403c806f0ec216f40c8817f01be2dca027c47d02a20064013845b0b0e0d0402585b700f237d42d2804f171240b42cc815e809f013c2f1865d0b161a9a03cc00d005e01bc3b084e1032605fc5c44067800a00ac19f80af0b6e409c28580618a7e19f4072404b80660064013845b0bfa191c30d872508ba08940258061000a00ac19f842d0a2210d43698c4a80c3012c0a880270066006422d845d0c361a3c2fe8061085a00dc785800d005e14442db843500de2e1c6b780a903150186025815100660064013845b08ba089432387250c361a2c23e84950d9e1b4c82580871686314c0af88050391012e0198019004e116c11286470e4a17f441f80470d9e1b4c62a84af086a01260018c7e808f10a401b851302a2016a013c0190066009c01e8dd7008e1c9c0e981e50c9e10a401b851302a2079c001851f057a0b4c20f8cc709463332023c0330032009c01e8dd7009610a401b851302a2016c7a38049008e20ec043805d856a1cb480b405b815e20fc15e80eb122a3b8475889eb01021dfc3d688ae809700cc00c8027007a19746eb8433008e012c02e8f51072618343d6873f00b620fc6d58d8f0da221ac62d85af00fa2e6202ec04b0866011c41f80330032009c01e865d1bae0adc02e8151059e334c5218b5d0c1a16bc399886a80bb1eb402e404b8866011c30d87ad0096017615b805b059e333a02dc7df0ab5012e30d87ad0032180441f8033004e00f4382804b008a1f8400782e105ce09d2025cdab0da2089462d404780660064013803d0e0a375c024883b008e180430e861b0096016c289851f0b6e1ed4528405b88623b7c01782c0809718046eb82b501661cb417d8e51047a252c28983e30862418476f8f5b0062359a023c0330032009c01e8dd70cba012441d86ed1ee2011c042860c808f0ad40198019004e) (ReplayFast.packedGroup 6 0x198c29340a5808e006c4d682fb006a020473d895b044a01dc1ed814f056a0e5204dc61108ae1a147ad409984c226b204bc593197902560158e5d02fa00da046c6590402408203dc009038d019e03d801b08fa00d40a88067010f3a4447d8e7b01033f1c51582ef1a9e055a03dc151015e11f41fd406788fa00d40a88061840204ca023c01b006a006432b86f100c208ac7b489c717ae3a7c033808108fa3764043851f006a01841158f6900ce006c02386570de22f5c040847d0032271c74f8dd9000e01ec043c61302a23e84632834e8103019c030803504563da44e08ee50036011c00c80330bd201e40a880af01c603948138597006200bc6d2843f052d01ee001900880f302c40a882b501c5019e11380350c2601847b48fff137e26b473d8a2a80c3006c0238067006a1bc400c803300f211f40308031046e020438f843f0b2e01ea040c151045621045a78c850b5e22d40af407b806601840188237001e01e423e81510456011c01a801900f600dc05780e505fe246203dc6f1087e109438f8c7480c301e423e801b02a208ac02380670c4617bc01a86f1003200cc8138df1085a148c219843f0e3e01f403080b301ae08e42998b4e80c317bc00d804700ce054403c90270c4611f42168433006600d400c843f0e3e08ac072891911be26dc03085850bde006c023806702a201e4813862308fa10b4219807d00f608ac2fb80350de2195c00c84111e0e19dc49081f91cba160c4d683e10b290186072891911be0f8c209806108ae16c478384fa80fb008c057850b194e039203dc02b1c7202bc648896a80f3054411580350de2210403c86be80cf006400187c7087a147c2ae4047806a195c0238067137e251c1008f9080cf00d402480350de22104033847d139d011e01a865700f6011c0fc8f91044e0c72023c07b006a01f4024847d006a200c3788841003600644df8bd7128e28044598457008e227c3da85e880fb01ec42080350032294c4e389bf1d3e251c6ec88b308ae01c4748814d026d01ee01a86f11082019c23e8151139e01e667689c680cf17dc01a8657003600642f4850913ae019c4ec81f9136e3e42033c03510061bc442083f30f6a275c22b896d008e280c44f404984563da2023c01907b6037c78c401b806a006402483d507b60f6406f809d00361bc4033804700f2184c28887ad0e56200c3a6833113a501e632b86270c26089c7db89c1137e22e473d89470e5e07c414981f908b239a2023c01b0c4e012401a837906ee011c4e0899501ee09dc00d862700920ddc01a8379008e27044ca80f7137e39ec177801907b602741ec82fb0e6e0a4c53280130ac9019e01a801b0de2189c02483d91f6e27044df89951cf63f1c177837705f6055c06b872901b5006e02483db003601241ec807901be0f54033880100f60bbc17d8a6e80f7012400c803507b60f6406f80790916027403d807d004602bc0aa896280cf00d4033807b81622292033c019006a01241ea83db07b2037c03c807b0cb2122c04e883f052601f4184806706e607e4040819d0006173c230886b13ce2f0c7d6838303e1020600c803500920f541ed83d901be01e403d807900920f6414987370102003c13a82df03720b4a040c04901be00641ed809d07b2122c03c807d060e0af401a808102bd019e02483d901be00641ed809d091601e403e830706120a4c39b83d5006a20ac1a980711e9a0f8413a808d033a019c043408d800611843a28962810f0af416f82d303a218dc0d980c11d9e17fc0408d490aa616ca040c4911c6e035203ec3d905261cdc1ed83d5107e00641b48a6506da003c05d80bd102e20ac2c084910b9e38dc0ce81210b52347a03dc659013a0bbc17d82770e6e0a4c1b48a6503f2004c03686130046115c33d8135137501e6024883f006a00643d6872b1006184403d851100f21d341bb89d313be118406d877f0c46144c21e84ea80f701241ed801a80f300d440186110e561eb4288874d13a63a947e34049857a012441f846113d625840a885c880cf1fbc2ee404f80061572024c83f006a006421e81510092123c33982bd006e144c2e480af05fa2572024c83f0456011c4e48961057a0e72023c6271ed100d60238035107e0064236822500920bbc17d82f3042a013c0ab805b057a3f9c7bf405b88da02741e4404f907e006430386010e6e1a8c35387ad0dde1c244008fb7140e227a024c035057a0122025cf0912bd01260238035107e08941cb895f1f5a190c00c8047006a20fc112839712be3eb423680490bf23eea023c01907b60274023404980321c2432e895d12be26547d68fbb03de17d40fc80db0c361a8a01ac019044a00d4045809d07b6053c025804f02860ad45a08b5b03660122027c04b003200d404e814f07b6022c112803300fe23f4027823504621c240d9814316fa016c73c805d8046236a02dc14f00fe3c3c49183db05de135c4418178809f053c0a18b408097006401a809d00663f42024c019006608c417d84d710762104319865d0e121b9201ac22502a2006402487090cba18cc023846d0066123c72d86e709f213ec41d8085087a16c401a8a050f6a1d6c2aa8a0111410126023801908da2104115804908fa00d47e98088809300641158841008e11b401986b5087a10fc220803512ba257c4858fad0cb6190c0e18a6305de)) (q (ReplayFast.packedGroup 6 0x11b4351404b844a0bcc0258e10823b012c1cf4111822225aa082c43d0e561ebc30a8f8d1c2902de37787090cb2157a019c1ff0065012639b87d50f7100d630786150e6e0a647fc4033844a0bcc0f7401b8e6e0a640ad4019809202dc68b8033023a00d46a7806502a20064420822b00360bbc0ab827907b20ff4164823716823f8c622401b803208ac4208151023a02dc3218e7b12b60e6c1cf83d90b05006602480b7003600642478037020a25ac787801b016e0894090cf9300ed047615e811d107e006c01080b7009200640a8822b023622b423e8037087a11844f389eb07c62584722839d073e34646cc83d505de0db41b480d7065e385208ec0b70092006c00c848f006e10f40828fdf08c1046e0a8822b1d91042e71d80ff838a24fa05bc10b009202dc457801b01fe02bc00f900a819b0a1c2888f270199046680e8dd70a2610b4219807d087903fe08580490cda02de07f801b003e006408c801902a2006c3ba88fb1d2211f405b4119886610f4087c615010903fe057810b003203fc4f389e907c6265c7558119021e0c7c66240ff857a1cac41f80191c4a10f407f41198866034a088cea51c41043e0a882bd01d6144c339410d80b209f4478410b80361964057822513f1042632b8f9081ff006441f87ad057a1dfc3be85130c4e19ca06dc48f0bd102fe3008a64817b184400f8511017d0126084810b009240fc00d404985f60064384865d0216012405e82711d6227ac4ad80ff056e036c3118151091e3e1207fc0190e12042c319848f1e6608940a8883b01fd042e02480b3056a042408582fb04ca252c7588fad12b60064384865d1bae123c0838e5b043e20ec1cb83d903de07e42b3410b856a02cc0248c77003504260248be50385033e30980ce820f375c24786e682071cc43e38ce281ef1c2429d40df9eaa1d4a05ec0491ca502c6058830c80f310f42ae407582a203fa033c61d005a06ba024c01b003217cc2fb87290e5e1cb4024861b00ce206405e896b01be008403a841b08ae01e411140df81be10cc02485f70bf21974113884103860a244e4831f0d85037e05e896b00921cb403388190c361cbc39485f30036008403a8418817b019c024872d0bf2006475280bd0cba1c242b381f901bd02f675281c280eb397c03a876880f31c244208f048093019c05e80790091037e17d81f480f3006c2fb8f9f0036118c396872f0bf217cc00c80df0cf619dc444888f019e25ac4a98f671316123c03c8eff0a16151a03cc0790781033e2318021019d037e2318021136a121c067c41b1c5a142c1e040498036118c05e85f701be26c45eb8049019d037e397872d0f8e000c2fc85f30cf619dc444888f112235345fe834b06ae348c12c8caa819f1cbc39687c70e52338c00d80211bbd02f6101801a806b15fc01a406785e2006c0ff8067020e2552033c3d901be033c05e8066819f006c0ff863f1e76040a033c0df003607fc178851907b2019c00c80f7019e25ac083cea5119503de00c843d00360f6403380f7006e11f40d840f781be006c0ff82f10a320f6403380190bf21cbc730893b1d4a121c4d880f702063acc067833e8207118c58540cf87821c2406740f787b202f642080bc81bf006c0ff82f1074a24ec7ed8e82819f008430d865d03fe105c22b869f10020d14061c11d00ed019e0ff806712aa3a947b98e610bf23a4a060c021017f118c20d40bd844e0ad417d8de9038502ee39887c9053901d63e3850b0545019e08f8ffa806b15c40af807500ce21040a8801b0032123c331883b0bea188c2bd8569006a396c23184790dde02ec5c2864b0b7e21e45ca40bb886602de80d85e880cf054400d8019017a17bc0a8801b0e7215ec2bb85690ae208ac033847d016d019e115801b004205442b88019006617a480d8433087e1104042806701660c1443a823516a9019e00d88d900cd0216057850b099d01d631c81510ae2057c39c857b0ad2006c00c803300ea20ec4208663091e1bb401a85e91cb60214231847920361c3c276860d172a21e443f888717362e645ba875d05d61d0a03ac63902a215c40af801b003200cc05e822b017611f411a8f9f0bd201d432f8e3d0a122d2205ec57b0ad22164247803508c611e45ce40bb8456054400d87390af615dc2b48571016f022447e88fb11be1dac4af827d0eea02b477583d91ff902ae73d8e2080cf24ec023c1c31c6500d6319870910b23cca00dc047003602c417d8067006902963198663119a0c3a00dc047006a006c17780af00cf3f1c0bb893e8037011c01a86590032019c30980b70036353c05280470a220a4c0558272816f008c0578225026a05dc2e588d912ea24fc48688fd083640843818f071fd902ae00c8067008e02bc05280350cb20ac4011822502ee172c46c893f123223f48108b6f1e0e07e447240678036353c53282790562006402380a5052614440578067003600d42f481031db63dd2052c04700ce00d400c83d9100e023410082f30cb224ec752848712aa26c41a183450186031408d809d0c26106433a867b08660c2a023c067008e006c01a8033005600dc05283d9100e0bcc1008077007e100405588310e62025c1728bdf0432075c0d481ab02023d7a04bc8311a2e035c14c809701b102ae10082f30c6634145f982e50432353c68b81a90356053413a8e471702) (q (ReplayFast.packedGroup 6 0x224041808b02960f22043c04b0032218401486f11076021c088808b013a047409385e908fa1aa2093c14b0de220ec2dd812701f60722093c80707be228c4958178823b012c00c8861005202740a5814510c60034020833f204e08a40ac85bb11d62ccc10081c28223021c309804b00322184014886310b601c4088806f001a010c19f8df50a42403c52d4111822e012c00c886310b62184002802b067e37d481380af1c763e84290890d1ece0f8c5938e390272049c21985810912054a043c1f90096006443082290c26012c00c8861010e299c4d880ab9d4a3252043c6130096006443086f10cae00a40e18c95127e293474f817710063c1c1518e5d00f62032025c1cf009600dc23e80ab109e214442981110326125c043846c822300dc088811d0ee205340218496823b00dc23e82f302a206e2088c03708fa021e0a8807580c2021a025c1cf0156213c4288853000e012c02681a10f8600a448e80d70f3a0b2402b85e900ca00a403a81d90052001c11581510a6604044fa85e1013a2d2c5a8853102d501d62208065005637d4080800d0221015e032891d0532207c51f80490c3200fc08089fb02c5012e0e7884f10a620ec025822b00ae353c0ab858302a20bbc08e404b909e214c41d804b05e2089c03a404b839e37dc0254111826205f2025c84f1076214c428884b039e02ac025802900ca001c219843d088208ac080809d0bc204c42848151101604440ce853302be346c2b58836822320ec1ea88b7073613ec4ae8457090e3d6a025c00705e6054402581b90906178478040ab839e213c429883b03a6075c0f280ab086618540108509022102ae429884f039e075c0a8822b006e11f404480ab11f507960a8822b0c2a079401b847d011223f446f876b12be345c6a786b31ff9079621988a708790446088841883c736641b640479cf6011a0ebc1d3109e214c41d805703ad07864b58ea5008d015e115815100ad075e0e7884f10a620ec68b8d190b060ba4023822705de39ec4ad89e483a7073c429804d03420a6448e80d70f3a24940028df483a3241c06541cf909e214c41d8639039e0cfc28f87cd0b8a08ac0ea81d102a208ac28f833f000602bc7ba81d31232245477283e312122574011839d073e031c190855d0526220421e41cf8c72213c429883b039e37d4115802f03a207546a781e10562075a0f0c0af1eea245448480230a16032a0eac0af03420ad426e891083a7003c0a880af1b4a3dd448a8ee51d6225741cf82ef05d224440d041d1801e0544057827b1b4a3dd4772895d073e0bbc17482830341073e2898853015e409448a890912320f8c0a881d1039e10cc03e80d30c2601320e8c85308fa001c0ea81d30a26074405789071ece40920e9c50b015e18e40118df502a200bc0e980cb120e3d9c07182b1056a353c0ebc2ed0f49074e0a880af04f6074a0e8c853039e11f40e881d58006147c7e141d182a202bc011850b019609ec0e88df503a736944e541d182a202bc19941cf815e18e40118429085a3c2c3ca879d001e004428580cb04f61bfc0d08274839715543e041c99cba00ac3b041c79d361c443a083ba838b0a0c1638872838702b40598f36838307cc49f8e9f0f7d027e72e800301da147c19f803101ea027c7a68209041e07a43e8855c813f03c419f8031001e147c0768edd0e5a00dc23e80030aba022c07a86150f561f343e88803101a09ec150874f03d2276404f8f1b05c506ee07881bb086600dc23e80b782960a04059872d05ea098c0dc894b1f5a237c4db8cf30fca022405b865d197506ee219803708fa37dc078814b0372338431988610aa63a6a0dcc229053506de219803708fa06cc76e81ff004203c40dac7590a3633620d9c03708fa1dac47e8e62835b04042f041a1809a10140d08639003237d42b68031042506ae1018efe83370adc397819a83430adc397804d0032068401488430c4e06a40cdc19b0f0906a6289851500061f5403c41a18166013430982fb13860b3c15b872f047a00643bb85150ee61f5467c8cb502a221542998b68833310344f34191891e1b8a026c019103601344a58199035206ac0c8872f056e06820d5c2fb0353066400c89848333066402689e700321eac3ea87c310860af428a877e83430efc12f41998032206c30d88af05f601344a580b3056a3f3c12e87310f8609ec3b1418d8e6e0a643b4404d8032206c30d804d0faa26f47d682fb0c860bec00c8fad1036186c2288dc6809b3eb400c881b0c3601346e388af03f20bec465412d85de38d2026c1a1031a145415e88df132e3eb41f180190cb6089c662831f086605447dd8c95090601fc17981f9029a04b4026850b033106360d087370319068600c881b0c3626cc313872f0a2a26ac0cdd04d13c106660108414832300640c841978d861af441d8eae832b207c2f08a3907ee1bbc35c88c883271194014846683231f0c3988972831b00643e189728317384c27f40df8e56037a0c4c80109bd061e30d840a830b189c35e86c30dde20f40c1c5e108e906064b58ea50119048e32e812280a7015402981f9022e0da20bfc81f09bd037e06f877c82f70bbc1b7416f9c5e1c1c462416387ee170a0a7c2031d4d053671782151f69050e28687af0a86263c1f180d28267087c0f7412d80321cdc14c80d70e2e0bbc146865c8247) (ReplayFast.packedGroup 6 0x147c31c8d4f024e01e400c87cc843b109c2128152843711f424184f28433006410f822b01a1019e14a80668427239c4ee875284231bbc1898e12809f18543a787550f5614240274119891e0462052c7390149081e010810c82db05b472e41ef80320eca0f5c2f50709079e0088e7083cb1c3414c41e38cb63e620efc3491cb90206046808083b308a482441d7850e400a0e9c6271e9507467bc8e5c839f1c0c72e41cd8a2a3cb20e4c0111d7d06466eb819082471c2409141bb903e0e9a0dbc2a3076106be0d08298834b18b428b400b8006002a0bcc229197505860b0801082d727b40d040d18cba03420b2c48302c9058e00886ea828b3ab42c1413d85ea37da09cc19f108904be6a7831a824f004474d410b80223b7a05dc011162502ae00887a080f300443cf406f80221c42025cce1115e0a2c7b886170e8500f630a884c804f09ec057811f003e04547fa401180960064430801100f2007c0578027023e00f40ff827b018e02ac483403d802201e4013811f007a042c008802703fe012c00c88610cb601bc3988e6103ea0b1c1778272804f00f403c80af00de0044025801910c2049c30d8819017604bc013878d0f8a37d4002802f006208440d781e907ce0dac33580f9127d04be13d80ad803e142c0564127802201e400f803d00de1cc402580190a16118c309841b12d625d47528e07037a0caa092c2d5134101e6008806f0042012c00c8eb90166218408a88d9136223f449d80790546038c09482291f25038e40c84630c263d9203cc011009600644d08860807b01bc008804b0032218441d80030a3e1f1c07d80790dee00f2037c0110096006407180b300de007c0e28511015b04540e8406f80de038c0598011009600640d981b7087a18542cd406f809601bc008801910c220ec37b808f015901be02587b501c61cb40378011003221842848125120e25ac4e98127004218543b58e150ea61d3447e893b063e09ec40087591c2e04a633583e903c5049e008804b0032007c0e28fcc824b0044071811d8166045601088d081c70044025801901c6012c00c8861022a1bdc0088d4f1c663b744fb805f045224ec49f8ea503fe20146fb83bd04f6121c1dc89550686226c01081450c2a385400181bb18990456008804b0032218441d81151c663b7402f822912760a240ff880504f60ee44e483870d7e17bc2fb80fb0a121d5208ac01100960064071c861003e02bc071833f001e402c79b40e3815e012c00c81c50022007c7938fcc80df0044025801910c21bc430888030cae08a47dc405f9a9e0b1c68b8274807b023c354401180960064430805f005201bc08a86810d221a5431c811d02a600f432781df048a0944223833f01f608a407180111e9a319c0488e3d100a04da08ec04b0032218402f806f0326218c24b4115809601bc02f801910c2064c431849700be012c00c88610906012c00c886100be01bc30186f7107636c42db85bd045225240b140e380960064430805f0dee20ec056c4830d51017e037804b00322184056805f09ce13540a940ad89a613940a9405f80960064430805f0452038a02fc04b0032017c430806f08da11ac0c9886310b602b4704824700461902071c06f08da017c2f4811d00960064430846b122e064c431885b022a038c6fa41158032054c3788114823b012c00c886100de115c39487310a120fca071c04b00322184037846d0de211ac48b819310c6216c3c685210b0201040718807106a378c6e585371bd5045600684250a0a16040718807106a29c2071c019060604a409785bb022a0f1c63c40878046031a02fc47d00960064430806f08da245c22b883b00be1bc44e3812480bf184c41d8e9f04521bc400c86bf011226fc0a4814b128e2c04403805e80df012c00c8861107608a409381390c8624fc74f81631e0e04f423a804b0032021c43081390c8624fc41d82290cb60474093816301f23a7c7838ea512aa24ec1dc8ee51fb618e407186ef0d7617dc0378df5204e1e543c681450166098c593827b050204c430d80710d261d8a037c02b001a0044037806d03f21a0c08b81310ab238f209ec04b0032218409c8643127e20ec114812702c603e40158e9f1e0e05ac006806d026204f40e6416b8096006443081390c8624fc41d8229023a049c0b180f900563a7c783893b07723b94071886310b637d481387950a4205140598b2702621764036804319cd058e37b84830d7d051600c80f91d72345c40287b50a121854207827b0ead04e608e804b0032038c17782f51a9e0b1c73c8273015e09ec2e580230a161fe2093c11d00960064430865b0452038c4e089bf121639ec32181f305de0bd419482c71c7639e208ec04b0032218411480e3023a190c17782f51a9e0b1c2818278823b000c025801910c220ec49f82891d3e272407d80830d7e022c37786f7087a13fa07dc47d090617a2071c087042a012c00c88610452038c23e84830bd2016c0e1814b022223f4783807101f63972088cee511b20394217807281c7012c00c8087042a2184114865b1076044437786f70dea1be4352817100b6200408e86c30bde17dc31481c30296022447e88fb1dca0ee446c8e7b003a32540d28207128623843db80e305ae1d3a08ec04b0032218411489c71d3e052c0444111809600640438861045220ec35f89c71d3e)))) (q (q (ReplayFast.packedGroup 6 0x1bec0dd40bd8cee39a40fc84d9052502b6011805900c602bc468896b053e03e44dc893f08b6184c32c8029040203045908b0b0cee0aa439b88011bba1bbc1c78fae80c702b4031872b00a201640578c9b121a276401186150a22234446c896b11fa375c069841b0966126c04187e5043e09443d687530e9a0a1c0b6821507d2075a056c0630e56189c056406380a2016400480af004603e42e588d9129a271c48c88fd00c622bc15d872f199609946528215103204dc1f4817a80c7189c24182290cb61c8c3f287d51036018a028c05100b2007c057861508ba144408a843680a3016404780c5017a016402888190cda10cc047801f015e0474476845d01f2166c3b7894d07d2371205ec059011e02f4062c45f003e02bc7d540bd80b202f46eb88af05761cbc06284290a260aba062c8af08fa023c00f80af08ba09f407c900111e225345f440bd80b2023c00f900480b30164062810d017a00240018673091e144c0878659021e184405780f90b9626e448c8ba903960274762410f88da3c92086c009087902f606280590012123c086801f015e190405e410d803e000c05785110e12185408a851d09e9031631380590e5602b632d861501f224d202cc009004602bc21e80c50ce6375c2478513085a003c02c8c0b1f450166004843d018a19cc289848f00b202b43098023000602bc32c88d1040223644c389b1127624541548ba91e5602744038ec4818b002421e815308fa02b432b86270c26008c05780c5021e0a4c7d18737060209cc1588135130e272448a8ca50219043e3978e0704d1031619280ac8183008c80640ad8012016401180af11b223f44e0846d000610f40568709091e13d2056c46d0c4e196c18f822904223c1c23a407d8c26030202cc00900fa118c21e80ad1bae123c216800f0c2601647d18203003e02bc10381151f1225ac06280c080b3007c08f820500b223b447b8ea513760aa412588071e5502b6004843d00fa118c057815308fa3f04056829707d204344e089c7137e23d44a3801f0ed6038c14982471f620daa086c6570c4e2fb43ea8194815b118c00f80af023e0814086407d815a02bc2e5891900fa096c457407d801210f407c89c7003e02bc03e40ad801203e44e3801f015e144c12f867300fb0c7c313865b0452402c10886c3107a06ea031ce31032d014604780508013018c00484350046043a031c063001202bc0118641027d018e28a80af031e0aec0314051803e02bc08f805080c7002421a80ac801314540318433023200240a8804d0c2601f208cc063086614540a140ad8a2a02bc28580230b9624344c780cb0a8609ec3d587b3030d018e0318069857a02bc1474063815a1454057829d00121cac3d786110a1a0464119830102ce0ac407389151ece3b844b6898913d61d4c4eb874d0a823a1413d82911baa379c2d8862706d6018c034848f09ed059e14e80090232184411983010a1a1ebc3958023042609ec0b38273001e181432c824d053508ce3d782bb0465046628686110f5e1cac14380230425002614e80ad0a2a02bc28580230c260ab415b873705260c047d18273001e002400982b101ce325c48c811707c63eb420d845700f61d8404e81f90296325408c42b78a2a0abe05782bb031f063c07342ad853a0a86011850b015e1964468820101f2241c49f8e3b0d5a032a14ec0ad0a2a02bc236850b0046172c48689191c76032c5d480e7022e09ec02d809d05620aec143807b0e6e09d214dc48f0859084e057821301950a5e18082bb0e5e23a2133c65b1c2638bc2f0826681ff007c057811f0fd203fc06440ad815e02b415e828f9eea063e2e58918815b142c00f8515015e1dd446880ad122a241c4e9827b1752039c71d82b10576045c08f830107d209cc1b687290e6e20043d7818e851b11f47f9428b811e10d413cc02108c61fb4716427783fe3f62138c7af10dd09be01081ff05ea015447688f11d4a121c1d281da828f0a8c398814684db398417a8500805b410c01681e884d740dc29e42678c4e3c8c467883b0f563bf2130c5130562042a119c50d0466244212fc5150879096601b847d091e08a432d83ea84a7069c03b42518cba1c1c16d424f8c2a1cac45c893b0bf6279c4ec87af0a123e3c3a9874d1d5a0cec51d424d8a121cac3d785150c4e0cc409d88b9126a274c4f0893b01f21d4c3a68781192a0cec75641fd8c4e14540e98ead1ea5074e30986570c4e093430981d3202224e207ec72f03fa03f20e9c175005214540e98e310bc204c404e824f0339074e28a814b01d105d630986570c4e00840e98205104e094447689b114ce33640ba42519d4a10ec0de80d683a7118c01086130c4e074c284841b12d6277c7568f8e83a7118c01086130cae189c76382a30e5e10ec2fd8e0d117223b44b589b113ce24ec20d80e303a219ac295836d03a60a420bac463004205d4045842a82eb08142318021005217847188251033a045c02c817511d9094628a8657104e093e0a480e8836f178471886130cae189c098809d033a052428a81b701d209363d7872b0a123c0a074ce2b01d224647d68fa4836f14543138ead03723d4c17781b684971964309867a849311f43ac8076848f045c08f830106d909161518370847f16c42dc8cac847b10cc82c4237955a01da11ac08f1cf908ce53686fc8447) (q (ReplayFast.packedGroup 6 0x144c7718038815b0544015800d006208c41068243048201ac72e81310db60f5c5ad40a18012018c005804d039a01da027c009006a002c00c80630e0e013439582bd006e11f411281510362022447e88fb11be26541dc8e7b12be3e3c00189ad05e6013c1cf83950a2620ec1ea8f210f01013e0a88225009a0bcc4658395065a0cd40274067806a018c32e800b009a0af400c8009029a0644247883b006e185421e81cd0f5e142405080de806b019c005804d0e560af400c8009044a05440478e7d11fa23ec46f8fdb132a39ec477895f1ca63e3c0198d19006a38bc010845d1d7601540e881f903da3e02033c0630cba002c02682bd003200240c8848f107600dc010810480c7002c421862700c6089c0a8848317aa0222031c0ad0016089c4218627009a018c2418bd51cb100b601f8548801703dc07a800b1bae001c777400b81ee03d46ee8707005a002c00481190006030468b8077055608b411780f300ce1eac7e48f1f1d0e0e8c1d48dc080cf024400180a9023a1f743ed879100ce07a208ecae1158e12ec57340c1801200dc23e80f501821cac016800b01660aec08e87e511fa3f6c7338e0504ca397410a8e2f04f639da08cc0c1001200dc23e80f70016145421a87af021b01dc4ac88b10fc903d607b80c1001200b4005810d0232048c4d6813b07be16f400187ad0012110c222813f01ea1f8209fc09115c20df46a6413b80120464078412380061eb415d8007088a043c2ad85bd0122052c5da8ae119e2058482e41198f5a16dc3ef810f0122069c01f8ae1015204060ee8100821b002c01680c10c2a002401b847d0f5a1cac01581191a2e048c004800b0182043407841198232002401b847d0016047409bc14b0fca3b9c05c41358e560ce208cc009006e03dc005802d0182185423e87ad0e5600ac289901d001e046408e8123829602443f285bd11fa3c3c1dc892303ca22ac0b9411d81ee043a08cc009006e11f405982bb175e043e0048076821b10d4284827081ef0304005865b0906189c39580090c2a093c09d88fb0ff9030601680c1001238ac45780b301ee253475580e7001238ac28a8f7c820f1f9403b40f78e5e02cc0048e2b08f6099417782f51cba085440c837081a7002401b847d1c5614545f140c18c360024715802d0016030440d818d001238ac059872f126e240c062c2ef05ea397412240c18452196c2418009107a1bdc02c879b0d51029e0a58076805b0314395802d0866030400580091bae001c77787ad00a7023c22e80210c2a076c2cd897507c602cc47b89d900aa07940fc81ff1bb61f8c1808053014e052c0d385bd07562a1a062c02d0182002c0048e2b086622bc39780b308ba023c010876b04de16144788819054607444a5805513460992016c009006e11f4060800b011e1174010802d0556087c041900111f602cc477805503f207fc48786011b3900b600480370182125407b800300161174069847d011e041c75680c50fc6367415f82c50c0203cc01680f1014e052c2de81f7150e03742b58158805b1c14385802c820f1eb430a802108ba1cac04781ff100a06d402a88f1077202843a740f780161174069872b0182145421a85090f5e09c4528833d0e0e3774717823e81a7002401b847d0182002c0478e2b08ba22bc062c02101661cbc5f540c18016023c00484830cb608a40ec83eb01060bbc0fc81ff11fa2edc7ed89c908920a44717836b04f6381468c400b801602b406080c50e56097c21987090cba11b421e80071bae041c30a85090f5e3bbc10f85550e9a274c4ed8f0f13223c1c13540c58e12197423680091c56186c07b8007024601a40fc80b30e5e0bd4132894b020e3eb409940c1815a002405ec48f006d02b6313865b015a02f4004824f087902f6056872b0452196c3138009006e11f430a824f02761faa056c2290cb611b40048e2b015a11f401b825f087a02f43c1881b1f6a07e464a893b127e3b9474f8aad1e0e178470f40bd93ce27a47d688df1d563c1c556813114c502b6114865b0c4e11b400480ad0f5207040f181b903f21bbc177817105ea035a056c0091c5608a432d846d0a2a016440d8fb503f232541f5893b0512022c77289c9155a0612034ceb9123a035c1da86e880170024010800b0c2a018c32e8dd7091e1c247998eef0dce00dc1e187ad087a385428487df12ea0f8c70389d903de1f8a031c0090c2a1cac313865b045204ec12788fb087a0c7c713400b80120084715800b006e097c21e80631bae1c244578f331dde381c41d87b320a9018e0048e2b0452018c3c1881b1c2601a476382a30ed623f449d8f93025101a60048e2b0ebe1fa475c891d01ae24ec1d08ee51e462ab42f040638042279c4f58fad1c0e01a2005c009004211f424786270cb608a403180ad0d86084441d883d001502b64e089bf0ed639ec034c7e91d8d018e114865b001238ac28a80591036384c03182911d8e02cc397841d04cd018e004875f03fe06d475c85e11959016628a86270f0620f476b403980320e7c1ce82f307aa00e2004c06900b2018c00480af004619041cc405190160a1c011851108b63d3a004c06300b2002421980af0046190468e400980c619640288059001202bc309845b004603e42e588d9129a26e448c88fd015a030405e87e51752144c0b240bd826e0fa405e40c18dde) (ReplayFast.packedGroup 6 0x20140618346802f007400b81251f36033a013c48f0225005e00e82f5024a00441e0800903fe2f6432e8eb30e6218cc502819f042e288c5138007167639bc02283b50155004e21e81b28023002400f8013002e00240088013023e00d467087c7004e00e44864027803e02bc063827b004d00e61f180ce806b004c05889071d4a101a008c0090026007c0088017838a18444058017004b0b1c0048d4f0c72088c055850d1f9a1eac7f7875680230024009801f023e004416380270012195c102811f0c7202ec37888070049009e004812f05de118c0a74025803e02bc13d80c708c624344db8678803b002431c851f02c5004e00f811f015e03340094017803e02bc17a81fb06c1004e004801317b21cc400b801d058e009c13a401d801209fc0ff8a05033e085c1538a1e8027004400980090446143407f40138012186c398801111aa18e40938e470a4614843308027191a1da2008c11f015e268413f893b1216021a005c0110013002400e8025135a004c005872f09090096009815100160094047845f0be2025a016c01903420122012c013057a00d40058009091e00dc219825f1c5a25ac7b38236803b004c0a8800b003a025c04882252056023200ec013057a00d40058009091e00dc21e80250a12202c00e8076804b002401a848f006e097c00982bd0016068406b82ef01a9004e00480550072004c4d6401d8016184439585150f5e1f5c556401380161964004802d0c221cac009880b0402016403180370866116c6ba8b21207a18ac31289b1136a251c17c82f71d4a3c3c24381f30826105c11085070a1e007401280f10fca11fc240893311c20acc1ee82850f620b62031c00b10161844004847d08b6237202cc00b006a0804016880b0cb2002430880130a2a1ebc0878059006e10cc4ac8989131e3c3c4db80630fca127c33a4059802600d4016810f001611f43f2832711f900e6016872b00aa00d400482bb00b200e401b806700ee052c00785512039003e72e802b001e1652033c009007200dc2198035057600b400985150f5e043c556867d12b100e601a80590012015472e82bb005a1cac009802b08fa019c0348513007101a6004813701e1019e01a847d0012004c28a806680b30aec059802d054a002a016c013006a002c004802d1d8e247406b861308b601dc32c8201076a06f449f8ea51d3e26c43f2828d0ced00b60048e2b00aa00ac01a800b0e5e01a401b80591cba0a8c01680d90aa2174a016c009002601a401b802d012f002401a807680b302cc02c40698166004c01a800908fa001c0698067826e01da02cc2f513aa0992009c055006a002c004848f006e184c219843d04be1104009850900b2019c3f1897700ed019e12a800a80b31ebc395800b001202cc15d8e03026a3974050827b122a3ac44b682650f261d32009c009006a123c01b843d00aa00ac005801300d23b1c48e80770402383c15f87b3100e025c66d8c04802700d402a8009091e00dc21e825f1c5601640508e5d0e5e019c0fc80128143002411b4067801200dc12f8433001624647b38fad13120aa479587b31eba01da009c48f006e00ac009817c80b31cbc0598009006a123c01b825f05ea09944a68eab046d0156005820300aa10cc02c808f04f1018e7d689b705523fcc33b405980aa001c219800b006a080c0048463004238b44b58975090e3a9470389b5055206f41258f2b1006035a02ac035001200dc23e8055091d00e680e800f007203c2009c00d00264074289895080ab002c22f808f04060024010805511da3c3c083404f84060a2a01ac03510860af400586570052189c00481510456046c23e8037087a097c0cd804f0e5606647c7404f825a035a01ac0350016195c01486270012013c21e825f0c26074c02c8ead1d8e1cbc07e840d0f66246455680b9013a17840a483f0809f002c3138009006e11f402787a900c608a474b8c9880c7002401b847d001600a403181a90faa03a44a240638c4e002c37881e2809f002401b847d009e0166005800903f9013e28a80350016195c0148627001238ac0e982291d8e016439781b7081a24645564035806a210c15e800b0052189c00481510456046c23e80370866097c0108e2d033604144b580d70eb60bbc1cf4035806a002c014800902ea10f201ac00b0cae002401b847d006a080c1148e2307d500e60a58594806b00240ba800b809e00d42fa80631bae002c00c87070cba013439582bd001208940a88067000e396c373883b10aa2d8c056901d0142011405f8003007225744af8fdb1f5a394c7dd82f3135902fe0058151009a0af43d7852516d215e40af40a180c6002400582bd009e0064383865d1bae019c00386e71cb621545b180ad203a144c41d8433009a10f47128fdd075d019e0058151009e089400480350bea018c026872b003200dc23e81b10112161c47d8e7b1f760bbc17981570c02243a027c0350bea018c005804d0e560024112804f006e019c0478e7d11fa121c11e406780c6197400580190e0e375c72d883b001200dc01a85ef009a0af421e80211c4a3f7c70a404f844a006423e848f036239640478d1711f60fac73d81f903fe3eec68c890f05de02fa01ac06300160064383865d1bae013c00386e7043e396c42a883b00ce00d4026872b057a00240a88b630142000c056901d008a))) (q (ReplayFast.packedGroup 6 0x8a401180af01f20174468893f11fa3c1c0df8fa0804f190403e401b83aa012400d402580221eac3da8fd480370024008800b00363acc81388190c361cc40ea80af0b9603e4011850b121a246449f80cb101e039c0728ef304f6045c158825702920dcc1e881f90265006e0088819002202bc2e580f90046142c486893f0192032c64a866b022e288200acf7504c24092008c01102a200540048011044602cc0b582b51d01005601980250022006c22d801503023e5200ac009002a004400c81a101ae06bc51282ef0f4e012a00dc00b001200cc013802b004a005400880191c1e123c0c8803701460294112865508660804046893b127e3a947ed8e9f12aa05ac78380650036202c04d81df08ea01b42f085d70b9a010441b8b388037002400880190f86006a013c0090066009400a82050516009a019c0330012009400a801d01b6088c396805080670a84012c00b0012005400880190c663d6423e81511d2223f47ed816b04460024005801102a2005400c86331eb211f474888fd1fb605ac02e82f311f639ec7dd85f90066161c6a783b91dca121c02686150e0e142416883ad08321a9400088010e9a1eac01a40158016009400a880b0c2600440a8822b05e6080403082390cfe1ac45aa8c311ec214ca012c0150012004401281af0f4e068406b82ef00321f0c398863900f2012e28980d4802b002400881510456009400a801905e6013432d8fbb0372185449d893f08fa086c18f84871fb63a7c2368e1301f6110470a8ef11e0e13ec03281ac804b008c057801105e6196c0aa8fba802b00240928015004a195c4138222804b002400a81250022388449d893f090e3a7c1118dcd0042185470a831f07f1005600481251a9e005400880190f86013432b863900f2144c0048011009a06bc3d380190f8605440c48998802b007c08f801104160132008c0090022088c005801100060054100865901660094308880b05021cb473381eb12963dcc1ea89b713a619d43a786ef0f56234c78f4025803a00460048025027a0054100805500220b1c670805f123a1eac13d880b0c22196403181f48023005405980110a12380a008c01100121cc405980550c660054679893b1d4a3b944d8835100950046004800b00aa00941e08731016604f400a82010cb20044247861319e624ec49f8ea511b2263474f89b100b21eac3e1880702ba19d422b84110dde1ba410f8f07084611d202cc009002a33cc49d8ee501660154319803480ab00240058025002a00a402a82c71a9e017c0328201027a247413d829500ce000c07880f300d21f3405581a30e360162034c80b07be04ac0844067801200540128055058e2474405861100be09ec6a7863901563e943d5806392760ee42a240558012005432b802501660154308880b05021cb4100813d04c6252c7d689b703e219d435785fa80b30fbc78f4055801200543098731016608047d2893b1d4a3b944d88a670c72012e3e18034808b10fc22081e8807b11ac0c98e088073002429085230b01009600480af002a184c0118039038a14444058e03004900e600a82a1003900d600480ab00f20ac47bb40158012005401a8633008a002c00480350166005401c813d007a399c7b989d3129a3aac30a86330a3e071c1588f7c807b002405986330c36040c0b18cc901e2144c13d814b1826097201cc009015e00d400a803919c21eac3e387cd02ee071430a8511100a276c3ab4039815e0bd413f80390b96252a01cc009015e0d84081825c806b002400a822301660bd401c8281006900e600e8015802a00f401c80090092017c31981270a2633843d5804b002e10d410d810c809300240e280231f9a326c48640398012005401c805f04f604f46a782c7002208a4321893b127e26341dc8e9f0c72049c0558513043a1eac4548043039200f400885090c2a1d5c402854308de10cc21a8f070bae062a01ec015115e002400a82c7123a00e605780230a1603e42e5893f121a190c64a832301950056004801500720a0417a80b30e5a098c00b84351ee6274c284803d0092086c05b40498016005401c828105ea02cc39682631ee6274c30a803d19521d4c3838e3110021eac463403985020bd405980358e5a158200ac015006a0bd4004865d0782005c0248633140a292c01c80d1076a02ea024c00b000e069478b40398b6e0f041298a54806b142c0118e98802f002401c40158022005c17a80b3005e002421a863900561cc432181d91276022c04888d90262024c038806d001a00546f88e3d0a461a1c0b4823b126100be004846d0c7200ac39882290c8624ec49f8ee51d3e3c1c01a8df1021601e4006802f00620b0c3e28cb8806b002423686390056144c2918521164e04c4038806d002a010c71e865f0d06339c2ec8474802f0bd426d8cbf120d00460048011002e017c14c80350c223dba022cce10aa6049a01ac009006a005c11140358012005c008805f052a0a640ff803519c22f6410b8509008a10d411d8bf6808b002401a8039891e2cea01ac009002e004402f829904f607fc6a782c71c6624ec49f8487077223d431c80ab0f56185401085091b9a106c3ab8e1504b2115c4028cd90116384c0c14017802e0a0439680350166196413640358012005c3968281024a02cc00881ff05ea098c4a58f731f5a255413b821f01a2) (q (ReplayFast.packedGroup 6 0x1cb400a8633000e0cfc28f80770b8a052c007400d800a004c00b879b001a196437d845b003616f400f847d006e00742198e6b0b82133200fc013003616f40068015000a005c3cd803d1e220382006c0110012004c00d801517b2001c10a80051cba005c015800d00d603b4054400d8012003419f401b800a005c07840158022002400280070026005c3cd80290452120c00a80830dee3c3c4bd833f001a1dc422b8d0f0991005e0118005004200dc21980170026116c012896b12a63c3c4be801b003d008e00280210026005c01480770016004c37d85b7000a00dc01480910cce00fc0d38adf0202337200fc013002e00a400f4021802e11f401088fd1e1e121c4bd8023004b00440048013000a3a8c15180268047004c2db8435163500860098017005211f401e401f800a01da00bc0110012001400981c3002e197400f8e6f043e008401188fd004a024c46c4025801600440028037000e085472e801300e2199c03b4023800a10840094021802e0014053401f8012004400b865d0026001c21a8005038611f400f88fd11b2024c3b88365001a0094813810c803f11f401e80178022001c10a8013086a001472e8483002a16dc37b80171e1e25ec0188bdb0985005e00880090026120c0038229042a25e40028e5d0056022404187e50292022c1f480b5079206740118f4d0b1200e46fa4015801200440038215000a3b740e18e5d052238bc1b9836f04f60a8c177866b0e5a1402003c013000e00cc008800b0012005c0018015000e00643e6816f000a007a00bc009000e004c0028017044a02047448234802f00240038013009a086411a88fd090e373200ac009000e004c00280151d95001e0088009000a005c01b80070386004c08a896b047a007200bc009002200bc0028edd08fa005c01e4007801200440178007004213cc0e18ed8804300240108433000a004c04785b7006a117c10186590df613342e08ecc806b002400580130b6e001c0108433005e18cc79986ef001200440e18013011e117413e897f0999001e00380218026013c0088009000a00dc23e802f1dba004c32e80350e0e05e40104035801200bc319865d006a009401d403d80260014083403b801200440028edd0e5a004c21a8052806b00440048005006e004c398843508ba186c0a380dd125d00c62db86f7099500be00480110026001476e84830452008672c80178ed623f2009c011002600640028017029a008401b80990012004400c81a100ad00860088009002600640a68151000a11f403a401f9d12020200bc009002600640028017003e001c2798225010224fc74f8120803f005c00280bc802f00240098005002e10cc0038021003e18540f08e14803f00240d5804c802f0024009822b000a054401b847d0112005602388fa802700240088013000a005400e833f087a027c006803a802b002c00880090c72004c0028edd002a123c00b80370866007c396850900ee3cc40c88f2b0bfe181c116822f0272407c022401f801200142478037088218e439881e700ed005600480110026001476e81c30452005439686150a1200d40a5802f02a6007c27388eb1e0e409c47e800d077204443b889d70061007e0058009002200140098153006a3b7439682290c7239740158023007a007c1488031012a05040388f4d0082139448b8df100723c8c78f87890fe610e2018c0110012052c0e181f90062325416187cf127601bc7728513164d00f60088fea805f002400880130452070c23e808911fa23ec0178e7b09aa32540fc8110806b00240058011000a3b743968013045218e472e802b03860fa405a805b013a008c00f85e107e20524077802f011211f40a98031028201c47a684e51be23c8c4098038806300240088013038607e4104820f192a011449d80311dca409c072402f8022001472e88fd11f63b9473d80e5192a409c0fc8f4c803f200c37883f31fda19fa00ac009002618e40028731005e007c0a9843f0882079c00480110c26001415180130452397404e80350012004415187310c72397405582c30596005430f880d03d208241f040238326010c036401f8022002439882290c72070c23e80230296022447e8ee5003d00be00480111dba070c40c8215018a00ba011c0110012001415180130452397402d809d0c26008c01ac80d00f60f8422b81f91e7e1bc43e140238022027424682a31cba203426f807b102e00f200ac00900221cc4151815a802700240088013000a3b740e1876b1c9223f41244013801200440028edd0026004400481c3000a3b740108585123204544b5876b136a24ec31c80150e620a8c0718129003f2c9c1308f82802b008430a85091c2a01f420d831f0cb608a470d9000800b001401180090446007414180af0a22172c3fc4005801202bc0028d4f0c72007c65080148067089411a40158012005200fc009002218e400f8005015e0b1c1808127038a144c01989151212008c7e640338022002c59380e507d2113200fc00500220024149801f0032009e3e1817e803f00440048ef4803716e4048814b099a01fc10f8ff2800b0024008801f006618cc00d80af0046142c30985cb11a20214486891912d610cc21a81cf083619cc24784570a2610b45d48005001a0274036401f803e006c057850b004d00ce00d8029015e008c2858613004e) (ReplayFast.packedGroup 2 0x48011000a001c0018151028a00040168223067e1cb40074001801200140018019000200944b58ea5010100060048011002610d40028003028a054400c8007009a085410d85090c2a3a4447e84871dca3e5420c8457000201cc21780ea8007002c0048011000a3b740068291002e000c3e688c9103e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok525267 : (runProg 6 (evenMask 217) (s525267,get4 s525267 0) p525267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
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
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u5 := (R u21 (R u7 (R u1 Z206 1) 7) 21)
  have u71 := (R u7 Z300 7)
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
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s525267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1085 21),Z3887,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1656,Z5413,Z1656,Z1656⟩,⟨(R u113 Z2508 113),Z5886,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u7 (R (R Z322 u3 3) u5 5) 7),Z3271,(R u7 (R (R Z322 u3 3) u5 5) 7),(R u7 (R (R Z322 u3 3) u5 5) 7)⟩,⟨Z1295,Z4773,Z1295,Z1295⟩,⟨(R u7 Z1986 7),Z5503,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2763⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z3388,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1474,Z5111,Z1474,Z1474⟩,⟨(R Z2107 u33 33),Z5658,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2864⟩,⟨⟨Z807,Z3692,Z807,Z807⟩,⟨Z1560,Z5266,Z1560,Z1560⟩,⟨(R u109 Z2328 109),Z5780,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3023⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3198,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u21 (R u7 Z1132 7) 21),Z4262,(R u21 (R u7 Z1132 7) 21),(R u21 (R u7 Z1132 7) 21)⟩,⟨(R u99 Z1797 99),Z5445,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R Z2574 u98 98)⟩,⟨⟨Z399,Z3287,Z399,Z399⟩,⟨Z1331,Z4809,Z1331,Z1331⟩,⟨Z2034,(R Z5567 u106 106),Z2034,Z2034⟩,Z2782⟩,⟨⟨Z692,Z3456,Z692,Z692⟩,⟨Z1503,(R Z5173 u106 106),Z1503,Z1503⟩,⟨(R u99 Z2229 99),Z5698,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2889⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3762,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,Z5288,Z1580,Z1580⟩,⟨(R u109 Z2411 109),Z5808,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3220,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1213 84),Z4430,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z1851 99),Z5461,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u20 Z2647 20)⟩,⟨⟨Z459,Z3307,Z459,Z459⟩,⟨Z1371,Z4859,Z1371,Z1371⟩,⟨Z2050,Z5611,Z2050,Z2050⟩,Z2812⟩,⟨⟨Z717,Z3525,Z717,Z717⟩,⟨Z1521,Z5211,Z1521,Z1521⟩,⟨(R Z2265 u12 12),(R Z5734 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u20 Z1002 20),Z3821,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1596,Z5311,Z1596,Z1596⟩,⟨Z2459,(R Z5840 u106 106),Z2459,Z2459⟩,Z3077⟩⟩,⟨⟨⟨Z286,Z3255,Z286,Z286⟩,⟨(R Z1259 u17 17),Z4630,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u34 Z1942 34),Z5483,(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u11 Z531 11),Z3325,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u84 Z1429 84),Z4895,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2066,(R Z5636 u106 106),Z2066,Z2066⟩,Z2833⟩,⟨⟨Z777,Z3612,Z777,Z777⟩,⟨Z1543,(R Z5240 u106 106),Z1543,Z1543⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z2993 u106 106)⟩,⟨⟨(R u84 Z1018 84),Z3852,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1629,Z5359,Z1629,Z1629⟩,⟨Z2481,Z5863,Z2481,Z2481⟩,Z3100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3175,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z3891,Z1116,Z1116⟩,⟨(R u34 Z1724 34),Z5420,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u113 Z2517 113),Z5890,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u7 (R (R Z326 u3 3) u5 5) 7),Z3275,(R u7 (R (R Z326 u3 3) u5 5) 7),(R u7 (R (R Z326 u3 3) u5 5) 7)⟩,⟨Z1314,Z4780,Z1314,Z1314⟩,⟨(R u99 Z2004 99),Z5507,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2770⟩,⟨⟨(R u109 Z654 109),Z3413,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1480,Z5134,Z1480,Z1480⟩,⟨(R u34 Z2150 34),Z5667,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2869⟩,⟨⟨Z811,Z3725,Z811,Z811⟩,⟨Z1565,Z5272,Z1565,Z1565⟩,⟨(R u109 Z2357 109),Z5785,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3028⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3202,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u7 Z1145 7) 21),Z4294,(R u21 (R u7 Z1145 7) 21),(R u21 (R u7 Z1145 7) 21)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5449,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z404 u71 71),Z3291,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1336,Z4821,Z1336,Z1336⟩,⟨Z2038,Z5577,Z2038,Z2038⟩,Z2786⟩,⟨⟨Z700,Z3472,Z700,Z700⟩,⟨Z1508,Z5180,Z1508,Z1508⟩,⟨Z2243,Z5705,Z2243,Z2243⟩,Z2893⟩,⟨⟨(R u84 Z920 84),Z3769,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1584,(R Z5295 u106 106),Z1584,Z1584⟩,⟨(R u109 Z2421 109),Z5813,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3051⟩⟩,⟨⟨⟨Z261,Z3236,Z261,Z261⟩,⟨(R u84 Z1220 84),Z4458,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1871,Z5465,Z1871,Z1871⟩,(R u84 Z2669 84)⟩,⟨⟨(R Z481 u12 12),Z3313,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,Z4867,Z1382,Z1382⟩,⟨Z2054,(R Z5618 u106 106),Z2054,Z2054⟩,Z2817⟩,⟨⟨Z724,Z3557,Z724,Z724⟩,⟨Z1526,(R Z5215 u106 106),Z1526,Z1526⟩,⟨Z2273,Z5740,Z2273,Z2273⟩,Z2962⟩,⟨⟨(R u20 Z1006 20),Z3825,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1600,Z5318,Z1600,Z1600⟩,⟨Z2467,(R Z5847 u106 106),Z2467,Z2467⟩,Z3082⟩⟩,⟨⟨⟨Z293,Z3259,Z293,Z293⟩,⟨Z1264,Z4674,Z1264,Z1264⟩,⟨Z1964,Z5487,Z1964,Z1964⟩,Z2734⟩,⟨⟨(R (R u11 (R Z537 u3 3) 11) u12 12),Z3331,(R (R u11 (R Z537 u3 3) 11) u12 12),(R (R u11 (R Z537 u3 3) 11) u12 12)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4899,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2070,Z5640,Z2070,Z2070⟩,Z2837⟩,⟨⟨Z785,Z3618,Z785,Z785⟩,⟨Z1547,Z5244,Z1547,Z1547⟩,⟨(R u109 Z2316 109),(R Z5761 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u84 Z1022 84),Z3856,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1635,(R Z5366 u106 106),Z1635,Z1635⟩,⟨Z2485,Z5867,Z2485,Z2485⟩,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3186,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,Z4034,Z1120,Z1120⟩,⟨(R u34 Z1730 34),(R Z5436 u106 106),(R u34 Z1730 34),(R u34 Z1730 34)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u7 Z362 7),Z3279,(R u7 Z362 7),(R u7 Z362 7)⟩,⟨Z1320,Z4788,Z1320,Z1320⟩,⟨Z2011,Z5515,Z2011,Z2011⟩,Z2774⟩,⟨⟨(R u109 Z663 109),Z3420,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1495 u85 85),Z5148,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u34 Z2156 34),Z5679,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2874⟩,⟨⟨Z817,Z3730,Z817,Z817⟩,⟨Z1572,Z5276,Z1572,Z1572⟩,⟨(R u109 Z2364 109),Z5794,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3033⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3206,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R Z1176 u71 71) u85 85),Z4334,(R (R Z1176 u71 71) u85 85),(R (R Z1176 u71 71) u85 85)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5453,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u1 Z414 1),Z3296,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z4844,Z1341,Z1341⟩,⟨Z2042,Z5593,Z2042,Z2042⟩,Z2795⟩,⟨⟨Z708,Z3509,Z708,Z708⟩,⟨Z1513,Z5197,Z1513,Z1513⟩,⟨Z2248,Z5716,Z2248,Z2248⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z3810,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1588,Z5302,Z1588,Z1588⟩,⟨Z2435,Z5828,Z2435,Z2435⟩,Z3056⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3243,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u84 Z1227 84),Z4534,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u109 Z1911 109),Z5470,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u76 Z488 76),Z3317,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1391 u75 75),Z4872,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2058,Z5623,Z2058,Z2058⟩,Z2822⟩,⟨⟨(R u11 (R u7 Z741 7) 11),Z3564,(R u11 (R u7 Z741 7) 11),(R u11 (R u7 Z741 7) 11)⟩,⟨Z1533,Z5219,Z1533,Z1533⟩,⟨(R u76 Z2277 76),Z5746,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z2969⟩,⟨⟨(R u84 Z1010 84),Z3830,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1604,Z5325,Z1604,Z1604⟩,⟨Z2472,Z5853,Z2472,Z2472⟩,Z3086⟩⟩,⟨⟨⟨Z297,Z3263,Z297,Z297⟩,⟨Z1282,Z4706,Z1282,Z1282⟩,⟨(R Z1971 u98 98),(R Z5493 u106 106),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2749⟩,⟨⟨(R u76 Z604 76),Z3375,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1448,Z5073,Z1448,Z1448⟩,⟨Z2075,Z5644,Z2075,Z2075⟩,Z2842⟩,⟨⟨Z793,Z3637,Z793,Z793⟩,⟨Z1551,Z5254,Z1551,Z1551⟩,⟨(R u109 Z2320 109),(R Z5770 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3006⟩,⟨⟨(R u21 (R Z1045 u17 17) 21),Z3866,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1642,Z5370,Z1642,Z1642⟩,⟨(R u49 Z2491 49),Z5873,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3193,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1124 u85 85),Z4210,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5441,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u113 Z2550 113)⟩,⟨⟨Z390,Z3283,Z390,Z390⟩,⟨Z1324,Z4802,Z1324,Z1324⟩,⟨Z2030,(R Z5552 u106 106),Z2030,Z2030⟩,Z2778⟩,⟨⟨Z682,Z3427,Z682,Z682⟩,⟨(R Z1499 u85 85),Z5161,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2218,(R Z5690 u106 106),Z2218,Z2218⟩,Z2882⟩,⟨⟨(R u76 Z821 76),Z3756,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1576,Z5282,Z1576,Z1576⟩,⟨(R u45 Z2395 45),(R Z5799 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3041⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3210,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1181 u71 71) u85 85),Z4386,(R (R Z1181 u71 71) u85 85),(R (R Z1181 u71 71) u85 85)⟩,⟨(R u34 Z1833 34),(R Z5457 u106 106),(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R u65 Z441 65),Z3301,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u11 Z1355 11),Z4855,(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨Z2046,(R Z5601 u106 106),Z2046,Z2046⟩,Z2808⟩,⟨⟨Z712,Z3519,Z712,Z712⟩,⟨Z1517,Z5206,Z1517,Z1517⟩,⟨Z2256,Z5724,Z2256,Z2256⟩,(R u113 Z2930 113)⟩,⟨⟨(R u84 Z970 84),Z3816,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1592,Z5307,Z1592,Z1592⟩,⟨Z2453,Z5833,Z2453,Z2453⟩,Z3066⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3248,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1242,Z4586,Z1242,Z1242⟩,⟨(R u34 Z1931 34),Z5477,(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R Z510 u106 106),Z3321,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1417 u12 12),Z4880,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2062,(R Z5632 u106 106),Z2062,Z2062⟩,Z2829⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z3606,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨Z1538,Z5226,Z1538,Z1538⟩,⟨(R u76 Z2287 76),Z5750,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z2973⟩,⟨⟨(R u84 Z1014 84),Z3847,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1610,Z5341,Z1610,Z1610⟩,⟨Z2476,Z5858,Z2476,Z2476⟩,Z3094⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3267,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1287,Z4769,Z1287,Z1287⟩,⟨(R Z1975 u98 98),Z5499,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2758⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3382,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u21 Z1456 21),Z5097,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2079,Z5651,Z2079,Z2079⟩,Z2849⟩,⟨⟨(R Z802 u12 12),Z3680,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1555,(R Z5261 u106 106),Z1555,Z1555⟩,⟨(R u109 Z2324 109),Z5775,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3018⟩,⟨⟨Z1076,Z3880,Z1076,Z1076⟩,⟨Z1651,Z5405,Z1651,Z1651⟩,⟨(R u49 Z2499 49),Z5880,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z3169,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u21 Z1086 21),Z3888,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1657,Z5414,Z1657,Z1657⟩,⟨(R u113 Z2511 113),Z5887,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u7 (R (R Z323 u3 3) u5 5) 7),Z3272,(R u7 (R (R Z323 u3 3) u5 5) 7),(R u7 (R (R Z323 u3 3) u5 5) 7)⟩,⟨Z1298,Z4775,Z1298,Z1298⟩,⟨(R u7 Z1987 7),Z5504,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2764⟩,⟨⟨(R u76 Z617 76),Z3390,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1476,(R Z5120 u106 106),Z1476,Z1476⟩,⟨(R u109 Z2121 109),Z5659,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2865⟩,⟨⟨(R u76 Z808 76),Z3694,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1561,Z5267,Z1561,Z1561⟩,⟨(R u45 Z2330 45),Z5781,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3024⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3199,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u21 Z1133 21),Z4266,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u99 Z1798 99),Z5446,(R u99 Z1798 99),(R u99 Z1798 99)⟩,Z2575⟩,⟨⟨(R Z401 u71 71),Z3288,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1333,Z4810,Z1333,Z1333⟩,⟨Z2035,(R Z5568 u106 106),Z2035,Z2035⟩,Z2783⟩,⟨⟨Z697,Z3469,Z697,Z697⟩,⟨Z1505,(R Z5174 u106 106),Z1505,Z1505⟩,⟨(R u99 Z2232 99),Z5699,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2890⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3763,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1581,Z5289,Z1581,Z1581⟩,⟨(R u109 Z2412 109),Z5810,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3048⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3229,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1214 84),Z4434,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u99 Z1852 99),Z5462,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u20 Z2648 20)⟩,⟨⟨Z476,Z3309,Z476,Z476⟩,⟨Z1374,(R Z4861 u106 106),Z1374,Z1374⟩,⟨Z2051,Z5612,Z2051,Z2051⟩,Z2813⟩,⟨⟨Z719,Z3530,Z719,Z719⟩,⟨Z1522,Z5212,Z1522,Z1522⟩,⟨(R Z2266 u12 12),(R Z5735 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2946⟩,⟨⟨(R u20 Z1003 20),Z3822,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1597,Z5312,Z1597,Z1597⟩,⟨Z2460,(R Z5843 u106 106),Z2460,Z2460⟩,Z3079⟩⟩,⟨⟨⟨Z287,Z3256,Z287,Z287⟩,⟨(R Z1260 u17 17),(R Z4654 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u34 Z1943 34),Z5484,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u113 Z2718 113)⟩,⟨⟨(R (R u11 (R Z533 u3 3) 11) u12 12),Z3326,(R (R u11 (R Z533 u3 3) 11) u12 12),(R (R u11 (R Z533 u3 3) 11) u12 12)⟩,⟨(R u84 Z1431 84),Z4896,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2067,(R Z5637 u106 106),Z2067,Z2067⟩,Z2834⟩,⟨⟨Z779,Z3613,Z779,Z779⟩,⟨Z1544,Z5241,Z1544,Z1544⟩,⟨(R u109 Z2313 109),Z5758,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2994⟩,⟨⟨(R u84 Z1019 84),Z3853,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1630,Z5363,Z1630,Z1630⟩,⟨Z2482,Z5864,Z2482,Z2482⟩,Z3101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3176,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z3892,Z1117,Z1117⟩,⟨(R u34 Z1726 34),Z5425,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u113 Z2519 113)⟩,⟨⟨Z353,Z3276,Z353,Z353⟩,⟨Z1317,Z4781,Z1317,Z1317⟩,⟨Z2006,Z5508,Z2006,Z2006⟩,Z2771⟩,⟨⟨(R u109 Z657 109),Z3415,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1485,Z5143,Z1485,Z1485⟩,⟨(R u34 Z2151 34),Z5668,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2870⟩,⟨⟨Z812,Z3726,Z812,Z812⟩,⟨Z1566,Z5273,Z1566,Z1566⟩,⟨(R u109 Z2358 109),Z5791,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3030⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3203,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),Z4318,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5450,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u49 Z2590 49)⟩,⟨⟨Z405,Z3292,Z405,Z405⟩,⟨Z1337,Z4829,Z1337,Z1337⟩,⟨Z2039,Z5578,Z2039,Z2039⟩,Z2787⟩,⟨⟨Z702,Z3473,Z702,Z702⟩,⟨Z1509,Z5183,Z1509,Z1509⟩,⟨Z2244,Z5708,Z2244,Z2244⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z922 84),Z3771,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1585,(R Z5296 u106 106),Z1585,Z1585⟩,⟨(R u109 Z2422 109),Z5815,(R u109 Z2422 109),(R u109 Z2422 109)⟩,Z3052⟩⟩,⟨⟨⟨Z262,Z3238,Z262,Z262⟩,⟨(R u84 Z1221 84),Z4474,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u109 Z1899 109),(R Z5466 u106 106),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z483 u12 12),Z3314,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1385,Z4868,Z1385,Z1385⟩,⟨Z2055,Z5619,Z2055,Z2055⟩,Z2818⟩,⟨⟨(R u11 (R u7 Z729 7) 11),Z3559,(R u11 (R u7 Z729 7) 11),(R u11 (R u7 Z729 7) 11)⟩,⟨Z1528,Z5216,Z1528,Z1528⟩,⟨Z2274,Z5743,Z2274,Z2274⟩,Z2965⟩,⟨⟨(R u84 Z1007 84),Z3826,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1601,Z5319,Z1601,Z1601⟩,⟨Z2468,(R Z5848 u106 106),Z2468,Z2468⟩,Z3083⟩⟩,⟨⟨⟨Z294,Z3260,Z294,Z294⟩,⟨Z1265,Z4694,Z1265,Z1265⟩,⟨Z1965,(R Z5490 u106 106),Z1965,Z1965⟩,Z2737⟩,⟨⟨(R u11 (R Z538 u3 3) 11),Z3337,(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨(R u84 Z1438 84),Z4900,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2072,Z5641,Z2072,Z2072⟩,Z2838⟩,⟨⟨Z786,Z3632,Z786,Z786⟩,⟨Z1548,Z5245,Z1548,Z1548⟩,⟨(R u109 Z2317 109),Z5763,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u21 Z1025 21),Z3857,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1636,Z5367,Z1636,Z1636⟩,⟨Z2486,Z5869,Z2486,Z2486⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3188,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,Z4154,Z1121,Z1121⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5437,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨(R u7 Z363 7),Z3280,(R u7 Z363 7),(R u7 Z363 7)⟩,⟨Z1321,Z4790,Z1321,Z1321⟩,⟨(R u99 Z2015 99),Z5528,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2775⟩,⟨⟨(R u109 Z664 109),Z3422,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1496,(R Z5150 u106 106),Z1496,Z1496⟩,⟨Z2189,Z5682,Z2189,Z2189⟩,Z2875⟩,⟨⟨Z818,Z3732,Z818,Z818⟩,⟨Z1573,Z5277,Z1573,Z1573⟩,⟨(R u109 Z2365 109),(R Z5796 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3207,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1178 u71 71) u85 85),Z4350,(R (R Z1178 u71 71) u85 85),(R (R Z1178 u71 71) u85 85)⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,(R u113 Z2612 113)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3297,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u11 Z1351 11),Z4850,(R u11 Z1351 11),(R u11 Z1351 11)⟩,⟨Z2043,Z5594,Z2043,Z2043⟩,Z2801⟩,⟨⟨Z709,Z3510,Z709,Z709⟩,⟨Z1514,Z5203,Z1514,Z1514⟩,⟨Z2250,Z5717,Z2250,Z2250⟩,(R u113 Z2924 113)⟩,⟨⟨(R u84 Z967 84),Z3811,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1589,Z5303,Z1589,Z1589⟩,⟨Z2440,Z5829,Z2440,Z2440⟩,Z3058⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3244,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1232,Z4554,Z1232,Z1232⟩,⟨(R u109 Z1912 109),Z5471,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2675⟩,⟨⟨Z491,Z3318,Z491,Z491⟩,⟨(R Z1392 u75 75),Z4873,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2059,Z5624,Z2059,Z2059⟩,Z2823⟩,⟨⟨Z753,Z3582,Z753,Z753⟩,⟨Z1535,Z5220,Z1535,Z1535⟩,⟨(R u76 Z2278 76),Z5747,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z2970⟩,⟨⟨(R u84 Z1011 84),Z3842,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1605,Z5326,Z1605,Z1605⟩,⟨Z2473,Z5854,Z2473,Z2473⟩,Z3088⟩⟩,⟨⟨⟨Z298,Z3264,Z298,Z298⟩,⟨Z1283,Z4751,Z1283,Z1283⟩,⟨(R Z1972 u98 98),Z5494,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2755⟩,⟨⟨(R u76 Z606 76),Z3376,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u21 Z1449 21),Z5077,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2076,Z5645,Z2076,Z2076⟩,Z2843⟩,⟨⟨(R Z799 u12 12),Z3639,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1552,Z5258,Z1552,Z1552⟩,⟨(R u109 Z2321 109),(R Z5771 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3007⟩,⟨⟨(R u21 (R (R Z1046 u5 5) u17 17) 21),Z3868,(R u21 (R (R Z1046 u5 5) u17 17) 21),(R u21 (R (R Z1046 u5 5) u17 17) 21)⟩,⟨Z1645,Z5371,Z1645,Z1645⟩,⟨(R u49 Z2492 49),Z5875,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3195,Z35,Z35⟩,⟨(R Z1125 u85 85),Z4234,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5442,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2553 113)⟩,⟨⟨Z393,Z3284,Z393,Z393⟩,⟨Z1326,Z4804,Z1326,Z1326⟩,⟨Z2031,Z5555,Z2031,Z2031⟩,Z2779⟩,⟨⟨Z683,Z3428,Z683,Z683⟩,⟨Z1500,Z5162,Z1500,Z1500⟩,⟨(R u99 Z2220 99),(R Z5691 u106 106),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2886⟩,⟨⟨(R u76 Z822 76),Z3758,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1577,Z5283,Z1577,Z1577⟩,⟨(R u45 Z2396 45),(R Z5801 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3043⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3211,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u20 Z1200 20),(R Z4394 u106 106),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z1843 u35 35),Z5458,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z449 65),Z3302,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u11 Z1357 11),Z4856,(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨Z2047,Z5602,Z2047,Z2047⟩,Z2809⟩,⟨⟨Z714,Z3521,Z714,Z714⟩,⟨Z1518,Z5208,Z1518,Z1518⟩,⟨Z2259,Z5727,Z2259,Z2259⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z971 84),Z3817,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1593,Z5308,Z1593,Z1593⟩,⟨Z2454,Z5834,Z2454,Z2454⟩,Z3068⟩⟩,⟨⟨⟨Z275,Z3250,Z275,Z275⟩,⟨Z1247,Z4602,Z1247,Z1247⟩,⟨(R u34 Z1936 34),Z5478,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨(R u11 Z524 11),Z3322,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u84 Z1422 84),(R Z4885 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2063,(R Z5633 u106 106),Z2063,Z2063⟩,Z2830⟩,⟨⟨(R Z774 u71 71),Z3608,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1539,Z5236,Z1539,Z1539⟩,⟨(R u76 Z2288 76),Z5751,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z2979⟩,⟨⟨(R u84 Z1015 84),Z3848,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1616,(R Z5345 u106 106),Z1616,Z1616⟩,⟨Z2478,Z5859,Z2478,Z2478⟩,Z3095⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3268,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1288,Z4770,Z1288,Z1288⟩,⟨(R Z1976 u98 98),Z5500,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2759⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z3384,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u21 Z1458 21),Z5098,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2080,Z5652,Z2080,Z2080⟩,Z2854⟩,⟨⟨(R Z803 u12 12),Z3689,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1556,Z5263,Z1556,Z1556⟩,⟨(R u109 Z2325 109),Z5776,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3020⟩,⟨⟨(R u21 Z1079 21),Z3881,(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨Z1653,Z5408,Z1653,Z1653⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5881,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3171,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,Z3889,Z1096,Z1096⟩,⟨Z1658,Z5415,Z1658,Z1658⟩,⟨(R u113 Z2512 113),Z5888,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u7 (R Z324 u5 5) 7),Z3273,(R u7 (R Z324 u5 5) 7),(R u7 (R Z324 u5 5) 7)⟩,⟨Z1301,(R Z4777 u106 106),Z1301,Z1301⟩,⟨(R u7 Z1997 7),Z5505,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2768⟩,⟨⟨(R u45 Z622 45),Z3395,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1477,Z5121,Z1477,Z1477⟩,⟨(R (R Z2133 u97 97) u106 106),Z5661,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2867⟩,⟨⟨(R u76 Z809 76),Z3696,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1563,Z5268,Z1563,Z1563⟩,⟨(R u45 Z2331 45),Z5782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3025⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3200,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u21 (R u7 Z1143 7) 21),Z4270,(R u21 (R u7 Z1143 7) 21),(R u21 (R u7 Z1143 7) 21)⟩,⟨(R u99 Z1800 99),(R Z5447 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u49 Z2577 49)⟩,⟨⟨(R Z402 u71 71),Z3289,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1334,Z4811,Z1334,Z1334⟩,⟨Z2036,(R Z5569 u106 106),Z2036,Z2036⟩,Z2784⟩,⟨⟨Z698,Z3470,Z698,Z698⟩,⟨Z1506,(R Z5175 u106 106),Z1506,Z1506⟩,⟨(R Z2238 u75 75),Z5700,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z2891⟩,⟨⟨(R u20 Z895 20),Z3765,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1582,Z5290,Z1582,Z1582⟩,⟨(R u109 Z2419 109),Z5811,(R u109 Z2419 109),(R u109 Z2419 109)⟩,Z3049⟩⟩,⟨⟨⟨Z247,Z3233,Z247,Z247⟩,⟨(R u84 Z1215 84),Z4446,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z1853 99),Z5463,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u84 Z2661 84)⟩,⟨⟨Z478,Z3311,Z478,Z478⟩,⟨Z1378,Z4864,Z1378,Z1378⟩,⟨Z2052,Z5616,Z2052,Z2052⟩,Z2815⟩,⟨⟨Z720,Z3553,Z720,Z720⟩,⟨Z1524,Z5213,Z1524,Z1524⟩,⟨(R Z2267 u12 12),(R Z5736 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z2950⟩,⟨⟨(R u20 Z1004 20),Z3823,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1598,Z5315,Z1598,Z1598⟩,⟨Z2461,(R Z5844 u106 106),Z2461,Z2461⟩,Z3080⟩⟩,⟨⟨⟨Z288,Z3257,Z288,Z288⟩,⟨(R Z1261 u17 17),(R Z4658 u106 106),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z1954,Z5485,Z1954,Z1954⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R u11 (R Z534 u3 3) 11) u12 12),Z3327,(R (R u11 (R Z534 u3 3) 11) u12 12),(R (R u11 (R Z534 u3 3) 11) u12 12)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z4897,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2068,Z5638,Z2068,Z2068⟩,Z2835⟩,⟨⟨Z780,Z3614,Z780,Z780⟩,⟨Z1545,Z5242,Z1545,Z1545⟩,⟨(R u109 Z2314 109),Z5759,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z2995 u106 106)⟩,⟨⟨(R u84 Z1020 84),Z3854,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1631,Z5364,Z1631,Z1631⟩,⟨Z2483,Z5865,Z2483,Z2483⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3182,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,Z3990,Z1118,Z1118⟩,⟨(R u34 Z1727 34),Z5430,(R u34 Z1727 34),(R u34 Z1727 34)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨(R u7 Z355 7),Z3277,(R u7 Z355 7),(R u7 Z355 7)⟩,⟨Z1318,Z4782,Z1318,Z1318⟩,⟨(R u99 Z2008 99),Z5512,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2772⟩,⟨⟨(R u109 Z659 109),Z3417,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1486,Z5144,Z1486,Z1486⟩,⟨Z2152,Z5675,Z2152,Z2152⟩,Z2871⟩,⟨⟨(R u76 Z814 76),Z3727,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1569,Z5274,Z1569,Z1569⟩,⟨(R u109 Z2359 109),Z5792,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3204,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1164,Z4322,Z1164,Z1164⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5451,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u113 Z2602 113)⟩,⟨⟨Z406,Z3293,Z406,Z406⟩,⟨Z1338,Z4832,Z1338,Z1338⟩,⟨Z2040,Z5579,Z2040,Z2040⟩,Z2792⟩,⟨⟨Z703,Z3475,Z703,Z703⟩,⟨Z1511,Z5187,Z1511,Z1511⟩,⟨Z2245,Z5712,Z2245,Z2245⟩,(R u49 Z2902 49)⟩,⟨⟨(R u84 Z924 84),Z3773,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1586,Z5298,Z1586,Z1586⟩,⟨(R u109 Z2423 109),(R Z5818 u106 106),(R u109 Z2423 109),(R u109 Z2423 109)⟩,Z3053⟩⟩,⟨⟨⟨Z263,Z3241,Z263,Z263⟩,⟨(R u84 Z1225 84),Z4494,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u109 Z1905 109),Z5468,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2672 84)⟩,⟨⟨Z484,Z3315,Z484,Z484⟩,⟨(R Z1388 u75 75),(R Z4869 u106 106),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2056,Z5620,Z2056,Z2056⟩,Z2819⟩,⟨⟨(R u11 Z730 11),Z3560,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1530,Z5217,Z1530,Z1530⟩,⟨(R u76 Z2275 76),Z5744,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z2967⟩,⟨⟨(R u84 Z1008 84),Z3828,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1602,Z5322,Z1602,Z1602⟩,⟨Z2469,(R Z5849 u106 106),Z2469,Z2469⟩,Z3084⟩⟩,⟨⟨⟨Z295,Z3261,Z295,Z295⟩,⟨Z1273,Z4698,Z1273,Z1273⟩,⟨Z1966,(R Z5491 u106 106),Z1966,Z1966⟩,Z2746⟩,⟨⟨(R u76 Z602 76),Z3372,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4902,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2073,Z5642,Z2073,Z2073⟩,Z2839⟩,⟨⟨Z791,Z3633,Z791,Z791⟩,⟨Z1549,Z5246,Z1549,Z1549⟩,⟨(R u109 Z2318 109),Z5764,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z2999⟩,⟨⟨(R u21 Z1032 21),Z3860,(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨Z1640,Z5368,Z1640,Z1640⟩,⟨Z2487,Z5870,Z2487,Z2487⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3189,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,(R Z4162 u106 106),Z1122,Z1122⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5438,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z368,Z3281,Z368,Z368⟩,⟨Z1322,Z4795,Z1322,Z1322⟩,⟨(R u99 Z2020 99),Z5542,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2776⟩,⟨⟨Z665,Z3424,Z665,Z665⟩,⟨(R Z1497 u85 85),Z5153,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u11 Z2199 11),Z5683,(R u11 Z2199 11),(R u11 Z2199 11)⟩,Z2876⟩,⟨⟨Z819,Z3737,Z819,Z819⟩,⟨Z1574,Z5280,Z1574,Z1574⟩,⟨(R Z2381 u106 106),(R Z5797 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3037⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3208,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1179 u71 71) u85 85),Z4354,(R (R Z1179 u71 71) u85 85),(R (R Z1179 u71 71) u85 85)⟩,⟨(R u34 Z1829 34),Z5455,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨(R u65 Z437 65),Z3298,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u11 Z1353 11),Z4851,(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨Z2044,Z5595,Z2044,Z2044⟩,Z2804⟩,⟨⟨Z710,Z3512,Z710,Z710⟩,⟨Z1515,Z5204,Z1515,Z1515⟩,⟨Z2253,Z5720,Z2253,Z2253⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z968 84),Z3813,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1590,Z5304,Z1590,Z1590⟩,⟨Z2446,Z5830,Z2446,Z2446⟩,Z3064⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3245,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1235,Z4570,Z1235,Z1235⟩,⟨(R Z1920 u97 97),Z5472,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2681⟩,⟨⟨(R u76 Z497 76),Z3319,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1393 u75 75),Z4878,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2060,Z5627,Z2060,Z2060⟩,Z2827⟩,⟨⟨Z760,Z3598,Z760,Z760⟩,⟨Z1536,Z5221,Z1536,Z1536⟩,⟨Z2285,Z5748,Z2285,Z2285⟩,Z2971⟩,⟨⟨(R u84 Z1012 84),Z3843,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1606,Z5327,Z1606,Z1606⟩,⟨Z2474,Z5855,Z2474,Z2474⟩,Z3090⟩⟩,⟨⟨⟨Z299,Z3265,Z299,Z299⟩,⟨Z1285,Z4753,Z1285,Z1285⟩,⟨(R Z1973 u98 98),Z5495,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2756⟩,⟨⟨(R u76 Z607 76),Z3378,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u21 Z1452 21),Z5090,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2077,Z5646,Z2077,Z2077⟩,Z2845⟩,⟨⟨(R Z800 u12 12),Z3641,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨(R u109 Z2322 109),(R Z5772 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3009⟩,⟨⟨(R u21 (R (R Z1048 u5 5) u17 17) 21),Z3874,(R u21 (R (R Z1048 u5 5) u17 17) 21),(R u21 (R (R Z1048 u5 5) u17 17) 21)⟩,⟨Z1646,Z5372,Z1646,Z1646⟩,⟨(R u49 Z2495 49),Z5877,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3196,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1127 u85 85),Z4238,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u34 Z1738 34),Z5443,(R u34 Z1738 34),(R u34 Z1738 34)⟩,(R u113 Z2555 113)⟩,⟨⟨Z394,Z3285,Z394,Z394⟩,⟨Z1327,Z4805,Z1327,Z1327⟩,⟨Z2032,Z5558,Z2032,Z2032⟩,Z2780⟩,⟨⟨Z685,Z3430,Z685,Z685⟩,⟨Z1501,Z5164,Z1501,Z1501⟩,⟨Z2221,Z5695,Z2221,Z2221⟩,Z2887⟩,⟨⟨Z827,Z3760,Z827,Z827⟩,⟨Z1578,Z5284,Z1578,Z1578⟩,⟨(R u109 Z2409 109),Z5803,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3216,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u20 Z1201 20),Z4402,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u99 Z1849 99),Z5459,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u65 Z452 65),Z3304,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u11 Z1360 11),Z4857,(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨Z2048,Z5603,Z2048,Z2048⟩,Z2810⟩,⟨⟨Z715,Z3522,Z715,Z715⟩,⟨Z1519,Z5209,Z1519,Z1519⟩,⟨Z2263,Z5728,Z2263,Z2263⟩,(R u113 Z2934 113)⟩,⟨⟨Z988,Z3818,Z988,Z988⟩,⟨Z1594,Z5309,Z1594,Z1594⟩,⟨Z2455,Z5836,Z2455,Z2455⟩,Z3069⟩⟩,⟨⟨⟨Z277,Z3252,Z277,Z277⟩,⟨(R Z1256 u17 17),Z4606,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u34 Z1937 34),Z5480,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u11 Z525 11),Z3323,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u84 Z1425 84),(R Z4886 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2064,(R Z5634 u106 106),Z2064,Z2064⟩,Z2831⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z3609,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨Z1541,Z5238,Z1541,Z1541⟩,⟨(R Z2289 u106 106),(R Z5754 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z2983⟩,⟨⟨(R u84 Z1016 84),Z3849,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1618,Z5346,Z1618,Z1618⟩,⟨Z2479,Z5860,Z2479,Z2479⟩,Z3097⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3269,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1292,Z4771,Z1292,Z1292⟩,⟨Z1977,Z5501,Z1977,Z1977⟩,Z2760⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z3385,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u21 Z1464 21),Z5100,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2081,Z5653,Z2081,Z2081⟩,Z2861⟩,⟨⟨(R u76 Z804 76),Z3690,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1557,Z5264,Z1557,Z1557⟩,⟨(R u109 Z2326 109),Z5777,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3021⟩,⟨⟨(R u21 Z1082 21),Z3882,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨Z1654,Z5409,Z1654,Z1654⟩,⟨(R u113 Z2506 113),Z5884,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3173,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z3890,Z1102,Z1102⟩,⟨(R u34 Z1723 34),Z5416,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2515 113),Z5889,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u7 (R Z325 u3 3) 7),Z3274,(R u7 (R Z325 u3 3) 7),(R u7 (R Z325 u3 3) 7)⟩,⟨Z1307,Z4779,Z1307,Z1307⟩,⟨(R Z1998 u35 35),Z5506,(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2769⟩,⟨⟨(R u109 Z648 109),Z3412,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1479,Z5129,Z1479,Z1479⟩,⟨(R u34 Z2144 34),Z5664,(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z2868⟩,⟨⟨(R u76 Z810 76),Z3703,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1564,(R Z5270 u106 106),Z1564,Z1564⟩,⟨(R u45 Z2333 45),Z5784,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3201,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1144 21),Z4274,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u99 Z1809 99),Z5448,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u49 Z2586 49)⟩,⟨⟨(R Z403 u71 71),Z3290,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1335,Z4812,Z1335,Z1335⟩,⟨Z2037,(R Z5571 u106 106),Z2037,Z2037⟩,Z2785⟩,⟨⟨Z699,Z3471,Z699,Z699⟩,⟨Z1507,(R Z5177 u106 106),Z1507,Z1507⟩,⟨Z2242,Z5704,Z2242,Z2242⟩,Z2892⟩,⟨⟨(R u20 Z897 20),Z3767,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1583,(R Z5294 u106 106),Z1583,Z1583⟩,⟨(R u109 Z2420 109),Z5812,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3050⟩⟩,⟨⟨⟨Z258,Z3234,Z258,Z258⟩,⟨(R u84 Z1219 84),Z4450,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1870 u98 98),Z5464,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z480 u12 12),Z3312,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1380,Z4865,Z1380,Z1380⟩,⟨Z2053,Z5617,Z2053,Z2053⟩,Z2816⟩,⟨⟨Z721,Z3555,Z721,Z721⟩,⟨Z1525,Z5214,Z1525,Z1525⟩,⟨(R Z2268 u12 12),(R Z5737 u106 106),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2958⟩,⟨⟨(R u20 Z1005 20),Z3824,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1599,Z5316,Z1599,Z1599⟩,⟨Z2466,(R Z5846 u106 106),Z2466,Z2466⟩,Z3081⟩⟩,⟨⟨⟨Z289,Z3258,Z289,Z289⟩,⟨Z1262,(R Z4662 u106 106),Z1262,Z1262⟩,⟨Z1960,Z5486,Z1960,Z1960⟩,(R Z2731 u85 85)⟩,⟨⟨(R (R u11 (R Z536 u3 3) 11) u12 12),Z3328,(R (R u11 (R Z536 u3 3) 11) u12 12),(R (R u11 (R Z536 u3 3) 11) u12 12)⟩,⟨(R u84 Z1435 84),Z4898,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2069,Z5639,Z2069,Z2069⟩,Z2836⟩,⟨⟨Z781,Z3615,Z781,Z781⟩,⟨Z1546,Z5243,Z1546,Z1546⟩,⟨(R u109 Z2315 109),Z5760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z2996 u106 106)⟩,⟨⟨(R u84 Z1021 84),Z3855,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1634,Z5365,Z1634,Z1634⟩,⟨Z2484,Z5866,Z2484,Z2484⟩,Z3103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3185,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z4030,Z1119,Z1119⟩,⟨(R u34 Z1729 34),Z5434,(R u34 Z1729 34),(R u34 Z1729 34)⟩,Z2522⟩,⟨⟨(R u7 Z357 7),Z3278,(R u7 Z357 7),(R u7 Z357 7)⟩,⟨Z1319,Z4784,Z1319,Z1319⟩,⟨(R u99 Z2009 99),(R Z5514 u106 106),(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2773⟩,⟨⟨(R u109 Z660 109),Z3418,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1494 u85 85),Z5145,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u34 Z2153 34),Z5677,(R u34 Z2153 34),(R u34 Z2153 34)⟩,Z2872⟩,⟨⟨(R u76 Z816 76),Z3729,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1570,Z5275,Z1570,Z1570⟩,⟨(R u109 Z2363 109),Z5793,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3032⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3205,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1173,Z4326,Z1173,Z1173⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5452,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3295,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1340,Z4838,Z1340,Z1340⟩,⟨Z2041,Z5582,Z2041,Z2041⟩,Z2794⟩,⟨⟨Z705,Z3498,Z705,Z705⟩,⟨Z1512,Z5191,Z1512,Z1512⟩,⟨Z2247,Z5713,Z2247,Z2247⟩,(R u49 Z2908 49)⟩,⟨⟨Z934,Z3774,Z934,Z934⟩,⟨Z1587,Z5300,Z1587,Z1587⟩,⟨(R u109 Z2424 109),(R Z5819 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3055⟩⟩,⟨⟨⟨Z267,Z3242,Z267,Z267⟩,⟨(R u84 Z1226 84),Z4514,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u109 Z1906 109),Z5469,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u76 Z486 76),Z3316,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1390 u75 75),Z4871,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2057,Z5622,Z2057,Z2057⟩,Z2821⟩,⟨⟨(R u7 Z732 7),Z3561,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1531,Z5218,Z1531,Z1531⟩,⟨Z2276,Z5745,Z2276,Z2276⟩,Z2968⟩,⟨⟨(R u84 Z1009 84),Z3829,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1603,Z5323,Z1603,Z1603⟩,⟨Z2470,(R Z5851 u106 106),Z2470,Z2470⟩,Z3085⟩⟩,⟨⟨⟨Z296,Z3262,Z296,Z296⟩,⟨Z1274,Z4702,Z1274,Z1274⟩,⟨Z1970,(R Z5492 u106 106),Z1970,Z1970⟩,Z2748⟩,⟨⟨(R u76 Z603 76),Z3373,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,Z5064,Z1447,Z1447⟩,⟨Z2074,Z5643,Z2074,Z2074⟩,Z2840⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,⟨Z1550,Z5248,Z1550,Z1550⟩,⟨(R u109 Z2319 109),(R Z5769 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3005⟩,⟨⟨(R u21 (R (R Z1044 u5 5) u17 17) 21),Z3861,(R u21 (R (R Z1044 u5 5) u17 17) 21),(R u21 (R (R Z1044 u5 5) u17 17) 21)⟩,⟨Z1641,Z5369,Z1641,Z1641⟩,⟨(R u49 Z2490 49),Z5871,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3191,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u85 85),Z4194,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5440,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u113 Z2549 113)⟩,⟨⟨Z379,Z3282,Z379,Z379⟩,⟨Z1323,Z4801,Z1323,Z1323⟩,⟨(R Z2027 u71 71),(R Z5544 u106 106),(R Z2027 u71 71),(R Z2027 u71 71)⟩,Z2777⟩,⟨⟨Z671,Z3425,Z671,Z671⟩,⟨(R Z1498 u85 85),(R Z5158 u106 106),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u99 Z2217 99),(R Z5689 u106 106),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2880⟩,⟨⟨(R u76 Z820 76),Z3738,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1575,Z5281,Z1575,Z1575⟩,⟨(R u45 Z2383 45),(R Z5798 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3038⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3209,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1180 u71 71),Z4366,(R Z1180 u71 71),(R Z1180 u71 71)⟩,⟨(R u34 Z1832 34),Z5456,(R u34 Z1832 34),(R u34 Z1832 34)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z440 65),Z3299,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z4854,Z1354,Z1354⟩,⟨Z2045,Z5597,Z2045,Z2045⟩,Z2807⟩,⟨⟨Z711,Z3517,Z711,Z711⟩,⟨Z1516,Z5205,Z1516,Z1516⟩,⟨Z2254,Z5721,Z2254,Z2254⟩,(R u113 Z2928 113)⟩,⟨⟨(R u84 Z969 84),Z3814,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1591,Z5305,Z1591,Z1591⟩,⟨Z2452,Z5832,Z2452,Z2452⟩,Z3065⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3246,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1236,Z4574,Z1236,Z1236⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,(R u49 Z2682 49)⟩,⟨⟨(R u76 Z499 76),Z3320,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u20 Z1396 20),Z4879,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2061,Z5631,Z2061,Z2061⟩,Z2828⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z3604,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1537,Z5223,Z1537,Z1537⟩,⟨(R u76 Z2286 76),Z5749,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z2972⟩,⟨⟨(R u84 Z1013 84),Z3845,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1609,Z5329,Z1609,Z1609⟩,⟨Z2475,Z5856,Z2475,Z2475⟩,Z3091⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3266,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1286,Z4764,Z1286,Z1286⟩,⟨Z1974,Z5497,Z1974,Z1974⟩,Z2757⟩,⟨⟨(R u76 Z610 76),Z3380,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u21 Z1455 21),Z5091,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2078,Z5649,Z2078,Z2078⟩,Z2848⟩,⟨⟨Z801,Z3654,Z801,Z801⟩,⟨Z1554,Z5260,Z1554,Z1554⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3016⟩,⟨⟨(R u21 (R (R Z1049 u5 5) u17 17) 21),Z3875,(R u21 (R (R Z1049 u5 5) u17 17) 21),(R u21 (R (R Z1049 u5 5) u17 17) 21)⟩,⟨Z1648,(R Z5375 u106 106),Z1648,Z1648⟩,⟨(R u49 Z2496 49),Z5879,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3197,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z4258,Z1129,Z1129⟩,⟨(R u99 Z1796 99),Z5444,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2557 113)⟩,⟨⟨Z395,Z3286,Z395,Z395⟩,⟨Z1330,Z4808,Z1330,Z1330⟩,⟨Z2033,Z5561,Z2033,Z2033⟩,Z2781⟩,⟨⟨Z688,Z3452,Z688,Z688⟩,⟨Z1502,Z5168,Z1502,Z1502⟩,⟨(R u99 Z2223 99),Z5697,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2888⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3761,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z5287,Z1579,Z1579⟩,⟨(R u109 Z2410 109),Z5807,(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3218,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1209 84),Z4422,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 Z1850 99),Z5460,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u20 Z2646 20)⟩,⟨⟨(R Z455 u75 75),Z3306,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1368,Z4858,Z1368,Z1368⟩,⟨Z2049,Z5609,Z2049,Z2049⟩,Z2811⟩,⟨⟨Z716,Z3524,Z716,Z716⟩,⟨Z1520,Z5210,Z1520,Z1520⟩,⟨(R Z2264 u12 12),Z5729,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u20 Z1000 20),Z3820,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1595,Z5310,Z1595,Z1595⟩,⟨Z2456,(R Z5839 u106 106),Z2456,Z2456⟩,Z3073⟩⟩,⟨⟨⟨Z283,Z3254,Z283,Z283⟩,⟨(R Z1257 u17 17),Z4618,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1940,(R Z5481 u106 106),Z1940,Z1940⟩,(R u113 Z2712 113)⟩,⟨⟨(R u11 Z528 11),Z3324,(R u11 Z528 11),(R u11 Z528 11)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4894,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2065,(R Z5635 u106 106),Z2065,Z2065⟩,Z2832⟩,⟨⟨(R (R Z776 u71 71) u75 75),Z3610,(R (R Z776 u71 71) u75 75),(R (R Z776 u71 71) u75 75)⟩,⟨Z1542,Z5239,Z1542,Z1542⟩,⟨(R u45 Z2297 45),Z5756,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2985⟩,⟨⟨(R u84 Z1017 84),Z3850,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1622,Z5352,Z1622,Z1622⟩,⟨Z2480,Z5861,Z2480,Z2480⟩,Z3099⟩⟩,⟨⟨⟨(R u7 (R (R Z321 u3 3) u5 5) 7),Z3270,(R u7 (R (R Z321 u3 3) u5 5) 7),(R u7 (R (R Z321 u3 3) u5 5) 7)⟩,⟨Z1294,Z4772,Z1294,Z1294⟩,⟨(R u7 Z1981 7),Z5502,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2762⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z3386,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u21 Z1465 21),Z5101,(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨Z2082,Z5654,Z2082,Z2082⟩,Z2862⟩,⟨⟨Z805,Z3691,Z805,Z805⟩,⟨Z1559,Z5265,Z1559,Z1559⟩,⟨(R u109 Z2327 109),Z5779,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3022⟩,⟨⟨(R u21 Z1084 21),Z3885,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1655,Z5410,Z1655,Z1655⟩,⟨(R u113 Z2507 113),Z5885,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3153⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p525267 ok525267)
