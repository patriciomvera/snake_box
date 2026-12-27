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
private def s530008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304359002337) (lf 90117) (lf 90117)) (node (lf 1450151) (lf 7084387479601361141788) (lf 1450151) (lf 1450151)) (node (lf 141300197744829) (lf 9372026971011221946454) (lf 141300197744829) (lf 141300197744829)) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 3326251) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 9150666011339979096094) (lf 11879702701) (lf 11879702701)) (lf 16040714383) (lf 13577380161132188991536)) (node (node (lf 10182981059645553156114) (lf 3260783) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 135801968418983) (lf 9371810776238875213870) (lf 135801968418983) (lf 135801968418983)) (lf 14564384969) (lf 140204444672215)) (node (node (lf 2214846479) (lf 1144037461594194016) (lf 2214846479) (lf 2214846479)) (node (lf 139100905971869) (lf 918839882737614912) (lf 139100905971869) (lf 139100905971869)) (lf 942181) (lf 141304224653501))) (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 7181033517) (lf 9372026939125384740892) (lf 7181033517) (lf 7181033517)) (node (lf 5704884297) (lf 1540156) (lf 5704884297) (lf 5704884297)) (lf 139104127393965)) (node (node (lf 9961593105864873607183) (lf 3211583) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 11289668611578937106450) (lf 9297996777246626889772) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 15101173905) (lf 7852679219)) (node (node (lf 152837888065554) (lf 3228023) (lf 152837888065554) (lf 152837888065554)) (node (lf 1531963) (lf 9371954891426951331886) (lf 1531963) (lf 1531963)) (lf 2056415) (lf 2039929)) (node (node (lf 999903581552459918) (lf 7084324422609508073488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956079) (lf 8855446067257749012544) (lf 69823350956079) (lf 69823350956079)) (lf 1990851) (lf 69827243663423))) (node (node (node (lf 4899086345) (lf 3244303) (lf 4899086345) (lf 4899086345)) (node (lf 130304812916909) (lf 7379517371482252951582) (lf 130304812916909) (lf 130304812916909)) (lf 1468229559387799624) (lf 110621361578709332567834702)) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 9371864818334892130348) (lf 64325524299797) (lf 64325524299797)) (lf 5973385237) (lf 66528305913909)) (node (node (lf 2080595979) (lf 3309953) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998078618) (lf 9372062981116543303732) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353181) (lf 141303956299961)) (node (node (lf 106113677910173) (lf 9371810759746200797200) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691405495) (lf 1080973869248577608) (lf 106115691405495) (lf 106115691405495)) (lf 909415) (lf 9445881521099734106334))) (node (node (node (lf 10403045515) (lf 3326231) (lf 10403045515) (lf 10403045515)) (node (lf 61027123585039) (lf 900806792530427934) (lf 61027123585039) (lf 61027123585039)) (lf 7315497035) (lf 131407143362735)) (node (node (lf 11879456909) (lf 3514795) (lf 11879456909) (lf 11879456909)) (node (lf 134702859460757) (lf 7527109347266800336942) (lf 134702859460757) (lf 134702859460757)) (lf 53332287348821) (lf 1135041812513980596)) (node (node (lf 103914386186381) (lf 900827140340645946) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 9371810782835944980538) (lf 106115557187757) (lf 106115557187757)) (lf 12986944728738600517664) (lf 17114816699)) (node (node (lf 3020201989) (lf 7379409283991684235292) (lf 3020201989) (lf 3020201989)) (node (lf 140200551833775) (lf 9372026965513663807564) (lf 140200551833775) (lf 140200551833775)) (lf 9150666052579048063176) (lf 70926889590897)))) (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 1106053) (lf 1106053)) (node (lf 1450149) (lf 8265006121918684200988) (lf 1450149) (lf 1450149)) (node (lf 106115557105825) (lf 9298240000213807661152) (lf 106115557105825) (lf 106115557105825)) (lf 110016824881924623630434348)) (node (node (lf 7527046280383705464964) (lf 3227955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 9372080983420424912926) (lf 12953460909) (lf 12953460909)) (lf 16174932173) (lf 132507192107185)) (node (node (lf 10537312403) (lf 3375473) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974287311014) (lf 8855355985369596788782) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16711950553) (lf 136905775308983)) (node (node (lf 86441664369572614550798350) (lf 6420169578360718196752) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9298023808194401697948) (lf 927847081992372288) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1594336947366314084) (lf 139104664395965))) (node (node (node (lf 73733) (lf 3293443) (lf 73733) (lf 73733)) (node (lf 1342104577880981514) (lf 8855211861385427648542) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5704851461) (lf 1949806) (lf 5704851461) (lf 5704851461)) (lf 9298240007368015970476)) (node (node (lf 113811198713999) (lf 3350935) (lf 113811198713999) (lf 113811198713999)) (node (lf 11289920815357227327506) (lf 864785692092792876) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 16174882961) (lf 16846332147)) (node (node (lf 12416458901) (lf 3342711) (lf 12416458901) (lf 12416458901)) (node (lf 4228341811) (lf 9298276001523035996206) (lf 4228341811) (lf 4228341811)) (lf 2056395) (lf 70926621122649)) (node (node (lf 35736342749201) (lf 7084333429808762830864) (lf 35736342749201) (lf 35736342749201)) (node (lf 34638576082975) (lf 9150666030031676768320) (lf 34638576082975) (lf 34638576082975)) (lf 7852630117) (lf 115457138711701987074490430))) (node (node (node (lf 1187977) (lf 3457297) (lf 1187977) (lf 1187977)) (node (lf 130303739076749) (lf 7379535385880762466334) (lf 130303739076749) (lf 130303739076749)) (lf 179227241136206) (lf 110621361578709332299202606)) (node (node (lf 10035244966473436872712) (lf 3211609) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 134702591025331) (lf 9298167914032467279916) (lf 134702591025331) (lf 134702591025331)) (lf 1761367) (lf 112434676557187077582258228)) (node (node (lf 10671579275) (lf 878307491057238046) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860085) (lf 9298023804341949300790) (lf 68723570860085) (lf 68723570860085)) (lf 8523604047) (lf 141303956283609)) (node (node (lf 15100813471) (lf 8855355968876922372112) (lf 15100813471) (lf 15100813471)) (node (lf 106115691372703) (lf 9298122893429356281928) (lf 106115691372703) (lf 106115691372703)) (lf 16577798375) (lf 9445881518900173848766))) (node (node (node (lf 24740957921293) (lf 3211553) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 9298059819944828796958) (lf 105015105872015) (lf 105015105872015)) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 3260771) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8855274920576303972398) (lf 1499191) (lf 1499191)) (lf 66526963769429) (lf 69827109511223)) (node (node (lf 121506840682637) (lf 963877535526600768) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399665309) (lf 9150593969139103825978) (lf 103916399665309) (lf 103916399665309)) (lf 15101321433) (lf 70926889558077)) (node (node (lf 12148056197) (lf 6862963500321660567580) (lf 12148056197) (lf 12148056197)) (node (lf 9371810785588751548590) (lf 9150593980134220103758) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 909419) (lf 70926889525313)))) (node (node (node (node (lf 1597573) (lf 9482770506747171569856) (lf 1597573) (lf 1597573)) (node (lf 1515697) (lf 9371810766343270563868) (lf 1515697) (lf 1515697)) (node (lf 7121298999747529801888) (lf 9298276037806919712880) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057873069)) (node (node (lf 1171471) (lf 3473717) (lf 1171471) (lf 1171471)) (node (lf 16174817457) (lf 8264925065921484406828) (lf 16174817457) (lf 16174817457)) (lf 13893181585) (lf 16175177961)) (node (node (lf 12147925125) (lf 3178869) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 8855364992568851546158) (lf 12953526455) (lf 12953526455)) (lf 1007643) (lf 140204310192311)) (node (node (lf 122606352326799) (lf 6420178585559972954128) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 9298086860234290741312) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 9445872513900345000124))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 1342130966965370890) (lf 783713202218582046) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 1459212463857270788) (lf 62129856929871)) (node (node (lf 113810124955783) (lf 3227973) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061901273753084066) (lf 9150449846254446313516) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1080987069697327248) (lf 16577880243)) (node (node (lf 14563942537) (lf 3219847) (lf 14563942537) (lf 14563942537)) (node (lf 103916399648923) (lf 9298023803242437673012) (lf 103916399648923) (lf 103916399648923)) (lf 6510321749) (lf 113643749955258445145505848)) (node (node (lf 53330676293649) (lf 9150368766067990708240) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823216672799) (lf 9372062987713613070400) (lf 69823216672799) (lf 69823216672799)) (lf 16443580645) (lf 141304358953151))) (node (node (node (lf 1006739467) (lf 3277077) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693858444) (lf 864777995511398430) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14564270217) (lf 140203907735759)) (node (node (lf 9731956877) (lf 3342681) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 9298276000423524368428) (lf 99517816152213) (lf 99517816152213)) (lf 974935) (lf 139104933028083)) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 9372026953419035902006) (lf 68723570810925) (lf 68723570810925)) (lf 14967038111) (lf 9445854497302006923448)) (node (node (lf 15100813469) (lf 1116971880478834704) (lf 15100813469) (lf 15100813469)) (node (lf 140200686117023) (lf 9372026963314640552008) (lf 140200686117023) (lf 140200686117023)) (lf 1108016365787996326) (lf 70927023841377))) (node (node (node (lf 80999653353768227677749252) (lf 3326241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780697969049742) (lf 8855355976573503766558) (lf 855780697969049742) (lf 855780697969049742)) (lf 1062970472097464460) (lf 1974385)) (node (node (lf 14161191059) (lf 3195245) (lf 14161191059) (lf 14161191059)) (node (lf 3691405351) (lf 7379562416274619760686) (lf 3691405351) (lf 3691405351)) (lf 12691792317210438565960) (lf 113039213253971786519593014)) (node (node (lf 121508719730829) (lf 1135012670153392192) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 900825484228100160) (lf 139100906021021) (lf 139100906021021)) (lf 15101304993) (lf 141304224768237)) (node (node (lf 12282290311) (lf 9297933718055750565916) (lf 12282290311) (lf 12282290311)) (node (lf 9371806279240076607646) (lf 1144031961552699476) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16846282987) (lf 70926620958785)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 1908921) (lf 9371864809538799108124) (lf 1908921) (lf 1908921)) (node (lf 9445602264933327044768) (lf 1163278) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104396091597)) (node (node (lf 43433863667727) (lf 3277117) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 7084360466799689891884) (lf 32439284441139) (lf 32439284441139)) (lf 15101173961) (lf 17248952497)) (node (node (lf 5838921747) (lf 3309941) (lf 5838921747) (lf 5838921747)) (node (lf 1515701) (lf 9371909855430677545006) (lf 1515701) (lf 1515701)) (lf 2056413) (lf 9372063017957968232630)) (node (node (lf 999887088878043278) (lf 7895918111459421437968) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 35738356211759) (lf 1135012667535818816) (lf 35738356211759) (lf 35738356211759)) (lf 1892515) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3293453) (lf 11074183301) (lf 11074183301)) (node (lf 7315234829) (lf 9150368773764572102686) (lf 7315234829) (lf 7315234829)) (lf 5839118409) (lf 62129856700463)) (node (node (lf 7600842263877932630150) (lf 3162439) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 7896107278036934131756) (lf 1482805) (lf 1482805)) (lf 14430134419) (lf 68727597867123)) (node (node (lf 118759605043336) (lf 3178881) (lf 118759605043336) (lf 118759605043336)) (node (lf 855787295844221082) (lf 1116991671688134708) (lf 855787295844221082) (lf 855787295844221082)) (lf 16980386013) (lf 136905775554777)) (node (node (lf 87046201075363972919820304) (lf 8265006115321614434320) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96114251527134608856891422) (lf 927851480038883400) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1099008067021611172) (lf 140204578824383))) (node (node (node (lf 614411) (lf 3211543) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 9298023791147809767454) (lf 1433647) (lf 1433647)) (lf 15772262603) (lf 140203773485231)) (node (node (lf 11879456911) (lf 3375457) (lf 11879456911) (lf 11879456911)) (node (lf 134702859493557) (lf 8264961095818015064110) (lf 134702859493557) (lf 134702859493557)) (lf 135254427492562) (lf 1135043461982863588)) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919622172) (lf 864793388674187322) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9371954918370892693662) (lf 16980599027)) (node (node (lf 8265006124671624773776) (lf 9372026932528314974224) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911243935) (lf 9150593979034708475980) (lf 105015911243935) (lf 105015911243935)) (lf 16712016101) (lf 70927023808577))) (node (node (node (lf 112709673787531) (lf 3195179) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 1134993975838146590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16040714443) (lf 70926084186161)) (node (node (lf 29139004465157) (lf 3342701) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669491) (lf 8265006131814288850990) (lf 135802102669491) (lf 135802102669491)) (lf 123709622509769) (lf 113039213249465437307715638)) (node (node (lf 8117414157133615939724) (lf 109964249694280) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472877) (lf 9150485886046581620800) (lf 139101174472877) (lf 139101174472877)) (lf 17248821409) (lf 139105067180221)) (node (node (lf 466953) (lf 8264925057125391384604) (lf 466953) (lf 466953)) (node (lf 70922862583841) (lf 1135039055815114836) (lf 70922862583841) (lf 70922862583841)) (lf 62129722712141) (lf 116061638510497148122693696))))) (node (node (node (node (node (lf 155653) (lf 141304358969569) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 7379562406379015110684) (lf 1515687) (lf 1515687)) (node (lf 141300197744817) (lf 9372062999808240975958) (lf 141300197744817) (lf 141300197744817)) (lf 110016824881924623630630988)) (node (node (lf 112711552966797) (lf 3440941) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 9298239963929923944478) (lf 12953460911) (lf 12953460911)) (lf 1071978770998050958) (lf 132507192107241)) (node (node (lf 10182981059645083369476) (lf 3285391) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 7600959373956556062766) (lf 135802505322663) (lf 135802505322663)) (lf 16711885015) (lf 140204444672183)) (node (node (lf 4228128799) (lf 1144037463741677664) (lf 4228128799) (lf 4228128799)) (node (lf 139100905906333) (lf 8855355995265201438784) (lf 139100905906333) (lf 139100905906333)) (lf 876647) (lf 141304224522429))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 3959791627) (lf 9372062967922403770396) (lf 3959791627) (lf 3959791627)) (node (lf 6778626121) (lf 1556542) (lf 6778626121) (lf 6778626121)) (lf 9298240007368016167116)) (node (node (lf 9961593105864873598986) (lf 3244351) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11289920815357227335731) (lf 7379562415175108132908) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 16174915729) (lf 7986896947)) (node (node (lf 152837888065566) (lf 3252619) (lf 152837888065566) (lf 152837888065566)) (node (lf 34638710399027) (lf 9150666020136072118318) (lf 34638710399027) (lf 34638710399027)) (lf 1826971) (lf 70926621139061)) (node (node (lf 1318945) (lf 8855211853688846254096) (lf 1318945) (lf 1318945)) (node (lf 69823350956063) (lf 9150593972437638709312) (lf 69823350956063) (lf 69823350956063)) (lf 1990819) (lf 69826975227967))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 7527091324072197799966) (lf 130304007577741) (lf 130304007577741)) (lf 179226167328840) (lf 110621361578709332567834670)) (node (node (lf 18143082831885) (lf 3342663) (lf 18143082831885) (lf 18143082831885)) (node (lf 93091568025198314593222676) (lf 9298086849239174463532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 64327403610133) (lf 68727329169461)) (node (node (lf 10671595675) (lf 3342721) (lf 10671595675) (lf 10671595675)) (node (lf 1548349) (lf 7084387493895012302902) (lf 1548349) (lf 1548349)) (lf 1135030266232406172) (lf 136905775456473)) (node (node (lf 123705863954589) (lf 900799095949033488) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405471) (lf 1117002666804412488) (lf 106115691405471) (lf 106115691405471)) (lf 7449927719) (lf 9445881521099734106302))) (node (node (node (lf 13624270987) (lf 3359007) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 8265042151815214858270) (lf 105015240155279) (lf 105015240155279)) (lf 7315496973) (lf 140203773255855)) (node (node (lf 11879587985) (lf 3162467) (lf 11879587985) (lf 11879587985)) (node (lf 134702322458773) (lf 837765193840148526) (lf 134702322458773) (lf 134702322458773)) (lf 48934106603593) (lf 1135043461982748852)) (node (node (lf 88521223348365) (lf 900825489529700416) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 9371864826031473524794) (lf 106115557187741) (lf 106115557187741)) (lf 12987084341976450695200) (lf 9372081034555501134010)) (node (node (lf 12148121765) (lf 7600770212876601507868) (lf 12148121765) (lf 12148121765)) (node (lf 140200551833759) (lf 9372062994310682837068) (lf 140200551833759) (lf 140200551833759)) (lf 1925227) (lf 70926889590881)))) (node (node (node (node (lf 1138821) (lf 141304224751841) (lf 1138821) (lf 1138821)) (node (lf 1515685) (lf 8855301932278463594524) (lf 1515685) (lf 1515685)) (node (lf 141300197728433) (lf 9372026976508780085344) (lf 141300197728433) (lf 141300197728433)) (lf 110016824868412175078228012)) (node (node (lf 7527046286980976582794) (lf 3277107) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 6862972516317008347180) (lf 11879686289) (lf 11879686289)) (lf 13893214353) (lf 16175194345)) (node (node (lf 12147925139) (lf 3457393) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 9371864819434403758126) (lf 3825655861) (lf 3825655861)) (lf 16711885001) (lf 140204310421719)) (node (node (lf 88521357615247) (lf 8264843985735028801552) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401632412) (lf 8265069192104676802624) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1892581) (lf 139104127525053))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966965370924) (lf 6862972508620426952734) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6778691661) (lf 1998964) (lf 6778691661) (lf 6778691661)) (lf 9298226494919463764140)) (node (node (lf 96217938911371) (lf 3547567) (lf 96217938911371) (lf 96217938911371)) (node (lf 102816619602099) (lf 7896071249239915102252) (lf 102816619602099) (lf 102816619602099)) (lf 1080987069697327304) (lf 16443662515)) (node (node (lf 14563942549) (lf 3424633) (lf 14563942549) (lf 14563942549)) (node (lf 105016045559987) (lf 9372062977818008420398) (lf 105016045559987) (lf 105016045559987)) (lf 1663131) (lf 70926621122617)) (node (node (lf 53328528793617) (lf 7527055287578597376016) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705567) (lf 9298239982621621616704) (lf 69823216705567) (lf 69823216705567)) (lf 893029) (lf 141304358985975))) (node (node (node (lf 13490069641) (lf 3178773) (lf 13490069641) (lf 13490069641)) (node (lf 130304812884109) (lf 8855274911780210950174) (lf 130304812884109) (lf 130304812884109)) (lf 1646665) (lf 110621361574202983892762670)) (node (node (lf 10035244966473436856328) (lf 3227993) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 103915996995749) (lf 9371954890327439704108) (lf 103915996995749) (lf 103915996995749)) (lf 7986683991) (lf 112434528969722038816768052)) (node (node (lf 12550660251) (lf 1144003926154002462) (lf 12550660251) (lf 12550660251)) (node (lf 33539064438813) (lf 7896107283534492270646) (lf 33539064438813) (lf 33539064438813)) (lf 17114603743) (lf 141303956283577)) (node (node (lf 123708011454623) (lf 9371864802941729341456) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 9371909869724328706120) (lf 140200686117047) (lf 140200686117047)) (lf 16577847527) (lf 9408965512754617893054))) (node (node (node (lf 42333143965709) (lf 3244321) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746023) (lf 9371846796239801221150) (lf 131404458746023) (lf 131404458746023)) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 417811) (lf 3309923) (lf 417811) (lf 417811)) (node (lf 3825655859) (lf 9150422825756193669166) (lf 3825655859) (lf 3825655859)) (lf 66526426865737) (lf 66528440148023)) (node (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 9372026955618059157562) (lf 139100906021045) (lf 139100906021045)) (lf 17248821471) (lf 70926889492541)) (node (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751548574) (lf 9150666037728258162766) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16040960235) (lf 70926889394241)))) (node (node (node (node (lf 1138823) (lf 9482770506746634698944) (lf 1138823) (lf 1138823)) (node (lf 1450121) (lf 8855337961075482624028) (lf 1450121) (lf 1450121)) (node (lf 9445602264933595545776) (lf 9372063014101892137072) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127639757)) (node (node (lf 25840603766799) (lf 3178813) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 9297942734051098345516) (lf 16174686353) (lf 16174686353)) (lf 16175079631) (lf 17248952557)) (node (node (lf 810733704834072708) (lf 3195253) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515703) (lf 9371873826633658515502) (lf 1515703) (lf 1515703)) (lf 104576584825608356753915930) (lf 135805189939383)) (node (node (lf 105014032031887) (lf 6715326490739862650896) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244535) (lf 1008911876090396736) (lf 35738356244535) (lf 35738356244535)) (lf 1925351) (lf 9445872513899808129212))) (node (node (node (lf 9463472261) (lf 3195149) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (lf 1459221259950292996) (lf 62129856897103)) (node (node (lf 113811198828687) (lf 3260741) (lf 113811198828687) (lf 113811198828687)) (node (lf 8929043885775664726162) (lf 9298023798844391161900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1080987069697294480) (lf 16846315699)) (node (node (lf 14564139169) (lf 3359103) (lf 14564139169) (lf 14564139169)) (node (lf 138001394393267) (lf 7600959377255090946100) (lf 138001394393267) (lf 138001394393267)) (lf 6510321741) (lf 113643749955257345633878072)) (node (node (lf 10625612834976808796176) (lf 9297942718657935556624) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216607263) (lf 9372081002112122585152) (lf 69823216607263) (lf 69823216607263)) (lf 16443613413) (lf 141304358887615))) (node (node (node (lf 106507) (lf 3293461) (lf 106507) (lf 106507)) (node (lf 1062952877965025420) (lf 8265006123018195828766) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 127557845983368) (lf 140203907735727)) (node (node (lf 9731956873) (lf 3440987) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573477) (lf 9372062976718496792620) (lf 134702322573477) (lf 134702322573477)) (lf 135804250415315) (lf 139104664576181)) (node (node (lf 18143888187405) (lf 837765199141748782) (lf 18143888187405) (lf 18143888187405)) (node (lf 95507501207548606221221916) (lf 9372080996614564446262) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 17114587343) (lf 9445854496202495295672)) (node (node (lf 123708011454621) (lf 9150548910053085855760) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309487) (lf 9372062992111659581512) (lf 105015911309487) (lf 105015911309487)) (lf 8121098345) (lf 70927023841345))) (node (node (node (lf 81000833945388945089052676) (lf 3424553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731410598) (lf 9298077834343338311710) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1695823) (lf 70926084202605)) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (node (lf 7986405427) (lf 7527136368864564609070) (lf 7986405427) (lf 7986405427)) (lf 12691900403601495457864) (lf 113039213253971786519461942)) (node (node (lf 6936696433977169445004) (lf 1135014321366990912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557138605) (lf 7896107289032050409536) (lf 106115557138605) (lf 106115557138605)) (lf 17248821465) (lf 141304224768189)) (node (node (lf 8486322024707295297670) (lf 9371720694350722990108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 1080987063388209236) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 70926084087873)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 8560118009300832780424) (lf 1080949679992766492) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 9445602263833815416992) (lf 1212436) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104396091565)) (node (node (lf 9961448981879765196810) (lf 3309885) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 63225610018867) (lf 7084369473998944649260) (lf 63225610018867) (lf 63225610018867)) (lf 16174915785) (lf 9445818464107210014896)) (node (node (lf 5838921759) (lf 3342709) (lf 5838921759) (lf 5838921759)) (node (lf 1581241) (lf 8855446057362144362542) (lf 1581241) (lf 1581241)) (lf 1810587) (lf 9150697582724241866934)) (node (node (lf 999903581619609754) (lf 8855148803294062952464) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 35738356211743) (lf 1144019866924777536) (lf 35738356211743) (lf 35738356211743)) (lf 1990891) (lf 70927023792239))) (node (node (node (lf 9597689991) (lf 3326221) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 9297942726354516951070) (lf 59927477723149) (lf 59927477723149)) (lf 6912860233) (lf 69826438324303)) (node (node (lf 7600842271574581174410) (lf 3211591) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661834773) (lf 9298059827641410191404) (lf 33538661834773) (lf 33538661834773)) (lf 1089988771729391762) (lf 66528306159701)) (node (node (lf 118759605141640) (lf 3211649) (lf 118759605141640) (lf 118759605141640)) (node (lf 1126004373065261234) (lf 9150593965840568942644) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15101304989) (lf 136905775554745)) (node (node (lf 10625756967207516225552) (lf 8855301925681393827856) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251527134608856825886) (lf 9298086864632337252424) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1892455) (lf 140204310388959))) (node (node (node (lf 9597722763) (lf 3227927) (lf 9597722763) (lf 9597722763)) (node (lf 4228243471) (lf 9371810767442782191646) (lf 4228243471) (lf 4228243471)) (lf 13893197963) (lf 131407411798191)) (node (node (lf 9731940489) (lf 3440993) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025301) (lf 9297978763947629002798) (lf 134702591025301) (lf 134702591025301)) (lf 135254830153943) (lf 9298276040563618513076)) (node (node (lf 88521223397517) (lf 900819991971561526) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714816837451367415836) (lf 8265006138411358617658) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1843297) (lf 16980599019)) (node (node (lf 1351843) (lf 9372062961325334003728) (lf 1351843) (lf 1351843)) (node (lf 140200551866543) (lf 9371954907919625748556) (lf 140200551866543) (lf 140200551866543)) (lf 15638241481) (lf 70927023743073))) (node (node (node (lf 112710479093899) (lf 3244331) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 9371909846634584522782) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13893197967) (lf 13577380161132323242088)) (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 8855301942174068244526) (lf 135802505339063) (lf 135802505339063)) (lf 136904298930391) (lf 140204444672243)) (node (node (lf 8117414155484147122316) (lf 963880284506996808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 9298059838636526469184) (lf 139101174472861) (lf 139101174472861)) (lf 9445746397716005191840) (lf 141304224719085)) (node (node (lf 860217) (lf 8855220867485170778140) (lf 860217) (lf 860217)) (node (lf 70922862567457) (lf 1144046255204073556) (lf 70922862567457) (lf 70922862567457)) (lf 62129722662989) (lf 116061638501487749844697152))))) (node (node (node (node (node (lf 155659) (lf 141304358904033) (lf 155659) (lf 155659)) (node (lf 1368201) (lf 7527136358968959959068) (lf 1368201) (lf 1368201)) (node (lf 141300197744801) (lf 9372081014206750490710) (lf 141300197744801) (lf 141300197744801)) (lf 110016824881924623630630956)) (node (node (lf 6346382602072256233604) (lf 3162419) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702673) (lf 9372026940224896368670) (lf 11879702673) (lf 11879702673)) (lf 13893214409) (lf 141303419363565)) (node (node (lf 83418980840616371454885892) (lf 3309935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855785096552530086) (lf 900815588623450158) (lf 855785096552530086) (lf 855785096552530086)) (lf 136904298930377) (lf 136905775440087)) (node (node (lf 34636831121423) (lf 1144046257687216240) (lf 34636831121423) (lf 34636831121423)) (node (lf 7084401006900703232156) (lf 9298077853035035983936) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 942183) (lf 139104664527069))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808011) (lf 7084324430306089467934) (lf 3959808011) (lf 3959808011)) (node (lf 5167980549) (lf 1769560) (lf 5167980549) (lf 5167980549)) (lf 9298240007368016167084)) (node (node (lf 96217938927759) (lf 3277119) (lf 96217938927759) (lf 96217938927759)) (node (lf 11289920813158069854226) (lf 7527136367765052981292) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 16175079625) (lf 111830139851395719213236274)) (node (node (lf 1252047979033116690) (lf 3277175) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 4228358203) (lf 9298239972726016966702) (lf 4228358203) (lf 4228358203)) (lf 2056403) (lf 66528440393817)) (node (node (lf 18144022470673) (lf 9297933711458680799248) (lf 18144022470673) (lf 18144022470673)) (node (lf 34638576148527) (lf 9298167925027583557696) (lf 34638576148527) (lf 34638576148527)) (lf 8929278100447367282850) (lf 69826438225983))) (node (node (node (lf 13490004103) (lf 3293455) (lf 13490004103) (lf 13490004103)) (node (lf 103915460010125) (lf 819741999237611550) (lf 103915460010125) (lf 103915460010125)) (lf 179227241070664) (lf 110620845065368920025317422)) (node (node (lf 10035172900632860393480) (lf 3359055) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916265447603) (lf 8855446056262632734764) (lf 103916265447603) (lf 103916265447603)) (lf 6241820693) (lf 112434676557187077582389332)) (node (node (lf 12550643867) (lf 878307490923020316) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504365) (lf 9371783759039157452854) (lf 33539064504365) (lf 33539064504365)) (lf 6510338135) (lf 136905775325369)) (node (node (lf 10805829777) (lf 8855337954478412857360) (lf 10805829777) (lf 10805829777)) (node (lf 140200686117051) (lf 1144024264971288648) (lf 140200686117051) (lf 140200686117051)) (lf 974951) (lf 9445881521099733975230))) (node (node (node (lf 1155085) (lf 3522847) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 8855337962174994251806) (lf 131404458762415) (lf 131404458762415)) (lf 15906480331) (lf 9372026984762366017742)) (node (node (lf 1204243) (lf 3195235) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 7896044228741662457902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 66526963769431) (lf 2023543)) (node (node (lf 103914654638229) (lf 900827140743299136) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 9371909862027747311674) (lf 139101174472891) (lf 139101174472891)) (lf 12987084341976450662432) (lf 2072701)) (node (node (lf 11611185285) (lf 9371657643955939688476) (lf 11611185285) (lf 11611185285)) (node (lf 140200551768223) (lf 9372081008709192351820) (lf 140200551768223) (lf 140200551768223)) (lf 7449976939) (lf 70926889590849)))) (node (node (node (node (lf 1204357) (lf 9482770506747171700960) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 9150449837458353291292) (lf 1351817) (lf 1351817)) (node (lf 141300197728417) (lf 9372063005305799114848) (lf 141300197728417) (lf 141300197728417)) (lf 110016824881924623227781164)) (node (node (lf 7527046286980775231620) (lf 3309875) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 7084333445201925619756) (lf 16174686381) (lf 16174686381)) (lf 15101190345) (lf 17248952559)) (node (node (lf 10537312389) (lf 3482023) (lf 10537312389) (lf 10537312389)) (node (lf 8120639543) (lf 927837186387722286) (lf 8120639543) (lf 8120639543)) (lf 1117015867454570696) (lf 140204310323415)) (node (node (lf 105014166282395) (lf 8855139796094808195088) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298010295745849426076) (lf 8855365002464456196160) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1925349) (lf 9445872513900345131228))) (node (node (node (lf 106501) (lf 3326211) (lf 106501) (lf 106501)) (node (lf 1342130966160048138) (lf 7084333437505344225310) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5704884229) (lf 2015350) (lf 5704884229) (lf 5704884229)) (lf 9298240007367613317292)) (node (node (lf 113810124955787) (lf 3178821) (lf 113810124955787) (lf 113810124955787)) (node (lf 100617462112403) (lf 8265006130714777223212) (lf 100617462112403) (lf 100617462112403)) (lf 1008919579920498832) (lf 16846348531)) (node (node (lf 14563844233) (lf 3449251) (lf 14563844233) (lf 14563844233)) (node (lf 105016045559963) (lf 9372080992216517935150) (lf 105016045559963) (lf 105016045559963)) (lf 2056347) (lf 113643749955258445950943320)) (node (node (lf 35736342732817) (lf 8264925050528321617936) (lf 35736342732817) (lf 35736342732817)) (node (lf 34638307647519) (lf 9372026958916594040896) (lf 34638307647519) (lf 34638307647519)) (lf 958565) (lf 141304358953199))) (node (node (node (lf 1646729) (lf 3195157) (lf 1646729) (lf 1646729)) (node (lf 846773498580074636) (lf 7379562407478526738462) (lf 846773498580074636) (lf 846773498580074636)) (lf 729161) (lf 132507192090799)) (node (node (lf 88520417992845) (lf 3277145) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996995733) (lf 9298239971626505338924) (lf 103915996995733) (lf 103915996995733)) (lf 729175) (lf 112434676543674628493180980)) (node (node (lf 12550627475) (lf 1144021518340046878) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 8855355989767643299894) (lf 68723839311925) (lf 68723839311925)) (lf 14967038159) (lf 136905641107641)) (node (node (lf 10805813393) (lf 8855364976076177129488) (lf 10805813393) (lf 10805813393)) (node (lf 106115691307167) (lf 9150666034429723279432) (lf 106115691307167) (lf 106115691307167)) (lf 16040911015) (lf 2105473))) (node (node (node (lf 42334217707533) (lf 3277089) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 7600977379558972555294) (lf 131403384938639) (lf 131403384938639)) (lf 15906480269) (lf 9372026984762097385646)) (node (node (lf 10403094675) (lf 3342691) (lf 10403094675) (lf 10403094675)) (node (lf 4228309043) (lf 9297996778346138517550) (lf 4228309043) (lf 4228309043)) (lf 66526963769417) (lf 69826975260727)) (node (node (lf 121506572181645) (lf 1080969474624847936) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399599773) (lf 9298276008120105762874) (lf 103916399599773) (lf 103916399599773)) (lf 15101321377) (lf 68727329366077)) (node (node (lf 12282355879) (lf 7379472334386467536924) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588751483038) (lf 9298239990318203011150) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16846266603) (lf 70926621089889)))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 1204359) (lf 1204359)) (node (lf 1908913) (lf 8855355975473992138780) (lf 1908913) (lf 1908913)) (node (lf 9445602264933595545760) (lf 9372081028500401651824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127639725)) (node (node (lf 43432789811215) (lf 3195197) (lf 43432789811215) (lf 43432789811215)) (node (lf 8855301943827497320592) (lf 9371729710346070769708) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15101190289) (lf 16175177905)) (node (node (lf 3691241491) (lf 3228021) (lf 3691241491) (lf 3691241491)) (node (lf 16711622839) (lf 1008901980485746734) (lf 16711622839) (lf 16711622839)) (lf 1827037) (lf 9372063017957968363734)) (node (node (lf 122608365592719) (lf 7379409277394614468624) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356244527) (lf 1080969471202066496) (lf 35738356244527) (lf 35738356244527)) (lf 1990887) (lf 9335178535360133824700))) (node (node (node (lf 10000375941) (lf 3244301) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 8264925058224903012382) (lf 4094009357) (lf 4094009357)) (lf 1459221260487163908) (lf 62129856897071)) (node (node (lf 6420178585566483398790) (lf 3293509) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929061900174174208146) (lf 9371810775139363586092) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1080987069563076752) (lf 16309182643)) (node (node (lf 101165808386184) (lf 3383707) (lf 101165808386184) (lf 101165808386184)) (node (lf 105015911276699) (lf 7896107282434980642868) (lf 105015911276699) (lf 105015911276699)) (lf 8389402717) (lf 141303956300021)) (node (node (lf 10625756950164884652048) (lf 9371729694952907980816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96111964126363120197550110) (lf 8265060189303468556360) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676901) (lf 140204578889967))) (node (node (node (lf 122891) (lf 3326229) (lf 122891) (lf 122891)) (node (lf 1062952877763625100) (lf 8855301933377975222302) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5302231115) (lf 132507191861423)) (node (node (lf 97317584773263) (lf 3539291) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322573461) (lf 7084360467899201519662) (lf 134702322573461) (lf 134702322573461)) (lf 135804653084887) (lf 139104933028069)) (node (node (lf 33537319477269) (lf 864786796906020910) (lf 33537319477269) (lf 33537319477269)) (node (lf 95509714830349899919687724) (lf 7379562422871689527354) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 14966972575) (lf 8523833403)) (node (node (lf 12953329809) (lf 8855446040869469945872) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 8855401037858544992332) (lf 105015911309471) (lf 105015911309471)) (lf 7584161865) (lf 70927023808625))) (node (node (node (lf 81000834017446539126980612) (lf 3457321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082833550) (lf 9371864810638310735902) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 7449731087) (lf 70926084202601)) (node (node (lf 14161436819) (lf 3260781) (lf 14161436819) (lf 14161436819)) (node (lf 7986470967) (lf 7600923345159537033262) (lf 7986470967) (lf 7986470967)) (lf 12691900407449987498056) (lf 113038991888536552793096246)) (node (node (lf 8117288054694580748428) (lf 1144019869408149568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557138589) (lf 8265042170506912530496) (lf 106115557138589) (lf 106115557138589)) (lf 15101272225) (lf 139105067245805)) (node (node (lf 466993) (lf 6862972507520915324956) (lf 466993) (lf 466993)) (node (lf 35738356260897) (lf 1135030259721961556) (lf 35738356260897) (lf 35738356260897)) (lf 1126030764565946570) (lf 116061638510497148659695680)))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 1335435) (lf 1335435)) (node (lf 3959808045) (lf 8855446047466539712540) (lf 3959808045) (lf 3959808045)) (node (lf 1663171) (lf 1310752) (lf 1663171) (lf 1663171)) (lf 139104127590605)) (node (node (lf 9961593097067841052682) (lf 3326269) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 63225878454323) (lf 7084387488397454164012) (lf 63225878454323) (lf 63225878454323)) (lf 13758963857) (lf 1990771)) (node (node (lf 152835740385298) (lf 3162487) (lf 152835740385298) (lf 152835740385298)) (node (lf 16711688377) (lf 9150593962542034059310) (lf 16711688377) (lf 16711688377)) (lf 1827027) (lf 9372063017957162926262)) (node (node (lf 8191210140627843104910) (lf 9297870661063897497616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 9298122889031309770816) (lf 69823350956087) (lf 69823350956087)) (lf 1925315) (lf 70927023792191))) (node (node (node (lf 11208351879) (lf 3162383) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 9371729702649489375262) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6912925769) (lf 69826438291535)) (node (node (lf 7600842271574581174406) (lf 3227975) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64325524299827) (lf 918828887621337132) (lf 64325524299827) (lf 64325524299827)) (lf 5704933397) (lf 66528306159669)) (node (node (lf 972878685320413320) (lf 3244417) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1126004373065261210) (lf 9371954894725486215220) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980353229) (lf 141303956300009)) (node (node (lf 10625756967207516209168) (lf 9150449830861283524624) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 96114251527134608588390430) (lf 9371873840927309676616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 860263) (lf 140204310388927))) (node (node (node (lf 10403029131) (lf 3277079) (lf 10403029131) (lf 10403029131)) (node (lf 7449600047) (lf 7527172388865490616350) (lf 7449600047) (lf 7449600047)) (lf 8634004080183119200394) (lf 140203773452495)) (node (node (lf 97317584773261) (lf 3473761) (lf 97317584773261) (lf 97317584773261)) (node (lf 103915996881045) (lf 7084387489496965791790) (lf 103915996881045) (lf 103915996881045)) (lf 135254830145746) (lf 1135043461982863540)) (node (node (lf 103914654638235) (lf 963870386754863158) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 8855301948771138011194) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 70925010280481) (lf 16980598971)) (node (node (lf 1368227) (lf 6420178592157042720796) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 9150666036628746534988) (lf 140200551866527) (lf 140200551866527)) (lf 16175145161) (lf 70927023743041))) (node (node (node (lf 95118293082253) (lf 3260715) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 9150593953745941037086) (lf 3288719377) (lf 3288719377)) (lf 16040845519) (lf 13577380161132323242032)) (node (node (lf 10182836931262867980292) (lf 3211631) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841255) (lf 9150449847353957941294) (lf 105015642841255) (lf 105015642841255)) (lf 15101272279) (lf 136905775538359)) (node (node (lf 8117414157133615890572) (lf 1080987066810892384) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103915996946589) (lf 9371846814931498893376) (lf 103915996946589) (lf 103915996946589)) (lf 843877) (lf 141304224719069)) (node (node (lf 89464347826477860477239304) (lf 9297942725255005323292) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115691421881) (lf 9371954913417183887446) (lf 106115691421881) (lf 106115691421881)) (lf 68727060930637) (lf 141304359002361))))) (node (node (node (node (node (lf 141838208024580) (lf 141304358904001) (lf 141838208024580) (lf 141838208024580)) (node (lf 1908903) (lf 864776895999770652) (lf 1908903) (lf 1908903)) (node (lf 106115557171361) (lf 9150666047623862812768) (lf 106115557171361) (lf 106115557171361)) (lf 110016382146554406048989228)) (node (node (lf 7526974222789667537028) (lf 3195187) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 9372062969021915398174) (lf 16174686383) (lf 16174686383)) (lf 15101190349) (lf 16175194349)) (node (node (lf 10182981059645553156100) (lf 3342703) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1107989974287311026) (lf 8855337970971087274030) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 15101272265) (lf 136905775440055)) (node (node (lf 4228112399) (lf 1144046259834699888) (lf 4228112399) (lf 4228112399)) (node (lf 9298023808194401697964) (lf 9371864829330008408128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 942187) (lf 139104664527037))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 7181131823) (lf 7527046288075924013086) (lf 7181131823) (lf 7181131823)) (node (lf 6778691657) (lf 1933420) (lf 6778691657) (lf 6778691657)) (lf 8855504637150434525356)) (node (node (lf 113810124972175) (lf 3326271) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357093109778) (lf 7600923344060025405484) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 15101141137) (lf 16577896691)) (node (node (lf 10805747849) (lf 3309943) (lf 10805747849) (lf 10805747849)) (node (lf 4094124083) (lf 9372026949020989390894) (lf 4094124083) (lf 4094124083)) (lf 1728667) (lf 70926621139033)) (node (node (lf 53328528793629) (lf 6862972500923845558288) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576148511) (lf 9371954901322555981888) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 115457138711704186634616894))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 130304812884133) (lf 7084387480700872769566) (lf 130304812884133) (lf 130304812884133)) (lf 179227241136200) (lf 110621361578709332567638062)) (node (node (lf 10035244966473436872716) (lf 3178841) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 101716973740181) (lf 9150593961442522431532) (lf 101716973740181) (lf 101716973740181)) (lf 7852433429) (lf 112434676557187077582389300)) (node (node (lf 10671579283) (lf 864780749256523806) (lf 10671579283) (lf 10671579283)) (node (lf 33539064504349) (lf 8855301946572114755638) (lf 33539064504349) (lf 33539064504349)) (lf 6510338127) (lf 141303956283625)) (node (node (lf 12953329823) (lf 9298059812248247402512) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372719) (lf 8855401035659521736776) (lf 106115691372719) (lf 106115691372719)) (lf 16040927463) (lf 9445881521099197104318))) (node (node (node (lf 42333143932939) (lf 3178785) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221903) (lf 9150485867354883948574) (lf 131403519221903) (lf 131403519221903)) (lf 13758980237) (lf 9372026984762366017710)) (node (node (lf 172051) (lf 3228003) (lf 172051) (lf 172051)) (node (lf 9002857885867424645268) (lf 8264979110216524578862) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332287332425) (lf 66528440377431)) (node (node (lf 103914654638221) (lf 107215269298240) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665325) (lf 8855446063959214129210) (lf 103916399665325) (lf 103916399665325)) (lf 12987084341976316444704) (lf 70926889558125)) (node (node (lf 15369347237) (lf 6420241642551826022428) (lf 15369347237) (lf 15369347237)) (node (lf 7084410014100092207262) (lf 8855446074954330406990) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 893035) (lf 70926889525345)))) (node (node (node (node (lf 1335429) (lf 9482770506747171700928) (lf 1335429) (lf 1335429)) (node (lf 1908901) (lf 9298023790048298139676) (lf 1908901) (lf 1908901)) (node (lf 141300197630113) (lf 9372081019704308629600) (lf 141300197630113) (lf 141300197630113)) (lf 139104396091627)) (node (node (lf 7527046286980976582788) (lf 3326259) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953460881) (lf 7527055302971760164908) (lf 12953460881) (lf 12953460881)) (lf 16174932169) (lf 16175194289)) (node (node (lf 12147990677) (lf 3424627) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 8265069182209072152622) (lf 12416639157) (lf 12416639157)) (lf 778333) (lf 140204310323383)) (node (node (lf 105014166282383) (lf 9150287701274697891856) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808193998979228) (lf 9150512907644345892928) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1990885) (lf 9445872513900345131196))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 1342130966965354506) (lf 7600842271570151194654) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1459221260487196744) (lf 2097280) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1957999)) (node (node (lf 96217938911367) (lf 3195205) (lf 96217938911367) (lf 96217938911367)) (node (lf 6863008549520194945170) (lf 8855301941074556616748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1080977173958426768) (lf 16577880275)) (node (node (lf 14564139157) (lf 3187075) (lf 14564139157) (lf 14564139157)) (node (lf 138001528627387) (lf 8264979113515059462196) (lf 138001528627387) (lf 138001528627387)) (lf 9224371956932425629850) (lf 113643491687329514818043960)) (node (node (lf 53328528777233) (lf 8855220860888101011472) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 9298276011418640646208) (lf 69823216672815) (lf 69823216672815)) (lf 15906709733) (lf 141304358953183))) (node (node (node (lf 1138699) (lf 3227925) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025444) (lf 7527136360068471586846) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15638143177) (lf 132507192058063)) (node (node (lf 97316511015053) (lf 3293529) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460787) (lf 9372026947921477763116) (lf 134702859460787) (lf 134702859460787)) (lf 7986683991) (lf 112434676557187076642734132)) (node (node (lf 6862900449933387776138) (lf 864785697394393132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 8855446061760190873654) (lf 33538661785629) (lf 33538661785629)) (lf 17114587351) (lf 9445854497302812360888)) (node (node (lf 12953329821) (lf 1080943082922999824) (lf 12953329821) (lf 12953329821)) (node (lf 140200686117039) (lf 9298239987019668127816) (lf 140200686117039) (lf 140200686117039)) (lf 16577781927) (lf 70927023841393))) (node (node (node (lf 42334217805837) (lf 3293473) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 8265060166213724373022) (lf 131404458745999) (lf 131404458745999)) (lf 130306960629901) (lf 9372022478413690945710)) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161715) (lf 9371783754641110941742) (lf 65425170161715) (lf 65425170161715)) (lf 103972048137830297584173128) (lf 113039213253971786519593046)) (node (node (lf 121508719730837) (lf 1080971125838446656) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021037) (lf 7600959383852160712768) (lf 139100906021037) (lf 139100906021037)) (lf 15101305049) (lf 141304224768245)) (node (node (lf 15503581351) (lf 7527046286976412385308) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588483047582) (lf 9372026966613175435342) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906726091) (lf 70926621089857)))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 1335431) (lf 1335431)) (node (lf 1515657) (lf 9298077833243826683932) (lf 1515657) (lf 1515657)) (node (lf 9445602264933595480224) (lf 1146892) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 132507057823917)) (node (node (lf 43433863553039) (lf 3244349) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (lf 16174932113) (lf 17248952553)) (node (node (lf 5838725139) (lf 3277173) (lf 5838725139) (lf 5838725139)) (node (lf 12953526453) (lf 1080959575597416494) (lf 12953526453) (lf 12953526453)) (lf 1810643) (lf 9372063017957968363702)) (node (node (lf 855771900802187406) (lf 7526983229984559317008) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738356244511) (lf 1116998268757901376) (lf 35738356244511) (lf 35738356244511)) (lf 1892547) (lf 9445872510601273245884))) (node (node (node (lf 11074117765) (lf 3260685) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 8855220868584682405918) (lf 7315365933) (lf 7315365933)) (lf 1459221260487196676) (lf 69826572574799)) (node (node (lf 7600770206283894702214) (lf 3342661) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 7527172396562072010796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16309215443) (lf 2007157)) (node (node (lf 118757994430600) (lf 3506559) (lf 118757994430600) (lf 118757994430600)) (node (lf 138001528610995) (lf 1008905279020630068) (lf 138001528610995) (lf 138001528610995)) (lf 6510321693) (lf 136905775554793)) (node (node (lf 10625756967207516225564) (lf 8855256889685120040976) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96114251527134608856891438) (lf 9371864833728054919240) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16443547813) (lf 140204578889919))) (node (node (node (lf 221195) (lf 3162391) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 9150449838557864919070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 13893214411) (lf 140203773485263)) (node (node (lf 10805715087) (lf 3318163) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 8264952088618760306734) (lf 103916265447573) (lf 103916265447573)) (lf 122060287959250) (lf 139104933028021)) (node (node (lf 33537319477261) (lf 878307492130979886) (lf 33537319477261) (lf 33537319477261)) (node (lf 95509714830349899919687708) (lf 7527136375461634375738) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 17114587295) (lf 17114833147)) (node (node (lf 15101075617) (lf 9371954874934276915216) (lf 15101075617) (lf 15101075617)) (node (lf 140200551866551) (lf 8855446073854818779212) (lf 140200551866551) (lf 140200551866551)) (lf 8121032777) (lf 70927023808609))) (node (node (node (lf 81000834017453136196747268) (lf 3162411) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176731410574) (lf 1080950779504394270) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12322920488879339945998) (lf 70926084202545)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 864786791604420654) (lf 105015777091763) (lf 105015777091763)) (lf 12691900407449987481672) (lf 113039213253971785714155574)) (node (node (lf 8117414157133615939732) (lf 1144021520621748288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472885) (lf 8855337980866691924032) (lf 139101174472885) (lf 139101174472885)) (lf 141302345441441) (lf 139105067245757)) (node (node (lf 860209) (lf 7084333436405832597532) (lf 860209) (lf 860209)) (node (lf 70922862583869) (lf 1117024657037197396) (lf 70922862583869) (lf 70922862583869)) (lf 1941613) (lf 116061638510497148659564608)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 3154485259) (lf 9371954881531346681884) (lf 3154485259) (lf 3154485259)) (node (lf 1728707) (lf 1458226) (lf 1728707) (lf 1728707)) (lf 130307497500845)) (node (node (lf 9961593105863934074890) (lf 3162431) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 63225878470707) (lf 8855274919476792344620) (lf 63225878470707) (lf 63225878470707)) (lf 16175079629) (lf 7986913395)) (node (node (lf 152837887868946) (lf 3211639) (lf 152837887868946) (lf 152837887868946)) (node (lf 2039993) (lf 9298167915131978907694) (lf 2039993) (lf 2039993)) (lf 1827019) (lf 9372058511608756486326)) (node (node (lf 999903581619609742) (lf 6420241635954756255760) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 35738356146207) (lf 9371909865326282195008) (lf 35738356146207) (lf 35738356146207)) (lf 1925283) (lf 70927023726655))) (node (node (node (lf 91268995678343) (lf 3211535) (lf 91268995678343) (lf 91268995678343)) (node (lf 103915728511117) (lf 7084369466302363254814) (lf 103915728511117) (lf 103915728511117)) (lf 6912925775) (lf 69826438094895)) (node (node (lf 7600842271574514024582) (lf 3260743) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64324987412501) (lf 8855355984270085161004) (lf 64324987412501) (lf 64324987412501)) (lf 7852466261) (lf 68727597867093)) (node (node (lf 1269787) (lf 3277185) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 9298239976024551850036) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 14832738461) (lf 141303956299993)) (node (node (lf 10805829789) (lf 9298023783451228373008) (lf 10805829789) (lf 10805829789)) (node (lf 96114251522628260181950494) (lf 963880277192114248) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7986864231) (lf 140204310257855))) (node (node (node (lf 13624254603) (lf 3293463) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 7600959365160463040542) (lf 7449468943) (lf 7449468943)) (lf 1679437) (lf 140203773452463)) (node (node (lf 10805715085) (lf 3490145) (lf 10805715085) (lf 10805715085)) (node (lf 134702859460773) (lf 7379535394676855488558) (lf 134702859460773) (lf 134702859460773)) (lf 1777753) (lf 1117027414004498612)) (node (node (lf 86322065875085) (lf 900822190994817082) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187765) (lf 9298023806540972556346) (lf 106115557187765) (lf 106115557187765)) (lf 12987084341976450695256) (lf 17114816755)) (node (node (lf 1466531) (lf 7084261378811794538524) (lf 1466531) (lf 1466531)) (node (lf 105015642808479) (lf 9298239989218691383372) (lf 105015642808479) (lf 105015642808479)) (lf 16712016073) (lf 70927023611969))) (node (node (node (lf 112710479126669) (lf 3309867) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 9371954882630858309662) (lf 7583703057) (lf 7583703057)) (lf 14966972559) (lf 13577380161132323209264)) (node (node (lf 10182981046450943836164) (lf 3244399) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322675) (lf 9298023799943902789678) (lf 135802505322675) (lf 135802505322675)) (lf 136903762043081) (lf 140204444672231)) (node (node (lf 1302559) (lf 1080987068958376032) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 7600977398250670227520) (lf 139100905971885) (lf 139100905971885)) (lf 876645) (lf 141304224719037)) (node (node (lf 1368229) (lf 9371729701549977747484) (lf 1368229) (lf 1368229)) (node (lf 106115691421857) (lf 9298239994716249522262) (lf 106115691421857) (lf 106115691421857)) (lf 68727060930605) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p530008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b62c0857d0bd630a43cd83270de235641514bf58512106a5c0c7e917e90f0e1e18c2288472dc42118b809b5730bc6108c1d07f6369c6d4cb93172a1fb43f38b970dae2e626d3c28f083536963bd8749193b32743114da381e603d42974da183be1aac2d24d9f923a206c46384f49b3b027c6cdc83f103e21e41164d99905e223a6cbc2330c0d365649888c88803100461147b38f6630a26c9c71f1159336615c8cd9054936464798915924624526c7c82f108d355e44582391aad209e413884288b3116422b86649ab7356c1544d8d982e306402d80849b171324090485b90b606d4411886a9b13060c08e4d8782fe04726c2c6651851337e66f88849b0720bc44043d78b661e1c17086da81df1aac16a80ef03be31241eb82b492b3308c60f8c2106460cec4ac4d8190f224c447e4d7f8e6a1a9c170877f0db535f60ef8c1e9af711cc61e4d4b90f224c44504c838d420ca46418d531a95057e0af8c169af30ba417a82f3055f308c1578c1e9a9f0cbc3bc8d4e9aef077c62440b7816e30626bac8b31206245a6b9c0ef183d35c6150871f11dd334e0ef86ab19a533f667e88568e3f206c44246b18d621c7a6b7c88f0d8e20bc48d418d831a30726b6c8af103e23242794d6b925e22b26b4c9231111359e19382289acb05ac60b4d639086358648188a49abf00046aec5e7046e08ba47ac82711e9356e6a9822e9ab3331448f4d57845e3556413887c9aa72224491887a9aa316a44778911189a1b1a6a7c6ad0bda1d8a6a6c6b11a69352e12e8ce49a93208c42d811c82cb059460e4c6583be31926a3c327045d3516190822e9a8708e43034d419206222a69fc5e7047208ba69ecc1f05fe0aba69dc2e10efe1b72166c1df01de1ac416682b29a731a9c39a87169a6f060408e4d3581de077c16682b506620ccc2974d3385fe32f419a83370a5d34c600181209a5f061c08e4d2d925e215a066c0cd183134ae3b58d29846e182a693c66f0912199a692c55d09e9348e25f85ad085d343e40f88e51a1d328e34f8ca2817b120434680bc9907000c64140bd8b9619b205dc0bb002602f241cc8d7107134860018d1f8306047a409c5e9046a08b23c0c781081a204a68ec60710ef21dc49788ee919f0004332866d0bc60964116482b9056233a68dc13b05f60c7c38b4cc99992048242fc85f11ae249a68cc813185d205640a8c2e99b7336c45e4d1780b603340b180869a2b31fc4724d13925e22e2688c7f910de235c4a04d0f8b52333a076c0f101da14ba635c1df18d5343642d89231145342e68481208d0f1a1c6134d09991a2172683c7391849341643c893110b120f6497883c9a07097c04f4d0189e633fe45c8cfd925e231a3d9c7b3184533ee4608589105623aa67ccc21059a307a67bc5c1088933d64208cf3924622f2678c6ef19bb33743254cef908a235c4824ced82fe047a675c6b1183d33a6303860304661d941c74ca7864e329a65ec1df01de32f2672c00119c9339e190823099cb17a4118471f85fe1c7a671c92310b52186417886099c31c7c6164ca78006329a66fc92f122133764908cdb924623fa66cc88d19820482653c6a1194d335e3b28767071210046174cd5983e334e07782cd06560ad2668c45f0c0532d62e58cb4999f179c2c44ccd800208cc125822f0bce309a665c81f11ca1622664c2a9198f2164662c931110d330e660811c855f03bc0ef82cd06560aba660c82b10bd32fe61685cb0f7a1c7c2cd866e997b1ac415b4cbb906232e6497887699270c9c6494cb79056211265ac7bd0cdd32ce07582bb020532c612d8cb09887039c6214cb180aa028a657c323054532b607384cd024132ae2c0857d09961be2654c017002a0ba417a82b30d6230b2653c2bd054d329643c8931107d328e39286f4994308cc1164c9f830e026a64ec59b0db1326e640822c993324c443c4c978d620aca5f5c581020f0c9c1534101820e000c0804405880a307239fc73f18592fa62f586850c492f9e417882c971b22e4497883097172e345f38be90fde2e2a5f3c7ed0fe62e3a5c6cbeb17ce1fc45c64c95855e307a649c235045d322e6458c289923039c0824c8f924a323648188be87df0fbc6114c8b8bd61a143354c898db230aa643c25f183115de2bb8c1c990b04ac60d4c7781d631da641c2ed0551320643c8c7f926222ea63ec2c905a6086a63dc57f0466092c1178053182d31e61fb876906a931de1768c7586520aa2639c02d18a2118c45b8077107720bc41d4c718b961204343866898df16cc349877b0c4931b601680e70982054c07f4c6b81de0092634c23b00ed319e3498c2698cb1ac42d24c6388da1a4c2584c618d4e16cc2d24c5f898203fa62ec027006a10d42608c1a98b7130421a4c5984b219c43214c57857603f262ac5e90b111bce37985850ded1b263b284c30d8a1b242d482c118a7309c3c08c2098a300b423185ab0865313e2be85830c1531362c085870c15312e17482f3183e077c3558c4985aa03bc1594c4781fe1b0407e4c458bd2097419282350455310635881df056e0c046204c43899a047a620c6b1056e0ad417c82cb043530fe15e82c1183e306c0ef80ef006a009261ec5e904ba192a61dc25d184530e62f28237186f0974192822a81a3030406880df183230741308185014130d622f8463186712c4618c0d1182d) (ReplayFast.packedGroup 6 0x172c61645cf8b9e30b22e6c5cd18511a9e61586a7185933ae6758c2c8f7b30b461187bd1851341e6158d0718590cc66108331183d0b1661082c5183d0bfe6168c2305fe307a195cc21183e0cac6114cf999f2306a6b9cd73183519a63348c288c47188c61346298c52309a313c627184d30ce6198c18986b30d460c46138c26309a237cc1708de309a234c469184d11962328c268107020c60b461f8c3e309a30ec61d184d119e2338c1688db309c2368c1684af17dc032834304ad09562fb806506860952129c0650bee0d0c12947c98f9a18bc37283910f9100fe048803e98770e4461d4c71984e30646168c7118510ad6355800f001a0c8419282b5059e3082707c5bf0f4630f26b5c44d1886215e21a8d6b10ad383622684cb1bd1382e25a84b1089611cc6ee4c3f8022003c006800b00120ae461f82b50d5630aa704c0e71c02381e6e881029c0b039c6c44e0383da09ca700c0e71a6d377e23985c509a211222b9c6710ae6377c255847301a137fe2df87a30c8502d60058009016a05fc09242fd85fa0bdc10d4dfd80160024117822b00aa37ee12c8df9816a3062411c823104205aa17cc2f90602086a6f7c46d1bde18a26fbc0e9057e37b46eb81049beb24bc4254df3861e0b9a6f8ccdf0d9937be01a800f001a002c25a808b0aea05dc1c08371056937b607486a1057e0a9242ac103105f20bc42a4deb85720afc1594de9886a376c4f24de7946a28dc3f68a389bcb0f8c3e2852d0339378e21a8ddb088120364068c2e9bc330946efc6710ce612d42b98c2e9bbb10d42228ddb9a2622b26ecc82f1185375e38f884a9bab0c9c1154337983e0cdc6114dd381ce03fc0908dd19a5a212a6e7c00f001a0ba417982b38566307a6e6c0e71b97060408f4dc985f2307a6e3c0e709a2347a69ccd391859371621b843508be11342568dc38ae630926e0c76b1b750e3e1c78c209a57179c6954dbf81ce060c08e81df85d2077a6dec3f9030606da6ddc5e50ce6180a6dcc92f10311c5e38b8c2c878b0f1461147158b1e162c40285730e2a30942658c2c9b6b015404b822c9b6705fc05b4db18e2a30b26d6c5e50ce61dac302471b8e3630b26d5c5e70455350e15a8c1e992f16fc62a4bdd8b822f72643c055000d31be3518588980f16342c587a30f3a19966148665185d0f661ec8c2297bb11d4222438d871a30823dbcc2d0f6e308a5ecc183077d18b602a816b81ce001a046c027005e02340b58c1a8497176c2ee862682fb30841258c1682e705f428d81728c5318b42c6862897af003400d808496230aac18240af815e02ac0124a0785d20bb46b981de8e3b164c2cd87148e331c642ca871c8ccb1a343324a058b56118c6a149e588e6110a0efc2ed05ea307c61681df192d278e28c85150f8e172c3e249dd8d561b6a1d0c9e3074227fc1cf89e487430e841d189dc93c728444fb83b313bd27360a583d50679221617f82b0903f083c10a824e90370834109824e8fb30c4c09c47399ab20aa236cc1df01e6051415a46d78dae2f743f88bd68daf1fbc3f98bd88d27166460987df180d16663f887d91815165e0bf80bb183205244d780991399052604a8093162104ae17182db18420ae460f85a70b56309c09681110256043c60e81490d261a543488c2f0836086c1fd8dad03ba30b435387390b9e1b6430c861b0c1e16646308157003e108e0468c16829316ac61382e30b4e1b5c0a485730ef6369440b86d908da166c63782890499052636b812b183a043c08880eb0b56309c61082b90b4e15fc61783fb1b5a30b435386d90eca05242f586130c2a30a41938beb110a222440d8823112621ec1aa8235182e0234027805b190e08c20a4c5a70dae0ae40958c1d185e36b461686a70db21d9461083fb021e04b407585ab184e0b8c16d858108460ba41768c23103e30640c081490b2e189c1198327054e263e1aa8885131724bc4494599940a10ac503459788da121c2458c1702ae030c4c7898d0fda262a0a4cc190b56309c2d386a70db21dd43c2812b183a3084085810f022204b417182db057236ac38d87190b2e16642e785cb0b921efc25d803f1852086c01284751b6211b42328c170a5e055c0a489e29b63169c2be86271b620a2c222844b095d207e15c82db05c604b409586d7183a30bc6d68c2d0d4e108c1768c2305d216ac61385a70db21dd43c2876518420fec085810f01d6207c6d5871b0e3236d42cb87bf032612ec297846500c611726d5cc1d184230bc1fd85ab184e140427e84ab096611b46d38dab1b66305a40fc5810afa11cc23f847b1b72132426984490a5e22ec0308193029e207c1908887054d36e623d847f0b021c6c38c85970b9e172425d821b0a5e036413180610326053c19083c5054e0a544428233103636de4498354884730746108c2f07f603ac2d58c270b4e16042be82a5110e207c42c88bb1a6e306408e812102fe060c2648c231b6a11cc222844b084e1434243862717ea108a6dacdb50b9e172410d80d904c602ea6dac71b0e2a0c0c1f080bb01b2086c22785e09b5b03ac2c08c4b054a221c40f88591b53134409046d78256307408785ab184e0b6c61082b90b4e1c8439c87490a16142436b8c2d185e312c1fd8dad0c4618942368bf5182e36a46d9c157084e280a6d8c8bb103e221c5f545d183de17426d7c053045d)) (q (ReplayFast.packedGroup 6 0x49c60e4131983a04c461240338066305a096cc1b025a3092228c4511849113e2278c2498c3309c6158c6118591abe3578c2c8d5b1ab461646b38d66307a35ac6b5183d1aae61586ab183d1a0e6148683184d183e3078c268c331864613469b8f9a18bc2fb869a8d231a44613468b8d1630a236ac6d5185516c62d88c2a8b6f16dc61545b3985616cc61346178c2e309a2d7c5af184d16d62da8c26810f021c60b4d6598363594610407f80fe305a235c46b182d02060408c1698bb317460b4035983600d460b405b9832016c60b45c78b8e30a2344cc290d12309a3d9c7b3185d11e623c8c288c9b193461446878d0e30a213dc391012218bc13d433f852e0d0c19f433b852e0d0c1c8833a84d3308c1348c18995332a460f4c4b9836312c615425180ca17dc128478d8f9a17dc35b878c8f1f1f341a186b70bee1e3a32dc65b1851196632c8c288caf195c61445f38be630a22f7c5ef184d17b62f68c268be317c461445eb985217ac6134c7b984231ec613441b8f9a0d0c0d1841a87930f24611437986f230821b0c361184110663e681a3072210621bbc37718410d7e1af8c2087a30f4461144138f9a0e441a184128383070460e41c7838e30720e5c1cb18390f2e1e58c2287fb30841fe8c2286cb0d94610441183460e441a18410882b1f340d183910686105220bc7cd07220d0c0d1841686f70dec61041d783ae30720e9c1d318390ffe6108c1d07fe308a1b1c3631841201e4038c2e879b0f3461143cf879e308a0ecc1d91839205e40b8c2e8f5b30bc61487ad18591e0e6178783184115de6178577184920264048c2e881b30bc60e840d18411a5e34b8c2e8e6b30bc616873518551dee6178c270ef630aa3a4cc2f184a1d24615477d985e1df4615473d985e1cf461647b1984630bc3d88c2c8e7f30bc39f8c248d0b30bc6148685184d101661784051845100661784011841314e6298c2e98c7309c60b8c63185d319e6338c2e8d1b30bc3468c289b87370c61743e787ce308a05fc0bf1831135661684d518491ebe61787af18591eee61487bb18591efe61187bf185906566118195183115b62b68c1c832330740c88c1888fb11f4614456b8ad630ba2b4c5691849136637284df09b11e5e3e686b7068617dc3cb47938f9a17dc1a187928f2b17dc1a186b70f2911c603285f708e102960528c18838b071460e41d583aa307206fcc1d01be305a618cc311831036e06d8c1680f301e460b40d381a630621f5c3eb18450fc61f88c2282f301941a181a302f10cf61a1839106790d061c8829706810ce614b839106860ce20bdc0f700ca0d0c0bd4177868603dc0d181768beb17dc31785f48cbb197461446518ca230a2327c64f1851198e3318c28816702cc60c46558caa30a2330c6611851120e3178091090502c60588c18814f029c60c40ad815a3062054c0a9183111ee23d8c1888ff11fc60c40b98172306215bc2b7183d0ac61588c1e87db0fb46114c8b985e322c61346678cce30a2335c66b185119be3378c288cdb19b461440bb81763062068c0d1182d1c6638c8c2c8e231c4461647138e2630b237ec6fd18591c0e3818c2c8e1f1c3c61647078e0e30b2183c6e5052e0e4418343e387c6308a6e4cdc918590aae1558c1e87830f0461142f798460bdc60f42fb985a0bec61143d587aa308a180cc2d0602307a181cc2d0606308a1efc3df18450f4e1e98c2287c30f8461143c7878e308a407c80f185d1b263648c2e831f308c60e818f183109be6118c2904de3062240cc290902306201ec03d183100ee01d8c1886130e4437283088277137c0d1813a860b0e4414b830485cb0a5c1a180f705c904d60d180f7026904f60d184df01ee04f209cc0f709be04e2126c06506860932207cc2f081e3072201cc2f0806308a34cc699185d102661084091839099e61482671831035660e80d518310996611826518511a3e3478c288d2b1a5461340dd983a037460b40e381c6307206cc0d91831033e60b80cf1831102e617840b184103860708c1684c7308c1318c189023204461746db8db630aa370c6e118551b8e3718c2a8dbb1b746154be9985e30a45f48c2687170e2c6104389871230821c3c387184118963128c268c5718ac61346158c2a309a308c611184d186e30d8c268c431884613407d80fa305a11fcc21047e305a123cc21048e309a120cc2704823082121cc270486305a122cc21048a305a124cc170492309a0bec17d184d093e2fb8343049d1b4e3698c2a8597307c1658c2085a3307c1688c1a85ab307c60d82d518550b3e6108c2b059e307a63ecc2b18fa307a163cc1b058e307a1b5c36b18410dfe1bf8c2087030e04610437586ea3082173c34301ee1adc173436986d23082170cc2b18420b8460d437d86fa308216bcc1b05ae308216ecc2105ba306a1b9c37318410d9e1b38c20821f043c60d42ad855a307a085c10b183504a660d8129183906fe0df8c1c83a3074460e41cf839e30720c6c18d1845101e60e8407184104ce61281331839058e60e8c1b02c6305a066cc1d019a305a0e6c1cd1839059e6108c1702ce30720b2cc2102ca306a642cc1d190a30922b8c571183915e66178579183915d660e85751849035e60e80d7183131066168c211882307a2dcc6b70bee16e2229c4df08a514362868c248b93172461645cb9852) (q (ReplayFast.packedGroup 6 0x37162ca8c889b4f30645564da191ae23da25bcaa3154e10e455544278a063684553859b0b2a109c4f581a7035e28944d085510332128c0528aaf151a18e433444279552140c558855b0a7e109c4d084a300fe2abc0bc80650fda043c40b8a990d821dfa213caa91546109c2818da108be2ac425b869d0ab603040d584b3144a15446d287d7156a13743854da58ce21a3463385e50c0e23bc6d1c92f11c617042c44da19562156c244848b0a9a2abc4d087ed035e06ac40b89eb144a14f40a1867b890e122433d84570a5e12dc3578c9d89a22aaa33ec4e7098e321233dcaaf155a1d643af8ab30fce34620fdc1f503f619fa0fbc67b03ee19f261fc03d061130be3ab87c4985b20740034c27984e1f2c0d087c5090230ae34684b2984f253c1f183dd15360bcc15b466d8cda001a612c73111b624b4495466d98fe2072335c66d0b2619aa611caaf154a2acc2fe8628983f2aa42108aa498372a8c2758aa89833139c5544c17955e164c2c587b10dfe19cc55886270fda1f362438aac8dcb2a94551842115511b660a283710a8205da35bc8d7116918be3538db0856b30ac15a8c1e8ae7307c61f8c1685f330b417c8c1e872318bc1c88e02868730bc6128573182d02d605a8c1885fb308c17e8c1e81ef0d0c35b80f71be5068e60f8c25184e37bc60b40918f9a068c37280911bc90a5e36c8c1e8257306c612829718560d0c0954a07940e306a588c391162122166168c23110a307a610c7cd0686068c6d3471d8e3a30b24f1c7cd0722278a38ac715185d2fd66158c9d184d092e1258c26939b0d0c4e6481f8f9a068c1a18bf4811b30840468c168bef17dc1a1881e90370d0c2fb881a9aff30bc6158c271b4a3092057c0af1831174631786e50ba1277661589dd183d2f5e5eb8c168fb3371461744df89be03dc3ec4d79983e36846154c65983e319461640ed81da306a69ccc2b1a7230ba6bbcc211af2306a699cc1b183e30b46998c229a6b306c6108d35183d353660d8c2d183e35346104d3d983e306c6bb8c2a9a4f308460d8c231a7a30b2166cc1b183e30b41668c2099a7306c6108c1f1856334c6114c299a4e30a205ecc2f185a30a405e8c1888b311646144d4f9846309c6108d4f185903be60f8c1b185603bc6114d3b9b46307a358cc2d18461ac460f4d1b983630846178d3b18550f5e60d8c2118560f5c6134cbf984230ac6168c1b1afe30ba4acc39106860a5c4ac4cbd984632fc6144c1d9836307c65e8c2c8f0330bc6108c270f023072635cc1b18d6307a68bc1a3185a308c26f8d1a919f233c6144ce9983a306c60b8d17183132d66118c2d196a30a266bcce9184133566118cd7184133366108c1b19aa308a157cc21055e306a624cc17199a30820e4c1c91839070e0e18c1c8af71f340d184df0af51f163e686e507221f120cdc1a30722066a0d0c391012206820ccc1a3012206620cfc1a3072202440cf456f8ade3092402c805185d20064008c2e8f871f3431783910dca1f0a3e5c62f07221b943e547c78f9a18bc1c887c68f831f3431786e50f810f761ee8c228327308c0c98c18831730740c58c188f5730b43d58c2e8f6b30a43da8c2c8f7330a43dc8c2280bb017460b406380c63062030c0611831017e02f8c16866730841998c1e866b308c19a8c1e865b308c1968c20865f308c1978c208ca7194c614465f8cbe30a21f2c3e518450f6e1ed8c22815702ac60c470d8e1a30b2269cc2509a630b2385c70b18591c063808c2c89bb1b9426e44fb89f6309227ec4fd184913e627c8c2489af137c26b44db89be1b9426d43e987d2308a3a9c4df0d6e1f343a9474f8f9a1b9435b874e8ea31f3437284df0ea1200e4018c2e9017202c61747058e0a30b2384c70918591bfe37f8c2c8a07140c61246fb8df630b2282c505184913fe27f8c248fff307c60d8c4918551aa63548c2a8e8b30943a28c2c8e8330b43a08c2e85b7306c16d8c2a85b3308416c8c2a859330ac1648c1e8e9730ac3a58c2e8e7730b439d8c2a8e9b30ac3a68c2485bf30ac16f8c2085c730ac1718c1a85a7307c1698c2a807300e460d4037806e305a139c3910c5e09ca138c391012209c213cc62f01220e4413c42758c5e024413a42778c5e0e44048827682b730740ad8c1682bf057c60d416d983605b460b415d9842057460e436d86da30820b4cc1d02d2305a0b8cc2102e2305a0b7cc1b02de30820b0cc2102c2305a086c10d183501ee03d8c168ffb1ff461747918ffe30ba3b9cc210ee630ba3b8cc2f0ee2309a3c5c7cd0d6e0d0c3c8477798421ddc615476f985e1dbc615477598561dd46134785984e1e1461546d18da230aa1b8c37118411dfe6108c2f0efe30aa3c4cc2b0f1230823c3cc210f16309a1c1c38318411de66108c270f0e30aa36fcc210ef2309a1b7c36f1841023e0478c168117022c60b4085810a305a044c089182d03d607a8c1e81e703cc60f40f181e2306a1c2c3851841067636f8c2a8227044c60d4197834602441c8819c82eb068c0488391032d019607b8065034605d20b9c0f700ca0d0c0d181728a0f141c61245098a123092285c50b184914062808c24825f306c0978c248223044460d41098212306a09bc0f70346137c09b426d985209b460c426b984609ac6144743984a1d0c6164747985e1d1c615473798561cdc61641279836) (ReplayFast.packedGroup 6 0x2a6c3848811030e035c1d581d8818b28940e68ab509d603141d987a307622a343468a9b102a0c540f68308818b13ac5128093154e143c0a089a1012a02ec275850f028203144d041418282037a287c4eb01562a8c0e68aad07ce1a3426d881489d702ac55181cd155a2ad43eb8ab107ce136e60c850288ef147426d4141956a024c5538637155e128c63384631549031651280ab154607345568093154e2ad404a826f0f36031460c850e818b024c05581cd018212cc55a8aa7012a09bc3cd8c670c7619c4551804104b2152446c88dd126a24344318849031203140a080af845a220445488f9140902ae0e68aad01262a9c55a85490896151431b863f0c7a18ec557849b09522a944d0808f0a6613ac05587a3015e158c0df88d9144a24d404a8863031213442238141193504de6c1822c815f2ad42a280ab0f4601340498aa70c6e2abc25489a10c7e2a340e68aad035628941ef8a9b0dd211dc55840ab809a13ac0e68aad01262a9c55a85450c6e2abc24d8aa50a6612a404789a10c7e2a342a4894f12a202ac28881ab144a0f6454e87550f4e24dc47088df0abe11d409b810d021202ba288c0ab09d607345568093154e2ad42a28637155e126c55285330952023c4d085490ac606fc46c8a25126a02544318933031214443d340ab809a024c5538ab50a8a18dc55784eb18ce126c254808f134218fc5468287039a2ab405588090e7e1d0439a8ab30eda159c0df8a2507620e4454d4567929e25440d5813d144a04340848d65018602ba055c093154e2ad42a28637155e13ac24d84a9011e18fc5468287039a20442a083ab028606fc2ea856704ee02aa2eac1cd09d620445588093154e2ad42a28637155e319c24d84a9011e18ec31e877f0702380c2d48a9911de1af42b5c92f11c616222b3c17902ee043404443ab87562892275c093154e2ad42a28637155e18fc54682870bba073455687d10fae1e6c34d8ab31562183c4a789510a160c7c3a98c6115521c142754545839a2ab455a8093154e253c4a885450fb61f443eb8aaf15662ac424d84a90bba268404785670a160c7c0df87530ea2289436886d50b9602542d2864d0175159e2ae850a87570eac54e875d06e215960a2833c8a8b0734026868d102a115428544778a160c7c09d44558bbe114a0e6c093154e2ad42a481cd0af215ac2a28499094a129c5528c23155e26840478455101618dc13f8ab10cd6174c33f8909126a23144998477012a28940a1819707be38543d44545954607342268dc2839b0734557849f094a1b92047c9a1011e2a920e6cab50faa2ac40e6849915460f9c22684fa87cf024c25b41cd812619c45538ab50c6e1f3c55985390faa2ac45528aa90dca129c2ef8505063e1d442e58d850eb617ac3c98463098206366b2808a8197162c2c68d84812737bc55780cb01262ad43ed81cd1559024e1f380cb1bde2abc2a98757031a073455687ed0a8a2ac418a87030f821f143a784810cc60f8c2ef8a8d144a1b94049848b13410f9e0658def155e2acc61187e70f99063654d855301961d5c0e68aad0a8a06343e384810cc62a341d283ad153a28940a581a0831b032c3ab81cd031a0f9c372853d0f1a18721f3caa9097e032c6f78aaf155a1fb42858ab0831b032c6f78aaf0eae073455687ed1562154c554894f12a2063427386730f82305c38085a51556184c270850b0dc906362cd856513d61d5c2a980cb1bde2abc3f68ab10df61f043318567091614f433d89a10f160cb40d7818d07cd159e6f78aa50dca189c2488463011515963ab8a9b1552032c2a081cd155a15143c5837107022a7454c8299098e0aba2a2c0cb1bde2abc3f68ab10eae154c554894f12a21b5436884e70f821c0468384eb89c22aaa273c65d0cae16920e6caa9090e123455284211545023e4f5806b0117022c005808e81972aa40e68aa3019637bc27384eb155a159455841cd839a032c2468aad15521384555854d09b5073606581cd15622aa427484eb0acd0736065873d039a07e60268452839b032c55181cd090e369a0e6caa3019637bc611880b1b4d032e6f78aaf1b862ab40e68485092214042858aa513422aac55888150a6609fc2a285d30aa6157c46d88dd125a2434495884912161a0423184b9153617e406584d103f2309225cc30d0dd61cc20e6cdc3155a37bc0e685d5102a154c25c87b1030628940cf819b014e050c4d081af13d512e66e18def0baa205440b87570aa60734556867d144a12e40cf85fa8973370c55681cd1bde175440b881509a22aac33e8a250eae1ecc1f28a8d04be154c5568def014e064c26e84b5084f109c25c8c268cfb06ac4d0848b0dc917ee3e584808bf306bc0d589eb144a050c0cd83e28bab1cfc2818c9c839b2a8c6e18aad039a1d2433e8aa8839b32145518dc31bde2abc40a88170aa6175455284b501ae037c0e281cd00a200ac51289eb02d6061c0ac882d0f621ecc3bf8c53115216fc34f85f90bf623b647685888bab370c556850f1bde2abc2458457134201042ea4567955a12345514565890e202c611450f8ace143c2b245d584fe175446e890d1092242c06484830cfd385e15f8a98984b30942af4e158dd22a6a709c7991c2317a43204e0395622ab43388ab50fae319c40885e50b5237ce3b286049bdf123c5518489183d379600480130109)))) (q (q (ReplayFast.packedGroup 6 0x3222429c3290d01212635387350f5a36c2421c7351b6120b611980889017096c19d895290131de4314475b806a1d6a402c245047e0be2307c0eb0c1d200e35082bd195d1ff639486c48f9b061406180a08f530b0408147a7809e096c051475b9afa35cc635804f04b6179c051883f126221e42b08321064a33e46a147418bd21cc2399c3210552179c6ab46e585ba1b92398c05319251cbe0ed821a8e5b21ec6b482a88e17080410883048e0b1edc6a746eb862604ea374c05b01111b9611f821a8da3059c5eb42478482091c10d46b984b608a2340c5e70ac10a8e2d486a106461db46f882a28cff014c0624619806a1862251c73f064e128a324c7671b75191e32385830c9119f601a8c6a8cf7131c21a465d9afa061c02a825b0146210442189231206208445283bf06420c9432e8d4319f205ae017816a8cbb03946b9802f000d0b7616e824503d5195e41f863d814618ee0c08c848c6f0b7412283848c67090c124821a8c63057c0b680ed0a5e1abc25d46199aca05f4211461388022052307c051000d18260c18c848bf7112c29a45f982a203fa2ebc2bf19d637aa2b3c73f018e159c38d45d582fa18a22e9c347045d159e1768cea8ac73654426456180aa096c11843ab875624622afc9231161151e12f864a8a8b0ca415345379bae0a9a29ac4c7005e16b40818533886a09f44284531994a028a28ecd65010d14463bc86e08a1f0c84276c5e904be08c2275c00709d336e445644db915a24bc40c80eb000d12e617682cc896f32e445644a38e42341c35082bd0ed216b46b782a688b312ec297442784b20c84119822a87cf1a9c39a871a875b22341d5c103074b235c429430d904a001a183c00705523504412427f8b5a131c0178ded1b2610d213ec903116507ee0b3808a83ef05f431541f58036021a0d3c003086903262d98622818f1cfc3d88718818b17a412e8329046102962668442811f17ac2f687c680830294055871115360c34385854f011e024c553850109fa2a8c5548aad0bae151c29887ed0fc62abc5598757008211d43e380c5075602ac3ab8aad1536023c049894f134212b40d581af0c3214f451289eb0f260f741c08a9d15320a6415840c58ac2035c46d84ad125a186429e892b0f1a1cba020c093154e151c05587bd0ca62a341d683a5144a2a740a5819b034215840e288dd13422434020827d10920322052c0ab0a9e023c0498aa70e4e140427e86e5155a02943f68ab3155e1d5c25187c10f8a26843298a8d012e02ec0c9818f084e1372052c08f0fc61f84556849f155d023e055808f10021ff45568ab107ce024c055808f0f222004062844b09662abc55380c70c722a3414281f511b624b449581a7153607b41f0827901ae02940c18a2483eb024c055808f10022a9c55685470abe14c455441a78156023c3fe8ab1061a1e445578093154e031c31c8a8d0c6618c42e98801155a1d5c3b284b90e661cc4555869f0b5a153c2c487cb1552238c1f286c1098e24bc5128c851126069c1ae8d76818f023c05587911002024c062844b095614f45538aad0a8e1ff45588aaf0ba61d5c3d987ad155214c42af88db11ba24b4486892b121607ec0fb87330d82131c3ca8a99025e33e417a8307153503160498aa70156023c4008aad0a8e1ff45588791155e174c551850115522aac298855f11b62374496890d1256212448584b91536031406384d10f59031e055808f0f222abc0498aa70c7211d454680d907220f82062ca9b0156023c3fe8ab10f222abc2e98801155a1d943cc8093154e2684258827f08be19fc34086390c6211d42d58a8d0c160f8447788f3125e248c44f88b1077a31440d580c6811f02ac0498aa7018a11646e188170d1a319c0fa8aa3093612a423a8aa5011e118c02d8089001202dc05c81430aae06fc0cd83e483eb11646e18aad01262a9c2a38ab30a6a157c46e890d1092236c496892b018a205c633868d156202ac22585d70b5612dc4d084ad0082117c6d2843908ea1ae455587330a9e07d418680c90bf22a6a25bc4a3183d11660628ab10156116455688051846126460d4459818a2ac41f3c4e9155103160628aa30a160c560268454839b01dc65d822c818b02ac4018aad01262a9c21c84db155502ae27580ab154607345568093154e2ad42a48315156220542eb84ed18ce031455485310abe236c496892b0e5a10842d586bb1b49031655a8093154e073418a88150d1a18fc54680ab155a2ac406286e915361e8c1ef8a25035626841d5c4a30dc90c560558093096e02ac55181cd09b62ab2062c0ab039a2ad40498aa7018a071425984eb0d1a0c543d18475031d0c560e68aad01262a9c55a8549018a06fc4f58537015613ac2b188db125a24ac55183151562175c2768c850e5a131c554431581562a8c0e68aad18321cfa062c0ab154607345568ab507ce0c5406287d709b62ac218aca2501262a9c54680990283035c05d40c5815603141f381cd156a024c5538141155e12cc40a8d19095618dc06f87050a7a199422c84710bd5050612c8315018a02ac0e68ab501262a9c338868d18ce18ec0a084ad03b2117c1d583eb064208ac44088a911f2181c30485a90eca1cd440843ab81560f9c55181cd155a1c2417f83d31562204454e84ed064e32143bf83811c2d0c5605580c507ce28940e68ab50762) (ReplayFast.packedGroup 6 0x1dfc07684bb116b16ac6288463047622d46d0860a8977016c01a86e9010e38d41198151083e12ec264844101d622e445d88bf125e24c4481889311ca21742c4812105360a7c1ad4e479aae112c23985c1016a12142478e450bca16ac63787350d4e345671e8c8898df132c6378d15088139163bd85b30c46166c18a8c889c87062c0ec4e3f82c2021a6abc44b091a1214248848f016a355c23986a90d4e2f7e2f286731c7e2f7a6facdf5117138fe2e084c1005e16ac2668de297bf112c71b8e3f17bd147602d80350a3938fe3b28e4100b600d437480871c7e0e0a720c5ab18a2118c45a8da10c0538fe01a86e919d2207c2ae83fb17412f7e5ef876b05c21b8471ec5db03f12f7e5ef8c0908c6157471dc03519d138e633680a485cb078c1724e37842e08642294e35806a27ac0434e33842608542294d57816a0c542d9844b08e602d435486a7091e12145fa819d0ef2355c026831905ca083c2294cb3898200bc6594d57891e12142d98bf50ef2112c23980b50d521a9c0ce84911aad376620f84ba9aaf0ae407580a5117222ec4978931115a21e44438beb0e82016c62e86d7821e021a354c5c10d461c9c3cd84cb0dde323c22040b5816a1b5c3bf876f0efa1234242848f0b2616ac2f2874908f611fc24885c108e6112c3548c5701d200bc15d8d570992110445c88bb125e24c442588871afe1ec440a840502aa03f26bfc32305da0a826abc2bb01d21a9c2f285c108e6355c22241e985ca078c0f486e89aaf00bc45c88bb125e24c442588ad10f203f4628815102aa016c04580870012003400884bb0a5e062c6fc8427029d315e23d847f09221214239844b0a02111445c892f115a314402d8a17806a021c318c9eb083e18c24f7c15518ad1b5e2468485091e02d4248844b0e92203440b85930b8211cc36b86a70f62322436e858b0b6e0ae418b8d5705ca242c1ba83730116118c0a989ef142e17fc50a4d578d4e1d2468d83231aae132422080eb05da230c6cc82a09aaf1c6c642870b08211b5e2d585e50b821aa663788e5126222ec26889e48b2716cc6bf40b58a161144227848f0922121424685c108e6112c35485930bca16ac33986d70992110407588b9117622f445f892f1262248c481884b115a23bc44388e511fe217462885890c8219143cc879f04b2355c3b286050466022c3748151004e00d405a829b01f9355e07586a719121b742c585b705721c5c174830f06060a8405a821b0dd20c9c11f46d78ce6179435385c11bb21d9471986d71aae067236bc3191c6a0dfc1c082df0116118c36b4e3585ca078c0f486e908c608ec55f4e338b56111445c892f115a23bc628860500b600d44164dd98bca1a9c2e08c891aaf162c6d88799173f19045a0c8ff12462cf645e84448b271404354848f09221214239844b0b661a9c2e08bf5033a1d943bc831905721b4c07482e503c6189c2c9871b064e0ba4150888f911e376422246d38572321408783fb088a22e445d892f1262224c43c86d304660c9c1aa46d38c4e022c2f187308d53170423986d30a021aa2369c79b0bca16ac3398c6f1aae1902354c79b08fe123c242848d0b6638d42cd86a90192189c3e087790da638cc5cf82bb167a2d025cfc12f190a13441fd881f173d38d623d847f0922121471a4b3d8fda2cf23f1cc0b18261f8c60a4e358b661a8c0ce8c8905721dd43bc8785063238d407482e503c607a419382a71116240c43e87410dd138d6351811101da043c26882f3184d38ce2688c008daf1b5c18c8b8305ca0dda718c8b311dd38be15d8159005603f2716c77b101938ae0be8808863f0c7c09c4c559262239462a418d80aa097c118822d064e08cc0c64e298bca16ac637460f805a183a64bc92f0d3e238c64b4e278f4616fc64b8d571879389626184f29c470b2409c491d925e2472623c0e702a6311a710c83900ed387e49788e318a938763c286e09ac3358448044598d5634ec22c43ad875a0a9270dc6a319121b8439082b90dea35641524e198e92322270bc741064e1cb244fc92f113d0cb602d819302c20cb40a74e15842204d2701cdd701f937c63cd86409bdf0ffc1f64dd5803637e209bc137120d36e60448087046637540b34da7880234626d2c5e91b2b097c1164d93880a20526b7c2b901f9355e47f88e79246239a6a7c2ef0d46383c47f8923111231d2423c847115235064838c3c99b31dec064484591ae21140504c9d804a169402e8c9c995f01440394833926220ca64ec5f10a5d326e35182ef19270ca43968680984f03ac66c8112984b1aac6be85e70ac20c8419282cf1a85308e17a8d2e983f0b843bf8d1b1837163c3714c199afa1aac3ff4c178302027255ac77901912ab615c8923109e03f2555c7b30ccd2aa642e8aa582d6240c41246b980aa1ae2551c7790db52a6e3bc862488df1e1423780c895330ae41c249eb82be05b4297495387160e143b282b90d9905ae02a816a92a335f415c82c1065632524a7c6b5097524de6be83370d660ada49ac1ed04e20844184493382ce0e3a495c1871961242e3bf840d102d24260b3813d1ac9238611688770c09237e2f58c6091bb0ae437048db80a609740628d810c8d210e35387990f3e210a46cc7bd0bd631840ed821b0d1223161328666916724bc47d48b180b603340ad8086910308cc04248638ef6)) (q (ReplayFast.packedGroup 6 0x1e6c37b418d8b8211cc225840f08b616ac0c684c1005e37720c6c0b5090a12442258bdd117624c443c845b0bca22e449788ad18a206322c9c0870116013c1198d9488b702d4242848f08962f7445d8931103a21e430780551c560c9c276440f881e112c05a8bdd117e240c42e88bb1262239440e88b9125e23bc4568893091e1244242848d0b8211cc68385930bca16ac62885890d5213242a6848308b605ac07580350112021c119815102c635940c08dad024a0bb414d829f0f62218c1ad46a997ba22fc481885d117a248c47f88bb126220742e0814f0d511b4e07489ee8d5317946838c8501d634dc17482ed0e32031c3cc86a58ce619022c9cd070d4e2f7445d8931103a1704239814f0b2616cc1eb8c89033a1d94369440f889602d45ee88bb1262239443c848f090a12342e084731c52103c354877b019218a42f1823300aa351c655440f8b82112c05a8bdd117624c44728e29117e240c492848f090a103a230c233064e11062f4822e881f17042c9879b027d053e074802f190d04fe35184d105e61be205ac4850d4a103c09f80b50b8211840a784730896132422088b9125e22b47198e370b5631442468491091e31743e584c1005e378a3e5c7350d5634f428e8ce90e220bfc20888148f4b35f415982b705720c841ad477d8d563222230c6a50bca103c09f80b50d5611cc225849108fe11ec3d287650efa1dbc3bf88b51a7611843e0c41f129d118602d8d3b1c6a130401784608f4b04fc207814f016a1cd43558d14829f1a9409f80b50b8211cc22584cb088222e449788ad0d56112c2d58c51029e317469e8ce9009a1baa3d0c0cd010d1a96207813f090a123c72244618f420292207c13f016a1aac239844b091a1214248848f17be11cc22585c1081e132422088b9125e231c05a86ab027e11ec23f848f090a1184260802f0d4a1dd43c28d3b0f4322fc481885d117224bc4258d7d01ce32b408182e905720aca352c4c10b6613242258bf50e4213ca207c0b50d5604fc2478491090a1234239844b17be04fc05a840f08f611fc247848508c2130418a85b30d562fd43e087750f0a34ec6ec852f0dce13343e38bf088c316cc35582d5062a0672207c13f016a1aac6be85c108e6112c393879b0996110445f8903124a1bcc37782e90b021ffc0a7c4c1005e383209fc0b50d56053c3a4813f059e073e3bf86dc827f053c3a480b50d561704239844b039e103c2f287cb0992153427c84d3088222e445d88bd125e24c449188ad11ca23fc247847b0b5622c43be876f1a7614bc62b813f005e10d421984bd098a11843738c3d0f421e9428988d3125a243c352858891f70ba470246e79afa1b9a458c80d0f3230f43d848638eca20323e5c0b5029e073c207847308960b242f285c1088a22ec498823710f230da207c74910c50b2617f80c6839f121428088fb08a2113c23d847f091e1244246814f016a11cc22585e50e921aac6be840f0eca1df43b788b51a76016c6ec8e350a5e073c0ce8d43052e16dc19a808b0f96093c1448814839f179445a86ab0b820b241698b3d124623fc0e7864b04b204d402d88b1031600246fc41cf8f321e8c0e7440f8e9216ac2f286ab0b82322436e880d102e16dc15c82d50f320fcc0178b3d1246225c47f8641088a22e449788ad086631442fe860106ba05440aa808b081e093a47dc14f0e9202d4431c6ab085716cc431414f816a1aac6be85c108e6112c0a782cf0a221794339842b0c821e6c3cf832b110914462d9851091e32f9c00342e5926223c20a7c485091e02d42e084730896053c2f286730b560b9468388fb0992110445c892f11de2ce611b8dac91f719cc2f285c1085619043e0c7990f3e0bfc38c442b8b822d02172c5c10f362e7a0a7c8fb0f0a1dd42d982e5005e02d4355847f08f6113c228842b1a0e067415c82c905a617a4239844b0a02053a373c2ff066a0ada0a7cd3b1bb214bc0a787990f3e073a0a7c0610b8204d40738445031622e445e892f1246212c47f80fd0c9605440a7825d066910ae28585e911f61dd423f848d08e614043e0879b0b8210ac2688bfd0fda300a0e7c0611afa064c19a814f056e0bf41318135039e0fb2215cc1317c22fec3208c010dce10ac47f88e791ce162247dc48f167216ac3b586730bca1704239844b091a302447d8d0718221f5c5cf48fb8ed619cc2f2879b0c8223ec49788ef180b08dc3024b39816a1aac2d9850b191113966008c050fce2ff2172c0b50b8211cc22582e519a61e7c5a08c3c85cb02d435582d51afa35cc6a1844b05ca1d943ae84e50bca1e4c45a816d166f00d408944e58d560b542d984bb8a160672172c50b0db902d62e08473089612342428491091e02d46ab84bb05ca179472387650efe11cc2258d4f0e6a0aec239844b098200bc71b85ab116a378c0f48b3709ca2ce26a7c2bb01d2353a655c5c10d46132c6378441117e240c4928cab0e421bbc3cc87a31b4d32ae40688170f3210041778caa9a9f0c9c6d042e581d217042d9877b0c4618a42cd8d4f05760c9c6d08735102e1b6c18b82e49b431a8c26582a7088231fe63f88869a9f353c39a881706e61b6a6a7c5c10d46132c6a78441080222fc40b8d1912061c843cc89250ddd12ee6ab80b508f611fc2478491090a1704239844b1c8a17942d58c6f0d4e391c3b2877d0ede) (q (ReplayFast.packedGroup 6 0xc36481830c91d3240c480482192462082465c9231195213e491884e91ab248c49048af926230b2455c9311225225649888ae90eb24c444a484d9262213240cc92f10312196455886483fb24340fe4829925a20a22c4c8e90b1121ce47585888a27235428941fd90ea07f2414c87303f9001e41480069043208400348199032001a2bfc23302fa014c2bf822c8dcb00d437243438ce60d0a399c73306552d0611c8b40875b03a41d6471589921c526a1c02f1ad52f7e5ef8d06881f16fc207446188c205f2623c02b188d159e1748566984b214c61247a78f4e016a048c557012104ae09582d497eb16cc5fa4cd58eda33520c6c5b303192fc63558bf08f9716fc3e5413f8b8a04fa69ec05d1c7d33660758d7e85bb00e416e4951857e2542324c5a90c91210e3d188428c6f359431b48df8b96237a442cd7d110931c62f58c70817b1eb405e4c378bd230da046c02d011925664ac8d7c96230c3c5884c078f32301a502c5e7140916663f78598829f33ac0a746e781e61b9a424c5cb10910ade6be82b6992b35f464a42b19afa0ac2159cd7d056532a61768ca8856b0ca415a4ccd9afa3332553c093154d07ae0ed81ea83e707740f9445d883a11724b3cd7d1a8522fe2e587ad109234e426482e90886061c07388c310c20492316c6ab1a0e053c45f887b1246208431648bf84b6179c02a8c25045a003400d882c91730b3c355819c8eb722fc481885d023d053e2e582ff029d12ee0b5815b001e1aac3ff847305aa34f425d82ff0602061c2c8804d007e1d6a40ecd7d1a860acc19082e9076d056e00780b50bd616cc40e84850922123c23e847903ee063431380c908de090c3ba88b90b963194008801f083e38dc043820f0a5e056c26083fb0836259a45cc44b08e6171422288b9125e231c40e80b5090a07dc39384cb1c6e355c66c84c109e53366007881d0d560b546d0481d8b6602d42f5800f0d5635f40b585cb0042341c6328d950022007c20e841f090a1244247844f08a2022404380c908de090c124877505f214bc0a282b682d71ffc007844b08e6171422288bf1206217435488bb126220740b587fe90f319c440646d781d60bcc6d441f78d0a1b5a0c6c77903ed003e3ff80b508e6112c007818d0b961eb439a88490992110c45d893110f21234637848f101a1dfc643c23700aa179c6a34c6f8d0a38b20c6c00f016a11cc22585c5031a12142478c6f0daf17ac66c424d806a1b5a007cc87062a321c007824d0b56112c6ad8de3805e13046d3c4cd1bd1356e6438d5b001e1a9c1708da19c7a0672643cd5b001e093405a87ff0896123c2278451190d2cde6b28b36990f1a9c683860f0b9611cc2f38da101d200bc643881d126222ec4f28445099216146d88c930f79368668386a705c206742c685b71b420ca42b0818710fe32dc6584da18b961ef438b866705f60c0c4c5c265043513a62748c86849b02d4242848f1569003e0078315049a003c05a8d5b0d4e1ffc225847300aa0c9c11b898a910f0fdc1db424d801e0c540078d5b0ffe02d42f5848f090a16cc313805504661a9c239844b064e262a107c52f00ba38d2106c5eb090a38cc107824d041a114a43ec887111624c448188bb10fa11142c1822e931703ac30780a5117624c443c8887045e22262c382a8801f02d46ad87ff0896222400748d98466054404548899a0e1a9c23980eb0c1e01542f38327046e08bc43c887b1262248c45d8889088a20962c282a8901701542f38327046e08bc6a982a08c1f172c17482ed029f1ef438b400f9ab6341c05a85cb0d4e1ffc239844b0bd616cc2428491091e113c22880c90eea003c00f841f0c1e03a415d814f103a209449889031176222c4f284450992161438d82e90549183e05a84790922121435385cb1a0e36543ff844b097638d415c80eb0c1e20744128931120622ec44589e51afe13243de8db0801f17ac2d98627046603243ba87650b961a9c2d2800f03b60074193880b04220934043815111b20aec0a7835b1316206246cc2db0975202e2e586a7064e17ac2d985a503b6077410d88d90502202a6cac54d0aa636c255ac5eb1569356e0c6844b08e6171422288bf12062494351872709960bcc37a4c6f8b56179c6374d578bbe1d4245ec7990fba1a4a0c6c8bd0a16063245ec44b08e622f26a7c3fb06b934560618070831b16cc22584730ffe171422288bb126220740c687790dc6053c170418d889611cc0c64ce99a0e1a9c0ce4ccf846e1dac3064cab8eba1e4a62ec2b90541315e3538c119a0e3222601c7bd0ccd30063de826f0ccd2ff629e87928047186c37440218b96008401188de97f71e743784bf1859e14423c2c7750f0a14ba5f3c0e70cda11125efc7210e921e743794b9f81ce33b25a0c5e700a60ca46ad4b3d8b46009241bc903106d243e2e280eb121d083e10a820f049a092a4f7c8bb126220740298006929f07742e681f291c724bc4718cce921f0bcc2688d0b0889239642e8120917b16ac45e48d39abe10ca45ec6a30b8a22c6222888f9176218e49888e5199d1ffe05a8480831b0c9c35185c501d60bcc44782a8816b112c05a8bdd117624c440e816b03191f2e2f286731be1063622580b517ba063445d893110f21aac6b98d7d05aa350c19086f780aa13b2354c6ab1a7a0ba464284d108b70604091440f8e4e) (ReplayFast.packedGroup 6 0x9bc730c7b31915397e2d5869f10c5341668281229cbb35cc1638313056539563d686649c5b1a7c37a86c705d20ae41594d578cde0a1c6c24c0185f20aca083c6a1057a041a3ffc5cb1801056e007844b02b61ffc016892b80a616b42638435117f23ac45647ff82b600b471684730896056c3ff8d571caa22fc27f892b19d635cc420883f19e632642228583132e158467c8e5b8642259a72ac15b1aae112c23985c5088a230c6c78e52925f0144061892e9ca7305c6424da792ce0f541594c1780a2030c60b4d57917e1202487c157190922fe22584730b8222fc3ff890f02b63264673cceb1ae6014c2f489971a4e33e412e8ce712cd265e02982351c7e08ba481c0c3032e06144cb47ff82b600b42258d5700a21ffc26d8c508fff240c2f5815b1aae01443ff802d001e16b4225847301d623c44578007091e230c45b883f10fe111421985831b4d393e6ec852e9b4f0144601809f00da08b2601c5cb180536863d6866691631a8415e8da08c6303ac478449181d60bcc152444191260d4a0adc00f0b5a112c31884bf02b600bc6d3415b8c621214248800f089611cc01a815b088222c42408e4f1c5a394c45d88c31932363c6ca8d651a4e021c0c387a69b2b38fc6af48b18882056c01a84850922003c22584730b8217946ca84451176326443a8e55116239666b285929cab00d402d86e90a3a021c119876d10f9365600785ad089611cc34f8de28883056c318848f090a003c22584731b2a11042f5848100aa393c72988bb1932395412581f89caf13346e54e558b9617ac1198e3f0452300e12c825b1805394e2258e5188e60292727c4bf0b8a132c3928d01088911066ca815b006a1214248844b08e617044878e4f0002111445d8c9908821ba471f86f6888308cc71f84409c9f18c4716c00f097e16b42258da6994f1a8415e876d0d99056e00786a1006a18c42428491097e16b42258473099a02946f488bb191a000464c8cc5124a392c6538de3090238b46b2815b010e08cc624801b0bce0ca411683210f7a096459b8c2706e6393617483e8994f003c6538d949c9713342e282f3194539263d6873f1b6118c6225800f0c6239242d6802f098e10d445b80e700aa23c2724c44b001e16b4318802f098e11cc6ee8e458b8212022fcc0e70bf122c6007876d006a112c5ee85e50922121445d8237193221d42c9887d9ae633ac0a88e4502c518c6318887d124600d4458844b08e6124424280550c76392c27f8e4901121e9c71f8841107e33cc64c84450b061582725cbdd04be230c6c780a29c9308cc02a8e3f04b6391e6588ca5045118c643e89231ae622c46758035001e112c239805b09221214228844f08fe11ec2408087011238ec2e081510466111445d8c9910ea18c43b68e458f4a12ec1fa82fe8c6308cc0b68d730492090c17c8c37126e34cc269863089ff172c3de814f09fe1ac271fc321064a38f617f8c1c9b431da43634c2d88f2083a43ecc2d1aca11cc225800f0b5a1a846d08de3006a22c40758491090a1144227815b010e08cc11f8245009e006c59b82b905ae0dcc1b3821b10fa0ca43de830304d60fa243ec87d054d38b600786a1064e0af407582a71c53222c706cd55190d378e2e085e5120136866168d959aca05f40ad4d6b913a22da616c00f057a0c9c2d686a11aae35ac458844b08e603ac25182a71116323422184c91a8e30b4248848508fa11e4318808a985b01546164d6b889611cc6adc5c10bd224026abc9030901351e2e586ad0f6a36c2616c23310f9240e00785ad0b82003c35089029163003c2d6844b08e61714458802f1243131c6ee48b18ffe003c34f85c50b5a112c239892311622482498c90d0891244e3d18912925f061404e492d918223da491cd7319f22cda490c7ff001e16b4239890f0922120423e8479090a123c2468451089e112c2e28445118621846c788bb006a015434f84d11242021c045863b0486092400980a30f4e096417e812f129e18ca490c87500aa05440b681630302028c6588ccb044224841748122924335cc49b820f0d6a1f043d284ff0eca1da43d9880c92270bd437c490f801e1a7c2e285ad1207240c486cc551175240e22584730889240666588bf917611123ffc44b08e6243a106c76506b505ae177880282b71244242808a816b134445d8448801f05ac0ad800f0ffe02d42258473005a121424788bf120213041068ab50b56369a106c9010ffe056c028844b02b2083411d8c72841b11cc00780b50ffe056c0b58485091e22fc2d985eb04192406239800f016a1ffc0ad816b090a123c45f844b18320bfc052818711af230c6c78cb0917f00b402886ab0896341c0a788d7117e23ac44988ad18a216cc5f885eb0c4e00840ac83f70c4608cc3b284ba91d7039c40c48d78d560b546b98967033a1b742d9876508c63144456855f1a2632e44798445115208ec627416b891e121405a816b08e6112c2e28445117622540ad8c510b6617ac55a820d841a189a18ac071062a01ca25dc35906ba0c8415c8966862b08cc22f862682b712ec0ad844b0b56378c18a48a986421a04195462d830e310a18ac00f05aa12ec35583151b4112ee0b587ff016a12ec007815b005e1244242862c914f22a4453489d91522272438c8a910e1001e46b800690df235c43748c191ae23022c4c9030b11))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec3fa87f70ce2156c2554ad18bce2b445c8c5e71a512e262d786830bc12e166d68b7f86aa2c1644e88f8960723cc3034a6184fa245c2af88f30eda313436649798f76066a03fcceb1ae60b1c03ecdc9056501ee2178ddb088d012617a81830249010e01a8d73124601f46758e5d00fe306416a82e905fe044c4b3815102c60c841fa818312f204ec0248043099a048c6968ce310ce228c0db83b50ab6157412c84ad096601ec3468261017125e601a811302be341c36e875d06791aee2bc8c2a80ff01fc25f807d19d639742268bb912f21aec2e0847500b619f4266803b088e04ec45d8e3b112a270e22f8d228d7701fc25f844d12f22ee403e80351ae6172c35d8b0302c6037c08989c305a2025404b8a61160a072425986870d1619342dc8c64960701fc25f844d16061aea5b7c75d0a721e2a581c4cd03022efc530855109ae149c0cc46bb80fe12fc226897900fa33ac72e805b0cfa133401d813b019a38ec22f8d23112a232427984f10e52156c615407f80fe321403e8ceb1cba248c581876d0d76060423a8b6f0ce60fec3c78b911cee2fb25b7c4750b821cfc6e1850d099211244618d8f10c2047c002825f01451aee491807f16061db42f28c850b5a01f46758e5d18622dbc339878f16fe2e2473b89230f1e32141fd86730eda17942e085ad17222e6421c8421173a36ec5c284d309aa23bc172846708d634cc2b5893b0f3e1aec3fa4b89924601f46758e5d190a2dfc1fd84af09662fb45d5846708d615a421c841517fe134c6994b7f87f62dec73b8bce96df30c402d8c8500fa248c01a873f1b8612b4259850d08be119c23586710992134c26a86031a6623bc47c83f5030634b444e812305d2281c60e82b9021e0c84042823306a92c0e03e807f190a33ac72e89231cea060423a825f08da243452fc3fb14be2c0c20d8c21052212ba581cb8908422dfa52fc3fb14be2c0c5b7841507993a0e67a8bdc9ceb321401a807d19d639744918c3108da243437484af0ed20fec40f861b17322dec2108b8480ff01f46428ceb1cba248c741876d1cea01fc1fd878f1d0a3a1c20a841b0f7a0a0c148866a9d0f32140c08b911732296421c8421173a2e1426984d508ce11ac0cf8d329d0b08dc743407f80fa172c6758e5d0f5a1cfc38b83011caa1a346e188010b1a12ac06d85e100fd39d64918d73006a01f46758e5d190a3a0c3b6805b046e3a141fd878f1d0e3a24347868b08362acc4b98b990cfa108401d803d170a086c0418e749d1330c46428e8707f612cc74484150f7a3a2e137866a9d132e4421c84fd17393a1e1fd8abb103e2dea742cc3110013a0e73c83fb0ed217ac2e58e7f03021a1c2368d85095612bc3dd87b50f7a15bc610819f1d031e2c52c4e7f986239f63438e7b88da12ba73cc5eb0b961a143d68d849cef0a4420d407f806a35cc070807f043639d616881129ce721ec1164e7198aa247a737c087127b08cc22f860a8dd7163433744dd8bd61a146c286690f321ecc12c83f505ea0ef437c88d5114501f601a8d730b8a137460c82d50226058c03e844d0996111c46188610d530ba4375812301b6010c0bf81810b23016c05b407d927a137403e85c509a21644354847510ba323422445918bca35cc35582d512ce0c8401a811302c6054460c82e9124630c42c886730f360fec73288fd10b2190c0918e6d84b205fc05d4e658ed639922c8cc3100b604b460c83130d560b543a48dc3033a12cc2c885b70b621a6433e803d043524f626e82d518320ba4355807d0b8a16cc0ce86e10ef61e6c49e844d0996103c735cc8f088d24f63908c1905d2142426886f308da249c2568cc10d5230c226ec07d0b8a16b434f84dd0bca24f422684cb19f6111a49ec07d09ba17942d6893d08ea1a7c2e284d119f6112249ecc85124616b4618876d0d3e17142688e6b0e4619cc3cd83fb0dde1fd446a893c9cd717946e18e69895a12cc22f86710c062b462b588ee921b319c447cdc30955137634f85ad00fa1714491803509a224342238449089a11d40978c8508da30c437484ad095e08cc6e1861b0d221c8c3b4874f15a101f649180351ae601f426e82d50226058c6b986ab05aa259c60c831305d21714268888f089a1bac223820501b6230c184886107a60f5409181810175223e2688d730d560b544b3832102c6054460c82e9111e1dac1fd8e690d52399442c4e6987f61dac11b8c310976224c696812302fe060c733c26f0175399643a8797846e0d6226ec797089a3214097892300fa1db426884dd0e460fec3c78e650e9e085420d85031739399611b8ad089bb35cc3cb844d190a00d4097892300fa1db434f85ab0b8a1a346e18801111e12ac070811308d60ae426e87210d8e1e56471891089bb143426e8795101a205c20887b289bb148429284dc8f2f01f42d58796911f1a346e1880100fe12aa3cbc69f0b8a134444784468f1f1e5c28c878e95a30fec568881f175d200634687b99b8612ca03ec0351ae617ac343846d095e1ee416a85b3022601f431347b988da1a1c25780df1862030425585ad0ab611b434385eb0b8a248c6b984d103021ee4420883d19e6235448a8939088e11346e187230ed20fec3fb8e2d0f3216546c247b98bd6248c3dc858b0cd2096402a809a8f7317ac31180550a72026c12c825b0cd61ee43c588009cc7) (ReplayFast.packedGroup 6 0x14c01685ad097e113421a88ad1a2632e42238ce70b06158432ec23104b231c20b7c04301a635cc67c82af19d6259c02982cd06420ba4693802d0b5a39c40b78ce704ba21ec64c88211142045c1df83b50f3e0fcc39f8c531b86319c40b416f81a639c4021802d1ae633e4675896700a60b3419082e91a4e172c2f58e790d0e19a46308d8504b2228c45287990f761c0c2af88211aaa209c0b78b89022e08a475585b5180e197404d843900da10ca603c267180d39c60218d7319f233ac4b382cd05d2349c7478ce71ce221ea747c32105d2172c2f58e790d0e31844518e7199c638866428c8b8306048a630cd850f321994642416f883a107c6a6816f08d21e1c2b78542980f04b417c4bd99b0a19a43cc8259077d0abe0218e21055d24d61c7861587e60ed2157c5ad0d3e17140698d7709a2185439186f5124a247c494858918aa229c2f18687190a24d42ca8d850cd21e6412c8ab907c20aba55cc18307f20ef249acd7719f235cc66689670f3a0c84332c18307f20ee230ac04301a635dc26880530b5a00b434f85c5121a314c6338e8f08be030430a85950b36163c312823300ea20c448e856b0df217a43cc86648c2b03046338c531aee16b4016869f19f235cc66682b312ce0c8430a82330e0e17ac5f4858b180e19a437c8259126a24a406b88a717b11c1e73889128c2b014c34f8075106224744898c8a81a7010c0698e9b0c2a1c1c266844d1d4a3142383c04308c616ac67582d51a0e1b743b28ea28c2b034c74d804319d60b542d98eb3089a30642668d7d046a1b840ce87090e0e2ae44bd861518c127763bd89dc9d67341c0ce4eb18e521b3a755c5cb1d553abe2ba84b288bb119422e4ead83060fdc3b489df141e066c296878a808301045584ea98e7e370c2864e9b81a6010c74d84cd1d513aae2f58c649d5300b42d684bf089a10d4752cea511593a6e06980430b5a3a6c753c76d08c63a8e2f38b9110ee265a74dc0431d36034c71f890f1d453a966898cb9088e160c4cb4ea3805a08d40298e9d10fe32e441c889300ee117c486876907ee0d6274ec229186e096412d8c709d37010c0698e9d197223bc2d68e9b0eda118c5c84e9b8086034c74e802d1ae633ac17f890f1d353a862dd85c11d3f1ef42f586871b093a7611a8e3f00a6265c1148ce70bc6096465a4e9b846a014c43f8cb91072224c03b87a508be1da44864e998b961ef42f5826f0cdd3a4e29085230679034e6b980d305aa1aac4b383210086306417485c509a23a4c22684471176323464c8895124a3144617c5c500a608d411782290b0e17a412c86f90d0e30ba749c0d300863a4c6428463047635cc16a86ab12ce0c8401681571d2f014c2f38077197608ba749c0d309a20b5435585c5008616cc0ce86e10e421d243b28c851ae60b54355896706423064174815707f63a4a74ac929114e0ee2749c053046a0d644498cb9123a08bc2c386f481a7010c71080d319093a4641d88b699171a7c65c891d04521bd437c82590e461e646454d758b5a10dc6ba86cc926311d44984e21899e3882617c7990cd50c5603882330d0e01cc18a845f0196243425586290a9630ba747cdc31d13319c2594e879b0623b273bc0c11cbb117c25740d3808613440698e218e4a264a568c6710cd5264e01685ad097e18fe22684dd9ada10d2069c4d10b8a010c31f80d300a2030c0c08cf508ea137417a83f502ea28fc4c9828f025e104226ec0430186055c34f802d0b5a3a243d9876907f62b446b985eb0d0e3a1c3348211042e39da069c4d10d3e17140218e2101a6244c4928d551889034e0218e2105ea060c31f84d10d3e17142d68e5d1002034c06c8e771d1e137273bcd730b2a171c2e682c705653886268804302ae1a7c2e28d73005a16b473b8e911c423154391879b123e1bba748c5c50d3e16b40218e8f8eda2b42710c90d00a608d42f4845f1c4221ca73bc5ad09a2055c34f85c504de1ecc391876907f608d456885eb0d0e19a433585950f3212ec73b86ee95a3118c5684e878f661c8c2f586870cd219ac2ca85c7056e1d3c1e283dd14ad18fe02182e90c7e3a1c2e284d100a2030c0c08cf508ea055c34f802d1cba1a346e184ab08be01cc418891d107a1be404d8e8d8f3209643354cf5889233d404e4e878b8a010c0ab84d105d218fc02880c31d0d3a260288259013608d441f883300e13a1e0c0812310ba34b4646882710ce112404d81b308ea09641fd87b29d0b1e641dc4e5d83061a7c39186f5124e3304091483788be243231fc2e909a2010c0ab869f0b8a18fc1fa8183024634b46608867124e06cc37c891301821e74400463f85d2010c0ab869f1cba16b441b84d10b8a014c11a85e918aa23b445d891f1b06112437c863f045920de13784d10d3e171401685ad0f661c8c3b486f5124a249c48f8837198222ac09186c5084204840bf80050176030403947b38f661a343354e77913a24a272ec4d10d3e171402184471176323444a89250dea1c8c72e8e758b5a315272ecc511cc534a622685c1099a111c45d8c99112a339421a46b78d6e23da0d3c44d19c6157c0d38e569857117c2564c2181be022a5ffc2e919452fb64888d13088d13be2ad84ee979f22cc322493f91d224fa0cfc575095905d60cf852302e92efe02f845c858f0b1c168821a97731da41fd86c51156)) (q (ReplayFast.packedGroup 6 0x117c04580df018201542f385a901d6060403c8259043a32d42cd85591dca22ac2504ee581d6216441f809d087f10fc08f44a18d42331425088ae8ab3179c2d486a111c6162443989111116001c250c2a9085a183c39086c480f303ac06f80550d423b8c420883f19c624544108c99085a08c436682991a6d00fe0b587670b9622043de82af1aca179c2d486030ce219ac6c2825904de09ac2cd859d0b3e17cc2f880551dca3b8c41f8c9904620c8406f80db1aca00d401f8ee708d601e4250878d004a0e2c07683cd09aa1562773c1810ece108c255805d0ade15a40cc878d14e53b9601a808b09662f5c042846b0ad2017429784fd1bb13b8e06080df0302026a770ca0515a31ef45684edf8e7e2042157c16b0472014c44085e70b52010c3508463055e08b412c8edf1d3622b42af856b11e6170430587670f653b7e0b585e700a608e4157822d04b2220402186a11712170401684630b521ecc3b38ec58c1618c447c488182d6179c2d480430d4222042e28589111631da3fec7670ff92ee6618851c9163330c4464881916200d4021832902d6179c2d486a11772170412e8ec51dc223b40278055057a360c6188d65110208aa5dcc043065205ac2f385a917720af43b68237185e224c4888355194e0fd476ac4bf190930be65c871f045e00140834bb99162010c194816b0bce1a845dc844d185e3a866b280350bce16a402d8c310a3a021422f82331a4622b42af8cb90ad623cc1158c4f04b21d9c05e4bb980860ca42f386a1177230be76a856097db1d9c3664bb99aca00d402185e70b521a8402d8c310a3a0214400845f04661d9c30588ef0e3e31da458c043065205ac2f38053047208bc157c87b10fe32e42af883911de0aba230c7670c150abe74d82ae85af030405d416b82d6010c16b8327057a1a842d684610b8a2fb45dc846d121a1c8c3b488b11222246c455856b113a24ec2f185e90d0e12ac2ad857507f60d543fb82330f32032c3134bb98d420af45f685c50b5a00b45dc85e91d0e1d025dcc23500a63a845dc4bed8b8a16b42678725097e11345f686ca97731a1c5dc8ecb185d3a8611a8053064e20c441a8cb9122a08a412c87b30e4622c2617c07500e2117c0ab857509552ee61378e630cd61c8c3cc88b11222247409f4461864e3a7c75085e90b1223b44458d83054e1d0437b8005006a11b461884610dd105ae02182d7064e0af435085ad1dc21a1c5dc816b1116209c617846d095e030461880df00aa096c76bc185013530be02182d7177205ac662891f11163554177832709a230ba5dcc0430d420b5c15e83270b5a3b8476b84bf089a3b7c23685cb0bd639e43438d850e5212bc3cc8bb901bd3b7e0298235005a3a7425b84349daf010c16b8327057a1a8476b85ad1dbe3b862e085e91d8a1624002888b054d3b7e236890d07ee1da419385cb0bd61a1c25584af1b0a15bc2ba80e10f6a105c19d878b16bd3b5e19386a100a608d474e8ed590f635a463b4ec385722cda74ac4d1088d0b5e76a85c51d2a3b0c2d68d6502fa010c350846d0c32022c027805b01820b5c2d7cc551dad0b5e0be8d6508da022c07080db0c32006c2f586870c4e162c2d785b50cd209ac59b82d704353b5674a8ec30b5a010c3508ed5089a11b430c805b1d3e11d46ad4e9f8b963a7a76ace951d8616b402186a11aca05f4750846d1daa18640458c55009e016c0608ed7907e097c23a809e9d2b010c74a84bf089a3b5c2e282ef099e1c94651cca3124e20ac2794ed79d863a542d680430d423b5a76ec72909ed3b5e6b2817d008611b430c808b009e037c76285cb0bd639e43438d850c5212ac3dd87870af53a5602183291d8635940be86a11dae1714177846d0c32022c02d890d01be061474a4edb8b8a31dc2688ed9911632342234ed780863b0c2d686a11d9e01547628ed58bd6172c0be868708da361430c862709561eec3da801b00be01742c7856f1da714bc768c4d31bb13b3e02d8ecd88da1862765c0c101863aba5fdc72317f53a56391879d07f23a543784ec9897e3b1e22684349d8b17042f48e8701893b0e0218ec309a2171417980eb00a61a8401685ad061a001c445892510e631dc725813f0dea17a43cc87210e461a342008dc310293b0e0218ec181d6014c350802d0b5a0c34003888b18ee3a8443985e30bd2172c34387bd1b093afe2bc84b29d7b1d9436e4ebb8642118c0168d7304723a5c0a881129d73243c74b4eb784761db42d4802d08c612fc30586b78d6e10da72ec6711cb938762d98e1c880b10140ec4eb5907a20c2752c6b30f890d261a4822e980f360c494416f91420efa069c1810186026a021c0431ae6034c67c816f0d5600b44b38053180e16ac2318d3f0bce08e443d887f1972157c41c88ef1d3601d4502860b018219c43b286dd1d1f14242594c0781a633e40b786ab0a2105be021816f180e35cc0698cf91d1e22b474d4ea38b521d9c33986049d3711346284e8f9972247469f8c9512ce0ba467585c51ce3133c6514d3f8642014c69f4c6190c62162603cc070d3e17140b78043171316a447188311711301e0b780d319f2010c6b98ceb12ce0c8402985e7047208bc43f8cb910722e2647782af8472179c02985a9005a118c50280750c1619c406087670f7105be0698cf9008635cc1578ceb1a4e259c190816f099a) (q (ReplayFast.packedGroup 6 0x271c42985851dd221646968cc510ce0aa419087b9071a0e2411983f308020ffc6da81810aba06ea3dcc0eb1dd2216466282a906421ef417085ab099a3b6c35385cb0eca3bac11987b9119d3bae6b2838507fe345c06d8bd7166d0fb612c83ec9dd31334770c0eb02411b9602a85e7087e39cc479825904b63b8224fc931007e1c1c2d585e70afe010c075844d099a3664300812110ba09f424f843308be2ee2300c6a705da183c39d8600893f359401a85cb0b56010c6aa88f51772128437282331892127c19487bd119d24f66b280350b561d945dc893d09413b9e119860a9db70c344724d9980a600b42758e9a92631c1c02186a30b56171422688631176271a383c03f0b660b843bc872d0afe17ac01f8779008603ac17086a3099e0bcc383805512620c340168b3388da0632498c0eb10ba222c76f8dcb0552059419083888e0f010c17984cf0d46171422689c71db6323473189250e4e1bd22bfc043007e0b842f4857f0b561c1c6cc85c1089a133423a8931138e2ccc14e88bb19321bda772c7b11a7139ce11c843f1ce5366601f86a70b560b842e0844d138e22ec44a82e51d3600d46b28bb90942117c119860b0c0e1d9433987350db91c1e01f857f0b5617a402180eb05c21a8c2df84cf05e61c1c66588e311da247c4778d990dea103c37c82a90e421dfc20087990642203c1c48671140a359276fc0eb157a372c1ff457f807e16cc17087790afe1cb635386e08aff00fc3bc804301d60b8435185bf05e63b7c2bf8d6502fa0e34190872d0ded15fe12f80550bd200b421f8007108221ec43980d30dee15fc0b2832107193b7e2df8ecf008603ac029802d089a19b44e34ed7861a21746974ec98a7a1e32750c05101863b5a725c02d06192af60758abc9ab713242864d5388be222c47a860a994b34b408f4c93862e104a63fccc7024930be06080df030202825e0cc310dd12eee4e38c7f19b12af60c382ed02492aee0518ab79ac60eea443c79f110d29ce26984d50a5d271e26684469387001c44647718f321e6c3b88762911f16b422684bf1bb922062d68ec88e730bbc2e080eb09a21ce4489482b8bd2191443188fc8b27037c2c946eb81d60bb464945af9aa60a9a230c589124910fe0168820855f09bc05f416b8b161baa01fc16b0bce010c35085a9007e17142c4888b055e0af424842af80861a840b585a9007e1714431891f1c960abc02186a102d616a401f85c510c6247c47e88e311de179c2308dc3087e1b9402a825f0b5e11d406086450ffb19c425946e59aca00d46188bb9094212cc22f82330ce2181a21fc04302d600fc2d486a10b8a238c431891f055e1184440883f11de179c21f80550f6620042acc2591dc511862e286a10e460bcc26886f4887f359401a85a904de2ee425087b308be08cc23041a788023b7a01fc16b0bce16a402186a1007e0af41938237087e24440d384bf194d10fe1938c2e834f08dc3b685e70b52224c477891106aa2e4430286c708be19c43f7888e807f0abc0b585a900861a842ac844d007e17046f188e308ea22b44e18bb8807f156422684bf007e0abc440816b0b52010c35087bd0dca01543fe843f034e037a3fec5e70b5221ec479822d04b21ecc33587670f7319c4302443f897e157c48a8d23087e117c34684ae8dcb1ef41378ea10c020c841fe82fb07d1156601f888102d6179c2d480430d4215642e088e311de3a8c3d884011b861cfc40a88110ce237ca2acc881025e00fc157816b0bce1ef42e586010f7220ac06d87fd04b232d4335858d0b36167c34586e506061562415c82b08be0abc3dc8245110204bc300805502d601e43b385cb007e359401a85e70b5212bc04384ad0ce21a2c009801b003a007c02f856f0ad223842dc8259196a166c4a9ced1193920ae44082af025e180402a816b00f21d9c01f85e70b52010c350860b11de0b9465c856b045a096465a85f11056030406f81811dc920ae02a816b0bce16a43b3860b11de010c350803511e624540758819197208bc2af856b1a5a20ac235878d0c76254c2148bbb1b6a271a4a9c0eb0d4210bc366843d05320492415c7671a7a12b42b785750ad21e340c0819914e51ee644082af025e18043de803f1aca00d40b585e70f72117c211808b0026007406d80e10ffa096465a866b0b1a1a2c16e821b0606253a3fec055045a329477147b991020abc097860100aa05ac03c8767007e179c2d480430d42182c4778cb90ad608b412c80eb196a20642f887b90f1a11ac55e8429156d1ee655d843b158518063de8d65006a09bc618805b094232d433580b90b1a167c345803b007a1b9201fc2af1aca00d40b585e70b52010c35082330942015401f825f08ea170462a8d5b0b5e23f422680c10c8a19c433987b8807f0abc01a8d650466128402a888102d6010c350803f097e11343fe8d2308be180404580df09ee1a345e044f78e5210fc2ae8919105613da3fec5e70b5222b413e8cb9122e10fc20087b304b208c41908952887f16a43fe403f855e3594440816b0bce16a402186a100f200fc4778d2d0e3e20f42b585cb0f7a00d411984a100aa03ac21f8259043a32d4154859b05d2156667085030e2d10fe01a84a10c7610fc05144a19862363203cc7bd08021a346e1873f102900fe11982af1aca22040b580430ece00fc22f8bb90466) (ReplayFast.packedGroup 6 0x1c1e01883070ed60fec677804300820c9c01f855d089a1c1c20a87fb96f62d546ac8b748eb714e43c947078ed608dc2d586a70f7a09bc2f38cb50cd61634338860511f20b9444e893b06aa1fec15c89ee860f33bc020803f0d4e00c42d98e791d320fec20a8307089a341c4674415882a084420b430792c6259446f4041860e32146778307008211d4021803f1a0e03ac2e081810e0e370c28684c90eb61122383ca5f0bca01040c087068de317043784a5f860e00fc6778041030211d435382af006216cc12f846d1d66243416d8a5e80830c1c6428043060e01041768d9f0bca16ac07582af0062060c6188d151b8612cc256811d0ce2117c42e885911ea3314303860306a2336268ac3f505da0c8c3cf8665114622944508d6911ea399466c834f1b592e16188841080830c1c6428d9f0bca00fc2d582af19de0c1c683804301d600c46188d150082370c28684b3095a1324338845f046e1e5e30388ef1a5a32e408f817f0176096411540419862016c683876b07f6010400a8b8502a21e5c1198dad160a0d623cbc76b00b600d4044845f1b7623e444e8796970b1dac01a84a1022608cc15c8b84808319cc05c80b704c60f7c1ec83cd07ca08dc38c8b5d008236d62fb869a9b3f33bc01f83071a0e1a9c2d988cf99120abc01a8c3108da233c3744d598a7232aa69bc2ed089a170426689c7118621847704ce588be021a183cce5089a0c1c5ee4ce5808603ac1578035006211342e084cd138e22ec4618c99112a218467683271a6e16042c38c3101760964672822b086608cc22f86e89a6f010c15784cd0b8211344e388bb11862184018832701d633b464c8035186202ec12c85e918aa08ac2d5823308da1ba214fc29f02413456021832700611ce6351873899df00c40218cc985e624a607586a3064e24a263dc5eb0d0a3612568c03100860c9c26786a301d60bcc6644961864e17142dec2f312c10c1e45d8c990062010c19386f6855f00fc021802d0b7a0abc02883070d4e341c075830d115e217441f8ad10c1e34bc5a1c6e51d3d2b4623a8e5289df1e14277852e93df1c840ce49c38892262e64786ee80930bbc35180eb09a20aa44468cc51982247c024813f01ae1e7435d49618d4603ac2688ed9055124a6154888d19821b5a157c5bd0062010c19382af060e24a44afc053005a03ac3dc843f0b0e21ec3984929846a00b44948e98860f00c4021832700a600b435180eb05e60c1a3dcc0eb138631da157c031046a010c193803f0b7a00b43a08cb911260abc3dc892988c63ae23dccd070d4e16cc7598c8905721d94487835a8b7b1ee42de844d0062010c4948931190e24f625b8c509263172c0188043064e00fc2f58e9f0d0e36143da833b12be258446f492997ba32043a047b9808600c42de87b901d6014c19382351b3210fc74c887b1d3923962a5857a919f186c25747b98b82113401880430e8221ec67989c68b7b010c016844d0b8a03ac4f789c689df11a406442af80860abc01842c380a2055c68a42af8d4603ac1798e16806300fc02182e100620b0c59b812f01d6321409684ef0b7a1a9c6838eb30dba346c2c685b70b620abc0c087b90c1e047442e8d5510a6224665a826b13151ee62f287078b8211d4378c6730c03015412f864519de028a157c7770f12006c00a80eb0bce24f44778d2d0de2180408e817f03060aba378c01b002a359401a8c3109421bc405c823f06f20dbc19482ed07f20e445a146f1803600546188bb9016e119c0ca80ec8b7b16ac35186d70b8a3182277c03f05c20b0c59b801b1d990b0e01f803105c2010c01682c309de1a9c6838eb307ae1b742d384630eca16f233cc05101d63b5a2dec0510472179c76244ef858600b4018804300a203ac17988af10b234dc64242c3807e13bc23185ab005a00c4170804300a608e42f382c30d4e341c75986dd0b1a1d9430588ef11ee34b465c8839045e08b403a832904b2030465a80bb0b8205fc47180eb053e0472161c4ef0bce08e4029803f08c616ac01682e100861a8c2e288e311ce20c4477887b00ee01d4502860b058608bc1168151018219c43b28321065209641c480bb07a219aa277c03f00620b842d987790dc6341c2e2805309dd15fe1548d590de113be01f803105c216cc3bc86e10d3a1b8c6838721005a010c07582f309a223c449486f4893f19cc32144318eca36ec3bf42f18bce014c11c8c51115a22dc2af8cb9107623cc117822d140a0b0c194825915a10b0e2d585e700a608e4231802d140a031411780770c1619cc19081510eca0b0a175cd5504fa10c421a845f18f618aa161c401071107f6393840f0aba367a018c03f05c2010c075857f0e0e179c2d589310b961a9c24f80550dca359422684cd0f720ba417682eb05e2183c3de87210e6a3384467885d1116233472b8edf01be23941c4838f064208cc117887b197233cc41088ef138e00a401885850b7a0a9c161889103fa19e466b845f085a13bc25648e59aca00fc1708b3701e22f5c26b836f0aa20faa467c721099a359407582e11aaa23d418688e51a5a231c69283ff119d23962668d6501d60b8472b8edf119f037c4678389071e0c8462448cf9aca00d41708765166e006c7378bd68f731334021803f01d615fc3838931093e239422680eb0dca359402a85e705c232346aa88f5014a)))) (q (q (ReplayFast.packedGroup 6 0x170401880e70bce2e7c42e8859191a23d442684470b5611342c4869d07c21a841ed8d07006600dc38b85c90d36086c25782d908be020466b43e1805e221415c82cf098e040a1edc69d089a16ac01785c101ce1e5c35081510bf2341c07e84210e2e0ae4218858b1d710cb6018803f05ae0abc618826f0ce609a413182590bce016c6dd80b7002a00ec19684c9099a00bc4db815107c20f6c1e987190e8a04d21f0c3e11dc126de2d585c1010e021422f82330c0e23bc47988b30abe1914415c43908650f862d5802f099a132433985c104b2179c415836d0d4e341c4db82fb07c22d1e6d885c90436091416f858b03d526de1b68d070ce609644db885d0e3223a4524c7990c8520ae2e080e70bce046c76285891056214421c80fd053229224dbc67301ce04741b68d070e320f3c4db86a70e36172434d49b7968e06a44db436d805e131c6fb432d85ae016c018803f055e30c405b8015065a36ec13786730b8209a4131825901ce16ac6e9832106560cbc1ed83d30f2e05440b8837106d20db404484671d72162c2c78ce114e613046944eb981ce3ae434e86a10dc1374e02d80b7002a374c770c2ff1b3d374e2d5802f00b602dc01d8dbb0b82039c2f3879702a23b842c5858f1dd204846e9885d098e23a42db85b10c86086c3cc82fb07fa0faa774c02f01ce0ba476285891996214447e80ff0c86130426387991dcb341c38b47978bce016c043808508be08cc303879711de34b414f88e29dc300bc2e080e70bce3ae434e86a11d8a04846e988590982213476dcd071db303f4766c2b903393b1607382e9053603f442588b30c861e641f583fd02693ae62d5802f0b82179c2c48ccb11ce214445d88f301fe111c21084c708621a9c46742af807e0b5c2f3805b0062171426882af173e21744748e17186202e400a85ab0b121a7434f86a3059e0cac4b34e1784b209bc3cd849e855f13442e282d700b600fc2f38c31017602dc13780150f3627bc1578e0d86560b3c355896685af385c0188153007e039c16b817f16eb039c01585e70472014c5bd800710a2217443f80fd023a08bc15c82e906420a645ba42d7807e00c40158e7d05ae383273ec25904de179411c8e6f80a6399e003887f04593836018802b1c1a00fa70bc03f0b8a399c01884d11c2e02ec5cf8b7b10b9399e12c826f0f3619cc732c2391c37014c09b4e178062039c0a9802b007e0304706c2391ab3014c40c883100e100fe6ac818f007e016c0be8167019a36ec042403f9ab2063c01f8e0d05fe0cac67582b7002a006c06b80b69c1b00c401580e700a6001c43f8b7b10a235640c783ff007e3a642f480d701760964116823104660c847608779070e0e2c15c815101f936ee004800b016d35c626084f09ab300fc0188d1500b605f42368c310dd200240068033006e02dc05c826304d20f7c1ec83e51ae235646cfcceb056d35c626484cd0e321d143a1821a9ab33454236802f02fa016c0738c310dd2022c0048151016e1cb46e88b9e9a2b039c015815316f6214407e872d057233be17f8b8586562dd667582b08e5b03f415c82bf0e0f1de42d9872c807f1c1c01884d1007e2e7c42e8b7b170a39f201fc0310b8a1c1c137803f0656134407380bb16ea1e645c2885d124a04845aa82e9059e1aac1584b8598622dee0158053060d2dd6343866a807f134407385eb13de0bcc36b879910b219bc662858b0b2a00fa5aac7230d3e1bba383c7070ef216cc5238a5f859e1aac3704a478f3627be09f885f0dad23762d98c88919f237407e47078b8a1e6c391869f0e0e249426886ee8e0f17a434f85c508c316b42c4430781ce0c3209bc5e9026e190a157c7230d3e16a423086ee8087016c06680b680830ae4081403f9bda1de470d4031855e0c1c018804101be1aea018c03113de1c1c021885310ee233a018c9ef007e33bc18387fb0e0e00c40218041064e172c643887b197233cc6b488ef119e212477284c905d203ac412844693df0c1c3fd87070062010c1578041064e38ec066845f0d76258e2d588d31a5524c60c78e66919f00c438382370bce16ac18382af0ed634ac302845f0ce2037c2574707860e1c1c3fdc44d19091566236808a860f010401f8cef0ab2212426488cf060e00c402180eb0ff6372a2acc03f119e0c1c0188043008233bc35385591a0e183c0758181023a1fee706885c8ab300c4467876b07f6010c193855d0ab2105422687fa8ab300c4467876b0b560c1c02182af008233bc3de8055190e179c11b887f197232dc4778d2b0c0a117c33884af0ab219aa467c3070062010c0208327007e33bc35385b31cf20fec383844d1a0e3a7c644818702ea10543ba833b148d1c1e677804112610c1e018804300820c9c67785cb007e0c1c2d582370e0e1cd43d68d390bce0ba44b180eb119e060c08e885d1aaa08ac12c80bc919f1a9c13788cf196a1d944b2c58d1911258e67780410b9600fc38387ad1a7200c40218327089a258c1fa8e55017a17c4133833b170a2d52469c5ab11de23cc65c855f11a5258e13780bc8e0f00c40208307046e00fc2d58cef00860abc19386a70ed61c1c683860f01d6233c0c18c31023a217442c888911ea331433882a9095e117c626488990ba216447a8cc511121812467c6a71a0e183c3de826f0bce32d4335858d0ce23acc30282b91ae1) (q (ReplayFast.packedGroup 6 0x228c74248898d4e341c307818307f20ca40748eef023a096442e885919c60c1c66288a3043e0a841dc888905721e643b2816b0db524d63dc82eb0b560124033803116661dfc39a8c31126a15e40b3840d095a0764721881108ce11ac0bf87ab0bae29cc2864ef18306175a49ac03f0f72019c02482eb166630c40c187350efe17942e080310652097449a8dc3096619c477887990c86241c45382ed077d3bc612e8329030620441f98eef85da3814686cd0d076924d619485ab01d200bc22684c1086a22b445b8cb9113e238c417822b01fe040c119815105720a6c49a4b3385d617943dc8031007e19cc3cf8c311666059c17685c10652097432188ff120e338c4538cad076e0efc2ba83f302fe0762599c79f0b820fe40c18b329d5f34347024b338652097439cc73907751ee6175803101d200fc194823900a6179c777822e8e73358432147078bca19cc3cf86071c62190a175c06705d61c1c2f58b328e0f0bac0be870702ce03342ac4707807e0bac0be80670ef201241948707186211b43cb818d011612b43cf83f90bda0dd41b48b610cbb152c3e342eb806200bc01f80530f72019c0248ef1006200bc07485b30ef200fc19482eb0e72197442e80d70d0e0bb46568eae98bb007400f88de8cbb161c0298d550cb90bae2f587790b661a9c074884b10a21c7c1758d070c1e317436d4ef180a600fc01880e9018a3bbe21f887a8e731a9c0a988ce809300fc194873900912fb66608dc685d700bc22684c105d515161948ebe80cf00c4017803f0b5a131c35082bf00ce151477780cd05da37b4445871f04fa24445f687d89ddf00c4663803e8a8b03a40be8545005e222c446827d074a10dc082845f02a230c40454537889a14d2033c031007e14dc26385ad005e0bb46f6888b04fa0c1c03384368a6f0afc35084c701d200bc29b4eed8b8a0bd4775c9c71a1232b2774c79d0e4e1bca758c5a90ece3ac2752cea51b09247648e88c69dc3179c1174ec58636106275fc6a305de0aa275cc4c30205331e1768e05198e37b2747c7ab0f5e14ba744c1b70366156c06084ac9cd31e7c38ac6730e292506435886f109e250446787650ff1399635082bf11da20bc07e4e1981d21a8415f8537865214dc08241bd837a06dc060817f1b75385e33886731d7d38562c4888b1bd937fe2f2825d00a608e40e64cbb997601da6e9c73f0a1937460a986730bca1d9c6e986491d4601b40d9886b10de213c4a08dd09ba723cc172884f1276374662387f4833f035c0cf4d9f8056039c0a980ff16f621426cbc331056d350e0298c3d1a3f23c44834d158ce231825bac18302a62dd265ec0530472238265accad18861ca41cd87f498c3097432149b7863204d22bbc02b02a606546e888f687631e641d8873f0aee204247bc0e71a3d0ec665683b11885203e17a80b7017205fc12c81251bfe23a442e471584ba3992364c2f5124a249c4748cc11bfe048c12c817f017d0f8612e85e91bfd00fe01f840107c21b240c78167019a23da364c03f0d9209bc3d946c9806200fc1f089b7186216ac01785e708021704364817f018e175c42e827d0b121f6434e8dc3098e1dfc3a488110dba1e643d889ef059d1b262e08031007e0f844db8c310b56016c20080b70176005401d803d04b2098c3648cb51c1a31843d886a70e6a32f440788110b1619c438a871707a6374a65ec4010f621a9c39a880f0db61a5c16f82d90435318636b86a318c132d62d58031005e131c3ec88ad11c61a7c3508b468d9317042d58031005e1dfc26387d90d9222b465a8b46818f039c621811f023a132426882e9018d32d635088e28d9316ac2f380310eca1dfc34f88e31cd224446e187250d9126de01f83e1106b314c0be879788da319c31443e1807e100401883e1106a063c3cb815101ae23de2bc81d8906b0f8401f808087c300c401f840102a60f843cbc4630b5600ac02982390bce01dc6398835107211342af88f71b8610dc502860b098e19c43b28749102d0f8601f803118a60b5e0a9802b01ce34545bd885110ba065407e86d7098e0ae435582af8b661b820cac0e701fd05062ca858b0982131c70c40818af2035c744403f8102063c01f803101ce050402d8167019a010c49880bb1b7600542f385c10ce60964043808508be08cc01785ab136e1e5c3038b4711de22cc70b41418062039c040818f007e00ac73e8140810300fc16b85e700b600c407382af01020f843de8cb50cd6166c2f985f10ce230c405d80b902fe06540c98009002a16ac2eb8d43173e047426482e91979350e42e88f51a86021c042845f1b2d350e0b88ed28baf13046a143e181020abc018803f05ae179c02d85c10ce630c405d80b9032a064c0048015002e00ec01e83e1099213345a38e150bad2d1e17f832b1b3d175e2d5817f0062039c2eb82e905f60f8c08e885d0b121a743508d07168d37de12282df03d5175e2d580310bae1a9c68387190e361edc2e4869b096612bc2b784671c9d175e01785d7098e1a84081882f11d90f862d585c10bce2e7c42e8859191a23d42c4884d088e1a7422683e105fe0cac15b43e18d3a16ac01780e70d421e5c68381510bf203f421082b907b710c436e432d847e1ba2040c2af05ae00fc137826304d230c419683df07b20f341f280810992133438c87430d363a3a040c03f0ce6) (ReplayFast.packedGroup 6 0x30c473d46c9846e110619280531dc10ec64278100839f31141928235036732e4220419f807e00c40aa82c101ce00bc2d684c701fa2144426827d10d210dc22f819f07ea060c744419f836600c401f82c101ce055401780fd109e225c137819f0f6608dc3b68d4e836700c4263802f0b5a00fc16080e702aa03f4428827d11ea067c018802f086e00fc2318c3116721f620cfc031098e00bc2d6803f0582039c0aa80fd10a209f421b845f109e225c29b890d0ed20fec1ae835704460c1a024c851109a23d443481b70366156c0608576807f00c401f802f00920abc675819f0b560ec416785e70d92035c0e788ad0abe23ac479804f0ff2222642b85d7195236ca0e7c6c901ae073c02483b1059e067c2d582af19d600c441b8d070aea12cc347868b033a16dc099813105f2086c42fc26d007a253a41bc02f089a316a364c1cf006200fc02482af0762067c5ba8c310b56060c2eb88011a0e016c1678ceb005e20dc3cc86dd10be0ba43648e0490bf0acc158800d06e20dbc0424837855e0ec40188049033e16ac01f81830bae341c0e78b751862179c2e582cf19d61c5c6d882e91c0a217447a86dd0eca13f42bb41cf855e01241d882cf033e33ac01f85c10bca073c06b825d106e127c3bf8735081a15e448588110ce2292224fc5e50f3e127a41bc5ab11fe23f467982e50e2a1fe668385751d7a15da38ac44d138d073e157804907620b3c0cf85ab19d600fc01881830bae341c0e7819f0bca1704157804907620b3c675803f00621e7c33983f904ba060c39c8643064223fc1588ce311f50f6e3cf85c10e290ec60cf85ab00620ec42f383db01ae1aec4078767112a157c46488f30aee15d42268729099a38922bbc4b3095a19c466843db833e01241d885e70062039c26385ab055e33ac6be802f007e060c5ba85d700b630c4400876707b622b445b8d2d197220bc70281030bf20ba415c8deb19520ac45eb842701710f6e01f8031033e16ac0c185d700920abc5ba8c310bce172c675802f086e117c25784ad0ce20f6c47b8e0509920ba4284871a87b7217442c88f5109a18142fc83da8763067c2d582af007e00c42e085e50aee035c40788ad112a157c4598d2d127623cc3fc840d0af212cc256867108be180c3b283b118c11fe6018879f0ce61d9c65a87f90c91203e01884c7005e220421b87f98aea30aa2bbc031033e16ac157803f0306175c2bb84c91d5215dc01f8183033e17942e08031098e1e7c339876707f2374461887f9115a22cc63047f9833e19cc01f879f0bca17042d58031005e10d421b843908be190425688b30ab624e43fc4577833e179401884c70b5600bc01f88f70aee217442c8c3104fa23d442684370fb23a8c2fc87c988be0f6e119808a833f01241578ceb033e172c2f586871b0a0f6c16787790b66008415987030db50f6e01884c70b5a067c343802f0f7210dc22f84af01ae367c618419f80922fc401884c70b5a00bc3dc843708be0f6c440819e87b700c4263802f0b5a1ee421b845f007e060c2eb83db12191ee645688b711d620bc02985f9186211760be855887b700fc1fc879f006200bc26383db01ce16b412e85e90b8210d421b843908be350c325805b186205f448284ad0112022c437855b02a206f21edc8f70aee2164618817d08da21342fc808a862b00bc2d68920855f0f6c01f80490d560bd418a877f059e0abc2d5803110ae1d2436e43db8f921a7c01884c7062a0abc2d585c5005e2e244718c31115a1f6218ac4d100920f6c01f80310b8a0abc18a86ab05ea117416787b901ae15d425984ad0ce21a3c345845f0bce16ac01780e7101e23bc3018a050eca2ccc36e817f17be217c092480f9a5a2064092805302fe2cca3dcc03f00620bd4017879d1b8e1b2642e8ce3060e228c332822515710f6e26882af0ce600fc01880490b8a0c5435582f508ba0b3c2d586c901ae15d41f084ad11fe23f422f88d505ca2f7c1ed46c98ce6179416786ab0f3a16ac1fc87b9002a039400d8dc705ea203c364885d18622f7c47a86dd08c610c23dcc2cf0d5609741f08d6110391176018803f089a3bb218ac5ab098e1a7c3b387230f2a1b12157c0490f72314c15787b908ba17ac018802f007e16b426380810f92200448680c11862117c0a98053062a3a4421b47c98062131c017844d0e4a133c6b688808f7301245f8845d0b8a00c4017803f0b5a131c3dc87c9124a09f421b845f0d0e035c25747c98d3e1f223dcc69f007e17143dc87c985ea2fea3e1c5951d491ee6018803f17da249a22ec0490b8a117462987b9055f1aac16782ae8f7317a4018802f0b5a131c34f856b115a220441b843688bb00fc02485c500621ee45f840638bde018c22e47b98bd21e8c01785ad098e1a7c6658e270ad6247c4568b55087210d2175c4c7089a2f12033c7c90a421f0a024c067009224d4175877f0e6a172c35389651ca90bae17587b9126a179c01f832900b616ac018888902ce033417688570aea12cc25686710d1e1a2c22f8b3302fe352445188f30c06181c1198085001202e412c83b50fa60efa6a4c0e91a912cce0668167008636ec01d803d094204cc122821a90af00bc22684c110ae32b2444c93505d6012401f85ab00ce00c401783f91de22ccc338888896671a9c683860f03060ca401880e91dde047412c8ce30cd6))) (q (ReplayFast.packedGroup 6 0x126409803101ce200401f8051006200bc12f85e9087e012447f8ecb0ce21704322482b859e0e22409c475007d200601f803100a200bc073880110320ffc4258c6c90031304028802f01ce097c2f4843f103221ec425850f045a0f64081823302a22a623fec4c90ff3341c2864755800e21ca306c83f11fa1794306803e8d770144015815301861aec60b470780a200ac0a980c301a61aee75a80728c1b027c32280c11c2d15ce028825f1025152640c884a897b015404f419f80aa012202bc0e71d71012604f8821108100fe018803f010201240ac815500b6033402b823712620c9435d802f0b561dac1fb81370aea12b4259845f0ce2183447988f90abe227421b80fb06a904de01780e7098220dc44488b70572215202bc03f0102015c018804902b205540668e170b5617042628575095a117c25e40578b8202042f2803f006201240ac8155019a016c0a8818f008602ec6dd801504b2098c0438085046e117c1278e170b56078c30388ef1972238c11584270d3a0c9c4b34049807e020402b8237026e00c402483251862067c35d85ab0ed60fdc1ac88971132213c47a83d90aea12b4259845f0ce2333a289c2591b550f6601780e718bd067e018803f033e020409b8057046e0124618832507ea060c2d585d710021dac1ac8893113634b443788f71b8e36f42648d070ab61432063c5cb1c91012601880e7007e020402b813700b6067c13780c7126202e405d801502fe00bc2d587b30ed60fec2f3804907b1031e09b8c3080af170409b8081006230c42d580c700ae117c2568575098b1c546ed883680af00fc0408057026e16ac61880c71c2e12f62f282371a3a30da17bc0e7057623ea0c4cb3902df38c424f40c7826e015c61880810b5600fc01883f50306175c063845f095a37842ad8dc3036e1dac3cf8d10818f015c0c18031007e0fd409b805b186202042d5802f0bca031c05c8015046e05bc43588f3036e181c2ad87fc82df039c671884f1ade36fa063c031007e020409b85c100ae30c42d581830bae00bc2f28259046e1c1c6e184b30ce2181c47788f3116634b42af8645105623da02ccc9902dd015e09b805b010200fc02b845f186212bc2568059031e15e46dd80bb0112098c6da40598062020409b85ab005e015c22f8c31095a00fc11b80e700b601640bf81930bae031c3fc8dc30da6065407e808707f610842b983c31405016661884ad095e016c040803f1b7602ec05b808904c600ec2fb824f0d36082c09d8dc280af00c401f8081026e08dc0cf85ab005e30c407385c10bca0bdc0c78e17008602ec303801504b223bc47988b31a5a32e447588e30abe190c322822b00ae016434e8437086615243aa843906420c9c26284bd0a260adc43282e90312049217bc2371862039c02d82f7017202ec00a817f018e0f6636980fd0d560ae46d340c79096214469688f51b5a031a17bc2371862098c17b800d006e00cc6dd824f07b20f7c43486ab056d0bde13182371862016c17b80b7032620b440d894085ef098c01d82f71283093c105813485ef00ec00a882d0942051443486ab056e0bdc09a486985760c9c4db8a96905b30c425086e90a7e05da3ecc3bd07760ba419082b68c23039c15d8d7e8ba30bd46d441378102118c018803f010208ec09b44918d46124209bc02b1491020601f80310102056409b4081810239fa09bc0810d0e00fc11a80310056039c5248e771ab102060cf803f0062170409b815102b2055402d8c3108da020425780870ce200246dd85e9017205fc0c7825907ee1e7c15a873882e7060c073886710d634b44278dc7188603f43538d071d9904de2e0803f0bd205cc12e8325026e30c423684af0ce21a5463383f70f3e1ce40bf81830176010c0dec03d04e504de12e8031005608d40298c45166621fc22f883900e20304257867118ce1e7c09b41738b8200c40b980d7037a11b4256855b0aea13342608715089a33fc27841bd82e6035c0c780bb04b200c401785e901ce00fc11a8e6e8367208443d4173807e05cc1fd8c670fb200fc0b983fb0062039c015823516f6356442e81a9018d05ce018819f007e05cc02d8c3108da00bc25784ad0d22319c2ad81b30d4e06f437382ff0ff2021c004800d1b7602e41ec82b6837b016c15d83270da621344278869112e06f44168352836719c402d80e70b661e6c4f786ab128206dc0de817f011202dc05d8611003217446bc41738062039c0cf85b3007e00ac11a817303661aac5bd8a491ab2214422f80c1032a233c25784210c3627b200bc0170032237a524c05311d62922599cc4500a608d465d4a61909603f2524c83100ed203e03b8819106106ce19382bb02b208d40d98740839f0f544b3419f807e00c4160819f039e16a406b8a49046e24c419286bb101e35ac63c4a49833e00fc0e780d70eda17942d485c1101e22b42af8d1311e61c542ba857692cb16a4231823b14c210da4a7c03d0171073e0cf8031007e0b0406b80810ed200bc2d684c7039e11b407384ad0aea1ca41d586ce876320bc48d41cf833e16b401f80810ed2035c01882c102b2073c498880f046a0fdc45b889d06b9073e0ac84c701ae0b041d883f7039d0ec60ac818f046a02ec12c85e900a608b41d8887a926b10d445b882f1243039c081490d8b8a3a5247dce0319b11fe629d81768fb3) (q (ReplayFast.packedGroup 6 0x280e23384790be62efa4e9c4c71849251e2e286a310e524de34e8ceb0e461ad650189110d8919ee34f8bfa875b00bc1d640f1894e125401840918cf6251c078867b14f2323449288c310c222ec4558575030215bc2b480911b8612342e284d113a635cc22d82e905ea312c49b87230b5a175461686b51c59274e07582f3024926662d686c4928f141c0184091928e014433d80f11b86311c6c785750302030c60b80d308e6096401884f90a0a129c25284d10cd6274c4cc80910e463062623c67b01e2230c53ccddf0062112c4864947805a014407880eb05e60c3442e8575030213440924871805e0154186485b8302030c737470784b60ef233dc0f1005e13440738055061a21746e68574875b16b433d41b5805e001a078c5cb036a341c35380f10f7a29e2078c3ad036a1a9c6838575030215bc6e183f902ea1c1c0788415128e252446f876b14b21e4c27e8d4681e300d42b7856905c2359408986dd01e21ddc2838c2c8e0f15d46e183f9036a1a9c68381810b96156c12d870710b621746968ce31aaa219c4518dbd02aa21c41de879914f313f46d84871859e1a9c17481df056222a4010485b9b9a380426482e918bd1c1e0c082ed0652343470043ad836a1a9c68385750b96370c42d8db118be1e643de82e914f106d62ba81810ade370c2ad81b50f321ef43da83f902ea0eb406187070d8621c443684b914f3096c4a1cea11ac62ae225cc2e9097121c602883f903021d943b386870bd6188c2c7825b1d4221044138e65114a21ae6b987d88d87039c0158153037621ac438884f1286311c0ca80fd0d861fda383c45f090e126412d870700610eb62ba81b50f7a05d43da81810ade15a46e185d510da0eb4243849908da00c43c684c714f121b61fc84151d010eb62ea87bd02ea1ed40c0825b075a1a1c329878d14750eb612d85d502ea0fe40c083ad0f1a296451d8e6b0506080c13843ad84b617ac0be86270b1e21b430c83ad00be0174539486d82fa039c01784c700aa0c344578851107e17e4771808a875b186400d805f00ba393a0dac1b5075917563b287670ed21a1c23685d4836b15d42e5855b10b621b40da80310a0a1c7473341b581860604073802b02a606d4433886b1a5a213c70080fd05d20afc6758ce090db216c2ba80c3030215bc2b485cb0ab611cc23c8c17107a219c4368e6f82a606d2436cc171082014473280c31b86156c67586b11ae60fe44368dd91a99216e2ba80c300a215bc2b48dc30ab6132427c84fb09a6216c018847308f2305c420843f01d6053c6a683f910d9216e061818102a6216c6e643ad89fa14241d64e6b850610621d6c56f0ad2172c6a38db10e3a33ac3578e67075a30b60188487092a30b2733c48d094a3612732c0eb087d18be683862e9c930ba46974e47846601540be825b064a391a718cd070d4e0f5a713c9110d990eb635082bf098e00bc38c82e9075913a62d684c709d210d270dc055103109fe176827e9c2f01546588841005e2082701c88b0b5616226f5c58b0b1a199a657c153005632ba6e8c2b90921325e2d68c969b8f141c01f4dc58efe328a6daccc511420ee2221c4c908852c165828604875f19041d786449b6700d42d486030c0e1db41198d650109263e15e898f020d21b60c28157125e06e4413886c9b571a8415f80e9054d36a6311862b0ce208cc12e8e1a9b4f162c2c78db09b3f1abc29742c79ae60b1c4b34d9b8b8a134417a8e6b0df11afe52b8a510d7e29626bfc76d06a935be2c58dc499470b3c35586dc8997259c64a8ceb05d21c9426585c5194535b602988188e5f07743974d6b881a076226cc2b909220b5223bc47709b1347635080eb1a39353e6628c769a9324443634d1d85da2d02688c41f09ad33fe015886890070bb44014cdf8b5a1db4469c8d3172133462e282f5088e323c3794ccf8a821e32462c6890bd6172c3de88c4997717ac33883e08f43059c3d04cb582a205543d04c758d4231d2654cc8b1c7531b62d28b890bd5317e2e5871a98b709840504c2b909e21025f6c3430c812f1612d8b329713179c12d80551b3632c2599c0550459177e2e585df0bba1c746c24b0d8b52329c66f8106897b097c25e4a9985e61a8c37a4a97986202da0dfc1bf038a021a524c4010efe2042501c5c50ad527be0a881008d4b179435249ed8b822f7466d864a936f11d45ee8cdb0c8d0206024827b0101265e102820708a525062f58d8485e331444568cb90d4e014c2f388fb045e0b8419082f11ae6259a47dc731132d09ee13d820104ed23de186885c91c703a40178e6491371a84473486f8f321902434c0e9115d21964208cf3089104f6108813c90ab179402a825f046e08b2306ca31012a2c320fdc17d03f5143e22f808a89db179412f82371ccd012601f8055009106de2e084c4809300fc12f8049006200bc0738821115e210401f85c108ea028c0c0860c8093012401f850f00aa11b401f825f006200bc07388191042212c433884110f63b8c25784ad18ce156c276857502aa06041fd81b689db00bc07384c107b2040c1a384ec8a1f00fc02a804902fa11b401f825f006200bc07388191042212c433884110f63b8c28784ad0116156c0a881670bf2060426380fd036e1de415c83f3070d1b9e67586e6905b09643234049807e00c4073802f0092200602881b30ae5) (ReplayFast.packedGroup 6 0x98452d8a3d008f39ac141820304f1002e27e8061008e1c2c0d1800b1a0e1a9c3fb856f0ad215d40488dc30ab60b5c3e387191b4e18bc0ce85cf061e0c1416a82cf005e05540b98dbc85af060c3cf83f90a5214b40cd8c8f0ce62a1452a87610eae105452586dd049b0ca416740618aea011c0c18dc301221e7c1fc800b0346341c35386c30ad214942938dd90f8e066c19b8719049a296a023c70b0346002c68386a70d861fdc04885c10aea370c030805b008e0fec16b80350dd2021c119815102be0d5c2d98bf51d6617a43b2877505720b5416d833f06ba0c9c40f889316b22d745ab8d1319721084115863908890d5e0a885e50ed616ac59c88ef11f222741ae887d06b20a746d142d78aea370c023809106ae19cc16b821110db084c09a43578aea011c0aa870b005e370c1fd80610d861fdc005856f10da08cc045862902ee1d9437382bb0da60c9c427889706ad21b62ba804702aa1c2c0d1802f01ce370c1fd800b1a0e1fdc43682b901fa213c44b835d0eca2fd2436c1a30b66002c67442d78aea370c1fd870b0fee0b5c1bec31b0835011e030870b03461b0c3fb800b0aea2ee47158d070d4e02446e18673008e0544045837d035a0b5c1b983790db90df64e48507139e10844e24047812200bc073805b1a0e1a9c2e08507007e11cc43682fb026a011c374808706fa0e0c36e486d89fa341c35380911b860cd438d87990b161a940ce8aad11fd0b5e5c18507172a10845bb406180161c2c0d18d070d4e1b0c3fb856f0aea02446e1886d01ce054c0158a4105ae19cc73e84631392285403284fd00c2064c5ea8df914e200ec08d81a9026a2d341888b8285af1de416b4a41948200ac0a980e70b662dec4288ed890db068c005886d14870bfc60c486d805a068c005809101d6270c4364a418ce608ec2318a41157e0844105825694830fec339823b08c62e0c40f8abe940308ec6d649c38bd223ec02981b290db00b468386a707ae0b842d584630dba10c4282cd6d11dd068e048800b0b82068c28282ff0d4203ac43685ad005a17a44398053000d21b60d1800b0a0a0bfc07586a105d21b0c38580910b8215d46e1886d1bda222c2f4846090db016c3508bb9006a0fec3b482bd0dd2021c152823302a21c7c449835c8d87129c24a803e8a0b1c2c2ba80911b86060c1fc879f0d861412385c499090e00fa361c55b018203c43618c308a0b370c2b480910aea14140cd852d0f8e051c295852702861e7c1fc81a30fee002c2b78dc701661c2c12e8b008e170c4420a84190e160a246758d4d0d7e022c5ba86288fef1294249803e8a0b068c00585690aea02446e18505007e1254249879f07f2060c3fb8a5514b61c0c3e38a570eae1f8452c47f783060c4420a824d08320cdc385828919d61afc31487670ce62a0a35fc37706ca259a282cdc301221e7c2ba83f90306068c2b48505094e123405d824d0d7e073c52d424d862239aa0d1cdc71b8602440d185750306002c2b48487091a09343fb819b0a5a1f1c19a47f79482290c2108a44849b123424a84871b86068c2ba83f90306002c2b7856905da33ac12687f710da066c44c893b863604d4109841891332934527842114a121b60798d968fef060c3b4841502aa3ab44368176849b0bb425c8a07183a0c84500805b049913e63b087c68347002c2b78569034613e4283803f08f61fdc6998d730f811fde6e189c30346141c01f8473090e37543b4857507f6124c27c85ad0122002c2e0856f0ab61a8415e889911fa24ec35287f70e421c643db878b0c5208cc2e08e1f064e36da6eac5ad001602442e08d2717721a8401685e900a614220d1c5ad1386002c07384c7005e2e1429a844b03452e1615c82c1057e2e120d1c03f092a121c249847301ce024400585c10ade15d46e181031096213c45988970d4a37542c3869d0d42192c47586e7044a087c02981a302fa0fec3b4815506b1068e0d186e89cef0fec3b483589bab170470f49c380161e6419a44f98122002c2e084c909f200fc2398449117611ec269856f0ad234cc44cc6a10b8239d2284c63111d90cde00a8dd4866b13f42848718839f1d5c3e3400b8122370c2df879b0a0e00fc239800b0e461a7c00cc4d11385002e283803f08e602446e1879b0b7e393c67988ff0d4a00642d9800a803316fc3cd8c3c801702442ba85bf1b861e6c283803f1cee39ec42e84d11c9e33cc47f84730d4a073c45d8899092a121c249847b0ade17a43258259003237e400d800b00b601847068e0102f20b5408940198d5615bc2b485751b86005400c8e0d07f639fc1908335066e116427d8bf5033a1d9415c82d502aa0d5a73fc6ab056e259c17482d501ce04820e7c6ab08e630f45cf8d7318320b540e74e7b991a393a73bc0911b861e6c09f4c8f8b6614bc3c285ed0c4504fe7278c8f027d36262d9819c9317262c727409181223622737c7990f3a3a2a727c4d10b8a24346a384489c5b22ec700c0531bdf00ac07388ae8aff1a8c3ce83290afd36d63538d070db92dbe0c78dee94030fdc3b4818302ae1054500853b02f221b6296814310d928063b48a0f16de28026c4c4811b8d08663de82fb0e31085e1058219042e084467582f918bd351e2258d0d88e600fa623c88d198236246424b3d8b422cf25dfc2ef0f3a36d475f49378d5617542d484c7126d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b144c985d486fb13342e584f109e6156c39087291caa1eb423989e50902199c6c988c304b2061c6c788610146001408f430d860607ca16bc267043507762f58129024e32142d982d70b961a9c266830d05d20df46bc85a501d6077418288c5089a1cbc090868310ba1ffc646820e86fb133435385cb089a0cd40188e7908a638cc3438e9f0e6e25041eb871108260fdc4b4430d990a0b5c26686a70b96049c18688df089a0cd401884530d0e1cdc4a0871b0f76344219ac00f12f61534688430d9832321416b84cd0d4e172c2f58129024e0c3438b87370e5e23146ab82ed001e1fec4ad430d98321ef4176895d0d4e1ed4380895907ad0b5e0948127190a09d42678d7305aa30643558967089a11dc16b85cd0b8e0c240778e0d0782114c5688b3517962dcc327834d178e2f243ee877a85af11dc2268c19099e16cc2f58d7912f6056c4cb8687061203bc4a04275889a1b5c684890c841f2f74052890d08e63a7a0f7c02f061906a602a8da482ef33cc72741738b9e172410d41498bd2380447e86408097011402580b8812303a42a240618c4e18a43c585b2808f039c0da400b8a0e024402381a300c2002c2b4857502ee05240d4814902ee024402381730346002c2d981ef02fa022c02a81511aca00bc26380e70a9206520f7c00b0b1e05dc0488047009211cc2ba855b00a2305c420883d1cca219c42d8ccc835301240d4817d0c4e17bc24141a988e60144061802d0352189c11985e904be08b443f8181108906a6239859b04be067c07380eb19990526048804702e605240d180611b8619cc0d48b77170610845ca41a98122011c0d181771b8619cc2ba800b03de030c0308569035a06a4107827505ae10840cc8a7685af024402381a300c2002c2b48575033229c213ac091008e01840d181771b8619cc2ba800b03de030c0d6820f035215a40cc8a64841f058450a8a130842286a0f7c0911b8619cc0238173034601844e289c90842273a0bbc5750016370c1fd8091008e05cc0a481a302ee07bc19a825f05fe0604193889907aa0f7c56e42078a621bda0f7c177012215d46e183fb008e05cc0a481a30f362e1c0d2cb7d08422e6a0bbc1770122002c2ba8dc307f6011c0b981490346060444c41778122002c2ba825f1b860fec02381730292068c1f28af115e6108457b4173894e12540244149801615d40a480c303dd05266e180910aea002c0238061034605241e683d102e605dc1e1856f04be081c2ca859b0b1e16840d286a71af21e6c1938aee840f0244005817304be370c2ba804700c2068c0a483cd07a205dc1e183c90ade15a4103879b15de0c9c15b81470331081e1e683c3033214b4293852b0dce050c107832702aa27d20f7cdc3012215d4005804700c2068c0a483cd07a205cc0bb83c30ad2097c4d389b5064e1e6c373819882ef05dc0f7837b06f2022c061825f011626244cf806f135507be314817d04be030c4d987cf136905de0bb862902fa097c06189ae82ef0dec1bc808b018627244c6806f134505ce048800b04be02446e18673008e05241e483d1079a0184593879b0669052604880470346018400585751b86052412c83cf078e0a0c0b981770bca16a43b3867306fa015465e88e10466022c6b2837b06ea305459f879b170905de0a482830122002c0bb8274834b163c31186270eb21e2c1bc417782e605241418047078e0f3c04881a300c215d46e18207040607bc20d82d702ee163c31183790c4d05de6e18149050615d4101841b03de081c0b98047078e0f3c04881a300c2002c0bb87170f361c8c4ed8a87018606940be8a2306f618a216bc00b0aea02446e1859b02ee1c5c3cd872303022a1a0bbcdc309f61d3c670417382920a0c02380910346018400585751b8605cc2d982750406106c3bc880901920dcc2cd86e082e7011c0a48283078e0f3c0488dc30ce6011c030800b0aea09d40f78181150a1e6c3538ee48293024402381a300c2002c6e1825f02e619cc4d78a37161205242468b0708422c5a0b9c0910016097c0b9804700c215d46e1817705ae0f2c27e879b1a0e060451b87d5147113f60c08a3c85af16cc00580550122097c2f48047034601842b785690aea0b5c27e822d046620243148627064e1dd42cd85ef1a760ada27ec00b0aea21fc65b818100160d74048449388e6028a1aec05504be0cfe23a80a285af097c0c08a2a82ef024402381a300c2002c2b785751b860c841e086f71972224c0bb8361101105de2d98177019218a42cd881f062e1d3436d417786420fcc3b2877505ae0d741ac8235011605140bb833f18310d760a88157011505ce048800b04be02440238061001615bc2ba8dc3030205ca16bc31b103d068e24c8487009105ce4c880c3146e19cc23681730346022c1bd878b0eae1d742f68759147a0fc45158771064e0bfa0d1c17d0f16207c3ab875d06220fc20b9ca3b0c521da40be4061894a124c0244047801615bc2b485750122370c130818502e6018403387c70ec21494294852d0d5a065c0d18415008e28ac1948d35098e28c213cc475145d068e0cb818507f2098413d8a2c80c3002c2ba8dc3012205d40304173801615d40c2809104c215a46e1817500c2019c3e386a70eae341c1fc8c890dba16cc2d8867302e6295451682870d3505ce20a893b05c101860c2879f07f2) (ReplayFast.packedGroup 6 0x75e16a8eb283ab172c3a1868b038f113c2f041298b961a146d04127805a2592085c6a10dd5007612c85e71665004e00e80430b963214085841b01d60b1c16b8013024e0f7c6c2866b0bc6096402a841b01d61334283812106520c9c42e816507fe0b846aa8ca10709049e00982d7058e0074085841b01d6010c35385cb03ba04a40938c8505d20bb43078d3919c2071c39b84c90bce015412c826504d6086c2db803905c607ac119822d10f6338c679811f02fe0fac0eb83ff03aa0c9c25280310962007e225845f12c5004e163810b003a106c0938c850d16004c17482ed038e195400f41c787d2071c1f84013803a042c20d80eb190a0cbc00983df899a11340908d0913c9004e347868b05ae0074085841b01d6010c2e581dd0252049c01884a909361b941938329006a058c0458087048a004c448821b0c9a0c32197c01d0216106c2838c8485af0074085841b190a035c24083df12620bb428342c78086042c00e841b190a1ef4152c2ed0389042e0ee85a9003a010c2e58129024e32142f3810b0ce21a2c347868d0e5e1d9c3a98111054a1ef419783ff058e0fa438b825904d6163c65e8530858f0ffc08880eb0bce0ba4181821b0c6e014c11c860507da23ba088cceb183a0c04163410b803a010c0ee8c85021611541528cf9183a38fc088876d0f5a1c0c394878f16d90a9617682a48223042c22a8111057207742d4801d0086172c6428ceb19f2307471f82d10eda0ba418082d70d020f3443d84c9122a36c439084bf0d9d0b5e02181dd0252049c64280d7090219ac27d82d688ab00740218a07054a35cc1e3cceb12cd0a9664281c58652141a085c1dd0bce16a400e8043190a1ef471e80eb0d420cbc0b283ff038a0f1c02a810b08aa13f4152829907da244425f86c487db34b465c811d045a05fc1f642a58d420a946a444fd8eca1d9c2bc8d1888ab1c8439485791b250a9665c871f045a0a9412c8e4c82170ffc0b286a101d616a4642823304720e141c580350572042c3b284cd184e12fc17486cd07d624440bf8ca4838b0ffc35080eb0b520714119838507160ae43b282a70e3e12fc71341c587fe1a8407585e70b52115443d887f197235a465b88ef054e0aa415c82e919aa0fac1f4860b02fe07240c781c504b2117c02a849309611156117822b00aa09645b7432f8086007471e86a101d607742f38237057a0c9c153888b1aaa321c22a8481126100760ee8c85064200741978481099a179c11b8055045e21ec67984a5889a279222ac22f11f60154066432f83ba13f40218031089600741908c85065e115424a80de88ab1db42d482370bce24c402a822f10f632e446588ef1722181422f8671096212fc2ad8edd0af10cbe0ee801d09fa010c11b85e70062112c3de83210b963214353849502c6037c4988055045e21ec465832f183234e4670871701d6258c2648721104210b4279432f87820f541e981d9094a19aa00fc453006100766428321008613f4693850705d21ef42e58129024e14ac00e803108aa1c5c2cd858f0b46151416e8890803b14ac2398c850642010c27e8d270a0e0ba426680eb07fe0cbc0b287bd0b96037c00f885d023e05fc1f781d9003a196c733401f991a1134052401d88fa037c01a82e907fe010c69381650f7a172c094812707de0764132826b0cb6121c2b88087011630b400e801f048a1abc10d860f0bb21692295c321008613f4693852b00aa07742f38239045e1536732887a8a8b00c42ee8d848a630b7410d452b89fa0ffc0218d270f7a0c84642818f04de0fbc174850689fb0c840218c85067612e427e850781d61334090885d10b2323466282a90b0a1c5227ec33b02ca07746428d7319f212dc08944cb8896120401844b7806a0e66226827486770c846428339099a12dc24083210672321426684b70086077409380310896132c19d817f073236ec22984fb8bee12540b18d8c8733321424a80cc867708dc1cc833a899708dc2f3822f0882013c01a8163019a02141e5c5f708a50e6643d8cb919c6224c09182e9140e0e6460c82b91afd0cee67582370bce172c115887b1932338c67989151142048c223833b05d2281c2be85850e2e306415c8721079512de0ee82370bce061c340805504b60f345c4887f19720ba45038473196e224c4778c190572026c2d4876d18f20304305868d0af2117c258433b8f321eb41fb83ba86730ce4296833a892b00c422582370bce3adc17843cd830e3414340427598a212dc69f4043990a077422685c5121a22ec72f8c8503ba09d41e68495089a243446188611176326419084cf0252312c0078c19024604840bf8005094e061c06b8c3f008608e428980ba894f0c846ae832a892b113448688c310c222ec64c85c50642133c56884811152397c6258121000a35721e6c2751ae6321426781dd083612542258ad10b8a377c45d8c8d079a24945ff8c94892b09d420d8c850e4a35cc26781dd097e13cc46483cd0995106e6b986ab05aa259a13ac27519090f7e06b832912610f364558cc50572136424885a90e4a1a7c67c83cb8eda1b1a1e4c5e70e610f1e190826f064e2dba1e1c4cf05ea3ba21bec725097e13ca0eecc8503ba0df422684bf099e1c9427988c71a2624321bec1dd0bd632142668687089a12fc1be88c71192344c455844713ca15f42c28e790e52)) (q (ReplayFast.packedGroup 6 0xe7412085690aa6155c03380bf074e2d741948ceb12ce33e430e82ce874f018434a839d048215a42ab8553017e019c12e87ed0fce0e9c3bc861f06522b7414284b11d8211b230fcceb056e259c381838115fa295c142818303b102fe12e80150036187c32d8a2d030a02fa30fc01b002a0a1413d80b6874f29645d78b5f074e1c0c5a4456980ce097404787c70c6e146429285290ebe1d5c314838b08be11b4016861f0ad209ec57d87e715fd187e1fc87f30fd605942638bf88ad315a45ae83291a6a18762638b948ad316b43f687e7175e2d7c3818329183a123626387b9086d0e7634a80610f3e0fdc1928201050a0a0413d839d16c22d7454e87e7046a2d7c2368c330eae11fc3e3439d87ee1e7c74984f9175a02ac3f3823517660b9e236875d0aca022a100c32507ee09743cf8b0115ba057674984f880c308541098211040217ac344806104ce03642408c710cd619a405d858b05ce1f143b087570c4a188c12382890e160fdc1928b5d16b61f9c5af41458306294a030c15d07ee096c030828f01c20a141458235151901860ae832507ee096c02a814505060a04030846d046a02ac11481870f32326445083ba80c317ac344832507ee18a431385b306762a7411a808b0a8201843ab80cb073a119219dc6290eba0cf428d8060828b057419283f704b6015434485eb042a084c1088201028a0a544d48add046618cc19c82291972224c19d8af300d60d643b2876901910cee3448afb12ae085410886210c3e2bfc75587e70fc22be457e8751001505160ae832504b61a2420a8289091a08d45458569028a279c0ac833a891b17ac23686270116162c0e9864c82bb1a24120815d091a11b40708629052a0dec045448d82ba17ac12086890c6e085410882850506123400587530c6e1ca423684bf03f60fe45cb448d850a1a2423684b108cb11b42ec439d8016123436e42eb85d61f6c3ee89b885d727543ef89ba82bb197414182850bd60904344863704b600b4175815b08e6198c23c847d0cc2119436e800b0bb211a41ce826501861874049897512ee2eb45d380690fce28440ae8bb28c3b1d343f987eb130e2b3c60a898500d21b7c30e872f14411d364c18acb1302302c03487e9143e303c0aec15d0dbe187429786af0b490e762f587010e9a1f4c1ce87df0fba2d3c4be8c0912fe1bf430e85a48e9b00b42f5863701261d344b58ba113721f3c0618069174a282430e81651d56131c70c474d8fa21f6c4b6896f13762eac06180690dbe1874505872f8b4a05746cf4701917a1c045d487db17451c063eb87d517411b7610a82110e521d4c2268b7917a61f745e644658f3a168c2e2888f00150bae2f58689048218dc12d84651b0a032c2e586270f3a168c005849905d600c2232c5eb04821a2431b865d050a085410884650ea6002c293c50b0965119632e85eb04821a2431b85ad005a0a1412d805508ca1ca400584b30962112c22f8433115a20f475088eb0025119636e87bb0bd61a24120865d050a18dc3808465097e38cc2268bc288cb16b4016800b096612c4225845f08ca11a421988ad005a015476081a111d6149c6a6470185061c0400581870e9a295a380ce33089a061c53346dd8cba0a0c14285eb04821a2431b821504221d3c34f87230dba1c0439787c50aae152c009874d1716131c04a89d08e9b29f43f98a808e5f18dc3b087570c520e1c1c5845f0572059401684c71aea1fa45fb47018dba26f45588ba9171e01a404a8a0d14ae070c2ab8ba30f8a1f9c3ab8bae8dbb030c1fc89bc8cbb17ac12086890c6e096c32d81850dba197433586690b16172c31287230eae28e4372c5570f8919761fc80c3030a096c02a86890bd611cc32e87cd0b9621044138667114a1e641dd832919d61f64072843e8dbb0fe40c2825b00aa0854108874f0b96199c3348ea10f321c0c239883f15760c841948e0118391b063608af90fda2bea360c7f10fde2c6a32ec21504221e743a7872313622c8c595828f0aa62bf43e287e90eae2ca232dc0e308120a52327c4b5051e038c0ab8185032e277a326c5d90cd118de2d98a9a8bdf2ec41418b2a8b470854108874f0e46168a2f0c48308ca17660ad84b48b8f085410887290ea6168e6098c0d16561fcc1418bb084cb168c1428283050e09944e045a3964226d4149828f164e1fcc58045a1842a08443a9872913b60a1459545758c520dc4045456f8016121c24c8475089a2ef22aac7610cb90b9e2ab85550cd505a61fb8169082a2be414a825b019d05a619280dd0422082423684b5011618a4258800f02c605a4160878b05ce1d7459745698bd60cf43ae87611bd618922a2c1351ac914c60b38d6a8a5711cc65844fd82ce076227dc02f098e0afc35087671ae9125e0738c2288ab364436744238e92328a1f8c5e500aa097c11688550466059c04243ed846606a21efc00b0e920f7a1f5c5a90eda30121f4c18718b50f7e2008816865f35b445641099c5a393a012c9bf00162e940128c85035e283c2858108804b0094018410f892e12a4018410d8f322502058cb3101622eba084cbaf021e2cc4058cb990d8202b660d86dc804b002c5d2897312e232140d781ab141e2964084810d028615540cc80ad0162009216bcab701350b1e5a4811b173909ae2a787c50e0109964eb87f313b10776042849d0845) (q (ReplayFast.packedGroup 6 0x23c11f406580c217943398065046601b41fb823f04ba023e02980ae80db01941408289051a0184339825d15f5019603280610ce6023c03681690aae154c0d2826101b202ea0d2c1a5051e0a442cb8a36834b2bec5168af5052602ec04a89a882d301b4047806500c219cc27c87c70a5a1d5c12e824102d206943b3826505220e1c1268adc84cb066c0c18a36834b069457f424180c219cc100876b034b0a44592416988120e2c54680bf8472059a036c08f00ca01841f983f907ee038c0b480bf048201b205fc3f907e6019c29085570a96154c2a781d90176098405f87f10fd6061c4c88a3b147228cc6678d0709c2183205fc0bb135a28d404a8b0e811f01941428283034a0fe41fb808f034a0fdc1fc806100ca0a141418287017e09060a88165005606aa0e7c3f9153e2b341cb87eb1452070c56241ab88c637fa0d2c06100ca0a141418287017e19cc11c8aae817f19cc0b489bb034a073c0b380bf17561d9c0d584f916ba09341c341ab8aae152c52a81ab174102fe05f875717421f1c0d5855714a9073e3b58bab0eae15043c941a582d22abc5058de5034a13e4036834b16b906962ab854b0aa629540ec81850b2105a61fc83f702ba023e03680818aae152c0ec406d89f21f1c034c757071501963cf80610ce60194034828505060a041438be113b22b3c5d6806d02ba022a034c0650f3e01843398069011e05a4040808b02ba11347198bd105222df20b4c79f00c219cc146825d164d020604080610ce61e7c047825d152a01b44da408f81b20a4c1308b26810301943cf825d161501a6032879f00c219cc005808105220a34149808f02d22b045ed8b0b170e272c034823b072a1fac50c8b6306e22f920b4c08f08c60182047c0610ce61e7c032808105260a34148808b02ba2e1c5808261011e06920aec3f907ee059a047c48f08c6016c3748009017102060058b2704c203641d3406584ba1e7c030867300ca2c9c24d8489007e11d458940658f3e0184339828505060a1c4ec8bad07f20194385848717de072404a8a8480cb1e7c14180610ce60a1c5d683f707f20a04567828504261a4c03284b3047209ec02d8167010a142c18f803480cb1e7c0308673050e0a0c5d68c0b0fd6117c2f284730c8e23f417285ab0c050186030869500ca002c0408241011e152c3e380bf0a3218a42bd870b04f6196a047c06500c21e7c047856f0e15023e040824100ca002c34a806104ba1e7c10a8211101216843a9872901822b4c5f185ef00da0fe40fd408180ca1a54030879f07ee0c94040828505060a0413d870b0c52023c11a808b017e2d840a2c75d0ac902fe2a581ce811f02ac2aa8a9c81030c94032806104ba1e7c1008289051e10542b681d30ab208d454584f91529019634a806104ba1e7c040828305120a3c032826516422a5459387e7165a023c192823505ce2bba047c28308120dec0d789fe80cb0204147828905061a54030825d011e102405f80b300ca0ca40a28a90817f13e40c585570aa602ec061818513210196040808f08120184033828f05120a0c34a825d01660ca46758145135a02fc234846d00d201944fc414580ce33ac0a2862908d211b40ae806586ea0a5c4b380651ae505761c68cf902a627ec3f389fc828b019c675879f0dbe0dec1bb86bf0f8e0ac400a801b17ae155c17489431bf102ce5738ae9134e1f9c0d78aed06f627d2047c081051e0a24141869500c20974192808f02ba2a2c57482350fce11b40458aed096212d42a087570f16003a047c06104ba2a4411a8168810301843cf80b301020fdc1928ba702ba2d6a040c0b30d2a018412e879f048202fc22f846d005a0e7413d808104ca2e9c6058acb00d20fe43f48a1f02ca303c3bc85ad09190206030825d0d2a02cc120839d04f602fc236802d08be1e7c2f48067010211cc23f808f0b8218dc61e85ad11fe23f4473855f19321a8421b84c719cd0206030806704ba1a540598241073a02fc2368053005a117c040844b028a023c3e386370eae16b421988ad1972031467384c717262e045f9414580c2097434a80b304820e74040844b00ce0a1405f846d00a600b42ab8e33028a07646428151060e23ac0738851115a1cb41d68bf0828b0fe40a2439d95f20fe432d40bf84821a54030825d0f3e18a429386df0f8e155c2a984b101b20a140718185146902ce34a806104ba0e7405983210aea019c3b084f90a46155c2a98341017e12c406c828501c606141fc8a2c817f090434a806104ba1e7c2f4845f08da00b4029823110f6360c64c855f120e228405f87f30b82190a05fcceb04ba0edc05f82e9103a0b3416785ad098e10da2bac0b306420e74120869500c209743cf85e904ca03040c58053046221ec6c1855f120e149c22f802d0aea10cc22584b30b8235ea2bac57d0b5a190c3bc87f30ad31f9c5d9452784ca030434a83a78bb212c20c5c46d0ae902ce1ce82410d2a018412e879f074e0994060829504f6062c5d687ed0fce2ec45d987790b8e15a405985268ad3296c0d58c85098e2e6a0c5c06104f61e7c34a821504220fe43f987eb0d262dac60a839707260ca43c386df0ef22a145a8874f032202cc0c586fd0e12018c2978d3b1bb10e9e1ce82410d2a018412e879f0bd215a42ab83a707f21fcc07181d902ce05942e086431c0223f21d3c0610d2a) (ReplayFast.packedGroup 6 0xa54204876b04762b0c4d28097017607044f881590025051e032868e819f01a412c801f00ca018429e8793012902fe65c822e816701a412c824d003e018412d805b019e02ec05c808f00123794044815d028614fc0cd8167017e07043b5814d156501a6126801f00ca01840598069028e0734135846b012a1dac11b816484d70184032801f049a02cc0348147039a02543b5823b05262a4a0e6c0dd0d1e038c258809504d61dac11d8a9281bb0374045414780d202cc00f80610bce02fc0a3845f0a7e052c3b58165952605363ab8792829705440b3816500a600ac0e640bf846e02fa0a3c0690166093400f8147151a0a3c14881d30961051e03283f7012b1a3c32d40698166019403082670bce015404a83f700d205440ae8165047200ac116887f1072052a034c14701ca02541fb806504ce015403085e705060a1400f8bd7047208b443d8069050e05341a08d7300562082143c3f7071616ac3b285e700aa08e41168cb911de118c30540698ec201a20a3c09507ee018403285e704ce0a0c142801f028e1a046128bc5064208e40ae808b07161d5c7644147812a0194059806110f6157c0a3823902ba004c030824d050a007c045828704ab117c2d5802f086610dc22584c1001612ca0e7c5ab106d051e04a806504ce0a0c14280b3028e21fc41c805500ca01841098211039e076400581390025073e1fb815102ba0594015814b88c601da0a3c09507ee0a1c14180b3003e155c0a387c50ec21d5c1c581c3039e1fcc3f48ac8828f155c0bf8c99114202541fb806504ce018432f8659050e0a0c126801f0f6a051c19482ed17b1051e0d0851b0296050c1c583850f1a0b3a04ac06504ce015403085e705060a1400f879904aa2a9c4d0822d012a326451288a10aae06841dd83bd028e0ca417a8ceb0fb10956032865904ce0a1c14182850166093400f879900c208dc11c816701162f5c22f85ab04aa12cc0ec844b002605fc2ab802f086622b465c889f10a61f643e18cea84ab002c24c8031098211345b840b3803e019403083f901660a14141828704ce09541b88237030a0fe4126801f04f60a5c259817514a629542ae87ed0a16295a1b8c18502ea289212ac23901862682059c3f9003e019403080b3151a1a3c14a823901c102ce126801f00ca01841478291016609544f186690bc608e4029899f045a030c1a5c87b007e0c7e2af80ae84ab02cc0308291051e0934032829709620954173847084ab147c23840b385221054147824d003e1e6413d8297096212cc22f844b063e02cc12a8557011e06142858de6816701842d580650bce0a4420a828f06c60dd46b280b3005e0ca42198937115a0ac444f82e9157109561478291082a018400f827b052e09545eb838306961f9c1b84383803e0a3c20a8061052209ec14b875706ca0ddc3c687c501661a9c194896686e326cc0d789fc86970a5c20a8a9113f217fc58f875706ca0ddc3c680b315ae0ad458a80fb02250c7e148828f049a007c20a827b052e38cc259429791ca002a13dc46b02e2022a12ac9af0426084458d81af0a8a27ea126c01f00ca1944331824d04aa0a5413d829708120fcc2a984730f32120402a818519622aec41383210652229418f86b30f8a33aa18fc3f3077a0ba43ec82b106ea2f5a14bc065049a198c00f80610ed608dc1928a9315161d5c3c9851b067909ee00f80650cc6194412a829507e609342a98061090209ec204876b04762a4c3ab826b0f1e1e4c007851b0a7a1504327427b818608e44cf4255803e01840708239051e024c1fc80e2849b019413d406d830a030c0cb899a803f0194030828b051a09340368255047e096c1928481003d0a4e3ab8bfc803f12c400f84b280db0934036828105120a34145806500c208541048afb12ae2be44aa86c10fce2bf457f875705260a5c258853d0f261e341b7837f07062b7456a89f715ee0ca407d841a852f11f427387c50df50a4e2dc86d484ab019412d848105260a2c140825504b6023c02980610bce0934146823300ca00fc22584b108be0b9c14b89e30cd216ac628858d115a157c65c88f3045e182c194876714bd0b9e29485f30f8a172c3344297851a0934145806108e212c2149c28b0502096c0478061049a0a3403287570f8a172c24086690be612c429e847084ab01841048254849b01b4140828900ca01841268265047e1dac1358aff04f7096c240426b8eae1d6a132c28105120a34145806500c2082412a848104b62bec4d4848704c9093603085e700da0a04144828b04661e641268bc504b6326457a89a9114202541dd8a2d064a08fc06181c884cb2bcc2fe806b15fe0e0c4fb424d807e38cc00542419ae633e44b3406d846601841fb85e7047e014c0368395045e21ec2af825b00ca06960578169890200fa057c44b18a1023e2ab8553017502061fb83f90eae0e0c3e2855703b101b61fb83f905120a2c0478757070601b404087c480db0fdc047836f00da1fbc3f98281015e2c74573870307262b62057c3f7011e0e0c1b7875700da1fbc03085e7046608fc029822d10f6338c140828b001614e43c680af072e0ca4621841a815f002c3ab8aeb134e27d4135806b15c62b9457084e309322b7a047c06d0fde1fa43f983f9050208541088b1f1652002c3a8870315b60e6c0e48a3a80db01841fb85e70466)))) (q (q (ReplayFast.packedGroup 6 0x1e744b3838106ea18a45b080670d0d06f60a58c31029a038c236832106520c945dc817d0dd20594045800d056a259c391869f0b5a131c15c83810d9618a44888c970d0d052e0a680e30f3a11b412d814b06420ca4192817d02ca09040dd82f51d5e2ae20ddc46d01be07ea0b2c79d0b36163c35586270c561c8c33886870eca0f8449f87f48297038c17a814d01c61e7412d83b7114a355437b814d01c61e7412d83b7114a3554236814b0b0e15820a6c3f901be05320a5c0550d0e17ac45188a511aa35542b082290b0608cc5fd85b30c4d038e071825b0296030406f83f9030a06f40dd817505da28b451f81ed02c906ee0de80e30296037c0c283f90182096c00f8055013621040e0827704e21a1c0f6817514aa06ec60e802f104506ee0c28055013620f443383f906420b5c3ed81ba838306140ba8a2c837b052c06f801f1d89059600f805504e20ca416b87990f3e172c2f586870ccd052e071825b030e059434385eb0b960534071846d02961e646c2847308fa391c04584650a76056c005857b089a074c0e18a4c82970534236814b01c6059445288270a561a1c2f585cb01c611b400f8669095e12c40058197932e09c20b2c0e302731e7c02a813882970ef41768ceb0296006c3ec413984c211d42e088470145046e74180a281c704e40b280e30b8211cc12e879f187a23fc4838cf3114e065c1928887023611220cbcc3108da060c0fd416581c617042398c31029a09743cf805b08da30f46b0814a829b11b41fc83f703f5052e1dd8329064a33ac0be87d9001a022209cc0e3007e04e433885dd029a05fc071825d0f3e016c618846d003e17a40a5817d03f602241fc800d006605941908329188105962e0873882971e7c1fb85c10295053602d8c31003e2a5c0de80ba829717a41928738828f133453d413988da30cc005803f028e38ec0268e370271051e2368c33001600fc071879f003e0fe40a384170402265c1394147801630c42368bb902fa130413d808b0c520a5c1bd8b9a827b36ec04340e388da1a1c2408c33001630c4257804d08a6172c240868712821ed42368c33186212bc2f5805b0bb6092c311817d0a721e2c14b801703922a5a06ecd070d4e003c2808c5f060a07b44a740d98d4e075a06ac2cb03d5033e2d986a71545023e35385b10e6e3222036c88d198234ba035c4f119fa047a032c01f0636104a030c3f90025007e00f806500c201a4035845f00da023c2398487019e035406c80510bce096c11c8d9d1712030c0bf84090296076206cc45f01b232c40bf8185081213f206cc02f0b560154420883f0abe208464c843701ca274a06ac0cf00ca007c034808f08e60184009818501aa32c441f8c9910a6248a06ac065003e01a4035806d011e121c009818507f211cc347806101aa172c06180d9050637ac333859b0b3a167c11c8c6c81b30bac4e040d5819e019400f808f00d6121424384790d1e018410a82110f3a035406c82e108e214f4056850309a2139206cc79d00d6023c2438065003e01a4347825b0b4503563a88727089a2f4a067c065003e01a4035806108be179c11b8bc5197223bc2d58d2a811f0194347801f00c219ac1418281011e0fdc11b80aa811f01842d5808e8167015407288f0811f0184032801f00d601b4347808f04aa22b4034802f00aa23aa047c06b00c20194347801f0cd60a0c140808f015608e4034806d1aca2f5c59b82e1021633e2047c06507f2004c00f80650d1e01ac04784990b32018433585e705020a0c0368069016621ec3408bc5064208e412a815d04fa2f5c1c58385122e30943b282b9098e1b3a059c55f04a9023e032801f0d1e19ac035806d006212cc035800b00c201942f382810506117c00f80690b5600bc2608437115a157c13e8cb911e6245c3408853178a34ac1908239012e0e140478166812f0ae475882ce811f002c109813c80db1a3c142848b0cd501ae032801f00d20184035828f0516038407183f904720dc2035c0650d1e023c2ec8065011e11f400f806900c2002c03683f70ed601ac0c2857b082a146c29c819714b101ae1fb8065003e01a423980610ae2025c028823b04ca02ac14185e704b63674547806b03a6279a04bc0610ed60fdc2f3825b046e0c945e28cb911260d640a880dd05120a0456e8cab15fd01b6047806d012e059c04a409780ca007c034825b00c2179c204847300a208e46ce8b8903a205fc0308239003e025c140826507420e8c0358b0a812f02ac1d18ac100d627ca036c00b00ca023c23e801f00d21a3c03081850af6146c29d8539032e0254061890300da17f44ce4095847e022a047c065003e1a3c0308213042219ac04b84af05060a04005808f0116057405582371211023e032801f00d201842f3844b047224f45e240698d1e099c240866a803f09340348259003e145428d808f0ae2096c06c819b0175023e0478069049a019404b825b01b1007e047806904b2093400f806504b6025406a80bb0d1e025c0e58294812f1a3c258409580d2096c047824d00ca0a5c34780d90961023e04a806904b20934032868f04b6036405980bb011e025c28d819a8167147c173409780c211c40594095816601a412c801f00ca018406780970ec21d5c04a82390ed60c9455040cf80d2096c06a4097816601a412c824d003e019403080cf028e) (q (ReplayFast.packedGroup 6 0x60c1598c6514b217c44e6409b8122010c491832900ce026c02d81c31932228412d801307f2061417683b4813706f4018844b00ce179c0488043003e074c119809b08be126c2d581f105c207d430586070eca1f843f38db50062112c100887b1196133427a42018bce16ac1198031089607d43058765048a0b8435380310b96248c59b86e1015a023c194804d002a032c39d87030436144c0f941f591de23cc65c855f0866312419489228137359401a8bb9010e096c02a8bc50182037c43f8185196e026a0f8c0670b521d9c0de81d30466179c49186a10dd631dc6a98bb883af150465541d3806a35940ee803083a31a2c22941778b961ab40bb41cd8bce08dc5e241c1801a07d20dec1c10379072e2c18c4f0393181422f8671096906f60218091090211cc0338187037a071e658883f1932070e3408853064233ac12041c1812212040c380e7012212042398e16837b0244240847300ce061c0c8c2371711062e3a2821682ef1ed438b40918b82019c0bb8261093e23fc6798043012211d45ee844908961324226800b0ff10626683818a82ef1704021809100ce007c0bb87f70d361cdc2ee80f7007e23fc2398cf308921c546ad417782ee09740c4418b8b9216c40e3418980ce16ac01a85c10bca127c0c488fd1aca248c64c8329010105de61885c10122019c3cf804301a200fc225816f11fe05da0b7c55f19e609544e3814d801612c2068c473001e1a9447f85ab098a33cc224800b0ff9024603385e50122034447e82e5046e3a8a068c0670b8205da048c0670bca170404882331d4609740b740918b82024403380d1029a05de12e849e829b019c47e82e50c92117c23a8bc081a31704048879f00ce1a9448288fd196e0b94068864908be022404587a70306059a048c5c104ba019c0138035098e024422f800d0b521d9c33985e50f3e010c24f88ff11fa241c459884f1136239c17288a7127233ac751823301ea1fd43ec86bd030e30c44f7808a81ef1e7c24f86a504c2343207ac3f902ba3082048c5a90d6e1922021c06701220fcc1fc83f702ba037c021867301ea03dc0a685ab098e1c8c34f87670d8a325c488414d8bca16fc2d5825d07c223fc47e88e719320b94351822b059e08cc2878cd681ef010c2df809100ce0e541c980f711fe235433d82b5008616fc048839300ce0e5407b88ff11aa19ec47e8c9919e60c841fc80df07ee0ca435582cf12ce006c1f88e4e81eb019c02186730bca16fc048815d07ee00d412e83e111fe23f446a8c9901020c841c983290482106c34e8bfa81031a0411582330941010e04883f9008602441fb817702ba0fcc07a876501020c84194882a81030244033879d07f20fdc0ae817705ea03d43f28a0301be0534040802f01ce062c454818d80aa06ca0c5c481055e112c0a2414d81d217142bf40f581220fdc0bb82f502ba0fe41f98067031603d435180e90552326c73d888a81eb019c04883f307f20fdc0ae81770316179c50180df0f3a0b3c0408333029a0e3c11980f503b2002c2b683c30f8a24945448d55073e08aa07ac06701220fcc1fc83f702ba05dc0c5814d02ee02441fb82cf0d5603d400a82b3062607c418440f5812205741fc80df07ee280c0bb808106620ccc17a879d00ce06345a980f50f89063606f831301ea0c240d081ed00b6120405c414d81220fdc0ae83f901be280c0bb808106620ccc16786ab07e6019c3c4836f01162f5c159819103b205340c6419180161c2c1e18c071151063617a8313061208142e681ed09be30a42c6859d01ea22e4281845881eb064426883cc81030fdc16786ab07f20fcc3ce838512ce0e2407980f50eee1e24297856d09a20764040855116c9062e2f38a0301be0c8419482b50d560b3c1c28967071208cc00d80f301ea1ddc3c480870a5e16ac017845f0ada182c0ec88f9016606420bbc17701220fe4021417780ce1d9c2d485e70d3e1c8c26386b482cb1344379414d8eae1b92048c2f50121052e005850c812302443ce818709a21c1c4518ce319e604940738a7881c7112c286409181220ca4048832101c6016c033814b0e461a7c3b385a90b8a1e5436286c70572131c01a8d73167a259a0a5c0910642106c19080e300b6019c17a8e4f09a2039c4618cf310c223fc092817f07522a5c07b848081c71e7400a85c51c9e04fc2688c8d124a2d5435582b712ce0c3c61f409181c6024207bc5bf093d038e0bb88a2812330c43ce806701c609642e282f51c9e0ee4679817f11fe024405d40e38f3a03da048c4730d4a1202033c46d01c61e740a6814b1862016c0de816504661ba40338009006a0bbc04880e9198a2efc450817f1bf60eda0b2c18b037a0534071879d02ca097461b8c99114203da0b2c14b01c61e742368687090200fc619844b00161c9c0a2c4d119a103de17a83b680cf062c0a58c31029a038c23686e902ca003401b803500ce17ac343833b0c4e0adc4b380f70b65019e0a58c3108da1ba400680e3029a0594045818b037a1e7400f806704ba06343388629028a0adc1c88aee831b0974071818b037a0f8448388a705ea221a0c5c46d029630c40be808b02a22ee4071818b05de02441b6888b031a20244748cba8317052c618846d02fa1ba4006808b037a0534071879d003e05940e0818b06c60da434382b300ce09741c88b008383) (ReplayFast.packedGroup 6 0x1946478629005a223c00584b501ae029c1fc818301e6105c1b080a880cb17b424085c10f3e11cc35685210086121c016806509f202a407acc451b0230f2054cd4301d6039c1204065808600b42e0879f0d5a1d8c032833301d6350a032c3f700ca2eb42b48ba6812712042e0879f08e61464021801f0eba1d5c01680f50eea1b7c44783f7001602a425a86210126104c188831705620bb41918b44812708d404940a98086007c06b80a9014e105c0bc8157074103d6294851908c611c43398be08137056c033c5210086007c01f80670d86035c25483f90306066c04d80910f3e03cc20c820304ba09cc18e8de681e7296c5298a550eae1f9c52c40dd87b6010a033c5290a4a1464290804300ce026c07980dd1a9a014c73240dd8086026c048879f005a0fdc192825d188a326445080dd077604544e140f38122010c43d80c481bb1e7c1fb88871cda0ee2062c053018a339a048c5cb0121026e01f844b18a2157c47980dd0b9603ca033c03f0896010c0338c510abe23cc04d80dd01e717c43da8d850ce2281206ec6731409026e02185bb1cd2172a033c043005a00fc225892b00cd025e15882b90a69024634387b51281023e39484cd1325019e29485250a421e142d980670d5a3042033c08f03f1010e021806701ea1ab40b84067837a03cc01f844b00b630c404b80f901360244021806702c216ac13f8137001605dc721840701b905de07c80f3037a058404b83290136019c1fc818305da00fc225805b186216ac0178eef1c0a096442e80b904fa0024672843282e303cc04880430b961ed40de85f10cde09b401f844b1862025c07c809b00ce16ac13f81370eee341c3b18177162202b207ac1bd01e6026c04b80f90122010c0338171007e112c02d8c311406172c2d5827f026e002c25880f50c5e1eec32980b9017600240cd81be81eb002c07a8a72826f016c09b4171812e0bb40de80f3007e016c618809b01d20244194804300ce117c24d84fb0b5609544568d2d0e3e0a8415c888905da381409980dc81eb05c43c4854281e7026c04b80e9065203d403340978136019c04b832101ce03cc07ac0550d0206d443f40f381f2024404b832101ea175416780430eca33ac04d81bd00ce30c402d803f089616ac01780fb086a22dc41785f901e6096405c804b026e00546f2844f100a0aca079c043037a03e401f844b00ce16ac04d802f012e0c8407a87650122175416780fb086a22b46968c3101ce03cc0068dbb03be361a07dc4c11b6903ce01785ab0bce10d445688b7197220bc2fc8080812f010c67580f90136019c2f381bd012203ec00a801b0b5600bc07980b3186200fc54b80b9089605fc1368435031622b413e84cd1a5a245c091809705d20ac2079c04319d603e404d84c709820b3c07982b08317026c07c804319d603cc15882cf098e019c2d482cb058a06f407d85e7003e02cc01f844f08a2086a059c02f01ce096c02a80b3036a07bc41088b710fe21444208437178a17e477187c881e703ec04d80e701f2019c2f382e9005e03cc12d8055036a07bc410887f10ba21045e28e051dc608cc36840f381f60ab40218dc9060203cc00d800d002a03e40de8091003e30c401f8a97089e1144402821b011212840f5849b02ce25e406540fb8136010c0738ceb01f206f44b382b705720b3c17480fb0bf600fa07dc09b01f20b3c12d8055030e039c01781ef104223ac42e8841115a04940518439075903d607a8233008633ac07c809b037a02442e58067003e16ac01780fb002a0394006801b01e6078c2508c31007e2a5c0b3808902fe066c24d87bb0aa2175c67080cb0bbe114415681eb05f103ee03385ab01ea08cc0218ceb01f2026c0de801f01f600fc0e988ad04fa34b448b818b0982025c15981e785d2215a0c5c0f9186209ec0de803f00b6010c67580911406007c227845118820cc41998a730316079c159885f0596086a0f3c0f9003e010c228844f1882026c17c82ab006e36fc0b381dc83a7112c618802f19d60eb421a8433059e130422f82b3089e1144374815d806e0be207dc02f01ce078a07ac0f90136019c2f381bd008616ac0f880fb02ba096c3408cb9193223bc450860b03a6117c07a415d80ce010c0de809b01f203ec0f885ab0bce007c618805b007e112c0a685130172012c0048137089e3104250815d02ce1b641b18ab281f707c467581e701f507c601785e7002a039400d81e3186200fc05c844b029a144a0f3c02f0b56179c17480e703c630c402d803f08960534289804b10ae113c402414d805e16ac43d8cb90abe23bc21a84330c0a130422f86710299078e02a81b30d01074e67581d305660adc07d835f06d62aca0e9c2e9030e0ed207dc2b306ce0ada07cc09b037a010c03383f70ed60c9411b81d319d603e40e68c3100b6144c05c80bb001200540bf803f0896016c61882370ed6179c2d589630bae117c0058cb5096212ec3388b0481f308dc19285e710f632e42af889311de0d541ac80f901f6055406f85ab086a1814305844b1cb9074e11b832505760d54449871f0c21026e0de80910086019c00f80350062026c1fb876b064a08dc009804d082e074c3c786a703ae0ce454e824f0416078c0f3813b1d65075e3c78d7308360b540eb811283a708dc19285cb16be25cc5598339049e33ac6b981e303ce))) (q (ReplayFast.packedGroup 6 0xfdc28a878b17661c0c2ab8baf14b21ca4304408f819233ac03080671ae6077c4b3832104ce00e42e0879f008611cc07a403980c203240338d73008633e40ef80a919d6090419080390f3e170406282671b0611cc6a04039827203240548067059a0c0403f8ceb19f201846b9801f02d2023c22784511802091c01c408f8086023c055413980ce03240548ceb04820c8403081f88157019c06480a919d60904190806103f2010c064806700c202a4055887b11960b3467c80cf1c621c84266844d1a4a051c00940ab99d609041668cf919ce34fc24085cb0d0e033c3818940815303240338cf900c2010c72788bb191a33cc44a892511fe059412886ab015e1442030c25b0272019c009804300a2061c09c80610f3a172c3cc80ab0d0e250423980a3107a219c00f80c900ce01fc0e9841307ee055c0ba80c3015206e2055c01f0192019c030879d00fe074c20983f70f3204e40c3804304761dac055825703ca004c0eb817514b1074e09c80610f3a032467580670972090419081d280c304e4021805100ce09ac09c818700ce21046798a79104e229406480671ae633ac03087d88273061c09c426b81a6004a133c04300ce031464c88a104ba1e7c064801f0cca0efc44380d702fe0b341c880ba849b393c0d9c8c310c217420a1c15901ce00ac183885101ba16cc76d4105857216cc0ce81091a0d037616084c70209024e1a9835905721d9436d407d87b237d44e3406780fa019c084804280fb09ac1928043046a039c06e802b00a606cc74e406784d60374064801f04ce1aac0a18093049a104c033802100f9050e021826b01ce00ac400409381ba099c2d98187008609ac0ac83f7019209340328eab012625240a18944849b039c021802b049909c6160826d898e152408241478e121c0c00f879f04ba0e440a3426b81ba03245f8804300a6039c01588eb115a099c0bd803f02d211cc3cf85c11a85099e021802b00a623ac4568def107e2dec42e80dd030e096c3168cb106ba327c00584730d0e03041d6844b096509961b582b684a700fc0bdc44b0759024e0ac85b31afa3aac04989450a2a05ea128c169007e11cc707424f984605a2126c05111ee308a06ec0dd0086014c2f380e7049a05a412d8e72849b00ac22588bf18a1092e2e08eea842f02bc2af846316050856021801f07ee1e3c033809a8427161c3028c4d0ce2117c25584b508e60846060809c8417179475141658f3a1c8c17a816482e316a401584c702e1032602180c91116014c0758e4a840708cc31b420185da03ac69741ff8d4e341c30741f98086014c11c85e703f20d2c11741f981ba12020fac6871569074e0e9801283e3112c239803083a7010c1fc81851d42358c1da40c9819231da0dec0e91c5d066e3538eb30572336201cc5b5007207aa08ac5e91d0e19fa07bc6a70229032602185810b0a1a7435186a101ee16cc0cd8779037a22b40f8802d022a10dc22f81d3019107c60f8844b01ee16142c380430bd609743cf867f1b06241c3258473102507c60de88ad01ee1a840cd87790b661a8c34e8581008600b408a8434837b066c07b86a10b0e010c65c81f10bd61a1c31b8233037907c665c867f0085045664481150dc1074e343879f1b5106fe130847513d9068616d8eb281ef066c0d080f6837b0ca46d741a18086161474d88ad1a261c5207bc04308c606842c281bf11de23cc459855f18a2112c07b80eb037906fe35186a11a0e002c2c385810c16181c3f087e70fd22e8c563836106e62da414e8b3a81c7002c07141bd8d461a84683869d0c1e010c01681a10b0206f40df81d3057207c40288ed683e3010c1948481054200fc445844b04fa31420e9c463005a03ec1978436837f118c01687650a0a31320dec6a30d42341c34e860f0086118c01681a105c202b433c876509023134018831f11e5038e0718c50834308e402140658a5a01920c5c043046a110443b818a8337257c021418b88c634aa0bcc157002505de3c98541008608ec00f833d04a6106c0ac832513d105c6231843681231a9c021801f07ee024404d4147899a2c6209bc84f0e59045668384c105c1026e11d876b04a62aca049c5eb11be1a1c20e841f09dd024600f841300ce1cec36d4067803e324a032c06504b6019429081a10126019c3cf81870086014429485250a32007c04884730146210441f8e651bde353403f83f70826004c0bc815713bd02462f887990b0616ec29485190122361423184710ce229b421d8a5d1c82399c3e88a6e80cf16ec0c386ad0a52146402185c10be21ed44a6894b00ce16940058a7f026e096404d81870086014423980a3022a37bc41f4137985237ac53a84630d0d045623981870086014451e80a30caa21044138a851cca22943f9886a81f3039c26088f1116e10d204dc09108c611c453a409380ca061c29081a1003e024c03281870a42068404d40a98fb6295204dc7b50be2172c3568043003e026c13881ff03da338426480f308e6024411c80a881e7219465840a98a521464128846308e2289a04dc0430cde199c239868704722e22049c25b0a521484241827704f1019e292852109ae051a032c04300ce11cc240879f0b82019433885290a4a146429080f50292236c6a6406580ce120406e86ad00ce026c04984810b821e7c23985290a4a14642908043003e) (q (ReplayFast.packedGroup 6 0xa76051809d04b20304614808a8423179c37841a780161cfc2008079102a17043388600817f002c3b287670f62069a033c5e70896019c31d8d27006211cc14980bf04be1ef414e40bf81d601542f382ab042202fa155c5ad108220fc44d882105ca109462742a58d1a184a14ec00b0eca1d9c39f868d101902fe2f380eb0d4216b414a88ef11e634b42b58819122a10f421481250d9a0a6405f42958016112c30586050396117c21284210ce2382a149c055045a21fc65b863c851f01546ce4067990a0a3c225803108e6060415e80eb0d42015419382a7040e222c6aa882711ea321c0518067052317ac601428f889600c42398e3f190a06041038287829e172c3de85030d61081e02a825f040d0a16225803108e607b46938235005a0814642424f8b0a1b1a102cc171d6a0b0a0f6c051006211cc73288411ca5060e048801f0efe060c211419b888611142e088488307007c12880910306371439084cf0b5611340cd84c1005e13720cdc44d003e094404881831b8a1d2c3a384cf1832106c1848c3f04ea081401a805b08a611dc4bd8c6a8307024400f877f0e6a328a09ec88d074a32ca048c24f04a2024400f828503060a1c17681ed0c2222346608e0501ae222c13e80eb00161cd4286844b001e02bc2d5802f00b6047417b843302fe054422f813c830707b41918091050e0bb40758285003e1cd4642818307ea047442c8ce3198a228c0cd83b90f32369a0f6c01f01221cd460f828f040a0a4409a8091003e1cd4142828f0b9e0f9c0f688491086093c01e82870016170412885e501ae242c338850d001e30ec05c8643009e016c67f88fc851f0a4400f80910e6a0a14143800b0efe0a2c14782ed01d60624353830504361c6c2c58cbf01ee1b6c098802f0572381c70242918122007c3bf873505b202b2147c7350d4e1dfc14741898d2e0622147c5b705be1b6a145c40b0d32205a144cc9918710a1e048801f050a34dc4244285850a13241278287007e11cc14486111116323422485c102d10a26194824f050e00fc239828509920a247228448851311cc17680e9049e007c04887351176230c6798cc510c223fc1548e050902161c2c2826a850f0ca4007844b01220bb414280e90992093c00f87350d4e0944143877f1ade02b464482b90b1a0a844458c8d088e170472a428785da03a4308888b111a35546468cc1088e3814092858502fe08dc5a08513019a02ea142c4c9049e007c0488735054a307c191850101d60bb401f84731c42217442c8c8d198a2094224428184720bc2127c251049e22ec64c8852849f024400f8735049e170423a8bdd0892112c264844d029509de42881bc849f024400f825110921324429887b19c62af20f8c44703e21122048c251049e03a464d8091049e03a41948ebf111609f4128801f0d1a12040b4844b0b5600bc2198435186a1304005424f85de1a8c12787a30b7e134414086f8849f03ac13b844b14f2342412742778b8a0ca42de4091865209442d585bf0bca1a8c7018ebf000a0242128c277124a222c42e801f0ef616cc12885c509a20bd414287210e922a6465686ab05aa1b82142cc89015a37443554277803e1dec2d982770e921df46aa801f0ef60ca414285e904ba19fc11582330f2d0a166aa8329003e1dec2d98be904661ae413b800b0e9231bc73d87ac8507112c6ad42819a9e247a13cc5c1099a112423a81b884ef3234226890d003e0942038c02b0182035c0a9807084e712040b4826f0f7a02ec254866a84d71dfc2bc890b081a19c4437881084cf115c241425780aa21a2128c7350d4e10aa123ccf311fe30f210ac5cb0f5a1c5a0fcc4730902113467b41e59862318a0ebc01f10222034148841083a7117c21b85ab08d906e62248d47088d062e2d989dc82cb16fc322864b0ce21e6c0b2418584be2f742e08475013e191423680c10ce202a20a2c14502ef376c1d640a98896113405441759b2620340aa87650f4905962bc8147896a003c25841458b8a111a047c5eb011d030e0618cae81430304050809f030a014406f41398efe02b207acc530d0a203206cc40d1265032611c8e968157130c39284f3119a09f41d640a9801612d204dc2590451024612e85e91d0e08c2047c46d0c4d019e33886870bce0faa032c5cb1122007c72a40618d560b5470e40438d561d2468d40398d560b540ce401f80ce0324021806100720c9411a801f05720b5463c88931a2632e4727821500a63a7200fc04300720184047823509020c941fb80c900ce35cc00f80a919d601fc2e5841300ca0244638868704b2250402987991d3a352c40e40918f1e026a032c01f0072032403380a900fe104c6b98ceb05660184047848107ee02ac03285a703150196064806700720fdc0478061090202a46b98ceb0566007c03f84130156259c03280911956146c0bb40ab8b9635f42d9868711be03644a084cd0e2225a2054c061011e05a422580430f3a393c0a28d9b11761c84391869d112a02bc6c4408f8072018403380c90086170404782f51c9e134445d8c8d05ca24940b283c312261aac16a8bdf0b02067450085b2811f1e7c01c83f700ce0324021801f00ca01fc209808f05aa1da405587c70a9e155c28a878b14b202a416340ab8ed22ecc3c5854114222e6c0ab8ed4815300e43b4801f0192019c03f841300ca) (ReplayFast.packedGroup 6 0x1cd416a85e51ae6306438880d9051602b43e08113037e1d944f5846700490a2e2d585e50516206c1e5428b889600d40df8279099a016c61884a11176230c0448163112a218422f8d210865036603f8c1905aa1dfc65f80430b62013409d880501b1094e00880410f5a1ec41298923065216b42e080819aca00d441a85e51136097443d8080850733ac1208321048f0974123425380821eb43d8825305060af422585c117750a0e0ad844b00161a842d685c10506098423a8bdd1bc6230c6318d8f01410a0e00586a103ca200c2f28e0284a7004471f87990f621eb4008804104a61db42f2815b089606fc132802508be337a012c00b186238ec61983f50f22201c012426584f222ec44a8c991b2a2202129c15b08960c9412e85e9037e091c00581e4848f16b425f8d288237112c062c475023501063d685c1008200443d88799005a031412e8325138621ec64c8cf3114207c408c8117077d088e07582ed188e200a0cdc5ad0bca118c3b6823b0c150626016888080b332640624041808200443d687b10f3206240cd8d7319f212e430483c7018a09741908058831301043d687b10312066e35085ad0b8204520c4c041097e16b400887ad0f6235cc67c83c704ba0c84694404180221ec4128809105aa106c0208ebb096e010a020c0110f62024460c871104a21cd416a87ad0bca01040bdc2791bb63a6a020c00b0a1a02b42258765116900463d8801101221eb412885e505061cd42e08799005e16ac262800b03120104239803f089611440bd8433086a30d433887910d3202b40a082d305f20f9c61d84c90c86336c0dc417b915a32e40c1817b046e09420bdcc37030501063d687b1002209441418799005e17042d584c502f6112c00587350082356c0dc40418f5a1ec43cc804082f7002c2d585e50b82066c45d8cf3112a23fc62884330c8230c422f8671028d01062e082468023004463380e705061eb42e087b10f320104111802b02b2131c2d684c501ba002c42588511a2634b413e81b9086e0eb40bd84c908be0b1425a85671c0a035a111cc31005e077a104cc8104f1077e263846d0b8202de2d684c5012f002c705404181ce170441a80530056350c4788473116e094a008c0e705061eb42e087b10f3217942d482df05ce33ac01784c705d60bbc225815b075a22b46968cb9002234fc0208015003602dc1748096816f039c70280d71b0e02da020cceb01ce01044b340118f5a0a0c3cc87b105be0bac263802f01ce1ea43d685c10f6217942d482e70f320a0c3d787ab05be0bbc225800b08a2113c1d688ad1166056c178846708d634ec68981b90992004462083310f823a3a008c02f01ce1e643d887ad05061ebc3d582df05de112c1d688b70b8217942d482e7089e002c0ad88ad1166157c47982f108ce11ac69d88f10bea0bac26385f9062a1cfc22f82f70c7230c402d889f19d6082411f828b0b7237940428765016e0044305817f18ca088c1df870f04ca077a17bc5e518c10bc661885e51a2a12c2177c4c7005e17042f285a9007e11cc75484c9089222ec4618cf3112a363c47f843702e2190422f834285d7131c01785a90bca170442588511a2622cc41e827d037210dc1d6817108be112c21c8bec85cf1a841768e1485bf16a40db42db88c2222a16cc84b02050a0e3d687b1050609e4684862c85af039c048806d85da01b46f642cd84c20b2e23a864a858b1bfc38682c4858f16b421b42c5889a112c0a542838f5a1ec43cc826108ea0b14338864711fe33cc14142c58f621ebc3d6847504c2061c00585c10f320a0c4618cf31b1e23fc1f480a30c96030402885e50bc2318a141c4750e7e002c2e08bdd0506112215fc0e70b5a113442b85d705d214d40c38b84856b002c39f880c855f131c2d6819f0d9a1b3c3508721029d0ab61378481186202e20f6c2e5010e021422f823302fa313c68741af800200d46b2863b0baa06bc4888917107a23d404e80c1010e021422f8ee708d906be76186c6821f17043de8181001607b46b2805d0a1600c4239847d004e066453589e114c61f6c0d78a65021e26520f6cd270a1607b214ec7211042210414e84730a1600c214ecd270c6222dc48d85c10afa1a840c0809d182e03046b285d5006a009c36384330572117c0e0811285230154263802f03de2144081819f857e0bfc5c2402781ca0154005802702fe06041ff81d9190a030406f802b11d6067c456825f02e21a1c148402781ca0154013870504623a7c34385eb08f211f460180a3108210fc410817d08da02340478629003601742c787871da508c602a85ad0b820d742f488411042226c0178d26804f039401387bd04221ec2072c0e501d62d1a013c5e7034e084405f80550b5a08c401386a11a4e0bfc0a784c703de2e1439089170d9d08c62f3823908c610fc033c8f30c15009e2f381a70422172c05f80550b5a002c2258a03004e2104479809d018215dc14a847d04660a746f2808b17ae09ec2c6859b0b3a167c22f8b4709f600d44a940278bce069c10880bf00aa16b422589151042009c01784290062349c03386c508fa08cc39085e700aa03ac35085ad0556210441f8ce3122a226c4108c9905ca10f42128429024a180c366860f0ce20a642cd8c0304610aae50185cb013a0a74060858d0b3616742cf871d1bca2f5c13d84d31939))))) (q (q (q (ReplayFast.packedGroup 6 0x33ac17f8d73056504de350850881ff004400f87bd0052112c0248473089a009401685c10f321a9c683812b00a6237407f81430ef104ae33986a511fa0b945024029805200940168011003e1ef413c80e99176230c64c80250022007c07487bc820b067c29a4029804a00b4008801f0f7a170401484451176230c64c80e980a638043188ce6805300940298011003e1ef42f48011003e1ef42398049004a00a433985ab0472085a014c011003e1ef423a84730052009401680e901fe3b046758ce71a4e35cc65c8157046a0fec3b48893097503fe0128011003e1ef43538d0707ae03bc07589c281d300b407381ef11d6054c0744029801600940168011003e1ef4014847308ea035c0c780bb04b20f3c2f4805303b232140a880e703de23ac73980e990a222b407e83ad011b1a9c0824029804a00b4008801f0f7a170422288bb112a3144014845f0866169c2d686a71a0e067464487791c0204aa014c011003e1ef42e0844519e623fc00587990052056c074808d0a8d03a606b818f096202ec338882c80530094008801f0f7a170422288c3001600a407f80d7096a19c407440ff9b1e014468140e98022007c3de8cf311fe1704709408d8022007c2f487bc8053004400f87bd0b82111467988ff0f32030425a86711c2100960128011003e1ef40418029093a122c02440838912126c02440298052004400f87bd0092112c012846d0b5619cc2f2845f0f321704074805b011a0054041864311fe23f40b782e51b662ce41708b368107004400f8029011a00543de802508da19cc23581a308ce1efc3db82590176064c0c783d107ba14bc04180ff13a9020e0418ba101ff157405c4083836206b45b38a1d043a020c56240e98ce6097c4db40b1805e03f2014c011003e1ef4012846d08be1e6423985c10d4a23f4172864911fe33cc24281a3089209e43fe4025804a004400f80550f7a17a412f80290f3202c437b8321064e0bfc60e80e7036a241402240b18022007c3de87991b06241c022c5c1059500966188011003e1ef42e085e900b600a43cc8025089611340548049001619c4239864111fe33cc427844909920114073802f038e017c0c780b102a232d40ec8009079e37e2058c1c7005e03fa02fc15503290116008801f0f7a0094225804908e617043cc85e9186202a4338864111fe33cc22484c908f6016c3df87b7142d0096008801f0f7a30c42e085e900b61efc3db8799004a0124239847b088a344c67988c711fe190433884b50ab6002c2668d711c7638d428b8296804b004400f87bd004a00a461885c100b6056c02f808d0dd2011401e809f0016113c61986330c36185c3a2813306360c641fd86e30ed202c205cc6af1da1027e618805b003e056c02f808702a20234022845300fa177471d816d052e30ca046c05b051900a6008801f0f7a170404f80250052016c30c8011003e1ef42f4817d0f3206ec618808b04f61ba40468151052e00345a380e900be056c25a86710c8204dc47f409f8052016c012817d0022007c2398c310dd2017e0048dbb07ca02e2014c011003e1ef423a8011003e00940be80550f7a097c2f4879900be19c433a86770c5220240dd8765013e192c2be85850b8603940c080a3108220fc67189151042326401481a903c208f444188290e56047418586c6813f004400f80550f7a097c4828cb70302028a02fc011003e009402a87bd04be1e643238905196e028c04f80c1030207ea020cd6503822cda012c011003e1ef433985e50f321704020864311fa326401283ed0022007c3de80410ce61e6401289b7089a002c22584750b82179432188ff19e6112426487f90b56004400f87bd004a1efc02086730f3226dc22580490906017c23a85c10bca190c47e82e5120a32dc47f884f1136192417f8425084230bc044808b001a00d40a88951192100960128011003e1ef42e085e50f3219cc020864311fa0b9447f8cf30abe073c005828b0416341c0dc84c904a6056c2864253801630c40a3801f0092094c22782630d350a2e0128011003e1ef42e085e50f3219cc020864311fe157c0e78c3100b6213c67982330112022c004828b051b02e41f28a968517056c239802f089213242fc81c78016131c3fc40418022007c3de85c10f320964020825f00b630c40e38233011200bc00480b908e6039c352821f1a3d07e64308b9e838f1e64008801f0f7a097c02082590b82071c0fc820b0022007c3de879904be010412c85c101a2094e2d58c3100b6170400f804901721314227800900161ba40a3828d0d3507e6618805b0b8219cc2f2801f11de23cc459855f0c82073c239800b009202e4619844f00120cb434d41c78b5600bc008801f0f7a30c402d86730bca1e646d688ef11e622cc2af884f0c8211cc02480b90176112c00a818f07c60f741d686d30d4e0ada020c011003e1ef412f8025806a004400f87bd00b638ec6188bb9010e0fec11b835680231e643d887ad0022010401a8025006211cc0e381f9186214743748233186e360c2e08d4083f31eb402081c7002200943d8879904ba00c423985c108da1c2c2f2864b11fe33cc01881b903f213246e941c78022009402087ad0f62071c41a803108e60c940c38206838f00c42398187037f06440e340258896004402080350f5a1eac3d787b10f32056c12982510122) (ReplayFast.packedGroup 6 0x21d417486ed0c82192c3388de104b2117c19b860b056e05d43b283c5102d02d623685e9063e12d2055c06f0211027e42e8d55039901d6346840d102901ce00f80910e92118c4188dc500560dc2037c1e700de1a7c03a80ab013e015426885c5016a179c03940b5898e11b45528687005e02dc42e8dcd01bd02ae22584d10289027e028802b00ea01bc34f80330016039c2e28e1b016a22b4239809f0b52179c1a5409f898e1a1c255845f058d026601580e709d605c203ac5bf00de1a7c2f4805500e716b4023887280df00cc00580e700de00bc268807300aa22bc42c8dcd01be059c1ff8ced03b101ce01780e700aa01cc225866d121901ce03a85c509a200cc03985ab005e002c07385e71c3608dc1a58821115e23bc420887b1176007411684491bbe1ecc04c876b042501d62e284d1006601cc23a84491176230c6798c9910c223fc6e6885500e901de63e896680e700cc037802f0016039c2368055115e22ec42c84d10b8a24342248dcd089611cc06f84ac80df01bc015805100e6118c03b830710ba039c1b684d10dae0dba03bc0510056056411d809f00ee2e346ef40738b8a1344019806f08c6014423a84490d7633cc03988ff00e9027e028802b02b208ec03b8831107632e447c801d06761dac3d940758bca16fc3e5874904d501ce231802b01ce056411d880e80df014401580330016039c0228e01106222ec48680b5089611cc23a86870bd612cc25580c108be01cc03a8159040500ce22680ab0066094417a809e806700cc037813d0d560cac16782b105d2027a09ec2f3013f16ac42b406f806601bc2d9813d02fa30c42368835011e1ba439385bf09821134006809f1c1904f60378108813f133c279891d153100ce019806f098200bc22685ab086a22b46898e4e8067113404f80330495027e037844d0d0e09bc24081690cd639842e2810908da027a019c44d027a16fc0c5804f00a611b4037813d0d5601f418480331c46373a09ec2bb027a1242055c4cf0155062e26780e7098200bc0f78851119a040c27982b90e421c9c0c5406f80de079e17a80e7155234ba037c06f03ce16a434f80e7005e179c2e2834a83cf01bc2d5837306ea1aac167832b03ce0ac21bac4cf01ce0bcc090887110b90dce03781c1805e130407385e700aa386c11b8047109621fc1ec85d3020501be03784cf01ce11b402a84c1005e07bc428885d07b2040c6e6812102a20ae40dd80df05d20bcc16081c10d560aca1b8c15918d10dbe07386ab059e0ac41748121060e21721b6c32b05e61a8c39943298bd2319c6298579065101be02880e700de0bd469781ef10b901be26080510056133c0738e011c3601bc42c884b12220ae46e6812107b20ba4179815102b20cac1ff82b107121a7435587650e4a26621b5c2351acd0da60f888bb191a326449282291d1a1bba1b3c44b02d10d8e33882e686c316b4471435f8e620c9c2d7435988da0d621aec66d17b90d662f480351176230c64c8d8f0dee12f419380c11cb10cce6838192830b17a402a802f11e222bc4618907107e0612194c5bf1a32205c3cc872119e104562af818881030ca41998091003e170408a808086af0af41514353889631ca1a8c5eb0d0a2aaa1a4c5ad0d3e239c43d8589124a245c39284bf1ce21b2c3628d7706a20d221a5c0550ea90d0620d8053094d0cee2f385ab0c150ce62398c17002502d62e28def016909a6134826304350cce3508090866302942668d00865f007c12c826102510cb62e0827908921cfc2648192864716cc3bc8637010618aa0cac153032a30ac069431f8ce237c4633431d81ce056406e431b98ce20d4629818905150c6607384c7005e017c06e815901bd0c5e4308e20862b171417a84d10dea24944938c8d1982393c24b81f0839715f40e54313864e263a188c0111a2d095612a846c861f17a4300430b90fa3592166c5c10599070e0e681c281bb00bc06e407d889a01f200cc5c500310c260ac8cb4860b10c43bc40d380a2034a17ccee318610bde2fc8d6485e31f8c40642eb8b7e244a151c2a30121071e26081c6811f1a1c04741a18d4e068207dc4c701f5007600e826e85cf1dfc1ef42df81220b5216ecd1d012109fe13f809085a71e6c73742cb80b61e82162ccc701210ad612f8c02852f16a4653429199060242146c80301210a2e00882b4825317ac094404b809600fa142c0110c5d08f66bb84b8843b0c9c71f41db83b60b7210bcceb110907ee00886b083c3004469c41cf80221c5a0d8c57b001506b60088db0834700446d3406388f6018a0c9c0110e31055e008871c829300b4028844d041e22ec46188950c6206245214143912e0d52095c2b900a6040607381590056298401588ea81ff011c43f406f8056130403740e98ef2118c2d5843080df0b64022c02d103100a62798563020500962f4825f008900460148011003e03fc226802500de0a14038c0e7052101be07f85ad0022007c3de802908960124239844d0016009401685c10f3204ac02980e90df6055c0cf84c7028623ac3dc88311096052421b81010ce2117c03780711c15055e0088025003e1ef42e08029089a03fc2d6805301d21c0c0168c850bd204dc6738c1d1a4e32e4190823502ae224c73b40e98022007c3de80250b8200a4225804908e61134005802d0a1a1324074844882db)) (q (ReplayFast.packedGroup 6 0x441048ce6803302dc15e86a1003203ac2f3835e8033000c05b86a1057a0064075801100a608d419382a711161c7c6aa889306d60964094876902f20d6a05bc003003202dc00880c50062112c14040c5805a08ec239800f002608140b440b7800600642e580eb002216cc19380b703fe0a1467484c905720a844458d55191a23ec2c181f0816f000c029801901d6004422680b51d3211cc0168e38816b000c0a440b18b8233ec13c40ab91de23cc689855f03e213240714077800a182c303876510f1018601680eb101d00ce13c88bb193223ea00cc0530a9a1d02008c00301ce0564015801904760044019819f0b521db403b814f0e42015c00584ff0bce014c6ac88eb018223bc0e48d5080af130c03080568067000c008801902b201dc0a78d07006602ac42840338056039c07e82b9006502ae13e8e9a80ef00640de884b19720f22030c3b10d9d00ce00182170642118c064401980560564073805304e2000c00886a70042006417f812b05650066029802b060e09da008c00300a600440cf81008023000c00882ff00a600ac0738def0b82200445d81b904f21324199401182b2039c3a082bb10f6213c05840058022000e019801909a217140f888bb1cbe0014001803309a217140f888bb1932006404881831152106a002c0330156000e001803309a217140f8800505ea230c4308c8b0025000e01984d10b8a07c400282f519e623fc64689251186218400c85e50f460bac166858100ee000c71082f500c200cc26885c503e2230c43088bb112a1134219845f195101de01984d10b8a06cc0f84005806613442e281f11176006472f803309a217140f888c310c222ec64c8019189624a420d84a7000a0482030c03309a217140f888bb003201dc05a80611cbe060a05ac03300ee02ae26885c503e2230c43088bb0032397c36b8cd280ef006401984d10b8a07c445d8c990d9200cc26885c503e222ec00c8cc91cbe00cc26885c503e222ec64c83410031018601984d10b8a07c4461886100c20bd40c3812280c300cc030805109a217140f888bb193200642538e5f0835018601984d10b8a07c446188610dad010e00f8091008500e607583271c520aa2012c17f0a610066019801905ea094434f84d10b8a07c418a88c30e4a0c5a00cc025003200e42408e628073009472788bb00721a7c73a8019004a16ec2df826f06a100e601980190ef6009472788bb1186331443084d900de1134030800f18ce1b5c01c406f8e9202b2030c4d10066312c23b8b4b17922cd436b8cd308360d341e08b72807303bc60c841b07a60f541e080bb01e2346200cc0190e461a7c01280390902134434382d30b8a262a01cc7230b7e1e6c34f84d1131500660308033007200d46258019089600942368c3109a238ec3748249048607f4096844f148e0bf460c4039807201860128019001e00cc34382d3027e01da00cc02500c21a7c3918169006600c4239879b00310186012806f02d200cc01884730b8a11fc2368c311c9e291c71d8cf300c206c447f80b480df00940b48039804a17a402980331c9e291c45d8cd30836326411a8d44804b0154019802508da00e4343806f08961344055869f0b8a07c445d88c31a26363c46380b706fa002c25885ad05f2332c12c8221044e1ecc3918368816f056c03740ab88961a1c236803303ea003c4b0807680df00e4343846d00aa00cc018847309a2171405580b7001618ec03740b7897e1c942268330815700cc01c803109a2171423e84730d0e17ac236805503ee11bc0098181036201be67a80c1074d00e62368033006a01542df85e904be00e422584d103e2031445d81811932058c2c9403980721a7c12f85e90b7e0154019803108e616b41a48c550cad00e623a825f0bd216fc2368033007218ec149830f040e08cc338832110120c9c20d40398066312c12f85e908da133c037877b0f2e08cc0d4828f10f6360c0608ce3120e116c0b240258156009434380390d3e00cc26885c503e2323449288c300aa00b40ad8631016e35dc66686f90b2a043205bc03309a217140f888bb004a00b441982350586004a055c039006613442e281f11186363c0188473005a223c729402580721a7c01984d10b8a07c467988ff1186363c45d8c9908ea097c0128573182e1e6c200832880ef03bc60c841b07a619aa01cc03309a217140f888bb1932230c2d98c4b191a249402a802d0c62334c20d8235064208bc2c380390e421bd2037c4cf0b7e103c3cd8cdc8067039c037824d00de02ac02d84d11c9e230c4308b9f1176326444a88c10b8a037c05b844b006611442278e5f186200bc0ad85ab1b76164405d8433002a00f4131845f0bce218c04489470d3a109c03b40df816e112c03780df0212094206fc0b7089601bc06f810982ee393a06fc0b700de003c2688e4f1176230c7008861173e037c1378c310175037e268806f1c9e230c4308b9f19e623fc45d8e010b8a02dc00785e900de00cc005846d1862079461980bb0f36316205bc06f01ce0934037803f08e61714019800b01ce05a42688e4f1176230c67988c110c223fc0558c31016a16ac2f287cb1cbe21cc09086ed016e0d8c32040b78066002c03785c5007e11cc0b48e4f19e623fc0558c31016a13444618861173e1f2c2f288c10b56251c45d8e5f0e9208dc43986ab05ca) (q (ReplayFast.packedGroup 6 0xae4171817304d2015c38981090ce219cc05bc4031029015e0018d0701d6064c0a582e9001e0a8405d888d02fe330a024c003003203ac014821d000208dc0088c3100b616ac3538035089a170413c88bb1186225464c887505ca31544308d5f167210cc39a845f010e05442838017053608346b7402980060064024821d00510126000820910a900f6235846701d90066001801901ce00042d5802f007a067c263876d161a0abc0a789110e4223ac02b805509fe05a201ec003005e00042d580190b9600f40a781fb0e42341c26484c10c7d00f600180190b96000419382bb016e0124142803d099222346608b9f04e502de00182bb0032039c000804903fe202a00cc003016e03fc2e080010b5600640cf84c70eda03c417f8237018a22ec0dc84c90592064c105872108a903160018019098e067c01780c48033000c01780010b5602dc07f85c1002230c400580e70d4e341c00c82ff039e064c2c584c9037208dc45d88c3109a0b944308dad173e3b640a88155080900660018005016e341c07f85c10016000415d832701be117c0418101117606e426480190326112c22882fb026a258c6c940df8006037c1938001046e0aec05b8d070b5603fc2e080111862002c2f280e7074e19c408482e905f60a840f4888b01f623d46f9410980061a9c0e781931ade13243b281b9125a181206fc003064e0aec05b8d07005e00042d580ff01bd040600280010106117c01785ab016e002c42682e50da637046c940df81be11cc01f844b126903fe0738001005e03ba078c001098e16ac2f286a1052e368c48840ef80aa13b206fc2bb0b8200bc00085ab1bba112c00c84c9089222ec062c84d124102de00080b58b5606da03ec8ad1a2609e2024c5ab19661304226802f0a65005e00181cf035a0ba46c540018006000400b85cb018a000c00b805f000603ac0008049043a005c03e81071116209c00180550bd61a1c74f863b056a124a03ec00301d6172c2d981ff050a33a464284c90572060463f82a08093000c00b804900bf09bc63840498006039c00b800100aa01240a787211a0e1cfc0da819f0b5a131c3b489190d9d012602a80e7064e0aec01e81ef111500f600180e71b5607fc150401780060004008801705fe012410e816d00fe00a41688003006a002c2368c31025a0e9c37486950d2218cc0b98269007a07ca024c00300fa039c082800300fa131c2d6802f0022000400b8023033e039c2e082ff0016112c024846d18620e9c2398c670ed2017c36787210326132422488bb109a040a02fc0030002005c17f85c100fa067c008802300b611b4225804908e6002c61883a70ce202d4263802f01ce17a44888919116632e447583a50c8a037402f821f0612063c6fe40b5800600bc0738ceb0bd20c8415b800d06120374136884b044a2f3a03ec001002e0044011806300060bfc683819309a613542d986e70f0a315a011c0e70309005e2f480eb064e005c15e86a10b5a0a9c44585c10b11005e00180eb0002004400b84a3006a0c9c00586a711ba00a42368c310046051a014c4750c76081a00bc3270bd2170400b86a105b636aa00bc0030002004400b85c1057603ac35385b31a0e00bc014807d099206e445d8895198a21345f586d308660334099845f03d2067203ec003000200440178d07002e016c15d832701d617a40c9801905d2003c150888b111a35541d286d308da30c40c780bb1b7609646dc402980060004008802f1a0e16cc35380170b820aec19380eb0bd2112c024846d186211cc05486710d2a006426484491176230c6798cc5109a21a443088ff05421b4c5cf864505d204cc098821f039e07a40b9824903d632646fe4019800600bc07581c703260ba40818dd70541005e193805501fe1bda000c003002e0064000814f0bd6008403f802904de1ffc09486830ea500a60018017003200042e581fb099212fc0a78721089a3404049402180060082000c003003200442f48029043a01f413c88bb112a326422680351102348c000845f045e08cc5e0407d800600a410e82090ded00a600180190043039c22681048033000c00b8ceb05fe30640738019029e0084390802f0982113415984cd057200a200cc003002e0bfc60c80110032133413c88c310c22e7c13c88bb109a32642e0805b0bd211b461880e7005e130403e8103069e0c241a38dfc8033000c00b82ff18320154073802f0982011c0f7887f10a21bdc0d483450205005e00180eb064e005c15e86a1054e222c6468019016a3a642268e50816b005c15e832701d61a84153888b191a024e226820e80330af419380eb0d420a9c4458c8d04f1005e00180110032317400b82ad0032113400884cd0b660c9c00180550bd6023c3438e9f04660ad44f28c8104510066002800300220c9c13c88bb19321bdc02d88c310c221d400c84cd006a17a42d986a701d611b46188e3b0dd2021c11981510a0e047c11582e902fe09641f78df907e600ec049873b02750136026831080330aec075802f1966130442588510e3e09f45f58ec68023000c008801902da0b5405a85a91d4d02d60018019016a02dc14340c5829e140c0fd40b7800602d400c801102da0b5411a8d7319d60bfc67385c110f632e4679889303e213241648769121e1e9205ac003016e17ac0088687016a1ffa05bc0030032) (ReplayFast.packedGroup 6 0x1c401780470052008c12b80030032341c35380e711fa21640248001003217a412f85c108ea1914338867305cd008e00085b302fa008c04740478052013c023402980020b3c014404f800600042d5801908c6014468386a7005e039c67f8e650c62216447988b701c61324090801703fe0c146b740478002000c00c8d07005e039c2d98779019e386c07b82b905b100ce07383ab0d99006600182bf0032000400182cf0052007c39a8138805300040018cee801f003c4614021800237da00cc055003200bc2d5844d01f1006616b80210006000400284cd0ef216cc35382d700aa039c0f78047005e1304428885d10fe040c4678121023e3b7c15c815105d20a640bf838f07de08cc04d40118cda09e2007c861002d000600180290016003c0008019064a00442d5801f0d1a12040b4828b186a112c3b288d28053000c0028029001e000400c8325002208dc2e5801f0d1a12040b480bd092a3614289805b006a30c42ce887b197235a4449828d00fe19f401d84530bee1cf40ee86e902c60c2c385876503ad00a60018019089a003c0008325002208dc2d5801f005e130421a88ad1972144c05e4019800600a400580190002061c00885ab001e007c346828b0eca179c11b825b039a01540c8887b10fe32e4239855f196e23bc01880af05f2182c22f83a68053001400c8001030e0044007801f0d1a064423980310cd638cc0cb4019800600040c38011001e007c073802f00321cfc01480330582131c0538ceb018e085426482e9024a217442c827d109a0eb40e9868d063202a2019c0030002007c07381870022003c2e5884903c21324174809f024900a600180190002007c0738011001e172c014805100e607846968e4880330704008c003000a003c000801f0b9631ec24080050006003c000801f0b9631ec2398325030e32c4420883f1ad23264146856119d6160c00880c7099203ca008c003000a00040c3800f003e172c63d847319622104192883f193215842c18cf30e29003e001804f017601bc3b68019001e004461885e50002016c01a803308960974192823719be08ac22f8cb9010e224c1854033817601bc3b68019002230c42d585e5006617040078001006211cc12e8325046e08ac43d8cb919e623bc14a8444809f01bc019804f000101be019800f002200d4000801f0122106c16f8d7300de044c3b7815f067902ee00c80330002007c0058011186211b463383a6809f003c11140338006006400780110002013c2d580bb097e00cc13240bb81220b7c50384cd04f222ec461889510c202ec69884cd18321134219845f0d5238ea05dc091099a0b7c5038d310006016c266844d066a19f401d807f0866117c09d8e3a809f0004192824704a100ce00082ed06ad00660008187064a11d4103400f8066003c0088001003e00bc027801908960eb44568cb9187100660078001003e00440198019005e16b4263804f0eda179461885c101ce00fc2398ddd016e13240dc88bb112a213417281d301ba236414a40b78006007c75440a780020bb4151404f9862319c0ef4033805e039c00083250bd206342b04019801e0b040738536801f039c00082510b8200bc01980a7000600041288019009e003c225801101ce00bc0198c310b56007c2f2828504ba0c9411b822b10f605342af8765028210d2027c0e70002094401780330b82013c053c4c903720a2445d404f8032013a02bc3b30249013e0018001003e1cd40a54033800203bc128401d800611d400f8ce319e639241964019800202d412840118006000400f80330e7e170400c801d002202ac0cd40338006006400e85e5006500e60288261030e0cfa014c2c1098e049a00ec003000a000400f825d064a014c622887b193233cc450801904f2002c39f85c103e2319c21f88150232045c30a40198002311443d884f063a00460018001003e094439a823b0bca00442d584630032002c03b85c101550066000817b04a100460158159000206ac12840018006000400c80290b9608dc10e8011003a0bfc0a7816d03f63064390873f0572321426485ab0eda02dc1fd8142803b0014008800b000208dc2f380eb003a16a43b682bd0d42041c189888b0e3e0fcc47a89110c0a1b1c33887210b32205200ec0290022007400185cb050a14040b4401d800600a42e58011050a13240ff80190002321c01c887b0b0a33cc0f840118006001400c821d000208dc2f380290b96004401a805705fe053c0b681fb18321c8415c84c90b521db405b887b112e23cc00e822f06160d545c88605009e01541f9845f0ce2021c1f780a70cd502de6798915049e07c202bc0050052004402b805b04de05a4240866b0096074202bc019005203ac0008c8710f6338c72b80128093172c00b40298006001400c800100520bfc675816d00fe08dc10e8c1905720b44024800b190a04b402b873f039e05cc34c80b680af1db41fd8b7f041501260018001003200a417f8c190eda16a411b85e5002200d413c80b11176326443a82e510aa0c2c626805b18623392014c0030002179400c80eb005216a43b682bd0d4208dc10e82a71116355447a822b0c0a18d42c44029800603ac000801100321a9c2d58029186208dc10e80491a0e170402b81ad039e13241748d0b03e1015e00180050b8204b4683800b0bca162c2e48ce90342)))) (q (q (ReplayFast.packedGroup 6 0x1a6c17d886c8033004c0008007001a30c42e085e70466022c17b884b116623ac10f8644800f000c0008013000e014c00680e5008a22b40d240078002000c2e0800d0bca001c693802d0b56006402981368033000c00080110b82001c00682e11a0e02b405580e8800f000c000800500260034072802b003209bc11c85e700a6001c43f8d4516de054c1a9816880330004001800d0bca039400c825900a639ca00cc00d0032006e0298098803300ac00684630032054c11c802900a6018200cc013000a0004008800b001a0ffc0c780d716de076419081510191004600980110032006c137801d8002004c0028bb9090205a424d866a8037000c0098001099a003400c85e70022359401a8d2701ca09e45dc84a11176230c226845f112a326443085ab0866312414f80b08033000c000800d01ca3662008c0030026004400685ab0bae05fc1394011816a00360008013001a3b3c001800100a60034693801100361a84072802d0b5a23c400c85e90b8223b200dc001000638c2008c0010026003476780030002014c0728019005a0042006c00d00310056009800107fe063c06684fc801b004c0008003002a17042f4870500c6006c02d8c3102fa11b401c827b011205440b0800d14e62d1c1b08d0702ae0c8a00dc00100060054072802b16f6214400e8153003500760008013000600545bd88510056002c07283ff031e035c0ec8151003703f40cf80030026023200ac0190026000400a844d186220d40dd80390aba05441ec84cd105e23446b840198006004c02f40158002000c072802b00a60042009c0010032005400f80130086006c01e8834803700140008003002a004c00f873f00160064028801b0d1a03d4145881508160d9400e844f08a202bc088802d09b5007600280010006004c00a801f00361a34145873f001620541b28377081a1e0c3b98019006211cc23e8479125e03b442083c719c60802009c001002a007c00c8013106a00740188027007b042c49140278006000400f809101b100760008003002a007c41a8187003211cc0df40138006005400f8019003600740138e7904b6070c43f8cb701a6004a013c44b030e11cc46b80a4803b00540c38019006211cc00e8cb1022a210200ec09108360e64128401b80a200540c382610236000c00a826100a200640c3803108e6028c02c883e802b007400c8049002a00f40ad8451089e142c28080010006068c10c815703b6019200ac0010006001400e803d0032012400d85e7008e01e42ea85ad0c76002c02a8d6501ca00c4239802700820054060848b013a210441f882105ca10b43018bb50fb62eda00ac005000600040238049003a00646b2803d006211cc013801b0bce349c2d686a1120211f464280790baa18ec0058055006a01340008003008e012400e80191aca00f40188473004e006c2f38d270b5a1a844808c8500f201542e5803501ca052c097812d0e421d0c14e810f035e021400a8233047e0914149821b04b20c32020c0010006011c024801d0032359401e803108e6009c03c85d50b5a18ec69386a100aa010406080db01c202744208cf3122a110c36287210326068c10c830303b6075410d4041800a000c00080470092007400c8d65007a00c423980270036179c69385ad0d42240423e8c8500f2175431d800b00aa00d4020804d888622ec46182e503da363c0e5810f04660aaa020c0030002011c024801d0032359401e803108e6009c23e8c8500f2175431d8035009a34f4045819900820dfc534404180020102026c0010006011c024801d0032359401e8473004e01e42ea85ad0c76349c350805508be122421788ad04fa20f448b80a30d8a0ad43908156803700040018a030e0a05f423686871d3e1864314847d003601743c380b90a5d012600180010032349c02386a1007a039426680490302395c42e8d2d191a231c049804d089612fc0018001000a0394279806b09ee1c842ad82a4809b0004001801901ca012472b885d191a133425280308093006401e8012808f000c000801d007a280c2e5801905c2011c6838285015a2cdc26a87890eee03b2023c0030002006401e80130d4e172c07284cd089a395c42e8c8d13ca00c4001804c807b000c000801901ca00f4023863b0461011e00180010032349c01e86a108ea00742f48279016216a41ac403d800a000400184750bd20064170803d0c76341c0d38211019d00f6001800108ea170400e825f0bd2006469380e5099a09e44618cf306b2218447f8dcb0c8a19cc39a826a8073000422e40238eee00f200ec0030002007402880191a4e03947328b4310820ce200ec001000611d402880191a4e03940168e6506ba210460b87fa8033011c073802f003a0ae400c844b09d100760018039009e011c26385ad005e0124675802301ce078c2f380b31cb5006600180050002011c263802f009233ac00c8023003e1cfc005801d042a1a3417488151c12103200ec003004600e412d804f0032002c07385c108ea00742f2884111fe028432280b70ce20d0c26a8267096500e60018001000a013c02380190046007c39f800b02e2118c45688b7107a20ec01c80c300e9013e00180050002011c263802f0046007c00c800b065e20d463381950f010126023802301ce01b2023c00100060064011801f0e7e02446e240238006) (q (ReplayFast.packedGroup 5 0x7e00080030012319c629828a803b004c00280090002001c00180110e7e002c00e8c31003e19c440a828b081a0d941bd837906ee0b145eb83c6803f000c00680090026001c008801505de179407385c1007e11cc00f84c90372230c679886111fe0ebc02b8644803f004c001800700020024008803f08e6002c39f85c1003a30c400a85e501ce064c12e82e90c8a23fc6718e05004a047200ec009001a16b400a85e502e2118c2af88f3003308e403b4015801a000c00480130002131c01787b906350046009803f001e00340008003000e113425f85ad099a37a41488282801f0034226807d0759003600380010026060a004c01f000f004c006826f000e0074000800300260034072800906ce0412004c003002600140088007001a09bc2e5805b0d4e341c0e782fb060612040b48069055a012c0b5844f0012008410d400d8002000c008800f001a0b84683801519d213540d1400d802600040018007001e00d40068c3100b6359404282331772117c69385ab002217042f380bf1136019a00ac01300060004003800f177200441708d07166e008c056400f8002004c0018011000e003461885e701ca00bc2d5800f033e131c05f81050066040c22586a11096214401f82ff1a2609f447a8473065a074c14a86730031003e0018013000200342d58011000e30c42e080e50d4e341c015800f04c60054225815b089e094c34d845f04aa05bc45688f31a5a0c146b78016802b004c001800f04b2003401586730b5600bc2e085e7007e11cc32288ff0abe33cc0dc8445099200b40e38436801f000c0098001000a003401586730022341c2d5802f000e30c42e085e70016003c225815b04a6117c041843302de22b447988eb060a181c30182f1043e1f4458d400f8002000c009800d005619cc0088d070d4e16ac01785c10bce039401f8473001e117c0168029088a2f9c0e388c319e6218447f80170c8a1c4c10f8108801f00040018013007e11cc006802b0ce60044683802f000e30c42e0800b002a016c007808301a21c041fe802703a6071c2648135037200ec46181f91bf1009e00685ab005e17042f388ad0abe22cc47588f30c8a087c303400f80060004009802b0022341c353800d0b56002c0038c310b82039425a8029004e071c47784c9060a06e46b7800e805b00ac22f8421005100ae0018001000a0044683800b149100a60018013000200bc01f8473000e003461880111bc200642d585c1012e341c35385e701ca009c42588ef05ee040c302809505721d9434d85b10db5009e00080130006004468386a70016001c00a85c1001a03946898d2d0372005c26485c90326) (ReplayFast.packedGroup 3 0xc0078013090239e200bc001000e004411e81c4802b001c00e800c8023001c0018011001a039c226827f075a33ac45688951a5a232426680170e423892008c00f0006172a007c00d000e000400785c1003e16b400c800d000e001400480010026000c00785c10e7e002c008844b04fe0eb44568015089e11446898d2d0bca06e4264819305d238142068811102a1d94338849b0d3239040ae82ca803b03ac63a400f80260004006800f0022112c2d684bf099a170413c807b1176117c44a81891771004600885c1003a003400380010b5a007c00cc0190102248a00cc003001200342f2873f001616b423180ab0031))) (q (ReplayFast.packedGroup 2 0x1600b801300120044007800500060004675821506023724240816900d21a3422784510196201410d803701a9003600c801b0019007e0038005002e002c004800f00020b1403a401d803216a400640178022000c004873e8017002c008c0010006003c0098011002e33ac12084cb003209d449140198012) (q (ReplayFast.packedGroup 1 0x5c0048013003a002c00c800d04720b7467582411a7e32e4477846300ed004e2f38018802300340088609000d003e0068001047a001a006c01f001a) (ReplayFast.packedGroup 0 0x6000400240038022003c07588b10029000600380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok530008 : (runProg 6 (evenMask 217) (s530008,get4 s530008 0) p530008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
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
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h35 h40 h76 h106
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u35 (R u11 (R u1 Z103 1) 11) 35)
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u98 := (R u34 Z1712 34)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u104 := (R Z5884 u40 40)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s530008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3293,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1008 84),Z5127,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1636,Z5859,Z1636,Z1636⟩,Z2750⟩,⟨⟨Z291,Z3525,Z291,Z291⟩,⟨(R u84 Z1209 84),Z5307,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u104 Z2013 104),(R Z2866 u40 40)⟩,⟨⟨(R Z482 u12 12),Z3822,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1382,Z5463,Z1382,Z1382⟩,(R u76 Z2277 76),Z3031⟩,⟨⟨(R u11 Z729 11),Z4706,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1545,(R Z5718 u106 106),Z1545,Z1545⟩,(R u49 Z2492 49),Z3199⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1027 21),Z5189,(R u21 Z1027 21),(R u21 Z1027 21)⟩,⟨(R u34 Z1723 34),Z5880,(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2780⟩,⟨⟨(R Z325 u3 3),Z3608,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R Z1256 u17 17),Z5361,(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R u104 Z2071 104),(R u49 Z2902 49)⟩,⟨⟨(R (R u11 (R Z536 u3 3) 11) u12 12),Z3853,(R (R u11 (R Z536 u3 3) 11) u12 12),(R (R u11 (R Z536 u3 3) 11) u12 12)⟩,⟨Z1447,Z5502,Z1447,Z1447⟩,(R u109 Z2320 109),Z3052⟩,⟨⟨(R Z776 u75 75),Z4788,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1562,Z5743,Z1562,Z1562⟩,(R u113 Z2518 113),Z3226⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3385,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1117,Z5237,Z1117,Z1117⟩,(R u35 (R Z1786 u33 33) 35),Z2808⟩,⟨⟨Z353,Z3649,Z353,Z353⟩,⟨Z1307,Z5389,Z1307,Z1307⟩,(R u34 Z2151 34),Z2962⟩,⟨⟨(R u45 Z633 45),Z3891,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1499 u85 85),Z5585,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u109 Z2365 109),Z3085⟩,⟨⟨Z806,Z4858,Z806,Z806⟩,⟨Z1580,(R Z5770 u106 106),Z1580,Z1580⟩,(R u49 (R u35 Z2587 35) 49),Z3258⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3430,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1149,(R Z5270 u106 106),Z1149,Z1149⟩,(R u34 Z1930 34),Z2832⟩,⟨⟨(R u104 Z395 104),Z3763,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1333,Z5445,Z1333,Z1333⟩,Z2243,(R Z2997 u106 106)⟩,⟨⟨Z705,Z4476,Z705,Z705⟩,⟨Z1528,Z5662,Z1528,Z1528⟩,(R Z2457 u40 40),(R u109 Z3147 109)⟩,⟨⟨(R u20 Z895 20),Z5063,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1597,Z5813,Z1597,Z1597⟩,Z2675,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3301,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1012 84),Z5143,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1646,Z5864,Z1646,Z1646⟩,Z2758⟩,⟨⟨Z296,Z3557,Z296,Z296⟩,⟨(R u84 Z1219 84),Z5312,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u104 Z2059 104),Z2870⟩,⟨⟨(R u76 Z486 76),Z3826,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1392 u75 75),Z5477,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u76 Z2287 76),Z3035⟩,⟨⟨Z748,Z4753,Z748,Z748⟩,⟨Z1549,(R Z5725 u106 106),Z1549,Z1549⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3203⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3325,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z5204,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u34 Z1727 34),Z5887,(R u34 Z1727 34),(R u34 Z1727 34)⟩,Z2784⟩,⟨⟨Z336,Z3613,Z336,Z336⟩,⟨(R Z1261 u17 17),(R Z5366 u106 106),(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R u104 Z2075 104),(R u113 Z2924 113)⟩,⟨⟨(R u76 Z603 76),Z3857,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u21 Z1458 21),Z5506,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u109 Z2325 109),Z3064⟩,⟨⟨Z785,Z4802,Z785,Z785⟩,⟨Z1567,Z5747,Z1567,Z1567⟩,(R u49 Z2527 49),Z3236⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3395,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,(R u35 (R (R Z1791 u3 3) u33 33) 35),Z2812⟩,⟨⟨(R Z378 u40 40),Z3726,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1318,Z5410,Z1318,Z1318⟩,Z2189,Z2969⟩,⟨⟨(R u109 Z659 109),Z4212,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,Z5606,Z1507,Z1507⟩,(R u45 Z2396 45),Z3090⟩,⟨⟨(R u76 Z810 76),Z4872,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1585,Z5777,Z1585,Z1585⟩,(R u113 Z2603 113),Z3262⟩⟩,⟨⟨⟨Z261,Z3470,Z261,Z261⟩,⟨Z1172,Z5275,Z1172,Z1172⟩,(R u104 Z1964 104),Z2836⟩,⟨⟨(R u1 Z414 1),Z3771,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5450,Z1341,Z1341⟩,Z2254,Z3006⟩,⟨⟨Z712,Z4532,Z712,Z712⟩,⟨Z1532,Z5699,Z1532,Z1532⟩,(R u104 Z2466 104),Z3171⟩,⟨⟨(R u84 Z923 84),Z5076,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1601,Z5829,Z1601,Z1601⟩,(R u49 (R u21 Z2694 21) 49),Z3279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3313,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1016 84),Z5147,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1653,Z5869,Z1653,Z1653⟩,Z2764⟩,⟨⟨Z300,Z3568,Z300,Z300⟩,⟨(R u84 Z1226 84),Z5322,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u104 Z2063 104),(R u104 Z2878 104)⟩,⟨⟨(R u76 Z499 76),Z3842,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 Z1425 84),Z5484,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u45 Z2311 45),Z3044⟩,⟨⟨Z759,Z4769,Z759,Z759⟩,⟨Z1553,Z5730,Z1553,Z1553⟩,(R u113 Z2509 113),Z3207⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3372,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u21 (R Z1049 u17 17) 21),(R Z5215 u106 106),(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,(R u34 (R Z1734 u33 33) 34),Z2790⟩,⟨⟨Z344,Z3635,Z344,Z344⟩,⟨Z1283,Z5370,Z1283,Z1283⟩,(R u104 Z2080 104),(R u113 Z2934 113)⟩,⟨⟨(R u76 Z609 76),Z3868,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1479,Z5540,Z1479,Z1479⟩,(R u45 Z2330 45),Z3077⟩,⟨⟨Z797,Z4810,Z797,Z797⟩,⟨Z1572,Z5751,Z1572,Z1572⟩,(R u113 Z2550 113),Z3244⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3417,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1125 u85 85),(R Z5261 u106 106),(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R u104 Z1862 104),Z2821⟩,⟨⟨(R u104 Z383 104),Z3732,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1322,Z5415,Z1322,Z1322⟩,(R u35 (R u11 Z2209 11) 35),Z2973⟩,⟨⟨Z671,Z4272,Z671,Z671⟩,⟨Z1518,Z5649,Z1518,Z1518⟩,(R u109 Z2421 109),Z3103⟩,⟨⟨(R u76 Z816 76),(R Z4886 u106 106),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1589,Z5785,Z1589,Z1589⟩,(R Z2626 u99 99),Z3267⟩⟩,⟨⟨⟨Z268,Z3475,Z268,Z268⟩,⟨(R Z1176 u85 85),Z5281,(R Z1176 u85 85),(R Z1176 u85 85)⟩,(R Z1975 u98 98),Z2840⟩,⟨⟨(R u65 Z441 65),Z3811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u11 Z1355 11),Z5454,(R u11 Z1355 11),(R u11 Z1355 11)⟩,(R Z2264 u12 12),Z3021⟩,⟨⟨Z717,Z4546,Z717,Z717⟩,⟨Z1536,(R Z5710 u106 106),Z1536,Z1536⟩,(R u104 Z2476 104),Z3186⟩,⟨⟨(R u84 Z970 84),Z5086,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1605,(R Z5842 u106 106),Z1605,Z1605⟩,(R u113 Z2718 113),Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1020 84),Z5164,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1657,Z5874,Z1657,Z1657⟩,Z2774⟩,⟨⟨Z320,Z3602,Z320,Z320⟩,⟨Z1236,Z5329,Z1236,Z1236⟩,(R u104 Z2067 104),(R u104 Z2886 104)⟩,⟨⟨(R u11 Z528 11),Z3848,(R u11 Z528 11),(R u11 Z528 11)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5498,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u109 Z2316 109),Z3048⟩,⟨⟨(R Z772 u75 75),Z4778,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1558,(R Z5736 u106 106),Z1558,Z1558⟩,(R u113 Z2514 113),Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1086 21),Z5219,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u35 Z1770 35),Z2797⟩,⟨⟨Z349,Z3642,Z349,Z349⟩,⟨Z1288,Z5376,Z1288,Z1288⟩,(R u109 Z2122 109),Z2947⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z3887,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R Z1494 u85 85),(R Z5569 u106 106),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u109 Z2358 109),Z3081⟩,⟨⟨Z801,Z4854,Z801,Z801⟩,⟨Z1576,(R Z5761 u106 106),Z1576,Z1576⟩,(R Z2574 u98 98),Z3252⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3424,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,(R u109 Z1905 109),Z2828⟩,⟨⟨(R u104 Z389 104),Z3758,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,(R (R Z2239 u75 75) u99 99),(R Z2993 u106 106)⟩,⟨⟨Z688,Z4422,Z688,Z688⟩,⟨Z1524,(R Z5656 u106 106),Z1524,Z1524⟩,Z2433,(R u109 Z3137 109)⟩,⟨⟨Z827,Z4900,Z827,Z827⟩,⟨Z1593,Z5808,Z1593,Z1593⟩,(R u84 Z2669 84),Z3271⟩⟩,⟨⟨⟨Z277,Z3519,Z277,Z277⟩,⟨Z1180,(R Z5296 u106 106),Z1180,Z1180⟩,(R u104 Z2006 104),Z2855⟩,⟨⟨Z476,Z3817,Z476,Z476⟩,⟨Z1371,Z5459,Z1371,Z1371⟩,Z2273,Z3025⟩,⟨⟨Z721,(R Z4564 u106 106),Z721,Z721⟩,⟨Z1541,Z5714,Z1541,Z1541⟩,(R u104 Z2481 104),Z3193⟩,⟨⟨(R u20 Z1003 20),Z5097,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1616,(R Z5848 u106 106),Z1616,Z1616⟩,Z2737,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3296,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1009 84),Z5138,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1641,Z5861,Z1641,Z1641⟩,Z2755⟩,⟨⟨Z293,Z3530,Z293,Z293⟩,⟨(R u84 Z1213 84),Z5308,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2029 u99 99),Z2867⟩,⟨⟨(R Z483 u12 12),Z3823,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1385,Z5465,Z1385,Z1385⟩,(R u76 Z2278 76),Z3032⟩,⟨⟨(R u11 Z730 11),Z4708,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1546,Z5721,Z1546,Z1546⟩,(R u49 Z2495 49),Z3200⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1031 21),Z5191,(R u21 Z1031 21),(R u21 Z1031 21)⟩,⟨(R u34 Z1724 34),Z5881,(R u34 Z1724 34),(R u34 Z1724 34)⟩,Z2781⟩,⟨⟨(R Z326 u3 3),Z3609,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1257 u17 17),Z5363,(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R u104 Z2072 104),(R u49 Z2908 49)⟩,⟨⟨(R (R u11 (R Z537 u3 3) 11) u12 12),Z3854,(R (R u11 (R Z537 u3 3) 11) u12 12),(R (R u11 (R Z537 u3 3) 11) u12 12)⟩,⟨Z1448,Z5503,Z1448,Z1448⟩,(R u109 Z2321 109),Z3053⟩,⟨⟨Z777,Z4795,Z777,Z777⟩,⟨Z1563,Z5744,Z1563,Z1563⟩,(R u113 Z2519 113),Z3229⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3386,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1118,Z5238,Z1118,Z1118⟩,(R u35 (R (R Z1787 u3 3) u33 33) 35),Z2809⟩,⟨⟨Z355,Z3651,Z355,Z355⟩,⟨Z1314,Z5395,Z1314,Z1314⟩,Z2152,Z2965⟩,⟨⟨(R u109 Z648 109),Z3892,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,(R Z2381 u106 106),Z3086⟩,⟨⟨Z807,(R Z4861 u106 106),Z807,Z807⟩,⟨Z1582,(R Z5771 u106 106),Z1582,Z1582⟩,(R u49 Z2588 49),Z3259⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3460,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1163,Z5272,Z1163,Z1163⟩,(R u34 Z1943 34),Z2833⟩,⟨⟨(R u104 Z399 104),Z3765,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1334,(R Z5447 u106 106),Z1334,Z1334⟩,Z2244,(R Z2998 u106 106)⟩,⟨⟨Z708,Z4514,Z708,Z708⟩,⟨Z1529,Z5679,Z1529,Z1529⟩,(R Z2459 u40 40),Z3153⟩,⟨⟨(R u84 Z920 84),Z5065,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1598,Z5815,Z1598,Z1598⟩,Z2681,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3302,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),Z5144,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1647,Z5865,Z1647,Z1647⟩,Z2759⟩,⟨⟨Z297,Z3559,Z297,Z297⟩,⟨(R u84 Z1220 84),Z5315,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u104 Z2060 104),(R u104 Z2872 104)⟩,⟨⟨(R u76 Z488 76),Z3829,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u20 Z1396 20),Z5480,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u76 Z2288 76),Z3037⟩,⟨⟨Z752,Z4763,Z752,Z752⟩,⟨Z1550,Z5727,Z1550,Z1550⟩,(R u113 Z2506 113),Z3204⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z5210,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u34 Z1729 34),Z5888,(R u34 Z1729 34),(R u34 Z1729 34)⟩,Z2785⟩,⟨⟨Z340,Z3620,Z340,Z340⟩,⟨Z1262,Z5367,Z1262,Z1262⟩,(R u104 Z2077 104),(R u113 Z2928 113)⟩,⟨⟨(R u76 Z604 76),Z3860,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1474,Z5507,Z1474,Z1474⟩,(R u109 Z2326 109),Z3065⟩,⟨⟨Z786,Z4804,Z786,Z786⟩,⟨Z1569,Z5748,Z1569,Z1569⟩,(R u49 (R u34 Z2528 34) 49),Z3238⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3412,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1122,Z5254,Z1122,Z1122⟩,Z1818,Z2813⟩,⟨⟨(R Z379 u40 40),Z3727,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1319,Z5411,Z1319,Z1319⟩,(R u35 Z2197 35),Z2970⟩,⟨⟨(R u109 Z660 109),Z4250,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1508,Z5611,Z1508,Z1508⟩,(R u109 Z2411 109),Z3091⟩,⟨⟨Z813,Z4875,Z813,Z813⟩,⟨Z1586,Z5778,Z1586,Z1586⟩,(R u113 Z2612 113),Z3263⟩⟩,⟨⟨⟨Z262,Z3471,Z262,Z262⟩,⟨Z1173,Z5276,Z1173,Z1173⟩,(R u104 Z1965 104),Z2837⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3773,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u11 Z1344 11),Z5451,(R u11 Z1344 11),(R u11 Z1344 11)⟩,Z2256,Z3009⟩,⟨⟨Z714,Z4536,Z714,Z714⟩,⟨Z1533,Z5704,Z1533,Z1533⟩,(R u104 Z2469 104),Z3173⟩,⟨⟨Z934,Z5077,Z934,Z934⟩,⟨Z1602,Z5832,Z1602,Z1602⟩,(R u113 Z2708 113),Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3314,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),Z5153,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1654,Z5870,Z1654,Z1654⟩,Z2768⟩,⟨⟨Z308,Z3598,Z308,Z308⟩,⟨(R u84 Z1227 84),Z5325,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u104 Z2064 104),(R u104 Z2880 104)⟩,⟨⟨(R Z510 u106 106),Z3843,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5487,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u45 Z2312 45),Z3045⟩,⟨⟨Z764,Z4771,Z764,Z764⟩,⟨Z1554,(R Z5733 u106 106),Z1554,Z1554⟩,(R u113 Z2511 113),Z3208⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,(R u34 (R Z1735 u33 33) 34),Z2793⟩,⟨⟨Z346,Z3637,Z346,Z346⟩,⟨Z1285,Z5371,Z1285,Z1285⟩,(R u104 Z2081 104),(R u113 Z2937 113)⟩,⟨⟨(R u76 Z610 76),Z3880,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1480,Z5543,Z1480,Z1480⟩,(R u45 Z2331 45),Z3078⟩,⟨⟨(R Z798 u12 12),Z4811,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1573,Z5752,Z1573,Z1573⟩,(R u113 Z2553 113),Z3246⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3418,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1126 u85 85),Z5263,(R Z1126 u85 85),(R Z1126 u85 85)⟩,(R (R Z1868 u98 98) u99 99),Z2822⟩,⟨⟨(R u104 Z386 104),Z3737,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1323,Z5416,Z1323,Z1323⟩,Z2218,Z2979⟩,⟨⟨Z682,Z4322,Z682,Z682⟩,⟨Z1521,Z5652,Z1521,Z1521⟩,(R u109 Z2422 109),Z3104⟩,⟨⟨Z819,Z4891,Z819,Z819⟩,⟨Z1590,Z5787,Z1590,Z1590⟩,(R u20 Z2646 20),Z3268⟩⟩,⟨⟨⟨Z269,Z3510,Z269,Z269⟩,⟨(R Z1177 u85 85),Z5283,(R Z1177 u85 85),(R Z1177 u85 85)⟩,Z1977,Z2842⟩,⟨⟨(R u65 Z449 65),Z3813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u11 Z1357 11),Z5455,(R u11 Z1357 11),(R u11 Z1357 11)⟩,(R Z2266 u12 12),Z3022⟩,⟨⟨Z718,Z4548,Z718,Z718⟩,⟨Z1537,Z5711,Z1537,Z1537⟩,(R u104 Z2478 104),Z3188⟩,⟨⟨Z988,Z5087,Z988,Z988⟩,⟨Z1606,(R Z5843 u106 106),Z1606,Z1606⟩,(R u113 Z2719 113),Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1022 84),(R Z5174 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1658,Z5875,Z1658,Z1658⟩,Z2775⟩,⟨⟨(R Z321 u3 3),Z3603,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1239,Z5341,Z1239,Z1239⟩,(R u104 Z2068 104),Z2888⟩,⟨⟨(R u11 Z531 11),Z3849,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5499,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u109 Z2317 109),Z3049⟩,⟨⟨(R Z773 u75 75),Z4780,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1559,(R Z5737 u106 106),Z1559,Z1559⟩,(R u113 Z2515 113),Z3216⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,Z5220,Z1096,Z1096⟩,(R u35 Z1771 35),Z2801⟩,⟨⟨Z350,Z3644,Z350,Z350⟩,⟨Z1294,Z5380,Z1294,Z1294⟩,(R Z2133 u106 106),Z2949⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z3888,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R Z1495 u85 85),Z5578,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u109 Z2359 109),Z3082⟩,⟨⟨(R Z802 u12 12),Z4855,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1577,Z5766,Z1577,Z1577⟩,Z2575,Z3254⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3425,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 Z1143 21),Z5267,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u109 Z1912 109),Z2829⟩,⟨⟨(R u104 Z392 104),Z3760,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1330,Z5441,Z1330,Z1330⟩,(R (R Z2240 u75 75) u99 99),Z2994⟩,⟨⟨Z699,Z4430,Z699,Z699⟩,⟨Z1525,Z5658,Z1525,Z1525⟩,Z2435,(R u109 Z3139 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4902,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1594,Z5810,Z1594,Z1594⟩,(R u84 Z2670 84),Z3272⟩⟩,⟨⟨⟨Z282,Z3521,Z282,Z282⟩,⟨(R Z1181 u85 85),Z5302,(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u104 Z2007 104),(R Z2861 u40 40)⟩,⟨⟨Z478,Z3818,Z478,Z478⟩,⟨Z1374,Z5460,Z1374,Z1374⟩,Z2274,Z3026⟩,⟨⟨Z722,Z4568,Z722,Z722⟩,⟨Z1542,Z5715,Z1542,Z1542⟩,Z2484,Z3195⟩,⟨⟨(R u20 Z1004 20),Z5098,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1622,(R Z5849 u106 106),Z1622,Z1622⟩,Z2746,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3298,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1010 84),Z5139,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1642,Z5862,Z1642,Z1642⟩,Z2756⟩,⟨⟨Z294,Z3553,Z294,Z294⟩,⟨(R u84 Z1214 84),Z5309,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u104 Z2057 104),Z2868⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,⟨(R Z1388 u75 75),(R Z5466 u106 106),(R Z1388 u75 75),(R Z1388 u75 75)⟩,Z2285,Z3033⟩,⟨⟨Z732,Z4718,Z732,Z732⟩,⟨Z1547,Z5723,Z1547,Z1547⟩,(R u49 Z2496 49),Z3201⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1037 21),Z5197,(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨(R u34 Z1725 34),Z5885,(R u34 Z1725 34),(R u34 Z1725 34)⟩,Z2782⟩,⟨⟨Z334,Z3610,Z334,Z334⟩,⟨(R Z1259 u17 17),Z5364,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u104 Z2073 104),Z2916⟩,⟨⟨(R u11 (R Z538 u3 3) 11),Z3855,(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨(R u21 Z1449 21),Z5504,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u109 Z2323 109),Z3055⟩,⟨⟨Z779,Z4797,Z779,Z779⟩,⟨Z1564,Z5745,Z1564,Z1564⟩,(R u113 Z2521 113),Z3231⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3388,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1119,(R Z5240 u106 106),Z1119,Z1119⟩,(R u35 (R (R Z1788 u3 3) u33 33) 35),Z2810⟩,⟨⟨(R Z375 u40 40),Z3680,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1315,Z5408,Z1315,Z1315⟩,(R u34 Z2154 34),Z2967⟩,⟨⟨(R u109 Z654 109),Z4148,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1505,Z5597,Z1505,Z1505⟩,(R u45 Z2383 45),Z3088⟩,⟨⟨(R u76 Z808 76),Z4864,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1583,(R Z5773 u106 106),Z1583,Z1583⟩,(R u49 (R u35 Z2589 35) 49),Z3260⟩⟩,⟨⟨⟨Z247,Z3467,Z247,Z247⟩,⟨Z1164,Z5273,Z1164,Z1164⟩,(R u104 Z1953 104),Z2834⟩,⟨⟨Z406,Z3767,Z406,Z406⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,Z2248,Z2999⟩,⟨⟨Z709,Z4516,Z709,Z709⟩,⟨Z1530,Z5697,Z1530,Z1530⟩,(R Z2460 u40 40),Z3158⟩,⟨⟨(R u84 Z921 84),Z5072,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1599,Z5816,Z1599,Z1599⟩,(R u49 Z2682 49),Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3311,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1014 84),Z5145,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1648,Z5867,Z1648,Z1648⟩,Z2760⟩,⟨⟨Z298,Z3560,Z298,Z298⟩,⟨(R u84 Z1221 84),Z5316,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u104 Z2061 104),(R u104 Z2874 104)⟩,⟨⟨(R u76 Z496 76),Z3830,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u20 Z1403 20),(R Z5481 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R Z2289 u106 106),Z3042⟩,⟨⟨Z753,Z4764,Z753,Z753⟩,⟨Z1551,Z5728,Z1551,Z1551⟩,(R u113 Z2507 113),Z3205⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3327,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5211,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u34 Z1730 34),Z5889,(R u34 Z1730 34),(R u34 Z1730 34)⟩,Z2786⟩,⟨⟨Z341,Z3632,Z341,Z341⟩,⟨Z1264,Z5368,Z1264,Z1264⟩,(R u104 Z2078 104),(R u113 Z2930 113)⟩,⟨⟨(R u76 Z606 76),Z3861,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,(R u109 Z2327 109),Z3073⟩,⟨⟨Z791,Z4808,Z791,Z791⟩,⟨Z1570,Z5749,Z1570,Z1570⟩,(R u49 (R u34 Z2530 34) 49),Z3242⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3413,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1123 u85 85),Z5258,(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R u35 (R u34 Z1820 34) 35),Z2817⟩,⟨⟨Z381,Z3729,Z381,Z381⟩,⟨Z1320,Z5413,Z1320,Z1320⟩,(R u35 (R u11 Z2198 11) 35),Z2971⟩,⟨⟨(R u109 Z663 109),Z4252,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,Z5621,Z1513,Z1513⟩,(R u109 Z2419 109),Z3094⟩,⟨⟨(R u76 Z814 76),Z4879,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1587,Z5783,Z1587,Z1587⟩,(R u113 Z2614 113),Z3264⟩⟩,⟨⟨⟨Z263,Z3472,Z263,Z263⟩,⟨Z1174,Z5277,Z1174,Z1174⟩,(R u104 Z1966 104),Z2838⟩,⟨⟨(R u65 Z437 65),Z3774,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u11 Z1353 11),Z5452,(R u11 Z1353 11),(R u11 Z1353 11)⟩,Z2259,Z3012⟩,⟨⟨Z715,Z4538,Z715,Z715⟩,⟨Z1534,Z5705,Z1534,Z1534⟩,(R u104 Z2470 104),Z3176⟩,⟨⟨(R u84 Z967 84),Z5078,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1603,Z5833,Z1603,Z1603⟩,(R u113 Z2712 113),Z3281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),Z5161,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1655,Z5871,Z1655,Z1655⟩,Z2769⟩,⟨⟨Z309,Z3599,Z309,Z309⟩,⟨Z1232,Z5326,Z1232,Z1232⟩,(R u104 Z2065 104),(R u104 Z2882 104)⟩,⟨⟨(R u11 Z524 11),Z3845,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u84 Z1429 84),(R Z5489 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u109 Z2313 109),Z3046⟩,⟨⟨Z770,Z4774,Z770,Z770⟩,⟨Z1555,(R Z5734 u106 106),Z1555,Z1555⟩,(R u113 Z2512 113),Z3209⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1084 21),Z5217,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R u34 (R Z1736 u33 33) 34),Z2794⟩,⟨⟨Z347,Z3639,Z347,Z347⟩,⟨Z1286,Z5372,Z1286,Z1286⟩,(R u104 Z2082 104),(R u113 Z2939 113)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3881,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1485,Z5545,Z1485,Z1485⟩,(R u45 Z2332 45),Z3079⟩,⟨⟨(R Z799 u12 12),Z4812,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1574,Z5756,Z1574,Z1574⟩,(R u113 Z2555 113),Z3248⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3420,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1127 u85 85),Z5264,(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R u45 Z1873 45),Z2823⟩,⟨⟨Z387,Z3741,Z387,Z387⟩,⟨Z1324,Z5420,Z1324,Z1324⟩,Z2221,Z2983⟩,⟨⟨Z683,Z4326,Z683,Z683⟩,⟨Z1522,Z5653,Z1522,Z1522⟩,(R u109 Z2423 109),(R u45 Z3121 45)⟩,⟨⟨(R u76 Z820 76),Z4894,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1591,Z5803,Z1591,Z1591⟩,(R u20 Z2647 20),Z3269⟩⟩,⟨⟨⟨Z270,Z3512,Z270,Z270⟩,⟨(R Z1178 u85 85),Z5284,(R Z1178 u85 85),(R Z1178 u85 85)⟩,(R u35 Z1996 35),Z2845⟩,⟨⟨(R u65 Z452 65),Z3814,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u11 Z1360 11),Z5456,(R u11 Z1360 11),(R u11 Z1360 11)⟩,(R Z2267 u12 12),Z3023⟩,⟨⟨Z719,Z4550,Z719,Z719⟩,⟨Z1538,Z5712,Z1538,Z1538⟩,(R u104 Z2479 104),Z3189⟩,⟨⟨(R u20 Z1000 20),Z5090,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1609,(R Z5845 u106 106),Z1609,Z1609⟩,(R Z2731 u85 85),Z3286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1025 21),Z5183,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5877,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2777⟩,⟨⟨(R Z322 u3 3),Z3604,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1242,Z5352,Z1242,Z1242⟩,(R u104 Z2069 104),Z2893⟩,⟨⟨(R (R u11 (R Z533 u3 3) 11) u12 12),Z3850,(R (R u11 (R Z533 u3 3) 11) u12 12),(R (R u11 (R Z533 u3 3) 11) u12 12)⟩,⟨(R u84 Z1438 84),Z5500,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2318 109),Z3050⟩,⟨⟨Z774,Z4782,Z774,Z774⟩,⟨Z1560,Z5741,Z1560,Z1560⟩,(R u113 Z2516 113),Z3218⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,Z5221,Z1102,Z1102⟩,(R u35 Z1773 35),Z2804⟩,⟨⟨Z351,Z3645,Z351,Z351⟩,⟨Z1295,(R Z5383 u106 106),Z1295,Z1295⟩,(R u34 Z2145 34),Z2950⟩,⟨⟨(R u76 Z617 76),Z3889,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1497 u85 85),Z5580,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u109 Z2363 109),Z3083⟩,⟨⟨(R Z803 u12 12),Z4856,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1578,Z5767,Z1578,Z1578⟩,(R u49 (R u35 Z2578 35) 49),Z3255⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3427,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1144 21),Z5268,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z1920,Z2830⟩,⟨⟨Z393,Z3761,Z393,Z393⟩,⟨Z1331,Z5443,Z1331,Z1331⟩,(R (R Z2241 u75 75) u99 99),(R Z2995 u106 106)⟩,⟨⟨Z700,Z4446,Z700,Z700⟩,⟨Z1526,Z5659,Z1526,Z1526⟩,Z2454,(R u109 Z3141 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5058,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1595,Z5811,Z1595,Z1595⟩,(R u84 Z2673 84),Z3273⟩⟩,⟨⟨⟨Z287,Z3522,Z287,Z287⟩,⟨(R u20 Z1188 20),Z5304,(R u20 Z1188 20),(R u20 Z1188 20)⟩,(R u104 Z2011 104),(R Z2864 u40 40)⟩,⟨⟨(R Z480 u12 12),Z3820,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1378,Z5461,Z1378,Z1378⟩,(R u76 Z2275 76),Z3029⟩,⟨⟨Z723,Z4694,Z723,Z723⟩,⟨Z1543,Z5716,Z1543,Z1543⟩,(R u49 Z2490 49),Z3196⟩,⟨⟨(R u20 Z1006 20),Z5100,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1633,Z5856,Z1633,Z1633⟩,Z2748,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z3299,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u84 Z1011 84),(R Z5141 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1644,Z5863,Z1644,Z1644⟩,Z2757⟩,⟨⟨Z295,Z3555,Z295,Z295⟩,⟨(R u84 Z1215 84),Z5311,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u104 Z2058 104),(R u104 Z2869 104)⟩,⟨⟨(R Z485 u12 12),Z3825,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1390 u75 75),Z5469,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u76 Z2286 76),Z3034⟩,⟨⟨(R u11 Z741 11),Z4720,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1548,Z5724,Z1548,Z1548⟩,(R u49 Z2499 49),Z3202⟩⟩,⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨(R u21 Z1038 21),Z5199,(R u21 Z1038 21),(R u21 Z1038 21)⟩,⟨(R u34 Z1726 34),Z5886,(R u34 Z1726 34),(R u34 Z1726 34)⟩,Z2783⟩,⟨⟨Z335,Z3612,Z335,Z335⟩,⟨(R Z1260 u17 17),Z5365,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R u104 Z2074 104),(R u113 Z2921 113)⟩,⟨⟨(R u76 Z602 76),Z3856,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u21 Z1452 21),Z5505,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u109 Z2324 109),Z3058⟩,⟨⟨Z781,Z4801,Z781,Z781⟩,⟨Z1565,Z5746,Z1565,Z1565⟩,Z2522,Z3234⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3390,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1120,Z5247,Z1120,Z1120⟩,(R u35 (R (R Z1789 u3 3) u33 33) 35),Z2811⟩,⟨⟨(R Z377 u40 40),Z3725,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1317,Z5409,Z1317,Z1317⟩,(R u34 Z2156 34),Z2968⟩,⟨⟨(R u109 Z657 109),Z4210,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,Z5604,Z1506,Z1506⟩,(R u45 Z2384 45),Z3089⟩,⟨⟨(R u76 Z809 76),Z4866,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1584,Z5775,Z1584,Z1584⟩,(R u113 Z2602 113),Z3261⟩⟩,⟨⟨⟨Z256,Z3469,Z256,Z256⟩,⟨Z1165,Z5274,Z1165,Z1165⟩,(R u104 Z1954 104),Z2835⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3769,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1340,Z5449,Z1340,Z1340⟩,Z2253,Z3002⟩,⟨⟨Z711,(R Z4528 u106 106),Z711,Z711⟩,⟨Z1531,Z5698,Z1531,Z1531⟩,(R Z2461 u40 40),Z3169⟩,⟨⟨(R u84 Z922 84),Z5073,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1600,Z5828,Z1600,Z1600⟩,(R u49 (R u21 Z2688 21) 49),Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3312,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1015 84),Z5146,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1652,Z5868,Z1652,Z1652⟩,Z2762⟩,⟨⟨Z299,Z3561,Z299,Z299⟩,⟨(R u84 Z1225 84),Z5318,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u104 Z2062 104),(R u104 Z2876 104)⟩,⟨⟨(R u76 Z497 76),Z3837,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u84 Z1422 84),Z5483,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u45 Z2297 45),Z3043⟩,⟨⟨Z758,Z4765,Z758,Z758⟩,⟨Z1552,Z5729,Z1552,Z1552⟩,(R u113 Z2508 113),Z3206⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3328,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5214,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5890,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,Z2787⟩,⟨⟨Z343,Z3633,Z343,Z343⟩,⟨Z1282,Z5369,Z1282,Z1282⟩,(R u104 Z2079 104),(R u113 Z2933 113)⟩,⟨⟨(R u76 Z607 76),Z3866,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1477,Z5527,Z1477,Z1477⟩,(R u109 Z2328 109),Z3076⟩,⟨⟨Z792,Z4809,Z792,Z792⟩,⟨Z1571,Z5750,Z1571,Z1571⟩,(R u113 Z2549 113),Z3243⟩⟩,⟨⟨⟨Z194,Z3415,Z194,Z194⟩,⟨(R Z1124 u85 85),Z5259,(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R u104 Z1861 104),Z2819⟩,⟨⟨Z382,Z3730,Z382,Z382⟩,⟨Z1321,Z5414,Z1321,Z1321⟩,(R u11 Z2199 11),Z2972⟩,⟨⟨Z665,Z4270,Z665,Z665⟩,⟨Z1517,Z5643,Z1517,Z1517⟩,(R u109 Z2420 109),Z3100⟩,⟨⟨(R u76 Z815 76),(R Z4885 u106 106),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1588,Z5784,Z1588,Z1588⟩,(R u113 Z2616 113),Z3266⟩⟩,⟨⟨⟨Z267,Z3473,Z267,Z267⟩,⟨Z1175,Z5280,Z1175,Z1175⟩,Z1970,Z2839⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5453,Z1354,Z1354⟩,Z2263,Z3020⟩,⟨⟨Z716,Z4540,Z716,Z716⟩,⟨Z1535,Z5709,Z1535,Z1535⟩,(R u104 Z2472 104),Z3185⟩,⟨⟨(R u84 Z969 84),Z5079,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1604,Z5834,Z1604,Z1604⟩,(R u113 Z2713 113),Z3282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),Z5163,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1656,Z5873,Z1656,Z1656⟩,Z2773⟩,⟨⟨Z310,Z3601,Z310,Z310⟩,⟨Z1235,Z5328,Z1235,Z1235⟩,(R u104 Z2066 104),(R u104 Z2883 104)⟩,⟨⟨(R u11 Z525 11),Z3847,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u84 Z1431 84),(R Z5490 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u109 Z2314 109),Z3047⟩,⟨⟨(R Z771 u75 75),Z4775,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1556,(R Z5735 u106 106),Z1556,Z1556⟩,(R u113 Z2513 113),Z3210⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1085 21),Z5218,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u34 (R Z1737 u33 33) 34),Z2795⟩,⟨⟨Z348,Z3641,Z348,Z348⟩,⟨Z1287,Z5373,Z1287,Z1287⟩,(R u109 Z2121 109),Z2946⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z3885,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨Z1486,(R Z5567 u106 106),Z1486,Z1486⟩,(R u45 Z2333 45),Z3080⟩,⟨⟨(R Z800 u12 12),Z4834,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1575,Z5760,Z1575,Z1575⟩,(R u113 Z2557 113),Z3250⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3422,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1128,Z5265,Z1128,Z1128⟩,(R u109 Z1899 109),Z2827⟩,⟨⟨(R u104 Z388 104),Z3756,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1326,Z5426,Z1326,Z1326⟩,(R (R Z2237 u75 75) u99 99),Z2985⟩,⟨⟨Z685,Z4328,Z685,Z685⟩,⟨Z1523,Z5654,Z1523,Z1523⟩,(R u109 Z2424 109),(R u109 Z3134 109)⟩,⟨⟨(R u76 Z822 76),Z4897,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1592,Z5807,Z1592,Z1592⟩,(R u20 Z2648 20),Z3270⟩⟩,⟨⟨⟨Z272,Z3517,Z272,Z272⟩,⟨(R Z1179 u85 85),(R Z5294 u106 106),(R Z1179 u85 85),(R Z1179 u85 85)⟩,(R Z2001 u40 40),Z2849⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨Z1368,(R Z5457 u106 106),Z1368,Z1368⟩,(R Z2268 u12 12),Z3024⟩,⟨⟨Z720,Z4552,Z720,Z720⟩,⟨Z1539,Z5713,Z1539,Z1539⟩,Z2480,Z3191⟩,⟨⟨(R u20 Z1002 20),Z5091,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1610,(R Z5847 u106 106),Z1610,Z1610⟩,Z2734,Z3287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1026 21),Z5186,(R u21 Z1026 21),(R u21 Z1026 21)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5879,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2779⟩,⟨⟨(R Z323 u3 3),Z3606,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1248,Z5359,Z1248,Z1248⟩,(R u104 Z2070 104),(R u49 Z2895 49)⟩,⟨⟨(R (R u11 (R Z534 u3 3) 11) u12 12),Z3852,(R (R u11 (R Z534 u3 3) 11) u12 12),(R (R u11 (R Z534 u3 3) 11) u12 12)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5501,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u109 Z2319 109),Z3051⟩,⟨⟨(R Z775 u75 75),Z4784,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1561,Z5742,Z1561,Z1561⟩,(R u113 Z2517 113),Z3220⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3384,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1116,Z5236,Z1116,Z1116⟩,(R u35 Z1782 35),Z2807⟩,⟨⟨Z352,Z3647,Z352,Z352⟩,⟨Z1298,Z5386,Z1298,Z1298⟩,(R u34 Z2150 34),Z2958⟩,⟨⟨Z618,Z3890,Z618,Z618⟩,⟨(R Z1498 u85 85),Z5582,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u109 Z2364 109),Z3084⟩,⟨⟨(R u76 Z804 76),Z4857,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1579,(R Z5768 u106 106),Z1579,Z1579⟩,(R u49 Z2586 49),Z3256⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3428,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1145 21),Z5269,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z1924,Z2831⟩,⟨⟨(R u104 Z394 104),Z3762,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1332,Z5444,Z1332,Z1332⟩,Z2242,(R Z2996 u106 106)⟩,⟨⟨Z702,Z4474,Z702,Z702⟩,⟨Z1527,Z5661,Z1527,Z1527⟩,(R Z2456 u40 40),(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5062,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1596,Z5812,Z1596,Z1596⟩,(R u84 Z2674 84),Z3274⟩⟩,⟨⟨⟨Z288,Z3524,Z288,Z288⟩,⟨(R u20 Z1201 20),Z5306,(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u104 Z2012 104),(R Z2865 u40 40)⟩,⟨⟨(R Z481 u12 12),Z3821,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1380,Z5462,Z1380,Z1380⟩,Z2276,Z3030⟩,⟨⟨Z724,Z4696,Z724,Z724⟩,⟨Z1544,Z5717,Z1544,Z1544⟩,(R u49 Z2491 49),Z3197⟩,⟨⟨(R u84 Z1007 84),Z5101,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1635,Z5858,Z1635,Z1635⟩,Z2749,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530008 ok530008)
