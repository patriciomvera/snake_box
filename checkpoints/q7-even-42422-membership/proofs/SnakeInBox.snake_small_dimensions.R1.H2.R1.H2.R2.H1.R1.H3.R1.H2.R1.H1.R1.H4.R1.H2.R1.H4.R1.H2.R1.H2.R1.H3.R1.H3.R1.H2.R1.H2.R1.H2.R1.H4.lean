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
private def s530008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 1342130966160048138) (lf 7600842279266732589100) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 130305886871693) (lf 9445818464107210014896)) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 9150593962542034059310) (lf 1482805) (lf 1482805)) (lf 136904298930391) (lf 9372058511608756486326)) (node (node (lf 10182981059645083369476) (lf 1080977173353726030) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064504365) (lf 9150666030031676768320) (lf 33539064504365) (lf 33539064504365)) (lf 1153045214564909216) (lf 115457138711704186097745982)) (node (node (lf 105014166282383) (lf 9150666003643397701648) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911309487) (lf 1146892) (lf 105015911309487) (lf 105015911309487)) (lf 68727060930605) (lf 3293443))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 9298023798844391161900) (lf 846773498580074636) (lf 846773498580074636)) (lf 130855776895118) (lf 16577880275)) (node (node (lf 113809185431687) (lf 837765199141748782) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460757) (lf 8264979114614571089974) (lf 134702859460757) (lf 134702859460757)) (lf 1827027) (lf 141303956283609)) (node (node (lf 14563942549) (lf 7084324422609508073488) (lf 14563942549) (lf 14563942549)) (node (lf 106115557187765) (lf 1135020369217814606) (lf 106115557187765) (lf 106115557187765)) (lf 1892547) (lf 70927023841401)) (node (node (lf 10625756950164884652048) (lf 927851484870721564) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 70922862567457) (lf 139104127393965) (lf 3195157))) (node (node (node (lf 13490004103) (lf 3342701) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731410598) (lf 9298239971626505338924) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12396716473472877428752) (lf 112434676557187076642734132)) (node (node (lf 7600842271574514024582) (lf 963870386754863158) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287311026) (lf 7527136375461634375738) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14832738461) (lf 2072701)) (node (node (lf 10671579275) (lf 900822189719633936) (lf 10671579275) (lf 10671579275)) (node (lf 9298010295745849426076) (lf 1117024662405972080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16443547813) (lf 70926621089889)) (node (node (lf 15100813457) (lf 8855256897381701435422) (lf 15100813457) (lf 15100813457)) (lf 9445602264933327044768) (lf 132507192090831) (lf 3162411))) (node (node (node (lf 80999653353768227677749252) (lf 3162487) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 927851486078681134) (lf 32439284441139) (lf 32439284441139)) (lf 135804250415315) (lf 113039213253971785714155574)) (node (node (lf 792721505079378056) (lf 112163609403468) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4228358203) (lf 1080973874617516096) (lf 4228358203) (lf 4228358203)) (lf 6510338081) (lf 139104664527069)) (node (node (lf 103914654638221) (lf 1117002668415320080) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705567) (lf 9371909873022863589454) (lf 69823216705567) (lf 69823216705567)) (lf 16712081641) (lf 141303956119745)) (node (node (lf 1908903) (lf 8855355976573503766558) (lf 1908903) (lf 1908903)) (lf 15571026121) (lf 9372026984762366017710) (lf 3326269)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 9371729710346070769708) (lf 7315267629) (lf 7315267629)) (lf 129756131049612) (lf 1153054011597586608)) (node (node (lf 25840603766799) (lf 878297594512916496) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299797) (lf 9298239972726016966702) (lf 64325524299797) (lf 64325524299797)) (lf 16711885015) (lf 70926621139033)) (node (node (lf 12147990677) (lf 1144046257687216240) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311925) (lf 927853686846767180) (lf 68723839311925) (lf 68723839311925)) (lf 942181) (lf 141304358887615)) (node (node (lf 855771900802187406) (lf 6420178592157042720796) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 105015642808479) (lf 1458226) (lf 105015642808479) (lf 105015642808479)) (lf 110016824881924623630434348) (lf 3178765))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 109962706190380) (lf 7449600047) (lf 7449600047)) (lf 7583948877) (lf 2007157)) (node (node (lf 96217938911371) (lf 927848737299611694) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1008916279908368438) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 141303956185305)) (node (node (lf 14564139169) (lf 8855211853688846254096) (lf 14564139169) (lf 14564139169)) (node (lf 103916399665309) (lf 136352864600148) (lf 103916399665309) (lf 103916399665309)) (lf 1925283) (lf 70927023808625)) (node (node (lf 10805829789) (lf 8855446047466539712540) (lf 10805829789) (lf 10805829789)) (lf 141300197744829) (lf 9298240007368015970476) (lf 3326229))) (node (node (node (lf 1646729) (lf 3260783) (lf 1646729) (lf 1646729)) (node (lf 11879702701) (lf 7527109347266800336942) (lf 11879702701) (lf 11879702701)) (lf 1089988771729391762) (lf 1135043461982863540)) (node (node (lf 2214731791) (lf 109963646361658) (lf 2214731791) (lf 2214731791)) (node (lf 8120705081) (lf 927851486883987514) (lf 8120705081) (lf 8120705081)) (lf 6510338079) (lf 68727329366077)) (node (node (lf 1286173) (lf 900825488254566416) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 9150512914241415659596) (lf 35738356244527) (lf 35738356244527)) (lf 909415) (lf 116061638510497148122693696)) (node (node (lf 1368227) (lf 900825489194090526) (lf 1368227) (lf 1368227)) (lf 5704884229) (lf 132507192058031) (lf 3309867))) (node (node (node (lf 81000834017453136196747268) (lf 3277175) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11289920815357227335731) (lf 1117002670428586030) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 135254427492562) (lf 140204444672231)) (node (node (lf 3422724115) (lf 117661167542358) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559963) (lf 8265060184905422045248) (lf 105016045559963) (lf 105016045559963)) (lf 70925010280481) (lf 9445872513900345131228)) (node (node (lf 121508719730837) (lf 8265060158517142978576) (lf 121508719730837) (lf 121508719730837)) (node (lf 69823216607263) (lf 9371954909019137376334) (lf 69823216607263) (lf 69823216607263)) (lf 1925227) (lf 9482770506747171569856)) (node (node (lf 1908913) (lf 8855364983772758523934) (lf 1908913) (lf 1908913)) (lf 127557845983368) (lf 9372022478413690945710) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 59927477723149) (lf 900825490133614636) (lf 59927477723149) (lf 59927477723149)) (lf 909391) (lf 7986896947)) (node (node (lf 9961593097067841052682) (lf 1080971122617221136) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702859460787) (lf 9372080992216517935150) (lf 134702859460787) (lf 134702859460787)) (lf 16711885001) (lf 141303956300021)) (node (node (lf 5838921759) (lf 7600761199080276983824) (lf 5838921759) (lf 5838921759)) (node (lf 68723570810909) (lf 1080976074177642572) (lf 68723570810909) (lf 68723570810909)) (lf 1594336947366314084) (lf 140204310388959)) (node (node (lf 999903581619609742) (lf 7084324429206577840156) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9371810785588751548574) (lf 1933420) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 139104127639725) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3260771) (lf 10000375941) (lf 10000375941)) (node (lf 105015240155279) (lf 1135017068803883052) (lf 105015240155279) (lf 105015240155279)) (lf 7583948817) (lf 68727597867093)) (node (node (lf 113810124955783) (lf 1080959579020197934) (lf 113810124955783) (lf 113810124955783)) (node (lf 7986470967) (lf 8855364996966898057270) (lf 7986470967) (lf 7986470967)) (lf 2056347) (lf 9445854497302006923448)) (node (node (lf 118759605043336) (lf 8264925050528321617936) (lf 118759605043336) (lf 118759605043336)) (node (lf 139101174472885) (lf 1080981571735781462) (lf 139101174472885) (lf 139101174472885)) (lf 1876069) (lf 70927023743041)) (node (node (lf 12953329823) (lf 8855211861385427648542) (lf 12953329823) (lf 12953329823)) (lf 141300197744801) (lf 69826572574799) (lf 3277079))) (node (node (node (lf 122891) (lf 3375473) (lf 122891) (lf 122891)) (node (lf 12953460909) (lf 900825490267832366) (lf 12953460909) (lf 12953460909)) (lf 7852433429) (lf 2023543)) (node (node (lf 97316511015053) (lf 918841539252813888) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 8265069188806141919290) (lf 16711622839) (lf 16711622839)) (lf 15101321375) (lf 139105067245805)) (node (node (lf 33537319477261) (lf 8855301925681393827856) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738356211743) (lf 8855446073854818779212) (lf 35738356211743) (lf 35738356211743)) (lf 16577847527) (lf 141304359002337)) (node (node (lf 8412526040113556504708) (lf 918844285750181918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 178127595274244) (lf 140203773485263) (lf 3195187))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619602099) (lf 8265069182209072152622) (lf 102816619602099) (lf 102816619602099)) (lf 66526426882133) (lf 136905775308983)) (node (node (lf 14161191059) (lf 136352865214584) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 8265069192104676802624) (lf 105015911276699) (lf 105015911276699)) (lf 123710025179297) (lf 9335178535360133824700)) (node (node (lf 1302559) (lf 9371864802941729341456) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608856825886) (lf 9372062995410194464846) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1007723) (lf 3162371)) (node (node (lf 8560118009300832780424) (lf 9298167906335885885470) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 13758980235) (lf 8657969263) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 7896071249239915102252) (lf 103915460010125) (lf 103915460010125)) (lf 131405532717199) (lf 16846332147)) (node (node (lf 87420906365067) (lf 927848736225869854) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859493557) (lf 963880283500363828) (lf 134702859493557) (lf 134702859493557)) (lf 1810643) (lf 141303956299993)) (node (node (lf 152837888065566) (lf 7526983229984559317008) (lf 152837888065566) (lf 152837888065566)) (node (lf 95509714830349899919687708) (lf 113263120121934) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1876163) (lf 9445881521099733975230)) (node (node (lf 53328528793629) (lf 900825489059872796) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 2097280) (lf 1581121) (lf 1581121)) (lf 139104396091565) (lf 3260687))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 131404458746023) (lf 8265069181109560524844) (lf 131404458746023) (lf 131404458746023)) (lf 7584096273) (lf 112434676557187077582389332)) (node (node (lf 7600770206283894702214) (lf 109964250480692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642841255) (lf 9150666024534118629430) (lf 105015642841255) (lf 105015642841255)) (lf 15101305037) (lf 16980598971)) (node (node (lf 10671595675) (lf 9371729694952907980816) (lf 10671595675) (lf 10671595675)) (node (lf 7084401006900703232156) (lf 1080987069293920352) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15906709733) (lf 70926889590849)) (node (node (lf 10805813393) (lf 8855220868584682405918) (lf 10805813393) (lf 10805813393)) (lf 7121298999747529801888) (lf 110621361578709332567638062) (lf 3522847))) (node (node (node (lf 10403045515) (lf 3228021) (lf 10403045515) (lf 10403045515)) (node (lf 16174817457) (lf 9150449847353957941294) (lf 16174817457) (lf 16174817457)) (lf 729175) (lf 69826975031351)) (node (node (lf 97317584773261) (lf 1080971125838446656) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711688377) (lf 918844288031883328) (lf 16711688377) (lf 16711688377)) (lf 14966972575) (lf 141304224719037)) (node (node (lf 103914386186389) (lf 927851484065415184) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823350956063) (lf 9372026965513663807564) (lf 69823350956063) (lf 69823350956063)) (lf 15638257865) (lf 141304358772929)) (node (node (lf 466983) (lf 1080973872335814686) (lf 466983) (lf 466983)) (lf 21878194254) (lf 140203773452463) (lf 3326259))) (node (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273753084066) (lf 9371873826633658515502) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1549291054346977364) (lf 9372063017957968363702)) (node (node (lf 1220629) (lf 1080976073842098252) (lf 1220629) (lf 1220629)) (node (lf 1126004373065261210) (lf 8855446067257749012544) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1153045214564942040) (lf 70927023792191)) (node (node (lf 34636831121423) (lf 8855446040869469945872) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115691405487) (lf 9298240000213807661152) (lf 106115691405487) (lf 106115691405487)) (lf 16040943819) (lf 3227907)) (node (node (lf 3959808011) (lf 9372026940224896368670) (lf 3959808011) (lf 3959808011)) (lf 893005) (lf 141303419363565) (lf 3260741))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 1342130966965354506) (lf 8264925065921484406828) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 130306960629901) (lf 1085498367919587504)) (node (node (lf 7527046286980775231620) (lf 3178881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538661834773) (lf 9298167915131978907694) (lf 33538661834773) (lf 33538661834773)) (lf 15101272279) (lf 2039929)) (node (node (lf 83418980840616371454885892) (lf 1117005970372755534) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 9298239982621621616704) (lf 33539064504349) (lf 33539064504349)) (lf 1153045214430691488) (lf 141304358985919)) (node (node (lf 122606352326799) (lf 9298239956233342550032) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551866551) (lf 1163278) (lf 140200551866551) (lf 140200551866551)) (lf 110016824881924623630630988) (lf 3318163))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 1062952877965025444) (lf 9371810775139363586092) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1071978770998050958) (lf 16577880243)) (node (node (lf 96217938927759) (lf 878307492130979886) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 8855301946572114755638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827019) (lf 141303956283577)) (node (node (lf 14563844233) (lf 900814493138124816) (lf 14563844233) (lf 14563844233)) (node (lf 106115557187757) (lf 1144027568472571982) (lf 106115557187757) (lf 106115557187757)) (lf 1892515) (lf 70927023841393)) (node (node (lf 10625756967207516225564) (lf 963880281889751068) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 96718788228421268288241712) (lf 9298240007368016167116) (lf 3227925))) (node (node (node (lf 13490004101) (lf 3162479) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176731410574) (lf 9372026947921477763116) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1513271053890732048) (lf 139104933028069)) (node (node (lf 1187857) (lf 1008906383028650038) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 8265006138411358617658) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1135030266232406172) (lf 70926889558125)) (node (node (lf 12550660251) (lf 7600896307069098344464) (lf 12550660251) (lf 12550660251)) (node (lf 9298023808193998979228) (lf 1144046260170244208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1892455) (lf 70926621089857)) (node (node (lf 15101075617) (lf 9297978755151535980574) (lf 15101075617) (lf 15101075617)) (lf 9445602263833815416992) (lf 132507192090799) (lf 3195179))) (node (node (node (lf 81000833945388945089052676) (lf 3211639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 63225610018867) (lf 109962840408110) (lf 63225610018867) (lf 63225610018867)) (lf 135804653084887) (lf 113039213249465437307715638)) (node (node (lf 792721505079361672) (lf 113263120769102) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4094124083) (lf 1135017070146060352) (lf 4094124083) (lf 4094124083)) (lf 6510321697) (lf 139104664527037)) (node (node (lf 121508719763613) (lf 1144024266179592208) (lf 121508719763613) (lf 121508719763613)) (node (lf 34638307647519) (lf 8855446074954330406990) (lf 34638307647519) (lf 34638307647519)) (lf 16175145161) (lf 141303419248833)) (node (node (lf 1908901) (lf 927828390294700062) (lf 1908901) (lf 1908901)) (lf 14497161352) (lf 8855513644349823500462) (lf 3162431)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 4094009357) (lf 7084360466799689891884) (lf 4094009357) (lf 4094009357)) (lf 1062970472097464460) (lf 1990771)) (node (node (lf 43432789811215) (lf 1008895936393117712) (lf 43432789811215) (lf 43432789811215)) (node (lf 101716973740181) (lf 9372026949020989390894) (lf 101716973740181) (lf 101716973740181)) (lf 136904298930377) (lf 70926621122649)) (node (node (lf 810733704834072708) (lf 1144046259834699888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311901) (lf 112163608494156) (lf 68723839311901) (lf 68723839311901)) (lf 876647) (lf 140204578889967)) (node (node (lf 999887088878043278) (lf 7084261378811794538524) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 140200551833775) (lf 1540156) (lf 140200551833775) (lf 140200551833775)) (lf 110016824868412175078228012) (lf 3195149))) (node (node (node (lf 106501) (lf 3162467) (lf 106501) (lf 106501)) (node (lf 7449468943) (lf 963880282963492908) (lf 7449468943) (lf 7449468943)) (lf 5302231057) (lf 66528306159701)) (node (node (lf 113810124955787) (lf 963877534318641198) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228309043) (lf 1144024268729729078) (lf 4228309043) (lf 4228309043)) (lf 2056403) (lf 9445854497302812360920)) (node (node (lf 101165808386184) (lf 9150359758868735950864) (lf 101165808386184) (lf 101165808386184)) (node (lf 139100906021037) (lf 138551887888468) (lf 139100906021037) (lf 139100906021037)) (lf 1990851) (lf 70927023808609)) (node (node (lf 106113677910173) (lf 6715389548831227346974) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744825) (lf 9298226494919463764140) (lf 3162391))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 12953460911) (lf 7600896323561772761134) (lf 12953460911) (lf 12953460911)) (lf 7852466261) (lf 1117027414004498612)) (node (node (lf 2214731789) (lf 963877535123947578) (lf 2214731789) (lf 2214731789)) (node (lf 12416639157) (lf 963880283903017018) (lf 12416639157) (lf 12416639157)) (lf 15101321431) (lf 114852675792886373586534460)) (node (node (lf 15944730714125) (lf 7527136352371890192400) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 9298086866831360507980) (lf 35738356244511) (lf 35738356244511)) (lf 974951) (lf 116061638510494949099438144)) (node (node (lf 1466531) (lf 7527136360068471586846) (lf 1466531) (lf 1466531)) (lf 178127595274316) (lf 140203907735759) (lf 3326251))) (node (node (node (lf 81000834017453136398098436) (lf 3309943) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11289920813158069854226) (lf 8265060175009817395246) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 135254830153943) (lf 140204444672215)) (node (node (lf 417811) (lf 123158725419104) (lf 417811) (lf 417811)) (node (lf 138001528627387) (lf 8855355995265201438784) (lf 138001528627387) (lf 138001528627387)) (lf 8657838113) (lf 9445872513900345131196)) (node (node (lf 121508719730829) (lf 8855355968876922372112) (lf 121508719730829) (lf 121508719730829)) (node (lf 96111964126363120197550110) (lf 9150666037728258162766) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7449976939) (lf 9482770506746634698944)) (node (node (lf 1515657) (lf 9298086841542593069086) (lf 1515657) (lf 1515657)) (lf 12175328513094859710474) (lf 1974385) (lf 3326271)))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 7527136367765052981292) (lf 103915728511117) (lf 103915728511117)) (lf 647183) (lf 8255332403)) (node (node (lf 9961593105863934074890) (lf 878307490923020316) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 99517816152213) (lf 9150449850652492824628) (lf 99517816152213) (lf 99517816152213)) (lf 1117015867454570696) (lf 136905775554793)) (node (node (lf 152835740385298) (lf 6420178585559972954128) (lf 152835740385298) (lf 152835740385298)) (node (lf 68723570745373) (lf 1117004871196672076) (lf 68723570745373) (lf 68723570745373)) (lf 1892581) (lf 140204310388927)) (node (node (lf 999903581552459918) (lf 7084333436405832597532) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371810785588751483038) (lf 1949806) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 139104396091621) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (node (lf 131404458762415) (lf 7600977387255553949740) (lf 131404458762415) (lf 131404458762415)) (lf 7584096333) (lf 68727597867061)) (node (node (lf 113811198697607) (lf 1080971124630487086) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015777091763) (lf 9371873831031705026614) (lf 105015777091763) (lf 105015777091763)) (lf 9224371956932425629850) (lf 9445854496202495295672)) (node (node (lf 118759605141640) (lf 8855220860888101011472) (lf 118759605141640) (lf 118759605141640)) (node (lf 139101174472877) (lf 1117010368754810966) (lf 139101174472877) (lf 139101174472877)) (lf 7852630117) (lf 70927023611969)) (node (node (lf 15100813471) (lf 7084333437505344225310) (lf 15100813471) (lf 15100813471)) (lf 106115557105825) (lf 110621361578709332567834702) (lf 3293463))) (node (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 7600923345159537033262) (lf 11879686289) (lf 11879686289)) (lf 102762974726248130400632852) (lf 69827109511283)) (node (node (lf 88520417992841) (lf 963877535526600768) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526453) (lf 8855364999165921312826) (lf 12953526453) (lf 12953526453)) (lf 14967038159) (lf 139105067245757)) (node (node (lf 33537050976269) (lf 9298023783451228373008) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823350956087) (lf 9150593979034708475980) (lf 69823350956087) (lf 69823350956087)) (lf 16040911015) (lf 141304358969537)) (node (node (lf 12282355879) (lf 927851485004939294) (lf 12282355879) (lf 12282355879)) (lf 1459221260487196676) (lf 140203773485231) (lf 3227955))) (node (node (node (lf 112709673787525) (lf 3539321) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617462112403) (lf 8855364992568851546158) (lf 100617462112403) (lf 100617462112403)) (lf 66526963769431) (lf 140204310421687)) (node (node (lf 12013756563) (lf 138551888470140) (lf 12013756563) (lf 12013756563)) (node (lf 138001528610995) (lf 8855365002464456196160) (lf 138001528610995) (lf 138001528610995)) (lf 141302345474265) (lf 9445872510601273245884)) (node (node (lf 2214846479) (lf 8265069165716397735952) (lf 2214846479) (lf 2214846479)) (node (lf 96114251527134608588390430) (lf 9372081009808703979598) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16040960235) (lf 3187075)) (node (node (lf 3959808045) (lf 9371954882630858309662) (lf 3959808045) (lf 3959808045)) (lf 15772278987) (lf 8657969261) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 8265006130714777223212) (lf 130304812884133) (lf 130304812884133)) (lf 131406606491791) (lf 16443662547)) (node (node (lf 113809185431691) (lf 1008913529518686238) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702591025301) (lf 8265069185507607035956) (lf 134702591025301) (lf 134702591025301)) (lf 1810635) (lf 136905775456473)) (node (node (lf 1252047979033116690) (lf 8264852992934283558928) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 95509714830349899919622172) (lf 1008919579651211342) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1876131) (lf 9445881521099197104318)) (node (node (lf 35736342749201) (lf 7527136358968959959068) (lf 35736342749201) (lf 35736342749201)) (lf 35738356260897) (lf 132507057627309) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 8855364991469339918380) (lf 131403384938639) (lf 131403384938639)) (lf 1513271053890732108) (lf 112434676557187077582389300)) (node (node (lf 7600842263877932630150) (lf 837769597188259894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802505322675) (lf 9298239977124063477814) (lf 135802505322675) (lf 135802505322675)) (lf 16980386013) (lf 17114816755)) (node (node (lf 10537361555) (lf 6863008529720864587792) (lf 10537361555) (lf 10537361555)) (node (lf 9298023808194401697964) (lf 1117015866312949856) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16443580645) (lf 70926889525345)) (node (node (lf 15100813469) (lf 6862999530218191224862) (lf 15100813469) (lf 15100813469)) (lf 9445602264933595545776) (lf 110621361578709332299202606) (lf 3178785))) (node (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 9298023799943902789678) (lf 16174686353) (lf 16174686353)) (lf 7986683991) (lf 113039213253971786519593046)) (node (node (lf 720655664502898824) (lf 1116999922857476160) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2039993) (lf 927851487286640704) (lf 2039993) (lf 2039993)) (lf 17114587295) (lf 141304224653533)) (node (node (lf 103914386186381) (lf 109960827142160) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148511) (lf 9298276018015710412876) (lf 34638576148511) (lf 34638576148511)) (lf 16175145189) (lf 141304224686305)) (node (node (lf 1450151) (lf 1117002669354844190) (lf 1450151) (lf 1450151)) (lf 21878325326) (lf 131407143362735) (lf 3178813))) (node (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 1135002771931168814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1549304248486510676) (lf 9372063017957968232630)) (node (node (lf 46732801187861) (lf 1008919577168183374) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486450842) (lf 9150593972437638709312) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1013431976714764448) (lf 70927023726655)) (node (node (lf 4228112399) (lf 9150593946049359642640) (lf 4228112399) (lf 4228112399)) (node (lf 106115691372719) (lf 9372026976508780085344) (lf 106115691372719) (lf 106115691372719)) (lf 1941613) (lf 3252619)) (node (node (lf 7181131823) (lf 6862972516317008347180) (lf 7181131823) (lf 7181131823)) (lf 630797) (lf 132507192107185) (lf 3293509))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 1342130966965370890) (lf 8855220876281263800364) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 129757137707210) (lf 1153054011731837104)) (node (node (lf 7527046286980976582788) (lf 3211649) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325524299827) (lf 9371954891426951331886) (lf 64325524299827) (lf 64325524299827)) (lf 136903762043081) (lf 70926621139061)) (node (node (lf 10537312403) (lf 1144027568137027662) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860085) (lf 9372026958916594040896) (lf 68723570860085) (lf 68723570860085)) (lf 843877) (lf 141304358953199)) (node (node (lf 105014032031887) (lf 9372026932528314974224) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911243935) (lf 1212436) (lf 105015911243935) (lf 105015911243935)) (lf 110016824881924623630630956) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 918844286689706028) (lf 1433647) (lf 1433647)) (lf 130856783569038) (lf 16846315699)) (node (node (lf 113810124972175) (lf 918829992434565166) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 927851486615552054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056415) (lf 136905641238745)) (node (node (lf 14564139157) (lf 7527046280379342618640) (lf 14564139157) (lf 14564139157)) (node (lf 106115557187741) (lf 117661166649428) (lf 106115557187741) (lf 106115557187741)) (lf 1990891) (lf 70927023841377)) (node (node (lf 10625756967207516225552) (lf 1008916278163537948) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115691421881) (lf 9298240007368016167084) (lf 3277077))) (node (node (node (lf 1187977) (lf 3211631) (lf 1187977) (lf 1187977)) (node (lf 1071961176664227982) (lf 8264961095818015064110) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1513271053890715664) (lf 1135043461982863588)) (node (node (lf 18143082831885) (lf 1116992774085738550) (lf 18143082831885) (lf 18143082831885)) (node (lf 1107989974287311014) (lf 8855301948771138011194) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6510338135) (lf 70926889558077)) (node (node (lf 12550627475) (lf 8264979093723850162192) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 8265069198701746569292) (lf 1564735) (lf 1564735)) (lf 860263) (lf 70926620958785)) (node (node (lf 8265006124671624773776) (lf 900822190659158046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1663171) (lf 140203907735783) (lf 3244331))) (node (node (node (lf 81000834017446539126980612) (lf 3228023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 63225878470707) (lf 963880283097710638) (lf 63225878470707) (lf 63225878470707)) (lf 122060287959250) (lf 140204444672243)) (node (node (lf 1204243) (lf 113263121031246) (lf 1204243) (lf 1204243)) (node (lf 4228341811) (lf 1144024269400817728) (lf 4228341811) (lf 4228341811)) (lf 8657838169) (lf 139104664395965)) (node (node (lf 103914386137229) (lf 7600977371862391160848) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216672815) (lf 9150593980134220103758) (lf 69823216672815) (lf 69823216672815)) (lf 16712016073) (lf 9482770506747171700960)) (node (node (lf 1515697) (lf 7896134291938117009438) (lf 1515697) (lf 1515697)) (lf 15570903176) (lf 9372026984762365821102) (lf 3211583)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 7084369473998944649260) (lf 7315365933) (lf 7315365933)) (lf 129757137707148) (lf 7986913395)) (node (node (lf 43433863667727) (lf 1008913528579162128) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025331) (lf 9298276001523035996206) (lf 134702591025331) (lf 134702591025331)) (lf 15101272265) (lf 113643749955258445145505848)) (node (node (lf 5838725139) (lf 900805697044971536) (lf 5838725139) (lf 5838725139)) (node (lf 33538661785629) (lf 963882483865796684) (lf 33538661785629) (lf 33538661785629)) (lf 942183) (lf 140204578889919)) (node (node (lf 999903581619609754) (lf 7526983236581629083676) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 140200551768223) (lf 1556542) (lf 140200551768223) (lf 140200551768223)) (lf 110016824881924623227781164) (lf 3260685))) (node (node (node (lf 172037) (lf 3195235) (lf 172037) (lf 172037)) (node (lf 61027123585039) (lf 1008916279237279788) (lf 61027123585039) (lf 61027123585039)) (lf 7584096335) (lf 68727329415253)) (node (node (lf 113811198697611) (lf 1008901984982138926) (lf 113811198697611) (lf 113811198697611)) (node (lf 65425170161715) (lf 8855355989767643299894) (lf 65425170161715) (lf 65425170161715)) (lf 2056395) (lf 9445854497302812360888)) (node (node (lf 118757994430600) (lf 6862972500923845558288) (lf 118757994430600) (lf 118757994430600)) (node (lf 139100906021021) (lf 139651399532628) (lf 139100906021021) (lf 139100906021021)) (lf 1990819) (lf 70927023808577)) (node (node (lf 123705863954589) (lf 7084324430306089467934) (lf 123705863954589) (lf 123705863954589)) (lf 106115691323553) (lf 9298240007367613317292) (lf 3211543))) (node (node (node (lf 1006739467) (lf 3309935) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 8855274920576303972398) (lf 11879702673) (lf 11879702673)) (lf 5973385237) (lf 1135041812513980596)) (node (node (lf 79724190736521) (lf 109964049014848) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 1008916280176803898) (lf 12953526455) (lf 12953526455)) (lf 15101321423) (lf 141304224768237)) (node (node (lf 18143888187405) (lf 7600923328666862616592) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 1080976068271833164) (lf 69823350956091) (lf 69823350956091)) (lf 16040927463) (lf 116061638501487749844697152)) (node (node (lf 12148121765) (lf 8265006123018195828766) (lf 12148121765) (lf 12148121765)) (lf 178126521466884) (lf 140203907735727) (lf 3359023))) (node (node (node (lf 86321394720907) (lf 3342711) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357093109778) (lf 8855355985369596788782) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 135254830145746) (lf 140204444672183)) (node (node (lf 10403094675) (lf 123158725681248) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9298077853035035983936) (lf 103916399648923) (lf 103916399648923)) (lf 106390194929471084095537184) (lf 9445872513900345000124)) (node (node (lf 8117288054694580748428) (lf 9150503874056812068880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96114251527134608856891438) (lf 9298239990318203011150) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 893035) (lf 9482770504547611443392)) (node (node (lf 1908921) (lf 8855446048566051340318) (lf 1908921) (lf 1908921)) (lf 13893214411) (lf 70926084202605) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 7600923344060025405484) (lf 130304812916909) (lf 130304812916909)) (lf 7449731087) (lf 7718199347)) (node (node (lf 9961593105864873607183) (lf 878307491057238046) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 134702322573477) (lf 918844287226576948) (lf 134702322573477) (lf 134702322573477)) (lf 104576584825608356753915930) (lf 136905775554777)) (node (node (lf 152837887868946) (lf 7084261372214724771856) (lf 152837887868946) (lf 152837887868946)) (node (lf 95507501207548606221221916) (lf 1135019269706186828) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1925349) (lf 140203773386943)) (node (node (lf 1318945) (lf 9371729701549977747484) (lf 1318945) (lf 1318945)) (node (lf 9371810785588483047582) (lf 1998964) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 132507057823949) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 131403519221903) (lf 8265060173910305767468) (lf 131403519221903) (lf 131403519221903)) (lf 6510190609) (lf 66528305913909)) (node (node (lf 113811198828687) (lf 1144009973803499566) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669491) (lf 8855446061760190873654) (lf 135802102669491) (lf 135802102669491)) (lf 6510321749) (lf 8523833459)) (node (node (lf 2080612379) (lf 9150368766067990708240) (lf 2080612379) (lf 2080612379)) (node (lf 139101174472861) (lf 1135024767264325718) (lf 139101174472861) (lf 139101174472861)) (lf 893029) (lf 70926889590897)) (node (node (lf 106113677910161) (lf 900815593589293086) (lf 106113677910161) (lf 106113677910161)) (lf 141300197728433) (lf 110621361578709332567834670) (lf 3326231))) (node (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 8265006131814288850990) (lf 16174686381) (lf 16174686381)) (lf 1761367) (lf 66528440377431)) (node (node (lf 97317584773263) (lf 1008911880586788928) (lf 97317584773263) (lf 97317584773263)) (node (lf 1515701) (lf 8855446063959214129210) (lf 1515701) (lf 1515701)) (lf 17114587351) (lf 139105067180221)) (node (node (lf 88521223397517) (lf 9371810759746200797200) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356146207) (lf 9150666036628746534988) (lf 35738356146207) (lf 35738356146207)) (lf 16577781927) (lf 141304358904033)) (node (node (lf 11745419399) (lf 963880282023968798) (lf 11745419399) (lf 11745419399)) (lf 6912925775) (lf 131407411798191) (lf 3277107))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619585683) (lf 9150512897748741242926) (lf 102816619585683) (lf 102816619585683)) (lf 66526963769429) (lf 140204310192311)) (node (node (lf 14161436819) (lf 139651400097918) (lf 14161436819) (lf 14161436819)) (node (lf 855787295844221082) (lf 9150512907644345892928) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709890961569) (lf 2089087)) (node (node (lf 4228128799) (lf 8855364976076177129488) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 9150593984532266614870) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16846266603) (lf 3195139)) (node (node (lf 3154485259) (lf 9150666011339979096094) (lf 3154485259) (lf 3154485259)) (lf 13893197963) (lf 111225898279995991999184944) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 8855301941074556616748) (lf 130303739076749) (lf 130303739076749)) (lf 130856783569098) (lf 16443662515)) (node (node (lf 87420906365063) (lf 864785697394393132) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996881045) (lf 8855446060660679245876) (lf 103915996881045) (lf 103915996881045)) (lf 2056413) (lf 136905775325369)) (node (node (lf 10805747849) (lf 6420241635954756255760) (lf 10805747849) (lf 10805747849)) (node (lf 95509714816837451367415836) (lf 1080977173689270350) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1925351) (lf 9445881518900173848766)) (node (node (lf 35736342732817) (lf 9371810766343270563868) (lf 35736342732817) (lf 35736342732817)) (lf 70922862583869) (lf 139104127590605) (lf 3326223))) (node (node (node (lf 91268995678343) (lf 3260781) (lf 91268995678343) (lf 91268995678343)) (node (lf 131404458745999) (lf 8855446056262632734764) (lf 131404458745999) (lf 131404458745999)) (lf 1513262256589733904) (lf 112434528969722038816768052)) (node (node (lf 7600842271574581174410) (lf 109963377926198) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135801968418983) (lf 9372026953419035902006) (lf 135801968418983) (lf 135801968418983)) (lf 15101304989) (lf 17114816699)) (node (node (lf 12550643867) (lf 8855256889685120040976) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808194401697948) (lf 1135030264822464608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16443613413) (lf 70926889525313)) (node (node (lf 123708011454621) (lf 7527091324072197799966) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595545760) (lf 110621361574202983892762670) (lf 3244321))) (node (node (node (lf 42333143965709) (lf 3309941) (lf 42333143965709) (lf 42333143965709)) (node (lf 8855301943827497320592) (lf 9371810776238875213870) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 712787) (lf 113039213253971786519593014)) (node (node (lf 792713258540826760) (lf 1135014321366990912) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1531963) (lf 963880284305670208) (lf 1531963) (lf 1531963)) (lf 9371954918370892693662) (lf 141304224653501)) (node (node (lf 88521223348365) (lf 963880281084444688) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216705591) (lf 9372062994310682837068) (lf 69823216705591) (lf 69823216705591)) (lf 16712016101) (lf 141304224555201)) (node (node (lf 1515687) (lf 1135017067864358942) (lf 1515687) (lf 1515687)) (lf 21878325334) (lf 140203773255855) (lf 3195197))) (node (node (node (lf 7526974222789667537028) (lf 3359103) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929061900174174208146) (lf 8265105211006091182126) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1549304248956297302) (lf 9150697582724241866934)) (node (node (lf 10182836931262867980292) (lf 1008919579315667022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9445746397716005191840) (lf 69826975227967)) (node (node (lf 86441664369572614550798350) (lf 9298167898639304491024) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140200686117039) (lf 9372063014101892137072) (lf 140200686117039) (lf 140200686117039)) (lf 68727060930667) (lf 3260675)) (node (node (lf 1342104577880981514) (lf 7084333445201925619756) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 7315496973) (lf 141303419363505) (lf 3342661))))) (node (node (node (node (node (lf 141838208024580) (lf 3293511) (lf 141838208024580) (lf 141838208024580)) (node (lf 1417261) (lf 9297942734051098345516) (lf 1417261) (lf 1417261)) (lf 120960038027404) (lf 1153054011731804336)) (node (node (lf 1171471) (lf 783715955024183312) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 9150666020136072118318) (lf 64324987412501) (lf 64324987412501)) (lf 14564384969) (lf 66528440393817)) (node (node (lf 12147925139) (lf 1080987066810892384) (lf 12147925139) (lf 12147925139)) (node (lf 35738221977629) (lf 9298276011418640646208) (lf 35738221977629) (lf 35738221977629)) (lf 876645) (lf 141304358953151)) (node (node (lf 122608365592719) (lf 9372062961325334003728) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866543) (lf 1310752) (lf 140200551866543) (lf 140200551866543)) (lf 110016382146554406048989228) (lf 3350935))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 4228243471) (lf 927851485944463404) (lf 4228243471) (lf 4228243471)) (lf 6510207053) (lf 16309182643)) (node (node (lf 113811198713999) (lf 927837191689322542) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 963880283634581558) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1826971) (lf 136905641107641)) (node (node (lf 14563942537) (lf 8264916043329066860560) (lf 14563942537) (lf 14563942537)) (node (lf 139101174472891) (lf 131954818023508) (lf 139101174472891) (lf 139101174472891)) (lf 1925315) (lf 70927023841345)) (node (node (lf 10625756967207516209168) (lf 9371864809538799108124) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 106115691421857) (lf 8855504637150434525356) (lf 3293461))) (node (node (node (lf 13490069641) (lf 3244399) (lf 13490069641) (lf 13490069641)) (node (lf 7583703087) (lf 7084387489496965791790) (lf 7583703087) (lf 7583703087)) (lf 16309215443) (lf 9298276040563618513076)) (node (node (lf 1140973581) (lf 878307492936286266) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974220161190) (lf 9298023806540972556346) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 8523620447) (lf 70926889492541)) (node (node (lf 6862900449933387776138) (lf 8855274904083629555728) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 8855365009061525962828) (lf 35738356244535) (lf 35738356244535)) (lf 7986864231) (lf 70926084087873)) (node (node (lf 1351843) (lf 8855274911780210950174) (lf 1351843) (lf 1351843)) (lf 1728707) (lf 132507192058063) (lf 3260715))) (node (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11289668611578937106450) (lf 1008916279371497518) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 1108007568621101266) (lf 136905775538359)) (node (node (lf 172051) (lf 13423370324) (lf 172051) (lf 172051)) (node (lf 105016045559987) (lf 7600977398250670227520) (lf 105016045559987) (lf 105016045559987)) (lf 6510288929) (lf 139104127525053)) (node (node (lf 121506572181645) (lf 918813494458548240) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823216672799) (lf 9298167932724164952142) (lf 69823216672799) (lf 69823216672799)) (lf 9150666052579048063176) (lf 9482770506747171700928)) (node (node (lf 1450121) (lf 8265069173412979130398) (lf 1450121) (lf 1450121)) (lf 127557845983368) (lf 9372026984762097385646) (lf 3244351)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 8855274919476792344620) (lf 7315234829) (lf 7315234829)) (lf 1695823) (lf 7852679219)) (node (node (lf 9961448981879765196810) (lf 1080953530431176720) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103915996995733) (lf 9372062977818008420398) (lf 103915996995733) (lf 103915996995733)) (lf 16711950553) (lf 113643749955257345633878072)) (node (node (lf 5838921747) (lf 7526974222785304559632) (lf 5838921747) (lf 5838921747)) (node (lf 68723570810925) (lf 1008918480139583564) (lf 68723570810925) (lf 68723570810925)) (lf 942187) (lf 140204578824383)) (node (node (lf 8191210140627843104910) (lf 9371657643955939688476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9371810785588751548590) (lf 1769560) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 132507057873101) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 1080973873275338796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510206993) (lf 64329148440629)) (node (node (lf 96217938911367) (lf 1008913530592428078) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986405427) (lf 8265069186607118663734) (lf 7986405427) (lf 7986405427)) (lf 1663131) (lf 9445854497302812229816)) (node (node (lf 118759605141652) (lf 7084333429808762830864) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115557138605) (lf 1008923977697722454) (lf 106115557138605) (lf 106115557138605)) (lf 8929278100447367282850) (lf 70927023743073)) (node (node (lf 10805829777) (lf 7527046288075924013086) (lf 10805829777) (lf 10805829777)) (lf 141300197744817) (lf 1957999) (lf 3227927))) (node (node (node (lf 106507) (lf 3342703) (lf 106507) (lf 106507)) (node (lf 16174686383) (lf 9297996778346138517550) (lf 16174686383) (lf 16174686383)) (lf 64327403610133) (lf 1135043461982748852)) (node (node (lf 88520417992845) (lf 109964250579008) (lf 88520417992845) (lf 88520417992845)) (node (lf 1515703) (lf 1080973874214862906) (lf 1515703) (lf 1515703)) (lf 17114603743) (lf 141304224768189)) (node (node (lf 33537319477269) (lf 8265006115321614434320) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738356211759) (lf 8855401037858544992332) (lf 35738356211759) (lf 35738356211759)) (lf 16577798375) (lf 141304359002353)) (node (node (lf 12148056197) (lf 8855301933377975222302) (lf 12148056197) (lf 12148056197)) (lf 178127595208708) (lf 132507191861423) (lf 3162419))) (node (node (node (lf 112709673787531) (lf 3424633) (lf 112709673787531) (lf 112709673787531)) (node (lf 11289920815357227327506) (lf 9371864819434403758126) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 1777753) (lf 136905775440055)) (node (node (lf 12013707411) (lf 131954818703472) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 9371864829330008408128) (lf 138001394393267) (lf 138001394393267)) (lf 141302345490649) (lf 9445872513899808129212)) (node (node (lf 8117414155484147122316) (lf 9298077826646756917264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96114251527134608856891422) (lf 9372026966613175435342) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 909419) (lf 9482761497348356702400)) (node (node (lf 1908873) (lf 9150593953745941037086) (lf 1908873) (lf 1908873)) (lf 15772262603) (lf 7584211053) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 864785692092792876) (lf 130304007577741) (lf 130304007577741)) (lf 7449731087) (lf 16577896691)) (node (node (lf 9961593105864873598986) (lf 109964250300446) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702322573461) (lf 927851486481334324) (lf 134702322573461) (lf 134702322573461)) (lf 1827037) (lf 136905775554745)) (node (node (lf 152837888065554) (lf 900806796556615696) (lf 152837888065554) (lf 152837888065554)) (node (lf 95509714830349899919687724) (lf 1144026468960944204) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1990885) (lf 9445881521099734106302)) (node (node (lf 35736342749213) (lf 7527109337371195686940) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371806279240076607646) (lf 2015350) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139104396091597) (lf 3244303))) (node (node (node (lf 738671712145571973) (lf 3178861) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 105015105872015) (lf 8855355984270085161004) (lf 105015105872015) (lf 105015105872015)) (lf 7583932433) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 109963243708468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505339063) (lf 9371954895824997842998) (lf 135802505339063) (lf 135802505339063)) (lf 6510321693) (lf 17114833147)) (node (node (lf 3959660571) (lf 9297942718657935556624) (lf 3959660571) (lf 3959660571)) (node (lf 139100905906333) (lf 1144031966519083094) (lf 139100905906333) (lf 139100905906333)) (lf 958565) (lf 70926889590881)) (node (node (lf 123708011454623) (lf 7600842271570151194654) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728417) (lf 110620845065368920025317422) (lf 3359007))) (node (node (node (lf 13624254603) (lf 3195253) (lf 13624254603) (lf 13624254603)) (node (lf 12953460881) (lf 8855301942174068244526) (lf 12953460881) (lf 12953460881)) (lf 7986683991) (lf 69827109511255)) (node (node (lf 88520417976457) (lf 1008913531800387648) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581241) (lf 9372026955618059157562) (lf 1581241) (lf 1581241)) (lf 17114587343) (lf 141304224719085)) (node (node (lf 86322065875085) (lf 918844284810657808) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956079) (lf 9298239989218691383372) (lf 69823350956079) (lf 69823350956079)) (lf 8121098345) (lf 141304358904001)) (node (node (lf 12282290311) (lf 1008916278297755678) (lf 12282290311) (lf 12282290311)) (lf 179227241136206) (lf 140203773452495) (lf 3309875))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 9298086850338686091310) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12691900407449987498068) (lf 9372063017957968363734)) (node (node (lf 945853788618653843) (lf 1080976071694614604) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1126004373065261234) (lf 9371873836529263165504) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 141302345441441) (lf 70927023792239)) (node (node (lf 6375612447) (lf 9150512881256066826256) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405495) (lf 9150666047623862812768) (lf 106115691405495) (lf 106115691405495)) (lf 16846282987) (lf 3219847)) (node (node (lf 3959791627) (lf 9298239963929923944478) (lf 3959791627) (lf 3959791627)) (lf 1679437) (lf 132507192107241) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 130304812884109) (lf 9150449846254446313516) (lf 130304812884109) (lf 130304812884109)) (lf 122059683872910) (lf 16846348531)) (node (node (lf 96216999387271) (lf 878307491996762156) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460773) (lf 900822192269770806) (lf 134702859460773) (lf 134702859460773)) (lf 1810587) (lf 141303956283625)) (node (node (lf 12416458901) (lf 6862963493724590800912) (lf 12416458901) (lf 12416458901)) (node (lf 95509714830349899516968988) (lf 1117005970708299854) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1990887) (lf 2105473)) (node (node (lf 10625612834976808796176) (lf 918844285615964188) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 70922862583841) (lf 130307497500845) (lf 3178773))) (node (node (node (lf 9731907719) (lf 3309933) (lf 9731907719) (lf 9731907719)) (node (lf 855780697969049742) (lf 9298167914032467279916) (lf 855780697969049742) (lf 855780697969049742)) (lf 1513271052682756112) (lf 112434676543674628493180980)) (node (node (lf 7600842271574581174406) (lf 109964250497078) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855785096552530086) (lf 900825491073138746) (lf 855785096552530086) (lf 855785096552530086)) (lf 16980353229) (lf 9372081034555501134010)) (node (node (lf 10671579283) (lf 7084387473004291375120) (lf 10671579283) (lf 10671579283)) (node (lf 9298023808194401632412) (lf 1144037464077221984) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15906676901) (lf 70926889394241)) (node (node (lf 12953329809) (lf 8264961087021922041886) (lf 12953329809) (lf 12953329809)) (lf 9445602264933595480224) (lf 140203907735787) (lf 3326241))) (node (node (node (lf 42334217707533) (lf 3342709) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 918844286823923758) (lf 1466419) (lf 1466419)) (lf 974935) (lf 113038991888536552793096246)) (node (node (lf 792721505079378060) (lf 1144021520621748288) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34638710399027) (lf 1008916280579457088) (lf 34638710399027) (lf 34638710399027)) (lf 1843297) (lf 141304224522429)) (node (node (lf 103914654638229) (lf 1080973871396290576) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823216705583) (lf 8855401038958056620110) (lf 69823216705583) (lf 69823216705583)) (lf 15638241481) (lf 141303956250849)) (node (node (lf 1368201) (lf 1144024267119116318) (lf 1368201) (lf 1368201)) (lf 179227241136206) (lf 9372026984762366017742) (lf 3244349))) (node (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273685835922) (lf 8855446057362144362542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 123709622509769) (lf 9372063017957162926262)) (node (node (lf 10182981046450943836164) (lf 1080977171206242382) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (lf 1153045214564941984) (lf 115457138711704186634616894)) (node (node (lf 88521357615247) (lf 9371954874934276915216) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200686117023) (lf 9372081028500401651824) (lf 140200686117023) (lf 140200686117023)) (lf 68727060930637) (lf 3285391)) (node (node (lf 1342130966965370924) (lf 7527055302971760164908) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 7315496973) (lf 1153054011731837160) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p530008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a62d685150b512fd6006801b00f502be13882be815302bc0548024933b0aa41558cc3039519fe28e85250ced19ee33d851f0cfd265629a83ff1945264e20783d883970aac1588b89172e072c5fa498f893a125c38d85510e311d4e16c87530775262630e864686ab264c4c4899506aa263a4c4c35706b226224c9c99d13260da44c54cf3857609e2111c1e303d2088a5bec2cf026124ce3968b7d0e662dda396c7450e5a2dea046c171017a2e0c6798933011a25d2679c08b011229ca678c083170133be18b87cf10ea1f6a676c45f022d33ae103831499d3141c027820299cf09441e14ce584ae0f0a5fccbf90b4503d607980f50965338e0e5861d0a5d338640c847c99bf024c3bbc7950eee1f0c1004cdd840e161a66dc5eb088933663fa8cd790ee206a1d4c3a917191c263848b92998b1a043f9485990ce21623cec7870f391dfe662863c8bbf1dfc3cc43ef87de0fb42ef4cb1996209ba66acb811706014c03d4cd388aa045a668c1750225333e2ef8b92987330e43e74ccd8f0e1f2a665c53d0dc60a843234383899e323a077c61d052e03bc0e58bab070609f2664cb8d17122e2c16f82f71175191625f86448dab1a4430b82a10db2191a357c1cb171102fe30782e5017e32ac3d7415782ae2e0213bc2a905620abc5c6827717111aae35581ed0d5d0bae17586d51951331e0e58baa817302e45c14cc58ff2212c42d4cc381de2e2262ec26718631a0441b477383961874618460588fa31743d545ff8c0a07a42ff46818ee61f3a311c6230d01217e3ec863b0f0e217a660c7f50eee206c23d4cbf90ea1fca65ec8670fa532ee17181fc997305945c04cb790961fa265ac001196715b41068202907b1dfc41e4cb19956080a657cc2510c532b63bf87c699571f4c43387c49953187c2ba86be994f188c17747af845231123bdc77b0f5e044a0afc15f170d2f060e58bc0994b0b8c1014ca3841e161a650c84b0fa9327e2b6820f04051ece5c482bb04ed1e0e3d9826b0f061f5a64ec2a10db21922147c1cb01de188c147827a9937185c3488678993308ac2db4c9782e6044a177c0ef03960a3c13e82ed05de12ca64ac17b0225324e089880d192321d43d540cf819e2e0a647c4b909f132363638c8b841a162a644c44b0a6e0f2a5ffc60d17fd321e2a484110be22fba642c5ef0ad616ca05fc00317b102f605e8013017d1e3e410878e990705d408a4c818ada000410085870f831f0443a883698ff0fbc1f685e898fb31040484c7b89ca31e62f9843a98ef15242b585ef0b6d31d65c885750a5d30a6614811690d71ecc410886a8ed71dac5cc476d8eda2e6261bcc37100531ce02980cf02ba01f2638cbeb07b531be43a87fe9027212c4094c6d97d610f2078c0f101da12ca5e1c1cb178531ae22a82a907b231a608b8c6797c61ec234ac695171d31963e188770f59318e0498c61901a1e4e43a879298bf11ec3ff8c5d90ea2062384c7091719316e40385110f0620ca62ccb8b051e2e2262bc54907b5315602a8157028d0f9e2b183e698a71e5c628c8671005219643285bc989f024c2dc879b8f3620844264c4d82e20452625c623171131262c38583040e1b041a14c0585c6301260ec1cb01de3072622c0011889311e16e8204988b15bc102468185761a02621c11318831e5c61fc8670f5d1ed63c387b4987b1a045cb4c058006301261dc0d904aa01ea61cc87510a921964328c3790ce211a61ac7d71842045a602c60f180930ce140826a986303bc14782e704f9304e2a88c12985f15b42884c2d8eee20b42884c2b8a860f6a614c26f184f1eb4612c8770fa1308e610811284ef03bc0e5828f05ce09da610c7830f65307e5cb85510e261a0429285e8983b188c13f4c1b8f12306643a87c0982f305c3e44be985c62fa260bc093182b1e0c3cd4c138e2617a2608c0eb05060402607c20b00c930361138c0a974b039c5d24c0b80a2025a604c2df04d1301e0738459022d3016142826c98071f0c600c8770f292ffe343865e97fb05ec0474bfb89ca1a2423b4bf98a4a19125fbc8770f852fd6311827a97e7142434cc2e304d90ec61d88b86884b1a645cb44218842128c2124bf18ae617e42d247858f0e1e12090c15302a22e140908b8697df0f6c21d8beb97d61ffa5f6c25b01b92fae43a880c95eb2fac57a8b650e862bc257ac7410e8e2bd25f5cb6b16c61d145794be98416080a5f0cbe117252f9e3318be590d22f8e4258804872b0e545c64be18ae617e42f24bdf8c8a2e5227bc4f7170d00fe126803e813f256421c8b1a807f00fc04f80dc97bb1dac245876697b704845c24bcb81d62f2a5ecc2ab04dd2f5e1ed8bd58f862f4e43b880097a3031c0494bcf851a0a540f84bcd873a1b1418b4bcb85562f26172826e978f00ac5d983ff178b1ff403487918f0e1e425e1c0ef00492f06311852e977f185c29e852e977b113407f4bbb889a0f425dcc28301f92ede2b785108dbb2e4436e8b8a976b152c20983da976700ac1ff8535079d2ec6282850b0b152ebe284850f0b152eb615482af1712072c30e8bab852e03bc13d4ba98a6e112c1fd83ca974f15bc11482e1041607fa5d2c45902292e8e2b585ef17352e86142828917122e140e580ef006200925cfc56f045216f2035c22905c207fa033c067000201aa5cec17901292e6e29a83f90b05) (q (ReplayFast.packedGroup 6 0x2e1a1d3cb8b170e0e9c5c64325864a2e2a3abc75717311d8e3b18b988ebb1d745cc437d86fa2e320e2c1c5170d1dbe3b78b988e0b2e645c98705172d1b7e5cc86df17151b6e5c886db173113de5cc84f7171d0ede5cc8b87076e2e2a348cb99172e1a445ca46d797322e4436b8b948d432e645c786a117291aa65cc86a9171d1c1e5c68b990e0e2e5a212cb99084a2e3a2fccb99172617e45c843b197320ec45c643a997320ea45c546dd8dba2e62060c0c11705118e5cb8463171d1c465c98711172d1c565c987151719061e5c68187170513c65c784f1170d060e5c38183170513be5cc84ef171d102602d857b081111a6328846f08d11bce38f862905fe15ec37946ef8e3e15ec17f86ee8de315ec17f86290de1101e02d84068147028c5c1409d813a2e0a0dac1b5170d06be0d78b86837f06fc5c341c183822e1a070c195010e0382071c05b032a038a06fc19500b6021c06f40db810e016c0ca80da81bb021c02d80dc97db021c02d8bec807f016c01f40d7970e035c5c040d3970e034c5c1407980f22e0204cc099170501be0378b808137026c5c14bdd97322f745c7439187222e321cbc39717190be617f834505f10bf61a2825f05f90bd612f834505fe0bd20b7c0f900b60bfc0b745d78bae2e4a2e5c5cb1725171e2e38b9288332e4c20c8b8288372e4c20d8b828bbb17745c940b5816a2e0a2e7c5cf1725176e2ed8b92883f021c20f4423810e16bc21140b181622e0a20ec5af083902960528b82814302845c140ab81562e0a053c0a7170502ce0598b82817702ec5c1427f84fe2e2213cc27917110e4e1c98b8c97c32e645f08b908bc317845c945e58bca2e4a2f4c5e91725179e2f38b92817b02f45c1467b8cf62e5a33ac675172d199e3338b968cdb19b45cb46738ce62e5a337c66f172d0b06328825f068a0b02683cd07172d0b0e328825f05850b1e1a2865104be0b1a138c27117110dde1bb8b8c856f2e5c15b8b8c857b2e5c15e8b8887130e245c6438187022e321c5c38b17190dee1bd8b8c8ecf1d9c5cc40cd970603345c04181971a2e1c0c08b82847b2e345c9823d170500ee01d8b82807300e45c142c5868a1944162413388de065409942bf868a097c15f42a384be0bfc07c82a28257065407c812a825f065423780f9025d04c607c846f02610a9e12f82ff0c5203e4153422180b60bfc110403781f2016c01b43af97320ebc5c643ad970e0eb45c643b397160ecc5c34235972608d45c140d5970e03545c14233971a08cc5c940d9970e03645c040d1970203445c143b597320ed45c54231971a08c45c147698ed22e62323c647172919363268b948c9f193c5ca46498c922e525f8cb9917262fc45c8433f867e2e2a19ec33d17150cee19d8b8a8b4b16945c845ab8b562e422c8c591172116662cc8b908b4316845c8459b8b362e4203ac0751701084e5c582131701086e5c5821b172108565c882151715085e5c88217170108665c58219170108765c0821d1721087e10f8b9085272e241498b84852f2e245c2829717290a465c58b9505222e225e7cb95179e2e22145cb8505162e22152c25f0c520bfc152432986522e2a150cb9517160a845c2429d97160a745c2432f865e2e2a084c109170909ce1398b88820f041c5c2411f970a047c5c341a983522e1a0ddc1bb170d04a65c78129170d05765c38b8502ba2e02067cb87019e2e020dcc1b9170d05865c58b8102c22e1a0afcb8b02be2e125edcb8717b62e3a1f0c46f07c10fa623783e88927124c5c7454f8a9e2e5a2a8cb930aa22e5a2aac555172d154e2a98b928c2f2e5430b8b969897312c5cb4713972e2e343898b928d2b2e5434a8b9685db2e2c1768b8885772e5c5c682bb17110b9e5c58b8905ce2e3262ccc591709330e6618b8484eb09d45c445e38bc62e4a2d1c5a3172116a62d48b908b4f169c5c8458f8b1e2e422cac5951721100e5c084031721167e2cf8b908b3b16745c8440b80b615ec205440d80b615ec206407380e62e02200cb9108022e02202c57b08091c7638f85af0ca20d1438e4421810e16bc210403d810e00f21f1c46f07c504860908b8e9a6b151c37e8b9e9a672e9465fc3d10f5732fc3d54d3181ce3342697c0e7192d34b622f83de857305c408d42b385720acc0f84d2b8016002410181ff00a2089405bc0b717050ad615a82bd03e134a607482870f5234540814d2790ea1e7a3d4c0e90c1e0a1c13547878f0e1ea2692c281050e09ea691c3d11a4334644c94d1f87a234641eb47658eca2e6268ec3d11a370f6c68ccc6f0fe5345e3c388089a2b1a043cf4d1385c607fa179cb8905e62e32688c0e701fe045c687cc910f3d09ee13d8b889a1b039c685c173022934262a38c849a0f0ad45c44c7987f231e2682c55b0a722c742f98b909a0716543044d0181ce117c6414c77882231da64dcc9b172d0d0e1a18b8a991b15b464641cb8552072a67fc8750ee119e633c8b9699fb10b42138b108cef19dc5cb467d8cfa2e5a67dc54b07b533e62b681fe84fb09f45c44ca38a92328a67bc051000d33d63088510870b0e145c64ca3882e0f6a1bcc37917190d061a08b8a8e1b2e5c3868b8c82cb039c0034083804e00b404181651709313e2af85630b4d0c2e028822b0ade313a02ec30b00ba087e5c5821f170116b62ac85630bc1037e06f81e701b5) (ReplayFast.packedGroup 6 0x1dd400345e58bca001a2f3c87110dd17965e987748a3b179c28e85e48aff28745098a210afe16a2238c471142d2e461888342971b02944d64b8b90660f3c5c4c8210ff52e1650f8a191446195c2a8899d8c2e19da38fca1f142e2884318853d0b4a14945ef42b5972e0ad45c442b3971a0acc5c44345933a2e12057c345015d0bfe5cb8b8d19e62e220cac71f05fe065467245ad8b5a2e4a33fc67f172d263e38f8345131d2e0e5ca8bf917212e066278b908af71c7c0ca82ff19cd020e5c580831701088e2bd82ff04452df638f8d0280bb01745c840a981522e0a4c4cb9513122e22237cbf5170103e623780f916f91d4e17f83450ea531fe5c48ce317292f065c48bc1172d03c60788b8497332e5464d8b9884ef2e2c13b8b8485df2e145c582ef171131ce5c28b971712329c5c54c5597122e146638b948f672e2c5c28b8d0f662e5a147cb8517122e5c1478b8a8ee72e145c58b89172a1dcc5c643ef87de2e4a175cb8d17222e2c1758b9698932e5c6548b9081df2e245c28b9501de2e321c1c71f08de0e0a07ac0f5171130ee237871f191d19163228b948c472e5c5c686231711307e5c28b8b173232745ca4c1d970a2e2c5ca8ccb17211b565c58b95172e2e1436a8b9884bf0d1417f825f1991304e63f8b9297872e1462a8b8087cf11bc1f34bab971a307c5c94b8f970a2e2460e8b96970f2e145e18b888eab2e1c61d8b808ea32e1c5c28b8118e62e0a38ccb8d172e304c5c9465198922e2a281c46f032a1c7c28141b383662e1a0d6c1ad170d13fe38f819509fd13e6237871f09f113f638f819508de13f2280c19508de1c7c28044fb8e3e19441a28718831b06541a2818c832711bc0ca84fa810f0d14043819283170654043818a832306541a28087032113d65c784f5170d13ce5c784f317311c6e3aa8b988e2f1d445cc45af8e3e16bc1a286510e2d1c3e38f85af068a1c6a0c2cb8d030a2e0a0bfcb8702fe2e0a381cb990e062e32385cb930e162e5a359cb930e1e2e3202ac0551701016602c8b8280af015c5c042f1971a0bc45c442e9971a0ba45c545cd8b9a2e4a2ecc5d917250e361c68b8c870f0e1c5c640ad815a2e0a230cb8f08c22e5a335c66b172d11b6328846c890312045c7448389062e3a23fc47f171d119e328846f08cd1196237846488d711bc328846a871f0e3c5c6462988de18a438f86b28d5b1c7c32886290d591ac638f865108de1ac23afc75f173119c63388b968cd319a45cb46ab88de18a4328871f0d5512262448b8e8ccb19945cb448b89162e3a242c485171d1d6e5c48b8517562e5230cc6191729186e30d8b948d3b2e3c34e8b9685372e1414d8b9485332e2c14c8b94851b2e541468b888d472e543518b988d2f2e5c34b8b948d4f2e543538b8e853f2e5414f8b8a852b2e2414a8b94806b00d45c2403380662e02120c3450b5e090211fc345010e08fa303c71f0b5e181a121c5af068a021c1214155970e05545c0415782ae2e120accb8502b22e2a0b3cb8502ce2e020b1cb8b02c62e1a0b5cb8b02d62e020b4cb8502d22e2a0adcb8b02b62e02036c06d17011d3e3ad8b988ddb1d3c5cc46cf97161b3c5cc46cd97321b345c846e78e3e18a417f86ec8da72e2c3698b948da32e543688b908dc32e443708b94865b0cb45c546d997162e6436c8b948dcb2e543728b8a8dc72e2c3738b90866f0cdc5c5464b97162e443718b9486570cac5c54085810a2e02040c081170101ee03d8b8080ff01fc5c040f381e62e22076c0ed17090ce619c8b8a831f192c5ca410b82162e120c4c195010e0d140c7416d832a021c1a2818880b703e402d819502d912362468b8e891f123c5c7449189222e3a243c487171d04965c28125171d04160828b84825b03e40ca846f025908ee5c9823b170508e65c6823917251a6e5c7869b172d1a7e5cc869f17291a965c786a517291a4e5ca8693172d04765c2811d170d049e5c38127171d00be0178b8082472e140918b8e977f2e445ca8bbf172d18863108b968c3f187c5cb46258c4a2e22313c627171118765ca861d171117162e28b928bef2e4c2fb8b908b2f165c5c846018e3e16bc2bd86008bff1c7c2bd85af0bfd182638f857b0c11190e3218b948b27164c5c8453b8a762e522a0c541172914f65ca853d172114e629c8b908a7f14fc5c8407d80fa2e0265ccb8519722e2a03bc07717012e865d08b8080e301c45c04031970a00c45c040539706014c5c0454d8a9a2e4a2e4c5c9172517f65c985fd173117ee5c985fb17211c263848b988b87170c5c945c18b822e4a2dfc5bf172509161a280870b5e091217dc25f05fe0bea17bc25f05fe0d1417b4237971a08dc5c14bad970a2eb45ca40f784be03e407b46038af616bc30146e98e3e15ec31486e88dd71c7c17f86290af61baa2eac5d51725174e2e98b928ba317445c945798af22e4a2bac575172115de2bb8b928ae72e4c2b98b9087871c7c17f819507850cce1998b8a86470c8c5c543c18e3e06541a283c08ec31d845cc433186622e2a190c32117150dfe1bf8b8c87771c7c1a282ff077506ae0d58b86836306c45c341b7836e2e1a1d5cb8d07562e621d2cb8b074a2e323acc75917310c9e1938b8a877306541a282ff07710ef638f8195068a0bfc1de43bf8e3e0d1417f8195077d0cd619a8b8a8387070c5c341bd837a))) (q (ReplayFast.packedGroup 6 0x15bc5f4c04f17d134e60e381f09a6f1f1465e826e98eb076c0f282be8e1b0084078861f18e90bae38682ea9a071b042c14cff81860324679c05300fd339e678807b07ee030c21e4ce58dba2fc266bc0c3018e0584237421b842a086c0f84cc78ada286a662c4b90325328635c82f69727087c03d489f8fea227c21f44a18c1e0a1436284a08f9f00c45c945bb884a0b8c3e745b98b72142c2dd4c9d80622e1a0b2c02d02c9326e0728cc3005a001a450ca0d114130060bd80eb05ca0144113826f012e30043e8429d853a08640e84c4f82e62f6a5fac0c917b52fb610b821d03e12f4e0ab816701e212cc3108448972732e410f8cf0972317c42758442971b05d45ed4b85829203fa511c287189634923f8c42507e21fc433e4a1f843e16a23f8c2ab18951fbe3f887ee943b335c3d04a1b80a2089c102477f88a200b429b877f07a1286643387f6942f0a1c50ac451005a14dc0808a1387a228462bf87a4941b1af417e40ab89b202ac0a08188941710f44d6c89f0fe9264644f88389243175c1fd889d913a1fd244fc877101d227643b880f087521f6601809690f732e403e48798c961932438c2dd10bf15bc1158204906b001c414ccff0fe52096155828e9047175c02680c70fea300404847f998321fca3e7c6830d2a183c14286c50a6e217c13645d787f6175a3e5c2590c0d1ee62f585b68f6f089416e820703fd1e9e26683ed097203c23bec7d7020220843d3471f8efa001a376c00704de32843be46cb8a6e114401687a9198a0f422ebc02b079d15fe42587f889db058402244c9843e16aa262c53d0b4512d60e682a4894318ec42a82e310ea1f3c1344471808e0fa2235c87f10f90fc621287070cf509ce1d8839483af15bc11482e5040906e622c83d8831715cc2ba870e82fb0124673413b80d2306c1004135894211aa082c2010f961fb4420899481f7333410040f790ea20ac28840db80b202e2042c6e90ae502062898515199d01de0a1808680e3175c2e8852e808b02040058084807f20d42884037806e284c01f8a11193632742468bdb0922287450d8a170ac610d4490825b08a20fe429e80450c0e1b5c03b4045807e011450a80371422326c5ed8a1708a2284c3dc8c9d143a12442e58b84808b00fc01b8a13084e10ac50d81c1124100fe022803f1435011601b8a13113a227c2738427086a10cc2758a1512422874508804504b6124407180e1171a285c4c880710136041422883f90dae14f403bcbdf0a4a16aa01fca11006e15fc02483e7091900de01b8bf5143500de4148d03006e1ee46728045143e00fc27580db00ee26440cc89ad014a28542168a11143a158c12d8a1701ee041c5058b910c6a165c3768603170903de09580fb05aa282a03bc4c100ee04ec02d810481b700dc672804501b6038403b825b132228740cc842d135a285409f84d9031500fe50f8829006e1ee450c8ce5035e2f6c4d68111141a03dc1f6813502f600fa0a5c509079d00fe22f841f007e0aea09ac4df143e03dc6278ce51726033a07bc8290f72286467281af135a044450681b9132204d425b8bdb0252131401b801b002a28542168a11143a096c2b18a1710e203ec2768a0b104609cc43f87b701ee03040be81d3057d03de2098a14807f128425380f6806f1ee450c8cf3143e11c401b8cc7143500de6728045113a227c0eb8a15085a287412d803700ee01bc0398991004a00fc5ed819901c202744d6403f99ca00dc03b899103ae285450b80fb14160b5420980450256033a01bcce503ae28542168a1d04b633cc50f8d370ac621c450b84b50f7228642628045113a227c5f680e3025206bc0dc8bdb09da26b44c8811101f6052c4118825141a282c43f887b0f6e21e40be803709920fc4012803f172a1044382855118251326672804504b6038c0dc899117b6054c2648a168b1f12fc20544c9880e102422884bf0d96288201bc1cf006d075e50b84b509be33cc50f8ce501860fdc44e889f081e0fb40eb8a23014a029c04d89ad13fa009c2038409092e130425f899114421c7c0cc81350e6e18c42f5858f17a617e42648bbe9447011406d8bed189d075e1f68cf3143e1ee450c8ce5008a227444f806f00e6009404d841f09ae288c32b867b03ae00f269bc4df19e61ee4249409b8142026c0124cf399e6340e2488a10971b01140cc80e1171933ce5088ce5008a339e2b283e8972328845c8899099cb24845fa8a1b0872284450e8ce38092332e2b183e49727287c1f68a1b199610742e58a2317261cac20584bf0ed1332e50f83ed1436125c26b840b1446165c395876899930fb42034bf59052331a30dc61b17e9331e2468a1080270024009807a9953147c5ef4ca7830202da64ec433091a286a64dca13191e28742198437143624842bf81c097232e445054c8f80920f9a3dcc7b9105328441f1c3e103de0f8a3dcc487142113262648547009e08a42b7806502fa1e243dc88750fe2210c41485b30dee13b2627ca1b143a10cc509843912420fb4508804707c6287450d8433142628442488bdb143e285c22887410ede12fc20286d68ff71fec2c68821107d2df62ad8b7c97f311445ed4bf58c3212ca5e9c41d0b8d2e5e25f8404972b00ec1624b938b2e17e43928a208aff2874509857f085212ec50a8a11099a064c24648718c12165c39b8a2090df) (q (ReplayFast.packedGroup 6 0x10402380b69bd3039c6264dd185d20f8c6e84cb18ada013c1728cb08a5b14b40124de783d20f926b6c01d003e01646b64de582a2032c0334de18a9603ac6f04de3900221dc3ba804f000d30be2738478905721d44158c2e85d3103c17480e90a963786157845f18d331a41ed4ddf8f62045a174c40f05d2377629a8ddc996b32d41e74ddd8c22152c6edc3db100220b643b882d185d0ba61f1840f05d237661718dd78c22152c07582af0fb209ba6cfc56b0bda367a42fc05110bd370e30e8c5505522f6c22f81730231198634486f70cc12ee60748bb89b7f03a40168cf69b23184422f82af0cc52d56357827b04fe0a0416e831c8c4f0f1c31348f9819e01f2312c3e30c491956402884b0f621ffc43a879f0d5e039c603865501f9200e37d8b9e8cab0aa4140827a8c4b189430e8dbf0d42195414886d90c9119566df86a10c4a15242078b550caa115423f83d70ffe200c43a8867106e211c47c4b8b8d5e370a47cc549081e321437a8d9111f119563128dbf0caa2d542078b4f0ad615241ed880110ee08343e1806a96ab1a846eb4b4f85760fc232acdd91716195232cc009016d19566ec8dbf0d4236441fc85350bde15ac2a4840f16aa19542438b4e8cab195432b86590a2137666df86a10c4a375e30e8d558a7a355243cc53d10f11e163c280069bab21dc41c4dc385760bc413f482f905e14426dfc6251b1e1a5430e8dc3083a134c6df4dc38c3a1abc1e283f31b85363e2a4840f0ade363c6d04dd38062042a6e8c61d052e14f46e7c491031d349e69387fe90f7014c018887a9b9b157c1f0475180621d426e5c5e50371359e0188d6700f937260f381e907d1371e226802d182111261e384488547115c32d8be507ad073e16f82ab04cd073615181cd039e33ca5e9cd67078e2f4a5dcc14f1771371622f89929b8316cc6c7c84710ce200c1ed4d178552099c3ecc7d91a2e0f6a32ccd8f0b65189632c8d9107c6189247bc4cd083a126c27c46258cb218942a4840f0d2a23dc22a84d308fe0f5c20e87ff10060fb443a8867106e211c64286f51b8223e63b286c1174523de32c8b8b0c4a196434a8dbd0bde185c1fc88f711f2370e5c18cf49b8317bc2a483f916aa323c39b872b174632144218836991f0fe45f74b838abe153c29746599706323c31286951706185c2b1853d0cb2181c6aa46598ac619625c1c3e3090e189434a861717060fb420e8dbf89ae19dc2a78cf49b7b0fcc33f84d7083936be20e84ad0e1d2e0e3128549081e03ac1ed880110ee1f4434a853d0c2e2e0c0c7864b0502012417183e504ce153c5dbc2a90cf918965db86251b23158c301865983ce0f92312cbb70ad61524207865908aa0f5c4008877105a189232ccbb70cb22e2e1f6841d092e101232ccbb7081e17bc1fc8d9117162d3c32c80031b5d36ee1418153005203f26dcc6d70d421d9267ac04907c92ede29e86110a92103c22f80eb055e0f7c400880510ee212c3e8886904d6197c33182810d061bdc36b864e8e070b6c09846bf90ee20b45db46258a6a33d22bac5750c4a0bcc36687030d7d36de227847a90c321d44304db583da04c26d9c6e10c9932de65b8848994f033c6534db1909e33340ff4daf8bde15ac308854707f214d45c58cf5005600b4415883110ea212c41b87d51746161c135826f0d82081c187828105ba32e41a04dad89ce11f23bec77d04d536ae3088bdf0c9a1a0c140865f195e09aa6d4c6a117bd369e69d82e31a6d1f8e43a87e285d314f432582a10922193a0adc053030a056c0a3c2e9028d36962b78da09b47345407e4da18a8e17c46cfc6f70b6536762f884eb0875366e10f805105c609bc655885e89431a142504d99874e0e4a6cbc01b016d03ee07d884e9b2b0a0c34c4d1380fe01f41038d1302c1364e2b7822b04012e2e2a3856b07f214d45c58cf49b23151c2b585351a1233d46c7c847105f219c4174d8d997a1f9a45ac6d70989228611482e5114222d26c5c6830d121c241d887688f1721dc3c54d8985ca34dc6634d8782ba042a139c70904e5361625d84f89b071874357856d14360b74170829104f9360615086d9183e35fe28b864e98fb03240b98c7c8eb71abc30e875a8f0703ac08582810f06044a5cec0c9173935f65ed80c902e6310c0484d7b97b635e60648d7782e602426bac0e117b535ce32584c48f1b1f443ea88771096203c3c6843f00ca17ac10385a4858f1c242f042c1858207741634d718c96191a6b7c53d18fe14bc5ef818f038e0a8c3254d6d8c3614ba6b5c64b0b4935a637084030989359e0ab816709653106620811a82cb01440b24d6589ee1dba313c6270891358e35782f30c4a09fa6b0c0c902f23572031c14d00c5357e0bd8c0c9abb089c04a4d5b84021f042c24d598ae62efa6abc2810c99350e30b86f50df6350a452c2330bc1227e3f9884390ea210a2e8c6170cee0fec063840f1a9217442ee88a5176617cc44f48a587f6185c29e8bbf044e22943228cc89aab1b5c5ef4d53849e181a6a8c4cd1875353e4268815904220526a6c2e5198d352e1138a7e9a93185c3488d478e0a19da6a2c6170b9618246a1c6910ced35061fc85f3044e29b269ec0311a7930263078285181134fe08987998f62212c3cc8c0c9a7b1abc6618b870096089c2b680970f2a21dc3e18a1b05ba0b8462c827c9a77) (ReplayFast.packedGroup 6 0xb74140827c8fff16243f682e9018e20043ee878b009a2ecc01583fb181e37323f6c7ff1b7e14d46c387ec90430b7466382e68fdb0ba414b87ff0c3a05f45eb47eb8fda1faa3f0c7ed0fc11efe3f687be800f208400348079042201a288c84b0a211c7e425871e903f212c424477190ce1dc23d1c8670f45202e43b886e8feb21dc42b47dd90ee1fd23e6c8770fb91e8643b87a08e1b21d438643eb90ea0faa24ac82709291e0643f87cc8a2320c428847799066144224ac81f09290fae40583ea800f1e0400347718ef2001a386c771000d141e103821f009e141c100402380461c32658c20f19611df6074877c9a6700b469947d38fa61dba330c5470cc11fc615487f09b0735346c14d058abe3412264c53d0991373630e8dec9b3f151c6cf4d918a9636426acc0eb039d35262668500853b00d414e4cff819633fa6a1c6fd1a85228645086ae99af032466b4c558aa2356217fc6af05fd01ae2b7806a810700ac041425f84be1aba057c2cb015d26562b689948e5b1d0c3964b8b98963152079c0f3171535162a88d48978703b45e1427f8d5e09fa13cc6af04f109ee357827a83a3071c0e8427d8d5e09f26a0c8090f6a046a64dc2910c3a063a62ac5510576326a3ffcc5502ca18942a882e90c3a1a544998dbf0d5e16242078dc3083e1f0c6f387f3078a0fcc43a8b830ffe0f6422a86771a92351438985dd1a8131560b28dbf05d218742c4840f052e31546e782bb057a05ec28c8049007a34f2353c0e702350a3630e828d0d4e063a6e1c3f90a6a00b41e74dbf87c614f4312857305d218742c481650aa21a545e0880592661dd61e2841e82cb1624174840f0a960f6c402884b0f62370c40088770eea05926cac4eb0742069a0b2c1650b1133de3b287690bd60edc064843e994b17ac3b248b581d60abc67646d18bf222d2264c64b09910ba631286d105d215446a483e3090d237e10680510ada329245ac57311691f0e1f68405092e107a368c8df02fa237c36887c31c0214d467b8d87805a11346bec4591a4533de46f86d10f86185c1508bd79b9a063a583ccb91ba508ce11981f091bf189436886170d2a345c3e18e010a6a162420783f900a2237c074802d079e20a64148cf691bf03ac6be47d396062bf43a08b068f870f8c3e147d18a1e14345eb82028f8f1f443ea8877109620043e383db0a16080a3e1c6250da2162446f86950c2e103c0758d1700a215b4171820d04061f0c3e2887710ce20043e983db1ae714341374d178aa20aa41558c9b8e2619e2634c5630c11237e31286d103c2237a499c4d309ae19da46fc53d0d2a185c0c782810aa2103c17180eb1bea237c389850d1a2e19e246fc2810aa203ac6fa826d0e261f4433b887708aa20041ec48db8ae635ca368c6d1081e152c1ed8805109621a4308868908ae0abc32f47f78dea1cc449946d18fee124436847f7881e3772368c53d081e16242a583db100221dc3ba86d10c96193c6df82a08da3103c6ec458d81d236522c4c62518d215441f18589090e35222c4c5890da214d41fc85f3081e1fdc2c6829107c6236c2af8cf491b731a441cc6950c2e063a2c6c20d0d8e16323fbc5f307f214d441b8839107621d443b88670ee2203c3fb843b17660f3c2758001004e00b464d88d9852e361a368c5890c4a31a42a8861707c637b436887051a9217e423f8db88da3189463485510b121abc6ac8de707c61a5420c841b0da237dc29e8617073a0eec46d88d911ae11fc6fc818e91b31cac3a088df0b9623626fcc5510cfa09c417088c69bcf079c6f34d6d8d721bba55dc61717bd11f6272847c9573185c34a8bde955b1c4c2f045998e2608f42f045898c4a31a42a8840f0b320fec2c48e010a6a083c5d987f30fee21d443387ff10760f6c1ec850b08aa161c2f98d488b1318942cc83fb18d215442078aad041a2ecc3f987f710ea219c3ff883b07b60f6428584550b123522556c62503c231a41f186950aa2185c20d8419081e14f46fc86d18a7a15cc1f186950aa2185c389823d0cee16b423083e517be1b443708d6d096606146f5459981d618946fb81e118d20f8c34a85510c2e10642cc8e0107f231ac15582bf0cf219f42e5870508fe17cc5568ab51572101439b86e5157538061f18dff8d2a185c6fec53d0c962f7a2ccc0eb0c4a37dc0f08c6907c61a542a88617081e16641fc8c6b055637d415f86790b961c2c38285f30c922ab46fdc4bf0ddd31ae2a8840f0e2619e463586768b3318940f08c6907c61a542a88617081e14f42cc8df99bea063a6fbc1eb03da0f926fac0eb0502073c3e8887710020f6422a867d05960afa2ccc53d0ae60f8c34a85510c2e1c4c11e85e10b5a0f945ef8043008e165c2cc8cf283c3077c0f083e48043154401080231ab137c61fc85351be1197637c865c8b131b1c2f9858898d331a41fc8535081e37c26f9c04307c937c62a5845f07b61ffc402887510961fcc3d883cf000600b46f7cbad022d31a6174861d18d237b614888789ba31b4437084b28bcb039c2f283da98d3103c6e88c690a9600a40a983fb009e082c034878910ea1ffc1ed4c699ba2103c6f6854b01ce117c1588c689bdb189411e80531ba214f42b982e90a96106c207845f07b6201442587b11bd237ac1f281ed0a9a16b463f870900320f1c05b846d019e06541d088d29bd7)))) (q (q (ReplayFast.packedGroup 6 0x15e29b802d08a20f442bf885b05121dfc31f86830d8a351a011c0e7142d00060008167004621bc317842103f605ec2a88c4b081e07846fb8de707f21f0c2428057008e0f9401e8565100a34f218fccc31896052418f815c8c5f0004011886f02ce312c2078df71bce10842a8857303f605ec242862f0fda100420f8491126518be10380511196089c6068c0303f912160bd815702ba03240b683b90736245402380e0863f2d5418f839b05750006011886f02ce05946fb8de700021b241fc8485083207ec3178405097e12e40918bdb09220f941dc839b0ac61f4a317c0530ea20ee41cd8175139623440588c9c890b152440340019bce37dc01181671896000420084850c5e1074091849107ca153c499462f90de330c3578031083607ec3e380cf0136232c31747c783f615cc2a8841b00a621bc018807b0b3e232c5e08bdb0c5f0ee41cd8175118e2254316c14303191216000840107ee379c6fb802310de059c0b28537081e05742428549083a20cc1ed84d3100231bc3ee880d07963674315862f084a2d3c1dc839b02122a4a242c15d02ae379c6fb8053004621bc0b38c4b0d5e106c2b9887703f715443898b8b090a188a000cde71bee014c011886f1986059c62586af00621d440fd800100fa0334052809b07ca14841e28565126610745c583b9073605d444a41fb83f633cc293809a80030524011886f02ce059429b840f040e232c3e3850d0fa20f6c00088011a3a1f34317862d06391f1e0b3802310de232c10381571bce37dc0298cc318961abc0b28537081e078c20c841b0ae61f1c140827b057621de1dc839b02ea063444a8c9d170600e41f247c782921f1c43b48cb85ba0b84433c2bb171d1f1e3ed87df18de21641ec845517a6187c34184250d8a18ea011c8cb19721f1c0118de707f21f0c4338057806201f402b8bdb083e03240b984d91231232e01187c702ca183c171828501d609b43ea88ab995a237a424c5490ad620c23e3c7c7043e32e40b285370c1e008c419857302ce103c6f387ed07ee100420f84d709b213344338cb917ea087c018807b17b6012c0b98d7912361e4c275880d084a1b7467b47c782ca0a14171860f01d609b43ea857f0bbe059429b860f004620cc2b9840f0f8e0fdc1e780011af51f1e3e3884910ff2e0431247c780a21f1a424c7d50bbe01446bc87c702ba0112419c40f03c715242b788308047103c0b281671092008c1fc81e31bee078420c80eb1066101425f88ab019a029403c80cf10fe0f940ba82bf0556158c4d589c10b02270a455c1671092008c207816507f2078c4198419080a12e424f849d01d632e46fb81e100a6183c018853700f6081c2b688ab05ca0afc15582fd04de24ec55087d5087220f42c348ab82ce08f42438713024612441f2867f0b5920ce07583f91bee078443d8751014a21fc15f82ab106521fe06683e50aca029c3898c6b0a4a16b20f1c60f050a1b2410682e301d61f641368c311761008e4248de71bee059c2a8841b0832014c018857303c632e410f87cf00f6100c06680a7019e02841f2855f0b5a008c389870509d613fc1e0839f11aa235c01241e382ca0a1417188491bee106c20c860f0062059c20780eb0b7609b43ea8be307b2115443f84030c3e03c45e9810b02460a940f183e48c3f154430f870b0ced1f1e10387c690ff059414282e30c1e03ac13686810fb61f54656840f0fb2142c42485731bee0784029803102ce1d440fd8207096a07fc1128877029201f408580cd014a03b45f685ad0e2628340ba89ba90ef0c7418a86c10d8a0e6438285f917b921260b285370a92059430788488fb303ac3ec826c82cf059429b840f0a96059c016887588a234720b3c7ff02ca18342a58537081e21bc6ed81668d671bf4359483382ea26f2403cba31066201c41f486f99860bc662c8b0682cf059429b840f1b8a200440487dd0f3a059c1fb83cf000235ec17846358562045a178c84b08361ffc6e288010fba059429b816707ee0f3c00188090f6a100c2008cc308be121c08b81150c4e0aa415881711ac612cc1788bc282cf3714404879d0c6a059a433c0471ae918d620785d180a235ea0b3c84b0ae600c40b381fb970233cc06683e482cf1ffc6e28be310d2212c2b9803119861abc0b28167019a029c04d83e50a32158c2d185730b5a1bd4306854b08be196c31a86850db5059e0b285370c1a152c3ff8dc5100230b41038be310d220243da87dd0f9a2fdc4258053006201f40ab81670ea2106c20c8cc30d5e152c0b2853708be07ec2e883d1000600040fe82250c6a0f9401c8deb004a05c40c683c70236359c1548d628c6b15cc30685ad0c6a215e37a86b38562198a0fdc45f05c207ec11e863507ca00e401283c708da22aa31ac5730abe158c2d685a30d661b9c38445d188be014c018807d02921d4420d84191bce37dc66186af0ba200941e38d6708da232c179839b0772234a2e8c57302ca18342a5803901660f942af85630b5a174437a86350cb5212e0b2860d0a9614dc424c8330d7e2002419c40f07b520c6616882790020f6a3ffc40f1bc11fb65c080450c4b011c1f245d18b4e168c10386c10639162622f880107bd0ba6073870c82cb18940b285510fda1624174861d081e0f8c3ff869507b22e2c4998455083e0f142e8416587c6059218fc31b063e) (q (ReplayFast.packedGroup 6 0x104c0484bd3844a1472048c3df18a602425e1c45f0a960f7440087dd0a6e175a5d8c7b1175f2f8c1ee4b898a6e1afa5c2c54908b20f744008bf70fba31141e84b8387f22c520c8cb89107d05b60c884a702d92a86145829303e128c62b68c8a92b714e42fb8566927715242088d1b079523be258870e8de3312c661828b1a0e09ea2c9c3cb034734641ee415791ca149c29089c30bf20e6c66788ef119e10b43ac88ec81530ac40ba811a810300c4661886f0102312c054875b052e0aa415d810b04fa05240ae839b02ea055c22c811919221eec27381a282af00c408581570d2a192435c82f8815302a42258b190826164a2fec6b909761b9a2c9c0a90896239c58c8081189624ec0298c9d08b200e409980cf0ea2256c1fb8c890fba206c2178478832b105c6058c53194502a6054854901022f6c29b8c4b127621bc2088b1907b620040ca83a1034f17c456d8aa1163906562128b1f0c561afa054c08119862f6c0188c4b127621bc0ca80a908261bc2054c86f198600c40408c4b12762f6c0ca86c9041a02a40d383a1146215ec57140a98aa21abc3828425171605d41cd83f90b2617f41dc88cf15c6272456c80a9097e304c20245938736333c28e8527046a02a41dc89c8832b2ab436285930742104c0648adb032a25622c9caad074215cc2a886af170617ec1e188cf15c6164c5e04b83955a0e842b985510086178c1de8175119e02a44e44aad8ae615442fc8705199d2a8612c83c295271f1410049cb87f23222413c5150bd11bae20888e4829717bc20883f909ce2fba040c14b0dd6209c04049bd97c60f7a42bc22502e202f2413c4111be1052e0188cc30dd60a5c085815d02921874437853d031e193436086d70742052a3facbe507b9052e341875b0552052a379c60d0a96117c62d83de8dd7183429b80810ba310440f144ab847a02f2236c4a5095611b20d3c6f3093a1baa040c081137a15cc0d38413176a239458c88090f3a1744225875b052e187463f82cf031e19342a686b10dad18d60288d78834f26f4040886f0062330c31a875b052e1874154818f0c9a042c34186c10dae05240ae83a1029713ac2a5845f07ba20044048c6f17c61f743da87bf110621a408b81a70e9a197c0018437029518d629b8053137a02042a5886f1986117c1ee880110122f8c3ee87f50f6a21a442b851f0a4215342a9893b193a00e45f68635104e1b043628bf08c6b14dc2b986850bf2169c1fb83cf000618d44e1c23d0e122f8242bc45f0c1a15cc2a5886f13861b142fc8857199d270e30685371386112c34386389387152c306845f152614dc6618125138614ac1e388e511d2272c413846d11c21a14277842711d92a4e2b985f7199e159c50bc6f50d06196a4e1c053193a00ec01c85730062270c5f6829303a1272e22f8573078e23a4479846d0b2e135466749bd87f202042a5886f041a117c1ee880117c6375443489bb0eb60a5c30e82a9031e193434186c1175e197a4ddc535137502064378cc30a26145428b8519127626f429c853f1386104c5da8b1910022f8c3fa88690a7a18342a5845f13961b1431885f90cb61bd404049cb8a7a183428b85311642209c2c986850102215e42b87089387014c64e8039007607c42fd884a937b0fe44de46f187f22c243648b21097e101425686f0937b14c42a5845f07ba200440487dd0f6a0f3c0018def0a6226ee306882c9357319408c493b99860a2c167827a923708346ad484988222122425c2350bc5209e306865f0c760aa4140827a900f17a41278cce8d3317ac2f987050101166630782850d31010e2a885988003059400081690085018e065806282d300ac027853708a20f440b3c2e90fe5010e000802b02ce103c0b28001100e010c0b48bb3143220ec3f98c6f07fe083c1ed83d90a86152c5d8845518961b0c3e1416997661fcc6378c568087103c000880702d2209c02181fb1abe312c66187970f2a31445fb83db0a16225450d8c5905ba09f2413c00102d2103c2a583db10121e745ed804d018a35da021c00102d2201c0b28537081e328c4008bf7008623420b4c8070002059429b840f104e106420d8df71bce175c3f98c6f1832212c0b481fa91a705445ed4169809e15446258cc307b60f642858455112a1f0c62c827d05ba080c103862718e61b8c0b4834307822f6a425c1650a6e00042eb87f318de3712413c40f0a92209c403884b00022fdc468cc4b1986013c2b788950f6631641148c4704f92256027820b1196080a43bc0c5031205e448c47ed8aa21fb2403c1650a6e00042eb87fd0056201a419c7050bc1201e075804f0f092016075878484d703ac157826a80030f8c00047ed844a089c55647d3881e06e20b3c165089614dc6be40438c1a078a011c60f050a1b2431f40018086059429b8001005a11441e88a1910761fcc6378167081e34741ec8c2b0a16152422a802318961f0c3e8c6c30f8f17cc5cd47c38e0a109433b404382ca00042d6804280af03a402b45ad8a6e00b422883d10ffa039c02bc0510f09010e0b28537000200b422883d10ffa1e1c3f98c6f02ce103c68e83d9185614342a484550ae6008c3578c4b00ae087c24285ad0022010c317cb8307c916b602981650a6e0004016845107a21f744078167081e01ec67380cd014e033c27583e50e0a16b2242c0e71709) (ReplayFast.packedGroup 6 0x2ed41d184111a590e8e384823d010214742f583a28797144c41343a38a66183c2a585110faa0fe45cd83cb0c6e09aa164c7090a390a762a5860f0d0a0abc22f865e80f300fc2b68533010201e4364820d053a20dc104c3f9146101e633a806f007e15b403c85330102183c1fc844b13961fcc3ee8a1901ee203c40d883b0a921c4c6d98549197214cc11e851d0bd6225c2c34079807e14cc040860f0ba200fc1fc867500de15b410482c90826289c584807918c50b2638983f9024a32e401885330102183c11e805318461c6428e8213043214942f58587106e20ec41f8c9101ee286440a83cf00060b2406180cf00f210fc222899f07aa066408a42c9817602f400a8039007605c43c181f10d36345a104c675197200c4037803f0ada14cc040860f040e082461184131062151463180c313220ea42128adb163e0b2434683a30fde21ca4c8c3f90d8617cc3e38991087d318e5fa895898471c4c11e80530e3201ec6788579019e101425c84bf18462f4e1d48bd298471b0c2758b3c853b0b8c14e44dd88c6137233ac03f00de0204307820f009e15b429985d70cea1fcc50c820101ee20ec112854918172654602c71318152f4e2128768916f162c402884080df00fc2b685330102183c037854b0a221f545e544a188aa046a037c08105ca00fc2b685330c1e0fe4424806f0d920834518829d106d01be0378cb9007e0fe404082e50ada14cc30784a1089632243f987dd1432306407b880f103620ec66387d10e0a225c2c381ff0bd62f4a44bc0530062081c03d80c3019e139c21e83d508f11286040860f094117f62f5876689432f6c07582ab179605d4165cc230fad0a7660c8681040600142cc406f81020b9444b803f810201bc171803f053a14dc25082cb0822375a250c08100de0a742098dd88597270c15784a0854b030c05e429d807e020403782e3050a183c14e854908221f6214ec2e318a62ab420986c515922c8435c86e7093e0bea01fc0810c1e367401f41c7850a071c45e88b705960a9201fc08100de0b8c142860f0a6e00fc55686c5053a301422584130bf930161718ac919422c822fec08117b62ab41ce86c50ae60b8c2758c050bf60efc5718adf0bfa2afa602c39d0aa20b8c2f18ccf046a1c2c1df871585ee2afa14ec537050a183c31f885510b61a042bf8c0507a100fe2a4856f007e144400287d504d901be6b1806f19b6020438a829d0822378238ac08108263782291c3f70186011214ec54b1972087c018805313861f3c03d868507ee030c06784eb053a17ac222880d18de0f2622f83dc853b270c10f8cb90062014c03d80cf09d6033406887cf080608f42b9851d0bc61c5428985230aa6153427f829d03e20b6c59d406f99b6358c29b8cb9043e02043078dbf00a2104c0f185510ae62ab43898719199e2c8c11285eb18c601bc07583c880df165c0378b2112b21c9c06483a715b50f2629b80451612030c04987970f2621643b8880d0792110c39587250c71318e65c821f00621f3c03d83f70186318c21f4dbf8ba2314a6d9c4131631336e040860f19b636762a58bcb08be361e5d787d499b702046b185370c1e336c2098c01855630026bec4b31aef11842244cdb9972087c01880530f9e01ec1fb80c3019e174404085510ae62ab427582e505562f2c0ba87d5184a204c3f28cda8cbb1a1432e4d7590121e74049403f8a9215bc01f81d699b7336c5e24d63810203ac0278d5f805614dc6a3c7851a7b1ff42eb4c9f8d821922639c8d3186131ae10886c90a6600ac1ff844b0b1606441e946718a7a36ca2c8c6d70c990c161828202821b05cc062808e81030204661859118b2043430e827d0ce2319629a8c65188919c62c88c59021a187443c466f8d5e19c4337866d08b223a459b8d4318a92ffe22d8bfe988b0b740278c9e97bb20b43d6410d97ba04342c88c590102330c625827d05ba225e027856d041e080c33ac7c5143214cc2eb410d81022f740868459005614dc22583d10fe61f7460c881b11a22ab434584e508ed04365ee853702190bb65ed828f82ea0462086c081005616446618c59189609f4027828f05da0b743d983fb0bae1fcc6378c190fc61c3446885510ae604341ee850b040a08942f185e90cea23a4586859519cd04362b9855101020aa4086889719ce14e429f8bc50bf6048c15a4bc5999e178c37a822506e9225e1fd83c511c2225c2038bdb092e0632515c175073e0dca1b7c175073e0dba2c8c081188a2f142c88a2b08b231ac5d94a2b81020ffc29a8c4b052e1a5432486c118e516466228bc50102312c14b853d19ee1d6c22c86af041619340c786710cde28ac4748591177d33a62828ce917aa0f7268dc53d0d22341e36b898899ef1a540c74ce78aa233da5e2cc4501022f1422c8ce699ef15cc5e04ce7805614dc22583d118d731ac3f94ccd8d92322e1ff8c738ada28c43e08894978b02044698bc498d731bc60c83dd0a1622525e2c5370416013c01583fb178a175a632c7c518b728642eb4c57844a1c62629c5510e2615cc11e85e8988f129425382f8988b330c5ee82970c3a09f416e80810a96117c1ee880117ee1f741058ce90bad30c6027856d00d2306c1014c0f8f221ff2411c413104500fe666803e981717ac28e4be199820f42550ccc30a3e15342a98aa104f52f765e1808097af))) (q (q (ReplayFast.packedGroup 6 0x138630b86951a2e1c4c11e856d0e32147428a85eb19ee16141408c5c877f03041de86c707423014040810705c600fc27483bf034e11f65718abf08fa2b7a229c4bb0ddd0efe363820d0a6a185c389823d0ada1c6428e85150bd616144208dd50fc2221418b874d05022c221decc05020e00fc0608aad18a60e840b681a7877a07941df416d919a233c62a4107820e2f6c2708173082e069c229816d13a513860838bdb09c203041cd808105561bac20885ef15b62c745528259059a0ee2270c10717b61bac229c56b007e14d460281070a92020420883f90bde209c58c882b17de184c30a870709c2138c59184530dfe11ac40b46eb980a00fc08386950c2e043429e8bdf0dae10442f881a7163a165c3a841a7807e301430b81070d2a14f45ef86d701820e8467b829b0822069a23ec4bb1ad9041e08386ed1945042622c8c0b0101041e04080eb0182152422c83d510121ed462682e3181611f42878263021a152401f83d510022fdc02980310dd6104456488e3152e0a6c0848107004a00e409980cf017a1edc03d447d810215241ea8801184a030417180eb04da0a042a4803f07aa31bc40c8459180a185c424853d0c9a063c36b868308f93016060808117cf0abc132c0eb0c220b8c1324bdd8ae617e46674bd981820204171845b0c2203ac1578c2897970abc45b46ed90022fdc37648498a6a2122376c0c101020b8c42f410d810200fc015810d009a1bb440287fd1012104c6518bb30ca12c26341818e960f2f9c1ef48b78c2203ac22f8d8704dd099613787d7184222d2086c26501820204171810d0dda22dc027802b01d60e8c037850f0f8a2fa245bc20b00562c1c62946ed81820204171804f0056184407582af0dd90e8e07583a317950436060820b01020b8c01f8265005634ec60c87db021a22dc583c3ff18e522de34a86170a7a33dc5ef82810d82234c18e486d88220f6a27ec03f082619421bfc56d0fe630645f442658102030422c80eb0056013c171820b0f0a33a469e4239899e13f2119c29b0c8d052e62883d482470ebc1ca410d8102030430880eb055e369a060c03f01020a84086814b160e04940758bdb024609941bf86170d2a33dc3248c1f0a2a150429d80c102e621b468b81130f6232b46a68719047208ca436c56b0a92105c2f68051045616dc3cd80968183006c00a80eb0ada2c2441b8c9110c62f64089817102ea0302431c3f9105713ac643437f8a6a184445a854b17b90996086803f05422f6c29e864b0c9a193c30b86a10912123c275845f165d052e01f810d05420204015814b04ca185c34a8cf7183a192429883ff0d820134107856d116d09960a5802b021a020402680eb055e202c3d68c9717b5052e01f886307fe14d4015810d05420204027820f0ada052c30b869519ee192428a86c10b1620dc41f8c9118321e3c101820100ca0b9411280c30e3202f42a48171105603ac13281128297218c2b6820f009e00fc1ff853500560a8404086110a9620ac4178789106e1f140348065132a162c0a582030402052406185eb0d820b741728225067a02f41bf851c90c700fc08682a10a7a192c32786950a96013c01f810d054214f4325864d0c16193c34a86830056020407582af08be1e14436865e905b15b4027820f17661fcc3fe8a1918321e4441d8203040226540a582e5044a30120a5c5350ada013c10783ff005626540eb820300d2162c2f682dd02921b040a547f98ff207f2328c8e511c63152302c3fb0799052e1d4833c821b00fc150808101d604340a5856d105a185c3028863197211646508d170d2231ec3d887790a6a0fe441885f3100237543284ca188b2020407586051bbe31ee22c8c6397c620c2613c46f160d308e1128392981703ac08b486380a215b40378863107608941138c0a8c0b20b401f814b0ada043404080eb054211645498bd9022e18143d84bd980a632e401886170556345c389823d0d261a4428e860901a2095403d4605907a2c2430b86490d061a4408b84e50c092c2636087c70db12a4e027802b106a2eca416c14b0102184429a854b105a20041ea414b807e14f4150864b0b62043401f864b01020a84308845b055e052c5498be317692a4e07587b10faa1de4685826f02be0b7419e414b81020abc22d86110a960f546ce8be3138621a4344865e821b15bc0a5810c933f1c1c5cc4863841e01bc549414b807e0a842a483d5100231bc3ee8dd5101a2ecc65c85490a6a17bc1fc84110296194463d83b68ef303ac33a8d0b074d043601f853d0542192c08685b18c2e1932086c03f0c96020407582a10c22151c15785b1021a32e410f834105ba141e69b885e821b08ac028856f005601bc00387970f8a1de4086885f0a0e057c16e83408b630204157845b0a8e184401f864b01d60a844cf80311972087c029807b19e20d0406180cf07ee0b74273826f0faa30944098863087a11142d88662933f0204075804f005626462088dca912f272c68c883090e712fc374483188260f6233ac0eb0ce9209e2a4841110611fbe15482b88d1b309c08d467582f60aac08d463781ca2f622a2c46108c612ca1eac45907b90e8e00387d6853b03ac1558d8880f332ac136406f80561dc201fc0810c1e00fc299856d00de01e42a5882b105a1fcc41b880110c60a72060c23d01810a762a58081053a) (ReplayFast.packedGroup 6 0xe1e6e1889f18ed06660738535005a15b41d480c31b860fe43f987fd0fba28646378c910d021e1c407883b04f205c41c2823d0e1214741e58395072617ac15482dd05ce160c222826f0d961b040cc860b0dd50e162a4886c84f3039c5d281150226115422f82a907e1066e07d8053043e066c0c0886a8337003407d821f13860ea413c8549020e00b42088adb144e25642f2819b03ea07dc4e98a61070a2b2213cc00d1386041c07d802d043e1b741d480cd0822289c2a4856f020e17941ed81f503ee04ac16d8c5114c22b2442383870bfa16da07dc10704f20e2c0c0804f041e15b41c684ab017a089407d8c76871b083c02783ff0052030c0328c0f1b850e2e0838029001a270c0278848870315242f24279820e053413c804f041e2f1a13cc00d020e1b740a6802901ce210441387a50f6203fc07e88b508a20a0430e82638a7a193207fc0e701fd086628f8513030f11342288da880c3013c107870d0f120192006c06103020034083818700a6058406784ab001615b42f6802d0431061e083800d02d717cc6e18a1910762652084c4110bfe2c72030c00d00c215b4029810701ce09e408482630e261c6428e85250af215dc2f58381017a02ec0b88187030a002400a8535071205ac6f4811308aa0aa45d5416b8f6220f40b5807d00f60fdc66e416b82d635f21c4c44d1a650e0638c85250e26147408380e701a218242b08b8b0cfe345c22a811706fb1ec414fc57f1b85098e431800c82230aec17388aa821309e40068225047a08c42f6811107120e34084845508b219ec34d860109d610442478b62821304240064111820e00340308279119a08f42f68237046215b4029800b0172005401c8b0908aa11640168219029204441c383810cf61a7409541118222267a10cc53500fa01ec1fb82070b0e20ec50c83ce822314d4016845908aa17b42a482250ada044458c86170d2a098c15b838b0cee153c0f88219053e144c0e8426396321a542f6822506fa1ec433d881f0dea16d2088c54901ce15b408882630a221e9407e826113890df62f680e702262c6434a867b06fa24f430b867d0a9e180249ecaa3033624f258cc02d08a234a2584c00d047a0894084499f857622aa1d2c0fd0502063a131c0e70552098c07e879f108616d437a8391074a04aa084c5490822042463b48cd847a17b42a48225019a028c20885ff18ee27a4423812b18a20adc1ef811115610a9617382910c3a09f213cc45f0a96041c00681a38346370a030c8cd020e053400680e700c205c407380290ada083c0278827000e1e943d887c901fa044c101828105520b74130827880c300340838029133e0a94030499f844a08f42b5820f009e001c3e4820080c3041c01480610019238e2f98994919b00342a588e3020e117c46680bd1bd2209c3d848e3844a08f437b85ed041e138602784e0919b041c073814d005200340618061841e013c386878900c122162f9845f0dee15ac20885b3021330dc1ef400d801a06040848053043e21ae0b080cf001601ea084c1070052013c084884918a5002e004800b017121262a484110bc9018e01483fb00c519162268478801b042462981071082014c10f886b109233cc004800d005e00cc05c80bb046208dc1c48385071a221432288ab989609fa442c45508b219ec34e869b03e121262a480c3082217c42758c7108851916629884110d600b410f805301ce212467980450012052405c86451a1e37a2435c3f7105521262a480c3082217c427583df17d6110a420c0e70052053441387a501fa191414088178576196e1738279989609e2322c0fd05020a1c2d8c64b0a7a16c2084c54b020e117c0848bb11bd10426083854b0c8a08f408482e708be039c40b86f5175e1ec443481170cb60aa4148861d04f1209e014804f0c25205e08380e7072e0aa45d881168213117c07385730ea60abc45a86f50f5a17a461285130a3e042232dc6850c1a196a3dbc4111b411916322864b0a7a1edc3e0c2910c3a19323dbc6f70ea7364443588b48ddb14f45ef46eb9aae03f2322c54b0dee1a14306864510d2117c32d46458ade18342a586158a6e1442309c0e70e3d13f6173829104f113862b780fb0b690fbe02980cf01710436140810082131ea43258daa820f00fc60281070aa20ef40868bdb01021c146a28b9908aa0aa441888090f6a0422119c6b91bf502061f7810d046602046a687c109c10fbe086803f180a08cc0608081020e0b8c2a888df0f8a30646288cbd106e13846a2899f08aa0aa40758d7307b9043601f8c05077a08cc29a80c10102043408382e30aa2185c3a8820d07ee15b4271847d0d221c142c385eb0d320fbc274c6450809138e29a847d191912ae0c084aa89c3030411983bf8ada1b1c3e342338466041c60284fc8467041c2b98c05155a00fc29e810d077a05742a88617006203040298751019e314c03d839d042e16842cd816d199e0eec3a98232877b041c01f8c0509c2351422a83bf077a030404080eb1a1622ac3d844e181820efc36383bd0102237c2b68c19106e1f1a1dfcc05020e13f41decc05020e00fc1df80c1077a083404082e30ada1a4429a861707f211f451885870d821a645ef447d8a6a20dc41d8c19143232d21dfc0c1020e0ef4106803f0a6a301404082e30d8e0efc07584e1034e1b1c1d084eb08f9)) (q (ReplayFast.packedGroup 6 0x15241148107005a14f419486d710061642194c6fb0be20ca23a6c00d020e0a0c6ac86998faa2f8c1c246558186033c0ba819f0fde1eea13cc09f020e00b400683fb02a609e22c8c0e70dd509e65d3804f041609e21bcc79f01f903e63c48068813f189c00681070d3218743ec805306f20e6404f8149029e060406780f9038a002c03e84df09ee0dee1fb8c86813f15bc34c87d90c4e1874083802d06f6060406783ef017a00541c282250a9210446288655108e16dc2f8809e86f70de434c86270c3a041c073802d0a7a00341d086d710061baa1bcc6990fb200340838379029e16421bcc6270c3a06041bc80cf017a0fbc16e801504fe10441bd8ada8b231644140810701ce00b440180fc8b2315bc34c87d90c4e0034083874d029e16423a6c0530c4e18740c08379019e02e416e801504f9164630e853d0b221d34401c79f0fdf31bc1c2474d89d617c4073802d01fe1bac22686c1031e1a0c34a874d1106210c3db45918c3a14f42c847d9820e039c016800d07f6054c105804f00d21c343c446998ade041c016800d05060b8c3f787890f3e1fcc5dc81810d32014c067800b017a08942a4841107b61f64400850917ee0f3c1fb8d128d330034105869886f3060406780bd08222b241bc8ada8fdf0034083828301ce31bc340826d0a1a21b23f1c03b0175027e27b809e8f2317bc0fb43c98a960f223b7ca1907a11c766d18d588d33003408381530052013c1fd80688cdf08342bcc2e1009e15e2313c00d020e0b2614480e7142907de2f585f30591066e41387a501f903ee22f80e704d60abc61a4063805a2eea00fc4550fe1003600f819b1896041c016800d0e3a018c07d829101ce0b5429a8dc307f215b43f98a1919221f8c174883b0096013c0b080cf0cde081c0fa81f708de01ec31381cb001611540b88d4506d60dd439387c68cdf161c2c585f30d321b0434886468c4f11bc03d81cb0572002a16ac2911896192c29e80210c8e09ec337869481f7018c00f8107001a066c38e8551189600b429b845107a21fcc50c8c9110760b542b687d10e0a03ec313875788aa1f0a313c3b7192200b407382e9009e058406780fb09ee10940e287ef0cf10e1e154811a81f703ec1c342d58a6e041c016845107a21fcc031801f001a066c38e875708aa0ba4556804b009e0584067821f08de011403d840108060024008800b0176060c0bf823505aa189c2594757820e003400f819b0e3a2ab429b802d08a20f443f9806301ce1c34025804f02c2033c10f804500f6100420180090022002c05d817102fe08d41c482d50a8a2c92031c19b020e003400f871d0aa2312c03181751b9a14d46e183890fe61a5464881991a6211545db4063803e041c006819b0e3a1544625802d0a6e11441e887f31432324441d80630ada1f440cc845508b21f0a031c107003e00340cd871d0a6e00b422883d10ffa1e4403186af155a087c275839f090b14dc016845107a21ff43df87870fe632440738175090a34c450a81a50552030c2378a228e3b1524208865d05220e144008c510fba211c6e188031a35197601685ed8a6e21d22dac45f0345066e22f81070a96068c0cd43b58df234043d88c3f0c261f9c1b781f91455098e1148a5d160a093c120419b803e16d436e82630c1a041c2288537076a16d42fc86dd0a9600b41e887f310c2066c2f683b709ee117c3b58a170edd17b608384510a6e00b41e887f3192234040064063809e018a0cdc10708a214dc01683d10fba206c3f98c6f0d0e116c23b819b085a2c9a2dac01f1b9a152c083802d001a14dc22885b110c621a22d8c60d056219722d7c6ab1651098e30e829104c50ed600f854b020e37342b7802d0a6e114430680f70fe60f421c3c4511659042638e84a50b5d007e0068107113e22ac30b801f02120b942a883870db21a4438286790552185c0748dc30fe61a0413382810c910e1e00f856d001a0b94455889f020e0aac1c343a3805a113465f8c06870f185c0748dc30fe6286464886811076301c13387c70d2a0a0464f4109803e22ac44f800d021215240838dc3082217bc1c387f3163a0ed43ab8c6f0c062c8c1eb854f08aa350a084c109003d0ca61948370870f15ac2a481071b860e1c20885ef0fe62b6c42183570b6504262f68108865332dc2da401f9156227c006853d0c96007c029821f065215cc55685a50bf60e8c0b080cf00f6003c0088c548747192c29e8617073e05b41e082d905330a643234329803e087c029889f0c9614f44558617001a0ca40b080cf00f60aac00480bb05ca10445648aa503a60afc05782d10c8d0ca60068229113e22ac17285b108222b2453083290642268456d819d032e256405189d2803f041c016800d009e0e8c083802d01d2013c2848d46803b007400f8c54915718446ce800c913f041c006886b85561b2a431c57f07a121262a582b107aa319c60342d58aa215dc3858bc116fa333a07cc3ef002a00e407c813105aa09ea420c861103118062fc87668af315b4101452585ae0f021f8c611055a09ba1c6cd8d04dd0e2e2b0860684f3306c034419b88b60f5a0ccc0e7190503ee60383671749003608380fb033600340c080cf017a0e2c255400d833600340838199071a08f413c80bc871b041c006819b071a09e60b8837d04f10e36083800d0336066405e838b844a) (ReplayFast.packedGroup 6 0xfb402d800d01be24421abc4f70736020c36e8533091a065c0a6803f05e30ff427b80cb0812208c060c957014a2742041c4f7091a13bc27984df01060304313841905e21bcc29983fd0816248458a857d06ad1bce0658627083215cc2fc8a0b080e168a178c4f701060e6c1cc86f30bf21c6c30680a91b3a039407382f08e37109438287668de7137c27b84ef091a020c0608627083213cc2b683578a660fe420286f3073210943828767162e173c1ab8a5e89c3183c1438a2a81830e6c1cc80c902f203041138b9d0f2e1e543c98cbd17ee1eec406875f144e1c6c270833e945703a4136471b87360e64410871b050e0a0465c8342944f17e42d48a1f87ee10f238dc2dd0e3620823afc2070eee087a060c1790192037c48b8189027212bc20f80c1029a244238dc60f055609a2270c1490341020e2468a1f09be13dc27784e100a6189c1cd8549083a0fcc1f68a27043e1f3c29b808308a216a42d58d1f0ebe1c6c22a8b29165a195c4e24a278a920e6c51580c310f609ac4238a269457152454f8a2b19092a7e1ab8c771457213440a8a1689c3189c0658549083a0fcc1f684e10bde0ff4220880d1086289e63b8357190913862a48a0b0b4616ac27085eb040e0d5c1a6856f1b6216da505c53107f6282c2eb44e18b4616ac2f582070452138250fc4210171285e2f78a0d87f211024e9c6dd143d271628985170ced02a62a5845f07ba319c05447f58a96117c15887f50cc526de070824d04b614724d0cdf713412696154867a9343379c1dc499f8d920c5a4c4c51319512566148861d0c91111e22384670c2d24f6226802d19820f32486c1c91a7111a61db81c4881b0a0407c82968813103424d8408826b04d423444a3892e128c202447788ee33641e648cd8c1e03ac46648f9882a01442b78c17040923be1168415136d23361558cb0916f0f1c232417d82fa1242455c2ab1811229629b86c908fa28c2425c5fb0ae6103c209884a914317ec2b985510e26229244fc831082635d244ac051182e07f200fcd311a02007c0cc487582c223e2436c149029e23e2431c60f1791218614787508cfb154433e406b840e0e144008bf700d5215e257841e9093089c41647778ada089c0288777181920b60288200804714cc0118c390b3104be15786110cbd04b609681eb025d180638483a90dba1802401c549194630dc2de47eb882e328c61b85b88fb31bd445084a711dd1efe2b98cce8f7b2ecc3f98c190c2e013c2b6878904060a8416e882d198609f23c4cbe91129091612281db04851d360268bd08e3b1e4c3dd81a08e1b370c68c8ca28da31e5c62883de89db087c27640f3989603ca32ac5490b6d0e1e037879687031a54249436d81ce3044183c70d0f3d02e60068051020e00b400684150701027e140828705ce0ce2006c00d060e041c05c8153029e033c25582e1013e083402981490c4e0fe429a8dc30fe628646378c9118321a0441d8591039e02ec05e861d079200240b8855100fa2e9434a8c8d0e0a0f2c60984e8833f06446e140b9820e0034313809f01720c1c106836d033e0b840738dc30fe61ff46378c9118321a043c387e1039e18741e485510a821a542c880bd02e219541ce87c30e0a11541c386788cab0c6c18a86c10d8e0a0438283cb131116461128cf88a8300b40738bbc876b15443e1419f8186033c1cd8175033d0db6183823d001a027c106810707f207dc29a8dc3143220ec2b68586859f18745e7827b059e07c42a081d08627039c141871c860f027c169c10704f3370c68c8384833f067c3de826b9432370a10cc7ef106d08461b9837105520b7413f41cf81ce0a0c0e74157856233b205cc09f07fe041c006809f042202e207cc61104d502e601480f8813f003404f827905c2189c29e8107005a02e455686d10dae152c15888b707920fdc30e880106261f741e640b98fb200340838307013e055c0a780cf00a609e417086270432154430b802102da0ca405d80b9046a05fc1dd82cd05b20b4c33c81cb04f6283454f4307813e09e4313800d020e0e641cd839d155a17e436b88490d4235920abc107001a189c04f8279005a1f6418382e10a7a055c1b6854b056222dc1e482190c3a200436886d70fba0fdc18983cc86db041c0068627013e09e401687d9060e014c328816d065202e40d581b7121a10bc4d24329802e006462a4219820e039c158845f07921be440487b50fd6046c42b836c82af027c083802d001a09e417085730c4e14f41948aad02ae1b5c2a582b108be344445b821918fd0ca60d3816d05620ed2183c0e70186033c1cd8175033e1eec3de8c910f46340469880fd00420a040e540f9809e0ba407c4279813e314c2a5823d13860034083845f07ba2004404878b0f6a1efc6f480bd0186090406783fb02a6082c0334241829e365204fc09f020e00b4313853d001a1d3430e8241073a1b5c1898803001a0e7408380e70c4e09e41838100862711346d442798dae187429e8591020d090613c800d020e09040a780cf0292027c11480530ade0b841898009070a01ec40082070ca90c4e04f800d05c215bc13c81070482053c06785490452014c31380b902e20ca436b8411070a2c8440083130cab2fdc0ff4241813e09e432a80530f1205c405c80bd00760904208824b15b51e2604f800d05c215bc313874d0c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x19f41548d3e810705ec29b845101061e5c6064083805a1dba035c01f09be01ac1cf8413015501ae2b985510e26104c31a81730192007c26f87970f2630fc42c87bb101a343469782410342069422a82a9029205341cc8c3d043e145c30586170312027c360853708a218fa00fc4df09ee007c041806b045e15cc2fc80f5084a2ab40218601081e05cc0648051029e1c746bc40f581ea13dc035841308be01440ad40f5810608bc2fc857300d6007c38484ef09ee13cc11e89c30a9605dc2f0840f0832147c123857501ea039c22f83df100220243e687b5022e37a41548395072e09ec1cc83a90eba0b74140814f19d62fc2123c7ff138508be035822f0a9616d2117c083003e120c0358d450aa22d3c3f887a903b30a7c3ea41778a2614542f0415b98fa3432035c483010601ac134841909e605dc20283f90a6a0004207801f0e1213bc26f8b0d08be10946a285510f86187c310867f008603c425985eb0e9e248458a86c902b505de0418269003e01ac20784f709be15cc2fc80430906117c67d880118de20340cb848f00a630942fc8001166208f453282470e122cdc2b985e10a42010c2a586011666155c32985f510a2214c23587810bce08bc0ec868f0a6e0a2c61680b10ae227540bb870084d3120c134428b974203e464e426989ee007c041806b081e137c13486350f2e31445da42698192103c38484250aa22d3c33d867f01d60aa40b982690bc217ac2fc83f919261102134c2a901d6103c1128c430129071e14080f8833319fc38c4083810614dc00f83851002152435f860d0c1e120c5a741898b4a16ac2f583f7088103ee3f7880c81071a8426f80830c2e3554054c549082203ea041c5490822137c04180a901f70fe42f78bee81531a84208853d0dae193c6f082968107137c04186a10a7a1b5c5ef861d0c16193c14080fa810710441fc8dc30bde2272035c4f7091a0ef200fc083003d016e246800c807f1b644ac401f803e1a8427b84df007e016c29e86d70c9e2f7c14082a1052e0a6c30586170c320e6c15682df04d21f5440f8813032e34d45f8821707720bdc2468abe80b7007c27b84df0a6a0fe40c4843b0bde01ac3f983cf000605d40548d450e0a154422a8b9900b60aa46a0406b98de007c0354189803e2034637806b99f630ac02dc617070a1d5c1ec403f803e00fc36b853d0d4213dc55d8cfb10121ed4680403f803e13dc26f83f91b861fcc3ee8c91101e10ec2f7803f1a02351201fc4550331007e27784f709e6137c246803f010601ac0c4853708a200b41e887dd101e065c0e3828b003e016c585401f8a6e114401683d10ffa1f8400f82f117e2339436082e1029e0a2418c42f1840e087c170814f05120c5200fc53708a200b41e887f31922144c00f428b87f210dc2fc8b26838f14dc228802d07a21f7440781970ffa1f84221843d0bd60fdc1fc89d305c2053c14483150632081c3608a26832f032c1fd843c831312340c4862700d6106401f84f3032e0fe42028ad90ec21d8c3ae8b1316222c5431986c90b022a541978a24832f12340c4806b0c4e020c01f84ef09ee13cc2b985f9032e0a2c17281c70dba1d743668714838f0624155860f00d617e4246808309de13dc27981c71b3a1c6a0e3c60f05ca014c01885f90ae6189c20c87610eb2071c1ac82f101ca03c407683570152312417a87ce86b3146447988f1117e169431982cd043e12d445c435781ca18dc3d380a90faa187c5f1835588aa0f620e3c51b1192071c19185a485e3014c01280b31bae15442f0428b8bf215cc31382f107ee0bbc3ae828a85df014c4678c9d016205d44e4428b8c4e10643b0875906aa148429583c711e623c42f082ef0c66092c45c828b07710d5602985370c4e327405980b102ea17844ed89df13ba150c2a886310cae164a178ccc30d5e014c01885f90ae60bc43ac875d0b46144c28c85e101663272178cad9119e2b8404d84371291065e26f80cb1992282c1fd85a30eba2b62035c48d0312189c041803f09de13dc26f82f1032e0d541ab87630eba10741f683f307ea168c2d4806b0196282a035c06b0f9d0d5e20e83c507da0fd456c83fb045232740598a5086ab020c2a4865c869b14dc228802d07a10cde423826b98a20e120cbc4df09ee020c0c4826b066e213442288151baa065a19bc0830a9215ac2f7833684d715242b585ef04d60cde11485b684d709ac42342f181d60aac34c8862832f17bc2b5819700a60fe422080c3033b00c429985830b0e1b241038cb900f5065e0658a16831313dc041803f09be02aa06fc28519de1662055c179019206943dd87931ac1020e2468082807f123401f8083881e104c006403f89ee0e6c24680830dba00fc05583f908a22c2a055c03f09ee0e6c04186dd091a13bc279805b880a114425783ed001a05e40c489e2807f016c27b839b01061b7438b848d09e6137c01f80ab07da1012055c39b197200c41fc80ab033a065c0608227173a1e4c406843c81570e6c4d38359069a26344cb80ab065633c202dc4f70736020c36e85330e2e123427784f306ae016c01f817505e1016e1fe80cb07360e64014805b0afa037c37980a5014e0d5419b820f18620d2c4d746f387fa243c4b8832d066e0d34107891e81bf032c0bc80df123221dc09c890e8afb032c00680df12c9016e065840b095e) (q (ReplayFast.packedGroup 6 0x154433b84cf0e2604940de81e117b6007c34a861f024a185c2a88677099e1c4c0de867d03c21abc04180170036070c0b28de7015e010402380db02d6373206dc3bb02a60e7411d81ad01b605ba11dc3fb1336224c2048c548387005c00f869507f6154430b86770e26006c00682a7199206ec0e18153073a266a057c2bd0c2e379c1f2855f031e2f7c14880af07760e7437782e1118e339a0f0c4ff003d06f600f849f09ea12ec25e818d02ea19244ac8359052d049634a85510c2e19dc38984cf0cfa020c00b801f057e31d40ef8125093e13d40c68175073e0f0406580e312290496246801b01061a542a886170cee1c4c33e82bf047600ec267801f09be003420784ff17b606cc0e080b706ae0072035c617031e14c4035853c813703ac6f183c8810704a40f581e5002e006c00f80cb01c6123400684cd09fe12e41fd8956802f12340f086af002e006c00f84df001a103c26684ff097612f425c809b02b6020c159839f024a0d343fe87e105e21212092c39f001a014c01886f110de0bbc2bd8cf08137006c006801f002e133427f84b9097a12ec24c849d0832103c0f086af00a6137c2a581bd051a0b0c0188cc310de359c092809b07421b1406883c311b90b0e29b854b08a200b422f8d1e851b15cc30e853d1ad21324326828d0bf60e8414b83c3029e26620f0c0170036007c0f0848d001a103c26684ff09763784159c6950c2e020c37641e183c2006c00f860f05660b0c0008c530d0a0a52161c2b30c1e005c00d8053003e003426684ff097612f425c82c30d8a087c3e785a9050e11442e5877f0e422cb2161cb2b08a200c43e78cf107420b8c075820701bd0ace00b801b003e1b0c246800d099a13fc25d84b917050a562a5845f055e009e1e48be50cbd005e24681290036003420c840f019e13c40298295002e009c34a861701060ca41d6853d016e2f7c230817f1ba10a9e00d8695001a103c64d82d50a6201aa013c017052a006c09380cf09ea014c00f82b3054e0b0c0b0821f00f6009c018839b08a21fcc5148a6303ea0ba2161c0cf00a60e7417082c3036e19641f842c38d8a2b8c55f86b90dcd0a9e2b9801b019e014c00f818102b6228402180b70bee002401d8bed087a07c40ae81610a7e0a9c0e842b3802e006c006840f0105005e00d800d081e007c26f854b002e06f62f98c8e802f006c2a58295001a103c0678053003e0f6c235801703c21be4357845f0c3a0f5c40487b517b606f405b817105621a9a0dec00d00322e5403882b11555005e00d800d081e0a5423583db0ae6106409380cf09e213d40298181016e002400b8019007612040aa81bd0c3614bc038854d0b8e0e4c1ca8bed05860974159827103a1120603d807d17da166c352854d0acd11ae2a5845f07be20043ee834d17b50f6e00f853d0a721a143568bf916510a5600d800d003e08f42ee85cf0baa176c0f086af052a1be41ed861d11ea2d0c29785f30a790a5600d823d03c200342ed85d50bba08d411d840f024e007c26f8c4b08d619dc1aa8c6f101a31e44ad81f117da00cc29f81d117820a4c14a845111cd11ae34a869b03e211ac299806a88d72f6c29f845111ce2f0221ec07b0eaa18245f643f1837a0eec128807a87b7007c37c860d0fe90f1e2b687d083c30f1c17281e10c1e0aac075826f0fae30846688bda878f21ac0f043bd8afe0d321cdc34d00610e1e295852c83c3007c17283870d2a185c2a882ab01d607840ba83bd073614343f3826f06de1f5c37a8c21094219da0f0c1e117b50ef6075801b003e0b941c386950c2e1544155817507361f9c1b786f50cee115423f811b001a1ec420789bc873703ac3bd438781d60e6a0f0c2e5003e03a41cd83870d2a185c29e801b03c2003420783ad06aa2f7c0c788010c960a046128d58875b006c00684cd0d2a185c19485510ae6014c00f86770bba172c6b484ff019e06cc05b439b8df20fc46578d90870f03a417283870d2a185c00d853500d6103c00681e188fe07846fb82bf0cf90e1e0ec83f086b30e7c0a781a713150d5e6e189ad18f10cbe1ed85050bad0c6607582af0235006e00d848d17b6007c00d8107099a13fc15bc49b083d0a6e1d6825c84d3133427f4247805a014438f401b8036090601680e700a2202c4008bb4800f00b4003422f8be628320fdc2a91049069612583c0831303ac03740f58d2a267200dc01b0826020e29a806b87f2007c2f984df191e31e42858811101e28646ea8dc30b061f4436086c70d2a185c1508648803701ac5ed801b02f6007c26f80c9073e069420987bb0f263572040c047136d006e2b9815b01d6020c00d804d070e03d200dc5730106014407a87930f7601ac01881730192056c4508713003e137c0c48cb905d60684307801b091e07ea00dc21f1972006c23787cf01c21e9c023808083f71e0c24189a483431a5430b8c1c83130e840d240f582e603246bc808f081e315a041cbdb00d701ac278808301ea056e38985511716120431140f581ea1c4c2b9855100ae1a5430b8679056e104c6b787750ca1015e016853708a20f4402b87fc81eb1c4c2a8847f091607ec33d867705521b2c30b40838826020a055c17b01ce01446068797005a1dc204fc17b0d5e0b946008c0d0a1e1e545fb8a1a810705ec073808308aa1e6408a408382f6039c04186950c2e) (ReplayFast.packedGroup 6 0xec434886c10bf9047608e840f17b607dc41b8c6f037107de04482050d9214cc104411d840a057416e825f011215b4106811d0956014410187c5183230fc41b82f70a661b242c28a31085207dc21b822511290bde3898551077e35145cc84550552302c15d411d811208140ae825f041a15b4083871305ba04745ed81c1037e0bdc60c88370a6a0fe41f48a31191a1594360876885ef080c3c48051019d081612f815d0e260b74044811d17b61ecc17b805108b2088c154836b0c2e345c34982050f8a31444c983e9020d0dae0448bdb08b2225c17b418983121f121a2c1070ac6333a102c2a10ada0e9c0af8203040a081c1078225072a06bc61342f782ba0e9c12f87b30e260b745ed8181047a0e540ffc2a90445057616e825f17b605740fd81ff044703ac22c81170f621eb45f18c2504de14341ea41ff82ba057c0448cc318b2042c632803082bb0b740448bdb0ada083422c815d081e0f64400880917ee1ed40ff8203000a04541b1811682bb0b7417a8bdb08b20eb412f8089023a041c1b582f702e20d1400583e904460edc0ae8cd4868b2f6c1db80ce85ef08341a282f686d708342b682030af2012c018815d019e01ec11183e8868b1f1460c8c3f0fb604641548345069e1d6c140899e85ef312c106856d0aa207fc3e28bf7187e314442c87e502320f7417b82a9068a141428686790eb60a04341836a875b0eb404442f78dea1c141ce837085eb0bd425882f6875b08342b6817b198e014411383ad0eee1f2460c82a9182a20dc3ad808f0a661b24215858a876f08342b68c6b0f790eb60bd89ab198d0e6e16e8cb305cd0dbe661861d052e09f212fc2a71986097c0448bdb07360dbc3ea857f13962ecc46c439b87f2116c018840907350dbe6618bd908b60eb420484a307da0dbc43784050216126425f840d08ce1b2459a43ad87f2116c1cdc13516190dbe260840b02b90dae364863a86b315b45f442f182be0edc36c833c85df0b7411e82e302d5097e1f18bda81132f6c12f80890896116c343847b103231bc1e4408997b6116412f808905860a9629b83e3054a175a161c75107ee0f8c64482a59a42041a08fcc6f07b102265ed845904be20c44008c6f0fba2064044844b191210d423c408997b6116441888090f3a104c044817b1ab902265ed845904be15cc08f811d054a0b0c1f38088858701443f6889e811317e42e785f70d1613943148b3b14d207040d989610112276a152c7130aa215cc08383e7199d097e2b9811f023a2f6c29e82a50aa2185c22c825f05520b0c63f852f01d6072415f88a1121a045c2fb87b118c6010a161c4590585097e5ed82a508b2097c62a82c385660f8c08342b382ca23a426988b684bf1d6c5ed82a508b2185c2a88573023e047412f86790d26243445088070556059445e425f8eb61c4c15588c10c2e1c2c335825f18390a9608f811d17b60a9c22d8cc3052e1d6c30e827d026a0acc2a9854d058a03bc152837707d22f6454c8b3715ba171c1848b31166a1cc436b42b3826a116c29e857318fe0f8c47442a7916a319c1e4405b805a1c7a00fc0511b25005e00b801f05de363c02d421d8be210446f382d516dd070e376806b8ea6187202dc1c300d6016a0ddc2fb119101ae0e182a70586007c00b84cd083a126c27f8127019e0fb43a884df0be210442a48c8f078a1a540358dbd0c2e06ec09480451ade087410b82698aaa153c0f8406b802e070c2a4841105861a541538053003e17c426f845508fe132c159806b001a0f7c36084bb05021074647880118a213fc1f6864b17ee1f3442380cf0ea2039c016856f101616cc13481f90df607d40c08d2b10da0c72177c1c300b50b0e24682c285ab158c30342c3803e070c00684cd002e107424d84ff054e0fb43a882bd8a92104432e42a783861234006840f002e007c2f884df07f615245f7428d8082011c05d4269802e007c2f88654847711443738a7a83c3169c2d486e70a79070e0288017082a007c26f81c30be2110c06380c908760fdc06181e1037601120f0c0170456081c2b782010f8a314465141c3802e20346378ca2837b17c45b78d5314f106660738006832f21f442f416f85ae0f0a0adc0e70a7a209c3d283a4824b0aec3ad40db86620c9c13e40c18d7a1c3a030c28105120a1c32d401b87421b1418d4015802a365a00bc01b17b601841e480171002013c057401b80c2117c2a5801709be006c20783df18de20340cb40af8052039c405401b8036016a041c4b9081501862418551002e007c04180af00c2030409280eb05ca183c15580da824b03ac172860f055609bc61287e502ea0e7c1b7836b0dea089413485e9119a15ca060c0eb05ca183c155826f0fae308466884f480c30304057801b003e08f4389815b081e133403082dd02d6049427f416b83023662092c017009e137c27a81891022065a030c12502b6133420780170e26020c057860f01d6007c06584ff0976123c02789c50cfe19ec154802b07f609bc030878c82b71c4c00d823d001a122c0cc4125802e030400d8713047a020c057860f01d606041d383950552036e13787d5104e2f6a060c083015e183c0758017003e0a14362820b05c609b434087db02420c72057c083015e2f6c0ad801b002e007c0ba80cb091a003426684ff09720fec06040af82d2005a041c6170d2a))) (q (q (ReplayFast.packedGroup 6 0x9342b982150bf60fd417780c909da0fdc0448537005a11440b383d288d7104c606446980de15cc2fd86f50df215442f08807049a092c23483f10192058416981c488d3005c2668d4907d501be2b982150bf60fd4113806f049a092c06382ef0dea1be42a8880707e2005c26684f918761b8c2d443f187e21cbc398894e87e325e4399895085df092c12685fb0ae607a40f2845d07e20a7412f85dd0bb211a44bc89751122223c3a28427130225ac356866505dd11a60f481e50e861d1c445888d12f625cc3568665085214bc2ce896887e309340f481e5002e1a2c31483f1130217741c18977085225b222ec95512a217744a6842d0852253c4a584418706005a177c59d0a5d043e3fb810f16021cbc57d410f8e561ca457c406f8ae608542fd83f5044e01440f481e5018e102c207843f0aa2178426b870b08ba1104336866505de18a400b874d0f2e11a453e8a45021e01ba234c5730bf613ac1d984690e8e1cfc45988b1151214bc2ce83fb14d911a60008a5088bb1a2c00b845d04ae0ecc275893088bb117452a874114ad11763a2874314fd110649a8a8704ae29643a3873d15022a346c28016887f07a40f286f90d5a1a1449a8a87151e095c26b8a5909f61cf435b8a8c881707a40f285e30aa21ab4342841314e910166a8801687eb14f46b5425f87ea0934125824f04be25521faca851272096c12b8a8b0e8e29721f8c1e903ca18a43458987049a2a3a196c5a9065a01121f5c017187613b21dbc4db09b214720aac39d02aa069c52a825d06c7089c068415585c203640aa83db14fe2b54114836304e2050c4f6415581b20edc0aa83db8be20b841e1827100aa050c09e8013016e089c498843114e2000453343c3928a10c45688001159909c62b982f90d721af40bb85a482ab0b8451e8ab515aa0bd41388a9d061e0c345bc89a90d72055417c43b78be6083451e4397844e15b402882e114361f2460a8bfc872712b4252841f0a390e3e1138a8885a7136420f84af010d0ade24b82b6825713e400b40fb82c204ac65c40f7811e032404440a981ce370c3d5811a80cb02a403280f711ee0b4a054c0fb09be02a207dc06501ee03ec1c7841d09520fb41c983f9161e0e5c2328b0c872f115c239869116250e4e032854907aa019440087dd13950e3e07b84d30946019407d83f908b22c32169c06501f617bc2ff84e5167109e60f78db484330584234413787f22d4207bc0fb05a502860b081c480cb019407d80a10e1a041a050c42100c9019e499841c80cb0fe407d838f0a6a019400680a10bde15ac10c8587040e083400982791971019607d8549001a17bc1cb80c3014a029c1fc83b704520f0c0338995009e083c07d800d081e17bc2b58837107e0e4c4218c19102a1e3c64282030882019437a82dd09d600a43c4816a80cf0f0c027820f076e08a407d800d072e0fe405380a50186152420785ef0ad614d42c38837107e0e4c6378843183203dc1f588150f1e3214101844100ce0f7c22e84c70d6a1bfc09b84b7092a22021e1c397019e0f0c07d80170bde17fc2758b3887870e5c06880fb0a6a0edc114800d07f2030c2a4840f0bde15ac10c85870b060834360843f075220341e188430dea32121e1c0170ed21dac3548602876f03ec006839707f2030c20785ef072231da1d6c6a112b10e5e1cb8225066e31da1cbc397016e0fe410c80fb001a13642f7856b0a6a26542c3820d083a0fb413c887a8727083c1fe856b106e20fc4218c190f1e367c6848d3504061bd416e8393075237941d8439780a60e3e2f782f78a6a265462d883a833b06442c340fb81f617bc2b58411071e0fe46f3800105ee2d1c204805304320e5c13c819c872f00042f784111bce0bdc1f180170a9215ac5d186c1072e1a843b286f51b810e5e20885ef002e2d8c2a4873716d6221434a438f882217bc2a4856b071d03ee2f7856b01f610542a4838f994631444238c9881f703ec1c783f7018617bc208843e8723353c21f438f871e17bc06882f707f200042088b46871f17bc1fe80c30a921044638843e86d7083c51b433d998a005a17bc5630c0507fe20a81fe85e335fc32442ef89aa13ec335429d853a253c4a8873b12a50a7614e87470e7e260a14ec9790e7a25f212fc97f0e8e26120c9c193002d07fe11680950f3616e20fbc42d12ae00044b2411d87ea107c02941138aa217e441940978ac6178a044c25f023a025c43380891986312c13e8c5917b6232c22c83ac8113047404b836f0112330c12f8c4b04fa3164364853310ce0b84645875107ee229204bc1f717b61164089860f01120a745ed808904be047408980eb0e26025c15481170f6215fc4e541a9844a15b441640978a6603ac1b582250ada01440ff839102e206a408a87b1195a177c41e88df0402023c04b8207085610c4681833e83ff15b429983b1074e1b0c2f9891a8227044c0fbc11d04be2f6c1028713030208f417781ff072d044e075808902260aac0fb411384be1c4c075811d011215b402882f702be0e9c15082f106720cf410386c10f8e20dc60c811304020aa4112836a85ef237c3e28c19187e20dc17b436b871e06c41cb4205855605720fbcc950f6232b46a6415d85ca088a089cc911832044c100817118450476102825f02ba1c4c16e8089023a0fe429a856d041a138c23e858b0b0e) (ReplayFast.packedGroup 6 0x64c0054083820a094412a800b018a020c2f98b030d86069a041c2530016020c082825104aa06ca062c253044e002c041810504a2095402a80c5036717cc4a88af3085e2be2062c41907fa17cc2c78aea8107041412882550016031404182130d8e06cc2f98b0283671adc22940838492094412a8055001607a40f38083044e064e2f98a56818b002c2b681050492094412982070dea064c424822717ee294c49787e501160dc44d982e1042603140d94193801a372400b418b9986316413e4177836602f2041c01708320ff404185f307d22c42082c20700160e742b68213009e04141a48203183220dc471410989b6135c05e4105820a17cc005410580160e742b682070426013c08240c1841e0582046c39f141e29041a5873f136206b451e406f8d6e0cfa02fc39f073a058202ac065001707a40ed80550df608a42f8800b00be030425284a700de092c127824504c6242c484839f030627e41a8834b157a2b5c17e8275011a02b405980251be62d0a046c2290df610440de406f80aa1bec114800b00be03042f881e903b62a2c3e5859704c62a4439f8a85099a1344084405f8016023402a85f104521bec0f481db00be28245458a6f0f96096c037826302ee24e202fc00b011a01542f886fb03b60934125824f130a098c5ac8a43073e0e7402f84ec818307a42f880c1037a0fb420e40c1818205e412f842f16f6093c54240c181820934127898508562d62060ca8b14de096c215893880170154005870f095a107402a81e903ce0f9405c408d80aa07a40f381e503b6086c128824900dd002e06080550be208a426d84cf09ae0424046824d04920914005841119e628ec4ba805f168d04260c580548183015406084db09ae04240c5c24f04b602f40bd88ee8213030426b84db0882015408485f104520234125841113d22bcc57a83510cda2ac2046c5f114fe26e453984eb011a105406a40c1888201542f880c10e1e127425686b70316064c126824b04920a7420382ef067e0584275839f15f1064e02a85f10452293453f8a8905c213ac39f83b314ad062e02a870f0d6e1aec256849d031603042208109045207a42cd87cb049e1654037833f0fb2064c1cf840702c1064e52a88a314b614bc39b866914b105de02f839f09d904f635b86e702c901be170839d04521bec52e8a47188e030202ac5fb00aa08d409e821500de095c1d9819302aa13ac2b983f503d2079c0f281e112f22234445897b0d5a05dc0e541e18bf6015411a813d042a01bc12b83b303260554275857307ea07a40f381e50196014c138843103961ab459d800116c9072e2b9855103c217842d285170a32146c3178b3b14ce28b433681f315520f0c190832508de072a138c25703d2079453f8a3d120e2ddc0f986ad15aa154419083250bc22a74237807b0cca19b4692803083270554275857307ea1a142a885e30326032c1388a7f147a07cc56a832706422de43198a9c84e315cc1fa86850e6a07840008b3c83c3014c19383350786011403d82e50b3a0044673419392f2249c498873503e625f4193894480df15cc09e82150bf60fd402a823500de097406180d509d60e7c0aa88d711aa05dc57d86850aa2178c0528175139905de11a85fb0ae607a40f286ad0aa217842f1884b0cca282c0384155802e140c24b8500827b015411a85fb073a05dc09e806f041600dc12985a103260a740aa8af9160610bc3628af3034f05945704193802e05e41c1841b0a39055614e843908622b7c57e8af10d8a059209ec17700aa08d42fd81a704a2095c0f08155032604f4105892709ca1d044958491124504f60c982e107b604f421689410002250a0c9c2e11252251c105813c82ab095c12882e100aa08d42fd8155085e10e40c9820b027a2b4c0008ace827b014c1388143027a004c05b419394760004517415580aa08d40bb81a704ae078412885fb02aa082c51e8431032507860db8179083602f20c9c055046a17ec0aa820b145a000451c417785c20e7402a82350bf615cc0c9825104ae16a42d381670a2605dc2f186b70002078425d8acf128210e45664193846a17ec0f481e700de082c01b8253042e25444a58433129e064c4a4421783d2079c10b8aeb086a2be40c98ae0842f07a40f38439086e2ba456c819387d2005a037c21701a2097202ac5fb0ae601bc1ce82e100aa0934125824903260bbc0b38ac1086e2b12177c2e1073a07a40f382ef0476005c0bc83e9188e2afa177c42f08722bcc0008ae084772be42188adf00022bc20c9c2e1073a15cc22e893f07e2311c0b381799876005a02ac06f073a089c0f481e703ca076c02a8bed04a60944063892e80ab01bc11385fb02f2015410580c712390156170822700aa29344968439086e10c41ed8a49080a292a02ac22705ea311c13886af0962127c2578055027a01ec00880310326315437c84fb0826107c53c41938d8a08ea0bcc06f05c20e7411385fb04ae27f4523820b188e09c424f819282cf16a435c82f9093e0782037c16700de15cc10a85fb07ea089c20581790b52169c371817709ae064c12e83350089064e06c825709d60e7c0c941798ae617ec113821507ea059c205846900de100c0bc80c301b2095c21f84eb073e29743888193832629520bcc25d076605e427580c9122624c41db833c82cf11a4037822700a2)) (q (ReplayFast.packedGroup 6 0x279c037873b178216744f5406f855603ac307838d06e9010601e805500c605ec209804109b6135422f89e4808305ec27d84b10d6e021c4f5873b13cd00f602a8413007a05ec22f89e916be136c23684fa807b01542098551044e29cc2e9871111fe2404005817b13d2021c24f84af0286050409f8ad3007a009420382e5006600bc5e08c4b04fe341415a403d83aa00f40208b1c80ab018c02a806f08262d8c5b784e50df21c94395855116da2dac3df8ccf097e1a542bb86e880df002c2f987bf0aa2153437c841316d21d0439d874716e22dcc57b82d90d5a0eec3254063802e05e4220803789a2132c01b80558df617c420a8b6e806f104c01b85510f7e17cc0bd89e8806f1be422b8b608017079c0f4800b00c617cc06280370106022c1cf805f01b201bc02a80ab0196005c20983e91639032e2098b630e662dba055c39907da032a02ac08b073e015401b822700c6093c06a840f0156022206ac1e903ce03542098a790e6629c206ac01708260fa4530408b818a020c02a8037044e018c005808b04b2093c12d81cb14ba058437c806f0aa2304c06a841314a503560e580cb880a071405dc4d9083d022e2f980bb14ae2c14126895101920584037808b080a2be408784e509222b82045c5f312a22bcc0d9808b02f213444e740bb849606f2041c03700a2089c005856d0be61b1c10685351ab500de00580cb04b20954041839d041a00da041c0cb018a014c068800b0ada07a40f381e503b6020c05d8161087a00c40cf87c68177015406280d1046a014c06a80bb083602dc065825504b20e7c2758155039600dc0f9862d158503560658255018a03440f381e501f6004a041c0cb04b2031402a8063001607a40f386c301060f94006408381a2106c0b2810501aa05e40aa8082820b1c9439f8ae481ab2cfc3938ade8197015411a800b0be6018c28e841b01aa032c1d984eb02aa04145bd835f06d22b5431689ec81970354128800b0be61b1c10682e11482283c6b684bf0195035606280d100aa08d400585f304ba084c1ce86c705c22b144a88b030466085a062c00b018317cc17b408d96a61cbc5ae408382c201be109804480c70354046806f00c608940628083001617cc0aa83fd06d6096c0bb800b010601bc04680c10be60ff41b5825b04b2035425d84bd002e079c0638397129625bc1a186c30e720a84381896c81ab023403780c50106002c2f983fd06d6096c1078a33124a10bc51a40c1811a01bc0318225018a020c0058227041e030406a810907fa28cc492842f025628d2060c00b00de083c0468083032613ac1fe8a34811b002c204806f80c6089406280830016089c02980d1017a02ec0848009002601fc02f8139098206340b080c103561b1c09d8a2080c7031404180550016069c031808d0262057c06c85f30882051410683b300de09740e285c50b7e136c27d81ad067e0d0c0a181e105fa1b0c14841e194ee24dc2178a82835b12fc3748617035a2224443892f126214bc3a28643126906b630b81e903ce06b41f28a66835b10bc45388a90c5e29820afc00b010603140d38063011a04c42f98441041e05165008a051406096c217891c826305142f983fd0261051606c8044826327fc536820f04b60112046c063034e020c005856d018202341fb84c102621b1c503813b8d6e1bba098c14902c2057c02780290275030610680c0811b018c0628083140227fc04689fd04ae10ac48e408d80160ff402f4063834e015400582350ada01440f0839d00c6052402f815f041e00a410087c90f1e06b2031c06301ca07841ce8055046a0144005856d04960934041846f041e08043e2806f011a051417e8cc300521dc2046c39d067e14d4360856d00a2083c1008c19106e0ffc2c5406f8d7a01ba031c1e1073a002c02a856d046a092c126808300c6331c6c1884905ba083c02f8045067e1adc439406383c2069c00587c50f92286460a808d041e017c0058055049a092c031823502e211aa031c1c5002e022429a8062811b078402a8235049609340d3808d0f921e3c02880550016079c0f28215038a005c0988088842b0e740a4805f02be00a40d6c3ff00d102360f0839d049e092c0d3808309b6085427d86bd0d6e0cfc0d6808d0e8e1cf451f421589b605c45fb87e503c20e7402a8235001617642e9824f04960314041870b042a0b941558bc4842b021c24f814302720cfc19c86e9052107861258083006e093c125824d034e0314041800b041a083c0b08045088206ca0d3c0c500160e7c0d3824d0496093c0aa81b2834f0e7c0d381cb89d6055452a41a78016096408241938472005a062c08300aa002c2e585dd018a064c12e81a7037b04141d941a780aa03142ee808300161b1c10682e1140e27ec35b86ef093e0be20c9c0c500aa17742e580830016064c107800b0be628120c9c0d9020b17cc275815514fd03160628363018a095c041800b041e089c01b839f01a9031602a85cb001617cc06584410189032e0f481e707f20f9458840c58016020c02a85dd0b96097408285f3041e031449480cb0765041600585f3010601542ee85cb04ba103c1138053018a0ecc2758a3d03e62b54192807b06ae00c2062c6c7041a064c52040838016094c12a8251020a031404182130d8e17cc4a88b03042e064e35b8dfa818b0414124825104aa) (ReplayFast.packedGroup 6 0x13e425d840502aa112c5958b0b0d861b141fd80cf07d501b634583e308962ca2031c3e30019011631481eb07d100de022803719e9011603180450b5a041a01bc045006e158c083856103da018c209800b163e1a143458017163613ac39b874516422b6c1dd833306622a5c1438c4b01b605ec0d881bf19ae245a031c045082600dc005822700de0194304806d0ac601dc2e685c3010e23940318b2280ef104c530406f808a00dc005806f05aa02e2037c53d044e011420980370ae601b403786f50b9a229c4548c5518fe152c156861108be2c1a037c03708260114113806d001617a4043806f007a241447283e3002e1a5447e872b120501be02284130df2241463f82ad05822aca036c5510b92171437c8a7880c71be401e4055894e215a022c2d302f600dc21085cf0002089c4da40418fae308464a403d8c2e3154297855b0c1100de02a8037008200f40368cfd008a2c4458e83f900c615cc46d84c500de0b84567406d807a01140368037008213942758bf9169901b601b804100aa011421a895f00aa011401b804109d605ec0d789d880c7011401b8041086a1bec0bd81fe80ab018c02a8045006e0104275803d07f22d1c217896b02f606bc4f0406380aa01940228037008213ac01e81650d860adc02f86e916ae10d44c1806316fe17741c740638e6606fc581405580aa15a42b986fb082a08b44014055808a00f402a800108262d1a02ac00100a9017e25284ad083d015601b8041084e10d402289750016011c06e803d00aa087c0364055808a00dc02084eb073a06fc5794045806e010401e84330e7610b40228b1500022d2a022c03d006e01042198747085a011456c800115cd01162f9803d006e0104219872f0e821cec3a3842d008a01542f88573087213ac19985a703ee06d402f817b13a1017e01e8037008210cc21c85f303ee14e43124055801601541dd82d9011a2d6c589813d169101565768ad915de04f457340458be600dc020842d0e8e10cc275803d008a015415b8ae680ab002c16b83ba808b1b8c0b184c2806f00f400b803709f212ec02a80450be617c42d48573098a087c2d1844b018e0fec29c8b0b08e2259a022c055002e00dc27c84bd02aa00f411381c1056e017c063804509da081c2b688490f8a0fe429a8a1919020f3a02fc41312e9015600b803709f2127c24e800b073a015411382e105f2293402f8ac4806f005c26784cd006d01562f885f30ae6005c01e800b044e015411f81dd0aa60eec03184f9099e13343df406385c20e7424e849f09760be426286c5158d015617085f10be615cc00b8055099a13e424e849f09760be426286c5149d01562f885f30ae6005c28e85e3099e263c27c4041807a002c020822700aa0e7403180750776077411f8a71085229aa03acaf108522ba2031c39d044e002c53f8af900bf08fc0ee83ba80ab002c01e804100c6015410f85f3026d015601e804100aa104c5a2405587f200f4005804100c60154022805f0be210a42b9887f163501b65c083e480bf104c5b14055801600f4020806302c2032402a80e100ea01b400581eb005e01fc67880d700be0f042098af080c7031c02a80dd008e104c58d405592f225cc21489688083010417080768083018c02a80410be600f410f84ed0b5201141cf80c9066a253a03bc06300aa01042f885f3007a0f0c03b821f065901de02882270ae6103c01e8167040e07f43e48c19182a1f6c5ce806f098a2f34144808880df311c35c885705f1018e02085f10002018c59f85dd00dd018e00587310e521c8c56f8b3b167a0b641e083bb036a0c9c4eb83611599015601e800b018e0fec4b480dd008e2c3a020c00b008208b41218a7e8083002c6a585dd16f608fc0e98077156900f601e840500aa010404180630bba352a031c083008200f42028b7b1a96020c01e8405008201dc55a800b00c501de1b3835d13da2b5426c80768107010402a803d080a002c04186f90116177411f81d305622ada045c08300aa17cc005803d080a010404582270df222bc54284d709f61aec35b8071150614f429c873d0e6a295454082d90d59022e0e48227047e22b2041c0550be615cc020803d080a0fb42078551083e135c26c8082810f072411f4085800223b2041c17b013e226c4f987290e4627bc4f8859d0a5e2f0433382ab137d01be1138a66808300f41f6804109ae107a020c227007a0104000874708721cbc275896315ca06d40bd89de8083139402a804107262a2c37c87250e5615445448a870bc212fc0428694808300f41f680bb00821cac39287330df21394005817b139e27dc4fa869d07760c9c4e3835d00c62702020c03d07da010420f406383a608fa02ac03d07da1bec2f8842309ae010626c817b13f100f602a86f5007a17c411687ea807b0154031803d0be615cc02085510e16089c2f1841300de020c568808b0cda021c557835b13cd022e47d88fd177e2bd45b2873516ce12fc373859d066214bc5e08a9b0ce6098455740878aa223ec2b988fd177e2b44332866d0a5e2abc2cf859d068e2d9c57886c505b206940da897319ae0b9413f40838be61bd427284390e8e05ec04a87970bbe28643f483730106008430b86951a2e0842041c2a905560d345c7406f80c6015401e80410aa2089c2f9857308261c4437a82dd02f6027c03b8899177e)))) (q (q (ReplayFast.packedGroup 6 0x1a0c5c5411d89d6047426c89d682630144228802d00b61e940808111850e0aec03040e581ca03ac088411f802e1b04361870717a5043e0288cde82132e2c2a887130912188a082c0510456065a081c50d0c7503a606e800b0db20eb400580d501ba03a401f868308b614d4081844d005a2f82081c00b01aa0374074803f0d461a7c22d875b06de0b145ca8c6503be00c402983e9026a23a45c340e981ba002c36c869112b1038e6e18d8081bb035406e800b01c601946a240e381c603a4006840f020611541ec80d510021f746e140e985ca059406e82ab020603a422a80e300161a4406a81050db20bc414081d904cd041615580e9039e1f543eb8cad17c630841ee8d31023614340b8820d1962164406780bc82071154071800b01ba1a441028d8105be121c07582ab001a103c17687b10f5a2f8c6128d7307bd038e06a80e310022fdc6a640e39946038a07dc7a500e5038e06e800b01aa351422a8d4d0f8a30fc33a40dd8a960b945e540d581aa21a43ea87b100161b5c29e80d30a96117c15880d90d061a840978c0701b7187414b864c81b32f7c17881c70c39035e2a483d481ab2f8c1e4800b01a71a4430b8d54819731444238b9e818b1544382867881831b0417840bb8a7a341a05ccd19069902de2728476816b1b6417840ab8dba17e43b240a3819e086204fc20f18610276227868708f60ef440e4099844a07f204bc4e7089611e204ac44b11cd023630e82970ce1022e30e8297031d021e1e488090f6a055a041c31506360a04360864680ff150469383d480ef0a242288307020501be299802908a201ba03ac6170d2a345a039c0e91b7500d629f803503a1019e30b8bdf00ce1932038c151011101be1ff83d280db185c34b829880cf1a5422682a080bb039c22687850ffa0f4201ec6d1181900de02781d711a100962b6820d10910076606879517ee00466638d4d05ba312c0c5400f802e124a005c00b006e0074012805d024e2f6c073806700de014c0678161007a01b410f84ed00f611bc1fb800f002200cc29b8451142a21ac49d8a2319ce14e415a406d807a009400e8bdb069a06441e3403d804a019c0378161006e033c029801d02522f6c02e800b0c2e1a54036803d0be601cc28a85270a52326c03a800d081e01c42e0835716861cac5a040758d2a185c0b284870cfa0afc0e987e280e701bc036803700ce002c02e8053004a033c0b0803d0ada17cc2a8801d0d2a185c0948bdb024e005c039820700ea01dc5e0852f05560b940e482bf0cfa22ec46288c3090e0c8c19587450e6e2b8a03bc05300220f14274887480eb14c46e183f9033901ce029801700f6003c008862f1b86003424987f3081e115408f403d8aa2087c2b9807b07ea003c008803c80df019c00e805d00de185c34a80c11bf901be00e802502d22f6a033c01d004a2f6c073805d00ce00a40a9831300de0a240cd406f97b6054c03a869518962f6c014815a80cf002c012801d02520eec1ce8bdb006e017403986170d2a01b42a8806700ea0ca42b9802102da059424383ef08921bb46b7817f00dd01d62f9820d07f2370c36385350ff501ce012801d05922f6a037c3c51ba101b637d85f1082208a419b85b880cf005c38881830836137202ec05d0a961be43a983c910122f8c3da88690b621d6c073815680bb152c02e86f9004a007401b82a9172a117c1e482c5100220245f181d30fba1ed443486630a12175c02980cf17b602dc07382b880bb009400e8128804b017416b802480c714f430b8d7080bb002c1e08025804a00dc02e8ce300190176275801d002e0e7c02e8025006e106c2e585cf15fe072c1af8369158618b44e6405d804a13ac1cf801d002e00dc00586fb05aa181c00681ed07822bfc26b8dae804b002c292817509d60e7c00e8017006e002c57c89cd0be20094052823b129d00960ba89cd11aa235c57c800d00ea2bc4218894f008e038c039809d0146026401283b7027e0632022c559012d007601b801d081e018a00ec05d0d16007437c854b0c1a0a8a00ec00b003a017402283e30aa21a2c2728077006e003459d88eb00ce2ce42f9857300da18a42ae852f0cca199c59f85e1155202d41b389d680db0b4416c8aa915be0d4c1a78b3f0bba299a033c68b167615842e585cf0c522cfc53382d106ca2aa2022c68b09ca17c40228b3b07162ce2022c5f10d16139402282d516ed0176272801d00ee002c02e806700de01fc62a85f10c0e01b203fc8fb02ca23aa03bc3e311d901be2f9860900db2ce40b28b6280cf13942a584570d120f5c6378ce080bb007427280370a76017434985610aca1be422b8b39001a23ac4768b3f165e17c426b844700e10176272805d0d122d940b28b3a80bb14ec27286170a9e0f8c00688eb11da159c29785c107e6019a00ec03700da018c01b800b080a13340b284f9093a126425d806f0c2e01dc02e86ed05b6007203bc6170a761a4c5ef406f8df213ec22b8467166d0076202816500ba01bc26684f90936107425d84bd0932055448686b118aa0ca4470801d07f6033a037c4cd09f2126c20e84bb097a12640b2840502aa07ac0f7803901a61ac400e805d8be60fe43048b10803b0594266853d0ae600742d185ab0b9e02dc0db845908ca05b459a895d13460174586406d80da0114037800c808b1594022406f899a) (q (ReplayFast.packedGroup 6 0x22e02985210e1208f41e48be310d2117c00a81b30cbe327415480390162048c550406b847a1a1c5ff8dad05520604139406987922004022860d1712011e00c803b0a86151c11e81ec808b005400c86d7079220044048c250f6a103402383e30089011e35082f0808b117c00a8bad026a2a9c59a8a99116a1dcc1b7830906ee2b7200cc03b002a00640228685008e117c1e4817d18de2064034801717b613ac2438b7480d336b416140479786011600c803b002a14f40b28047047a15cc22f83c9008a05f4404817101161ed418c4047802a006437b85f107c62f6c02384eb074201a407781ce80d300545d680eb0c220b8c137868111061d2c3a486830d82070a023c2a100d621e200cc01500d21a14023845f002e2f6c2758019167501a600a8107007601a4048841b07922004612809d0ee61d6c1b7808d01120ddc09584eb07422b7a048c0151b1e041a034c015009e00ac04883fb0792026c40087730f16082c090806881230054015810708b60fec09a809b161a0234664403b80a2024401d85f90e12031c1e4841310121e746bc83e30762005c0be876c818f0244063403b812200ec02880db01b205cc064845f0a962f5a06cc01517b61a1427286ab01b203240aa804912f6038407cc1e50265036e01d8051002a041c207804708be152c1ee88090f3a35ea06cc0150111011e2258046812300ec2b784150a8e183402880150a6e07ac35f87951af500ee01d853d002a0244063845f0a960f740be8801184a027404540c780a20054083840f08be152c1ee88090f3a02ee6bc8088813b18440758015175a103413782dd05c632e410f864b068100ee29e8015175a024401d86d701b600545d680eb0c22366c28382dd05c632e40ef403b845615bc20a80150dee17c401d8bf5061502460288015018e027422f854b0826024405cc173011102760638051002a10542b7822b0392043c04982dd040e082c3cb879d197a213c6d083a90dba0cec14080f918b100ee22d85470cc21bdc432401588be00542a581a2802b005401d80d4802b005401dc0b90791005600a824102ca117c1e488090f6a37a401d823d0ae6011201dc3c918a2211c4008c250a7a00542b7817d0f6e036200ac0e7010e152c2da8241001a103c2a5802d0bda039c22f83c910121ed400a8205022d00561e488010f42309429e802d013a039c108861d002a1a840c3810d017500560f382410792200461282110c3a117c40487b51bd2314442387a10a7a00b4006840f013a005c0738da5002a053c27583a50033122459740158ae608f429e800d019e049c1098129002a002400c803b18fe15342e38bed05360b3a109c053194d0846308858c83cf0904006840f009e079a102c2a9055e187427e41ff81ce00b441a8dc2825f0b7427082e680df00a4073883500dd027604e812f01aa0ac4102412f825e01940ff844d1b863364108412f83fe14f432587c10c220abc226802d0efa0a0417886830a9604ba102c535074504be22d847b108204ba0ffc20508b6113401681ff01fe033c016844d08b6152c09a83d507c625744008c6f0fba20641e684350c8903fe6178a1d01fd07fe0a981ff14221502108c45b08f611e45fd8c2f09be1b646c54205840a0144016853700b9081610280e7005a20a46e1420588b6039c108820481b31b5c06c4211855e0144108409d88b60272108c45b01ce1134016805b0f4a2074080847b05021a0c34480ba840b045c12387b0828f23ac5df40bd841632ea023c6870b5d011600680bd008e01141f2405980b2051a100c4e502aa058a0ffc029089a18120ddc2e30375061e22886d7030d07f65f482e300f107ee2b783910b6d07de34a819283e7014401681ef8f0a202465141ed8ae617e416341eb8a6e183441787c50a2221a442d868708962ffc31e863904ee0c3c18241e986de013c1cd41e78a9602bc2c441e1846e08c40f841df85420d020eec0c717f9076e20784151559075e0058225045a044a0eac2930069074e3da82ec804f152c158845f004d074623a83cc81bf0b8c06f41cf800208720e5c459106104ee18f8cb8804b152409d4011804a00420e4c22b11f107160a9886c8383151c359415f889a057a0d4c1a9047906fe06e8296837b15341a241b7919a03720dac86b01b901ae03586168367184414a41b1802e36e20d7c2af1a2d02fe05f80dc835b22ac06e4139819604e2089c573022506ae146800c81eb032c07a41a784ee07ea0d2c2e31195067e62582fe833b032c311419b819619e20cbc0cb0ced064e065867a824b00ac02684591062200440487dd100a2ea409241918fbe0c5a0c6c02b009a20143fe880908260cba0c1c281009e05fe073815300520de401482e882f306643e4417788f62874080413181ce04c20b7cc4b0576330c13d416d822228520b4c02d01f903fe0a780fe82cf18846bb40cb8196002c38985490ade1bd42f884111b81058e1d08b3915be09640b7415f802e11441c0415b80ca1f3a0abcc4b03160b740a8c2290a6e112c5c24145870a34642eb403797ee00da0a1c06501a9032e38283850dea1c1c38284110a92032a0a0cbd501ad04fe30a87d48083039c06e82ab00821ea209ec415181904ee11684170b790186073853707460e241548a1502f6018209cc017084a1d9209bc4510a6e044431f86410c1e) (ReplayFast.packedGroup 6 0x42f5816280430014075801f000e06940048051004216643ea85df082602ea010c00501d6154429e807501ea20e45ed8455050205cc3468266800f0014004801f000e314c207841900422e2c02a868302221dfc286865c80430b8c141801b0faa2f8c002828305c6103c07385bb00020d5401a4007800a039c004801f00a200845c586830d2a109400381110a6e1144362885d0c81008602880e705c60a0c00d805b0fa9006e00280e709c201d41334009800a007c00c8025057603cc6258009034a219c0b786f10eb60114179828105262f6c1c28411100231bc3e6880d0042006c1fb8403080215144158b4e8043001406180d1019a2e4413484250335006e002801500a600c400b8cf300fa081c0a4813b00360c54360842507321da2004c0050042001400a80e7003e00942a48c4b057615bc00c853d0d2a00b40c98455008e014c1ee8801101231443e6880b0f6a211c6f480550802104402f85b7044a07e40fa83950732020c0a781c50012084a02fc0150bd617c40d84055800a0aec34a819308c2118c29e80f31ba22ae2023c0e703e500962b780eb05c60094142860f0a6e09b43ea85490a21009600280eb003e006401285bb00620b8c30b853d1072034c37682810d822f6c1d08385082213ac4008c6f190e1f3440683f7062e2e441038cfe808b105c6278104804b0b8c2b78549004a183c09f84e0804b001400f8019004a152414180eb0c2e14f434a802d008a11541ee88010fba30943d08bf317720f3c067812907ee07340c74045800a007c34a828305c603ac0c982a90d32099a01ac005005a03ac0af81930552040468a8266804b0b8c028817910bd007e0028025003e00d45c5857300721bc4022823d0086044c2fb8628808b0014012801f006a15440ce845508962e2c3418c5f039500e60028020806b007c00c8039008a035c4008c6f0fba206422c8c8907ee00d2022c005007206940a0885e8073001400f802181ce05b200fc005004a312c15d875b01ce007c5c580210d0600b4226827b08b20a040bb401f800a009415d875b0ade007c22c80d70a9220044048c6f0fba2fdc3d087b5103237a401c83f7127a00b40e886448073116400c8053005a113401c80ff019d00e6073802d089a01fc080830d038a0c0c695401f800a009415d875b00a2039c016844d0332016c3e487a510be007c1808100804b001407582e3004a0a14307826d0faa2f8c01c80450fa6314a022c025050a0b8c075860f04da31ec3ea4039850a0b8c075860f04da1f545f180d6806b025c3a84025800a00640128573065200e40028025006a11642b98045020e0154159805f03763152022c01502ca06f41f04035800a00941948573003200d401cc23d18a6010c089821302ca17ac100403580a21134016836c804b0064171802508b2035c4008bf710be0f8c08380350ea2100420e84a5094e134c17d8aca806b001408380d718de206422c861709ce36b411186830552066c0c9898901a6134c37085f10256058a012c28301d600b46e3844d0f3e1e94340857f17e60f4200cc005003200940b78297006a14cc6664035800a009401a8039021100ee5c58489033900e60028035004a00640b782970416330c62582bb11a215243e28c1918a21f6c1ee8455169e1b144698b54806b0014012801902de0a4c14b820b006a2e2c4508221089605f45144035800a009400c814111a1009601a82850c1e0094075856d03f9009600280350c1e0a1401280eb0032013c10582e304da1f543408cad0fb602f411281130d8a01c418e4035806a0dfc5d94035800a00942a880eb003214f4171803500ea03d441c84550502099c3ea8cad17c61e2428583dc806b0014027802501d6006401a8c53081e00ac6e54035800a0492013c0150b16161c3608ca4804b013c0c48d3a803300640a98027004a00d43d240258052039c07e8281004900d62bf8bb2804f0064039879f18320d62012c005033e0b741ff809e803300a40a980e7009e01dc00280190c2e008401282bb030609ea012c04f0052184c07d4019800a013c00c811102fd006600280190576013c057854910020f7406b845503ed00660a980e71a760a0c3e287a302d1005606580058032117c2a583dd100226ec0128005002a117c2a583dd10022fdc00c80dd01d220841b74025802a00e4002c025002a117c2a583dd000a0ac440487b5051e0222012c45f0a960f740028c51108e2f8c43480190ad61bf40e080250a12021c00182b1004e005422f854b07ba20243da88010fba0f3c1fb8860800b117c2a583dd100200644dd801508be152c1ee88090f6a20045fb8019175a09941b7839b000a045a013c45f0a960f744008019006a00ec01389bb01d100ee00a80350073117c2a583dd10121ed44008019137622d43b940358032117c2a583dd10022fdc337845f0a960f74400801917ce26ec00a845f0a960f744008bf703d20062013c45f0a960f7440487b5004e0ac40bd8118804f0054153804d08be152c1ee880117ee00641cd89bb06dd006600a801905620354306845f0a960f7401388090d0e074a00cc03b0032011c022845f079231bc40c8be310d201a44e1806b002e08f40f6854d0aa6148438485f9100230943ee860d002a14dc2eb805301161a0c300876d05160ebc1d5803917da07c401a81c703a9))) (q (q (ReplayFast.packedGroup 6 0xac1fd82a50025006e001800701da05640c280588027001400386170a7a192c60e86d500ce1a0c05b4011800e000c002801f18a6004400b8551047a07b4009801d09d602142b980e5000205b40a34013800a000c0038015003e08f400880e5104e1e943ea80250222004c00d4025800e00146ff401f800a001c00880e5005a0e140b688010c2e14f432586950c8e1e84033810c803b000c00383a70302033c050401b82d605340b44013800e04ba008c005000600442a8823d18a607b420784e508b206e463788190c8900460968003000e0014008821f00a6033c0b0801300f609e41098033005e00e40f0853d0c9601b2008c007000a0394014804f1321000e2098007000a000c00f817b00360072001c015000e001400f800b0006109400b822702f606540554003800a006c00f800b000600943f98c190021000e00280070036007c0d3817b001603540ed844b0a6e30343cb8a19187e0f4400184590235007e00a8007000a014400f8017006e00d41d484250c021db43b4856d0bd61b0420980410f2a37545cd4035882600ec2758035006e006c00f8bf500a20104630822e806b005401b801b003e2fd400b803b09d600d40838081082625ca01ac007007613ac01b80350036007c5fa8051081e01043c9880d007a287c3e7403d800205cc00b8035023900ee00d801f17b500de00d801f17ea01441158415012609ac3cb401f808600f401b805107f200943f987dd0f26203c00f803a8087006c01e803700ca022400a85f309ca006c083806501920204024815512f203e4634403b806e019401d403d806e103c01e87970f262864406803f004b001c002801b13960a84012403f89ca31e201ec051006e019420780408077006c0444037800a014401b857300761c64112803d007e1e5c62881ca807f006c07b403d806e006c05c403b881e00ec3cb8c51037100ee20780370036014405d4037800e00d410f801b1972105401b84e50be200ec3c9880d007e148c21d403b800e00dc20a8035045601440498d7901860dec2764037800a001c01a821f00361ecc02880e519720ea436e8343067e0a0415082dd10e2183c03c4035809a010c01a8007002a001401d8017006e010c00584250156006c01e403b800a010c026801b0076089c0088c0303b900ee0028043009a03540eb81dd0f2e28645d44037800a010c00d80370075010e0038005003606343d94041803602ea01fc4e50be2110a01ecc03002100de01b87948047059c259401b800a039c00d8023001605ec2128413008e00f462583b5018a303422a82a9188100f602b8007000a006c011800b084a037401f4023800a04c40038005005a006c07386950046104c02881ff03de1794309806300ea14343ea8c328047001c148802280370014030801a807705ec09e4035844e077200dc01b000e001414880230016009634880b48047001c0028816803f139c0648173088a023c11287908037014400d802d0a6a017200dc04100720014003801508b2192c29e861700820144073805b033200b422687a50f621f2408086eb022e04543bc828102920aa4130817106860e5410380988033003428e81ab07cd001e00280070016006429a820d05c2006c00b842507f215b423e80268037001400382e10032083429a800b00360fe42b6847d114a162c34881bf0181006e00c853501ce00b422683d10ffa28643c3883b0a82040418882088033005400280190aa2001c00581130bf22f7400d80ad016608d420d8419003e008c00b842502721db436686db01e200940188bdb070e0ee416680c4804b001400c80070016044c11280d50a6e0b84027820b0ff2175a011c005002a007c00c8007001615445ee801b0002044c05980ad081e035422c81b9012a0a944008c9d184a06b200fc0070592035200dc015000a0064003800b0aa22f7420782e102f630343cb8795197a2fdc0d68a1b1896142c00d83b508aa00f200dc005002a001c0bd8019001615445ee840f181a1e5c170879517ee286c285814a80330194002801500361524003800b084a005c00c82e101aa08a42b78537070a10444008c5103c61f745fb88470f5e16dc68e83cf0bd618ac219876d17b6268459d401b80ca001c170815101a9006615e8143000f0014003801b004a154410681a50032007c15d8b8b02de06743ad8683084a0a045ed84550a6a1b2401183a10321007e00a8019002e001c106856d01d6007c29986c9050a183c2cc80df0faa1a041cc883d10aa161431d85eb0d061cb43b6401f800e14d400280190d2a005c00d81a5000e08342b683f908fa138c0134019800a005400d81a5000e08342b680250aa20064018801f05762e2c0b7819d0eb61a0c14084550a661b2401187c50fbe20ec0d4820302760c5c5188585009601441cc83f70bd601f41ca80a50a39008e628885902060f7200fc00701d6007c2258022803f001400d81a5004a001c30b801f0d220efc1fc847c803f06bc111401b800a0094003801b0d9204dc14f885a8037001401680070a6a00942a8801b17160674341869508aa11345f0401b804a001c1718283003e076400d402580ca001a010c7f318de035a00fc5351b8e11340168a12801300140cd81970552334a003c005003e00242a8803b000a007c00380090ae6005c010823d17b6314c021811309d6) (ReplayFast.packedGroup 4 0x1b7462882290ade04e442387b8802303ac431400d87c6003c0018001000e0014005800d081e14dc0088549002601940a286dd00a600c465c821f0452056c09c807b07ee17ac06181fa80270af4007401180060034008800f000e0014000844b0a6e116469180bf02ad004600780210699003e0008007000603a2005c00b00030054001801f047a0064029800f000214740d58cca801f001400c8013002e007400884eb084a000c00a8007000a0ea400f800d0832009400d8013002e1da436786df0a8a003a008c007000a000c00f800d083200441fc80130052047c00b8b3d172e2c3a014c005002a001c0018019004a32e4018801f047a154400982a10d2a03d441c810b05e2118c1e586d30dca10640784025800e0014072816d000e0014009801f0aa2004407286170d2a0df40044023809e01ba009c00300220064029801f047a004c20781b9100231bc3ee880d000a001c4e5803f0d22038a00fc065002100660028007002203945494013802a000c00c4011800e000c00282eb00221ecc00d8013003e183c01280530f9e14dc20184010ba2314c20d80f1004500960028007009e0044009801f01ca357a00fc007000a0682009c007000600440098053006232e410f87cf00f60fdc06180cf09ce0f8c006840f18da06e2009c01108b2)) (q (ReplayFast.packedGroup 3 0x15b400a4009800600245c68000801b000c00381a70001000e0048005002e003400a80010006004c003800b0036312c06282a9076a115400780a902e205d4051400f802a008c007401b836a000200cc0150a66003a00ac017000e004c00a800b001a02aa00bc009000a002c2124013802e002600380050012004c625818b003231944374019801600140068003001e001c22c8009155a044c05680a7054a00c465c8b928027001c0008009034e0572008c0010022003a004c001000a004c00780e7036a0d3462587f30fba324440d845900121a0c6db4013801a00142a8400d800e0004002800b001a15240328411070a) (ReplayFast.packedGroup 1 0x140008007000621ba002c009001a03ac1658010800300040028007002e002c007801900260054001820f036e312c0c58c45183220dc1ff8026801f))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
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
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u36 := (R u40 (R u35 (R u34 Z1819 34) 35) 40)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s530008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5319,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,Z1960,Z2888⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨Z1288,Z5500,Z1288,Z1288⟩,Z2274,Z3051⟩,⟨⟨(R Z483 u12 12),Z4636,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1505,Z5747,Z1505,Z1505⟩,(R Z2486 u104 104),Z3235⟩,⟨⟨Z758,Z4898,Z758,Z758⟩,⟨Z1590,Z5873,Z1590,Z1590⟩,Z2749,Z3325⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u85 85),Z5371,(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R (R Z2026 u99 99) u104 104),(R u113 Z2933 113)⟩,⟨⟨Z333,Z4322,Z333,Z333⟩,⟨Z1333,Z5593,Z1333,Z1333⟩,(R u109 Z2318 109),Z3090⟩,⟨⟨(R u76 Z604 76),Z4788,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1527,(R Z5766 u36 36),Z1527,Z1527⟩,(R u113 Z2513 113),Z3265⟩,⟨⟨(R Z799 u12 12),(R Z5149 u36 36),(R Z799 u12 12),(R Z799 u12 12)⟩,Z1622,Z2780,Z3413⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3817,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1177 u85 85),Z5413,(R Z1177 u85 85),(R Z1177 u85 85)⟩,(R u40 Z2054 40),Z2972⟩,⟨⟨Z352,Z4446,Z352,Z352⟩,⟨(R Z1390 u75 75),Z5654,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u109 Z2364 109),Z3158⟩,⟨⟨(R u109 Z659 109),(R Z4839 u36 36),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1551,(R Z5783 u36 36),Z1551,Z1551⟩,(R u113 Z2557 113),Z3281⟩,⟨⟨(R u76 Z821 76),Z5243,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1657,Z2816,Z3517⟩⟩,⟨⟨⟨Z268,Z3850,Z268,Z268⟩,⟨Z1236,(R Z5465 u36 36),Z1236,Z1236⟩,Z2218,Z3024⟩,⟨⟨(R Z404 u104 104),(R Z4556 u36 36),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u21 Z1449 21),(R Z5713 u36 36),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u40 Z2444 40),Z3201⟩,⟨⟨Z711,(R Z4865 u36 36),Z711,Z711⟩,⟨Z1569,Z5827,Z1569,Z1569⟩,(R u84 Z2672 84),Z3309⟩,⟨⟨(R u84 Z1011 84),Z5281,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R (R (R Z1865 u98 98) u99 99) u104 104),Z2835,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1080 21),Z5326,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R (R Z1973 u98 98) u104 104),(R Z2892 u104 104)⟩,⟨⟨Z308,Z3992,Z308,Z308⟩,⟨Z1307,Z5504,Z1307,Z1307⟩,(R u76 Z2278 76),Z3058⟩,⟨⟨(R u76 Z497 76),Z4718,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1513,(R Z5753 u36 36),Z1513,Z1513⟩,(R u49 Z2492 49),Z3246⟩,⟨⟨(R Z771 u75 75),Z5058,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1596,Z5879,Z1596,Z1596⟩,Z2758,Z3372⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1144 21),(R (R Z5375 u36 36) u106 106),(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u40 Z2033 40),Z2946⟩,⟨⟨Z340,Z4340,Z340,Z340⟩,⟨Z1341,(R Z5612 u36 36),Z1341,Z1341⟩,(R u109 Z2322 109),Z3095⟩,⟨⟨(R u76 Z610 76),Z4795,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1532,(R (R Z5771 u36 36) u106 106),Z1532,Z1532⟩,(R u113 Z2517 113),Z3269⟩,⟨⟨(R u76 Z804 76),Z5183,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1636,Z2784,Z3420⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3822,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1209 84),Z5445,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2133 u106 106),(R Z2995 u106 106)⟩,⟨⟨(R u40 Z362 40),(R Z4474 u36 36),(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u20 Z1412 20),(R Z5664 u36 36),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u45 Z2386 45),Z3176⟩,⟨⟨Z671,(R Z4849 u36 36),Z671,Z671⟩,⟨Z1555,Z5793,Z1555,Z1555⟩,(R u49 (R u35 Z2587 35) 49),Z3288⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5258 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u34 Z1730 34),Z2820,Z3524⟩⟩,⟨⟨⟨Z272,Z3855,Z272,Z272⟩,⟨(R Z1257 u17 17),(R Z5470 u36 36),(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R (R Z2239 u75 75) u99 99),Z3030⟩,⟨⟨(R u1 Z414 1),(R Z4568 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1476,Z5720,Z1476,Z1476⟩,Z2454,Z3205⟩,⟨⟨Z716,Z4871,Z716,Z716⟩,⟨Z1573,Z5831,Z1573,Z1573⟩,Z2681,Z3313⟩,⟨⟨(R u84 Z1018 84),Z5288,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R (R Z1870 u98 98) u104 104),Z2839,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,(R Z5363 u36 36),Z1096,Z1096⟩,(R u40 (R u35 Z1983 35) 40),(R u49 Z2908 49)⟩,⟨⟨(R Z322 u3 3),Z4036,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1321,Z5508,Z1321,Z1321⟩,(R u76 Z2288 76),Z3079⟩,⟨⟨(R u11 Z531 11),Z4760,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1519,(R Z5757 u36 36),Z1519,Z1519⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3254⟩,⟨⟨(R Z775 u75 75),Z5077,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1602,Z5886,Z1602,Z1602⟩,Z2769,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3771,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1163,(R Z5380 u36 36),Z1163,Z1163⟩,(R u40 Z2040 40),Z2958⟩,⟨⟨Z344,Z4354,Z344,Z344⟩,⟨(R u11 Z1360 11),Z5628,(R u11 Z1360 11),(R u11 Z1360 11)⟩,(R u109 Z2327 109),Z3103⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4808,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1539,(R Z5775 u36 36),Z1539,Z1539⟩,Z2522,Z3273⟩,⟨⟨(R u76 Z809 76),Z5204,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1642,Z2795,Z3427⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3826,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1219 84),(R Z5454 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u34 Z2156 34),Z2999⟩,⟨⟨Z382,Z4520,Z382,Z382⟩,⟨(R u84 Z1429 84),Z5682,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u109 Z2412 109),Z3189⟩,⟨⟨Z685,Z4855,Z685,Z685⟩,⟨Z1559,Z5807,Z1559,Z1559⟩,(R u113 Z2612 113),Z3293⟩,⟨⟨Z934,(R Z5268 u36 36),Z934,Z934⟩,(R (R u34 (R Z1736 u33 33) 34) u36 36),Z2827,Z3555⟩⟩,⟨⟨⟨Z284,Z3861,Z284,Z284⟩,⟨Z1262,Z5483,Z1262,Z1262⟩,Z2245,Z3035⟩,⟨⟨(R u65 Z441 65),(R Z4580 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1485,Z5727,Z1485,Z1485⟩,Z2468,Z3209⟩,⟨⟨Z724,Z4875,Z724,Z724⟩,⟨Z1577,Z5836,Z1577,Z1577⟩,(R u49 (R u21 Z2699 21) 49),Z3317⟩,⟨⟨(R u84 Z1022 84),Z5305,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u109 Z1906 109),(R u40 Z2848 40),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,Z5367,Z1119,Z1119⟩,Z2019,(R u113 Z2924 113)⟩,⟨⟨Z328,Z4224,Z328,Z328⟩,⟨Z1327,(R Z5545 u36 36),Z1327,Z1327⟩,(R u109 Z2314 109),Z3084⟩,⟨⟨(R (R u11 (R Z537 u3 3) 11) u12 12),Z4775,(R (R u11 (R Z537 u3 3) 11) u12 12),(R (R u11 (R Z537 u3 3) 11) u12 12)⟩,⟨Z1523,(R (R Z5761 u36 36) u106 106),Z1523,Z1523⟩,(R u113 Z2509 113),Z3260⟩,⟨⟨Z781,(R Z5138 u36 36),Z781,Z781⟩,⟨Z1606,Z5890,Z1606,Z1606⟩,Z2775,Z3386⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1173,Z5392,Z1173,Z1173⟩,(R u40 Z2050 40),Z2967⟩,⟨⟨Z348,(R Z4384 u36 36),Z348,Z348⟩,⟨Z1378,Z5647,Z1378,Z1378⟩,(R u109 Z2357 109),(R u109 Z3141 109)⟩,⟨⟨(R u109 Z648 109),Z4812,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1547,(R Z5779 u36 36),Z1547,Z1547⟩,(R u113 Z2549 113),Z3277⟩,⟨⟨(R u76 Z814 76),Z5218,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1653,Z2811,Z3467⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3845,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1226 84),Z5461,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u35 (R u11 Z2198 11) 35),Z3018⟩,⟨⟨Z393,Z4540,Z393,Z393⟩,⟨(R u84 Z1438 84),(R Z5708 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2423 109),Z3197⟩,⟨⟨Z703,(R Z4860 u36 36),Z703,Z703⟩,⟨Z1563,Z5813,Z1563,Z1563⟩,(R u84 Z2664 84),Z3300⟩,⟨⟨(R u20 Z993 20),(R Z5273 u36 36),(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u36 36),Z2831,Z3561⟩⟩,⟨⟨⟨Z289,Z3874,Z289,Z289⟩,⟨Z1283,Z5487,Z1283,Z1283⟩,(R (R Z2264 u12 12) u36 36),Z3047⟩,⟨⟨Z459,Z4608,Z459,Z459⟩,⟨(R Z1497 u85 85),Z5743,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R Z2482 u104 104),Z3218⟩,⟨⟨Z732,Z4894,Z732,Z732⟩,⟨Z1581,Z5864,Z1581,Z1581⟩,(R u113 Z2719 113),Z3321⟩,⟨⟨(R u21 Z1037 21),Z5309,(R u21 Z1037 21),(R u21 Z1037 21)⟩,(R u40 (R u34 Z1936 34) 40),Z2868,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5322,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,Z1970,(R Z2889 u104 104)⟩,⟨⟨Z298,Z3887,Z298,Z298⟩,⟨Z1294,Z5501,Z1294,Z1294⟩,(R u76 Z2275 76),Z3052⟩,⟨⟨Z484,Z4640,Z484,Z484⟩,⟨Z1506,Z5748,Z1506,Z1506⟩,(R Z2487 u104 104),Z3241⟩,⟨⟨Z759,Z4899,Z759,Z759⟩,⟨Z1592,Z5874,Z1592,Z1592⟩,Z2755,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u85 85),Z5372,(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R Z2027 u104 104),(R u113 Z2934 113)⟩,⟨⟨Z334,Z4328,Z334,Z334⟩,⟨Z1335,Z5604,Z1335,Z1335⟩,(R u109 Z2319 109),Z3091⟩,⟨⟨(R u76 Z606 76),(R Z4789 u36 36),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1528,(R Z5767 u36 36),Z1528,Z1528⟩,(R u113 Z2514 113),Z3266⟩,⟨⟨(R Z800 u12 12),(R Z5151 u36 36),(R Z800 u12 12),(R Z800 u12 12)⟩,Z1628,Z2781,Z3415⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3818,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1179 u85 85),Z5414,(R Z1179 u85 85),(R Z1179 u85 85)⟩,(R u40 (R Z2055 u36 36) 40),Z2983⟩,⟨⟨Z353,Z4450,Z353,Z353⟩,⟨(R Z1391 u75 75),Z5658,(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R Z2381 u106 106),Z3169⟩,⟨⟨(R u109 Z660 109),Z4841,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1552,(R Z5785 u36 36),Z1552,Z1552⟩,Z2575,Z3282⟩,⟨⟨(R u76 Z822 76),Z5245,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1658,Z2817,Z3519⟩⟩,⟨⟨⟨Z269,Z3852,Z269,Z269⟩,⟨Z1239,(R (R Z5466 u36 36) u106 106),Z1239,Z1239⟩,Z2221,Z3025⟩,⟨⟨(R Z405 u104 104),(R Z4558 u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u21 Z1452 21),(R Z5715 u36 36),(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u40 Z2450 40),Z3202⟩,⟨⟨Z713,(R Z4867 u36 36),Z713,Z713⟩,⟨Z1570,Z5828,Z1570,Z1570⟩,(R u84 Z2673 84),Z3310⟩,⟨⟨(R u84 Z1015 84),(R Z5285 u106 106),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R (R (R Z1866 u98 98) u99 99) u104 104),Z2836,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1084 21),Z5329,(R u21 Z1084 21),(R u21 Z1084 21)⟩,(R Z1974 u104 104),Z2893⟩,⟨⟨Z309,Z4030,Z309,Z309⟩,⟨Z1317,Z5505,Z1317,Z1317⟩,Z2285,Z3064⟩,⟨⟨(R Z510 u106 106),Z4720,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1516,(R (R Z5754 u36 36) u106 106),Z1516,Z1516⟩,(R u49 Z2495 49),Z3248⟩,⟨⟨(R Z772 u75 75),Z5062,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1597,Z5880,Z1597,Z1597⟩,Z2759,Z3373⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3765,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u21 Z1145 21),(R Z5376 u36 36),(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u40 Z2034 40),Z2949⟩,⟨⟨Z341,Z4348,Z341,Z341⟩,⟨(R u11 Z1353 11),(R Z5616 u36 36),(R u11 Z1353 11),(R u11 Z1353 11)⟩,(R u109 Z2323 109),Z3099⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4796,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1535,(R (R Z5772 u36 36) u106 106),Z1535,Z1535⟩,(R u113 Z2518 113),Z3270⟩,⟨⟨Z806,Z5195,Z806,Z806⟩,Z1639,Z2785,Z3422⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,⟨(R u84 Z1213 84),Z5446,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u34 Z2150 34),(R Z2996 u106 106)⟩,⟨⟨(R u40 Z368 40),Z4492,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u84 Z1422 84),(R Z5666 u36 36),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u109 Z2409 109),Z3184⟩,⟨⟨Z676,Z4850,Z676,Z676⟩,⟨Z1556,Z5794,Z1556,Z1556⟩,(R u49 (R u35 Z2589 35) 49),Z3289⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5259,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R u34 (R Z1733 u33 33) 34) u36 36),Z2821,Z3525⟩⟩,⟨⟨⟨Z273,Z3856,Z273,Z273⟩,⟨(R Z1259 u17 17),Z5476,(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R (R Z2240 u75 75) u99 99),Z3031⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R Z4570 u36 36),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1477,Z5721,Z1477,Z1477⟩,(R u40 Z2455 40),Z3206⟩,⟨⟨Z717,Z4872,Z717,Z717⟩,⟨Z1574,Z5832,Z1574,Z1574⟩,(R u49 Z2682 49),Z3314⟩,⟨⟨(R u84 Z1019 84),Z5290,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R Z1894 u33 33),Z2840,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,Z5364,Z1116,Z1116⟩,(R u40 (R u35 Z1984 35) 40),(R u49 Z2911 49)⟩,⟨⟨(R Z323 u3 3),Z4148,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1322,Z5539,Z1322,Z1322⟩,(R Z2289 u106 106),Z3080⟩,⟨⟨(R (R u11 (R Z533 u3 3) 11) u12 12),Z4769,(R (R u11 (R Z533 u3 3) 11) u12 12),(R (R u11 (R Z533 u3 3) 11) u12 12)⟩,⟨Z1520,(R Z5758 u36 36),Z1520,Z1520⟩,(R u113 Z2506 113),Z3255⟩,⟨⟨(R Z776 u75 75),Z5091,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1603,Z5887,Z1603,Z1603⟩,Z2771,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z5382,Z1164,Z1164⟩,(R u40 Z2044 40),Z2959⟩,⟨⟨Z345,Z4356,Z345,Z345⟩,⟨Z1368,Z5631,Z1368,Z1368⟩,(R u109 Z2328 109),Z3104⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4809,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1541,(R Z5776 u36 36),Z1541,Z1541⟩,(R u49 Z2527 49),Z3274⟩,⟨⟨(R u76 Z810 76),Z5211,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1646,Z2808,Z3428⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1220 84),Z5456,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2159,Z3000⟩,⟨⟨Z384,Z4532,Z384,Z384⟩,⟨(R u84 Z1431 84),Z5683,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u109 Z2419 109),Z3191⟩,⟨⟨Z688,Z4857,Z688,Z688⟩,⟨Z1560,Z5808,Z1560,Z1560⟩,(R u113 Z2614 113),Z3297⟩,⟨⟨(R u84 Z967 84),(R Z5269 u36 36),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u34 (R Z1737 u33 33) 34),Z2828,Z3557⟩⟩,⟨⟨⟨Z286,Z3864,Z286,Z286⟩,⟨Z1264,Z5484,Z1264,Z1264⟩,Z2248,Z3038⟩,⟨⟨(R u65 Z449 65),(R Z4584 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1486,Z5728,Z1486,Z1486⟩,Z2473,Z3210⟩,⟨⟨(R u11 Z729 11),Z4878,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1578,Z5837,Z1578,Z1578⟩,(R u113 Z2708 113),Z3318⟩,⟨⟨(R u21 Z1025 21),Z5306,(R u21 Z1025 21),(R u21 Z1025 21)⟩,(R u109 Z1911 109),(R u40 Z2854 40),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,Z5368,Z1120,Z1120⟩,Z2023,(R u113 Z2927 113)⟩,⟨⟨Z330,Z4236,Z330,Z330⟩,⟨Z1330,Z5561,Z1330,Z1330⟩,(R u109 Z2315 109),Z3086⟩,⟨⟨(R u11 (R Z538 u3 3) 11),Z4779,(R u11 (R Z538 u3 3) 11),(R u11 (R Z538 u3 3) 11)⟩,⟨Z1524,(R Z5763 u36 36),Z1524,Z1524⟩,(R u113 Z2510 113),Z3261⟩,⟨⟨Z785,Z5139,Z785,Z785⟩,Z1609,Z2776,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1174,Z5393,Z1174,Z1174⟩,(R u40 (R Z2051 u36 36) 40),Z2968⟩,⟨⟨Z349,Z4422,Z349,Z349⟩,⟨Z1380,Z5648,Z1380,Z1380⟩,(R u109 Z2358 109),(R u109 Z3143 109)⟩,⟨⟨(R u109 Z651 109),Z4826,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1548,(R Z5780 u36 36),Z1548,Z1548⟩,(R u113 Z2550 113),Z3278⟩,⟨⟨(R u76 Z816 76),Z5223,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1654,Z2812,Z3469⟩⟩,⟨⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u84 Z1227 84),Z5462,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u11 Z2199 11),Z3020⟩,⟨⟨(R Z401 u104 104),Z4544,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5709 u36 36),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u109 Z2424 109),Z3198⟩,⟨⟨Z705,(R (R Z4861 u36 36) u106 106),Z705,Z705⟩,⟨Z1565,Z5814,Z1565,Z1565⟩,(R u84 Z2667 84),Z3304⟩,⟨⟨(R u84 Z1008 84),(R Z5274 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36),Z2832,Z3598⟩⟩,⟨⟨⟨Z294,Z3875,Z294,Z294⟩,⟨Z1285,(R Z5492 u106 106),Z1285,Z1285⟩,(R (R Z2266 u12 12) u36 36),Z3048⟩,⟨⟨Z478,Z4630,Z478,Z478⟩,⟨(R Z1498 u85 85),Z5744,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2483 u104 104),Z3220⟩,⟨⟨(R u11 Z741 11),Z4895,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1584,Z5865,Z1584,Z1584⟩,Z2734,Z3322⟩,⟨⟨(R u21 Z1038 21),Z5315,(R u21 Z1038 21),(R u21 Z1038 21)⟩,(R u40 (R u34 Z1937 34) 40),Z2870,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z5323,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,(R (R Z1971 u98 98) u104 104),(R Z2890 u104 104)⟩,⟨⟨Z299,Z3888,Z299,Z299⟩,⟨Z1295,Z5502,Z1295,Z1295⟩,Z2276,Z3053⟩,⟨⟨(R u76 Z486 76),Z4648,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1507,Z5749,Z1507,Z1507⟩,(R u49 Z2490 49),Z3242⟩,⟨⟨Z764,Z4900,Z764,Z764⟩,⟨Z1593,Z5875,Z1593,Z1593⟩,Z2756,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5373 u36 36),Z1129,Z1129⟩,(R (R Z2028 u99 99) u104 104),(R u113 Z2937 113)⟩,⟨⟨Z335,Z4334,Z335,Z335⟩,⟨Z1336,(R Z5609 u36 36),Z1336,Z1336⟩,(R u109 Z2320 109),Z3092⟩,⟨⟨(R u76 Z607 76),Z4790,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1529,(R (R Z5768 u36 36) u106 106),Z1529,Z1529⟩,(R u113 Z2515 113),Z3267⟩,⟨⟨(R Z802 u12 12),(R Z5152 u36 36),(R Z802 u12 12),(R Z802 u12 12)⟩,Z1633,Z2782,Z3417⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3820,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1181 u85 85),Z5438,(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u40 (R Z2056 u36 36) 40),(R Z2993 u106 106)⟩,⟨⟨Z355,Z4458,Z355,Z355⟩,⟨(R Z1392 u75 75),Z5659,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u45 Z2383 45),Z3171⟩,⟨⟨(R u109 Z663 109),Z4844,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1553,Z5791,Z1553,Z1553⟩,(R u49 (R u35 Z2578 35) 49),Z3283⟩,⟨⟨Z827,(R Z5248 u36 36),Z827,Z827⟩,(R u113 (R u65 Z1704 65) 113),Z2818,Z3521⟩⟩,⟨⟨⟨Z270,Z3853,Z270,Z270⟩,⟨Z1248,(R Z5467 u36 36),Z1248,Z1248⟩,(R (R Z2237 u75 75) u99 99),Z3026⟩,⟨⟨Z406,(R Z4560 u36 36),Z406,Z406⟩,⟨(R u21 Z1458 21),(R Z5716 u36 36),(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u40 Z2452 40),Z3203⟩,⟨⟨Z714,Z4868,Z714,Z714⟩,⟨Z1571,Z5829,Z1571,Z1571⟩,(R u84 Z2674 84),Z3311⟩,⟨⟨(R u84 Z1016 84),Z5286,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R (R Z1867 u98 98) u99 99) u104 104),Z2837,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1085 21),Z5341,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R (R Z1976 u98 98) u104 104),(R u49 Z2895 49)⟩,⟨⟨Z320,Z4032,Z320,Z320⟩,⟨Z1318,Z5506,Z1318,Z1318⟩,(R u76 Z2286 76),Z3077⟩,⟨⟨(R u11 Z525 11),(R Z4758 u36 36),(R u11 Z525 11),(R u11 Z525 11)⟩,⟨Z1517,(R Z5755 u36 36),Z1517,Z1517⟩,(R u49 Z2496 49),Z3250⟩,⟨⟨(R Z773 u75 75),Z5064,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1599,Z5881,Z1599,Z1599⟩,Z2760,Z3376⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3767,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1149,(R Z5377 u36 36),Z1149,Z1149⟩,(R u40 Z2038 40),Z2952⟩,⟨⟨Z342,Z4350,Z342,Z342⟩,⟨Z1354,Z5621,Z1354,Z1354⟩,(R u109 Z2325 109),Z3100⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4801,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨Z1536,(R (R Z5773 u36 36) u106 106),Z1536,Z1536⟩,(R u113 Z2519 113),Z3271⟩,⟨⟨Z807,Z5197,Z807,Z807⟩,Z1640,Z2786,Z3424⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1214 84),Z5450,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u34 Z2151 34),(R Z2997 u106 106)⟩,⟨⟨Z380,(R Z4514 u36 36),Z380,Z380⟩,⟨(R u84 Z1425 84),(R Z5667 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u109 Z2410 109),Z3186⟩,⟨⟨Z682,Z4851,Z682,Z682⟩,⟨Z1557,(R Z5798 u106 106),Z1557,Z1557⟩,(R u113 Z2602 113),Z3290⟩,⟨⟨(R u84 Z920 84),Z5263,(R u84 Z920 84),(R u84 Z920 84)⟩,(R (R u34 (R Z1734 u33 33) 34) u36 36),Z2822,Z3536⟩⟩,⟨⟨⟨Z275,Z3857,Z275,Z275⟩,⟨(R Z1260 u17 17),Z5477,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R (R Z2241 u75 75) u99 99),Z3032⟩,⟨⟨(R u65 Z437 65),(R Z4572 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z5723,Z1479,Z1479⟩,Z2458,Z3207⟩,⟨⟨Z719,Z4873,Z719,Z719⟩,⟨Z1575,Z5833,Z1575,Z1575⟩,(R u49 (R u21 Z2688 21) 49),Z3315⟩,⟨⟨(R u84 Z1020 84),Z5303,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u109 Z1899 109),Z2842,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,Z5365,Z1117,Z1117⟩,(R u40 Z1987 40),(R u49 Z2913 49)⟩,⟨⟨(R Z325 u3 3),Z4212,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1323,(R Z5542 u36 36),Z1323,Z1323⟩,(R u45 Z2312 45),Z3081⟩,⟨⟨(R (R u11 (R Z534 u3 3) 11) u12 12),Z4773,(R (R u11 (R Z534 u3 3) 11) u12 12),(R (R u11 (R Z534 u3 3) 11) u12 12)⟩,⟨Z1521,(R Z5759 u36 36),Z1521,Z1521⟩,(R u113 Z2507 113),Z3257⟩,⟨⟨Z777,Z5101,Z777,Z777⟩,⟨Z1604,Z5888,Z1604,Z1604⟩,Z2772,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1165,Z5385,Z1165,Z1165⟩,(R u40 Z2045 40),Z2962⟩,⟨⟨Z346,Z4366,Z346,Z346⟩,⟨Z1371,Z5643,Z1371,Z1371⟩,(R u45 Z2330 45),(R u45 Z3117 45)⟩,⟨⟨(R u45 Z622 45),Z4810,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1542,(R Z5777 u36 36),Z1542,Z1542⟩,(R u49 (R u34 Z2528 34) 49),Z3275⟩,⟨⟨Z811,(R Z5212 u36 36),Z811,Z811⟩,Z1647,Z2809,Z3430⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1221 84),Z5459,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2189,Z3002⟩,⟨⟨Z387,Z4534,Z387,Z387⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5698,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u109 Z2420 109),Z3193⟩,⟨⟨Z699,Z4858,Z699,Z699⟩,⟨Z1561,Z5811,Z1561,Z1561⟩,(R u113 Z2616 113),Z3298⟩,⟨⟨(R u84 Z968 84),(R Z5271 u36 36),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u35 Z1782 35),Z2829,Z3559⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1273,Z5485,Z1273,Z1273⟩,Z2254,Z3044⟩,⟨⟨(R u65 Z452 65),(R Z4588 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1494 u85 85),Z5729,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2474,Z3211⟩,⟨⟨(R u11 Z730 11),Z4879,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1579,Z5854,Z1579,Z1579⟩,(R u113 Z2712 113),Z3319⟩,⟨⟨(R u21 Z1026 21),Z5307,(R u21 Z1026 21),(R u21 Z1026 21)⟩,(R u109 Z1912 109),Z2862,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z5369,Z1121,Z1121⟩,(R (R Z2024 u99 99) u104 104),(R u113 Z2928 113)⟩,⟨⟨Z331,Z4270,Z331,Z331⟩,⟨Z1331,Z5577,Z1331,Z1331⟩,(R u109 Z2316 109),Z3088⟩,⟨⟨(R u76 Z602 76),Z4784,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1525,(R Z5764 u36 36),Z1525,Z1525⟩,(R u113 Z2511 113),Z3262⟩,⟨⟨Z791,Z5147,Z791,Z791⟩,Z1610,Z2777,Z3390⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3814,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1175,Z5408,Z1175,Z1175⟩,(R u40 (R Z2052 u36 36) 40),Z2970⟩,⟨⟨Z350,(R Z4430 u36 36),Z350,Z350⟩,⟨Z1382,Z5649,Z1382,Z1382⟩,(R u109 Z2359 109),(R u109 Z3147 109)⟩,⟨⟨(R u109 Z654 109),Z4834,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1549,(R Z5781 u36 36),Z1549,Z1549⟩,(R u113 Z2553 113),Z3279⟩,⟨⟨Z819,Z5238,Z819,Z819⟩,Z1655,Z2813,Z3471⟩⟩,⟨⟨⟨Z262,Z3848,Z262,Z262⟩,⟨Z1232,Z5463,Z1232,Z1232⟩,(R u35 (R u11 Z2204 11) 35),Z3021⟩,⟨⟨(R Z402 u104 104),Z4548,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1447,(R Z5711 u36 36),Z1447,Z1447⟩,Z2433,Z3199⟩,⟨⟨Z708,(R Z4862 u36 36),Z708,Z708⟩,⟨Z1566,Z5815,Z1566,Z1566⟩,(R u84 Z2669 84),Z3306⟩,⟨⟨(R u84 Z1009 84),(R Z5275 u36 36),(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u36 36),Z2833,Z3599⟩⟩,⟨⟨⟨Z295,Z3880,Z295,Z295⟩,⟨Z1286,Z5494,Z1286,Z1286⟩,(R (R Z2267 u12 12) u36 36),Z3049⟩,⟨⟨(R Z480 u12 12),Z4632,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1499 u85 85),Z5745,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2484,Z3229⟩,⟨⟨Z748,Z4896,Z748,Z748⟩,⟨Z1588,Z5870,Z1588,Z1588⟩,Z2736,Z3323⟩,⟨⟨(R u21 (R Z1044 u17 17) 21),Z5316,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,(R u40 Z1940 40),Z2875,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z3649,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨Z1076,Z5325,Z1076,Z1076⟩,(R (R Z1972 u98 98) u104 104),(R Z2891 u104 104)⟩,⟨⟨Z300,Z3990,Z300,Z300⟩,⟨Z1298,Z5503,Z1298,Z1298⟩,(R u76 Z2277 76),Z3055⟩,⟨⟨(R u76 Z488 76),Z4694,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1512,Z5750,Z1512,Z1512⟩,(R u49 Z2491 49),Z3244⟩,⟨⟨Z770,Z4902,Z770,Z770⟩,⟨Z1594,Z5877,Z1594,Z1594⟩,Z2757,Z3328⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u21 Z1143 21),(R Z5374 u36 36),(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u40 Z2032 40),(R u113 Z2939 113)⟩,⟨⟨Z336,Z4338,Z336,Z336⟩,⟨Z1337,(R Z5611 u36 36),Z1337,Z1337⟩,(R u109 Z2321 109),Z3094⟩,⟨⟨(R u76 Z609 76),Z4794,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1530,(R (R Z5770 u36 36) u106 106),Z1530,Z1530⟩,(R u113 Z2516 113),Z3268⟩,⟨⟨(R Z803 u12 12),Z5164,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1635,Z2783,Z3418⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3821,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u20 Z1189 20),Z5443,(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u109 Z2121 109),Z2994⟩,⟨⟨(R u40 Z357 40),Z4472,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1393 u75 75),Z5661,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u45 Z2385 45),Z3173⟩,⟨⟨Z665,Z4845,Z665,Z665⟩,⟨Z1554,Z5792,Z1554,Z1554⟩,(R u49 Z2586 49),Z3284⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5254,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u113 (R u65 Z1705 65) 113),Z2819,Z3522⟩⟩,⟨⟨⟨Z271,Z3854,Z271,Z271⟩,⟨(R Z1256 u17 17),(R Z5468 u36 36),(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R Z2238 u75 75),Z3029⟩,⟨⟨(R u11 (R u1 Z408 1) 11),(R (R Z4564 u36 36) u106 106),(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1474,Z5717,Z1474,Z1474⟩,(R u40 Z2453 40),Z3204⟩,⟨⟨Z715,(R Z4869 u106 106),Z715,Z715⟩,⟨Z1572,Z5830,Z1572,Z1572⟩,Z2675,Z3312⟩,⟨⟨(R u84 Z1017 84),Z5287,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z1869 u99 99) u104 104),Z2838,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1086 21),Z5359,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1977,(R u49 Z2902 49)⟩,⟨⟨(R Z321 u3 3),Z4034,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1320,Z5507,Z1320,Z1320⟩,(R u76 Z2287 76),Z3078⟩,⟨⟨(R u11 Z528 11),Z4759,(R u11 Z528 11),(R u11 Z528 11)⟩,⟨Z1518,(R Z5756 u36 36),Z1518,Z1518⟩,(R u49 Z2499 49),Z3252⟩,⟨⟨Z774,Z5072,Z774,Z774⟩,⟨Z1601,Z5885,Z1601,Z1601⟩,Z2763,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R Z5378 u36 36),Z1154,Z1154⟩,(R u40 Z2039 40),Z2956⟩,⟨⟨Z343,Z4352,Z343,Z343⟩,⟨(R u11 Z1357 11),Z5627,(R u11 Z1357 11),(R u11 Z1357 11)⟩,(R u109 Z2326 109),Z3101⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4802,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨Z1537,(R Z5774 u36 36),Z1537,Z1537⟩,(R u113 Z2521 113),Z3272⟩,⟨⟨(R u76 Z808 76),Z5199,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1641,Z2787,Z3425⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3825,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1215 84),Z5452,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2152,(R Z2998 u106 106)⟩,⟨⟨Z381,(R Z4516 u36 36),Z381,Z381⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5668 u36 36),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u109 Z2411 109),Z3188⟩,⟨⟨Z683,Z4854,Z683,Z683⟩,⟨Z1558,Z5803,Z1558,Z1558⟩,(R u113 Z2603 113),Z3292⟩,⟨⟨(R u84 Z923 84),Z5264,(R u84 Z923 84),(R u84 Z923 84)⟩,(R (R u34 (R Z1735 u33 33) 34) u36 36),Z2823,Z3553⟩⟩,⟨⟨⟨Z277,Z3860,Z277,Z277⟩,⟨(R Z1261 u17 17),Z5480,(R Z1261 u17 17),(R Z1261 u17 17)⟩,Z2242,Z3034⟩,⟨⟨(R u65 Z440 65),(R Z4576 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,Z5724,Z1480,Z1480⟩,Z2467,Z3208⟩,⟨⟨Z722,Z4874,Z722,Z722⟩,⟨Z1576,Z5834,Z1576,Z1576⟩,(R u49 (R u21 Z2694 21) 49),Z3316⟩,⟨⟨(R u84 Z1021 84),Z5304,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u109 Z1905 109),(R u40 Z2843 40),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5366 u106 106),Z1118,Z1118⟩,(R u35 Z1996 35),(R u113 Z2921 113)⟩,⟨⟨(R Z326 u3 3),(R Z4216 u36 36),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1324,(R Z5543 u36 36),Z1324,Z1324⟩,(R u109 Z2313 109),Z3082⟩,⟨⟨(R (R u11 (R Z536 u3 3) 11) u12 12),(R Z4774 u36 36),(R (R u11 (R Z536 u3 3) 11) u12 12),(R (R u11 (R Z536 u3 3) 11) u12 12)⟩,⟨Z1522,(R Z5760 u36 36),Z1522,Z1522⟩,(R u113 Z2508 113),Z3259⟩,⟨⟨Z780,Z5129,Z780,Z780⟩,⟨Z1605,Z5889,Z1605,Z1605⟩,Z2774,Z3385⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3810,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1172,Z5386,Z1172,Z1172⟩,(R u40 Z2046 40),Z2965⟩,⟨⟨Z347,(R Z4382 u36 36),Z347,Z347⟩,⟨Z1374,Z5646,Z1374,Z1374⟩,(R u45 Z2333 45),(R u109 Z3134 109)⟩,⟨⟨(R u45 Z628 45),Z4811,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1546,(R Z5778 u36 36),Z1546,Z1546⟩,(R u49 (R u34 Z2530 34) 49),Z3276⟩,⟨⟨Z813,Z5214,Z813,Z813⟩,Z1648,Z2810,Z3460⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3843,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1225 84),Z5460,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u35 Z2197 35),Z3005⟩,⟨⟨Z390,Z4536,Z390,Z390⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5704,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u109 Z2422 109),Z3195⟩,⟨⟨Z702,(R Z4859 u36 36),Z702,Z702⟩,⟨Z1562,Z5812,Z1562,Z1562⟩,(R u20 Z2646 20),Z3299⟩,⟨⟨(R u84 Z970 84),(R Z5272 u36 36),(R u84 Z970 84),(R u84 Z970 84)⟩,(R (R u35 (R Z1786 u33 33) 35) u36 36),Z2830,Z3560⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1282,Z5486,Z1282,Z1282⟩,(R Z2263 u36 36),Z3046⟩,⟨⟨(R Z455 u75 75),Z4606,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R Z1495 u85 85),Z5731,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2480,Z3216⟩,⟨⟨(R u11 Z731 11),Z4880,(R u11 Z731 11),(R u11 Z731 11)⟩,⟨Z1580,Z5863,Z1580,Z1580⟩,(R u113 Z2718 113),Z3320⟩,⟨⟨(R u21 Z1031 21),Z5308,(R u21 Z1031 21),(R u21 Z1031 21)⟩,Z1924,Z2867,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1122,Z5370,Z1122,Z1122⟩,(R (R Z2025 u99 99) u104 104),(R u113 Z2930 113)⟩,⟨⟨Z332,Z4272,Z332,Z332⟩,⟨Z1332,(R Z5588 u36 36),Z1332,Z1332⟩,(R u109 Z2317 109),Z3089⟩,⟨⟨(R u76 Z603 76),Z4787,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1526,(R Z5765 u36 36),Z1526,Z1526⟩,(R u113 Z2512 113),Z3264⟩,⟨⟨(R Z798 u12 12),(R Z5148 u36 36),(R Z798 u12 12),(R Z798 u12 12)⟩,Z1616,Z2779,Z3412⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3816,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1176 u85 85),Z5410,(R Z1176 u85 85),(R Z1176 u85 85)⟩,(R u40 (R Z2053 u36 36) 40),Z2971⟩,⟨⟨Z351,(R Z4432 u36 36),Z351,Z351⟩,⟨(R Z1388 u75 75),(R Z5653 u36 36),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u109 Z2363 109),Z3153⟩,⟨⟨(R u109 Z657 109),Z4838,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1550,(R Z5782 u36 36),Z1550,Z1550⟩,(R u113 Z2555 113),Z3280⟩,⟨⟨(R u76 Z820 76),Z5242,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1656,Z2815,Z3475⟩⟩,⟨⟨⟨Z263,Z3849,Z263,Z263⟩,⟨Z1235,(R Z5464 u36 36),Z1235,Z1235⟩,(R u35 (R u11 Z2209 11) 35),Z3023⟩,⟨⟨(R Z403 u104 104),Z4552,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1448,(R Z5712 u36 36),Z1448,Z1448⟩,Z2435,Z3200⟩,⟨⟨Z709,(R Z4864 u36 36),Z709,Z709⟩,⟨Z1568,Z5824,Z1568,Z1568⟩,(R u84 Z2670 84),Z3307⟩,⟨⟨(R u84 Z1010 84),(R Z5276 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u35 (R (R Z1791 u3 3) u33 33) 35),Z2834,Z3601⟩⟩,⟨⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1287,Z5499,Z1287,Z1287⟩,Z2273,Z3050⟩,⟨⟨(R Z481 u12 12),Z4634,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1500,Z5746,Z1500,Z1500⟩,(R Z2485 u104 104),Z3234⟩,⟨⟨Z752,Z4897,Z752,Z752⟩,⟨Z1589,Z5871,Z1589,Z1589⟩,Z2748,Z3324⟩,⟨⟨(R u21 (R Z1045 u17 17) 21),Z5318,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,(R u34 Z1943 34),(R Z2887 u104 104),Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530008 ok530008)
