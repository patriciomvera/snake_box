import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s529709 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9335178535360133824700) (lf 90119) (lf 90119)) (node (lf 1908901) (lf 1008906383028650038) (lf 1908901) (lf 1908901)) (node (lf 1026930679425286276) (lf 9150368773764572102686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191888) (lf 9372062987713613070400) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 43433863553039) (lf 9482761497348356702400) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953460909) (lf 6420169578360718196752) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 9150422824656682041388) (lf 14027448523) (lf 14027448523)) (node (lf 2056427) (lf 1144031961552699476) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 3309885) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 918813494458548240) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385285) (lf 9371864819434403758126) (lf 5973385285) (lf 5973385285)) (lf 16175177905)) (node (node (lf 122606218043535) (lf 3178869) (lf 122606218043535) (lf 122606218043535)) (node (lf 96114251527134608856891438) (lf 1144031961552699416) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1827019) (lf 9298167919530025418806) (lf 1827019) (lf 1827019)) (lf 135805189939383))) (node (node (node (lf 7158066364012550996100) (lf 17114783935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 1008913531800387648) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973286981) (lf 7600923336363444011038) (lf 5973286981) (lf 5973286981)) (node (lf 1925351) (lf 8265105225299742343240) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3260685) (lf 96217938927759) (lf 96217938927759)) (node (lf 499765) (lf 7600770206279531741200) (lf 499765) (lf 499765)) (node (lf 62127843434513) (lf 7896125292435443646508) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824868412175078228012) (lf 9372063005305799114848) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 963870385950048390) (lf 3293509) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899516968988) (lf 8265105194513416765456) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 135804250415255) (lf 9298276001523035996206) (lf 135804250415255) (lf 135804250415255)) (lf 68727597867093)) (node (node (lf 35736342700049) (lf 3187075) (lf 35736342700049) (lf 35736342700049)) (node (lf 9371810785588751548590) (lf 8855220867485170778140) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16980353229) (lf 7896125300132025040954) (lf 16980353229) (lf 16980353229)) (lf 136905775554793))) (node (node (node (lf 9731907717) (lf 70926889590849) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884139) (lf 963882481382768716) (lf 130304812884139) (lf 130304812884139)) (node (lf 1044953874766045320) (lf 9298077834343338311710) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443613413) (lf 1117004865827668044) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 3326229) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 7600842263873569800208) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901350691461164236816) (lf 9371954890327439704108) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734827) (lf 2015350) (lf 17114734827) (lf 17114734827))) (node (node (lf 12550627467) (lf 3490133) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 864777994168942616) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526426882073) (lf 7896125296833490157620) (lf 66526426882073) (lf 66526426882073)) (lf 9298276040563618513076)) (node (node (lf 106113677893777) (lf 113260637044760) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 8265006121918684200988) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967038159) (lf 8855337980866691924032) (lf 14967038159) (lf 14967038159)) (lf 8523849851))) (node (node (node (lf 5167751179) (lf 141304358904033) (lf 5167751179) (lf 5167751179)) (node (lf 105015105904783) (lf 1080987068958376032) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 9298239963929923944478) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032777) (lf 8855401038958056620110) (lf 8121032777) (lf 8121032777))) (node (node (lf 10403111059) (lf 3326241) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 7896044212248988041232) (lf 12953526455) (lf 12953526455)) (node (lf 132505178579089) (lf 8264979110216524578862) (lf 132505178579089) (lf 132505178579089)) (lf 1144046262452797646)) (node (node (lf 18144022421519) (lf 3162467) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356211743) (lf 1135012667535654936) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904298930377) (lf 9371783759039157452854) (lf 136904298930377) (lf 136904298930377)) (lf 113038991888536552793096246)) (node (node (lf 8412526040113556504708) (lf 837765199141748782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8265105201110486532124) (lf 1614019) (lf 1614019)) (node (lf 106390194929471083827036192) (lf 963875879145603136) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 141304224768189)))) (node (node (node (node (lf 1204357) (lf 14093889002893577273406) (lf 1204357) (lf 1204357)) (node (lf 1515657) (lf 1008908582051905594) (lf 1515657) (lf 1515657)) (node (lf 5302198279) (lf 810734799982854174) (lf 5302198279) (lf 5302198279)) (node (lf 9445746397715736690848) (lf 8265060189303468556360) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174817457) (lf 7526974222785304559632) (lf 16174817457) (lf 16174817457)) (node (lf 14966972559) (lf 7600923344060025405484) (lf 14966972559) (lf 14966972559)) (node (lf 1941613) (lf 8855446079352376918102) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238889312262) (lf 3244351) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126004373065261210) (lf 9150503874056812068880) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1761367) (lf 9371873826633658515502) (lf 1761367) (lf 1761367)) (lf 141303419347153)) (node (node (lf 8191210140627843104910) (lf 3309941) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251522628260181950494) (lf 7084261378811794538524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2056403) (lf 9372026953419035902006) (lf 2056403) (lf 2056403)) (lf 9150697582724241866934))) (node (node (node (lf 1543626759) (lf 70927023841401) (lf 1543626759) (lf 1543626759)) (node (lf 8633913991695816810658) (lf 1135012670153392192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 99135754527527676485861384) (lf 8855301933377975222302) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990891) (lf 9298167929425630068808) (lf 1990891) (lf 1990891))) (node (node (lf 113810124955787) (lf 3211535) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859493557) (lf 9297870661063897497616) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 7896134299634698403884) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 9372081028500401651824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972893719) (lf 3227975) (lf 5972893719) (lf 5972893719)) (node (lf 139101174472891) (lf 8855446040869469945872) (lf 139101174472891) (lf 139101174472891)) (node (lf 999917878962176150) (lf 7600878312461798129716) (lf 999917878962176150) (lf 999917878962176150)) (lf 68727329169461)) (node (node (lf 87045020344130017658339344) (lf 3383707) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371806279240076607646) (lf 9150395794262824747036) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510338135) (lf 8855364999165921312826) (lf 6510338135) (lf 6510338135)) (lf 141303956299961))) (node (node (node (lf 1138699) (lf 70926621089889) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 963883580894396494) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 8855364983772758523934) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 9298122895628379537484) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992841) (lf 3277079) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505322647) (lf 9297942718657935556624) (lf 135802505322647) (lf 135802505322647)) (node (lf 114912858316945) (lf 9372062976718496792620) (lf 114912858316945) (lf 114912858316945)) (lf 16175128783)) (node (node (lf 270365) (lf 3211609) (lf 270365) (lf 270365)) (node (lf 139100905906333) (lf 864785690750451736) (lf 139100905906333) (lf 139100905906333)) (node (lf 66526426865689) (lf 8265069185507607035956) (lf 66526426865689) (lf 66526426865689)) (lf 1135043461982748852)) (node (node (lf 864779649745649808) (lf 900827138327379996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691323553) (lf 9371810766343270563868) (lf 106115691323553) (lf 106115691323553)) (node (lf 14966972575) (lf 8265060184905422045248) (lf 14966972575) (lf 14966972575)) (lf 16980598971))) (node (node (node (lf 5167751197) (lf 141304224751809) (lf 5167751197) (lf 5167751197)) (node (lf 11745419407) (lf 1144037463741677664) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 7084333445201925619756) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 8855446074954330406990) (lf 16712016101) (lf 16712016101))) (node (node (lf 5704491033) (lf 3260715) (lf 5704491033) (lf 5704491033)) (node (lf 16711688377) (lf 7600923328666862616592) (lf 16711688377) (lf 16711688377)) (node (lf 8855446076609906966728) (lf 9371783754641110941742) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1144046262184165550)) (node (node (lf 86441664369572614550798358) (lf 3309923) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823350956063) (lf 963882476215304216) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117015867454570696) (lf 7896125297933001785398) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775538391)) (node (node (lf 8486322024707295297670) (lf 900815593925050414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9371954881531346681884) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 8855401031261475225664) (lf 123710025179297) (lf 123710025179297)) (lf 141304224719085)))) (node (node (node (node (lf 1204359) (lf 17249067255) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 900825489529700416) (lf 1400875) (lf 1400875)) (node (lf 5839118343) (lf 8264961087021922041886) (lf 5839118343) (lf 5839118343)) (node (lf 942181) (lf 9371864833728054919240) (lf 942181) (lf 942181))) (node (node (lf 81605370723245044590043146) (lf 3285391) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7718002741) (lf 8855139796094808195088) (lf 7718002741) (lf 7718002741)) (node (lf 53331750412365) (lf 8855301941074556616748) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930661) (lf 9298239994716249522262) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 118209782145171) (lf 3440961) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 7896134284241535614992) (lf 1548349) (lf 1548349)) (node (lf 7986667603) (lf 8855401021365870575662) (lf 7986667603) (lf 7986667603)) (lf 958579)) (node (node (lf 18144022470681) (lf 3252619) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200686117047) (lf 9371657643955939688476) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 7896071256936496496698) (lf 2056347) (lf 2056347)) (lf 70926621139061))) (node (node (node (lf 10134610055) (lf 70927023808625) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 918844286085726280) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 7527172388865490616350) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 9372062992111659581512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6420178585566483398790) (lf 3375377) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134152768102564) (lf 7527046280379342618640) (lf 134152768102564) (lf 134152768102564)) (node (lf 53331750363153) (lf 9298086849239174463532) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590605) (lf 1392682) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10404224882845128286218) (lf 3424585) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 103916399599773) (lf 9150666003643397701648) (lf 103916399599773) (lf 103916399599773)) (node (lf 1108007568553951382) (lf 7600896326860307644468) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 112434528969722038816768052)) (node (node (lf 87046201075363972919787536) (lf 927848735286345744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 70922862583841) (lf 7896026204447548293148) (lf 70922862583841) (lf 70922862583841)) (node (lf 6376054863) (lf 9150593969139103825978) (lf 6376054863) (lf 6376054863)) (lf 136905641238745))) (node (node (node (lf 10403045515) (lf 116061638510497148659695680) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965025444) (lf 1117005968225271886) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634004080183119200394) (lf 8855401012569777553438) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974951) (lf 9298239989218691383372) (lf 974951) (lf 974951))) (node (node (lf 114909770817673) (lf 3522841) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974287310998) (lf 8264952072126085890064) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 132506252353743) (lf 8855256906177794457646) (lf 132506252353743) (lf 132506252353743)) (lf 16174932143)) (node (node (lf 103914654638235) (lf 3342681) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401632412) (lf 1008905279020367896) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 103972048137830297584173128) (lf 9298122882434240004148) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 69827109511223)) (node (node (lf 1008911880453079184) (lf 963877533244899358) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197728417) (lf 8855355975473992138780) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010280529) (lf 9371864829330008408128) (lf 70925010280529) (lf 70925010280529)) (lf 9372081034555501134010))) (node (node (node (lf 1207006484530167818) (lf 141303956250817) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 3288719377) (lf 918813493921251344) (lf 3288719377) (lf 3288719377)) (node (lf 1062963875027697860) (lf 8855220876281263800364) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712016073) (lf 9150666037728258162766) (lf 16712016073) (lf 16712016073))) (node (node (lf 151738242007064) (lf 3195187) (lf 151738242007064) (lf 151738242007064)) (node (lf 34638710399019) (lf 9150449830861283524624) (lf 34638710399019) (lf 34638710399019)) (node (lf 8855446076609906933904) (lf 8265006131814288850990) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13577380161132188991568)) (node (node (lf 88521357582479) (lf 3244397) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576082975) (lf 963883575726948376) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007709) (lf 8265069186607118663734) (lf 1007709) (lf 1007709)) (lf 140204444672183)) (node (node (lf 1368229) (lf 1008901984982138926) (lf 1368229) (lf 1368229)) (node (lf 1459221259950293061) (lf 7527046288075924013086) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 141302345474265) (lf 8855446067257749012544) (lf 141302345474265) (lf 141302345474265)) (lf 139104664527069)))) (node (node (node (node (lf 1335435) (lf 17114816759) (lf 1335435) (lf 1335435)) (node (lf 10994736881380318609451) (lf 107215269298240) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1468229559387750406) (lf 8264979101420431556638) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1594336947366314084) (lf 9298086864632337252424) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 113809185431691) (lf 3350935) (lf 113809185431691) (lf 113809185431691)) (node (lf 168232929935412) (lf 6420178585559972954128) (lf 168232929935412) (lf 168232929935412)) (node (lf 62127843434569) (lf 8265042159511796252716) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630988) (lf 9150666047623862812768) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145159) (lf 3178821) (lf 118209782145159) (lf 118209782145159)) (node (lf 95509714830349899919687724) (lf 9298086833846011674640) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 135804250415315) (lf 9371954891426951331886) (lf 135804250415315) (lf 135804250415315)) (lf 16443662547)) (node (node (lf 35736342749201) (lf 3375481) (lf 35736342749201) (lf 35736342749201)) (node (lf 105015642808479) (lf 8264916049926136627228) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369941) (lf 9298023806540972556346) (lf 8389369941) (lf 8389369941)) (lf 113643491687329514818043960))) (node (node (node (lf 1677860873) (lf 70927023743041) (lf 1677860873) (lf 1677860873)) (node (lf 7315365933) (lf 1008916278633300040) (lf 7315365933) (lf 7315365933)) (node (lf 1044953874766045380) (lf 7600977379558972555294) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7852564549) (lf 9150512914241415659596) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842271574581174406) (lf 3195157) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228309015) (lf 9297933711458680799248) (lf 4228309015) (lf 4228309015)) (node (lf 101553310987325458780586000) (lf 9371909854331165917228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8855504637150434525356) (lf 1704016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12550643867) (lf 3244369) (lf 12550643867) (lf 12550643867)) (node (lf 106115557138589) (lf 9372062961325334003728) (lf 106115557138589) (lf 106115557138589)) (node (lf 48934106603545) (lf 8855274923874838855732) (lf 48934106603545) (lf 48934106603545)) (lf 139104933028069)) (node (node (lf 123705863954589) (lf 1080953530431176720) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288176160) (lf 7379562406379015110684) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15101321431) (lf 9372062984415078187066) (lf 15101321431) (lf 15101321431)) (lf 9445854497302812229816))) (node (node (node (lf 13624500363) (lf 141304359002337) (lf 13624500363) (lf 13624500363)) (node (lf 11879702699) (lf 1008923975214694486) (lf 11879702699) (lf 11879702699)) (node (lf 5436448837) (lf 9150593953745941037086) (lf 5436448837) (lf 5436448837)) (node (lf 1892519) (lf 963883575726997582) (lf 1892519) (lf 1892519))) (node (node (lf 936845489248256136) (lf 3211553) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825655833) (lf 8264961079325340647440) (lf 3825655833) (lf 3825655833)) (node (lf 132505178579145) (lf 7527109347266800336942) (lf 132505178579145) (lf 132505178579145)) (lf 17114652879)) (node (node (lf 990895282853224602) (lf 3473761) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738356244527) (lf 927847081589604376) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048137830297449857048) (lf 7084387493895012302902) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 69826975031351)) (node (node (lf 1400995) (lf 878304193461829676) (lf 1400995) (lf 1400995)) (node (lf 9445602264933595545760) (lf 8265069172313467502620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106390194929471084095537232) (lf 8855365002464456196160) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70926889492541))) (node (node (node (lf 43431850270731) (lf 9482770506747171700928) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879702701) (lf 1008885487810838544) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 7084387488397454164012) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 9372062995410194464846) (lf 1941739) (lf 1941739))) (node (node (lf 1237015) (lf 3326259) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 7600959357463881646096) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430134419) (lf 9371810776238875213870) (lf 14430134419) (lf 14430134419)) (lf 111225898279994892218925104)) (node (node (lf 122606352326799) (lf 3285391) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672815) (lf 131948912214040) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810635) (lf 8855401025763917086774) (lf 1810635) (lf 1810635)) (lf 140204310421719)) (node (node (lf 1908903) (lf 98966985932852) (lf 1908903) (lf 1908903)) (node (lf 112713432342661) (lf 9371720695450234617886) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 9150666030031676768320) (lf 141302345441489) (lf 141302345441489)) (lf 9445872513900345131228))))) (node (node (node (node (node (lf 17314168838) (lf 9445872510601273245884) (lf 17314168838) (lf 17314168838)) (node (lf 1515697) (lf 864793393975787578) (lf 1515697) (lf 1515697)) (node (lf 1026932878448541828) (lf 9297942726354516951070) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8302034753247350751392) (lf 9372081002112122585152) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43432789794827) (lf 3162371) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879686289) (lf 6641530507245635469328) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 9297996777246626889772) (lf 14966989007) (lf 14966989007)) (node (lf 1925323) (lf 1080987063388209236) (lf 1925323) (lf 1925323))) (node (node (lf 10256632915856673923078) (lf 3326269) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 138001528610987) (lf 7896125277042280857616) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852466261) (lf 8265069182209072152622) (lf 7852466261) (lf 7852466261)) (lf 17248952529)) (node (node (lf 7010483411371519295630) (lf 3195253) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96114251527134608856891422) (lf 1080987063388209176) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 2056415) (lf 9371954895824997842998) (lf 2056415) (lf 2056415)) (lf 9372063017957968363734))) (node (node (node (lf 13221568645) (lf 17114587327) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 1080969474624847936) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973352521) (lf 864777995511398430) (lf 5973352521) (lf 5973352521)) (node (lf 1990887) (lf 9371909869724328706120) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 3293453) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236853) (lf 7895918111459421437968) (lf 7852236853) (lf 7852236853)) (node (lf 53331750395977) (lf 8265060173910305767468) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 9372081019704308629600) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 963870386419851398) (lf 3342661) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115557187765) (lf 8855401004873196158992) (lf 106115557187765) (lf 106115557187765)) (node (lf 135804116164759) (lf 9372062977818008420398) (lf 135804116164759) (lf 135804116164759)) (lf 68727597867061)) (node (node (lf 53328528744465) (lf 3219847) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371810785588751548574) (lf 9371729701549977747484) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832738461) (lf 8265060181606887161914) (lf 14832738461) (lf 14832738461)) (lf 136905775554777))) (node (node (node (lf 13490004101) (lf 70926889525345) (lf 13490004101) (lf 13490004101)) (node (lf 130304812916909) (lf 1008918479804039244) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443753096) (lf 9371864810638310735902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 1135019264605585484) (lf 15906676933) (lf 15906676933))) (node (node (lf 44532435656719) (lf 3162391) (lf 44532435656719) (lf 44532435656719)) (node (lf 135802505339063) (lf 8264925050528321617936) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912858317001) (lf 9298239971626505338924) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175161551) (lf 2097280) (lf 16175161551) (lf 16175161551))) (node (node (lf 6862900449933387776138) (lf 3359063) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996946589) (lf 963857187447488536) (lf 103915996946589) (lf 103915996946589)) (node (lf 66526963769429) (lf 9150503893848021368884) (lf 66526963769429) (lf 66526963769429)) (lf 1135043461982863540)) (node (node (lf 123705863938193) (lf 113262784528408) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421857) (lf 8855301932278463594524) (lf 106115691421857) (lf 106115691421857)) (node (lf 17114587351) (lf 9150485886046581620800) (lf 17114587351) (lf 17114587351)) (lf 17114833147))) (node (node (node (lf 3020136465) (lf 141304358772929) (lf 3020136465) (lf 3020136465)) (node (lf 12819226795) (lf 1117015863829921888) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323595) (lf 9372026940224896368670) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 9150548944137946316878) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 3162411) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 8264979093723850162192) (lf 16711622839) (lf 16711622839)) (node (lf 132506252353737) (lf 8855274920576303972398) (lf 132506252353737) (lf 132506252353737)) (lf 1144046262452797614)) (node (node (lf 34636831121431) (lf 3195235) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823350956087) (lf 918844280247222296) (lf 69823350956087) (lf 69823350956087)) (node (lf 123159866687688) (lf 8265006136212335362102) (lf 123159866687688) (lf 123159866687688)) (lf 113039213253971785714155574)) (node (node (lf 12282355879) (lf 878304193596047406) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 8855401011470265925660) (lf 1663171) (lf 1663171)) (node (lf 106390194929469984315408416) (lf 1080969471202066496) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 139105067245805)))) (node (node (node (node (lf 1335429) (lf 14093889002893308837950) (lf 1335429) (lf 1335429)) (node (lf 1908921) (lf 1080966176089964602) (lf 1908921) (lf 1908921)) (node (lf 6912925769) (lf 7527091324072197799966) (lf 6912925769) (lf 6912925769)) (node (lf 9445746396616225063072) (lf 8855355999663247949896) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 81604190059559036492267526) (lf 3227907) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 7600761199080276983824) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378728590) (lf 864785692092792876) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727060930667) (lf 9150593984532266614870) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10256777044239291965446) (lf 3277119) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150619963546) (lf 9298077826646756917264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986683991) (lf 963865983540953134) (lf 7986683991) (lf 7986683991)) (lf 9445818463007429755056)) (node (node (lf 8191210140627843072142) (lf 3342709) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405495) (lf 7895918118056491204636) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 9372062982216054931510) (lf 1728667) (lf 1728667)) (lf 9372063017957162926262))) (node (node (node (lf 122887) (lf 70927023841393) (lf 122887) (lf 122887)) (node (lf 8633859947400709554314) (lf 1135014321366990912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 9150449838557864919070) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 9371954905720602493000) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3244303) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 6420241635954756255760) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395921) (lf 8265069181109560524844) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091597) (lf 1163278) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48930482233367) (lf 3260743) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916399665325) (lf 9150593946049359642640) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076798002144061571222) (lf 819754093865517108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 112434676557187077582389332)) (node (node (lf 87046200935750735069642768) (lf 3506559) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 9297969746852769595420) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1080966172667183162) (lf 6510338127) (lf 6510338127)) (lf 136905775325369))) (node (node (node (lf 122891) (lf 70926621089857) (lf 122891) (lf 122891)) (node (lf 1062946280693907620) (lf 963883583041880142) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980235) (lf 9298086841542593069086) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 9371909871923351961676) (lf 15369543845) (lf 15369543845))) (node (node (lf 97317584773263) (lf 3293463) (lf 97317584773263) (lf 97317584773263)) (node (lf 135801968320663) (lf 9371729694952907980816) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085573321) (lf 6715425586424339398702) (lf 123709085573321) (lf 123709085573321)) (lf 16175128751)) (node (node (lf 4093911069) (lf 3227993) (lf 4093911069) (lf 4093911069)) (node (lf 7084401006900703232156) (lf 918828887084204056) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332287234073) (lf 1144013269855010868) (lf 53332287234073) (lf 53332287234073)) (lf 2023543)) (node (node (lf 1008894837821505680) (lf 900827138461597726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197744801) (lf 7527172387765978988572) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114587295) (lf 8855355995265201438784) (lf 17114587295) (lf 17114587295)) (lf 17114816755))) (node (node (node (lf 1206988891270283274) (lf 141304224686305) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 12819226767) (lf 1144046257687216240) (lf 12819226767) (lf 12819226767)) (node (lf 130306960662733) (lf 7527055302971760164908) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 9150593980134220103758) (lf 15638241481) (lf 15638241481))) (node (node (lf 5704687641) (lf 3309867) (lf 5704687641) (lf 5704687641)) (node (lf 1116998273120780468) (lf 7896071233846752313360) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8265082710607389065360) (lf 7527136368864564609070) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1144042963649282222)) (node (node (lf 88521357615255) (lf 3342691) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576148527) (lf 1080976068271767576) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354476007624) (lf 9371864823832450269238) (lf 136354476007624) (lf 136354476007624)) (lf 136905775538359)) (node (node (lf 466993) (lf 900827139535339566) (lf 466993) (lf 466993)) (node (lf 55530505183301) (lf 9298239962830412316700) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 9150548936441364922432) (lf 141302345490641) (lf 141302345490641)) (lf 141304224719069)))) (node (node (node (node (lf 1335431) (lf 141304358953151) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 900827140743299136) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468229559387799624) (lf 8855256897381701435422) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 876647) (lf 8265069196502723313736) (lf 876647) (lf 876647))) (node (node (lf 81605370723245044590043142) (lf 3293443) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 168229171806260) (lf 9150287701274697891856) (lf 168229171806260) (lf 168229171806260)) (node (lf 62127843434573) (lf 9150449846254446313516) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 9372026971011221946454) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488007) (lf 3506497) (lf 100615985488007) (lf 100615985488007)) (node (lf 33539064504365) (lf 8265069165716397735952) (lf 33539064504365) (lf 33539064504365)) (node (lf 7986733143) (lf 8855446057362144362542) (lf 7986733143) (lf 7986733143)) (lf 974963)) (node (node (lf 18144022437905) (lf 3277175) (lf 18144022437905) (lf 18144022437905)) (node (lf 140200686117039) (lf 6420241642551826022428) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956932425629850) (lf 8265006138411358617658) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528440393817))) (node (node (node (lf 11208351879) (lf 70927023808609) (lf 11208351879) (lf 11208351879)) (node (lf 4094009387) (lf 918844288233209928) (lf 4094009387) (lf 4094009387)) (node (lf 119310502109321) (lf 900806792530427934) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 7896134317226884448332) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3457297) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134153036538020) (lf 7895981161854204739600) (lf 134153036538020) (lf 134153036538020)) (node (lf 62127843385361) (lf 8265105209906579554348) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127393965) (lf 1540156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671595675) (lf 3359055) (lf 10671595675) (lf 10671595675)) (node (lf 139100906021037) (lf 9298239956233342550032) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777753) (lf 837768492375031860) (lf 1777753) (lf 1777753)) (lf 112434676543674628493180980)) (node (node (lf 87046201075363972785569808) (lf 963859940119330832) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 70922862567457) (lf 7084387479601361141788) (lf 70922862567457) (lf 70922862567457)) (node (lf 8523604055) (lf 9298167921729048674362) (lf 8523604055) (lf 8523604055)) (lf 136905641107641))) (node (node (node (lf 11476787339) (lf 116061638510497148659564608) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 1117005970372755534) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9150548917749667250206) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 9372026965513663807564) (lf 1908967) (lf 1908967))) (node (node (lf 114910844690577) (lf 3293467) (lf 114910844690577) (lf 114910844690577)) (node (lf 9076653869361651826838) (lf 7600878292670588829712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573265) (lf 9297978763947629002798) (lf 123709085573265) (lf 123709085573265)) (lf 17114685647)) (node (node (lf 121508719763613) (lf 3359067) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808193998979228) (lf 837769590141796376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 103971162662587912732344344) (lf 9371909858729212428340) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 66528440279127)) (node (node (lf 1008911880453062800) (lf 1144003926154002462) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197630113) (lf 9371864809538799108124) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332287299617) (lf 927847081992372288) (lf 53332287299617) (lf 53332287299617)) (lf 2072701))) (node (node (node (lf 1207006484530167824) (lf 141303956119745) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 4362477585) (lf 927820693310210064) (lf 4362477585) (lf 4362477585)) (node (lf 1062970472298815690) (lf 9297942734051098345516) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063176) (lf 9298239990318203011150) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1243039680132513816) (lf 3227955) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 4094124075) (lf 9298023783451228373008) (lf 4094124075) (lf 4094124075)) (node (lf 8855446076609772716176) (lf 8855301942174068244526) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13577312604388730732592)) (node (node (lf 105014166282391) (lf 3260781) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 1008919572671741976) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608356753915930) (lf 8855364996966898057270) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775440087)) (node (node (lf 1450151) (lf 1080959579020197934) (lf 1450151) (lf 1450151)) (node (lf 1459221260487163973) (lf 8264916051025648255006) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 123709890961569) (lf 9150593972437638709312) (lf 123709890961569) (lf 123709890961569)) (lf 139104664527037)))) (node (node (node (node (lf 1597579) (lf 140204578889919) (lf 1597579) (lf 1597579)) (node (lf 10994736874783114616842) (lf 963875884313002048) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1468229559387799558) (lf 8855274911780210950174) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1892581) (lf 9371873840927309676616) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3178765) (lf 87420906365063) (lf 87420906365063)) (node (lf 168232929935414) (lf 7084261372214724771856) (lf 168232929935414) (lf 168232929935414)) (node (lf 44535523123217) (lf 8855337969871575646252) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630956) (lf 9298240000213807661152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 819742003734659206) (lf 3195205) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 95509714830349899919687708) (lf 9371873810140984098832) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 119311441748119) (lf 9150666020136072118318) (lf 119311441748119) (lf 119311441748119)) (lf 16846348531)) (node (node (lf 53330676293663) (lf 3424633) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551833759) (lf 6862972507520915324956) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 9371810782835944980538) (lf 15101305037) (lf 15101305037)) (lf 113643749955258445145505848))) (node (node (node (lf 4899151881) (lf 70927023611969) (lf 4899151881) (lf 4899151881)) (node (lf 103915728511147) (lf 1008916280780783688) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211803272) (lf 8265060166213724373022) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906709733) (lf 9298086866831360507980) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600842271574514024582) (lf 3227925) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7986470967) (lf 6862972500923845558288) (lf 7986470967) (lf 7986470967)) (node (lf 101553901283135817486237712) (lf 8855446056262632734764) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368015970476) (lf 1769560) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671579275) (lf 3260753) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472885) (lf 864776894657298456) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332287348809) (lf 7896071253637961613364) (lf 53332287348809) (lf 53332287348809)) (lf 139104933028021)) (node (node (lf 106113677910161) (lf 1080971122617221136) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268019740704) (lf 7527136358968959959068) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101321423) (lf 9372080998813587701818) (lf 15101321423) (lf 15101321423)) (lf 9187586568371679461560))) (node (node (node (lf 909820593553129611) (lf 141304358969585) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12819243183) (lf 1008923977362178134) (lf 12819243183) (lf 12819243183)) (node (lf 6241787981) (lf 9298167906335885885470) (lf 6241787981) (lf 6241787981)) (node (lf 7584161893) (lf 1008919572671791182) (lf 7584161893) (lf 7584161893))) (node (node (lf 936845490254913678) (lf 3244321) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4362543129) (lf 7084387473004291375120) (lf 4362543129) (lf 4362543129)) (node (lf 114912724066449) (lf 7600896323561772761134) (lf 114912724066449) (lf 114912724066449)) (lf 17114652847)) (node (node (lf 120958896808090) (lf 3490145) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738356244511) (lf 963875879145439256) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622509769) (lf 837769591886659638) (lf 123709622509769) (lf 123709622509769)) (lf 113039213253971786519593046)) (node (node (lf 12148121765) (lf 864785697394393132) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595480224) (lf 9150512887853136592924) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 106389051217826615441096736) (lf 9150512907644345892928) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 68727329366077))) (node (node (node (lf 43431850270727) (lf 9482770506747171569856) (lf 43431850270727) (lf 43431850270727)) (node (lf 12953460911) (lf 1080943082922508304) (lf 12953460911) (lf 12953460911)) (node (lf 6376005711) (lf 7527109346167288709164) (lf 6376005711) (lf 6376005711)) (node (lf 16846266603) (lf 9372081009808703979598) (lf 16846266603) (lf 16846266603))) (node (node (lf 30238650343447) (lf 3178813) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528627387) (lf 7896107262643771342864) (lf 138001528627387) (lf 138001528627387)) (node (lf 16309182611) (lf 8265042160611307880494) (lf 16309182611) (lf 16309182611)) (lf 16175177961)) (node (node (lf 87421577519247) (lf 3375473) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216672799) (lf 1008923970718318616) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 9150548930943806783542) (lf 2056413) (lf 2056413)) (lf 140204310421687)) (node (node (lf 1450149) (lf 107214463991860) (lf 1450149) (lf 1450149)) (node (lf 1026932878649893058) (lf 7084333437505344225310) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709622460577) (lf 9298239982621621616704) (lf 123709622460577) (lf 123709622460577)) (lf 9445872513900345131196))))) (node (node (node (node (node (lf 1106053) (lf 2089087) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 900827140340645946) (lf 1450121) (lf 1450121)) (node (lf 5839118409) (lf 9371729702649489375262) (lf 5839118409) (lf 5839118409)) (node (lf 9445746397716005191840) (lf 918844280784126024) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 43433863536651) (lf 3187075) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686381) (lf 6862891436130552741904) (lf 16174686381) (lf 16174686381)) (node (lf 14027448463) (lf 7379562415175108132908) (lf 14027448463) (lf 14027448463)) (node (lf 1925291) (lf 1117024657037197396) (lf 1925291) (lf 1925291))) (node (node (lf 10256777031044749778950) (lf 3162431) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 855787295844155546) (lf 8265060158517142978576) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7852433477) (lf 8855364992568851546158) (lf 7852433477) (lf 7852433477)) (lf 17248952497)) (node (node (lf 8191075032088930599054) (lf 3228021) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96114251527134608856825886) (lf 1135039055815114776) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1826971) (lf 9150666024534118629430) (lf 1826971) (lf 1826971)) (lf 9372063017957968363702))) (node (node (node (lf 13221798021) (lf 9445881521099733975230) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649227) (lf 1080971125838446656) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436416009) (lf 7896071241543333707806) (lf 5436416009) (lf 5436416009)) (node (lf 1892547) (lf 8855446071655795523656) (lf 1892547) (lf 1892547))) (node (node (lf 113811198713999) (lf 3326221) (lf 113811198713999) (lf 113811198713999)) (node (lf 958517) (lf 8264852992934283558928) (lf 958517) (lf 958517)) (node (lf 62127843418185) (lf 8855355984270085161004) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 9298276037806919712880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 3162439) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115557187757) (lf 9298122862643030704144) (lf 106115557187757) (lf 106115557187757)) (node (lf 135804653068439) (lf 9372080992216517935150) (lf 135804653068439) (lf 135804653068439)) (lf 66528305913909)) (node (node (lf 53330676293657) (lf 3441021) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588751483038) (lf 6715425576528734748700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16980353181) (lf 7896134307331279798330) (lf 16980353181) (lf 16980353181)) (lf 136905775554745))) (node (node (node (lf 13490069641) (lf 70926889525313) (lf 13490069641) (lf 13490069641)) (node (lf 130304812884133) (lf 1135019269370642508) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 7896134291938117009438) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 8265105227498765598796) (lf 15906676901) (lf 15906676901))) (node (node (lf 5436088337) (lf 3211543) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 8855220860888101011472) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085573325) (lf 9372026947921477763116) (lf 123709085573325) (lf 123709085573325)) (lf 16175161519)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 1008893184392282136) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287332377) (lf 9298077846437966217268) (lf 53332287332377) (lf 53332287332377)) (lf 1117027414004498612)) (node (node (lf 123708011454621) (lf 123156241842200) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744829) (lf 9150449837458353291292) (lf 141300197744829) (lf 141300197744829)) (node (lf 14967038111) (lf 9298059838636526469184) (lf 14967038111) (lf 14967038111)) (lf 16980599027))) (node (node (node (lf 5167620113) (lf 141304224751857) (lf 5167620113) (lf 5167620113)) (node (lf 11745452175) (lf 1135030262339436640) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871749) (lf 9372062969021915398174) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 9298122896727891165262) (lf 15638257865) (lf 15638257865))) (node (node (lf 115459056910483) (lf 3195179) (lf 115459056910483) (lf 115459056910483)) (node (lf 12953526453) (lf 7379562399781945344016) (lf 12953526453) (lf 12953526453)) (node (lf 123709085524113) (lf 9150422825756193669166) (lf 123709085524113) (lf 123709085524113)) (lf 1080992568866095278)) (node (node (lf 34636831121423) (lf 3228003) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356146207) (lf 927851479636181016) (lf 35738356146207) (lf 35738356146207)) (node (lf 136354476007638) (lf 9298023804341949300790) (lf 136354476007638) (lf 136354476007638)) (lf 113039213249465437307715638)) (node (node (lf 11745419399) (lf 864786796906020910) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 9298122869240100470812) (lf 1728707) (lf 1728707)) (node (lf 123710025179345) (lf 1135012667535818816) (lf 123710025179345) (lf 123710025179345)) (lf 139105067245757)))) (node (node (node (node (lf 1597573) (lf 17249067259) (lf 1597573) (lf 1597573)) (node (lf 1908873) (lf 1135009371618508858) (lf 1908873) (lf 1908873)) (node (lf 5839069191) (lf 7600878300367170224158) (lf 5839069191) (lf 5839069191)) (node (lf 843877) (lf 9150503904843137646664) (lf 843877) (lf 843877))) (node (node (lf 81605370651179753903570950) (lf 3252619) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8855301943827497320592) (lf 7895909104260166680592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 7896071249239915102252) (lf 1712209) (lf 1712209)) (node (lf 62129722712141) (lf 9298167937122211463254) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126003273486385306) (lf 9371864802941729341456) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 5973401623) (lf 1080959575597416494) (lf 5973401623) (lf 5973401623)) (lf 1990771)) (node (node (lf 8191210140077751713934) (lf 3162487) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 8855148809891132719132) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056395) (lf 7379562422871689527354) (lf 2056395) (lf 2056395)) (lf 9372058511608756486326))) (node (node (node (lf 188423) (lf 70927023841377) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 1144019869408149568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 9298023791147809767454) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 9150666034429723279432) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955783) (lf 3260687) (lf 113810124955783) (lf 113810124955783)) (node (lf 103366442524836) (lf 6862963493724590800912) (lf 103366442524836) (lf 103366442524836)) (node (lf 62127843418129) (lf 8855364991469339918380) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091565) (lf 1228822) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5972959257) (lf 3293511) (lf 5972959257) (lf 5972959257)) (node (lf 103916399665309) (lf 9298167898639304491024) (lf 103916399665309) (lf 103916399665309)) (node (lf 1108004270019068054) (lf 8264961099116549947444) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 112434676557187077582389300)) (node (node (lf 87046201075363972919820312) (lf 3178881) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356260897) (lf 6863008536317934354460) (lf 35738356260897) (lf 35738356260897)) (node (lf 8523620447) (lf 8265105217603160948794) (lf 8523620447) (lf 8523620447)) (lf 141303956283609))) (node (node (node (lf 352267) (lf 70926620958785) (lf 352267) (lf 352267)) (node (lf 1062952877965025450) (lf 1008919577168183374) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15772278987) (lf 1080950779504394270) (lf 15772278987) (lf 15772278987)) (node (lf 9003074085041038983332) (lf 8855446073854818779212) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114909770817679) (lf 3326231) (lf 114909770817679) (lf 114909770817679)) (node (lf 855785096552431766) (lf 6862999522521609830416) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 132505178595529) (lf 8264952088618760306734) (lf 132505178595529) (lf 132505178595529)) (lf 17114734799)) (node (node (lf 4093911069) (lf 3277145) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401697964) (lf 1080959575597105176) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66526963769369) (lf 8265105214304626065460) (lf 66526963769369) (lf 66526963769369)) (lf 66528440377431)) (node (node (lf 1008911880453079196) (lf 918841536971112478) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171361) (lf 7896107269240841109532) (lf 106115557171361) (lf 106115557171361)) (node (lf 9371954918370892693662) (lf 9150503900445091135552) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17114816699))) (node (node (node (lf 1207006483456327690) (lf 141304224555201) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 7010555477762724118670) (lf 1144046259834699888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629957) (lf 7600842279266732589100) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712081641) (lf 9298167932724164952142) (lf 16712081641) (lf 16712081641))) (node (node (lf 5704687645) (lf 3326251) (lf 5704687645) (lf 5704687645)) (node (lf 1531963) (lf 8265006115321614434320) (lf 1531963) (lf 1531963)) (node (lf 8855378520966094717072) (lf 7600923345159537033262) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1974385)) (node (node (lf 88521357615247) (lf 3178861) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 1117004865827602456) (lf 34638576148511) (lf 34638576148511)) (node (lf 778333) (lf 927841584434233398) (lf 778333) (lf 778333)) (lf 140204444672231)) (node (node (lf 401417) (lf 927837191689322542) (lf 401417) (lf 401417)) (node (lf 55531042086981) (lf 9372026939125384740892) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 9298122889031309770816) (lf 123710025113761) (lf 123710025113761)) (lf 141304224719037)))) (node (node (node (node (lf 1597575) (lf 17249067231) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 918839888039215168) (lf 58827831894059) (lf 58827831894059)) (node (lf 1468220762757857286) (lf 9371765731446508404766) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 942183) (lf 8855365006862502707272) (lf 942183) (lf 942183))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1378164162030911540) (lf 9297861653864642740240) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 44535523155985) (lf 9298023798844391161900) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930605) (lf 9372062999808240975958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532423) (lf 3522881) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723839311901) (lf 8855364976076177129488) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986667543) (lf 9150593962542034059310) (lf 7986667543) (lf 7986667543)) (lf 16577896691)) (node (node (lf 35736342749209) (lf 3309943) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117023) (lf 7084324429206577840156) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 8855301948771138011194) (lf 6510321749) (lf 6510321749)) (lf 70926621139033))) (node (node (node (lf 11208417415) (lf 70927023808577) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 927851485340483656) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668971721) (lf 8265042151815214858270) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852630117) (lf 8265069198701746569292) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842263877932630150) (lf 3522833) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925860) (lf 8264916043329066860560) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 62128917192721) (lf 8855401020266358947884) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 1556542) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537361555) (lf 3178833) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 9372026932528314974224) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332287348821) (lf 7896044232040197341236) (lf 53332287348821) (lf 53332287348821)) (lf 139104933028083)) (node (node (lf 88521357631633) (lf 1008895936393117712) (lf 88521357631633) (lf 88521357631633)) (node (lf 96716463925156082222497824) (lf 8264979100320919928860) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523604047) (lf 9371954898024021098554) (lf 8523604047) (lf 8523604047)) (lf 9445854497302812360920))) (node (node (node (lf 13624270987) (lf 141304359002361) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 1144027568137027662) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436448843) (lf 9371909846634584522782) (lf 5436448843) (lf 5436448843)) (node (lf 16577798375) (lf 9298276018015710412876) (lf 16577798375) (lf 16577798375))) (node (node (lf 792721505079378056) (lf 3490079) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1107989974220062870) (lf 819734302656217104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 132505178595473) (lf 7084387489496965791790) (lf 132505178595473) (lf 132505178595473)) (lf 17114685615)) (node (node (lf 103364831715482) (lf 3318163) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564735) (lf 1008908577555300376) (lf 1564735) (lf 1564735)) (node (lf 103972048106303450790821912) (lf 8855446060660679245876) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 66528440148023)) (node (node (lf 1351843) (lf 1144021518340046878) (lf 1351843) (lf 1351843)) (node (lf 7121298999747529801888) (lf 927827290783072284) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70925010280481) (lf 7896134310629814681664) (lf 70925010280481) (lf 70925010280481)) (lf 70926889558125))) (node (node (node (lf 1171471) (lf 141303419248833) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 79170474541072) (lf 7583834161) (lf 7583834161)) (node (lf 1062970472097464516) (lf 7084360466799689891884) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1925227) (lf 9372026966613175435342) (lf 1925227) (lf 1925227))) (node (node (lf 151738242203672) (lf 3277107) (lf 151738242203672) (lf 151738242203672)) (node (lf 4228341803) (lf 9371810759746200797200) (lf 4228341803) (lf 4228341803)) (node (lf 5839167571) (lf 9150449847353957941294) (lf 5839167571) (lf 5839167571)) (lf 13577380161132188794928)) (node (node (lf 122606352326807) (lf 3309933) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705567) (lf 1117005965339246616) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 9371873831031705026614) (lf 1827037) (lf 1827037)) (lf 136905775440055)) (node (node (lf 1515687) (lf 1080971124630487086) (lf 1515687) (lf 1515687)) (node (lf 1459221260487196741) (lf 8855211861385427648542) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 123709890896033) (lf 9298167925027583557696) (lf 123709890896033) (lf 123709890896033)) (lf 139104664395965)))) (node (node (node (node (lf 1335443) (lf 17114816703) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383498) (lf 963877535526600768) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1646665) (lf 9150422816960100646942) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 1117002666804412488) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3195149) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 7379409277394614468624) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 7600977387255553949740) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 9372026976508780085344) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963857191810515078) (lf 3227973) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 95509714830349899919622172) (lf 963849490866536464) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 135804653084887) (lf 9298239972726016966702) (lf 135804653084887) (lf 135804653084887)) (lf 16577880275)) (node (node (lf 18143888220177) (lf 3449251) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551768223) (lf 7084333436405832597532) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980386013) (lf 8265042167208377647162) (lf 16980386013) (lf 16980386013)) (lf 113643749955257345633878072))) (node (node (node (lf 9731907719) (lf 70926889590897) (lf 9731907719) (lf 9731907719)) (node (lf 130304007577771) (lf 1135017070347386952) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044949476249731208) (lf 8855355976573503766558) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443580645) (lf 963882476215369804) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 7986405399) (lf 7084333429808762830864) (lf 7986405399) (lf 7986405399)) (node (lf 101553901350691461298487312) (lf 9150593961442522431532) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9298226494919463764140) (lf 1933420) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12550660251) (lf 3342673) (lf 12550660251) (lf 12550660251)) (node (lf 106115557073053) (lf 927827290380009496) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332287348761) (lf 8265006135112823734324) (lf 53332287348761) (lf 53332287348761)) (lf 136905641205941)) (node (node (lf 123705863954577) (lf 98966985670680) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228420168508112928) (lf 7600923335263932383260) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 17114603743) (lf 7527172407557188288576) (lf 17114603743) (lf 17114603743)) (lf 9445854497302006923448))) (node (node (node (lf 5167521803) (lf 141304358969569) (lf 5167521803) (lf 5167521803)) (node (lf 11879702671) (lf 1080981569252753494) (lf 11879702671) (lf 11879702671)) (node (lf 7315529805) (lf 9371954882630858309662) (lf 7315529805) (lf 7315529805)) (node (lf 8121098345) (lf 1117005965339295822) (lf 8121098345) (lf 8121098345))) (node (node (lf 7674638256168252850312) (lf 3277089) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 7379535378184181071888) (lf 8120639513) (lf 8120639513)) (node (lf 132506252353741) (lf 837765193840148526) (lf 132506252353741) (lf 132506252353741)) (lf 15503843503)) (node (node (lf 120958896832669) (lf 3514795) (lf 120958896832669) (lf 120958896832669)) (node (lf 69823350956091) (lf 1008911876090232856) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930391) (lf 8264979114614571089974) (lf 136904298930391) (lf 136904298930391)) (lf 113039213253971786519593014)) (node (node (lf 11611185285) (lf 878307491996762156) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933327044768) (lf 9298086840443081441308) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106390194929471084095537184) (lf 9298086860234290741312) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 114852675792889672658419804))) (node (node (node (lf 25840603766799) (lf 9482770506746634698944) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 5829873768000938803216) (lf 11879702673) (lf 11879702673)) (node (lf 5436465167) (lf 8264979109117012951084) (lf 5436465167) (lf 5436465167)) (node (lf 15906726091) (lf 1008923970718318676) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836387863) (lf 3244349) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399583387) (lf 8265042144118633463824) (lf 103916399583387) (lf 103916399583387)) (node (lf 1089988771729391762) (lf 7896125293534955274286) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17248952557)) (node (node (lf 105014032031887) (lf 3457393) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216607263) (lf 1080981565829988376) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810587) (lf 8855446061760190873654) (lf 1810587) (lf 1810587)) (lf 135805995245751)) (node (node (lf 1515685) (lf 837769597188259894) (lf 1515685) (lf 1515685)) (node (lf 918844288368394372) (lf 8264925058224903012382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345441441) (lf 9372026958916594040896) (lf 141302345441441) (lf 141302345441441)) (lf 9445872513900345000124))))) (node (node (node (node (node (lf 1138821) (lf 70927023792191) (lf 1138821) (lf 1138821)) (node (lf 1908913) (lf 963872585778118714) (lf 1908913) (lf 1908913)) (node (lf 6912860233) (lf 7084360459103108497438) (lf 6912860233) (lf 6912860233)) (node (lf 9445746397716005126304) (lf 7896125307828606435400) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 25840603750407) (lf 3195139) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953460881) (lf 7084252365015470014480) (lf 12953460881) (lf 12953460881)) (node (lf 13893197967) (lf 7527136367765052981292) (lf 13893197967) (lf 13893197967)) (node (lf 16846250155) (lf 1135039055815114836) (lf 16846250155) (lf 16846250155))) (node (node (lf 10256777044239291973655) (lf 3211583) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1126004373065261226) (lf 8855355968876922372112) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 102762974726248130400632900) (lf 9150512897748741242926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16174948529)) (node (node (lf 8191210140627843104918) (lf 3277173) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608588390430) (lf 6420178592157042720796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1728715) (lf 9298239977124063477814) (lf 1728715) (lf 1728715)) (lf 9372063017957968232630))) (node (node (node (lf 1105927) (lf 2105473) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1116999922857476160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852101) (lf 8265006123018195828766) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 9150593976835685220424) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3162383) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852236853) (lf 8855148803294062952464) (lf 7852236853) (lf 7852236853)) (node (lf 44535388905489) (lf 9371864818334892130348) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091621) (lf 9372063014101892137072) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2214797335) (lf 3211591) (lf 2214797335) (lf 2214797335)) (node (lf 106115557187741) (lf 9371909838938003128336) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108007568621101266) (lf 6863008549512073887796) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727329300565)) (node (node (lf 53330676293649) (lf 3359103) (lf 53330676293649) (lf 53330676293649)) (node (lf 9371810785588483047582) (lf 7896017197248293535772) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1135030266232406172) (lf 8265069188806141919290) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141303956299993))) (node (node (node (lf 900799099506311300) (lf 70926889394241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580123812) (lf 113262784577614) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893214411) (lf 8265069173412979130398) (lf 13893214411) (lf 13893214411)) (node (lf 16443547845) (lf 8855401037858544992332) (lf 16443547845) (lf 16443547845))) (node (node (lf 82209907429036952849072136) (lf 3227927) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 9150368766067990708240) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595533) (lf 9298276000423524368428) (lf 132505178595533) (lf 132505178595533)) (lf 17114734823)) (node (node (lf 237595) (lf 3178841) (lf 237595) (lf 237595)) (node (lf 139100905971869) (lf 1080950779503951896) (lf 139100905971869) (lf 139100905971869)) (node (lf 48933972287513) (lf 7896134304032744914996) (lf 48933972287513) (lf 48933972287513)) (lf 1135041812513980596)) (node (node (lf 123708011454609) (lf 878307490923020316) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 9298023790048298139676) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587343) (lf 7600977398250670227520) (lf 17114587343) (lf 17114587343)) (lf 16980599019))) (node (node (node (lf 5167751185) (lf 141304224751841) (lf 5167751185) (lf 5167751185)) (node (lf 12819226791) (lf 1144037461594194016) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 6862972516317008347180) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145189) (lf 9371909873022863589454) (lf 16175145189) (lf 16175145189))) (node (node (lf 3557007385) (lf 3244331) (lf 3557007385) (lf 3557007385)) (node (lf 16711622837) (lf 7527136352371890192400) (lf 16711622837) (lf 16711622837)) (node (lf 132505178546321) (lf 9297996778346138517550) (lf 132505178546321) (lf 132505178546321)) (lf 1144046262452601006)) (node (node (lf 34636696838159) (lf 3260771) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823350956079) (lf 112155823800344) (lf 69823350956079) (lf 69823350956079)) (node (lf 136354006221000) (lf 8265042165009354391606) (lf 136354006221000) (lf 136354006221000)) (lf 140204444672243)) (node (node (lf 12282290311) (lf 878307492130979886) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 9371909845535072895004) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 8265105220901695832128) (lf 141302345490649) (lf 141302345490649)) (lf 139105067180221)))) (node (node (node (node (lf 1138823) (lf 141304358985919) (lf 1138823) (lf 1138823)) (node (lf 8560118009300832780424) (lf 1144016570873266234) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 6912925775) (lf 7896026205547059920926) (lf 6912925775) (lf 6912925775)) (node (lf 876645) (lf 9298077857433082495048) (lf 876645) (lf 876645))) (node (node (lf 81605370723237347941498886) (lf 3260675) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873589) (lf 8264843985735028801552) (lf 3959873589) (lf 3959873589)) (node (lf 44535523156041) (lf 8265006130714777223212) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478797) (lf 9371954913417183887446) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532435) (lf 3375425) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004372998013082) (lf 927820693713305616) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65426915254295) (lf 8265105211006091182126) (lf 65426915254295) (lf 65426915254295)) (lf 7986913395)) (node (node (lf 1318945) (lf 3211639) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 9297870667660967264284) (lf 106115691372719) (lf 106115691372719)) (node (lf 1663131) (lf 864793388674187322) (lf 1663131) (lf 1663131)) (lf 2039929))) (node (node (node (lf 9597689991) (lf 70927023841345) (lf 9597689991) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 1144021520621748288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 9371810767442782191646) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 9372026963314640552008) (lf 1990819) (lf 1990819))) (node (node (lf 113811198828687) (lf 3326223) (lf 113811198828687) (lf 113811198828687)) (node (lf 134153036562613) (lf 7084324422609508073488) (lf 134153036562613) (lf 134153036562613)) (node (lf 62128917192777) (lf 9150512896649229615148) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 1310752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84628054252200188107210760) (lf 3342663) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021045) (lf 9371954874934276915216) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108007568621101206) (lf 8855256909476329340980) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 112434676557187077582258228)) (node (node (lf 87046201075363972919820304) (lf 918841536031588368) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 70922862583869) (lf 7084369465202851627036) (lf 70922862583869) (lf 70922862583869)) (node (lf 6510338079) (lf 8855446063959214129210) (lf 6510338079) (lf 6510338079)) (lf 141303956283577))) (node (node (node (lf 2885804043) (lf 70926084087873) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674276) (lf 1008919579315667022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893197963) (lf 8265105202209998159902) (lf 13893197963) (lf 13893197963)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559503) (lf 3424537) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287311014) (lf 7896017190651223769104) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 114912858284177) (lf 8264961095818015064110) (lf 114912858284177) (lf 114912858284177)) (lf 17114734767)) (node (node (lf 499741) (lf 3293529) (lf 499741) (lf 499741)) (node (lf 9298023808194401697948) (lf 837768490630152216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66526426767385) (lf 8855401024664405458996) (lf 66526426767385) (lf 66526426767385)) (lf 69827109511255)) (node (node (lf 8265006124671624773776) (lf 927848736225869854) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557105825) (lf 9298059818845317169180) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843297) (lf 9298077853035035983936) (lf 1843297) (lf 1843297)) (lf 16846315707))) (node (node (node (lf 1207006484530069514) (lf 141303956250849) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 4362477615) (lf 702640708586242064) (lf 4362477615) (lf 4362477615)) (node (lf 990906280989769924) (lf 8264925065921484406828) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175145161) (lf 9371954909019137376334) (lf 16175145161) (lf 16175145161))) (node (node (lf 151736094523416) (lf 3162419) (lf 151736094523416) (lf 151736094523416)) (node (lf 4228358203) (lf 8855301925681393827856) (lf 4228358203) (lf 4228358203)) (node (lf 8855446076609906966672) (lf 7896071250339426730030) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 70926084186193)) (node (node (lf 105014166282395) (lf 3195245) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705591) (lf 113255335444504) (lf 69823216705591) (lf 69823216705591)) (node (lf 761931) (lf 7896134305132256542774) (lf 761931) (lf 761931)) (lf 140204444672215)) (node (node (lf 860209) (lf 927848737299611694) (lf 860209) (lf 860209)) (node (lf 1459212463857270853) (lf 7084324430306089467934) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 123709890961617) (lf 9371909865326282195008) (lf 123709890961617) (lf 123709890961617)) (lf 141304224653501)))) (node (node (node (node (lf 1204363) (lf 17249067199) (lf 1204363) (lf 1204363)) (node (lf 10994520702001000833034) (lf 918841539252813888) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1468229558850879494) (lf 7527109338470707314718) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 942187) (lf 9150512912042392404040) (lf 942187) (lf 942187))) (node (node (lf 87420906365067) (lf 3326211) (lf 87420906365067) (lf 87420906365067)) (node (lf 168232929902644) (lf 6346391609265000529936) (lf 168232929902644) (lf 168232929902644)) (node (lf 53331750412361) (lf 9371810775139363586092) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 9372081014206750490710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782210711) (lf 3547567) (lf 118209782210711) (lf 118209782210711)) (node (lf 95507501207548606221221916) (lf 9150512881256066826256) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 103367511432038939215151126) (lf 9298167915131978907694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846332147)) (node (node (lf 53328528793625) (lf 3342711) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551866527) (lf 7527046286976412385308) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 9150449853951027707962) (lf 6510321741) (lf 6510321741)) (lf 70926621122649))) (node (node (node (lf 747680011046158471) (lf 70927023743073) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 7315234859) (lf 927851487487967304) (lf 7315234859) (lf 7315234859)) (node (lf 119311039013001) (lf 8855337962174994251806) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693637) (lf 8855365009061525962828) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600842271574581174410) (lf 3178773) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 8855211853688846254096) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461298487368) (lf 9298122878036193493036) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368016167084) (lf 1605700) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537361547) (lf 3211601) (lf 10537361547) (lf 10537361547)) (node (lf 106115557138605) (lf 9298275985030361579536) (lf 106115557138605) (lf 106115557138605)) (node (lf 48934106603593) (lf 8264979113515059462196) (lf 48934106603593) (lf 48934106603593)) (lf 136905641320629)) (node (node (lf 106113677910173) (lf 1008913528579162128) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 8855274910680699322396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8523603999) (lf 9298239979323086733370) (lf 8523603999) (lf 8523603999)) (lf 9445854497302812360888))) (node (node (node (lf 11476885643) (lf 141304359002353) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 117660831105108) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 8855446048566051340318) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023655) (lf 9372062994310682837068) (lf 2023655) (lf 2023655))) (node (node (lf 936836693155233928) (lf 3178785) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543159) (lf 7896026197850478526480) (lf 4362543159) (lf 4362543159)) (node (lf 123709085556937) (lf 7379535394676855488558) (lf 123709085556937) (lf 123709085556937)) (lf 15772278959)) (node (node (lf 120957017759898) (lf 3440993) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738356244535) (lf 1080966172666970136) (lf 35738356244535) (lf 35738356244535)) (node (lf 103972048137830297584074776) (lf 9150593965840568942644) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 65428660084791)) (node (node (lf 1368227) (lf 837764099630121004) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545776) (lf 7896134290838605381660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70925010214945) (lf 8265069192104676802624) (lf 70925010214945) (lf 70925010214945)) (lf 70926889558077))) (node (node (node (lf 25839664226315) (lf 9482770506747171700960) (lf 25839664226315) (lf 25839664226315)) (node (lf 7583703057) (lf 963849490866044944) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472298815684) (lf 7084369473998944649260) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315742763) (lf 9298276019115222040654) (lf 7315742763) (lf 7315742763))) (node (node (lf 151738242203676) (lf 3309875) (lf 151738242203676) (lf 151738242203676)) (node (lf 105016045559979) (lf 7527172381168909221904) (lf 105016045559979) (lf 105016045559979)) (node (lf 16309215443) (lf 9298023799943902789678) (lf 16309215443) (lf 16309215443)) (lf 13577380161131920359472)) (node (node (lf 105014166282383) (lf 3342701) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638307647519) (lf 123151745450008) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810643) (lf 8265105215404137693238) (lf 1810643) (lf 1810643)) (lf 136905775308983)) (node (node (lf 1368201) (lf 837768497676632116) (lf 1368201) (lf 1368201)) (node (lf 125907840344261) (lf 9297933719155262193694) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474209) (lf 9371954901322555981888) (lf 141302345474209) (lf 141302345474209)) (lf 139104127525053)))) (node (node (node (node (lf 1597587) (lf 17114783967) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318601226) (lf 1008911880586788928) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 5436416069) (lf 7527136360068471586846) (lf 5436416069) (lf 5436416069)) (node (lf 1990885) (lf 1144024264971288648) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431687) (lf 3244301) (lf 113809185431687) (lf 113809185431687)) (node (lf 466997) (lf 7526983229984559317008) (lf 466997) (lf 466997)) (node (lf 53331750412305) (lf 918828887621337132) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630434348) (lf 9298276029010826690656) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 963870386419851410) (lf 3260741) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95509714816837451367415836) (lf 1080943082922999824) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 122610110881943) (lf 9372026949020989390894) (lf 122610110881943) (lf 122610110881943)) (lf 2007157)) (node (node (lf 53328528777241) (lf 3506553) (lf 53328528777241) (lf 53328528777241)) (node (lf 7084410014100092207262) (lf 7527055294175667142684) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101304989) (lf 8855337977568157040698) (lf 15101304989) (lf 15101304989)) (lf 141303956300021))) (node (node (node (lf 13490004103) (lf 70926889590881) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125925) (lf 1144024269602144328) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 9150503881753393463326) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241477) (lf 1080976068271833164) (lf 15638241477) (lf 15638241477))) (node (node (lf 2214731791) (lf 3293461) (lf 2214731791) (lf 2214731791)) (node (lf 65425170161687) (lf 7527055287578597376016) (lf 65425170161687) (lf 65425170161687)) (node (lf 101553901350691461298454544) (lf 9298167914032467279916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9298240007367613317292) (lf 1998964) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12550627475) (lf 3375445) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472877) (lf 963856087935844376) (lf 139101174472877) (lf 139101174472877)) (node (lf 48934106505241) (lf 9298023803242437673012) (lf 48934106505241) (lf 48934106505241)) (lf 1135043461982863588)) (node (node (lf 123708011454623) (lf 102265520603160) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421881) (lf 7896071240443822080028) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321375) (lf 8265042170506912530496) (lf 15101321375) (lf 15101321375)) (lf 9445854496202495295672))) (node (node (node (lf 5167620107) (lf 141304358969537) (lf 5167620107) (lf 5167620107)) (node (lf 11745452199) (lf 1080987066810892384) (lf 11745452199) (lf 11745452199)) (node (lf 7315497029) (lf 9150666011339979096094) (lf 7315497029) (lf 7315497029)) (node (lf 7584161865) (lf 8265105228598277226574) (lf 7584161865) (lf 7584161865))) (node (node (lf 936845490254913672) (lf 3293473) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416639157) (lf 7600896307069098344464) (lf 12416639157) (lf 12416639157)) (node (lf 123709085556881) (lf 7896044228741662457902) (lf 123709085556881) (lf 123709085556881)) (lf 17114456239)) (node (node (lf 1302559) (lf 3539297) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 1080969471201902616) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762043081) (lf 9150422830154240180278) (lf 136903762043081) (lf 136903762043081)) (lf 113039213253971786519461942)) (node (node (lf 15369347237) (lf 1008900885470511148) (lf 15369347237) (lf 15369347237)) (node (lf 9445602263833815416992) (lf 963856087936303132) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 106390194929471084095471648) (lf 9371873836529263165504) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304224768245))) (node (node (node (lf 43432789811215) (lf 9482770504547611443392) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 6346382602065745772560) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 8855274919476792344620) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15906726059) (lf 1080981565829988436) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832447000599) (lf 3277117) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393259) (lf 7600977371862391160848) (lf 138001394393259) (lf 138001394393259)) (node (lf 64327403610181) (lf 8855355985369596788782) (lf 64327403610181) (lf 64327403610181)) (lf 16175177937)) (node (node (lf 105014031999119) (lf 3482023) (lf 105014031999119) (lf 105014031999119)) (node (lf 96111964126363120197550110) (lf 1117010363385823256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827027) (lf 9150593966940080570422) (lf 1827027) (lf 1827027)) (lf 140204310192311)) (node (node (lf 1351817) (lf 963870386754863158) (lf 1351817) (lf 1351817)) (node (lf 8412634141899923931268) (lf 8855220868584682405918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 9298276011418640646208) (lf 141302345375905) (lf 141302345375905)) (lf 9445872513899808129212))))))
set_option maxRecDepth 524288 in
private def p529709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ab2805c8371062393c34b8cbc90ef21dc761500987e6401e20b90059eee2462801c7db1fe9400644c892e9fff221445b45698ad23aea7fecf95116d3fee01481271ff30584082494f88ae253a7fbc6a90e153e260168515024e3e227cccf991d810d4e1a98eb2980f0b1c160820e96833abc7558eb503120ec40b28b41180e039c5c44ff58e220a943998f5d05313fce3998ff1800626047f7c9a111053fb63c28ec0871b0e3475a4fc39d6a3f0c7564feb959e2a340738a769fd3013c040821a9fcf12742488e0a9b170aec6c547838f063b023c4c7891d813f9615082989fc7194420b42198cee08627f0c02b009e000a7c0c7130c311c0e3818ec282430484756481b9d82206c75a46bf8052000a1fdc3fb1d6d1aee332866f0dc5057611b82651f01036e06d820501ad05560ae857d02a90ee635f861d0d750ede1db81eb07713f7e05580a700411e2e31086290f051e1e3c386230f151c0e38186e09fbb18dc22f82370d393f6e23c841500561214755411f8b96170c08f4fd9888e171c2c94ba38af615d432b882497230ba442f83d6970f3f645c38ba306ca2e425c3c36706d22e1a7eccbc9173a0df45c4422383b2088c318422f826e04e4117424983fe08141244fd18ac23f427ebc11f1d593f567ea8ea710763a627eac84d106a3a727e9c15f016e3aac7e98ac501122c527e9c07f00fa34127e8c4cb0c01047e08f8011024508b675881d904593f3e47789a111f53e5e0148f9684c309847554fcd905a20ac7124fcb82be05fc0b98eab1d5e012c05f808c9f93183c7784fc78ace135c2b24fc587ca146c38c84fc9f870e541c8811a8a3f179428f856287bf0a1c1ef4f2f9e5e1ad239fc73f0e8e0b9c3de4fc1913223e27dfc91b1f7b268c4a443c5878a3ad27d1c885123126164c88984915f226445748c791ea08dc7d148ad9f621cc2448c89111590bf617f82fd0b25223646381ab111a236a7aecf5d11dd23b644c88ec9f77298c3b88a009f7316f47c94fb78ece1dec6bf4fb58b421cfa7d9c8e51346241a3dcc7190e8d1ed63da820b0f7102ce0598eaa9f63247c4bc89869f5f166c300858108e53eb62d084730b1a1fe2442c88511dd05be0b78eae9f57268448c4fa9932223ca7d3c8ad12f2242a4b9c89112e53e7e7cf821c9f4b3d444c74fa3843a3e8644888e89f3f23cc4c888e685ef0bdc7584f9d85e608727cdceb103b208aa7ccc7150f3e1e127cbc16102053e564d088c29f27166c3004f91846a1a827c7c6eb098e1b8a79bc70f1e6d3e0611882371d6207640298f808fdf121438180b88cff19fc3f782410d6d3e360ec86af0d4a08aa05cc6570dd102de05b800f01713e2e31a87db04720534350807312ea228e4aa88a29f13058c082487d8fde0f4443e4f878d3a3e1647189a112d93e0e22484470dd509961328eb09f031a141154b37966e1dbc5924f7f84a609543728f7d8d0a3ac27bdc5d1129f1bbc25b4895912a253a465c8cb12aa26527bcc87d1d8521fe43f8ec292c73bdc4b14f77934224920d8c1b11186268446b493b92f224ea7bacf1909713dce15b829a8dff1bfc75e4f719e1a23223d1c7a31d753dbe49a88a79342229a7b6c25301153dae49289a1128d205e40b8eb48c87190c75e4f698cde13342204f67915624a64c889289ecb1c0c75c4f5b87c21c343888f5a9ec726444634f618212233644c88cc9eb73d6c75f478d8f1a3b021d3c2c3078e0e9a7afc63f0c96083a7aec9a113013d6e32386309e93195c7a444d589aa3ae27acc3e108053d5e3878635111322244b186189eab1c4c14d4f53918a3d464d188f09e9f22544654f4d91363d2e4d088e29e2b0bcc78a4f4990421baa11fc23f1d613d1e09480f49e073c0c7584ecb82523b2a7a2c2ef05293d0e094850d02113d0630882ef1df53cfe15f810a9e7b0a0c06c4f3b91ca3ce64d188a89e6f1e4c3b04f35884611f420b4f038026003c781403180623ab2799c5d10f2a1542798c22d1d613cbe314873e9e5b268c4724f2b854a0a62794c61106a60d4414e82ed05313c9e30882f305313c961768eec87970f2c75747a78f4e3b02791c6790dfa1ada018c0311d553c863c887609e3f03fc07a48979132225a78ec417096e3c6678c89249e370a2c06c4f19934224d278bcf171e3239ac4258dd69e3321244278dda9e2f39c4734884d1bb13c56119821c9e27249420b4f118eca3c3e4c98f0d92f224aa785c22b1d613c261d38eb49e0f19e437e86e69e0b1cfc75f4035806a3ab2781c67f04553c067568eb51d5e05cc0e845fd8bfa3aba77fc27d1dfd3bf677e84b3096a384a77fc03d013a036277ecb13095e2be277dc2b905353be620b88e51def268c4934ef58182023a779c60f04623bc6026821c9ddf0ebc3eb83189ddb08bc7584eeb802a0014215846907fd3ba6769845f1dcf248c03888a591322292772c657090a1bfc37247098c821c243f486b69dc71c2475e4ee18e2a19043184edf8cfe3af276ec50107e51d8e0a68127054203ba3afc75f0c2a1d8a76dcebd0fde3aca76cc45d1d893b5e328847d0056105a76ac41d08563aec328802b0a161062769c45f0c6e0fc2768c60d0c261a82767c6110c2e1a82766c70f054a0aec14b4ecb8a1a0412764c1d905fa015c1164ec7806203340b880b29d8b08e4049c14f00e5024604880010125) (ReplayFast.packedGroup 6 0xc440c783da86830d0475941c5838a3aba1e1ceb31d5e0f0c75a41c7838e3aba193c3271d6521d643a8ec290db21b4761486990d23b0a1c9c3931d6907360e68eae83a3074475741cf839e3aba0e9c1d31d5d072e0e58eae89e713cc75c44e989d23ae2275c4eb1d7122064408ec290233b0c4088ec090b7216c76145fd9d8617f475d486590ca3b0a1e8cec31d5e0f44759479f9d863b043cf8ebe8fd33b0c75e87e91d7d1eb67618ebb0f5a3afa3f5cec30fd63afa409ceb51d86204c76047a79d861e9c75d46fd9d861bf475e43cb9d860f2c75a43c59d860f147594edb9db63b0a771cec31dc63ae2411cf651d8517e67618ebb0bf23ae21cfc39f1d6902ee05d8eaa8a3b3b0428e8eba902b2054761481f903e3b020baceaf02ea3ab20c0cead03023aaa292cead0a4a3b022f6c8231d6917ae75785ed1d7117a675d85e91d5d05e675781791d55120e2418eb88bcf3b0c2f58eb88bcb3b0c2f38eba88e33aec2f28eb887cf0f9c246868908e114b607c874b0a6614b2401c8270e3e0c4434488028fff209c34483110ffd200634483110e3e200223ac3e70d1211d2237c3e7091a11ba0e0c1c11d5d070e0e18eae81430284755409b81363aaa04ec09d1d5506ee0dd8eae81ab01d40c780d481bb063c246807501b9037e246818f01bd036e0c7848d00ea036a06bc075091a063c06b40d980ea123406c4f1b80ea123478d44d389a63ae277fc48d1dfd032675780c91d55034675c80d11d5d133e2678eb8812f025c75544e789ce3ae204cc0991d550e8e1d18eb487530ea475a430b86220d54108830a861f0d54108830e860b08441aa83110609056e188815a82b30c440c7815886130d541888308890f121c755448989123aaa057c0af1d55122e03a848d091502b60568eaa8147028c755409f813e3aaa054c0a91d5502960528eaa816b02d475543a5874a3ad2783cec31e0e3af205bc0b71d55089e1138eb0845308a47584f039e063af23c3c7871d811dfe3bf8ec08f031e04760477d8efa3b023b5c76b1d811dc63b88ec08ef71dec76042c59d820b1475647758eea3b02168c74b01f20d54168439b87363ad2089c1131d59046608c8eac859f1d2c1aa82ce85ab03e41aa874b05a90e2e1c58eb485873b041618eb485833ad41608eac87330e6475a411182223ab21c7c38f1d6921e643c8ec282ef3ad475781771d5509ae75a826b1d55121675584851d7100ce0198eaa805f00bc75542d386aa1d2c07c82d2859b03e41aa82cc855b0c4415642b18e3e0ac2157c3110e3e0aba123c2110622091a1e9cec307a63aba1e4ceaf07923ad21e7ceb3079e3aba12ec25d1d55032e75780cb1d550f0675983c11d69096e12d8eb48e0f1c1c75c40d39d5e034c75c40cf9d72033c75542579d62095c755487b90f63b0a3a0c7411d7d1d1e3a38ebe8e931d2475f47438e863afa791cec31e463af21a8c3511d650d3e1a78eb2869b0d3475946b78d6e3af235ec6bd1d793ca67948eb28d5b1ab475e46b38d663af2357c6af1d793cf603a848d1e7908861108eb0847f08fc75e423d9d6208f475e423b9d6208ec75942459d66091475e42439d7a090c75942b386221c7c159432f865e3aca1a2c3451d650d1e1a38eb286730ce475942b586221c7c15a432d865a3aca1a1c3431d650cde19b8eb286570cac759416f82de3ad21e6ceaf079a3aca1e3ceaf078e3ad20dac1b51d5d17d675c85f51d5d17fe7618eaf0bfe3ae22fdceaf1d7217ec75d40cd9d5e3aac0668eb89d8f3abc7568eab1d8e3ae22b2c5651d75046e08d8eac823b0474756412382463ab23ddc5330e3e1d2c3dd44418a661234220443d87ce123421e464d8e3e1a241f3864c887f14cc1f3843e887314cc24683e70871110e29983e7091a110a2b1c5631d7513c62788eb88ad715ac75d45678ace3aea1ffc3ff1d6d0ff61fe8eb68803100475b46558caa3b0232bc6571d811c5675f87151d81208676088211d6914867568ec10a423aea164cead1d6a0b2476047a39d7e1e8c76046b58d6a3af21dcc3b91d791ae635c8ebc89df13bc75c44ed89da3ae2352c6a51d79131e2638eb8898b131475c44c989923ae2261c4c31d71137e26f8eb889bb137475c44e189c23ae2236ceb708da3af2233ceb708ce3ae2232ceb708ca3af2230ceb908c23ada234ceb71d7211a475e46a98d523af2235cebd08d63ae2231ceb908c63af2358c6b11d79136e26d8eb888e71a24246847288ef0f9c344848d08ed0fde1fb8eb689b3136475c44d789ae3ae2128c68906220942127c68904220c44127424d8d120c44108824c806f03e403a8036887714cc24683e708753b267598ec91d61090675e8eb304823ac217bceb305ee3ad2343c6871d61098675a82611d61098e75a82631d613b7e76f8eb0844b089475840539d56014c75841d983b23ac2321c6431d6d008e0118eb687f30fe475b46479d7e191c75b43e187c23ada775ceb71d763ae47758ebc9dcb3af47558ec11dca3ae27d5c2e103a1230e01684211d961a161f98fab118508ae00580070d0a08aa7fec1031ffa03c280bc163024e040a7cbc1271f2d02c60588eaaa02b0a9480890139ffe03da115c2590455404638882a5052d23062e08009000a046c0bf848a9133226446047858b8214c44108784a01f0fcc8028fdaa01b0bb47f24125824a)) (q (ReplayFast.packedGroup 6 0x1e0c30d8f04928b2fbc2dd819111822e54648859f0c0625124d5c41d08a60fa432183fa928b21bc64982dd17de218464b85b710d632543e086d10dfa20241d289ab134e25744d4894513322d0464286610f3a1c8c3ed832d18e92d062db855b1916323427a80fd0e9e145a460c5bb16922fbc0c88b950b3e180c0c986ed102e325c5a084a5190a156c2b08c8d1182324a5a0c817155e321c223847301b601cc2378679014a228432186b7074a25e43e98edb05da23fc18e48c181fa1d3c413c2c91fad1e1622c8c8708de166c2d181cc891b116432143df9f563aba115c22b1d610d567568eb5091a230207cc0f90f0a3ad2188d00f1d7108be1178eb0823f047c756418f904e0c440c783de80eb063c03a835516811e2e3c58ec09d773afc75d8fc51d59147e75c8ebb0a3e3ab275eceb91f8e3aea5d1c82706aa2e8a344cebf1e5e3af2124cead1f963ad2108c21106221a241244c079d6a301c7564f8f904e12347fb422384463ac2755cfdf1d553e367ed8eb882bb05747554b9186220d545c84ec3904e3f42381c7031d713ace75f8f991d8502e605c8ec08fdf3e3c75c474b9d863b0475c87ef1d551cfe75e8f8d1d6119fe7618eb31d7a19fc75845338e96209c75f85330e7d3eb62998689091a209c7d7471f891a1a2438f88271f593ede4138533091a3ee27c9c533104e12347c94fb59f6a3afa3dcc7b91d7d3da67db8ec09ecb3eec76042fd9d620bf475943a79d823ad41d38eae9eb314cc7b4487d9d863acc75e887d1d5d3ade7ac8eb6966f2cdc7604f5f9ebe3ada7a4ceb51e923b027adcf5b1d6d182e299818f104e123430541b983723aba0dec1bd1d5d05ce7578eb502e63ab20bfcead1d6a05fc755410d821a3ab20b8ceaf1d5a05c47554607904e12340c786068c0314cc413848d0c011816413818f0a661812304c18f0a66209c2468608904b209c3a583551049061e0c780f906aa061a301c533031e1234301418d81f20d5403a818c830b063c07c80750309062e0c780f906aa01d40c545f79d8617dc75745f39d7617cc75745f19d7617c476145ef9d7617bc75c41c983923aba430c8611d85216642c8ec2872f0e5c75a417b9d5a05ec755417d9d6a05f4755416b9d5e05ac756416d9d5e05b4755480f9d86203c75a480d901a3b0a40cc8191d81207640e8eb480b30164758405780ae3ac202ac0551d5501460288eaa86073ac41818eb486033ad41808eb085f33ad417c8eb285f73ad417d8eb285ff3acc17f8eb0815702ac755439d873a3ad2053c0a71d55148e76085231d59045e08b8eac8a333aec28c8ec08ef31de4760476f8ede3b02298c74b01f214c22aec55d1d75156e2ad8eba8a373aec28d8eac822b045475645278a661d2c293452b8e9614cc07c852a8a5303e429985288a5f14cc07c874b0a5d0e861d08eb48f7f14cc38f88270f7d1ede413874b0e3e1eda3dec8270e9614cc3de485d90ba3b0a433c8671d8521be4378ec28ee71dcc76047778eee3b023b6c76d1d811ed6299871f0e96209c3da47698ed23b023b3c7671d8115862b08eba8abf157c75d47178e2e3afa38cc7191d7d1cee39d8ebe8e6f1cdc75f47ab9d761eac76047a99d821ea476142a99d660aa475f47af9d7e1ebc76147a59d821e9475f47b39d7e1ecc75d42ab9d7e0aac7594025804a3ada136c35500ea084413641519d660544757433186623aca0a9ceb302a63aba42ac8551d8521ae4358ec290af215c76147e19d661f8476147fd904e1c7c18887fc8fcb3acc3f28ebe8fbf3b0c3ef8ebe8fc73afc3f18ebc8fe33af43f88ebe8e6b1cd475f4335866a3aca3f6ceb31d861fb475f47f59d7e1fd475947f79d661fdc75e434986923aca3f9ceb31d7a1fcc75f47e79d661f9c75e433386663aca384cebf1d863af43848eb8821f043c75640e381c63ab2070c0e11d590d2e1a58eb28e8b1d1475f4189831e01d41aa81888307063c07c807506aa060a0abc18f02ad0556188818f02a9097e12f8eb0858f3ad41638eac85973b041658eac84d309a4755426784ce3ad23d8cebb0f623afa3d0cebf0f423b02265c4cb1d7113962728eb888673aec2198eb6886f3aec21b8eb8886b3aec21a8eb888633aec2188eb689c7138c75c442f9d7210bc75b4ed59d723b5475b4ee19d7a3afc7708ec08e3b1c74760471b8e363b0237dc6fb1d791aae3558ebc8e17209c24686890e1513362668eb889a3134475c47398e723afa39ec73d1d7d1a9e3538ebc8c7b18f475f46498c923afa320cebf0c823af231dc63b1d7919163228ebc8c97192c75b463f8c7e3ada201c4031d6d1c163828ec28e031c0475e425984b23ac2132c2651d55205e40b8ec28903120475c46ff8dfe3ae2186c21106220c32183c21106220d54183405b842201d402d40e581f20392216ceb7085a3ae2215cebb1d7210ac75b424b8d12084412547f9904e1a2438f87f88ff7209c188871f0d121fea33ec67d1d7919ee33d8ebc8cf319e475e433d867a3aca19fc33f1d650c961928eb287bb209c0c7835507b921c64388ec290e721cc761433b86763aca191c3231d650e561ca8eb487af209c1aa831107ad06de0db8eae837f06fc757439187223ad21dfceb3077e3ad2431c8631d85217e42f8ec286530ca475943d5831e0d5418883d487b3209c0c7835506220f621edc82706aa) (ReplayFast.packedGroup 6 0x31455780ab008a321404d8c89091e321c2cd8405191a02b42dc8606815b031455780ab008a321404d8c89091e321c2cd812d080a3234645804113ba2184437886b192e324c64a82dd0cc21f042cc87210f3a266c4ce89a50fba11dc323877e8137031455780ab008a01042dd809b1d623e62055c0db0156323c0cb8bef0146322424e868b192102ae06d868b0109026e04285bb014602945f78c6903222e542cf8607128a21841be8c96810b324403b859b025a16cc6428499191216ec05180a50c0e2fbc63488c103220dc45ca8c790272055a03bcc91190e085424984a50b3a322464285bb0c0616ca01eceb1191100de05c8c8f00ee00f4642803f006e068c0cb8aaf17de035c04d40378c4201dc01b8031010a267a04fc43d0cde3242042c621006e01dc018847d191200f4642803f0172027c2238085091617240e6409f8c4200dc03b8031007a321401f80b9191e321c2548f1b1921021605e814508fa009c22984470b46122c2398eff1e3601cc2e3867911361b8c4d0864f1e2500de03b80b9191e00dc63b80ff01f632345f785c51d8206d4557849f095632246438eb1015900de01e8c85007e01dc05c8c8f001e27740f3808517de07440e680fd191a157c6498037013e02740658c89092212746438c910b4619bc05586fd08e616042c3408583ce00f464280770172323c0428c89093e0792055c70b0d5620fc64a4085807e00dc056403d80ee02e464784b1092e12bc5578c89192200f478d809e80ef046403b811318ee0b6408a8c8d0c42021405c8c8f015604bc01c81e5955e06d476040ab8b52234448b895f0ead01de08c8621010a02e46478077019a02b45578c89007202ac2d588b1116a26a448b893312be176c2b7847e80ef18841388c85086e04640428027006e079c0f28c7718d203fc76081b5155e020403b86e708291d664d18887000509c631080b9083a158c3ac803b083a046431080850172323c0028c8b1d823e642ca8133036a168c5578fab0bb625644bf88b312fa02ac13887a70ede1e8c64b882d106e325464886ab01d6200c1a38c7484e317140c68aaf083a323c29885891f06325c1388c6907322d02138c271010232242638c910cbe20dc37b40ab8156031c1388c689f073e0c0c68825090a3ebe41184f09f5717142d685ab192e32243b780ad031a3e0e1cd8b41857a31da3acc41d0c4202e42b546e78dce000a3abc5db0dd3165464545af8e7631d221ac5051915046604280b917de074401e80cd023203ec63b81e7006d046605c8085039a05140e880d3019a00f4310803502323f5c02585630aca107421a842b09b6139c1718ee9041e191433c86b88233021405c81d1019a012c6478bef0b5e188401385090a4204643288c7705b2322c2ca85db12ae2674467812f0076000c20c86e79dee221a310c0b9191e0fb62a28c8a810b02e4647819717de0214095853d022a3232042c0b9191e065c5f7819f172a04cc04285a302ad0e5e37486210dcd021605c8c8f03462abc00280851912133c7cc42159922321c64a86930771021605c8c8f032e2fbc0cf8b950266068c5578479010a085441184e8842b026c2738185192e21fc3d3855f191a14543ac811318ed061640a8189102d021664380b9191e065c5f7819f172a04cc0d18aaf0136009c007800513b6322c7cc84e7085632441f688371092325c64985cb0abe06140c48c8d022620841ce8397081e31dc6348c79044e1d5c0428215112718644b4819d92aa224c00140b9800a02e40ce84e509be3e620cec19d0172036c5a0419d81723e0c6468031013603f45f740b996822abc0ce8193172a2fbc2cf85bf0172030c30180ad0b66322424d8c8481732d04557819d172a064c5f781330b7e3e0c64680bf006202b4055851501fe061c6448c77080a0e6c64284e301713e0e5a08127000a3e0c2ad8f99168200c408a8bef03262abc06d84de9f33321464589dd190e0fa41fe4f838b722d0400289dd025600c408a8bef02ca064c0c88aaf172a167c301860509a6139426f8c850842205c1ff861b0c3a1c0a5a0cf2f168200c40948f83191a3cbc557800513ba17ec2f9855b190a107c24d877f07fa3224321844708e53e0e7978b41006203f45f781b91d813cbe0e18ec1972a3afe0748c8a8eff156c20045878b0e1a0c29884510cae1dfc7c14b41955e03045a04eb9991216ec758c44709152d0655785fb1682322403f8bef03722e540328c8709ae3214757c54719152d062fd800513ba13142658c8508420ff24cfc0c1155d25062a58b488ea71314647474d90461b1c392c82d192d1a2e14580de8b67156c2b08c8b1692324c2d98b410d1632543908eb10b7a181c2cf869181d22e52345cc930b3a181c2c185bd0b7e3ac45f787250ffa064463a8347172916ce2b08c93169210742ad8c910b661bbc4188eaf192e16742de86068b67324c648865d05ba323464584f50b661e744cf895d12823ac442c8811192a3abc3a9874d0b321a2c34986910a0e18644b483f11d6b25544904eb19926323464b874f0cae1e6e38a87828b67324c648865d191a13d43908725192a31d442c8c970b661d3c3c386570f161e6c16f86e31332078c4d48943134e145c166880a9d5f324c6458c950e42190435b8ead8c523c125a0cc93191a322c4358861192a325c390874f0e2a))) (q (q (ReplayFast.packedGroup 6 0x2e62248c8700ee32245a48085017216e4557849b0942321464880d70ab5112603b843b969202146448491191e12541388aae80ef2d24042803713ba01dc646843b190e117432184c702462abc2558065191e2e540dc840317de002422444c7990e32345a48085006e277464283ff094e128c0048aaf191e06f45f7844981fa047221dc077169202140558447191e166c239843b16923234642853f007a159a21dc0ab191e01dc6468085191614e42fe85611926131c36686ab192e20a464a413588b2321c55780c1010a00dc4ed89dd1912126c250849f190a3244647859b08de11dc2c0844908961aac05980b5192a05c406b855b0ac232346458c930a2a1c843658ee081af3e4c06b41239692021464381350876324433782710245126633c863082470a2c5a48085006e01dc64689dd191615940f781b517de03f4091811d05c600240758c7509321414158864b080512663d6873b0e7a1c2c33c86bc887712a42568c8f155e16cc138413580ee323409a8b4880ef170403b8aaf0b0e10ec64384ad0956019422e8c91191e2e542cf86010df910ee2cc843b0b0e170422383f7191616a424c859b1f2611cc79185030fd116a621d8599191617041fb858713b6277436486c30c622d2427b85490a4e1da464945998b0e108c642443b8b0e109c64284398872083421d458780ee16642c38c8f0be62abc2ad8c85094e321c22381ef037212cc6488b49006e2774060878508e61aa420080070da202c22c3c077155e12ac2c3407780ee16660428b488b0f321c0558b488adf32147578b4880ef2d241388c8f093201dc64384a3190a01147ac855f1926323c5a48077190e126422e86fd10661b3464b44c7893232446468b490a7217f43778643098e16ec55784ad190e111c2458c8d13b627745a480370a7217f42b086ef192619e44188c970db21b7c318853d01fe14543bd8c768a7b05c405884fb802e0472263c1c30d2112666478c910952321c25a8aaf00ee2d221cec0ab1912127c55780b99692031c0f28045083a322405e8271191e1274648828b191603a45ca81b501b202e216cc95512e909c60e181ef972a3afc5a440d790de035c64941e59912321424b8f2f191d044e3338f8e818f137c2708c9109b632246478b490072152c0898849007a324a056cc851912101464640ab8b9e01dc55781a303a6168c0e885c90266111c01b89db13ba12c425a8c8519221b2405583f907ee122c0bb80af01521b0c3668c69004218c464b837309f631e43e785928157168c23740798e2e164a03bc4c90156132422384790b9e324403c84c900ee02f422385cf08a600dc2ba85c10b92171c6468bef039a325c29e80fd028a048c2398073056e1aac44d8c95134220b4477887b20221eb2055c5cf088e021437680ad0aea16142e485c7039a325c41b8473015502b62e78479088e01e624580ac8073321464784530986136c26c8c89155e32440d1803903a6051408a85ab190a10ac03c897f12b21d5a03cc277116625f406380791dd201c4379889f0cb606464c8891d07e100f66458191191e16540758c7501d22e546428563007600f40f287ad0bc614144ab899d126210a432f88231921079664785a303ca324441b8843192e325439d83470f861ff20f2cc8f0b2a138426381d1191204cc2d585db12ae25644ce897f126222cc0f285050e6e1cf439d8c95105a079c64b41eb873a020463441e793b627743a686c10c6107962638c8909c22abc2d1842902b607bc1a380c7192a02044168c690d9e325a01ecc8f092e12c46448aaf0b8200f20c8cc8b01d631d417380e9172a00dc4ee85fb0aba06e42b08c8d17de03f408e800903221004323864b0561064620f8c84822b045464681358a72322a08acc91191615142a385490a0603a40758501191e32146498647172a31d42dc81c30b3e1cec557821509ae12847c98c89088e11cc791411388f2323c2d58b490226208c648842b0bc225644bf897d022a136c643845f02331bc40f786f4822b323c2d585e112b225fc4be88b308f22d24089842b083a208c6488aaf03a609dc01c81450dea031c03c8ee88227208c6488c8f190a13c4274865f0076152c05e80cd08a61784025895712b226744bf88cf12fa1bdc0f5806f025e227c35f89911115035e2a48c8a806700c401982d28173323c24e8c9108f2114c0428037039a05142d180731136227c4d0899111c6247405c8c9701ae11cc3558c95105a1bf206bcc9717de015405d825301ae09ac13283750431035e64b8c850cde114c64784650d56110c64a83f107de20b439387ad10f502e6642849d192211e401b80b900aa1b3c05d40b9893a324423c8085006e276c4ee878508e60fdc35586a5191632542a286fd0d9e1b1c41f80bb0c62324c00b87670abe323428a811c815b021401e8c8508a602f401b89db13ba322422380a3013207343c281450b460fdc1fc807308e6008444e8135134624dc25d86790dda1adc05687c30db23f6427d8630815b1bb409a8c8f192e20dc055c15b10f900f66478085092e12bc6448c91088e00f405181cd0b4611cc3558c950d9a1c9437e409b85da0e9201ecc8f092e00f2042c0c5155e01de0558045190a01dc64781970946125c5f78c871912028c2e48eb080ef031455780ab008a321404d8c9100ee021424c8eb88137) (ReplayFast.packedGroup 6 0x14d421580c719262d2401c850501d631d439e87370e7632540f38214832705c40e841158a0a1e8a063cc8b015a323c64685350f1e1592056c03d1916046401d8c89006e16f426b84e309ca324410a8aaf0f8602b42ad842b0bf615846468b49192616c427a819305ba19745f780c70a2e250c4d489990a0a1e62063c135023220943aa839b18ed02b601e803709ae138c10a859d023216f409a8605022a2d2201ecb49190a322c09a80370a8e02b429080c7192a00f4649856b107a1e4464884dd07d100f664580ad190a151c09a80370aba323c4218c910cda07ac01e83e883d704d439487b705ce31d2063c0ad190a322c2a385210ca2142401b851f026a0464402803b0fa61f0c41281eb1926157464784290e1e1d6c4c9898d12f2268445089ad10a21bb427884e9017a031c229819f00e510a66458c850a8e02b409a8521006e147c08c87c3104a07ac2148c9283d702b46428c8b0a8e148409a81190076322401b878f0f2215ac2fd83e909be2abc0c98bef03d605fa1f4cc851916321c1f484c684ef005c0924135823204d442c8855191e324c13b854d169109de08c813510aa324c42b8c910cba2d2416e827712ae26744cd879d191600dc42c803b09b213a4282842a89b3046409a88551692216401b8039093710742b542778076322408c813510b2323c2d580370dd2176209ac03704ee17e409a8823110109de09a8c93006e2d242a7854d190a323c26b84e3042904d608c803710b6217410a82770232216c10a845310ba323c3c788050076322401b841d09e202f42028407191a1dbc4a087ad0e1e2d24063875b033e264c4bc88a100e5046608c8c85169204d4647854b191615ac24d852f09b1126e09a84e1093600dc4118f788a5f138424d8b49023204d4647803b006e219427884e90b42031c0cb819f17de2e540998159068d138608c80ac8937325c09a8c8f1066324c4168c951692322c2148135191e325c41b8c91093620cc6498b49191619b43db82e709b303ac63a449b992e04d46478833192604646428b490a961ddc2908c7701f62fbc24d8c8b1692046409a803b006e13ac09380e9036a2e5224dcc97026a323c4198c93106e324408c8c851692152c01b803d89c22abc0d1803c88ff033405b44498afe14ba1f6c9a112c2186208cc135191e325c01b8119106e324426c86ff190e0fb45a444458d8a02da1f6c3ed006e117c215442981d616ba08cc41d026a00dc08c827780722d2208cc0370076208c09a8277190e32446478c89192e16d42cb85df12b225fc4be811908be10a42154277826a323c13b8bef032e2d2213bc03b006e208c09a84ef008a0e5c13e80d5014104d601d8c89192e16d401b849b0bfe179c2b784d709c61394643821519222abc224844510ce09dc64983970cba1bdc4bd89a91266269c23f807f17de04cc0c48399026a202a2b7c037093615bc2fc449b806e126c64884dd09c6321c64285870b3202b42ae8c931916131c3c883e987d2191a2ccc0370bf602b42908127169111265578449190d161e01b849b1922138c2b7449b992e00dc4188c930936135c056856f0ab902b601d80ac8937325c4158c951062324c24d873b191631d40758b48893700ec3768c9703de20ac64a859d1062324c26385610f6a195c37087c704e31fe433c41ef8c361874370403b806e09c4648803b191607bc64b8837191e131426984cb190e2abc64284c707d2191c2818485017e17ea0f7c599007609c464880370b8e1f0c0f7849b191e21242c38c9305c61dc441287b7090a1b7c1cd86710cd231a45f784c700fa13245574599807609c46488037192a0854421875283df16640f7449b8b3a126a2ccc7c318ee00ec2d2849b191e161c3fe8335068e31e41478c748b0f00ec1388c911092324c4ed89dd0e721cd42b6c6d90da618c2263cc871916277464283e907f5126e645803b006e277426284cb190e32141f489ab07f61fe4323444980ca2e5221ac96b0c3100ee5a4803b192610d401b85f90ad600dc5a4803b192610d42fc8c8f04e2324432e84c3099e10ac6438aaf04ee068c224895912fe25f422f86f8886b00dc2a6854f191e132c642403b84e200dc01d8429191e1314433821488530fb45a4403b806e1eb401d8c85086a10aa1f5c99d119d00ee01b85f9191e2d241388c9100760fac2648aaf034610a4224c5e30ada1782214c2770cbe25644bf897d0ded0fae648865f0f4e1eb438780370bf2323c3c78c87042a165c3e98855192e16b42ec895712b226744bf893112fa10a41f483eb0ca21cac4c089a112c21864346811884e300dc1388822887714544938122873b3ea48084271806e134426a84850da21b346478c97105a32545578c6900fa2fbc6458b49034603ac0e98c75026616940ad834683cb14242b141358ea231da091c02d0835035e0f182cc8173268c46c409f8b4211ca042c71900f101de3118f04806f00dc0428c8f013e166c03b80ab888e11ba03bc085191e01dc01b81351691027e01b8459190d02165a480b9155e035c5a480b9155e00dc04280ab1912079424e8045013d035e643843b0946048c64240b98956127c64380ab191101de5a4808504e100de5a480850892321c01b839d191d00de5a4808504e202e464680771692021401b8aaf0182322c0748b9503722fbc05980fd09f5)) (q (ReplayFast.packedGroup 6 0x1b2437e843d03ee08240228d6b02fe419400b899f023a156c2af85a706861d226b5c2bb100e0b3c6b5499f8032006c028899e91430a840a7907903b2014c1328f0b1dda08c4176829911e223d44d18979124e228482a5079809a0bcc119829900e241de47a907592f22282839c0c500e541c6328802d11f2105c1768925124e26844d18919110e3b4c0018679009201340ec906f84ca3bb2836c7ed1e0941ae323843104d600c483487470e8a1f942af9046a0d30aa41558c07041e075c32c81e8a07319dc150823905e60a6447888f5134625e449388e92071419e0168f42a0cb00c40bf826b016123e63898651057a00b447c829a9e7f059c79f50638fda1d02830c8132069417e2e08526a0bb249c4d1888720b700ac82cc04b0005415e3898515057a1d9282ac417000201c2829c6410fe61d1a44bc897000525be4d1896e92cb259430c4f819d263a5c4218e8e9def1c4c285829908263bdc478496393261d6a490c50b1f02258c20942d98c6e3b4c22f892105b21a62828c17107ba05fa827c1db05594136104820b087d412e1028207087d41260b881cea08f40042c984fd87ca038c27e504587ca13f2793c6111e4e410e14c8f2583b23b7c02982611e494106285875b1e1e104a81fc2ef05720a4a81ec5090ac940ee0f182cea073105c81bc001043940d61648786a00300c40bd80e1023923e647c9001082d40c60b89030a067191c75b5031817a02c2817c7ff1faa0cec6fe8df9106637c24a7c63708ae253c0c889388cd719ac32a8630a05b1e8c2b2502b856e1d82814c57508e5409e1509025829e03da811c17f02353eae018817f1f5540863f487ad10ed407e3f48876a03b248c452806ea03722a404a425780a63b7c12b823d1e15203e40787d0a033140c0948554931b26844c6500f853a1d22801c3c303913fde02985da9fdf3c4c79b4fdf8ba604ac2ab4fdb8e263c143a3878f053a1d847d282969fb30a840a780ee9fa31eb47824fcb8be6054c0e74fc78f660aa43a44fc583b2098476f80531e153ef61c1890593422412756c6411d593eee150814b052e3ffc0774f9987860e9203cc6470012038c2da80e11f3201e27dcc3cb1ef13eae60381249f3319ec2c94f8f810a3c127c2c5cf0ac93e0e1e581d092cb26444b24f5587123d1614d8fa912113ce62cd80aa9e631fa415a4f2f81b62c1278ac45308053c4e7d290109e0307647764eff84823c2a760c16b02393afe025806c9d7324dc757c9a31139325e07080e300f21a042c9475785ea1d5c37a4c9184da09ec43f4c8d873e1b7c1d14135902e04d2645c59d0c01321e37787ec990b04f40c44c7782e63f5a346c7ad102e1a325cac2bb172931d630f8748972b0bd437a88e7132223cc7aa4b5d81862d260b0808c968b07e410582ce8b6b19042da4b4183ee276a4eec7f30569276e10482ce85ab23c447a89a312f224dc45084bb00de1bb411886b685a30b440fa82d480f3007407080e300f218c24d3c7f30e81269632086311e0a1d140ea82ad0fe5267e0428630933b1fcc35b499b85da08a21a5c29d069526660b5859292ff19c417187ba92fb0524036497b854a17624b5c2bb07d108a60ec822892b31fb41e88880928b002408e494382720c224a0c21b1f0a1a6a499c6791dc124c614e8746923f3ed423949178c2a0a6a48ac8210cf23b840ea820f0e02096e12d86e291a308dc33b88cf85ea0872463c1d91efa18c2460c307141522d67c9840291671fa478248b1888e100a456c5bb1f25215e36686c30da21c2c1448631143e27c41b38a6690ab0bd437a48298e2a1e7c40887829037095418389e090171c441518f448fbb1e5c39547c782ca02fc04847b58052059c081479d809e095404a479985da0bdc14d8677118d1e160268f148ed30754107475791ce1d4e7d4829a8de7012c379474d83e6080c16640b9817222e239eca7901462d12393c453017a12e2392cedb1e451be61218245041d1bde0a790148deb19dc2ef46f381820232378c81310f106660e885d302562d145ae819914f11ba615b83e88d7f0b8c3df46a983b2014c01046a5827a1662348c16700520bd402782550536025479c88f08d1b0f1443f466182ee07422edc2f51dbe176a32fc0090241197615c81208cb705fc09246218e220a9439845e78572079a2f1c9171229156609685d301ea15642f0cfbd1171177e0278255043d176e17682f505de090479845d98a0a18e445683f28b6b11b420145b3932224722d8c5a3080516be31a90028b570b7445e45a983f60ac22ccc7cd061d04ee2e480a9027606222cbc4b90b2e246a2bfc52f08b215fc48d4597934624da2c3c3c302ee07322bfc9a3126e12da2b7c04501b1153e38d881b0f19152e00185439fde2462297c45907e1147e0ec86411dbe18c228bc13d061113d613186e289c323dc07a84df92aa22fa26cc88f0005131e028859288531c541f4c6390a0a40447d183f287372684477901085bb25e448f42b58c821ad210ac1db056907ae4d489a683cf1e9c4098786826b0f2c78440c78a1a00b420a40ad8c8e1d1201ec03109f63b1a01cc135023200dc645803d015a323c01c85c3018e324c2a18849107e14846488c951692139c3e18aaf104a068c78040c7807202b4647803d1916157c2a28b48807302b4647803d083a322c08c8037191a) (q (ReplayFast.packedGroup 6 0x18045048f0b0ce21104022906520020c12785c6570f121e0c1648819060d162e005864707c21c543d18b530a42100c3c487f30fc61acc16482f304660c1c4eb40f98ae6191c1f08131090a11e420e858b01f23c2c0638925125626844bc893511923dcc338879f08823dec0218f149ee700b432b87150e8a3c143f6832f1e861bbc15b8ef71fd93c2e07c858b005a15cc32383e10262195c38a848508f2107421887a316a61d143f687e506761fd419786ef1dee3fb43c185090ab61054817892b0da21c2c4bc874d119211541d24ef78cae231c41086cd0ada0bd450540f98262195c38a857307c2191c463858b0cee121423c841d01f2031c49389a311ca1e126cdc29d052503e632b871507c2191c46382f3005a11e43d18745053a23042848519082a249c4d188f1207e0a4c15b80f89183195c38a88c705e620a43c186ef10421b3440c88c10ad9162e2b9864702621c542428479083a162c3f98b53018e143449289a1128e3c143c7879f025217442ab4b538c8e1fc638a86bb8f463c122c5c1310cae15cc1f08933001619e438a8647118e122423c841d05e61aec063850d124e268c47288f10fe214a42c4858b061a100c119804d0f0a275c10b86170d5e094c77d891d90421b8a3f8c00b0c8e0f840988657090a122441485d1116a296235dc65707c224cc00581d70cf2191c38a87a30e8a3c142018b530d5615fe410826b0dc515ce09886570e2a1214244848708f2107421c87a30ae614843c1882910321aec31b86ef1f0a15fa0c8c19112e11aee3208f050fe2411a2b9c1310cae121423c841d005a11642b98ef70c6e05747698919123a26844c8892512e2105c20a86130a121a7437788288ae7121422c802d0262195c23c841d0ae608e47698919123a26844c8892512e2105c20a86130a1224fc4144573890a26a409884390f46195c38a8489090e11e420e86411b36190433c84390f46195c38a882104d61e0c35d8519087a3c143f187f1133e164c0be85729def10e4776c7a30e2a19043f98f049b7716843ff4d9b96a61d126b5c209041610f25a9c02d053a40fc47889a3124e1054284878905be0b324d4c1f703f210f24b0c657003a007c4994953900e1d7249fc7d90dde1a7a47cc7e30fe2164a469c02d0dce105a45fc17b00621944800811b0a120adc788841291431e3c3d688070ebd22763b28761100a201c3c786fd0bfa407a2b9c03f008a02c222ac15f02ee049c08241318ca21214244848708f2107438989610262057422e84550ae60aec34681d91efa014c1328f0b1dda08ec199832b05da0bfc14d88f113462274493850b0825227632384310e8e1d2431187ad104a1c2c371468d8cee013417a8f9f053515ce2b9845d0e2619440bf826b0d1a142c2098925124e26844d1893511e23dec40b83c5074a3c241768f728d1b05fc0ae864707c21a3405e80c520ca0f0c0038fcb08e6100a346c45d0d1a24d449b89a11346249444e8417000201ba346c4bb09721bb437785cf0d1915ce328802d11f2105c288c2ed124e141e4d1888700060124026845b83b23df48374455a0723df445041318e26194423c841d0cf204c422a82bb08b6142c2098927134623c414d82f51dfd116e22a81310fe6107423c8b53006219e44b0864707c219442448487086210cc7e3850700f2116c1fc846d133e008431781d71e0a0b3c2af812088b70aec3f986790e260ad435e86cd0dfa090440382f5053623c44d1898f0eba1e3c3a4832b066e36ec4208d9a88ab04c43f9841d08f22d4c01889610c8e19442428489090e05fc22a846d08b6142c2888441008a419400b80510236021415b8fda8a2311b41fc80310cf2191c1f086710ca63c1403c899f0c5e008222dc45508da0fe43f980310cf2191c1f08489090e10c42198fc708b6141c03c80210c5e075c83586f90e021ada283c6790d92196437c86b688b71224243801700a2267c75d80850b261b6417d87d088ab1fcc33c864707c212142448487056a1af433786c90e02091403c84550882010c02285b5133e419222ac26b0062191c21990691f56157c3a44131883a11e45a980310cf2258432383e10e26194424282a1029e2284229845508b6100c0048d6b05760bbc14d8ef711e223dc47789a312aa26844938907117e234c47d8417082603dc00085090a22144c283893f023a26a40af817112a604c41d6857307061f0418d4d6b84d605fc01886790e26194423c841d0012001c0058043004a419405e8d6104ae3bb41768ef70862301c08d4d61809a0bcc119806b1ab741dc14c4b538cf21c4c32882bd005a105c49389a3110e23c40018297009201341508a7d83b2356a4b0c7130ca2121423c841d08b241c40188a7d0c6e3b4c0ae8919123a26844c8892512c2227c20b8619000219dc774806f00a609940a4903094fb107423c9071090a116421c87130ca2122433c864111421fcc6b580ab0af615f42d1859b1f8e29f415d8d61087a07dc1678b531dff07640298d5b84ca3bfa5a9c2f5061e2eb46ad80e916a5358615d87f30c8219c43378b450e921adc19583370482220417a8825100e358253ec4850b0e29f402280df20ab081c21e4a7d82fe12142c38149018a29bc53e8197151d35ae20e84790ca21c4c24284590cf222843f9864120e200c421c8489090e0ad435e86cd0cde) (ReplayFast.packedGroup 6 0x186447a48898cee22224c1c165011925e601585151e7d25a63e9873292cf1ae435a82310fa60c7a4aac2bb10152436035806d0462114c35c4903921a240a470c90d11c1237e4aa88de925b2554496461992f2186226cc97909b1000e4c88002929726444a548bb932222ea4aec9a31305246e4d1891a9173268c45c48839342220a46ac95d11a9256e4ae895a8c33259c30c488b92d21862001c88b0005220e4418002944f3dcc0bf49fb803e325a346c2370d19267e02a899e924319444904079803e01e2478c8f11101228645087a288ab11540bf45e7856e179a29ec0310a7900f60b8803c8d131904344481b805a206a4fcc65120ad24ce32b8932925719e4772474b90221d2a492cef304811dfe1f0877e922f19dc7ee48f3892e3f9a472c02d1d9523060158f34910f3df448b45b187c216c22dac3e10b6920a632b8828844f076411343fd87c20ff21fdc3e107f510061f0840087ff0f841ff422f83b208ba3abc03b191107860ea81e083d3075c0f4445187c611422b9c6431dd5095e0ec82568263097c12c820e81f303e40158479083a04c41f086470ae6230482c88871116268c4c8892711ce105420b85090a16193c38a88c70eae2154410878c898722c4261475780560adc3ab89271256268c4bc88e5119221547a182c88eaf0adc01580c7082e0b2430a8756918315cc09880f9005611e420e842b08ba030482c88871106268c4d08927126e226c76b84bb1d8a321c5a948b1888e40a4245481b857a145408447e3846a27e22b9c1310c8e0f8407c8679116215cc38a86571266147c0ea88c109861334216842f116a1ae415a82470fc6080c40d48c18cae0f84499871501f203044798447091616ec2e088c1105219c42e88441008a26d2479c00b206523a637e88e8916304c432383e101f2107421588f30e2a195c49987a31182002c458848a91e700ac2018ed6826303e40158479083a04c42b9865710221e7c4148509082a24944d0891911e63b4c48a49f9809e19dc7ce49158dfa407a479c55b0872132a474c6791e6104c62b9813111d203e4015841d1da6150e2a1905891df150c7f048e99dda10e426184cd116904c62b980f9005611e420e81310872133447486370542140480483f30c2a24644d0888311de3f8414c8f7d05de245a478cdfb1bea21246ff48e9826210e426684c30ae6195c33c82b511d21cec150850113f227ec49948e981f219e40988439099a130c32086b9009608c4265904d209615cc0158479083a23cc17988e911e23f92479c6790cae1c5428f8917075e0f5c5128a2710922882478c6170c2a3be410e48e991e223d44d18979124e23a420b8613043904c62b986570e2a03e40158479083a1e8c4608131122a133415089df11e63df448b82ef0526223e47a8979111e41624efc657056e277c4fbc5210f11245e32b89f691e700ac027867705e608d410e88e511ce268c4c8892711e6245c20b49f7904213d24efc657056e0ae44eec8211fd924563ec811108ae1bbc245858d0af2111c3ff8e5111c719bc38541318ae61e8c32b871501f200ac23c841d02620a8482d8887111e268c4bc892711ea3e3420b85090c2a1e2415b82969037195c38a851f05e619e4320863103aa075c107891504f2206a098c6410cf215cc38a86570f46230407c8d6b09160f8c2c6858f026123062e085c70f0522d633c89dc90af19c43de47eb900a20e47ea46d787660c822c5c63708ae0fc22b9c41d08f203e40158651082e100e493830d9346221c82c41318c62147c0ea82f3061a0a8415689f68223081482a40f98262195c38a8485091215cc1f08647118e03e42c589df022219c43cf84410ba21bbc1028043008a1c2c45a840314be3a7431886d70d02344c3f582c90eee0bd4800830f1b5d1fae0188d7d06f205fc8328211802e046a088c11102621c542b98647042241b2263c63100421a0426344038d9a297c2b642118b16121437781310ae603e44ef85d10222191c1f086570e2a12243a28f050fca1fd419786011dee40bc7f6866f10ae0b22088c485026215cc07c858b13be195c38a83e10c8e231c2448239022219c43cf84410ba21bbc102804304221c2c45a8cba822304c432b87150ae60f8432388c705e6162c11c867701f21214244848708f2107446085090a46100c4088fed0592045c08888e3134223ec17987451e0a0a743e987eb0fbe0c7c2c98307028a01440a148e3924a238c81b841488071214098857301f2162c4ef85d10cae1c541f08647118e0bcc2448f051b46002c20188b51f6a28243e487fe9b47277c2e886570e2a0f8432388c705e618c42b686811fda1ffc1648fb50b3a0c1c22e8da293bf191c1f086570e2a1e8c5a985210e8a20a446087830dde0cbc77b458b81f200c409886570e2a15cc1f08647118e121424489611266002c00c85b50b16277c78a86710f3e1e9476184410ba2081402290651ee604743bb811a9ee705c482883b1143d3c563f981310c8e3c2e38a8f0493bf04c432b85730e2a0f8432388c701f224cc2c5800b0b6a00644b08031090a12241798f0b13be19c43cf87771d8611042e880451412419408d817b0609277e09886570ae61c541f08647118e03e4499858b090a12241f0800b0b6a191c2018f050fd21acc11985d10c02277a785c2f30032195c38a88290ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d948a7c2b70235453633c806b00da08c4229848d0dfe1b9430d86b8891b12348a4514b829219e437583970c361bb437f85d7229201b444d8eaf110624dc260840909794526229845907fd232e328826b119544ce026913c91971454093867911960af440d8805118a1bac7a8861b0c4644ca8a3c7910e1e1d6a8a2cec7000e41f28a1c71313f23e9477248cb824e27e4465881aa01f403c07751418c823c1289fc93101dd44f601684d8a27705fc7eb513988d20fea89bc007080144d60048400a26740443f98fdaa26305dc49641918c6e0642868d0d10215284e2ce87fe87b30f6410183da9423284450989329f0b00a47c250a79efa429a897c6790dfa1b82863c2bd218d445e47c91170b2544b60af81aea257106c787875a9e233c4420d512985761c4c0168515053623dc7a88f4f131e41344fc80cd100e3eba863c713005a1454863829aa24f05dc05b5125a0ee01ca891c6370a5d4486026802d21ce000c30b88e70f09443e389910ea23f3e943b250e7805a439c86046498cae1c5402991051efa09947808f9b0dca1bac14288190a2e02ec00a851f118e1924128511d8b7a181288dc7bd05c6046a88cc049009a0bb41779088a22f11ac15a50e98e2600a4874511586663e6a775c05305ee3baa889c29b1f4a1d72862d0c511914446014889689773ddc49a84baa21f437c3b249dd8cae0b244ee510d9f420b741f783f308a6249435e4a35946e28d4499465b80620b2432d412b805243dc09583c2a2171e3c39643198fb60a8c7be805304ca43bc01882391e020bbc05d81710a2e0eb43e683190dd623ec32b888512a9432602580bf21914426015842308fa10527e5cf7d04763f2a883c2f7211144167be82631e91440e0258882a2030b941eb50ff883e3b5a87ec26320d543ee32b8f7ea1f30bdc13182289e0f0a8c3888299110a3d4447d898f21f2194428a82bd13f23c1c3b050f9a06e3bbc7a44f8582ce3e1287bc16721eb0ae408550f3812a3e9e7d38384a1e3146428e8592a1df00c4029826121db05fc05d50eb805a143420c50e99dca439e0ce88f6a1cb220c44d50e38c72108427f9008a18718e486150e18846031a86fcfa505353e160858f530535203e17b82288fc31f84407434b85360a5c176834a95833e1430e840082df0364560414382de050a407c2fb101d437644b892307e9436e13580baa1b319dc31a804d046e1174350869d04361f54376825321af205c1cb50d5878a434a3eec6350fb921fe41083c5104617e43d3887e9f0b08dc02686771f0a3d244b682531e96086a869c7a710f51f763ea87dca1a314242b350cf806202d27c2c45d0d3a3e1420050cd828a01ca865c0bd016d43260b2808aa12b195c84a50c791ea431678684188d230ae4348502b8a1240aa4a9c79112a5430e27f842107e5425e016804d0e2218e426c819d112e23d4491852f2182425c44586750cae1bfc41086e0a1830ae417a829aa0d341a41fa50bf8dda094c4a050bd80de42ee7a6821aa1731bac7ce826c8713241c1c450b788423b4a85ac50b1e6d42ce0268677046e0872858c6e10dca20141298388a15f3b8c33f50ad82c60ec41c150ab8f4e17e42b450a988fa195c7be8811214f099437550a58bf613c2851c46308a1428613280531f35427e3218400a13b085c12982551255426e2b187770ad542663ed8f90a12f193c84ac8210cf21bfc370509384a63d22848c657104219e413586eaa11f013433b80711e9a0872846c8a51245422e2848c76a00f00ac23e841f200e14be20f852e9e0f1e444028f06a1133df41318f009f6318e41fa8fb10e65421e44d88a7130542164518900a10709947cd50819dc613c2476c8ed086941fe05e845309d941f6321846907fd41ee05e806aa0e33efc2aa506f88363d9c046506d817a01b2835c81710460e5a7d9cfb3070541a675a8974a0b7114c275418b8a4241820c1c18b0b0a060a82cc67707d93e4633b8f90a0af18ec37d8672a0ab05c4059504d857e058c0854faf8bfe3eba81cc26b072d40de33c86570dfa2044370502f883e28da814c6790dfa205c370501f9e1e1062401c56b0ac61e3c284872d1006106a7fccee30bf213a2496c26b016d14c62c185890a61200e49689888ff7200c2bd87fa9fcf208c2fc84f09fcb09ac7f0c8171e0d1c0e40887029fbb160c2c485289f9709647cd4f9f84ba1b927cec6eb04fe1b827c2c6ed0dde20440f74f7b8dda1b922bfc6570afd25f6062897c9ee7107407c86390a0a0fcc16e89871246226423c8da3087215041884da38c7214141f9892311320a9407b814907d20adc48c8f771b4600ac01681711fae14242908f438ca2104a6d1c6390a0a0fcc4918899054a03dc0a483e9056e24647bb8415110614246d1804b1e753cfe2848f3b82e23f5a4c1c04b017e260a5a4c04b017e2d2279ac2ed043d3cc605f818902ca2a7a78fc657041e04c4165803503d13c568228592923b195c48e4ef990221b8a643c7110546321a77bc5930e3a411a779cedf00a63bae1308f009dcb0af414b4541854a18842a080f4825704ac7fc491d84a6095448e4ecb8e220a8c3ed873292d326044b483b89d8720443d387829b4718e428283f3124622641528f1f07d1325e1f1848a9913011406e4c878fae1cb24d1c08f13433cec10d49918cae1c6c40c87828c33) (ReplayFast.packedGroup 6 0x2484f40698e220a9414c88f5009a1364442898111ee22547d08503084617443cb86210e5e15447e487d30822018c03482d4886b15641a58bab02e200c43889139054a0a647a8898f11ea41d432882bb216a254c1e885fd039a05148c886350869464633c86431db61bf439286b50cfe08c4229804d00e1332e20083fb229a114c8364bab8e2244e4152829911ee3d3c47a8973226644f402982651efa116c7cd832b0462090419883330c6a332c32b90a70dca204437687d50d46017c5d54ccb857200b428a82d12286042c1be8ccaa2170524096850301e115668858647069644e42ac83e1029205748c891970cae1c544639193211d465e0ae8647069644e438982bb2252463c346803111ea014c13280b520ea02f48cac0732327114c1fd519182ba0524323913907c241cc22e889b211e22148c786570e2a231a8c7c71305760a6a885d1910696462c01882a50e2244e414c8885130223dc26f85590c6a05248c784350a4242ac2b387d5221510d60ae834b22720a6447a90751f82194415d84350d1a19d40298265016a3c047cd80bd06560cc419980730d1e2eaa8c8c34b054a1c4489c829911ea41d48398558a31f04b428180f4a0e705240ae845d20e544e617682f508b7014c22d4f4588ba01ca2acc6432272156432183e11e8a41de499800b08013d1606281490c860d2c38982bb1e8a1bf4392867f0462013417a806b20ee0a6a7a2c2bb0e26190c1d888070802001c00589450bb6057c7a28382a0af194c82b4f218ca200c44a28f2111362634815c11d2056046a4a2c023229a459c13e80de8ab30d2c8c580c502921c441529083206e0ec42eb85590a4225140af81af11ae221414c8ff785ea07647fb494580620d2c4a2918d80a6099405d4945809a0bd414c88f520ea251479045598a06108c3cb8558a10703140a486430cf20aec80888f507f6100483a8453000e25f4039804d0462420a8c5c02d202f0ae480b91899ea640428c3d1371d8d25963888964a30b14848c1c7a30acd3ffe38882a50bb63ffc07b5181836606b405e815f22993ffe7ff8298a2ff0aec4505135a26a454a8bec8f5202145ee32383faa02b0aec80a5179914641ea7a6cf4d00e145de3d68568a2df090476f86bc8c07167c30151619ea20ae480850d9824e0524865c2a501dd42ee02682371281423605a8005080141a63d1856a9ffb190c89c43ed89f203921a5c3ed069645e48ab9131046e013422f80bd019a01bc7e8d08d2245123e85d807086970fb41a583c5029245e431b845f1fa2014c77590ef04c20bdc113861d0c5219d4093823120d2432c0af8ffd1186123a865c02d016e0e7c1d280bd056e204c039851511363e5408450698c6e1f4c3f686a10a0a41a27e8c45f0c6e013411b867700e23ba444f88a3083e10842d989750bf20fd448b86a10a0a1bb43e987ad11012b0622c897c91db1adc229823100e1123e2828fd087db45dc877817f22f208dc33b88ed07da10040039167229a3b1c12980bd22dd0fb60bf90ef0c661874323871107da19441358f4887db19dc11b804d07da25944b688e721b2123c10d48eda2ee43bc8bc8677046e01340bf8149219645e48bb90ef069623b4306865104d62b043a548ed829245dc87791790cee08dc026817f06960f148b0806b00e202f422980b707fe094c319864704361c4447651618cee08dc026889b11463d2c10d821d04a60bb41cf9161059145e61a58fe4a2ef0d2c1358fe5005a41ac22e915722e645d605e80c5226145ce0268237110645c644d806ea2df117485e50818bfe0334840516da0ea01aa8b5c145039942f602690bc9ffb057c01680f11ffa22dc15b8f9508aa2394284851503cd432e8a69167017a094c85d806a891f094c23f434b891e05dc1a5826b016e033437790cb224616cc4b8891722ad432e247817704d6459c05b80cb219603328b4c6470801459e00280070175230e28088c2a2cb0aac0f05159853a1d12865c40107fa186c30e81130dc9123e1a5814922b2432c16490ef02fe123c33b823722ca24b605e892ca2cb43bc026817f059200c4035889b1d5e3d2c46c821b043a094c17680bb073e005c1d5865b0366175429050cba2b205241a5802d024e432c0af9105005a19dc11b804d2266067445e88c911d603bc081828f0439432e13590cb0696455488251639176227a8acc149069619441359159006243bc0bf80bb0cee08dc02680b7000e02f403588a322c31c4c445915f8c6618dc200515d846e19dc22e86ef0d3a245c8adc63308014566135802d0a2a456405b8455119244cc8ab51598696052401680bd22aa455e0299106a2ab08dc8a8c04d1106226c035514f8592148463b514d800a001c059514b8fe62d4a790c48d12f90d2e1a590909197190c1fd448f825a14847eb434b8ca209ac33c8eeb11960f0c0bb9131017a033406580c9009a123c01880bb002e001c8a9871307863c8440291510e2612344c9898f20ea3d448a6806f028a08c48a7834a9e431c4c33c86eb074a3c2430d86590ca60bb415b82c1041e1be414d81e11ea20aac4c78f20891f013401685152266000c3ac88f5113e249c0918419091e01b4037814504621c4c15e834a919709ac32888cb006205fc05d80b70092005c00380bd2296454e284811ca29705248a6889b131a1c4c8a5880522a3)) (q (ReplayFast.packedGroup 6 0x1b5c153814f08ba08e44968f8b063e23f447f88bb20ea25cc07b8ec50d46140c05e86ef094217f477e492d847211740bb892d114625d47c886a304c23cfa496c92d1d891aee44c898a89d71b5c77384eb0c7200f484087d7019a0a9c0a7867922621aec85083af1246240c19044eba102033401e914508d241f40a784eb229a17ec0df81b902ee04a41d78b3a9dcf00f41538ee70c72141420f83f3124622648124f07883e0fca773cee70dae00f433c8f8b214242941328f07219f00c40b8918ca14b00f433c90a11dce3e2c0a786430dae013420083fb08a601c444d8f4b0d0a085c0b8825322cd428611882332141428e8c98070a013073405081d29f8b107c8044ee7a146141431c803d08b2053c5b28fc507ea013477350a38dae05dc321826b22ce10027e2c03d16ca053c36b8177054e098477980b722ce1c4417680bd091a449414c4ccb91fe41d401e814f19960134200826122cd2d9611882331f891b5e5b2803d0dae052c8c34f8b85da0bc422d4b65807a1b5c1d68b6502960a9c7c587db04720c8447d8f4b063308e418c908585e201348cb4f8b9ffa00f436b83ad02960a9c7c587db04720c8447f905ba0ea41ca7fcc0b50046037a7ddc2f1009a08cc0359085062d3e2e01e82a702961b5c0628b6500621c448418d610cae116c853918d1e431f3428b46d796ca00f40a582a721de3c8431c850501ee22f445d82dd11fa0fd486183f308a6107c22f82331ff21f5c36b4f2196ca05fc8778031007a052c153826b017602dc8b38049017a08cc035907511fe3c848358fbb20f93c865b2817f04d602dc05e90ef007a3c8433b845d1f153c865b2817f006209ac05d8017009242447f2870f0f223c827ddc7db0dad3cfe37686ef21ad2d9601e814b054e1c448c58b651dbb1c4484891050fb608e41798e1f863e3f3c14c4b65824e0af47dd48ed857201a241fc4211db91aee28290c307ea17ec82d4685805a220a33ec7310bef1e3c2b444dd88be08dc0a4908e881b013456044098e1e201c4a99147056e0afc79f434b8cfa015485141138a0a108470f406988421404342906680bf057c0b18031016500f65b2803d00be01a41a5845f2272044c20487ed0f3e20441e8887910f6208c2fe85f7083e140423b8e048813057431b84dd019a1024029826508b63df47638f9b016e0c94198815f118617ec0e9440988be18dc0268677043a239c7a585b3000625b476990b7005a245c3508409081a1e8c290883d1cc513760ae865708be18dc38a91230dde16cc4b889170d46014c1328fcb08b63df43e986e51f361c2c195863d0f421d02089c15d0cae117c0a488ed211e1e8c02982651f96116c7be90a70dca3e6c192833110220ccc1d886bb178a2eec5e3883f022613745e050498bfe41224fbc2b7057227da476c1490a0204b485b85ab8b5603c235dc71511da22f416e90b70d75366e005800d126530ce154874096cb29f402f87f30c8200f4034834b05ea013461988ed202a366c8738b65006205c476388f50176107c22c8fa105ba094c1f8860f043d366e02f803d202a01a432087f306960bd461988ed009a184430b8d9b1192433c48c852f1d8e033437f82b920ce4292867cf4b1106087c013802d04a641b60b880baa02b006400d89329b37185c308804d1f420b7410f852f04a624aa5b2c2f516c930ce33c87f30c821c5445b88bd110a30cc3d189df1b361d025b2c7f30c821c54498829891db1c540a4913f025a1aea44ec2651efa3e6a30cc71305ea19dc30c918e807b0d2c15d871300d200f43468053082244e48c788f505ba448c8948ec688231c4c15d868d00a6117c0a4913902ba09948c788f511ee41d47a780731f1202f4867403d94fa0d2c034805f11da1fcc32082bb0e26194417a804d231e439c47a8f51006205c483a84d9131e19e48cd889d0a12454c2068411007a005c8868b6508b202cc074906c91db23b453ec0531dbe29f2476c1490fe6190417a804d231e23d483a867915821bfc47688b498671084280910c80bf0a9438880690a0a0d2c80a91870292017c0b886e90842430c1f48c3312320db48cec88505311ba60b88521007a3f5c20f86e880bf141431c82b9202223d416e913d00be0fd28c3c2a50e22141431c80f7116e22f444282dd05320fd417a845f03b2014c7ff50158e2201a428286390696194415d90152022052447a8f5105ba263c1fa895308be1164840515d8c1a1a7283bc8070ab31e543af44359192419a034c34b227215641f080690c8e10d432b8715118e013489a817120ee057433b821d11d63d2c451896d230e11748ae908f00de0f440a280bd0391461e3239186a2bb013422e806f017a45348ae50778c8e0f8483b513587c2191c32b8715118e013489c802d057244cc87380031192185c4739067043a05748a5443580d2191c1a591390ab2194438982bb231e3d444c78435006205c48c6868d0fe6466c89a889ca337142c3b087650f1e1e5440283d123331bf443c4435a272463c7a8898f11ee3d3c47a82bb0c8e44cc833851513f2014c1328f7d08b622844038f9b06561fb43a44069869644e42ac8711054a0a6447a8fa1175600c40b88435231a0134034815d232f19dc10e4069806205c48c6804d0e220a9414c88f520ea19e43219145206e0b540348cca85ab05c40188521023a) (q (ReplayFast.packedGroup 6 0x1bbc3ea89ff050a09fc144828b03a62cdc74b87fb1a220cd4340845d0e3e08a411b8ca09d2f3a5c41d8dec966f1f5440c86cd1a222cdc24f8e649a2316943fc49ff8faa3a443fd83cf1bd220ec7498771104220646bc87f906be1694688827d03a5197632b83e10c8619e4380871104b63e7c87686e30ee21d9c3188013003a19744ff50ed8e0219e43218205040607ec13c827d04ba04c413d86b903a203043488465162205d42454f9f8e0219e423c847d1f3d096e38086790cae208412d5033856e05dc63b80fb18a140a60ec80211e6b112c2394eb38c9e231a4dfc05304ca02d24dec78f0e921d143f687950e291ea61e59029102e19dc79a83a28d4b075431387a90d4a3acc15282b113791a9635288128f5318bc31387a920663fb4352c2f50d4a26fa86dc88521af260439850c592f23dc476b47898cae1e22852c58f0915428e8088711054a0db414c4c57805243da61bcc57187a128c61b509d84aa42324d0c67704aa013c4d0879ca11b013c10d50819e1a264c4fc4011802e004486d507f9db60f141a65063857a1c4c3b050338586204c3d48feca04b0a748314ff9902e0f1476d91989fcf19dc7ab4fbb8ca23b5c209847903b93ebe28190329f1309047cd4f858cf21b827a6c04b1e8f02e477ac04b1de93d0624682bb0e26447a1c4cccb05de3d441c44efd8572176c7c24ee7914e235c0d54ec58bb60aec389911f231d2e964558929083525d644188d6925b08cc8a848c3817a07420a1c1510285192676f82f7048208b22f6c883116d125e0ce88ea88ff090411442ad8a063d1a10cc08f0173000c455403d807a053c05c41dd806209ac87641a984a6086413240b981720c6401e8ee7035217b40188f8b0472423c0298265219e3b1405a41a9807a02e411c83190352117c323849703b906a601e8ee71f160ab405c8239063224b402982651efa3e6c0ee8637035202dc0af88c31fce1f641d7831d0c9223ea0d4c0bd019a25d41d6812702c6077c23f81a883bb014c1328f7d1f3602e418c803d174a191c4ba81dd08013b9e01e80b9047209ac77390ef02fe19dc0268785016e45e44754ee7807a02e4156826b20d61f6411c83191dce24b422f8647092d3b9e22d910505da0a8418f8fcf09d93b161d68239017a3b1483a88ff1dcb0a84177831699970a8481f4ba58632191c84645ed88a6117c8bd42ad807a02e411c845d055a17b40188f8b211e014c1328f7d219e02d47cd828304a207fc06f4b3b8c221bc24bac28304a11bc615082ef053117b615680b908ba00f411c8319125a014c1328f7d1f3617b405a86f122462464324c885091a1922378c00522d117b622e80bd05063b14128889f03be07742d991230801154e2d1815a855b02e422e803d055a098487784eb1d8a226c4429105054213b63898ee489d702f40629126855b02e422e803d04720bcc84740b9807a053c05c86ff063200f4275826508b60e5c3e682ad09da00c428b918c89db00f418c80b909d60ab4132845b12560bb489442ad855a43ba275c0b9007a13ac27683ad075e4202276c03d09d63e2c05c86ff0cf242840268b3b017a13b4229807111363d2c442848d213913ae05c86ff007a19e485084eb006201341a583191fca09ac848817f072e459c05d80b7103a17b483e801700a202f4066911700d63aec44f812d0baa1404210850b1296154a275c02d125a41fc8a8448d85de463a23fc163024e235c46d8f9511763e2447280ef0e2a1e8c8ac42ad9de609845b282ed055a05dc23f42ad8542049c3b188b711763e5447e881b062e0c7c1d583b30fa63b8c3cf86f0821b00b400140b9807a053c05c803109d619e418c803d091a014c12b8265219e3e6c8c680b5075a08fc4ba815501be2584086820905420aec1568ba4891b02e4018803d09d63e2c33c8319091a0eb41d78171206e23a4850804d0ca2114c038889b1e96263410e82170c2e094c1b3835f0eca02ec5dcc01722a5123605c803d09d63e2c33c90a1009a2ee40b88b3b017a02dc8a68253091a3d3410b4bb9818a2cee1508fba802b004c00a8932817302e420f802d09d619e418c803d029e428422c892d03b2014c1328b3b00e602f405a80b7002a057c4998651057e1454862810a967702e401e84eb1136227c44285b31e8214ba496c04d0d0a24b205cc6790632190401e814f214202e424b805304ca423224bc04d0d0a226c85140b9807a19e4850814f07c200b427583190c8202f48a881d904ca02e449982bf0a2a10048b3815f092e042c1d788c911d241d44e3c45300e513ae18c8641007a09ac275803121de05fc05d80b722ce012405e814f16ca01ac44d889f1e9616cc200852f0c1e1e12275d0910ca209ac01e802d0a2a13ac20f8419124e24bc75788cd08aa02dc05e8459029e2d9403944eb805a42441358fe50632190401e814f16ca45d48a8805304ae3bcc4e382a109d60bb48a18177105e332c18f49c7807a2d940a7826b0632190402982571de60a8427582ed062e05dc6654975829e055406f820900820f544e386a8892f06d40dd81bd17722ef424b8bc0925b226c03846d7910a463a05cc03d054202e2275c401000a3fe205cc14f018a0eb40938163035202e40774319807a1b5c49680cd22623e2c2758239054e3ebc77788fb110a3d2c81f8318925b13ac31a803d0fb6) (ReplayFast.packedGroup 6 0x2df20c8c6390fb606447c8438f96e206946ea43479cce20ec6ea43138e2225ea0cfc2e90336157c338841d033e0c4c3d6885f10d221c41cb81ef04a609ec1a3826504d20e3c24f849d16462df473f8e91008a0284394820f18a2353c0ed81971e461f6c1e8438f8ca239642098e65124e1ca47f38d471e460cdc1c5c1db048d0d1e015847d06873b5c49788af1de90c4e0cf819b0abe1e3c20e85d706260a241e48287067211f473084b516210c4e33882e9033e1edc0cd855f083a0d0c23e8ed71cb23c344c9917f16e2175c18983b7188a06dc0748bd68627175c1e182e90f6e1e3c6b7875f07160e441c7882d1b4a0e5c732870b0e761ab46a3831319510d0e33882e9033e1edc2eb819b0abe1e3c20e8339078644c40bb826b008a07048b3843d0c8e053c75b8b3f17ae2f7c5c580eb093a0edc5d38be317621cec385839116ca1abc65b43398ca2201c16b81711fae0adc89c910e85af194401682bf08323c3c3af419f8abe19c43d1854f0ce2157c0cd87a30f4e19740cf847d0bae0ba421982d704e90cb64108b3721210b5e15282d707ae053c76e42d797560f0a13ac5d704e9067e3d187a70cba175c174855f0ce210740cf8415005a00ac0b88da308660d0a0cfc55f033639643d18505033e1e3c338855f0f461e9c1d5865d1eee26b41a386790336292452586570866190c31880d90ece12ea0cfc78f0ce2157c3d187a7075619747bb89ad068e066c72c85d705d242441eb85050866067c13ac1710685067e5d590908337157c338878f083a11e407c8f730866066c196819f05d209d43d3865d07ae453c410802d09762cdc1518415124e03647a8895d1e4e321a13ac2e908f21e3c32887b70e1e104c1e58871125e3c3445789930ec21d6c15b82bf06f60de47eb817102ea024424584b50956111c723419f865a066c07c84790abe1e3c20e819f0f4e194438784131e1a264c3b0875b067212d42b881a38b5a0d8c16b827503460eea19cc7a70ca21c3c3c7875b0ec20adc19c839986c6418c63b43399bd21bf443287db1bd9067e19680f908f2157c338841d033e19443db841305ce3c344c9914710760a9c69d419f81f219740cd8f7308660f842b0855f0cae0e640cf815f039a0ce441b86ef109e37bc33c8643143612663b386308733066c2b0855f03a60ce425a884f15d50ce607c832d0fae19742af867106721c2c3fd8e9086730cb47b983e101f215842af86710c860e64366876714ba15b2196c19b08f2158420e832d017a0ce40e8815f018219840b8802d082a24bc46690f486730cb425584b5017a066c7b983e101f2157c33883d105d212ec3db86cd0ece297472383f70ad90cb60cd8f73086603e423c85610abe19c420e895b0cba0cb417483c3067206ec1a1802d082a458449343478dde1f5459b880510a10d0e3db865707c23f5c165876b0ee23d7c1078b3703aa126219cc55f01f2066c2b08f730866107423c895b0cba0cb419c8a77163a03a45464339867207041a08acf163a1ca4592432d865a2bac1a381d2865b067c0af81cd01b2029404c834716b6378467780eb1a760d0c19680371b22084c1134347909e211c5a186cd16fa39fc74880eb068e353a5a1c84710763a0474b8b8101d60d1c6a9419f833e213c41d8ab318aa1b346284ab381b2028a0cfc19f16b5256e3c787a707a2194438784131e1a264c3b0875b034e15c65ad83b7033e2baa1dbc2b702be03ec7eb41a78b5a0d8c1db81a3921e244c0f5895b101215c42ee419f9bc230940da80e9177d066e7b9843301f211e42af878f083a175c3d386510e1e104c78689930ec21d6c0d1819f15662b840cd8197034a32e20d1c5d70346069c25a8b5b10e22df20cfcf730866157c0cf8a7715c2066e5ad819b17ce2d0a0cfc0f91ee610cc2af8197034a067c5708cb9984a2f9e06d80a295c30a1c06f419f833e06940cb85d715462bac546886910e204cc5928b230fb612a4581846d02b12ace2eb80c514ee2c740d28aeb10d20f14592836f15c2067c394832706462e9a50eca1d093e068c5b84a1d8bae2c4453b849d034a2c8c4388aea940f28745888a77163a11f424e80eb16462b3c1a18339068e2acc5758a071649287624f84b50182398472c8b7101d6351c1a18339068e32a46ea8e65140f057442386fc8a9f3dcc21e8505008a32e21ccc6570cf2175c3eb8e970b4a1ff438d87c90f1a153c7b9843d0dc21bac02286a703a20e641d78a1d143618c22a7c6570cf20f8432188c70c620bcc50344bb8ce2157c32e8b370cf2158420e82e90f6e195c5f38d350c8612ec371854f0d6e3e0419e8215106e0a8c6a74d358abe3dcc2828cb99cb2127c58e454f868216941eb87fd071e153a25dc64309760d042d287fd0b22056a25dc67909761af419e82150fae0a8c6a844bb8dda19e42eb84530d5e32dc65c802b08fa030425d8414997342841e18339064e44e41528d34996f32e44168cb697cf195c2eb81cb194235047f5882d164e2f9c2558e4b0d5e018c65c4feb964a2f942558e490d5e018c65b4d418d561a9c6a08f7308b238cc24f8b029a833adc01282b1054a3fac2558d40994319e420e86e10dc611e4057825300563bd47b38414966f1bbc3ea870b1cfe2df47488e930ff620ec6f4833b13ff03ac6a7465d8bae15842af86710f1e080c08887b70cba)))) (q (q (ReplayFast.packedGroup 6 0x98c487802b009e07ac04a85b71011066e2818e58832306540308671088200fc10481f707c2045423e84a1092a066c0c887bf10de140c73f4191834621cc42e886f0f3e37a45be83971d260684135836906c631440c88d7883471ef47c985bf01663eb480a419b841208147238a410335065603086710882082410283e1022a2c444d9847d032a2c0c2498b23033721bc38587bd0f7e24ca0cac9b314ee08241f0811500c219c42cd8b1d025a44c428181950f7a1804499858108e5065610481f710e621743cf8aeb164e0d8c1b48ad7154606461698170822b01843388115088201140ca81a3093e06420cac0610ce2110402281150ba2174c07c8191096a12ac0cd84470a0639fc42d8871032a07446f085c90916198405783671a15068e5b885451cb1067e022844283372da42a28e3c832b2e042a28e80832329dc2a28b1c822b39f4030811508fa064208ac06116f604b45bd8e7d034a018408a81919cbe140c07c411580c219c42208045164200fc21c8b7b08f2128424a8e891c8a0fdc2d18115025214f208ac20916f6296452d86c50d9e1b2c3188115025205c208ac1d101661734438805500a21efc042409781d643a2030c0610ac2157c08a80970186036c5904097822a15842af806116f60644590804515c2379c0ca8c4f0146025c0cd83b1024e07720cdc55f0ac201840c88b21022a2dec0228ae11bce065462780a101461e3c3d687a70e1e1a2c3288d0f072e201440b875b06be0d6486f4191818a04562af856100c239f4338878f083a064423c847d022a0ba40cd81a3164244c4250849506723a2472287a30512067c1eb86ab22723a346d68729064635320d1cb7b038206920cdc4790f5a217c434887107a20f4c0f78e8d072e1f6c39482651e460e2c6a64115832211f423c855f0ac2018473e8b7b0f1e107408a87ad0f4e1c3c1c78f510336068c0d381b5189e03ac1db8296834f379c0e690090b0e05c4687836705ad068e5bd81a3034b03a45f041a3817a0e3c757865116f605140da8c4f076e1d844c98f0d0832009c000918d046601aa0cdc47d08f22c8425083c91d110456030855f0ac2064423e84791cfa19c43c7841d033610f40229131067204520cdc0610abe15846f3819108fa11e4338878f083a10cc0cd87a30f66191c19c866102ee09ac05e80cb22ce3adc229819f03461bb425d8eb90981068e33c8e890dca211432c8e8d041e1cec35981e0833f1bbc3858e888337064423e85610abe01845bd86710f1e10740cf83390f6e05dc171819a833f01842af85611bce064423e84790ce21eac0cf81a30e160a140ae8cb28347195c52c8a5b0cf2190c84886310ece1dac74783631aed064603085610abe19c43c7841d1cbe03e47b984330322068c0d287a70f56067a0d2cde70ca21c3c2098f0d13261d6c3b082b70731068e20e86710abe15840308e5f01f23dcc21981911cfa0ba40cf886907a23a343ed87290cf2190c35b82151a99067e2af80610ac23a2452c8a5b16f619c437787b70cf2190c32b86310ece1dac650819b9aee0edc62741919cbe296452d8b7b0d921b0c36886cd1a1e3a3c0cd819105d20a243db870b0c8618c43b58d77076e0de462781bb02ee0304590419b8dda1e9c43286fd0ca23a3420989271eee3d5c49a868f096d06463688d0f0d9a3a3c6f383670d8620bc746819116420a2c559870b039a0e9435683351e3642846594191817a030433040618ac2157c338841d0336067c0d28061040a00fc022843303a6281c0c88dd51622068c0d384ab1cc21c2c4238e330d5639920c8c47d093e1274248866116462bac1d787ad0dfa06444df4061834a067c0cd85610abe01840f6847d093e1274065866103a62c8c5758a07075e1c120f6c0610ce210f41f081a5033e066c2af841d149237540d181a71cc2211c1a3865d1cca1b0436386470e6a18c2030c671087a06940cf819b0abe10740f68dd5034639840d3806101823c6c58841a7834e1eb2030cdd514920f843c7870b108e0d1c33c86431cca1b1c35686ab0c6232a47198eb70ece018400386510672234c0ee41a7834639843c787a710b6219437e86510e1e399c73284130fb63c340d389930ec1068e3c7884f0f5a1e9c328870f08263c344c9876103461d6a0f6c671087a0f840d2819f033615842af841d08fa11ec24f849d092209d47238de916fa39fc1fb81ed0f5a211c748873b13fd07b67238a5d03da20ec4238e931d221c7c33c83150cae126218acb7d0f1e0ce43db903305c635e20f6c59516fa391c3c787a70bba1c3c4ab895f071e0fac2f18eaf065a19e47f281ed214232d403986b3062a3a420f6c2db10fa0ef440281ed05ae04ba196ceaf02ba03a403942758922127c23e878f07921c2c13a832d1d5e12ec19c87110f450cb630a8927131e1064013802d02e23f5c08e82b700221c44450427588fa0f243c7854f124e0e3c3d187ab065a09d489c82b9005a0a6c20c88850c1a26046438baa8a9f11f424883c90e16127c3c78f511d5e12ec19c87a30f5609d489c8efa8977190c33c817704d607348b381451d6e01cc35790a121f2013403643c98f1e1eb43d386fd0e1e194431a838f1112116c86782ed218d0e3e3288927131e10643b0802d056e3cea0d2c19f0336157c2eb8a1d071e011424e81a50e0a037a0d2cde9034a) (ReplayFast.packedGroup 6 0xa5632891390576431c14a439982be0d840b182958062400408e801701c63b341f4859311ea121c341811588a241d48398464818f031c22d82f50309031e08a82ed100a0aec0638382822b057c0b180312002047407185990b26121c8c641118ac2156c2fe83ad0222218c42c880d022a3e2c0c2829502c6400418442958ac217f41d6811110c6216408a8f8b030a203428b8294830b36646c787211b2d0456088885910c617f41d685610bca17e40b28295030a11f42c7848b02290a566158c230e4230b206ec0dd04fa0a2c1cb41118bf217f414a80c3075a11f41cc8f73022207846448ae8873317f414a85f9083a17942f883a3073208c411c83bb8c863c8a1d1c16501860eb42e7886b10da0eec400867907450eee23e81650b1a1644245818918410e6621985f90bfa0a5406183ad083a173c1cc88750dfa1c143ed80dd15e50e66015847d02ca030c1d6839913423df41d1c3a311ae052c0d743a388fa3ddc4538ed70122195c12986e2873300ac23e908707310a562fe85610ab63e2c1968294873319e432186b5029a03144e341e19ad6078214ac2951f9e0662196c2390cf2428214ac7110546255414a82b70f0d078608883d483330eb40a58ee48323462c80041159ba6376c3908ddc820f0aec85880c7873a242203bc61b00ed029e27b85270e29018620e878f0ce2018408a80c7014e04a419681ed0792082402181070b9e16e42ab894712923e5445c819107ce0eec22983ed074506467c987bf077a0c52083c3c90412081403080a70252066c33881070ba20e6442b87bf138a24ca083c3c9008607b41968061014e04a40cd8671022a0644063841d03c21dcc3cf8199020d0fb6280907107dd0f9e09483e7077b14041de43e7808604a47d783bc8793018433884408333140c53a849f16dd043e2d8815a820f04a43c7855705ae2ddc4a38b830a063e54438885b0f3e06640878106877b29d45b7849516cd0eee094886f10e607240af81050052041c3cf850314ea2de42508b6e874716e409481450b3e03c407786010a060a7443386470f3e1ee4295410f9e963e540148109020a0adc0af816707460724784813907da043a1ccc5d10e161bbc5c1438f809a233a083c15f02ee0afc083438b88a63ada1b4c145029e0f440e6432d814e018409486710322031c3c7841d0ba63f7c4a3894d129225447ca9075117223847fd832d017a0114221814901be442c0d5827d0c8e057c8b380bb1d6e0124229897c865b01841968114814f018408a80a703da0cb609685d30292031453c8a6f0b72180a16bca7909422dca0f6c0610ce206520dac1d70ed1069e7a588ce82eb08dc196410f84a60e8c0d3804f0f51029e030819b0ce204540c880c70f1e10740ba87770a4a110421c81ff0412010c022810f22123ddc4a380a70b9e154428183150f3d029e23e80a70ba206860608b12821f05c410880b2814f1dbc3b987770f3e043c053811a82eb018433881750886082402281f70a0207b4063878f083a0aec1678ad51ada125424f81b482eb0b5c32381ed00c2066c063878f02ea0a7417387370e76215c0d04347829e0304036432d88ba423a0d0c71305760a5c7ed8fc10c9e3acc4cb875f100a06820bac2d703da018408a80c7065a215c1a386230c5205d442e886f0dc105d603081ed05ae0cb442b8115018e19c41a386230c521c3438b836907a205d40ca81d082eb01840f682d7065a215c08a80c7068e13dc0ba852686d30aec3c786f105420bbc7e089970ebe2014370887110de0da40e681170a2e349a1a3c6470e8e1fb4433886910ca1f7c1a38117039a0da615082ef12862d3c69985451a6d0d1e15d82a11a5e34a424e8d2c865b01843c7841d0f5e174438982bb20ee26544c788951ea23ccc2ab80eb052d0b5e0f680610ce21eec173897f0a060a9415d8d2a83db19c403081ed0f7609d6104844083db19c4030878f083a09d42218501008a07b42e78459036909d603081150c8e09d416b43158c8e3e4c75b41ed82e607b40e882e90f790b5e33884410a4e082402285b910ae07b213ac1730ce2018408a81910e3213e408d911b0882194415b83cb008a3f6c43381d084e71c4c32882bb05de089686f876083db05cc7c141eb88ee15e41f341c18dde1c2c0e08ca483c3112429641c18ba23eb4377870b197506d62a88fbf07dd069638881a4834f07641128020834b0ae434641a385fe1f420d0c68d225d066e21c83e0832300fc22040a782be029c015910908fa24bc45786f2814f05c40bf85d30322029c0628ad915860de45974191804218ac5008a670dc20d8c4388a1e818f045403086710f1e107407c8f7308820f840ff8209007e010c02287bf0f761ddc3b78191033611e40d080c71ed640620d0c10f0d52046c0548171004204b4352410f8a06043c15282b10342174c0968b50834307441e58d2b18120dec6a5419b8056100c884419180c203e43c7841d0b9e066a08ac0610f1e107408a85cf032203e40cdc4790a0615444a389491eee2574209860d0c41064603086710322065602284408323018421c819116e229240ca80610ce2110410481f7040a0f8408a841d025a066c0d087bd12661c2c3778e608343219c439885d10de1e7c7328dd51cce19443e082db04e6104c49788af072e06841b182cf1add068612983bb2262)) (q (ReplayFast.packedGroup 6 0x1bf433c847d02920fe402590e512190e6e0be80210bf217f414acfe508f209ac40b8713052a0e6c0bf85b7056e3c241d4900d07890e6e3288570852b205c37e826b0976221447d88f520ea19e40628149121a01348ab845b21420a84176807308a6259a0bec021102e17942fc85fd0be20f9c296826b073600f4243817d0ca21654018817f0e2611ec2cb85ad01c2049415b82950b6f0a5c14d82a105da0f141d245ad902e02142c987df0d021f843e882a105da0c0c14c867711ea3e843c2459781c63aea23dc2a508f6455c22d814b04721f6c1768e1e88f718d482c847a8b2b194401e84790ae3049c28a81230abf24bc466881a82fb14b41cd803d090e008413583e7102e17942fc85f10f4e20a432b8ec3132241843c5857f0bce18d4808871d0b2621d447a817d12e60e9417c830108ba42621cdc0210a5a09ac1f388170bf217f42e7841d0ac2157c1cd882920c21e2c2bf85e7077a4044376847911ea24ec25b439b883a15c4018817f023a3f5c15b801120e603e41cd889a8ae31944093802d0a2a10645bf8b81125e1d447b0455f88ba17e2296c5f908ba14b42abc02b220514b62fe852d0bf112ee30d84ba8a5b030c29644bb8c3a1b8a1f3c0210bf217f4284855d08ba0f9c06184bb0a5b226c295c1491d7d12ee0158f771f2a3fec0c5847d0ca2106a1f3c55b007a11e4243802104d60f9c40b85f90bfa17c42e780c508e641cc1fd88a50c36187449e86e30dda12f223dc89b20e510462848413082a1944016852087cf17e42fe83e70056012c8728ac087cf17e42fe8fd120e50ef63c58f48863322ec86542278f4e062a0acc46508a1055632088b2804300840ac81550fda2d4c32387130f5a0aec3a4829d052e23d483a88910bf217f4113814907cd089e015847d1305055601081590bca17e42fe85f10b9e05542ad822702aa03e420e87ad029a03147c58829075a0ef48008031063208e4839845d211e41d48c688dd22590c6632387e911d211947c74155875a191c1f087ad08020fec0a581550016089c01e848708e61fa44998f230e92413c15d82e505be2eba113c0c5075a11f4015852c83c3111c1fd415980420c6411384790f5a17e42fe85f108fa00f42ad803d135235ac20f83bd200205643f680770292055c89c82bb08220b3c5d68641225e1bf42cc867e82b3107c1de9001135235ac1d6814b03c205645e28bbf0eaa0b3c5d74399835e3ef446b422788f217e4414855b044d0c662fc841f06310e0e7a8890707050c6601083190fd219043d685f90bfa173c78583991eee24d409943998ca2105c000833d95823ae409943198bf217f42e783190b1500862fc85fd0b9e0e6401086390a0a107c1f98319923624dc099c0c508b212e2010c52b026600842fc85fd063219e432180c502920cf47c582a721420c5c47f907523290cf62fe8319029214ac8c8847b11350c66010852b0632121c1cc81330bf217f42f885cf018a0524239845d02ba41cc83a88dd035e12ec431855702aa0cf22abcbd315120df40528b9e867b0cf41938ca706ea31ea25dd07302ba11740a480c517761d5c0aa83490975153e19286b68a7b18e42828f068a57173c2fe85f902660e64295452d82ca05344c181af11222372295c165018600ac4c188a711ae05240d7439980420e642fc4133804217e4099839988f2089e23e803c826717f41d683991db6216401085e50bf217c4295845d018a0eb41d5852d0a7a04cc2a780a3014a02645c383350692089c11b908f06b62fc22a7c45d15122c3419a834906ba05745564133818a059406d8a9f1e6204cc544453d818a00f406d8afe8a5b0314239858f088e055c01e80db151514ae0a485fc89ef116c7be826522290e662fe83ab004217942fc85f10b9e0e6406284f720e612ee22e889b114a221449e84bd0dda12ec27cd139231d13de0628319090e0eac33c86fd07f21ad425d846f210512ee3d3881110f111ee442913908ef1c44795413f827e1662224c2a505da1c4414c439982ca030c06d8399031204cc2c7848b02922a2a1cccaa1153a122c20f8683088e2a7c22e86fd07310fe63198643083e11642cb852e87db186c30f87828733119408ac6430d6904468008ef6820f1c742c940218ac2156c2f285f90bfa17c40888021020e0e6408a43e7a0e646421ccc41d12d60e621eac6350c310e6676688f520ea0e640a49190877b1944016851508323dc482643999d9a0a5682d88f4822b195c76189910f0e1c3438e82b7022a40dc0c8c68d214d045624381910b25041e01085610ab610742f285f90bfa173c0618165020e195c761878b0c3e11f408a848b1ee6111c2c78eb703120014004918b0239045637086eb0dda094c25f8f6f0121041e2fe85f9083a041a010c5610ab610742f285f90bfa17c4430886310b22044010810788fa00ac76b892f115e260a063cecd11ea3c3476b402190221c3c4068805083a031c1cc83a320020aec0548021002e038c766859311ea0fa42438114815318a43419046804344e420e870f07460a5401080a900aa041c31190468043107438783a3200200c414a83bd090e3dcc051904707c2187c317802107f2052406281570d6a0f2622e8a88877b107438783a30062048489c81070c4618943138659208e008416784511ad60fe21d1c651005a145415f901f0ec9) (q (ReplayFast.packedGroup 6 0x842e7805d018a037c1c182030412017406f80c501ba008420e855b07d60f2416082e122720ec44038adb15ea1f342de882480bb03740108485007a10742ad84e509ae01741f582c122720ec40a3803102be13ec02f43eb8ca200b486385110bc901761e4802d057a14542f28ad71ad2249c02e875887933f5c0af817f22720ec40a343b78e261e444bd43b58ca205dc0b882bf100e00b47884383807a11e42dd82db8c0e167c2cd82c3083e116457b42c3818a0fec0a483c907f10a7e328802d0a2a0af42f28f0f0ec109be41082c30f0d07863eb8dc51b1a1f243fe41c3924e246c2f341af883a11e401e417d85463bba0adc807231e3e944fc41478576201c09bc383231d037606e85fb005600842e7804b017e05240a38975026d051e06e85fb017e012c015815b0b9e0084015817d01ba17ec23885ef028e052405f81af0386441c120805700b2055c2c985970a361f543fc8be5152a13942698bcf080a2f720e1c1af046203742fd8149017e00ac8a841af82d2070c33c81ae838703742fd8149017e00ac8aa41af81ba17ec0a480bf009600ac37f90e500da243422986330c82190c1dc82a50e2214143e98ff282d33df487c415b82920a840ce8003125a23dc44f8f7d04c601ac118823904521bfc17688870e260a620a3c149017e012c34087590006236444f806d00d6114c1188137028e08cc13183030451051e118868121f208dc37f87e7077104de1d88165035d037601585cf0c4e0372097c521002a258408e40dd804205f423e81e1089a030402580dd005604bc0e181bd038e19fc060804b08fa00ac09b8759033a249c47b8147229e428c8c241478ca21c4c20d8509076e0a5c07380eb17a904de0258b59167a06743ac8219029e051c47b892706ca453c3288713083614242898fd702d20adc46a829712260a7c137412f82fa008423e81e1089a17cc060804b01ba00ac57c8a73084a04dc32e81b9038a056c5508ae905b604bc1f58911043209be1b2826f076904de010865d038a054409c813715d22b7c1d782f32111113606080db02922a2c2cf81570b0a181a0f0c0dd005600842dd848b089e111c226847d0b9e012c06088cb08ba1bbc25e8935126e229c7578ef500de094c11882371f3503760be847d0056156c06e85bb1ee6122c223804b018207843218eb7000a002408e815f0cff02e404640dd8ac2107423e802b0042037433f868b0b9e012c0608b170cba07143ac8ae9126e212c25f468f8b2e00544b08ec10b251a2e01585cf0c4e011405e841d08fa00ac2e78f3d01b23c6c13e81e10cf2190c37286b90c9e114c7ba841683c3107423e80210b9e117437781e10ca23c7233fc47d0042030c303859f01b619765398b0f01d22a2a06ec5610ab605f423e85bf0bd216f406180dd16222a8458b8b1b02ca1d3c315c8212069189e23e841f08b2030425c893512723ddc2d98625882e183429745cd8b76181a0bec02b0b9a05f230cc14f05423582301c13d031917f6328851502463c344c990628b9b012c37385cc8bf30bb438982bd053517362e786510a2a048c2e6847d0bf517c623e808c8bcf18e428283f28bcb194428a84188bbb0a9439643198092013c88341b18c2a048a0bec3190e2a1e8c0be85fb02c2195c01085cf017e17743c1878910420adc1d8812703623e5a18cc17d0bf6173c18c45e38f1616b218cc0bf02c2049c0a481ab0632236a2eec17d0bf6173c28485cd817e05840938149111a3fea2dbc27b07b916b626584e30dc1078620e80210dde173c22e80c1098224e449b85b312de3b4c23e81e11e3905f6010817d0dde00ac2e7847d08ba012c06084bd000624e22cac7a30f35150e5f58e8701d22e12214c0210b9e0e2620f894e83c3183430986990fa61f545a940dd808a03720bec657005605f42f48389104210a42a181e10ac21e1c3c1804b056e1c542b8c4d922f9050e17c814283c317a421480c1009611f43218679005608641298f4903c2122a2a1c6430cf200ac2ad83fb08fa012c06084650432122c8494429883e10a441086790cae00ac29687a30e2a3fb4161847d134a325c51a452d8c7214142a183f28853208432b841d0ab615843c38783056e10a21c4c47d071111ee027888287cf0ae41f443898cf2195c015839b071214241f3841f0c861dfc7ad80071df90f9e2848411125e233462b4389805605f42f483890736059c33c865705720f9c1f0847b1dc10f9e1f3901107d218e428288f505ba22441fa84a703150f9e33c86571dc20f8c20f848b14690e6e0b381d905ea1a443ce861711523cb42ef43898736059c0be8657005600842b083e70c5e075c0ec87890f060b343488255057220146b587110712452a1f3c1670cf2195c1f382b908f7404423d88f487cf03e432087151e0a3b8452389cf0fe603a40df81b9075e2ef21cdc17d0bd219e432b802b07ce0e6c07c86410e2a27044e1863087cf059c01583e70a120414464847b91221bca1f3c1670cae00ac1cd87a30c821c543c482b702062324448879d118e0f8c1f0848b205d0e6e0b382b92312040a0c5c04b011905f6015847d1692049c0b080c30b9e229c46b8149035500862e785fd0bf200840be86790dfa0e6c3d39037031615fc4438ff908f2049c01481610186013c0a58ee716b90e6e0be85f90bfa173c1cd802b0186) (ReplayFast.packedGroup 6 0x4440548fd7023a0f8c02a8451056e007405980c905fa1c3438a868d053d0bf6318866b087a0fda160c2fd08e217bc16042fd810a148406e803d0ac226448008383042a017401082f90b3e055a17cc0c522720c3c0a483b117662a1414383dc8583021429080dd007a15844c88021022202a430380551d7a114214fc6e908c9085604285210cae0374010845b05820a7c24285bb090e08542ce87c90ffe181c3fe868e853f3df402982651f3600c401e86e5219e02d42718285047f011406f421585823df406e805304ca3e6c0ec80850cae01740108485053e095c11f857f075e0f5c10a87d716a603e420f8a10842b28ac49982a7042a34fa11fc2571efa014c1328f9b047e121429086570d9a1bec39f8f1f0b2a1f5c15382151a8a11642198023213d0a7e24287d9053e1b8c142870b04020942160c0dd08b60bb47be805304ca3e6c32b802106560ef427b810d0e220b04242814712da0a948ce42c184ca3df41de80531f9600f4372866f0e16138a14fc485090e1b34377845d1ca209be2cd8472821b1c543d18742810b037404285090ab6157401e8479090a043438a826f053a0a7c4ef81b11efa116c132805306563e6a0d8c02d009a44cc3ac88f5124e06c414b429f853e0bcc14f80dd010a156c01e84850aba11e4086826f053a1c541aa89df05250a7e06e80850ab600f4242855d08f20434137805d1efa0994029904f1f350436010810d0fae037416d82c0821b0374042855b007a121c24285190a3a008414f83a3021a181c1358821074e0be417d90f0821b03742ad80210746043214fc0dd22ae116c1da82fc810b195c06e8021010a1c4414f8389057244e414d88f512e60ed41bf85fb028e0e0633c8eff22721c4415c8380877b014c7c4437fa2721c4415c829b1ea2241c0b183b1215a0dfc4028253077a173424243bda14e1bac0d28678876b00b480b85f287130a7c04280dd004209ac4109157070616ec242838905da0e9c1d18606874f05dc7cc43a38be644cc45e90d887130a7c06e9157010a1c4489988f51e550e0e41080dd04d600f42b083bc87030a6c1aad13311e90a7e042871101ba008415187d7065a0a7c16dc2ed05e6116a160c32d05461c4414fc299110a061647d814f063d05661519139207e3f3c77741478dde05740c240858f46195c38a8783104216f43c4805d00420b343a681f7010a15f42f985ef030e058c1d883dd018a037c54d408581ba01743d186570e2a1e0c4108789059a09a44c8918301f202142fd842b09c60e0c372408583ae037401089a907c22d4c49987ff226901760a380850f56159c06e805d010a026c0ac82b922721eac32b8147007a11e42f485f30bf6008428c810d0e2a09bc15482df05ca053c1d78d591fda2ebc40c894284df1c543a280ad085219020acc17704d620841d3410d8e2200f4243913905720a6c47a888511f60a948998f7d08b609940298f9b05fa08c4777409b8a420432042c0dd028e00f423c805d0042194438980850f2217f40b8809b0a1209ba04dc03d08f21e442fe81710e26194404d898f1ea20a948088299056e0aec17683c71919026e0b8879103fa082c104820308121d6c1358c07078e201478440858e2603743288147007a11e402e8021053e14241da8085005a0af40918f11124e20144038f5104d60f1c04d829a810b008406e805d0e26051c01e8479053e14241da8651090e17cc2fd8031010a107c323877f07f60024003800b08e6046c16088071d89021606e8031004201743898147007a11e414f8509076a121c2f485f302b2188c30f808513f622fc08d88070581056606e829f028e00f423c84111eee24d44938f510f66121c02e85f30bf600842e781590c8e02b43bf82a905be12341aa415988f211bc22c8389146228cc70684b70c8220c40ac429f8f66051c2b341598ada38420a3c05d0bd217cc2fd820b04120374010841d0ab6158421e8147053e0564323874505be0fac79d41598042037402e841d0ab617ec2f985e90ac2051c14f80f90e260824105843d0406188c314861f133e05641f581dc82b31c5c31186290c3e267c403882507461b84800870b02b2021214fc7130ca21e4414f817104df3f5c15282b705820a5c7d28952828f0824105843d0cae09bc89c810d0572051c0ec8f7d04ca014c7cd8f5b04620a6c47a888512e623ec16d87890e2a05f47c486ef030b117431a818485b73df402982651f3608c422d91390cae0b7c16d871d0e2a1dec853848702fa0bf216dc23107c2088c05686330c861bbc22e81858faa1a8a0a3c26f0412082c21e804d028e1e2416f80ad0e22439a0a3c04d0e1a439a086c171058a3f5a02ec0dd0042017432b87ab028e156c4c8826f22720ec40c284710bde121421584d709c60b6c40283830dca094c132804d021a1c34873811100aa1142086c7ab04de277c3c48381058a04344844383a27219e426e8f7c85b7195c2f1418584de0ec489c8991028e195c1058209087a0b6c2cd86070b02161424485bd08e61e0c85387871f0a1c5418782e10d56061216dc26f07620b6c2cf86070b7e12242de894507da3ada16dc3e10406082406f80c505b611743218eb7001605244998a87054a0b9454142db8406082406f80c502922a220a3c2090406173c01e8479090a16ec06280df05b50176104820301ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2263ec86ef104a15d42e585c70ffe0224393c7190e1502266308e730112347238cc20d01b11c5e39387190e2e201c39487c30ffe15d44124729875e1bbc57a871f16691c663408f7d0ffe0954178857d06162aea38bc7270e2e1c643ff4727875e1f643778b3315e61c7e385820b07ad1c66177847d0afa15e41848ade8e2f195c2c1858d1032122c37546f38b92122c2c7818c8af315d42bc848a827704ec2e48c851e011ba61658b95058d1abe3ce88a91e5a2152354c58506111a9630080208d331454622434f869e0d44155824a8d1f140c8bd468b993612c455b458b884e162a32ec505054a1c443ea8fb08cb71eb4315c0210ad5181e02583468bf700842b145f9a2f6191c3d18447123d17ce02985f91e0117be31b891712e216cc29745e98b4640a22f2c0210f5a17322f1c0c1162917361e288808b531e3c815455f806241b21b4c45d0576057480888f51e1a41d44b9812320e601cc037814702e2433c00084791fc6108c01083688a7f08dc026905922e1103e2af8122880b00842b2410198ea1d0a07fc197103e03fc0b28c85185903fe2078ddd08fa00ac3e6859b032e1db420287711aca37b440282ed01fe02f4273804b1efe14ec0af81011fad14ee7d3808a880b37746f684051b89103e0cb87711aca1d9c3e6859b145628a42e386df0ada1b3467b8dfb06ee30b409e818901fe06f46fa840f0a6b133c7b986ef0c8503fe57981970ee235943e680ff0a6a0ddc03f8cf70dbe377229ac7cd032e03fc57987670eda166c6f6880505da1e3c5158a290a6a3774202808108fa371467b83850daa1b3c48489050c6216cc4d6863310a6173c277845307e20fda29ac7671bda28ac514856d0d9a37ec29d8f730c861bbc6f284cb085614d46fa453b9bda37142078df5004214fc5b0440f9b8a37b42e7853b0ac503fe3b88d650b3637b42078c2d02e203fc5b0440f9aca37b40af8377020233dc0188125002e1b7c05941978f9a20942de85cb1bea065c0e887cd0b3620942e385cb0b7a37d40cb8c2d1bba37b4402878f145216a46fd88510cda1b1c36086cf135a33dc4c6837701120334064803d087a103c7ad875c832f30b40cb8b608b531f3441285c71bba16f46fa849d0b9630b42cd80cd02ce022467b8fd705c640ea2cdc5c3104a1dba2b0c56115da2bbc4218af28ac31584427884716651586594884516591576597884f1669156e2bd857d061d1476257849d15ee3dcc57f45198ca2142c85b9005083510de06689be808f034421b80468a273df412882288a2300bc35445078cae1bf477c44fb8cde1b92272c7970f7e37fc1408cc689c7195c40887050dc5137612982630cee4232269c7d30faa17fc7bc4471890a44c2237cf5d190d0fb633483ec88cb114c27743078cae1a0440c90b8860b0c142c8830688a30bb413582db074d113601685e4807f00fc02280b48853014c0bb8261016110962ed918e879300b43ac43c78ff20ef622e8e50876b1ae41dc87fd0c810e8e29088268733187c35a86b90f8a1ff419f43898056023a1c1c42b22f50dfe20e83e908550d5627284d300790d2e26b84c500790c0e27184d100790bee290856685ab1c4437840dd84820ee2042c6410b2623e433d86b480bb4204091402180420374042805d08e2121401e855b0ac2139426b84e3090a00f4215841d0ca21c4c1f583b7006240042cb82d50c6e3b4c48c9059137d0be602980b485ab0d2c47c868885872014403903880bb0374042805d026700b409189271ea21c4c15e829b05da141a091c515005a19442f281af024502a6026875880bb0174054855d0ac21e3c06e84870b7600c404280210b9e0b0c06283c90292181c15b859f0b3604cc08e800907fa107c22c8bca8587037480080850e2600c432880210be605c47eb811d056e005c0718593053e09ac832881d017a071c1d282fb0c320c0a14fc713100e44e4889405d81ba00c4042805d0042173c01e855b058605c414f8fd6858700c406283c902920adc099829f823a005c00880bb04d20b3a099c15f02fe201c1d89139073102a605480dd02e211e401880850ca200842e78133083a156c07c8f731fae047415b8009002e404447a8fc1127625cc4cb81470812190c83287271d6d04ce05485f308f200842e78133083e11640558b631c1a159c702841101d23ddc5e58935038a12dc4258dbc842b0bec1d34133815203740b885f3090e11e404287130062194402e80210b9e159c284813308a611cc321877f0012001c08d82b7042a23d47e0893b132e1d9481588071062419405e84bc842b404414d829705b60a743f9874882670ff41fd80250c8e190c1588791054a11746a140a98b7611e4042805d0042173c303859f0b3608542b3813307fa0fec01186470f2202a2099c41f02663c64208421581f23dcc3c88433015303140a482a515262ea42d480de810b008405485bb01ba121414f86070b36167c2be857b042a0214290805d0b9e0b0c2b082f90c550b0e24280c508f2148401885670f460b5408e865b014644e418782c3083e2b7216ac00907fa0b0620f8da2853f037405484870b76121410a80850a4200c42f98171229e3f5c08e9001056e038c2c989910ac21e8c38890110d1a23d416a82dd0a7902a610a80850a4203740188657007a0e0c2b08991058217ec2f985e902e2) (ReplayFast.packedGroup 6 0x41c1828cd4820f08f402d82f104aa1c04140823318ce0e2409c814f1725016e33c82430e021c7c11e825504ae09f413d805b0182041c40288070cae3e7408980210b7618047c987f70771044e089883710722bb2089cb2910762bba083c27b04fa1c0433c82070406041c089856109c61b7c36d81ef16522c544dd89b9109a12445988b070f6e1d9c1a641ef840e080c425884f136a26dc5958b130f6e1d9c24986310d622c12089c27d040e080c01087970f7e130c59886df1f6e2c5c2498b08820f2bd457786df15d212742498aed15ce018e7db802080b7095c13d827d0cf2090c380871f047a09542f481131ee611e436f848109061b7401581ef060e008438c846b00b6138c05f8107007628b45178dfd1bee018c4218bc90e2e380a083c73b109e211c5368cc51d5229ac03187e70d62041c5f6473b94d233045338e9d00c621145f48ea30e2f05443f386b10b261c74318405b8cf20c4c02d882f06c620ec41c8d7d14be3a6c530876b069b1ac4318405b8cf21c7c01d834d143e2bb405f80631782054402d85051ffd0d364168837144628945778dfb017e018c3f386b11786041e3188151020d0c4e3f583131bf220dc6f94313906620c46f84307840e080c3cb87bf0842370c71888391c5907be40387170ca2438c01041138cf21c0412185e90e3e08f412a83070dc207bc32b86b9100e1c5c01084d702250c1e33c82430e021c7c2f4863904ae09f411e804f040e080c18387bf004200ac27884ef083a114c2a583f0860f0d3440f823d03e60c1c12b86db0cf2090c380871f0bd218e413d827d04aa0c4c3cb8021005613c4277841d08a6118c23583f11232229c86481d104aa00ac45390c9110a425c0b585930e3a27dc80843138cf21c0412185e904ae09f438f83130a06412c2108e1c86270084278841d062517a623486430d710d3612b827b04fa19e412187010e3e081c10187b70e1e1e442f4873b069a20942e585bd03a10d3638f87cd0f861adc1dc834d0c86114c14e85051f622114742473b8bd22bc46498df91bb6018c03f8bc5185606e42e58df3104a210c3e18dfe8bd302fc1d88af084af19e412187010e3e08f412a82570e86059439d85e9072e1b9430d86570d6e1e443e18c010b9620922f4c3b1017e059411e82550e0219e423c85e90f8e195c44886e3121620143a4c2f507091cee1d8816504aa013c10382030f6e195c01586e30dca201423c82f521e5095e33c82430e021c7c11e8255009e095c23c802b1e8d1c9e3938cf1109233ca393c84d1096344a2f4c2070406201c3db8791158e346c69182870b8e33d441288450f86348212bc20704061b9432b87b70f2211f4683423d840e080c12b8edf047a1c0412c82291f36016439387cd0e761c7c3a485e9079e1d3c3728657104a1edc23e85bd1e2d1d3e2e3848a8bd31d2439d85e9047a3b7c12c82290e02095c0b285d701b60a3419486b70772186c32186e51e7204ec552474984b23b7c39d823d0e021c9c7cd80171e06095c10181f30e861d242e585c3103e0b4e169874d859e04923a4cedf04521f3402588250cae1b9423c802b0172260a3a1c0d3079e0a3239dc23d1dbe096411487270f9a3e6c02b830885a7080c0f982d28e6b13cc14380d3029a05940c48b888bd308f476f825904521c9c3e68f9b00ae095c05f8701017a17a2169c51505a60afc0b38c0e8e4f08f476f82591f36015c114870109761adc39387c906111ca645680208e4f3b7c38082590dc6195c403823d040e080c0f9871f0f6e1e441678d8a8e3f19044ce4717840e080c3db87910e2d1c6627986b91ee6190a38bcea71d42348c427827b1c011c166108c47109e3122331c1671fad17a61468309079d138e271827d04f609fc2ae8af489c73464565828b050e347c4278cf88987081c10187bf0f2e2ce413e8d2287a7172c2e48396875b122c06943898cf20c2c3e487cd09761ada1a3c2a11eb60a62117c47d071102260448283045e08e423e845d18da22c4635422f81120a0c143847d08ba08e43ab8365009600ac04688a91d5e0d1a044c0890e0a0f4c14684c304620eb4117825506ca3df4271847d00961174015865120de023428588a90042074c75790cc8aa7168c0e9422f8bd23df422e8abf029e2a0411785528bd30bc41828aba87a702241e982810bd2095411a8aaa8bd33df41158f9b08ba08e40a6800f002e006c55885e914fd130e577845d15ce198c22384c304de2b942578aec8cc711f45744089875e0224331828b050a0a2411c8aae8cc71bbc1d780890cc62bbc1408239156d198e1438283047200da289c5131bf60a1c599451385160a245794089875e1f64377871701121a0438c87290e16199c331820104160f5c5158a2919ee18c412a87cf0a251c661d787c90f86115c38582010416144c1eb825505e2335222bc58d0b06122c1cb4089875e1bbc044871f0e4e1fec3ff87150b4a168438c870b0e6a0f5c5c882e5015a115c5e88e3f01d22daa39ac45d1b951c9e3ec86ef0e4e1ca61d78d1d1bf60f5c1ed82e10376361c1bb8c608e3f022432b87d90dde1ca438f87350e16347439bc6e304aa3df239ac3af0fb2080410583d719ee09541be85130a2e30b2394c7ff0e4e15e41cb40898dde201c044871f0ffe168438c870b08ba394a38fc3af0fb21bbc701871f1d51)) (q (ReplayFast.packedGroup 6 0x84e3ec8239198501f6366807b00b61bbc03e819788ba329458380c102b901f602d807b0dbe1b3414686d300fa3e6c458805280fb1bbc11b807d07f22ada03ec7d9046a03fc661407b80fa01ea07fc7c31b7501ee03d821304f20a04142828300b6081c10181fb19e6279c67889e50e4e1bbc4218cf519ee1f0c07f819709de16843ff823b06660bd466a4197890615b4412876681ff1ce432687bf0ff210ac2d084f280fb01ec1098281050a0a0c02d807d047609540cb856101fe12143778dfb1be21f5425883b481ff0a0c13c807d047609541a6804d00b619dc03d821305020a14118803d01fe107427784b306d6119c76981a7123112ce2c68683104a195c372436b850a01ec141805b0502084c07f84ef00fa08ec12a803d032e09e4103820308ea0fdc215836b0dca188c32b87bd0a661f54478436b80fa08ec12a805b0506084c13c80b702be0d3433b8231100a18a43408825049f0dac018817b016a164c00b85232089065e141827900fa08ec12a834d00b619dc03d821305020a1411888050f860d144128657013e1b9405b861d0c521a0c0af80ff09de16843fc874506d6166c0bd89fb1e2903fe3778aef1bb2127c6f8409f890a121c22e86ef013e372a03ec07b042609e414082850506016c0fd824f1efa01f43e187fb0ffe2e8c2d086e501f213cc22e86ef1b9501f602d81fb049e1f6403d821304f20a0414282831bf623c42b086ef00fa121407f82ef1b3101f67be86e51bba195c040819708b501ee109827905020a14141805b040e08142de807b04763df43ec838919ee2bcc03e86e51bba195c04088250f9a116a03ecdfb0dde09bc262807d017e373c616806503722f1a03dc213069601ea1c4c7c314250d2e13c8281050a0a0c02d8207040a07ec127826f04aa33cc55e86ef098a130a03dc05b0cee084c13c8281050608c41a5804f213a09544738ced157a01ec001434b842609e4140828500b60d2c22e86ef0712372a1a5c05b03f6093c109827905020a14141834b096633cc55e84c399d61a4c0328cf706922e72259c05b007a19dc2de8021042609e41408285050608c440282070406412c25388250f7a1e5428585890a4e37aa253c0b702be195c372861d06d600c405a8481800e3ada1b5c04d005a12041b584970439120602682f51f660872109c279050a0a0c118805b040e08141d883af047619dc026821304aa0d641b2821d11ce3d8c240802104de02dc472817084df008424284870846117413786ef0882382a240c3af04260d641d88281050a0a0c240834903a51206240833103a512062408daf108a36ca240c847109e36da1a6c5cb0b8e02da109c3af07620a0414184810f860d241a6821310490d361d7848106660d34425884f04f2129c68a8ce10ee20d5c66744a7875e12041a48333069a212c02d86ef047609e414182f500421f0c6728abb1736166c0328cdd19be336429b84d719ad12061a6884b108a213c1d7823b04f2081c1018d171a4200843de88190ee2334c1b0835718061204673434d80b60ebc11d86770462013410d8f4b12da09e41428283158a0d342598d1d094e211c41285bd1a2512ce11887d306921a7c0328ba0894f0d3402d83af047619dc118804d04363d2c4b68917050a09e44fa89f3050634743ea88410e2a191c68d856d0ee23f4c6688bff06ae338c240c13d061d0d361d7823b04f20a143e682f519c50cd605b8ac317fa01fc681423d876231fc661835b108e2fd40dc8cba8427172c2de81ce83df1f0c3fe80f880b708f41038205040607cc33c870100b609740f780cf090a24ac1cb86e5016e186c1e988250f9a1f0c35b86b50df20a041a583af05e236546c988431b3107be11e870100b609740f78243066a0a1c1e78213060e175c33c871f090226dc4da834d165512060f7833507f303141e74213860e175c0628b29156a2b0c41e8213165a0ca457143358cf207bc12187010e3e016c12e823d051a02f406585d7076200dc1838df1144233c450f82131b260d346f9883d11e20cd40a48bc0869b09743808679040e080c3db86570dc61b947cf876707f215b2183c0210c1615d430441ef80b60974380823d075e07bc1838233006e0a0c35983890ac20d346f88dfb093e12c43eb8dd9076b03e46e043898042041c7db8489072d0d362b084b5096612846df8df51bae1f5c07c430783de08f4178805b04ba1c041ec8281050e0ed41838233155a0e2409e813903950c1e143828103de08f402d825d0e020d3424f84b504660bc433c8cad18fe1a2c7b980f90712190c2368591060d0d3602d825d03de0f6414383b505021c0411e8233197612cc250834c876b06fc0838489016d0d3611e82f100b6097438086790466326463e8cab07123dcc07c85910afa190c183c7fd0d6d07be11e82f1075e016c12e87010cf20c1c140828707721ae40f7861b0c8612ec37287c31ee60ed420f859d1b3e2b7425a8d9c860f1c041038205046600dc141834d15de2b9c25484a515da0c1c572434d840e08141a68dcb0956129c6f883071b810d361038205096a12cc2568dc91b7a0c1e220802084af37c425984a11b7e3dcc6eb41079f26008202dc23d00b60bc41d78255009e041c13d8279046600e408c821702ce20147968907070907be1dc87c9061615f41da4107847a016c17883af04aa) (ReplayFast.packedGroup 6 0x2e5c64f80e9169503fe02d807b007601f4040805717461bbc22e80ff0516032c2cf80c115122c040748a708197015c5d1808100fa00ec03d805b01961bbc22e80ff051604e40ae80c1034904e664e8ab1093e328a07fcf7f02ba3292065c70701fe3dfc0674057810201f4129803b00f6016c10181f300ae3df41148f9b00a60bb43e6800f002e032c09c81b90e0e3dfc274864f0cae107441285cb0b86431c3a641b9817e175c22e8f2e8273032c03d80571efa01f41298f9b00a6020401d805b02721bbc22e81b9051606fe23e8e368373015c03e825300f63df401d8081019604e402d8f9b00a6030422e81a588fa2bfa09cc0d301fd032e03e825300f6015c7be82290f9a3e6c029803b004216f430088250e0e43ea02bc08100fa094c01d807b00b6095411b8057019602dc1a6813908ba3274558849f0d4a328a09cc70701fe06fc14640ff8e0e13ba02bc05b046e01f412a8081007601ec1d8805701fe175c38380cf09dd03fe6518c8f08ba0a1c14484ee810301f4129803b00f6016c04083b10272175c18380ff08e61a0c22581b91f360a2411b8c8e81ff016c09c81eb07c2020406283070bae1bbc07f83b100f615d45d185a10b46209428987d50c8e1c54463823702922e6209cc08100fa094c01d805b0e0e069412a8237009a00f40dc841d0272119c0e4c1491dd106e62c084b2834b1c1c07f807d04a600ec03d820303e63df47cd80530dca003c00b8657104a172c2e182d28273016c38380ff01020ec403e82530076201433b8255046e033c05b834d02be209432b86e50c52093a07fc08100fa094c01d807b00b6160c2bd85890b1a1a043e6881900ae11cc23a822904aa08dc01e842b0baa149c2858cb2810301f4129807b00b603fc040857b0b1a1a043e687c308e608a40b582370fb20bc464140ff80fa094c01d807b00b60a2c06980cb04aa3dfc7be8f9b00b22e8c239408180fa094c03d805b010216843ff80ff1e6a05aa040c13900fa094c01d807b00b6020414687070d8e1b0403181eb07c206941158f9b002e154c81441a587c2094c12a80b7007a05c41a680b507ee209400c8631034a1c52040c07d04a600ec03d805b05120f3c3ec8239042632c455c86ef010210dc05b816d1f160c2c641413980fa094c01d807b00b6003c07f8139051a0f3c3ec823919622ae404080b702da3e2c1848c828273003c07f807d04a600ec03d805b040e081438386c103d63e6c12a80b7007a05c41a68825088206945a940ff88a601f4129807b00b61f4c2d087ff02d63f2c3778677046e013434f81a712d901f602d807b007601f409c81b9039205ac3ec823901fe31ca0e4c05b00f600ec03e813903721bbc03181eb07c2072411c823702ba0f3c0608f7d04563e6c007801720522e8c2d086e505162b2455e8847158507266368c7118de0a2c24f8aaa837308f4377845d039206e211ec70701a613bc0b583890fb208e463941c9846e31aa0dccf7d1f36014c060845d19fe0a2c55f4183828a0134247416b8e0e1d0a09cc05b040a07ec10382030262097442a820503f6081c101813100b608dc47588a3030608140fd8207040604c412e804f0db61b5413f827b04fa01f401d816b027216f40e7814500d601c40608464827301ec11e88eb1146013c41281b9039204e418741b980b606e40e481451a221c54038845f05ea0f8432389d70c6106e61d781b8847b0ebc3e687c303730d4411e884519060d6c5fb416b83060ebc13f827b00fa01ec2e5816b104a1f343e18351037208f44278845197d05ae0af8f2d120e060c10281fb040e080c09886db0daa09fc03e803b00f6206417a90b1057205ac18789d718fe27644278845109631f46418c8100421d9c3df87390c61060e10281fb040e080c098825d009e016c33b827b04fa01ec40281830eae2abc10d807f1e5a241c3a44183840a07ec1038203026208dc02d407d80f6016c1038205040607ec1d8807d026209f413d83ad04b900e60b2803903062fba1d6c237017e2aba03ec3b100f6016c03e8c6904720cd4383828d019e08dc0b28f7d1d922fec1e98188866b175c1838cf080fb0ec401d807b100a016c143828900fa2e8c37286751efa08dc0268aab043602fc79680b7120e057c3a4407d80b60a2403e8287007601ec02b84ef09e20cd42598475085617546378ac3017e057219ac0570b02172c23a83350baa10aa02bd11d004100ee03d86df0d9a00ec14683ab00ae1b4c2e3805b076a0eb41e787d9047231cc63887c307121fec3ff86ef01f215f42d085a50e690ed60ae84850dde31c21d6c165017e2a645558237027500ee02b86d30dbe1b3403d880500b602f401d815d046e012c1148f9b05da01643a780d300560ec40b2853a80770a1c02d8c7100761bbc1d880d280fb1bbc2eb83071a25015e03e828700f6016c02b823704aa00ec1d880ca80af016c03d807d050e1b4c2e386df0d9a3e6c04c805900ae0ed41d6874f01a613240b28189183e1a5c61443ad8b8e1b7c03d86d31f36016403e83ad01310ed6143803b075b0ec41d6407d8da6171c36f86cd00f6016c03e848504aa08a47cd87cd00ae0ed41fc83090e850fe60b280bf1e6206241b58697152d0ed6146805b076a0c243a1832902ca02fc0c48a970d2a2aa21dac05b06d61d0c6dd821286d7059405f8189154d))) (q (q (ReplayFast.packedGroup 6 0xe403d40d3859a1eac2b4407b80f620cc416883b100e016c36e85d1005600dc06581671852318462f87ab07ae0ca460d836f01ae304a065c5211fae1654044c2b708f23bd41ce88aa80f7016c36e85d1088e11e401b848b0b92170463181671fae078c03d80c1166a01f64ed80d880f700ac2ca8c631dea22ac7d490a280b701ec02d807d0dde19e4044865710323dfc372847d0196034c6d381830ee205946b8836d188d060e5268a4f1dc23c5c735883d1cda16843fe86b1067618c46a4877b051e35c20b2cda70ee235c41ab8dd705d216dc0dd81a081a7195c3778679100a17444248843096a213c257802b01a604ec04888ab112224a44c2890b070e04bc09cc7150f46277a097c4170e220a3c306872c81a7057c0b385211fae1dc43bd8a5114a6385c58b804505f9032e02d807b00fa022432b8f7f0dde19e423e881f10322014065813902be034c2e88849108604bc2908fd70ee23c5c0b28e7681a704e4044805b00f601f437786790cae11f440c8a4d149e3b840698dd71e2e0d843b88d7081a7059473687d7064a034a0b2c5a10ffa0ca209cc2ed00b601ec03e80890cae3dfc23e88050276293c5268138827712d44278fa7012104e602d807d0dde19e4044865700f61b9423e8ee11032311c09e85170b32088406983290d62126478b40d38e221bbc35b8e6d0c8620f4067c41f12f5032e176816700520e6c30189cf1dc20ae43888f54811301f403d805b0196033c23e8089104a16443e180d3031204e442184b5109e2c640dd8ddc827339b44228dd7037606dc16b8bd901d2396a069c0d3011220943e187cb0dde19e4402802b0ca204e4284841b1e1a264c8a386410276212442184b5095e39dc58c81ed1c3104ee5268a4f1b4e18c41b886db1a0504e60158089104a1f2c3778679100a027c5268a4f1b4e0dc468186db0c62189c3214089900a172c2e1802b01a6027c6d3837106b63f5c68180891bad046617082ce813f194404f40d38056311c25a84af03163d9c7f140cf82ce11f406785cb0b861a62067c167104a16443e1818d1896210c62340cb80fa01ec402805b0f9a20942e585c30196059c15f80cf093a0b4460840cf806e311c3828c0d10860b841eb83291895032e23e803701963f5c06080cf1625032e328802b013f21242578fd71fc60adc78689930e261d7203ec07b00b600dc23e8e6900fa032c04f87cd104a047c0608b15019f2d0406c40cb82ce14546248e610b9614c4412409f8bae027c62485cb104a1f0c73988471bb206ec2f1409f9b520dc41ad836d1a0a37646b9808985c240ea03ec47d0cae3dfc0158f4c80f7016c03d847d1cd239d42e88807105a20cc32b8e731ce23e1437085a10f461a043fc407b806e1bbc7c286570ca6201c23e8e6f1092210c4278e791cf6377c17487b707ae1fca02dc021020e018c02bc5bf0b720e5c01b847d0076195c7c286e10dde18a47be8c490f1a09b40b386e88077201c2858e6680731724245403780b600e4377803b00ae097401b8f7d00a63e6c7e5828505020ebc3ec8397013e37ea01bc05b00ae057412e803908ba1bbc01d867700f602f406285ef00fa239c7a58f63125225b449f81470d3e0f3c32387d3006e0a141cb80f90802001400380b102be05c4472812316a500de22e8037108e20bc6608ca71f5a008203ec04d0cee421410e821b079e0d641b98037050a37f203dc04d00b619dc02b815d0072117403781a71135015e01c802b08fa012c01c80c100b6015c33b8255046e268a02bc04b0072030402d86ef0076096404480b91306023404783cf06ca0df457a828b1bf900e601d805b0e0e015c01c845300f601f423c8483098a00ac06580d3047609647be8ec9019e04ec114828d06d605940a480bf152e0ca41938695171d034e025867704aa08dc4d189a1017e057c1e78183039d032e01d80570072114c383805b019609647be823900961b8c32b814f00e2226c442848c81971f641d78677046a0bc484e8f4b11f6053c18e4081853a0a6203dc70704fa13241cb40398076015c383805b00f60a1c13e828301a60e5c25d83b102ca00e426782371efa08ac09d83ff08be032a03dc7070076016c103820300fa01ec2798f7301f210ac3cb87bf010204643f58fd5109e3a8208cc119027206947008281199106968058281062505ae72788371cad04e611886972016395a08cce991bf217541e740818406081c3df879700b61f541d787fb09ca395434b8ea480f701f4241803b00ae016c010807b075e1f6404081650c0a0f642be859d031230b2040c3af0996008401d8057005611e4383805b009608e4040811904f604e433b8255134631ac03281c5172504e625d8f7d04561b8c1ff85190cad0206010803b040e080c140827906963df43718657100e1ef43ca8e0080f7020401d805700f6033a07fc6770056012c11b84972139033e11d825902d5032e6218c3d1072307a040c02100fa120c01d80570e0e016c0b286050afa16740c480bf1e620dac3498aa880fb00ec02b820503f6081c1018707072e04c403dc04f00b619dc11b909d11ce00ac00140578e0e097424283968077016c402803b00fa094c04080570aea15ec5d188250196008403d87070bea3dfc37283b102ba00f406786751efa412c253407b80ae032c2cf808100f6016c22e80ff02ba) (ReplayFast.packedGroup 6 0x12fa0c4c039005611f437681890ba2108c060818b1ede12fa0c4c0c7006e00e438580910da21b0c09d80210a42065c0b582b71fae1724245844f03123c0428b8f8883131724245858f0312111c01c86d10d9a04ec12a830f19c233a466c883b095633540dd8aba832f0bb417a82ef08fd060e0ec8255061e27820b5c02b0233012c2b840dd8a421012063c8070232037420e80c681bb11f4015880702321c3c328879101ba44aa0b2c02103c9046607c8651005611f415d87131e220376284850b0bf5024601c86d10d9a1b24015847d02ce1bcc04888070ca2145415f8c0513aa3c4412a870d0e1e147a048c02b08fa0e6c379816700721b44361803701221b0c36480f900ae0f8420f89ca81230ae40b387110d2203040c588ab1f52202c14d8241133501f62de86010af6209202dc45907f5015e38a89330c62199c38540398072016c02b917b083e016c01c805722f6024422c8e0a80af00e404880dd00ae01f402d8e0b09622c1c01b8e3f0a0a060c1fe40dd80ae01f401c805b11e602442e884a31c2a04ec06e856b0ac614842cd88071c5d03760b386f3186d016e06e805b012200e422e81be81bb016c048803901f21f542bc813b078d016e33c8091007200dc06e81bf1ee6190c060805b160d037601b803900ae01f404880dd095604647b980f90c8615e435c813b0ffa090419f805b04aa044c0b2413b8b061634245411980ae01f424884ab012200dc2b78b1481bb04547b98459037d024602b807d00721bbc2548843095e127433c8091022a383c7b98e3a812300e402b807d095220dc4248843109e12bc24e809101ba1bbc33c84b50fce04646de8a15142e37346e88ae71b8e171c36c88250a6a126208cc6ef0072015c03e84a9106e2124421884f095e127404880dd0fce22d433c84b50bae0cfc1e686b90c76190c28e81bb02321edc09d8e111862166c3b88662827700e402b807d095212d437786430a3a18ec022843c8233383429a8e3881bb00dc06e83d705d205ac72a8e0d03de38e206ecdcf1b7a37440f78dc681231bbc02b807d093a213c42484a90bae00e404880dd0af2371a06ec03707ae0ba41728b6d1c8203ac6a140918fee054c2d340578072008402b86010b3a02443778679056a045435a842709fe030422c863b1c0a067c58040918122008402b86010b3a00e401b8119027603740cb845d1c7d065e2808faf0307008c06c413b8182008402b86010b3e2c7c54880e914f5046601080570c0216742cf857b060e046409d8579018211f458a4165958a1b7c59a413b837a150c12a813b006e09b40f18165189a2d1c0748b8c82cb20bc420816706c23f5c6c4859b1b09046601c83070042015c300859f0b3a024408c8bc31bc603a45af413b974234340748b4c8233071c08c8325032e0ee208cc2f5023104be33c8114823336ac5db80e916ad024601080570c0216742be857b007200dc1d78119025e0954178830b19c602446ca412f804204ec76f812e82771f641de412f856a04543eb84ff1d0d046601080570c02167401c86ef0cf20ad408a87d708b213fc7214057804216f42dd805681af375c2498dc8812309b40fa83d680fb00dc01c807d0182024406c804508fa38d473484a51c2502465948b1309262c1203ec07d0dde00e401b80c101222c1406c80451c12107c321805a8123030403e86ef0cf200dc0488039094a11641f08643022a1ae402d8afd01f215e406b833f07321ff42b686310dba115a06bcaed02260ebc2ae8241068a1b7c152825519990226104820d08661efc3cb8b2a80fb00e401b8e4d08ba116406086431652016e06c8041008a0ffa01cc05b088e1d3c03e803900b61ca423c84531d3a201c32b808904a6030402584bd019f24d4453822e81131cdc689407d8072016c39480370112201c06786df00fa09b40fb80c101b22cba03ec6df100e1ca401b825f1d6217242e08c5d02ce3f5c060807d165d033e0448807006e016c3948039088e1d3c06084bb165e0364015862700820114200409183ae076412a826d13e1022637786790072016c3948447006e195c24585c70dc6024404480cb83ae09b40ec409187c23dcc20f8a3a8113016c39480390dde19e432b8579088e122c2c185c70b9224cc04885c10b0a022415b837b06da0d843c68db51bee187c18483290a9d022637789330e22016c33c8657088e122c2e385c1011218c43c186430f1e033a044c05b088e122c2e380390e520224065882b107a360c3b58ea081973604751876b10623a7a044c05b0e5200e437786790cae15e4223848b0b06171c2e48933012200ac37182530ffa032c0448d82819720e44188375013e1dac6f983291b61027e6ae83291ac5024662e8839106220ac6138c5918b61ac43fe83290c6230643b5836f182101ee32182b91ed215b201cc05b088e1d3c02d844708f200e412982551efa1b8c32786590cae201c24585c90b8201ec631816706ca3f5c08c8dfc80f7201c01584b5095e105c49788af0316059c04f40398056016c01c84af00f611e41a1407b807212bc42488370ba200ac02d84790cae024403d80f90f4638c2048c15f02ce032a03dc4af109e12d44218849106e00ac09d8091115622444948985121604bc1c340398ba200e422b8d1f100e20b441986571a3a346c37185a104e21e8a01cc05b088e)) (q (ReplayFast.packedGroup 6 0x5c203dc71b0166005c028830f1b7230741bd8d5f0efa0b3408e406394c636c431887cf061e04f40a080b280af17444038ea100ae16e430085770a4d015e2858e94807719e400d800d08f200f401d86e10cae194c403879508823a9c02284a1167100ee33c800d00ae01ec03185bd007618042ce811509fe3a142498e4080f7015c33c800d08f2174400d8e990942124c5958e4f00f602242e1850b1d1502262e8801b00cb0194412407b807a011453186570dca099404e80a100f63da43bc877b22720ae4092813f1b6101ee0cd866b0c62110c1fb40658f9a02ba02bc01b001a11e401e819b0ba21e5c3ca86410e2a195c499881f118e44e402b884b107a00ec5048a1f14ca0c14194403b8c02041c01d40578ba2297c505855b0c0100ee2ce8688801b108c01d8797001a201c328870f2081003601b800d00761e5c2e884230122006c02b8439008239ac053844103ee0824022808900f63a8403286d11a2a0de41be83671afe31646f982cd20a1019600d8065015f44e46d8407b8036121c2448a6310321b3474c86ef095a190c03d8e4f0ada11b43bc8110814f298c00d8037041619bc74c86ef0cf219ac89c8db100ca3a8436f8f6900f634541bb835f18b241446f940659d3200dc41583131d3e0f5c19440578cae1e5c2e88091003600f47138a3900ae3894377867900ca1efc33486310ece1dac71586e31ace02bc1bd8c3480cb0b8c1748d671b7e0d8c1af8e2b0dbe33ea02bc7971c4e19b436686d10f7e38ac67d82e306f2359a01dc5d10846003404880370076015c0328933149a03e451c4091833628ea032c6ef0e16389407c8e6880af108c328850b08263c344c982bb20ed00ee00684230ba2006c31e803b0f4219c4403850b007a28e451d8e2b1c42171c053856c8077108c2e8803b0f2a39ac07c8e26807718f421185d10e2a195401d803d147228ec33986c30c6100ee38a85d1033603e43378a4d1cd219ac3778678801b006c01b8059001a00f421c864700761104338866500ae1e5438a80650c02167478240658b7a16e43c1403b803600dc02c800d007a10e4183802f0192010c18a85bd02f216e4059803b002e1c5408e850d0cae01843c1400d860e108c00d80370e5216ec07c86010af615dc2ce80c70e2a0364048914100ca003206cc7150c7a1e8478240c7900e209428585271c4501963c787a50a16149c19c400d88461ca407c80910c8201940da87bd126600348a48a3280cb16ec300859d0b3e15dc07c8729060e108c104820d005e03243de806501231bbc22e870b1c15019607c85bb0c8219e480a86b50da202c40b8850d0a522bec5e680651c0d016621180590082024401e40418ce20102048c72900ce13fc22c8e0480cf1ca41fe83fb0046190c31f870b04dd01663cb842300ae1ca42dd86010b3a01642818e1c80b31e5c21c8059041a010c75b86430dde1c2c3ea8ea480b310e43cb8f590a063a14377812e80af00f421c8057088219bc3328e710dde19e47c280630b7a322c08a4057860e032458b8b7500ae38e4256845d00ce01947388caf17b61ab42cf81c51cee18046ed882f0b7a39e202bc1071cba16e429c8e62808309d43df4039805614b200dc01b005611f4060804b0eb2046410c88a906ee023200dc05908fa00e401b801b00ae1c2c020820d0cde031c36786c50196024451b813b1c35024601b8059003600e402b870b041a031c06586c508fa010420f83e10182036404840c788fa03040b740578c82006c02c802b08fa00e433c804100ae201436789ed13de24cc318865105761c4c0cb87cb1e22336c41285150b0a172c2cc818880af00e423e80590036010401b86eb0196031c02b83e114aa107c51b819b00421e8c527883314a5031e02c802b08fa201c32882bb0e2635d478881e30a12142c16780210f661592020c6570d961b1c4038d088037016423e8039006e031c3858641033e036402080450036195c36388071c36107c200401b80b2067c12a8253006e00e4063870b01b2011410481f71efa1bac0d0862d0036033a0d0c6411efa076449988c7059e065c3e5815b023e20920cfc25504a600dc01c80c70e1603043208f7d03b20164015847d136224cc403865116361b1c46382bb0e26065c3e58f1115be209428a85850b9606261848f89001e2ee2063c2551efa076402c847d007200dc1068653018203644d8809180ae0aec5a28ad280b300e402c86fb018e1174048825503b2083436186cd0d9200dc06088b101b22c344d7813b900e015a063c03900b21bec106813b0af200dc3ea87f90182117445880d91615024601c80590df619b436886cd027615e404887d50ff2348469287971066008468b40918072016437d866f0da21b3401b845d0122201c4588d0081231b4436186c90e2a0624211841f0bf1016601c86d10d861b3436480370e160244063805901f21c5480a80cf04aa062421185210b2906264f489eb00ad033e320851f0e7e00341f09149083e28ca02cc0c7006e00e4385809103161b44361813b0312057c06780591e020c247c44059801e005c02c848b0a4a0472067c18902be031c01b80390e1602440c586d10d861b34364813b0dda095402780cf004214847eb819703060c3c4f18ce119d220b44198ce719ca1a9c3b586308317161485240cf88fa174421180c1019e) (q (ReplayFast.packedGroup 6 0xb32021c6570085026e01e841d1da616cc4b886570d02206485386e10dda245a021c6ff10323e12013c03d083a1c6c2c685890b0603941f3802711f2026c8a087a30ce21404294843f0a1a010c52b8510813710741f382b922660bd489088f505260a748294027807a107476989191e96009c02488d100a5009e01e841d1da624647ca863707ce0ae4013815f11da00b43d1810b0a122642013c03d083a3b4c48c80b70166009c441804d04c90246280810c811300ac02784970de9007e32b871b003d01f66138c2f106630aa03dc6131da21a6c22986ed09e5007e40c8fec803b201c00dc50b0ebd004e20e8568801b143462a400b8026007438a800d0016006c01b8657003e190403d83e1229624cc46382ef060a0cb40ea824713ad01ee80a86570f461c54016807b009a225c87389230c2214ba03dc67904ca3e6c33c80210ad6450407c86ad0dc9007e00e80130cae1c54006801b057244e400f829b0d1a23d416e912300cb0f84017c647118d007e0ae845d0dde184430b80650d3a07647be89711eb616cc891401d801a006c00e814712da221415c871122720a6a00ec01b001a0e04006801b065a0562006c00b0036004c00680370062026c2908171023a3f5c00e801f056e0b2c017901111ea0b744b9853d01ba1dac3ba807b08663d7c31881470cf101ee009800d0016148400d81711fae018e010909a805f1484010902c8027003400d801300c605c47eb8509057600ba009c8070036017415b80130a1200ba032c04d0dde11740ae8f87043900ce0e681d1028a41ea017c651100e1c4c3b2898f1ea2006c27c4013803600340b8801300660adc08e8017059e1c4c0f1855f005e00fe4c78f5109f100be3288807001a002c010801b08121d7407c85f680270034403801b0ca200bc0318171007e3f5c00985091e820aa41e682ea807f006c006806302e200fc005802105c20f7c0e69139017a051422e815d00e61b5c44d4063900e006c02e403f807e0b7c15b802f0ca2003400588070036018c789840880c7008481e86511e821fcc080403f8ca20034403801b00ba00c40b88fd70236142400b801d1d89004e328800d0036004a017c651001a002c00d87b3002710244c78f511d990036017801305d200dc1ed82e5001a082c38585d70016008400d803f00ae018c1a0832922722ed45aa80e71a6d018e10480c501be2cb456887231655015e3208715134d00fe017801305c20ba401b83db001a082c38585d70016008401f87910082107c6b582bb1acd01063f986431f8d00fe15d8d7e802700dc2eb83b10016008400d8012805f006c01b800b00420ec42eb83dd0027004c01e80c500c5004e2eb800b00420ec4006801b0d9a1b446fb833506fa00bc613400d801600842eb800d006e004c1ee8057041200fc06f812705ad00fe00580210bae003400d8041007d015e0938b828083058c05e81270e7900fe00685d700160084062812714f1004e00681630bae0ec40058021003600dc6138013005f028c0628aec802701946f8400d801a175c1d8800b0042006c01b801307ba37c45108a1f005e358c89c8d93007e0c4c6f98df7107a1f34478804100ae019601e8dd70942018e11f8aec80af12242b688250ef501066f886430d62107c12b80d71b7e14d4576403f806e004c1ee83b1001600842eb802f1ac6003433c8a1f1442006c01f87750ee21dac37086e31bee18c4052811304ae190a01fc78f003600bc328829e805f0ec400585d7006e004c1ee801b001a19e40108a1f14420aec89c89331b260a9469e82af05620cac19786450d6d004e017800b0bae0ec40108df1007e010417383131be637dc41e811f11e21f0c4128012808300846b182eb05761eaa01fc3b1001600842eb8df1001a006c17182c522720c4c6f987911b2637dc41e87cd11e2209435487f2805f175c1d8800b0042006c01b83db05d20b840178d7d1afe20f489c809f1b0100be174800b00420aec009c5210ac900362eb83b10016008401b86ef1be20f741728021170635540758e82801700dc00d800d08f200f400588e30036002c0ae802f006e003423c803d002600f41328f7d0dca194c220403b8cca13ea017c0370036003423c800b03fe083401d815d049600ba01dc03d04ca014c01f402f88ba0702009c44108ba1bbc2e882010cde092c6528fad1975002e00d800d08f200f40cd85d1006e002c03086710a1210e4020850b088214344998961002a1e94021811d0b6a289c0c086008017006c2e8800b005e004c03e850b1d16170c03240138036003423c803d087200bc01d800b0d9e1b1c00d800d08f200f43378679033617443219139002600c42208045007e02dc0298171060e018a009c01b001a11e401e819b0ba20ae400986310ef21dec2868d7a8027004c00c8f65017602d418381bc805f00ec00586cf0036003423c803d0cde1e5c3ca9015007e1102005c01b001a11e401e803b0cde066c01787970f2a24cc80a80150e2a195c3c18fed0872006c0068479007a002c0ca80b28017002c0eb87970ba2171408b8315059a299c1708835143d00be00d800d08f200f401d866f0cf2066c2e880570cae429c3758269087211043218209005e010c022913900c60c1c03d8fed0c620b3400c905480f70c1c00d800d08f200f40cd862f0e3a01ec755816d01ca) (ReplayFast.packedGroup 6 0x169c44b84671246026a04ac00b006e006404a84851d8d027638a87a5186502560ec82f50196060a03ac00d001601d40ec830f05ea28345018845105e211c5058a0f14121b3c0c1830280eb195c0218715001a002c01b801f00ea0ec404780850b26054c2fa8095118e0f8422f809d1f6a1d1c06c87a505563c7c06881d2813b29144238a42813742dc76985210f4610742b34095806e0c3c1a7408f87c61a0c31840858e2a148c27e40758016003400f86570e2a00dc03a88c7061e08dc17a8c790496076c3a340758e2a0f8c1f283e10b26117c50b8fb51432017e28087a280871c54006800b006e0ebc02f865700c60bbc02140638cf21bfc00f86b703aa091c0ec404384721f6464a8d9914560934111401f8cf224cc37f83e307ca445a006c00d003e010a02fc03707ae018c3d28740808f053c77240438016195c3408819090a0cb485380430dc21bac84286770fb21bb412988e721763ea459d400d808e007c006857b0b06002c3f286570d02206424290a7007a010c37086eb009a026c0ae867709ce094c3238b530436267c4758ec711be0ec402f85d5029204b40d64047803e002c0234063806e4402023c65710321214853804d0cae1a0440c848500861bac370815d0c6a1f5433b90be803f007c38d868107c2195c01b8819008e1b8c06586310c8e094c03a86e0808f1a0432b804b00561c6c00586ff00fa18d43ea806304aa0764023407d8cae0f8432380ff118d018e031807588f2012c015802680c7002c37f88190d02195c1f0804b00561c6c01b86eb019618c431986470faa011e7ad82a5112e06744c588f70e661cb480885030f1e277a013c7591152067404a88f72145007e0238453001a007c013867b009600ac38d858d0b1215ec2c1800b006e195c40c80430dfe1b8c23c8f73010a094c87180210a4213cc3c680bd056e0b2c047826d1156018c7d4880a808f003400f80270cf600ac38d858d0b1215ec2c1800b006e195c40c80430dfe1b8c0658047084214844c8878d0b2a1e3c15b82cb0c7209b4031846f1015011e7b98479082e249c48d83f10c6618e431888f9010a28fc51e84c51f99009e22f86571032009c21085210cba1652013c04b0056011a00fc04b005600342c6857b0016206400f807508be11d40138047080e108420580211c6633f47258e450da220dc7234075801a2064340864f0c1a1c6c2bd800b006e010c37f8f730dc601d43c682c5059609b403183af05de0f5c03e8421081600846f78de9106e379a03ec1e1142101d6284852108421404188406385fe1f9c3e840478a963b4a013c8190d02184c327871b0a12148421090b7123216cc7bb89711f1a1b84376891705b21f4c3ec81a2803f206434086130c9e002c12987ef0dd61b8c7b986ed0dfe134401384210a42007a013c45f1c22382441682d8803f264400588190c9e1a0412986e30dfe117c3f7842108161e8c72587d506e639243e48da0801b160c0058027031a059c00f864f001a01d44028681008e094c12a87ef0dc61bfc22f806300f9011e0138583031a007c006807502ce012c015800b008e1a0440286130c9e16342bd80430dc2117c23a86ed1872101c61882d90b5a20b461d40758c9e059c015871b0b1a15ec0058681103227544e98631013a094c03a81670096011a04ec7ef0976310c22f86fe808f11e402340758086117c23a8c42803f003401381670b060634025802b003e01d423c809d0a12106c888892e813b009c2c1818d02ce003400f88190d02195c38d800b13221e34171807d0dfe1b8c12f82cc80fb195c40c871b0f1a059c03a8f7303b21a042c6857b08be11d44e68c31188618c421083ed0b2a1f543268c4103be1fec04f407590321a0432b871b0b1a15ec00580430dd6117c23a825f1886018c4c8878d05c60b32031cfdd004230ec4168833188230fc3e48777182e0dbc605401f90321a0432b802b0e36002c01b806304da07c40f1878d0a1201d423c8043046e007a03acba50f39007e2c6857b0496117c23a8bf0801b009c0b38583031a012c015871b006e0f8400682550cae1a0440c8063019609b431881f903e207d40f186330c86191c00f824b0cee08dc3ea87bf17f22504010883717e5018e00586eb0dc611e435786fe808f02e404a400d813a0bfc34383e1004e059c2c1818d0e36195c40c88c70c9618fc32380630452011c12f800d00ea01f415c8c1480fb20640b3800d0042317403e8777109a319203ac00b0856008440c86570e36034c3c6400d8b12160c294800c80c7195c38d83e1118e191c31f8687013a0bfc40c87d1004e059c2c1818d0b120d141a4833f00ea018c294850d0f2e1afc6294063801610ac03140759032195c2c18027031a1c6c3c68fdd004201d40e640479032195c17f868700561c6c0058229045a094c0078007013e007c3c685091fba315c3d588c90262011c44890c8813f059c17f86870452097c03e835d106a20ec60e8c1905c61efc010407d9032027c0b382cd05c6264403e8fdd0041027e17082cc813b0f8401381670b06063438d80370cae231c321864b0c8e08e43ec82510ff62fda013c00b090a160c005803d004e0d540668163030e027404d8042813b16242c1842b0a5214342ea8c4e804f00f42c485830016009c21585290e36195c340881913221bac3c682e304d2))))) (q (q (q (ReplayFast.packedGroup 6 0x64025800b003a1c5444b8923013a42dc04f409d80421e8c290856900bf1074769842a803b012c006800b100e0aec04d801d004219443ac88970eca1d7449389230a121e3c02f8568813701fc4ca408f80560062044c2ef05ea002c32087f304823b7c37f86b6803f00ac00f4085809602fc0a6890c80cb019447b80190103012c03fc02b033901968c786570e2a0064015801f001a012c14d8089112e248c09c90b700c9017e20e8ed31da9007e33c807e80330064005805f0176007c32084530062003433c86ff2272121401e841d137e018c3f9871f0462020448c83f107de3f2400988e705761d4a040c00b0032017c05d801f0dfe19e40188485137e018c38f8231009a44e47a58885042e094c8c7892a803f00c4059803d083a3b4c48c8f4b227205740d4801f05f1017e00c800b00be052404082f500c6007c04e40818062002c04086ff090a29f4132845b231a3c841cb408180a600c422f80b3007a10747698923114a099405a80bd02ba01ca02fc00b00be121404d405f80320bd4051801f809a08dc33b80b3043a00f405388e68033002c1f0864700be007c02682f5046e19dc10e88e711d63ea446f80b30102463c38a80850cae02e40b88ec7003218c404780cd0889020602f801f016600f4229800b0856107402682370cee0bd410e88e712963ea4031864700620034040908f0d1a0a644de814901da039c15b855502e23b1c28482768167002c242401f80be0284005801f017609940298031016502ee26484db007902ce00584850169028600683af04721bc47e78046803f002c1c1803100a6002c242826508b610dc7be8f9b016a0cc419283b10292175400f405f8c8e002c2348383014223dc44284df11f6028c76f805f0139028e0058063013902860058469001a1bc404ec6ff116902460068f2a80ff01fc12a806305ea012c00586ff001a0a64152871f0462000c473821680ff012c048800b0dfe003403f82bb013a090438f85e90c72136444189871232430c0108521054a14b4282841d0cf9027600686f080ff002c37f800d00fd024600586ff001a0ae4860807f85360bbc12090110e3d017e17783af00160a840a7804701ee0c6c11885010fa611a435e40518c8611a4281842b07f500de2ed8f2a80271c54028400d8016184438687130e22004c320800d0fe6017c48c807f006e01441fa84530dfe0ad203fc0130cf1017e00680130e22185c0058f4b0cf21bfc38f8231071e0902028c05f1e0900de00584690dfe0452006c0130e261c4403181d9001a0f84499401f86aa2f02006c01300c63b7c1d787110c821c4c30a800b0cae1bfc006841d01f23e14372880504a60994015804b05de053c3ac8003124e241c44f8417070a01fc486400d80261c4c03181d90e2224cc177800d003e10845028943029e272200fc7110e260084834401380260ebc11c87d9006e117c00f8ece806f004c03180a0803f25dc481804680271c44009864707c2028c389870d0c2a185c308800b006e195c034804d05ea08744738f4b125222ec4b68091090a00f420e842d085610bc875808500a21a7434d84530fa6027405981b509ce3d6c36280b702f6060400f40518c2e1c3438880a300261c4c1f0864700d20bd4026821d001623ac0488485007a10ac30a88e712521074875808511be195c376805108a602e47638019011d02e6005803d0856191c1d885d5029204b48c08eb68167195c04e81b5011e0524096913e811f023c0188485019a05c476384ef229a005c2f585f5098d014630886170e1a1c4405180130e260f84323806905ea013410e8f4b12da002c4758091090a00f4215861511ce24a420e90eb085e10b44518657001a00dc350807100de1f4c421882b029202f404e81711d8e06d405b80511eb61b54187801f0bd636d2048c70d0e260f84388864701fe01a2009c0a30e26185c308845f002642dc48c85b31e9625c434e86ed0cae155c04840af8056220a048c00b227212140d486e51de23df2009c45f01461c4438987a3015e25c42d9801301221482057c7130e221e8c01086170c221a8434e883d108621146f98cbd064a0cdc6d882911aad004e010801281231c4c38887a30e1a277c22f80a30c2e1844005802d015e024414e80b30096444444184d91246226c46483f500e203a43da40b3801644e42428293007a23d420e82dd1da5024632b845f01221d041fa861d123216cc4418971009a012c34e8265090a3dea057c45f0fa63b3c4b688830092013402584f6814f10742d98ed28147028c30880a7015d004e0098ed2815f1c4c38887a300420574025802b1106246424d8ed2814f117c28083f512460574025802b112d028e11b80a18e221c4c386809f87c2191c034400d8b22003204dc0531d8d01d615c913d086901a632b88c6803b1e5400e4063875e010e119804711f63d2c44287850c2e1bc200fc00d0016010c0ec8069003d010e006804300ea0ae40058037061e01a400f806303ae27f404e82cc80d3010c03a82b90cae1c5403488c7009a08dc33b821d11ce3ea44988292812b117c1fa40698fe2010c15c83e10c6e01a203ac6570e2a0bd489c88c7031a059c1f287f10a1a14a44e840438086027438a800d001600dc32b807507ba025400f808f010a164c2fa81530136414406681ca8137012c01581530bea) (ReplayFast.packedGroup 6 0x52c03dc7330d7602ca00fc41d003e14842fd403f8e220a947f880a0803f107421084231ffa0b24410801f220a098c17b888702d20e8406c882309a2135419f85d5017e1f54596401f8056007c03d8629007e1e3c4ee401f809600ac00f407b846e19dc41086570c6a012c01583c50e06208c23c86e3123a13744d188e71e9602f405f896512da134c2ff807a803f1c447f8801e807f012c3888635054a140c44190d6805f00fc005882900fa44e406582b7001600bc3f6803f0f3e024c47a8293053a0402049c093007e002c01787ed0f3e1c5402182dd216e0462065c00b007e045a017c50900fa00fc00582ef054200bc06580ff124e3d4408640cb85420bbc049803f0e2a010c0058001022e0adc3c0829311ea0b747d090b707c2191c11c9197118d00be15082ef012600fc38a80430c9e184c30a829911ea0b747d090b707c200ba049c07d007e1c540218521012600f40658ccb11ea0b7404791230bf1032e03e8093007a11e401f8521005a142400587ed16a6032c20a841f0909032e03e8043124e246c8918484812701f489c80f9083a00fc290802d0572142403e800b0f3e1c5402180930fda01dc0808f0516a60a7430e829311ea0b74891870281270ae40058ccb11ea3c3420c864f0c2a20440c840898096000a03ec03f001620a4284802b0e2a010c02588830eb2246446290f70a4242dc03e403f801600fc0158093061a249c079865b0a1600fc015865100862e547be82bb0e26002c460841b104611e4025807f013623dc3b28761100a1e3c04486e0812700fc02180930a1642dc21089191eee0372049c0430c6e00fc0158651001600843d6804b08be000c803807f113e208c47b80db091a256201fc00b008644e48c788f51e1a41d416e803f012603e415d871302461a3483990ce812700f423c80931e861424285802122ed024e211865a807f010c047841d1da6048c01f40898c46186c15d871300160a5c2469024805f42dc3c2802e8087010c47a800b0fd2190479180cb05ea0bbc12040438126002c3f486411e46022401087ad0dfa220402183370201010e00580210f5a1fa444083ab0085024e00580890f5a008483a8f0d0fd2190409b80531e4623a448a8a7d04ca116c11884531022203428b8123006202c405e8092826f3b7c00580890f5a008483a87e90c823c8c37e88e9122a08c4120804b1102114c4028811102a203417783ab026e165c042807100de051405e80c1039611ac2318998826f0aec0b3813681930904150848d029e404a044c00b0fd2190479186fd0cf208c409e8089019104f6210842301450226328850b1e1a3e84209841901ba11e400091390112094c10b8264827704b479d40cba31e03260058110807f002c09d87ed027a032406586470e26142c15d8651027e22dc807878f007e1d8209fc88509f104ee09d813d8856023a09dc2ef029e0a84323800b027603bc07b812d0a7215242a28171019a17fc13981cb0e2a1e7c7828db10fbe250a09dc2ef0542002c45b8885231e043614987150f3e0adc0864131a16e14042d5412f883a11e407c86351241041e0a4806a81e302dc8b380bd019a02ec0a4812d1f5e041c0784125817602c208fc2ed043a0bda08cc6471e09006607b8019028a033480141178e2a1e7c08641138542053c7ec854701ed04463cf871502a9043632b88111fd903ae38780ea820f45b445e40ff883606bc20c40358cb200d2079c41d1dae3b52076c04b0056046c090815f02e6142405f906e81d71e4c21085d881d300ac23e86511f89039e0e180dc81cb02d437e864312190376328802b0831036e05f852a81b30f0c0b98c8c803304b400c40d78bae030e061847d0292036c5898a8f031615e40ab40d18dfa3b6c39286b50462114c068804d00dd034e76d86fd10ed034601080bd018a0f440c940cb828a05241e880cd2091032609683d1019a05c42ff81d0806b00d413381e8818f094c10b40b98cae3df4882800b0e0502d611c8f4481670a9c28280f6814f14142f680f681471bfc33c84690229027e229845f0705007611882371efa08b200cc14901e5003631a85050129002e0058019003a117c32e400b8016027c00e8019001a0a940508981131222147958081227102863ea86350e661cb4281878f0f220bea04fc00b003200743ea8635001a0ae4152901111ee221426f8981055a0276396809180421e3c2b540638a120422005c019003a1f5431a800d001610ac031804b00560a9426c8503130e1cca031c019001610ac006913900c63caa044c6e5072e193c32b88050576142c8874063803a006400688851302007e28187dc803b0064006800b0cf21bfc00f9139090a00f4044805108d217a421581150f2e1f4c04888f5110a3e8447d898100c60072048c01f2272024400c4089803e44e400c800d1e560064005801f090a00f420e88f505ba179a031d13900320cb40be401f8056223c00f401d924a1caa00cc00d00320ae400e8089053623dc0408019003a022415c800d053623d47d0815b00161bfc33c892b04a60994026806300eb085c032c2310e3d0076050801905720034005802d00ca107400e842b00ea012c1f5913480cb00640058065011f121401e406580960f2403a88c518ae25e42849182803b3b4c48c888511060a6c02591388033023c032808905ea)) (q (ReplayFast.packedGroup 6 0x9040a7806a808f173c2e98fb8806f00a40444027804e01ec15d80af0dee00dc057807b110a23ec47a90750282020c2818021010a0cb40a78047033201cc1d58171118502be0a08a7c810b050403d8ff7006e221447d80af0c860a940878edf08a6021476d916e810b053c37e896680f700dc7e08997110a23ec47a9075015e190c04181410062014c08780270e1e3b7c775817b1de60984042817f029e0bb4058807b017a40ac0398009071500de0a0805303b211dc01b8f24815f0a940a080530072076431c84590a0a02bc1fa8fa3006d05060a080390182043c23e8817016505060258027024b0aec07ed01100fe23da059c02b00b90246015847d08350236060802b08fa0172041c10f004e00e415e8125011a143c04180b3010a13b47d28140811b04940878027007205dc05984ed11ea3f04786818b011a02144cb8090810b3b7c32786fd0109023601c8027024a043c0bb80b309da23d447b84df112200a402580c108fa3bd4046825301fa3f6408840918122418a0c5c41d1dad05de0928027007214540414125804e049447a8f0d024505062878f36824b014c76f81d9084a068a087c0270072002c3c8810f017a030406282610852064c01884790bf9043e005810f02220a8c013870f024a3bcc176919d001605ec3eb82a303090496005810f02221f5c01387910072012c328847d0056100c20b90ff07c202240a7889f028e26ac03641119dbe0904407410f8016098a042c81709e9020e060804b0052059c15f810b119222442f840278106012c01c80c1021e00ac0aa802700bb012c03f8089043223dc455825308ee404404682ed00b9009e0158085004d043e087800b08f24412059c29d054602ca087c479206d021600582530305020e15280850a06020c057c05302821922042c0850062014c0aa8521015e0b24324826102fe089c8a7816101623c243d5818e815f0214053c52100161e9c202408580a6055438880a7056e0ae4324817b1de60984042814f05da23dc44284df11f61d8c18b817707563c22053c71100a6055414b88f7110a3d3c47d90670042020c324817b1de6053c1768317063e0eac3e987d721a5021681f90428107002c132818280f70a8c0bd813f029e1c8418f405d82be014615b83a8807300e40da805d00a200e476f82a1029e1bfc13188870e26020c015804b21d202240ce80a7113e23dc320808505320a5c0b982ed056e0ea4844839f001e005c7e1405d807202bc77982ed1dbe3bac0288ee30542053c03d810f056a114c09281ad0a0204440c5880500b906b615080f7116e22f444282dd1e4e0fd2087c2a1014204fa059c24105ee41fa057c1b70542053c02580511dc63b7c03d810f035a0ad405980af116d06b60258ee300723b7c0d6888110ee0e540aa839307220e3487481b99e0204de0078210821f01ec771878f021e1c2415a87ad0462114c280807122c603da087c711014218e4059889913161cc203dc7d30fd21c44050863900f5014601c8edf08d2190c0878ee3215e04543e987e9029e0a84388805101ee22dc44c888513161ccc2ab8f26821f190c23480391dbe06dc15081b902f63bcc09b814f05da06ec4b3831706060eac1d98177019a073c2148005021d06ee47d88fd110a22ec23b8fd9070604a40968031019a10a2041c03904c21bfc49584850586020c87741b9836e0a8401c81b90462012c0a786ff04c6028c443807f0fa61c4c87488f712020c8418f829707560ecc17682b702e60e7a0dccedf0dfe17a20dbc039036b09040b440c9885641f2050c50500a100e601c8643001642bc0a78043054e014480981b68073032448c8885014210840db8043007229f2050c0c9123222140058ee3036e3b6c0da80a0836f0b5402141b5819224644428ecd0085032606480430c72002c771883f0a0a02843e98edb05de3fd2064c00b1dc60aec021870f0c72141480882a507ea0324442845312d106be28d8592835b13141318fe0824b014c130817f00620492013c027005d06a607c85f8834f11347dd41a58a0615020a3c2a5028d035e18380d6834709842f941a18a2a454a0cfc237211d04ee094813a8337137413541978fda1792041c515057a1c4c3288765131e00b4788805d132a3d3c08580830eb1065689c8450832703042754191a31600ba0c6c4792151062e0109020831318d476540a182aa028204fc45d013d061e280868e830719e4283418180a613da0bec1550b2905ee11c8b6482f305543c6416f82aa3fb20b6c1550f0500d6163803482c71ca4262416182aa1e1a0adc923125e107c23e862482b30abc0fe82b282af117c31b90dc82ab20440058820829b15542f080f4829702a449341478e221cbc35d80f682833bcc176813f829e404c23b413786023bca08cc021207a042a08bc37f21550436093814901dd040601782b920223d4c3da403780861c4401b40cb8c720fd2050c0210f4e21da00fc02d00161f5c3ea8319212a1bfc33c8479110e247400f80a92035024e2828639054a1c44399401f8c72057c027802b0a0a136444188bd123220fc1f98021003e05841e182a522d603da03ec0210fa61f5440990d4807f1bfc48e401f883a0b2400f8093229e14840f387d700fa1484010804b0056035c01f907d0ae6197a049c04b003e00ac2f6811280fb18e415187110a0a) (q (ReplayFast.packedGroup 6 0xfec200846d000e008c0209065008618aa020c00104d6010440e8214808f1f5c01e404588f2001400180170ca200ec0128643004e013433c80010fa600f43f387f7008a10742198431008e010406281490bae0124486845311361ae475b8f770486091400484111f5501260628084808312242438031000205fc01083c300ce07440a880990b26038c02040478fee1f9c2448487006200040bf86430e021aac75b8009000e010406f9064808b005c00280250006194401d87d3007a1f9c3fb8489090e00c4000817f0c8644dc83284010012008c31580410087037c10182070f6d010602481af023900f6152800105b6053c0bd84771f9e0c7a01dc001018200ac040847d061a23dc02e89272022205c04882b701ae422a012c005002e000c00085050c720b0420f80e908f20edc7f24005802e000c3898679004e000401a8641008600140bf826b0076009407c84330862064c8b3861900821be435b91650079009602186410cf2009c000803522f61004229802500460064020803d0d6e1be43d89056807b000401a87010df6083a01dc00104d605fc0218679004e116400c803b008e1bf40cb403b807a02dc022803b0879011e20f84590042009c02684791ee6011c05585a300ce175c19e4067804200042c34047916a382470786cd105a384200cc2a1029e41e2002c651009a0004015847d061a225c49388a902b603cc04882490802001400481a0802f000c0008017054a140c3c9804702fe00c4211850b029a19447f782b7023604ec071905f0021005e0018713004e00040218019008e05fc135850b0ca2005c0338817052a3fe409a81950f1e0adc11240678a16108c000826b0c821c4c33c87950ba2019c35a807901f2018403b86e480f3194401e847902c6104c7148e251e1a20ac4b14067800209ac0bf86fb00ce110407c8045016d019e37d87010ba21e542118031000205fc01e848709121b2403c911b00ce389a00bc00104d6013415082db029e05ec30c8299032603e400b40478006194482e88c08033000c01380010a02116421383ef1246246c4528949081a142c79988170dfa0f2c02388790f1e1542001c027009a1c4c33c80010dfe006401086510006028405280a308d203242b9842b0bd213a42798009004a008c0478479017a0a0c12380b301aa3b6c04d880502e606848a340a58c72029475a80810bce107404740a5854a1c4c00088f7131211dc310873305e61e3c3c887d30b99000e37f8027009a19e4000864100861adc35a823108a6000c0bf826b090a02ec05b4003804200040158003113e01bc03880db017a053c0b980a480331c4c00080a7054a140c3c980af01461f4c3978147131205240a784df010205c400c40af854a03aa053c6ff004e013438986790002190402186b701461ad4118850108a604f41f78923114a01bc03880bd014e052423840a7804e1c4c02186790dfe190435a84530146140409e88ef07dd02961e181d0810b25f475c84b8809300040708142802f23d447b907509be01c407b8453030d003e31b8501002d0006000800f010a00bc0058503014a009c05380532272099422d889d009211dc2d7832506661e3c3c988f502aa1d2c49d887910f60634211845d0dda173c25b40a7805e140c1528085001600ac040804b061a220c47b8989124e22dc378901108ee18840d2910b01ea0aec1ab836f221217fc1e8854d02aa37da052c02f001e140c000808500160bd402484771fea1e4c47a87d305ba3e8441f90b30776060c1188253009a085a024c2a50a06436c23b4001801e00bc306860f0c6a020c17a802f08ee23d47d085df1f82265c786800b0092060c81b825308f2121410f84230002105a024c02f057642d2007c00f0042002c05381550a421e9c0248161059602c40c186fd1922055401782a505ea002c0c186fd206e034c0528159060a02bc56640b1814e148400587a702c20adc00780850d19029e007802f0ca20f5415d802f02d60084007802f05ea11dc47a867900161bf415d907505ba0a9402680a7090a14f432180d1029e056418280e5015f34dc25a8d38814f029c33c802f001e0bd423b88f520ea0a94005803d083a0dfc1f4864301a205641828d30814f19e4017800f05ea11dc47a9075054a02140058479007a10741bf83e90c860134068814f01ca125483c400f805e029c15d901111ee003c0408265015e0dfc04740af805e0aec80888f7010200c447a9075004e0da48399030809300bc00587a702c20adc08b401788be222c75a83f4801f014c00b8049001e00bc05782b701f902be0178121024a148203dc41d1dd210aa039c04f1125016e01491028087009c3e987f3029e0bcc15082331c3d00e632883c90875009e013803900863b7c131805b110e3d2438a8657202a03e4067405b8086098c088814f007202bc058807b00a605ec16d82a10e260a6447a8f0d20ea048c83280bd00e6114c02d407b8086098c08880391dbe043c1148f0100f6003c00b889b08fa0a84442871309da0a5c32882b701d902c6021826300723b7c20e80b1021e08a403d889b1eee3b5a087c04304c6044401c80af1dbe0bb41508713053223d483a807b0c0e3e6c2298459090102c601380f9083a010c1f590ee8087009c02140af804e1902042c711005d020e31a802680f7012c01c80c10462) (ReplayFast.packedGroup 6 0x200dc8f71e9e006a015cccb057223dc7a78118804b000c000816f02da0adc03140238006366a00bc0030002007400b87db0c6a0a9411c8711004600944439105004200b43768479005625b4351869b08ba184c2668802805700044428685223211da00bc0030e2a00740a782a10056027c09c801705b6067c149910511ea121416e9123035100ae00180010e2a053c09481311fb20f8432388bd226601a2012c0010a060ab435d8188803b009c00e8023800201341798477227a23d200ec0010006009c02682f3054244f445e88f51fb20a4c09481388033000c0aa400f846208dc11c8168800700040998001001e107400190c5001e000c00c802e803700040b3802921a1003e0008003057e003c01791890002059c01481650215005631c84590a0a4372001c0010096000c23e80388007000c00a80198002003c20e851501ce10aa00ac0010096000c3878029001e0084328801508f600e448c8479003218d433b80728033028437f84e908a6032c23440158006009c041801521fa1f543c8800100961c3c34289810bb90056000804b08f200e2006c54b0019000e0008029001e012c00a809f002e000c0408685007223ac48c805f0032006c3238401000e441c00e86771fd245ca00dc63701290066000804b227a232400080971035005e000804b029e08e4038805b11350056000804b0052003c0108027110602a444d8927089a00e420e84790dfe19e427884e9017a114c036806f029e0192007c001001e04a42074011854a1384808400f8002012c01480010a1e04a415e8109000b1364464400380020af4389879880030004002817f001e0e8c000800504d605fc001801508ba004400787130ca2006483980c51136229400b801b131a22144bb91570cee14fc3198635004610cc07c81dd016e459c79f805501be3adc34f847307820a0c3e985b11e51008e00786510e260014018800102fe000c8af862b001216a200cc713000a00c4001801508ba003c0108001004602f4330842900320f0a011c00f0ca21c4c000800504d605fc001801508ba005c00d915700ce054c29f80410c6607748b3805508e63ada00dc005002a000c150814f05b6356c05a40178ca21c4c0028003002a11740008637224614fc4919157114a3b6200ac011001e000c000800502fe09ac242808f21de02dc20e842b009a02f40114005801e00ac00880010112227c00a914f0e26001200ac04b017e041a008c003047200d2002c00f009601fc47580050056022444f88f7004200040b98011006a0f0c019401180060a843f18299052e3df417682b70371003e000801104d605fc00b8003001e055416483a905da006c8ab8015029205d200dc001002205fc135800f02aa0b241d482ed1e120eac32b800302ba005c150814f062e05d447d88fd03b23df444285b30b160d1a007c0170022108c001815d000209ac22e801b22ae19dc026800f007601bc4528025127a174c02484c108f23cfa01dc0170022108c000826b000602f40c9906508f204bc003915b1241009644d88a51e9626344bb803a801f0044000801b22ae000c33b87130ca2003a00dc0110a161c4c00b84230006117400082a105b6006414c805311ea3c340d34011802e03040258001003605541648657005611f4008805d0a121c540bc401b802e0304025800308ba1c4c012803500de226c44f88a520ea3d2c4c685b3117625dc46e80050b1600ec2e98149025a442c07781ab0366191c14e815f075626f400d8677217a021c441401b80020bdc1d2839f100a0adc00d403b8e26000c0008173078600ec33b811f074a0e7c4028817056e1bbc3ca915d0eb900ee00083c302e60bdc1d2839f100a205c15b850b0ab100d60018001046208dc0b440258006005c22e80010542181c00c889b113e221445d8299052e3f6417682b7025a42240b981368047117c80e8ed2802f000c00080250096008c0aa82c90056020404488eb113e001400b80250096008c0158883116e0c34493808111d6000c3f18fd9204e044c05c85391f190096001800102fe00c41358485011e05748c680b7083a013406681c901e1008e025871300060004328850b0056020418680891106026c4758927113e22dc06e841b022611e4002906b0f2a1d6c3b08805056e005e00a80bf02924554035823102d10056000817307863c22002c0030002066c11b82628007000c00082c9002a14841138005229e175c01080c32275005600280010006096c16481550cf200541528503002e008c0bf826b212215fc1d481831e1211e437d85d10f2e0efc19180590f7e355a011c00500060554000808c802f0a9401382f3027d00560028003004e013432b800105921c544b0801502f21424811801180561b9c8844005800619e400086ff0afe00ac013891d009e425423c82c90112020410c88e711ee02fc00280d905da11dc03a400584660bcc10b40038002000c00b80210ca2001401d8011102e1bf414a83cb10fa3de43e9803c802300040018651000a00ec018817f0f22008c0088713023640ac15b8f128047001400180170ca200ec023800104d605fc0128027009a11e40228023083a10cc218803508a611b402085d7009100d63218679000200d435e8115050a091436686f9180e0efc78440238006005c00280250ca200ec02386430002)))) (q (q (ReplayFast.packedGroup 4 0x3db2003c0170006000400680050e2a2d4c3d180ad068a0a74003847d0cae04e40b4817d0a1206c2003c0010006005c002800d16a61f943fa86470f46452c2158383013e00dc2b3840108c2227c8788009000e036c0a1400d8002003c014804b001a009c00a8017000600040078005005211ec4c08093003e21fa007c0010052012c888815b001e0004001800500961e8c888892300be18aa007c001002e000c02580050f46008401480270c821fcc02b80a908f6004c14e88a9116e03d407b8127028a0f0c0e981cd017a057c0458ead007d001600080050052012c00e40058006000400b812902020c6438a80050052003c01183e10c8e01a433b850d0792020446288eb0256066c08f8024804700142808022804b006400083a1074a0adc0af810280470004014804b02ad007600e8000800b0004014804b000a007615285ed0559001600b8003000200743f980a30a1a008c32b87150252012c0148005000200a40128061213d00760018001002e006428687f30c821c5409481010096009c01484d9033a140445e88c911d603d489f8109020a04ac14e8145056e0a3c0af83531e1208c406340178002005c0158f8b003a08e4665802f054622143ed81848057000c0008017001600cc3d38167005200aa019c001002e04a40804031a1c2) (ReplayFast.packedGroup 3 0x24bc05488cd05ee0984833845500a1001e0028017003200041358007004e44cc45e88f5001a0a942248008801b005c0018eec801304341d34007800600040028027000e424423c802d029600c2003c003000a121484840058002001423e800702ce00a402580c10cfd0016001800100120014003800b0f4e0a9438882b9052e0dfc00d4009805e001e00c800908fa001c06080b28013005c0018005001a10ac00380090c6a01f4000804b000e0a9400287112222262c04e40098002005c00c804b000a001c15280210052009c05080a9226622a445e88f501ee03d423b9011028a052417682b701f60f0c0e983a1017a)) (q (ReplayFast.packedGroup 2 0x1c005800105720042005c02f000d002600580078002005c00c8005001200b4003915704d6057433b804d033a1a14475889b023e0e9c0a4907300f6023a004c001000a005c00c8007005a143400480ff22ae09ac0ae8613009a44cc0ce88c911d6419c22a811f00a1002600b8001000a0064286802d124e) (q (ReplayFast.packedGroup 1 0x2c002800d22720ae40c8901107a223d443d8fa121660602006c003002e003c00c800901a5000e006800300121e9a007c021001b002c00081290a06) (ReplayFast.packedGroup 0 0x380010032000c0078009002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529709 : (runProg 6 (evenMask 217) (s529709,get4 s529709 0) p529709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h6 h10 h25 h35 h55 h76 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u9 := (R u25 (R u10 (R u1 Z414 1) 10) 25)
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529709 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3209,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1015 84),Z4450,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1762 u106 106),Z5219,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2482,Z5751,Z2482,Z2482⟩⟩,⟨⟨Z310,Z3316,Z310,Z310⟩,⟨(R u84 Z1219 84),Z4753,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u119 Z2006 119),Z5360,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z5842 u106 106),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z531,Z3603,Z531,Z531⟩,⟨Z1487,(R Z4869 u106 106),Z1487,Z1487⟩,⟨(R u10 Z2151 10),Z5480,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R u119 Z2870 119)⟩,⟨⟨Z768,Z3842,Z768,Z768⟩,⟨Z1575,(R Z5046 u76 76),Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z5645,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u119 Z3255 119),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z4536,Z1051,Z1051⟩,⟨(R u35 Z1820 35),Z5260,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2511 113),Z5774,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3376,Z334,Z334⟩,⟨(R u25 (R u10 Z1294 10) 25),Z4776,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨Z2040,Z5384,Z2040,Z2040⟩,⟨Z2759,Z5867,Z2759,Z2759⟩⟩,⟨⟨(R Z562 u76 76),Z3639,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1526,Z4889,Z1526,Z1526⟩,⟨Z2225,Z5506,Z2225,Z2225⟩,Z2958⟩,⟨⟨Z794,Z3866,Z794,Z794⟩,⟨Z1601,Z5098,Z1601,Z1601⟩,⟨(R u109 Z2363 109),Z5674,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3080⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3277,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1111,Z4598,Z1111,Z1111⟩,⟨(R Z1869 u99 99),Z5283,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2553 113),(R Z5799 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u6 Z357 6),Z3420,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1373,Z4805,Z1373,Z1373⟩,⟨Z2056,Z5411,Z2056,Z2056⟩,⟨(R u119 Z2815 119),Z5889,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u109 Z664 109),Z3713,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1542,(R Z4926 u76 76),Z1542,Z1542⟩,⟨Z2252,Z5553,Z2252,Z2252⟩,Z2994⟩,⟨⟨Z817,(R Z4090 u76 76),Z817,Z817⟩,⟨Z1634,Z5143,Z1634,Z1634⟩,⟨(R u109 Z2419 109),Z5713,(R u109 Z2419 109),(R u109 Z2419 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3298,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1169,Z4696,Z1169,Z1169⟩,⟨Z1951,Z5308,Z1951,Z1951⟩,⟨(R u20 Z2648 20),Z5824,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u65 Z443 65),Z3475,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1425 84),Z4843,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2072,Z5449,Z2072,Z2072⟩,(R u119 Z2834 119)⟩,⟨⟨Z729,Z3765,Z729,Z729⟩,⟨Z1559,(R Z5010 u76 76),Z1559,Z1559⟩,⟨Z2285,Z5597,Z2285,Z2285⟩,Z3023⟩,⟨⟨Z934,Z4322,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2460,(R Z5732 u106 106),Z2460,Z2460⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u55 55),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),Z4494,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u35 Z1772 35),(R Z5228 u106 106),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨Z2486,Z5756,Z2486,Z2486⟩⟩,⟨⟨Z320,Z3320,Z320,Z320⟩,⟨(R u84 Z1226 84),Z4759,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u119 Z2023 119),Z5365,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2734,Z5853,Z2734,Z2734⟩⟩,⟨⟨(R Z536 u9 9),Z3609,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1496 u89 89),Z4873,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2189,Z5487,Z2189,Z2189⟩,Z2880⟩,⟨⟨Z774,Z3848,Z774,Z774⟩,⟨Z1579,Z5062,Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z5649,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3049⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3265,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1071,Z4546,Z1071,Z1071⟩,⟨Z1844,Z5264,Z1844,Z1844⟩,⟨(R u113 Z2515 113),Z5781,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z341,Z3384,Z341,Z341⟩,⟨Z1327,Z4782,Z1327,Z1327⟩,⟨Z2044,Z5391,Z2044,Z2044⟩,⟨Z2772,Z5871,Z2772,Z2772⟩⟩,⟨⟨(R u10 Z569 10),Z3645,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1530,Z4894,Z1530,Z1530⟩,⟨(R Z2237 u99 99),Z5513,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2965⟩,⟨⟨Z798,Z3881,Z798,Z798⟩,⟨Z1605,Z5112,Z1605,Z1605⟩,⟨(R u45 Z2383 45),Z5683,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3085⟩⟩,⟨⟨⟨Z194,Z3281,Z194,Z194⟩,⟨Z1124,Z4626,Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z5288,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),Z5805,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z384,Z3427,Z384,Z384⟩,⟨Z1386,Z4811,Z1386,Z1386⟩,⟨Z2060,Z5416,Z2060,Z2060⟩,(R u119 Z2819 119)⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z3726,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1546,(R Z4941 u76 76),Z1546,Z1546⟩,⟨Z2258,Z5561,Z2258,Z2258⟩,(R Z2998 u106 106)⟩,⟨⟨(R Z824 u76 76),Z4152,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1640,Z5147,Z1640,Z1640⟩,⟨(R u109 Z2423 109),Z5720,(R u109 Z2423 109),(R u109 Z2423 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3303,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u119 Z1174 119),Z4708,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1962,Z5316,Z1962,Z1962⟩,⟨(R u84 Z2669 84),Z5828,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u10 Z472 10),Z3522,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u84 Z1438 84),Z4851,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2077,Z5453,Z2077,Z2077⟩,(R u119 Z2838 119)⟩,⟨⟨Z747,Z3773,Z747,Z747⟩,⟨Z1563,(R Z5023 u76 76),Z1563,Z1563⟩,⟨(R Z2293 u76 76),Z5619,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3028⟩,⟨⟨Z988,Z4330,Z988,Z988⟩,⟨Z1723,Z5186,Z1723,Z1723⟩,⟨Z2468,Z5739,Z2468,Z2468⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u119 Z3242 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z4514,Z1023,Z1023⟩,⟨(R u35 Z1783 35),Z5242,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u49 Z2492 49),Z5760,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z324,Z3324,Z324,Z324⟩,⟨(R u25 Z1242 25),Z4764,(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨Z2032,Z5369,Z2032,Z2032⟩,⟨Z2745,Z5858,Z2745,Z2745⟩⟩,⟨⟨Z554,Z3616,Z554,Z554⟩,⟨Z1500,Z4877,Z1500,Z1500⟩,⟨(R u35 Z2203 35),Z5495,(R u35 Z2203 35),(R u35 Z2203 35)⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z778,Z3854,Z778,Z778⟩,⟨Z1586,Z5072,Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z5657,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3053⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3269,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1076,Z4554,Z1076,Z1076⟩,⟨Z1858,Z5268,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z5787,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,Z3392,Z347,Z347⟩,⟨(R (R Z1338 u74 74) u89 89),Z4790,(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,⟨Z2048,Z5395,Z2048,Z2048⟩,⟨Z2777,Z5878,Z2777,Z2777⟩⟩,⟨⟨(R Z639 u9 9),Z3654,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1534,Z4898,Z1534,Z1534⟩,⟨(R Z2241 u99 99),Z5524,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z2970⟩,⟨⟨Z802,Z4020,Z802,Z802⟩,⟨Z1616,Z5121,Z1616,Z1616⟩,⟨(R u45 Z2393 45),Z5699,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3286,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1128 u70 70),Z4638,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1920,Z5299,Z1920,Z1920⟩,⟨(R u49 (R u35 Z2589 35) 49),Z5812,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z397,Z3439,Z397,Z397⟩,⟨(R Z1390 u89 89),Z4821,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2064,Z5439,Z2064,Z2064⟩,(R u119 Z2823 119)⟩,⟨⟨Z700,Z3732,Z700,Z700⟩,⟨Z1550,(R Z4974 u76 76),Z1550,Z1550⟩,⟨Z2263,Z5575,Z2263,Z2263⟩,Z3006⟩,⟨⟨(R Z828 u76 76),Z4232,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1648,Z5161,Z1648,Z1648⟩,⟨Z2452,Z5724,Z2452,Z2452⟩,Z3153⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),Z3308,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨(R u20 Z1188 20),(R Z4742 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R Z1973 u70 70),Z5323,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u84 Z2674 84),Z5832,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3555,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1449,Z4856,Z1449,Z1449⟩,⟨Z2081,Z5459,Z2081,Z2081⟩,(R Z2861 u55 55)⟩,⟨⟨Z755,Z3813,Z755,Z755⟩,⟨Z1567,(R Z5030 u76 76),Z1567,Z1567⟩,⟨(R u45 Z2300 45),Z5627,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3032⟩,⟨⟨(R u84 Z1007 84),Z4350,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1735 u2 2) u33 33),Z5199,(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,⟨Z2473,Z5743,Z2473,Z2473⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u119 Z3248 119),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1045 u17 17),(R Z4528 u106 106),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5253,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5766,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z330,Z3328,Z330,Z330⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),Z4769,(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨Z2036,Z5377,Z2036,Z2036⟩,⟨Z2755,Z5863,Z2755,Z2755⟩⟩,⟨⟨Z558,Z3632,Z558,Z558⟩,⟨Z1522,Z4881,Z1522,Z1522⟩,⟨Z2218,Z5502,Z2218,Z2218⟩,(R u113 Z2927 113)⟩,⟨⟨Z785,Z3858,Z785,Z785⟩,⟨Z1596,Z5083,Z1596,Z1596⟩,⟨(R u45 Z2335 45),Z5661,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3076⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3273,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u6 Z1096 6),Z4570,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R Z1865 u99 99),Z5277,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u49 Z2530 49),Z5793,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z351,Z3413,Z351,Z351⟩,⟨(R u25 Z1353 25),Z4797,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2052,Z5407,Z2052,Z2052⟩,⟨Z2783,Z5884,Z2783,Z2783⟩⟩,⟨⟨(R u109 Z654 109),Z3691,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1538,Z4902,Z1538,Z1538⟩,⟨Z2246,Z5528,Z2246,Z2246⟩,Z2983⟩,⟨⟨Z807,Z4034,Z807,Z807⟩,⟨Z1630,Z5138,Z1630,Z1630⟩,⟨(R u109 Z2409 109),Z5706,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3101⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3293,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1159 119),Z4674,(R u119 Z1159 119),(R u119 Z1159 119)⟩,⟨(R u6 Z1937 6),Z5304,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z5817 u106 106),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z402 u70 70),Z3470,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u20 Z1402 20),Z4833,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2068,Z5445,Z2068,Z2068⟩,(R u119 Z2830 119)⟩,⟨⟨(R Z720 u74 74),Z3761,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1555,(R Z5004 u76 76),Z1555,Z1555⟩,⟨Z2268,Z5587,Z2268,Z2268⟩,Z3018⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4268,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1655,Z5167,Z1655,Z1655⟩,⟨Z2456,Z5728,Z2456,Z2456⟩,Z3173⟩⟩,⟨⟨⟨Z304,Z3312,Z304,Z304⟩,⟨(R u84 Z1209 84),(R Z4746 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1977,Z5352,Z1977,Z1977⟩,⟨(R u119 (R u113 Z2708 113) 119),Z5836,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z512,Z3561,Z512,Z512⟩,⟨Z1476,Z4860,Z1476,Z1476⟩,⟨(R u109 Z2122 109),Z5463,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2866⟩,⟨⟨Z759,Z3823,Z759,Z759⟩,⟨Z1571,(R (R Z5038 u76 76) u106 106),Z1571,Z1571⟩,⟨(R u109 Z2315 109),Z5639,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3037⟩,⟨⟨(R u84 Z1011 84),(R Z4394 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1751,Z5207,Z1751,Z1751⟩,⟨Z2478,Z5747,Z2478,Z2478⟩,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3210,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u84 Z1016 84),Z4470,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1763 u106 106),Z5220,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2483,Z5752,Z2483,Z2483⟩⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨(R u84 Z1220 84),Z4754,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u119 Z2011 119),Z5361,(R u119 Z2011 119),(R u119 Z2011 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z5843 u106 106),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z533 u9 9),Z3604,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1488,Z4870,Z1488,Z1488⟩,⟨(R u10 Z2152 10),Z5483,(R u10 Z2152 10),(R u10 Z2152 10)⟩,(R u119 Z2874 119)⟩,⟨⟨Z771,Z3843,Z771,Z771⟩,⟨Z1576,(R Z5047 u76 76),Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z5646,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u119 Z3257 119),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,Z4538,Z1058,Z1058⟩,⟨(R u35 Z1823 35),(R Z5261 u106 106),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2512 113),Z5778,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,Z3378,Z335,Z335⟩,⟨(R u25 Z1295 25),Z4778,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2041,Z5385,Z2041,Z2041⟩,⟨Z2760,Z5868,Z2760,Z2760⟩⟩,⟨⟨(R Z563 u76 76),Z3641,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1527,Z4890,Z1527,Z1527⟩,⟨Z2231,Z5507,Z2231,Z2231⟩,Z2959⟩,⟨⟨Z795,Z3868,Z795,Z795⟩,⟨Z1602,Z5101,Z1602,Z1602⟩,⟨(R u109 Z2364 109),Z5675,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3081⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3278,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1117,Z4604,Z1117,Z1117⟩,⟨Z1870,Z5284,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z5800 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z362,Z3422,Z362,Z362⟩,⟨Z1374,Z4808,Z1374,Z1374⟩,⟨Z2057,Z5413,Z2057,Z2057⟩,⟨(R u119 Z2816 119),Z5890,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z665,Z3716,Z665,Z665⟩,⟨Z1543,(R Z4931 u76 76),Z1543,Z1543⟩,⟨Z2254,Z5556,Z2254,Z2254⟩,(R Z2995 u106 106)⟩,⟨⟨Z818,(R Z4092 u76 76),Z818,Z818⟩,⟨Z1635,Z5144,Z1635,Z1635⟩,⟨(R u109 Z2420 109),Z5714,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3300,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u119 Z1170 119),Z4698,(R u119 Z1170 119),(R u119 Z1170 119)⟩,⟨Z1953,Z5309,Z1953,Z1953⟩,⟨(R u84 Z2661 84),Z5825,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3517,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),Z4844,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2073,Z5450,Z2073,Z2073⟩,(R u119 Z2835 119)⟩,⟨⟨Z730,Z3767,Z730,Z730⟩,⟨Z1560,(R Z5012 u76 76),Z1560,Z1560⟩,⟨(R (R Z2290 u76 76) u106 106),Z5603,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3024⟩,⟨⟨(R u84 Z967 84),Z4324,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2461,(R Z5734 u106 106),Z2461,Z2461⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3236 u55 55),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),Z4498,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u35 Z1773 35),Z5238,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2487,Z5757,Z2487,Z2487⟩⟩,⟨⟨Z321,Z3321,Z321,Z321⟩,⟨(R u84 Z1227 84),Z4760,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2025 u99 99),(R Z5366 u106 106),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2736,Z5854,Z2736,Z2736⟩⟩,⟨⟨(R Z538 u9 9),Z3610,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1497,Z4874,Z1497,Z1497⟩,⟨(R u35 Z2197 35),(R Z5488 u106 106),(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2892⟩,⟨⟨Z775,Z3849,Z775,Z775⟩,⟨Z1580,Z5067,Z1580,Z1580⟩,⟨(R u109 Z2324 109),Z5651,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3050⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3266,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1072,Z4548,Z1072,Z1072⟩,⟨Z1855,Z5265,Z1855,Z1855⟩,⟨(R u113 Z2517 113),Z5782,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3385,Z343,Z343⟩,⟨Z1332,Z4784,Z1332,Z1332⟩,⟨Z2045,Z5392,Z2045,Z2045⟩,⟨Z2774,Z5874,Z2774,Z2774⟩⟩,⟨⟨Z572,Z3647,Z572,Z572⟩,⟨Z1531,Z4895,Z1531,Z1531⟩,⟨Z2238,(R Z5514 u106 106),Z2238,Z2238⟩,Z2967⟩,⟨⟨Z799,Z3885,Z799,Z799⟩,⟨Z1606,Z5113,Z1606,Z1606⟩,⟨(R u45 Z2384 45),(R Z5689 u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3088⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3282,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R Z1125 u70 70),Z4628,(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨(R u109 Z1906 109),Z5290,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2558 113),Z5806,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z387,Z3428,Z387,Z387⟩,⟨Z1387,Z4812,Z1387,Z1387⟩,⟨Z2061,Z5418,Z2061,Z2061⟩,(R u119 Z2820 119)⟩,⟨⟨(R u10 Z683 10),Z3727,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1547,(R Z4943 u76 76),Z1547,Z1547⟩,⟨Z2260,(R Z5571 u106 106),Z2260,Z2260⟩,Z2999⟩,⟨⟨(R Z825 u76 76),Z4216,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1642,Z5148,Z1642,Z1642⟩,⟨(R u109 Z2424 109),Z5721,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z3304,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨(R u119 Z1175 119),Z4718,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1964,Z5318,Z1964,Z1964⟩,⟨(R u84 Z2670 84),Z5829,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u10 Z475 10),Z3524,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1443 u76 76),Z4853,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2078,Z5455,Z2078,Z2078⟩,(R u119 Z2839 119)⟩,⟨⟨Z751,Z3774,Z751,Z751⟩,⟨Z1564,(R Z5025 u76 76),Z1564,Z1564⟩,⟨(R (R Z2294 u76 76) u106 106),Z5624,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3029⟩,⟨⟨(R u20 Z1000 20),Z4332,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1724,Z5188,Z1724,Z1724⟩,⟨Z2469,Z5740,Z2469,Z2469⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3244,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z4516,Z1025,Z1025⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5243,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u49 Z2495 49),Z5763,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z325,Z3325,Z325,Z325⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),Z4765,(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨Z2033,Z5370,Z2033,Z2033⟩,⟨Z2748,Z5859,Z2748,Z2748⟩⟩,⟨⟨Z555,Z3618,Z555,Z555⟩,⟨Z1505,Z4878,Z1505,Z1505⟩,⟨(R u35 Z2206 35),Z5499,(R u35 Z2206 35),(R u35 Z2206 35)⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z782,Z3855,Z782,Z782⟩,⟨Z1588,Z5073,Z1588,Z1588⟩,⟨(R u109 Z2328 109),Z5658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3270,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u6 Z1084 6),Z4556,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z1859,(R Z5270 u106 106),Z1859,Z1859⟩,⟨Z2522,Z5790,Z2522,Z2522⟩⟩,⟨⟨Z348,Z3395,Z348,Z348⟩,⟨(R (R Z1339 u74 74) u89 89),Z4793,(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,⟨Z2049,Z5403,Z2049,Z2049⟩,⟨Z2780,Z5880,Z2780,Z2780⟩⟩,⟨⟨(R u109 Z648 109),Z3680,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1535,Z4899,Z1535,Z1535⟩,⟨Z2242,(R Z5525 u106 106),Z2242,Z2242⟩,Z2971⟩,⟨⟨Z803,Z4026,Z803,Z803⟩,⟨Z1622,Z5127,Z1622,Z1622⟩,⟨(R u45 Z2394 45),Z5700,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3287,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z4640,Z1129,Z1129⟩,⟨Z1924,Z5300,Z1924,Z1924⟩,⟨(R u119 (R u113 Z2602 113) 119),Z5813,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z399,Z3447,Z399,Z399⟩,⟨Z1392,Z4830,Z1392,Z1392⟩,⟨Z2065,Z5441,Z2065,Z2065⟩,(R u119 Z2827 119)⟩,⟨⟨Z713,Z3733,Z713,Z713⟩,⟨Z1552,(R Z4979 u76 76),Z1552,Z1552⟩,⟨Z2264,Z5576,Z2264,Z2264⟩,Z3007⟩,⟨⟨(R Z829 u76 76),Z4250,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1652,Z5164,Z1652,Z1652⟩,⟨Z2453,(R Z5725 u106 106),Z2453,Z2453⟩,Z3158⟩⟩,⟨⟨⟨(R u6 (R Z273 u2 2) 6),Z3309,(R u6 (R Z273 u2 2) 6),(R u6 (R Z273 u2 2) 6)⟩,⟨(R u20 Z1199 20),(R Z4743 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z1974 u70 70),Z5325,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2675,Z5833,Z2675,Z2675⟩⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3557,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨(R u25 Z1452 25),Z4857,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨Z2082,Z5460,Z2082,Z2082⟩,(R Z2863 u55 55)⟩,⟨⟨Z756,Z3814,Z756,Z756⟩,⟨Z1568,(R Z5031 u76 76),Z1568,Z1568⟩,⟨(R u45 Z2312 45),Z5628,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3033⟩,⟨⟨(R u84 Z1008 84),Z4354,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1736 u2 2) u33 33),Z5203,(R (R Z1736 u2 2) u33 33),(R (R Z1736 u2 2) u33 33)⟩,⟨Z2474,Z5744,Z2474,Z2474⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3250,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u17 17),Z4530,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5254,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2506 113),Z5767,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3372,Z331,Z331⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),Z4773,(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨Z2037,Z5378,Z2037,Z2037⟩,⟨Z2756,Z5864,Z2756,Z2756⟩⟩,⟨⟨(R Z559 u76 76),Z3633,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1523,Z4882,Z1523,Z1523⟩,⟨Z2219,Z5503,Z2219,Z2219⟩,(R u113 Z2930 113)⟩,⟨⟨Z787,Z3860,Z787,Z787⟩,⟨Z1598,Z5090,Z1598,Z1598⟩,⟨(R u109 Z2357 109),Z5662,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3077⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3274,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1104,Z4572,Z1104,Z1104⟩,⟨(R Z1866 u99 99),Z5280,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2549 113),Z5794,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z352,Z3415,Z352,Z352⟩,⟨(R u25 Z1354 25),Z4801,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2053,Z5408,Z2053,Z2053⟩,⟨Z2784,Z5885,Z2784,Z2784⟩⟩,⟨⟨(R u109 Z659 109),Z3692,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1539,(R Z4910 u76 76),Z1539,Z1539⟩,⟨Z2247,Z5536,Z2247,Z2247⟩,Z2985⟩,⟨⟨Z811,Z4036,Z811,Z811⟩,⟨Z1631,Z5139,Z1631,Z1631⟩,⟨(R u109 Z2410 109),Z5707,(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3102⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3295,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u119 Z1164 119),Z4676,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨(R u6 Z1939 6),Z5305,(R u6 Z1939 6),(R u6 Z1939 6)⟩,⟨(R u20 Z2641 20),(R Z5818 u106 106),(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨(R Z403 u70 70),Z3471,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u20 Z1411 20),Z4838,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2069,Z5446,Z2069,Z2069⟩,(R u119 Z2831 119)⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3762,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1556,(R Z5006 u76 76),Z1556,Z1556⟩,⟨Z2273,(R Z5591 u106 106),Z2273,Z2273⟩,Z3020⟩,⟨⟨(R u84 Z920 84),Z4270,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1656,Z5169,Z1656,Z1656⟩,⟨Z2457,Z5729,Z2457,Z2457⟩,Z3176⟩⟩,⟨⟨⟨Z307,Z3313,Z307,Z307⟩,⟨(R u84 Z1213 84),(R Z4747 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u35 Z1982 35),Z5354,(R u35 Z1982 35),(R u35 Z1982 35)⟩,⟨(R u113 Z2712 113),Z5837,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z518,Z3598,Z518,Z518⟩,⟨Z1477,Z4862,Z1477,Z1477⟩,⟨(R u109 Z2128 109),Z5468,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u119 Z2867 119)⟩,⟨⟨Z761,Z3826,Z761,Z761⟩,⟨Z1572,(R Z5042 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z5640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3038⟩,⟨⟨(R u84 Z1012 84),(R Z4396 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1759 u106 106),Z5211,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2479,Z5748,Z2479,Z2479⟩,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z4476,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u35 Z1770 35),Z5221,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2484,(R Z5754 u106 106),Z2484,Z2484⟩⟩,⟨⟨Z316,Z3318,Z316,Z316⟩,⟨(R u84 Z1221 84),Z4756,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u119 Z2013 119),Z5363,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z5847 u106 106),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R Z534 u9 9),Z3606,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R Z1494 u89 89),Z4871,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨(R u10 Z2156 10),Z5484,(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R u119 Z2875 119)⟩,⟨⟨Z772,Z3845,Z772,Z772⟩,⟨Z1577,(R Z5052 u76 76),Z1577,Z1577⟩,⟨(R u109 Z2321 109),Z5647,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3047⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3260,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1063,Z4540,Z1063,Z1063⟩,⟨(R u35 Z1825 35),Z5262,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2513 113),Z5779,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z336,Z3380,Z336,Z336⟩,⟨(R u25 (R u10 Z1298 10) 25),Z4779,(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨Z2042,Z5386,Z2042,Z2042⟩,⟨Z2763,Z5869,Z2763,Z2763⟩⟩,⟨⟨Z564,Z3642,Z564,Z564⟩,⟨Z1528,Z4892,Z1528,Z1528⟩,⟨Z2234,Z5508,Z2234,Z2234⟩,Z2962⟩,⟨⟨Z796,Z3876,Z796,Z796⟩,⟨Z1603,Z5102,Z1603,Z1603⟩,⟨(R u109 Z2365 109),Z5681,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3082⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3279,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1120,Z4616,Z1120,Z1120⟩,⟨(R u45 Z1873 45),Z5286,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z5802,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u6 Z368 6),Z3424,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1377,Z4809,Z1377,Z1377⟩,⟨Z2058,Z5414,Z2058,Z2058⟩,(R u119 Z2817 119)⟩,⟨⟨Z671,Z3722,Z671,Z671⟩,⟨Z1544,(R Z4932 u76 76),Z1544,Z1544⟩,⟨Z2255,Z5557,Z2255,Z2255⟩,(R Z2996 u106 106)⟩,⟨⟨Z819,(R Z4102 u76 76),Z819,Z819⟩,⟨Z1636,Z5145,Z1636,Z1636⟩,⟨(R u109 Z2421 109),Z5715,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3301,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u119 Z1171 119),Z4702,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1956,Z5311,Z1956,Z1956⟩,⟨(R u84 Z2664 84),Z5826,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3519,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u84 Z1431 84),Z4849,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2074,Z5451,Z2074,Z2074⟩,(R u119 Z2836 119)⟩,⟨⟨Z732,Z3769,Z732,Z732⟩,⟨Z1561,(R Z5013 u76 76),Z1561,Z1561⟩,⟨(R (R Z2291 u76 76) u106 106),Z5606,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3025⟩,⟨⟨(R u84 Z968 84),Z4326,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5181,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2466,(R Z5736 u106 106),Z2466,Z2466⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u119 Z3239 119),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),Z4506,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u35 Z1774 35),Z5239,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u49 Z2490 49),Z5758,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z322,Z3322,Z322,Z322⟩,⟨Z1232,Z4762,Z1232,Z1232⟩,⟨Z2030,Z5367,Z2030,Z2030⟩,⟨Z2737,Z5855,Z2737,Z2737⟩⟩,⟨⟨Z550,Z3613,Z550,Z550⟩,⟨(R Z1498 u89 89),Z4875,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u35 Z2198 35),(R Z5490 u106 106),(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z2893⟩,⟨⟨Z776,Z3850,Z776,Z776⟩,⟨Z1583,Z5069,Z1583,Z1583⟩,⟨(R u109 Z2325 109),Z5653,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3267,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1074,Z4550,Z1074,Z1074⟩,⟨Z1856,Z5266,Z1856,Z1856⟩,⟨(R u113 Z2518 113),Z5783,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z344,Z3386,Z344,Z344⟩,⟨(R (R Z1335 u74 74) u89 89),Z4787,(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2046,Z5393,Z2046,Z2046⟩,⟨Z2775,Z5876,Z2775,Z2775⟩⟩,⟨⟨(R u10 Z578 10),Z3649,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1532,Z4896,Z1532,Z1532⟩,⟨(R Z2239 u99 99),Z5516,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2968⟩,⟨⟨Z800,Z3887,Z800,Z800⟩,⟨Z1609,Z5115,Z1609,Z1609⟩,⟨(R u45 Z2385 45),Z5693,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3090⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3283,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R Z1126 u70 70),Z4630,(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨(R u109 Z1911 109),(R Z5294 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2574,Z5807,Z2574,Z2574⟩⟩,⟨⟨Z388,Z3430,Z388,Z388⟩,⟨(R Z1388 u89 89),Z4814,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2062,Z5426,Z2062,Z2062⟩,(R u119 Z2821 119)⟩,⟨⟨(R u6 Z685 6),Z3729,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1548,(R Z4962 u76 76),Z1548,Z1548⟩,⟨Z2261,Z5572,Z2261,Z2261⟩,Z3002⟩,⟨⟨(R Z826 u76 76),Z4220,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1644,Z5151,Z1644,Z1644⟩,⟨Z2433,Z5722,Z2433,Z2433⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u6 (R Z269 u2 2) 6),Z3306,(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,⟨Z1176,Z4720,Z1176,Z1176⟩,⟨Z1967,Z5319,Z1967,Z1967⟩,⟨(R u84 Z2672 84),Z5830,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u10 Z478 10),Z3525,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1447,Z4854,Z1447,Z1447⟩,⟨Z2079,Z5456,Z2079,Z2079⟩,Z2840⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,⟨Z1565,(R Z5026 u76 76),Z1565,Z1565⟩,⟨(R u45 Z2297 45),(R Z5625 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3030⟩,⟨⟨(R u20 Z1001 20),Z4338,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1729,Z5189,Z1729,Z1729⟩,⟨Z2470,Z5741,Z2470,Z2470⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u119 Z3245 119),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z4518,Z1038,Z1038⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5246,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u49 Z2496 49),Z5764,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z326,Z3326,Z326,Z326⟩,⟨(R u25 (R Z1257 u17 17) 25),Z4766,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z2034,Z5371,Z2034,Z2034⟩,⟨Z2749,Z5861,Z2749,Z2749⟩⟩,⟨⟨Z556,Z3619,Z556,Z556⟩,⟨Z1516,Z4879,Z1516,Z1516⟩,⟨(R u35 Z2209 35),Z5500,(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u113 Z2921 113)⟩,⟨⟨Z783,Z3856,Z783,Z783⟩,⟨Z1589,Z5077,Z1589,Z1589⟩,⟨(R u45 Z2330 45),Z5659,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3058⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3271,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,Z4558,Z1085,Z1085⟩,⟨Z1861,Z5272,Z1861,Z1861⟩,⟨(R u49 Z2527 49),Z5791,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z349,Z3399,Z349,Z349⟩,⟨(R Z1340 u74 74),Z4794,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2050,Z5404,Z2050,Z2050⟩,⟨Z2781,Z5881,Z2781,Z2781⟩⟩,⟨⟨(R u109 Z651 109),Z3689,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1536,Z4900,Z1536,Z1536⟩,⟨Z2243,Z5526,Z2243,Z2243⟩,Z2973⟩,⟨⟨Z805,Z4030,Z805,Z805⟩,⟨Z1627,Z5133,Z1627,Z1627⟩,⟨(R u45 Z2396 45),Z5701,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3291,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z4648,Z1143,Z1143⟩,⟨(R u6 Z1928 6),Z5302,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨(R u113 Z2603 113),Z5814,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3465,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1393 u89 89),(R Z4831 u106 106),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2066,Z5443,Z2066,Z2066⟩,(R u119 Z2828 119)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3756,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1553,(R Z4997 u76 76),Z1553,Z1553⟩,⟨Z2266,Z5577,Z2266,Z2266⟩,Z3009⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4252,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1653,(R Z5165 u106 106),Z1653,Z1653⟩,⟨Z2454,Z5726,Z2454,Z2454⟩,Z3169⟩⟩,⟨⟨⟨Z300,Z3310,Z300,Z300⟩,⟨(R u20 Z1200 20),(R (R Z4744 u76 76) u106 106),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z1975 u70 70),Z5329,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2681,Z5834,Z2681,Z2681⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3559,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u25 Z1458 25),Z4858,(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨(R u45 Z2084 45),Z5461,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2864 u55 55)⟩,⟨⟨Z757,Z3816,Z757,Z757⟩,⟨Z1569,(R Z5033 u76 76),Z1569,Z1569⟩,⟨(R u109 Z2313 109),Z5631,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3034⟩,⟨⟨(R u84 Z1009 84),Z4356,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1737 u2 2) u33 33),Z5204,(R (R Z1737 u2 2) u33 33),(R (R Z1737 u2 2) u33 33)⟩,⟨Z2476,Z5745,Z2476,Z2476⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u119 Z3252 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u17 17),Z4532,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1818,Z5255,Z1818,Z1818⟩,⟨(R u113 Z2507 113),(R Z5771 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3373,Z332,Z332⟩,⟨Z1288,Z4774,Z1288,Z1288⟩,⟨Z2038,Z5382,Z2038,Z2038⟩,⟨Z2757,Z5865,Z2757,Z2757⟩⟩,⟨⟨(R Z560 u76 76),Z3635,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1524,(R Z4883 u106 106),Z1524,Z1524⟩,⟨Z2221,Z5504,Z2221,Z2221⟩,(R u113 Z2933 113)⟩,⟨⟨Z788,Z3861,Z788,Z788⟩,⟨Z1599,Z5091,Z1599,Z1599⟩,⟨(R u109 Z2358 109),Z5667,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3078⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3275,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1106,Z4584,Z1106,Z1106⟩,⟨(R Z1867 u99 99),Z5281,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2550 113),(R Z5796 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z3417,Z353,Z353⟩,⟨(R u25 Z1357 25),Z4802,(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2054,Z5409,Z2054,Z2054⟩,⟨Z2785,Z5886,Z2785,Z2785⟩⟩,⟨⟨(R u109 Z660 109),Z3696,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1540,(R Z4913 u76 76),Z1540,Z1540⟩,⟨Z2249,Z5537,Z2249,Z2249⟩,Z2987⟩,⟨⟨Z812,(R Z4066 u76 76),Z812,Z812⟩,⟨Z1632,Z5140,Z1632,Z1632⟩,⟨(R u109 Z2411 109),Z5708,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3103⟩⟩,⟨⟨⟨(R u6 Z251 6),Z3296,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨(R u119 Z1165 119),Z4678,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u6 Z1940 6),Z5306,(R u6 Z1940 6),(R u6 Z1940 6)⟩,⟨(R u20 Z2646 20),(R Z5820 u106 106),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z404,Z3472,Z404,Z404⟩,⟨(R u20 Z1414 20),Z4839,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2070,(R Z5447 u106 106),Z2070,Z2070⟩,(R u119 Z2832 119)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3763,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1557,(R Z5007 u76 76),Z1557,Z1557⟩,⟨Z2274,Z5593,Z2274,Z2274⟩,Z3021⟩,⟨⟨(R u84 Z921 84),Z4272,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1657,Z5170,Z1657,Z1657⟩,⟨Z2458,Z5730,Z2458,Z2458⟩,Z3179⟩⟩,⟨⟨⟨Z308,Z3314,Z308,Z308⟩,⟨(R u84 Z1214 84),Z4751,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u35 Z1984 35),Z5358,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u113 Z2713 113),(R Z5838 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z519,Z3601,Z519,Z519⟩,⟨Z1481,Z4863,Z1481,Z1481⟩,⟨(R Z2133 u106 106),Z5475,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u119 Z2868 119)⟩,⟨⟨Z764,Z3829,Z764,Z764⟩,⟨Z1573,(R Z5043 u76 76),Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z5643,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3041⟩,⟨⟨(R u84 Z1013 84),Z4422,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1760 u106 106),Z5217,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2480,Z5749,Z2480,Z2480⟩,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3218,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z4490,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u35 Z1771 35),Z5224,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2485,Z5755,Z2485,Z2485⟩⟩,⟨⟨Z317,Z3319,Z317,Z317⟩,⟨(R u84 Z1225 84),Z4757,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u119 Z2019 119),Z5364,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2725 113),(R Z5848 u106 106),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z535 u9 9),Z3608,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R Z1495 u89 89),Z4872,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2157,Z5485,Z2157,Z2157⟩,(R u119 Z2876 119)⟩,⟨⟨Z773,Z3847,Z773,Z773⟩,⟨Z1578,Z5058,Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z5648,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3048⟩⟩,⟨⟨⟨Z88,Z3264,Z88,Z88⟩,⟨Z1070,Z4544,Z1070,Z1070⟩,⟨Z1829,Z5263,Z1829,Z1829⟩,⟨(R u113 Z2514 113),Z5780,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3382,Z340,Z340⟩,⟨(R u10 Z1307 10),Z4780,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2043,Z5389,Z2043,Z2043⟩,⟨Z2771,Z5870,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z566 10),Z3644,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1529,Z4893,Z1529,Z1529⟩,⟨(R Z2236 u99 99),Z5509,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2963⟩,⟨⟨Z797,Z3880,Z797,Z797⟩,⟨Z1604,Z5109,Z1604,Z1604⟩,⟨(R Z2381 u106 106),Z5682,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3084⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3280,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1123 u70 70),(R Z4624 u106 106),(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R u109 Z1899 109),Z5287,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u113 Z2556 113),Z5803,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z378,Z3425,Z378,Z378⟩,⟨Z1384,Z4810,Z1384,Z1384⟩,⟨Z2059,Z5415,Z2059,Z2059⟩,(R u119 Z2818 119)⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z3725,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1545,(R Z4933 u76 76),Z1545,Z1545⟩,⟨Z2257,Z5560,Z2257,Z2257⟩,(R Z2997 u106 106)⟩,⟨⟨Z823,Z4148,Z823,Z823⟩,⟨Z1638,Z5146,Z1638,Z1638⟩,⟨(R u109 Z2422 109),Z5717,(R u109 Z2422 109),(R u109 Z2422 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3302,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u119 Z1173 119),Z4706,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨Z1961,Z5315,Z1961,Z1961⟩,⟨(R u84 Z2667 84),Z5827,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u10 Z471 10),Z3521,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u84 Z1435 84),Z4850,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2075,Z5452,Z2075,Z2075⟩,(R u119 Z2837 119)⟩,⟨⟨Z741,Z3771,Z741,Z741⟩,⟨Z1562,(R (R Z5022 u76 76) u106 106),Z1562,Z1562⟩,⟨(R (R Z2292 u76 76) u106 106),Z5612,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3026⟩,⟨⟨(R u84 Z970 84),Z4328,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,Z5182,Z1712,Z1712⟩,⟨Z2467,Z5738,Z2467,Z2467⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3241,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1022 84),Z4510,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u35 Z1782 35),Z5241,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u49 Z2491 49),Z5759,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z323,Z3323,Z323,Z323⟩,⟨(R u25 Z1236 25),Z4763,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z2031,Z5368,Z2031,Z2031⟩,⟨Z2742,Z5856,Z2742,Z2742⟩⟩,⟨⟨Z551,Z3614,Z551,Z551⟩,⟨(R Z1499 u89 89),(R Z4876 u106 106),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2199,Z5494,Z2199,Z2199⟩,(R u49 Z2895 49)⟩,⟨⟨Z777,Z3852,Z777,Z777⟩,⟨Z1584,Z5071,Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R Z5656 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3268,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1075,Z4552,Z1075,Z1075⟩,⟨Z1857,Z5267,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z5785,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z346,Z3390,Z346,Z346⟩,⟨(R (R Z1337 u74 74) u89 89),Z4788,(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨Z2047,Z5394,Z2047,Z2047⟩,⟨Z2776,Z5877,Z2776,Z2776⟩⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨Z1533,Z4897,Z1533,Z1533⟩,⟨(R Z2240 u99 99),Z5517,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z2969⟩,⟨⟨Z801,Z4016,Z801,Z801⟩,⟨Z1610,Z5116,Z1610,Z1610⟩,⟨(R u45 Z2386 45),Z5698,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3091⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3284,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1127 u70 70),Z4632,(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R u109 Z1912 109),Z5298,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨Z2575,Z5808,Z2575,Z2575⟩⟩,⟨⟨Z389,Z3434,Z389,Z389⟩,⟨(R Z1389 u89 89),Z4820,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2063,Z5438,Z2063,Z2063⟩,(R u119 Z2822 119)⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z3730,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1549,(R Z4967 u76 76),Z1549,Z1549⟩,⟨Z2262,Z5573,Z2262,Z2262⟩,Z3005⟩,⟨⟨Z827,Z4224,Z827,Z827⟩,⟨Z1646,Z5155,Z1646,Z1646⟩,⟨Z2435,Z5723,Z2435,Z2435⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),Z3307,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨(R u20 Z1187 20),(R Z4733 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z1972 u70 70),Z5322,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u84 Z2673 84),Z5831,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3553,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u25 Z1448 25),Z4855,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2080,Z5458,Z2080,Z2080⟩,Z2854⟩,⟨⟨Z753,Z3811,Z753,Z753⟩,⟨Z1566,(R (R Z5029 u76 76) u106 106),Z1566,Z1566⟩,⟨(R u45 Z2299 45),Z5626,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3031⟩,⟨⟨(R u20 Z1002 20),Z4340,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5197,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2472,Z5742,Z2472,Z2472⟩,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u119 Z3246 119),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u17 17),Z4520,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5249,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2499 49),Z5765,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z328,Z3327,Z328,Z328⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),Z4768,(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨Z2035,Z5372,Z2035,Z2035⟩,⟨Z2750,Z5862,Z2750,Z2750⟩⟩,⟨⟨Z557,Z3620,Z557,Z557⟩,⟨Z1521,Z4880,Z1521,Z1521⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,(R u113 Z2924 113)⟩,⟨⟨Z784,Z3857,Z784,Z784⟩,⟨Z1595,Z5079,Z1595,Z1595⟩,⟨(R u45 Z2331 45),Z5660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3064⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3272,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u6 Z1086 6),Z4560,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z1862,Z5273,Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z5792,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z350,Z3412,Z350,Z350⟩,⟨Z1341,Z4795,Z1341,Z1341⟩,⟨Z2051,Z5406,Z2051,Z2051⟩,⟨Z2782,Z5882,Z2782,Z2782⟩⟩,⟨⟨(R u109 Z653 109),Z3690,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1537,Z4901,Z1537,Z1537⟩,⟨Z2244,Z5527,Z2244,Z2244⟩,Z2976⟩,⟨⟨Z806,Z4032,Z806,Z806⟩,⟨Z1629,Z5134,Z1629,Z1629⟩,⟨(R u45 Z2398 45),Z5703,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3100⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3292,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1158,(R Z4652 u106 106),Z1158,Z1158⟩,⟨Z1936,Z5303,Z1936,Z1936⟩,⟨(R u119 (R u113 Z2612 113) 119),Z5815,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z401 u70 70),Z3469,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u20 Z1399 20),Z4832,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2067,Z5444,Z2067,Z2067⟩,(R u119 Z2829 119)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3760,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1554,(R Z4998 u76 76),Z1554,Z1554⟩,⟨Z2267,Z5578,Z2267,Z2267⟩,Z3015⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,Z5166,Z1654,Z1654⟩,⟨Z2455,Z5727,Z2455,Z2455⟩,Z3171⟩⟩,⟨⟨⟨Z303,Z3311,Z303,Z303⟩,⟨(R u20 Z1201 20),(R Z4745 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1976 u70 70),Z5341,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u49 Z2688 49),Z5835,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3560,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1475,Z4859,Z1475,Z1475⟩,⟨(R u109 Z2121 109),Z5462,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2865 u55 55)⟩,⟨⟨Z758,Z3817,Z758,Z758⟩,⟨Z1570,(R (R Z5037 u76 76) u106 106),Z1570,Z1570⟩,⟨(R u109 Z2314 109),Z5638,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3035⟩,⟨⟨(R u84 Z1010 84),Z4374,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1750,Z5206,Z1750,Z1750⟩,⟨Z2477,Z5746,Z2477,Z2477⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u119 Z3254 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u17 17),Z4534,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u35 Z1819 35),Z5259,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2508 113),(R Z5773 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z333,Z3375,Z333,Z333⟩,⟨(R u25 (R u10 Z1291 10) 25),Z4775,(R u25 (R u10 Z1291 10) 25),(R u25 (R u10 Z1291 10) 25)⟩,⟨Z2039,(R Z5383 u106 106),Z2039,Z2039⟩,⟨Z2758,Z5866,Z2758,Z2758⟩⟩,⟨⟨(R Z561 u76 76),Z3637,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1525,(R Z4885 u106 106),Z1525,Z1525⟩,⟨Z2222,Z5505,Z2222,Z2222⟩,Z2946⟩,⟨⟨Z790,Z3863,Z790,Z790⟩,⟨Z1600,Z5093,Z1600,Z1600⟩,⟨(R u109 Z2359 109),Z5668,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3079⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3276,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1109,Z4588,Z1109,Z1109⟩,⟨(R Z1868 u99 99),Z5282,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2551 113),(R Z5798 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u6 Z355 6),Z3418,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨Z1360,Z4804,Z1360,Z1360⟩,⟨Z2055,Z5410,Z2055,Z2055⟩,⟨Z2786,Z5888,Z2786,Z2786⟩⟩,⟨⟨(R u109 Z663 109),Z3707,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1541,(R Z4915 u76 76),Z1541,Z1541⟩,⟨Z2251,Z5540,Z2251,Z2251⟩,(R Z2993 u106 106)⟩,⟨⟨Z813,(R Z4074 u76 76),Z813,Z813⟩,⟨Z1633,Z5142,Z1633,Z1633⟩,⟨(R u109 Z2412 109),Z5712,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3104⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3297,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u119 Z1168 119),Z4694,(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨(R u6 Z1943 6),Z5307,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u20 Z2647 20),Z5823,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z405 u70 70),Z3473,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u84 Z1422 84),Z4841,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2071,Z5448,Z2071,Z2071⟩,(R u119 Z2833 119)⟩,⟨⟨Z724,Z3764,Z724,Z724⟩,⟨Z1558,(R Z5008 u76 76),Z1558,Z1558⟩,⟨Z2276,Z5595,Z2276,Z2276⟩,Z3022⟩,⟨⟨(R u84 Z922 84),Z4294,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1658,(R Z5172 u106 106),Z1658,Z1658⟩,⟨Z2459,Z5731,Z2459,Z2459⟩,Z3185⟩⟩,⟨⟨⟨Z309,Z3315,Z309,Z309⟩,⟨(R u84 Z1215 84),Z4752,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2001 u55 55),Z5359,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2714 113),(R Z5839 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z522,Z3602,Z522,Z522⟩,⟨Z1482,Z4868,Z1482,Z1482⟩,⟨Z2150,Z5477,Z2150,Z2150⟩,(R u119 Z2869 119)⟩,⟨⟨Z767,Z3830,Z767,Z767⟩,⟨Z1574,(R Z5044 u76 76),Z1574,Z1574⟩,⟨(R u109 Z2318 109),Z5644,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3044⟩,⟨⟨(R u84 Z1014 84),Z4446,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1761,Z5218,Z1761,Z1761⟩,⟨Z2481,Z5750,Z2481,Z2481⟩,Z3208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529709 ok529709)
