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
private def s529136 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 70927023792191) (lf 90119) (lf 90119)) (node (lf 1908921) (lf 79170474541072) (lf 1908921) (lf 1908921)) (node (lf 918844288368394372) (lf 9371846805035894243374) (lf 918844288368394372) (lf 918844288368394372)) (lf 123709890961569)) (node (node (lf 43433863553039) (lf 9482770504547611443392) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 7896134284241535614992) (lf 16174686353) (lf 16174686353)) (node (lf 647183) (lf 8855301948771138011194) (lf 647183) (lf 647183)) (lf 15906726091)) (node (node (lf 10256777031044749778950) (lf 3277107) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105015911211163) (lf 1144052852273938456) (lf 105015911211163) (lf 105015911211163)) (node (lf 1089988771729391762) (lf 8855446073854818779212) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9445818463007429755056)) (node (node (lf 8191210140627843104918) (lf 3244397) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405471) (lf 8855301933377975222302) (lf 106115691405471) (lf 106115691405471)) (lf 778333) (lf 2039929))) (node (node (node (lf 13221798021) (lf 1148555360443547838) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 7379409277394614468624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973352521) (lf 9298239972726016966702) (lf 5973352521) (lf 5973352521)) (lf 194621209395300)) (node (node (lf 96217938911371) (lf 3260685) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852236853) (lf 9372062961325334003728) (lf 7852236853) (lf 7852236853)) (node (lf 62128917192783) (lf 927847081992372288) (lf 62128917192783) (lf 62128917192783)) (lf 110016824881924623630434348)) (node (node (lf 2214797335) (lf 3440961) (lf 2214797335) (lf 2214797335)) (node (lf 106115557187757) (lf 6862999529118679597084) (lf 106115557187757) (lf 106115557187757)) (node (lf 103367511432038939215151126) (lf 9371909873022863589454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727597867061)) (node (node (lf 53328528744465) (lf 3277173) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371810785588751548574) (lf 6862972516317008347180) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 2056347) (lf 136905775325369))) (node (node (node (lf 13490004103) (lf 70926889394241) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 9298059832039456702516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315693637)) (node (node (lf 3288604689) (lf 3293461) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 95663149137944) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901350691461298487312) (lf 9372026958916594040896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8523751531)) (node (node (lf 761885) (lf 3178833) (lf 761885) (lf 761885)) (node (lf 139100905906333) (lf 7600959364060951412764) (lf 139100905906333) (lf 139100905906333)) (node (lf 48934106603593) (lf 8855446079352376918102) (lf 48934106603593) (lf 48934106603593)) (lf 1135041812513980596)) (node (node (lf 1008911880453079196) (lf 3539325) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744829) (lf 9150449846254446313516) (lf 141300197744829) (lf 141300197744829)) (lf 6510338127) (lf 17114816755))) (node (node (node (lf 3020136459) (lf 141304358904001) (lf 3020136459) (lf 3020136459)) (node (lf 855780147877691534) (lf 7379562399781945344016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 9371846809433940754486) (lf 130305886871749) (lf 130305886871749)) (lf 8121098345)) (node (node (lf 115459056910483) (lf 3293473) (lf 115459056910483) (lf 115459056910483)) (node (lf 16711688377) (lf 963882476215304216) (lf 16711688377) (lf 16711688377)) (node (lf 123709085556881) (lf 1008916274136907848) (lf 123709085556881) (lf 123709085556881)) (lf 7584194641)) (node (node (lf 86441664369572064459407374) (lf 3391835) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148527) (lf 7527046288075924013086) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426767385) (lf 1556542) (lf 66526426767385) (lf 66526426767385)) (lf 140204444672215)) (node (node (lf 8486322024707295297670) (lf 878307492130979886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602263833815416992) (lf 7527091332868290822190) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70925010280529) (lf 141304224719085)))) (node (node (node (node (lf 1204357) (lf 141304358985975) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 6420169578360718196752) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839118409) (lf 927837186387722286) (lf 5839118409) (lf 5839118409)) (lf 123709622460577)) (node (node (lf 81605370651179753903570950) (lf 3195139) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7718002741) (lf 9298086833846011674640) (lf 7718002741) (lf 7718002741)) (node (lf 114363102478478) (lf 8855355991966666555450) (lf 114363102478478) (lf 114363102478478)) (lf 1126029664986939562)) (node (node (lf 118208171532435) (lf 3195197) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126003273486385306) (lf 9371657643955939688476) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 64327403610181) (lf 9298239989218691383372) (lf 64327403610181) (lf 64327403610181)) (lf 974963)) (node (node (lf 1318945) (lf 3162479) (lf 1318945) (lf 1318945)) (node (lf 140200686117047) (lf 7600959365160463040542) (lf 140200686117047) (lf 140200686117047)) (lf 1810635) (lf 70926621122649))) (node (node (node (lf 1543626759) (lf 70927023841377) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723179) (lf 6420241635954756255760) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013061) (lf 7600878312461798129716) (lf 119311039013061) (lf 119311039013061)) (lf 1925351)) (node (node (lf 113810124955783) (lf 3211535) (lf 113810124955783) (lf 113810124955783)) (node (lf 134153036562613) (lf 927827290380009496) (lf 134153036562613) (lf 134153036562613)) (node (lf 62127843418185) (lf 9150512907644345892928) (lf 62127843418185) (lf 62127843418185)) (lf 139104127639757)) (node (node (lf 84628054252200188107210760) (lf 3195205) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399665309) (lf 8264952078723155656732) (lf 103916399665309) (lf 103916399665309)) (node (lf 122610110881943) (lf 9150666037728258162766) (lf 122610110881943) (lf 122610110881943)) (lf 68727329169461)) (node (node (lf 87046201075363972919820312) (lf 3228023) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1581121) (lf 7084360466799689891884) (lf 1581121) (lf 1581121)) (lf 6510321741) (lf 136905641107641))) (node (node (node (lf 1138699) (lf 70926084087873) (lf 1138699) (lf 1138699)) (node (lf 4228243471) (lf 9371729694952907980816) (lf 4228243471) (lf 4228243471)) (node (lf 15772278987) (lf 1080962874132299828) (lf 15772278987) (lf 15772278987)) (lf 15906709733)) (node (node (lf 114908697059465) (lf 3227927) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 927840484519739416) (lf 135801968320663) (lf 135801968320663)) (node (lf 132505178595533) (lf 7896125307828606435400) (lf 132505178595533) (lf 132505178595533)) (lf 7583948847)) (node (node (lf 120957017759898) (lf 3293521) (lf 120957017759898) (lf 120957017759898)) (node (lf 9298023808193998979228) (lf 9298077833243826683932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287348761) (lf 9298240000213807661152) (lf 53332287348761) (lf 53332287348761)) (lf 69827109511255)) (node (node (lf 1351843) (lf 3277185) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 8855355984270085161004) (lf 141300197744817) (lf 141300197744817)) (lf 8523604055) (lf 2072701))) (node (node (node (lf 5167620113) (lf 141304224751809) (lf 5167620113) (lf 5167620113)) (node (lf 4362477585) (lf 7896071233846752313360) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 8855364996966898057270) (lf 130306960629957) (lf 130306960629957)) (lf 15638257865)) (node (node (lf 151738242007064) (lf 3424553) (lf 151738242007064) (lf 151738242007064)) (node (lf 34638710399019) (lf 1008919572671741976) (lf 34638710399019) (lf 34638710399019)) (node (lf 132505178546321) (lf 9150593976835685220424) (lf 132505178546321) (lf 132505178546321)) (lf 8657969201)) (node (node (lf 88521357582479) (lf 3440993) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705583) (lf 783713202218582046) (lf 69823216705583) (lf 69823216705583)) (node (lf 103972048106303450790821912) (lf 1933420) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 140204310421719)) (node (node (lf 1450151) (lf 1008916280780783688) (lf 1450151) (lf 1450151)) (node (lf 1613893) (lf 7084387489496965791790) (lf 1613893) (lf 1613893)) (lf 106390194929471084095537232) (lf 139104664527069)))) (node (node (node (node (lf 1597575) (lf 141304358756543) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318601226) (lf 7526974222785304559632) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 179226167328840) (lf 9150512897748741242926) (lf 179226167328840) (lf 179226167328840)) (lf 8302034753247350751392)) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 168232929935412) (lf 8855401004873196158992) (lf 168232929935412) (lf 168232929935412)) (node (lf 1712209) (lf 9372026955618059157562) (lf 1712209) (lf 1712209)) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 3326269) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738221912093) (lf 7600833263271384809500) (lf 35738221912093) (lf 35738221912093)) (node (lf 102762974726248130400632900) (lf 963883575726997582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332147)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911309487) (lf 7896134291938117009438) (lf 105015911309487) (lf 105015911309487)) (lf 1827019) (lf 113643749955257345633878072))) (node (node (node (lf 9597689991) (lf 70927023808577) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 8855211853688846254096) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 9150404814656219037748) (lf 119310502109321) (lf 119310502109321)) (lf 1925315)) (node (node (lf 7600842263877932630150) (lf 3326223) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1134992876326060056) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 1080969471202066496) (lf 62127843418129) (lf 62127843418129)) (lf 132507057627309)) (node (node (lf 12550660251) (lf 3342661) (lf 12550660251) (lf 12550660251)) (node (lf 106115557138605) (lf 7084387479601361141788) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108007568621101266) (lf 9372062995410194464846) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 112434528969722038816768052)) (node (node (lf 123705863954589) (lf 3342711) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862583841) (lf 8855274919476792344620) (lf 70922862583841) (lf 70922862583841)) (lf 15101305037) (lf 9187586568371679461560))) (node (node (node (lf 2885804043) (lf 116061638510497148122693696) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 9371756716550672252944) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996997) (lf 9150593965840568942644) (lf 5167996997) (lf 5167996997)) (lf 15906676933)) (node (node (lf 114910844690577) (lf 3424537) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825655833) (lf 1144014369366392856) (lf 3825655833) (lf 3825655833)) (node (lf 114912858284177) (lf 9371864833728054919240) (lf 114912858284177) (lf 114912858284177)) (lf 1648386740367212622)) (node (node (lf 1302559) (lf 3408215) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 9298086840443081441308) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287332425) (lf 9298276037806919712880) (lf 53332287332425) (lf 53332287332425)) (lf 13798732086666477846614)) (node (node (lf 12148121765) (lf 98966985670680) (lf 12148121765) (lf 12148121765)) (node (lf 141300197728417) (lf 8855446056262632734764) (lf 141300197728417) (lf 141300197728417)) (lf 15101321375) (lf 68727329366077))) (node (node (node (lf 1207006483456327690) (lf 141303956250849) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 12953460911) (lf 9371810759746200797200) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472097464516) (lf 8855446061760190873654) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175145161)) (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (node (lf 8254906427) (lf 131948912214040) (lf 8254906427) (lf 8254906427)) (node (lf 8855378520966094717072) (lf 9372026963314640552008) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141303419347153)) (node (node (lf 122606352326799) (lf 3195235) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672799) (lf 9150368773764572102686) (lf 69823216672799) (lf 69823216672799)) (lf 136904298930391) (lf 140204310192311)) (node (node (lf 1450149) (lf 1080977173353726030) (lf 1450149) (lf 1450149)) (node (lf 55531042086981) (lf 9371783754641110941742) (lf 55531042086981) (lf 55531042086981)) (lf 106390194929469984315408416) (lf 9445872513900345131228)))) (node (node (node (node (lf 1335443) (lf 1153061709118619838) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 9150287701274697891856) (lf 129205167055019) (lf 129205167055019)) (node (lf 179226167328774) (lf 1144009971320127534) (lf 179226167328774) (lf 179226167328774)) (lf 9445746396616225063072)) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 499765) (lf 9371954874934276915216) (lf 499765) (lf 499765)) (node (lf 44535523155985) (lf 8265042170506912530496) (lf 44535523155985) (lf 44535523155985)) (lf 68726792233005)) (node (node (lf 963870386419851410) (lf 3277119) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95509714830349899919687708) (lf 6862972507520915324956) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 65426915254295) (lf 8265105228598277226574) (lf 65426915254295) (lf 65426915254295)) (lf 2007157)) (node (node (lf 18143888220177) (lf 3482023) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551833759) (lf 8855401012569777553438) (lf 140200551833759) (lf 140200551833759)) (lf 2056403) (lf 136905775554745))) (node (node (node (lf 1677860873) (lf 70926889590881) (lf 1677860873) (lf 1677860873)) (node (lf 130304812916909) (lf 7084333429808762830864) (lf 130304812916909) (lf 130304812916909)) (node (lf 972891882211803272) (lf 8264979113515059462196) (lf 972891882211803272) (lf 972891882211803272)) (lf 8929278100447367282850)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 7986470967) (lf 864785690750451736) (lf 7986470967) (lf 7986470967)) (node (lf 62128917192721) (lf 9150593972437638709312) (lf 62128917192721) (lf 62128917192721)) (lf 8855504637150434525356)) (node (node (lf 270365) (lf 3260743) (lf 270365) (lf 270365)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108007568621101206) (lf 1144031961552699476) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1135043461982863588)) (node (node (lf 123708011454621) (lf 3187075) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288176160) (lf 864785692092792876) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14832738461) (lf 17114833147))) (node (node (node (lf 11476885643) (lf 141304359002337) (lf 11476885643) (lf 11476885643)) (node (lf 855780697969082534) (lf 9371765723749927010320) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 6241755205) (lf 7379535399074901999670) (lf 6241755205) (lf 6241755205)) (lf 15369543845)) (node (node (lf 936845490254913678) (lf 3178785) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12953526455) (lf 927851479636181016) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556937) (lf 8855365006862502707272) (lf 123709085556937) (lf 123709085556937)) (lf 1648386740366983214)) (node (node (lf 34636696838159) (lf 3277145) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823350956087) (lf 9298167905236374257692) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865689) (lf 1228822) (lf 66526426865689) (lf 66526426865689)) (lf 13798732086116386258998)) (node (node (lf 12282355879) (lf 864785697394393132) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 9298239971626505338924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17114587343) (lf 141304224768189))) (node (node (node (lf 1171471) (lf 9482770506747171700960) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 7600977371862391160848) (lf 11879686289) (lf 11879686289)) (node (lf 5436465167) (lf 9372026953419035902006) (lf 5436465167) (lf 5436465167)) (lf 893035)) (node (node (lf 47832447000599) (lf 3326257) (lf 47832447000599) (lf 47832447000599)) (node (lf 105016045559963) (lf 1080987063388209176) (lf 105016045559963) (lf 105016045559963)) (node (lf 5839167571) (lf 9150512914241415659596) (lf 5839167571) (lf 5839167571)) (lf 1153054011597586608)) (node (node (lf 122606218043535) (lf 3342691) (lf 122606218043535) (lf 122606218043535)) (node (lf 96114251527134608856891422) (lf 810734799982854174) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 136354476007638) (lf 9372063017957968232630)) (node (node (lf 1515697) (lf 1080987066810892384) (lf 1515697) (lf 1515697)) (node (lf 1459221260487196741) (lf 9150449847353957941294) (lf 1459221260487196741) (lf 1459221260487196741)) (lf 141302345490641) (lf 9335178535360133824700))))) (node (node (node (node (node (lf 17314168838) (lf 8658083935) (lf 17314168838) (lf 17314168838)) (node (lf 1908873) (lf 963849490866044944) (lf 1908873) (lf 1908873)) (node (lf 8412634141899923931268) (lf 7600977388355065577518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 141302345474257)) (node (node (lf 43432789794827) (lf 9482761497348356702400) (lf 43432789794827) (lf 43432789794827)) (node (lf 8855301943827497320592) (lf 8265069165716397735952) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912858300559) (lf 9298023806540972556346) (lf 114912858300559) (lf 114912858300559)) (lf 15906726059)) (node (node (lf 10256777044239291973655) (lf 3309875) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 138001528610987) (lf 6420178592157042720796) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385299) (lf 9298167931624653324364) (lf 5973385299) (lf 5973385299)) (lf 1990771)) (node (node (lf 8191210140627843104910) (lf 3260781) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117051) (lf 9298023791147809767454) (lf 140200686117051) (lf 140200686117051)) (lf 778267) (lf 70926621139061))) (node (node (node (lf 107763146489989) (lf 2105473) (lf 107763146489989) (lf 107763146489989)) (node (lf 8633913991695749628042) (lf 7526983229984559317008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436416009) (lf 9372026949020989390894) (lf 5436416009) (lf 5436416009)) (lf 1892581)) (node (node (lf 113810124955787) (lf 3293453) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859493557) (lf 9372080975723843518480) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412305) (lf 7896134310629814681664) (lf 53331750412305) (lf 53331750412305)) (lf 110016824868412175078228012)) (node (node (lf 5972893719) (lf 3522881) (lf 5972893719) (lf 5972893719)) (node (lf 106115557187741) (lf 7084360458003596869660) (lf 106115557187741) (lf 106115557187741)) (node (lf 135804250415315) (lf 8855446074954330406990) (lf 135804250415315) (lf 135804250415315)) (lf 66528306045013)) (node (node (lf 53330676293657) (lf 3342709) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588751483038) (lf 7084333445201925619756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9224371956932425629850) (lf 141303956283625))) (node (node (node (lf 9731907717) (lf 70926621089889) (lf 9731907717) (lf 9731907717)) (node (lf 34637770743823) (lf 8855220860888101011472) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893214411) (lf 9371846808334429126708) (lf 13893214411) (lf 13893214411)) (lf 7315693605)) (node (node (lf 5436088337) (lf 3326229) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 1080959575597105176) (lf 135802102669463) (lf 135802102669463)) (node (lf 101553901350691461298454544) (lf 9372062987713613070400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584178255)) (node (node (lf 103914654638235) (lf 3211601) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697964) (lf 9298059818845317169180) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66526426882133) (lf 9298239994716249522262) (lf 66526426882133) (lf 66526426882133)) (lf 1135043461982748852)) (node (node (lf 8265006124671624773776) (lf 3383707) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691389089) (lf 9298023798844391161900) (lf 106115691389089) (lf 106115691389089)) (lf 8523620447) (lf 17114816747))) (node (node (node (lf 5167620107) (lf 141304358772929) (lf 5167620107) (lf 5167620107)) (node (lf 1450033) (lf 7527136352371890192400) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 8855355989767643299894) (lf 121510062301381) (lf 121510062301381)) (lf 7584161865)) (node (node (lf 5704491033) (lf 3326241) (lf 5704491033) (lf 5704491033)) (node (lf 1116998273120780468) (lf 1080976068271767576) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 132505178579089) (lf 1117002666804412488) (lf 132505178579089) (lf 132505178579089)) (lf 7584194609)) (node (node (lf 88521357615255) (lf 3539291) (lf 88521357615255) (lf 88521357615255)) (node (lf 34638576148511) (lf 6862972508620426952734) (lf 34638576148511) (lf 34638576148511)) (node (lf 103972048137830297584173128) (lf 1605700) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 140204444672183)) (node (node (lf 466993) (lf 1144009973803499566) (lf 466993) (lf 466993)) (node (lf 1614019) (lf 7600878309163263246382) (lf 1614019) (lf 1614019)) (lf 53332287299617) (lf 141304224719069)))) (node (node (node (node (lf 1335429) (lf 141304358985919) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318609451) (lf 6862891436130552741904) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5302198279) (lf 7896134300734210031662) (lf 5302198279) (lf 5302198279)) (lf 141302345441441)) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 168229171806260) (lf 963849490866536464) (lf 168229171806260) (lf 168229171806260)) (node (lf 999913480378728590) (lf 9371873833230728282170) (lf 999913480378728590) (lf 999913480378728590)) (lf 1941613)) (node (node (lf 118209782145171) (lf 3244349) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372998013082) (lf 6641602571436743295004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385285) (lf 9372026965513663807564) (lf 5973385285) (lf 5973385285)) (lf 1007731)) (node (node (lf 18144022470681) (lf 3211631) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691307167) (lf 900806792530427934) (lf 106115691307167) (lf 106115691307167)) (lf 2056413) (lf 113643749955258445950943320))) (node (node (node (lf 122887) (lf 70927023841345) (lf 122887) (lf 122887)) (node (lf 7315234859) (lf 7084324422609508073488) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035269) (lf 819754093865517108) (lf 128107132035269) (lf 128107132035269)) (lf 1990887)) (node (node (lf 113811198828687) (lf 3244303) (lf 113811198828687) (lf 113811198828687)) (node (lf 134152768102564) (lf 963856087935844376) (lf 134152768102564) (lf 134152768102564)) (node (lf 44535388905489) (lf 9298086860234290741312) (lf 44535388905489) (lf 44535388905489)) (lf 132507057823949)) (node (node (lf 10671595675) (lf 3227973) (lf 10671595675) (lf 10671595675)) (node (lf 139100906021045) (lf 8855247889082935050268) (lf 139100906021045) (lf 139100906021045)) (node (lf 135804250415255) (lf 9298239990318203011150) (lf 135804250415255) (lf 135804250415255)) (lf 112434676557187077582389332)) (node (node (lf 87046201075363972919820304) (lf 3252619) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356260897) (lf 7084369473998944649260) (lf 35738356260897) (lf 35738356260897)) (lf 8389402717) (lf 141303956185305))) (node (node (node (lf 122891) (lf 116061638510497148659695712) (lf 122891) (lf 122891)) (node (lf 97318524510351) (lf 7600869285471334072336) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197963) (lf 1144013269855010868) (lf 13893197963) (lf 13893197963)) (lf 16443580645)) (node (node (lf 97317584773263) (lf 3277079) (lf 97317584773263) (lf 97317584773263)) (node (lf 855785096552431766) (lf 1008905279020367896) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 114912858316945) (lf 8265060189303468556360) (lf 114912858316945) (lf 114912858316945)) (lf 8523702351)) (node (node (lf 990895282853224602) (lf 3342675) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564735) (lf 9371864809538799108124) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 9372026976508780085344) (lf 66526426882121) (lf 66526426882121)) (lf 69827109511223)) (node (node (lf 1368227) (lf 3309953) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 9371864818334892130348) (lf 141300197744801) (lf 141300197744801)) (lf 15101321431) (lf 70926889558125))) (node (node (node (lf 5167751185) (lf 141304224686305) (lf 5167751185) (lf 5167751185)) (node (lf 7583703057) (lf 8265006115321614434320) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769924) (lf 9371873831031705026614) (lf 990906280989769924) (lf 990906280989769924)) (lf 16175145189)) (node (node (lf 1243039680132513816) (lf 3522857) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 4094124075) (lf 1080977167783411736) (lf 4094124075) (lf 4094124075)) (node (lf 132506252353681) (lf 9298167929425630068808) (lf 132506252353681) (lf 132506252353681)) (lf 70926084186193)) (node (node (lf 105014166282391) (lf 3473761) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705567) (lf 7895990176750040891422) (lf 69823216705567) (lf 69823216705567)) (node (lf 103972048137830297584074776) (lf 1998964) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 140204310421687)) (node (node (lf 1515687) (lf 1144024269602144328) (lf 1515687) (lf 1515687)) (node (lf 46734412161093) (lf 8264979110216524578862) (lf 46734412161093) (lf 46734412161093)) (lf 106389051217826615441096736) (lf 139104664527037)))) (node (node (node (node (lf 1204363) (lf 140204578889919) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 7600761199080276983824) (lf 102816082665643) (lf 102816082665643)) (node (lf 1468220762757857286) (lf 9298086850338686091310) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 9445746397716005191840)) (node (node (lf 87420906365067) (lf 3293443) (lf 87420906365067) (lf 87420906365067)) (node (lf 168232929935414) (lf 8855446040869469945872) (lf 168232929935414) (lf 168232929935414)) (node (lf 44535523156041) (lf 9372080998813587701818) (lf 44535523156041) (lf 44535523156041)) (lf 62129722466349)) (node (node (lf 118209782145159) (lf 3162431) (lf 118209782145159) (lf 118209782145159)) (node (lf 68723839311917) (lf 774704903452196892) (lf 68723839311917) (lf 68723839311917)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (lf 16443662547)) (node (node (lf 35736342749201) (lf 3309935) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200551866527) (lf 8265069173412979130398) (lf 140200551866527) (lf 140200551866527)) (lf 2056415) (lf 141303956300021))) (node (node (node (lf 10134610055) (lf 70927023743073) (lf 10134610055) (lf 10134610055)) (node (lf 103915460059301) (lf 9371720687753653223440) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668971721) (lf 7379535397975390371892) (lf 128107668971721) (lf 128107668971721)) (lf 1925283)) (node (node (lf 7600842271574581174410) (lf 3440913) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4228325431) (lf 1144000075715018776) (lf 4228325431) (lf 4228325431)) (node (lf 62128917192777) (lf 1144019866924777536) (lf 62128917192777) (lf 62128917192777)) (lf 139104127393965)) (node (node (lf 6862900449933387776138) (lf 3162439) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 7379562406379015110684) (lf 106115557138589) (lf 106115557138589)) (node (lf 999917878962176150) (lf 9372081009808703979598) (lf 999917878962176150) (lf 999917878962176150)) (lf 112434676543674628493180980)) (node (node (lf 123705863954577) (lf 3375481) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862567457) (lf 7379562415175108132908) (lf 70922862567457) (lf 70922862567457)) (lf 16980386013) (lf 9445854497302006923448))) (node (node (node (lf 10403045515) (lf 116061638510494949099438144) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 7600878292670588829712) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162629) (lf 9371954894725486215220) (lf 59928820162629) (lf 59928820162629)) (lf 15906676901)) (node (node (lf 792721505079378056) (lf 3522841) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4362543129) (lf 1008911876090232856) (lf 4362543129) (lf 4362543129)) (node (lf 132506252353743) (lf 927851480038883400) (lf 132506252353743) (lf 132506252353743)) (lf 1648386740367212590)) (node (node (lf 18144022421519) (lf 3178841) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823350956091) (lf 963856087936303132) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769429) (lf 9372063014101892137072) (lf 66526963769429) (lf 66526963769429)) (lf 13798732086666477846582)) (node (node (lf 11611185285) (lf 102265520603160) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695649) (lf 9150593961442522431532) (lf 141300197695649) (lf 141300197695649)) (lf 14967038159) (lf 114852675792889672658419804))) (node (node (node (lf 1207006484530069514) (lf 141303956250817) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 11879702673) (lf 7600959357463881646096) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815684) (lf 9298167919530025418806) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16712016073)) (node (node (lf 30238650343447) (lf 3260715) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959775259) (lf 1008923970718318616) (lf 3959775259) (lf 3959775259)) (node (lf 8855446076609906966672) (lf 9372062992111659581512) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419347121)) (node (node (lf 87421577519247) (lf 3228003) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216607263) (lf 9297942726354516951070) (lf 69823216607263) (lf 69823216607263)) (lf 136903762043081) (lf 135805189939383)) (node (node (lf 1515685) (lf 1144027568137027662) (lf 1515685) (lf 1515685)) (node (lf 1459212463857270853) (lf 7600923345159537033262) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 123710025179345) (lf 9445872513900345131196)))) (node (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 9297861653864642740240) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (lf 876645)) (node (node (lf 113809185431687) (lf 3178765) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852236853) (lf 9298239956233342550032) (lf 7852236853) (lf 7852236853)) (node (lf 53331750412361) (lf 9371846814931498893376) (lf 53331750412361) (lf 53331750412361)) (lf 110016824881924623630630988)) (node (node (lf 963870385950048390) (lf 3326271) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899919622172) (lf 7084333436405832597532) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7986667603) (lf 8855401038958056620110) (lf 7986667603) (lf 7986667603)) (lf 66528306159701)) (node (node (lf 53328528777241) (lf 3178869) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551768223) (lf 9298239963929923944478) (lf 140200551768223) (lf 140200551768223)) (lf 1728667) (lf 141303956299993))) (node (node (node (lf 4899086345) (lf 70926889590849) (lf 4899086345) (lf 4899086345)) (node (lf 130304812884133) (lf 7527055287578597376016) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 7600923348458071916596) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1876069)) (node (node (lf 2214731791) (lf 3195157) (lf 2214731791) (lf 2214731791)) (node (lf 7986405399) (lf 900815587817930776) (lf 7986405399) (lf 7986405399)) (node (lf 101553901350691461298487368) (lf 9371954901322555981888) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 9298240007368015970476)) (node (node (lf 4093911069) (lf 3293511) (lf 4093911069) (lf 4093911069)) (node (lf 103915996946589) (lf 8855301932278463594524) (lf 103915996946589) (lf 103915996946589)) (node (lf 1108007568553951382) (lf 1080987063388209236) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298276040563618513076)) (node (node (lf 123708011454609) (lf 3219847) (lf 123708011454609) (lf 123708011454609)) (node (lf 96718788228421268019740704) (lf 7896071249239915102252) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16980353181) (lf 16980599027))) (node (node (node (lf 13624500363) (lf 141304358969585) (lf 13624500363) (lf 13624500363)) (node (lf 792729753094504590) (lf 7084387473004291375120) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7315497029) (lf 9371783759039157452854) (lf 7315497029) (lf 7315497029)) (lf 16577798375)) (node (node (lf 936845490254913672) (lf 3211553) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16711622839) (lf 1008916274136809496) (lf 16711622839) (lf 16711622839)) (node (lf 132505178579145) (lf 9150512912042392404040) (lf 132505178579145) (lf 132505178579145)) (lf 1648386739964330030)) (node (node (lf 86440483642843358226989070) (lf 3293529) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 35738356146207) (lf 9372026939125384740892) (lf 35738356146207) (lf 35738356146207)) (node (lf 66526963769417) (lf 1310752) (lf 66526963769417) (lf 66526963769417)) (lf 140204444672243)) (node (node (lf 11745419399) (lf 878307491996762156) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545760) (lf 9372026947921477763116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 14966972575) (lf 139105067245805))) (node (node (node (lf 25839664226315) (lf 9482770506747171700928) (lf 25839664226315) (lf 25839664226315)) (node (lf 16174686381) (lf 8265060158517142978576) (lf 16174686381) (lf 16174686381)) (node (lf 5436465167) (lf 9372080996614564446262) (lf 5436465167) (lf 5436465167)) (lf 7315742763)) (node (node (lf 47832447049751) (lf 3162419) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528627387) (lf 1135039055815114776) (lf 138001528627387) (lf 138001528627387)) (node (lf 1522279351986061395) (lf 963882476215369804) (lf 1522279351986061395) (lf 1522279351986061395)) (lf 1085497268139327664)) (node (node (lf 122608365592719) (lf 3539301) (lf 122608365592719) (lf 122608365592719)) (node (lf 96114251527134608856825886) (lf 7084387480700872769566) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136354006221000) (lf 9150697582724241866934)) (node (node (lf 1450121) (lf 702640708586242064) (lf 1450121) (lf 1450121)) (node (lf 125907840344261) (lf 9298023799943902789678) (lf 125907840344261) (lf 125907840344261)) (lf 123710025113761) (lf 9445872510601273245884))))) (node (node (node (node (node (lf 1106053) (lf 8658083903) (lf 1106053) (lf 1106053)) (node (lf 8560118009300832780424) (lf 1008885487810838544) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1026930679425286276) (lf 7896125293534955274286) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 123709890896033)) (node (node (lf 43433863667727) (lf 3162371) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959873589) (lf 8855364976076177129488) (lf 3959873589) (lf 3959873589)) (node (lf 122609573945487) (lf 9371810782835944980538) (lf 122609573945487) (lf 122609573945487)) (lf 16846250155)) (node (node (lf 10256777044238889312262) (lf 3326259) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1126004373065261210) (lf 7084261378811794538524) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5704933445) (lf 9371954907919625748556) (lf 5704933445) (lf 5704933445)) (lf 7986913395)) (node (node (lf 8191210140627843072142) (lf 3309933) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691372719) (lf 9371810767442782191646) (lf 106115691372719) (lf 106115691372719)) (lf 104576584825608356753915930) (lf 66528440393817))) (node (node (node (lf 1105927) (lf 70927023841401) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 7600770206279531741200) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 9372062977818008420398) (lf 48933703852101) (lf 48933703852101)) (lf 1925349)) (node (node (lf 113811198697611) (lf 3326221) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702859460773) (lf 810733698323546136) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843434513) (lf 8265069192104676802624) (lf 62127843434513) (lf 62127843434513)) (lf 110016824881924623227781164)) (node (node (lf 48930482233367) (lf 3547567) (lf 48930482233367) (lf 48930482233367)) (node (lf 139101174472891) (lf 7527082315773431414812) (lf 139101174472891) (lf 139101174472891)) (node (lf 119311441748119) (lf 9150593980134220103758) (lf 119311441748119) (lf 119311441748119)) (lf 66528305913909)) (node (node (lf 87045020344130017658339344) (lf 3162487) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371810785588483047582) (lf 8855220876281263800364) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1810525) (lf 141303956283609))) (node (node (node (lf 13490004101) (lf 70926621089857) (lf 13490004101) (lf 13490004101)) (node (lf 4228243499) (lf 9150368766067990708240) (lf 4228243499) (lf 4228243499)) (node (lf 15772262603) (lf 8265069185507607035956) (lf 15772262603) (lf 15772262603)) (lf 7852564549)) (node (node (lf 82209907429036952849072136) (lf 3162391) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 1144009971319816216) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858317001) (lf 9372081002112122585152) (lf 114912858317001) (lf 114912858317001)) (lf 8523751503)) (node (node (lf 121508719763613) (lf 3244369) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697948) (lf 9371846795140289593372) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 48934106603545) (lf 9372026971011221946454) (lf 48934106603545) (lf 48934106603545)) (lf 2023543)) (node (node (lf 1008911880453079184) (lf 3178881) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197744825) (lf 9371810775139363586092) (lf 141300197744825) (lf 141300197744825)) (lf 6510338079) (lf 17114816699))) (node (node (node (lf 5167751179) (lf 141304224751857) (lf 5167751179) (lf 5167751179)) (node (lf 3288719377) (lf 7600923328666862616592) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 927841584434233398) (lf 130306155323589) (lf 130306155323589)) (lf 8121032777)) (node (node (lf 5704687641) (lf 3178789) (lf 5704687641) (lf 5704687641)) (node (lf 1531963) (lf 113255335444504) (lf 1531963) (lf 1531963)) (node (lf 132506252353737) (lf 1144024264971288648) (lf 132506252353737) (lf 132506252353737)) (lf 8657969257)) (node (node (lf 88521357615247) (lf 3318163) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 7084333437505344225310) (lf 69823216705591) (lf 69823216705591)) (node (lf 103971162662587912732344344) (lf 1704016) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905775440055)) (node (node (lf 860209) (lf 1144021520621748288) (lf 860209) (lf 860209)) (node (lf 1663171) (lf 819750795330633774) (lf 1663171) (lf 1663171)) (lf 70925010280481) (lf 141304224719037)))) (node (node (node (node (lf 1138823) (lf 141304358953183) (lf 1138823) (lf 1138823)) (node (lf 10994736874783114616842) (lf 7084252365015470014480) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839069191) (lf 8265069182209072152622) (lf 5839069191) (lf 5839069191)) (lf 141302345375905)) (node (node (lf 81605370723245044590043146) (lf 3227907) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1378164162030911540) (lf 1080943082922999824) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 122059751022734) (lf 9150593969139103825978) (lf 122059751022734) (lf 122059751022734)) (lf 62129722662989)) (node (node (lf 100615985488007) (lf 3277117) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 7084324429206577840156) (lf 1548349) (lf 1548349)) (node (lf 7852466261) (lf 9372062994310682837068) (lf 7852466261) (lf 7852466261)) (lf 942163)) (node (node (lf 18144022437905) (lf 3244399) (lf 18144022437905) (lf 18144022437905)) (node (lf 140200686117039) (lf 8265042151815214858270) (lf 140200686117039) (lf 140200686117039)) (lf 1810587) (lf 113643491687329514818043960))) (node (node (node (lf 188423) (lf 70927023808625) (lf 188423) (lf 188423)) (node (lf 7315365933) (lf 7600833256674315042832) (lf 7315365933) (lf 7315365933)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (lf 1892515)) (node (node (lf 6420178585566483398790) (lf 3260687) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134153036538020) (lf 1008892084880637976) (lf 134153036538020) (lf 134153036538020)) (node (lf 62128917192781) (lf 9371873836529263165504) (lf 62128917192781) (lf 62128917192781)) (lf 139104396091597)) (node (node (lf 10537361547) (lf 3260741) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 9297969746852769595420) (lf 103916399599773) (lf 103916399599773)) (node (lf 135804116164759) (lf 9372026966613175435342) (lf 135804116164759) (lf 135804116164759)) (lf 112434676557187077582389300)) (node (node (lf 87046201075363972785569808) (lf 3277175) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 70922862583869) (lf 8855256905078282829868) (lf 70922862583869) (lf 70922862583869)) (lf 6241820749) (lf 141303956054201))) (node (node (node (lf 221195) (lf 116061638510497148659695680) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 8264952072126085890064) (lf 105015240155279) (lf 105015240155279)) (node (lf 8634004080183119200394) (lf 9371909858729212428340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15638241477)) (node (node (lf 114909770817679) (lf 3293463) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989974287311014) (lf 1080962874132037656) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123709085573321) (lf 8855355999663247949896) (lf 123709085573321) (lf 123709085573321)) (lf 8523702319)) (node (node (lf 120958896808090) (lf 3424597) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738356244535) (lf 8265069172313467502620) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106505241) (lf 9372063005305799114848) (lf 48934106505241) (lf 48934106505241)) (lf 66528440148023)) (node (node (lf 1400995) (lf 878307490117713936) (lf 1400995) (lf 1400995)) (node (lf 106115557171361) (lf 8855364991469339918380) (lf 106115557171361) (lf 106115557171361)) (lf 15101321423) (lf 70926889558077))) (node (node (node (lf 5167751197) (lf 141304224686273) (lf 5167751197) (lf 5167751197)) (node (lf 91882494649641645491191824) (lf 8855301925681393827856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1062963875027697860) (lf 1080963973643927606) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 15638241481)) (node (node (lf 151738242203672) (lf 3162411) (lf 151738242203672) (lf 151738242203672)) (node (lf 4228341803) (lf 1117005965339246616) (lf 4228341803) (lf 4228341803)) (node (lf 8855446076609906966728) (lf 9371954905720602493000) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 111225898279994892218925104)) (node (node (lf 122606352326807) (lf 3539297) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638307647519) (lf 8264925058224903012382) (lf 34638307647519) (lf 34638307647519)) (node (lf 103972048137830297449857048) (lf 2015350) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 140204310323415)) (node (node (lf 1368201) (lf 963883580894396494) (lf 1368201) (lf 1368201)) (node (lf 55530505183301) (lf 8855274920576303972398) (lf 55530505183301) (lf 55530505183301)) (lf 106390194929471084095537184) (lf 139104664395965)))) (node (node (node (node (lf 1335435) (lf 140204310257855) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 8264843985735028801552) (lf 129204361732267) (lf 129204361732267)) (node (lf 179225630408710) (lf 9371873826633658515502) (lf 179225630408710) (lf 179225630408710)) (lf 9445746397716005126304)) (node (node (lf 96216999387275) (lf 3318163) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 9150593946049359642640) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 7527172407557188288576) (lf 53331750412365) (lf 53331750412365)) (lf 68726792429645)) (node (node (lf 819742003734659206) (lf 3211583) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 95507501207548606221221916) (lf 9297933718055750565916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7986683991) (lf 1117005965339295822) (lf 7986683991) (lf 7986683991)) (lf 16846348531)) (node (node (lf 53328528793617) (lf 3342703) (lf 53328528793617) (lf 53328528793617)) (node (lf 105015642808479) (lf 8855364983772758523934) (lf 105015642808479) (lf 105015642808479)) (lf 1826971) (lf 136905775554793))) (node (node (node (lf 11208351879) (lf 70927023611969) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 6641611572038928285712) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 7600896326860307644468) (lf 119311039013001) (lf 119311039013001)) (lf 1990851)) (node (node (lf 7600842271574581174406) (lf 3457297) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228309031) (lf 819741997224149016) (lf 4228309031) (lf 4228309031)) (node (lf 53331750363153) (lf 8855401031261475225664) (lf 53331750363153) (lf 53331750363153)) (lf 9298240007368016167116)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 7600923335263932383260) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076798002144061571222) (lf 1008923970718318676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641320629)) (node (node (lf 123708011454623) (lf 3424633) (lf 123708011454623) (lf 123708011454623)) (node (lf 96716463925156082222497824) (lf 7527136367765052981292) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15101304989) (lf 9445854496202495295672))) (node (node (node (lf 11476787339) (lf 141304359002361) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 819734302656217104) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448837) (lf 9298239976024551850036) (lf 5436448837) (lf 5436448837)) (lf 16443547845)) (node (node (lf 936836693155233928) (lf 3359007) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639513) (lf 1080969471201902616) (lf 8120639513) (lf 8120639513)) (node (lf 123709085573265) (lf 7896134315027861192776) (lf 123709085573265) (lf 123709085573265)) (lf 1648379043382935598)) (node (node (lf 34636831121431) (lf 3211609) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356211759) (lf 8265105201110486532124) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287332377) (lf 9372081028500401651824) (lf 53332287332377) (lf 53332287332377)) (lf 13798705064518622036022)) (node (node (lf 12148056197) (lf 878307490923020316) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 9371954890327439704108) (lf 141300197630113) (lf 141300197630113)) (lf 17114587351) (lf 141304224768245))) (node (node (node (lf 1207006484530167818) (lf 141303956119745) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 16174686383) (lf 8265042144118633463824) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 9371954895824997842998) (lf 1695823) (lf 1695823)) (lf 9150666052579048063176)) (node (node (lf 47830836387863) (lf 3309867) (lf 47830836387863) (lf 47830836387863)) (node (lf 8254873643) (lf 1080981565829988376) (lf 8254873643) (lf 8254873643)) (node (lf 8855446076609906933904) (lf 7896134317226884448332) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507057660081)) (node (node (lf 105014032031887) (lf 3260771) (lf 105014032031887) (lf 105014032031887)) (node (lf 96111964126363120197550110) (lf 9371729702649489375262) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136904298930377) (lf 9372063017957968363734)) (node (node (lf 1351817) (lf 117660831105108) (lf 1351817) (lf 1351817)) (node (lf 1459221259950293061) (lf 8265006131814288850990) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 141302345490649) (lf 9445872513900345000124)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153061709118423230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 9371648630159615164432) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436416069) (lf 8855446057362144362542) (lf 5436416069) (lf 5436416069)) (lf 942181)) (node (node (lf 113810124972175) (lf 3195149) (lf 113810124972175) (lf 113810124972175)) (node (lf 434213) (lf 9372026932528314974224) (lf 434213) (lf 434213)) (node (lf 62127843434569) (lf 8855355995265201438784) (lf 62127843434569) (lf 62127843434569)) (lf 110016824881924623630630956)) (node (node (lf 963870386419851398) (lf 3350935) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95509714816837451367415836) (lf 8855220867485170778140) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986733143) (lf 9150548944137946316878) (lf 7986733143) (lf 7986733143)) (lf 68727329415253)) (node (node (lf 53328528777233) (lf 3195253) (lf 53328528777233) (lf 53328528777233)) (node (lf 7084410014100092207262) (lf 9372026940224896368670) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2056395) (lf 141303956299961))) (node (node (node (lf 4899151881) (lf 70926889525345) (lf 4899151881) (lf 4899151881)) (node (lf 846773498580123812) (lf 7600842263873569800208) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1044953874296242312) (lf 900818887158333492) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7315726437)) (node (node (lf 5435957263) (lf 3227925) (lf 5435957263) (lf 5435957263)) (node (lf 65425170161687) (lf 918829986595848216) (lf 65425170161687) (lf 65425170161687)) (node (lf 101553310987325458780586000) (lf 9150666030031676768320) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9298226494919463764140)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (node (lf 139100905971885) (lf 9150449837458353291292) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777753) (lf 1135039055815114836) (lf 1777753) (lf 1777753)) (lf 1135043461982863540)) (node (node (lf 864779649745649808) (lf 3416479) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421881) (lf 8265006130714777223212) (lf 106115691421881) (lf 106115691421881)) (lf 1135030266232406172) (lf 16980599019))) (node (node (node (lf 3020038155) (lf 141304358969569) (lf 3020038155) (lf 3020038155)) (node (lf 855780697969082510) (lf 7600896307069098344464) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 114912724082885) (lf 8855301946572114755638) (lf 114912724082885) (lf 114912724082885)) (lf 16577781927)) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 1080973869248479256) (lf 12953526453) (lf 12953526453)) (node (lf 114912724066449) (lf 9298086864632337252424) (lf 114912724066449) (lf 114912724066449)) (lf 1974385)) (node (node (lf 86441664369572614550798350) (lf 3342681) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 69823350956079) (lf 9372080982320913285148) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287234073) (lf 1392682) (lf 53332287234073) (lf 53332287234073)) (lf 136905775538359)) (node (node (lf 15503581351) (lf 1080958479508570156) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 9372062976718496792620) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17114587295) (lf 139105067245757))) (node (node (node (lf 25840603766799) (lf 9482770506747171569856) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460881) (lf 8855355968876922372112) (lf 12953460881) (lf 12953460881)) (node (lf 647243) (lf 7600923351756606799930) (lf 647243) (lf 647243)) (lf 876587)) (node (node (lf 47832446984199) (lf 3195187) (lf 47832446984199) (lf 47832446984199)) (node (lf 103916399583387) (lf 1144046255204073496) (lf 103916399583387) (lf 103916399583387)) (node (lf 16309215443) (lf 1080976068271833164) (lf 16309215443) (lf 16309215443)) (lf 1153054011597390000)) (node (node (lf 7010483411371519295630) (lf 3178861) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96114251527134608588390430) (lf 7600923336363444011038) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1117015867454570696) (lf 9372063017957162926262)) (node (node (lf 1908913) (lf 810727101253746704) (lf 1908913) (lf 1908913)) (node (lf 112713432342661) (lf 9371810776238875213870) (lf 112713432342661) (lf 112713432342661)) (lf 123709890961617) (lf 2089087))))) (node (node (node (node (node (lf 1138821) (lf 8523800639) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080943082922508304) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 9371864819434403758126) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 141302345441489)) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7717969973) (lf 9150512881256066826256) (lf 7717969973) (lf 7717969973)) (node (lf 122059751022794) (lf 9371846811632964010042) (lf 122059751022794) (lf 122059751022794)) (lf 15772246187)) (node (node (lf 10256777044239291965446) (lf 3178813) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9224227824150619963546) (lf 7379409283991684235292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241853525) (lf 9150666036628746534988) (lf 6241853525) (lf 6241853525)) (lf 958579)) (node (node (lf 8191210140077751713934) (lf 3342701) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 7527172388865490616350) (lf 106115691372703) (lf 106115691372703)) (lf 1827037) (lf 70926621139033))) (node (node (node (lf 73735) (lf 70927023841393) (lf 73735) (lf 73735)) (node (lf 4094009387) (lf 8264852992934283558928) (lf 4094009387) (lf 4094009387)) (node (lf 99135754527527676485861384) (lf 9372080992216517935150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1990885)) (node (node (lf 96217938911367) (lf 3162383) (lf 96217938911367) (lf 96217938911367)) (node (lf 103366442524836) (lf 864776894657298456) (lf 103366442524836) (lf 103366442524836)) (node (lf 53331750395977) (lf 8855365002464456196160) (lf 53331750395977) (lf 53331750395977)) (lf 132507057873101)) (node (node (lf 5972959257) (lf 3178821) (lf 5972959257) (lf 5972959257)) (node (lf 103916399665325) (lf 7600869292068403839004) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653084887) (lf 9371954909019137376334) (lf 135804653084887) (lf 135804653084887)) (lf 68727329300565)) (node (node (lf 87046200935750735069642768) (lf 3211639) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371806279240076607646) (lf 9371729710346070769708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6510321749) (lf 141303956283577))) (node (node (node (lf 13490069641) (lf 70926620958785) (lf 13490069641) (lf 13490069641)) (node (lf 3154468879) (lf 9297942718657935556624) (lf 3154468879) (lf 3154468879)) (node (lf 13758980235) (lf 9371873829932193398836) (lf 13758980235) (lf 13758980235)) (lf 107598678076773038304034852)) (node (node (lf 88520417992841) (lf 3211543) (lf 88520417992841) (lf 88520417992841)) (node (lf 135802505322647) (lf 837768490630152216) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709085573325) (lf 7600977402648716738632) (lf 123709085573325) (lf 123709085573325)) (lf 8523751471)) (node (node (lf 103364831715482) (lf 3260753) (lf 103364831715482) (lf 103364831715482)) (node (lf 9298023808194401632412) (lf 8855355975473992138780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66526963769431) (lf 9150666047623862812768) (lf 66526963769431) (lf 66526963769431)) (lf 66528440377399)) (node (node (lf 1008911880453062800) (lf 3211649) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691323553) (lf 7896125292435443646508) (lf 106115691323553) (lf 106115691323553)) (lf 6376054863) (lf 9372081034555501134010))) (node (node (node (lf 3020136465) (lf 141304224751841) (lf 3020136465) (lf 3020136465)) (node (lf 4362477613) (lf 864770298930003984) (lf 4362477613) (lf 4362477613)) (node (lf 130306960662733) (lf 7896134305132256542774) (lf 130306960662733) (lf 130306960662733)) (lf 16175145191)) (node (node (lf 151736094523416) (lf 3375401) (lf 151736094523416) (lf 151736094523416)) (node (lf 4228358203) (lf 963883575726948376) (lf 4228358203) (lf 4228358203)) (node (lf 123709085524113) (lf 8855446071655795523656) (lf 123709085524113) (lf 123709085524113)) (lf 8657969233)) (node (node (lf 105014166282395) (lf 3375457) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576082975) (lf 7600842271570151194654) (lf 34638576082975) (lf 34638576082975)) (node (lf 103972048137830297584173080) (lf 1769560) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 136905775308983)) (node (node (lf 89464347826477860477239304) (lf 1008916278633300040) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 1728707) (lf 9371765740242601426990) (lf 1728707) (lf 1728707)) (lf 70925010214945) (lf 141304224653501)))) (node (node (node (node (lf 1204359) (lf 141304358953151) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383498) (lf 7379400270195359711248) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5839118343) (lf 8855364992568851546158) (lf 5839118343) (lf 5839118343)) (lf 9445746397716005191888)) (node (node (lf 81605370723245044590043142) (lf 3260675) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 168232929902644) (lf 8265105194513416765456) (lf 168232929902644) (lf 168232929902644)) (node (lf 122059683872910) (lf 9298239979323086733370) (lf 122059683872910) (lf 122059683872910)) (lf 68727060930637)) (node (node (lf 118208171532423) (lf 3309885) (lf 118208171532423) (lf 118208171532423)) (node (lf 35738221977645) (lf 7527046286976412385308) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852433477) (lf 9372081008709192351820) (lf 7852433477) (lf 7852433477)) (lf 16577896691)) (node (node (lf 35736342749209) (lf 3260783) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117023) (lf 8855355976573503766558) (lf 140200686117023) (lf 140200686117023)) (lf 1827027) (lf 113643749955258445145505848))) (node (node (node (lf 319495) (lf 70927023808609) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8264916043329066860560) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107668906181) (lf 8855256909476329340980) (lf 128107668906181) (lf 128107668906181)) (lf 1990891)) (node (node (lf 7600770206283894702214) (lf 3293455) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675520925860) (lf 1080949679992307736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53331750395921) (lf 963875879145603136) (lf 53331750395921) (lf 53331750395921)) (lf 139104396091565)) (node (node (lf 12550643867) (lf 3293509) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 8855256896282189807644) (lf 139100906021021) (lf 139100906021021)) (node (lf 135804653068439) (lf 9298276019115222040654) (lf 135804653068439) (lf 135804653068439)) (lf 112434676557187077582258228)) (node (node (lf 88521357631633) (lf 3309943) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356162593) (lf 7084387488397454164012) (lf 35738356162593) (lf 35738356162593)) (lf 8389369941) (lf 9445854497302812360888))) (node (node (node (lf 352267) (lf 116061638510497148659564608) (lf 352267) (lf 352267)) (node (lf 105015105904807) (lf 8855247882485865283600) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679437) (lf 8855446060660679245876) (lf 1679437) (lf 1679437)) (lf 16443613413)) (node (node (lf 114910844559503) (lf 3326231) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 1144013269854748696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595529) (lf 9150503904843137646664) (lf 132505178595529) (lf 132505178595529)) (lf 8523472943)) (node (node (lf 120958896832669) (lf 3359063) (lf 120958896832669) (lf 120958896832669)) (node (lf 35738356244527) (lf 9150512887853136592924) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426882073) (lf 9372081019704308629600) (lf 66526426882073) (lf 66526426882073)) (lf 69826975031351)) (node (node (lf 1315106070263595045) (lf 1008895936393117712) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 106115557105825) (lf 9150512896649229615148) (lf 106115557105825) (lf 106115557105825)) (lf 17114603743) (lf 70926889492541))) (node (node (node (lf 1206988891270283274) (lf 141304224555201) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 11879702701) (lf 9298023783451228373008) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815690) (lf 8855401025763917086774) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16712081641)) (node (node (lf 151738242203676) (lf 3195179) (lf 151738242203676) (lf 151738242203676)) (node (lf 4228341787) (lf 123151745450008) (lf 4228341787) (lf 4228341787)) (node (lf 8265082710607389065360) (lf 9298239987019668127816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419347177)) (node (node (lf 105014166282383) (lf 3162467) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 8855220868584682405918) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709622509769) (lf 2097280) (lf 123709622509769) (lf 123709622509769)) (lf 140204310323383)) (node (node (lf 1908903) (lf 1080977171206242382) (lf 1908903) (lf 1908903)) (node (lf 55531042054213) (lf 9297996778346138517550) (lf 55531042054213) (lf 55531042054213)) (lf 106390194929471083827036192) (lf 139104127525053)))) (node (node (node (node (lf 1597579) (lf 1153061709118619870) (lf 1597579) (lf 1597579)) (node (lf 102816082649227) (lf 8855139796094808195088) (lf 102816082649227) (lf 102816082649227)) (node (lf 179226167279622) (lf 963865983540953134) (lf 179226167279622) (lf 179226167279622)) (lf 9445746397715736690848)) (node (node (lf 113809185431691) (lf 3326211) (lf 113809185431691) (lf 113809185431691)) (node (lf 466997) (lf 9298167898639304491024) (lf 466997) (lf 466997)) (node (lf 62127843434573) (lf 7600959383852160712768) (lf 62127843434573) (lf 62127843434573)) (lf 59930162339885)) (node (node (lf 963857191810515078) (lf 3244351) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 95509714830349899919687724) (lf 9371720694350722990108) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 5973401623) (lf 1144027563506171982) (lf 5973401623) (lf 5973401623)) (lf 16577880275)) (node (node (lf 53330676293663) (lf 3457393) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551833775) (lf 8265105202209998159902) (lf 140200551833775) (lf 140200551833775)) (lf 1728715) (lf 136905775554777))) (node (node (node (lf 747680011046158471) (lf 70926889590897) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304812884139) (lf 6862972500923845558288) (lf 130304812884139) (lf 130304812884139)) (node (lf 1044953874766045380) (lf 837768492375031860) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1990819)) (node (node (lf 7600842271574514024582) (lf 3522833) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228309015) (lf 1008893184392282136) (lf 4228309015) (lf 4228309015)) (node (lf 62127843385361) (lf 8855446067257749012544) (lf 62127843385361) (lf 62127843385361)) (lf 9298240007368016167084)) (node (node (lf 237595) (lf 3227975) (lf 237595) (lf 237595)) (node (lf 139101174472877) (lf 7896071240443822080028) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108004270019068054) (lf 1080981565829988436) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104933028021)) (node (node (lf 123705863938193) (lf 3449251) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288241696) (lf 7600923344060025405484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980353229) (lf 8523849851))) (node (node (node (lf 13624270987) (lf 141304359002353) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 8264961079325340647440) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7315529805) (lf 9372026952319524274228) (lf 7315529805) (lf 7315529805)) (lf 16443547813)) (node (node (lf 936845489248256136) (lf 3522847) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639157) (lf 1144019866924613656) (lf 12416639157) (lf 12416639157)) (node (lf 132505178595473) (lf 8265069196502723313736) (lf 132505178595473) (lf 132505178595473)) (lf 13503584177088205799470)) (node (node (lf 34636831121423) (lf 3227993) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356211743) (lf 9371909845535072895004) (lf 35738356211743) (lf 35738356211743)) (node (lf 48933972287513) (lf 1163278) (lf 48933972287513) (lf 48933972287513)) (lf 13798732086666477617206)) (node (node (lf 8412526040113556504708) (lf 927848736091652124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 9150666019036560490540) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 14967038111) (lf 141304224768237))) (node (node (node (lf 1207006484530167824) (lf 141303419248833) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 12953460909) (lf 8855337954478412857360) (lf 12953460909) (lf 12953460909)) (node (lf 663631) (lf 9298239977124063477814) (lf 663631) (lf 663631)) (lf 1925227)) (node (node (lf 30238247673863) (lf 3326251) (lf 30238247673863) (lf 30238247673863)) (node (lf 105016045559979) (lf 1144031961552699416) (lf 105016045559979) (lf 105016045559979)) (node (lf 8855446076609772716176) (lf 8855365009061525962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1153054011597586640)) (node (node (lf 105014031999119) (lf 3309923) (lf 105014031999119) (lf 105014031999119)) (node (lf 96114251527134608856891438) (lf 7600869293167915466782) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 123159866687688) (lf 9372063017957968363702)) (node (node (lf 1908901) (lf 1080981569252753494) (lf 1908901) (lf 1908901)) (node (lf 1459221260487163973) (lf 8855301942174068244526) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 123710025179297) (lf 9445872513899808129212)))) (node (node (node (node (lf 13221568645) (lf 1153061708849987774) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 6420178585559972954128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286981) (lf 9371954891426951331886) (lf 5973286981) (lf 5973286981)) (lf 942187)) (node (node (lf 113811198713999) (lf 3244301) (lf 113811198713999) (lf 113811198713999)) (node (lf 958517) (lf 9298275985030361579536) (lf 958517) (lf 958517)) (node (lf 44535523123217) (lf 9371864829330008408128) (lf 44535523123217) (lf 44535523123217)) (lf 110016382146554406048989228)) (node (node (lf 7896026205551422750854) (lf 3375425) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899516968988) (lf 9371729701549977747484) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7986667543) (lf 9298122896727891165262) (lf 7986667543) (lf 7986667543)) (lf 68727597867093)) (node (node (lf 53330676293661) (lf 3228021) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751548590) (lf 9372062969021915398174) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1663131) (lf 136905775456473))) (node (node (node (lf 9731907719) (lf 70926889525313) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877965025444) (lf 7895990169053459496976) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1044953874766045320) (lf 8265042163909842763828) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7852630117)) (node (node (lf 44532435656719) (lf 3277077) (lf 44532435656719) (lf 44532435656719)) (node (lf 105015777091735) (lf 927837185984806936) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901283135817486237712) (lf 9298239982621621616704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9298240007367613317292)) (node (node (lf 499741) (lf 3424585) (lf 499741) (lf 499741)) (node (lf 139100905971869) (lf 9371810766343270563868) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332287348821) (lf 1144046255204073556) (lf 53332287348821) (lf 53332287348821)) (lf 1117027414004498612)) (node (node (lf 1008894837821505680) (lf 3441021) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421857) (lf 8855301941074556616748) (lf 106115691421857) (lf 106115691421857)) (lf 6510338135) (lf 16980598971))) (node (node (node (lf 5167521803) (lf 141304358904033) (lf 5167521803) (lf 5167521803)) (node (lf 855780697969049742) (lf 8264979093723850162192) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323595) (lf 7600959378354602573878) (lf 130306155323595) (lf 130306155323595)) (lf 135255501365414)) (node (node (lf 14161207443) (lf 3277089) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 112155823800344) (lf 16711622837) (lf 16711622837)) (node (lf 132506252353741) (lf 9371873840927309676616) (lf 132506252353741) (lf 132506252353741)) (lf 8657969261)) (node (node (lf 86441664369572614550765582) (lf 3359067) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823350956063) (lf 7084324430306089467934) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769369) (lf 1540156) (lf 66526963769369) (lf 66526963769369)) (lf 140204444672231)) (node (node (lf 12282290311) (lf 837765199141748782) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933327044768) (lf 9372080991117006307372) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1843297) (lf 139105067180221))) (node (node (node (lf 43432789811215) (lf 9482770506746634698944) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174817457) (lf 9371864802941729341456) (lf 16174817457) (lf 16174817457)) (node (lf 778319) (lf 8265006138411358617658) (lf 778319) (lf 778319)) (lf 16846266603)) (node (node (lf 10256632915856673923078) (lf 3227955) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 138001394393259) (lf 1144050653250650136) (lf 138001394393259) (lf 138001394393259)) (node (lf 14430134419) (lf 8855401037858544992332) (lf 14430134419) (lf 14430134419)) (lf 1153054011328954544)) (node (node (lf 8191075032088930599054) (lf 3195245) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691405495) (lf 8265006123018195828766) (lf 106115691405495) (lf 106115691405495)) (lf 136354476007624) (lf 9372058511608756486326)) (node (node (lf 1515657) (lf 927820693310210064) (lf 1515657) (lf 1515657)) (node (lf 1026932878649893058) (lf 7527172397661583638574) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 141302345474265) (lf 8658083959))))))
set_option maxRecDepth 524288 in
private def p529136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c27b86071add3aee1fb84151d7338d44934eb7913224f275ac887117115f62be8d669d67002c0038241048e3722758c0e9020a3abe72688b89d5b00a40908153020138ee2298e3a9d5700b428f8e3d824238f2754c47712b539467288d6c86930d246af4ea78242055415b80fe9d4b0ec40aa81a89d470b1415f82049d4319e436f869a9c431c1c14f87331c420a4274fc00313363a764dc88848eef1ddc6b6438387063582739c151015d1dd63ba8d6c9b1f19e436f87cf0d39204e2678e728ef71dec6b646f18e12188208dc11b1ab11b5e2408d8e8d7f35b44098d608d771b743788e9d0db10ffe02882470cfa1b5a1dccd650dfe1154338822187fe358a06cc0d903f603520a7c059025e08820a3c14f0b1a051a1dbc6bf0c4a1aea0f1c3b703c60ee23bec6290c5e1dd23bcc7790c561df274ec4771ac93a6e24385970a613a66320845b163708ac34f4b0988ea1042305c60b0b9e2072581cb1b16062c7c1ad8b0896070d741af8b0296372cfc58d837316093a5e1f1845d09061132111c12d025e088a08cc1191ab13a564188d53106a351a418c8471062352a749c1510166355c7498a43010a2a12749c07f00fa303a748c1510166355c7488a87010a2912748c07d00fe304246ac9c311a9046608c800f02393a3e6ae81cd04413a3647d89b9120d094e1298d569d1705440bb816b1aae356c02580bb0111197e0ee865e9d130f9c29287130a013a1e13b83e087030e046b04e858be614a42bb4e8384fa0f82740c7e10f4a37ae6f586b49af70a7c6bd47398e721d0416f87b29cff22644824e7d925239ee4dd895487830f046b04e79910e249a4cfc9ab133d22c644c88b0915b397c3984891912222b273bc2ff05fa168a710ce2111f523de44c88f69ceb173c7254e7384f61bea738c8ef1cdf26ec4c54e6d8b6e1ce2735c4751af939a61bb88ef13762452733c7ff1a95399638987409cc70bec3ef8e4e9cc323ec14740af815e355a72fc92d1322268272ec5b708de16743f846fd8dfa07f437b4887910e23ea72dc9050e5a22644d1416782ce356a72cc9b9124d23fe4d588fe9233264448c49839122260a72bce53041d395670789a691e722444794e5391fe26ac4784e4f8e2a19fc3e342f785ee35726bdcd7b1c9e0a3a10fcd5d039a087a728c70f0f261dda727c901132225d2726c9b91189392e2d8860e9c9304942f2856a9c8f1c143c287509beb1c146fa47e78dc219e436846838d061f9c11b86b69c8b19f410640b586e60dbc08340b38166003405a4e438c7e1f44116813d0d46390603b8e3f930a228e4b288a29c7b0554080487f8fce0f4443f48ed91da26e44be4ceb90da21dc6754e3b8dd612ea4adc6790dc21b5244ac89512b523364668965135d38e643f8d6e910322046b74e1d9c3a24da702ce051ac138de6dd89709c6b26e449949479322251a719cdcb11951e5e3cb8d66914f26e44534e318482021a717c9331372254a328c6511ad138b649d8621112a25da715c671099e10fa714c8ab1c4f26ac49b46d781161b5c457c8af1c4b25944c94e1b8c7e1a7c34d82250f920d223bfc3e30e061c1c3bf48c993562322467c899119d1dfe70d8d6a87871dfc6b643a585820f0c1d24e238c9a19641024e219372266a70fc9a91c3b26ac4c64e1b8caa18e270cc44f0d35135e26b8d649c2f0f8c2034e15852a0c52709c7050c7e222e44589710c4138464638e0f937623f2706c8951199382e44d8e09937223b26e8c2eb1ba1381e44a88ae9c0b186c3fe880f0da21b9c6b74235846a3572701c2991c03048c0764d81824636026ffc2e7051937f60918517020937ee30e85150eb136f630e82e71b7937e615e81069bef09e406b4df58f0a1d526f9c4211be311e420a4033806635626f7c5e10f0e158a6f6c2211ab937ae31787389bd326ec4774de78c3a0b946f2c29f0521378e30e8349068e0a5417282909bc3187417582908f370b946d943cb8796356a246c79b1ad912262448591091900ce0198d569bbf04e40d64ddd81f203b244bc899112d376e20a84bb1baf375c4994dd98502035a6ebc9b9128137566ea8dd71a4a21146524dd7908621246544dd59a52348c4238ca69ba70a0413e8c0f10922fca6e8c227041d373e3ac8dcd935a372e4c889389b93087c6ae4dc7874a35826e2c7391ad5370e6ac8d611ab605ac0e24dc18c16356a6dfc87f0aea21ea6dec2b7052536ee4dd89349b7302f40454db78c360894027820e9b6b0eb43e683169b67088c6ae4db1802200142148465080536be6c5845b1b5b24c403a88a5913222926d5c64f0de21f8435b4da98de235a26d3c805075a0df26d2c70f0c9e18e26d1c1230a1603a26d0c6831ad1367e28583f69b3b1c243ac4d9b827a04846ccc29901cd365e1f18401080a16dc32887f89b2b1f24286872b0e5e18fc1508d939ad21f9c6af4d9188f2363e01584149b1b106c2148d670056145420b4d8b88b619041fa4d898c3a187c351472581d21c940734d87883610a46b2847708213616382829f05720a3a6c1c67d048a0ba4113820a9b03145c0804d718cf21b846b84d7f839a0904124821f00aa355a6bec67d048a1b6a6bdc7070c4135e60e682fd00b208826bbc033019a05a40574d75848a0ba41054d73845a04fc03b408f82ae02360468001011d35c632084530d35) (ReplayFast.packedGroup 6 0xd2c186818907b90ce619c8d5e837306e46ad43bf9abe356c1df8d60837706ec6ad43238646357a430c8611add0e2e1c58d6087a735bc1e98d5a90ef21dc6b7486f90de35ba434c8691add0e361c68d60838307046ad41c5838a356a0e1c1c31ab5071e0e38d5a837f06fc6ad44f789ee3592276c4ed1ac913be2778d6490db21b46b74883910635ba42dc85b1add36a66b78dc11acd21964328d6e87a335bc6ad83d11abd1bbe6b786ef1ad11e4e6b78d6d0f2635aa3f0cd6f1ad21f846b547a59ade359c3d28d6a8fc735bc3f18d6a8f5735bc3d58d66901f35846b7880f1ad912366b7848d1acd0f2e6b783cb1ac10f066b783c11abd364e6c98d6e902b35bc6d48d648c0f35bc6b386071ac90e761ce8d60816f02dc6ab45279ada149c6b3480d9ade20346b645299ace14a46ac416d9ab605b46ac41799ab205e46ab452f9ab214bc6b648119ac220546b6417b9ac205ec6ab45fb9ac220446b745f99ab617ec6b245f79ace17dc6ad41719ab605c46ab45f59ade17e46b245f39ade17d46b3446d9ace17cc6b243e987d21244345846c8a6f03c43a2853d0a6d1fee4118719061a1a2c3fd47f790461a2c18687f68ff31a2c18687190ff111c61f4868b08e111ae1f4849108d506de0db8d5a813302646ab40d380f2062406940db8922062406d40d98312124403c80d881ab01e4248818901a9035e03c849101ad376603c84911bb1135626a8d64818f356c0638d5689a313446b244eb89d63592049c0931aad13a62748d64812f025c6ab40c99aca03246ab4dbf9ade36fc6b343a1874235821d3c3a71ac10c1e186834b040e0c1a185c34b040e0c2a0a6c30d0299052e186818902950c161a5830d06091a2634582070d1102ae0558d56891f01e4247448b80f2124424540a98152355a243c491090d027604e8d568137026c6ab40a38146355a04fc09f1aad120e6ab84831ac912166b284851aad02c60588d5687470e8c6b040b38166355a10dc21b1ab9087610e8d5c8ef31de46b647718ee235b23b9c7731ad91d763ae8d6c8ec71d8c6b6476b8ed635b2161cd6d058635623b7c76f1ad91d963b28d6c87330e646b0410d821a3562089c1131ab10b363a2834b05990dfe1bf8d60858335b41608d60857f358415f8d58872b0e546b04391872235821cbc3971ac1042e0858d58870b0e146b0487b90f635ba6cacd951add05be6b08d5b02de355a01ac0351aad00c60188d56859f0d2c3a280f1059d0b2e078834b05950a9e18682a685571c6415542a9861a1c64154423d840e0c3411e402387d2008a1eacd6f07aa356a1e4cd6f07923582379cd6f0de635a21e3cd5b078e35821e7cd5f079e356a065cd5b0196355a37acd690dea3592068cd5b01a23592067cd65019e355a126cd61049a355a125cd5d0496355a43ec87d1add1cee39d8d6a8e831d046b547438e8635aa39ec73d1ad50d1e1a38d5e868b0d146af43438686357a35bc6b71ad11af635e8d689bc7378c6af46af8d5e35a2359c6b31ad11ac63588d689bef01e42488df68427084c6ae42339abe08cc6ae4235846a35a2118cd5d046235a2117cd5d045e357a11dcd5f047635a211ccd690472357a156c30d0e320ab2195c32b1abd0cf619e8d5e867f0cfc6af43338666357a157c30d0e320aba194c3291abd0cee19d8d5e86630cc46af4327864e357a0b3c1671ac10f366ad83cd1abd06be0d78d5a8c0b35943028d5a8c1b35bc6ad860d1ac918266ad8d650c12359a066cd5b1aae03346b24d779ab635646ab8d771ac915e62bc8d66822b04546ac4117822e356208ec11d1ab11ec629e87190e8a1ec221fc53d092210fa21dc3e9092210ea21ec53d07d210f221bc53d09220fa421b44418a7a0fa424884408aef15dc6b34d97861a358c38c8d9689eb13d46b2457f8afe359a2bdc57b1acd100e2018d62880310046b14405880a358a32dc65b1ad9197632e8d6c8e1f35ac3878d6c8a5735646b6852b1acd0b1e6ac8d61058e35b23cbcd6b0f2e35b235ac6b51ad10ede1db8d688d731ae46b444f389e63592278c4f11ac91a9e3538d688d531aa46b444c989923592263c4c71ac9132e2658d64898b13146b244e189c2359226fc4df1ac9138e2718d6488d3358c2348d6888c7358c2318d6488c3358c2308d6888bb359422e8d6288cb358c6b284651ad11aae3558d6888cf35a42338d6488bf359422f8d6889bb13746b2446f8d161244237447387d21a2c248847287f70fec6b144db89b6359226cc4d91ac908fe345830d047d207e41187450696207a244c0790922122201bc0f100f200da21cc53d09220fa421c4219843235726bccd5f1af2357211bcd691abe08dc6ae42f79abe0bdc6b046858d0a3572129cd6104a635726d0cda11ab9085e10b8d5c80ab355c02a8d5c839b07346ae46518ca2358a00fc01f1ac50ff61fe8d628cab35ac32a8d6287c70f8c6b14db19ac6359c6b28db11ad1361e6b18d871acd3b660168eba9daf201c6be4e59805a107c6c088c587ee39644624ed589ee13cc20d84751d753b4e07f8eaf01d13b460aa812101fd3b3e0ec82589d9b201c3694ecb848202b60568d569d930a7c4618ec79d6a03ba762c9b911713b0e16b82ae91871c1c14f828e913322644614ec196da2dbc4218b70823f047c6ac4ebf87ee3ae4208487990f235ba75ecd670dba)) (q (ReplayFast.packedGroup 6 0x10526b6cbc117722f0c38f864f0d6e35ae3178dc49acf19c46b386ff050228ac0cc818d161a2d7c2da85d10c29359e5e08bbb177221ac42f8bc3178a1c7c3a4870f0eea188c6e24d6596be17340c6818b104628ac5868bbf0b6a21ac42f8871030e2f0c5e28bc10f6e0b546b28bb90e3e16bc6b3856f1765359e3328d670f221f4c4da89b7137d35a620d844f07d619441104d6596be35945dd4d6785021bec10180da9047173455c8b5f031a28ac06c809f17461b1c4118bc49acb03d43a48d63858e04626aec4550ca1208e36e8191177a216426a86e1076e1c66221848686973b546b242078696081c767430d861a1c64761477d9d7a35920a7c14f1ab9088e1118d5c8313208c18681891d051aee3be8d6c892335bc35d8d688773208c24883b89aaf35946ab8e971ac535666b58d671d1235626adcd651ace3a146ac460b8696356c3058d669bd735ac6f58d689ac335647458d609ca3208c0c4830d1d0d204e6b08ea31ab11d166b78d6b1ad23a046b3468b8d16204a32fc7450cbd14f629e84910e8a3a6a6afcd6b1ca235ba341cd6f1abe35a43418d5c8e731d144118d6b0a7a1ce272ec4910d161c644118e5c9cc735846b48d5f1cc635b2727cd6d1c9e35a2732c8230a7a124473a4e4b8a7a208c2488e4a9c5739b46b54e239cca35aa70dcd5d1cee357a1d2cd6d1ac20e946ad4e178a7a38aa702ce051ad921fe6b78d5f1ad221fc6ad4ceb99d635ba6e0ce171ac5206e7118d628eff1dfc6b146199c36357a30bc53d0312208c2488618836306c46ad41b38366356a0b5cd5b1ac205ac6ac41779ab235840bb8d5682d3356c6ac81691aad1856411849103121852307c53d1046124430746139046062429e86128c23062429e88230922185a0c0c8230e8a0d2c40d40f1831203c41a58180830f14f40c484910c2101e6078834b00f2061a0bfc18901e201e40bf4185831203c41a580790309180e6b286031add18066b386011ab517fe6b385ff1add17f66b385fd1ac906f60de8d5a90bf217c6b7485990b235ba40cc82306961d1440c482186961d14410481d90460d2c40e481790461d1440b4393872635820b9cd5902e6355a0bacd6102ea355a0b1cd5b02c635620b2cd5b02ca355a405cd6f10163582404cd6d101235ba02dc05b1ab9016602c8d5c80af015c6ab405380a6355a17ecd5f05fa3572181cd5d06063582180cd610602357217ccd6105f2357a17dcd6105f6357a17fcd5f05fe3572053c0a71aad0e6e1cd8d60814302846ab40a5814a355a04ac0951aad14b66b6852d1ab104460888d588edb1db46b645239ace148c6b647698ed235b23b0c7611ad914ee3a280f10a7515c62b88d668adf15bc6b345259ace14946ac410f821e3562298c53d0e8a14c229ac7450a7a03c429a453381e214f429945398a7a03c43a28538873f0e7c6b047b58a7a1c6441187b48f5f208c3a287190f5d1ece41187450a7a1eca42ec85d1add219e4338d6e90e321c46b747678ece35b23afc75f1ad91d6e3ad8d6c8aeb15d46b345738ae6359a388c7111ad51c4e3898d6a8e6f1cdc6b547358e6a35aa3d6cd6f0f5a359a3d0cd670f4235b23cecd6d0f3a35ba151cd5f054635aa3d3cd6b0f4e35ba3cccd6d0f3235aa3d4cd6b0f52359a152cd6b054a357a010c0211ac509661a5820704b1095e1a58079040e095a37fc82309221bfa12fc0790696097a12dc20700f2096a12ec34b040e01e412e41439abe050c6ad432d865a357a0a2cd5f028a356a42ac8551add21ae4358d6e90af215c6b747d99abe1f646b747d79ade1f5c6b447f590461c6418687f48fbb357c3ee8d6a8fab35bc3ea8d6a8fb735ac3ed8d688fd335a43f48d6a865f0cbc6af47e59abe35bc3f28d6a8fdb35ac3f68d5e8fdf357c3f78d6886830d046af47eb9abe35a43f58d6a8fbf357c3ef8d689b5735ac6b78d691b563592084c1091ab1037e06f8d5881bb03746ac473f8e7e35aa0c1c18900f20d2c0c1417d831203c403c834b02f905260c48148828f0c340c4814684a335741288d56858b35841628d58859335b41648d588f3f359c3cf8d6c8f4735bc3d18d6a8f2b35ac3ca8d6c899b13346b244e789ce3592218cd670862358a21acd67086a3592219cd6708663592217cd67085e358a272c4e51ac910b66b2842d1ac536366b28d8d1ac536966b48d6b1b4a35b238bc7171ad91c5638a8d6c8d5b1ab46b446f990461a2c37c46fd90461a2c24886fc8e03208c248868b0e01133e2678d6489a7134c6b2464b8c9635aa32bc6571ad5193e6b5864f1ad119263248d688ca7194c6b446598cb2358a326c64d1ac5101e2038d6284c30d2c03c820704c10c26103830d061135fe6bf8d5c849f35741278d6084ab358412a8d5681c303c4070442b9ac610ac6b244299ace35942148d628def208c34584910ded1bee34584910df51fc6411868b0e321fc23f9c823061a1c6434587f28d031a046b4467f8cfe35a210ac2151ab91a1e3438d5c87c3208c186818907c10e1e1c38d60866f0cdc6af43218642357a1efc82303120d2c1ef487390e635ba43ac8751add0cd619a8d5e871f0e3c6b043d990460d2c18683d8836b06d46ad4389871235821e2cd61078a35ba1decd5f077a3582431c8631add0c961928d5e87af06241a5830d07ad0f6e411818906960c341ed43dd9046) (ReplayFast.packedGroup 6 0x28ac47dc0a70939208e4b289848baf06dc259cb0d1d2e2ae2086c871021a2f02254cbb71766126c7518bbc893b3af4066449797662edc2048bba89271b7440a86790d3e09964be81e5937225bc31040a98bbe00fc51581a1038a176c38c40998e22168a01fc4cb0152132c23a8bbf0132132c01f80b90886177c22780370b0e174c2ed85d917762d7c0e08bc50a9203d409a811d08de01dc15886ad11362f0c4dc882911f621f446187a48153177c22180790dba07942c385950bb617640e08bc5106611bc05441e588ea02620efcbb3177a131426e84db176e28ac5df81a10072043c2e081df133225ac77441df84d622d40ef41db935624ac1fa409b9772076c5de85a701ca2ea40718b0d176615dc01e809b04ca1e942f8850f12d225ac4db8999127e22d421381e50cc62efc27184c91456077c5db4265977a16e41328bbf106620f45e28bc30e6e0cfc3dc87f484cb2ef42d384e3099228ac0e28bb70bae17042f5896912d626dc4cc893f116a099428787970e6e2f0c4148bc5103e05bc167c39b01022e8a132c4c9176e138c515842703ca077e24080c481372ef424d8bb70ba6026a0edcbb901ca2ea416f80e3161a00dc4ed86090ae206c42ba8bbb16be03d408b800903b6101432a86590555076e20e8bb2821f043c5dd81138a8a2ee2087cbbf177215542ab85590a1a038c0728bbd17662f045868ba90b9606dc39b8a2b1db613642528e4b176e14f43c9410d8ab22ee206ac033006a0b3a054c14d10fd026e5de849b01331c645db4079818628ac01fc09b008e2ecc01f8bbd0322129c24d8b5f176a2edc04e85db1d0d00fe0618a2b0136011c5d98099177e00fc03c849d1d1102660618a2b0136011c5d98099176e124c5da85b108122eec05485cb0c2902a60618a2b0136011c5d98099176e124c5da85b1024e10245dd8bb90086276c42f887110d62f145e08bc305aa19943db85af0e3e1e444da89b7137e1f4c23986551d1502660618a2b0136011c02185cd01323a1c767409b81b2026c5de819116be02745db84a11ada2efa04dc0d91ada01e204cc0790b9a027404f8b5f1746062c58685b50c2a359442f8373178901e65df803f0b62049c2e48bb3093a2edc2e6809d0c2a208a01fcbbf176a3b6c24b84a90b662edc5d985cd030e172201bce83177a01e401f8bb3008200dc0d0819114562d7c06a809880f710ec3388bbe806f00dc03c803308f212245db403780f23a0c5de8037175603e40798bbb16be175c74d81af1456128c2578bb7176a3a1c0544037807e2ecc02080791d06077c03d81c5006e026c053c477176d01ee0ef803f176601e47418bbd00f62edc25180a680f7010401b80a8807f01e47418bbd096a126c2598a2b176e2efc01f8dd9013501e60898079021a2eac168810f17763b7c76a8e83177a01ec0948039014f28ac0d78e9a80f716fc469892512da3ba203cc1131dbe3b547418bbd00f22ecc03d80cd0152029c5158bb7174600e413285c1116e24944b685eb0b522ed436484db177d01ee76f8079176610d40898ed5004a00dc0ef81db17562e8c07c8e9b035e28ac040807b1dc2104a1cac9bb1112000a03ccedf1d06106c2bb8eeb007a106c0898edf1daa3a0c5de800517723a6c76785a7025606bc2dc8a2b1dde17ac4b58999116a099403c848d0ec21e5c5e2882910662f0c5df86ad01ca1fec19f8ba880f3175c03c8a2b0a76165c7788ba3072a3bb2778c081091e2eda132c0a7018a09945d14eef8bae170c2e08bc5176e1d84054807907323bb615d8baa9dd7106c76f8e830afd3b8677080029dd317ac773c5a717713b9639b8ba89dc7143c5dc41139daa3a0c5af81c5007e033408980f31756077c01b41139d063b540e280cd1dbe044c2bb84d11d79044e76a8e83038a03340258bbd16be171476f80250a26044c5d582d11772169c2f58969136e2344094803d0006105c770cdbb11113b7e7418bbd1dbb15545dc4ed59d062ef40c88b5f03362c340958ed50b72052276ace83177a068451580051daa2edc2688ece9db72efc5da8bc30d1e0eda76ace83177a06445af81a11456120404c4ec38c4225dc449c9651126000a741c0051daa3a0c27384e11d9d3a0e7618ed501b23a0a761ced51d862eec019809901ea2d7a76ace8314560664586818d16be04ac2e88ec3177602ec01980a9014e03e40788bb717462eac1cc86cf17893b0e7418121000a3b0c2b78ecf1d0600cc0878b5f031a28ac06c84e09d9f2ecc5dc89db176a0fac2004ec38b963a0c0928033021e2d7c0c6818b14562c342da818709aa3af62408bb69d073a8c741803302463af45dd8ea3145600144ed86090c0215bc5d9841d093e3a2c2008bb70ca2110c2374ebd9d463a0c01980f516be06c474d4ea3836e3a6e5868e9781c62ee2745c56f08093a0e51580bd1d053a265db85cd1d0f110c2454e83945618247418bb700fe2d7c0d88b0d00d22ed426c8bb31d0b155c5dc4e838c1200144ed84c7099a2ecc20f84009d03157455c4e77898e2ef273ac3eb177139b6097832f0b76052a6b6c28101b5172620d85c89acf25dc1fa872392ca24ba38dc70f0ee917265d98ab90aea2f0416a856f17762ee427c8d67177e198437386e11ada21643f08bc50e361c8c2e487490d8a1b04310878f12e226cc4dd89c3126a253c2908d6f805a))) (q (q (ReplayFast.packedGroup 6 0xec01b84ef0242038c0d78b0c8b872f141dc8bbd105e2f044198bbf021a2ecc55c855d006e026e2718a2b0342026a2dfc0cd016516a63c9887c8a73163c29c455b91ee0832086c03700762edc5e286c5177e043440a83b9177a136c5da84e914562ae40d081c50b52201c2df8bc10abe156a2dfcab91dba1232086c03700762edc5e286c5177e13a451583b9177a201408681c50b5312040b7455b88b610a2259c0e51dc9129e0ef8ab8877300ec5db8bc5006e0ee427286c5177d0ee601b84a70772181a253c037094e2efc26f84e5176a2ecc259855b092e15c45e08bb909521e0c2c0c3eb0ca9156e01b8609092e14ac0908ab8896700dc2538bbf09ca0ee224bc03b092d129e01d8bb70d8a2f1201dc03713b600ec5df80a71772129c5e28833177a131c2668bb517661b7c6b444ab81761822253c4b3014e00ec5df85d90f7212ac2538bbd10862f0440b87628967029c01d8bbf006e2f0c76d883d1ced12ae25584b2894f16cc25344ab8f722eac05385bb094e2ef425587f5065e0cfc5d78285175112ae053803b177e210c5e087b90bb22ee440b87610f2e14fc5dd44a9976a2ee44ed8bb307d60882253cbb9014e00dc4ed84c7099a2ed45d983eb1ad208843f8865484d725e431040a79572029c5e084a9006e181c2bf80371572029c5e084a90c0e2ef401d8bbf0cc213142688429176a28ac13581a1094e25ac4cc899708b61bb2254c0370abe15845de84cd1765029e01d8037014e12a45de84c710ce3b6a254cedd1571029e01b87a5014e2ecc7718428884b26dc46840a7806e181c5de8ab900762efc01e80a70996110c51581a1038a176c21284a78be216042f7442584d625ac4cc88b5091e0312053cbbf0cc612343d28705006e181c5de8781176a3b6c2d487c910aa2f142e185e912d226dc49f842707d60fb4395899b137225bc3608620807711d401b84d70992133c2698a2b176a2ecc5de80a70076205442d88650cf22f145e18695157206842ae81c50f4a123438288070c4205ac4b889bb05a3147c49a84948077029c01b84c9176a134c5de85a909ae28ac2678bb300763a0421285d9177a28ac01b8ab90342071424f8bab094e1d845dd85bf05a217ac469892512d9129e4ec881f102e0e4c0b7839b0f862e8c123821c893f0e6440f876285a303e41688128884b00dc26784d3014e135c2648bbd14562ae40d08bc5100a07140b78bb30cde2ed44ed8bb91ad21be413a8bbd178a20a45e18a2b174601f45af8bb91572068407281c7175204ac2dd814d067d044e2898576821b068455c40a7806e133c5d98bc109a62ef42ad857d1782029c08985d30a2611d40868494822700dc2698bbd099e2ecc2ad84d70a5610943c1849f0e962eaa086c0a7006e134c36e847513b224cc49b89b9135625f44c6810d0ffa1b4436c86770cfa09046e4805b091e0152086cbc1177a1b7401b8bc5105e205443e86790c7e1f2434e40a7806e133c5d98bc10cca134c5de855b09922ed42d484d7145600ec36e8475014e174c08688150cf2044c24f85c30bd225a44db893f1cea109a24fc037102a19e428984d309922ed426b86dd08ea2f143688857131a2f0c4d58695126e25cc31087471756109424ac02d083110965de8a2b02222ae40d081c48227144c295878b005a26d420c89b7126e25a44d585e9131a170c368410d8a2627644ed882f10722f145e187b9102e14ac3b6802d083224dc4d5898d0da219dc33c8da4814f00dc2698bbd099e2ecc5e0855b0af901e63898098807f18ac6e24037806e00fc5de80790b62029c054c44308d501ee0b780ac80f300dc22a8bb4807f2ae401f8a2b021a2ae401f8a2b006e01e40548bb709521284023807a821b2ed421284a702262eca01fc4af09462ed40548bb6806f2ae403c8495176a00dc4df8bbc806f2ae403c85d7021a2eec01f8ab900f200dc51580bd1772038c58681b116be02bc07a8e82821b12545da803f176e2ae403c88fb0b9628ac24f84a517662efc086856e892b00fc212cab900f22edc24a8bbd0932175c515403f957201e401b89db007e2eec2128bb508ae19442558113145612bc0348bbd161a06c42038b5f00121722255cbb517762ae403c803713b62ecc20184ab094e00245158bbd03662d7c2e4c0f5022d109655c80a9177a173438c410d9c960432089cab900f22ed40898425177e19c42eb8281157201e401b803f1776276c5dc8579096606bc5af80f5023a045c16d800901ca2ea42e4850f0556196420345c98dfe1e92212c4ad09622ef451585c90bad044e01f8bbb02262ae201fc5d3007e28ac300842508722ed425884af00d2115c5df8bbd161a19442da860f10d61af422484868873174c38c44258c0210945d98437886e080c21c46018ba600fc7428d6d177a1804515856f176612ac5da8443096e2efc2b88bc1177236a423786ab0d5a2f0c412871f178a371438888170ed135b601f8a2b095e35b201fc03f1d0b01e455c4d6d976a02a455c43b997663a1455c403f8ba62ae42eb8bbd1ada00fc5da84a71766011c6ec8bbd157200fc5da84a71766011c6b6867108760a0404e8457038219441dc84870b3e1624224814d1b261af21dccbb513b60ee2744c1691d0f02b4741c013022d35b65de8bbf095a2ed425c8a2b007e2ae26b2c6ad1b8926fe0548bb70946) (ReplayFast.packedGroup 6 0x1b9c2f08e66913b115409c8071113a26ec4a1892b097a1e942ef85789e0b0f2c0e24f0384e60712259c6e70bce1ffc6a584b315313c064c68973935625ca49fc93f03993bfe47f89169dfb1f842134efb8e12201c15c8ef98ea63bde72a88c293c707346d9493f848a0bb449f89e29deb012c0384ef392863bc64dd889c9ddf178c093856c9ddb05ac08c4eeb8c4e1d0a047c0bf011d3ba60a98088904b193c4124ee7844a2eda04cc01901ba037c04c86389dcb1fac39d4ee380f218e276fc7eb0d6d3b764a184bc9db7113c09a80709dab19cc16d87b09d9f04e40384ebd853e215a751c3c11b2636fa74ec1cd04393a6e3f283d111053a5e00481169d1704bc18248ed841a23b434e449389261bfa742c2950e813a06715846e9ce3013c12282cf1ce21b6273dc70f0be239de02782cf1ceb23bc4dd898b1af92ee638787fd100a2ee2737c943045626ec44e80729cc7249c72dc9b9131137fe3c98dc29ba339bc47e4dc38fc237126b6c2750dfd2f163878793101e1dd25e1c3c703892c3669d854516192f062e68e4a977b264c5ddc96512912ee63c98774976f1fac1db4bb58e0e0a6c6ff4bb38f121caa5d5c67d1753013c6e84b5f9152022a586caf115ea14fc57c4ad391fe0a4a4edc04b13b52ae635f8e62956f281404e8ab6955b08e411d8204945704fc76449db817a02224ecc04f059d26fe407887a936b07142f18125156e2b4c0c98a0493671e0443e49998f8620724cbc2b109511c9e4948727097d25e66d08d7e92df1f2c750496b84921b9c40286d8929f073402a801c8e9704c43a5493f8e96277a495c6e70bce130a491c16f0389223e1768da1111d23ee004811a91a705dc08f48d18e0e0a7c39848c1853e1e3245ac925124522b673d88ba911f0b9417682e7046e37b242bc50f0c8a22b41fb485582722ab2412c469080d1e464d5892a8f1f16e4203478d8a1e191407683f70f17129c45f474b8f8a0c2a3a3c4bd0e4e24a2367c62b08aa1b3c49447279376250a376c3bf02de0702367c9bb128612ea30cc2950c311b2e02380d68d2b17340c3466585ca0bdc331c67d048e0842330c0031d3a249a32cc7810f2e1c1c14d87cd0c8a396c148462b88aa0fd2300c27f0dfd170e31b862f0b8636ca2f8c1cd0c9e368431c45ef8dba1b522f4c1310609172631383c28b87112c24580548b57240c076858192ca230227cc88f000512ce14086fe8953191428788c31cf20fda253c991125912763e58d08892f09ec37f4493850209d405644278c9e1ad21dcc1d1055d0e66246880f0ef10b3e33e824505da08420efc517005a104a0c0c65b087d043e32a873e813700cc7418d76807b19fc40e4037807a043401b8bb90136043c5de81df0baa0b3c5e08553108620e42958bbf17862ae427487b9145606040d08dc2859f077c0878bbd01362ee42b985551571077e0878bbd0136106c5dc803b176e00dc5dd853f08520b3c5e08ab903be143c0728ba90e6e3b6c27484811456068416ac16903890b3e5dc810f177a2eec29f819b8f0215e2087c09b1772043401d8bb7006e173c26c84e509ce2efc76d8a2b0f72043c2b784290c1215d45dd8ab91782171c27c818d05aa19845af819b0a42253c4e189b30a1e1e320cdc03d021a06043a683991755043e04d803709b2139476d85b3021a173c01e8613021e2ae204dcab917662ee401e80370aae125c295819b1786026c5e0857f106e1e0c5df84df0771026e5dc84971766155c01e80370ae22ef441e8bbf0cde0b3c04d83b8859f00f439487af05be2ea20cdc49717662ee42ab852b0a2600dc6ad803d021a1ff401d87c90f7206041678bc10ae22ef421387050ea226b44d28991137222844e2884d0dba13d427680b9093a113c0cd8076884f2ee45d98557092e00f429580371ab604343dc8181059e12cc5e042cf892e2ecc5dc85570a5600f4086803b176e00dc3c087830afe18241dc84e1145606345af82cf02ed0ee65d98bb9176a160425441918026047a01ec10d007a216442a8bbd178206442af8ab88323043401e88551782215c5df866115720b540c88969136e26d43c88bb9006e216401d83b909da143c21443b9821a00f442a8ab910b200dc0ef81af883615fa0c8c03b176e043401e8859177a170401b8ee70bd100f655c8037035e181c5de803b176e17045e185ab0bd225a44db89b5127e0644441881517820b541dc8665007a1e443c784270e0a18fc22d8492877300dc5d981df0852116c5da41af83222f0401b8ab90ac2157c5d98bbd09b2139476d4191821a00dc42d885d1db6129c086885b1db6113c42e8bbd0f021ff401d8bb7006e106c27a80b908122eec3b08e810f4a1c1455c849d0ea2066c4d68991114201da086c10d17662ae41dc8bbd0aba2ee42bf81af0322170a0d7c3b9177a17240d7810d17662ae42ae803b176e2f145dc857f0f4a12343828bc30e4e1b3c3658481100e2e8c310825312e626ac47885d7809e08320c8c5c9035e2ae408683b9177a00ec01b886509ea13b42db849d0322066c5af8b0d0256052c19f45c9821a125a0d7cbc507722ef44178bc110522f0c55c8bb909660ee45de8bc510662efc0d7882f17822ae45dc866f0f5e0b7c2e1c0e5175106be5e283b9177a20bc5e0810d17662ae42ae87670a562eac0798b5f0b862ee455c810d0772)) (q (ReplayFast.packedGroup 6 0x14f637380a908ea106c0168415126626e44a0811d0bbe115425d451d84820e7208ec7970af102a6054811d0a3a19c437d81fb1c2d147623a841b0a2a104449b89ab131a256c12087e7100e1ff433c8f27127226444d689331372250429e86e10e12147422784430976121c69b85e30bb6154c1e58dc70a770ac43aa451d88ae33fa08ec0a908ea106c08e86710dee1bec34587a503f609d4140843b0a3a144c2e98411090e24dc2cb844b135614ec4c680330fce02b440381768a3b14742f6c443090e17342bc451d8caa0f8c23a8407000a001c00580ad08ae176c24384491b923c5411581770a3e2f1a08ec0a90cf211d420d811d0a26174c2b785730822121c49a89370b2e112c4dd89ab0a7625c44c680330de21f9c4ad8f270c821ff44038241086222040bb83c9015a036c1e5411d8152047428dc443090e161c237451185621e043a9411d81521b8438484750836359c1f1842f0862195420380050012115c67f8cfd0a3e146c28e811d09762504571811b137203941588e60823b1b841f18655080e115c67e8cff08ea169c288894d136e25a408e87a50bda341c0618749097e25265de87e6823b00143ff85e71a163c8c2ec881e815311d420d864f1e9a02a428a8437082224dc4d5898d0a7a047436e8e17008a011c4a48da11b821ac47978d7f100e1b62579c299141704fc0774949806619f476b86d502ee0904743411d815214f4259811c8a7b174c29e44b38b9a121c2c484490886183c77e411d88ea106c0548515082224cc4dc88b9086e193c08e8da103361f843418427088611a42438595029a0a6409f8b5301ce15545aa419b8dce17846a0411d88ea106c28a8411126e26ac4c68935137623bc33e8ed71e4e1f8408e8443090e2eac2ec8f16823b11d420d8515082224dc4d5898d0cfa3c9c3f08ed7084e112424385d91cce178c0938af281533d34019864f08ea02a41f1842f08620474259856f0b9a121c2cf85890886101c0cd8009001600847a581170dfe252404e816910be201c061813902922872259c11d0dba02a4218842f07c63d34019864f0e1211d420d84b30a26174c2b98411090e24d449b8449088626ec4d5840711de23f44c6800900163c4c7a586ff0fc21d0c35e8295141608dc14882d705ce3ce60bb81149e2719f45d58ed71e4e1b443f583c10ffa21f2259c4b3039a3d2c37f8f06941736841f184070d7a00841538236896711d40cd844308d21ab424385930b2a176c2ec8f1509661e94379887d07820f2c1758309027e053406180db141512ce37f82811ea2030c259419b87c600cc32784070012001c0108f1502ee252424986f2823b02a41f18f4d0066193c08e856f0b9a121c2c48443080e1d1400486151e1904763278475083604746d0819b0a26174c2b98411090e24cc2ce844313721d1421386b9120e1b9c40b87c90fd6089474a82991c4b04fc18f419b823a07347a58da1015210c42178f4d0e12066c22184870bb617647a986e70ffe34fc08c857915fa0ac43c080e51e721d4a0cdc3e30c9e101c3a284270012008437387ff0fb61fac0cd8299129220646a9873718ad252601981771e2504760548431085e3d3420d867d023a174c38c8e24823b19f423a811d089e110c24385db0bb23c547a986e70ffe3c9c6a589930bce25947a88949017212fa7a9c7e10f4a21e27a8c0331dda3a241c281c4823b19f41f180330c9e101c3a28f271e2a264c79189650186252449540a9823a110c2438587015122763f08878823b193c08e81cd1b423d2c44e86710dfe10ec3f087a503ea07fc35e8237054e1d0a44ecda1084e1f6c3f086e70ffe115468585d9102d04767a6847508363d4436e8671087607ec02386ff0fc204742b7889d1b5104763d2867d006611d478a8177023a144c2e98411090e24dc22589ab015a263412086d4823b05dc0198117023a004c0568385072e21f27a8c64f1ea217342ba84870e8a37ac2ce859f0dce1ffc3f58309102e0bac6484f518cfa38947a684751e2a05dc384819b1ea1389632784750836144c208874512763894793489d809e030c44e4f518cfa193c3a287ff1e4e26344d589a90ea63d3e15881189e9b193c38484750a3e0aec24a8935127226ec4c888fd135a0a3c3aa8759052a1e043ff87e10e853b9e10682eb1dcd3d2e02a8da1049608c46e4480b90161f1a7a4c50d024615a24d2c9b913491c9609c81210e49246648c898e9e8f1e047a2c2950e853d0e1df81bc8417265447b820a843b07346d0823704393d0602a888e9e7f3bdc6fa4f3d8bc604942b545ab8b560a3a79dc7091b8a1d043c082950eaa3ce672a828e9e6f0a6479ac13f01cd3cce3d28dc49e631ea415187429e5f07341298da100aa3722796c379122726e44894f2b839a094c6d0879a9ad7193c6b54f299d6a039a793c6e71e4b1ffc3684f2382d20024412811e9e430efc1d14f1f802602b278ec6790482094c78dc6d5009e3c66115855b8ab6265278bc3c11c713c360b48116904b05a400380211026032c12680ac8133195400480df104a037478680989e2b1c2415c8ed705da2b4e569898c9ccf399c3f083cb1c713c4e409811e9e2319f4123820c9e1f0bb4185825d17e13c3633f85a29e1707341298da1015a372413c80da9acf19e422986411ace1bc2784c0dd0b453c1e3d285789ccf) (q (ReplayFast.packedGroup 6 0xf8c2038dc50e82001400380210f322f1c5668bd917a217944148169015a3c74624ce71049609441024bd197a234040358a9297b3342454d806b17b12b360918c53140e017c571498988ea1a440c886df0f9e262414c865507c6101c0108c551892313c2aa8acc98ab08b439b82a703f20b7411f803b17ae211c5e8498985321a444c48c549a773b1449949898caa0f8c38784071b8a00843cc82a683231b7c33c850b0c820fdc75f8ebb124e144c28b80251372262436886d5100a09040bb82c7032202b2683c6411b16116c49788230d3533f60b483df02ed314e0168ee103bd31360e882a693cb07fc100843c8ee71c3c08b81150ee21dcc16382c3040e17c440283ad07b227925a9c1fb03fa10f249bc41b08ea066c348870f0152120c24284cf09a213142668b530f3231343ed87eb0fd20a6449b4c4d8c9e0edc3a081d1054e2f1e198833b10a92d5e0b481c290ab071c09385e510a92d4e327841b08ea066c348870f0152120c24284cf09a213146f5873f0fb61fac3f48295126f2d5c0198bc50a2614b420885a3126e014c0b980dd135602b408a891704822d4a5e2c9690b4614061f380df0a012d5e0ef8123126626e445c8f3496ab142c7014b5385620b1c40283ad05ce0dda586c3e70a0125c630e8de1113b0a443cdc1cd1b420154129879a8d231c243c387ff0a2a1d446e684108337066c34887e5015210a426684c5099e1d1432086790f4a11d420d897105323c1c289852b082224cc49a89b9137622e447e8acf101e22041e5813b11392b3e17382b705151a460548429099a1314267819b08361e944418745159e1c3c6e2873d0cae0b741538e9b06660cc422d8139161e2d243488b46959f190433c89718de225c44dd8935161227e628985788e8b193c3a2419b815210d42198429090a133c26884c5099a11d40cd85730f521e5c3ff85ed13f21f6c3f58737102e0a646298c4d14a22b3c28f81a1006605a474481191ea2076416649f98c9e1ffc35a83b70c5218bc319867f1b421d0440b81d1054e3c5419d8aad04720cc40e3803504aa078409c88130a3e2d5a0cdc0a90852133423a841b033615e4289841111df24cc4dc89271b15227609080e68def0b1c3bc419b8dee1c3c0548483090a133c26884c5099a11d420d864f0336144c2958523082237ac39f8933126a1f6c3f587e9137226ec2d188b911de22740e882a71b360b740b281c492d300cc0b980dd022d24164828eb70829227635c86771752368237bc0a90852120c24284cf098a11d420d87090ffe17b4327819b0a2610446f589390fb61fa44c889ad0eb20ac415d82b9006614940bb8f09022917b63ff86790c821b7c37884b39e021b420cdc0a9099a15e20c0cd4b1aa620e46aa40a981521c3c25981810ce21bdc37d879303e207e40fd843b0caa1cfc6e282a70fc90606054870f0bda10dc1f186550302174c2438449088625a420341818152066c3c985ed086e195438789f90886121c39f8dc50b2a1f940c081f5113927e6054870f0bda066c3c9874912d210dc29ec6551b8106063c98749086e0f8c387843f030207f429e87750ef62f140e687fd040e24fa4b4c43707c6002c022853d087d066e2f684b312b6066c37085e112b6174c243844308ae34024adc5cd090e162430745ed896602a4387847508361e5c2f685130ba615bc2088487126624dc1f2859d0b12110c4dc89ab12fa26343f387fd12b621e444087e50f9235c432a84070e7e008416e82a692b71b844ad86550e7e20bc6e245ed81521e5c2f68968905f1fdc74a8335198232f44178cb692d302a43cb84b30dc21c3c4b489f907c61954203873f1b8a00843f28457045a0a9c5e481f9047d27e63cb86e1083619042bc84750bbe1b3a4b4c0a90f2e12cc370870f08ea106c4ad83e30caa101c6e280050012115c2bc85df0b9a16cc6ed8615005a3c324adc6e108a6341c3058839105e35c43f3894d9cb625f2305c64108a638ec0ed89448a7b19b432d8638896702a4387864f096619c429e8e1703f61bfc6ff453d896619c432780a90e1e1e5c30585d3090e371422484430fc214f437f460b81521e5c259864f0e1e1d246b286710c9e14f437f8dc28a7b193c0f881f904f61af44a687ea8967193c054853d086e12cc1f1860b0ba6121c2248443084e1ae43f087eb0dce178414c89f9189e36940e88181113b07fc153460b8966182c22184870bb2066c3c9889c83371b9c2f08b0d0335182e327860b0f261f843a486b48c1712cc32786e70bc2066c21b83e3080e34ec0228543087e19cc6a3453d8c9e02a4387847508361e5c29e85130ba615bc20884870e7e3714499893507ca112422182950f921f843f589b913761ae4373890711de08945d585f10eda3a54712453d81521e5c327870f08361d2429e8dc50fb61f843f586e70c16110c35984870b2a17643ba862d12b6015479783051bd9256e11382eb06122ec2305c7970c9e1c3c6e287e90fd61f843ed873f07c611d435c840703a200140048007054e07e416b823d0af2046c3bc85df0b9a1854016860b082a05bc1298933015a26e405c8941098514f605487970bda02a43cb87490a7a3bf23a4c4490d761764243453d81521e5c327870f0a7a1d24314865b084e10ec3f581f503fe2536153873e8e931dd43bd85d9058e1a2e243859d1039) (ReplayFast.packedGroup 6 0x20547b7c60709d91fee303857e8fe71fec2c587f29edb0dc45c44f6b8b2616642994ecf81863b3a7b4cda11d1d3d8e20d889708ea26e6322850f07ee24c444c829f01de04e425482b1124e38d44dc802b1ec53d9e79a81189373191428783f71262226414f80ef027212a415889271c6a104c44285131372012c7af4f658dae10547b1c411005a3d862898f5f82d204624bdc04b017625ea774c04b01763ba27aec0bb0306055c51149b78e0e0a6c4db4f5b8b461c5c5e24f59844a087a7abcda100aa3d427aacd8b0cf21c8c4744f5184a6278a7a6c2bb051d3d2e48383149e6b144c2084f239262129c44c89a11e2f0a7c468854f01d93776383829b0fa21cca4bbc99b12ee0eda4dec6790db526ee09080e89373191428783f71262226414f8ddd095104c609880f0936f1f3439649ab8cfa26724d4c679133b38b420a49918c422402482c02d120a0a424c7c67b111525d6403897492f7055c04449398056147c49c49778f921cca4bac2bd0eb1259633e888a8e9b1c1444581e50c4224d44cd890108221cb43a6828e92c71ae435a822512c31f2418e495785722ed248ec44f0d7109b648e826c9237247448d4911923a2442471c91d11c523864b288e09277259449d46219322188227cc99109f1252e4c8898e800726ac00149299356255a45ec9ab117924964d589a8921326ec4ce48f9937624a2475c9bb121122ee4dd88ba910b26e444248e5924a239246bc92511ad22de49288b683cf26dc0f348e7937a239a323c97b0c8d18864ba862091d325dc310458592c61612473c9610b0913ee4a584fa84db23e413641e791d2079a472c8eb03cd223647381e6839f23940e74003911a000a442c8850005270e1128237009e186c106495f9386257c2c24825800a2092789c0051e45359e1158d66989f015c6274f0d82ee3d4232cc6590919026600d80989b7736ec3cb4d719ae205da04dc16901351df6370877c9bd7193c6f54f07805a3c1a4b5c47b12d525be31f896e9773201c5dc4d758cfa35d26dbcdb7046d127e2ee849e9d3319ec74c4831908a20c26c0c02d1b0137ce0158df28cc70144331478f87c61e3a6bfc2451afd086e0e6821a9aaf015c6ab440187c61002110c3e3044110161f1840488070f8c201414f839a053a111c1cd0445075e0e481d683c3072c0f0444d87ca11326d8c6511b613c260e68f4a9e0f0aec28f81049b67073402c8db29e030eb41bb4efd8a561dea771c5d30bb21dd2762c6730f653ade1d9831e9d13190422983f49d0f02ec0374889926a18d64dd88890c6931560fd8c549ccf004c08a4e618f7e1fda72bc70f1b8938ee14a828a9c6f1954712c70f1c071e5c6e241db83b626026ffc7970e1e193c3f58dc49bfb07fc100843a9bf30b5c1654ded90021d4a3f4c7db0fd2168a6e4c02d1dc210526ddc7810f4a20043ab4d7182a205bc09081009acf19ec02782ed1cae0a4a6b2c2b11e75342602782eb044e01bc62482909a0305a40564c5583fa10ea627c015002e014c7714c49920222864c888a0978f04f40618076959b0aec4c4c02d1bf925fe38482bb005a241414949738a561de249cc1591bf124ce33c86df1e4924be3c387ff0ead1bde40786f6925b1b7c36848fd8ba614c244bc41b00f6215636b87e3926a195e4dd8889005618d6025800289a31c2428f82bb0eb112ce2598620880f193c3f5874087cf225c001419b937625fa0c8c98d015325cc31040a7931a1b4203dc475083602a426684c509a2133c242848303360644497867900f61f243f187e507ce1c3c23a841b07ce1e4c31a83e30caa101c39f8021045a0a9c0fc82dd047e029c440880f0756071c0e2812b029918d620d882287cf0a6428a86f111fa2624208863b0c820f9c17382eb1266101c12980551372001405688b902de366c0bb407b883611d405484cd098a133c0cd8191125e19e4241848509a2195c31386350e1e1c4c378892d0c820a6447e89890b7a0b9c1758407028e094c02a800500f5195e20d84750152133426284cf03360644497865710a924b638485150de2104449c8991135a24b43c087510ffa201c78b492d90f2220c3fe83c1057237ea42ac679125a19546e287410f260a5428a885513123cec17282b105760ae41e0817704a60e72496c50b0c821bc41fb8793125a3a6c39e8991024e0a544f2c8bf01d9195e20d84750152133426284cf0336064449786790cad23f638485151312104417282e705d624d40e6805504a626ec6d988fd0d0a0a3c2d182bb02e600cc05646578cae0f8c32a84071b8a1d0401087a7054d195e23a841b13ca190437887931b8a1cf432b82a6925f193c3f086b5076e18bc6d0892f05320bac4c4879311061cec16e8c4c93131c2428a8291082224de6dd88fc925f21543c9888306621cea42ac7090a2a3c5420883c11272220c71c89910f021ff44d68750904719046c5845b045a24bc41186a28de314543788e3708210cae06e813283232f1c20d80a9099a131426884cf033624dc23a86910e1e1b7c4c481910caa10b421583e3090a101c002800700420cac39f8799159a21545e885e502d202b478e88051891215619b834110a90cae3ee87ed0dbe1cdc19a832b105e2b3440e8177058e3c741ce4bc7883602a426684c509a2133c0cd893708ea1a4438786df1312064432a842d0856))))) (q (q (q (ReplayFast.packedGroup 6 0x1c245a287510eb21e041588115002635ac6bb80b7015e1b9c5668241017241644c68993044a23fc05488a31bc63b6c35e4b458ffe2334019804f0cfa1c244d689a7129623cc3108e0f159a35dc0668013016609044e1821105ca04541a182b1052a0a3a566c4771e4d2336384802d0a3e134415d89af1b9e383423b8acd019a205e30481c489d71c241a287ff0f060a7c27588170ea21d4c28982b11dd9205e809867d02de0efc4d689a71296188470786451bce230c158839d04821b4c373865f9aee001c7c944eb8e12134472a8f4c87232ef479343458ffe159c80983910a2619f40bb870920be193c3f5804f068a13ac3178d651202418415887531e8e0a3a275c70907e20ac43a987811b890fc6289811887231ffc2b381770e1219f402784eb068a3d3c3ac434582721ffc2b3817700661c2482f864f0fd626b44d3894b1142188427c8d651c1e18a43178117023225a400983f1056202dc2c3828f070a0e440a482950689159e09084d1119a3c1a275c67d0e12417c32787eb0ace1ffc0278139207a00cc0bb85290cbe1d443ac87810562419c3178711102e359448081150012004c05784050e8615fc14a829105ca0e8419883330d6e2d1420e84ea9e8b3d140734d658272252c47988a10c4240a46b250678c9e3712672c64f0fd600fa32fc1390e12193c3f587ff135a252c47988a10c4213e4814865f19ca18bc6b2c6b70d7a1b7422786d31d9e09048334ce58ffe40f429480330c9e0fc46b2811487e300cc32787ff0026006400d80b7015e18e412080b90cfe1a0436d8071102e026420583f119c941a674280e68cbf18a435b86bd0cce113c32f8ecf20cf138c059505f8ffe1e0c82f5065805a13e282fc70520be1d443a984d120c7144c158906182ee046242bc41d10ad417e14f8705134e383c4618f4d056200cc809817712ca18ec322905ba0a204522b3c7ff0a2a17943c3812720b6193c2b38953134a41522b3c5670ad6142c210905d88ca088282dce470a1a26bc44a8566a0b319f42ad86d2a0af001c20250558e123eaa829c0c7040941460048404a09f3fac083504d8b661fda1edc3db03f20f72825c709200d40e63f490390b45373e6e784189b7b00b420e845508ee105449a8e0f11f236f41fa504982de02ca7fbc679045a226c4be80771b1e1a7c05c86071fed411e1d5813d100e0b9c40f83dd167e32140978e8b0b16052a624cc4900ed41163208faca07f013c016903f0006187c4788ba8a05f1c2481747fb8f4a1fea821c709081a40ba820ce550eb140fe016900d1fb540f601684d107ce26c26b7c41d08ee35ba81dc27904790b6e3d982db022940c638482e7057240c281cc467084d403e3848029201d3a1e025813d1d0d3eae3c38faa9ea3015417b8f50a06f1c2415d851f09a21d543ff87810ff540d636f86d29d431f2475087e4a06700a41f35031900e40be80287589b6f23cc25383f307ee113c6db86bc91a700cc16388d2a05b11541f9502b868a0d241728db6a05308944e1806f04823fa2813c61d052540964078d5ea04708ac7bbc0031eed40863d68204810f012c05d8086882700ac21084790825407e2898418a03b144c2be4f598cf21b84754869f04823d6272ec04b110934ae22b86e10f961bf46958e5d19ed406e16e83d8a03310746c84937a02224dc567501782b2405615b81069e03201478045278a46149c2d15013806601541298177016d40460168517082d403e7a6900d9126240a805c88511354026322841f0a123aea7f1c6451fc5401e15c851f12ea401672a8292a0070904124900185ee3a72405c7d91015263e4c7898a9fff1894202416782ce04ca7fec8ff05213fee729829090170bec4054ff987ce24c41fc4ff18c7e08ac22b8ff09fef1b7427a4ff587823fba5d9c63f17653fce24688809fe319ec3708f8312fa1a7a7f7c48d10f92ece3e58bb29fdb1b7443d4feb8a2615ea7f4c0b90165021e0ab808696bf00ac4b2824709022d7a7f3c6dd1f8d14ee289853a9f8f02e405d8fc69bdb1e0c6f64fe5858e00cc0bb801d023e014c29785a29fc7142420f83f69fc319f47cc82ce9fbf00b402787071fbb1914449867d11d13f6e15b82ed05253f6630684f49f133e241fc4fd780e63f56705820c9fa7229c44d4fd1889e10027e7c63f0f961b7c34e4fcd883e362a7e5c8150d053f2624686070af93f1e30484f49f8b12347e1cda90afd3f060a88159019a07127dfcda100b63ef622f844c9f7716843fa4fb9889e01d27dbc48d1b5215f27dac65108093ece2bb87670afd0c1e2c98595060d3ec6027867b00ea382c1074faf914a24c27d6c41d0c55397e32283f91cbe1cca7d5c7ff0ea13ea6019894e9f4f08940374fa58636228c4874fa3827a030c22a841d0c56249c4988e35114a01c40008fa188ee10527cfc6071f3b205427a4f9b9afe3a3c17283769f3323dc1354f97889e13c27cac00100e13e4e328846508053e4605980b900dd3e3e73e85689f1b18bc4f14e29883238a40444f8b817201c27c4c72313093e1e05c808a9f0b252c4e441858a561bda0bec1850b2a05f27c1c67b03c93e062d0881c9b13260434f49a1894e26843c889810fa236243994f7f9d72105a7bec2bd02aa041a7bdce290dad3de60548f7791e208327bac24102a202ca6e6cdcd082d3dce2ef85769ee3) (ReplayFast.packedGroup 6 0x13c09c807111ae226c1128e090d6e0edc10886310c66119c172801d068e03740a4419788ee107422a84fb1712325c77881971db93d3e0908f4e9e67115476748258a1e3cca0bdc17b202605dc412822b0cf63d947f88405000e41c42c28d77048202e48434ff182ee404c31d86550e0e19ec115804f015223c47f8907b04193d960bd9013104a19ec115804f02ee04e483b8f64a10b382c0374f65827205ec80988250cf608ac027817701260f047b2806f00ea02e422780b30806090431d865520ff08343838f989ecb19ec115804f1136228c704820d041e0904172839d1eca0b1a412c17b2026013c0bb80931b26194433e907f1f6a002400390710b0a35dc12080b9104a11dc37790850a26423422788d7044a1adc31486750f461eac847c50d0842334a846c6ef076e1ad41128629041a19d447887ab1c4e422e2108410a10b05dc0198116a0ff404c33e804f02ee04e47da801f20e21614120824d0172036c40a846519bb0edc1128cdc904b00240bb8033018e209408a417b82f605bc842802d20be41c405980b9019a115c83f804f04564226442889b00e5421e22b88d6a10b05ec0498f471b26013c01684eb07ce240449e90851f3b18340668f9ca10b00b423b8415092a1084289851f1c6e0e64841c2b11185420645f8225205322840374fd7826a070246bc04f1fad05ee09c8121005a41f482f9029000a0024003801f20e202c40bd81750172235c7a882f70436189431786870d0a0894117822101b6113c23180770b46226c5868e4d0a2635c2814c02d20be420405c80b302a2101431290291ea13b4e0a8802d01d23b4c45c82b11c9a35c46c085130a3e0e62840c8d720ff3ffc7a8507d82423d1c7a7cf4f09d6232c78350778b0a41c405c824119bb3f5403741618c52188c40a84650d69024e0b0809302de41dc809867b0456013c36f8cdd0c823a644be89811c121e441068fad20f709042df50759c7e01ca66ed077012605bc0b086df19ba001c8388d7708ee3c7266ec161012605bc83b803320ea35dc0668013016633741638114a0ef00b4049816f02c2417c05980b9019a115c3759077083a411447c894320f311dc25f5077812605bc0b0802d20be41c405980cd20eb11dc69590738caa1012838c005000e02da72cc50b1cb141be15281d6a0db22641354fe98a1e3b227bfc0e71d130a5439f42f588ee0bd475448db8c7e1a6a2b3c41d1efe3a22049c1610272159c0498033058e404c0bb903d0cf608ac02788db017202cc2c280af0482004c10688d311e223d4704852b0f22228c4be8fcd00ea3f3c32a844f0805236e809804f02ee0b1c019806f11363bc470488db041a083c12082e5016e0e7400983a911a606b42f2852a8127159c09c8161005a048482f8fe902a2024c81480551ea20bdc10d80b10c52189431786770dbe089400284050c82116c34f897d1302393445e8d711b0203fc07485130562143c835c7970ef540a6016867b0456013c2758893117e232c47a80e701fe0a14107409382ea00b482f8121027202e404988d71ea20bdc10d86790dbe1894112822f1c82101402180db0442138c2318149155d3fa60b0905f1fd240a282fc24104a619e47bbc22b009e3dda814c16111ae01547a8825305ee086c05b86250cee1b7c1128005080a3906320845b1c821a7a7efc8bd113d159e09c816119ba159c019901302ee02dc33d822b009e02cc00380b900de228c7b2c70911d218ec32084049bff18ec2024cdd8482094c3ff86df198f08ac55cc04f20b1159e3ff856691af08ac401c04f068b221444d806e85eb387424a416182c205bc1df834515720bd401982c70a0a200c2c280af0026015c02988d30a5e14b42d1814503861814725847708422d1466348038172033423b86e70bc2108426189411c6a3d92282c2c70a563bb217acf47009e00b41ca893509d624040b0816f077e0d1433e82f5019a16147c985052022205a2c2c005000e02ba282cfdf083e37fa17ac02d072a24d4449899308ee1b9c24a8dc90daa1b4428b841d04821ff46e382b111860bce3f58e3682c33d1c0278139068a40a41638177207a00cc76d88bf117622844aa82f502c202bc0098007023e14ac2f284fb05e63e4a27dcb451d9d0bd67a3804f068a40a41638177207a04e476d88b9110a396c019867d0a26103420788d31682004c06e8149016e1fbc2da824119ba335c41486da82c33d1c0278139068a40a41638177207a3b6c45f88a1017201c445d89550066058405b8013000e047c5a28f930a561794179c41f0a1615920b0c1391e8e013c1638177207a3b6c45f88a1017201bc1128071089e22ec46d88b9110a382472d88990cfa090410882e505ea0bcc0b084598ca208820b0c44f02723d1c33e845908a213ec0b086db0da6102c36e88c1176d05860bb87fd10060e842c283a911ae05840d244fb8e1a141427d503d824e14ac08c50299e8e0d147a7479f8a26145c3bc87a10f3e08127a7c121027213ac45f8eda9e8f08dc7974edb81ce0a5414f87eb0c9e359638787409abb144c08b4b459aba23362278455080513ae0279064872f1e0c3828750868b0d140b783bf0ffe233401990130cfa013c27585131dda045c04d801308ee2b3405b898d072e000c2068cde89d71ffc1a283bf02de23348098033009e19f4275864f0fd6)) (q (ReplayFast.packedGroup 6 0x61a05ac1d5016a144c28b82f51f920bd405a8517066a182406684f50dba13bc22e846303aa2c1c2898023100a20940b282750df219bc2be416580aa02c4059800f02e2059471c84df8e2e2c3219ac2f5016a145c28981d51f92008c0aa81d5016a145c17a8b070a2620141d886df027217dc32a870f0f2e38dc39f857d04420cd419f84df167517de09c86df024219e43e585f712de3f3c03581a511ba238445e89cb0e4917de4c0819b117a271c39242f5816a145c28981d505ea3edc01181d5016a144c28b847705ea231c37088050dfa34b469587971c6e15f43ee85f71039231e1798fb706b6263447f8ea485eb008c01681d5016a144c28b847705ea115c30c848d118e1f9c4c688c91d4d231e01687fd0ef21aec1588ed11196231c4a589831c1e3aa4122836900aa409c7ac46198dc2201437e85e71a5a33dc69185cf0b62185217ac12102aa04e406182f5091a0adc30c48ed809e35f4326c3e71329186609081551da2393446c857d0bbe069a17ac35b0762264c47081a4816b07540168023016a2c1c33c864d05ea186431d86251cb2033430683d109de13d422786dd11da232c4a589830f471e8c3694e598c32195472c80228c3319340ea86191dbb1f94769c70f13931e4c6e246198046075405a864d0c3218341e889c9118e383c752c2b71185272601688ed0045186601681211c7a04e446388bb1c1e039c14a82b71186272217ac64d0046075405a8b0705ea195472c80cd0c1a13bc27a844f0dba186272cc02d1c7a231c66ec8bb0242331e09c829f01cd16a61128e8e85eb1ff4326802303aa02d458382f5019a18341e884ef09ea113c36e86190fca16a230cc3d10c1a1ff433c863f198e232c463898311761a6c3e4887d091a048c28680e901da04d430c4cc787a2183401688ed856e1ca67e081068d8b013c11588ec85eb19e401681211c7a232c4638dcb130622ec24a86c502720bd407382950442113c4e4863f0e521a6a4e4c7e51ac9193601181d5016a2c1c01688050dbe331c31286550c9a1f2c66e88cb139238f40668e590c1213d437c882504963a9272cc9891b021e241ab884c99bb1b7c40286791296260c36986331f9d331e01181d5016a2c1c36f88050cf200b466380cd1cb2232c66e860909de13d4227846308ba3a9412082750da61be44c5866f033625bc71b84050afa1f742c281650a4d3a9605981512029396606686df0046201433c894b0da609041228055016200142024e398b46386c34289e299bb008c15b8988998f20141d88e3d118e393445d88d9138a331c2ef85e519ba33963cb857e99bb1b7c3e587258e4a2132663c12102723a92583c65120b90bd609c89bb1d5e38f205ac02d08ee125449e8e27119e263471e891f160e02d417a491f88ee19441ad8d9307a2247c6be8979846e36843418d7f0921247e3fe891f091a36a443e491f93120dc46c0435b900a1b9c6be86d9046e25e20eac02d0046201c28f82bd123e2c1c0ea86550e0a0d6c4ba89af1c1a3df44c4860919c9075601188070a3e247c583802d19ba07543038cc719cb0af47be8107019a0f440a881c483ab008c403851f123e2c1c33c802d0dbe1014002800719ca07540664ce5857a02bc05881510482041c766894b11950d6e36f8679057a201c3e583970f0626b44d789a5129638344e286d3020e0d6c4264cdd857a201c4c48cc79c1a26bc2684b0788ee125470e87e6923f008c4038651123e11dc82e491f857a147c01687091b9d20961228cc69027015411b86bd1d1e11a42308e1a8f471a7c319c2251afd180e82c88f50dba228c7dc84f08b071c2415c90690eb2269445c45678cf209142adc22b11ad078e45e906883ab055409082bd020638344d7870912e9074e8228e631d5105ee0168d81020203fc289851f05620e620adc97d0e0e3e0a049c4ff01c1010e40a83b68047024c1e0817b004605bc0ad80432026094c17b802d01660e8c066880f0a3e159a021c16f009e08ac33d8043026a057c05981c3048218342ad8ea882bf08ac027845b017203340398faf2089056e011816f02f6024c1e08f47009e3e7423b841d1712325c6e481e3123e23540ad858302bd065e0398071044a04d46f140959faa01d2011c17b01260f0409c80230c82116c02180551ea2404c12982f70436189431786770242089404a819702a23b4c72c8824832f00b4059839d074602e4158880f00ee147c44d8e4d0209025632087c90fca1a8c2878f888087116c320804f045619ec03a8daf113e228c20e841f0f22261430383f91d321a8c28786dd0f921e94441402382f6024c1e08f471b263d3c0bb809520e21614126804301b6008c40a81d303aa0edc1a4834308ce0be40a4409582f604e47a380930cfa3d3c31981770066013c1e08197012a180a319c63b0c9e18c6287829f0e0e41b40774603902a04e405780531f3e13d420f86030292283c58381931665065e0618196812b05ec7a380931b263d3c0bb804f0cfa04e41e080b9032e205404a8631113601bc0388225089e0eda318c17b1e8e024c7a78177006602dc02983c1019e032440a804f0cfa04e47048631044a08ec10782e5073a0ac44098fe90f46339433a4631910e20546c983c1076e119c27081491c72378c40784fb8e12079204ac0b90066013c09c8241012a13ec2278cdc89f7) (q (ReplayFast.packedGroup 6 0x223c11b8ecd1b6e087c35b86dd04821c3c3b8861f1cc635dc7ce82b7100a0a2c3698295131a1cec46489890f2d398e30f861d08ee3eb473186d48ee302d404d84910c9e1fac7538da100aa008c0e6888f1d9a36dc387829105260a5415b873b1aee1e5c3c9841d08ee1dc2766c7eb0c9e1c3c45f8b8b9716380a764c169016d3a9e027802305da026c3f5864f092202d4167867d048a23c46f488ff117a1e44001898b1b6e3a9c30e8fad019a3e7440286db0da6102c36e8f9707e93a9e248809b0fd6193c3878e859d0a0a426dbc70f027241a40938e0292eb252c1b6449180460ae4384809b016a12446b380551b6e19047aa8679083a18846bb89ad0a3e25d26dbc45b0272190415c8709100e19e431081e5117e24044d6892712fa0a3c3a983f91d420a5407287811e8a189c39e44918136008c32784911b6e073402a888f19aa2404825894b06da35da6dbcdb7004512463f5864f057236dc0e680551b4208dc447821f0d6e335412089011c1e201c4a589151f360ec42484db785da013c66a890111e60b3a5c5c41f0a1636da2c1c1cd111d026e14f8707016a143c01185831d4a04e475381690136107c7f184a91716249c1b18997910e0a4204dc1690a56026c08c841d132d3a9e2878645056e230c48084a720ca018c1fc4ea5853e1c1c287864501de22e445f8887094e0a441fc82ed08b6073402a88a48b071c1c05a850f0c8a008c15c8583118604e44808e0f094e269c1fc8ded08b611547ce4e97a02238cc4c4475790021e1c3ab4e7b91962622739c0091f69384620282210b0a113c7c54dd18cf6013c13588f7041d336e09c81270a1a03a266bc44f0441335638482b90525317e093850d01d914ee08b853b02292e2600f858520e209cc06d454f85da07347a04367805a0adc76881d59c22230a05ac023016a07541b381690a9e195462f8e591712415c6bb4825900a1b7c4124b8988ee1084370870f1712336437e83d10fca1e4c64b873b06be0d5c1a882950fce37441454c5f816a07542a7865506ce05a41f180230cbe1fac179847708422e243b883d1192e0d7c1ab8cdf18be1dbc73d4771900a1b9c2f08cdf1ce2335c11b8da11cca1af22a7c367016a008c2a786790c7e2acc6bb804900aa0914115907e8b571c1c054454f816a0d9c0b481d50046197c23b854f0a5604647db82b106b63744461454f88ee05a42108b890a1a008c383829f1ce60f4464b835f06ae337c62f85ab0ec61dc466d854f19a939ce40286e70f1239c466c8cdb1e12356e33786fe86cf075405a8d5b06ce396629589c98f2e15ea1b3cd5b0caa07543878367016a00cc0118e590fca272272cc1270272201436f83b10bca209402a89cb035a06a405c8e729397237447088bd139641a43e488509ab70d9c0ea80b500462acc33c80231a5614ac31f86790e0e0a7c13580a91cfe26347e488c30522201436f83610da534ae09c863f024e2b66383829f04d622640734ab388ee18fc33c870704d602a473f898d11861f9c1b78ea886cf0754328836705e64174093847708422b624bcc1f901b50d9e328836720b92296383829f111e229407745f7835a06a405c81510b090d9e09c81d5016a00cc0118477211e14ac2fb8366914b3ad414845f781861b9c1d885e706b6264c5dd88e1098206ac5a281511d2d0d9e246857a83ab02d4011880703aa0d9c2fb8d77019a015441286198dba1b7c7ec45f7804602d40ea83670bee19540198169100e11dc22b86e10fce20944c6899300aa389c4928bbb015e186405c84c1080a177c004857f1aba0ae46dd45f78cf218fc38285f71aee012402a824504563de22fbc7050c7e19e4403847703221f9a1b3c0b503aa05a401188070066194432f847706da2634713836720a235721b6c477100e3b5c1ad897886cf194420c8411080a001c00582b9111e410a0eac36d0bee075401183670a26229455986070e2d2ace15c8709100e1b7c1d8857b0f021d4c4d289c51ee6214a452c5f70cf2008c31f8705057235ea1b3c367114a138e32a822086cf04e41b685f703aa008c40380b5089e025402a88a50caa1c2415c8759134e383c147829506ce1f943d2874286cf0ae438488070eb2269c707828f135a252c33c80330dbe0ec41b38d5b103e3b3412080e50162138c69f4367900e1c2415c8759135a26bc4d3894b11c2383c766829304820d9c05880b90349229601185f70cf2201c38282b91c26269c3ac458385723b221b6c5150bee19e40ea8023100e02d445286550442201c33c8127027222941b687e50caa00cc2278463012a015420280090e120ae42c187590c5e26bc4d385811c1e2acc7a282930f4e0b944f1811b04a20b32559c139024e160c38985310b2a17540a48ab2925f26943ac40958cf20914027822b0129231e705807486db19e440386df07621e1c2f28853138a272c72d89a511c23b34497836d0351229631f87051c8e1c9631089ac8bef2c1c0eac02303aa17da30cc5152115075623b88070fce264c4518bbb131a389c4c586e10cf2115c09c80c30c32130476781d50bbe000420c85131c261c5e3d2857c8bef11dc01186510272030c2028221003e113c23485f7046e3c246d080db1af2052450945f7809e3b5c7678335914a265217ac2371b421af20eac5150842178c66f8cd51682335c2ea81658b6a) (ReplayFast.packedGroup 6 0x2e2409f815b0c9e0c64483890d1c6a221c45089a1189305a4011813f02b633547088e59000210847d049a1863e008c09f8aa917110d3e18f8023044e01541128da11d1e0b945c4815b069e0eb43f0871c869f008c5c4831f044e01541128da11d1e0b941a787c90e3b056c0118acf056e412c4818e371c1a2622352c0230dfe08041ec847716690d3e0118b89063e089c02a82251b423a3c172813f1e950c7e14c802282b7008c150871d02b6143c31f845b045a26841fc415b80461c743e886790c7e1a94116815b019a186434e8987122225f472d82a1027e0c7418f8c49069e0d4c3694c4980462614451815b0d4a033438e816f0b0a3f445534b27806a02c21a7c31d069e0c7a352c02302b61c743e8863f0d4a08b422b813f054219e4351897d130e396c488831d063e0d3c75446a5845a115c0b78aa71146261437086a4954f08b409f8d7300ea02e4000905f0165282e076892f9132268a38ec15b0e3a06d4011813f0a1e03341508ea5027e05bc5c480b30482094c33e804f041a197e7a788f0836b3e7406680230cbe11947c9813f09de161430481b5036205bc09183ad154d1c7601182a10e3a1914287841d07ee24c444c8a0a8f5b10741fb471d804604fc3288c4902b62c9c7968ebb0a1a101411080050012007c010844f0e3a05a42c28117022a02e4289852b056201dc3828807125e226a38ecf091b42008c09f8c4905421c743d5c0e71e8222e238ec50d00aa008c09f815b0542369c7b087cd0e3a1c7c6d48fc50afe201c15e87ab0f5a1d4c10289ad04a2228405880b900ed3d8602a831d063e0b941d689e31b5209442bf87ab2041369e011813f02b6241c4868e351226228403b84770172125405885130a3e03e407a82411b4e3eda75dcf2d00aa073475d80229e9f22f40774f2d964e008c09f865118922cf66c1804f11ea228c66b8074964f008c09f86511892056c1508225044e01546d08f091d1e087c1288f2d0a1a101411080050012007c0108469029e2cf47a7816908ee04541868b26967b08943e487cd06261c7c35b86ef040a0f4c3d68b3c829f053c0a64f4f85ca008c7a783ad02b6412c7e24f4f85ca008c09f82a11e970c644838f41910e2b3a796c023044e01540e68ebb827e22946244dad883a3aea624cf2d0a1e19140118455027e2e2462483f9009e36b2796c15b02de3cac624c023171204fc0ad816f0542094c7ab80b320e21c1c17280b9168a31241484f2b80462e2409f86510cfa2b642024efd804604fc027867d00ea2b645a24eb780421614838903b04a52e2611282271e5d056e5c4802302b604ec7524b898046056c1d582a117123adc3e8863f045a13b633c813b063e2434487898311c2363c351869d089e1b7427884ed0172177c303812703593ade5c48b069c7b38247a54dd18162007c06d4b8980460a8409d815b1553051c061847707562c9c59a8a1304fa0b741eb415b9552008c09d82a12026056c322850f01de22fc45e84a712160fe47f183f7089e107422d82271ee21f3475b415b955205dc8098023027619f40ad822715b23e4c31f82270e0e0bac6e84ad9809e41da0adcaa9202619f40118ad90fa218fc11486e102b61a7256cc17717123ed2554c121004604ec150870706ce2aa432280e715b222e433b867d110e01541298e3d05212aa61b387070242008c09d82a115523a9c31f867915b13a9e7c98d9b000e22e445f888709d63cac1484e3d85ca278a554c121004604ec23b81471551386633e81e482bf0adc0af4d9f883e367a64bcc970afa25f42898e4d1c7937b633c88052069336620f9010992f13d427786dd1c31271e49388c5809e207e0168884903300b471e47a38f0215f23b8c24517fa330413a82588e53013c79947278e0a20046f6839705620af47b044918d02015c7de41d3903e164c40c415f883e142c4628988816b18946e2409b82a2055401980ae80471dc405a845b0c82026c248870f004619e4393815f00aa33643f2879307a2074c3068d771d3621f401682b70dba1ff44e38dc50c4a1ca44c0898d0f451ca6464901d0e51074e33c841d208a074c23b86e1124e325c72d835d0da1336601180b509221dc4393815f00aa026c36f8805138e1e5c66c80cd0c1213d42778efd0c4a192c7534efd80aa07343878e2b08e20f9422286390cb63a9e37c824b045e087a66cc6df083a11dc37e8cd8938f19e420f8fcd124e38d472d90110da211dc6bb415f8cf2116c0278095104a09140af9023026a0f440e9802d123318345ab472789221dc405a845b01361c3c0118139012a01544e387271c06188c312864b1d9a1e5c7538efd0ff619e422d86410dbe20141d88919044a08bc4a6869f1c821be4120897d01723a4c79649199afe3e6c48c86d29dfb0ac415b8efc9d4f3b3422d8139012a19041728e8f13c60894120894d1d4d3b3609c850b024e3f343c5c78b01d13a9e39387fa929b19e436f88050d3e25343694e038e1e36dc45f84a71f9a380a393c45b083a411423b80c30dc21c9a4e3c67908b619043e487e51d421b7c40283b112fa066c6838e5b1c9a271c20f86d110a21e5c204840b0bbe38f4295857c9cc70a8c39d4b8b8b9e20723b8c09b0fd6193c248870f016a008c75381cd00aa36844478771171624023b8c0b50136124432787eb1d4e368402a8023039a)))) (q (q (ReplayFast.packedGroup 6 0x1eae2868e008beb022c2dfc003115513b61239002869f012c112823700de091c33e8fd48453090412382f7043503fe011813f01fd06de14c87aa836b411475c8d6e82f708a46ba82451bd2262c75440ff8262056c1a785f51226221c0988023045a06d4320817b118e015407f803302b606dc6bb85bf016209044a6809b07560a6417384f1051613b41bd870f0f260ac431187fd0eed17d609881b50c8206dc01189271fee142c1fc45bf8c8219e411680b91ae6390444f86df0f220fe428587fa836b05ec01181b701fe231c02a8d770262056c32a81b5110e13b60bd8023075606dc098822d02b60a64278871d034a187448584ed117a1f246db41b5875608b448381a585320b9c18a417b81fe04c433c8023045a056c809817717522b6447a88a3154e113c22d8655080503fe098815b069e06dc011815b026205ec0d28679045a03fc30c81b50c821a7c4be8e35134a33643048ce509370af428f8dbb0afd0c7e14c8ace81ff06dc011815b026205ec01681a50cf20eac0908155036a19047668ff71c9a206475580ff0a261c3c3cb82b10ef6188c59e8e0303521f242ef8c96836b05ec0118131045a0c7a0d2c0b9019a0eac0908155034a126c46e417b8262056c0da805504a616fc05885f508b606d412985bf016605bc0db813102b6015405880230bea3b34320812102a208b47fb8e4d02f61f3c1d9829909d916fe098815b069e06dc06680b90262008c6b9889f093722f46cd41b58262056c0da834f889e116c27141b5804606d409841b78b7e00cc0db813108ae008c37088c700aa275405880af049605a41d5814701860d3c5078a17141a284c24d887714292756011813108ae06dc3708679045a02e46b9889b1146221c4c2869f0c3a1c723b9c279047d1c7614c82e7052117d600290728b7f06dc0118131045a0a64590871c83c71c247a641b7836e094c20490130262115c33c86e103c5102605c80c32091078e0118131045a056c7208d730caa101444f9071117a366c0b741b78262115c01181b5845a0bac7d84131804604fc0988033036e12440ad864f004606d402a90131b4235dc1d58409102a1f846d58427044a113c23385bf1f3e13d4057809b024e177c2fa8173035201e40f188dc8b7f01546bb9013075602e403b889b1142221c48685bf0e1e1e4c1738e150e7516fe80984f185ce3352204c023036e04c40da80551aee051c80983ab1e1236840e6815b100a0f742788b33166a275459f8da508121db459b44f1900e0eac1ee81d3167d06d60988033036e056c011867d044e013c5858177175223d4451806f00ea02e422780b3015e13c4120824d00261b7440a90590ffe1dca098c1b7026203340da85bf10061824091850b19b234ec074480389de1ac427a45bf8046056c0db88030b7e04c47ce8da100aa35fc74782e505320adc5678b059dfe3c02098c02302b606dc40185bf1e12368402a864f075604840aa8147167a06a40d285df017213bc27a88150d6220141ee8e8f167e2c142ee8130967b055409088d911ba393445e8eab1b02039c38787971d1116fe7ab825317120b944df816f0b7d26fe14c81211b3622e445e8e4d12163c1c18a831d07520ecc3e488150f2626fa401c1b70046200c585c245044e013c6c188c711ea113c451806f017213c436e8815100a4162401c1b7100603340b780b3048219f40118b89009e0834478802d0005200e0118b0b076604845c4802d09d6200c465819302f52c2e35280229553207c59e49a1827e2e2403b434f80460eac09d83db069d231e6c1804f044e231a0dbc023027e06dc22a89a102b6193c14c8b2100662c2c02a8da1155205a405b80af048202e45ac88b9168603bc1d6850b0f4a3f0a5acc02305ce0a6472d888705220a2c30f8477083a3db436d4b4385ce0a6409f889b1172241c03b80ef0632089428587c91b4e3892554c023053204fc5544b0b804604fc22a8245009e089c5858b3d913601d2590cdbd00452c2e01182eb0cfa38d4704821100022cf24d0c9a102ee404c0118bab1c162c2a4d0c1b700462c847978253044a115409f89a1113622e403b8d9b0172412259ec41d1f412c860db80231342226c45c8d9b02de2c2e0118b891df9268671a8d6e8d4b0bac14c813f171238f45d5434f8dce1a9459d41b78046056c4d08b3d16860a640198055069e04fc32782e716b20c7418a87c9075605a405b80af036e2c2c62682d720b52c2e019805502d202bc05c802305ce368409f815b0c9e1af4227846900ee053c44d8e11110e33520dbc13f1616084c6198c351642126c0db8c389617368409f86bd161611a40a74b5980460b9c09f8907121a38d444388a1155231225a1c9a1069e008c09f831f863e1c7601182e7159e1c7444387c9120e0c7259ec9a1069e008c09f815b0c9e2cf24d0c02302b6193c4d080551e5e3c241298b4302de3adc2024b43880a00146e849a1869e008c09f804f063e3cac0bb816f018604840378fdf01cd0d3e011813f02b6193c1128227171236841a789a106260eb43f086b70d7a11a40a78b511686384424d880716b2217c5ae49a1869e008c1138055044a36845c4813f02b6193c4d087c90d7a11a40a78da71c23056c72c847708422d026d3ce8f05ca201c66a82b91c1e24547cd49a1869e0c7c011822700aa08946d08e8f05ca) (ReplayFast.packedGroup 6 0x4a407f8481027202ec0698a1314e6051c20e834481a703fc24080bb0272012c01580d9068a051c06989d716820a640018885113e22e40388d6901dd0d1607f80bb0272012c094802b068a116c507434581fe02ec0948139069e120419a804b005636644a685f4866b107c5994129825203fc240814f009604fc1da822d0d260d1405e80bb02d61864282860909de071422783cb00ea0cd4499461981fe012c240802b072a221449a88b90832186420a4345827e03fc025802b06891a4e1168679027e012c240802b017201bc44d889f1c6a22f420c841501a6186421285048c3304fc2a6854101d1034e116813f028e2c4413c877303ea034a1dac0ff0ca20ed405e905c876b0ed4094813f01fe12045a68a131b42194407f84230482088c0a684690441108e025802b0be90ed609480ff090200ac0a783b5126a22a420c8d6108463e4c00280091ab9108e09f80ff009600ac80588dc876b18d407f4129884604a433c80ff090200ac0a7804b076a02f405d8619077e05ac3498241048e0bdc1ca83a31316119a349c0ff090200ac5ae43b581fe012c21181290cf21204015814f076a0efc0b5855b0d2606f234bc63f0b55108e05c81290cf203fc240802b029e012c13383b5077e05ac2ad84230c120704349c1350849156e16380030bea23c412086650739108e07f804b090200ac28a8419126a24f46e58de9116226b4554808b05ee09041d1839d0ffa0ac46ce43b581fe012c0948679090200ac0a78139076a090412382f70846109400182c70a5622ac4c683991ac21b7c1d384678ffa1b42212c70900060f9c135889f00de1a5c038442381fe012c0948679005634ac32a888508cd0ed60258679090200ac04588a91c0e3bc44c9806f00e21a4c36a4267809602e433c84810056036422b86e1077e156c17b8e03045312040158ea9115e022a094c65120ba08a407f84810056053c05e8b5914e6108c40c83bf02d606f44ff8a65026a0b4c094834f084a28b449082670769206605e8139069e284c40c865105ee36846bc8e8f0292001c3c74819848e2832114c0ff00961204015814f01722afc40c8f931b6200240038229011622ac7138419118e05ac6ae48c7800e02e409c834f118d206605c80ff00961204015814f103203640b58c0905ee36847479003001a004c5b44c098172012c12385f4957f02e407f804b090200ac0a78b591f2600140048007003e2afc0b5822916d3022c4558e271aba1062114c247046e08a255fc0b9024e04e4069834f04e608a455f4b5981fe012c0158ee11be52d465b4807f1811180e09f80ff0096091c113860316852d360258227210a2d0a46ec0bd00963e9c46e4aa9809619e4123822b0419119e09c889b19ae01c2223c70911d1053e55480ff0052012c223813f029e116c116821da01601d20a7c0ff1552111c09f804b043a30cc6ec8c530c12053c27780b9009600a40018885072a372444f88ab117224d4038808908320fac07a80e8829f2aa407f8c33088e00a44ea821d08ce113c07f8dd90096314c3048da1027e00a40018395113e24d40388075083202e47e382250a3e3e7c356814f169a2d443e688390f2e2d3a553c2410db127560258aa71685111e07f804b155208740148c3316b219e422d8c491aea0bdc1df8cd30c12111c2228c9713a9111e10e80ff15522d6422d80290096334c3208679044a22146db4445888e05142224db792fa226c07f804b00e63f9c34f4b5d872a2d72669c6410a163fe25accc3301fe012c10e802916b20efc66986091b32368411b9003000622ac048808b02a202e40e24d9981fe012c123867d000617d44c685ef1f8d334e61980ff00962aa4629c41f18a52d666198e00888f0d1c2db844588e211142238e8e9553334c5ac8679043a03fc025822d1b6e3664554844f0442325c31d86550fa21a7440f897c9553334c5ac813f045a03fc0258aa89b6f03fc025802915b1366609f81231b31334e66982f716b219e410e80ff0052012c6198db71b7a325c70083bf0c12275627789d50172380e12080031156263404486d102a21ff41d14e0181fe376602580290b7e3ba26decdb7186603fc0258b59043a00a42278d750c1236f4819893d1362106481b8dd18a261e5c2be4dbd8cf203fc014863f1b771c1c7614b5d9152262c33c8b5d01fd35d60258029027202ec6ba8ee89b6f30cc07f804b0052145c77084949017202c2d141678286059a6bacfd300e1334e6248b58992f1b7436f8f6e989303fc12380510cf200a48114b5d81162d7436a4c33890203fa5aec0b90c312d6610e8b069687012c123867d044e083259ecda1166f0bdc59ac2371d1d275607f84ef017217d210ec21d036a2752599c50b19a52c8628690729617039c757810095b3221445c49d5843a03fc23d8029009602f422b855b0bea27548058d7293ab27541149003000e3ffa2adc679048e156a553c89311e9283e8058070941b231c02485f4918f231c02882f71ed127561129088929b3684801421d81fe11ec014804b017a087409f8003113e22ac038806f01162d1411282271b423aca46ec0bd00961944038806f089e2d14113801f1b42376435c421d81fe02f4025847b0052000c45588f10116199412082470439235e11b8e9c918f08a42fa4819817a089411b8df7048e19f400f8b4511ad)) (q (ReplayFast.packedGroup 6 0xb6e0b58673034609a41b8871309fe045416d843f05620f2c0238f3b10ce07122d7c709057214e61738537a00a1d52239c16b1e090fa6239858907d112e629c8536895b158c73e83f2842f0904108401d839a085c00e43fb8fb20bfc3e343bb886e0f8a1b8c041087d02860a880a10056104c23c893d1162276a050c16902ee178c1b880a10186295c520836f15310dc64a782590161072613481a30ce61e0420d88971ec610fc1f181f503fe010402280470f6a1ec43b3876107760fec23a81c903be38bc7a441c98212253c08a80a302d2007409381c882131434084829f05560dc42f1812715950dc60e283cb18562de41b88c4a87f700ac44484128777068c44b87810836177c1dd426983461e0420d84b90bbe09a444b83bb88ea14342b189531c6a1042134c1a30ce609a4169c047087d09a60d184370972068c339843f03f61b0423b826919ea12c468d86ff10e109a623b8ae713da1b040d18673087e07fc0fd83e309720fec093874b04d21ecc725870f0ba22e441e38c670eca18e416986a709590b4e38086eb1a3509a6688886710ea21743c98d1f194634842d782d304d21edc51f88070fa622d41dd474b8a1a3442360c477150112e60d186730d8210fc02384b9106a128c3a544b9834619cc21f80470d8217842f188970e9612e425788290886143469b885b10e61d6c0e28caf0bb6122c49180ab06ba305a4d0c1d1047d22d645a89c0906b2b9c2aa8d1090532b842aa8cfa8eb72bdc2aa8d388e97280c2aa8a8a8d8334d40d184771a32143444b45d7856e2ed2256c6e71a350f1e158815101e604621bfc5bb0fe1068e2ba85730ce60f1c0d1837e878f12b43d241a38346106c23b84111c4e26342ba85730ce60f1c4e889d2878f179c37387e70dfa20d440283c7196912b620d8477082224d424684ad0cf2384a256c1a30de6274a1bfc6e71a821bf44e841a3883611dc2088e27131a372c4d689351bd215d42b986730f021d2c41488971ec60dfc218875b034612b437086e7091a1c143a887fd0d8e1b047518c1b1712175c129475b87c61e044d0848d0dce20144fb875a93431c1450744ad90523d8c218837f112e19cc2b985750e96106c23b84111c4e26346e589ad126a3bc46f4878103461b8437384ad0972123438287510ffa2684751482988ee15d42b98a731a310dfe33986ff091a106c23b84111b9626b43c087a50e0a1d4440386dd0ae615d43a58e27131a24d46f48f630862068e3c0837f091a1c143aa875105621ff44148873034605bc491809f1b8d068e06d80c314062a3c0d18a6890532bd441480db01862a42414c2b102de3bb40798b9886ff0f8c37f8d4115ea27dc2f3837f072e1d6e3688d45102e19dc3af875b0ca218e21bfc16f17321ffc41488350a0a350c65a80f3077e31bc3f9837f17563d5a55fc707111529ce33985730aea1d2c23b8a731502030c25c8d1b0dfe21cc42d848d1246201c6904a7388ee15cc57386730e96106c2088dcb135a1e0405c804701b610ec53986e70f4a123438287550ea20ac44038eed02de03cc5c84a7388ee28fc32884111b9626b471a89410f02346c25f86ff10b6113c2468d211b82201c4638f128e971b2c3a54a3f8dc21bec68d49d3883611dc2088dcb135a24f445885730f02274c01584890846346c37386c7091a1c243a849d3883611dc2088dcb135a38d44a085730f02274c05c80cb04fa09cc49587a5091a1c143aa875105621ff44038dc7013a346c3638c0a93a7315420d84770822389c4c68dcb135a24d40cd85750ae6274c0618a3f0dce346c6a08897095e25bc67f8f0908c219f424386d102e220145e14a3f8f021e9424683d50e0a248c507c8070ea1274e2b9878115022a4444b86e10dce3c242468ed70e0a09343a886c7147d274620d84770822389c4c68e3512821b9c37f860105021d2c784867d0da2201449188af818624aa3a5c477091202f45404637877e0e82316ceb501d507260e4862d0c6e1d2c6af829f055627423a5c74b101d18de31b862d0f3a22bc3bb874b85da1d2c4e94a0d93361cc24ebc59f09150d8e4618707053e0d8c148493f84920232496c029202d24866e589ad09a123766c983c10685231e15d87090ea922be160880f0f3a1dda1e2c2bf078a371a40cc6710df607ec21f40a78ffa1b74053453d8a1a14f240bc6791259200e36b86939c3a1b6a30cc4810dae387436c46038ffa24fc2ca8f808263034c12e81308ab708dc10f426181fe012c240802b01a609241ca85f51316099c7e3425d84c207a412e44ef81fe034c240802b0492109602585bf0847012c6dc433589e20ae4384904084cf1b7436c414f911e0ae4384904119a904b675c86d6825318bc31482c70a5641aa069c129029e03fc069816b04ce108c19a80bd084a141430484ef038a06fc2dc83cb029a1ffc2cf812f025a180c2388da110063a3a212c61908450cd621180ff009604a4240802b0669108e133814f01a605ac07f804b025200ac1df8345076b3b8436b4345883a107c40b426781fe012c0948481005602e41338335827e0a641ca8003110a24d444f88b9082a01c41f580ee84cf02e40a780d302d603fc0258129090200ac1df855b04ce0cd43048c09038204d41a2867908490d16240834484cf02e407f84810056099c60483458846368411b900281a7) (q (ReplayFast.packedGroup 6 0x56c186444182ae04f44bd81ab1122237a1bac37506f60ac415b82b90ffa12344b9430d82ae02fc015897b114e236409c81aa82b702840ad8606812f0284303809702b711d423c80fe812f36a41d5815b1b26216443580a10be6181c2ff830d08ae030c1d583a90882129425684b9013a027c04b8b03065e0d0410d822b1f620d445b044b988ae1b8453e44ad8186055c06c8a231eba04ac50844a5818603fc06c8a788883030c237859f0886052407f835381b2284a186c1391b51082e3838de483470a7c17287070521056e05081a30bbe36a430385f302b60eac06184870892110c10586e108ae13044a08e5b1d520d743f3420b84d21ad435e81c90dba089411b835d06a619f410586d484d318ec328841d08aa1d1c7d641c98d6a1af436e8225046e091455c41bd8dc2115c4a484c08347181c097c48909dd02863038da908360284047c47b04923dec04740a18aea15bc2f986071b5217fc09781a304d2028435d8779037a0724250830d0c8a3e8a186c30d089e118433c80c31c850c362cf8dc1004204e4220814b05420c34592887710de115c1b844a18c46189c3ba4441804204e40a582a1061a2c8a0e4c56f0c0e17cc2ba812f04d202843bc82b10bfe36a40d181bd083611dc0e4802d082a24d47078bb4837b1de41588477083611040de81c888830ac420d844086e3118414640a188ee217c431885901423d8c243874908860a343708cbd197e1c7c658428d8ca21ad2134c1a30ade04bc30384770aea106c2f98da90bfe0eac13483710c4e1c0c22082b106b20d343bc885f05190dc62ff8da90c0e17cc20d856f025e068c13483ab06e211062cb88c309522acc48086511b261a0440983fb91e627621b8cda90c0e15bc09783ab08ee15d41588359069a1de43bd885f0c461c1c146c29f15660a443418901129635f2134c1c9056e11dc0de41c992d23d6a0dec02d082a24f44678ed0834715bc097860708ee15d42f98da90b3a202438a84870d761de43ba82b10c4606f40d183ab07f61f6433e82451b7e1f1c36e82e50daa1c1c56941bd88ee21dc43782d90f8e06f41908ab30d6d06f61eb827704e21adc6bf87d11825068e050886b0fae1b84653412f8aea17cc3038da90bfe04bc42f886310b220842ce87c50f86121c23b80a107563c540b6c0551d1e08dc370845708de33da0b2c0551d1d04be2ba856f0c0e36a40d183ab100e11dc0b28f63025e32b20b2c41b100e1c140b6803308ee10c41d5880705ce059415c89011c1e252c48a8ed70fce0ddc1bc80551e1209040a880db0159068e403847703460ae44618ab3120219444ba41a39ec6143c68b416d805a147c15e8dcd0eb104be6fe812e82cb1c1c14d8957051a0ac43bc412f98aa0f5a080c3ab02760692050cca119521c7c655403f8c4600fa049c27908ae0eda00ec41b0f0219cc0d1826903920284091816502da11040ff8045003a177c2e5856b12a6255472688bb025e1284080844f094a024a097ce4b0f6a04bc353401d888207ec0b681a30142048c0e48673003a178416986ff15f10076220804502da05940d180a102460eec339826906e2072420d84b90f2606f400e44a58a163e3c1f944a182461284097c50b025d128602281230a7a04ba220c1a30ce610fa0dec50d1402128c57241038f1e053200ec1230f0215ac1698aef12a62be42868e4d10e6216c3c989b5003a040a097ca0115ca126456f4101824621c443a81bd02a2040401481030f2614345008af1094a2b92049c5cb024604d42da80e901ce183c286829510ce19543c98e230a6900767048e4d0052041408082b102a205641d081bd1b8e04bc049801c820705440b782bd0205104e450807105b7113c6e041a7826a04fc1e881c082cb02840d181230ce60dc40e487810836178c79e895312b225544ae8e4d114222ec4718ead02ca02e402384410272036c66d81a704e619540a89071016e3704024844f1d9d05960d1816504d102860d18269014205b40b2c1270bc604e40618a0513f6172c0b242d3940a1294574416d834619cc1694111932a1b6a00ec3a105ca198c00e40a183460eec339826906e207243c0841b02221d9c297843f086e07ec0f681f503fe0114023816d082638d44a980a10bbe158c28686a70f25028623c80a10bc202f4541416d82d2042673380ae81431d843b387930212028408a4111834619cc088844103fe011c0f6850b05b607243c0841b05720b3452a8c650932128c256411189fe195416d81110e6a1cdc15c8f3a822313fc16d81a304d207243c0841b0dd63b140888703057205b42ef8755135e269c44a8e0f0d82158a0b6c1a305b613fc3758ec504d2072433981110e0612841e8816d05a607120b6c1a305b613fc3758ec504d2072408884fd02da14c229cc02103ad128615c87810a71044632a87410fca219c43488650faa128408881c105320b9c7458ac7186e155461c44a185720a646178c29094230b2375c1a30f02106c3d385e10e120ae43ab89af134e22547078def0d8315ac072828e89ff0b6c0d186730f620b7c76a850d053e0ae461542db8ce6068c16d87b108e707fc21f42db8ce6068c3c0841b05b61104285804708e6177c22a84ac85b7068c134865505b613fa353c6551c963702239c16b08e6071417087b289ff19cc21f853103fe011c2e58ec508e5) (ReplayFast.packedGroup 6 0x1de42ba80ff098e1e843c08255049a13f43a5c4010442007c40d44fd8e0e094c33e824101fe11d43618609011e19144b2898b0daa209c27e46c38bda023c29586c3100a2022361c5ed0a5600cc2368609011e177c3a5847501fe106c2ba84e70852136427286450d86046c3bc81190a6a004c0bb892701621c1c40e8e5b110e386412087c30f8a37b44328b348d8711d401982b1058e0ec43ab870710d602c4120837d122e245448980a912ca271433c86c310ba21423a5c74b01fe106c4dc842890d701247f0805490cf1ee440e474b899a1d2c3c085ed10c714ac2bd484f91a60b1c06e80df0ef21afc2d1474b898e134c2f6852b0c121d2c404c1771ac51d2e04785df07621d2c4048d7d10ba213c4e288871226218c432c7070e39218e6d08055039a1f4c447824106c60dea42ec7c90f9a20d611b83b69013262c72d8de9138a213c3e487cd076e089411b804f048a39123a5c7cb102e3e14427405380aa014c412885a8bdb1d2c07f84d5098e134c2418475011e1ffc2fe846d0c122164019883508c2138c2f6880910b626b40298173129602b412086db0cee19f42138f0904a6411c3f54809811e1ffc3a580ff10b220d42308709098e134c24184750bfa11b42f688090eb2144c4b4885b8c9e168c3f4867f0d692026230803305620ae40bb81190ae2045406e8808906b023c3ff88590e121e0c41a83970ea6144c15882b920c120d63a580ff098e20d431d8645044120d604787ff0e9603fc23a89ad1296205c4d389090f061c244b289b71df63d1a3a5c08f0ffe106c214870910b21d2c41a4859924214c241ac709099a139426c84290aea15bc20d846d12d2118440988298c823d52409c49110131fa46f545318a3e00b4298874509291fe602783948fb310744dc47d380aa156a3dbc16f1e411ec64808de48f5b241c3c7c13f06391d6e2958169058604623abc03302a23a0c04d474d8e121d2e3c18ebc8e8f0484783474588361d0e23a80fe8e6b0a6c6da471b8b7e0222389c0e315d51c0609e87cd14322a7c7dd814a8dd7113c22b80a08d83147c24a8dcb135a231a2b5c04b027e15aa303c2e50e120aec14945ff85ca33522f9c479011115ae0378e87017a182229ac6450a1e0fda298c51f082d137e26f85a289ff09c41ef44fd8e0e143c14f812114161cba260c7970e35059e17c81668973014444244ad856e12a2252c28f05260a6417283c10745118606f8d5886a724f44678f06830b00ac72e415b82723bd2050c6511b81023e303847702b6023c6d485df06a6028405f84890056034c20d86d7127a38d4458894109861b7437086510d06091c21140a186a6181c23b815b0142023c2f98da90bfe177c230841b0ade15d40c2844f018604e425e8941128638d47788f950829061620d8477030a3d1c7a886850dc2115c31786871bb600b45e241858cfa013c6e4803302ee061408b81190e0a00241588dc1118618ec4c8446181a6121c2cf844908863d4411084010ca2007c09c86e108ae08ac061814914222c3c5a3827b01b50d4e0ad808f0be6181c25283530316034a1a9c4611b5204ec05082a102b6023c303841b0ade15d421881850e0a12b4061814706a600cc0bb81171a12004c7854353818611dc2448352895b11dc31f86790fa21d32252c46101420a84303847702b6023c2f98da90bfe18ec32886790fa21294069841b0aea1d340c244a58fa204ec243859d0b3e110c3fc814b08ae2d22230cda9024204ec0ad80a1011e17cc30385ff08c2129432887d1095a034c243859d0b3e365c0a58ab0895b056c3288679005a02840478607083615bc2ba8fa1126a384c40784a0894b00b46d4812102760284150860702b6023c2f984a508363e8449a88bb01cd129606987190805118609d82a1003e00840618147154a27ec4bc82ae8883107476c41bd891a0612050c6071b52177c23b81bd083a02820dec60708ee36a4061808f0be617fc2ef830d01a6106c2b781bd0dc2115c2608ddb128600047788ece837b19543d287e1037a38dc01f8dc50e86250431782951c6a221c6c881e3189e1104230844c837b130c25e86dd089e1d1204bc64f1b85023e3038da90bbe025c3d2815b0caa023c3f28e370e860ae43848295051e24044a58807018611dc0de836c888325a403c8dc50faa2f12047cda90756025c0ad85f30c0e023c71b886b0fc221bc3708477061a329a047c09702b617cc3038da90bbe11dc1868441083610c40478477094a263447f84f0894b201c3f38ed71e12030c09c814701b6284a220c3ab01fe030c0158440861b195444b818b890e110c110415b8c0e11dc303841d0c0e36a42ef80a182b638d44a080a082b710540008f331de6028606184550979025e050830d02b6025c3038da90bbe062a1bac6450a1e1eb21b5c6d106de1b520c5c18b06d60dd4481436b853e1c1c1b188c305220d841b5437591c2030c6ef418b853e1c1c0c58241048a01541ba8291110e241c5598da11afe156c112810086eb0734559888e8317062c1b5c0c306e9062e090803302a2062c1b189011c1e252c48a836b094a3fa41bb88070a56045c5598e72894b048415882b920790dae1b582ed0db2073402a86e1111d0dd614f870706ea0bb40e680550272223c0d584570dc2237c4a384c086eb0dd477f8290861b177c6d48607012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e402986091b42012c05d84270d721fac1128e871136229c04542c3807e0bec3d880f900a61824161808e830700fc07c80530c12023c226824703061b7c5218b6f031a2b0a0c1c053089a091c0c1803f01f2182404784ff0b360e242f687ff0f2e0b1c0a98b6f105a2dc22f6c0bb1491166e0298051048e19f401f82fb01f20e9c3fe859b1dce014c028824711ea23dc70389950d4a17b4045c4810056022a352c0530cc701441238481005602422f6c2470cfa01fc36d459b848e19f43318b63146e23dc03f811089ff00fc17d80f900a6182404782e50cc6382448384ff06422eda27fc64f09fe109c1db862f1ca20b743d4873a89ff0b941d487c9027a089c18d444d830600fc17d87b1075203e402985fd0c12023c27f82e505ee166c226864f084e1ae43e4813d044a3e94743444d8dbe1f3c730844d1841166e3c68da089ff060c01f82fb0f6203e40298609011e01e427f82c3084d01e601f82fb0f6203e40298609011e13fc01f82fb0f6203e42fe846d0c12023c25589e31d3a016c19b80790f1a394432782dd0f521cfa27fcda105871b7c111c45b017629f20c1c03f05f603e402985fd0c12023c1618247044613040c18da10f7a1fc2260c2f706061fd20c1ce9d066e1fd472887b9030512ae1808db28447091c25583b710ba368411b80bb027a286c111814a89571f2c36f844d953601f45cd42c380a617f4304808f0982054c16184ab089913963e586df184112ae2d087f5067202ec09c8a088587014c30484c102a60b0c226c0bb007e03e40478a43148e20dc4138a45149215c41c48118858700fc17d80530bfa18241618337029602ec09e8a0885f7136426380d28587014c304808f0bfa00fc2608153058628a451d82fb0fea0ce40368a0885f71ee43df8a49074e1ffc16342c38956014a0c1c2d9074d03e627284d301a500fe02985fd08da1824047824902ae00fc17d881d0f8a16843dc8183058603e422684c18176287a226c4d509022d9a161c18302ae0ec41248b8316ca1f343e5825d046e05241a3417d8902305201fc0530c12055c04783b1049211b40be844d05f6074c40e870f0a5616742d087b9030600fc3bd8481091e0b0c5b384ff16f90bee029846d0c12023c0948183025620141d882fb00a611b4304808f0252060c0958805049203e460c8b1f01c62b12226c08f100a18241d88053049211b43cb87a903a604a40c1812b05f60f7c27f827d158a2c7c0cc8a4885f72b5c65980e3167d05f6029860902ae0924236808f02fa04a40e9881d0e1e1ee43cb83b11b8a1cf4327864b0dbe0bec5c08b6504ea1be217dc2dd07be13fc090827f158504a60ab8805076209245c28b7501f313fc13881eb04bd014e029808f025215d407c87b10bda1e5c36684fd0bfa11b430482fb0ade148c226881d0242023c40283b115fe2b5c57e883707b61df43f58b0085f70bec02981290aea03e43d885ed0f2e1c3c27e85fd08da1824047844d103a1de425084c10e7e19746fc444d82aa16742d080f110b61b7c22d8b8e85f71824094805302aa023c40283b10bda03e43cb870f0d9a11b42cc859b161a207407887570ef20bec5c24053825217b407c87970aea13f42fe846d011e14ac23086a5089a015c02946a593321aea226c44d090611d407c84610bda14ac019808f0252201430483b10aea1ec436684fd0bfa11b4352864f084e1ae442d87db0fd605cc40e83db023202b41738c85042609bc10346a5900a19e436f8641102e262c0cd845b0d3e342c112881d0f8a3a3c1768c88889b03e423085ed0a5600cc0478129100a18241d887970e1e1b342ba84fd08da177c05880af013609040b988130dbe37b44ca8e5b123627141be885105621f2401f877a825317b407c87970aea17f423686a50a56234c094884f0026120c22648b58512079243ac7970e1e1cfa352c57501f21ec427e8609011e0484352907d0dbe116c57146a582720ecc3c68b89137e1a943cd47b18852138a3c6c6df045a116c3c68bc903f207cc11f478d87661b7c116845b193a39445e446c3845a363a07cc6090d8603e41588121118604e414f8f288953106c25484288d9b139c26a80fe8aeb136426380fe89fb139426980fe85f70b6427f40f9811e03e440286090d86055423682fb09fa2ad407885a1103a2b4227ec0f9056e1b0a17dc6c30242182217cc7c5103903e6361860902420be432280f90a1e0a7c3c6841b01fe131c2698475011e03b445c88991cb6268c40b870705f5137e1d987cd06350bee70c885d0e650be607c86c30c12023c21480ff08ea0be445c88bf1cb6205c275829f1e8e1c1c75342f9998e182207cc6c30c1203e4289856f01fe11d424a8cdd126903e617c81750ffa17b43bc857501fe02ac26384d308ea1e84361802d0e0e137c32282fb09fa1ec436683eb10ea1b1c63680f91a6d21d660b80f917c91b3636686c717c203e460247b1935226ac7ab46cd98c603e467f44fd89fa1ec436686c7133a0fac57147b1957a0fac55d44fd95821b1c57844df8bfa182420080210272048414f814905562a9217dc2e50e0e191432c82f70cfa18843d842f98ffa17b43bc857501fe135426384830d8600b42fe846d09fa0e9c172875710ea02b400284010cb20bec17c84de90eb1c1c024800700aa3f742004757801e3c7a27ec7fd0bda) (ReplayFast.packedGroup 6 0x11dc28d8c6886e319c437d435386a614c2020c37100810e1601f857886e303fc0668477018e10fc338867307021b9c37083708703346c69485431a250dc607f80c7019a10fc33986710cda106c23b80b906e212f44a081b31c6a396c1e88d930d06077c208887b0a2a1ff46be86f686e30dc429f85471a290dc668e85531a21010607f841b019a11dc06580b906e20e0425f86dd0dc200fc07f85790f0200743d2848d0e0a147c02081690ffa201c0d3829f10fe34248094381807e25044a18e351de23e84000802d00e205a40d3437181fe106c23b807b0dce12fc6898941128638d47788fa100021c4c038434f8a1219147f18f231d7d088e79a8578836725044a18e351de23e84000813f00e106ae775873c831f252c45f418d831a29ac536883d14dd06360c6884910822a6a0c6ca93107e2a5a0c3ca9910922a720b6c187007d04be018894e8257201c12489bc81270144788408f8cb6081203dc6710dfd014e33e87f913161b42020c70502d204641588ef8807f01ec029804101fe173401f808f090e16742c484430446138a03dc053008203fc2e68475011e00fc37385df08aa121c20e818f1bb61624367807b128200b430a861b1cb6141440286d080f7115437386cf0976186c1c8404182560904029808f007e177c20d856f008219f4122807b08121b9c23b84c3128238d472d84151e4e00b4404407b82560104122804f0ade106c029803f011e11d42e6807b1ec6121c218842f0b3a16242218615035619446e08dc91e250106095824100a600fc04780410b9a01ec7b18487085e16742c484430d0e0b0c0d5828d0fea1f4a020c05300aa04ac120803f011e04bc161804108361b9c2ef84770876024c00280250dd6376a049c0b7016217440d9861501b616cc2d8809319ed01060208047016104be0e6841b011e00fc37385df085e19a43388477031e182c36789f11282368430d86451cb63c9c6d2412b831a04bc029803f011e11dc095842f058605b42e6807b090e16742c484430d0e06ac328828d0d721fd411b416d811e00fc02982c30dce303c12988050db201e44c685cf03a620743e287b90f8623fc2c5859d1c6e21940b642c38dfa3c2437f425b80aa05bc12980ac849f223c66a418d80a603fc23a812b0319088e0d584588257023c01f86e70bbe10740c786cf1282186c72d812a831b04bc01f805301fe17342438687088616242cf859d011e138c0c681ab1e1208dc11a813f05421f343fa814d06e22cb437f8201055d06ae37386fd08ae1fc424e418d80a603fc01f85cd090e110c271812f0d0e11d402a808f0dce087c12988050db2262c0cd818d08ae25ba0c6c053031904be029808f007e1b9c2ef867d009e04bc106822b08ee1b544c98bbb031e066420d818d831a03fa0ccc4bb00d6130a0c7c455083a12ea0c6c5cd007e121c2218458830700b41ca412f807e23dc4ca84770257023c01f86e70da9014e029812f007d03e635c83b70fea193a045c48901a501e63738d2d1ada3052029c41b007e11ec04786e70bbe1b5c71a8941017a130a01fc60900a600fc045807901f2106c26686d7090200ac49e88b1009602ec04489ff031e299207cc03f05f603e4029846d0c1204ac0c1818d00a6060c32786250c7604ac01f80d308da182402580bb091e1c1c2258b5f166d063606980bb031a1ae409c834e831b1a04247418380a6182405d808f0dbe00fc04582fb01f217f43048a7714fa2a341f584e30f9604e454d8a170fe216840a4412b8c12014c05d812a82ff14ac6b1412b8c12023c1d9803f011601e417d80f914da27345318a610dbe35a4533408b89ce13540694079875200fc17d80f900a6182404785df011605441c5838f025605fc05d813d00f206ac1db88df044a22842b54079811e1824029803f01f20bec045838b071e04ac0bf838102a20ea42fe85df027a06ac46c8e091686368403c8e9d04ee0f820bfc17f03060ce419b80bb031a091c4a6418d941228a40368a3a83070edc11b82470176291c4138a4882ff05fc1db8237048e02ec521417f86720cdc05d8a7d142e01b4518412b807e0bec07c80530c12023c36f812b0176088c21484e302721f2c50b8339153504ae029812b048e023c36f803f01160e041c580f90c121f3c0bf87f300f105fe05d8a9a8257023c36f803f01160e1c1c7838b01f2014c23686091486308c3ff8ac303322c74095817f0a561de43cb84e50fe60ce2045c03f01f2182404781830482022c12d86790c7e1f2c36f818d0d8a093a0c6c7cb0fe62e6c54d818d15f5093e01f8183049e096c13883bd011e1b7c01f82fb01f2014c304822308521d2a12dc08b030609c401f8385071a0bec07c80530bfa1824047844d04b6368427f80bb07c20ef411b86b90c46192416187770ffe1e0c55043e187c20b74170829b01761c04527882d14a113fe31386b50d721eec3fa8336889b022c0c18271007e0e141c682fb01f2182404781ef03d607741f0844d09fe189c35a83370d7113fe04781830c1207ac0ee81ef011600fc1c2838d00a60b0c3bb87ff0f0602ec550444d80a611b4047862f0d020b0c3bb87ff0f062a845cf807f091e34c2161c08f0ae21ebc1e1408b830609c401f824105f603e40298609011e0b0c327808b04b607ac1f087eb176e109c198862f0e81022e327803f05f6)) (q (ReplayFast.packedGroup 6 0x8a409285910b12110c0b68457199507de00a84210452256c2734057802a10841148475024a07dc02b85df0b9a217c438848708860eec21c84110a2614541a784a104410eee00a84210452122423a86e108ae376c25d802d128205a471a8f350775015e00a84210452122423a812507aa121c2cb844300ae12bc22b8ccb097a10446648e270a66263401981691d963aa225ec5150a8e1e4c66744af8452005421084890872404416a44398c7e08a4244805708921b8433c89351c4e066c4c6845716363d621eac2290bb607121ddc0150842049422b8c9519a22e1c664835f0a2a145c3c986f683ef00542108229024a1b8453b81f719ce12bc28d8ccc83ef00542108229024a1b842e68487088607da0bdc015084208a409286e102f6173424385890886183c43b81f788ae33320bdc0150842049437084bd09ce0f541e883cb087213941dd83d307960f441ea8015084208a423a81250dc219e4439886110da1bec0fb866b0cce05ec3688cf3131a151c713841082f705ec0e68015084208a4092880709f6121c2e98ab3177113ee1f284490c721c3c14d82af0fa2310221cc0150842139c11481250dc2339c43086fb19d633b433387d108ae2ee421c8cca89cf005409286e10dfa178467344e5802a17841e583d1084208a423a81250dc215542af85490822389c4c687e7100e338c3c9886910e61f4467744bd802a108409285e3024e2b6a25ac139034d11be0248055045601d2236c12305a9114e28684e287d715442ae80e887d322f44a243bb940e12d456e43a38bb220842ce848a8453049407f822901a5022e224844b13c5005600a812501160054114c249017a012c11443918a1e0e1e14f87070f96397a1aec7a503b700fc2bf40a3807e15da00ac457002a015409280ff08ea1b8433c80a306ba076c34d87c9070e38dc3cb8fad083a249c71a8e5b1e6a1d247ac438783b6049400a80ff01460d7422b80550cf21c1c4b780a9091a26347ac86290c5e1a1c1b8cee3090d076e22b812501fe028c0ed897d06ba19e40f287030e0e138c32a879708863a021aec457024a03fc23a86e10cf21c2427d80a912fa263434f86d50fce0904403838a841f015430389e2836b0e444be4015802a049407f80250dc219e422b822b009e028c34f83e7130d005609280ff0dc219e400a80b908ae08ac0da80a30d3d06d6027822b20e9028e092863f0c82138c221846f0b0e0c3200ac12501fe11d43708015048219e478d4015824a03fc3708679002a02b42ed8457014606d438c84e30c7e2c6a0dac12501fe176c243841d08862ffc12281b502ed028e00a80a30159076e20e81da814725f472d8ea9048a23140bb4015824a03fc23a86e10cf201240098007002a005c22580a308ae08ac1ae8dff0d3e25f41078e09041a121c12285870b1e164c40f8fe4841f08ac22b867912fa261472d8e09114624cc3f38ed7041e1ff417283a307822f1c1e5435d8dc2190474c89810f223eb2092c6e108ee04942298c551ec60dc41f48cf6833f00fc3d284bc824b11dc370867908360eec0168fa11c4e263436a8241033e0fac236889701661f9c49a819b11d6049422b838702de201c1ae880506d238dc3e484d5027e08b418d446d88ee1b8433c841b077600b47d08e27131a1b54120893503360fac31f846d08ae0e2c34f446d88ee106c1dd802d1f42389c4c687e70ffa24d40cd8125007e201c402848d0c7e1b8433c8457070e1a6c3e487d107a221f21ddc3bb15660eec31f83eb024a00fc23b819f083619e438388e912763cd41c38f0c8777225c1f5819f08360e1c1dd412587d6049444b881908ee067c20d86e108ae0e1c68983bb005a145c6ed801d0aa634a21ddc679006605a405980af0482012402a8f191d5104965598124870f030c1c3412588ee106c0928897077600b431f870713510eee23b86e10cf20fac09288970c7e0ff436a824110320eec0cf803302ee02b43ab8007002a015c24384570b0e163c2c985d308de3f9428a8cfe87fb2afc4c5412590320fac23b819f0dc23c74059816f02ee049457543eb88ee1b8420d86d71c6a250405e83ea833f106c37080b9033e11ec36b8e3512820fae22b84be8703056449f419f870211b41f5844f0172106c3708477099a12fc4a089431c6a3cd41fe819f20250ff60cd844f0cf2225c709896f091a2acc37b438189ca11b402a83eb089e0ff402380b908361b8423b843f097e19cc4a089431c6a066c20885130a2a0e043a488970c7e3d62272c3eb089e02e420d86e113262eec83c44d58f92236c3f244bd8782220a236c3eb089e02e420d86e120f2013c73743fd85020dc21c5c22508d9067e1f5844f0172159c023838b01b60fac1f483fd07c61b8433c84bd033e13547d4810b07d6113c55988970081135637083eb089e02e420d84cd88ee00b425f8dd71f4112f622780b9083611dc25f8bbd06d512760198ec888db08b411582f7089b015410d43eb87160dc437084570172106c33c8477097e33dc4a0889707c318fc1c8c70703c90e2e06580b908360e1e22b86e108ee12fc4a089431c6a3bc420a80011d9d067e370838704f20a04139827d175a31741c580cb08ae08ac6318055043e1a1c23785b90b622cbc0cf8c70871711ec2448c68870f1b841b8804708ee31a424480db0dc2032c1b8845718c6) (ReplayFast.packedGroup 6 0x2fd44f08bfb0c7220e43af8bf8801f016437a800f007e01f411c81310b9e20740ab858b076e184c2ba825d010904c60078805026208a42ba413180fa08e4007803f0dea0164122880503fa07e45db834906d101f60078059075a0ba403e827104de089c09841578b9e219a098c10d03662eba03ec05905d2003c1228805087209dc1ed85f9044e2e8417c8ba6801f1bd402c8245100a003c138827700fa061c60f8ba7184620f4613822704e20f3c19c819d163d01f6007827d04e21bd402c824500fa0f3c09882f90bba176405980bb02ae287a098c2ed17d62fb451b883d033a2fbc19c8b1880fb003c13b827100b2091417483d5044e2e82007c80500b2063400783ad05d232ec1ea8c7e801f063437a8059048a201411c807d08ca0a0c12e800f030e32ec6a58bd500ce20fc6a78ea50fd5003e02c82450dea063411c828304ba01f423288050cfa003c23a8485007a03e46be864507f9003e02c82450dea063411c828300fa013c232844f0262106c007803d01f219141fa89271c120b3a007c059048a1bd40c682390506097413985dd0baa003c0e283b116fe026c0aa800d022d0a0e5fa83b1010901f611c86f500b2091440283b700fa1f7c40e85dd0bb213cc067827301a2055c5b6418d80b2063414187c505f216541854283831a0b9414186f500b20914402867d030e02e4027821111e223dc3c8899500fa113c232836f07ea106c73584f486df191436987eb10920c1e41e8cc480fb061c05c82390dea2edc27984f700fa0dba0c6c059100a063418382ed19090c1e02c88050dea21241768c90831b0a0c11c86f500b20c1c2ee845f07620634042445f80b21bd41418239060e177412282ed17d22dec1398a5b032a0632007c013001e09cc12e80ae860f00f440e81f701f21ee418388491082143c69e4307860e0bb46404307907a0bb4641428380b20eb4174843904de0a0c1d6830705f2089c086443985d20eb4122880517fa2fa41eac30705f10eee01f86170b0e18421a7ce4b007d0a0e1138bae8463399401f41f788ca194435c418d84e23c0a094c12917ea210c5fb4129908e211460e408581a20f3c141405b978200fa02ccf0903fa092440281f7031a02e402c83bb00b604a4042827102f904a623d8078810b3c2427a841b0902186469388491959016e0c683bb00b207dc4028f0904920d3c2ed8129046202141ea805b079e33044218cba84630164784834f0bb604a40c680b903ee0ea40e240f98c9e3b7a042c0591e120d3c2ed8129031a02e40fb8085079e0712042c34f0b26161c02c88051e12092404287f50f9a309c1388cc4810b0d3c2ed81f7010a161c2c98da1046206341dd80f900b23c242e988050492225c21c87970bc2119420f8c9b04e2300221cc1fd03f21ecc2bb434f831a0eec1a7405b831a0eec02c81f7100a3c24124805b04e2307c4218c2280b70eb40c683bb00b207dc402805b108633021eaccc304e230921ddcf09017a1bd21a7c059031a02e40fb88051e1209241188da1069e01f41b9c489091e117c27b836f9ec610a21a7c64f0d7204b6221848e80fb07f40fc87890f6a354c6a68c25109209c466140599e1201f402c8275031a02e40fb82311b423c241a7881d0f721adc1db80bd0c76194422784f5083604b41fa434f80b209d413881d303ee3c2424085d50bba37543b1834f16fa2e4c4248b94869f3c240ac811880b3063405c8f090462368474e821f017602f43e280590dea0a0c18283ce831b07dc4028f09049208c46d08187031a3a743e2881d0bb212046068dd3147906361248805030e09cc1388275031a1ee440e85dd0bb20d3c1d883ad03860cbc2408a2506a229721a7c48114c9061e1a7827304e209d40c38a70869f307c524828104fa308c4248bfc83ef201478482490462368401f834f03ee0da4327836f14920a0435c8c230dce13821b7c2311b423c241398275153a1ae4373822886d307f40fc87b50f122a841398c24869f00fc1188da11e1207f40fc85cf103a06cc2c587b91d3a183c13a86b7076e193c263850d0f6a1e242408d1483ef20141188da11e1202ec05e86050dea08a41a783b703ee03e413887bf1d390d3e01f82311e1207f40fc80bd04522edc1a4c7b50f1234340358bdc845300fc23284c709b2120420f8cde83ef20141d6810d03ee02ec03381b1167d07de40283ad19821b9c0868b8500fe32b4263806b193d06ce3e28b8a83272e9c0338b1e810b201478482490462368402d827104fa3a745208b6d183e01fc3e28c0d0bb2207202dc3ad1e123684118805b03262dfa02dc05b04e620145358cbb00fe329403ec5d9103a1674247405b82ae2fd410f808506e601f402d8ca5197629ac2ec848b01a1064e1d688051976177440e87c505ce31fa0bdc2990efe0a42092c8f1053e3ff2039c5870b12122a02bc60f007d00561148475002a1b8433c8489084207dc02b80b9013e115c25f8941128638d472d88871de2066c20a8ea90fce0004092807100e606cc09a822507160f4426a834906de0da471d4125802a08a423a842100ae02e437081250912115c25f89411c6a104428a85131cb61f9c75484cd013a07dc2f1834f090e17346738b8d05020dcc37d866f0ded015e0fb8015084208a4092817b00ae178c1a784870bb617345c68a75032632621a7c0150bc6))) (q (q (ReplayFast.packedGroup 6 0x31c2098c2e100d200fc15c852b0af101a623b800f00d205c43c484210bc21b9c0988ce91ab6339a098c6e70f121784098807b1a8d05c62f0842100d2003c0b886e70dfe339c44b8d2282e301a421085e100f205c433786730dce339a0b8c4210bc205c43c38d25112e33a20b8c64b08421784387865b02e203fc4f389e90c7211241b841718bc2225c33886e71a4501a603c815712b603fc21b865502e210fc339866900d21e1c38781810c1e16cc6e241818b9e172c3ba417180f2003c0ab895b01fe10dc1dd81ed0062031c02286a702e202cc057825900a905f6387864b0f2a37120abc1570262256c07f41318ce604c20abc78912b601a607f8069087e19c43738d2880d30eec0638a8715da055c67c84b108ae01ac0348d29179e2d3c35785b5037234bc3078ca91056173c6984157869e34542e585451a3904c623987b4821b16544eb40e385ca0bb417388d681a30734121830b13bd032e2958384812b1b2c542408583fe080c21887b50f122a5203fc1cb04ae073203ec2cb0f4215f203cc47b049225ac4c98e070056108a033c02b0849017614a8290807b1ee48264039800e3702007c00f0dbe00e401e827904f609bc03383ad00ba08bc17c824505da2fb2033c03d04de09dc13d8039001e1b7c5fb8245045e1f3c65f87b90fee161c40e403d8072003c00a86df007a019c03c85dd0bb201f412480cf016501f603e827d04fe3a4c5b7407d97ee2d945f98281016601fc51c407980ce00f401c800f0dbe0be440e87c31afe3a7403c827f04562e8a03cce9d04562e92033c03d0072003c00a83b101a2017417c881d0f8635fc74e822b05da2e8202ec3b10752074c2c985dd0b9e17642ea81c30166092402e88471082019c50f8b7316e22dac1bf87970a7e2d42033c24906ae3a443b1848117c501760598a4116da01fc606403d807209cc138805d07620eb401e805d075a0ec4007803904e609c413a81d3100a1b7c09a806705f220742ce87c30f821ee403c81cd04963a3c00b807d012a2104042844519122f441a881b1171d02561d88c8f06a20d345cd8c770362127c6a488471aa1021636f87cb1076195431c875f091e1204694407d889e116c5ec87cb0d3220ec32a8bd70ebe18e203cc6df04560bb45d8406784ea09cc12080150b9e176427984f5089e106c04a861904950176007827304e209d412086df177e29b4115805d049601666f6802b0c9900f601e85dd0b9e070a01ec2f9103a1ee41a34039900a003c36f8039007a09cc137807c807b00f4402800f0dbe09ec13b8c23198209141d6822e807b016400786df002a201403c80850492091402a821b007a28cc34c806d045a019a01ec805001e005436f806b00d22f6c58b827f09fa00f45ea83ad10820cbc5ef408582ae2e9a03cc0cf0502092461140679546292450e8249065e113202cc039100a003c00a86df180e342c124824504fe09ec14084fd00aa327c5e58a7f1a0a086c1d6884100ce343c1978b4a807b04340358a708073201400780150dbe098c01e824104920914067857500b2131426d8d2d153a352c2e0807915fa34fc0d080390b4e03142f588b712d901e600a80cf00aa131405880330dbe136c749841b202224f44678d8080b3003c00a803d0492033c12082450aea113c40286df0cf203fc23a84c90da2352c678898b033601e402c85511a7d01e602a81811d2a1f2466086a104ee086c116832480b3113c00a80550cf2201436f84750da2262c0cd896f1cb627144c68e270aea13246a58a9d088612143c087970a6200cc23080ad02d205cc1d8819d109a2d6c3e785b91c7100f6402800f002a1b7c01e8c2309b613240be80fe807b201400780150dbe09cc1388275153a33041d8803d0aea131c696805900fe2e7202cc1b116b62bf40718d3e807b201400786df04ea09bc5ed8059045609d401e824a80b3201400786df04ea09c46608d4b1082355474a844f08ea1b644c5819b12de1cdc62b8d3f01ca2bf201ec6df090234b2007c1e900b22014122800f0dce00f404280790b261654065827104ea09743b883b102e22e741a8830b1921032e4028059048a003c01e808500f21b9c0fe81e9184618043568771184e210460f85cd0ba2032a042c03d0262003c3738059048a20140428ba71846301c140815780d62922042c03d0262003c373880504e601f613a8a9d1a1601ac5ed407983fa1b9c03e871900f101f603e834f030e128c6a58275183d01f603e827304ea2a7424c8d0a80fb308c60382810932292201ec00f010a20742ce848700fa021440e87b90262003c0fe803d0d7a19440fd843b09dd04c602c81fd03f607e40f48aad04ee09bc21c408580fa003c3738059048a17742e785d901960214139826f08ee2f34542806b19ed032e00786e700b20914402813080fb003c3738059048a201403e85dd0bb2032c098c275050202cc277841b0c31032e03e85d90bba003c11881d30dce0164122808504e211dc5ca8ca71baa0d5c3b18c68810b1b9c60e8b6f181e179c749847b019501f6007823105f200f440e858b0b3a1ee403e808504de1adc2358650810b003c3738059048a2fb460e8c2105d2179c42083cf17ed01f640e87b90f8216742c5803d001e08c40e98059048a07f430082750d56180c03e846b07c618e43af848708ee30444238c0c80fb) (ReplayFast.packedGroup 6 0x201400d846502a9068640280d50fba011438a81a1009e209417682cf0c9e23c447b81550f2223fc4ca844f1afa11d407f841b07ea187474241a18b3a16642c5859300aa068471c812f01c21b7c120847512fa396c36c40d5808a00ec06a8645036608c40d080e10cf206d2118c00f075a1f34173829b04520f641ee820303fe08043ad843d083e142461e4229900a164c11482f90f72320a114ccc50f7e3212101c00f203506ce02787071fc10356022859d0b32162c2c981b300aa1c1c06a86790c7e222c0f2898b12fa37b436182411c710356383829f00aa07340d0888f075a1f3409f80d50e3906ce402801b104a119432881551b060ba41138e09120e1cd20aac67f0365011602281548397012c01581b0837319ec36241b1872a22a4449809112060d8a0aac04b00562014124848102aa1b7432686d882ab12042c9859d091e0924402804b0056006c0aa819d8c9a37b20aac67f08ca0a343df87b90fbe0b9c6454045809600ac2ce85990b16164c00d80450362113c4028249091e12040aa86dd10b6067480486d7007e24f427988b11f0d06c600d8805049212040ce88030dae186c49a88f907e906762c9859d091e03c20aac249100a006c30c80f18836107c13040458b3a162c2c9800f08b611c4124848f09021b7c6018cf704be07bc37c403b80760564025802b090209242df809080771c5400d804508ea201401680f100761b74264815500a6116438a804508ea00ec0aa867f0dba00b44028055033a0eb40d886d90da2090430f89e305ca0adc14989011206383c6e58581122a10641bc80f51e6d06c602a8715008a11d401d8155033a16742cc8593131a23fc7138cd910ca1fa43cb906682ab201400788250df2205c0e686850cce19ac4c58639033603841f1403b81e20114016880508ea00ec0aa8679102e26344c58e270336106407085170d2e38da0aac04501e200ec00d802d100a11d42ce85990b16164c007867f0362216c1469009007e13dc066809d076205540e583dd037106c633f801b005a201423a8593098e06c417c81b9040601544f1824104521b6c30f822f856e0b9c582829284532634103c8ff063d080e73a8d82837323b40d041b1805a201438a87c7036223b417f41b1875a06c46608307197506c600783d905b20b843bc8f6b0afd00ee00d802d100a11d42c5800f0f7e1ee43de81b103721f6c3ef9009075a00fc0f484f70d6635fc01d83d905b20adc1738c5a807700ec5fe8227014a3a3a0f4c01b001e033404f809d07ba052c09e8b02837316742c5845b08e21b7c68541b18f7a1efc3e4802d100a006c0d888250cf21b7c40b8055131a262c7478e270336089420c8fcf0d42145c22787b08363006c58340f1803601142cc858b0b26106c7b181b0808b164c00d800f01fe011436680cd09d213741d8815501e206e4097880503960f741ef87df106a07ac122825905c23b020e5cb8516fe2e043dc883d170506e62cc8593085214cc28b85e5172d011607f841b0b32162c2c9801b008a06c621485330a2e06c4091813f029a2aaa0d8c805003606c4412867f08ca19440d9c7df039106c62ce85990b16164c02a819d1c7209046f68e1d2021068602a819d8cfe0bfc59a418d900a0eb47808f7506f104be07f841b1b161e444c080e18c82116c33c86df0d863a6434f82ff0d0a01542d4404581fe106c38a859d0b32164c07084ad031a1fa40ce90670f2e19cc2858533087a145c02289f5025d067620d84ad056e13ac176903f12020a2c14a8406831b16742c5847101fe190400d800f02be00fc21986f909e5047632c857c822f20146f6881704921d0a06ace8d063101e620d857c80d3081c08a401b80d201e406a801b005a00fc08b8797002a2014373847700a6073402a82b7111e047414a828b1202372c7d084950263106c80e411d802a193c43a411780f2006c00a88050dce11dc08b82b70e0e39c40e68055111e0a4c48088871296241c36c835b0c661cd208bce711b41006e034807901aa04c400780330eb614ac0b481170232006400d82b1059206344c5811d11862404253837501961d743b2819d0862206c31c8677100a1b9c23b86d0833b035409880690a5601e40b48119007e3eca08ec52b007e04720c6c03f1c1e230c08e40d5826201e406a819d02d2046428982b903190356400807910b20ac406a8513031b11dc40087090eb2269c70789ad12963354173801506b5035603c813102d2063406a82b1022e004c00c82cd0e12076424e81a1134e383c00a824e834320040988069007e01e43938753112e1e8a0c6c01503190676400807910b106360ce82d7056206340988069100201e40d08ef70e4d068601f89f9066a1fac0d5419d8262200403c8859006605a408c81150a26004c00c814e831b04c403480790f521c9c4d38e0f1b09061e06180db152e29343908a948303193c3878ee482e31fac3288f30826304c42f383b100d200fc03c800f100a01ec37f80ff04020f7c65d85d90d1504c6034803f0bce04c4007818107be06340ff817101b60484169417180d200fc2f3813100f2061c0b8418d82422be20c3c1550172048455b41718262179c034803f0186048450241318bce0ec4034803f001e04c41ef8170826304c40c0c3b100d200fc2f381718dce32da098c5e700d200fc16c81310dce)) (q (ReplayFast.packedGroup 6 0x225c0af849c82c7195411982a50a71057e00d80ff085219541d885e50272049c2fb8dc080d7011430f861d08b601ac7e6879113021b7c34f40b580562212035c45b008a01ac4be89811cb61e446c5841b022d01ae38487070f2e00fc30f861d0d461a7c41b883d107e32e45e98321066232341448c5080c300fc0af4045808a1c1c30f861d00c21f2422d86df1d42341c4be841b1cb6045a030c045044a1c1c38487030c3a01843cb806b131a37b405a8d7e80d71e5c01f879100d5057e03c8d8a80b3012c124805880d706bc6c54061845608940304065809600ac1f3406188b6142c1fc89271cb6006c40286df102e37b408b8475049235fc31280d103c201840af81b2808b08ac38387090e06006c32a86df00ca1f2471b806b052a0a940228081022e263471388bd20d203bc09181271642155c2a2800716121b5c6bb40818e0e1c2432a80d11c6e201400d800f0836225c215842d03c2081403081ef0092012c0668251164d018600783b1024e0f7c56a40458e0e01943e487091c6e08ac32a86df100a006c09a80610272011420d81ee808b1c1c384801b022e2634001802b00aa03fc242804503260bf40b1832a80d71c0c38380650f9219543a0406580d6019436f88050456187c30e801b00da1a6c4be8e351cb6205c6f6811708ea092420d842900aa404409c8d7680d71b7c402822b0c3e187400d80b900d61a6c4be8e351cb6205c6f6811708ea0204120841b08520154058901100650196381822b0e0e195436f88050c3e187400d82150092012c032869b12fa38d472d8817022e11d420d8429202206746bb42158dbe187c30e8215089e1a6c71f8070842b1c1c00d87b10432085201dc5a10075086636f88050836045c229898d1cb622f44e280e907d6158442542158e061c1c32a88050dbe006c3d8819d044207be44b81930366092430c41b380aa35da0cec3b101a9064e15b90651cf503562f28127139606b2045c3ad0115032640082b90f0e1d4a045c227025e241c70488871752187c38e406988b60fe2022c069100a0114027808b0752091415b82ed1cd20b3a045c03b103a064c022407f848a201400d8c7b17ce20fc420825d18f213f463a404580762074402807f0e1e00ec1d681b3008901fe03482b7039a00ec40e88050e1e034403f81e10116032431c865d0cb60b2c0ce80ff090231aa064c3e313d6107c712408b801e18a46d086f903de19bc165877680ff051403482b700762074402870f18f2389428b8d450ece3712034c03b00360354402881d00d201fc045847501fe064c02a8d77076207840648cc083c3201400d800f0ce2136c37c8da10391064e402804f048a19f418582ed059e321464988f7107e2654369408b900a39dc06a808b028b1b74064c6df1b4208dc35b408b807601fc00d80d5103a01a406484831c4a022c44b8805028a0ec42f28cc109fa32ea0a2c055039a00cc3878169019a02b40c986390342086410a85a3028a0d1a0c9c3e3068a27aa064c805003632b469983b1107e35dc73880548117196c32e862900662014068801b001e06740458241048a35fc3e9805504661b7c1028cc101920ec4680408b8cba201401d800f01160c2c176825917e1022e32d8629100a003c04580ab032608dc10986df19222e741a88cc0833b201400d800f0df213240e441938c52201407c86df173a33046aa8357107631e43b28d5281171f4c36f86f9184501fe034803b103a201406a870f0036003c124848100fe064c045819d03c218e432e825f182a309c5fe8841107e307c2698c2283c312043438219091e30520cec48107ca123c4f9408b8902092401588050e1e003c045825f0cba0b243bb83c30f2e144c20c8e27131a205c0f08237068d022e2408c150116123a0c9c2491e1d01a601d881d100a0354007806904923c3c124804b0056064c0ce823683271c3c0c9874083c312040258135072a221449a88b90dae10642a6906883271204124804b00562014387800f06660e542fa89350326106412f85130cba0b241e140698e1e01a46e241659b420592034c01b001e035406883df19fa00cc1d4803b103a20143cb879503c201a41148da100aa08dc0e48d7709921ada114c41f048a0c2c1768bf1190e09640f6843c80d300ec40e880501aa006c0078465039218a43408da10132091418582ed00d22fc20f0c7950f2e1e0400d80cd00762074402800f104a1b7c37c80551aee11d42418897102e33c472d841f138a068442985a30bbe118c27b40d18e1e1e64731407f839a0bb403f80d083431c3c296850081c3142c3cb40d58e1e06cc1d6803b100a2074022c2e7060a321201dc71501aa06842cc85930b3a0114402803b01c21fa432781b30b160b9c40283ad027e053459f82f9166106ce00783d904061e6439d41a580661974164825103c104be09f81a481c304bc070847512fa396c40b403b8076011406a81a1075a1c542ce85990b16164c00783e30caa06cc0e6868500aa18e41738299027e053432d82310dbe1f3c37c822904062caa118c13f053219541d6801b08ca1fa442d87b10d7a1b7411281a5120e242c72d8887117a1c741458f370c3e0dac09384751aed06ce402801b009e0914412822708ca416436e885a834303543ee871503420f8c32a8155104a073434282ff0c721f1c3af8dc482ab) (q (ReplayFast.packedGroup 6 0x5a4066803b00aa02b40358641028e19e40c8403b808a0bb404588250c9e27643f588f1004623fc3178e84801f0194412806500360514007857502be00ec1d483b105a900ee03281450036003c231845d02be03240a389951236263445e88050482015401d80ff0366026c214813906f60df4093828501cd00ee00d815f0192051c4ca891b0dbe201412882410aea015424280ab0992055401d81a1103a386c2d18d4b153a2e7406e8133032a050a0aac8050572074c1be8d4b153a330463c8195079a0b32064c0550066011400d80b1015a05542428173131a38e44928461019206820afc4cb09ba03fa0aac0b1112e045a0a3c2411bd9051602283ad045a1c74746812e801f006c3d8805500ca195401988050dbe003c3178145076204e409385e501aa272c0d480b902a2026c0568475112e090422986d9031e03a20a2c6550289003e00d87b10caa003c0a2c1b3112e0882007c0650dbe19e440280550caa01141d88139024e1794007814506820cb44f18241028e37b470f80c8828f1c3c834818f0da505166d38e8f0e1e39b41948740801f0ec436f801b001e05141ef82010df22aba0a2cb3b09fa2ce2032c065120223cc070c9d900d7368401140658036119432a80450e3a1fac17a804f05da0a4c14882b505660a74402867d13b209147f088f111ee000c4ca80270da61ba437288e50c8d008e070806b008a008c4938931053e382444389d9052208dc172806502c90386022871d00d61f3414d82e7075a221c483813f063101ae022806b05ce038448b81450572074c803808b05ce3c041248055100a0eb41bc815104820554019858b0b4202b40f480b6828b038448b890b00d60b9c1d6864f100a00ec0a2815f120616040a38155056205e40a8816904920dea0bcc1190a560b9c1d6801b053204fc09780ef0632089428587c908ca1af20afc2e7075a201400783dd027a057c40e85870b2a0c140a58b3082bf0b9c1d6800f07ba04f46428e8b167d055604582e7075a201400d800f1e020de4120824902a2015401989e3016e02b47458485019a20741ee813d167d051e1d68045045e35fc112812e828b011438e806a81c3011403588ff0e3902067298fda80d71fac32788050036008c0358179124e03c471a8e0913b208dc07c81e10dae03fa011c023008a0a7c04082ed1ff62762040c01b0046020409b865102f21fbc3e48155046e35e407041378ca21194286811b88520882070c01b008a201414f81cd03ee35fc0708fbf0dba046c4c686d30db2186c71082e50902059208dc29f008a23fc4cf88c305221cbc15882b9056e223c3c48527001a004c08d40e18dba11d426786d91f26263400388ff111e0a42040c023100a011400d8645010208dc6bf80e1026e11d428781cb0f9207343228055111e38820a0c1dd04bd04de078853481c301140118645010208dc6bf8535008a19140408805003603c423a850f07f2113c41a86dd0db226344c588ff0cae07340228055018b223c6f240818cfa3e644ec4023900a006c32787eb039205e4227806b01e20fcc03f81d30102136c011848119bd02060e982b9100a011407c823705da276412288f11bd2249448a80c90ea60ddc01f883080ff1c3c040406b900a1fac32781c9003611d426480f91cee08da022c61d0e061c2438380450c9e01ac3f580c5124e01fc0bc808107f2113c0a3407f80fe106c022861f1b42091440289d911ee26540af86da80ff031449380450e0e01ac3f5864f0e121c0c30e807f01020fda062ce091cb60114383806b0fd6193c30f880513b236840a286d3046e35fa040c0e11b8901fe3848707008a193c03587eb01a200ec30f801b08ca0bcc17a804f05da064c40282cf048a020447888f51c1223dc6f488bd0006228c4ca8915005e009c6be86d308ea11fc23e86dd0dd21b9407f8bb7085610b41128aad059203141bb883f109201fc5c58c72818b01ac022870b0e1a1c2430e801b05660a1c0e781e7111a22cc0628141026e257a062cedb00de049c0624179803611940a3c805039101ae022870900761c1c30f801b001e0eb40458da100d611943d88805053204fc0c6841b112e020449b81b307ba051c2f281790d9a2ce20c6c13f0532114c0778581031a057e23a8c3280d7057c20d841f00d5063630f890f132604bc31986da82bf20141d687090076187c00d800f0102057c07f8485103a326c1ec820305b2310c1438c6082bf187c4028081008a022c6d082e7075a1c1c327870900761c2c386861d0036003c44b813f02be0f740c68179017213a426e86b50d721f24112831b120e242c486890f1c6a1e4445088e107ee0fd403785ad08a200040268417082a171c47389510a4217942a281ac831b04840db41798116015440282e7075a00cc05785e902f22074642415f81160b9c00d80cd03660adc0c68207122d02061248481100501ae3838709007e3392022c045045a0eb430e86c3130e244409740458e0e187c30e801b008a01ac41286df02be1a7c4be8e351cb637b408b82410492106c44b842900aa4044019808109ba02c20afc06b0e0e006c22787b101020adc0c989890246145c016806311963ac46e5845308364042040c82500d61c1c02c81630dbe1954022861f0c3a057c040822082bf209402a86df0f921a744be89851cb623846f681170482) (ReplayFast.packedGroup 6 0x58438482b90a2a201c3ac89af0b0207a42088ed7084206bc7e541e99b9623cc007848108ee05e400082cf20623f2a0dfc517005a12542408178835b049c7af416399aa0586007819c8163160445c867907c20302017c00f028e1f940b0814502aa195438485150572058c45c89271e8a1e043aa89a71c1e33541768fcb0cf202c423a802e82c70ae438489a5100e1d620b0c655001e00fc3d284290f6238dc6e2857d01fe13243888529104221e20a3c00f028e00fc3d284290afa144c818852a828f0b9c09f82990caa003c0a380e701de049c2a285590aaa05a4066860d0b5e06fc38787931b8a32343ea8e8a828f0b9c14c800f117216044438cd505161c3c3c982b1012e1dec06081608203003c7a290690f021e4c3818515057214da060c00f002a23d4487810113b203040aa87e5028e03fc0588931113203a4073850b052a19540138d64828f0054007810102aa243c060867908ea033c32a802f1db9033e7e6850b0f1502c602a8033002a03fc20d8d8b0caa058c215842d004e06940688205019e02c2097c6db0daa1ff47f641019326243c48188f50cf208b414c810105ce04bc23a828b06b20d5436d40c1801e0514093822d025e033430683a908d900be00787090a2a0ae44038f150eb20cd402a89ad135e269c0aa87e5028a252c2c08e0f0db641a42ff82411f19009e00a85150e1219e420d81e9035a003c15c88072062359c79f902f0eb205543f2814500aa06cc32a82e505de0bc44d689af1362372c3108581112a05e420886430c7a051c0739069005e009c23e847f0a0e140c14b862f12be3a3c4f1888d044a090437183af018209b20f4c41b08ea225c31f86f0835b05dc00a85150e1200cc33c9013009e08ac0ee8241041a23c447a8925117a24a44518fab035a07842c280af0a7a113c23781e7827e05520f0c0b9019a04e403741dd816641c405c80cd02be04e4093853d031e03a20e5c0150caa05dc01980ff014a08840e58404814b1c2428a847503a6005433c8f1d04a6029404f804f0456064447888f51c4e22f405488a316121a340d7815500e9074e4998e1f1f55073e59084530397001c0dbc15f015906a632a800900261d5c05b815f112e100a0d0c6551b8906560778045026a03347a1410f8e1e1fac83386550fd603443878465012e003c0bb87950e82195415282211b82225c216907104aa081204bc70f0a261e4c0ca81a1012e06a432a870f002a19e4087841b01fe11d40db88b9117e22f471a8e5b1c12221c450890b02f200040e5822d053204fc5d5806f00ea015405c819105ce0a2c18e868f06d5072e32a8edc83931f943068e9b07a21b74233887c836f06bc3f2814502aa41a20d7c299027e3cdc2ab80ee821f043c45c81af1c6a000420b410f802a19543c9870f036e043c6e287e5045a3cdc09385590aaa18344d08bd2836f00540d6895312aa38d470488eb161204040a2815501d106be3878793002a195445c88bd1c6a38244858b0901fe10ac21681010fca034439d82a5040a069432e82cf2049040600a822d1756404c08081b2835b2bcc0a341a9883e067400a8fcd124e24c447c8e351132255420b80010a16051c116813f1b5d06562898195034300ac2408513111210620cac1950e1e1e4c0fc81f103421f94153810e83431954769419d8f261c3c04b41958f26107c5a980ff08ea104449a88f91bd2362c3f086f31e12276440783c910f5064e10b80ac82c31f840b0419182ee00cc05682411c8a094a0c7d029117d0636289817988321d1420b415b883636446c6414980ea01bc22780b909ed043627b889709e5036601f8e27133e106439685130f45010e2328042817f02ec0ad4045824e0112039c5e7017e11e409c80d9150628540868073029105ce01f80b901860f4416a4155826a04e41e880cd1231051e0a280e90aca04d409c85df07a203345ab4145824e0f4406681690c1a0712058c24b0161050e01f813f0306419449a88bf092a045c6e840e5852a193c072873f06a61e5a08bc2a10a1e03ba078c31506360a543e4873a81d7143c56c80ee81c3113c22d87b080d70164214879108b63622034c6791f9d011609c80ea803718fc2878068801f006c022800f053e01ac3e5867901e218fc070896f1f9e01b408b8903110e16044cd80ef0e5a14343c08125807e10a42bf4117822e2634035800f008a379446183611bd9045e007806b01c225bc33c8fcf00da03c414f8045003623fc45e899f118603bc15b850d0852026a070c00f00d618fc33c804504c901ae007804500d60384176812481e3116c1c8409b8f9618fc399872d0a1a1e043c1886281171cb4040c03f0f0215fa032c513020901762868bb2801f003c02e804500d60204070405d801e0adc022801b00ba263408b841b10523a5c214405d801e011415b880511fe0a3c14a8925119219e4268898901521c3c3cb863b0e7d016620d8d8b085100ee02580238056224a007c805004611d40078e7700d5003e02c800e8047003c124802300d637b432b898a8047276447888251c4e2014007801b00ca03c436b400f801e011401d813901360bb404588250fd6193c4ec802311e218bc47f88bd20d2017466a81270f2e1cea04dc06b008a190404d80ff08363d52064c67903c9026e0228475100a19e436f84b28077003c01980450036))))) (q (q (q (ReplayFast.packedGroup 6 0x9e46d0891d09990256031800f01a611dc3738157017a02520abc1ef00c6003c06984770dce204410185e11a46183c0ab85b30d4e05f400f843e8407018c00784770dce27bc00a81ef0ca20f8c069841b0ffa00fc69185e70a0a05bc0168b951f4224d47138e0f131a1b4433b861f0cfa069c7ab8d1b05ca03ec14941ef80c6003c069841b08ee1b9c3fe845518aa10dc03d803f1a46179c28284cd1ade02f47138409131a2a9a0f6c4c909b6034a0f4c6e708f61b620ecc993027506ce3fe88f7132a04ea0d3c76d0ed218e20b1c52b11a5058601f89f9020d04c60df8eb91f99018e4078063005d01e60df8123126a22ec7bf406380c600b40b1847700f2143c3228dac80f3018c016816300f205840df81791f4200fc246813082c3058432887fd101e018c0b18477126a389c707898d1afa175c0f4416380c600b403c880f056e058c46189011b9605e428984a91f910586031880f028f19e431f80cb8e0e0adc6bd40b1824204e4073406380f2203c3fe802f0e0e0a7c03180010162005433c863f111607941358fe1126a262c45c89271cfe230c6f283610db611d4205840f01fe06cc29a8c5f1b0d02c60318001101e00bc14f870700f2153c14889011206129c4798581059e032c2868fe318be03bc3288169034e04fc42f868280c7203c017829f0e0e01e4058861b0cfa19e443581cd018a24044818dcb0b02018c0a3848d02c1018e253850f07f213e403180ee82c305e4095c513070902c640780790162032e24680ca816300bc38380b1025605e449a8e0f0a9e3792095c0b1005e04ac3228147805e143414f87fd0ca2051c45c8cdb01da03bc0b4813f034e051442f847711da1a0a0a3c7071c12221c44289d91bca01242c1412b805e143438381e51172266c78b40b1805e1434383863f0162222c0f2893513363c5c0bc4079901e1ff4015848100f200bc28688890dae10642a5812b028e055631a898a8257186c4688e5d133501e6406880f0ffa01e4289852b0256232c4964079891a00ac01f807902a7222436b412b890209244a582670255031600b87070189051e124813b89021b6a095c481049200fc6e5894b11221b5c36d86d90702106c33c80b9096e0dcc27a4111807e123443c40518c8a0544028802b0a1e13e444288bf124e367c1fb803f00ba054c1df829f1fae03ba060c6450cc619f42d588aa810f1ff433182470cfa22c40884073807e1f243e5880f1fe9017620d82c700ba04ac282852b07321f34060852b007e012c0158073010e3e4c6d888fa8257012c02e802b02032b640d740c18c8a0a6c383850f0276024e399892f022d017620d805d0a56028a043c707053e3a7c04d405d8836107c210805d0a262c1c383802b0c7e120433c8e2d0831017604382c70056012c04987071d3e0172049c421083e106c2868f93053e00140048885023e22e4022816a810f108420f82c70056203c37b8781010e03047e58d9308ca205407183b711e2089404940c180961c1c31f829f0a1a221450640878c461722017c00f005e1e4c0608385010e040415b81ef037d040601780c1010e005c058812b02023f342858927110e051c14c828b01da0ac40d64147802e005400787930fca05140f680ec820304ac043800f002e02c400a8655028e1f940a28155020104ae043802f001e005c05880150f261c3c1738145040619e43208fcd0a16249c45a80ec8183021c0178017001e04ac0b081d9056200540f781bf016205141038fcd0e460302103c7930e1e080e32a81551efd07be00b893d1276233c4c480c083db0a540d541d98256003c017809702cb0adc0b1c9891c6606fa0b0c12b0a26021c017800f05ce0a640b08179126a383c1458acf0562025a0b0c29905ce04ac043802f002e003c016809705620a2c48084a71f9a00540a3412b8a26021c017852b025603fc23a8161063e24046e5849482c30584043812b01fe11d4017852b005a144c00787e51c6e125423a82b7001e00bc3c98017126a24f471388f91c1e233c4c6904505263b4430f81c882c3021c09580ff08ea00bc295802d056e144c0078793002e0b9c33c801502f224f471388cf131a3b440e4412b805e14ac0168513010e005c20d8015085223bc0bc40878fc604ac017802b0902106428986d70836092400b80150cf2003c3c988ab131a0584025808709f2072445f81ae82c3003c0178fc8825700ac071c04b0005035e01f8716805f0ae438480170cf2005440380e302c21d644d680d7005e005c3848807057205843ac89ad129612040954161801e14543d2803f0a2615f428a8017002a1c2420d88290851050649383f681c7201c28f82b90e121d644d689af1b963834496853081af19043104017802e05844808162802f193c00782e505da0b9c0f78203039a36847e5868302ca223c07186f3017a005c0a0825f1b4a07b40ec88070572035c52983a314b1080e17682e7046d058647989d9001e05843d287e10c9e395c1018dcb0a623c2400781610f4a00fc3f0864f040e11d423b88151f9606cc44183d705ba06aa103cdcb001e05843d2803f040e106c1114207801e0d72101c161001e1e9401f8dcb0056120436b8131083107c611b829909e204fc76341ef801e0b9417682e71f9608dc23d816483d336840078683046e1b746bf86d882c3252c6e5800f0c9e) (ReplayFast.packedGroup 6 0x1b0a029c0630f9a012402b800f102204dc14d805300d6034c2148789027e01b6383872f125e03ba035c137091e01867ab82e500bf04fc763820a80a701246d086510536015c23280630f9a003c35f859f0b121fd435e8235027e05341568b2c8093018c00788110092106c069806100a600ac025848f053e143c225844900be01ac59b813f01d501ae22d838680bf0124031800f00c2014c015841b01a611d404389d500a1014e030864500c6003c024841b01a611d420f803f00ae1ff4035807b053e143c02f8143005a207c7a389c7113622e402983f901de1b74227806d03c20d2a03dc00f0002013c7a38f570e0e2e2414d87cd05ca0364485878e80bf018c0078049083e017a030c063001e012420d80d308ea107c02b87fd0e1e1e5c030848300d601ec2c68085009e027483381430fd50276031800f102214ac427408586023d5a03dc64f0f2e00fc031800f102238942be85230fd101ae00786790dbe116c32088171316066c34f8e9904a60e2a030c049083e1e5c031800f0836034c23a87fd005601ac40b898d0f22389c80f806080d7012420f8063001e106c0698811025a123c224806b039a0f943cb803f0c9e069c2be406b809619f412381b3041a2aa45a182250c9e1fac35e404990aa0124035802d037e04c449a88bb0ff2018c0078b551e8d01ae024805700c6003c1638177006601ec035811480f702143b4804900c6027409388c100f50276031800f0cfa0214289803302ee0b1c02b87fd012b045406680130eae35dc12084750d262c22042c063001e202203dc67d0a16179409c80cf01d222e444c8e0912ba2ea42b687eb0f02419a035c50b001e05dc12990130eae3d8c36680cd0bca3382024c8550092018c007805f858e14ac8304049805a012402f8415126a24f447c88eb1162362c77487f900c6003c7a38f57027a2e241d982e509be1964387864f01e1017e024805700c6003c23a848101a6017c027825300f619e4035407b80c6003c129847501a600fc6d08f471eae12ac1d982e507260e0c32c80b309d201ec364812917f101ee1d9813d197a2cec65b8839029616ec65f405f8902012403d867900bd01ee031800f08ea034c2408049005a015c03d825300d63d1c7ab813d1712000c1c9889f1f2101ae00786df0c820e2c035407b80c6003c23a80d300ae01ec36f8641045601aa03dc4810092017e01684f9103e048409c88bf124e26ec02f80e6809300fc02b8063001e012423a8481019a05bc059838d1245017e29a804d8e1e0392024c02d0ffa105449a8e2711f226346c5804d089e0fd430d863b0c8a1b6c38787970482371435486b30ff23724024821e809b00b4031800f082a389c4c6803f00ae1ff404285a5012a03340b7809d1ec6017c510807b009a29d42e285eb12ce23540ae4095805a105404a893c810b00b4031800f082a389c4c6893d007e015c3fe80851ec6025404ec0cd02de13cc05986dd154d02160168415126a23e46c5893d007e015c04a80cd09ee1b740424095809640ca042c063001e034c713898d007e015c35f87fd0db21b4412086770cfa12ac03d80490096156c4f1848305ca149c08e407b830624d202fc02d082a389c4c6893511f2015c3fe80b909ee1b74368861b07ea017c0c1405780c6003c408847700f6121c2c4844300ae0214061809508aa10747b18ccb0bc214146b789351c4e23e44c68e050c550256031800f00f6122404280c302de02e44088487002a1a0422584770dce1ff404a80a100661414056825b0bc2090433e804f0db641644c98bbb0331025604280c30172018c007807b091211dc37380150ffa106c2108fb50a0a00140168156810b01ec031800f1022121c22180150d0216242cf848908ee1b9c3fe8095010a179c282802d013a028420d8fb509c60084029829f1eae3d4415684c1027e05343e68b2c814300b423b80151f42389c4c686d10c3e19f47ab8f5105ca0a64482409d88aa0282042c085083a021420d8063001e005423b826900f620440c54085812a01ec031800f09122044243858900ae021404e80150d0211dc37387fd098625044a28e351cb622f420a86d1005a19f416385051ea240f479b409580f6018c00784891022121c2c48057010a027423b86e70bc2108426189411c6a077c20882c707e1021603d8063001e204424384430dce02545498a7b08aa03ec2108a75112e021470b40fb812a018c007881100f6121c1f280150d0211dc13489cf02fa295c0d38a8f088629ec3738a93089612240b180fb03de289c31c839b0726196c5208f5714be125c1048a2e82c71154031800f02ee00cc0b18493001210bc46641ef88ee1ff401680fb144e0e6c1c980530b8505f63b5876f0c71025603d8063001e204424484770dce1ff42f085e70a0a00b404a815780a6096a04ac48708861b9c0028095002a3ed45a280a1883a133204ac0151ec6028203dc063001e11dc069809500f619c40fd8275050210fc01f8157081202cc54185e702dd055e031800f01a6025403d81fb0ce210fc01f827f050209ec13a841b08ee1b9c00a87fd005602f430c8a8307fe28b45328da120060c4c188830f108e3a745448a1314962a1c2dd84c10e6d0256031800f002a07bc32880d3083611dc37387fd012a07ec0fe843f007e080c691802b017a179c54283ff0a0a)) (q (ReplayFast.packedGroup 6 0xac714401f803e3c4a0aec0bd02e50516091814482af094c10741558a3e35720a1c22b1f6104ce09181ac812f025c29541318fca067a041c51f05761c243ac89a7005a373c42c89af1c1a041c0418394825b02f4204412986ce00ba08ec03f1ea5044e31f8ddc82233bec017410f80160e92086c00b0221040634a803e81c3115c07040fb8a16114a078cda10fa503ae285853c81cb142c59040df845a2e2206cc00b0eed03560058e4e819f002c3ba409d8906124204ac00b0ef101ee49e841d1be100de163802b001614ac44487790dae01743cb401980320b1c01b802b01c618d44558935090210646b083f0806f006401e864f058e04fc005817700662e2403d809503f207cc16e8dc707420454129800901ba08f41848103006e1efc58b882b162902565c4803d0c9e04fc62682a71e5e008433e804f175223d445182db00e901ee00c8177058e04fc14a807b189a3cbc33e8ba911e21e4447f88bd1bc2039c6cf903d0a0901ee0bb803d058e04fc14a800b0f320b743bc8dc70a56094c285867d00c7197c5d44019827e00640258095090201ec6d18117007e1e5c031857e812b012c14a865100ae01ee40f88b880af1204025813f01ce048c02b80638836372202bc03f01a608842bb85d30259012601f841b022500f615481f30559006614a8b89007a00641f1813f03064194016881f126a22fc44d81bf02f203bc03a803f0a2635a42bb8fa1085100f609f8295001600040278f2f1e12094c11a8c4d03fe07ac16082dd1b8e1e7c0a8816f02422c2a00cc13f103e22e46d18117007e1e5c01681830af224d40c6400b80c600f433e800b0e0e006436f863f0f9608ac064897d0d3900660058057009204dc031800b00ae0124007809d08ea034c21487890836006403d8177058e00f4027867d0ffa0a7c04a8513081e06b427c89e4812b00cc06781270129033e2b488ad01d9027600c807b0066018c007817700161c1c163803d0092015c3fe809d0836033c7c980090229033e31f898f102d0276031800f007a19f43fe80570092002c00c807b02ee00cc04c898d0db6090440b813711e22eac44f82c7009e027445c8e35110e104410585130412047c0f08756813b0064031800f00160a7c03d817700ae065407781390a09026616380879c4e3d9a03dc0190016018c007803d0cfa1ff4240824700ba200a00cc03d009e1ff400c807b00a5006601e804f003201ee0c1898a8033018c0078057009201ec21480d308ea00fc005803d009e19f43fe88170da2119436e829f103e13dc45c80b10199002e005879700f602644c586570132262c6f4800b0ebe1d8402486550e1e00f40278063001e19f41f180571022027446982410032083431c822b010d0266005875f0ec2012432a870f00c6003c01e867d07c6015c40887fd00a60274469824100321b4c31c86df010f1a0404c400b807a021c016800b037e02863fc89348017002c02486550e1e015c031800f0d7e1ec471b84651c561fda043c03d00160124031800f0cfa015c40887fd058e2ea447b899500a605dc01980870eda028412081a902290286019800f02ee1b6c36984750dbe124404c811480a719f4123813a801700f4027867d0ffa002c123802303b1002e031800f00a60124387807b058e195402b881100161dec3148d57109e1fb46e2400b80c6003c029804900f60b1c02b800b08ca043c37a8239176d021e031800f058e1c3c01e867d0092015c40886bf0ffa0274469877b0482037c06e86290da6355c36e86df207101ee01e804f00f300b4035cee1037d002e3fe803d009e018c00786df0456416412080530e1e012402b88110d7e1db400586890b2e120c299817703b9002e36f865507c6003c31c800b0caa1cfc6e28dc1067a07b44ee40538092195401e83e300ae018c00786bf007e10a43d882f308ba10142be86890016069a01ec04900ae018c00786bf00a61c3c32a806b00f6015401e8687010e01e401f84290f6238dc715873f080a15f43fb8527067e002417b8175026501e6031800f0092014c387806b010e01ec02a82530dbe195402b87fd01420bdc06781bf00f224f409c88cf02de0efc4c482b10739033e03d805500c6003c12987fd00ae014c38780490caa01ac36f808701420bdc10d82c702ee0e7419b81a08143003c09f807902ee00cc05680b9019a0ecc06a408780c6003c03d806b04a6014c02480570ffa1e043cb8761010e02760bb80330352234a043c00f005a06fc28b893d1c6a389c4678953131a35c440b847501a602cc20d8e49019900f603d806b0092014c32a870f039a0f8c02b8063001e1afc31c875f007901ee03580630ffa00ac02584810c9a205a01ec655001e094c02a8f51043e1cfc6e281d1007a1fdc2db823f0ee609ec086406b8092014c32a870f039a0f8c02b8063001e36842f881a702fa1d7c03d825300c6003c02b804900a61c3c32a81cd07c636840d3817d0be21d7c03d824108ca1ec43fe802b009601ac36e828d0fd6040442a407b88ca1ec432a8dc11b4200140048007166e278c09f839300f2047a035c48102aa1b62029c04900ae018c00787fd00a601ac7a3865108ca368411b86b9166e400c36e80070c32106c7c9406b80c6003c3fe86790dbe18fc2d58981131a01a440b86d3090209041c5405380c6014c33c863f036a) (q (ReplayFast.packedGroup 6 0xcc02a800b0a5601741638b3d04a605dc0de8505012a02b46e387a10311017601e80498a56003c2468384807b01540058707007a0ac415b8b3d01be3d5c1298067027e0b9448188870b02241c6cd831502de0ea46e3403d8e0e0154005828f1206221c7068907131200fc01e8b3d01be3d5c09f82e5062a0c741d487c90f9a3fba01ec707051e240c70689891202252c6e58005001a215c016800f0252123423b818d1f42017c01e849508360944618851300f900360028da1001a012402e8f51056e153c38382931202240c253894b1c1a04a41ba818c80cf2b3c44e405d809200343c0800500ba11dc383829b0a9e0c7c4828901083610846e58feb0929017e6d0805513c60b9401680050e0e0a6c15b831f120a240448184211b9638342c084951e6e03d40b0405d801a3d5c383829b05ca0a44443890700af0a6c06f805f027e1c7c18e4049801a01543c0800b000a01241638b3d010a3cbc129901302ee025414d82351b8e14bc29584870f1216241e283cb02020abc0a5813d0bc62ca2024c00508ee003402a87810092017402b842110c5017600680550092001423b841b00af003c6c98005039a031448084a71b96251c1ba84110ca21a0c17a86dd089e12fc25d854702b90126024800d00ae027c05580670536153c02a81cd018a017448183ab0b0204fc07781c50a1a00fa033c00d0a9e01541d4805d853607340628887120e04fc18c871f02e9015e14d800d0a9e003c00284770016015c3eb805d10de00f461a8c4515920c142af852b12d1017602e81690bd20eac63e405d853600f46238c3b06be2dda02bc00d01fe0a6c2a7800f000a11dc01980550f02002c02b805d10f621f4377803f087e07d40ff8047055602bc2f48c3480bb003407f829b0092153c007800508ee069478487810016019c1eb805d04260ee461a4057801a03fc024800f034a3c2402a87810016001406a821300ae01741eb806783fe080416c843f0a56025202ec0ff00663c2402a800502d20f4c05780c7037621e437782050876194c010803d03ad015e2c5859301fe00cc43d887d0dde00fc0b6843f02d2031c0574049801e003401980550f02002c0028da101e2278c02480570b26162c2ce87bf090e21f40b6849c80af0c142f485950b3e121c05b4049801a01546d0821f046a03c414d800f034a3c243c0800b000a073402b805d093a0124324865b0cea3d8c217813f0a1a05d202ec0c307ae07fc16e80db149e28d43638a5080af0a6c00787810dde21b443b804901860f5c0ff82d905ba036c4fe8095030e157c2954049806605a41e9905301590036002800d00560124124805d02a5012623c8066801b012c0028781017a00340248225046e0a6c048805681f3054405dc2b1074d024609f818f0f55015e14d87070056403424480bd08f62b3c14780d3056210c404a8df70a26058c07989fe8093001423d802b0092108c0c188a88093003432887071b4209046bf84ed1d3a0a6c17282911206160402b400d800a00ac819807a800b00146d081a1001a08dc7a884ed00960122041c64f0fd603e40f686bc809300ac24080e30c6a17d44558935017202ec04886d7077e05441a2400d801a068408b80491eae0b94081864f026e020c00c8874826f06847ab830304a6021404e80551b42118480981770066121405684d72071012608b802b090218d449a86d70092106208bc13f053200140d0850b01de22e445f8e35110e129c14c841f1b3e1b5c4b8409389ae13a4069400d834200347ab82e51b423d440028815053204fc0498103084e113c0cd81170a16067408e87fd10b1045e14c80ef117222fc44384a712e20fe2081c299035a017a05ac23705ee2372006c0b5053204fc00640b5902a06846d0823705ee3f2c1e08d931b560edc1a1865305f60aac16f8882801b012c00288151b42024c081800d084e045c05a88b8801b012c40a81a11b420bec4418879071e002c1c683890706403c4f1800d1ccd040e04988150f02040c6d584270f4a0894227850b00ea3f7c07741038e0e06b432281171132268c39840938f921f8438381ad0c8a024a002c1a11b4211943288005102a3f2c14687c90fc204fc14c8707026e03bc45c8899110e268c399818512e100163288465034236840d88299036a037c7ab8085027e0b940db8963062a13f41d483b302de03340e1825b000a040a0dbc9071216221c45e820b1e6e1ec409181270066033412d41b58ca2119411081b38056106c0a941b18ca211940d08da1046e3d4459e82f509da07dc00387c90fd6120436e8f9303621c1c09b841b0f121b5c49a8e2712122634395861b0da906c62148f92835b143c09b41a98dba3c9440a41a1834219440078fcb027e005c15081371d8e06b20d0c1cd0342249c71a88870352107c36b8055018906a60d08927110e003c40a81ad1b2606a408641ad90ca005a0d4c1a1124e221c6c28016834f20546c98fe3021906860d080170c8a003c40a8d9f0a1e04343e48d9305ce38820d0c00f102a0ae400b87050c8a143c461829f07f207c4443844f12ed067e15e851f0eaa26b44d78dcb1c1a24e4298419b80aa094c0bb8033036d020e3ff8082833314548098b091b9626b47d5418d802a247a0c5c03f093505f60d8802e80fb00fc03e4175914a005a036c29f00d905ce00a836c82c7) (ReplayFast.packedGroup 6 0x16e285902c80ab00d40128015000219f4210802b01fe11d403180610a1a1bc40ce4035804a0054000867d084200ac07f8475009205dc042869100160b1c01a80450a1a039418680090ba6234a022c0150002013c210807d077e049c09c80c312560fa407440358bc2000407f8049053200640318c3f00b603ea012c049005605dc02281e700aa0f040a2802500160b1c1d082e5006a00ea012c0450112009433c802b01fe00cc0248177014a072c0e7829f0c7e00dc2c0844680ab00ac02281e70112009433c804900aa002c163805d00c6143401d405d8092037c14c817704a6066c6e383a707520b940db831480ab00ac02281e70112009407f8033009205dc05281cb039e1e143e8806c808b0224012802b01fe11d4019804902ee1b7c78e838b039e011402a800b058e371c1d383bf06420c8c09c8b1280ab1c2428a81d2808b00ac02486df1e3a0e2c0bb8299027e0174077800b058e22f46e383a712160ea41728314804b19e401580ff08ea0124285841f00aa3f3432087090e0e24c475f82c71132144c022802505320a24143808505ee3162044c02b01fe11d402480010cfa013c04481e7011a11947c980fb000e018c6c9814500be010c0748225117238240c8408d8056079c33e850b083e018c0a280e9117222fc71a84a708223f8c289851500490226000802b01fe11d45838085809e19f4024802b02ee142c20f80630d22002c163807d077e049c09c85e501d222e444c8e3512ba10442b685130f02025203ec67d1b8e0e8412082e5042223c447b8e271252265420886d50db6144c419882d026615b2031c299027e018a03bc455007e01bc0278049131a264c47f80a911461ca41df81970172248a037c2991752019e1758ffa80c30a645d48e531bc1017e05c80cd02be024c0938139076e42040744053800214343228060805706cc015403b812e009201bc04901da03bc093813502d60f2c02f402b8092034c244804901a611d4015803b0c6a240c4c989351152105420c8d610a26019c01b870900a619e449988e90c7e035a029c0010cfa014c0d487fd0ffe1d3c461811c80cf012c01584f9117e00ec47a8049035e15042a685150cca03a400582c7027218da02bc63f0a1e015a022c049008a3bb202fc60d0381017609f82990e12074c499898d117a3cdc2a280ee80ab190428580568093012402e8000809300bc024850d053e017c02a800f0cf2032400a85ab0c4222e44cd898d1202044c461820b06ca0d8409d814501d9018670c814080bf00bc02e80388093012402ec02f05da082c1fd89008093000402a802f0072012415c88c3120219e4310405788b623a439183f8806b082c14f850d0c5900c628b8398804b1e4c01786f6802f00a472e401181fe11d424a85310a2e2722006c18305a1001612a824d040900066d0801700ba3d4409f80851e5e003400280010836107421080d309c61acc3588469061a38dc0a685d9023a1ffc3738b5a8003001423b801700ba3d5c1728f2f046a36847a88f0904a600340e68025000202e4061816f04b600440198035006225fc6d2810f011d009614c889b1c6a221c20a8411051603f48314001800a11dc00b805d1eae0b946d08f51027e0a6406f8253001a015c0e6807700de113c22a8001082a24d470788eb02f600944b186670586067202ec005002e012c015848901a6106c1da4017801a005a02bc00d0c9d0156383802e807318fc00640258e120a6414882e50072278a011c02901c5003600680250572017451580250046015400681cd0a1a201c0888057029d0176006802500be24044a5805d0ca205cc00240578f0204aa012c05f1cfe26c444389071202228402e8651004a008c0198055001a1c146d08f5101be3d5c1298177027e0b940568057017214ec03b800905b5017e0118055039a082c062879a80bb0a7c0118055000a073432284550a1e017c1fc8e790189008e0118005001a00ac23c87d90c6a24d4244815b01a5008e025800d0572230c0118902807b00ac0334025804a003400282bb00fa018428c805d007a078c72a808c80c301f4012800d000a024401e81e3120239fc6e5809f00c226c40554061800a003403e8025012200f40f18901120616044488029009602f423c84230112090407a8f3700c102ae04088c6813f106c6c8409180fa0034002851f00b901f6006807d1202372c298408d8a3237d203ec0551b4207341278156804b0034002800f0f06009405c80bd0186094c12d812d006611d43604025801e0094030829b001a1c1403e8f5705ca265c00780df0f9a0a6c3d6407d801e009403087cd001a1e0c002804b08f200ac444841520320f8c071813f113e01b46b4807080c3368411b9000804b00343c1800f0e0a0014120825308f61ffc0f4898d1326249445e8e070ea61d44211808d05620aec289802502a20f1c08f80131e6e2cf202ec0bd009600a40ac82bd020e232c44885f2801b00340258005017a0174015800b00c2019e025802301c617d448188ab0482082c461808905ca03e2030c02b049205f202ec47b000900f614a829b0169003614f8055001a00146d081cd007a1c1c42b865100ba1084286805f001e031423b89011206221c4a5889513363bbc3988d9502d2186c0ba813f096a08dc34183d11afe21c4097405f80aa018459e405d807a)))) (q (q (ReplayFast.packedGroup 6 0x2401282b1118612d42098900804b000433e870900de0074010804f0026364c00284770fb21944013801f001201241e0803f080a00942b98f3510fa220c71380a6804b01240159060803f11dc01288c30562007a012c02b006601240bb89011b960092013c0490782001401f841b004e0ac4828801e804f1c2446189011cfe13e44d8840d0eb21d543fe89b28043001400e80010cfa1c24037801302ba364c02483c108ee013c01f802b02ee193c3d2813110fa1b7437787fd0bf61b444c6899300ee23fc05488a302e20c340cb81ab01a6113c152843100be3702009c01d08ee0004027867d00921ffc566898d132623fc49280031776004c46183970562144c20688af1dd9004e000867d0e120074566898d015218ec4c988a3009e000c4928e2708ee01bc002802b006601240bb87eb00ee00840048013080a370420d8897089e3cd40578ecf008100863ff8477005600cc0248177004200960aa841080431c240158033009205dc20d840d01fe1d6418682b10ba6047a00ec0010cfa1c2403780050092009c09c8021003a205409886450c61008600284650ca2046a00ec01d0ffe000433e870900de00140158033009205dc3a687eb0042004c01282bf058a042c01a8897086a10cc0578aad02be024c1db4035800a028a012c0130fd600140158033009205dc01280d3016e02bc21a843304aa057c04983b7155a0a8c1de87a905c5009606e800508c20124015817708ea0094043898c804b121423a87eb0c9e0274000867d007e1b6c0d482410eae057c1db86b510b618bc2de833b0e81008600e87ff000219f4384806f000a0124012801f05620afc1628759135a269c6e58e0f16120a3c0698295086a10cc0108406804b00ac019804902ee3572010c62f155a020a00ec41b160e00ac20d80ff08ea1ffc000867d0e1201bc0138139009e001401f8033009205dc00e8021004a0ac43f5801f002600d41f783ed006e37a477888bb00e203bc05c8285032500de3ff898b134e1b6c36887510482210c41b875702be340a01ac7eb005603fc23a87090002013c33e8005007e01240f286211116226c4d6898b0ea206a43c081491ad608940414027800a00fc024802b02ee00d2012c3970c8a1c92010c0010cfa013c00e802b083603fc23a870900de001401f80490eb226b44d3894b1142383c36d81a9052608240a4813502721bb200fc02b0066012479c401d88361c240028049005605dc289840d072a269c2bd85110231006633c87070c7e09940344005809200ac0bb8019000a0054000867d009e007400582c7004a009c031829f0e0e0f041d08dc705ca09041488e530421007600280150002013c33e801f08ee006420d802b009205dc38485150de201bc00e84110782364c49a8dcb1c4e383c77889ad131a01f40978897048202cc0968047032e10fc22786711bd5001600c80050cf20084013829f0e0e143431f906d006d009e02482c70075008600f841b00561c244148026800b006400f8049005605dc00088150cfa008400582c7004a018c02983c11b2610ac216804310f6371c11d879d00090096286819c8043000433e8019102a00ac0f3801f083601240bb87090a2a01bc6c980210a161434215842d08ca010c44b80eb1bd608ec83887a7000900860a283c101d222644ae856500aa177c3c088828033007c20d8049005605dc010801508ee1a4400582c700320114286870f0fd6419c1f8801c8043007c02d8021004a1b7c33c841b005601240bb8475112e026478e87cb0c7e26041c5869c804b007c01086df004a19e4024805b058e00ac01981772026013c11581dd0482083447a88a303c20422012c02b00923f347b187912026260474c402180b6009400f8049005605dc02e850b0a1a10ac21684650ca21fac44b80d101d6008402fc00520e10176000867d0092016c163800b004a007c20d802b02ee014c215842d0ca2017414f87070f12065445c8899110e07944ae8de700aa0e8428983bd0f6a025202ec001009e1fac44b80d100be02cc2c28255000a2ab48374053803e106c02e870700a5017600f8f630002013c02482c7005600cc0bb87eb00be042202dc025003e106c024802b02ee1c2428a87870d2241540cc8475135a26bc33e8621112a18ec02a850b0856009c286850b08ca1fac39c80eb0c5e161404986b480ab15a42b181270bbe00d606683bf0389009600f841b0056012409f802500160b1c00c86790dbe1f3c683805d17560184704897d0d850066024802b01be04fc14c8001003219f40318bab05d601bc285850d1c121c0c328890712c21d02012c01f083600ac0248709033219f4037401f809200ac0bb80ff08ea009400a80010cfa013c01a80550782364c00f800b058e0e846e382e50482084447888f711fe26541058793025d007e024803500aa0f0401280150002013c33e8421005603fc23a85150de2104449a8dcb11f2383c77889ad00b601f403680e501f60c3422785cd0bf6174c767887f0dde007a03ec515009200ac0bb8de71e7e391c15887fd074101b601580ff08ea009421085150822389c4c68dcb135a24d445d8de91c1e0054000867d0de21c2401a80551b2601241e0817700da0ac46fd87550ffa1e042528241025d01b631d806d026a40ac6f183270a3a270a036c0ef01d20a540998e2311f9) (ReplayFast.packedGroup 5 0x11e400380bd00790026001800d003e006c2148007001218fc03980050096001c14f801f0e0e40cc4d1808a80130014001800b0096007c003829f007e00a400081ad0ff213ac45488bf120203bc076820b118604d409c82e5056203cc1df81c7073e02e471840078006003400d801f05e60054002800d0006007c00d8e370fba1fb432a879705e610a43d880e1004615ec202845d113e149c0048007017e059a00dc005004200a4025801b0002000c006802100a20302010c0050052012c819807b00420014006801f00961e5c819893100b2076a010c0050006003400f8797007e00a4000864f0fd606043fc84b900fe0a5445488b901da03bc0908135077e07040a88662802f003406c80170562075200fc005009600a4035401d9206383400f401388ee0082001c0050016000c00782e7063e00bc480888705361c1c4c189071336004c0008039045a005433c87d10e5a1a7418e83170f021b7409e83a90c1a220200bc00d000a036406782b100c9004e0338baa8007000c009829f001a19e400a822d0e0e005c00c8057091a049200bc0050a1a1eac49781128027003400280030cf20054009803f01c21e5c00b80111b3603340b781c503b60f2c20d84290f9e208a008c005005a22e445f8e35094e05e402c85130021004e0028123037e34ec79b4003800a0004027813f17560bac14c88f111fe22f4001828b01ee039a005c00b001b00140098531126a23e4012800d003a005402c4025800a0004009802d014214c2006c005003a003401287050102067a012c005001a004c2988dcb135a00740c5402188820012006c021002a0014000801301fe11d4027800c80430014009802d0a6224f44678e27131a24d470780ff08ea007401f87f90002055c33c89330c4a18bc70987a501c200843a381c88043001445d8ef1027e35cc7bf80b902420f2c491401f800a0564014904e8037198400d4017800a012c09f822d00ea005c44d401d800a00740918352803b00140258029000a146409182bb020a13e44654013800a1204025800c800b01240158177000a05fc3848013002a19e4002802b006601240bb801d053e18fc02b81e50c4210a44cd890101fe026c4618483090a0ac408c811503b6149400480dd0f021014200872d0c4a189c23187d1101500763848013002a19e4002802b006601240bb801d0f6210a432a81ed02be066c07f840500de11d40038131015a1b7c78e401d8e12004c00a8679000a00ac32088291116106c4c580ff08ea24cc3fd4013800a0124015817702fe0004027867d000a00fc024802b02ee1c24037801d08ee004c6c9815d00421f643288027003e)) (q (ReplayFast.packedGroup 4 0x24322850f0026051c007800d001600140018001138e069a007c02f0011002e0078009800e000c006800b003600fc0048011003a01cc31f80170482094c0dc86dd0dbe0f047f94017800a001c0048011003a18fc33c802d0716005c0278dba802f001c001800b000a003400d802d00120bdc7a887b70c5218bc00c8121091a005a00ec00d0006002c0048015003600fc38787b11c6e19543cb846303da1cfc3f287dd0dbe20ba008c005000e002433c802d002209047bb825280230024320845b0cf2005400e81390c6200140068003000e002400a845b003a04e4090838b003600b43878797002208747bf804f0c4a3d4200ec0070016000c00d803f00120efc0b780cd0f6e070c17282f7026a050a00dc005037e000c00280070016145c0168935127a1fe446782f704a626246b880ba80130034003800300160014004801b08ee000433e802d009e13ac3fc8dc9117e240449a898b083a05e41798513053e068c84180310dce1b5412080b10f6d006e0028009000213ac45f801d024204e400d401d8006001c004803f077e0334491401b81ce03a414f800d000a001c02640098002013c03c8004800f00140048479000e0564014804b017a1c6a004c00d000a002400f8007001e123414f8707056e0a3c254801c801300bc003c00b0012) (q (ReplayFast.packedGroup 2 0xc004800d0016005c01680070836005423b8fa10002364c71382450cfa04344c685ee800f001c0018009000a00340058017005a03fc23a800f002a00046c982450cfa1fe4086898b0bdd003e0078017002618fc33c8009000a032c0074017800a059400440138006003400588151b260432008c00f000a) (ReplayFast.packedGroup 0 0x38017000200442144001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529136 : (runProg 6 (evenMask 217) (s529136,get4 s529136 0) p529136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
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
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h6 h10 h25 h35 h55 h76 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u51 := (R u55 (R u49 (R u35 Z2587 35) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529136 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3218,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1020 84),(R (R Z4744 u76 76) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1760 u106 106),Z5472,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2474⟩,⟨⟨Z310,Z3315,Z310,Z310⟩,⟨(R u84 Z1227 84),Z4877,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u55 (R u35 Z1996 35) 55),Z5659,(R u55 (R u35 Z1996 35) 55),(R u55 (R u35 Z1996 35) 55)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z534 u9 9),Z3559,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1487,(R Z5056 u76 76),Z1487,Z1487⟩,⟨(R Z2133 u106 106),Z5807,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2892⟩,⟨⟨Z773,Z3813,Z773,Z773⟩,⟨Z1582,Z5264,Z1582,Z1582⟩,(R u45 Z2297 45),Z3052⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3263 u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1074,Z4774,Z1074,Z1074⟩,⟨(R u35 Z1823 35),Z5504,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u51 51)⟩,⟨⟨Z340,Z3376,Z340,Z340⟩,⟨(R u10 Z1307 10),Z4902,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2038,(R Z5725 u106 106),Z2038,Z2038⟩,Z2758⟩,⟨⟨(R u10 Z566 10),Z3616,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1528,Z5103,Z1528,Z1528⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,Z2959⟩,⟨⟨Z795,Z3847,Z795,Z795⟩,⟨Z1602,Z5315,Z1602,Z1602⟩,(R u109 Z2327 109),Z3088⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3280,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1129,Z4808,Z1129,Z1129⟩,⟨Z1870,Z5549,Z1870,Z1870⟩,(R u49 Z2528 49)⟩,⟨⟨(R u6 Z367 6),Z3418,(R u6 Z367 6),(R u6 Z367 6)⟩,⟨Z1374,(R (R Z4959 u76 76) u106 106),Z1374,Z1374⟩,⟨Z2054,Z5749,Z2054,Z2054⟩,(R u55 Z2789 55)⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z3689,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨Z1546,Z5149,Z1546,Z1546⟩,⟨Z2244,Z5853,Z2244,Z2244⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z826 u76 76),Z3879,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1636,Z5370,Z1636,Z1636⟩,(R u45 Z2384 45),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3299,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1181 u119 119),Z4849,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z1956,Z5616,Z1956,Z1956⟩,(R u20 Z2646 20)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3473,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u84 Z1438 84),(R Z5023 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2071,(R Z5769 u106 106),Z2071,Z2071⟩,(R u55 Z2843 55)⟩,⟨⟨Z750,Z3735,Z750,Z750⟩,⟨Z1564,Z5199,Z1564,Z1564⟩,⟨Z2262,Z5881,Z2262,Z2262⟩,Z3031⟩,⟨⟨Z988,Z4328,Z988,Z988⟩,⟨Z1658,Z5434,Z1658,Z1658⟩,Z2452,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3238,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z4753,Z1025,Z1025⟩,⟨(R u35 Z1770 35),(R Z5481 u106 106),(R u35 Z1770 35),(R u35 Z1770 35)⟩,Z2479⟩,⟨⟨Z322,Z3319,Z322,Z322⟩,⟨(R u25 Z1242 25),Z4881,(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5676,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,(R Z2731 u119 119)⟩,⟨⟨Z551,Z3599,Z551,Z551⟩,⟨(R Z1498 u89 89),Z5072,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2150,Z5812,Z2150,Z2150⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z777,Z3818,Z777,Z777⟩,⟨Z1586,Z5269,Z1586,Z1586⟩,(R u109 Z2315 109),Z3064⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3267,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1085,Z4784,Z1085,Z1085⟩,⟨Z1855,Z5513,Z1855,Z1855⟩,(R u113 Z2511 113)⟩,⟨⟨Z344,Z3384,Z344,Z344⟩,⟨(R (R Z1337 u74 74) u89 89),(R Z4913 u76 76),(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨Z2042,Z5729,Z2042,Z2042⟩,Z2768⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,⟨Z1532,Z5110,Z1532,Z1532⟩,⟨Z2222,Z5832,Z2222,Z2222⟩,Z2965⟩,⟨⟨Z800,Z3853,Z800,Z800⟩,⟨Z1606,Z5329,Z1606,Z1606⟩,(R u45 Z2331 45),Z3094⟩⟩,⟨⟨⟨Z194,Z3284,Z194,Z194⟩,⟨(R u55 Z1149 55),Z4812,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R u109 Z1911 109),(R Z5568 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2549 113)⟩,⟨⟨Z386,Z3425,Z386,Z386⟩,⟨Z1387,(R Z4971 u76 76),Z1387,Z1387⟩,⟨Z2059,Z5755,Z2059,Z2059⟩,(R u55 Z2797 55)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3694,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1552,Z5163,Z1552,Z1552⟩,⟨Z2249,Z5864,Z2249,Z2249⟩,Z3005⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3890,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1641,Z5386,Z1641,Z1641⟩,(R u45 Z2394 45),Z3158⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3303,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u20 Z1199 20),Z4853,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1967,Z5628,Z1967,Z1967⟩,(R u84 Z2664 84)⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z3510,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1449,(R Z5031 u76 76),Z1449,Z1449⟩,⟨Z2075,Z5780,Z2075,Z2075⟩,(R u55 Z2849 55)⟩,⟨⟨Z755,Z3760,Z755,Z755⟩,⟨Z1568,(R Z5215 u106 106),Z1568,Z1568⟩,⟨Z2266,Z5886,Z2266,Z2266⟩,Z3037⟩,⟨⟨(R u84 Z1008 84),Z4572,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,Z2456,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1049 u17 17),Z4759,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5485,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,Z2483⟩,⟨⟨Z326,Z3324,Z326,Z326⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),Z4890,(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,Z2749⟩,⟨⟨Z557,Z3604,Z557,Z557⟩,⟨Z1514,Z5080,Z1514,Z1514⟩,⟨Z2157,(R Z5817 u106 106),Z2157,Z2157⟩,(R u113 Z2924 113)⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,⟨Z1590,Z5286,Z1590,Z1590⟩,(R u109 Z2319 109),Z3078⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3271,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,Z4795,Z1106,Z1106⟩,⟨Z1859,Z5518,Z1859,Z1859⟩,(R u113 Z2516 113)⟩,⟨⟨Z349,Z3390,Z349,Z349⟩,⟨Z1341,(R Z4919 u76 76),Z1341,Z1341⟩,⟨Z2046,(R Z5734 u106 106),Z2046,Z2046⟩,Z2776⟩,⟨⟨(R u109 Z660 109),Z3641,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1537,Z5127,Z1537,Z1537⟩,⟨(R Z2236 u99 99),Z5836,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2970⟩,⟨⟨Z807,Z3857,Z807,Z807⟩,⟨Z1616,Z5359,Z1616,Z1616⟩,(R u109 Z2357 109),Z3102⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3288,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z4825,Z1167,Z1167⟩,⟨(R u6 Z1931 6),Z5578,(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R u113 Z2554 113)⟩,⟨⟨Z399,Z3434,Z399,Z399⟩,⟨(R u20 Z1402 20),(R Z4990 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2063,Z5760,Z2063,Z2063⟩,(R u55 (R Z2808 u51 51) 55)⟩,⟨⟨Z724,Z3718,Z724,Z724⟩,⟨Z1556,Z5170,Z1556,Z1556⟩,⟨Z2253,Z5869,Z2253,Z2253⟩,(R Z3020 u51 51)⟩,⟨⟨(R u84 Z920 84),(R Z4066 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1648,Z5408,Z1648,Z1648⟩,(R u109 Z2412 109),Z3176⟩⟩,⟨⟨⟨(R u6 (R Z269 u2 2) 6),Z3307,(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,⟨(R u84 Z1213 84),Z4858,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1975 u70 70),Z5643,(R Z1975 u70 70),(R Z1975 u70 70)⟩,(R u84 Z2673 84)⟩,⟨⟨Z512,Z3521,Z512,Z512⟩,⟨(R u25 Z1460 25),(R (R Z5038 u76 76) u106 106),(R u25 Z1460 25),(R u25 Z1460 25)⟩,⟨Z2079,Z5785,Z2079,Z2079⟩,Z2880⟩,⟨⟨Z759,Z3767,Z759,Z759⟩,⟨Z1572,Z5219,Z1572,Z1572⟩,Z2274,Z3044⟩,⟨⟨(R u84 Z1012 84),Z4636,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1729,Z5453,Z1729,Z1729⟩,Z2461,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3259 u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1064,Z4765,Z1064,Z1064⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u51 51),(R Z5493 u106 106),(R (R u35 (R Z1791 u33 33) 35) u51 51),(R (R u35 (R Z1791 u33 33) 35) u51 51)⟩,Z2487⟩,⟨⟨Z331,Z3328,Z331,Z331⟩,⟨(R u25 (R u10 Z1294 10) 25),Z4897,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨Z2034,Z5712,Z2034,Z2034⟩,Z2754⟩,⟨⟨(R Z561 u76 76),Z3610,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1523,Z5090,Z1523,Z1523⟩,⟨Z2199,Z5823,Z2199,Z2199⟩,Z2946⟩,⟨⟨Z788,Z3830,Z788,Z788⟩,⟨Z1598,Z5299,Z1598,Z1598⟩,(R u109 Z2323 109),Z3082⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3276,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1117,Z4802,Z1117,Z1117⟩,⟨(R Z1866 u99 99),Z5527,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u113 Z2521 113)⟩,⟨⟨Z353,Z3412,Z353,Z353⟩,⟨(R u25 Z1354 25),(R Z4941 u76 76),(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2050,Z5744,Z2050,Z2050⟩,Z2783⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z3647,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1542,Z5143,Z1542,Z1542⟩,⟨(R Z2240 u99 99),(R Z5842 u106 106),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R Z2993 u106 106)⟩,⟨⟨Z819,Z3866,Z819,Z819⟩,⟨Z1630,(R Z5366 u106 106),Z1630,Z1630⟩,(R u109 Z2364 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3293,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u119 119),Z4837,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u6 Z1942 6),Z5588,(R u6 Z1942 6),(R u6 Z1942 6)⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z403 u70 70),Z3469,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u84 Z1425 84),(R Z5013 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2067,Z5764,Z2067,Z2067⟩,(R u55 (R Z2812 u51 51) 55)⟩,⟨⟨Z741,Z3729,Z741,Z741⟩,⟨Z1560,Z5185,Z1560,Z1560⟩,⟨Z2258,Z5876,Z2258,Z2258⟩,(R Z3025 u51 51)⟩,⟨⟨(R u84 Z967 84),Z4270,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1654,Z5413,Z1654,Z1654⟩,(R u109 Z2422 109),Z3188⟩⟩,⟨⟨⟨Z300,Z3311,Z300,Z300⟩,⟨(R u84 Z1220 84),Z4868,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u35 Z1984 35),Z5649,(R u35 Z1984 35),(R u35 Z1984 35)⟩,(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨Z522,Z3551,Z522,Z522⟩,⟨Z1476,(R Z5047 u76 76),Z1476,Z1476⟩,⟨(R u45 Z2084 45),Z5793,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2888 u119 119)⟩,⟨⟨Z768,Z3774,Z768,Z768⟩,⟨Z1576,(R Z5228 u106 106),Z1576,Z1576⟩,(R (R Z2291 u76 76) u106 106),Z3048⟩,⟨⟨(R u84 Z1016 84),Z4694,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1737 u2 2) u33 33),Z5461,(R (R Z1737 u2 2) u33 33),(R (R Z1737 u2 2) u33 33)⟩,Z2469,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u55 Z3219 55),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u84 Z1021 84),(R Z4745 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1761,Z5473,Z1761,Z1761⟩,Z2475⟩,⟨⟨Z315,Z3316,Z315,Z315⟩,⟨Z1232,Z4878,Z1232,Z1232⟩,⟨Z2007,Z5661,Z2007,Z2007⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z535 u9 9),Z3560,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1488,Z5058,Z1488,Z1488⟩,⟨(R u10 Z2140 10),Z5809,(R u10 Z2140 10),(R u10 Z2140 10)⟩,Z2893⟩,⟨⟨Z774,Z3814,Z774,Z774⟩,⟨Z1583,Z5266,Z1583,Z1583⟩,(R u45 Z2305 45),Z3053⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3264,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1075,Z4775,Z1075,Z1075⟩,⟨(R u35 Z1825 35),Z5505,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u113 Z2506 113)⟩,⟨⟨Z341,Z3378,Z341,Z341⟩,⟨Z1327,Z4903,Z1327,Z1327⟩,⟨Z2039,Z5726,Z2039,Z2039⟩,Z2759⟩,⟨⟨(R u10 Z569 10),Z3619,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1529,Z5104,Z1529,Z1529⟩,⟨Z2218,Z5828,Z2218,Z2218⟩,Z2960⟩,⟨⟨Z796,Z3849,Z796,Z796⟩,⟨Z1603,Z5316,Z1603,Z1603⟩,(R u109 Z2328 109),Z3089⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3281,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1143,Z4809,Z1143,Z1143⟩,⟨(R u109 Z1899 109),Z5550,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u6 Z368 6),Z3420,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1377,(R Z4962 u76 76),Z1377,Z1377⟩,⟨Z2055,Z5751,Z2055,Z2055⟩,(R u55 Z2790 55)⟩,⟨⟨Z700,Z3690,Z700,Z700⟩,⟨Z1548,Z5155,Z1548,Z1548⟩,⟨Z2245,Z5858,Z2245,Z2245⟩,(R Z2998 u106 106)⟩,⟨⟨Z827,Z3881,Z827,Z827⟩,⟨Z1638,Z5371,Z1638,Z1638⟩,(R u45 Z2385 45),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3300,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1182,Z4850,Z1182,Z1182⟩,⟨Z1961,Z5621,Z1961,Z1961⟩,(R u20 Z2647 20)⟩,⟨⟨(R u10 Z472 10),Z3475,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1443 u76 76),(R Z5025 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2072,(R Z5771 u106 106),Z2072,Z2072⟩,(R u55 Z2844 55)⟩,⟨⟨Z751,Z3741,Z751,Z751⟩,⟨Z1565,Z5210,Z1565,Z1565⟩,⟨Z2263,Z5882,Z2263,Z2263⟩,Z3032⟩,⟨⟨(R u20 Z1000 20),Z4366,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5435,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2453,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3241,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1045 u17 17),Z4756,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u35 Z1772 35),Z5482,(R u35 Z1772 35),(R u35 Z1772 35)⟩,Z2480⟩,⟨⟨Z323,Z3320,Z323,Z323⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),(R Z4883 u106 106),(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨(R Z2027 u119 119),Z5686,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2734⟩,⟨⟨Z554,Z3601,Z554,Z554⟩,⟨(R Z1499 u89 89),Z5074,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u10 Z2151 10),Z5813,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R u49 (R u25 Z2911 25) 49)⟩,⟨⟨Z778,Z3820,Z778,Z778⟩,⟨Z1587,(R Z5270 u106 106),Z1587,Z1587⟩,(R u109 Z2316 109),Z3073⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3268,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u6 Z1086 6),Z4788,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z1856,(R Z5514 u106 106),Z1856,Z1856⟩,(R u113 Z2512 113)⟩,⟨⟨Z346,Z3385,Z346,Z346⟩,⟨(R (R Z1338 u74 74) u89 89),(R Z4915 u76 76),(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,⟨Z2043,Z5730,Z2043,Z2043⟩,Z2772⟩,⟨⟨(R u109 Z648 109),Z3635,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1533,Z5111,Z1533,Z1533⟩,⟨Z2225,Z5833,Z2225,Z2225⟩,Z2967⟩,⟨⟨Z801,Z3854,Z801,Z801⟩,⟨Z1609,Z5341,Z1609,Z1609⟩,(R u45 Z2332 45),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3285,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨Z1158,Z4818,Z1158,Z1158⟩,⟨(R u109 Z1912 109),(R Z5571 u106 106),(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2550 113)⟩,⟨⟨Z387,Z3427,Z387,Z387⟩,⟨(R Z1388 u89 89),(R Z4974 u76 76),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2060,Z5756,Z2060,Z2060⟩,(R u55 Z2801 55)⟩,⟨⟨(R Z720 u74 74),Z3706,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1553,Z5164,Z1553,Z1553⟩,⟨Z2250,Z5865,Z2250,Z2250⟩,Z3006⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3891,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1642,Z5389,Z1642,Z1642⟩,(R u109 Z2409 109),Z3169⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3304,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u20 Z1201 20),Z4854,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1972 u70 70),Z5631,(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3515,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨(R u25 Z1452 25),(R Z5032 u76 76),(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨Z2076,Z5781,Z2076,Z2076⟩,Z2854⟩,⟨⟨Z756,Z3761,Z756,Z756⟩,⟨Z1569,Z5216,Z1569,Z1569⟩,⟨Z2267,Z5888,Z2267,Z2267⟩,Z3038⟩,⟨⟨(R u84 Z1009 84),Z4588,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,Z2457,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z4760,Z1051,Z1051⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5486,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,Z2484⟩,⟨⟨Z328,Z3325,Z328,Z328⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),Z4894,(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨Z2031,Z5707,Z2031,Z2031⟩,Z2750⟩,⟨⟨Z558,Z3606,Z558,Z558⟩,⟨Z1515,(R Z5081 u106 106),Z1515,Z1515⟩,⟨Z2189,(R Z5819 u106 106),Z2189,Z2189⟩,(R u113 Z2927 113)⟩,⟨⟨Z785,Z3824,Z785,Z785⟩,⟨Z1595,Z5287,Z1595,Z1595⟩,(R u109 Z2320 109),Z3079⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3272,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,Z4798,Z1107,Z1107⟩,⟨Z1861,Z5522,Z1861,Z1861⟩,(R u113 Z2517 113)⟩,⟨⟨Z350,Z3394,Z350,Z350⟩,⟨(R u25 Z1342 25),(R Z4920 u76 76),(R u25 Z1342 25),(R u25 Z1342 25)⟩,⟨Z2047,(R Z5737 u106 106),Z2047,Z2047⟩,Z2780⟩,⟨⟨Z665,Z3642,Z665,Z665⟩,⟨Z1538,Z5138,Z1538,Z1538⟩,⟨(R Z2237 u99 99),Z5837,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2971⟩,⟨⟨Z812,Z3858,Z812,Z812⟩,⟨Z1622,Z5363,Z1622,Z1622⟩,(R u109 Z2358 109),Z3103⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3289,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1169,Z4830,Z1169,Z1169⟩,⟨Z1936,Z5580,Z1936,Z1936⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z400 u70 70),Z3439,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u20 Z1411 20),(R Z5007 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2064,(R Z5761 u106 106),Z2064,Z2064⟩,(R u55 (R Z2809 u51 51) 55)⟩,⟨⟨Z729,Z3725,Z729,Z729⟩,⟨Z1557,(R Z5172 u106 106),Z1557,Z1557⟩,⟨Z2254,Z5870,Z2254,Z2254⟩,(R Z3021 u51 51)⟩,⟨⟨(R u84 Z921 84),(R Z4074 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1651,Z5409,Z1651,Z1651⟩,(R u109 Z2419 109),Z3179⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),Z3308,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨(R u84 Z1214 84),Z4860,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1976 u70 70),Z5645,(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R u84 Z2674 84)⟩,⟨⟨Z518,Z3522,Z518,Z518⟩,⟨(R u25 Z1464 25),(R Z5042 u76 76),(R u25 Z1464 25),(R u25 Z1464 25)⟩,⟨Z2080,Z5787,Z2080,Z2080⟩,Z2881⟩,⟨⟨Z761,Z3769,Z761,Z761⟩,⟨Z1573,Z5220,Z1573,Z1573⟩,Z2276,Z3045⟩,⟨⟨(R u84 Z1013 84),Z4648,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5456,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2466,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z4766,Z1070,Z1070⟩,⟨Z1818,Z5494,Z1818,Z1818⟩,(R u49 Z2491 49)⟩,⟨⟨Z333,Z3372,Z333,Z333⟩,⟨(R u25 Z1295 25),Z4899,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2035,Z5716,Z2035,Z2035⟩,Z2755⟩,⟨⟨(R Z562 u76 76),Z3612,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1524,Z5091,Z1524,Z1524⟩,⟨(R u35 Z2203 35),Z5824,(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z2949⟩,⟨⟨Z790,Z3842,Z790,Z790⟩,⟨Z1599,Z5308,Z1599,Z1599⟩,(R u109 Z2324 109),Z3084⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3277,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1120,Z4804,Z1120,Z1120⟩,⟨(R Z1867 u99 99),Z5534,(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2522⟩,⟨⟨(R u6 Z355 6),Z3413,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨(R u25 Z1357 25),(R Z4956 u76 76),(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2051,Z5746,Z2051,Z2051⟩,Z2784⟩,⟨⟨(R u10 Z683 10),Z3649,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1543,Z5144,Z1543,Z1543⟩,⟨(R Z2241 u99 99),(R Z5843 u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z2994⟩,⟨⟨Z823,Z3868,Z823,Z823⟩,⟨Z1631,Z5367,Z1631,Z1631⟩,(R u109 Z2365 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3295,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1178 u119 119),Z4838,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u6 Z1943 6),Z5597,(R u6 Z1943 6),(R u6 Z1943 6)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z405 u70 70),Z3470,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u84 Z1429 84),(R Z5016 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2068,Z5765,Z2068,Z2068⟩,(R u55 (R Z2813 u51 51) 55)⟩,⟨⟨Z745,Z3730,Z745,Z745⟩,⟨Z1561,Z5189,Z1561,Z1561⟩,⟨Z2259,Z5877,Z2259,Z2259⟩,Z3026⟩,⟨⟨(R u84 Z968 84),Z4272,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1655,Z5414,Z1655,Z1655⟩,(R u109 Z2423 109),Z3189⟩⟩,⟨⟨⟨Z303,Z3312,Z303,Z303⟩,⟨(R u84 Z1221 84),Z4871,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u55 Z1987 55),Z5652,(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R u49 Z2688 49)⟩,⟨⟨Z531,Z3553,Z531,Z531⟩,⟨Z1477,(R Z5052 u76 76),Z1477,Z1477⟩,⟨(R (R Z2107 u9 9) u33 33),(R Z5796 u106 106),(R (R Z2107 u9 9) u33 33),(R (R Z2107 u9 9) u33 33)⟩,(R Z2889 u119 119)⟩,⟨⟨Z770,Z3783,Z770,Z770⟩,⟨Z1577,Z5247,Z1577,Z1577⟩,(R (R Z2292 u76 76) u106 106),Z3049⟩,⟨⟨(R u84 Z1017 84),(R Z4733 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1750,Z5462,Z1750,Z1750⟩,Z2470,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u55 Z3220 55),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1022 84),(R Z4746 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1762 u106 106),Z5475,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2476⟩,⟨⟨Z320,Z3317,Z320,Z320⟩,⟨(R u25 Z1236 25),Z4879,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z2012,Z5662,Z2012,Z2012⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z536 u9 9),Z3561,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R Z1496 u89 89),Z5062,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u10 Z2145 10),Z5810,(R u10 Z2145 10),(R u10 Z2145 10)⟩,(R u49 Z2895 49)⟩,⟨⟨Z775,Z3816,Z775,Z775⟩,⟨Z1584,Z5267,Z1584,Z1584⟩,(R u45 Z2312 45),Z3055⟩⟩,⟨⟨⟨Z88,Z3265,Z88,Z88⟩,⟨Z1076,Z4776,Z1076,Z1076⟩,⟨Z1829,Z5507,Z1829,Z1829⟩,(R u113 Z2507 113)⟩,⟨⟨Z342,Z3380,Z342,Z342⟩,⟨Z1332,(R Z4907 u76 76),Z1332,Z1332⟩,⟨Z2040,Z5727,Z2040,Z2040⟩,Z2760⟩,⟨⟨Z572,Z3620,Z572,Z572⟩,⟨Z1530,Z5106,Z1530,Z1530⟩,⟨Z2219,Z5829,Z2219,Z2219⟩,Z2962⟩,⟨⟨Z798,Z3850,Z798,Z798⟩,⟨Z1604,Z5323,Z1604,Z1604⟩,Z2329,Z3090⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3282,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u55 Z1144 55),Z4810,(R u55 Z1144 55),(R u55 Z1144 55)⟩,⟨(R u109 Z1905 109),Z5561,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2530 49)⟩,⟨⟨Z378,Z3422,Z378,Z378⟩,⟨Z1384,(R Z4965 u76 76),Z1384,Z1384⟩,⟨Z2057,Z5752,Z2057,Z2057⟩,(R u55 Z2795 55)⟩,⟨⟨Z713,Z3691,Z713,Z713⟩,⟨Z1549,Z5156,Z1549,Z1549⟩,⟨Z2246,Z5859,Z2246,Z2246⟩,Z2999⟩,⟨⟨(R Z828 u76 76),Z3887,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1639,Z5372,Z1639,Z1639⟩,(R u45 Z2386 45),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3301,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u20 Z1188 20),Z4851,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1962,(R Z5625 u106 106),Z1962,Z1962⟩,(R u20 Z2648 20)⟩,⟨⟨(R u10 Z475 10),Z3488,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1447,(R (R Z5029 u76 76) u106 106),Z1447,Z1447⟩,⟨Z2073,(R Z5773 u106 106),Z2073,Z2073⟩,(R u55 Z2845 55)⟩,⟨⟨Z752,Z3756,Z752,Z752⟩,⟨Z1566,Z5211,Z1566,Z1566⟩,⟨Z2264,Z5884,Z2264,Z2264⟩,Z3034⟩,⟨⟨(R u20 Z1002 20),Z4552,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2454,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3243,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u17 17),Z4757,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u35 Z1774 35),Z5483,(R u35 Z1774 35),(R u35 Z1774 35)⟩,Z2481⟩,⟨⟨Z324,Z3321,Z324,Z324⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z4885 u106 106),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5699,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z2746⟩,⟨⟨Z555,Z3602,Z555,Z555⟩,⟨Z1500,Z5077,Z1500,Z1500⟩,⟨(R u10 Z2152 10),Z5815,(R u10 Z2152 10),(R u10 Z2152 10)⟩,(R u49 (R u25 Z2913 25) 49)⟩,⟨⟨Z782,Z3821,Z782,Z782⟩,⟨Z1588,Z5272,Z1588,Z1588⟩,(R u109 Z2317 109),Z3076⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3269,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u6 Z1096 6),Z4791,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z1857,Z5516,Z1857,Z1857⟩,(R u113 Z2514 113)⟩,⟨⟨Z347,Z3386,Z347,Z347⟩,⟨(R (R Z1339 u74 74) u89 89),(R Z4916 u76 76),(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,⟨Z2044,Z5731,Z2044,Z2044⟩,Z2774⟩,⟨⟨(R u109 Z653 109),Z3637,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1534,Z5113,Z1534,Z1534⟩,⟨Z2231,Z5834,Z2231,Z2231⟩,Z2968⟩,⟨⟨Z803,Z3855,Z803,Z803⟩,⟨Z1610,Z5348,Z1610,Z1610⟩,(R u45 Z2334 45),Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z199 1) 6),Z3286,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,⟨Z1163,Z4821,Z1163,Z1163⟩,⟨Z1920,Z5576,Z1920,Z1920⟩,(R u113 Z2551 113)⟩,⟨⟨Z388,Z3428,Z388,Z388⟩,⟨(R Z1389 u89 89),(R Z4975 u76 76),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2061,Z5757,Z2061,Z2061⟩,(R u55 Z2802 55)⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3710,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1554,Z5167,Z1554,Z1554⟩,⟨Z2251,Z5867,Z2251,Z2251⟩,Z3009⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4008,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1644,Z5393,Z1644,Z1644⟩,(R u109 Z2410 109),Z3171⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3305,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1206,Z4855,Z1206,Z1206⟩,⟨(R Z1973 u70 70),(R Z5634 u106 106),(R Z1973 u70 70),(R Z1973 u70 70)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z3517,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u25 Z1458 25),(R Z5033 u76 76),(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨Z2077,Z5782,Z2077,Z2077⟩,Z2866⟩,⟨⟨Z757,Z3764,Z757,Z757⟩,⟨Z1570,Z5217,Z1570,Z1570⟩,⟨Z2268,Z5889,Z2268,Z2268⟩,Z3042⟩,⟨⟨(R u84 Z1010 84),Z4626,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1724,Z5450,Z1724,Z1724⟩,Z2458,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3256,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,Z4763,Z1053,Z1053⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u51 51),Z5487,(R (R u35 (R Z1788 u33 33) 35) u51 51),(R (R u35 (R Z1788 u33 33) 35) u51 51)⟩,Z2485⟩,⟨⟨Z329,Z3326,Z329,Z329⟩,⟨Z1288,Z4895,Z1288,Z1288⟩,⟨Z2032,Z5708,Z2032,Z2032⟩,Z2751⟩,⟨⟨(R Z559 u76 76),Z3608,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,Z5086,Z1521,Z1521⟩,⟨(R u35 Z2197 35),(R Z5820 u106 106),(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R u113 Z2930 113)⟩,⟨⟨Z786,Z3825,Z786,Z786⟩,⟨Z1596,Z5288,Z1596,Z1596⟩,(R u109 Z2321 109),Z3080⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z4799,Z1109,Z1109⟩,⟨Z1862,Z5524,Z1862,Z1862⟩,(R u113 Z2518 113)⟩,⟨⟨Z351,Z3395,Z351,Z351⟩,⟨(R u25 Z1352 25),(R Z4924 u76 76),(R u25 Z1352 25),(R u25 Z1352 25)⟩,⟨Z2048,Z5739,Z2048,Z2048⟩,Z2781⟩,⟨⟨Z671,Z3644,Z671,Z671⟩,⟨Z1539,Z5140,Z1539,Z1539⟩,⟨Z2238,(R Z5838 u106 106),Z2238,Z2238⟩,Z2976⟩,⟨⟨Z813,Z3860,Z813,Z813⟩,⟨Z1627,Z5364,Z1627,Z1627⟩,(R u109 Z2359 109),Z3104⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3291,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R Z4831 u106 106),Z1172,Z1172⟩,⟨(R u6 Z1937 6),Z5582,(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z401 u70 70),Z3460,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u20 Z1414 20),(R Z5008 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2065,Z5762,Z2065,Z2065⟩,(R u55 (R Z2810 u51 51) 55)⟩,⟨⟨Z730,Z3726,Z730,Z730⟩,⟨Z1558,Z5178,Z1558,Z1558⟩,⟨Z2255,Z5871,Z2255,Z2255⟩,(R Z3023 u51 51)⟩,⟨⟨(R u84 Z923 84),Z4148,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1652,Z5411,Z1652,Z1652⟩,(R u109 Z2420 109),Z3185⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),Z3309,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨(R u84 Z1215 84),Z4863,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1977,Z5646,Z1977,Z1977⟩,Z2675⟩,⟨⟨Z519,Z3524,Z519,Z519⟩,⟨(R u25 Z1465 25),(R Z5043 u76 76),(R u25 Z1465 25),(R u25 Z1465 25)⟩,⟨Z2081,Z5790,Z2081,Z2081⟩,Z2882⟩,⟨⟨Z764,Z3771,Z764,Z764⟩,⟨Z1574,Z5221,Z1574,Z1574⟩,Z2285,Z3046⟩,⟨⟨(R u84 Z1014 84),(R Z4652 u106 106),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1735 u2 2) u33 33),Z5459,(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,Z2467,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3261 u119 119),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1071,Z4767,Z1071,Z1071⟩,⟨(R u35 Z1819 35),Z5499,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u49 Z2492 49)⟩,⟨⟨Z335,Z3373,Z335,Z335⟩,⟨(R u25 (R u10 Z1296 10) 25),Z4900,(R u25 (R u10 Z1296 10) 25),(R u25 (R u10 Z1296 10) 25)⟩,⟨Z2036,Z5721,Z2036,Z2036⟩,Z2756⟩,⟨⟨(R Z563 u76 76),Z3613,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1525,Z5098,Z1525,Z1525⟩,⟨(R u35 Z2206 35),Z5825,(R u35 Z2206 35),(R u35 Z2206 35)⟩,Z2952⟩,⟨⟨Z792,Z3843,Z792,Z792⟩,⟨Z1600,Z5309,Z1600,Z1600⟩,(R u109 Z2325 109),Z3085⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3278,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1123 u70 70),Z4805,(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R Z1868 u99 99),(R Z5544 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u6 Z357 6),Z3415,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1360,(R Z4957 u76 76),Z1360,Z1360⟩,⟨Z2052,Z5747,Z2052,Z2052⟩,Z2785⟩,⟨⟨(R u6 Z685 6),Z3651,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1544,Z5145,Z1544,Z1544⟩,⟨Z2242,(R Z5848 u106 106),Z2242,Z2242⟩,(R Z2995 u106 106)⟩,⟨⟨(R Z824 u76 76),Z3875,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1633,Z5368,Z1633,Z1633⟩,(R Z2381 u106 106),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u6 Z250 6),Z3296,(R u6 Z250 6),(R u6 Z250 6)⟩,⟨(R Z1179 u119 119),Z4841,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z1951,Z5604,Z1951,Z1951⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z443 65),Z3471,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1431 84),(R Z5017 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2069,Z5766,Z2069,Z2069⟩,Z2840⟩,⟨⟨Z748,Z3732,Z748,Z748⟩,⟨Z1562,Z5192,Z1562,Z1562⟩,⟨Z2260,Z5878,Z2260,Z2260⟩,Z3029⟩,⟨⟨(R u84 Z969 84),Z4298,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1656,Z5416,Z1656,Z1656⟩,(R u109 Z2424 109),Z3191⟩⟩,⟨⟨⟨Z308,Z3313,Z308,Z308⟩,⟨(R u84 Z1225 84),Z4872,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u55 (R u35 Z1989 35) 55),Z5655,(R u55 (R u35 Z1989 35) 55),(R u55 (R u35 Z1989 35) 55)⟩,(R u55 (R u49 Z2694 49) 55)⟩,⟨⟨Z532,Z3555,Z532,Z532⟩,⟨Z1481,(R Z5053 u76 76),Z1481,Z1481⟩,⟨(R u109 Z2121 109),(R Z5798 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2890 u119 119)⟩,⟨⟨Z771,Z3810,Z771,Z771⟩,⟨Z1578,Z5260,Z1578,Z1578⟩,(R Z2293 u76 76),Z3050⟩,⟨⟨(R u84 Z1018 84),(R Z4737 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1751,Z5463,Z1751,Z1751⟩,Z2472,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u55 Z3229 55),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z4747 u76 76),Z1023,Z1023⟩,⟨(R Z1763 u106 106),Z5480,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2478⟩,⟨⟨Z321,Z3318,Z321,Z321⟩,⟨(R u25 Z1239 25),Z4880,(R u25 Z1239 25),(R u25 Z1239 25)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5671,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z538 u9 9),Z3598,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1497,Z5063,Z1497,Z1497⟩,⟨(R u10 Z2149 10),Z5811,(R u10 Z2149 10),(R u10 Z2149 10)⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z776,Z3817,Z776,Z776⟩,⟨Z1585,Z5268,Z1585,Z1585⟩,(R u109 Z2313 109),Z3058⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3266,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u6 Z1084 6),Z4779,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z1844,Z5508,Z1844,Z1844⟩,(R u113 Z2508 113)⟩,⟨⟨Z343,Z3382,Z343,Z343⟩,⟨(R (R Z1335 u74 74) u89 89),(R Z4910 u76 76),(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2041,Z5728,Z2041,Z2041⟩,Z2763⟩,⟨⟨(R u10 Z578 10),Z3632,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1531,Z5107,Z1531,Z1531⟩,⟨Z2221,Z5831,Z2221,Z2221⟩,Z2963⟩,⟨⟨Z799,Z3852,Z799,Z799⟩,⟨Z1605,Z5326,Z1605,Z1605⟩,(R u45 Z2330 45),Z3091⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3283,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u55 Z1145 55),Z4811,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R u109 Z1906 109),Z5565,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2548⟩,⟨⟨Z384,Z3424,Z384,Z384⟩,⟨Z1386,(R Z4967 u76 76),Z1386,Z1386⟩,⟨Z2058,Z5753,Z2058,Z2058⟩,(R u55 Z2796 55)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3692,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1550,Z5161,Z1550,Z1550⟩,⟨Z2248,Z5863,Z2248,Z2248⟩,Z3003⟩,⟨⟨(R Z829 u76 76),Z3888,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1640,Z5384,Z1640,Z1640⟩,(R u45 Z2393 45),Z3153⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3302,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u20 Z1193 20),(R Z4852 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1964,Z5626,Z1964,Z1964⟩,(R u84 Z2661 84)⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z3508,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u25 Z1448 25),(R Z5030 u76 76),(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2074,Z5779,Z2074,Z2074⟩,(R u55 Z2848 55)⟩,⟨⟨Z753,Z3758,Z753,Z753⟩,⟨Z1567,Z5214,Z1567,Z1567⟩,⟨Z2265,Z5885,Z2265,Z2265⟩,Z3035⟩,⟨⟨(R u20 Z1006 20),Z4570,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2455,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3244,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u17 17),Z4758,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u35 Z1783 35),Z5484,(R u35 Z1783 35),(R u35 Z1783 35)⟩,Z2482⟩,⟨⟨Z325,Z3323,Z325,Z325⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),Z4889,(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5703,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z2748⟩,⟨⟨Z556,Z3603,Z556,Z556⟩,⟨Z1511,Z5079,Z1511,Z1511⟩,⟨(R u10 Z2156 10),Z5816,(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R u113 Z2921 113)⟩,⟨⟨Z783,Z3822,Z783,Z783⟩,⟨Z1589,Z5281,Z1589,Z1589⟩,(R u109 Z2318 109),Z3077⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3270,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1104,Z4794,Z1104,Z1104⟩,⟨Z1858,Z5517,Z1858,Z1858⟩,(R u113 Z2515 113)⟩,⟨⟨Z348,Z3388,Z348,Z348⟩,⟨(R Z1340 u74 74),(R Z4917 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2045,(R Z5732 u106 106),Z2045,Z2045⟩,Z2775⟩,⟨⟨(R u109 Z654 109),Z3639,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1536,Z5123,Z1536,Z1536⟩,⟨Z2234,Z5835,Z2234,Z2234⟩,Z2969⟩,⟨⟨Z805,Z3856,Z805,Z805⟩,⟨Z1614,Z5352,Z1614,Z1614⟩,(R u45 Z2335 45),Z3100⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3287,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1166,Z4822,Z1166,Z1166⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,(R u113 Z2553 113)⟩,⟨⟨Z389,Z3430,Z389,Z389⟩,⟨Z1392,(R Z4978 u76 76),Z1392,Z1392⟩,⟨Z2062,Z5758,Z2062,Z2062⟩,(R u55 Z2807 55)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3716,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1555,Z5169,Z1555,Z1555⟩,⟨Z2252,Z5868,Z2252,Z2252⟩,Z3018⟩,⟨⟨(R (R Z908 u2 2) u17 17),Z4030,(R (R Z908 u2 2) u17 17),(R (R Z908 u2 2) u17 17)⟩,⟨Z1646,Z5394,Z1646,Z1646⟩,(R u109 Z2411 109),Z3173⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z3306,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨(R u84 Z1209 84),Z4857,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1974 u70 70),Z5639,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z3519,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u25 Z1459 25),(R (R Z5037 u76 76) u106 106),(R u25 Z1459 25),(R u25 Z1459 25)⟩,⟨Z2078,Z5784,Z2078,Z2078⟩,Z2877⟩,⟨⟨Z758,Z3765,Z758,Z758⟩,⟨Z1571,Z5218,Z1571,Z1571⟩,⟨Z2273,Z5890,Z2273,Z2273⟩,Z3043⟩,⟨⟨(R u84 Z1011 84),Z4634,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1726,Z5452,Z1726,Z1726⟩,Z2460,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3258 u119 119),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1063,Z4764,Z1063,Z1063⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u51 51),(R Z5488 u106 106),(R (R u35 (R Z1789 u33 33) 35) u51 51),(R (R u35 (R Z1789 u33 33) 35) u51 51)⟩,Z2486⟩,⟨⟨Z330,Z3327,Z330,Z330⟩,⟨(R u25 (R u10 Z1291 10) 25),Z4896,(R u25 (R u10 Z1291 10) 25),(R u25 (R u10 Z1291 10) 25)⟩,⟨Z2033,Z5709,Z2033,Z2033⟩,Z2753⟩,⟨⟨(R Z560 u76 76),Z3609,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1522,Z5087,Z1522,Z1522⟩,⟨(R u35 Z2198 35),(R Z5822 u106 106),(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u113 Z2933 113)⟩,⟨⟨Z787,Z3829,Z787,Z787⟩,⟨Z1597,Z5298,Z1597,Z1597⟩,(R u109 Z2322 109),Z3081⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3275,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1111,Z4801,Z1111,Z1111⟩,⟨(R Z1865 u99 99),(R Z5525 u106 106),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u113 Z2519 113)⟩,⟨⟨Z352,Z3399,Z352,Z352⟩,⟨(R u25 Z1353 25),(R Z4932 u76 76),(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2049,Z5743,Z2049,Z2049⟩,Z2782⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z3645,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨Z1541,Z5142,Z1541,Z1541⟩,⟨(R Z2239 u99 99),(R Z5839 u106 106),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2985⟩,⟨⟨Z818,Z3861,Z818,Z818⟩,⟨Z1629,Z5365,Z1629,Z1629⟩,(R u109 Z2363 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3292,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1176,Z4833,Z1176,Z1176⟩,⟨(R u6 Z1940 6),Z5583,(R u6 Z1940 6),(R u6 Z1940 6)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z402 u70 70),Z3467,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u84 Z1422 84),(R Z5011 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2066,Z5763,Z2066,Z2066⟩,(R u55 Z2811 55)⟩,⟨⟨Z732,Z3727,Z732,Z732⟩,⟨Z1559,Z5182,Z1559,Z1559⟩,⟨Z2257,Z5874,Z2257,Z2257⟩,(R Z3024 u51 51)⟩,⟨⟨Z934,Z4160,Z934,Z934⟩,⟨Z1653,Z5412,Z1653,Z1653⟩,(R u109 Z2421 109),Z3186⟩⟩,⟨⟨⟨(R u6 (R Z273 u2 2) 6),Z3310,(R u6 (R Z273 u2 2) 6),(R u6 (R Z273 u2 2) 6)⟩,⟨(R u84 Z1219 84),Z4864,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u55 (R u35 Z1983 35) 55),Z5648,(R u55 (R u35 Z1983 35) 55),(R u55 (R u35 Z1983 35) 55)⟩,Z2681⟩,⟨⟨Z520,Z3525,Z520,Z520⟩,⟨Z1475,(R Z5046 u76 76),Z1475,Z1475⟩,⟨Z2082,Z5792,Z2082,Z2082⟩,(R Z2887 u119 119)⟩,⟨⟨Z767,Z3773,Z767,Z767⟩,⟨Z1575,Z5227,Z1575,Z1575⟩,(R (R Z2290 u76 76) u106 106),Z3047⟩,⟨⟨(R u84 Z1015 84),Z4678,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1736 u2 2) u33 33),Z5460,(R (R Z1736 u2 2) u33 33),(R (R Z1736 u2 2) u33 33)⟩,Z2468,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3262 u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z4769,Z1072,Z1072⟩,⟨(R u35 Z1820 35),Z5502,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u49 Z2499 49)⟩,⟨⟨Z336,Z3375,Z336,Z336⟩,⟨(R u25 (R u10 Z1298 10) 25),Z4901,(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨Z2037,Z5724,Z2037,Z2037⟩,Z2757⟩,⟨⟨Z564,Z3614,Z564,Z564⟩,⟨Z1526,Z5101,Z1526,Z1526⟩,⟨(R u35 Z2209 35),Z5826,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z2958⟩,⟨⟨Z793,Z3845,Z793,Z793⟩,⟨Z1601,Z5311,Z1601,Z1601⟩,(R u109 Z2326 109),Z3086⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3279,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1128 u70 70),Z4807,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R Z1869 u99 99),Z5546,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z362,Z3417,Z362,Z362⟩,⟨Z1373,(R Z4958 u76 76),Z1373,Z1373⟩,⟨Z2053,Z5748,Z2053,Z2053⟩,Z2786⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z3654,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1545,Z5147,Z1545,Z1545⟩,⟨Z2243,(R Z5849 u106 106),Z2243,Z2243⟩,(R Z2996 u106 106)⟩,⟨⟨(R Z825 u76 76),Z3876,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1635,Z5369,Z1635,Z1635⟩,(R u45 Z2383 45),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u6 Z251 6),Z3298,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨(R Z1180 u119 119),Z4844,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1953,Z5609,Z1953,Z1953⟩,(R (R Z2626 u99 99) u119 119)⟩,⟨⟨(R u65 Z447 65),Z3472,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1435 84),(R (R Z5022 u76 76) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2070,Z5767,Z2070,Z2070⟩,(R u55 Z2842 55)⟩,⟨⟨Z749,Z3733,Z749,Z749⟩,⟨Z1563,Z5197,Z1563,Z1563⟩,⟨Z2261,Z5880,Z2261,Z2261⟩,Z3030⟩,⟨⟨(R u84 Z970 84),Z4322,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1657,Z5417,Z1657,Z1657⟩,Z2435,Z3193⟩⟩,⟨⟨⟨Z309,Z3314,Z309,Z309⟩,⟨(R u84 Z1226 84),Z4875,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u55 (R u35 Z1994 35) 55),Z5658,(R u55 (R u35 Z1994 35) 55),(R u55 (R u35 Z1994 35) 55)⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z533 u9 9),Z3557,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1482,(R Z5055 u76 76),Z1482,Z1482⟩,⟨(R u109 Z2122 109),Z5803,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2891 u119 119)⟩,⟨⟨Z772,Z3811,Z772,Z772⟩,⟨Z1580,Z5263,Z1580,Z1580⟩,(R (R Z2294 u76 76) u106 106),Z3051⟩,⟨⟨(R u84 Z1019 84),(R Z4743 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1759 u106 106),Z5464,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2473,(R u55 Z3216 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529136 ok529136)
