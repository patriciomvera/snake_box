import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s529628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975031351) (lf 57349) (lf 57349)) (node (lf 88521357582479) (lf 3473761) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064438813) (lf 7600977379558972555294) (lf 33539064438813) (lf 33539064438813)) (lf 1549304248956272712)) (node (node (lf 13624270987) (lf 141304224719085) (lf 13624270987) (lf 13624270987)) (node (lf 1515687) (lf 900827138461597726) (lf 1515687) (lf 1515687)) (node (lf 106115691307167) (lf 9298023799943902789678) (lf 106115691307167) (lf 106115691307167)) (lf 942183)) (node (node (lf 6420178585566483398790) (lf 116061638510497148659564608) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 8264952072126085890064) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127007486189767) (lf 9371864823832450269238) (lf 127007486189767) (lf 127007486189767)) (lf 2056427)) (node (node (lf 14429642899) (lf 3375389) (lf 14429642899) (lf 14429642899)) (node (lf 65425170161715) (lf 8265006121918684200988) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174932169) (lf 9150548940839411433544) (lf 16174932169) (lf 16174932169)) (lf 1974385))) (node (node (node (lf 1204359) (lf 140204310323415) (lf 1204359) (lf 1204359)) (node (lf 53328528793629) (lf 3244399) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714816837451367415836) (lf 9372062969021915398174) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1728667)) (node (node (lf 81000834017453136398098436) (lf 2089087) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550774923) (lf 927848738507571264) (lf 12550774923) (lf 12550774923)) (node (lf 9371810785588751483038) (lf 9372080992216517935150) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1089999768121016514)) (node (node (lf 9731940489) (lf 141304224751809) (lf 9731940489) (lf 9731940489)) (node (lf 63225610018867) (lf 8855364976076177129488) (lf 63225610018867) (lf 63225610018867)) (node (lf 13490512009) (lf 8855301948771138011194) (lf 13490512009) (lf 13490512009)) (lf 110016824881924623227781164)) (node (node (lf 12416458903) (lf 3195187) (lf 12416458903) (lf 12416458903)) (node (lf 135801968418967) (lf 9371864809538799108124) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008919579920498832) (lf 9150666036628746534988) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16175177961))) (node (node (node (lf 1105927) (lf 136905775554793) (lf 1105927) (lf 1105927)) (node (lf 12953329821) (lf 3162487) (lf 12953329821) (lf 12953329821)) (node (lf 9298023808194401697948) (lf 8855301941074556616748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980353229)) (node (node (lf 7527046286980976582794) (lf 140204578889919) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686285) (lf 1008918479804039244) (lf 11879686285) (lf 11879686285)) (node (lf 106115557171361) (lf 8855337974269622157364) (lf 106115557171361) (lf 106115557171361)) (lf 7986798663)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620331187) (lf 6641602571436743295004) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 15906480331) (lf 9298059838636526469184) (lf 15906480331) (lf 15906480331)) (lf 69826572574823)) (node (node (lf 12550627467) (lf 3277119) (lf 12550627467) (lf 12550627467)) (node (lf 1515701) (lf 6715398556030482104350) (lf 1515701) (lf 1515701)) (node (lf 16376365204) (lf 9150666047623862812768) (lf 16376365204) (lf 16376365204)) (lf 16846332147))) (node (node (node (lf 1122439) (lf 17114816755) (lf 1122439) (lf 1122439)) (node (lf 1026919682631049348) (lf 3211649) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 34638576082975) (lf 9372080991117006307372) (lf 34638576082975) (lf 34638576082975)) (lf 9371954918370892693662)) (node (node (lf 81605370651179753903570950) (lf 70927023808577) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 61027123585039) (lf 7084261372214724771856) (lf 61027123585039) (lf 61027123585039)) (node (lf 6778626121) (lf 9372062981116543303732) (lf 6778626121) (lf 6778626121)) (lf 16175145189)) (node (node (lf 12147925139) (lf 3260687) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 8264952078723155656732) (lf 99517816152213) (lf 99517816152213)) (node (lf 13893197967) (lf 9371954901322555981888) (lf 13893197967) (lf 13893197967)) (lf 140203907735783)) (node (node (lf 103914386137229) (lf 3342663) (lf 103914386137229) (lf 103914386137229)) (node (lf 16845873339) (lf 7896026205547059920926) (lf 16845873339) (lf 16845873339)) (node (lf 122609976533143) (lf 1622086) (lf 122609976533143) (lf 122609976533143)) (lf 139104933028083)))) (node (node (node (node (lf 90119) (lf 113038991888536552793096246) (lf 90119) (lf 90119)) (node (lf 87421577519247) (lf 3228003) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 9150503881753393463326) (lf 35738221977629) (lf 35738221977629)) (lf 104576584825608356753915930)) (node (node (lf 42334217674763) (lf 141304224653501) (lf 42334217674763) (lf 42334217674763)) (node (lf 1515685) (lf 878307492130979886) (lf 1515685) (lf 1515685)) (node (lf 105015911309471) (lf 8855355985369596788782) (lf 105015911309471) (lf 105015911309471)) (lf 942115)) (node (node (lf 7600842271574581174406) (lf 141304359002361) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702673) (lf 8855256889685120040976) (lf 11879702673) (lf 11879702673)) (node (lf 118211393151111) (lf 9150548930943806783542) (lf 118211393151111) (lf 118211393151111)) (lf 68726792478797)) (node (node (lf 12282159239) (lf 3211553) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 7600959364060951412764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174932113) (lf 9150593976835685220424) (lf 16174932113) (lf 16174932113)) (lf 13577380161132323242088))) (node (node (node (lf 1597587) (lf 9372063017957968363734) (lf 1597587) (lf 1597587)) (node (lf 10625612834976808796176) (lf 3342703) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139101174472891) (lf 9371729710346070769708) (lf 139101174472891) (lf 139101174472891)) (lf 9224371956932425629850)) (node (node (lf 86321394720901) (lf 70927023726687) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772115083) (lf 1116999922857476160) (lf 15772115083) (lf 15772115083)) (node (lf 35738356260921) (lf 8264979113515059462196) (lf 35738356260921) (lf 35738356260921)) (lf 893029)) (node (node (lf 10805715081) (lf 141303419248833) (lf 10805715081) (lf 10805715081)) (node (lf 32439284424723) (lf 9298167898639304491024) (lf 32439284424723) (lf 32439284424723)) (node (lf 13893214411) (lf 8265060181606887161914) (lf 13893214411) (lf 13893214411)) (lf 139104127590605)) (node (node (lf 87970997764232) (lf 3326259) (lf 87970997764232) (lf 87970997764232)) (node (lf 135801968320663) (lf 9298086840443081441308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1080987069563076752) (lf 9372062994310682837068) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 17248952553))) (node (node (node (lf 4764852231) (lf 141303956283625) (lf 4764852231) (lf 4764852231)) (node (lf 15100813457) (lf 3277175) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 7600959372857044434988) (lf 1564735) (lf 1564735)) (lf 6510338127)) (node (node (lf 17043571204107) (lf 140203773386943) (lf 17043571204107) (lf 17043571204107)) (node (lf 15906218149) (lf 1135039055815114787) (lf 15906218149) (lf 15906218149)) (node (lf 141300197728417) (lf 8855355988668131672116) (lf 141300197728417) (lf 141300197728417)) (lf 16577847527)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 15906480269) (lf 9371864829330008408128) (lf 15906480269) (lf 15906480269)) (lf 69826438324303)) (node (node (lf 33537319477269) (lf 3547567) (lf 33537319477269) (lf 33537319477269)) (node (lf 2039993) (lf 7895990176750040891422) (lf 2039993) (lf 2039993)) (node (lf 5839151127) (lf 9298276037806919712880) (lf 5839151127) (lf 5839151127)) (lf 16577880275))) (node (node (node (lf 13490069641) (lf 2072701) (lf 13490069641) (lf 13490069641)) (node (lf 11745419399) (lf 3342721) (lf 11745419399) (lf 11745419399)) (node (lf 69823216672799) (lf 9371765740242601426990) (lf 69823216672799) (lf 69823216672799)) (lf 17248821471)) (node (node (lf 81605370723245044522893318) (lf 70926889590897) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 9297870661063897497616) (lf 105015240155279) (lf 105015240155279)) (node (lf 178127595175940) (lf 8855274924974350483510) (lf 178127595175940) (lf 178127595175940)) (lf 16175145161)) (node (node (lf 1482901) (lf 3178773) (lf 1482901) (lf 1482901)) (node (lf 134702859493557) (lf 9371756723147742019612) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040845519) (lf 9298276011418640646208) (lf 16040845519) (lf 16040845519)) (lf 132507191861423)) (node (node (lf 6936696433977169445004) (lf 3178841) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325083) (lf 7527136360068471586846) (lf 12819325083) (lf 12819325083)) (node (lf 999917328870719638) (lf 2015350) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980582645)))) (node (node (node (node (lf 286731) (lf 136905775538391) (lf 286731) (lf 286731)) (node (lf 122608365592719) (lf 3178861) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 8855364983772758523934) (lf 68723839311901) (lf 68723839311901)) (lf 2056413)) (node (node (lf 42334217707533) (lf 139104664395965) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450121) (lf 878307492533633076) (lf 1450121) (lf 1450121)) (node (lf 140200551866527) (lf 9150512897748741242926) (lf 140200551866527) (lf 140200551866527)) (lf 1990885)) (node (node (lf 10035244966473436872716) (lf 141304358969585) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16174686381) (lf 8265006115321614434320) (lf 16174686381) (lf 16174686381)) (node (lf 8486430125394151096454) (lf 9150666024534118629430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 68727060930605)) (node (node (lf 100615985488007) (lf 3326241) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091735) (lf 9150485866255372320796) (lf 105015777091735) (lf 105015777091735)) (node (lf 16175079629) (lf 9298276015816687157320) (lf 16175079629) (lf 16175079629)) (lf 132507192107241))) (node (node (node (lf 106501) (lf 9372063017957162926262) (lf 106501) (lf 106501)) (node (lf 10625756967207516209168) (lf 3506545) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115557138605) (lf 7084387488397454164012) (lf 106115557138605) (lf 106115557138605)) (lf 8389369885)) (node (node (lf 112710479126669) (lf 115457138711704186097745982) (lf 112710479126669) (lf 112710479126669)) (node (lf 128655344107658) (lf 927851479636181027) (lf 128655344107658) (lf 128655344107658)) (node (lf 70922862583841) (lf 7379562419573154644020) (lf 70922862583841) (lf 70922862583841)) (lf 16443580645)) (node (node (lf 1543675923) (lf 9482770506746634698944) (lf 1543675923) (lf 1543675923)) (node (lf 92484965266054652776169490) (lf 9372062961325334003728) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893197963) (lf 9150666026733141884986) (lf 13893197963) (lf 13893197963)) (lf 9298240007368016167116)) (node (node (lf 101165808386184) (lf 3195197) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076626847213796245654) (lf 9150593952646429409308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 9150666037728258162766) (lf 16309215443) (lf 16309215443)) (lf 7986913395))) (node (node (node (lf 13355786375) (lf 1153058410315284664) (lf 13355786375) (lf 13355786375)) (node (lf 319523) (lf 3187075) (lf 319523) (lf 319523)) (node (lf 35738356211759) (lf 9298086849239174463532) (lf 35738356211759) (lf 35738356211759)) (lf 17114603743)) (node (node (lf 25840603766799) (lf 9445881521099197104318) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511117) (lf 6641530507245635469328) (lf 103915728511117) (lf 103915728511117)) (node (lf 9445602264933595545776) (lf 9150548929844295155764) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577781927)) (node (node (lf 10182836931262867980292) (lf 3195149) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524332597) (lf 6862972507520915324956) (lf 64325524332597) (lf 64325524332597)) (node (lf 43435743043599) (lf 9150512907644345892928) (lf 43435743043599) (lf 43435743043599)) (lf 110621361578709332567834702)) (node (node (lf 88521223397525) (lf 3260741) (lf 88521223397525) (lf 88521223397525)) (node (lf 67624059232307) (lf 9297942726354516951070) (lf 67624059232307) (lf 67624059232307)) (node (lf 7986667591) (lf 1146892) (lf 7986667591) (lf 7986667591)) (lf 2007157))) (node (node (node (lf 1812062219) (lf 70926889558077) (lf 1812062219) (lf 1812062219)) (node (lf 1035927981531652230) (lf 878307490923020316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 96114251527134608856891422) (lf 8855274920576303972398) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 141302345474209)) (node (node (lf 96217938927759) (lf 70926889525313) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419407) (lf 6862972500923845558288) (lf 11745419407) (lf 11745419407)) (node (lf 56630151028807) (lf 9298023804341949300790) (lf 56630151028807) (lf 56630151028807)) (lf 7449976939)) (node (node (lf 47832447049751) (lf 3293461) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 9371765730346996776988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609439662223) (lf 8265060189303468556360) (lf 122609439662223) (lf 122609439662223)) (lf 140203773452463)) (node (node (lf 8117414157133615890572) (lf 3342681) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 9150449838557864919070) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510272585) (lf 16980549861)))) (node (node (node (node (lf 1138821) (lf 136905775440087) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104910) (lf 3309933) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95507501207548606221221916) (lf 9298167906335885885470) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 2056415)) (node (node (lf 81000833945388945089052676) (lf 9445872513900345000124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8560118009300832780424) (lf 900827140340645946) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 140200551768223) (lf 9298167915131978907694) (lf 140200551768223) (lf 140200551768223)) (lf 1892547)) (node (node (lf 9731956877) (lf 141304358904001) (lf 9731956877) (lf 9731956877)) (node (lf 8855301943827497320592) (lf 8265042144118633463824) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 598087) (lf 9372062982216054931510) (lf 598087) (lf 598087)) (lf 110016824881924623630630956)) (node (node (lf 10805764245) (lf 3424553) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841239) (lf 8265060165114212745244) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101141137) (lf 9371909871923351961676) (lf 15101141137) (lf 15101141137)) (lf 16175194345))) (node (node (node (lf 10000375941) (lf 8121147509) (lf 10000375941) (lf 10000375941)) (node (lf 10805829777) (lf 3228021) (lf 10805829777) (lf 10805829777)) (node (lf 139100905971869) (lf 7527136367765052981292) (lf 139100905971869) (lf 139100905971869)) (lf 15101304989)) (node (node (lf 112711552966797) (lf 141304358953183) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538124849165) (lf 1080973874818842696) (lf 33538124849165) (lf 33538124849165)) (node (lf 106115691389089) (lf 9298023803242437673012) (lf 106115691389089) (lf 106115691389089)) (lf 1099008067021611172)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 92487031319406406267060242) (lf 8855148809891132719132) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5167996941) (lf 7600959383852160712768) (lf 5167996941) (lf 5167996941)) (lf 9298226494919463764140)) (node (node (lf 12550643867) (lf 3326269) (lf 12550643867) (lf 12550643867)) (node (lf 12953526455) (lf 9372026939125384740892) (lf 12953526455) (lf 12953526455)) (node (lf 16376365266) (lf 9371954913417183887446) (lf 16376365266) (lf 16376365266)) (lf 7986896947))) (node (node (node (lf 11208417415) (lf 8523833403) (lf 11208417415) (lf 11208417415)) (node (lf 11611185285) (lf 3359103) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956079) (lf 9298239971626505338924) (lf 69823350956079) (lf 69823350956079)) (lf 14967038111)) (node (node (lf 43432789794827) (lf 70927023841393) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884109) (lf 8855139796094808195088) (lf 130304812884109) (lf 130304812884109)) (node (lf 9445602263833815416992) (lf 9150666023434607001652) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7584161865)) (node (node (lf 10182836931262867980292) (lf 3326221) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322848423038629232654) (lf 9371909865326282195008) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 110621361578709332299202606)) (node (node (lf 103914654638229) (lf 3211591) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107379) (lf 9150395795362336374814) (lf 12685107379) (lf 12685107379)) (node (lf 135804116164807) (lf 1310752) (lf 135804116164807) (lf 135804116164807)) (lf 13724936103172250681396))) (node (node (node (lf 1155211) (lf 141304224768245) (lf 1155211) (lf 1155211)) (node (lf 860169) (lf 927848736091652124) (lf 860169) (lf 860169)) (node (lf 106115691405495) (lf 7600923345159537033262) (lf 106115691405495) (lf 106115691405495)) (lf 876645)) (node (node (lf 113810124955787) (lf 70926620958785) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040452239) (lf 8855220860888101011472) (lf 16040452239) (lf 16040452239)) (node (lf 12027736546106405347334) (lf 7896125297933001785398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1941739)) (node (node (lf 10256777044238822162438) (lf 3227927) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772796951) (lf 9371783744745506291740) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101190349) (lf 9150512912042392404040) (lf 15101190349) (lf 15101190349)) (lf 8855513644349823500462)) (node (node (lf 34636831121423) (lf 3490139) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026781) (lf 7600959365160463040542) (lf 35738222026781) (lf 35738222026781)) (lf 1549304248956272712) (lf 9298276040563618513076))))) (node (node (node (node (node (lf 90117) (lf 113039213253971786519593046) (lf 90117) (lf 90117)) (node (lf 105014166282391) (lf 3514795) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860077) (lf 7896125284738862252062) (lf 68723570860077) (lf 68723570860077)) (lf 189124053827656)) (node (node (lf 1269899) (lf 141304224719069) (lf 1269899) (lf 1269899)) (node (lf 1368201) (lf 927828389891694622) (lf 1368201) (lf 1368201)) (node (lf 140200686117039) (lf 9371810776238875213870) (lf 140200686117039) (lf 140200686117039)) (lf 843811)) (node (node (lf 7600770206283894702214) (lf 116061638510497148122693696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7583703057) (lf 7084369458605781860368) (lf 7583703057) (lf 7583703057)) (node (lf 113812943986823) (lf 9371873831031705026614) (lf 113812943986823) (lf 113812943986823)) (lf 1925323)) (node (node (lf 10671546503) (lf 3391773) (lf 10671546503) (lf 10671546503)) (node (lf 30239992635415) (lf 8855301932278463594524) (lf 30239992635415) (lf 30239992635415)) (node (lf 13893181585) (lf 9298122893429356281928) (lf 13893181585) (lf 13893181585)) (lf 70926084202605))) (node (node (node (lf 1597575) (lf 140204310323383) (lf 1597575) (lf 1597575)) (node (lf 53328528793617) (lf 3260783) (lf 53328528793617) (lf 53328528793617)) (node (lf 95509714830349899516968988) (lf 7084333445201925619756) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056395)) (node (node (lf 86321394720907) (lf 70927023825007) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772115117) (lf 963877535526600768) (lf 15772115117) (lf 15772115117)) (node (lf 9371810785588483047582) (lf 8264961099116549947444) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1876069)) (node (node (lf 97317584773261) (lf 141304224686305) (lf 97317584773261) (lf 97317584773261)) (node (lf 32439150206995) (lf 9150512881256066826256) (lf 32439150206995) (lf 32439150206995)) (node (lf 127556839325832) (lf 9298023806540972556346) (lf 127556839325832) (lf 127556839325832)) (lf 139104396091621)) (node (node (lf 10805747849) (lf 3227955) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 7896134290838605381660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080977173958426768) (lf 9298239989218691383372) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 17248952557))) (node (node (node (lf 1006706695) (lf 136905775554745) (lf 1006706695) (lf 1006706695)) (node (lf 15100813469) (lf 3211639) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808194401632412) (lf 9150449846254446313516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14832738461)) (node (node (lf 7527046286980775231620) (lf 140204310388959) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15906250925) (lf 1117004865827602467) (lf 15906250925) (lf 15906250925)) (node (lf 141300197728441) (lf 9150485879449511854132) (lf 141300197728441) (lf 141300197728441)) (lf 16040927463)) (node (node (lf 14161191059) (lf 3260675) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177462849682) (lf 7084324429206577840156) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 13758980237) (lf 9371846814931498893376) (lf 13758980237) (lf 13758980237)) (lf 69826572574799)) (node (node (lf 6862900449933387776138) (lf 3309887) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622837) (lf 7084333437505344225310) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (lf 16443662547))) (node (node (node (lf 13490004103) (lf 17114816747) (lf 13490004103) (lf 13490004103)) (node (lf 1368103) (lf 3244417) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 9371756733043346669614) (lf 69823216705583) (lf 69823216705583)) (lf 1843297)) (node (node (lf 81605370723237347941498886) (lf 70927023743073) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819243183) (lf 7526983229984559317008) (lf 12819243183) (lf 12819243183)) (node (lf 178127595208776) (lf 7084387493895012302902) (lf 178127595208776) (lf 178127595208776)) (lf 16712016101)) (node (node (lf 10537312389) (lf 3293455) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573477) (lf 8855247889082935050268) (lf 134702322573477) (lf 134702322573477)) (node (lf 14966972615) (lf 9150666030031676768320) (lf 14966972615) (lf 14966972615)) (lf 132507192058063)) (node (node (lf 121506572181645) (lf 3359055) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325107) (lf 9150404802561591132190) (lf 12819325107) (lf 12819325107)) (node (lf 135804653068439) (lf 1933420) (lf 135804653068439) (lf 135804653068439)) (lf 136905641320629)))) (node (node (node (node (lf 155655) (lf 113039213253971785714155574) (lf 155655) (lf 155655)) (node (lf 105014032031895) (lf 3260771) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723839311925) (lf 9298077834343338311710) (lf 68723839311925) (lf 68723839311925)) (lf 1827037)) (node (node (lf 42332338626565) (lf 141304224522429) (lf 42332338626565) (lf 42332338626565)) (node (lf 1351817) (lf 927848737299611694) (lf 1351817) (lf 1351817)) (node (lf 140200551866551) (lf 9371864819434403758126) (lf 140200551866551) (lf 140200551866551)) (lf 13060808272824844976162)) (node (node (lf 7600842271574514024582) (lf 141304359002353) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686383) (lf 7600896307069098344464) (lf 16174686383) (lf 16174686383)) (node (lf 127008023044231) (lf 9298122883533751631926) (lf 127008023044231) (lf 127008023044231)) (lf 68727060930661)) (node (node (lf 14429642887) (lf 3244321) (lf 14429642887) (lf 14429642887)) (node (lf 105015777091763) (lf 7896107269240841109532) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101173961) (lf 9298167929425630068808) (lf 15101173961) (lf 15101173961)) (lf 13577380161132323242032))) (node (node (node (lf 873778601320824964) (lf 9372063017957968363702) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10625756967207516225564) (lf 3375473) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665325) (lf 7084360466799689891884) (lf 103916399665325) (lf 103916399665325)) (lf 6510321741)) (node (node (lf 95117487743109) (lf 70927023726655) (lf 95117487743109) (lf 95117487743109)) (node (lf 102266259734666) (lf 1135014321366990912) (lf 102266259734666) (lf 102266259734666)) (node (lf 35738356260913) (lf 8855274923874838855732) (lf 35738356260913) (lf 35738356260913)) (lf 958565)) (node (node (lf 11879587985) (lf 9482770506747171700960) (lf 11879587985) (lf 11879587985)) (node (lf 63225878470707) (lf 9371954874934276915216) (lf 63225878470707) (lf 63225878470707)) (node (lf 15772262603) (lf 8855355991966666555450) (lf 15772262603) (lf 15772262603)) (lf 139104127590573)) (node (node (lf 101165808402580) (lf 3359031) (lf 101165808402580) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 9371873816738053865500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1522279351986053138) (lf 9372081008709192351820) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 17248952497))) (node (node (node (lf 4764917767) (lf 141303956283577) (lf 4764917767) (lf 4764917767)) (node (lf 15101075617) (lf 3309943) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244535) (lf 8855337969871575646252) (lf 35738356244535) (lf 35738356244535)) (lf 8523604047)) (node (node (lf 17043571204103) (lf 9445881521099734106334) (lf 17043571204103) (lf 17043571204103)) (node (lf 12684992653) (lf 1144050653250650147) (lf 12684992653) (lf 12684992653)) (node (lf 141300197695649) (lf 9150503893848021368884) (lf 141300197695649) (lf 141300197695649)) (lf 16040911047)) (node (node (lf 12013756563) (lf 3326211) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834773) (lf 9150359765465805717532) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306960629901) (lf 7896134310629814681664) (lf 130306960629901) (lf 130306960629901)) (lf 61030076637231)) (node (node (lf 33537319477261) (lf 3178821) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 8264925058224903012382) (lf 1531963) (lf 1531963)) (node (lf 6376054855) (lf 9372063014101892137072) (lf 6376054855) (lf 6376054855)) (lf 16577880243))) (node (node (node (lf 1646729) (lf 70926889607277) (lf 1646729) (lf 1646729)) (node (lf 15503581351) (lf 927820693310300176) (lf 15503581351) (lf 15503581351)) (node (lf 69823216607263) (lf 7379535394676855488558) (lf 69823216607263) (lf 69823216607263)) (lf 15101321377)) (node (node (lf 96216999387275) (lf 70926889590881) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458762415) (lf 7084324422609508073488) (lf 131404458762415) (lf 131404458762415)) (node (lf 178127595208708) (lf 9150422830154240180278) (lf 178127595208708) (lf 178127595208708)) (lf 16712016073)) (node (node (lf 12147990677) (lf 3195157) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025301) (lf 7896026204447548293148) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966972559) (lf 9372062987713613070400) (lf 14966972559) (lf 14966972559)) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 3211609) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16845889723) (lf 7600923336363444011038) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568553951382) (lf 2097280) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139104933028021)))) (node (node (node (node (lf 286739) (lf 140204444672231) (lf 286739) (lf 286739)) (node (lf 7010483411371519295630) (lf 3195245) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33538661785629) (lf 9150512888952648220702) (lf 33538661785629) (lf 33538661785629)) (lf 1810587)) (node (node (lf 24740957888517) (lf 139104127525053) (lf 24740957888517) (lf 24740957888517)) (node (lf 1908913) (lf 900827139937992756) (lf 1908913) (lf 1908913)) (node (lf 105015642808479) (lf 9371873826633658515502) (lf 105015642808479) (lf 105015642808479)) (lf 1876163)) (node (node (lf 10035244966473436856328) (lf 141304358969569) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12953460881) (lf 8855301925681393827856) (lf 12953460881) (lf 12953460881)) (node (lf 8486466154191170060422) (lf 9298239977124063477814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129722466349)) (node (node (lf 118209782210711) (lf 3309861) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 9298059818845317169180) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101173905) (lf 9372062992111659581512) (lf 15101173905) (lf 15101173905)) (lf 141303419363565))) (node (node (node (lf 172037) (lf 9372058511608756486326) (lf 172037) (lf 172037)) (node (lf 10805829789) (lf 3539313) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472885) (lf 7527109346167288709164) (lf 139101174472885) (lf 139101174472885)) (lf 1843421)) (node (node (lf 95118293049477) (lf 115457138711701987074490430) (lf 95118293049477) (lf 95118293049477)) (node (lf 128655344124042) (lf 927851487487967304) (lf 128655344124042) (lf 128655344124042)) (node (lf 70922862567457) (lf 8265006135112823734324) (lf 70922862567457) (lf 70922862567457)) (lf 16443613413)) (node (node (lf 3422724115) (lf 9482770504547611443392) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406334308386) (lf 9372080975723843518480) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8634004080183119200394) (lf 9298239979323086733370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007368016167084)) (node (node (lf 2080612379) (lf 3244349) (lf 2080612379) (lf 2080612379)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 9298239990318203011150) (lf 14430134419) (lf 14430134419)) (lf 8255348851))) (node (node (node (lf 10134610055) (lf 1121531563521933496) (lf 10134610055) (lf 10134610055)) (node (lf 417827) (lf 3219847) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 8855446056262632734764) (lf 35738356211743) (lf 35738356211743)) (lf 15101321375)) (node (node (lf 43432789811215) (lf 9445881518900173848766) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577741) (lf 7084252365015470014480) (lf 130304007577741) (lf 130304007577741)) (node (lf 9445602264933595545760) (lf 8855446060660679245876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15503777959)) (node (node (lf 1243008891726479364) (lf 3244301) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 64325524299813) (lf 7084333436405832597532) (lf 64325524299813) (lf 64325524299813)) (node (lf 52232104501263) (lf 9298086860234290741312) (lf 52232104501263) (lf 52232104501263)) (lf 110621361578709332567834670)) (node (node (lf 88521223397517) (lf 3293509) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751533025091610) (lf 9371729702649489375262) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5839052823) (lf 1163278) (lf 5839052823) (lf 5839052823)) (lf 66528306159669))) (node (node (node (lf 5033287691) (lf 70926889492541) (lf 5033287691) (lf 5033287691)) (node (lf 860199) (lf 900827138327379996) (lf 860199) (lf 860199)) (node (lf 96114251527134608856825886) (lf 9150422825756193669166) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 17248821409)) (node (node (lf 113810124972175) (lf 70926889394241) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040452263) (lf 7084333429808762830864) (lf 16040452263) (lf 16040452263)) (node (lf 56630687948871) (lf 9371810780636921724982) (lf 56630687948871) (lf 56630687948871)) (lf 16040960235)) (node (node (lf 10256632915856606773254) (lf 3326229) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 7084387479601361141788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131405532684431) (lf 9371864833728054919240) (lf 131405532684431) (lf 131405532684431)) (lf 140203773255855)) (node (node (lf 1302559) (lf 3359067) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9298023791147809767454) (lf 1548349) (lf 1548349)) (lf 8120967255) (lf 139104664461493)))) (node (node (node (node (lf 1204357) (lf 136905775440055) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843072142) (lf 3342701) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95509714830349899919687724) (lf 9298239963929923944478) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1826971)) (node (node (lf 81000834017446539126980612) (lf 9445872513899808129212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550791341) (lf 1144016568389681187) (lf 12550791341) (lf 12550791341)) (node (lf 7084410014100092207262) (lf 9371954891426951331886) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1990891)) (node (node (lf 9731956873) (lf 141304358772929) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 9371846788543219826704) (lf 1466419) (lf 1466419)) (node (lf 860233) (lf 9372080996614564446262) (lf 860233) (lf 860233)) (lf 110016382146554406048989228)) (node (node (lf 10134659209) (lf 3457321) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322675) (lf 8855355975473992138780) (lf 135802505322675) (lf 135802505322675)) (node (lf 16174882961) (lf 8855446073854818779212) (lf 16174882961) (lf 16174882961)) (lf 17248952559))) (node (node (node (lf 11074117765) (lf 8658034807) (lf 11074117765) (lf 11074117765)) (node (lf 12953329823) (lf 3277173) (lf 12953329823) (lf 12953329823)) (node (lf 139100905906333) (lf 7600923344060025405484) (lf 139100905906333) (lf 139100905906333)) (lf 1810637)) (node (node (lf 6346382602072256233604) (lf 141304358953151) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59927477723173) (lf 1117002671837872200) (lf 59927477723173) (lf 59927477723173)) (node (lf 141300197744825) (lf 9371810779537410097204) (lf 141300197744825) (lf 141300197744825)) (lf 1892455)) (node (node (lf 5570453523) (lf 3195139) (lf 5570453523) (lf 5570453523)) (node (lf 102816619602099) (lf 9150296715071022415900) (lf 102816619602099) (lf 102816619602099)) (node (lf 7315628109) (lf 7896107289032050409536) (lf 7315628109) (lf 7315628109)) (lf 9298240007367613317292)) (node (node (lf 10671579283) (lf 3162431) (lf 10671579283) (lf 10671579283)) (node (lf 1515703) (lf 9372062967922403770396) (lf 1515703) (lf 1515703)) (node (lf 14765670548) (lf 9298239994716249522262) (lf 14765670548) (lf 14765670548)) (lf 8255332403))) (node (node (node (lf 13355901063) (lf 17114833147) (lf 13355901063) (lf 13355901063)) (node (lf 15369347237) (lf 3383707) (lf 15369347237) (lf 15369347237)) (node (lf 69823350956063) (lf 9372026947921477763116) (lf 69823350956063) (lf 69823350956063)) (lf 17114587343)) (node (node (lf 43432789794823) (lf 70927023841377) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488437388) (lf 9150287701274697891856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1630403) (lf 9298239976024551850036) (lf 1630403) (lf 1630403)) (lf 16175145191)) (node (node (lf 1243022086335799300) (lf 3162383) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 134702591025331) (lf 9150368772665060474908) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322920488879339945998) (lf 8855446067257749012544) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 110621361574202983892762670)) (node (node (lf 103914654638221) (lf 3227975) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648923) (lf 6863008537417445982238) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 1458226) (lf 118211661586583) (lf 118211661586583)) (lf 13724918087124272316468))) (node (node (node (lf 13624254603) (lf 141304224768237) (lf 13624254603) (lf 13624254603)) (node (lf 89464347826477860477239304) (lf 1080971123422527516) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115691405487) (lf 8265006131814288850990) (lf 106115691405487) (lf 106115691405487)) (lf 942181)) (node (node (lf 96217938911367) (lf 70926084087873) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746023) (lf 9150368766067990708240) (lf 131404458746023) (lf 131404458746023)) (node (lf 12027736550504451858438) (lf 8265060179407863906358) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16846282987)) (node (node (lf 10256777044239291965446) (lf 3277079) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424767508531) (lf 7379562406379015110684) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174932173) (lf 9298086864632337252424) (lf 16174932173) (lf 16174932173)) (lf 9372026984762365821102)) (node (node (lf 34636696838159) (lf 3318163) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311931) (lf 7896107270340352737310) (lf 68723839311931) (lf 68723839311931)) (lf 189122443133000) (lf 2023543))))) (node (node (node (node (node (lf 155653) (lf 113039213253971786519593014) (lf 155653) (lf 155653)) (node (lf 122606352326807) (lf 3162467) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860061) (lf 8265060166213724373022) (lf 68723570860061) (lf 68723570860061)) (lf 1007691)) (node (node (lf 1663115) (lf 141304224719037) (lf 1663115) (lf 1663115)) (node (lf 1908903) (lf 864785690750451747) (lf 1908903) (lf 1908903)) (node (lf 140200686117023) (lf 7600959373956556062766) (lf 140200686117023) (lf 140200686117023)) (lf 942187)) (node (node (lf 7600842263877932630150) (lf 116061638510494949099438144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 7896026197850478526480) (lf 11879702701) (lf 11879702701)) (node (lf 118210990497927) (lf 8265105215404137693238) (lf 118210990497927) (lf 118210990497927)) (lf 1941613)) (node (node (lf 12282224791) (lf 3359007) (lf 12282224791) (lf 12282224791)) (node (lf 65424633258007) (lf 9298023790048298139676) (lf 65424633258007) (lf 65424633258007)) (node (lf 16175079631) (lf 9371909869724328706120) (lf 16175079631) (lf 16175079631)) (lf 62129856946225))) (node (node (node (lf 1204363) (lf 140204310192311) (lf 1204363) (lf 1204363)) (node (lf 35736342732817) (lf 3285391) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115557187765) (lf 8264925065921484406828) (lf 106115557187765) (lf 106115557187765)) (lf 1663131)) (node (node (lf 95117487743115) (lf 70927023792239) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550791307) (lf 1008913531800387648) (lf 12550791307) (lf 12550791307)) (node (lf 9371806279240076607646) (lf 7084387492795500675124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 860261)) (node (node (lf 10805715085) (lf 141303956250849) (lf 10805715085) (lf 10805715085)) (node (lf 63225878454323) (lf 8855446040869469945872) (lf 63225878454323) (lf 63225878454323)) (node (lf 1663051) (lf 9371810782835944980538) (lf 1663051) (lf 1663051)) (lf 132507057823917)) (node (node (lf 12416458901) (lf 3277107) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322663) (lf 8265069172313467502620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1080987069697327248) (lf 9372026965513663807564) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 141303419347121))) (node (node (node (lf 1543626759) (lf 141303956300009) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454621) (lf 3228023) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 9298023798844391161900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16980353181)) (node (node (lf 7527046286980976582788) (lf 140204310388927) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12684992677) (lf 1135019269370642508) (lf 12684992677) (lf 12684992677)) (node (lf 106115557105825) (lf 9298059832039456702516) (lf 106115557105825) (lf 106115557105825)) (lf 16577798375)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 1089973376486105234) (lf 7379472334386467536924) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 15906611405) (lf 8855355995265201438784) (lf 15906611405) (lf 15906611405)) (lf 69826572574767)) (node (node (lf 1286173) (lf 3326271) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 7379481342685233922078) (lf 1581241) (lf 1581241)) (node (lf 5839151175) (lf 9372026976508780085344) (lf 5839151175) (lf 5839151175)) (lf 16443662515))) (node (node (node (lf 13490004101) (lf 17114816699) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 3277185) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705567) (lf 7600878309163263246382) (lf 69823216705567) (lf 69823216705567)) (lf 8657838113)) (node (node (lf 81605370723245044590043146) (lf 70927023743041) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11879702671) (lf 7600770206279531741200) (lf 11879702671) (lf 11879702671)) (node (lf 178125984563204) (lf 7379535399074901999670) (lf 178125984563204) (lf 178125984563204)) (lf 15638241481)) (node (node (lf 1286293) (lf 3326223) (lf 1286293) (lf 1286293)) (node (lf 134702322573461) (lf 9150395794262824747036) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040714439) (lf 9298239982621621616704) (lf 16040714439) (lf 16040714439)) (lf 140203907735759)) (node (node (lf 121508719730837) (lf 3490127) (lf 121508719730837) (lf 121508719730837)) (node (lf 105015911276699) (lf 9371765731446508404766) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 1949806) (lf 135804116066455) (lf 135804116066455)) (lf 16980549875)))) (node (node (node (node (lf 286727) (lf 113039213249465437307715638) (lf 286727) (lf 286727)) (node (lf 105014031999119) (lf 3309923) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738221912093) (lf 9371864810638310735902) (lf 35738221912093) (lf 35738221912093)) (lf 1810643)) (node (node (lf 24740957921293) (lf 139104664527069) (lf 24740957921293) (lf 24740957921293)) (node (lf 1908901) (lf 963877534318641198) (lf 1908901) (lf 1908901)) (node (lf 105015911243935) (lf 8265069182209072152622) (lf 105015911243935) (lf 105015911243935)) (lf 1892581)) (node (node (lf 1187857) (lf 141304359002337) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8264979093723850162192) (lf 12953460909) (lf 12953460909)) (node (lf 8486466157489772093634) (lf 8855446061760190873654) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 62129722662989)) (node (node (lf 14429905047) (lf 3277089) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174915785) (lf 9298239987019668127816) (lf 16174915785) (lf 16174915785)) (lf 13577380161132323209264))) (node (node (node (lf 1089541) (lf 9372063017957968232630) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 3457393) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139100906021045) (lf 7084369473998944649260) (lf 139100906021045) (lf 139100906021045)) (lf 8389402717)) (node (node (lf 112709673787525) (lf 69826975227967) (lf 112709673787525) (lf 112709673787525)) (node (lf 128655344124076) (lf 1144021520621748288) (lf 128655344124076) (lf 128655344124076)) (node (lf 35738356260897) (lf 9150422829054728552500) (lf 35738356260897) (lf 35738356260897)) (lf 827429)) (node (node (lf 6493974569610265067656) (lf 9482770506747171700928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225610002451) (lf 9298239956233342550032) (lf 63225610002451) (lf 63225610002451)) (node (lf 13758980235) (lf 9150593969139103825978) (lf 13758980235) (lf 13758980235)) (lf 130307497500845)) (node (node (lf 101165137297544) (lf 3506491) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651925158) (lf 9371909845535072895004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761491) (lf 8855446074954330406990) (lf 1761491) (lf 1761491)) (lf 9445818464107210014896))) (node (node (node (lf 9597689991) (lf 1153058410315284712) (lf 9597689991) (lf 9597689991)) (node (lf 8265006124671624773776) (lf 3342711) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244527) (lf 9371864818334892130348) (lf 35738356244527) (lf 35738356244527)) (lf 15101321431)) (node (node (lf 25839664226311) (lf 9445881521099734106302) (lf 25839664226311) (lf 25839664226311)) (node (lf 15906349229) (lf 1144052852273938467) (lf 15906349229) (lf 15906349229)) (node (lf 141300197630113) (lf 8265105214304626065460) (lf 141300197630113) (lf 141300197630113)) (lf 16040911015)) (node (node (lf 14161436819) (lf 3350935) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 9297933718055750565916) (lf 64325524299827) (lf 64325524299827)) (node (lf 1062970472097464460) (lf 8265069192104676802624) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69826438291535)) (node (node (lf 33537050976269) (lf 3195205) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399027) (lf 8855220868584682405918) (lf 34638710399027) (lf 34638710399027)) (node (lf 7986733143) (lf 9372081028500401651824) (lf 7986733143) (lf 7986733143)) (lf 16846315699))) (node (node (node (lf 1138699) (lf 68727732084845) (lf 1138699) (lf 1138699)) (node (lf 12282290311) (lf 963849490866135056) (lf 12282290311) (lf 12282290311)) (node (lf 96111964126363120197550110) (lf 7896044228741662457902) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17248821469)) (node (node (lf 113809185431691) (lf 70926889590849) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403519221903) (lf 9297933711458680799248) (lf 131403519221903) (lf 131403519221903)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (lf 9150666052579048063176)) (node (node (lf 12147925125) (lf 3227925) (lf 12147925125) (lf 12147925125)) (node (lf 134702859460757) (lf 8264961085922410414108) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040714383) (lf 9372081002112122585152) (lf 16040714383) (lf 16040714383)) (lf 140203773485231)) (node (node (lf 8117414157133615939724) (lf 3277145) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12550824091) (lf 8265006123018195828766) (lf 12550824091) (lf 12550824091)) (lf 1108003719927611542) (lf 16712114405)))) (node (node (node (node (lf 9518673074317735018500) (lf 140204444672215) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8191075032088930599054) (lf 3244397) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 9298122870339612098590) (lf 68723570810925) (lf 68723570810925)) (lf 1827027)) (node (node (lf 42334217805837) (lf 9445872513900345131228) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515657) (lf 900827140072210486) (lf 1515657) (lf 1515657)) (node (lf 140200551833775) (lf 8855401021365870575662) (lf 140200551833775) (lf 140200551833775)) (lf 1925351)) (node (node (lf 79724190736521) (lf 141304358969537) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174817457) (lf 9298023783451228373008) (lf 16174817457) (lf 16174817457)) (node (lf 8486466157489704943750) (lf 9372026953419035902006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68726792233005)) (node (node (lf 118209782145159) (lf 3227943) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 9371846795140289593372) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174915729) (lf 8855365009061525962828) (lf 16174915729) (lf 16174915729)) (lf 16175194349))) (node (node (node (lf 9463472261) (lf 2039929) (lf 9463472261) (lf 9463472261)) (node (lf 106113677910173) (lf 3178869) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 8264979109117012951084) (lf 139101174472861) (lf 139101174472861)) (lf 15101305037)) (node (node (lf 112710479093893) (lf 141304358985975) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 106115691421857) (lf 8855301945472603127860) (lf 106115691421857) (lf 106115691421857)) (lf 15906676901)) (node (node (lf 1812127763) (lf 9482761497348356702400) (lf 1812127763) (lf 1812127763)) (node (lf 92487031301390908245950482) (lf 6420178592157042720796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 9372026955618059157562) (lf 1679437) (lf 1679437)) (lf 8855504637150434525356)) (node (node (lf 10671595675) (lf 3277117) (lf 10671595675) (lf 10671595675)) (node (lf 9076653868811560468630) (lf 9150666010240467468316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400341) (lf 9372026966613175435342) (lf 16443400341) (lf 16443400341)) (lf 7852679251))) (node (node (node (lf 11208351879) (lf 1153058410315186360) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 3391869) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823350956087) (lf 9150593961442522431532) (lf 69823350956087) (lf 69823350956087)) (lf 14967038159)) (node (node (lf 43433863553039) (lf 9408965512754617893054) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460010125) (lf 7600761199080276983824) (lf 103915460010125) (lf 103915460010125)) (node (lf 9445602264933595480224) (lf 9150593965840568942644) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9076870068535266164902)) (node (node (lf 1243022086335799314) (lf 3260685) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 64325524299797) (lf 7379481341585722294300) (lf 64325524299797) (lf 64325524299797)) (node (lf 61028197523471) (lf 9371873836529263165504) (lf 61028197523471) (lf 61028197523471)) (lf 110620845065368920025317422)) (node (node (lf 86322065875085) (lf 3342661) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559987) (lf 7084360459103108497438) (lf 105016045559987) (lf 105016045559987)) (node (lf 7986667543) (lf 1212436) (lf 7986667543) (lf 7986667543)) (lf 13724936103172250681444))) (node (node (node (lf 9597722763) (lf 68727329366077) (lf 9597722763) (lf 9597722763)) (node (lf 860209) (lf 918841536836894748) (lf 860209) (lf 860209)) (node (lf 96114251527134608588390430) (lf 9297996778346138517550) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1153045214564941984)) (node (node (lf 113811198713999) (lf 70926621089889) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226767) (lf 7600842263873569800208) (lf 12819226767) (lf 12819226767)) (node (lf 12027736550504854519879) (lf 7600959378354602573878) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 16846266603)) (node (node (lf 10256777031044682629126) (lf 3162391) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424645268) (lf 8855274910680699322396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8781650092016033906830) (lf 7896134315027861192776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372026984762366017742)) (node (node (lf 18144022421519) (lf 3440987) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 9371810767442782191646) (lf 35738222026805) (lf 35738222026805)) (lf 8120885321) (lf 16980549813)))) (node (node (node (node (lf 1597573) (lf 136905775308983) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 3162479) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919687708) (lf 9372026940224896368670) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1728715)) (node (node (lf 81000834017453136398098442) (lf 9335178535360133824700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745468555) (lf 900827140743299136) (lf 11745468555) (lf 11745468555)) (node (lf 9371810785588751548590) (lf 9372026949020989390894) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1925315)) (node (node (lf 10805715087) (lf 141304224751857) (lf 10805715087) (lf 10805715087)) (node (lf 32439284441139) (lf 9371864802941729341456) (lf 32439284441139) (lf 32439284441139)) (node (lf 598025) (lf 7379562422871689527354) (lf 598025) (lf 598025)) (lf 110016824881924623630434348)) (node (node (lf 12416376981) (lf 3522857) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 9150503880653881835548) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175079569) (lf 9150593979034708475980) (lf 16175079569) (lf 16175079569)) (lf 16175194289))) (node (node (node (lf 11074183301) (lf 8658034805) (lf 11074183301) (lf 11074183301)) (node (lf 15100813471) (lf 3309941) (lf 15100813471) (lf 15100813471)) (node (lf 7084401006900703232156) (lf 7896071249239915102252) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2072797)) (node (node (lf 7526974222789667537028) (lf 141304358887615) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59927477723149) (lf 1135017070347386952) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691323553) (lf 7600959377255090946100) (lf 106115691323553) (lf 106115691323553)) (lf 7986864231)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 9297870667660967264284) (lf 133603213615283) (lf 133603213615283)) (node (lf 6241755149) (lf 8265042170506912530496) (lf 6241755149) (lf 6241755149)) (lf 1957999)) (node (node (lf 10671579275) (lf 3211583) (lf 10671579275) (lf 10671579275)) (node (lf 16711622839) (lf 7084324430306089467934) (lf 16711622839) (lf 16711622839)) (node (lf 16376283284) (lf 9372026971011221946454) (lf 16376283284) (lf 16376283284)) (lf 7718199347))) (node (node (node (lf 13356032135) (lf 16980599019) (lf 13356032135) (lf 13356032135)) (node (lf 12148056197) (lf 3506559) (lf 12148056197) (lf 12148056197)) (node (lf 34638576148527) (lf 9298276000423524368428) (lf 34638576148527) (lf 34638576148527)) (lf 14966972575)) (node (node (lf 43433863667727) (lf 70927023808625) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 9371648630159615164432) (lf 1433647) (lf 1433647)) (node (lf 1663171) (lf 9372026952319524274228) (lf 1663171) (lf 1663171)) (lf 16712016103)) (node (node (lf 10537312403) (lf 3211535) (lf 10537312403) (lf 10537312403)) (node (lf 103915996995733) (lf 9371729701549977747484) (lf 103915996995733) (lf 103915996995733)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (lf 140203907735787)) (node (node (lf 121506840682637) (lf 3260743) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001394393267) (lf 7084369466302363254814) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116164759) (lf 1540156) (lf 135804116164759) (lf 135804116164759)) (lf 13724936101522781798452))) (node (node (node (lf 10403045515) (lf 139105067245805) (lf 10403045515) (lf 10403045515)) (node (lf 1368229) (lf 783713199668355102) (lf 1368229) (lf 1368229)) (node (lf 140200686117051) (lf 8855301942174068244526) (lf 140200686117051) (lf 140200686117051)) (lf 827427)) (node (node (lf 113810124955783) (lf 116061638510497148659695712) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384938639) (lf 9371729694952907980816) (lf 131403384938639) (lf 131403384938639)) (node (lf 12027736550504854511622) (lf 8855355989767643299894) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040943819)) (node (node (lf 84023517546408279781031942) (lf 3293463) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424767508503) (lf 7600923335263932383260) (lf 65424767508503) (lf 65424767508503)) (node (lf 13893214353) (lf 9371873840927309676616) (lf 13893214353) (lf 13893214353)) (lf 9372026984762097385646)) (node (node (lf 86441664369572614550798350) (lf 3375457) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 33539064504365) (lf 8265042151815214858270) (lf 33539064504365) (lf 33539064504365)) (lf 189124053827670) (lf 66528440377399))))) (node (node (node (node (node (lf 286725) (lf 113039213253971786519461942) (lf 286725) (lf 286725)) (node (lf 105014166282383) (lf 3195235) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 8855355976573503766558) (lf 35738221977645) (lf 35738221977645)) (lf 1007643)) (node (node (lf 1155085) (lf 141304224653533) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 878307491996762156) (lf 1450149) (lf 1450149)) (node (lf 105015911309487) (lf 7600977388355065577518) (lf 105015911309487) (lf 105015911309487)) (lf 876579)) (node (node (lf 7600842271574581174410) (lf 116061638501487749844697152) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12953460911) (lf 8264961079325340647440) (lf 12953460911) (lf 12953460911)) (node (lf 127008023109831) (lf 8855401025763917086774) (lf 127008023109831) (lf 127008023109831)) (lf 62129722712141)) (node (node (lf 14429708439) (lf 3178785) (lf 14429708439) (lf 14429708439)) (node (lf 65425170161687) (lf 9371810766343270563868) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101190289) (lf 8855446071655795523656) (lf 15101190289) (lf 15101190289)) (lf 70926084202545))) (node (node (node (lf 1597579) (lf 135805189939383) (lf 1597579) (lf 1597579)) (node (lf 53328528777233) (lf 3309935) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557187741) (lf 9297942734051098345516) (lf 106115557187741) (lf 106115557187741)) (lf 2056347)) (node (node (lf 112711552835723) (lf 70927023792191) (lf 112711552835723) (lf 112711552835723)) (node (lf 15772115119) (lf 1080971125838446656) (lf 15772115119) (lf 15772115119)) (node (lf 1581121) (lf 7527109350565335220276) (lf 1581121) (lf 1581121)) (lf 7852630117)) (node (node (lf 11879456909) (lf 141303956250817) (lf 11879456909) (lf 11879456909)) (node (lf 63225475784723) (lf 9150593946049359642640) (lf 63225475784723) (lf 63225475784723)) (node (lf 5302231115) (lf 7600959380553625829434) (lf 5302231115) (lf 5302231115)) (lf 139104396091565)) (node (node (lf 828750302433935496) (lf 3309875) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322647) (lf 9150512887853136592924) (lf 135802505322647) (lf 135802505322647)) (node (lf 1080987069697294480) (lf 9298276018015710412876) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16175177905))) (node (node (node (lf 2617368583) (lf 141303956299961) (lf 2617368583) (lf 2617368583)) (node (lf 12953329809) (lf 3252619) (lf 12953329809) (lf 12953329809)) (node (lf 9298023808193998979228) (lf 9371810775139363586092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6510338135)) (node (node (lf 1171471) (lf 140204310257855) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 1144027568137027662) (lf 11611185293) (lf 11611185293)) (node (lf 141300197728433) (lf 9371846808334429126708) (lf 141300197728433) (lf 141300197728433)) (lf 15638257863)) (node (node (lf 12013723795) (lf 3293443) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322962) (lf 7600833263271384809500) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832738445) (lf 9298077853035035983936) (lf 14832738445) (lf 14832738445)) (lf 62129856700463)) (node (node (lf 18143888187405) (lf 3350935) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 7600842271570151194654) (lf 16711688377) (lf 16711688377)) (node (lf 7986667603) (lf 9372063005305799114848) (lf 7986667603) (lf 7986667603)) (lf 16846348531))) (node (node (node (lf 1187977) (lf 9372081034555501134010) (lf 1187977) (lf 1187977)) (node (lf 12282355879) (lf 3309953) (lf 12282355879) (lf 12282355879)) (node (lf 34638307647519) (lf 7896026214343152943150) (lf 34638307647519) (lf 34638307647519)) (lf 12987084341976450695200)) (node (node (lf 81605370723245044590043142) (lf 70927023611969) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16040468655) (lf 8855148803294062952464) (lf 16040468655) (lf 16040468655)) (node (lf 1459221259950292996) (lf 8264979114614571089974) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 16712081641)) (node (node (lf 1220741) (lf 3457297) (lf 1220741) (lf 1220741)) (node (lf 103916265447573) (lf 9297969746852769595420) (lf 103916265447573) (lf 103916265447573)) (node (lf 13893165199) (lf 9372026958916594040896) (lf 13893165199) (lf 13893165199)) (lf 140203907735727)) (node (node (lf 121508719730829) (lf 3162451) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528610995) (lf 7379562407478526738462) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108007568553951430) (lf 1998964) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104933028069)))) (node (node (node (node (lf 155659) (lf 140204444672243) (lf 155659) (lf 155659)) (node (lf 122606218043535) (lf 3342691) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 8265069173412979130398) (lf 68723839311917) (lf 68723839311917)) (lf 1810635)) (node (node (lf 42333143965709) (lf 139104664527037) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515697) (lf 1144009971319816227) (lf 1515697) (lf 1515697)) (node (lf 140200551866543) (lf 8855364992568851546158) (lf 140200551866543) (lf 140200551866543)) (lf 1925349)) (node (node (lf 18143082831885) (lf 141304359002305) (lf 18143082831885) (lf 18143082831885)) (node (lf 11879686289) (lf 7600923328666862616592) (lf 11879686289) (lf 11879686289)) (node (lf 7896134315035445444742) (lf 9150593966940080570422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68727060930637)) (node (node (lf 118208171532435) (lf 3293473) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669491) (lf 8855337961075482624028) (lf 135802102669491) (lf 135802102669491)) (node (lf 13758963857) (lf 9372026963314640552008) (lf 13758963857) (lf 13758963857)) (lf 13577380161132188991536))) (node (node (node (lf 1409392645) (lf 9150697582724241866934) (lf 1409392645) (lf 1409392645)) (node (lf 10625756967207516225552) (lf 3482023) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 139100906021021) (lf 9371765739143089799212) (lf 139100906021021) (lf 139100906021021)) (lf 6510321693)) (node (node (lf 95118293082253) (lf 115457138711704186634616894) (lf 95118293082253) (lf 95118293082253)) (node (lf 128654538801290) (lf 918844288233209928) (lf 128654538801290) (lf 128654538801290)) (node (lf 70922862583869) (lf 9297996781644673400884) (lf 70922862583869) (lf 70922862583869)) (lf 15906709733)) (node (node (lf 1204243) (lf 9482770506747171569856) (lf 1204243) (lf 1204243)) (node (lf 63225878437907) (lf 9372026932528314974224) (lf 63225878437907) (lf 63225878437907)) (node (lf 15772278987) (lf 9298167921729048674362) (lf 15772278987) (lf 15772278987)) (lf 139104127393965)) (node (node (lf 101165808402568) (lf 3178813) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653869361651925142) (lf 8855446047466539712540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 9150593980134220103758) (lf 1728659) (lf 1728659)) (lf 1990771))) (node (node (node (lf 10134560903) (lf 9445854497302812360888) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 3449251) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 8855364991469339918380) (lf 35738356244511) (lf 35738356244511)) (lf 15101321423)) (node (node (lf 43431850270727) (lf 9445881521099733975230) (lf 43431850270727) (lf 43431850270727)) (node (lf 15906218125) (lf 6420169578360718196752) (lf 15906218125) (lf 15906218125)) (node (lf 7121298999747529801888) (lf 8855401024664405458996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16577781959)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 9371720694350722990108) (lf 64324987412501) (lf 64324987412501)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (lf 69826438094895)) (node (node (lf 85837127663781805736280084) (lf 3227973) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487963) (lf 9150368773764572102686) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376054807) (lf 9372081032898448162936) (lf 6376054807) (lf 6376054807)) (lf 16309182643))) (node (node (node (lf 1006739467) (lf 70926889558125) (lf 1006739467) (lf 1006739467)) (node (lf 15503646887) (lf 711654505380560924) (lf 15503646887) (lf 15503646887)) (node (lf 96114251527134608856891438) (lf 8264979110216524578862) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 15101304993)) (node (node (lf 96216999387271) (lf 70926889525345) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819226791) (lf 9371720687753653223440) (lf 12819226791) (lf 12819226791)) (node (lf 47834058006599) (lf 8855301946572114755638) (lf 47834058006599) (lf 47834058006599)) (lf 1925227)) (node (node (lf 1237015) (lf 3277077) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8855256896282189807644) (lf 134702322458773) (lf 134702322458773)) (node (lf 131406606491847) (lf 7896125307828606435400) (lf 131406606491847) (lf 131406606491847)) (lf 140203773452495)) (node (node (lf 8117414155484147122316) (lf 3293529) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16845856947) (lf 8855301933377975222302) (lf 16845856947) (lf 16845856947)) (lf 1108007568553853078) (lf 16712114357)))) (node (node (node (node (lf 1106053) (lf 140204444672183) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 3260781) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 9371909846634584522782) (lf 68723570810909) (lf 68723570810909)) (lf 1827019)) (node (node (lf 80999653353768227677749252) (lf 9445872513900345131196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1908921) (lf 878307492936286266) (lf 1908921) (lf 1908921)) (node (lf 140200551833759) (lf 8855446057362144362542) (lf 140200551833759) (lf 140200551833759)) (lf 1990887)) (node (node (lf 88520417992845) (lf 141304358904033) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686353) (lf 9371810759746200797200) (lf 16174686353) (lf 16174686353)) (node (lf 1646665) (lf 9298276005921082507318) (lf 1646665) (lf 1646665)) (lf 110016824881924623630630988)) (node (node (lf 7896026205551422750854) (lf 3260711) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 7600977378459460927516) (lf 105015642841255) (lf 105015642841255)) (node (lf 16175079625) (lf 8265105227498765598796) (lf 16175079625) (lf 16175079625)) (lf 132507192107185))) (node (node (node (lf 10000343173) (lf 70926621139061) (lf 10000343173) (lf 10000343173)) (node (lf 123705863954589) (lf 3195253) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 7379562415175108132908) (lf 139100905971885) (lf 139100905971885)) (lf 16980386013)) (node (node (lf 112711552835717) (lf 141304358953199) (lf 112711552835717) (lf 112711552835717)) (node (lf 59927477755949) (lf 1008916280780783688) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197744829) (lf 9150449850652492824628) (lf 141300197744829) (lf 141300197744829)) (lf 16443547813)) (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (node (lf 92487031319405306755432466) (lf 7084261378811794538524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7315497035) (lf 9372062984415078187066) (lf 7315497035) (lf 7315497035)) (lf 9298240007368015970476)) (node (node (lf 10537361547) (lf 3309885) (lf 10537361547) (lf 10537361547)) (node (lf 12416639157) (lf 9298239962830412316700) (lf 12416639157) (lf 12416639157)) (node (lf 16443482261) (lf 9372062995410194464846) (lf 16443482261) (lf 16443482261)) (lf 7852679219))) (node (node (node (lf 13355835527) (lf 1153058410180968632) (lf 13355835527) (lf 13355835527)) (node (lf 12148121765) (lf 3416479) (lf 12148121765) (lf 12148121765)) (node (lf 35738356146207) (lf 9371954890327439704108) (lf 35738356146207) (lf 35738356146207)) (lf 17114587351)) (node (node (lf 25840603750411) (lf 2105473) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739076749) (lf 8264843985735028801552) (lf 130303739076749) (lf 130303739076749)) (node (lf 9445602264933327044768) (lf 9298167918430513791028) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121098345)) (node (node (lf 1243022085866012676) (lf 3293453) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916265447603) (lf 7895990175650529263644) (lf 103916265447603) (lf 103916265447603)) (node (lf 12322920488879339946054) (lf 9298122889031309770816) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 110621361578709332567638062)) (node (node (lf 88521223348365) (lf 3162439) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819341499) (lf 8855247890182446678046) (lf 12819341499) (lf 12819341499)) (node (lf 65426780905495) (lf 1228822) (lf 65426780905495) (lf 65426780905495)) (lf 112434676557187077582389300))) (node (node (node (lf 10403029131) (lf 114852675792889672658419804) (lf 10403029131) (lf 10403029131)) (node (lf 860217) (lf 927827290380066844) (lf 860217) (lf 860217)) (node (lf 96114251522628260181950494) (lf 9371783754641110941742) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 843877)) (node (node (lf 96217938911371) (lf 70926621089857) (lf 96217938911371) (lf 96217938911371)) (node (lf 16040583343) (lf 8264925050528321617936) (lf 16040583343) (lf 16040583343)) (node (lf 12027664488512367419398) (lf 9371846809433940754486) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 15906726091)) (node (node (lf 10256777044239291965458) (lf 3211543) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 13893214409) (lf 8265069196502723313736) (lf 13893214409) (lf 13893214409)) (lf 9372026984762366017710)) (node (node (lf 34636831121431) (lf 3473755) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738222026797) (lf 7527172388865490616350) (lf 35738222026797) (lf 35738222026797)) (lf 8120967241) (lf 16443547829)))) (node (node (node (node (lf 1138823) (lf 140204310421719) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 3211631) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 9298275992726942973982) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2056403)) (node (node (lf 81000834017453136196747268) (lf 9445872510601273245884) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15772016813) (lf 918841539252813888) (lf 15772016813) (lf 15772016813)) (node (lf 9371810785588751548574) (lf 9372062977818008420398) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1990851)) (node (node (lf 11879456911) (lf 141304224751841) (lf 11879456911) (lf 11879456911)) (node (lf 30240126951443) (lf 7896134284241535614992) (lf 30240126951443) (lf 30240126951443)) (node (lf 15638012103) (lf 8265006138411358617658) (lf 15638012103) (lf 15638012103)) (lf 110016824868412175078228012)) (node (node (lf 10805764233) (lf 3162419) (lf 10805764233) (lf 10805764233)) (node (lf 135801968418983) (lf 9298077833243826683932) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069697327304) (lf 9371954907919625748556) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 141303419347177))) (node (node (node (lf 738671712145571973) (lf 141303956300021) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813393) (lf 3342709) (lf 10805813393) (lf 10805813393)) (node (lf 9298023808194401697964) (lf 8265006130714777223212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1810589)) (node (node (lf 7527046280383705464964) (lf 140204578889967) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685025453) (lf 1144024269602144328) (lf 12685025453) (lf 12685025453)) (node (lf 141300197744801) (lf 7896107282434980642868) (lf 141300197744801) (lf 141300197744801)) (lf 7449927751)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 837769598330101906) (lf 9371657643955939688476) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7315496973) (lf 9150485886046581620800) (lf 7315496973) (lf 7315496973)) (lf 69826572574827)) (node (node (lf 12550660251) (lf 3244351) (lf 12550660251) (lf 12550660251)) (node (lf 12953526453) (lf 9371720695450234617886) (lf 12953526453) (lf 12953526453)) (node (lf 134155184259220) (lf 9372062999808240975958) (lf 134155184259220) (lf 134155184259220)) (lf 16577896691))) (node (node (node (lf 7305658333200028598407) (lf 16980598971) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15369412773) (lf 3178881) (lf 15369412773) (lf 15369412773)) (node (lf 34638576148511) (lf 9372062976718496792620) (lf 34638576148511) (lf 34638576148511)) (lf 17114587295)) (node (node (lf 81604190059559036492267526) (lf 70927023808609) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 6346391609265000529936) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 9298276004821570879540) (lf 1728707) (lf 1728707)) (lf 15638257865)) (node (node (lf 1220755) (lf 3244303) (lf 1220755) (lf 1220755)) (node (lf 134702859460787) (lf 7084360458003596869660) (lf 134702859460787) (lf 134702859460787)) (node (lf 16040714443) (lf 9298167925027583557696) (lf 16040714443) (lf 16040714443)) (lf 132507192090799)) (node (node (lf 121508719763613) (lf 3293511) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107355) (lf 7600878300367170224158) (lf 12685107355) (lf 12685107355)) (node (lf 135804653068487) (lf 1556542) (lf 135804653068487) (lf 135804653068487)) (lf 13724936103172250566708))) (node (node (node (lf 1171595) (lf 139105067180221) (lf 1171595) (lf 1171595)) (node (lf 1450151) (lf 878307491057238046) (lf 1450151) (lf 1450151)) (node (lf 106115691372719) (lf 9150449847353957941294) (lf 106115691372719) (lf 106115691372719)) (lf 876647)) (node (node (lf 113811198828687) (lf 116061638510497148659695680) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 7527082309176361648144) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211393167559) (lf 9150503894947532996662) (lf 118211393167559) (lf 118211393167559)) (lf 1958123)) (node (node (lf 10671546515) (lf 3326231) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680279) (lf 7896071240443822080028) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101190345) (lf 8855401035659521736776) (lf 15101190345) (lf 15101190345)) (lf 9372022478413690945710)) (node (node (lf 105014166282395) (lf 3408225) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 9298059819944828796958) (lf 33539064504349) (lf 33539064504349)) (lf 189124053745736) (lf 69827109511223))))))
set_option maxRecDepth 524288 in
private def p529628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc41bb869b0df2378c29f8e571bb604dc1bf81751bbe002404c809b03960ad46ee8e6187ae0aaa72fc031026239760e381529cb7145c70f8e351ca139661bb807f05ba0bd417282f11bbe0dfc6ed87cb1c7a395c6ea8131006613a44e589cd13a224e449e8945137627ac4b785ff02a6055c41a834910560d0445083cb07b211cc2048ddc9caf05040158343007a0d6414c4e319bae38bc2d88de900ae159c26d86cf0a2a170c71881769cab05040154e4b8f961a82722c8ab095e11d2721c8690e3d38c67188ddf1bae38bc02b84db0ace16c46f486cf0a22145428b85df1c6e379403f897512f224e44a089cb137e390c16e8e451c960ac41e58477115637ac7288dd10232040c0df82170ce6394c6f186a91c92138c29a80be9ca715243d185a49ca3145c36784db0062387c7288de29c97272c7228e4305ca015c26d85670b6237a436785110a2e391c7208e4b1ba20b6c0188e519c9a379c727c6ab1bf939363df86b30d41392e02b84db0ace16c46f486cf0a22272c28b85150bbe01fc08c82cf0206378c3548e49005604bc72581bb042d392e02b84db0ace1b3c288851713961aa4724811912d2393405e85351c9539360e281d71baa00cc0a94e4b8d52272c2714e49805a13a2722ce4300ae136c2b385b11bd21b3c28885170a2a17642ef807f0d361be43808703053e38f46f18e1f1ba204640818e45042e18a42a381dd018139160dd81b500560304016853509cd390e02b84db0ace16c46f486cf0a22145c28a85df00fe37e46f781190566374437c8e429c63375c717805709b6159c2d88de90d9e144428a85170b8601fc17a8df9023237440bb897512ee24e449e89cb1342387c6f186f91c6138be2b3805700fe07cc717810b05ea377a720c2c7059239126f7c56700ae37bc6fc4e319c62228402b84db0ace16c46f486cf0a22148403f8dd705ea37e408582b3023a0f2c1f18489035e376c1e48253026e20ac3d783389c63015c26d85670b6237a436785110a42145c28a85c31c6e379403f8dd71c62377c17a8df9021604742cd81f3035e06a40bb839312ea24e44e58e41056612446348d030e8e3452718c05709b6159c2d88de90d9e144428a85210a2e170c71b8de500fe375c717817712ea24e44e58e491baa38c4019867709d1392602b856709b616c46f486cf0a2a170c6eb807f1c5e05dc4bc8941137e25d449c89cb0892144428f85210a2e177c7208df102f611d41e582b305620b941788e471bba12b41e68dd91bb606943e5829904b61a82723c2cb059a39166e88e439c3e378a720c05709b601fc37c8de31c3e374408c80391bf200ac14f815d017538f635186a91c771a8471ac6f91bc538c64bc8941144225d449c89e91396159c6ea81a9006604742fd84e509d237e433185350cf20b7471e85a48b6338dc6f2856700ae136c03f8dd70baa1af471d85b11bbe38bc456817712ea25f449c89491396292c406867b0f5e38d428785150a2e1b4c7188dd51c7f00cc2744e359c7e196471a4e3f9c6e379435e8e3b1bae015c2b385d50b62377c456807f1c5e05dc4be8949149620343d781030216047408d82f11c6206a271ace371bca1af471d8dd70baa16c46ef88ad00fe38bc0bb897d1292292c4068685100e25e44a08a211bca377c45686bd0ff617ac3108217023a08ec6fc8e3505ba38f63c087529c771fec2b3805709b601fc6eb8377070a0e1c6ed8ddf07c60bd408582b304221a5434d8515068e05342f54e398012003c0be4e358ff620d441d8deb0ce638d271bc56700fe388c36582f90dfe37e42cd87789c6b24cc49a885b11a938ce1a581508b630bd403f8df90232374402b8567021608440f9811b023a375c71a817712ea25dc49c893d139626842d886950d2e1aec36586d3056637941f183d71c66376c6ee8dd504a61ee4099834b066916c63fd84db1bae37ec28885170bd606bc2d885b307760f0470f83431bc6376c37c82530f7204dc15983cb067138d66eb8377070a376c1f182b30d360d1c1a08141078206aa719cdd71c660ddc1c283871bb6377c0a083e3068d38ce2b380571bae01fc7188ddf05ea042c15981f307960f8c0bb8ddb12ee094c3dc8137127a268419c4e319bae1fec03f8449115a38bc0bb897d1292292c40687b10f72379c6ed836502820d0c1dd83b29c5f159c02b81f303ee040c08e8dd882f711dc4df894112f205de0bb800b02f5201e4038681101538b643487d50fb21a9c1aa8e2b9bc622246ee4e29809213e2713c6c1009238962e884fa9c47015c26d85730d961442710c6bb0d7a1b046f28de10ae6136c02b85109c3f00c429f86a909cd387633b867f0e3d386e33d86850e3d38661bb83851bb61f1470bc36502820d0a70ac399028e065a709c7b1107217544034e118ba605d2707c1190b49383616e82e11c170abc704c07f1ba5381e1a683551bb637540a080390055381612987b70d15380e1ef80830561380628b84e29bff010400086cf09b637f428885130ace17946e980451bad37f628b84e89bf7136c28a85830a2537e602b8567020937de25681f908e537d6029811d0402040a6f9c3cb079a376c1d08147068d37c616e807f056604146f7c10b023a06fc10b40a1857a073404ec09d00060282073c10d023204946e98dd905c207e4072c0e50012039a6f6c1191ba1) (q (ReplayFast.packedGroup 6 0x3f4e0f9820d0406374c6ec806f021e03827e8c26b0da93f3e6e78dc711de372a7e6c38110093f2e18684d89cb339646e94fc9829605343144f6f800e00143db834f1edd3f1e3e286a09f8b290449c89e90bf13f0e4a689a88c03170c41a86009f83273452989ea9f7f12dc6ef48bd917a37927decef913953eee50a8fb9948e28e24b2c94d12c93ede7cd87da8973267c49c84b892c325144b04fb587c20f7c314452b8a5614a43ba4fb39ba2374c03a80ba9f63170c0bc4faf83ee05ca7d6c7751bc93b9e773899e9f57250451c87d49f53267c49c8a350fb53e9e359888f06da1fe2686cd0d102e37020a0c7c506ca050470b8fa589160d127c5c14106ca3e2a7d1c83f0f7e0db444287f89eeb3dd46ed4fa194a626f2365c6cb1bc907560ea8dd09d7b0ddc1c3838510a3377c75e8dda909b213414b88509f3f040c6e94f9d8faa3e6e4e88a2514753e660a08dda9db31f1476c4f1b9e3625d277cc939133d25fe4bf8f990fa91f2e3e58ef89f33253451f41ff83fe37627cbc9cd127a27ac2ff4f9594823e4e52889ca9347291c4d14f9183c237427c7c9611f1b28944e04f159e2a29027a6cf4d12e9285e4a28a169f170f8c1a24f899d7e290a7bbc8750d4e1edc7bb4f878f8e1bd443345718ae2374a296c52b0a5a0ac21edc7cb07b515c602b86cf09b6177c2b8851483b307646ec4f6f9c0a3dbc19a4f85800e00143db834d06693e0e6ed839b1d793dfe7bf84409f0325dc0bc4f7f887e071415a809c8df30f2c03c86f9059e0ac21aec1410f960d741a14f7d8f7e20fc4154f7b83f605d27bcc8751eef0d343ee43dd83ea05ca1edc14106ba0d141ed83dd0c513dd626d807500ae39527b9c1fb1ee30b840744f6f934a28945054f6d927225d40bc4f6b800a05e27b4c1fb02e53d9e1658ddc9ecb29444ba4f6389b6015c2b98514822f045c6e94f618efe15ec3bb4f5f8cca18027aec6ab09c53d6e3d8883910053d666f282f71bbd3a463d88e909e9300040bc407f856a01fc7a44f578ada1e6c08448898df22224166873282131b243be4107820e007c0844f55813a28644abc9fb12ad3d4e00280011ea307dc0ba4f4f879a3a4a7a6ca5114213d2e17c82b5057a374403a8f498dfe0aba7a3c2dd0dfe1de27a2c005000600040ba8ef59dea03a27a1c6ff0ee93d064a489ee9e7f06bc1c983c9105525f64be89fb149524c64988dea9e7b24cc6f54ee59dca276a79dc075022e075c05e4f399cd6281a79bc15d00553cd652889d69e67263c4fd8a669e630be46e94f2f862a0a62796c143027e18a2795c2f902093ca62388979148e26fa793cf2302f13c963ca8de29e4739d44bd4f2194a2256a78fc07900553c762ff89d71e3729444f448bd917a377a78cc9df0d1625245064f178ba217fa78ac9391e2728d43ea4f119bba0d746ed4f0f8d7e13e2786c5e51bc13c2e03b81d503853c264af8f07948e276a782c96313f6289a781c1f302e93c0616782cb1bc637743538875069a1f5a77fc7cb1bb53bf638d8717056a21a42234ec98de21d5a75bc1411d6d20ce3e58ec910653bee7678dd09df30e6c4194ef782e63bd64af8ef3948e25e2778ca4d02f23bbe4a6897e9ddb20cc6f44e93800e00147494eeb82f225d449c89e90bfd12e651a87dc89470e4c25c84a29dd3048c18880ba9da33b446e84ee794a228d2772ca471441398603c82cb1cc13b8e4d38ee19d7605e2749c7b71d253b7e0b28dd49dbb1ec43ee4edb90d221bc22084b71bd53b660a0835d07aa0d12758c6c91d613b5e1f18ed09dab21cc47f4ed386921062768c0790dfe0aca767c07905653b363538ecb927a281c3454ec98d761b3c27c8de09d8f20f43ea4ec5896a0d741ea843c9d87001c00287b906713b064bb8ebf94a6268275ec14106ba0f5419f4ebb929225f20b5c16b1ba93ae637c8dee9d6f1f2c1a34eb5803e1be41f182b09d6725244b14eb1918a1dfa757c06f1d5b0b3c6e84eab826e3aa61a581569d4f19e433b8ea5915a0b843ad4e1182623842751c3cd06653a8609885d302f13a7e33d86771d3b17444064e6d8cfa19ec1e68e6c9d3700841bb83871d330d0c3e58de89d2f0e1c0be4e95870e05da749c34d066d3a4641c88089cdb04dc7364e6f803e39ba02dcde100b6375a742c37f02f1056e7428dd682ab056c00281549d1f0f2c1594e8d897e3762745c9391d1325a40a94e878de61e4c3994e8580a6374a741c1591d03003c04f4e7f869e055a4a5c94d129539f633e802f026200526d7ce7d1cfe36bc47b8d4c9cff23d447d8d509cfb36c46d688f91a9d39ee19f8dda9cf30c5c1898c8f11f631e2738ce711bc939de5248e75944a2772739c4a31bbd39c637987930ef5016602c8dd69cdf1be41574e6d86fe0ce2735ca5313b139a66ed83d91bb9399e01186c91c950d8e1ad83630531399601780149cc712bc438841a9cb3145c2a785c309de378426d80570a1d395e0188e1f0a7e275404f8959929a2562718c6c90ada1e543bc4e2f8d661e8c44087329bdf01fc17a83e3056516c603f8dd709b6015c2b385b11bd21b3c28a85110b86177c28b85210a3e38bc71883771cb237e4138810d023a047c08c8dd91ba200c472d89cb139e274449c8941128a25d44a9896f1cbe375472b82af05660ad46f783e307ae376c6ee8137039605d400480969caf) (ReplayFast.packedGroup 6 0x3e7a392cde31bca1bc418887ad0f02375448c87251bd21af43a988ad1bbe12fc25d81b08e4b170c348868d105617941bb83b91bae0a64098826702f204140228dd28a2b37ec05b80ab00723a64351802d0a2e13a44e58939143a275c37286910d1a00ec01a801d0032005c7d28de519c23fb42d285150f021c941888de11bc61ae43d68e290d7e1bc43f88dd3020a040c16e8753114220a44978de909023fac6ef4ce19f4a37ec01c8e990d4600b428b84e9139e250450a89cb127228744cf86e50076338435c87f10b0215fc1658ff29ff320a46f44ff39bc6379415a86a31bba3fcc7fa8dea9fe73774348868f0d1a00e46ea803b006a24d47f9830d1bd220bc1bb83b90532099c1d4839f1d9e375c6ed83cb0262094c1a583309feb1bc43c188730e313fce6f286bd0ff6378c378854f126a24ac450865b0eb60b74767886508fa23527f3c82f1bd13e9601a86e51f4a3cde2b285229bf700e4372868d006a007400b8dfb0c7615dc79b4fe18b5a16ea764c3451bb537ee01c8dfb1d331fb42e04dfb807237ec2e04e298d7e38a26fdce991142005c00e803500721a343728dfb1fda3f9c16e86a3005a145c27489cb127228744dd868f00321acc3f887f71bc60ac41e5848f1bbe3fcc6e98ff50b4a3f847648ff78a2a37827fac0a9024a37640fc8df708e6377425384469d93228416e87810ece37942aa8ec89fe7005c00e803500723fb416e82f91c1e37943c08fe10de21d4c28a86bf1bc13a6600b801d006a00e434686e51bf63fb434780191d320ac27f8cddb1fdf1ee43454fed8c663cde2dd85230b5a145274ccdfb1fce1a44347868d1d3237a4414882b1fc2099c24387750b4a383c18483009d333cdc6fd868f0d1a00e401a801d002e3a642de8fe10fe21dd44958de5114a37aa74cc6e50d1a3a627f5c68f0d1a22b44538bd99bca2f646f54f379bf61b94347868d006a007400b8f370eea3a647f0c039003216b42dd863f0b36030279bcfe70d221a3401c80191bca3cdc6f48829105616b413384870b7618fc060830902320c0279bcdfb1fce0b74351802d0a2e13a44e58939143a1b94346803900321af479b85ad0b7a16ec35987f10c7e378c06086f10b361d4c49587831bd512362468dde9c5315547144dfb9fce0b74351802d0a2e13a44e58939143a26ec37286910d1e1a3401c80350032005c2a78d310562148c2e085630d661fc43f685651bf616042bf8de31bca0304378863f0b76187c7f5882912563f846f44feb87960b74348868d1142123c6ef88d511a220bc49a8377094e11ba7f4c47b1bbd3f9e3478fe580320aba7f1c38d073a0a627f0cdeb114a1af43ad4fa58dca1a3479bc035003a005c74cc5150a4536862228ddc9a6313fc2914d2d8c4216ea460cde91182377a670c03919bb1acc2e04cd9838a054a66ac045002916f62d685bc83c30e8441740c3805a00cc06181e11ba9332e2d685b88c1b136c32d86570a1917062e0860d0b79332603c80391e6e030a39dc411011e0b666ee82d91ba101fe17c807e83e3020c0dc82b083d307c430981e88e6f1cec347873681f7006c01280ba81ef03ec07b802a99870ddc1bf8f99175d33062e98bb997723782029c05300ea00aa19fc399067d324634a86d306020c1415848318d2a1a6c414482d905a1a5c4184bd98f361dd25ebc5670a212eee33985a70b421e8c2a64bb989b6170c2ea85150d9f1b3c6f44bb58a9e13d427b86bf00922ec66f2856d1ba52ebe1bf83871d32376a5cdc5af0f9e0d0a5c8c5290cb618a25bbc199033a133a5a9c6110c16234436488ce88b70f1c48a84d088b31f143fc445796a611645ae8457167d116622c845b16692d4e5c38b5308d62cda5bac2a30d412d8e0db81b905652cee1cd834091c30634397c3bb03591c9e0a581b90689059635486ab1bc6379c44687270e5e22044478deb1bba12bc6ef8b9b09c2238459d8b6311ce23ec3fa87e90fca05946e58cd91baa0fd41a585bb16ea34c25b1cdeb11c22cec2598dd9048612bc6ef8b6311ca1fd43f487e502ca33546e38dd507ea0d2c69685bb16eb376c24585af06852d8e3f48dc0967712cc6ec8243095e377c47c88f717721fd43f2816519a637542dd834b0b5e2ce66d08dda91c337ac2598dd9167620d447c88f711c22ddc11e82490fea37ac2578ddf175e2d8c5c78b7516722e445914baf9bd612bc6ef840907f2330466e8bd719562e46247857f15f12dde5d787f50812334a59dcdeb16ee23ec59d87f50fd22ec42048cd496ef1fd43f48bb50812336259dcdeb11ca1fd46f584b31bb2092411e84af1bbe1fa45ec8b6517762cec5c883f50afe33245bb4bd99bd612bc6ef840907f233846618bd9195a15fc6644b9b8d52378c3558de7110237ac4478ddd096637646488243173623dc3f48b9d08121fd46654b9b8fea2e6a664c48f15f52e6e6648409173532463548de30d56379c4408deb0fd232426d0cfa5068532466488da111f2366a648c8f711f63672647cbb91b96239c6e04bb991f223846e24b75977223845da4b2387ea10245ba4af983e6041c6e98b2315f203745904b2381a603446474afb83e6041c6e98c911646037457d4c9181a2034c6484fdf87960ac27eec0c31ba13f6e4cf8a51135d0f7602283dc9fb3010402b817303ea374a7ebc2f51ba53f5646d88d91b0d))) (q (ReplayFast.packedGroup 6 0xc443d68919049a16ec2f58613117608724a0c0391baa04c401681f508fa25d44bc8939128225a44af8153038a07246ee82cb0b7b00640608b4b021a039225fc4c10a6a040c2b380390d1a005c28a801d0a263a6417b85ad007604942d485bd097e18fc2dd43e79bb60f9c6ef4b4b80320b7415749458262054c0bc882b9eca25a225fc6e10f02374c02285c3007237540988de31bca1bc4351802d0032030415a83110f5a24bc26484bf1bba377c0fd817512ea24e44b48a1102ae054c3cac4170e31130608185671ba6011401c868d002e145400e851305ee170c6ea86a3006a00b427589cb13a224e44a2897512de11f46ec812509811dd61a18dda8983170c6ea813102de05d40a981f3038a09341e281ac88fb0114098844783ea05d217bc6331fc10bd61c78dda859f04c402585d71ea1089631f863b0181040e1128515003a1a3400b85111bc21a8c348868f0072375401d8035005a0064167847d16961acc3588de305ee11144e5893912ea287415782dd088e1e043cd87ab1bca1bc435f87550ea615544508dd302060bc417a81f30532377c7f58de910560e5441483771bae170c098804b02f9111e347822500320ac401686a30a2a007434680170a22378423e82f7088a273449e89eb16961fdc3ca82cf0d2200e42d185a70c7602d433185bb0a32187c31085ad173217ec6eb85d11bd220bc1d083a710520fc448d844688f73df46f444458a3213a217bcb4b0d66378c3fb86b10f2a11f416782250a2a007434680170a223784351868f0072375401d8035005a006c00c8deb0eea169c2d087810a6a02d427589cb139e24e44a08975137628545d487ad173a375c17b8ddd088e111423d8ddf172e3764260829900320bcc15742f78d461a3c00d801910e61c847a58dd305620abc1e582dd05ee377c25781fb172611b25cec6a30b4214d427589cd127a27ac4e5893913ae1ac4348868f0d1a2e725d4c3150f3a111c6f28ddd174f21cc5a24b9f888e37725cec5a10c76169c6f585bb0a3216b45ce86651bb237d46e98e291bca1e745cf882f1bd22e9641d8f16973f2e7c5d1c18504992e7e1dc829904ce0aba5cecd891b1620ec4768de91a7a20bc1ca83a91e5d1dd66f58b4b0fee1ac43ca847d044a145400e868d002e14446f086a3007200ec01a801b0032198c31985bb0a32392430a85ad1396273433a8939127a275c4f58b991bae37d43ba8dd31bbe38a41018de5032e092c1c8879d05d60c625ccccc10bf51dd635185191c92273449e89eb139624e44eb89bb0cc61a44347868d0036006400b8df51ba638a46f28243049608f42fd80c1088e065c2e885911bba0ddc6f487751e8e12bc6f988a108dd2e5e098804b03ee05cc5c9c377175d2e3e25881f704552d2e01c85c087230e8c1c88298968b1bc43c187168f2b00e45a2447d844a145400e868d002e14446f08039007600d405480ad0232049423e859d0f2a2d163f885c0963f1edc099834f0fba3b9c19b492994a224da3cacdd91ba61a3c3468dd50e6e1e544948ddd163e130c0d84b1f8e6e378c6e98deb163e37942aa87831b2a313c38a8db2963f18cc347868d0eea194433a49298e6e378c0e489291bd621cc5db8b4d0e262e7a494c91b0eea14646f2855517111e566f18dd50f2a111c6ee81c90a322d145c98711171d1e8e43984b317091e563fb86b9052e0dd41b983d9088511f628a801d0d1a005c2888de10232374c0928dd9015a02a416782250072375401d859f0b7a24a40e48ddd08fa1e8c3ca8deb1bca155458f844307ae377c2588d4d1aa623ac6a84b49905637a258fc125007200d458f447d824a376401c8dd50076145400e868d002e14446f08225059e02a405681191ba624a40e48ddd0b3e16f437080350d721fdc58f844688f71a3c346847b08fa1dfa58fc3c5036124a62cf85bd125215546f2879b0f2a37ac6f18b1f0cca2eca5a3c47d1bbd2c7e58f88eb16921c545cc4b1f96961c545ce4929974e2e945cb8b4717521c5447587239bc61e8c6f545bd8dc21fc439186b8859f00e474c42258a2a00ec05580b7059e168c37086b90fda1454167803b015602dc00b801d0d1a14446f085a30dc21ae43f885a1007216f40598cc51a6235e449486731bf6352c6ec8ba3044a2c7a6bcc0ab016e168401c8deb0c6616ec28c86151af219d4476824b1a7134c628c8d7a998b1454167803b015602dc00b801d0d1a14446f08de30b461b8435c87f70fe2168401c85bd016637541658ddd1a6213bc6fd8deb10e62e4c66281c9081237641258d409bf71a443468917105217446f44d318a3232fc5c584171b051c966f28f2b1ba516f62d685bb0c66168228ac6a30d1a00e401a802d003a005c28b86e509d2272c4e689d1127224f44a28975133e28744f5896f1d3237ec05580b70a2a170c2de8d310a461acc3f887f71fda1694392879b1bd63b3c6eb85e51bd23fce41d85fe9f4b0e0468c4ecf8d4600b427489d1128a25bc34880391baa00d400d82cb1bba3aac6ed88e106851c96055868f0072375401d8035005a006c00c80171bca1c9416e81051ba60b846ef82cb1d9e37741e583e31bb6094c0998eab0696375c19b85e50f7237a2392cde31bca1bc418887ad0f02170c6ea8725125e22843a986bd1bd2179441288bb1bae377c0988baf02f205dc0228ce183e6) (q (ReplayFast.packedGroup 6 0x378a221c4431bb911062208ddc887f10fc6ee47338e66378a39cc7391bc502be0578dd0858b0b146ee42c98592378a161c2c31bc50b466ee82d11ba10afe15f8ddc85830b046e842d39bc60b4c6e842d59bba0b546e842c7858e374216bcdd105ae378a16cc2d91bc536767238ddc86c3376c1b08dd486cb376c6ea83651bcd0d7e6ee8de706be376a1b1cde706c6376a1accdd506b2376a19ec33d1bb50dc618d87d107e60dc20b4c1691ba91fbe3f78de6885b10b46ee4437886e377221cc4391bb90dd61f9814f0fa20dd21b6cde71bba0db46ea43679baa0d9c6ee443188623772215c42b1bb905860b08dd4834b37540d28dd8846708cc6ec424384863762120c2411bb107fe0ff8dde83af37646ea81d71ba106666eb8dd50332376208bcdd9022e374211fc23f1bb1076e6ee8dd103b637620eccddd03b23752337c66f1bb119ce6f586731bb104766ec811d1ba5362e6ec8dd71bea374a429c7d10ff6214a35cc7d10e0a1ae2291c4ed0a4514362868de08d8b1b146f446c99bca1b246f446d18da237a2367c6cf1bc11b1e3638de08d971b2c6f046cd8d9a37926c4cde91bfe37823dfcde70f7e37a21a1c3431bd135e677f8de8918b37a46ef88c51bc935466f28de91cce376a6a5cdd71e1a37a21d3cdd71bbe0e9c6f443579bba0d5c6ed438d9bae0e346ed439b9bd2377c1cd8dda87ab37746ed83d51bbd34c67888dd49a5b3e646ea47798ef23792398c7311bc51cde39b8de28e6b1cd46f14cdd9ba6383c6e840a7814e37422a5cdd10a96378a2a2c5451bc515062a08de2817302e46e8472d8e5a378a394c7291bc502b60568dd08a87150c6e845499bc615246e842db8e0a021c1f982da91a7235c39e87fb0892234a36ac4ed0e7a1fec36a405f82de031c276805e998b380c6ee42cd9bc60b346ee43e39bb60f8c6ef4cc19bbe376c6f78dd287af37741eb8dde98ab3f5c6ef4c4f9ece37425d9cead1bc51bfe37f8de48b6337840b785b11ba52ebe0b78dd3089237c25d4cde31ba637a47188de48adb37a46f98dd685f3006400b82f90ada04125cec567169637825cbc8751db92e5602585191c220f662748f9312e90b2e00c82cb07b20aaa5a5c5190ba20e824b9c13102e620ac0a94345803a006c00c80170692381c1a287c51bcd258e09889391056055a4a6c1311f5d252600e80170d8e144249ec01d002e147c288493982620f72499c54f0aca378436085d709f924ae35e88ad0ea50e5e1cb838b053120be16e81018202374a008c03919ba00421c7c38f073e0a62414c133069e17943fbc4c102b11b8652889688bcb094c09987b7069e0cd22dec1570a2b25344b9418d866a267c49c896902ad040e1a4834f0ee902a600581568023040c00885651bc202a43608de900762e5c35186910d1a00b425f882f105206344628dde897f170c25dc519074313a44a08bb4831b11240c643439bae0e846ed418d807200d43978103002215946f080a90d8237a401d8b970a2a1a44347868d007200641d0818d105222fc3b28773055e0acc05b82cb07e218cc69640a9820600442b28de10ada02a46e940b7815602dc2d44197832e375a0f0c8e311ba36743898c54802300ec5cb8de30206153c35186910d1e00e400d8de50de212fc6eb801105ee16f437085e51bd2170435e87f10fee0d0c6ed80b3140e24f450f84bb015616245a581e089771a8c6f18de50de2004425f8dd70dc217946f486bd0b7a1a4400d80390b821fdc1a18ddb0166281c49e8a1f0b5a16ec2a387f10d620bdc01d8b970206153c28a868d006a006400b82250b520c443c087ad0ea21d5445088ad05ba24bc6ef827109760a62370c0110b863794081854f0d4600b46f086bf0a321876274894109e916f600884bf05d306346eb41e18eaa1d6c3c188a1023324ac6f540118a2a1a8c346802d003a005c2898de10022287449c89cb088902ce1298fee802300446f2868d002e145400e85131bc21afc25f8dd71bc61bc401d8b970206153c348868f007200d400d80190232374c2b580b30eb622844148de9115a377c1068101032e0ba41c886b10b8102ce00b801d0a2637846f280391baa006416e8101041a08241008ddf1bb20abc16582b3016637740e485bd10ca23540f083f08b7b20a46f488ad096f14645ca41199bca1a3400b8515003a144c6f086bf020602a62a786a3005a01245cc40119bca1a3400b8515003a144c6f086bf097e375c6f186f100762e5c081854f0d461a4434780390afa02ac2c481190b0e374c3708049169618744148de900221d543ad8783115a37ac6ef892b12661fc425b85bf0c3e2272008c0ab0232374c5a580a9021a005c50f8a27127a2524503896301ce16f40718ddf03e6004470a8ff08c3b1a3c6f280ab0232374c5a581030d1a005c28a801d0a261b8409380a90afa378435f854f007200ec01a801b1142196c3ad8575144e18744a485bf12c61ac407385bd1bbe07cc1c88196897f3794081854f0d4600b425f8de10d7e012c5ccc51912f12e5e3f686e30d7125e627484f912833cd44e547958f2a055a370c60b0c1e15d2260cef912d112fe0b781030a9e1454347868d0072007400c80170a26158c2ae85670b8616b417b8dd3098214d44a08dd9024a12fc2d486e112f218fc05981d30c522194158497980720bdc2d680190182) (ReplayFast.packedGroup 6 0x62e0c58dd68307060c6eb415d82ba37520d4c16f029e087c0d4439d9bae0e746ed42f385e63792178c2f11ba50e8e6ef83a31bad0ea66f483a91bad0bf66f282fd1ba50bee6ef82fb1bc921266f588491bcd21066f388411bd1068e6ea81a31bb1067e6ec819f1bad00d601a8dd0833737540cd8dd6809f013c6eb4037806e375228fc51f1bc11f3e6f18de71c9a37a23e4c7c91bd11f1e3e38de88f9b1f346ed47c58f9e376a3d6cde70f8a376a3b0c7611bc91e466f287911bc51c1646b873d0e0a1eb23d0c7a11bc51e663cc8de48fcf1f9c6f347f38fe6379a358c6b11bcd1ade35b8de68d67379c3598de28e571cac6f146af8d5e378a35ac6b51bc502f605e8dd09c6337547c88ddc816302c46e845478a8e374205ac0b51ba100e66ea80391ba102ae0558dd080f301e46e840759ba601d46e846c38d8637923cbcde50f2e378a173c2e71bc938b67988de4917b22f46f5455f8abe37923afc75f1bc91d763ae8de49c573c946f245058a0a3782285c50b1bc11b4e3698de08a4314846f0405d80ba3782028c0511bc114462888de09c4737946f08e371ba5136e26d8de09c4338846e942ef85de377a70cce9b1bb538566ea8e191bcd37e66f08df91ba5225646b87050fa2225244bc8d707e61f4438288968edb1db46f2476b8ed6379237ec6fd1bc91bde37b8de28deb1bd46f146fb8df63792379cde50de6378a707cde91cb63782703cde91ca2378226cc8d707e6087c26c44d791ae087c22484d6924f249c6f5443388663772212c4251bb912162428dde89a3235c22483f309a108d611a8dd8847708ec6ec491b923637aa48ac9151bd510a62148ddc899f087c22483f3099d134e46b821f08920fcc26944d591ae11241f9821f09a910d621a8ddc8497092c6ec4245848a376225acddd1bb212d46ef44c39bd6130c6ee4427884e377248cc9191bd512062408dde921f243c6f544cb9bd6132c6ec4921924237aa241c4831bbd09361268dd8926b24d46f548b79bd6379445b8de8911737ac4458ddc910f378c4438dea922324446f5491d923a37aa264cdeb1bb213246ee47a98f5237aa3cfcdeb0f3e378a41fcdeb1bd220fc6f348819bd6378c4408de6910737ac4418de6908b37ac4228de89177377c6f588bb1bd11e4e6f58de50f26378a701cdeb1d1a377a6ffcdeb1f7e37726fdce2b1bd537b66f18dd11ca637aa3cdcdeb0f36379224dc49b1bbd042e0858dd28bbf37842ef8de8917337ac45c8de8918737944618de88bc337842f08dd6840b37641028dd6841f375c1078dd28bc7375c2f18de8919337944648dde918f377c4638de88423377c1088dd28cd719ac6ec45698ad23792334c6691bd517b60b787fb09da17b244fc8d70fa20fcc382889e9137235c38283f31135227638283f30fa222722a6c0870e0a1532078c0f11ba503be0778dd2847308e46ec4247848e3762124c2491bb104b60638087043e04b2094c1291bb102960528dd0824b37640928dd0894b37b46e9412182423742076c0ed1ba5046e08d8dd2893f127c6ef43f1894a377a0f6c08707e6087c0f641ef829e021c1f981ee83d70fcc0a7821f03d50c6e22483f306360fc23b7c76f1bc9141e2838de08ecb1d946f247638ec637923b9c7731bc914062808de081ff03fc6e947698ed237922b7cde50ade37822bac4ed0e7a031c2ba40fd81fa374a079c0f31ba503e607c8dd281eb03d46e945098a12378227fc4ff1bc115966f085651bc9140e2818de08ae737846f285731ba515862b08dd28abb15746f045679bc2159c6e945638ac637822b5c56b1ba504160828dd2868f0d1c6ed43418682376a250c4a11bbd37d66f58e711bc51dde3bb8de48ef71dec6f2477f8efe37923bec77d1bc9041e0838dd29be739bc6f140e781ce37423f4c7e91bcd16ee0a785ba82cf059c6ea415f82be37523f2c7e51bcd1fc63f88de68fdb1fb46f345b79baa16dc6f3416d82da37522e0c7d1029e17022dacdd50b6a379a2dfc14f0fa216fa2dcc7d10b711fd63fa8de6905b20b46f445138a263782412c8251bd1209e4138de8902f205c6f443959bd20e546eb4823904637a240dc81b1bd10ebe3fd816f063611241d74497892e377a17ac2f51bd106460c88dd6832b06546eb43ad8ff6112418d83ac87631fec0b7831b07610ed60b784490ff60c6c1da433b8676376a23cc4791bbd122e2458dde8717377c1c58dda872737a41c98dde8733377c6eb83991bb512262448dde873f37a41cf8dda874b37a41d28dde8927124c6ef4487890e377a24ac4951bbd11fe23f8dde925b24b46f54df19c5a37aa6f7cde11bca388c6e941159ba604546e842079bbe37641038dd285ff377c6f282ff1ba5015602a8dd2809b01346e940579ba6015c6f0450f8a1e37821d9c4490ff605bc1d941af82de087c0d743ab82de112418d83aa86e7053c3e8831b06e5069e10f816f029e069a0d8c21f029e06c20d5c16f043e053c0d541ad82de053c0d6403f829e021c01f44cd9bd613346ec47ab8f5637aa3d2cdeb0f4a378a25ecdd9097a377a262cddd098a3762176cde505da374a175cddf05d63792171c2e31bbd1e763ce8de48f4f1e9c6f141239bb2048c6e8412b8256376208fc11f1ba5131e6f584c71bb9049e0938dd085cb0b946e9492f925e37aa3fcc7f91bcd36ce6f58de51d0e)))) (q (q (ReplayFast.packedGroup 6 0x28c57580d3177a123424982b1185a009403c8347021e0e1410140a38d9e1b2c62388a50e4622b42ca859b0b3a30dc61f80a3188a247464840a3987e30e4434853f0d2a1a34051812500f22d0c11082b1091a2ef23b0c8690d961b4c36d86950d1a02c45758595062e166c39c8705198630da058c0d501a6308c5de830b06021262051c695188a02c40518c390e721c3c62086db062e0494252859b0b3a162461b8c3f18761d842aa87050d9e2f5c6238cc3922232462fb8c4297af1554543863f115a1d3c61182b103e20f8c24383d7185a07ac1c2805b17ad1d863cd876111b6311a5d1c4ef0a192e764fd89d285f3379417c8dd297372e746e942cb9bba376c1658dd0868b376c1a28dd0871f37a41c78dda929325246f0493d927a37825a9cdd91746375a499c9331bc90e5e6ef83971bb500460088dd09677376c7f18dd6816f02dc6e847278e4e376a19fcddf1bae0cfc6ed4b399986375246bcb9b1bb520c659c8dde8e7b37a46ef8b3b1bb51cbe4188de8844b08946e8444991ae11245a940c78e7a11246f080c7192118363068de082df375c7e98dde829f05bc0a7872e87e73f646f0421f91ae087c1f98fca818737740618dd096ef375c1f9844916ee37521c8cddf0722375a5ebcdd51992374239dc73b1bc503de07b8dd280a7375c6e980531ba11fee6e98bd71bc113b639e84ed0ff63f4222ccde708b2376a3e8c7d1199503ee07d8dd080ff379403f8dd291c3053c4704e999e6e379217bc14f05ed37ae0a78fe088b70fcc224845a9777053c74c40879bb2021c5dd8dea9e3f3dfc6ee4d0d9a1a37a278bcddb1f8e379a725cddb1c9637a2788cf2d1ba911ee6f3847b1bd53af66ee8ebd1ba90f6e6ea8de91bb60f6c6ee4f0d9bba37546ef8f831bd10d766ea8ddb1bd20d746ee4ed99baa37746ed8de71db2377a084cde902123792785cf611bc93c066f58de91bca3d5c6e948899bd637744448de29dff376c6ea8ddf1f16379a77ecdd31baa37447ba8de09dd337946f08f631ba515c66f485711bc114ae2958de49dbb37a47c38de28283376c6ea8de70282377a76dcfc91bb51f2e6f48ddf0f96376a76bcdd51bba379c7d38de28df3374437c8de29da33ed46ee4ecf9bba379c6f48dd51f4637aa762cdd51e163742757ceaf1bc5128e6f48ddf0946376275bcdd51bb63adc6f44e559baa39546ed4eb99bb23ba46e84eb5843e37a46ef816f1e7d3ac67a18de49d5b37646ea8dd11e76374a74dcf1f1ba13a366e98f4b1bc93a1e6ef8de91d623792738cf471bc939be6ef8ddb1bca3b5c6e84e679da23792730cddd1ba239846ef4e5b9dfa3772729cddf1db63772419cddb106637a2728cdd91baa377c6ed8ec51bb921466ee88511ba939366ef8de31ba63ae46ed4e479e02374271bcddb1bbe3ad46f1423d847a376211bc2371bb1080e6ec8ddf0406375a106cdd71bbe08346e942019bb2375c1008dd28ceb235c10f8674919f235c3fd8449119d085e10f816f0892085a10ec16f0892031c10e4215843e05bc06382148437087c0b78449018e086a336c66d1bd519c66f586711bb1245e48b8dea921b24346f548cd91ae1cf422487fb1199235639e84490ff62352468c8d70e7a112446848cb91ae1cf43fd88ca892312446ef42099bae08246e9420b9bbe082c6eb48b59bd222d46f548bf9bca22fc6f4407780ee3742040c0811ba501f603e8dd280f701ec6e843ef87de376a1f6c3ed1bb50f7e1ef8ddc87cb377c1f28dda87d70fac6ef43e987d2377a1f0c3e11bb91d9e3b38de48ee31dc46f244998932377a247c48f1bbd03ae0758dd28bbb37a42ee8dd68327064c6eb4821904237a240fc81f1bd1205640a8de88bb7375c2ed8de0830f061c6eb45e789da1fec2f345eb8ff605bc2f545e982de13b42f445ef89da05bc3fd85ee8bb337842ec8de8893b12746ef48578fa2235c42b484f91ae1fec3e8884e90ab235c3fd88549227244c6f5491f923e37aa492c9251bd5206640c8de8903b20746f44813902637a2426c7d10ff6235c4264811902237a2407c80f1bd1385e6ed8dd51c2e379a3e0c7c11bcd1f0e3e18de68fd71fac6f347e38fc6379a423cde9108e37aa1b5cdd506d6379a1b4cddd06d2379a1adcde706b6376a425cde7109637aa421cde91086379a1b7cde706de375201ec03d1ba900ee01d8dd086031cf406384490601074e6ec81d31ba107466ec81d11ba907560ea8dd483c737540f18dd083bf37740ef8dd883bb37640ee8dd083cf37740f38dd083cb37540f28ddc82c7058c6ea40a381463742484c9091bd5248e4918dea9217242c6f5487b9bd621ec6f1489991ae1f441f9889890f337ac43c8de690fb379c43e8de2911b378c4468de68fc31f846f3442f885e3772442cddd1bd622146f348919bce22446ee48939bba224c6f1443b88763772447cddd1bc6223c6f3487f9bba21fc6f140c5818a3742060c0c11ba102ee05d8dd0817f02fc6e84e2f9bce37ac7178de2829b05346ed414b8296376a09fc13f1ba9050e0a18dd4830306046eb417f82fe375a0c7c18f1bad05260a48dd6828b05146eb413d9bae04f46ea41479bae051c6ed443d887a377210cc21f018e112410c4213843e05bc0638449042507a60a7808707e6087c0f44185830a375a0d0cdd7034237620cecdd5033a375a0c4c1891bad) (q (ReplayFast.packedGroup 6 0x19346ef8c43107620f43df86c90b5a2d246f3c5e905d1377e386864d13561fa431987ef0cea090c36d49ab8792215a42ec08b150e042436585108e1b30dc0458c3b187a2e8c27786ca8c9f311c46c8c4511ba310c3f4808b0f0230ec623874311b2311431b88dd188621343648fad10ba225437943898d1a1a3c7d640db8ede1dac350408b8116377c62083891886193c61f88ef11c60f246228c470fd2213442b88150dd6036a327c08b0af2161c32786330cea30e45758243018b2d0c04780c18182006406243898116377c6208a8711d23c9446e88f5107620f46228c3d188e30fc3df863d0fe219542d6882110b615e42c386750d4230e457582430a5e2d0c314808f00ee0302045c389186e022c62185f50e1a17dc4d58c3c81170e2461b808b1bce247c61f85f1187a19542d6878b0bd63cbe76f81871ba606626f3c389186e377c0d98f2d0af218ec61f85f11bd630f21c4cddf0aee06cc045838918860f2437588530fd10e262bf8c3f0116377c41a85f31e7a30f432d8cc909fd022e6ef8c410a9e022c2e186550712310c2d6870d1bce145c2bf857700d613fc79e8935187223845da85e9114222dc45d863d185a276c0c386bf0b7e291c5de88811442119c383875a9bcf0e24621870d011630dc2fb89ab85ee30fa386cedf02ce2d0c4d58c370bee30fc2bc85870e1926ae5a185770b061c3661c8aeb011e03121c4c08b107e20541c44647830e06641118bbc8713377c1c48579126219043e843899bbe06cc2d682738c7a16e2045cddf187a3c94621808b186e17c46f3408b987a3c94621883f0792377c620857f0aee160c0358c3f187206cc57586470c5624241818c471e62199c4fe8a0114b628bc4d58967145a022c61682730f1e3cbc2e0819884ef08040cb427384ee09cc13c8113011e2d0c1198edf177a06b42348388811730fc61c862b0c8e01ac5758f310cce2804517896706060ddc38682790226023c0458b431dbe06b441483429e63089c0d88edf16851c361bb862b0c8e199c5008a2f145a1e3c3c687070e1a1d04797819916a60d0c0e28f6f10513cbe03581ad1dbe059c29f80c49e4b17d42f98f24941f283c3454f25987e15fc61b4de7987e15e448f81b29bbf377c6f3891d0b0a15ec2c085891e4a3cb676f81690db53c965758c3f079230dc2f88c3d1bd216b4792824d0c7e16ea795c34b0ee93c9661c8aeb0466061c5a181ad011e00d40624de9844e088c5a18bbd1dbe06ac0c34497892e234c40b4de78b0216146ef8c37187e37963738bd78be230f41e4885510ae20543f48bd7188d378e1e48de190ae1fa26efc581186e310c2c285f7187d37763ff8c2c9bb7310c61f8781188e237c391892f0de21a9c43487189bb3012c27e498992a2294c4c44161830206b40b046db988a1b6c5a14dd780723a6a6eac017003e02ea36dc6db1855374e5de8221168537464fd8a1881630c040584ba3986e30ec5438ba31879332e1a481588f1718f42df87e88f1317b42f488b30cb207ec5de42758f1209d43c54cc98b5a179a661c15b00aa0eca5ebc8db1889260e09e803900a5204649d80148efb1e6c2d3477b892e12446168385068d1d8600a8e6b1275142e3be86950ef506ce6208c39188a1c3c39b41098212015c02d80510366310c2858c3d0baa17d43678c370c661d842818c3b121607d440886531779142e084805700b60144284850b0c9a30ec31985ad0bd61d84408890b847a09245de80d315d520460fa81af0cea2ef41dd83c10436085461588bb1d6a06fc23d8d79069a10f23b0c24303523b7a0d9c10900ae016c028801f002e0f240d7823d0492090c5de8aeb01762d0c069808f187615e461c410980b6014461f81b3187a17c42f98c3718861bac1e481ad1dbe05a45a18c2b0212215c3f48c450db7105c5cf4109987e06cc61e805b00a217cc62183c9035a3b7c5a1862f02d206bc2ea86db1876192402b805d002e042433389fd14b629643b08c47102e22ec59c8c2c8ec320fc3a1874f1882308c48e87ab0e460c04622886d115d06ce61f86db1876192402d80510a16141461b85f718860f242d681af035a3b7c0b48b43185618bc3b085eb0c16183432c8c47177a06cc408866713fe295c4c181cf082e31142dc87e89023236c42687e918891d8661f8505186e016c02885f718860f240d681690042205440e8811188e1dd43b088db11c6311462087e90dce215a3b0cc3f00b601442fb8c43079206b40b48c2b1dbe1b6c61d8057002e042441f8743069a310448e8b9e821330fc36d805b00ba018408442eb84c20a62084c847035e20fc4228169021224743c98c4510ea2e7a084c8b70d9e24c40848fad0c7a1a3c13085b905321854310830905d6087412646db8a12140c06dcc3d0be230da058c6950162310406d85550daa30ec36e8587188630fc47a8f3d0cb6123c2ba85310561036e0588c4101b630ec28385010b0e30f461b85f1187d036e18486970d2a2a143a18c470932123c24a8bbd18620ac461680db01b2009403c8347070a0c741948067025a06642cac02f09db00544a18157144a25ba058c6db0b1213b461d80a38da61b3c3658a870a9e028c0588aeb0b36167461f8761188a242c42d88cd1196197c32b8bbd187a143c06e805b184605c424a8c2c81471b2c36786970d2a311c456874f1846) (ReplayFast.packedGroup 6 0x3dc0848111187a3fdc5dc86cf0d96214c3a3863b1e5a3cc43f78c230b761b6c30a861f0b5e08cc46a8495032d04460588c370146244c48881b3079201ac2c78aeb187e04440d881af0c8d04460588c370146244c48881b30dd60f2440a8853188a03dc0848c410b1e2bac181806b187e18b40458c3b0c92199c4fe89ff1402296c52b8a2f13c629544b38111049a1b6c0c381610fc61dec1c381ad185a0ebc1b2411195d6022c61d81c504662ef40698f9f0ab2044403686051cae21da07bc06b0dd6148a058c0a3011630ec05884ef187a195c66488148163145c42e808b0146244448985170b4e30fc6208c3b0e8e308c184851701162a1c1e480671e5a17c408481b1035a30f4288811d1a961b4c05840a38b3a30fc62380a311c60bf462040a381ee30dc2ce8c3f1922044c07b859d187e311c0458c3b0792028c62085a70e86019c38681b1035e3b7c0c38dd2814703dc61b808b187624740fe8c3d174613bc0518e5883fb0f24089859d187e37a47968aeb00ce06c2089c0f70b3a311c0458c3b150e044c11c85a705fa1e6c23488ad040e15540fe44698b3a30fc0458c3b188e192c0898233168618bc07b82390b4e0bf433389fd14b6296461b85a11e4a061c64880f71e4a1c8c0458c3b188e192c48e883f103a31144368c2d10ea22bc1bf835d0c7609e217ec0f7186e167461f8c4711be11a2089c0f7186e167461f8c4705fa044c47188df188211a66f28c4285fb2ef40458c3b1846037413ac11d020d044e07b81131e4a1674623808b187609d462085a71e7a24c42cf8743024a20643208bd90a561534379427588d22ef40458c3b0f360bf413a8aea88d303dc0898f25177a30dc2ce8c3f188e11a4616881d1921044e5de80f70b3a311c2ab811308d622b42348c230e1a1e6c6168f3d077a099c1d982e882272ef40458c3b0a4a0bf457580d3020e149417e811315d50bf617e811c8a4b155c07b859d01161c343cd85a71262167c092823f0a4a19045a18199039a09e4442455781ee30dc2ce8c3f188e238c46f88a51882310c3cc8bd68a4b167461f823f168618bc08e80f7011630ec623864b0cce27f452d89e314b20bf438688b10c0a155c3c4833b8c2a17ba17ec0f7188e022c61d8a870e86155462081fd814604242884113977a022c13a8c3a81ef022c61d8c4702261d0c3a78c41184616342cd8aeb018a03dc45681fd04662ef413ac0d318a907f6623811301ee22b4035808b18761d0c620859b15d61d3c611859d187e088c5de8493185a1ffc4008c43187a0f240d7818681ef01ac2ce8c3f011630ec62381130e8631042c6859b018a2bac3a78c23150e0bf40fe8223177a06d407b8555014604247fb81870cb2085207bc20d0352058c0ae80f683fb0bf413a859d187e022c61d8c4702261d0c620858d187218ac2cd80c515d6192c333823313fa2ef452d80d3130a29640fe8607115d0bf6035808b1876311c0898743188209d4391858d0b360314575874f1846167461f82fd123a211c41f8c4510ea0cec11981d9177a06b406984399c12362a19dca87044606c45de816302ba38c408780f685fb01ac0458c3b188e044c3a18c4104ea1c8c2c6859b018a1d3c611830b0dd21674497864505fa06d4119843903da01e419d44398b3a09d44978c43011630ec62381130e863104391858d0b3603143a4874d150a221421c8ddb0d4e30ac50887d308cb2944502868a867707b40f58163017d0bf63228aeb011630ec5de80d308ca11a46188c2d10be10bc0dc831b113a0a941c7833b1f3e1adc00b826084f316b42df4275811630ec62381130e863104374859d187e236c46f8c451bc6310a089c59d187e311c0458c3b150e044c47188db11be31046228c430b1a166c3748aeb018a19941e4823310ae21545de87e10fce1b2406986a10ebe041a089c59d187e1e6c79e82fd0b1e2bac03583c91e620bf42c78aeb0f36022c2858c3b022608cc5de80d31c59044e2ce82fd00d61e6c79e8c410b1e2bac18189310c821bac61f808b1876311c3258b430c5e199c4fe8a0114b628bc4f18967145a09d43c682790226148c2a685250aad0bf617e86d68f171a043ea46d79872022c3cd859d0b4a04946208c3f1876311c325862b0cce28045178a2d0c9f14fc13a42fd81161e6c2ce85a500d2142c1848f3d188e193c5a182fd036a06e45de8c3108ca0bfc1e4812d03620752327c59d0f363cf461f8c47011608845de83c9035e06140c38c2d187a20043648fad0d363bb217ec08b0f3616742d280690a160c2479e86eb0712193c5de83c9036205ac0b1826105320bec0fc82fc8c9f022c3cd859d0b4a01a4285830918723cf43758931188230ec623864b01e204b43278a031462297413a86d70432185430c86450fd21e2c44e8e308daf022c61d864b091a22c442c8c308c9f149c4f285230aad16760458c3b188e192c2ce86730cd2193c2c585970b3230e40d98c4115d60314293891f0e860c0c621850b0dae1e345158a5b13c629642ad80d3177a06d410c84931bba22ca327c59d188e022c61d8c370c9e1d0c62089251246310c6efc5f5187a0bdc796464f986e146442e459d8c9e31042c8859d018a18e42cb8c471bbe2294792864d0cea090a792cc37011630ec61e8ba309de1b3a062caeb018a30e26efc64f1882165c3cc870d10ba))) (q (q (ReplayFast.packedGroup 6 0x147c0f28eed1fce22ec457836786da0d9c42b48af89fe140c28081b3055215dc2c185670aca158c1b8855d03ca3bb445d8fe706ba059c43688779c6202f2436c51f0ace160c2bf83d710da076425a8de3088121b60878665161a0c7458041e586ba094c0b3869b09b600ac097813d1e2201140f280bd0062381c0378801802a1f8e49489ca86e30d741bf813d032e066410c86270c2618841b885b90f7d0dc67768fe711a216e441f42a98a02140c27f84db06e235e470b8d2d1d6e3bb47f387750dd60d841e18857122224242bb82a902da3952154c2a90542392c35c87368c8f2ecc15744bd8fae23fc51b8a5314c10dc60d9864706fe0dc428084ff097a3f9c41687c70f7e23142bb858110020f143f147ff87921e2225ec4bd0fc71ffc32383710fc621762bf85831dbe093225ec6eb106a06cc323837f06e2140428184ff09b6145c25383c70f12215c45088c5101e120c290885904e21e0c43988ff035e298c25e8a470532273c35b803d06de390413048598d6638ea3ffc1b30c8e0dfc1b8850109fe1ffc242882d078e1e223ffc57f0366191c1bf83710fc6140427f87ff034a08cc3c488c5118212442bb858110021efc7f3816910ba1fa442c485d91e623c42058cd290b3216447d8cd7063a34ba42ccb2319b5200628f87b710e220f442b8fe70d361a442958783112e37223ffc64703660dfc1b887e30a0213fc26d85810aca147c0d2878909221ffc0b48859063a20046904859996a20063c182488fff0d3441e885702d232da3f1c50109fe1994259857f00d606bc1e48fe71aba20f43df464786e206cc280850309fe136c09e81970332067433284b30c8e1e2424884850afe347c18e8cb302d605b45c081cb1d351e264168eed0dd6215c3df4647896619741e684d30c8e08642b346478cca184c0df86751a3d0dc627f85010e1a06cc3c48835108e0dc41bf88bb0c8d1f8616382988c8f04dc1a687b704a6140c26d806b035e380c32383cb066e26a44e38a3f0fa71aac3ed4647869a1edc24f849d03e6081c16e804502ce191c0af802a8c8f153c03680e912be291c3558a390fb50dc627f85010e1a140c09e819706e208340cc813d069a05a428184db02ce3b7c74d81cb021e160c568437189fe140c09e8199032e1e2442385010e1a0d3432383cd0ef612b43e989151242249c5bb8eed050e0c3434d869106e21ccc2bb8cab195e1c3c65347d382d232923c4c4ff0a021c340d985031fce20b43e4865b11760dfc09e81970332159c10c86130b711dee0df831a8e9f3d643bb474d8d223bb23a0ce0900551cee31985b88e1b1efc41f8fe68db7055c36bc9fb12e1199e5d987388c97250c00a4647916a1f1c776462f8d5600cc2f28fbd09d117be51289d08ab3076c060452585b21ce2234c025017906ce0d985010a0613fc26d857f0aee160c2c085670aca158c23485251af21704696855782d21dd2292c4db0a4a155c2ac85c10bde0d340b48ca28bdf2c1c67d85ef007218b6718862b80f202f22f7c08f021e07645b645598a3e136c28b85f30b3a0d241a78559069a17bc6fd8607859a1cda302c847053117be2f78fe71212245430286a102be3b7c0b3802b05521102302c6b904b63b7c5cf45ef8f92203c67f870f0b72222c68b45598f6e1aac28b8eed0d361a443e4852b0de215642f787411c0a283450289fb14a2274c51a8e010e1e1f522f7cd010b721c3c4458d1a8b3b1edc12986ab0fb628d451d8a51144a267c4e88335000a13a22acc7b70d560d3443a87d9146a28ec5288a25133e27447c284e88aaf33f458485c102be3b7c0b38b6f0056023c03c45258a3e14944d5882c8a571aac398873510d21f5451d8a2513a2381c5d945258a4a20f429589ab1a1d14ae41e88ef13563f9c68b87c904e5149641e8d0d1a2219942e081a510ad11a63df8eed1fce20fc234846b91a2218c23544958d661cc2235c7ed0d4111a641f883504921e0c68686650fd2344c4798873096a33ba0d9c50109fe136c0d9857f0b02159428f8d051a0e23d43c188fb1a1233b41e38857049338d43e741b38a0213fc1248fe703661efa124c4ff0a06136c41f8249117622dc48489151222342c6768d070aee160c2b38cf9160a0b843878c670e6e170439d8b6b053a0bf60b1815d0055092641f850109fe3bb40d9c7c909fe15dc2c082731a0e342c348869b036633e20feca5b14b106ce3878730830301ac0d841618ba6012c27b41098dd6215a062c109187a031461f80b10146022c61d85f30be219946218c3703421bac42a8857102e1fbc3f486db047e08cc5758bbd01a6056c6c58113804a065a062c0b10146022c61d86510c6619d412482431216031472c858b186d042605880a30cae04246f581990cea199461f41098162028c319863f0c7a30fc62286db11d6310c40a884d0fdd02c605180b1121a242461f8c430be630f431e85ad02120ba40c081130b7e22143f287f51e5630aa089c0a30162243461f8909188617cc61e8f2f0213028c058890d187e242462185f3187a16b432b863d0bd6209445d8c2d1bd605a459c40b18162310c0518109187e245c0d9858b1bbe30da088c04d035d04260588c430cc617dc2f98935186e30f42c6859b1e5a031431f8dea8163028c0458c3b150e24444898c41036630fc0588c370dd6163c575806b0792) (ReplayFast.packedGroup 6 0xe7c17a804503f60b844858e1f00de278a485c1fb008a30fc54381c516d9053e12486a90de20ddc28b8253160220fc61582e11746053c29f8e1f1396273c5288a47143a267c4ad89bb142a1d6c584868103760f3415e846f0666102c38f414f86ee09246158ba30f7e20fc7fc88b505c230ec48583bb03f60eac13381af029e06ec1e68c430ef62f242f98bce837722142648934829f07ec5e5821d0376053c6eb490b80f20b841ca83a9187e071461a8c3d079a06e46218b43017e00b401c81330696242c0ac4c4398e617cc6364c35986a30f60ed81b11c6130d617083cd037234a46378713168630d20dcc1b9063530ee03c86a90de21d5c5108a1d1446291c5288a25139e28444e08e49017e0ad46278719079a21a423784a712692c0612485170f0630ec1d383a507262c040188e1f0fc60dc2580c07916020b8c14c803b058e02fa580cc3f00f239844928701187a19945804c3f80f202f4060803b05820a6261ec873035a370c01c889b0c8a02f261dc7830d520b845d18757144228745238a51139e284470f8e4900f202fc15a8ff5189d30e673482aa97471efc45088ab174530de5288a1c9863313c1574c2d989e0ac2615c7bf107e22ec7fc4bd78dfe1a825eac7bf107e2ee645b8ff8974720fc7fc4b6f8de61f3a5b5c88f0e6d2c1e0bf850309b6153c28b857f0aee160c2c085670aca14843558b0706860e6c02281fb05c22dac018806f13c613a25b6c03312e52dae0a78a8780722a1a5a1c30506012c1e355852106ee145c3178b07168600c427489cb14a224dc4cf895b06e20e9c1708b23161207625a1c3770c5e38c40eb8b4314aa0e9a5a1c2e116460f3425681f913423e842364b078f6e1aac1bb8517160e00c427489cb139e27445288a47144a24dc4cf895b142a28ec1b883a705c22c8c5848b0d16a614fc3ac84c886e3094c09b837096471edc129834d1d452c36166873710d23b1c6fd4b0983f2043c0724b078a2e0ddc3178b05807218aa580c14f03ad2bae0228f68950f34b474d4a01838a2802542c02f02ad297662a810094b31bfc3bb4a5784fe0a3c1d54a55877606ba51cc1c51fb928b603a80be89731a9c3db8253079a21d425c8332940307640ed802f105127fe2f98ca893fb22ec49649e381d23c844e549ab8c2226a630f85b8930b196c6bc8e4b01b625c643188d0924700e449149679c6a2ecc706475990de2d123abc7570cfe1d624a1c0391ca924a629a8fdc81f303e4015492787760eaa492c079055e1f8616087e085af3d6473342d385a60b5c14c49239c620b647ee4913948e273c271437180de3352154ce35122507067348ec882ff070428084ff05523f9c6bc817f0f7e04cc00d89210a2e222a154c17f00ca070428084ff12461efc38688431dda0dc4154446b841a065a1b8c65b00ca006c016850309fe11ac1a48775069606b40cb8371046608ec10188d110ca216c220446b8cb6140428184ff09b624940cb837108d6080a492c50109b6145c098890b02ad248e492892302fe006c1a381c10eea09741e183751cd124960e0817f0036248441a85170f6e22ba491c1c102fe006c49088350a2e1ebc4574921869e35e4081491d8f6e0d3c3ed417f8382145c48e817f0262222c1a4834f06aa35e47348340923b07040bf850109fe1efc7f388430a4206b218ec2d90e6d05fe27f850102fe3bb43df81c10a2e20b441a87af063a051c48bc34f115d244e1e583cd11630b3415846db8db628f2457c0330d563edc27441b3948e273a0bfc65b063a05240a3812f0382140427f84db0a2e01ac0bf81b311623f9c15488af107e00cc2bf85831216055c0a9834b038a093425a88d1121b18442dd490b92de28944e88e3d09d122c618e8147025e070428b87bf115f0d3c445452b907a1f6a0d9c31d02fe01ac0a38253028a0524012812f038206cc28084ff06e23f9c3d787c70f7e0d3c29581b1078a0f044578337134e27ec4b8815702aa00bc0e281c9189e3f745cf8641172122be22f844b17a9222e01986ab10db055c3ffc4e90f1317bc4b7431d8382140428184ff09b6065c015831d03ca0dc47f3882d0a5723142bb85810a550dc603583c903610c7628184ff032e06f407c853100da19740f9806b038214042a78203047a068411d831d105a3bb43c486eb0f5e1f1c3df8d790f920d3c12981330c523a64170858106e224c419b83cd11150dc64d089a714a627ec4ae897101d200040ab431d837a14c432e81c1063a1f1c3df8d790f92203c314856504a619744688581126a1aac434888b079a2c7a18ec8a10cba070428084ff1fce0aa418e834710ca23441b3c5c10e190c760e0803301f20b8428084ff1fce20d40f981b309b6153c28b81331c7a01e427489cb139a273c4e88a5114a6291c512895b137627ac50a896f01ca180c0ab8153011e0c741a78473107e21644798b4485531bac74c41e58cba03e40de821883830aa40d985010a0613fc2bf85770b02159c2b285630aba0dc445781e506ce1f2429587ff1bfe24c44458629037a070424f47ff8ffe20b2295c7bf0f921ebc348869b101e22ec41e852b0f0621bc1398dc886cf13fc280850303660aa42b385650ac60dc445781e50a3e0d747768fe711760d9c4368078915f1f1c4608eec83cb13fc281850103660aa42bb85830ace15942b183710aba)) (q (ReplayFast.packedGroup 6 0xe6c1f28346943b0d0c0ad8209032d28266dc88f51b7d2746510886d94121a2a21dcc5308762744442834b0aee16044ff81330a2e00cc354886c93a3145c2a7814f0afe15dc2c0843b18a6160c50e89ff0de204cc35f80330d5202cc274883f13a206ec512896f02a607140e38da3989e03026cdc96d148e26ca50ec5170a9e053c2bf85770b0210ec62989ff0de2160c35f80331cde3c9435480b30c3a25e4274883f0ba601044e58119126a294445088bb143a133c3ad82011c1220ba676ce6b1341314e21d85610ad616042c185770a2e27fc3788c5310d221e44428cd100ea16d47634cd18d52387c29f82bd13a7274c6e8871e98a710ec28b854f029e1afc2bb85830b0215ac2b089ff0de21aa4059883f0afe046445088b50b6a16dc314807d1d8e387c01889cb074225e452885d300822874104882f0eb502ce2e880b31e7213d24ffc6b311023a8a21dc5810b0615dc2bf814f0d7e153c28b8e3313fe044e3788783022610ea5b2cc531b36024459246e18dc2275a089c7830de21afc01986a909d218744bc89cb0b86174c0208a51143a1d443aa88ab05ba08341d38113020110ee0a7854f0a2e3c94354843b16ca21cc43b80310a7e18746cd85d3199b19940cc487780ea00e443b443b90d2333c03a8039145a02f4666843a999f1aa470f853f13a6374438b4ccd807228b4756821f0cca12cc6ad4b659b46370c29f866516c300e475649ff8b0215fc6768f2d10fa223c44687e90fea0d2c2dd8deb0c4233344ff81cd03de2d942f98b6093ff1be44ff831b195b2ecc68549ff93fe32b2666cccf199a23d46684f2d8d6616042bb8ea29e5701ac291476180961d840b04f25852a0a5c2914ced8a2e053c2b0856b0b02160c2bb857f0b6a16dc7378ea510fa223c314807d1d8e33b40ce81991dbe199425981cb09b22e02676c03100fa153c2e9816113b2294c4d08ced07413b1e01c8b6d01793a963598ea39c6a1cc2747c52300c601940154e6f85220a4c2914e6d8402093272ac0331d55391e0b580bc9c83094c33d83371c6a382471dcc551d1d38ce35f87b9107622942e888031cee13d2702c253079a0dfc1984d0d839238ca682c3a7105933b67368e3518aa0fa41594ac3914a1bc4354878301662906676875092eb04cc682490b986e28422cec6e50d8a1a82281c02f1a1914064408118829f145c26d8503029e15dc2c085670aca1af428087b11072167452086f112ea051c48580791bae22bc1a48355140b313c73482b10d363b22485c6ab10721ec428b853f1c3e272c4e88a51144a281451d868b0fb61f54561834910ea242c6e9ce691cf525d635e897494831aac41c87b10d7a147c29084db0a2e25d40a38a41147628944e88dfd005a00c474d4a41828e38d43ed87d5069221a439887370d221ad41618b3b0ee925d641c85d50b8225d20d6c3c9035925d635587b11a5a375c01884e9139627445288a25148228ec40487db06ee0e1c1a4885d87c639ea2cec6ab10721af426d85170b3a21743788e05141a28144fd8a5113a628d46fe8e1f123a00b4657485d8d5620e43d884db0fca28ec51289d11bfa00b40188033195d1f963ed834d1619167635588390f62145c1c28de90b3a294c1a6893b139a28dc1b88dfd00f2391c0614501829e159435e85670b0215dc280850309b6153c28b885d0fca1eb46e986f10d5225d401984e91396294450e8e0b9d4a34be0a38399139f0f8c1a349758de21eb435e8e17073222b4170875b1442291c4e78e1f150d1f9635e87e50de21aa40598a0d13f6274c70f8e491c7e32ba3f2ce3510b21f9424a485d8aca159c0a7850109b6145c02285d51c161eb46e986a910ba04c401984e9139627445288a2512ea25bc0bc815706ee0e1c1a483e3068121762b2854f09b614040a785671c16374c37887ad0d7a385469683651c2e3b241e5885d115a07ec1708d2f0eb5217629084790912295442e4e0b8d7a094c3dc8137070a37a4529893b1342281c19c83710df2380637886a901650dc601883709bd30e1409b85d5008a3e026f2c1f3093d378e5238a451009377e7048e3505ca0b0c15749ef949627ec4f785fe9bbb29445204ddb89b6374e3d688589a5f11dc694cf8d1445346e62780ba9a230b341564d0f9c120aa20c6c253031934361a581cd02a1342e62a8e351c1526ee52889ba9a0f081c52e4d0584a60d2c0e487f706693406452875099ff219446a4cfd804a040267dc34902ad33e67018f3c99df259c3ad43b59c6a0ed2676ca211413291c5044cdb934626fa66bc1690ff13356440849499a71ee435e88ad070220147c485e4999304f46eb4cb7859a0aba65ac06f013132ce701892e92a3294c4a84caf827a3a6a655c21d029606fc1a34ca9837e0862653c0790266094c19a833906960f2c6164ca3839208a2648c7ad1c2d31ce0eb81d50429319e0fa80e0988f20ec7af454b911e12521dacbb30a950ebe1d782810769152e359888d0a961ce2621c88f0e6530fe2db8628987b22342a5849498770d2421e4c3587960b5a5b6c1d503c618a2583c2c905860a62580c1bd0439278e7ac8e6e92b73d6415643e787ce1f341a3490b8dd60ef442944ff85ba01e4157417f9cd20ab20a7c5010a0613fc26d854f0a2e05fc1bb8b070afe15dc2c185810ace1594290851f0ac609240a783430736) (ReplayFast.packedGroup 6 0x1efc12983710092153c28b8c53026600cc3f1897909d20e8434089cb0b8629447f38ff9133e0ddc3b58ca698a7044c0a7855f0ad2160c2bb8f671efa3e1435486c90f7e145c2da85b718a600c41d085c31ff21dac3b988bf1da218a404182b298a71b2403b88bf1692379c7fc47e39c3e1f8c6294f85822615dc2c0854a9efb3d9c129814f06e20124089854f0a2e16047be86a91f0a04cc019834b12f213a434089cb14a2267c19b86ff079a3dd27c2cf7d10e6053c2c08f251cde044c7b386c90f7e3e1437f8f75095e13443f487ed1f0f2aac5eb4f859efa21cc0a785810afe3c9473781131ece1b243df86ff1eea0f3425784d10b6e3e0c3f8889b17ae217c54b4f839aca357c47a8d689eff12bc2374f7d8b0215dc08986f3092a1fa4089814f0b0215fc7928e6f1ece2aa637986c90f7e21647ba84af09a22a9c55488f5154901de31480771d8d3dd636488c50e9d3dce4628b489edf195432d8ff89ed33d64730454b8de6152a7b3c14f0a2e153c1b880490d8213e441d85d11e393d8e37588549ec322844728c8e986b0f3461a4f57866e0e0461a4f5190e600e474780bd038a075c25984229e97043c04b4f4780f20ac27a1c85f11353cee320889a9e73229c4024ead90fa22343144e8b9d16275a750c8a7100d3a5e0988f029c2f1bfc70b4e7d84020402735ce091c5a32da4aaca2512a9385e71682b29c171bfc7168c309a031b34138493b80963a821b8cbb10227145c0a7811300921afc2a7893b0d523ab41b849dd83f63a5a4edc6f10f0634021b8c517029e044c714893b0de20dc43d689dd144a25ec4ed8a471442257c024854f1c2e382c1a185d31a09382e3d680490d7e17447058d058f5a34147b98efe9a0b1eb470b83771c7232be0fd8efe985707d40bb493b86e21eb428b814f022638a44ed8a4714422764529893b13ae29444e589af0b0215dc024854f0d6630ac0198e351c02125439a806f10d2223c15a81cd09d2059473e841f1a5e3a9c2b64c2b86e21eb428b814f022638a44ee8a251492276c523895f0b0215dc024854f1c2e32bc0378c2a995f0dc43d68e170a2e053c0898e2913ba289452489db148e257c2c085830aee01242a780391e6230ae61583431ee60e6a615c7ad1c2e0ddc35f85d113fe202e41d88a51015281e44287f8930b22ec6824371829e044c02486bf0a9e145c1b886a91d5a044c0a785770b06145c714837113ae29444e58e1f0d52392431589850f7e276c52389bf142216042bf81d71c623a3c5038ff51cd630ac32a857509ba14bc65780630b3a148a735c6990d8a3ce46574c2b98562e8c17083cd1bed281e2e98e2913b2294c50386f10d7e094c34589dd144a25ec4eb8a51142226bc0248e8f1fea20fc03c8e6a9d1f0ad421dc079017d0dc64c287bf0a2e053c0898e2913b2294c49d85810aee1acc21d8f3706e204f479d86550aea137429785310b3a3a3a79dc14f022615dc2c085171c522764529893b0d6610ec79b8371027a26143df89db148e257c024854f1e760b8479fcb0903313cee0a7854f074e05bc79d81970dd63ce279dc14f0a9e0e9c0b78fe7032e1b1479cc0630a453cde3598e009e6301b475780be9cd704dc01c80bf017a0ad40e281d71c6207d47fa817d06fe0c8419588bb1cd61082756c03312f134360998d0c9ccb1e0c3a8443b84a6012421d4e019c6a2ecc39a4c5380de39924c2c517029e044c71489d914a6281c2c085770d7e153c7008e3313fd10ee0998033002a38d4757873484ef1ee42eb83851019044e2bb8c53022610ec0a786bf04ee3cc44c24a1d8b5a17a24c2c54f0a2e053c2e184f513ae29444e58e6f1e4a1aa470f857f0b0616047248985006618724c2c83f0f5a385c43b8ead104a0e6c2678f3c91af1dd41a383490796108213bcf3118a61bc4089843b0f5a053c35f854f0a2e1aa42c1856b0ac209dc434888310f2221466889850fea16d446b80331e71261603a8edb0c523b1c50e8033130909de0a785610ad616042bf8c530d523c940898f31107e10ec35f854f0a2e046445a8f37006618744bc85d300820d0c0a3806b036209da79bc7ad1a5a0d942da85b71e6d3ce630e85d306853cc6629843b029e1afc2a785170ba213d44eb8a5113963cc279bc62907da3b22798c5170d52387c2c18b9b00ea392405e81e303aa1eb43548b9b1a5a0d9476485610ad616d41f786289d47045c05e4c53822615dc2c089fe930b314c0b04113829e1afc2a785171d4615fc2bb85830b02044c4c24f2f82b61d02504c9dd144a25ec4eb8a5112d2012c0988ea1141205424c2c14f130a10ec3d68ea30ad616042bb85ad0bd20d0c0a387750fea3a92629c9dd144a25ec4eb8a5112d2012c0988ea102ae28261bb83490ee903e61a1814702b603e40cb49859d4616042c185770afe053c35f854f0a2e044c0a7843b1d4615842b585810aee15fc7978ea50d661eb43fa887d111a1fa476d85bb18a626143ba84df0f9e0d0c41185d31411261634e86950e5e3f9c4c2839a9e5f3c9473787ad1c2e3a941a1839b111e21f42e988ab095e3cb626888d11ab13a8e0a786bf0a9e145c2e884f513ae29444f48ff2973700cc5cd4e6b90d204626e8c00109f120c646a8830948329043454db9828e07024a5c94b0029284e5298a12941328246de4c53914222ac1cd882c87cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc28b854f0d7e3edc723800109f227644cc8fbd1f1618b27dec03900ea28b443b80bd056a21d446b4fb780ee053c35585170a9e1ec45a5800713f53ed602485d3088d04266bc86c9029e2ec402480770a2e153c0b08bb50686170c08448339af21b240a78bb1009201dc79286ab0a2e153c1d084e90b86174c4e583431e6a04264198fe7021222da5d2c6c10ba220e45d24e47822635e46968039029e15dc2c180770d56145c2a783a112f2174c024834300ea391c3ba4113829e01dc35585170a9e094c3db8a4f13f63ed40898e93986a3de47738e929f6b145c03b86ab149e13a42f78a3b02263de63db8f7893f71afc4fd4a4f8072293a7d7cbb31459044e7188c4f02253e9e37c8e929f471afc05484f89f431bc43ad4f9982660d3c132894b079601b475782b09f2713a44ea85151cff04cc73f4cd9826233625dcc6ab006613a42f78a3b06aa22bc3ee883510e22ee27c6c3ef1d6d3e2e03b88750072053c28b8e290b0615dc4ec8e8f13323e1631588d79a5a35e40e288d703ad3a867148db913c225940744db985ba171a46bc8d713ae12b41cd4aa990e21f5a529c6bf0de2291a528c9b913a9293e2c185771405291e78c84f893f71bc44fd4a459c5a28de73482b2945f0fbc1a34a0b915a282a512ccc107c60e5c511c69b068d03860fc80e093bb01242eb89dc941b273450c4a0b870e2032501c079176602fa4fdcecb132a27645ce84f913f3000427449e78e6a1cc415a886908411c1e75f837187022c8a089c5830aee030203bc0770e0e1eb4089814f0a2e00c42bb858106e2152c1af86a90742174c6dc437193f20dc403b806f0a2e07344f382bd1cad279e0a7811313ce15dc2c08f251cde15fc35986f30e121cc43f48aa893f3053c2a78707022601dc4f385770b023c94737857f0d921eb428b8c9106ca34b41a18ec902c227644cd8e1f0d661bcc7c287090e6a2aa414d88170eed27de79a84f909ee1a0c2e185c91fce04c41a149f590e6235c4eb84af0731279e2c085770226157c2b4814f0ba2153c28b837100921b0427c8e75149227644cd899900ee1c1c3d68e1f0d661bcc384854b0e6a1cc441d82b510d2223443e8edb13ca271c0e6816513ad27963d68c911dfe0ddc75040f7812e03dc04c49d7883e108c1e583491d9103de15a85350e6901de08980770d92275c38387ad029e145c35489e500660e842e185d3068603dc7f349e593ae1aa403b814f06e2012438385170a9e32441bb839b068607ec2e98161074227840028f8c93bf07ec19b4077829e275c38381130d52160c2b4855f0aee271c1b287ad1a5a3b242da85b707de01da4e3c033169527164e389c49373271c4dc4991938e264200ac9fb0029263e4fd898e939b27ec4ef468b944a1a2a325ca250c95094651282509393289451145cf948e173a323ca470c8d25b6523896c9363291c522481194a620424ceca53146d266e52989cc9333294c4d8496b94a625aa2e4ca510b9116ae52885aa926f272449b4609940618224cbca0313c909ee517827a927f293c49f468b94161a2a4caca0d0d1518264fc8608932727dc304494793ea18222d5c9e70b5509ee4cd827a927f266413d4937933a09ea128c99704a1191e4ca8250849f264c1274015928e00522e7c93f0029172649b80148b8f01e471a86468b8b17142e386cf0b8617242e6c05b0a25172e2e585cf00b6170c2e68a5b8d9e144e289814f1f2127ce52d89f30c1134160228d048fcb1edc3f24baf85c22eba059c6c101650636099818c972b00cc5ca4f838262054a063c0c70d953dd67c189349d2f3a5c106480b8d7a202a1f9c3f300b52c7e1298b1e9ca721d47294b6f80962dba292c6b30a49276e35e89da9d1f0af47474f3180de3cc213bc6c104ed3c0609b8e048eb31a9c3ac4ba3915a2e8a19fc147067d39460ec8e5097531bcc5d44e71916e3c02061c0310185125e32f84969c2322847f547fb89b61fea19bc04b1c2109561708e70849f093c12a426584a60cda128c25104c90cc61298330866b094c19a433384a60cca19cc25306713b166bc8f8a87cb1bfc7ba414b82960f925eac6c917a924f6363893c827f04fc7624efd80723bf270cc37f1c31144e26d85129f23136c7fb450f89b6143a299c4dd0a65144626d85108a1b136c2864ee98d963ba27c6ceef02f93e2e364839b1ee53df6764877507963d9e1bb846e9eaf21944674c3d85e60b9c14c49d78e0e044c37986b30aee160c2c085690abe125461e887d13ae1b2472584df0b7601da5d2cf1d09f1275e28b814f0a9e0dc402486c109f2275c52889e9022615dc5d287089d3312cc1184de7918a3bb26ddc6c917ad33566278fdc98a71e0408c4b6f826e0e144d0c5d702f11f8e3648b6e8e131e4c6294525911e1492383c14f06e20124089854f0a2e1f8c38386c9116e20fc5ea85c309ee275c52889af139615fc38486a91c3e39242bb85830b02046479e8869110a129c7478079186a02f40e2841e8e131e4c28047078fc6053c1b880490226153c28b86c109f2275c4ec8a5114a6272c4d085770b0616042b4855f18a61aa470f80b31c9201e405f8d9d133e387c03c86a90ba216d427185e71d8e1c2438388791b75314e3798cd4933f04cc1a587b904a63d5c19a47e382261f8c375806b1d311f8e0a78f671efa3e1435481130d92) (q (ReplayFast.packedGroup 6 0xb4e36482d310821e42371c04b0ba6146436085ed09f632fc5c58f35081227a469d85ff048e20ec3be460f801a146469687ad06ca3b241e58c9106ee183c1a1839b0ba612b40fb81771eca3bcc4f489bf0bfe17ec23888df1749183e00685191a5a1eb41b28ec9079632441bb8a670d82044402484fb13c23bbc4e28c2b073212b40fc846d08e20b7445088a704e71e6c2854111801a299c28c85b5192200e469680750222014c0ad8399071a2ad42568193153a042c18384ce822301d42f68ab512860eec088400d9a5a2814006902504e61b3c28685110fa2352c2ef85d9003e0144308860f0c763b1c0d7812484e71b8c35585190d7e1cec4fc887504e626a428c80391a5a2d8402985350ba6012c81149f98e761b8c35f8519007227e42aa8049200127e62a48b608e771464371800d204a1cec43a89f9135315546bd863d0b72187c44e473b8dc61afc28c800d1af21aac39d8555009238a44bc89e1000a000c7778ea11f6a07e4697473b801a40946bc80391a5a01d44fc88710e760d0c3ba816b0a92129405e473b8dc61afc28c86ab0ba6012c8118535094a40d2371cd2d140a1cec0eb800d0d9200e4371850d0a221f4400f863b024a02f2371c73b001a1b248128d790a3226a443a8273024a1df441e889f1b223fac3718bd693531b243799017107a21c41398e4b0d5e215c6c8863d1352226239dcd2d140a003436490250e7614342888d4b00a206ba39dc00d204a146439d8d3f17493b161a18eec9a7f21d47fd4ba58d921bfc7f149f98a3209cc01c8d2d00ea014c088894284e7137c1398abc8e771b243799017107a1994259873b1c961abc42b8ec509a634fa39dc4df0e762ada006c6ab0f6220e453389f90d7a2e9400681d7207e1bc443a87d5146a28ec6ee84650bde3d6c00388a509d6049433990418a6a168281fcbb30a9240f609280c0a07321d43ea4ba59a5a2812543c3771d21299e2e88fec801b27e435e88390f621aac53386f110ea1f5451a8a3b1eca11942f78013001a001c274851909b63bf47f68a87088e016a533c9f920722e9426d8fed14cd40ee02d8dd6974b14642aa8049174940e635e88390f621aac77e85190ba240dc3ea8871094a152481ac7230b4527e641c86ab206a146436085d10bfe27a44fc89eca06f28d451d89f99e6a17bc4fc84faa06b1b2c28685110b5a016c2dc860b0bd5086e4e48a648427086c30d8212a06701ec2994a059a620d8603c8a0486b30d641b08298a06339a4817c6ff185b01e461647918d5e1e44376502d8c4e2342815c39b07c63ada814c9b91435409e2f78a3b0366285443a8e1b0fb93fee44f8ffaa04b35e4696835905ea1dd2811c4e32043250427d501f90e21f526c6c38703ee05f23bec6730ef913662598d4109b23632784cf091c511e7e3cf86ec9ff712cc7fd8d40a03b0bfc285501b899e2f9a80cc4a51c5615242d150178de61b243c988b71f59405602d82e90a1d400e801890094cf20e42a490150b42168c33187810e4617f44528871096623fc7a08a66a02b34b409385c71766375c13483011c6d404e7b28176a0230f8c15844d9862a1362807c6f30f2622f47d6500d936226fa805c0751f3d402616e900783e6041a802cb450a6a3a3a7fbcff709f9400e4d88a62a003152427c89e100f22ecc71a82b112ca02fc07383e29fff0bfc0834ffd8dfe3d1a7fdc4d313c53fde4e68a3c913f227c30888969fe722f46fa4ff186120c027f7c3bb07653fb62e185d500b6143a7f5cd2d10ae0ef41ac87749fc722dc5ec4fe18c32187c2f44fd985ce0aba7ebcedf01793e4e1c7877496971edc1a68c3504c9271e37c8264821301dc0a785170a9e1aac0848031169613a44ea85151f2627dc0258147138e0d0c054c92101513f4e7048bb99cd20b34522ce35056127de355803109d2272c79a84f909ee1aec34086bf0d82170c6bc8bb913ee1bfc0378a4493ef1aac27489cb1e6a13e43608d790d061a0435d89d5129627dc0978131106a0d0c49088ae948b01b45224f938a2e01dc355810900623e4c5a54fb78d8213d25a5c109006201dc355814f0a2e3edc6968b4b074235e42e985578686155a7e8cd3103813f2e0d984e881c301bc08780e09f9322f467c4c6780de043c63343979c6a0f8c7df82ad0e6a0b8c35a83969f7f38d416182c9072f34b41f183971cf60d1c1ac869705320bbc159801f04e13ede084803100ee1aac0a785170a9e094c3db85830aee16045a584e9074227542f785d312b228ec7db853f13f63de45d885690dfe0f947df82b5198a3f1e0cc8ae3821e08640fc8ae29f7f01bc7decfbf01353ede28b80770d56042401884e90bde28ec4e58ef91e6a053c1d085d30b862d2c2bf85810aee1edc2a78fb71f7a2c327dfc10f03313ef63db834d0fba1f6c4348871106a22dc08c4fb78f6e1afc27c800b161a1f941a68835107a09941e689849f4721d46684f8b929627542744aa98f6e0d345544e479c6a38243164a4f9c3e1bc45ce8994906727644cd84e88c5b31541594113826e0e1419a410980ee1aac0a785170a9e042401989c7074213a42e989cb13aa3cd428a8e7f028e35e4419834302063e8a084c14f0aee160c79280770a2e153c01c8113149e391c5d88049174a04244ec89990c5a3e1601c88751d1e3e12723ca4f022600e40a785770b06) (ReplayFast.packedGroup 6 0x1a9c6968d311cd218d473d869706ee1444748805b1486418c16950a98c1a1c84378800d1af23f4431a504d825619cc3d585a69fa30af443a86a7006214fc38f89e5a0aa2852390c60d02c6003436586ff1bde1444037801f00ba016c82681fb13ca1c846968d311cd23fbc73d49e582c637bc365851100b6007c82681fb001a01bc37f860d1af218d4390c2bd10ea1a9c018853f09d6272c4ea81b3204e26ec4ac8a150692027c3908e1907fe1e0484246359a5a3f42306c60d06ca1eb42db863502c63fb46968ec907de0fb4648811120ea279402d850f0bb6178431449e5a14e1eb477f88ad1a5a0d9476483cb19220ddc35983b30b620ef439d81fb08b211dc44089bf107626c44f250a78d66136c36586f31e2d429626d86cf10b142660b48ec89f7f0e641a3460d8c6a20e40b18fed1c6a1ec4355800d00624264696860d0d7a0d841f18e4d00de414c29a90a30d2e1f14286851100a2016c71b85eb1f7e19343d0859ea14720e43d88ec9068e0d241bb87db20923a421b0c6bd10723fb43d886ab115a3d6c5248a430bde267427587d50a6a21a443887230b3e1cc4339868d06c2016c288460d907238d43d886cb1bde38ac286851100de3eb43bc805100b6414c30682e71eb214d42f585a30b3e187c09688cf0ce54286790894ea13f1af43d8883710e222943eb90491005427641a8806a1371f14350463582c6136c81286cf0a1a14442ef85d9003e014402e8e351c961abc35a829905860ac46f983ed07de0c2418590750b4e168c31a8628a133058c6968d311cd20b3471a8ec905621a5c00f85109a7f07d408780de82c7058c6968d311a7e1eb40e050639a5a34c47348e7b06ee3a445258ebb1d921a6c8318cc11ca630ac0ec50639a5a34c47348e7b06ee3a445258ebb06c2418a84bc3771cf54256353883d10de1f52849c6a710de1e0c38c50918a32387a847ca671d2142367ca8804a11717bc27550899a6234b48444d3f82c634c46968d3f211335e40e0508783ee05da842cfad0ef2228416e8476a0bb1b0475e804b20b9420e4b28a4ca1031c8c444507f8732214255dcb9f094e11b255cc1f7096211d22abc1f7096211c20b1c00d02c6155c648834300962ae415e853f0ba6146470f89cb03663cd450a84fb0d761afc70e86ff10e63f8a55cc1630aae32441cd834306ca40942e9851920fe12bc71a8ab91aea2ad469d87e309a215546ef4ab9895e2094413881d0f9e2aec54e8abf11ba134418a8ab8a0ff1acc41f907d9102116283dc83d0fbd3e8e35382bd0062146429f902709d1155e69681631af23e8c2ab50678d92419a7d1c163001a012c2e98fa2a0f31bfc45b90779c5a1dfa80fc63d11393e8e01886ab0a3213a44e585ef1e6a28ec27d867f0d021afc7d19017107a407a83ace35010a41ce2a08532a0e314d404f506f83da2cda836d05512a541ae4e584e8a0d307ec06f50678de6392a832c8c50de63a7e7158fac97f71b2446286f305fe1dfa0b1c00d1a5a34fc64890670732299c28c8162971714644ec8e751336292427484e51d3e14d4456906482c70614174819917f62ad40e581f91716058c79747278e4e07b2833cd3f0f5a00340188c9106ee1b0402585d70a3213ec4ec8e751336292470f8eff09ca13a429a867b1d3e282c832c8a70e11418e1bb81a502ee0ecc0f981fb04ce0154704810aa0c329344e28470a0bf3c54748505d89f6416e73b8e90a0b31a6c6604f1d9e3a13ea82bc8a1100541560d984eaa0a71aac01884eb13aa17bc4ac8a3b0fb61f5420a8417013d4146404880306ee228445288ad1c06080c1f1849ea09f20dc4508df4a09b0f8c8254a0d8aaa1bc427e8a0d0e3d412e37f8f59056541264ce8a42a08f1aac2758f9b0fb9411645288029a7f00345338d3ea08726e451f503592b228fa803c2b5012d400620f8957136d3fee1f182b29fd71c8c2d34ea19c1a0ac41e5846e9b23233c3cd4d3f907234121b0c38703ee0d847484d0580621aac28c8caf9f2e13a24fcc6ff135338b43bc4791914211c21b0ca4b1d7605da169c99d0fa909be45e8272822309bc02e851080c340541dd828300c20ecc3678510801b00340888d2d06ca0d82088cd2d001a1eb41b28ec90b6e16d408882d30d9e143428885df003e0fb41f786290e06150c29946e38dfe2f5c3bf860f8d6e1ac461e42d385a634b40068365033206940888efd0f5a3b242da8c9114ce183c39d8caf0dc51cee3d682e11dfd1b8e69687ad06ca3b241e58c9106ee3bfc456817a8c1f075c365850d0a2217ac02e864d0cb20ecc23c812504990b4e088800d19220b4c1a186cf0a22014452a42d382223bf426d8d2d001a324453382d3207634b43d683651d920f2c648837703ea3bfc45682e102f50b4e365851100a2295402d4111801a32441bb851905a61afc08881990ba6012c27d89d913c2266c4b28eef02f20014272853516c21554682411185a61afc006851919220ddc08883430736174c02581f709f63c8c0bb411185a6003428c85b5192234b453381110aaa2acc6ba85ed032a375a169c00d0a3234b43d683651d9232441bb85b50c1e075c0d281990346174c02586e307360e7c16981fb02ee25ec7b28e750bde27a427d85fb0cee198c271812520810b4e0eb803900ea045c5b080bb0a6a0b4c35484e313963d940bb829b200d))) (q (ReplayFast.packedGroup 6 0x15540fa80e701ca443e16e8e609ea3443c01c8f5108061bc400687b704a61a9c35f8ecb13b2119451a89cb0a323de47148d9d1c623eca887cf5108061a9c378800d0f6e094c35f910788ca43b64e590cf8a7e00c42754f5188061bc4353800d0f6e43b403c903b026e433c367850d0bbe1764883834d10ea3de451a8a3b147e267477c8a171372298413290e11ea2443415a87190f02167c33685b8a21b01e401c8fdf1fba1c0c3808b6c9ea321d43788783107a424c7a883f7024a19944835107a19e1b3c28685d921da01e401c8c4f1c6243847ee50cfa1da40ec20186f10d7a00341c284030d4e1edc12990cea1db100c37886a7001a1edc29f8031215b430c12984650d761af428685111a96010402b81371f7701bc2e44fa7946a1f667b28174880b1d647dd90948807003420284031f4e1f6485650eb877e1342857c13713b942b61a687b70a3242bc85647d9801a3e9c1a68403080a1edc01887d8a1d33d64137491f84a604dc48f47d9a15e43bc80b85ef10e220f451d87d89f4f441c006840508063e9c0378e35059a256c02487b704a61aac01890ef139617bc4dd85c9147638ac85e90170d9220f47d682550fb61f544508349063e0c8c434846f094e12c40ec8b9ea17b1b041c090eca09f1b2412a495b87ae256a7d3ce351c1238b415782b3056a0b341e58fa721fe056c085877b10ca38ac2854fa7869a1edc09b82651df23afc4d78a431f4e1b042eb838504ee413c4044fa7a02e398c7434403880a00343db86cb1bde143428885c300b63e9c5d9800d0f6e10146f786cb0a2214342e1805b1f4e100c1664fa7826e010400f8e351be60ac47ac83cb21d533b60fd90e8880b003420290bd0d7e443488780490aaa146487b84f919da3e9a887c4050b8e3154006910d069a42f435f8bb3007238d428c90ab10d2442409e8f2f0d26152439c51099b6233b478050bd880a4434006834d207638d45d980790562171c01c9109217944362029106a077136c09e903aa2130d341e586ab0f6e04dc0228265134e3be475d8a350fba1f6c4348871106a20e4367850d0b864424885c1fb06fe05f2884cfe9091e1c8c49650bd801a015c8318511027a1aec85e86cea20f01e42a48922a20b04bc09e910386fe0ce2880c0e91eff3e3c239472191563dfa202c0310d56101435f800d0e420d3471a87b70a3242bc87789cb13aa17bc79a8ef9137228ec71487db0fba20d441e88691b62066439181cb21fe2c8c1e684ad06ee099420c800b056a13ec39985c30d1a1a447f350ff82b6382462a90fb841a042a6d8c04b0ba613ea202c00d0e4238d420290fa923f044c39fc015134d1016355806f069a1edc129840300b61444287868d0d761b3c2e18839213e414c3ed8535146a1c8c6ee84650b3e1cc47ad873f123e1d246d8440380621aac037834d0f6e094c09b8045218e192c4a58953134a28ec4ea82650fb61f74275883d080a100c29a8723012e04342d150fd9142229443d8866a17b1edc53390bca1f7015c6ef85110da61b1c2d8813d20c600dc01e819d053142f641c8113070a3afc52188088e431c8435f90bd0092155487cc03121ef1aac5cc50f5806217244e590eea17b1c841668e351bbe382415782f121ea00c40cc851921de266c4f590f721021abc35a90bca1ef20f40b150f5859a3824685800d05521c843db813706fe0ce44d290f38bde43c601890ef8d561112876c6ab0a32423c7ca84e89fdb0e0435f81370bae282c7c483388e430b3471a800d0f6e1c847f686cf0a1a14442e18d4b003e010409b82b107960f5c875c1fb06fe43a60be90e79d820ce27f6c721059a38d400687b70d7a1aac01890e500b614447f688390d1a42044528f5b1492290c2f7899d09d61f5429a88690e71439601886bd21be01bc1298137008a0e14863864b12be26945248d3f03b230ec25a90e38baa282a870c63b0b71437e16e82e107ae0ab2390c4db059a38d400687b700ae382468585110a1e0aa4706868d0d761b3c2e18381115a20345218a4d1d7e271419c8477025e07cc0158f9f023a1c848404c3b86720cd41e58c3aa1bb0f2c72950db907a2aa286cc4652185435e0ff81c2a1ab049431550d3824a42fc0fa895f21a33bcc0ba50cfa11e43363458a48a19714fc01890c99296275427550c78062173a862cef302f9430e4e584eaa183129403a815b041a3e7a7d9c4a51f6542fe086812503ea037a85ec19d2177066c14c50b9894a21da85bc913142942d633185faa167056c08250b1821a041a857c6c10d56299c41c8519206e1f6a856d01710e242ae355834d0f6e1f7451a8a3b1df217bc7d384e8a15307e406f50658d924192830c9ef1d2140564d28fef9cea13ea390c019002e20dc45384b10e4220240f98a4d0216271416e846e9e7320dc79c4721906e229c258906110090b4e0fc819882c71994301400d82c60b4c648800d202904460428628801b0b4c3d68eff001a058c64881111fdd183633985a6801b34b416987ad06ca3b24306800d0a7e1aa40188c9106ee058c26d90250d9e0d0c1cd850d0a22170c412881d00a2015c0fd8e690dc61bc4390886910e61fe435b86b1071e13ac4e58f6518564132390c2bd0a7e1aa438f901314210b4e306800d0e421bc47e882d2a0c7136c02b874085a742a441c81631fda1c8435e87b10c1a) (q (ReplayFast.packedGroup 6 0xc409c8253026e0e140229147218e192c48f8a4d12a625ec4d2844706720ffc1fe8097013e043429a90750b46021c4058e2a8aa706642a8c06f03963d2a245c0570a1e3d4436386d30d2e1a346f78e2114ce003406181390b621784856813d0f72377c87f9063079a0e044568037007a203414c8a4d1bba271452f848b0ff2212c1e383bd095e234c679448b915a21a4440887d0fd220ec46584af0e4236dc3a388fe880720ec82241cf9e0a03a209dce0907ae18b209cc00d120a1aa42458519229204e401c8079189e38c405d8fdd0a6a04ec0e7819d0332138c4e58f351c521bfc3648e871fb23f8c2c984b109ae199469e41cf809214642e981cf1d0e100c88586811fde25ea0e7c5191c5227844b291108277446409cc0c32292122c28c8905001a14fc01890911396275479a89bb12b2447c0378e29228e3a1c09d81390b86073c15a8fbc839f1fc437f836d198a36845cf83cb07c2129c36486ff0f7e16d42db8aaf17ae1fb47f38ff906ee2284461846f0c520b7404282ae827701bc0e281d9021e026209cc0c3120a122c28c909113aa25640d98a15223e00341298049006201bc4a5813b0272272c79a84fb1c5245245d284f70aa2154c0e782b51d0e451c790914f1add073e03780310a7e395c04d8e1d0c62043c43589f31302073a6b7c36d1b421bfc2da85b71ade021489382aea29f45242458905018642444e58f350a32447c71487f18d921efc4488aaf0fe22f5a8a5c7830ea52abe29f84dd0a9a2aba88fc0c3120a122c8488519001a272c79a911f02ce452a6b7c53f0a9a3b442f18d6ea29b21a45a28884a29704f429f8f2f09ba2abc2db854ca23f36c402585d30d021afc88f51498916146448286a9001a299c3608ccd007201e46278e311fba14d48a480492045452600689050916299c66691199c62313c8a44ccd8d821ee428c86a904a6424452789cb0dfe3cd477c84fb1b62002c02490ff1c1238b41c091190565122e48280c306da00341298ccd227e1b3c82e81370a22143400b801f00a2177c2ec848b189e38c47ee80bb0b6e313c0928543035e3b441e2843c89170114354848a999b2414354800d04a61ee45338ccd00f2313c718903b026e0e148a4804522361bc435e868b12f6269485e8c3aa29300e47d9514784a604dc022894a999b2414856806f006214fc00687b90d52439402d8511199a1b2a872c253026e011486450ad806214fc00687b90d5237bc666c6f1215924160618e350d66223c16687390a92030c359888f1c6a0b3439c85350e6600c48728519228e1efc7678ed7106a13944e5899b1e6a29844828e291c5524163c082cd1c6a382468582af1c5a1afc4558db11b1633342588904a28f030c872851900621acc4478e35059a1ce429a800d14ce1b048a3804909f627644cd84e4a28f1b043dc8e351c12342c15782a9070238b48a2c8ad2287203489aca49148639d475f9134a1cb38d406184db21ca450636787cea1cb030c8a0800d0f721acc4478e35059a1ce4399836d20ea38ac84087a10a8a439402d85110a1e1a5c2d685e11dae3b4442a83c7087d45060618e35059a382402b82b10a1e16b42db90750b6217847684f738d920e9c7b95131a262138a89fc05b1a96143a89ec5ef09ca44ee29a9139859a1ce289bc4b1033111ae0ad83a708d544d619c800b09f53f1641d880b0cca3f12899c13702f144c629a90b8a25f174c022813704a600c4325897b22164192896c4db0fc544ae41d8808a25322ec23d50cb8d9e143285ec045026e442c22384b4a0bb1b3c7a84fa3879636827a8c0570a21345e00184ea891701bc865440386fe04dc129911b221601b403c911512f5030e2458f5108061a9c00680c3069a3e8c7bc8e93189728ec2f790ee8187122c7a886ff080600343db8d1718961b2406185ef147642547f140c38a321a9c84890ef1b3a138c03c85350185312e28c86a70f6e1b045338839206e1f5484a905d0092408c29f87150e1e313c3cd8c4aa0bb1bfc7048e2d21fe0abc85e8031189d345e28c86ff0f6e04dc02585d320ba1b24743837f1a2e382471682af056636741e589cb1df20ce2893c2dd224b0664854c06f021e42a27ecc6ff057e3f62891c99d21293c4e3538f12a24324fc4a3511f826e1bfc7048e2d222e0acc1bf83cb223b3b8c19c511b826e1bfc1299117221625ec4bb8ebf06720f2c1588c4f00de4456018864a9a2f1edc1bf910b12ee3aec4ce8a4b212a3f8c5ec88a11c25122e7a886cb0a22016c020801f0a1a170c6f786ff0806003488a834d10ea3c047ac904b1d0e1dfc1f58839070a22f4245901f109a345a780cf011d82442a88ac00d1ea21b2c288805b026e010400f850d0b8637bc37f87b7222e0dfc885911512ee313c75f82b122330f2c19c511787ae412a88acf511bde01bc00686cb0a22016c09b8041003e14342e186ff08061a9c3db837f03f6442c4bd89771eca258475f833907960acc16e80df1a7e04343be8f1390de3c4a743c6ff1eb23a1a885c13722153c4e41e8f12a2271bc43db82530d4e1afc76589d90d1626944368a2112be119451a8a11026e012c888834d10ea3c04089833504ca1f5c1bb83cb106a444c16e8c550aaa13f43ad85c3114220b2889c0791df60aac34a869b056a2d247fa88baa22301e401c8c4f1c6202ec0868fb3024a) (ReplayFast.packedGroup 6 0x7c26d8e99001a030c3df8087007204e412486a91dc220fc45d8eb503ae19cc7018125125e02f4126888310f2150c0ff86289dc3011409b803910e63b840eb8125017a14d45a28f6d14213b8609b8c2b03ea1994259897b12ee3d9450b8ebf130e3fd419884130455390e0a186cf0a1a17642ef85c30a22007c26d8e99008a003409b80c30f7e021c01c813907961be43548e4306ee44a47708a111eca111c0eb8125017a151c2a1813f0c521c0446086a110ce1f9c5a4413f83fe04fa721c139001a021c0a186cf0a1a17642ef85c30a22014400f8e99008a04dc0618f810df21bc4354803914263b8441f88bb1dc6075c09286731c0618ac05d892f0a6a0ad47214ee391761efc75a4ee18df221cc7fa8b45056a14d48864e99801a021c0a1905d0ba6012c35f85191b62278477781371e06129471dcc55020d38ce45683811c421ee409b8fed0672015c75f850f1486170c40642ff8d521bc43454143801a1ee409c80c314ce050c1e6838105fe38cc6768d8d0a3201243608981226a13ec45088a71012276441a8ebf13363b0c19983491c763a1635484e89c771acc4408d7b0d2e1fe2676c137008a33b2719c381079a1ee435e88ad05c220345218a4d1d7e271419c8df7026e066217fc00d02860e0409c83cd14ce1ee404380391c420bfc40688a1115a37bc28c89f3027a33346fac6ff20ed35ee37987931f59333634c805285ff00345218ebf067204dc66682118a3244d20a1ca67001a1ee4043814304220bfc09e8d8d0a32012436084fb1cea292437f8f5921d220ec40188a10a161dfc3cc86990d9a375c0278d6f833a249217fc2110272003404381431af508460a18def0a320bfa0a1ca67001a1ee404380c304a6050c1088d6f0a3201242aa8e331b6e1aa45294db78d6615243918e00842301141c281370d7a1ee41298ee306721be435486f11dc226520a1c6bd001a1ee404382532182050c28c89f31b621be44ec86a90de23b2a0a1c0872182129403a803909b6015c7cf850f005608440a185ea9b1b016c36585109af730d453387b9026e0e14022911c85ff04e40068087186a01d47108def05fe27cc0ad90fa93e70e144f94d6f810e40ea666c13d010e00e426d805289173ab4245862897f313f473b8802955f0e043dc8def026e012c2eb8339134e3afc75d8a431b1a09dc08e88a70ef927ce3dc81370096175c80a833893031ee48a1462d9f122032207c4ad08e5021e0188139001a021c28c862d00de103c15e8e1f1cae27540e58905a28e0662207c139001a103c4828e870dfe1b24316806f01861efc0438519202e216489784af153a38ac3bc82e716ed2416043862d0186103c3df8519027215547148ab313b2266c8488e3510b21b4448282e1190a0c045a183071c5e12bc69c4905881e021c28c862d0aaa38a44ec800d04a601bc0188049102227848a383a719ea0c7c65e8139033205ac0e58b888c5b103c0618139001a18b436487bf1c123a1c37f8e2d05660abc3bc877f062222fc3bd810b004621645eb86b705b518b604385190272003412986bf0c5a43fc1e689050d5214fc15e86f11c3e293c0cc89cb13aa06cc0e584ad1e6a26ec4dc8a151cae106438d8009064213e43a1874708dd2416316815b027a030c20787bf010e146409c86b3120a20fc44087f902da05ac21c8741039629ca482cddf0c5a43fc0438519027212bc45581990396199426a8b7b1a7a350c31c88cb8ca219d2316c0870d7e146400681370ba6012c6d889d913c2266c777899121223a146ef80c30d66021c02585d3001a04dc704840f0f7e04e462a8d0b05923c0c08581070046013402a88590d8a18b414c883f11020dac3fc462d821a04740e586651d31103e06180870a3200c400687b914ce1b04316804909f6276473a899b149242442078e2b10d60e045c5486b9eb23fcc285883b20ad103e061808714ce1b0428c862d009213ec4ec899b21221acc73a8a49001a00c403789e1228e25944a887b902721554465840302de38d44408bf910d635ec7018d3907f6103c2088d271892025c14d80d1190918b604386c114ce00343dc8519006204e4316890502b6382487f86ff199a38b415983cd0702042c3bd8865226a44ac6fa49058d821ee41298137070a012c6d889d91d7e204419c806d07960f34825462d810e299c0068519027218b487f88cb8d821ee41e68381228918b636087b90a3204dc1c28db113b239d47048ccd1d7e292471a8339141638ea043c0c3006204e4006825309b6021c3df913f0d9e417409b80450a1a01bc32580150b8625ec50c910b088e18b442c8e3d0a7e0af43788ff50e361c7c41f8e030f0219cc43489348c5b003489f905d008a1b3c28685c300de04dc01882530c9625ec8858e868917151424a43fd8f72011448f408782d2122c037800d0f7200c412980870d5214fc27589cb13aa451c02d85110d761b2c3788464810f030c2db85b50916299c00687b909b61acc71a83fd027a016c288850f0d2e1aec36586c70bc218b43fc88350c62021c524880302ce00ac04180851c5e18a415090fc810f38d406186b30b6e01bc018813912aa21ac83a87231c5e021c24a82b5021a14d404d486b80de00c40e5810f0fe31c8c07b463187922152316c0c30b6e16d443e90750c52020c0b3802a87fb01bc533800d0f72)))) (q (q (ReplayFast.packedGroup 6 0x24ea8a1c8a71076201a899c97b127541ee353886f20f544be0ad8201032944b60ad82011d8144ae7348e16a23f0f1426b511d8f7e1b2441f88b717aa44661748b48a2231ee41c083388e4b1294392510d8b5a1f247fc494d8096253287ec3cb1c2f382470b50fb99b60ce2858c15b1d833824716810a929b0dfc4a68ec10bc91c5e3df83430e2d42b645a88b90c513b86770898aa0f30d0c6bc8fef828e3fba83bc3430ee9130609987b7069e0aa40ac84c104c941d63c087830c19415e2e884fca08b1ec41c0862d0bc940fe521880c83831eb40e05015859a38d439c5005929628a27ffc2b505613fbe73483469da318a4768870105653fae1bb83810e2d3efe15a8e0c9f7b3d4434a905d1bde0a5c70482cd05620f2c7198e6883830d7c0e04f6d82661ee41c08153101a3ae66ee89688e2f051c1af8774877b170c09c8087028e1ec4447835f08b21dd41de885489433be42f24297852e349a19bc5490e461cda14bceb9001a00bc14b8dff038e2acc29f87171c1243fc62a83d7055604c415a83370096041c24d84a1021a0ddc45d809d0bae3db44a74f81a0da027a7aac7b908c93d3615a809e9e97068414c41ff87aa07fa771c673023a3faa5fdc02f17f60262770c96d02a50a5e14b8eb9840e315413a4e999c12445a721c0170032042a14bc2971a4d36de3c484ea98930e6c1ea8c489aef14545074d3991421d4a414c0331051349e62a8e6099eb0f541af8cbd8f5a3b2214bd0ff052e00340e3802f0e2e32f419bc1f30262054c4b48f65066d32f662a90b11566382409d8c551d0e0f5c15586ef0f060ad4354853f1eaa1c6a5fdc153144b25b44a94297a1fe315400681c7005e1c5c098804b0bae0a5c0838e9712ee25ac704813b07ae054488b81050d360d24452802114ae3b2214bc7170bae00340258131038e00bc5fd8e09222e229452b8c5507ae0aac162811b023e042c0108a25052e069a659c01700323e7a642c3d51af207fa624cd79068d2fee0a9882b1d2d2f761ea8d7906812ace1668d0a953320dc3d88802952b43fc52bc27712fa2dba529c1310096192a38bcf510d2a04ea0ffc1471f7d065603a81171f3d04fe3c087328273170c3dc80878d7a199441d840314963d042fe400d810e0654006813f024a1df2006c08700f204e452981ff10e61c5c0ca80c303ae003409f8c350072049405e80bb0a6a0ad40cc80490ba60dfc676910b1e9a386a506c68106711c5e0a1819502720034043813f022e13643648e2d1bea399c08388bf0ef513661038ffe8187021c0ca81d70272003409f8c3502861b2406187bf0072136c6f78d8d0a221434022801f00a201742e186ff1d0e2f5c1bf81fb22161adc3588ef3137e42140d28eb9053107fe043819503ae40fa0cac13f0186050c38b8bd50d9222dc23d84d9027200340438a0d0a323a1c0fc81ff027a064c0ca8a811bad07fe0fc84ad0426295c0ff8be6941b04fc06181430e2e1b2445b847b0f7e04e426d851100a23a1c37184ad07722a5238bc139141a21cc259800d010e04fc61a866514a6134c54a85190e2d2a5626c81f9028604fc364800d1b1a14441bf821300a229545ee4a53827e050c7434a39808a42fa506c13f0186050c89685190272050c09f90170966030c20684d31d0d13660a1813f0d9241e409c84d910e612cc0a1905d001a021c09f8c350cca146474384d30e2f350468e87171a79220e31b889a89b3050c82e813f018604e480b8bfb0966134c28c840c89a7134c14784d4881b2a743f1432b90e640147fa41ff8772133a09fc143010e00e409c800d027e04f489f851903fe0f3419582e10aaa32145598d2700f23a6c14d805906020c2418380bb1a7212b40eb432b827200340ff83cd0186050c09f913f0a3204f4043803900ea056c6668d8b094a04147cf820f065610341bb8053095a137426f8a99153a2db4183886509aa11ea206c4ad00a62a7454a8307072a133a195cfb305362a6474d41ff8186050c09f913f0a3204f404380390272003412983a7081a01242aa8e29156633d44ec8a1303fe1aa452980791d360cac1908059009e349c65e836f06d6220c89488731fea13645a282b503ae24a2441c6950d8a2494171829889b321cc3c1866509b235dc38bc6371e8507fe043813901861be46dc8db703fe349c6428b891fd2075c2598d38881b04fc04390c0827f003409f837f081a146435f85d3009636c44f08eef22651036006813f06fe04e41e680c302861efc043803909b64174367804505c207ec288850d003e170c780910b19da25ec779867b0d0a285c4df846d10b2102c256840703ae1c7c0928535017904fe00681370286021c01c813901863a64022813f0a32155435f85d31c5227644f08a131dde3ed40eb8b8903fe1aa403c8125017a02ec29a82b5141a3fd4434883f117619cc65941ff810e04e437c8db91a4e32145d98fe91892103469c413f9d32003409b80c302861efc04380390272136c36785110a1a007c028805d0b86177c2ec81ff06ee44a412486a90e2e075c09280bd0176151c2a182c1058e220c1b582990d622dd4350813f0e0218a2441c7bf034a0a6435888410d421fe4380889a8e2f1e0c43986f1008a07d433284b3088e25ec7b28a17130e3fd438b822b056a14d451c41ff9c86050c367850d0bb2177c2e1851100a2) (q (ReplayFast.packedGroup 6 0x298c61b8fb90ea61a143ee4b5f801a1aac01982971e920bfc0ad81c906aa453c7048e351bbe051c5af919122a621a443887230e6214d427589d512b214547415191801a0a5c17f815b1e9207247048ddf229e051c5af8e35056a464443488710e461cca5afc1e9095a07241aa86930d6a00ac01f829506ea133c5af5191801a3d2414b81c906aa12b47048e35056a0ac41e580330fa6463e20e89b3231b06cc877518593aa14540aa51718de200340e48423136a26dc50b898f0e3e1c6429a87810b46167c0868663046145be3918730a2a7003425681c9084645464d9896d02a94526432877a9e930bfc87f47d3852e00340e4835520ba1ec441c81550dae28f43e942ff801a0a5c1aa813122a60bfa4bac6d7147a1f7217fc00d02620a5c0e483551bde41747a880570a1e38843d886950b860bfc019815112d237745058cc085ff04c40898385134e25d475d8f48852f0bfc14b912a99c3382c5ca8e1919c13ef629a8d3985ee168214bd14905fe454438b916f1f7a0a5c35f86f1230a04748b8918b2296221441f84c90ce606ec49787811a71452e37888ab2295462e51091899e0e461e28c8db0a30b3ef48a482ff22a21c5c8b786a9052e460e00681f7172945fe006917d806643ba61cc2b5187145ee41e8d04a2eb336406051738262012c2e440a980661aac4bc84e9009627540a383430a2a02a28a4c2ff22563ef42e8829722de452445686f11c420bfc8ba8673023a169c3c0917b22e628840d9917ca2f745d414b8e210f6210e48be8f95141545d617f917b22fe45d28c0c4a5030a3e7a8bfc2971f7a0034167897b0bde45f28bdc2971f7a45bc45686f10d52388417f800d00661ec48bd81471c1239a48be89cb13aa37742328515101a004c1bb8e7b068e0d2434d81590562071c627517da2de1aa47de800d088b00cc222517b859e25f450551798236047c59d517792fa05f28bac147038145ce3a991719c12070416e80210209452617f800d1c4245bc14b88a722e21eb43548fbd00661464533914909d23fac4e58ddd228545c635480330f6221bc41b87d5146a28ec61b8ddd0bde2a6489584e91cb2276a8b7c2ff1fa545ae00680330a3220e45338f9721dd41ce6ee880681031bdc040907291a7234c30c88cc9f7b003402b850f1f7a45ac339811d0b4216b431d85baa2d745bc7de8f510d2a417471082971bde0bfc8b585b1225d45be7de80570a1e003408e85ad22db0bdc2dd85450b413ef602b850f001a3ef425290b38b5a0bdc2dd85470b413ef66f78fbd00ae143c2e1905d1c420bfc14b853f0b62051c85981c0a2d71aa429f8e091cd20ac415982b505ba45727decf511f7a456e3469080971b18fc5c650b3915a003401986ab09d6272c847cddd1eb53ef602b850f1ea21b1c34b868d20ba37bc7de83bc85ab0b5414c4e0b806614641ec893a85ff456c17f8abb80ea382a17fd15b21661aa417f905d001a45ac2528abb0ce6076c89784c922ce093255dd15b052e423c17f905d216645ac25288850de21afc03a86a9001a313c8b1813304a600cc28c8b9509d2056c4e589d5020a26ec232851505ba054c0ab81c506920c941908abaa2d742cc37882ff20ba1afc8ad80750d52003401982970f0622ac252916b03b6313c7d980c1002e14d408282dd0ea64154510516b915601d48b186bf006614645ca84e902b6272c0828c3705ba1d4a694cd2908e5458e0f981f702b63e7a8add0b305fe4174006813322c6456c354811d1c1238b46c59169820e459e0f98b94a2c70bfc82e90b322c6382435f85192122272c79a8db11b1545963398e6ca2c742cc006813322b534a66948752a2c300cc848915f8f12054a8aec6f10f0622ac38d890b0ea5456e29f86a9006636dc72e436986d21fe2859d0b3211e38d42a48524a1b3194446850b3a11e223c35982ff20ba00340998033052e382471a82cd055e1ce439982dd1c5a14d43c086bf2166397486c89a5139217bc27586790ea622ac77150d9801a00cc099908f05fe1acc447905d1c6a382414b82cd216639741578e2d0d7e1ccc3c082dd21b21a146c58ee306fe22ac3a99159944244f6779893aa1b300340198133211e0bfc82e8e351c120a5c15490b31cba0ce41bf8d8aa167223c359913d12dd38ce01387e285ff423c00682971c420bfc03a8e330d52313c8598e2d0dfe0aba859c133189e0e043dc8253115a1bc43458ecb134a292450f9111066a329c40283cb06921a3c34d883505561fe416e88850f0624aa17fc2ff052e1ee4710800d04a638cc70490b321b243f45578d8aa1b31aa4378868b1b1629242eb8a0aa16704cc704853f038e436487e807f1c5a44444d289a712aa3aec04e82cf021a42ca86cc6a90f72094c01986f121b138ce847800d052e45647048e35059a0aa41578e2d1c66362a8acc88f0d660e040998e091c6a0b3415482af0e6644447168ebf115a26f475084b10e4544f6019851922790bfe14b83810f723884006813304a637bc02b850f115a170c4068a4914863afc8888e0905fe0aa2847c00d069e423c82e813322a5455e32f88d0a2ab00cc4d289a70bde1b5c27581590a6a071425280c0a2a71464445508f801a0a5c71083810bca3afc521908ea2a31704006514f869e1aac099803302b225bc2f784eb0a7e382426051499c420e1c8a2cdb11e46) (ReplayFast.packedGroup 6 0x5d48cd815701a607141a4809b056a10f2778cf51001a028402281311c6a0f5c16682b1003e0094288868d0d2e1b3c84089cf1de2202a5fdc06f038e043c5fd5011839a00bc7c14f6d87c632f2794c06f005e01140e3810f1e52319a7a8c5c314ce432a794d0a10131273e1bb8385139d3b6e71a83d7116132f61a4835519793aae098896f12f605e41bb8e7b069245c272ec13102a2346e415817499c3094c0988eab16bf17244b44a4586ee0d1a3bec82b08f91c960ed85bd80f2346a26cc67d0b910eee12982ff80f238d4808427580da09d214bc5ad0c5109d61eb8a4481630d540ac40a1801a0a5c13a80a1039a072403a912f022e02c46f784d90d52063e0198131088a33844ea8115869216f2058c00d052e02840e681c9225e09d48ce86a91c0a16c2050c0a100ea063c058815b0e4902c614b8275031e3a34050800d022a43f40588b5f0efa21cc257841f141226ca0c7c3bb014201d40ad84a5020a0b7413a82ff0d5200348978e5d22c60a5c0c78033095a11144e589d51376145468681550f5a051c7be8349115a41da0c7c3bb02b6028403a84a5020a0bc4172800d05fe00cc7cf8e5d233a136c82e8f510a1e1b1c4568a670d2e064c0c78f6d0eea014c01a83629cbb0eec87f4e05a30e250422243bb84ea1aa400685b122ce2d7c13a80a10d52129408a919d052e06546598107009a015416e82e5121619cc2d387a90776168416380b90532132c12643bb852e09d48ce81150142129417f86a91966041c16e890b16be19cc2d387a9032a01540268021001a04c41dd834b22aa2dea1ddc7ad06c61dd41dd82990d6e0982485c32b1216452a5afc1150b6209d4354918294f306d40f54a0992da466a08ac0a1022a01d40068c5514f1045600680a1016304540d48116814309d414b800d0162282429f815b005e38247168105021a0284354906c94130a5c0588a091bde09d40068e2d0d5245a4017810d023a12b45af4cdb92d63e0a504ca0921fd02c613a853f1c0a336c0ad919d052e09d415e800d05fe38246c584ad0d523b6c082916305ba0b948ae8f29137639743d681471efa22b41a18775068e0d6c14d84cf01613df623a847306ee0f2c1a34e5d9c12336c72e8d8a9e5309d4354800d005e430a76dc6a9005e0434769d06d014139767028297095a09d415e800d005e04cc74089b312da3972740c34b079a1062702ccdb21fd2dee098834b1c092abe1bf83309343012c1c389a094f30414083804d0352081a504c00d18aa282408382071c12041402681a89413003408e811b03510b3e099834b079a0992089c7b9022509d614b800d059e073413a42cf94f2406213aca791c561bcc17f8297001a38246ef8e2d1c2e142c157877910ca0b2434b86cd0d8609d4167815b1d8204143bd811b22f2051c1b18774859f003414b82ff04ea29e43798e2b1c5a1de434b8e170a1621944508ba91c420f2c0178def01022abc167811d1412169a167c387095a07dc79482ce84eb09d487f4a79852e003453c81c5039a12942a48a7a94f30a5c0068edb02b629e403a84a50a9244bc7cf85a104123a0c53dcbb3018129e676d82ff0d660a5c006802f1c1243fc71a8ddf1b1612b45bd8723110238bc24a82b5059214d453c85a722c6198c115898b131a25b44aa8e8102a529e67048d8b03d243fc256810d023600fc04e894f12aa3be44dd89b514f21efc41f856d1da61fe253cd0ff095a22b472c87ad028e3cbc53d8a7114f21d1c26783bf1ef9396609983cd22212dee14b800d1db638246c581e921fe12b46ef8e3505fe22ac26a91a716f62df45388b870f9e39644108b7ea34f22b425684d511a62e1a76dc2ff052e003471a8cdb094a15241da8bb30182168451681f103d608dc6594cdb8b620034098919d005e3a2c8c34a098cde19ac8c38edb141127f666d872084eb00bc2d88e4d1c8e31543e983cb13fa081c13a49fd869634344b4896d1eca26cc5b784190842129c25988690e4620fc4fe51a59c5a171a8d1c99b0a6a13928d0c0230fc5467e1a587b90319467635d86bf1ea12d7e0fb822916be262a8cdc0331f0546660f98176a32f051c3d684590eea1b7459d5195944a05428c9c1470ee945fe09982b1079622b488883811d7e26f47504b5f92da3e0a17fc297001a0d5417f8b5f023a464c6f78e8d09b243f43be917f14a2398a8c9c2ff052e00341aa8b5f0066409c89785b10d7e45fc4e591919e6a461a813c6a70a7e0af481384ea9dc725b40ac4b5f85fe003414b83551dc621c401986ab16be44bc098883d0db61f7a71dc515147d2d7e17f82971dc600340e6803310e204741aa8e3b095e382471a8b5f1b160ad409884231b37366c0ac4e3b840e38ea8b8c13102ad45ae450880ca2a7003c04b51518ba637628a7c1f103dd3d261df837496bf382415883cb039a454420e4a63915a3a823e9c2b51a150bfe006829706aa07243e98f49095a00cc3558a6310ea0bfc8b890fd231d0bfe14b8a6310ea00340198f49095a0bfc0ad81c906aa0ad415e8075094a3e7c1048b5f0a6a03042d08e838c7207aa5afc6ab208e13ac3d787b113aa15b44dc841c94c70a5c7a48a6321fa003401984ad0fa607241aa918f10e245ac80b4a63801a1aac14b8f49095a1f4c1aa86bf16be12944b385490b42168c33187810e4622ac438890314be))) (q (q (ReplayFast.packedGroup 6 0x29ac2a482d901420114006813100663d448698175018225dc4b58cd894d7028400c81fb05c227de0508045001a04c40198f5102ea25ec4bb89f712d6466a533c06d177127de2f7896100de192c06f867d011e13aa1abc019001a27dc1ab8a67227e22b41c087b91cb23d443164a67803227dc1ab80a103f62fea4fbc01901421aec34086bd0a22143489f801f0b860dfc4f8c2a919d90d5e006801906ae44fc02d88ad0a1e14447a890450bb61a3434a888f0b76151489c4357801a04cc050801906fe0d5c2a48aeb12ee3afc2f28e350a490d5e00c837f014201140068133006601bc067897715d5032614c8b3b06ae1dd200cc0a1001a006435f80490aaa1834064414b928238a2064c14b01920bfe5d982fe90971eb469740c982960284064800d00320d2c37c81330aaa012435f85190bce38a433d89d91d7e0992306c6a90bcf00cc5cc40c98296003401980a10032155402486bf019214642f38e2912f232144ec86a9019e0b6413a414b801a212c0e680a10032155428c860d0bce2e240a588fd8c7e07ba425c0a100de003401980190aaa012428c8e291562276440880cf025e27dc67a45e7801a14645338d750b5a179c30585ba8fe318842dd460d80de00bc0248253026617244b481cd005e054c0aa812f02663db22d1c7b710d9033e129813310210066064800d227e016c2888697003200cc06786a90b4625a44e58a5f09d614d429f83bb024a41d42d086630ce621cc452883b11f9168e37886bd1a5e15661298f54877707240a981551a1a04bc1a483990ee90b5635480330a7e3b4a067c00d0192006402d850f227e033c2a480871a7107fe5d98f46810f15240068a67021a04940e480870e460bdc2cf40cf801a0324019801900b6144434b86950d1a44fc53386bd01420734067810d021e04e4697813306961ee40ac8eb90805033e0e6806f0d7a34bc099834b0f7205644b4896f1bba255420187f0810f20ec33284b30bfa08c44c889f08033032402d85110d8e1b4c34b868d0a1e44fc53386bd001a07fc12987b90066006437886a9141e26543458515173a292427584030a6a14fc6ff8d3902660484093815302ae07141a4834f110a1fe45cf884b05a90066064913f00b6144434b81ff0f7200640438139019e1524121c2d90ab104e6391860c819f04e4050806f019244fc02d85110d8e1a5c0ff87b9001a00cc04382030266094c53386bd080620ec524864b019e032c3188c128273028403780c9227e016c288869703fe1ee4006850f0032021c25a8a670d7a456c2018a4912aa0f5c1668fbd2031021e533808722b50066064913f00b61444287869703fe00343dc86c70da61a543468a670d7a0284086915b0272100c41d84b5024a04a45248a4300de25544ce83d7059a0ac480c80190a6a089439c826110d2223c1a486ab0fbd08960958f4a819300341dd86a91292032206bc3e306921cf2064c5a307761bc412180a1008a00340988f511056049483a8795186e3d940bc817506ee089406b80d901921d543ab8af516421aec35e88a10b820b8c89487bf169221043824225801a1bc4050882b024a41d43ca8033026229ac03c82248f2b1aa449482b50f2929ae0228c371eca17240ba868314d603443aa4225801a028441581250d5200cc0228131044a0ad43ca8f650b9205d406990b314d91e563548033026225a45088795233508960198045026224a47b285c902ea034c53682251bd524a601989691396466c27581c50a6a0302415c1c908fa20ac8cd45a384860eec35485a300da313c1eb82b10d2a003449489498d7e3812494c00d01423d442888017125211f40ed81251ba924a6019897b12ee17bc4b584eb19b224a22d1c24307761aa42d1868304a60f5c03c8c4f05621a5434d800d1c0a3d4428880211892428c67a45a38142090c88783bb001a00cc02281310b92173c32589691396257c4bd90bf0d52003401980a1088a33642758f510a6a11f42d185a1018218ac188867312921c121ddc243001a04c40508db90a9229dc1dd8a7b00da3abc71a82b107960f8c1a58d1b1d1225a472a4e89986e3be413286850d021edc3aa86b31cbf1e047004d1b8142155406c8bfb8142011400681311ea2346c72a43bb97660eea53dc549014236e40068033008a04c42e485cf12d2257c85f919b038a29ea53bc24305b209d412182d9077615240508db9001a00cc02281310b92173c4b4895f217e45d2121c00d006602840378bfb039a090c3b0c6a90a7e0af47c04243814201bc72f876104851df62e48e88829735e40a54761801a00cc0988760848700345fd8e5f039a0284037800d00660114098919b0efa25a44b785c90bde19f453b84eb048608fc8204e5f814215540068bfb039a01bc01980450262466c7a8894512d225bc7b285c912aa05d412980d31c6a0f8c04b82b51c6e0ac428880250d2e273c367477d8142003472f8f510ef92fee050800d17f63bc429f8f2907ae12d4850452da0ee077c29650a18d5200cc09884eb13aa06cc28a8a152336055c2e081c5069245342204ef197f60284037800d006604c477887618a322ac43b0507788861904296c52d0a9940660198099038a110c21e8869111e0d243d8904697f702842aa806f001a00cc02281311ea20f5c77886a90a7e13ac5fd89cb13aa12d47b289590a2a) (ReplayFast.packedGroup 6 0xeba061c565018515be00f8e5e87631b24379814f07623a7a23cc37f026e3d945758e2c8763053c26d86c90de606940d1819908f2419c35783b088f304dc1bf8479003e015c15490e715d511e60a784db0d921bcc609881f0d4216741d8c6b5075f38ac61e877886771bcc0d281a303321acc19d86c90f7e0ec435091a11cbe1efc36484db0a320ebc00690170a4639bc7159065108208a476b882509a212bc55143b183320cec8d08e5f0f7e1b240d187e309b614641d7800d0a4638ac42082291fce230c83a43af80ee2ad432a9074867706940d18199075e175469683651922429c3d68ec90a320cec1d886cd0d860ecc0a08cf508f2148c0a18cbf1b0a34ec3b1840b1afe360c47288808763429c19d85191922175435986f31e2e2ad408483611c560ecc0a08228875f1acc37989f109b61b2c3e086a1075e0ec413387c304da304c2f588c90ade1dfa4f8c04b0a322dbc79191c08f83385435986f309b61b2c35087c30f82159436587b90baa003480789f10bd6195c6bd8f631a1127c636585131dd2007c4f84d09914e20ec68c8d090cae233a807c5d50de6403c41d8f631a12232474f5221808a38a40b091c10a9e419290fc0330c95487602b900aa437153c0434fa18d7a22b41708fa0a4331b1414c521780c601a4082521582664852683ce091a0d48561549110a427012c8f652118e6a1cdc44c86b2a41f04c48df4c2d87ae30b2906cb5f1f0507fe71a81fea417162c2bc8018a413165c2c28018a36f07e445584b105c22fd45e991b7060e0a04180497192e21cba46bc1c500721bc443986a90656284450d89b90846235c20f8253064a2c82903c39b1921481615e8ff4a40716642c380a0a403162c2bc80a0a3ff165c2c280a0a3fb10cc2148ec8a3f721944684bdd86920d541a78bdca3f318b45074cfd804233f28fbc86910e2181a8fac6b30c523ab437a873084ef47c473b8276a3e738b47048104a03b2284453901ca3e3175c02586c1238247a46ec51ef8a2e02828f6c02f02622042735c6f31cd532de7048cb69b3700bc0988355039a366c73151eb8d82012c2eb8385238239dc4044d1d90e2350468e885f113147a628b91e78a9e02828f2c34d1cc5478e43791e18d4e1f728efc69f00553e2645391111f1209da8bac34f22e9256e37f895aa067150c2af86fd2065477682a89bea3b712c40e484d3166d265612986c10f7226528eccb1f07963ff28ebc7b11e7147561a18d791de1470e01991c2a3a716642c3800ca3a312cc0fc821909a62b821f3c39907cd473e09b838502f947367d48112a39706fc10e51c98d96159428651c78796444473451c588ea11c416e83cb1ccd470e35584e8a3831b042eb84faa37f00cc00a511780da445a8ded0a91f1e2ae28ddc37706fe0d7218ec86910de21c47158549063946e61298137218d46de18384d6a36b15fc2cb8faca3673d642e351b184a600cc35587b709d2272c4ea8ef91f3146be1bf862e9a7311cc1bb8d38a35b1aac3ee49e78a6a279a8d5c68d0d1e1dda65ac1c7005e32d277fc7ad1dfd04fe4b388ad0eae38d45d9813e81fb34b403a8039153a250c02980fd03ee2f9a51bc2dd146d46a6022910aa34f39a4616519d8f6e460e1a7916ca2eb1edc7a3916d826609928b4c68d0d223fe28b3ce090561457669683591d9130c616e80790dfe30c28adc4ad03923a02830cec91cf635e41bb88390ba21b04830515580663e5c2724e9583e63a54103513f899209322f6c34902260d9219dc33b0bd93f062fc8fc109c9432e152802aa1670bc413850398d4e40e2852c3e110cd42860428532a0ef1a8c3ed507589be17a426d504585ba03a2820c06f205f00bc067501984ae0b6a7f2c37f16453ef6360804b070e13ec73b88069f03191444a4f798f6222b44014f6d8d761af45eb4f55896a127a7a5c5c30ba2304a6a5cd4b14b53d067a08a3c9d47076c7514f49838a07247514791895e1e4275cc7b71d713d1e1e583cd205d3ca64d386d702a93bc63648fe69dcb095c7a44ed38d7636c43654eb99646346c19c4e6585c2039272fc5c30baa174c52d4d7583f601140ba4d3991423bb268dc3cb1859328e2568ca29193231446485ea96971a9c7bc8ee7169534366fd8dff087d0a561c287b9101106ae2528f9e835306a414a81aa990b08cc11c80bc97f717445fd49c78696271a503c349140d304e365851297f71afc71484f51733153c8604b89906a2472590c6bf08c92ac672f875694f71bc47324a778d9e29b602b851294d71afc7148ee50eb518b612981371295143e2aa8e291dca1d5a1dec6bd0f72100a1b0c4db05060a1429143578f7e4292114c6f31f59089672c83810f7218b209cce691a2103263c08756810f0d5c00680330032032409c913f00b6143c28885db0d1a1a5434b86d30d8e0d841de8019115a051c00680a105c2043404381cd044a07e425682291efa26ec4c34225825204ac112830106c60b247f2826082730324050801903f60114006813100660b847a8882b13ee05d4092813912ee3bcc25788ab12d626fc239919b07fe055a064ca6b00b6143c2ed80c9077b45b40064289838239a435590a28193016c28886c70da61a5c346850f003244fc4568357028e0284170915b11a620ec1de812902560324180828910aa327a535c0a106ae299c00c82e103f6)) (q (ReplayFast.packedGroup 6 0x18f444c43af8cbe32aa1c7c031204d0b5e41e88571ad20c3462e426da1fa225a125c38f02861b240cc82d7119204dc12585ed008a09b423c83af1d6111e61368199071e0b5c464814306fe0f92136c24b02860b5c3df838f11921b240d281a303321e643ce826d06ee0dfc23c82fb0ed21d7c14c800d0d6e1a8429184da88f3127411d83f084db06642f68045071e0b5c464813704da0ebe2b285d30a3205e47918bb484db1e6412582d702861efc36481a50346003429184db0dc5092e0a182d70f7e0e3c46486c9034a068c0cc88b7118a0dfc13690fd1762225c00684db1dd2015c28f8825102a33ac1d78ce911ee23d4671824b19cd0ebe3ce87670eba09c435086b7053109b61c782d7119206640a188c506fe04dc0d18aeb12f617bc13687990eca1d9c0068e670a46383a136c143118a0e3c16b88c903320dfc09b8aeb12f61bfc73a897703f6011436481a5075e11e41d5882504ce09b43bc8e5f14b612ee28c8bb488f3094c5ed8f4700de00c440843af828623141d7838f05ae23240cc837f026e2bac37f8ef3137e07ec46188a1047a087411c86130c4a06f415982dd0ee611dc2d2854d1e8d0b5e1c78143075e068c0cc86a71c2e0b5c8158d791d6e07ec31a8875097611e445b8817107a227c2578c1f047635a225dc7990f3a35fa23cc6ff0d923eb43bb854f0aca0b742e98f4509750b5e0cc838f1c2e011437f81430d920ebc0d2813705ae0f941bf81fb15d625ec4bb89611d7e3ae403784791f5a1ddc2a7904488f306640d28143071e0ebc16b83e506fe385c09b8aeb12ee26743db9095116d0b5e3cc879b107a215c23c8b011d0e0b5c2b285d31a092c061bb879b0f6e04dc70b8aeb224625da23cc79b107a385c37f8479118623143b3837f03f60acc5808be288f31e6c3db86ff0d922d2441687c91b063a1c3bf84791e25360e2b285690bd135fe6bc8eb7073e45726bdcd791d91354641a883d0ce633e21c7cd510aca153c0a1838f075e066428c83e502c215ec2c489d91336387c01c81d70c5535461c781431d0d1f0e434892e871f06641e58143071e46ec3e18897018604dc1d78d7b0b863ba45758d5112f535ee6a8897b235216c26a8c1d90bde387c01c81250b79225e09b85d3009605e44bd89771cea3afc19c8681230d1f0e1c78e688f23145c5d8800c871f0f2c0a181a50346066437f87c30b86174c72f8ee9003e010402e81fb0f2235e41f78d51071e136c37f81430d920ebc0d281a30aca00342ce86b91fc6096c44b82ae97ff21d480f8bfe871f1bfc3648c910d6e1ac41c78c3d055e0c444f8c5650ef11e46364813706fe0eac0b989771de63afc4df8b230f7e2f543c88eec8f870f2c1d781990bda1f0c4f8837f235233b44bd86811cea461c2b249f18a9e07ec02286ff0796159428c816113b227844cc89651dde05d40bb800f06ee2ce40748c910692114443a841b056a0af427f47c3801a145c0cc85ed03f61bfc1e581430d920ebc0d281a31fc621cc3e1837f235233b47798685137e3344842803903ae01e4092858d01791f0e37f86c91fc612bc00681fb07de0fb43e184db0a3e392c44b877f0ef2230c3ce859b043a13445708bc301aa2faa44bc4af10e60b9c61e84d10d6e215c41e88971ad11f0e6bc86ff0d923f8c257800d0f860b9c26885230f3216747d684df1546230c2f447c38d9200343bc86e90a4517b637f81430d92068c0cc8e2d176200343bc86e90a4616c20a1c3af034a068c0cc85d50bda27c43e1814309b61b2c2b28d7b1cd2342464883b304ce01747c887ad0dfe1b8c1f787790cae36426bdc5ed07c627c2684c8390f6217fc7a09038828706642f689f10f86175436087631cea292468481990bda27c40a187c30ec6278477785d51c2a01dc0bb81f307c607ec08e8e2d020d050e3e187631cea29244f08eef0d8217540a18bb11af638540bb81fb07c535ee2ea8d099d220e1c1f14c158a321592543d01f182927c62f68d2d033217541d788c913e2145c0a1856500961b0449989d91cea34ec5248a871cf527c62f688c90f6220e469681990baa0ebc2ff89ed13d617bc4ce8d3b1c3e3d748309095024a14d433985650f361692464cd2d0f5a0d9476445ed833217541d781370f720e146bd800d0a2e27c44648d83067217b46bf8835107619cc3cd8d091f91360e4d289a70bde3aec70f817702f204940f98041008a402a6bfc1991af6003428b8385026e175487e80451dd523262ea88390bfe27a47b28ef9119135ee4f88564919304dc3dc8385119134ee4ce8ebf069217b408986a710721ec469888750fad232646483389a13066470a85d5026e1ee4684833919da269c02b8ebb1d2a3b02684c3cb079a32fe0ec84c9156b221422048c9826e05e402290fc8f8317541c39142875f06640d1833b075e1f043e1c5170a3215940a147c19c56175441c85ff13d227b479a8ddd0bde3b4c3b18565001a08a428f88a11eba384c29a8387070a0e5a3b1c04b23810ebe19d86f303320ebc2e9804b1c5614643b189e913d63cd44ce84fb176a19dc3409017107a1f54682831c8ec7012c2e986c90bf617fc3318835107a3f8c45b854f176a2ec43bb8cf913c20b740fd89651dde03a400781748187145c06143af875e0ec62b28e86875f06940d180c309b61bcc1d887af0b3a1b2435086b5029e) (ReplayFast.packedGroup 6 0xc4c64e88fb1905164e4558ddf05c20b0c71a88611166265c3598a2b15fa0c5c2c9873494570b0c71a8ddf0616233439a499785260a3c42b883d16620c2464f4861858638d432888d110c2187c42d82ad06161ccc39b90e10d6522ce08688ab058638d46ef8a2b021e19bc3d388cd132e1cdc4599211060e217c1564a2b821a0b0c6ef85c703fe0c1c18588b30a921cdc21780c0932f0b0c6ef8293051e23345b58857107a36a40488c5e919b15e42c580870aaa14646be48b3915612bc05188b30ca623340ff8549018206fc10c8236919b043c0468237170d22ce45584af014638d48db8bf50cde034c6aa85790e6e48446a4885f012207fa430c86521b1205632d88d08f1b197c32e850a84730a3c143824b0fc635e41a183750ee907c61618e351bbe12bc11c8bed03e206f40df82b083e312bc6ef82c304722fb43c6879703e21d1211cc29305220a3c14381fb047230f418488ab1622358406988d31a9a13bc32d88d10c4615d211cc1f918f603440958b1083e3377c0f8878d05ce08e418c478d895e22ac6b088d30cbe234410e886510c21d9e2b68d1e83e312bc26981cb1702377c71a81f903e22fb410c860b03d91d1637f827f051e0a4414982e712491bae02290688db30a4c148828f057a196637f89248c9f216c44d86498c16233a2c1c1e50cba32a4159417f856a0af40bf457f83b644fa2adc35f0e7906960d282988a4f1aa476544ef80b6352a209c05d0da614421e4c52f0a620aca1d7c4b503b60932181c55921850bf6019834f0f6e21bc823429f9bc62882110c2e1221d0856264892e83fb07ec73241a3856a0af41eb81679c120aaa0afc82514ed03c60d98e1e815704c48f889e11dde26845b78e4c814f2fcc05380dd162a02ac6af86530c6619d40b481671dbe32e45c284ef037e057c2c5857f1a8e354c04780bd00ea035410c80f082bf06fc5c2865301ba2c546a0800d0af216146a38d65011e0c0c36c80bd00ea007c0f28215092212340c38d6d1902355c3a28f4b0b961e3445981fd145502ae11380aa814f2fcc11c8b15155608f4119819902d2057c0b38d5f170a32e420984ef0442029c6a0800d0be219746ab85ad0bd21424150802a814f08cc5c2824b162a1bac14f8d65014e023c6a385771aa61d1c14d8c80814f2c5414f8d650496068c11e8aab05fa15dc05385490a46354c01587830e8e017402b893119022d0c24842fd849608f42d28b61190a19740a7807b0ae90a7e1198b850b1a351c0478079190908866af8aab1ad23dd42fb85f31a82355c2c686590b5a17a46a38505011e375a078c48d1901037607780a51a82474c7ba8d5f01ba2fcc03383c9035e17c40c38d5681d7029400691d31abe04740798bf301bb0884055cedf170902968e980ef1eea357c55580690b06029408e80eb01562fcc7218221170a0f240ae81af1e5d02ae05285831aa6163c6a3852723a6357c32480ef1aca03ac64087470ab6265c51884a5023a0ebc32740a581de163c078830f00d2474c7ba8d5f1556037409680a5015602bc5c2822117e60f240d7813d030600aa06ec0dd047e2e12078cd471aca3114389873681bb160c6a980f1190203743b38bf281e300342c78d47024a0254622812b23a603bc7ba86eb00d2354c6b2829b053e13bc65c8257078630f414c87430aaa1b4c1348d6d0a2614fc40a8853092903be2c4859b001903ae8e98d5f1556047407880ef01d62fcc11082fd17091db62a7859b1c56155404347679aa6320406a8239162916662c7800c89df0d240e28d2307fe1102209cb85188a32e42098b9e875f03cc05086650b32357a0b8c771102e33c4407881310ca307c6ab84ef0b9a05c41bf83af17e513be4668d530ee2155446184ef03f232a45f944ef919a354c2aa804910ca307c3b8881309de205c678880f1aae22841e58aab0ece0434092859b00de0954640876d0d42339c0b88bbb0331339e7bf80de89df354c6ab8d4109de1432466c771102e33c4432865b11a21dcc640846717e606fc10c82390ecf2c543b8881719e22194673876708ce034c64088cd1aa51d9e432877119ce2c544078813183e355c45083cb106a2aac5f981bf0cbe087446885cd19d2354c27780d5190211cc3b68767137e26ec35081b314be1a8c48086630b4a14d42714ce9821233a411e8d5e99d335042f88d5699cf205c60f8d5714ee338c5f985d30401338e6788d5703e6119c0b88c8102b6065c0128f9f119b196c46887728ee3219460f8d57119e233432d865f1aa62fcc3b88b1501a6338a3b8c865119e19446af86650ee1338e2e88ee88ee32194467865b1aa6197c5f988cd183e355c08e81fb01ba32043b88c5d8ba2173260fc657119e2052594cb2916222c4c4778b1496532ca447d88f316592ca659288f116512cae59588fb165d2f8e17080e51e0a1d5a5edc15b20152c0636585cc8ed307e40fb80528ebf02ec2c78fdc8dc71b047a59091128213f220ac0310d5613a42f78a3b133627ac4ea89590f623d2c41c84148c4b1b0c3578bd68bf31f3476445ed823a47ca20bcbb123e510562f687d50fb6043420a8417012d17b641c87b10bf2414c81c86630a6a38ac2d2449d8a2e00c470f8e4f214d0a9601b8d2d0686013c8658eb680bf38b417982e71af240946968c3d1afe0d6401e82a50eea00ac02f834288f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc0698d4e847b188c2a642238f0623d4589823d0802076c11191fb11a234844318d1a8447197c3288bef0446356a200c8731aca216c322889a847b23d46208b831baa245c8fd823d0802348248bc65f0ca2196c5f7824d03f2402a47ac4b1095e218446ec23d0cbe1944126423da3f6234442d844282cf22ac0148783047a059c1848307060a0c2c6d28b2f18b6359c04888610181059e11e88ab00521e0c47a88dd02ce0304430891705c2327418a8c82922f01d46fc85191cde363c18a8d4291bb22ac014878306220c346b388cd895e0afa0b3c8dd00521e0c45588f511ee0b8470482ab119a2bbc38a8095057a059a466c8ab00521e0c048808f18b62d3c18a91ff119a315c25788f3085e318247bcc2901222bf247ac11f062e0b8464e416796662bf456e82e1085e059a46ec23d115600a43c18c8b1b4a0b8418a8311062e47fc7048d49189a2c746cf82ab095e23cc0468dab085e2e82466c0a301222c5a459cf810fd1218625884af03b508f611e82dd05c2218408f8e091cde37e2430c029047a0b8408f82dd1c1237e44558783014215ec2c8c5191b1d08f645580290f0608f464e83150b22320c64d88f911e6327c6508293051e378211ec8ab00521e0c184830706162cbc6b384b110c248042bc8db5047a034c60e486191560c1c01487830616359c257853511660c1c3c1830b1ace3714479830910c122ce45580290f060c2c1838d671b8a23cc6e68c8f0a6a153c3ab8a1f14261d643f448618f0637342d3851711661aa485b914c90272334900422798de31c457888ef044e31d421a8b508f4f23bc6b647978a9228c23b7c76f11c62394588476f964a239c58945939ec2164c6b188e31ab9164e46f88dd1ab508e63db89168197032c63d88f518f9032e47c88f7192d00a601482e71c6a08e409c82c30f2e28ac06582af004a37cc3a28ddf051e09fc1d985930cbe195c46181f10cbb0eb40cb45939c6a0ab443288cf0d921de42a78565009212de01880e1231a257a1d9c12b098a0c6211cc3b3058638d401482e7055a032c43282af0106009c0128df30f2e377c18d84b70b26196c3b7857d119e392c8e887e30e5208e443881fb043a2ba22c9c2e7055a2194149828f0ef21b2436588cf0cae215473785191e9620ec6c041f1851e09fc0f844b7858638d401482e7055a032c43282af010612bc3a287971bbe1cdc39a92110d1a182c32286370ef204242d483130256072c0fc8219166d0ece1618e3500520b9c15680cb10ca1d143cb8ddf021a043c18c84c507661cd4908868d0cde28c43bc43b3858638d401482e70e8a377c0878797021a0c64262828f050e151412581cd229e0ecc39986b310e20dd41aa8b66876700a43a28ddf0a8a043c16182e70f2e043418c84c51c6a0ab40658865055e020c18d80270e5222648338f17214e233c3b7866b1cde169a0f8c5d507660e1c0fd8be081970b0c71a802905ce0ab43cb87770a1646ac36486cb0e6a1ccc45384b7019607c225bc0291c6a1e5c17387770d92229c1618293051e09fc5158139109e20dc1d68fa483e3217c320889900ee15f428c8b1a81970b0c71a802905ce1e5c8d587330e6a19043bb86c9114e1b2c28587451bbe043408783190aee131412581cd229e12da014cddf05c222ac2c98861021a00a43d380cb102612bc0f8865d1615204e1618e35116628aa32ec5a71c6a0a3c7b188b31cde265a065c7a70052164c4558ddf05c2204c32e91b7161e032c58581f1098a359c47a8d60961f00a46ef88130cba46dc30a860b10c21e9c0868593058638d425384af049a07642df8a2b8d66310a065c0291bbe204c32e91b70a9e21843d3810d0b2622ac51584c51ace35841268bf511de076c0658d6d0ac600c44478ae58d7e43da515c8130c32182c01488ab1bbe0b84515889910e232841838d6c945738d416187a70d661fa4399481390c21e9c014810d0b2622ac6ef82e1058638d45158a3115ca1ccc409888f095e07c43f48b0a83e31e9c01485931156377c17081f1060e326c47a8c9c83e312bc3d380290b2622ac0f888f51acd2c2e6b58307193d204e149828f109e20dc4094ae585260a3c3598729109e20dc7e74a31821216a2515c0290b2622ac6ef82e1058638d445986b30e6a14a42ba899789b64502459c293051e20f442b88139b96371c64f88fb060e35aa014c2c31c6a377c46988b3061600a432d88d10c22188c432885b0aea0ac4399801f0d661f4452d402991660c2c4698861021a164c1618e351bbe00a4468886510b607fc15887330e6e01bc00f80250d4614d42d380310a2e139c4e589d50bde3cd471484ef14b6011472f9147104a3aac75b402991660c2c18388d30b2638d46ef860b0c2a00a42aa84db0d9e16e43e740298cae197c71a8293051e36bc40b8813145600a4011899694572fac60788fb182100a671a8ddf05260a3c0fd81970052265e42b87ce9167234c430810d0b260b0c71a8df3055a21943d388d10cb6195c2d38e6f14b521862c988ab1bbe0b841618e3510c2234c4598df3055a2194468865b0cae296c2aa8c8d1cf22bd2459c2e1115621844698309060e0c2c594885b11a2197c32d8657116612c4257824d085e0ac400f8a5b0aaa2b942278b0a91672b8458781fb0aaa13ba430c86106120c1c1858b2b162d218664d8afd062e) (q (ReplayFast.packedGroup 6 0x10a42138711167907c60468745011a022c06580a301b603542bc824b09621e740f886c9021e088c1838a5884471dbc58b41f1811a022c06a8565014615dc149828f114e215441d85191b25077e046808b019603542b280490146153c29a879d005209fc257887305ce1d1437f86d900de1ddc34b86bb0d92077c0f881e193c225940f041f18aca153c82b41e181c2092a0efc02f039a027c4a789551e6a3be44da89331cb2051c4eb40ed869245b41af40db8f3a0c242be850a8147023404580cb0f3a00a405183130612049c095850b03f21bfc2c1853f01d9028e046879d011600a4149828f01aa028c2d48077107a215c06d81df1ec2323c47d8dc683bf077c0f881e11ad60c3462f41e183c20c342c941f1856a1c4c0f08da883bf37046b186650989036e147829310ae20f4014886f095e227c16b8da70e263722051c0d501b612bc046808b01961594024854f0f3a00a411182bd03be028c18386ff055e1ddc00f86e30d91077e045808d05260a3c18683050dfe1ddc36488a702ff2154091c83b1ad5036e06d808d01f70afc173831081db303460388e517d1036e04680d50ad2022c065879d005207e433a86130c7218dc10c80db021e2b8c187870f15d1036e16880c081ab0234045879d05260a441478287187a142a065c79d05da2ec4285408b81aa088c06d82dd0116032c0468029051e09fc37f82ad055e38241e58865003e009409181df09621e7407682550b3e0c4c35d86c90d96145c07d88cf02fe197c32b89f30cb9077e091808d01aa022c09580ec8247036c16e80cb011a1bfc1568865055e38240458651119e1e7482740ed8f3a169206ac08d0f3a03b406a84b10446036c16e808b019600a4147827f0dfe0ab41578e090ef2007c01286c9119e197c32b81f1032e0eb4734817f09a603ea076c0db05ba032c04680ec81ab036c16e80cb011a04ac06a80ed8df6219415640d581b60b74065808d00520354320889b0621035607680db05ba032c04680d50f3a0c6206ac22301b6022c065808d0052131443982bd18a22bb406a85ec81db088c06d82dd0116032c0468029003e03b40918319098a21cc15e8c5115da03540838235169a07341254123803e036c16e80cb011a1d7415740ed811a00a4320889b1fb1036e046874500520234065808b01da08f418a8123062221cc15e80db184d048e091879d0256169418881df10e60af461341238246030218ac23d01da032c046802904fe1bfc15683b3062a1b64262842f08021c54388879d191110062008c8087671bfc15687450c861e741d98873057a3d0c6134315847a03b404580cb0802308c1898315048a1692200c08d095e0c463ce83b2847b023417342278fce1a820f3cd791ef903b6046829305220a3c1438c3d01d903ee0fc80c504262ef2076c4b101960234014827f01da308c36c879d0632047c0fc86ff198a2f0c3c6821881db022c046831501da112437f877881db03b418980cb011a232c3328c2515ee043c03f40ed80520c54189808b0196134c07688cb0b4e02343328e6f184a325c36587110ef2326434d8429086a089c07d8f4723f903b62a381e70181022e01480cb047a0c4c046876b0cb61dcc3b282af01da020c0458311025615f40fc821917d21c4c5f74311862208f2045c31301160c46258812a847b02343b5865b0ee61d94065802906322ec43a282ad055e01bc4328083047a10041d9853f062110060fc810f15c60864187871315bd08f6046874500de0c640148535047a0c441d9842903f2043c10c8adf0e222ba2188c3cb011a1d14253802910e60af4269824b005e0734800809e847b00a418783b31e7608f2187c1f9021e0864573423d90e60af462c4223811a1d12065c08d019608f43a240db90b63cea065c223119a0c141868311061e02340148293051e31f45448c7b019623bc63f8c8110b6100406d85a50c8222543f440db8ad2036c467880e8803215c3f3423d847a0afa18bc8cf0d921de211ec223060a0c44187808d00521bfc11e885b113e226c22486410ef201dc2d4423d811a00a44398223119a0c141868311061e0a4c1478f75165208f42b48bb10abe05c4691845d19e2205c42788cf00ee18442a685a8847b1bfc3bc8d530d9203543b88e1684472334182830d06220c3c04680290ca20afc16086ff10e6077c6408b1504461de46a986c901aa233c4328e1684472ec42bc80d1021e351c5f9808f046e2e120efc85b1105059e6968d311d91023604688cd011a0c34188816700521e0c15f88731aca216c44d860b11a102360b380290f0602340ef82230cbe196c11e82e1023e041a11ec23d06260c5457c8bcc847b31f45e18c79062e041c0698af284470234111816683bf02340b38029096204ac0ef8223a3f6234443182ac83bf12c425388d30c32197c328865b049a041c170809111f223cc0ef8bd111662f3a0efc2e108a607ec57d84ef102e15546324091820e2bdc5e580d3191902360b38309060e023425884af11ba023425784b10052059c18483070616088c3c181df012247ec468885b0a7e08f4479852d1a562d942278237180d08f62588d33089e112c60d8d13046e125c6e188f91b91024618583090c2e194432d854d0b490236014816706120c1c18582230f063104589808d01220b945c18d450c8608f4468865f0cb6) (ReplayFast.packedGroup 6 0xe2451089b1063b20ec402427780ea129445380d504ee20dc3d8886f0d4e0c743ea421b90de20dc453878304360e2218ec99d14c21004716878311fd09de0d383cb00ea129445380d511920c741c382770ace48746fc81f305ba11d480687c0863b1eb41e588a70052051c1a38ec9071a0d7c87e887309a2234c3fa8d6c84ef0f2c13b807501aa0e1c8f8804b0bae04c44f08f071dde28840be81f308c206ac1c48bb084ef229c010805702b61b048f882770bae39d45248a990f5a0d1c76483b71985069e03a84a5114e03540d389c113920c7416e8e2d07131af48a5431d938227244df8f071bf21b041c441a780ea129445380d5034e0b746fc86c1084e056c1c391f108e23c1c0f98a21063a041a213c0d5114e129403a81a705ba10045098429020a109c5d88c4f0d523fd20d3c075094a229c06a846f08e6069c1bb8387070207cc2a78bb10ace056c0a3819713b6170c510842f9e0e12ea214c2b500ea129445380d505ba10045098427002e056c6ea83870aae076c354832b1d19109e06a88a7094a01d416e8401133204140808bb103e63834238869b0d3a0aac1bb83870702464c4c182011cd20d240e48873083910066fc86c113b2287c1c4d1f102b6041418ec54f14f62ec2168c1f3105e11ba0efc5d71f79069e2378473070e458c6c540d585a2035403a84a503be069c4538549005246945d985c71c6a0bc407d8a2d0f021e8400d801d007600d401c917f063a20dc3d8887106aa1aac25e431d8f5a21641b186d50eea16c459d42d181aa01d40ef81a70a9242e416c91a51c6a45fc7e940d58df2035210dc21b11fd03560d380d506ee0e1c1c082d11fde0c3e34d91a685db0e041c387ad1fd50b460d382ed11a603541c0838706ee36e40ef88a700520b443d6919306b613445568c83060209ac42c42d1834e077c6dc80d506ee0e1c1c082ed05a21af40a388a70a920c742f7830f0aaa486c81d86ab006637f218ec8a7138229242398a9903e6170c0cb85d100b50c3e4e48ab085a31a8c34686910d66464c1a4909f0b8617342aa82d085db069c06a83810a9238ac1878e010a9e159416886b281ab152406a831d0de638ac17680fb234d0c7606a81df034e229c6dc846f137e268c2a4802911a601e45d985c71c6a02fc18080390502099c90a8cf309a2469a06ac1df034e229c6dc846f138225842a4810d024a07e4072876d063a234c06a91b703fe380410981bf04321a342f085cc863b04340ef81a7114e36e423789c112c204940fc80e50eda153c176830f8de6069c2a481ff1766469c1f78e01242219241c442ed863a07fa0efc4b1024a0c3a0d3c2ed1b72077c0868125096207e40d386f9080222ac06a84db0d9e13bc0658248880307fc0d3831d9c56152403c8bb31c021cdc35186b310d2217c8ec8039124606e47ee41a785da077c09281f9096204840868db90a9207fc5d985c71c6a469c1f783ed0796069c27780d51c56380490886930c16086420040d59156155406a41a783fe0fbc71a91a70b8e2ecc03c831d05da077c09281f9096204842a4821314fe10047f8828104d2069c4a144019c6a35e401486c91c560bcc5eb86250e6e484435a82990c8a476c81243b3806604c42e7431d83be0494014911e862b012402284ee86270f1426842439af2464a0efc2ed1b72077c0fc81fb09de15241218db901f61e047158245915608de28c850e83bf0c4c71586f30d920c3c2a483b303be22847d68569176603043cb8639021219d428c8245046e2f9a0efc30f062a0bb41d98049062638ac2a489c11376258452f831d0a9e03a40ef8f30863b38ac18785490b4a3cdc331831d107a24021d9c3131c561bcc364830f0a92136c2b28fad0b4a228433183150fc620f44dd831d14be2402189c30f05da152401488ab07660b84016801b003a00e420083131766003c06081ff0b8e38d40e283cb060211cc3688267137e1f3c4b6892102b1100601c801709de296c02283150262170c86889be8767152450143ad838a466a18ac6f908e50c4e17080490aaa1be488043119e1203a2176c4a5061e469403a854905da15ac2b3810903fe2ecc2e382f123f602fc01d80350622077e07d81de862322ac01487a105320f1428c8d42861f152425884af04850bb68d2831303e60bb43c080a10a2e22ac03a84a50a920c3c1218b611b1612bc01983110d7e16c2189c4a50a9232cc7d7431192ce07fc1e584731a5226fc33c8fca861f028417686e901021524050830f1e5613ba187c0a100ea12947958a770ae2176490e82170c4e184c6f58ec685db46944558075094a152466e863305da458c46586750ca619342b88bdb0613174c60b42ed8a92337431980a1234a22ac03a84a50052090c5b08d8b0cd612bc17b85bb14ee187c79285d31e590b9e0508e2d1c12485a16bc3cb079a3442168c0490f621b0445388370ba22fe211ec9a71d762baa111c611119d06f610e91cb037a0aca0f8c5fb1e3605d20efc03900f238d470081ff0a4a2ee435183cb23ee2c7a07dce01176607fc35987370182217c322889881b735e476240d59efe0392065c37f026e1edc87d8476814727144f0408d9af20d0c0a38346811712c4125402981160234014879d0196028c06d80d50ad2077c0f88745057e0b9c37f8cc501f6160c1568319061e07e40e3810f15be))) (q (ReplayFast.packedGroup 6 0x4cc77c89bb0b8634e419c45a789fe19942588109005215e488f8d3c89ff050c0f88bb1062a15942a780d509fe14d42cf87bf0d920494392801d0b4700445eb459f8a321aa4437883d1eba272c2f78f3514761e2c27c44ff83b604946d144bd8686090a234c01b08d1106e1bf8cec880b07ec7a3837f16f60d2c77c8ebf135e26f420d846d056a13fa10dc8bf169107c60a180d50de21e0c20281f105c2452c61b8a21036612f410d854f144e3acc07386a9088a13bc4948795189d086e25e81f101aa1014170914b14423c1c7798143062a086c014857709de134c0fd813102e605d472f8f5100ba014470c851f06c515de28c8e2889a704cc18a84ef03f60dfc0b944bd83e2035420282e1229628847798783028600a425e854f0aaa003426d84ef0a3e1c14224830100f209a44a18e5f235112f606a86a9007207c420282e12296289c75980e70aed101610d840500ee134a202c0d5080a1aa401c84bd02b601d425281f1020a0b742bbc90b0989134e06a84050d52129401c81f105da134c50f4405880a07c445580d50aee160e2a7855f14f515de25e815b080a01d425281f101aa041416e914b0abf2884296c1b30a4b1aa422244bd880a12940f884bd0a4a461a262c0390989149606a86a900722764269ca130656131671885bc897b10140f8844d01a9125e7838db0889b1aa4702440582860b2e2d884ee83e3050c35f84ef0b62050c35f84ef01aa1e0c01484050a9e07c402e830108921c1428f8f51059511260fd82e111562f3464e865f205a0872165c0290d7e07c402e8301003e005c202854f028613bc0fd82e1062a19dc06a8449001a00cc098817512f625dc77985ef142e25ac4df84eb233614d416581c51fba04944158c4e88931e0c28f85050e0a32520f8c4050a9e050c35f84ef03f60c5426d86bb0cee397c2888517089207c40978e9a83e319dc0a186bf09de0c540fd84051cbe1aec2a785110a2e00a406a851f0e0a0b840ba897b12c217bc27484e303e2000c29a8663147216921ecc03302620f640ba44498072392409887d9139510160a186bf09de07ec170831501aa1e0c455875717c628845138a1f145204347798eb314262714074800f0596397c6ba42cb82861afc2778677043622ac06a801700420cac0e0872506fe2ae210dc0d50f0622ac437821b095e0b2c61b8a5f08910b2e165821b01aa1a9c455840522960bb453d82dd05c2145c2a784a500ea041400b832b145a285429a89128597086c25780d50f0622ac43786a7056a3fd450b8a650891086e627840505960354226854f0436452c16e82e1094a01d47d98df9020a1c941558e3102b62534734421b81aa21bc3c188ab143e30dc5098a5f0eb214d410d8448889b101416588ab01aa29ec5138a1f1d66284c07380790eb214d405f44058d0203543789095080a28ec15a8a172125101606a886f0f0622ac202883d212a14d44ce821b14c223fa165c0d5005a069c29a886f0f0622ac627821b0596266c5308449907a23fa165c039002e035435381432386145c16586bb0d021afc27787fb1b1204c472f909503f63e9a165cc4f01aa00b401c81a70a6a006c35386f1028600a41768a2112da11246bc8e69059602341a3826719b2030418084a48893094c2d142ed9156452c53d82e123cd086e25888612079069e35389e50eb1050e06a88a7034e129c25884af10c2050c35e88d30de2086c224844d05da1aa441b87b110de334c3ea8a3508ca39a454d444d824a1c92176c2ed0de21af400d86a90382313c12987b902661a2c4d28c3a8893086c0a186bd034e218425784a701aa113422583891442268c4d891d70892006c0e08c4f0f7204cc61d4449834e12c409284af0e49086e0d384b1024a12bc01c87248287069c2588143034e12bc10d82ed10c212c406a812520621bfc3928c4f0f72329c01680c10d52269413bc5352115086e0d384af04363d1c818421b81aa069c25884af10de1a9c09290310e4a2c7c01c41a781aa00a40d38277106e1ec443786a70436112416e8c311cce01e437f889f07960abc15a846106aa125c26a824a892f229c6b687711ad111863eb90431cc5112606a81a704ee086c224838108c207e40a1886f106e00a44269031113e0d546b490eb19bd118606a88a7034e09dc41b87b1043611241bb8387070211840a386a710de11cc1e58e7b06921f5c4ce8a6112022134332824b04ee20dc06a81a7043640c41e580d510de227c6b48ee51ff91186353886f1f5626fa224c0d5034e09dc10d86a710de1ec441b83b79e2a0a7e41b840084370b8410d4277834e229c06a883b053e1eb422483b705c21e0c13b838903f630dc0a38a5f1daa0702224c7ad114e00a41bb838705da464c0a3835b10e613441a381711ad6193c6b443b7853e20ec0d388a701aa00a42008a49149a39d44e291c503f60d6c81884d1076e0ba40c48b011e9610d602486c10853146427d4401914e10a214fc83b034e229c06a8381053e1004214c8070f82170c213c5d1160110067a383811486293475f89c52222471409981f904950a7e3dc8381114e0b8435e829f07110ede43988a719e6193c67841718fd605c46b6435b8f5a0d6c1c6919284ef229c17083891452271423a8f7d070e051a0d3c8a701aa01d40d383cb04ee0e043dc90fd079a1af462782ab05ba) (q (ReplayFast.packedGroup 6 0xb84184854f13ee16742908e0f1396275461b914722960fbc6bf85bf0f9d0c2617081fb014a01bc18a87c70c46187c308861901d2257c4ae896512c246e451489c10eb61a1c86391ed025e0f6c10dc4af1ef9079607a81fb0c320874052806f062a188c014821b115615d42aa82e103ca2a0c5e380e907c20c044af895d05060a148dc91ed1afd086e05280f500de186410e81fb0436153c45f86fb0d920c5417a8e2b0eee0b74074918912bd0be64718bee85eb02940fd821b0212188c308853f0a9a14645fb421b814a188c30882350a7e15347f085d31805085e30f86190bd20c220f2c0f503f6186410e8623014a079427f821b117e15d42aa8216843712bc0148bf504362f9210bc4af00522fac10d8bde83cb07ec30c821d00de0c5430881cd03de29bc59f9213117e25742aa8f7081eb085c2a78bb10ace03d40f286f50f021afc4558e0905ea1d5c3a882dd0d0a0acc1e583ef026e0dfc19c89a51cea461a17ac2171762168c2b341e58d7e22ac0528a7b143e284c1df40f5842e2ec42b386bf009622ac2a782f9042e03d45d885670d7e012c2a786230c3e184430c80a503ca43e48fa41e58dea2ec42b386bf1156153c3e38619014a14d42bc803103ca47ec22d8e0905620acc39682dd0b461d6c33c86850b660bd41a3812f1b6e115a2d9c13706fe0f344fe83388b471afc8c54457814a0bd475b8341039a332a17ac4af00520bd4411881709a21a847ba8aa711de2a920f2c8ab0f8e219c1f084af03ca359c3d38d6081eb2ec42b386bf009622ac2a780a510b600c42d190f710f903ce0528029023a03d407984d503da072c22b45a38c46184429f854d0f06369217cca7b14423c1c2e984fc84370ee426842178c32029401480a10436480c08e859b0b1e12c40fb8217080a08d445582f909aa21fc30342f997ea2fb45f7885b11de2fca10dc21b05f1116e704845a85f3029420285a31e0e029420280a10a2e16c417c8db08b5f0fbc6bf45a3846a1bd405087c7005226fc704845b09fe10ac1e583cd05660b7472281f31f3e008c026859d1afd13fe1bb837f1f19116e37a83e1116110ae45584af0e42402423842358d9208d2202c0a10a2e387c0d98a15077e1b2445f8df4877f1aa429f86f10f06481438d83e10e0238247ff42f98d761afc11ace2b117e08a210dc61f121907c61048bda83ab00cc050851700ea063c53b921d09d2170c0f99013139506fe1bb834303f611b20c8c77508560d1a0c1c89f119216dc7a141719692180477640d58d4e14d44e98f5c814f313c0a140a580f2029c0528c4f01aa050e01c8e310ebe003206ac0d5014a07c48188c4f02861b240b8812503b606420b8c0d5028607c40528abb2062313c0c1803302661b2425881f90cca05c40e2822f021a06462de80c1003a14d417e87bf0b45060e4c3898b1eca06cc29284d282e33b8411540a583e21bfc03c80a702861b2405284a505f238b470b8df5014204140838779037e230c2c6815b017a085c11940a581aa07c40a18029014a05c40c1866f032213441e383b90b761b243e482f71fcd0646052821b01aa02940b881830cde16ec05280d502e2060c335866f024a21cc2578079014e050c0f886c909be187c3e4889b17ae354c58a80d30b820bdc00887ed0b5e2fcc0158ef1043a06420c1c0d5014a05c409280a7028607c436481d503ca093410d83bf046a185426f87c9043a2f5c0a4818300223a6a1dfc1250c16151c10e85a10b4a13bc0cf87990a4508d62dd80a48437184c3f841e580520c4a0eac0d5014a05c443984af03e21bfc0539033028600a40ee81d303aa134411a83bf078e0ee40f2821b0c521f2477885dd0b6610143ba421b8dfe1b2446186611692178c2028d7883cb1b243e3821a83ab03540528171024a21cc25780a703aa354c58a80d304662fca0eac0d5014a05c40e981dd024a12bc05381f10286227c7a1889b1ffa186445f80b90b42075410e806b035a07ec5f68bf511be2fc20eac7bf0d9202342b6834b152e32943f98bd682e321cc257802903f2199426a81c902e2357c5c08bed0c8a29e20b8c1c9005213540b891db0f46194c27f41719d0618e430d8674814b07c437f80a702861b2406a800d02e2199405281e303aa079446591b483cb00a426a81f910e612bc6af8bed1136186410c40a581aa050c0f880a70dfe12bc006802902e213540f281f9007221cc03c86c90ebe02f48e9859b014a2fb43bc889f04260a6c3df876683cb21cc36485470b1616346af8fad117e226a0b8c1f10495029e0f880a7049617b40f88bb108b607ec06a81e510e612bc0a183150aca153c36480290d5214640b8445b81aa079443984af028607c45d883150aca153c36480290bda1aa428c8b9502e3149401985e713960e843408ef90b860b3c06d91d5011a0d0c450845b02e2090a2f6c0d503ca07c42b2835520f6169e51d852d8bde1492053c1e5095e04240f885650ad22ec406a802903f2199426a80a7039208ac296898a814f199443980a70a3234f427fc6370ce907962f684ff0cca07c45d881090aca14642d385c103f2313c0f245ed83e22ec40a184ff03f2313c33284b10212159406a85190b4e17b40f2c039098a38c47ee91d303ca2ff22f6c5650a321aa43df8bb118620c542a786c9172a149401985e70e2e272c1d086811e8e) (ReplayFast.packedGroup 6 0x22ac46884250792046c2a780a11c12362c2588591058a359a2c8c0290dd21634382901482370f1c0f2811b089f1e04162c7831c6a0b34399411b81ea0f240f283c711a21094162811b00ee22ac052844f096219946b391ff1ac1113e704815b09de1efc100811d02020b743ab8a21036610c422d88588863146455f42c591563554258843882371b14368869502b622ac1b480290b5e10c416e8e0d196e382416287830532359c08d84b11cf910c63628695115600a421880ff0b220b3414d87831a6a30742278d668b5f00a4382857b2271164634a88ab14561e0c60e8d671b9a114c4768d151036372a218ccb70f061c1464e43c9884a03d41e388d11156079427787bf00520b842aa83c90862164435086d10602324c6508c8311e623c464d8585193916462aa8703054e15d464944318aaa13742ba8ac6879313bc2aa82e1062a1afc45587170f7e029401483c906021b441d48eed0b8613f44f08f0712ca28848548a7b08620b3422143c98aaa324c1e48574884b0f1c21284ef0aaa0b8418a86bf1156029428c803112f219e453544ff80de00bc067848b93b215da218c06f04a607140ec802f02661df2212c1e501ea0f1c46887bf09161fe421884251c120ac434a911912e112fe71a9166891700a40f2836909ae0f1c2458e351c120b3489c8d8b0af61cca245c84101ea234427788ab00521e0c3828e091b1601dc2c843c783ca13bc3df80f5014a1b241e3821b091612fc31484ff108216bc5d88f2b014116be38b8253062a01bc2db803108b604cc40044ff8e2e12fc31482530f7e1fe41b68431084a00bc099863b0a7e116c4e584ff062a3eea27fd0fd00fe30ca1b4c7bf10860da21e3c6c90f7e03d4052821b078e12c424584bf0c5219bc5eb853f0c762b144798ac0897f1b243df84df17ad122e26e86fd0d41116e84884ee878f03d410d86c90f7e02945eb84dd09be18a429f863b153d07963df80f5014a12bc27881e50d92086c2b683bf857a21cc6228d2315562dd210dc6f30fc638ac26e84df0915079625787bf01ea029445588d10ada349418d834304860d940e684f30c7e2e1a07ac7c713560f1c30f86190c4602940f2821b115603d427786bf077e3ab435984f1095e1844014856d08ae116c42c86c509e604f47978037007a0a641b584be89e722ac25780a5039a07bc5c391fb16e513c601484d1046a12fe42187f888b722ac54b91fb1559115e0ad86d1075242ca202c1cb03310f6e0e68e80877f10141df854f142230dc53d43c783ca086c45581e5078e0292076c0ed06d90f1e311861f0c221864704845b1da210141df878305ba153c5088c370ead0c2630885b8846b00a4875421b8d9222fc10bcbb11be90796052831501ea13bc311861f0c22186401881e5042e0c2429a82350aaa086c3c083c6846b0c2429a80f503ca085c0528031062a13bc311861f0c22186411a8e2b0a9e0f1e87b91f4861303d40f282170dea0294018831509de1f1c311861f0c22186418486c9117e08d471585190212153c27c89d91336139c35186ab0d423ab48fa8abf157a15e47ea4309814a00c427788ab05c2155417a8a6b1c5219e44ec899b09cd0bd628c84ee848b0fbc046421b89de0b84122421789de188c3088619014a00a429f854d042e0b842ba85550f06321c6ca8301050a1c1210bc4ef0a3222fc37d86c9014a00c4037831509de387c4e58f351e4213e427d854f0b861dfc06d82dd04a642a417a41e5814a00c4037831501ea13bc35d86830d7e22fc0f281f9042e086c06d85191c3e272c17ac5c90266066210bc0f509de1afc45f86fb0d7619dc05280310f8e184401482350212085c776839505ea12bc2b684d10a3234742064217897e13ba0f2c21709de1afc45f86fb0d76029403783150f8e079411a854f01d2257c4b08f0713820c2477685c309750c263e3837705ea12bc2b6846c85eb0f8443f886683cb13bc35f88bf0df61aec18a86230c22153410d80db0a3214fc35f86830cfe1aec018806f1c3e272c79085c901d204cc2a784f3001a3eb46cc91b50f0207946cb421b89de1afc45f86fb0cfe1aec3e385c30a3242444e58f35176a3eb43c08ccf10d221cc852421789de1afc45f86fb0cfe1aec05282dd1e161dfc3bb81090f0238ac2c285190a7e35cc6b881e591b6333a07ac61901ea08740f286bb042e228445586fb04360b743bf87770aca0bd4715421b81ea186410e81e5042e22ac34181fb014a01bc18a86230c3e1844014821b0a9e1594074895f12ba46e490983db204a12bc268824b03da072c59b421b8df6228433f86bb0c46184411a8fad0a7e15343c08c0104362fdc66791b511b6301210dc51709e227da10bc1fb014a086c45f821708ad086e341867703f6029403783150f8e188c30f86110c320b8435f83090a9e03a44af895d12c246e48f689c107b634b410d430985c2029401881fb00de0c5401489f70a2e147c2908309078e04dc2d743c7814a252c4ea8e0e861304c47c541e583ca1b3c26d80f503f6186410e87c70c4618440528309114222ac37d85650efe08d47d682dd0a7e15344fb87990b2e1a8460288db11be239c6058c0917d21f9c1e388568613079407a81fb0c320874052830908af188c30888bf0aca08d429f854d18190c2638080a500621b3c26d81fb00de1f1c30f86110052)))) (q (q (ReplayFast.packedGroup 6 0x15ac08e88d109aa072c5c34327879a12bc45580a306fe16cc2ab804b08e20b74170811d03e6041c2a7851909f10c4e051818f010e0f34189813722050c4e05280a3031e021c167829712be0c4c17085551e7d0c4e051818f010e0b3c28c80f5095e22ac0148327014215ac46883131a850c9e07a87bf095e00a41dc42978146063c04384af0052268c78389b1059e0a5c19387bf01ea14647148db1084a0ee603b8f250872134433283b90ae216749018aa4884b38a425788ab005202842b588d1033213546a143b9801a15c40348522864f028c18e429781460c741ab418f8d7a1afc1ab4087911e1acc4558269031e272c0438f35186e0b342278e0d14561d5c2c8921b1c52028207fc2cd01fe1acc447818f1456164400641638016444418a40ff915609a44e58f35059a383435585ef1476266c4f589bb1df2377461b80a3107a0c743ea87db10d20d2414b813d09de14647148163196e38240ad854f176a03fc15487570b86065c4788f66852f028c09b837f157228047d1833882c713bc7148163087109a619380a50b6e0b3430084250772224c43f8869198a09a46f982968c2707ec06542978d56029401880a321de20f42dc87d50b5a28d452d8ddd07023ce2134c0a5006200a4180860304d243bc2b1855d052e144a301c26b0601109605283270d561092300c6ab0062021c27445ed8d6a00f413045b7814a0c9c35582cd1c1a00c427480a501461aac01888ab010e153c27585350c0e1e043ab8a21145226c41dc806f228e43bc18e84ee877314642b34327814a1acc44791390a6a00c40c7808709c9063e44786b3227215ec1dc40878a2e146404340a3814a19ec3db818f0d66028c4478327139616dc018913b09d516de0c78e34864f028c0c787b7064e13c63798e2b07730b345154327986e063c3db80a3111e1acc3408685115638d42278753059a3832051c7b90f6e063c1ab8519064e22ac25787b901ea1a14014832f014602842b588d11a86134411a83b9198e0c8467b40a38d0a0c9c455832f014a00c40c78e35079a12bc3db86b30f7203d433d802900ee13c405184d50b6e15c42cd858f0e621cd443482b5083e3f2c4d945b786fe0f3444b45719c1222ac1e684af02b63e7c3bd820f11a23492051c327079a1a0405144f1864e0f3434080a50396028e08e843906fe461c051842a865f0b842aa8a6a864f0294018818f1c6a12bc3db86b30f721a043648e2b0fc6136c197851700ee08a43bc88a105ba38b418a8571064e072c19d432d85361cca193c7b9062a00c41e687b70d661a0433d825309e20c9c196846f137e26f40d9899913ce139a278c06f0c9620442e789c113b213c22b8c06f079a094c09981cd019e173c4ec89bd09e3254c27c8473081b034c07b432f831e1ee43db87e309b612bc0148519062610320c7c6810d0a02940c784af057a21cc29f8cd11c36145c5088a1b186e26e417683db09e1063e0c787b90d021a1433d8253014a00c429f857109de424428c89cb13aa06cc79a89bb12b2285438d87810f061b242db806f062a026c2e484f90dfe0cb4197854f01a642122dbcbb113f115c6052853f00621ee434086850cf6094c09b85710f060f7c38d82cb232228422b8c0a50a7e1a04342867b0ae21c7c38d88e911de433c4e5899b1e6a3d944f591870b6e180a2f3c06f228d16de3dc85170186134c6f745718b6e28521b4c06f21c9063e3db818f014a14fc15a87b90d021a1433d825306d2002c09b84ef212214644e58f351e4213e427d854f0b8600342b886ff0d9201fc66291270ef21dfc2c680ef11863f1a2b8c0a509de42444e58c371e6a38a48a58e0902b60b7490b85711082148a1b4c0a500620ad41b488ab07be179c70482cb212214644e58f35186e36c453d914b02b6153c16e8e0d02161a3c104820f02350da6018807f00de0c542e489cb1c3e4244061418f814a1edc34086850cf604cc0c783690bcf21a4052853f0f0645346678a110a2e30dc176418f82661edc3dc86810cf6094c0c745b78a7e00c482a4571915629ec8a5854f05ba3834085820f12e10f7e052806f05c20c54802914a86d31ee429f80310cf6094c03f806f062a43220c7c0a50a7e00c415a84eb13aa063c03f806f062a252a0c7c0a5006214fc27589cb186e22ac53d914b05da153c16e82e11c1a3824347921705560da41ef81b10236047421c818f0ae103d631380f48b5f094c1bf8a53226513c643983c919a1119e36486ff05ba119c3bc8777056601dc45f877b150111264d78ddd08630e04200c83b08010c7645383810639109601884e88793146406143c7913602945eb86450c82060c29f81cd14e90b1625788730f7e13c43648f8683cb14fc275411b81ea2344455811b0f7e00a40f282c5095e13c46b68aad10e638d442c86cf078e0f248ff8d6111d635ac40c85d31ab10f2610e81fb17e90f1e6b68d670e6223bc4098d60858b1efc0e0835f089e39a4010802508b20d045dc8841103a397c3828dbc83cb03d446888ab03ca1efc07a84af09e20f3418d8d2483cb046c1bf80f511a222ac3df836903ca164416283c70d421b4436786c5075616bc05085551a050f1e21884da858b00a434a8e350e0a0a1437383ab16910796227836902360dfc07a88d1115634541d58267089216c42e98a1d1b79046e07a81e5078e) (q (ReplayFast.packedGroup 6 0x11d43a981d906da129c33b853f1cb5140e05280a3011e021c2698a2104a61afc17685170645134e09b82531e0e0c5c224c6bf230d0c5e2d8806f008a431a079c08f06fe1bc43c180f312be288418b85b10d7e0bb428b914486471aa45274317814a00bc037804503f60b84074892b0aaa134c067897681e7023c1bf913d0b623bcc047837f026e2baa047c0a304a6029418b808f01da03cc170832d144206cc37886a908b61af443640f3811e03b418b80a5064603cc15a84490d5214fc12580e1806201bc087809b129e254c79081b301c20a5c2734449826602940178323011e03b418b806f04a610964a589d509e1105e90f8a48877315946c640f3877203cc04786ff07960ab416e832301da0c5c052841708b606644e58f212151105e052808f01da1bfc1e582b1004e1efc6dd853f00621a8c191831700de094c09990c88773023c37f83cb055a0b7419180a5062e01bc1298eb32152066409991be8647023c0768317014a0c541c084011492058e2f784f081e70e04525840081db0f341dc408f862e023c4d3816301da021c07940ed81da028c04789a7059e26dc25780a5057a21cc202841e811f03b425780a5062e01bc7598417057a21cc21282e10de21e0c1968a21143e268c4cc8a1302c60c8c20f871d0a9e023c071442581da105c43980a50dae2e7425784250892116a212c2bd083e072c21244f18d52433a258c16301e5105e05280ed0dae0c5c4ab86b31c6a00c40438e2b084a0f86037810f039603da18fc6cb13e103b607689a51f8617bc4e48a4d063e0ee604384f0863f0c5c18f82e106590c7e052843108b50c76024801481db0c7437f83b9063a0c5c0b180f3014a01bc12980ed0062200422d40ed863a0ee4364831702c603cc05180ed014a04cc125831f1396116a18fc1f9014a043c25881331e4226ec85480e105ba153c3bc877f001a03bc2c688a108e214fc18f8afe87730c5c18e816301e60e0488881330496229c05284b103f211c44df89c103662584070854f001a0cee28b8e1e81e71bcc079431d810e0c5c17088ab0de20cb418e84ef0a320cba18eca211362028c18e4323862e0b8445580a3014a021c378832d1442287c4d88323063b1af418e432380de13bc18a832f0a2e40bc006431786460e2418b808706460e240ad8416862f056c0518253014a1aa423380a10a2e47cc70f89cb0d520c5a191c0a304a6029419d83230d52119c05085171c3e272c08583178de2293c59086bd09dd042e05286a908ce056c7168e090872042c70b8ec10dfe04140e583e1041e03bc18b850a864702940438bb1064610e40e5810a867702941dc81c70217056c08580871c562ec47358e2d1c2e3b048a4850a82173824258815b014a1aa423380a10a2e387c4e589d5186e264419d8105021604340f98665045912863788b2088cf028c129854f1762159c45586f10f061afc52043b982b6028c1298201023a382421c81011762159c35f80870d520cec37889d0810f38d404343898afa163c050433b85ba38b4196d14b07121afc27743278146029425782bd059e3f6c1ed43239c56152a0c2c0f30126021c71680871762028428b815b21fa38ac3bc850b17521aec36588a107023d2c4c040f3814a01bc04980871c56094c079838109de061419182cd21ea28aa191c381014a01bc71580a304a60f341678265069a38cc3f183c9218e119c4af90a906750616049838109de021c7158029000a04cc18f8329030a12bc1918e330fc60f24233832709a208d47928a92864f1acc5488a9715121fd4196432390e213bc0518312830b021c71582cd145600141c084ef01460c4c355831f000a47dc29a84eb0bde28ec29540f3812603cc099818484d309a412543138d5620f47ce90ee852f145c2a7800c84d3029425881f921523e3c23641b9840a19820c2c19903f2029408784b10052066c0ce812d09ae2c0c0c28ae0831f00140438e2b01460f3419182cd14561aac0c78837053e41243ed418f8d5613bc625852a81e702940378093010e38ac051825306720f3416b82cd05ba28ac2f290c70332257c8544093810e38ac05180a5026e0dfc19c90fd079a0b5c0378045059a0b7451585e52372257c854824a810f028c079818f09de04dc1bf808712f6269419c82cb055201142b7910a810f021c33b80f3031e13bc04980a50bde25846c482cd0596383c706806f03f603fe90d80e8810f03cc0c784ef06fe024c043826901fe12844e5418f812603cc04380a304a6029435f826901fe272c4ea802f02660d3c77c8265059a0f2c25f83151f31024e043818f06fe03cc07a81b90146024c1678198812703cc043818f06fe13bc438834d079a12bc05289a51df217bc4d791e5083a024c877418f879a2c8c77c8ebf135e26f48f28fbf0e4103ce04383810d7a20dc8eb8cd314861c1c07f40878146063c04383cd052e26fc189838111a61c8417080f31fda16c2079c3cd0e420b8470488ab095e11c40f982dd0772056c3088627020203cc0854313852e26fc052818f010e03d41ab8313037226944d38e750dae0c9c212c199063704cc28141b9879a12bc45580a5005213540e581b911a2182c30d831b03da2dca0dcc3cd095e029401484d5039634940dc8b8687730f3425788ab014a00a4390847105ba0b840f98e0902b60acc08581010372) (ReplayFast.packedGroup 6 0x540a380a5005e1aac085853509d6272c6ee829f02470ddc6e9410b810e042c715811b0c0d042e08d8087112621fc08188a701e2042c41b884d04f2109c6df410b919e185408d808710fe21a4078810b0205046e0788103014a12bc4388355039a048c0bf811b197105fe01484d109aa068208dc4af114e046c65d4123814a07340788871095e040c41b88a7046a048c6b48d6b0237216c08d412387860dd4146884e823712bc45388990c1619144678b86820703c400a8147014a00bc6bc808d068613bc1e58103023612bc43881cd231d046e00a907881e300540a38087014a00a43d6835b038212bc0e684d101e203d41ab808d0ada0d0c1f681231156046c0f784f3170e178c32d865f16fa065c2aa815a82371acc305888d0235048e0e686b320ce086c538860b03dd03c600a8147014a021c3d6802f01e20d1c1bb812311a6429c70b80490d82174428c8b8b09f5048e00a81470f5a229c014835b038213442578087155a21640bf86dd024503c64538029002a0d6c0a381c109a202940e684af07da03c447e8b8681e300541f783ed00520d6c0a381c109a202940e684af010e234c46790a70c16195c0f785d116fd022633f86851009021e0438a150366029401780a50d520792043c015010e1eb40528089028e070415e80f1136606160d984f08113029429f86a9011200bc0988185095e073415e88730e3e1a1c176856f21fa145c20f8a511c3d0bb60378045013e431c4a94185814a14fc35480890dfe005404387ad005e0d7c734912b03820d040fd802506ee0bf415982dd030a1a1c38d871f11b223c48ee8474830b01140378131005e1092078c147039a27d2044c0a50112145c0c280f1142906160c280a48113029404481858a7e0612044c089014a00bc00a8a11142a30dc17686830d7a1afc04685b1026201bc02285ce830b06143c186f10d521c6a0c2c089002a021c3d680a500520af41af81c1068200940a3837718720b7413383010b621afc8ac914a8113005405283cb1cd212bc0e682bd10e6107c4da8a170d524812043c015014a1a9c04483cb010e39a41aa82bd1cc640a4902408781120f2c04387b10f5e005436481850686090c734831d90de029401484af057a227c11a83bf188a097c16d4185830a0222047c53f22a9022600a80870f62023409886890d02029401780891c2e01bc18a85c91396023a044c3df059638240258089064e284479a8c3705da145c6d84089802a029415e8c3905ba452c5108a1f0b9e284c0448758810f21bc35380870a2e20f418e43278de2424a18ecf9d23850bf615a86ff056106161e580151cd2029415e8d9a810f20f404383cb002a39a443786a7014a0d540c24087810e28ec84a418fa2ee201a04ac3870d8227744be91d6810f02540988087014a00bc00a9095146a28f47b28ddd0dae1f048b88d7906920d041bb893b15d6159482e4095810e21bc3538015028e023441b80950fae28d46ee829f06ee0d1c3e687c50217213441b88a70b7e182c31e88cf1b9d028e0e38154812b00540468837028e021c43786a7069239ec1bb83b6810f285c4e486a7014a00bc00a86f10eb2424c1768089010d023e353802f03c9021e2f786830d7a1afc0468d890262192a00ac0a5011e0054085802f02660d3c04386f1031e1d6484980950fee0bf451080870216005404780a3230617941bf845d06590bf60478087002a063c3ac80a50de2424c04a810b069e04cc0178ee2831f023c043810b069e028c50a8fb923c5021e0438014821700540438015011e029443786f10f0614fc66787590a2e28440068c370a9e00543c1808f0d4e22ac3ab82e108cd005604780150d4e028c12980a5006214fc17e810b026e0dfc269804b0a06145c00683691761042e00a808f014a00c443780a30216145c70f89cb1bba10c418984ee8217005404780a50a7e0bf4085800d0a9e1594024859e830b0af423040f394761f72049c7790a161aec36488a1070217444c04015802a024c00590fd01e644442a540f3811e1aac00a8bb10142024c00089a50bde37f2049c0150de6061477c89af1cd643f4047807f23c900563798253014a01bc079803101260c741938185134e0054194818e864f10c418a431d811e1bcc07986ab014a00c4154801f1492290c2f78ebf030a012436585651bfa1442049c0a500de094c09b8093008a1cfa079c4b11f8629342188e2b011e1b24079856509de08a412a81fb1142032a079c4b1134e0294037825301e600c418e40f3934a17bc047800521dd03b62e991a8811f028c047813706fe03cc19380ed06723afc4de852b0ae2174c6764571811e0c9c076813706fe03cc05183391d7e26f42958f890a9738b45d4452b9c561bcc3658565210a07ec2d8432781e6023c1bf80a30a560c9c2a586cb0aca388c0228571239214442e1801f223515c604780f3026e028c1bf80a50a96388c02285708a9714ac05280f3011e0dfc09b80a30096152c2b8c5170a05152e079808f014a152c2b7cbb10141152e017806f0b5d14ae047813701460dfc05280f304a6134c02585190a07094c0188e1f13963be42e4833900de43f2269c5651c460034037804500621aa429f85171296275427340f3811e0dfc05288ab010e1bc43c180f309a6257c4df8a151442140c2d8806f008a07ec1708d3f1c8a))) (q (q (ReplayFast.packedGroup 6 0x22c04381990052005404580ab097a229c04380f1119220dc07580dc81e303d400a8e6881d700a400a808b015612f404388d301d603c42b488cb033a003441d86651ec63572014c08b010e00a40ce84d7033103d6045808700522ddc0458087033203d400a808b015612f445380a503962e1c41d86651ad6358442686390f5a1c9a07ac015011602ac25e88d301e215a432f90b1010e022c078865f0c3603ac0528199039607e483740f1802a022c05584bd010e34b44678f570bf103ae00a808b015612f43058222815700540438d3106ca08d425780ab106e229c43880eb109a35a442d847881d720dc06ec84d1ad5031615e82db018902ae00a808b068603d40438d31095e08d41b28d2d015622ac06e815b0272234432b865f032d037604584ef015622ac00a80871a6235e42b684af014a01bc18a82e10aaa0b4c88040ab802a021c698808b1af215b427784af06ca21c41a480a50062092c0e5918e8117021c00a80f1011602ac06e90fd00fe03ac1a483651cc626bc79a91f11af21b2418e854a81d70294055808b01ba01fc87e84af002a021c01480eb1af2409436484d10206152c438889f188a0efc12d82da820700a400a808701d634b46bc808b01ba2ec408186b70d620b9c7c94103802a021c05584af01ba022c5d880eb1a5a35e43ba8029204a134408186c901ea0f1c16241038d9238ac8d087e30452397c4128aa281d7022c06e856f0a2e03c4453883b03bd037604580f101ba47c473a8a490f81037645580ab095e022c0438015005203d481284d101ba0d94438813911a2195c32f860b11322fcc08180eb19c504e643884791ad9040e055887100520054043902509a203d4257860b113235b440b883d1ad1037600a8d7901e21afc0438d2d17263b241e580dd001a145c0818497137d040e45580ab011610ac2ab811c81bb00546bc80871a5a1dd401480ab204a134407a80f10d7e22ac257854f102a2ab42e98dd91ab23c1c413881d144235ac53d883d049102ae04580f1002a021c6968635038235e40818e7723e1022e078804b002a021c696808b0c6a07043d78d79106e229c2eb86c103be0a5c5fc408b8156022c37f82dd03f6021c0528029095e04e426a81cb0426043c59b8ae116c6474c07781ed17da2fbc32288ef01b904e605580870495022e05580870496029403780f1009607ec055808b114e1b2445081651c5608a42a780e91e42261c0148015010e409409c84d1095e072c109810f05f208b20b2c029002a021c04588a7204a04e426884af015607ec439824b0306084c5f941398156022c45380151af203c402580872376059c1e58268811702ac052806f01e2012c0438139015607ec4af89b10f8225844e08015010e34b46bc808b1ef902ae0fd80a500de03c40258015010e34b445582e10aaa03a405589611af227047be84af0c6903c600a80871a5a00a407880f51af240942d881fb02ca22ac17081910796059c1a384af09a20e7c1808bc322ae320a0c8c5b102ca0b8445581fb008a03c4052806f002a35e40438d2d0c6a12bc8808f7d0a9e26fc00681b31c1d059600a80f11af2021c0528565001a12744ea89910c6a092c0e58665171d04e669f824a81e316c41c380f1114e02940188087002a01140fd82e1015646f42a7800d0f82292452685ef138a391423a84771a62076425383cb088210f40b28dfc81e3021c00a80a50aca003424e8f95080102ae0fd8045014a01bc1c38087002a0b84074895f12c226c44e081031c8a02563d68634810f021c04a81390acd0256043854f014a02540e680f1005e04e45d886bf1f0625a479a9150810f029404a81cd01e200bc09c80a10a2e021c05586bf1b62336c4ec418f8832107c1a488690ff102ae09c85b101e1021e09c809501e2021c00a80a500fe43f40558d9b214d02ae0c78087027202ac078418f8272021c2a5413981e204e404381fb008a029404a81cd026200bc4b98153070e25a47b289df06ad04e60788045014a01bc04a81cd026200bc438835502371aac0ac89690a2a172451f86890fb902560788087002a00a404a8e3517723f4c09c801f004a01140fd826706020704355811b172a05fe60986cb0b86144428b83d8823700540438bb9004a070471a8fd3012a04e4133802906021aac07881fb172a1592085c56720b9040e1c388a71c2502560788131010e00547348bb91fa6007c012804503f607041a386971af2229c41b8387012a144c2e1818e81e3021c00a8029028e03c408188a7106e046c08588d302fe1e8410d8e351cd22ee41668cc503220d1c73d808505021a443e687c5109e346469b844b08be35ac610843309ae081480a82798a8a18a210dc015043505fe085811b010e00540bf821b873a064600a80291c6a3f4c180813882ff05fc08d8015028e021c71a8e69059a0d1c348873282ff040c085811b01e220dc4538015028e021c052802f10d21af43d886ab0faa28d451d8ddd0bde201471a8e69059a13ac1bb8535068e1a4439a410b823603c408188370f6200540a38087014a00bc3798e2b02160d240bf8869086e10b435590470fb614d451a87351bba1a44522829e82ff042c1a480871c561bcc08d80f1020620dc3d88015028e029401786ab0fb628d451d8ddd0bde0a7c27583770a6a1cdc39886910321042e08d810301e2) (ReplayFast.packedGroup 6 0x12f402f86bd20fe22b407a854f015603c451089b1101a1ebc31a40f1802a3e8484086910c6902ae35e88ad0a9e159c2178a210c6a3f4c704869b0de228dc3ad408b807a34c40a38dd280bf00f46988147024600f469884bd01ea1594360854f1762012402f84fd1cea29240a38e910381017e01e80f50aca022c83f403d81ea00f41cc80ab0aca017c2e185d11af21b246f3405f81ea02ac2b28519007a0e64648805f01b700c435583a0815700f40b38e4d015600f41cc8c9100be059c0a38d2f07c640ac34887af1cf60d2441c86bd1c6a01bc0cc810f0396036c01886ab0e461f6c81a80f68157170c01e8d2f20561a5c62e403d80be00c407a803d01e20b840558167002a1c8c2a78e3503c203e44ae8f3e83c338d43d68c9106ca38bc44087f905860b24424819b167503e64ce899b0d5601f427587b1107214d43ea88690e6103c602f803d002a03d42a78565010e012428c81e109ed02ae00a805f01ea1a8c01880ab0aca305404383a08157059c359805f00621abc348868d0d4600f400a872301ea153c0a382e100fa1ec445686bd1072029402d85630aba144c2e185db2146200c1f683ef149218a446a8961110e19b408c89311612132c42940a5809243da03ec4ef062a2b9201ec05f01ea153c2b38bb10d7e00f435186930062146430e85c30ba2088c07c403d814a01f401e40a582ce38d203ec0f50ace153c34f87ad1af202ac07a80f10acd00f607a8bb10ace1afc00a805f02ce153c0a3807d09be062428c819b0062377c797803d014a1aac30e85d104470d0c0b68242814b0d94440919680fb029407a856b0ac2059c00a8723028e01f43988881110e18a411183ed068d088e07a85670a9e02ac1a1407d81ea15ac2b08167028e151431483ed00fa0824764816b0385029607a85670a9e051c3e683ef048a2324055834680bf059c07a81470a92017c2b0856b130601d4252869d0d26137c76383e7014a21ec8b741df80b20bec138418989be426a02fc18902ce38ac07a8565033615240a387450b8e380417986910d261acc357835900be077c3ba418982ce152401c814700f20bfc5d985c7002a02fc7f8872300b238043498dd682cf059c1a181690485059e0c4816704271ec436086a90a3220e42e890372071077e07a854f015714642e880aa82cf062407a810902ce1eb41ad8c9106ca232428c85d107322ed47838a2103be15bc2b4824b03f212b41f687450432406a0efc0f50a9e051c4568fa10ad6260c1f78831157d062681d816781ea153c0b384ef0ace15943788fd119221cec1cc8fa1144e3acc79f416781ea059c1cc8d2f2056324434d8cc10092153c3d886c1107217447fb903882cf0af407a81890de23f4428c8c9102ce0d0a0c4c53f0d5204242b781df0495059e70f89cb1e6a17445da40f5801a145c07a83770686059c0c482131c3e272c79a86c1028e174411184fb009210e2109c0f50732059c10983650f5a005400686b311021fe4424819b0a45084e07a83770686059c10981888447387c4e58f3500621b042e8820f09f60704004821b857a072c72b42138062083e36085d11d223e5487741df809203820c4c0f5073200540ef879b02ce0e341a1824b0e8a1bfc81884ad099e062434c87791c5a07e453f81930ba22a8a0c4c0f5028e06246eb41df807203d41a181670732003428b88ad00f2077c4c18e290aaa0cbc4f086f112ca2ecc2a480e7017d077e03c8399068622b41ce802323020646349869d0aaa0b84197850f15161bc43c08b430307152439a4167a076016c07a838d06860e641bb81671e961bfc006849d1396377400a879b0d96148426d8bd90ef2228440388390c1e3c5a0b3c00d006203d41a1839906ee1af4456810311920fb40c185b502cd060e00680f506ee0d0c01886bd073222b408188c906ca1eb402d85170d2a1a3c37785130b86376c70f8e6919a2272c4348ddd213a1fe20b3c00d01ea0ddc1a180310d7a0e644568103119200541c6839d0a2e059c354853f1c3e39a415e86f1139606cc66889bb142a21a438d83ef0f02060c46a8c3f01ea0e641a188ad001a147c290805b09b600541bb8147010a14cc015858b007a24c459d84a7061a3a820c1c00d0a2e387c4ea8959057a14fc30586170cd215342d2810d080a02720b3c37700621af445681030a3e148400a8b071c5d040e3d888390d5642346fe40f5801a145c64880f509de20e408185c30bfe324435589ed0bde37f4018903a8207173434b8169232503d6648800d0a2e03d4081808d04860d741e58349027206640b28031071e072c87789d51372382487f8e35002a12b4391841d083221a415a8733055e1a4c35782a50a4505964c184df00ea0c240ad8983094a06ac26e84df041e438476341398d7e0124714855513b2278487b899b12ca000c01680311eba01e429a902b05c2039c07480bd03f2075a081c6bf19221aac0a385d10f6220e481b87db06921dd473d869f01e201242aa8bf9115a0f8a07acc910d56003428b814701d61b042e887b1107240dc3ed83490eea1a7c07880491e3903c664888390ba234144c140eb8d921bfc74380151fc5037637f8bd90efe00547ac40db90721ec443888a5080612cc332900281570ddc1a186c120b613d2045c015010f170c2e886c9116e036a014c7cd145d0056043808b226e)) (q (ReplayFast.packedGroup 6 0x21d435385a70fbd02d637981828053005401e802909de1afc2aa80b5016e38d45d98e2f0066029205bc02909de00f405b80c59336149205bc029091613ba05ac02900be00f40e680b5057a01bc17a8e56816b00f4017802909de155435f80151c6a1c8c17a8e290152276444091a3092900a601e81b9016a031403c8029071a0e7400a803d028e136c02d802b006a00ec49e8299016e06c426640b7802a00a41c6839d018a136c03c814700b600ac01a803b016a24f414c87ab016e0434063867301e5031e01e8029071a06c205ac0c500f200a41c6839d06ee22b4170801500be00f40a3854f0372136c02d814f005600d40638301168602d425681f908ea27044e48fa11c6a08141aa8218818f059c34a86c7124902de01e81b901a600540638673018a049403c8029073a22b4170814709b6016c0a78563005600d401d80b506022cec57e87a919fe02dc15540b58ce6049426687ab16a602d42d440d3802a031c33980c5024a01e4014838d073a22b40a38ded0de2034c26d805b005600d401d893d053213343d580f396a602d42d240d385c200542aa832f15ea145c8268300818f00a41bb88ad05c2017c01e84ad03f2031a062c02906ee22b4170805f007a031425681f9021e031e23a89c3131e328a062c029002a031406980f300be00f44568029073a031406981b5047607bc1f682e9037206dc2e68695018e2d8a11dc2e1002a19c43228643126208d46418ca11916102c47b87ab0e464064631423586160c020dac0d3018a00f402f8029036a08d40f7860b0c22235211ac61b0c4e23520dac01501e719cc5a940d380520e7400a84cd060200f402f81cd115a0b84069824116b9034e014839d002a133418082e1002a245448d803d00be07341208b5916b617cc1748b56818b0054014839d1fe222b4170803d037208fc339810d007a017c0e68b5d16b20ba45ab85cd0be217cc346869516aa2d6c2c7859b12120b543984029915a017c01e8147036a03cc0e68235049209fc141826b005204b409180c5175a2dc40c38247167e114c5c34029828e00f402f88ad036a03cc11a8249050209fc01484cf047500a601480c5836a051c01e805f115a03cc11a824904d60a0413e828504fe06e42e680150ce6017c01e8147030e0904069872305b60af40628bbf08a630ba069c24512623cf416d8853110100a60da8147007a017c45680f3046a092413581cd005200545b88add0ce6048c0dc8bad0bc2176c0c38b3f01a6117c5d58b790aba0a6c1f68629169e0af43918545146109260e6801506022d0c7f88287051e0c1c185823b048a2d3c5c382bd080e38d4717837516d1091612286710c8a24c2122c1ef229e0fb4511423b839a12b408781e915a508d601e805f01e607340da814700522354305861b0cbe194432d865703de065c02c805b06023fc42aa830715aa043c12640f3828e00a401e80f311aa197c32b819700b606e62aa825a81e7051c014805f007a06e41aa80f31c6a2ecc10c42338aaa029210cc6ab115a1af400a87b10e46152419b873510d21a343ee8123211e28d2079c03d00be0d5445686bd0de221d435380f3203e2b320dcc1b505c2005402f81470f5a0d1c3ba83cb05360a9c1a482050de206e411986730432288449587810fde1fd408c42338de222b435e82e1095a07e46fb8d29137a266420e8711083108664b681550079081600a8e2e837300f402f81c9038a051c3d6834707da06d414d877500520b8400a86f10ce6049401986a90182375429a85430a8e13ac4e58c371f4224ac2a785550f0206e431485db032e08ec3f78f3c837317840dc41b5915a1af4170801500be00f40a3823503e606d41028233151e08640e685c70de219cc3548245079609243ba834901e622b435e80150fde1fd4650811908221e0469440f38f6221d434580f284931eb419e835518c509161a3869b1df508ce67f8244843308d401e805f036a22b4170823316b906d645682e10392086430d8627036a23545ae421983920864305865f03d62d7211ac8ad0d7a0b8400a805f007a051c11a81c9095a07e45e08bd3166a29f45e1891503d2243c48c8bcf0b8e2f445e687fd0de221d4385868b0f5a27047be423580be00f40a3823507960d1c73d869b0f5a0ab412b81a106e908d611a88ad0d7a0b8400a82670f021ea43d5875714423c1c4d882490092415a124c8ad0d7a051c02d81970b8617840cf8f5b04921eb467f877519260d8c2838270846b22b417081470aaa016c0cb85e1046a0922133c0150ce622b4170803d028e096c02d81970bc2176c1248cff07da0fbc6498bd318d2053c2ae84530c52320c123863b0b51096e35e80490ba213f44ec8f07133628847538444849322b463b8245868e1f3446a423599fe31a45e980d315fa114c1238c828453043c65a40e5821a039407181f900de0492111c0331d0907863d889d91cea267452487db10120d2484b416785d21732091c5c318b903e685a824c81ef002c0a840f5838a071c264811d22c903c601781530bf607140e386630992047473640ab9bf60b6419b408b907217fc4f685ef2385017e01e81470b82070201ec0f5007a34c425e80ab00be17442b3405f807a39a407a854f007a41fc69884bd00be03c451089b101160ddc35e88ad11921ec441c88048157022c1bb803d1a62) (ReplayFast.packedGroup 6 0x45e03a8dd709ba1294763403f8a3200a40998033007e02842a780f789ea18744ec867b0d523afc4e380aa807f00cc014813300ea01dc86084a5145a02f415a81c502a625bc4b685ef136614948ad82cc807b13bc3df883f028e1afc2f185c3007a0c542aa84fd13b200fc02fc99b1cde017c054c0330a4a08fc11d405f807200342ba81270a5201ec16080be807f13bc35f85550b860c5427e89d91336178c014806f205e14647378e1f001a22043d285750a820b0c39b403d8f7e20fc0a384ef007a1afc1248e6f0142153c27a89d91336387c6ef403d89de1efc41f81470d7e092473780a10a9e13d44ec899b1bbe067c292869d130500a6014803f0152091401e824901ee096473780a10a9e017c08b8d7906860a3c143824306ea060434a819f85260a44147827f05ca24920c0c015107e051c35f8b490e1a22842e184f50c3a3c1c33c86a9144233ba0a3c6c9116e2d2208bce6f0142153c12486c10ba218743548dde815300a401f81b1022e056c03a820102020b740c08109033e153c12c824901ee005401e8245028e38b417886bf04ba0d0c12181970b86187435480a9107e0d8c35886c50f3d097635f85d1115a3edc30e8f070cf228843ad41b18302042402f8029049203dc256819f007a06c41e083c506b60d54658419f805200fc124803d00be051c01a805309be067c2dd81c90c7e29ca0c0c259005200fc01e80a1225e3c940c04259805200fc124803d00be051c26d84ef00a600d412c912f04b60d6c0d8425b86aa20e43d888ae84b300a42b342498a2e14640f4407f856a01fc15e84071c1238d4531403f849200fc007803d00be0734122802904b21eb412d825d0d2a1a7471a8e3d03c9097601e805f039a092401f800f0012096c014824504b2330400a825d12d23cd412f80a10a2e387c2728723110214d424a425f8a9e159c5d885191e1d097601e824502a5096e122915f0079096605887890409092601e805f039a091401482b5057a342c71a80151c5e0d548c282058d5643bc6fe81e98ace028201fc03f01ef34bc0149058807f00f4014805f039a00fc1a484bd01ee06e63548e57173647ba07bc03f069200f402f83550f5a464c0a38cbd002a0734122802903be212407b917911021c8c7048e351c5e125414d81b91bf103de00a8e35059238ba01fc03d005200fc27780f70a9e2ec435f81e90a3202a20f4c05f007e13bc01e81cd048a07a428c8e5683d30054391888103723a9207bc03f09de005401e805f039a091401480a103d2092439181b901ed07a602f8343048613bc01e8f2506ea0a2c146852281ef00544ff403f807a017c0e6802902b600fc35e86c11c422ec428b84151cae429a01fc015007a017c0e68245005200fc2b38bb10ba222b40f487231c6a096425680f7039a254c4d9809f084614d443484950f62081212cc7230052159c01e805f039a091408e867304ae254c04f85351461095e2e8842e83d300a42a78bb100be38242b3803d039a09140ad86f103d2080408e810105ba1d6c51080f79e0e25b407b822c83d31bc40e684ad04ae08b4005815112d225bc4b68c3712aa26cc0f442578de227647838951133228840f4c09f08461c3c3a8403f807a017c0e680290142145c72b825700520284290803d00be07340a39063087200fc0f4825d04b22d0212bc03d00be00a400a87230142145c0e682450ba206e412b89531316025c0868e090872458c2d284ad0cc608aa12bcf0712da03dc27d42498052028428b803d00be091e0e68e56848b00cc01e424180ea06aa11fc53509d61aa42a4423b8d66220471a8666845b13f48f484fa83bf1acc83e408d8cb633fa014c029011a212a069c6bd0eaa1d6c3c088a501a506e629a81b881471b340ef408d805202343d78d2e811b02340148d791a5d0236355803d00be0d54014808d00de08b404386bd10721f6c51a8a3d1a5e377436b86970146048c828422d807a017c1aa82058a3220e4457408d811a00a417f408d8052017c01e8147040a1bc411683e31a5e023465e87af0f5a1af443a86a7006611943ee80130db508b602f803d146a08b43d787ad06aa21d48f0422d805234ba10cc7570eaa228435d86bd08f50816014805f007a0f8c4f186ff1eb234bc19f82ad0f5a095c16d828f06e906d604f80970a6a04342d4408789de016c1dc85650a2e1052014c03d00be021c0e681b506aa4614014803d010e00bc0da91c30a2e43bc1dc41efa0da02620dac03d00be021c0e6802f00de00a400a879b036a1bcc8538881092a38bc29a82b50373027c4a981b3036f146427241b580de1d820b3c0150cc619cc25681f9021e15444c4822c81a719cc05bc5a900ee169205ac355172d021e05b80b50052005401e80d30d52059c1dc86c10092111428c80872041059e01e86a900660d6c3d68029002a1e6c28b810909d2272c79a86ff02ce1a340918779030614843074167805200540b38f4b0306136c3658bd683071b0402484fa82cf008c020805b1eda021c27d40f3858e0982069c0b7016a00a402f803d06aa1ec443a86a70fba28ec2f786a700be00f40198213018f37f41dc40b7816a00a400a805f007a152438483550f6220e445785170a320ee205ac029002a017c01e8d79068613bc12186c9116e0d2423d8b49106a211c1ba825f04ae02dc3c980b4816f))))) (q (q (q (ReplayFast.packedGroup 6 0x8444ec84f5030608962a78df484231aa40efc99b1d7e3b0c2744181948608440f84127824e00b488889a50bde06042f78697024600b42788e750d3e260c81d80490851060636081de824f1a5c09181270d3600540c086c10f360c7c16e824b2076067e005802d09e2272c79090a91c45060634b812307021ee4016869f024e0604406869b033e005445082018aca2f620f8c99b03bf13c481d419f805a1aa400580050d2e048c0c8c519106613ea0c0ca490bde39d42788983086a40ea093c3810f72094c01686f1115a1af408bc80d01e7292403fc6a90d1500b600a86b3110200b44d28a4900fe045c0ef812701e622b435e91110f720e0409b880d06660d243fc8697024503ce0798117002a220435987bf19ad049e0ef86b3033d03ce0ef813300fe00b452489a50d66005407988ad0d7a44440c087b9070239641e58127101a222471a84bf02461e9430182d681e7077c08b801511021acc3df87f9069206440ef8133005a269455780f283bf045c016896f002a00a40ef834906ca06de098818b8066055a08bc07f005a292400a8835107e22b435e80c300520e1c2ea880681871ee47e6407f802a22043598db300fe429c093811709de0e0401689a522223b0c07980c30e1214d4379879309ca27544ac8bb3031607c41664117802a22043598db300fe429c093802d134a04dc1bf911106621efc41f83490ff101fe00a88810d6636cc01689a500fe272c79a81170052447436081272222002c28c8e24824f0f34166411780fe272c79a8015022e1efc41f90170d9222dc5ea8f6f221a17a208bc6c1230d01fe00a88810d6636cc03f8031176501fe00a87090a6a06da016c01511021acc093807f1b661c248538535022e030c1ab8565002a1e4c3798db303160b341e683810d96136c5eb87af1766045c4aa85ef1f5a1de4450829d03e244447e18ebf149a26f484281fb00b6048c09e802b101a00b433b84e683e31bcc3c98005026e06c61f0819883171b2c2b989a8822f255415a82cd1766073404e810d022e00bc757809e822f015c2b991f280ff049c03f80290b6201fc014818b0baa0e1c45681fb05c2045c0bdc3cb02f5045e170807f005207ec022812712c217bc00a81ff00de03a490d8517022d062e093835680ff049c03f835703030dfc09b86bd0f7217545058a4b14863aec75f91a9027f343c19c407f824e005444086b3030222b435e87b9070204fc0c5807f101a201409188350d2e335a03fc19f0a9e0e043dc88ad12aa00545218a4d1d7e271419c83331d86003c71a903b210201fc170846f08ee1c8c204840c80ff40ec71a8381002a01fc39184390e62072c838419f802a06461e6908083171af445686b3002a062c1129080831704cc1c087b90d7a22b400a88810d66048c34a86970da6062c1a4834b0ff220d44028a431d7e444490a82d71c1208d4444418b87021ee40c3c033031904fe0c083810f721af445689c9002a2204359813f030e0f340c5880d100a048c41a86970ff20d2419989a70dae05a40998a8483171acc4e48181115a061c1e68e35002a220409f838112aa290c75f8e5922223b0c007818b0e621ccc29a82b5080a027a0c5c0150e45061e71a801511120b343c08e0d0ead060627781278bde005428c81178e4622043598e351c5e1cc45d9853500621392079c0f3002a22043598029026644443df883f0ff20d2413280290f7213bc33d89cb088903ce00a88810d6600a40998ef922221efc41f87f90692099400a87bf107e19ec44086b30ff213bc079896f01eb17bc22240f3805204cc0198cfa81e314b44b740a9802a00bc0148133015203d4079915f01e103ce00a80a901ea00a409991610acd03c619d80a08153289c4db89a7005204cc37882bd069602a41e682cf07b6153c198868108aa11443ad40658712040201ec5dd0f7e170c41f8147007a00740278064815300a415e90ff22b610e2032c4ef0f7e20fc0a386bf0a3202a484889cb13aa266c79a851513d613ec5da800b001203c405084ef0a32056c09e819904363b3c34986b10e82019429140f181e20af412340a98e461efc41f86b311021fe471a88890e6218ec90085bb0a0224d40cc836b099e22ea027c4ef0d7e170c18a855509fa00c428c89d91336116c44084e51c6a14d43918494803b1efc41f8147003a13bc2f180a9009e15d426e818b199102b601c836f01e502a628c8e2913b2266c054404f89de14643df883f028e00340278cc90d320d845a4912911420642027c4ef0a321efc41f81470046013c29186df0b3a2d2489486ef11420cba01fc5290ae900762778519007a1efc41f81470bba178c2e1815b007e0074056813d033233345a49129116a03dc6eb86931d9e12b45bb8a9d00ee2a8207bc15b0a9e09042a18547041218a2056c15b09de146435f85c3006608fc4e58f3509ea153c0c38240803b13bc28c86bf005a007401a80ad047e272c79a84f50a9e02840f885430a8e148c31487010b3900fe0ad84ef0f7e20fc0a386bf005200fc016801d007200d407b854f01420904252852304121ba42ce80b70e021c0c336862881ef04cc28c80f6807f01d427785190f7e20fc0a386bf0052045c0998033007e44bc751854f06963d2427a86e102b1045e0ad87bf107e04f46668b49116a045a029c13d00ea129476384dd00a5) (q (ReplayFast.packedGroup 6 0x170c17b8377125e05dc0fb84c881870054016883f00a60d7c44284590d46092404e89cb1e6a00a4056c4490595027671f819e80a70044056801501ee2214061801109de20fc08b8193013a0c0414782910356014a04ec0c3002213bc04e85c323523bcc4df837f002a045c17081fb0d9e047c23d88a108ee0f2c4bb85df062a03dc5e081bd043a1a3c0418ecf0556410462741938186004427781fb002a20fc08b82e106fe02742e191a91de626fc367811f08f6228423a84a712f627242f7802d0de203dc44282830502064c3c08935035706bc33941938d9e11ec450831509de08643a9854f0cee104c28b8e0f07b2367403c8142823f0044061809d002a20fc07b888509de209408f8283050206bc3398214823f02740618825002a03dc442801109de20fc1d584c3125a24bc17b85850b2e003207bc0c3002203dc08bc56501d503de0168011018613bc04e85c30d520f341bf8015107e1bc407b831503f646a41708f0112f63bcc50b89bf08ee11b445084a7095a102c20386730e321e0479e40f7802202b606182ca8153269c36b8e54813b030c00884ef0d9e005452d870d00ba249a02fc03302b1014e26387ab126900460618015015a017c00880a902b604f40298ecf0d1a1a4c35b86b10e1a0ea41ca8741006e0a64263811f0f560b9415f831880a702b4008805f0152066425683cd0356056c28c80c3002a2f5435f802d0de220fc3df82530d52014c4de80f7212214fc191821b057a072c4ea81b3001225644dc8a1509f2027420c871b021a0c843a1806d022d03de09e815b002a2f5401c8075094a33343868ba30325014e354813d0d7e00544cd90910072260c66684df1ff222e445a80530a6a03dc6e884e6835702b4008805f0152066409e815b0a3200b4061801517aa27644f0899b138a424401c8075094a33343868ba3033e0f34256819386ee045e16884708153030c00a80ad17aa04dc1bf85d3009607e2008c0c3002a02b45ea8011045a1122008c133018600540568bd500be00b407880330a4a2e740548ea9094a005441f87bf110a054c0ab81c506921fe400885bc815b017c01685c3015a045c10890fd1c1208b4224815b0326149428c8b9d176a02a40d5422d805a031606289d88423045c02f85c3015a0ddc1748133009624ec4bd89771cea3afc506822c822f02b400a80c3107e1efc0a3803d06fe24ec7918448815b170c06180ad026e0dfc025811700ee03ac0fccf270891045e02f80a10caa03b62da85e8815b005406180ac80bf030c00a8315022e2784777805f0b86442c056c2e90079017e08b802d13b2266c29280c3002a2f5435f81171e0e28842aa802d0de20b843ad8ba30da21b1441f88a10e5e45a441687550f0227644f08eef1336424405680ed107e066c1ca89250532017c18386691e79045e2bb811683e300bc03785ce83bf13ec14b84fc822f00540618bd50b8612ec5d240df93961492061c0c3022e037c01685d10a4a14644e58f350305030e061802d01be1bfc1c087b903be07c465389a50bde1aa401980c683e300b406f8133022e0e043dc8015005e01bc278853f1396275477c8959066a39648e38229069222142648441087e07147a641df822e030c06f83810f72094c2ea8045235233b44bb8f4700de47b208bc0df018604cc87e9111134a17bc016856f0a2e088a061c3810f72094c01686f1115a1af408b85d10d7a00b437880df0186159c35480330142156428b906a8187170c0ef85cd0d2a1af4456802d01be0e043dc81f1106a030c5248a430bde272475f8fa1194e153c19d8f5083e3170c0ef85cd0d7a22b401680df07021ee40f889a51f8617bc52688050bea088a0f8c6970d1a037c09983810f72005419a8e59140d077e35e88ad03031754093c3810f7220345248a4b1cea077a06fc3810f72037c09388ad0d7a060473a85d5101a292c0efcebb235247c42d84181824e1af406f87b91492438a093c0df026e0e043dc81270d96077c88881811f8629340f885731dd237d42e1916a83e3037c09b9111134e3aec1c08aea83bf04dc129802d09a63d1a0c0c12701be00b42ea8180833f387c3549130830304dc88889a50bde0e043dc8ced00ae38842b985171c5a387c03a84a50209049e06f802d0a32012c360813707021ee44f985031e8d037e06f83810f72094c01686f1115a1af409380f31d39049e35e802d0de21aa42ac90ed2075037e1c080df0d761b04093802d033e13c44e58ef92222066437f8180833f037c360903a830300540cf879b05ba0c7a093c02d002a0f2c7a390fd079a1bfc442836d197e07e408784f10a7e1e6c2b282011396275412a88a11376256423a84a71e3d037e1c087b9005a00540c0812707963d1c87e83cd0dfe01bc65f81f9021e037c3658123040207c4450903e81bf14642e881830092278473a89651492037c231880c83030e043dc801506920db41e68333134a39d40c085190ba213d40c189810a9e2284716827283031ee41a4838106da0f341998fc3149a1b2c091880d11421b2c11a4127824e1b2c0918180824f049c1c087b9005a005428c85d1226a0604404868d0d3220d43fc88850d5208440ef89d8842313ec27a81830012153c4c1821b2259060601683810f72060440688a1042208d600a86ff0401084601683810f72060440688a10a32) (ReplayFast.packedGroup 6 0x3f746278129095a0f3469681e680f71bc4006854f00721afc0fc8575144e01ec75980e71fad018e0618081116e22e445d88a1015a00b402987bf107e3244464882510460e7c81286a90de2042428b8139012214840908063065e01e414d8104812300a408480910ba6148c3728b7505460a6c0118baf151902460148efd05c207ec8e581af168619cc0928bc9179e17cc04841398052145c0af85210271057e01c832f0892174c03a84a51f6627644f080bf03ae266c77785351ea6139a09cd025005200e452d81af003e0792056c0c3010202b47188039189e01e43af40ad8a2e020406188b71176228405683cd02be0b8418a81390d7e38a42aa89d921ee3afc7a7415f869a042428b82cb0d7e44240b241398c2613ba056c081018622dc45d88a1015a057c1e58eb7073e1bc46bc90250a2e090c09c8efc848701e4014851700720cbc28f852122ba06bc16081e583ae1d7a0afc8b7117622e406180811af2409401481090a2e057c77e852105c206bc092802903f634b40eb867303ca09348e5909883cb2284253891908e616944df853503663d720afc8a1117622dc0618081015a1bc428b832f02731294095c02900961afc35584490ba6276481189990a6a3e12056c517007202b403c8bb30272152425280be825307dc20740ad9dfa136c696803900f23a6c5d985c700ba3fc42a480be8103030c45b88b9117622840af8081048602b4170831500de07ec094851704ba136c367814f0d5600c427489cb13aa06cc79089bb0c5a285485486eb1a5a35e47be82591c6a043425386a10e4619cc2d28729126a205c3ba8cab02d60932094c8a1117622dc061815f0102090c05681fb00de0c54170800d0a9e03a44af895d12ca258475981e50366268c5098a291382136c3678fe50eae34b48128d791efa12b425484ab0f0235e4355803104b213ac27486731c6a14d428e851b0d4216a43c786af0d6a04ac0948a331f260a641a48263126e0ae4127425d8aaa0c4212cc6ab0de214fc43a82bd0e3d091e39188870a8a1cc2056c24302be22dc3558031049213a44e58f350159090e040815f018622dc45d88a109de090c122c15b0d7e00a41a683cd0f6e094c09e86ab0062146487789cb1e6a3be44dd8b21066609941bb800b033243dc27d84ad0e96170c23981f3032d090e45b84ef062a22ec17080c3224a07964af8f070aed032e0ec8440810300c40af86ab018622dc45d88a10486094c3db80810196079435f851921de211c4228911149e272c4448f350d6a38a42248ddf08ae42ea040c24304a600c445d85c3010213bc09b82cb062a01bc8d4881112ed02062e1815f04861edc12980310d5622dc35f851921de293c30e89cb1bf638d4166854f0aaa3cd466280810e46112430385dd0a8a42b20f2c7b704a600c435580cb0d7e14648778a4f13963cd471484490e46377c09e845711121a3434886930d5e3f9c7978395006e1ad414c40cb84a600c435584ef14ee296c09b82e1062a01bc0fd801f1296032c4ea81e50551090e061908882bf030c45d805311920f2c6488823104a00b41b28029167222dc450823502be0b8418a806f03f611dc4df89c10366258470780e90a9e143211ac44903fb250484841ad82623a2c22440c3917607f445b802d018606b435f844c845b14d43c080b684333cd422441fd916e030c0d686bf0d5638120d6c0291176030c00881ad116e07f43788e09042226942f7917c83fb22ec06188b701be00a400886ab00221edc12986bf1642283c4b48fc31cfe460c01786f881bf00a400887b704a61a9c59080de835b22dc06188bb11420c540c580290aee00443db86bf13b23c1c75f90411442460c16781f90dde346a0c5c4491e46277a061c4ef0d9e22dc45d88a1018629dc52d82e100a207f410a8d7903160ddc0d68fe6831704c4575897712d6062a10ac13100a60dfc11e85e483fb00840fd8131069238645758ef3137e11dc1e58d7b069e014a061c2cb0b8622ec2778131043625dc4b5897b0bde07ec18a80c3042a145c1ec91c30d5200b2061c6cf116e22ec450854f029e07f42e1821d0432030a10ec4ef02621b3c4b48f650186086e18a8f7a83fb13bc09886cf006629dc52d831503f607f40ab89691eca05cc1bb836683fb005c0fd82e102620d2470c897315d607144bd8ef312c226fc07481fd08ea01bc08684090b79086645d88b705c208542a784ef03f604c401983151142466c0ab81c50692086452d80171c3205cc4bd8ef312c226fc07480e508ea11dc03783f50b79086627781fb02621b3c26d8033062a170c40f882502ea25ec4bb8f650bde258475f80e901ca01bc71e892909d6313c29a8b7b08d21dd210ac4ef02621b3c019850d0a22207c412802102ae0d2449080530ee9084601687b70552460a0fcc2e10aaa1d6a0dec1310d5614647058b9506ee222c0fd8bdc835738c401c8fdc833f055c0c9c34f07362f72097c12f026e31220a3cb5f0635047e355834d0f6e04cc01981c90fba38ec05840f78d1a1d32061c0570ff5025600a802d00a6030c04e8835005217543548249012a00cc657409580a6025204ec35f110a00a422c86a30d1a092404e89cb1e6a47c453685ad0bd6182c2dd80948187014c04a8015005a20fc029835f110a11643518249013a272c7b287ad0052030c45b8bd5028e))) (q (ReplayFast.packedGroup 6 0x206018853f034d01ee3db91f8804f00fc0188011002a231435f807b1c52155405289d913c2266c84880d1002200544628e2913b20c5401f806f0052033c09e89e112ca15540b786b312a2228471a80e3004e04142478081055d041601f82b101030ad42a94027802200541d3801f004e02040cb40e39c6a1acc44782cd089e437c28740d192d61efc01f806f0062004400a9147073640ac1f1834101860d7a03dc03f0062004400a88c500f611242e9823513b23cd44cd896b133227a487786b30f7e00fc00880151c9a38d45598d0b1bbe391c72a87d305920f2c05d811d1a0e008c02a804d0d421b140d240bb9ebe072c2598835031d01ee01f8011002a08340ad807b0b86208440f8c5521fe38240848bb502022764901811d133619948bd9091156e216203dc011002a00fc46388c108d604f40a28149002a083462a90ff19fa04242b09203023a18a433281c71719018e4b2804b00de15d48a380e30a621bdc16e8ffa807f018c0088015118a017c01f858f0afa006202fc57b0b1a006201fc03f0022005402f80630a8e150c46388c100423c446f58a5a807f018c2a4803f00be136c03d8011002a23142a385350176296c2ec85bb1bad02ee00a80190a2e1aa43c186f1002e007c27189d50366145450a871b06560ad46ea83ad0285017e01f807b0022005446280190a2e018c2a487830de2231c45086bf00be02ec2d187528177004400a803f118a018c2a4878324160b740838207090a02ec3328d5a817700542598d2680bf1e0c02f407b8022005446280190a2e018c2a48783118e228427790c100bf01ec287403f8022005446280630a921aa43c186f10a6a22842a7803f00ea02ec35f8a7b1442287c4b68a130eb22d1438d886910e60ad40688029041a056c080848f090610fc221834906da0714099805e81a3004400a88c500c61524450854f007e02ec35f85a314f500fe2a78011002a231403185490d52151c9058535118e23044508315007e13bc0828b9d1a2e0342082c783002a28645138b450eae21cc88740d18d521e0c00a88a11d660414887887311362cb456480d1241e306c242849118e6359469983f9176d04163c180150eae03a450f81f303ea284c5a28873075d018e008801500c6039207ec5a902121692072c5c7091e07fa06bc1c91f050206410881f0d41018e0088015118a018c05d84ef0102035c086812500f207d43c188a10cca03940d481aa81cb21cc25989031e6608ba06bc0810d52018c060843b038a004400a80bb062a13bc46388c1118a005c01c8a5b1cbe04c48cd89290bb225bc7b285ef088e39240ee81d30a2e18a42ae80188103004400a806301760ad404040bb80ea159c2528df909324872040c6a900c613bc0088015118a1e0c46388c10102443c4398ff500f2285450b896d14ca02ec0618039017a075c63981f503c61994439889b0cea3062061c033026239540ab8d7901ad02ee00888a101750206354806309de004400a88c50f06231c4508c4f10e63fd45088a15142e30dc0d9896d14ca1d5c2a782c10032145c28f8e490e0a020405dc1250cca12cc48140818c5616940e28639233619d40eb40638022005446280810f06228411b80630022005446286bf0de222843c180810abe1d4a040c011002a231445088c700f6020435f85830d521afc00a8e05218101ee16e86bf0f061bc400a807a81030b740088015118a1afc3c186f1118e2284031807b8aaa443c53d887300f2288450f8f07142638a428b80190aea14bc15782b50e3a138438c40638072004400a88c500ea2d8425290b9017a12cc74788d6802322ec45c88b5116e030c040803900c6003403d807500222d842528877145a02f425681e31766042c2b08ec71e22137c1608f2f02524094267851901f9004603d8081094a22dc04080c300c600342a788bb1142041405d802909de094c00886bf0d561edc2a486f113a21d6a05dc0c3010200e403d8075117603940fb81d701760ad40af8bb2820b03940f9808100f601d40618039116e22ec16e8967020233f4262802302b61da40eb80bb056a04e2072c8b7010201ec03a80c300c600342a78039116a22ec450810505ba259c37882cb098a151c35f81e50096059415a80bb055607140eb83cb095a03944ec89e11e0e26644e28a2108e21d4459c8711069210720f2c0751306056c26f810104122e420b2c8b71176020445080c300c601ec082896702bf131409cc0c3117622dc040807b059604a445a854700c600343548535027223241f685b5172104e637888750e3e08645084129a2260042082c10b001a153c35f85490de21d6c51081b31e0e0394000823e81cb097c006407b8186018c0068081116e22d445c88bb11420b8403d85350a8600fc26d84ef0a92151c2bd857d0af207ec37886a91e22131403c8dd700ba03941e583cd119235e475b8875113a205c49a84a71efa270450b871f056a0aac183830081cb0034284805d09de07ec170854f0072039405d8b43020a472c6358c6f0be231b2082cbc5179617c45e440e589de07ec18a81d7095a37dc88089bf02d6003c7798b3907e501ee03d80ab062a00342a7809180721c8c0488673015b04942d440918df20b846fb8bb300f2270405f896101c901ee006854f00f613bc76f81fb062a0b8401c8b0501ca04944b089c100f2) (q (ReplayFast.packedGroup 6 0x18c0338029069a1edc8d690f31475019e01180290f6e00c435588691c6a13bc41c87d51476255403285db0b71019602d851303321a341f0406380de00c403387230046011403181090b1e43a4032834d052200fc0404065a0560e5c35e82330a3d018e022803100ce013c43d8887021a1c8c0118e35001a153c2be806500d234b41f1902b04960e5c35e86af017602940a2855d00c6175c4f081de814b153c0528562828b18a42ba86c7031102ee04181d121ad01a6022806f0062008c355834d0522451c0088a3f1aa21f92032c04500de04b4035829312be46e41cb404f8e46008c032800d0afa1cdc5d982c3009e019c05d404f80ce20d4391857d0e6e2ecc1618e350e621abc011839700621aac3f2804f147e0924037812d120901963918e3500d2163c39887370dca2ecc161839700ca02ee08c89351c062d1c0968e4680cb1c8c39b8bb30062145c41a804f8d561f947cd84e8804738d401680230e46220424a8059009e15f42cc4059a41615e47ac8ff2809f38d4359802d009e008c71782b50e46220424a8535006202ec0328247058605140cc81cb021e15444a981b3033606740c181ed15b22b5c0d88acf03862b6c424883f07220a6402c8d0104e21d1c369825715a9070e2fb84e48363220401682ef0532212428084831269060e09e808304160fa476f81c280cb382462a820d02b6019205dc7230d6638d44408495009e00c40168eff030602ec28c81b11c8e48041e58501046e20fa0d8c06f228e278491040bb805a3bfc09b86b3009e00c4129835704d601bc05d41839dfe228400888bd14ae1ee42ea8e150d7a09ac40685e71499008e0168eff0d66013c71a802306ae09ac3dc803100aa03440c188a50d7a20ec14188050b8617541bb813d00b606640cb81cb0cca0f8425981f312aa2634115418380460d5c71a802d0d66013c77f826b006201540378a49149a25548a381b0828b0b241b785ec8273157409c40d19eb20c7a02ac06f04a61e8471580ef2412015409b80bb808a20446f44055833220ec08786650c622c9a011c02d1dfe1acc027851900461ee42e8883b048603440c180551cea02ec71540d18ba243fc5da8bb11cea02ee524828280ab00b477f86b3009e008c28c883b0486174471a818313b2254401881b0809f152401c8bb300f2380407780be80471efc28c802d1dfe1acc71a8105007e38246ef81c91c8e342c62a83cb0592013c2e9844913c23cd44dc89e901760474103822f0202008c026805524321f3a027c011041a0e9c0cc8e73033a087a01fc1050a3238a44ec899b1d7e051406890f1007e20fc0278984828b155435f8145014a014a157c86b1d0d01ee129807a82ff15940bf42a7808a434a0b8c01102e1046e019811a854b035c1dd42a3898200b214fc6a913f50a760088eb4837f06fc1cd40b58d4e02d214bc76317f50a463dc891e851b42fc252428b8d4e3a4a12ec04904b907e635f81f8816300cc058415582aa0662142c6bd1ef10a0e35e8402850301bc69f427f808a111a13eccd91c6109d635e8a0a84e712e402942018d960802135c5b109b6388c165856721fe22b4014838101421af402981030062145c317898284d3014c1b2426786fa0dec0144263a2ea014a130d1af00a50966452901c84871ee48f5423f870e273a11bc6c113e508c68828d2c80d70114633406180d60182117c011094508667f28052811b023400842099c6a32da0fbcebd2375079e1a58cbc83cb0f3468d41d39d5e09d20e4c2bd0fa5069e1b88052834b35e439e419f80221f2a0c7c0111dd90596008847a82bf00445a4414980223b720a2cf4f00a5050e0088ff881ef004407b41238baa048a051c3a301450506008916882731c0c850410b802220b2082ce3500221b240758e2b0a9e2ec41f28777005a0b74082895f1612092a082c1b321e10346018806f0a3248844ec89e11336451c878920681971aac86d408180de0c548158e0f0c5a275201fc1990396043c25985190cca38a4118899113c1009e438811a8023009c26d86cf01021efc42c803f019604140e6802709de04c40178011002a231443980d1062a01bc08592050cfa4832085ca091429041601380810f7e1b3c26d8859007e04140378315019600bc04087bf004e13bc00880150a7e1aa427589d50c5a0f8c2ad4105804e0b2a065c02701960c5416540cb804e0b2c01f8081004e00c42778011002a050409b8253118a01bc09485cf139628444af810506da042c0658c670a9e383c00c410b911e14fc354914c820b02043df80270d9e136c01f8011002a23141ab8e3d24090206008883d020a1edc040802709de00fc00a88c502160c54037813912d2272c51a814300621aac8dc8dfd0fb61f544af921b069221a46338aa901970f5c25a80ca8287009c277803f00220054017819322e104e601f810b00de0c5401384ef020a04dc129812980621722085c011107a009c01f8a770216170c28b80310d563e5c6fe41058102004400a8e4d00220054815802709de004400a8193007e00bc0378315010220f48b8896f0a2a28fc071c4ef026235e436784db1c6a1a8490f868920ed02060088015118a020401f40d18022005446287830de2009c01f810b0a2e333a000c3a71e0e25b427c84f5001600042e18197033e04f2067c1cd1e524672013c519004d) (ReplayFast.packedGroup 6 0x3af41409083100900de01583e3006e34b40318e7b06ee3b243488eff20561ec417f80310d5638d4660806f0052175441c820f20a614d4036872301a21cc435e886920bd01b601580371dfe40ac41c80290baa0f8c69680631cf60ddc3d886ab1c6a330443887d5146a3d946ee8c2b1016092a031c34900c501a671a82c305c60ab2031c02b006e3bfc81587b105fe00c43558e35198201bc01485d51072414c3ed8535146a28ec79085ef09d237f4006854f182a01ac84f87230ce6013c2d44037806e00ac17f9011005100de014813100560bfc01781cd1c6a3304037804507c625a44b78c371eca17bc4aa803706920d540f381a50f5a00941a0904b05660ac41bb82dd056a24e404b809f021a14d4094867d0d0e034c2aa8dfd243500de01b8029026200ac17f81cd1c6a330403780450b2a145451f89691bba00a4015868900d217540318e2b05061c8a031c02b05fe38d466083e30052018c06840698d1219f41ab839b0d9e35e43ed883502bd018e34486830d0e25bc4aa89691bba3d9461b8131005e01bc02285d504fe39740bc82831c0607cc1bb849f0936228416e8f5b0eb61acc206403792d2377479a802b05fe00bc71a8cc100de00a402291730d061a242e984491c560f9449982ae805701a400a8723005a1aac03689cb0bde3cd477c8a3b0a32020401487b700c622241668dfb161a1a4c35a86af010638a47048ddf0412343c0ad82f1097e48041088231005600dc2918299001a130c04689308107005403689cb1df201a479a8519010200a403180ab005a38d473580492362389c08240818ba611243b18bb5202d018e01687b7059e018a036c06d002a00b4034808100c600a4355851921e243bc2e985490b8e2ecc03c8e49000a000c16e80bf054e1292040d0f1015501b601686ab088a01a6016801500da1ec43558081107201a44e58a351bfa1f54018886917660cda034c08100da00b4355808300d200a42ea83870a2e096c41c826b1eca377461582850495020e016806d010220e408486ab002a1c8c44480ab01061a343488e11006218d40918dfd070241cc4e54081805a1aac03687b104d60054391808111120b340558dfb0d1a1a44018806f0e6e14d40418635001a0e042b288ad0d7a13ac4e589d51bba451c40685c30b99020e16680150e4637ec39b8535015600c44448691005a1aac03687b104d613ac4ea85ef12b228ec1148673099224d441a891d0fb62ee47348349004a3b22040c02d00da1ec4040802900c60d341c08186810300b403687b104d607ec0228387010200342a7856505c222b4041806f01d2257c4b08fb9138211dc23a83fb07ea46b2041c00d0a9e00542a48090810301b41c3826b008a0054391802d00660d5409889630ce6020404185490159020e1aa80330d5601bc0e6811b016221a44b782770e6d0206019826b002a1c8c01682b517663abc0e680b1144a06d2036ce3504d60054008820100da296c00f805d01060f2c04082e109de07ec18a8723005a1aac0428889015639a40a080ff171102160168e3504d60054008820100da296c00f805d01060f2c04080330d56008436784ef09b61c8c1aa80851be60c047f88307050e0a3c1ba8b9312c619cc49880fd10d21ca458f8e4a810b00b471a826b002a0044100806d14b6007c02e8083079602041aa803309de04c417081fb062a1c8c15a8bb31d5e03fc0e681590236059c151896f10d2046441a80e281070ac45a182b280db09ac71a80150022080417084ef03f60c5436784db005a170c0368d791c7a020c040803302620f6410d851712f6087490d896122e203a41aa8a6681071b3c13584ef062a170c0368e3509b6392c01685d90bbe07ec00a8723079607fc08880310292020c1668145039a0d5472e40839c6a0ac439b8083010a09e2036c02d1c6a094c3db81372352106c4bd82a903ca01b488a408189b61b3c07b869109de09ac01680a50b86020431a87b70835020601684db0d9e03dc05285c30d5e1ad434880150d561c8c0318d2d204a02043ba8eb702da018c3678eb7005a0054391805d04e20a6c05d416d89b600b400a816d01760b0c150829900a200aa05dc5d921c21f444438736810309ac71a80150022080417084ef03f60ddc1cf80bb010206fa07bc0151c6a42040318e4a814b296c02e826b1c6a0054008820105c213bc0168691028203dc42383770756029431a41458d9e38d426d80631af21a843578d2d002a0f2c1a3814514b6007c02882b305620c146bf41458e46008c2ef881d0bb20514088ce35110e21ec39582b1010604420a2c011023219b43e84081808a26fc04090c4814b029405d81be81ff28ec2f78a351e4209ac71a806f01d2381c90d40bb9c6a0054008820104d61c8c25384ad0ce63cf4498881d0e521cac52d80fd1fe237ca052c2e1008a07ec35589bf1de62bac040c9c112c226fc0d98005001e37f407f406380461aac031826b00d213bc10c837f026e08f2034c34d0f6e20e47d481a680c70054011851900ce00c40318381041d019e5d990ab10d20cda031c519079a008c1a687b704a61aac01890f1007e04144e586bf1df22c848848265048a002c3a490f6809f013c434810d004638d4018806319820724723811d0f6e0d341e581cb084226bc4da8ef912aa454c1324063809e221c43487230046)))) (q (q (ReplayFast.packedGroup 6 0x1ae29f80310d521bc435e806b09d6272c6ee855900523af401b406b8a7e00c435486f10d7a0c0c76c40678a7e00c435486f10d7a0af47e88067021a04740378eff013615644a740678de23f4415e853f006219cc70186a9033208d4033824d038a09ac37886bd00de027c4a780698ab23bfa033c1990baa1bc47e886a900cb07cc02c40638ce6380c35486f10d7a075c092824d033207cc10385d5008a131402c88390f6240e451a8f6508ca004c0ba40598de21af470a817712f63bfc12987b90d1501560eb90d4808f175441c89d91cea34ec5248e91052a0ddc696885c808700c402186a90e3d010e0378045008604c43788047001a145c70f89d512b2026c087824a808f04c4790854f00d6092a021c4d90e3e1a1c2e4403f8f6e014a01dc6a7001500de2ea8e90806b22f43a7402b9dce2472013c8450c09008e28485050031007e1bb83f0801738d401580370016008c16683d70276074c616895b21be00ec013801f062a00fc41e8034807f007c71a802b00460b344ad803b185a00c409d84ef0aaa01f201ac7b70d5600c48a391b9147e257c14084b503b210f4221834910d21f5a00fce350056008c166895b00761aac61680310276074c00580370d7a229441b801f008a451c03d8385149a022200fc02b006e002c71a8023027630b41eb8069059a0ab476d801f004a256c01d80270d7a22943db8035149227242f7802b006e002c71a80230276074c61683d700d20b3415680311db6007c012895b0076009c35e88a5007e20dc3db86ab21be43c43ea84eb1bfa21a429a921b0192181a01ac837006900fe41b87b7146a28fc6ee9147006b200c40285c306ee06640cb884d021e066c24c812d1661009e71a802b00460b344ad803b0d5604ec6168031001600dc0998027006a13bc1a788370db6247201dc6b3111e28ac02f8738806b38d4015802302760b344ad90df185a00c40e983d7006e094c022914723da28fc4ae8281096a00d41fe8349069e223c21f4035805600dc0118e35027630b4166895b004e002c1ab86ab107a2472013c04909fd008e005803704a600ac71a8023026600cc1a58035039a00ec71583e501a2018c024806f07fa07c4013812912a61acc4b483e102a900ee0118035039a00dc1a580330266002c129802b1c6a05644b4896f0a2a1b5c79a8c371bba3be42f78955147e032c359803b04d60d5c03787b90d7a22941de921f04ca0cd42e585c50086011c1e583d1079e099c01f85170a36486c02a84eb0a6a14f429c899300b21d5c3c087870e6a09ec15a824e80b301bc16e80cd200e0ab202ac06f0cf213843ad80cd013100fe27484e50cf21a94356853d0a72264c13d82df0f0e1d4a01dc34b026614642228e291c8100d601b8023069600cc099802b0a92171c0ff8bb300f232b48d986f91b720bbc17183e9007e1e8402780c1017e071400b803500760a6402a81eb034205640228e5f12d2338472e80d91d1101565d98549005646cc01f804f0182008c005803703ba0ed4438811e809f16242cd8018807f00ac0ff83eb17661524011800b006e38d407d873724220494434811f1119008e005802b1c6a008c2a481ff176601e401c83eb1fba02fc0f180ef2421008e01186ab001621c401b834d0f6e00ac71a8031007e01bc02780cb062628ec04384ef00aa255484f85c300c9013e01f806f006200dc011800b228e28fc065403f8062008c0058871006e1edc189826a801700dc0158e35009e00c401f813b04d6391c1e5805900461edc1a68249040a272c79a8ef90102099487f800b04bd0166015804f007e391c1e58e35027600c43918037069607340418059092a14d41a5813302b225a44b78ef90bde390427540598696033a027c0370a922ecc11d83370df21aac4348b1f0e46152470086af0d6a1a345d9833710d208ec35580ab006e0d343db802b0b8e07fc7f482e305de03948d98079007202fc8e981211e7a0a6441a88470fae048c35e8a3500ce377428c8295207500fe01b802b00b200fc1a4804f069a008a027c2cd07ae343201fc059005600fc16683d71bfe37ec21f816b088500fe02c802300da00fc33691d30ce6043c2dc862103da05a4568403f80da016401186ab00de00c439180370056013c07e8535011a0c5401f8e03021e02644a981b323720bd4273408d8e460164015804f01fa14d403680230d5601bc018803707fa066408781ee807f016401186ab006e1edc03780310e4600444988f3d10d220d43eb803f147e451c277406d80b2008c35580370f6e01bc01887230056072c0cc914707fa28fc0088d510fb5016601b806d0696073402c406d8e4600dc0158e35059a0f5c8408dff1bf6256c7178737087e1ad49058373078624d202cc03700de1c8c71a80830122016424a873110520234346869106ee20e40af40598e4600dc015853500b224d4701822900da254a048c083026600c43918835011a38bc24a82b50a6a465404f408d82661edc35580b1010b145451f87da810704cc43488810f6e1aac4ba80b080db25b418d40638056315401b8e2b17522ec412c8a94806f00dc0158edb004a0704624883900521754166895b0d7a1ec471a8cc121be38dc17f806f008a0f8c355828903c21a5c34887c508924204289884d114a0a0c2f580631492195c0988acb243d018e01480451ca2) (q (ReplayFast.packedGroup 6 0xec1d3801d00161aa4019851900d21efc0c785c307423a1a01ec01d000200ec7b440358002007401e803b0146010402486c10ba214640ef8f3513d23d6437f8199188e1e6c01a86c3033635ba020c01d207600f60148133003a000401d8253006600f44e589d513363be428a89eb133e445c2e4804100923d2c1dc8517009e17ec0ab85ff0cca0d3c41a88bd0f3622146ff892c809f007401d81250406076c25a80f8807b00cc00586a900021494063401d800200ec02c801d0332043c01e84ef0a32000401d83e501d616142c4879b0b02199458c403d803a002c01e86c10ba201240fe81de807b007400580010076016c1dc85651e96145c018853f007a09bc41d81990cca3f0200ec001007600a41298133005e019c037801d00220e9c18a81f112a600f4027802904a6019c0378133005e007418a814680cf000401d8059841a056c5d88ec0803b000401480590772007428b88390471016603780290f7200bc09980010076094c36085d1009241040f885c9082e27644a9896909fa0c6c2a7803d04de20ec401880911420ddc027c04f021e071c04b82b512b5013e01d8203096a39ca01ec00100763d6200ec00b000200a402d83b91e96145c29f84f113aa256428a82290636455441a883b0f3619cc0dd4001809e1afc00e815b007600a41298001027a019c02c80750072477c666807700161bc404183a70332021c27a89d91e6a27a40b88665007a1edc7664087803a0922041c05900161bc403b804f0052146435480b280ef007401d8b9880cf000409e804f003a00ec2e185d108d5016601d8001027a007402c846b0b86002c02785192122019c4e580a11e6a2ed202cc00b0126000600e800100ea056c01d820d094a297201fc6a917350006000802f009e1afc01d802904a6002c378803f007a064c3db86a71aee020a01ec03b074e00f201fc03f0a2e013c35f802904a61ee41914001807e016400580870f061bc428b804f0d7e00740ad803b041a153c03b800118aa21bc3538a1503461c62043c03b003a43fa033c01d0076042487f4059807e145c02780290ba220ec4f783bc807f002c378804f0d7e00ec01482530a3200fc84887b913aa0e9c28a808706960c9419083d719c9013e135801d80b2022428b803b0052002c37880670d7e01242aa8e2913b23c1c5098a210132027c1d3809100ee1aa400e80390de21e0c3aa8221065604948e9804f0cca36b204cc0670112145c71481fd0015019e0058059007613bc033903a80b3022428b800b01320314714401d803a016204cc6f10a2e00a427786bd0d5200cc2ac906a8113002c378809b00921afc0448099007200ec00c854f0052027c1d380910a321aa471489d91e0e284c51080a5007b00f402c40a58de2153c3c1875504420cac09285870b1219946c3409f84a61ee42e884fd0a4e276204dc099011240ea04cc03b0032153c04c86bf00160124306409989de022400580990de21af401487b90076094c019807f12de020c1a4834b1bfe313c1eb843f069e221204cc6bd007600642a78ac30051024e01d806681130224005851902964242048c0490052094c17a87b70d4e291a044c089007613bc046c06700150226014803b0032153c04486bf009241044ec895d09fa05bc0148253026600bc03780490c9625bc01d831b0ba20f5c0a98011074e071c7aa4089801600a412984ef0f721af4378803e810f00bc041c0830051018e29a80d2807f1aa4883403b807600fc01c8079010e018c6278e310ebd021e01f8079007600340318c4f098a01ee2be81aa80c7002c0148063007e01ec02980698516312c7bb403f80760664034803f00f6012401480530a9e12da034c063005201ec01d803f009203ac36085d100d239dc0ef406b8d92004410b403f807601ec0318791005243f400a86ff1c5a1e6c5d880928077018c03d803b005200fc0298015010e022487e8e2d00d620e47384089805e014c1a7813304a6012403784ec810f098c07a89a4810704cc0ab40638016018c03d86f101bd018e03d86bf005200fc12985190016018c2aa829e8103170c1bb818e80f700ec014803f00a6094c2778381107201ec35e88ad100a292403ec68b0de2002a015c02b0bc901ee014807d0dfe002c7a3805b09de3d2c0298839070200ec00a807a80fb016c2778f4b0052014c41c8381007600fc00a806b001640ec37f807ba19e272c6ee880711420802035c34f1f52467201dc0290076014a034c053070217447484065869a09ca031c0530076002c01f82530942293c51a84a51eee131202cc83f0052014c4c2404d9a5a2814009c0670d521bc435e804d10721ec41099039146a3d946ee855908ca00a477e80130baa09fc1418062809b019c01c86a90de21af4026805900d20192026c0670d521bc435e8249009a094c3dc8ecb13b20a5c135404d8de21aa4033824900d6129403a80391dfa232464891f10912121c79a8101009a0e2c0d7806500c501b612987b9219a0a52035c0292182153c059856680cb297c5088783114a20ec195887311fe12cc092405980ce1aa4035806d0baa0164701867303ae0494032824c80db1bc435e802904a61ee476589d9052e40ea035c0670d521464031903b00b317540fa805880cf1aa437886bd006201ac15e8fd100d2253c4e58a111c3e3fd4124855100cd) (ReplayFast.packedGroup 6 0x1c1f181a480130044003c0010012001c02585d70d82077c4f08eef00560074009803b157642bc818403b8002004c00e8009000e012c2eb86c103be3c1c5108e751492002c37888ad04ea07e43d88094803b000401d8009000e012c2eb86c103be00741c389e11dde421c125403b80020024003804b0bae1b040ef801d1cea292413a867b0076001400080070096175c36081908077000400480070096175c360804103bd0076000802b0012001c02585d70d82077c4ec8ebf003a00fc3d889e3026e0e1401d403f800200740048e151dfe00040158009000e012c2eb86c103be276475f81370f7200ee61a83388057001c009803b0dfe00ac7168015176215bc3cd877905ce1b0c291403b8002001c11a800a803b00040058009000e012c2eb86c103be0074000800b0de20024003804b0bae1b040ef89cd0d522652015c0010012001c02585d70d82077c4f08eef00260e1c0fd8176802700040048013000e012c2eb86c103be002c00ec0471dfd004e0008009000e012c2eb86c103be27847778b6e800f004c0038e2280270024009801d000e159401a40138002004c1c38007001600242b2800d0a2e175470f89cb1eca00aa00ec00100260e1c003800b001200ec43a801d049500ee0008009000e15942ea8013002a1e6c365825503f60e1c029803b1142037201bc1630015004e00380131c450076000800b0d4e1ec42ea883912fe30aa009c0010026001c00580090aca003435485170baa148401b801d007e214452a824a807f3424005401d800220e43d8800b001204dc1c28b4b003a38c401f834912ee3afc4ce833921ba1f5201bc001000e00242b285d51c2a00dc01fc001001200aa01bc001001200342ea85171eca27a47ac826f10763d7c125403580f2029a015cc2b0495004e0008013029e145c0058007005601bc004853f0062387c4e589d50366451c50a8f5907c6010c137886f119100ae15a82bd12b5004e004800d0aca001e00080090d7a00ac00988ad000e060477e40078002004c456838700161bc435e800903f60b8401a854f001a1754093803b0f62040c01b800701e500ee000817b119100d600081fb008a0e1c0058fa1006a28840078ef30baa05f2009c0010056002c004804900ae01d477e81e90ace1294120803b007a17541c28517002600fc6fc84811f8a38c41b68ab480930004015800b0de21af400480450baa1aa4009803f1d7a3b6412987b900da01fc41d897b1856473c092867303e615fa01fc0011072002c35385d50de21af4004806d009900ae1358001005622b41c3800b0d7a00240fd82e100de00d42a7800d0a2e17540188e1f024e040c4e588c913760f2c23b403580020b840fd80450016073c7d0402b8012023200ec0010f624732004c01d0492000401a8001001200ac0168387007d010679189a080130004015802d003a025415e81cd005e0e1c2ea8945003a00240dc402b8056002c02080490f5a0f541af834106ee00fa024c001070a00fe000801d094a1754019803f04921aa42748e0b139648747b2919880830004005802b003a175402080490492023a024c83510760272020c001070a00743548e0b04d500ae01587ad0016000400e8033007e092435484e91396275479a851523e2466c1528057039a00f610381948077129490e848d1bf100ae000834b0152044a00ec001008a175400e8517007600ac0fd802d0d520f6201dc001003a145c01ac5d5011500ae000801d0a2e01142ea8131001600ac0bc897b0bde088a015c00100160e143d68001070a0ddc00e8517004b000409880330d5213a41f189d5022a0d0200ec0010baa04c400e8025070e085457589771dde2674526800b00561ec405a8275206100ae000801d004a0e1c0988aeb12f6002c77989bf12ee25ac73a85ef042a07ec00a804500661aa48cd815709d607141a48535005639a44428c4f1b4100ae0008387002a035c20483ff024a19cc23885a1115a24ca012c001003a01142ea8131001600943d888390d4e00d401583d500760ddc0bc89771eca3bbc4ce89e9149a1f6c84a87d50bfa3a441a48dff1be2394c33186c10d7a10fc05780b90aca168201dc01d0016009401a86a700560f5441c87b1006600a41a4830f068100ae0008839070a00aa01ac6a710721ec41aa803300510096000800b003a01142ea813100661aa401a803b0f5a0d7c1ea8cf50682006c012837702f225144bd81c50bde13ac29a8cd48077000402285d50262094c1c287b902f225ec90f91170d7a01f201ac001001600743548033008a1754098882b024a00d44f183e3007605e44a2897b12ee07142f7896b09d6055c29a83450c5500ee000801d006600d42ea882b00161aa435e80190de238142a7856300021af470283770f5a0494019813100f20f8c11f8341004205341a485eb02ae144c4b4896f0d2a30dc2f782b309d60b74031403580020e148cf4029800204c40428156803b00040378045026200741c38aeb12f617bc90f867d219e002a00ec00100de00bc02285d50262002c35490cf139627547b28ddd025214548a3847d02f205d4341919b02ae0f8c1bb81f3039a0d241a084b50f5a127c4508f5a8003019c01e8041000200d4277803b003a002c01480690f7e3dcc4208843003a00ec00080a303363d6432c4041805200d427780010d92))) (q (q (ReplayFast.packedGroup 6 0xd247648005051a02fc16386b916e900160038005003a006c4af895d1de6266402b81251f0900ee00380010006007400d8a35147e3c844dc828d1f0900b600385170d9e136c00e802b1a5a35e443a86f100260b8400d8039139617bc4dd8a3b1bae14140c78143106a1f7c1a48ec9079606fc256840703ae049406a862a804b001c00086cf003a002c013802b1a5a35e400981fb05c20114006854f0ac600940c7814306ee20d4016800500063bdc074402d800e0004022801303f6002c00e800d0a9e009c0158d2d1af221d435486f105c200b43ef903906920d441a986810d121ecc3da8ec923960fbc5ff851b0a3a01042e5803d001e04d4074895f12ca06cc3238a2909d61d5429b803a808321d4543403d8002147428d86a90de201142e5817312f617bc4e482510c9613ac3aa807300e200ee29d8785224100b60008045146a3d9479080e9001e05ca015c00100260dfc03240278002004c00e8269167207ec17080270ba6112428c89e104ba3bbc71c4027800e004c00e80531a5a005441f87bf003600e426d86cf0286009400685051d35009626d801b003a00e42848e9a803b00941aa801d000204c4124888a803b000401280130316000400383550262004c01986ab111645c428b821d001617d443a801c804b0004009802d0de2006c3548949000e0004009802d0d52005441f87bf0d9e05940a183770b860094252856703a9009600380010066004c01686a90262005410d882b12f63d9409286730bde1e5411684ea8037012400080070036004c01686f1046a0b2c0038001002600b429f86a9057a005441f804501c219cc0238042803700bc0e680130036000401781ac8037001c00080150d9e09ac0b2804503f60ddc4b94013803600ec009800700023a1c2a783e5205604dc03c8039079200942e9816113c23bbc5d8802704fe075a013c57b0b1202f2012c0070761006e0038013205600943db800b0d4e094c3788023003609aa011c04d0001006e0008007007601e401287b7069a002c43a86a7026e1b3c00d85130056014402e88350fae28d451d8ef9142e099419a8377031e1a6c7ef82b5058e0b0419380268037001c00084db004a1edc00588750d4e04dc12986f10076004c01c85c30bb2008c2ef8e9b00360ad47bb8a3514763d942328a1704fe38740eb81250a6a18aa015c00700021edc1a6800b026e042c1bb83351df228d47bb4025800204dc01280070002002c165804b0076129400986a90072174c22489d913c2284c777832b008215ac0768007000220fc085837702f1009600380010016004c01d86a9026e00e4015883f004a11244ec89e114263bbc1958fb50249009600080070012002c09b802b107e210c420801300761aa43df803909b61b3c02a8535174e28447b2803d0046177c74d802507d61c041138866807b001c36780130076144c0c7805100ba0ddc01e805703ae1f846ea405787ba000202ac0070002136c09b802b107e002c009803b0d5200e402b85c30bb2008c2ef8e9b00360ad47fa8a111eca09fc02a4057800e0004367800b005620fc01d807900261aa43df80390a26063c0288377007a02f419581d714223d941ee403d800e000401d829d024900ae0008009007601e400580130d5200e401585d3089227644f08a131dde09fc0eb8125017a0cac02f920b19f100ae003800900f21efc01c84db0d9e057c0a18393074a176401185df1d36006c16382c1007a0034015857d00be482c01280b907d61c04159886708fe124c43c8593049a1e0c3328dc4807b147c29082988057001c26d80391d361efc36781430bbe176403c800d0aba00ac14c86b10dda1a842c487011d8d00ae01c812102ba02f200dc0790072006c0128fdd02722db2012c5470a863c4200dc3eb0e020ac2009c0130076278c00d800b000203c472a401b800e0ec4009c0010026002c01d86a9049200cc27489cb13aa3cd428a844901ae015c2b3803c8027001c009839b0016006c0c986a710ea00040038033037a00aa00dc0070002004c6bc839b001604c401d86a9004a0f8c0618519068e25a44b786cf0042006c7b28a1702ca397c13f81250655004e005801300b600043548e55049200cc3ff40138696002c019801280b7001c00087bf008a0d2c129800b0de204c43548e55006625a44b785151e6a30dc7b28ef90b9217bc50b8a69089201cc03884e909d61b3c28b851b0a3a14d429d80190a9e013c41a883f10821e0c7fa82bb056e016c198826507060de434087bd0f7624fc3a888a9128d016e15a800b10e61e0c01d807907960fdc155890705c6198c3328705024a02da027c0070002057c0a183771f6100fe12484e88077001c01d902b0002002c01f813704a600ec1e4804f00b3001c000800900961b24848803113963cd42e4816100de0892027c00b007e00ec000813704a6134c000404d8d7e3c64224403f807e012600586f11fa1011e0c28a148087002438f871b10d2314a01fc001001608d401f4041800231547818106807f00040038009001614fc01886a90de20af409b8253062e09ac4a98a150aa2481438f883f0ce6380c3e1401d800200748b8403b8016073401f803b000200bc09881510692004201fc00b063600ee0b1896e8057001c0008d790d9e057c8b88835003b38ec3ef4013800245c471d8f768023) (ReplayFast.packedGroup 5 0x1c007801500de005c3cd800d01d600042a7801b029d0036000800f002a005c3cd806f000a00342a785650037174c003800900021b240fd8005008a1bfc00c877723520b7477a40178002001c001806f001e001400d8031002e1aac6fe89d5228e422200dc001001e0b84037800503f60114006854f01d2257c8dc8019800e000c8444017800e000c3df80530c69003e001800f000a00d40078013800a004600184c5189e01e403d400f80060004003812f000a3c34129806f008a04a44e58016800b001c0008011037a001c0018001003204c40028d790d9e004c007897712d625ec4b085ef03f6004402280330d5613ac8e1917104fa14d428b83491cd23b24010846902fe14442a780e6803300040038131000a35e436780130032003e0008007001d006601b897a802f13c40054013800e000400186cf00220014098839b07aa067c0c985c3002625dc4b581b6802700040018009008a09fc0ba84b51bc900460018007000200146bc835f002200540fd8885107e1fe43518b950012000c003800106be004400a883f1af22214367814305ee24bc0d484c8800b00040038003002600143db834f00161a9c10a8033037a00a40c686cf106a0ddc0af869b185900160008013042a00140018f6880270004017800b04a604c4009400580060004005821504a604c402280330d52004c110800500e601c462783d7185a398434a868f05de0b8c00c83491292001c000813104a6002c01980130d52006c41a883f1082210c00b8e5f003a3d944f489290bfa1994092401d8002000c23e90bd03b610f200bc01700a20baa00dc00700061efc0a187f90bb222442dd40198002000c00386a900661bc43df813102ae25a44b78c371eca3be42f7804f09d213ac41f85170a761e0c00c854f0eaa1d5c34088a31152063413283d306ee26b40c786090b8616aa002c001000608840198131008a00142e4895f051a313c4944013800201140378424801f2bac040821a8007001c001806b003a146400d8009000e0004009801500061e6c2e981fb008a1b2437f80eb0eee153c5da82dd13c2259477780e90496003c7da401d800e000c08b401b8012000400981fb00161aa40018015172a1bfc100400587660002001c0070006007400d80130492002c35484a5000a00ac0958efc800b000402982691dfa2ce402585d3089227644f0899b1dde3dac01f40038002002c354801303f60b8400286bf0ba614642aa861d00060972002c0070002011400982e10016009c01580250d5200b46fe85171eba14d401d80030a3e1b3c26d801d1a5a35e443a801b007201e46eb8505031e050c1bb88350fbe)) (q (ReplayFast.packedGroup 3 0xc005800900020014009800d03ee09b2005c0110032000c000800f000a0024006844913b23afc00881f7026e002c3db813e8023003c0038001000a00240088517021209848e18d791396266c79a89eb08921b3c53b85c30bfe20d40af806111c1004600280a10026003c00280010492159c2e980db0021004e2e0800f8012000c00280948013001400180091a4d002e37882530d4e1edc0114009800e000c0028001001a00247868253001604bc124823500b1002600080050006003400484491d3100260018001000a002400685d30096278477783d718aa24ec74b801e801b09ac002c003000a00340098034801b) (ReplayFast.packedGroup 0 0xc00380132112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529628 : (runProg 6 (evenMask 217) (s529628,get4 s529628 0) p529628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z995 := (m.upC 19 0 [18, 51] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h44 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u104 := (R Z5884 u40 40)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3018,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z755,Z3761,Z755,Z755⟩,⟨Z1508,Z5277,Z1508,Z1508⟩,(R u44 (R Z2267 u12 12) 44)⟩,⟨⟨(R u65 Z233 65),Z3195,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1009 84),Z4216,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1587,Z5462,Z1587,Z1587⟩,(R u49 Z2496 49)⟩,⟨⟨Z347,Z3287,Z347,Z347⟩,⟨Z1180,Z4821,Z1180,Z1180⟩,⟨Z1797,Z5624,Z1797,Z1797⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R u76 Z542 76),Z3451,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨(R u104 Z2062 104),Z5776,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2840⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z781,Z3821,Z781,Z781⟩,⟨Z1525,Z5311,Z1525,Z1525⟩,(R u109 Z2324 109)⟩,⟨⟨Z273,Z3211,Z273,Z273⟩,⟨(R u85 Z1057 85),Z4524,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1603,Z5508,Z1603,Z1603⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨(R u104 Z392 104),Z3303,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1239,Z4879,Z1239,Z1239⟩,⟨(R u104 Z1851 104),Z5659,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2760⟩,⟨⟨(R u76 Z597 76),Z3555,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1383,Z5164,Z1383,Z1383⟩,⟨(R u104 Z2078 104),Z5811,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R u104 Z2878 104)⟩⟩,⟨⟨⟨Z88,Z3080,Z88,Z88⟩,⟨(R u76 Z815 76),Z3850,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1549,Z5369,Z1549,Z1549⟩,(R u109 Z2363 109)⟩,⟨⟨Z297,Z3250,Z297,Z297⟩,⟨(R u85 Z1105 85),Z4604,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1644,Z5547,Z1644,Z1644⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z440 65),Z3322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1283 u81 81),Z5074,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u104 Z1953 104),Z5715,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2792⟩,⟨⟨(R u109 Z664 109),Z3610,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5209,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5863,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R u109 Z3143 109),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z934 u81 81),Z3888,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1567,Z5417,Z1567,Z1567⟩,Z2433⟩,⟨⟨Z322,Z3271,Z322,Z322⟩,⟨Z1149,Z4773,Z1149,Z1149⟩,⟨(R u34 Z1724 34),Z5585,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u106 Z495 106),Z3386,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨(R u104 Z2007 104),Z5746,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2818⟩,⟨⟨Z714,Z3651,Z714,Z714⟩,⟨(R u85 Z1482 85),Z5241,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2233,Z5883,Z2233,Z2233⟩,Z2973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3023,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z761,Z3769,Z761,Z761⟩,⟨Z1512,Z5282,Z1512,Z1512⟩,(R u45 Z2312 45)⟩,⟨⟨Z257,Z3199,Z257,Z257⟩,⟨(R u84 Z1013 84),Z4328,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1591,Z5477,Z1591,Z1591⟩,(R u49 Z2503 49)⟩,⟨⟨Z351,Z3291,Z351,Z351⟩,⟨(R u84 Z1214 84),Z4834,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1809,Z5640,Z1809,Z1809⟩,Z2742⟩,⟨⟨(R u76 Z546 76),Z3470,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1366,Z5149,Z1366,Z1366⟩,⟨(R u104 Z2066 104),Z5780,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R Z2861 u40 40)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z798 u12 12),Z3825,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1530,Z5326,Z1530,Z1530⟩,(R u109 Z2328 109)⟩,⟨⟨Z284,Z3219,Z284,Z284⟩,⟨(R u85 Z1069 85),Z4544,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1607,Z5527,Z1607,Z1607⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨(R u104 Z397 104),Z3310,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1247,Z4896,Z1247,Z1247⟩,⟨(R u109 Z1899 109),Z5675,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2777⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3561,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1387,Z5170,Z1387,Z1387⟩,⟨(R u104 Z2082 104),Z5815,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u104 Z2883 104)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3089,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u76 Z821 76),Z3855,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1553,Z5374,Z1553,Z1553⟩,(R u45 Z2384 45)⟩,⟨⟨Z302,Z3257,Z302,Z302⟩,⟨(R u85 Z1109 85),Z4713,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1648,Z5555,Z1648,Z1648⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z447 65),Z3326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1288,Z5083,Z1288,Z1288⟩,⟨(R u104 Z1966 104),Z5724,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2801⟩,⟨⟨Z683,Z3620,Z683,Z683⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5216,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u44 Z2193 44),Z5869,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3158,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z968 84),Z3892,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1572,Z5442,Z1572,Z1572⟩,(R u104 Z2469 104)⟩,⟨⟨Z326,Z3275,Z326,Z326⟩,⟨Z1163,Z4782,Z1163,Z1163⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5594,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3412,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨(R u104 Z2011 104),Z5750,(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2823⟩,⟨⟨Z718,Z3725,Z718,Z718⟩,⟨(R u85 Z1487 85),Z5259,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2237 u108 108),Z5889,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u106 Z2984 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3028,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,Z3810,Z770,Z770⟩,⟨Z1516,Z5288,Z1516,Z1516⟩,(R u109 Z2316 109)⟩,⟨⟨Z263,Z3203,Z263,Z263⟩,⟨(R u84 Z1017 84),Z4380,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1595,Z5485,Z1595,Z1595⟩,(R u113 Z2508 113)⟩,⟨⟨(R Z377 u40 40),Z3295,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u84 Z1221 84),Z4854,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1814,Z5647,Z1814,Z1814⟩,Z2749⟩,⟨⟨Z555,Z3475,Z555,Z555⟩,⟨Z1373,Z5154,Z1373,Z1373⟩,⟨(R u104 Z2070 104),Z5786,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2867⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3050,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z803 u12 12),Z3831,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1537,Z5352,Z1537,Z1537⟩,(R u45 Z2339 45)⟩,⟨⟨Z288,Z3235,Z288,Z288⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4557,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1616,Z5532,Z1616,Z1616⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z408 1),Z3314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1256,Z4902,Z1256,Z1256⟩,⟨(R u109 Z1912 109),Z5702,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2781⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3599,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1391,Z5184,Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z5832,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3101 u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3866,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1558,Z5395,Z1558,Z1558⟩,(R u109 Z2411 109)⟩,⟨⟨Z308,Z3261,Z308,Z308⟩,⟨Z1116,Z4754,Z1116,Z1116⟩,⟨Z1654,Z5574,Z1654,Z1654⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z480 u12 12),Z3373,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1301,Z5090,Z1301,Z1301⟩,⟨Z1990,Z5729,Z1990,Z1990⟩,Z2808⟩,⟨⟨Z698,Z3637,Z698,Z698⟩,⟨Z1454,Z5220,Z1454,Z1454⟩,⟨(R u44 Z2197 44),Z5873,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3171,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z988 u81 81),Z4148,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1576,Z5450,Z1576,Z1576⟩,Z2477⟩,⟨⟨Z334,Z3279,Z334,Z334⟩,⟨(R u85 Z1167 85),Z4801,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1771,Z5606,Z1771,Z1771⟩,(R u49 Z2682 49)⟩,⟨⟨Z531,Z3418,Z531,Z531⟩,⟨Z1336,Z5126,Z1336,Z1336⟩,⟨Z2021,Z5756,Z2021,Z2021⟩,Z2831⟩,⟨⟨Z723,Z3732,Z723,Z723⟩,⟨Z1496,Z5265,Z1496,Z1496⟩,(R u44 Z2247 44),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3033,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,Z3816,Z774,Z774⟩,⟨Z1521,Z5305,Z1521,Z1521⟩,(R u109 Z2320 109)⟩,⟨⟨Z269,Z3207,Z269,Z269⟩,⟨(R u84 Z1022 84),Z4476,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1599,Z5501,Z1599,Z1599⟩,(R u113 Z2513 113)⟩,⟨⟨(R u104 Z383 104),Z3299,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1232,Z4863,Z1232,Z1232⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5651,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,Z2756⟩,⟨⟨(R u76 Z592 76),Z3510,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1379,Z5160,Z1379,Z1379⟩,⟨(R u104 Z2074 104),Z5806,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u104 Z2872 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u44 Z3055 44),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z808 76),Z3845,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1545,Z5364,Z1545,Z1545⟩,(R u109 Z2359 109)⟩,⟨⟨Z293,Z3243,Z293,Z293⟩,⟨Z1093,Z4576,Z1093,Z1093⟩,⟨Z1638,Z5540,Z1638,Z1638⟩,(R Z2574 u98 98)⟩,⟨⟨(R u1 Z423 1),Z3318,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1261,Z5069,Z1261,Z1261⟩,⟨(R u34 Z1931 34),Z5709,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2785⟩,⟨⟨(R u109 Z654 109),Z3604,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1425 84),Z5189,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5856,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 Z3121 45),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z921 84),Z3880,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1562,Z5413,Z1562,Z1562⟩,(R u109 Z2421 109)⟩,⟨⟨Z315,Z3266,Z315,Z315⟩,⟨Z1122,Z4764,Z1122,Z1122⟩,⟨Z1658,Z5581,Z1658,Z1658⟩,(R u20 Z2647 20)⟩,⟨⟨(R Z484 u42 42),Z3380,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1317,Z5097,Z1317,Z1317⟩,⟨(R Z1999 u40 40),Z5742,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2812⟩,⟨⟨Z709,Z3644,Z709,Z709⟩,⟨(R u85 Z1478 85),Z5232,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2229,Z5877,Z2229,Z2229⟩,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3185,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u20 Z1005 20),Z4160,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1580,Z5456,Z1580,Z1580⟩,(R u49 Z2491 49)⟩,⟨⟨Z341,Z3283,Z341,Z341⟩,⟨(R u85 Z1171 85),Z4809,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z1788 u33 33),Z5619,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R Z536 u12 12),Z3425,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1344,Z5137,Z1344,Z1344⟩,⟨(R u104 Z2058 104),Z5765,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2836⟩,⟨⟨Z732,Z3739,Z732,Z732⟩,⟨Z1503,Z5269,Z1503,Z1503⟩,(R u44 (R Z2263 u42 42) 44),Z2994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3020,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z756,Z3763,Z756,Z756⟩,⟨Z1509,Z5279,Z1509,Z1509⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3196,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z1010 84),Z4221,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1588,Z5463,Z1588,Z1588⟩,(R u49 Z2498 49)⟩,⟨⟨Z348,Z3288,Z348,Z348⟩,⟨(R u20 Z1201 20),Z4827,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1798,Z5631,Z1798,Z1798⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u76 Z543 76),Z3452,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1355,Z5144,Z1355,Z1355⟩,⟨(R u104 Z2063 104),Z5777,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2842⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3043,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z786,Z3822,Z786,Z786⟩,⟨Z1526,Z5316,Z1526,Z1526⟩,(R u109 Z2325 109)⟩,⟨⟨Z275,Z3213,Z275,Z275⟩,⟨(R u85 Z1058 85),Z4532,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1604,Z5516,Z1604,Z1604⟩,Z2522⟩,⟨⟨Z393,Z3304,Z393,Z393⟩,⟨Z1241,Z4880,Z1241,Z1241⟩,⟨(R (R Z1868 u98 98) u108 108),Z5661,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2771⟩,⟨⟨(R u76 Z602 76),Z3557,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1384,Z5166,Z1384,Z1384⟩,⟨(R u104 Z2079 104),Z5812,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u104 Z2880 104)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3082,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u76 Z816 76),Z3852,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1550,Z5370,Z1550,Z1550⟩,(R u109 Z2364 109)⟩,⟨⟨Z298,Z3254,Z298,Z298⟩,⟨(R u85 Z1106 85),Z4609,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1645,Z5548,Z1645,Z1645⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z441 65),Z3323,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1285 u81 81),Z5077,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u104 Z1954 104),Z5716,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2795⟩,⟨⟨Z665,Z3611,Z665,Z665⟩,⟨(R u84 Z1435 84),Z5211,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R u109 Z3145 109),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z936,Z3889,Z936,Z936⟩,⟨Z1568,Z5430,Z1568,Z1568⟩,Z2435⟩,⟨⟨Z323,Z3272,Z323,Z323⟩,⟨(R u85 Z1157 85),Z4775,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5587,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u76 Z496 76),Z3388,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1323,Z5111,Z1323,Z1323⟩,⟨(R u104 Z2008 104),Z5747,(R u104 Z2008 104),(R u104 Z2008 104)⟩,Z2819⟩,⟨⟨Z715,Z3680,Z715,Z715⟩,⟨(R u85 Z1484 85),Z5244,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2234,Z5886,Z2234,Z2234⟩,Z2976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3024,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z762,Z3771,Z762,Z762⟩,⟨Z1513,Z5283,Z1513,Z1513⟩,(R u109 Z2313 109)⟩,⟨⟨Z260,Z3200,Z260,Z260⟩,⟨(R u84 Z1014 84),Z4340,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1592,Z5480,Z1592,Z1592⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨Z352,Z3292,Z352,Z352⟩,⟨(R u84 Z1215 84),Z4841,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1811,Z5641,Z1811,Z1811⟩,Z2745⟩,⟨⟨(R u76 Z547 76),Z3471,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1368,Z5151,Z1368,Z1368⟩,⟨(R u104 Z2067 104),Z5781,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z2864 u40 40)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3047,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z800 u12 12),Z3826,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1531,Z5329,Z1531,Z1531⟩,(R u45 Z2331 45)⟩,⟨⟨Z285,Z3220,Z285,Z285⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4548,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1608,Z5528,Z1608,Z1608⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨(R u104 Z399 104),Z3311,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1248,Z4897,Z1248,Z1248⟩,⟨(R u109 Z1905 109),Z5676,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2778⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3572,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1388,Z5171,Z1388,Z1388⟩,⟨(R (R Z2107 u33 33) u42 42),Z5816,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u104 Z2886 104)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3091,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z822 76),Z3856,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1554,Z5378,Z1554,Z1554⟩,(R u45 Z2396 45)⟩,⟨⟨Z305,Z3258,Z305,Z305⟩,⟨(R u85 Z1110 85),Z4725,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1651,Z5556,Z1651,Z1651⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z449 65),Z3327,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1294,Z5085,Z1294,Z1294⟩,⟨Z1970,Z5726,Z1970,Z1970⟩,Z2803⟩,⟨⟨Z685,Z3632,Z685,Z685⟩,⟨Z1447,Z5217,Z1447,Z1447⟩,⟨(R u44 Z2194 44),Z5870,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3160,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z969 84),Z4017,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1573,Z5444,Z1573,Z1573⟩,(R u104 Z2470 104)⟩,⟨⟨Z329,Z3276,Z329,Z329⟩,⟨Z1164,Z4788,Z1164,Z1164⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5595,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u106 Z504 106),Z3413,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1330,Z5121,Z1330,Z1330⟩,⟨(R u104 Z2012 104),Z5751,(R u104 Z2012 104),(R u104 Z2012 104)⟩,Z2827⟩,⟨⟨Z720,Z3726,Z720,Z720⟩,⟨(R u85 Z1488 85),Z5260,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2238 u108 108),Z5890,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3030,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z3811,Z771,Z771⟩,⟨Z1517,Z5289,Z1517,Z1517⟩,(R u109 Z2317 109)⟩,⟨⟨Z264,Z3204,Z264,Z264⟩,⟨(R u84 Z1018 84),Z4384,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1596,Z5487,Z1596,Z1596⟩,(R u113 Z2509 113)⟩,⟨⟨(R Z379 u40 40),Z3296,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u84 Z1225 84),Z4855,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1815,Z5648,Z1815,Z1815⟩,Z2750⟩,⟨⟨Z557,Z3495,Z557,Z557⟩,⟨Z1374,Z5155,Z1374,Z1374⟩,⟨(R u104 Z2071 104),Z5787,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2868⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3051,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u76 Z804 76),Z3832,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1539,Z5354,Z1539,Z1539⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z290,Z3236,Z290,Z290⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4560,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1622,Z5537,Z1622,Z1622⟩,(R u113 Z2553 113)⟩,⟨⟨(R u1 Z414 1),Z3315,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1257,Z4903,Z1257,Z1257⟩,⟨Z1920,Z5703,Z1920,Z1920⟩,Z2782⟩,⟨⟨(R u45 Z622 45),Z3601,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1392,Z5185,Z1392,Z1392⟩,⟨(R u109 Z2122 109),Z5833,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3102 u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1559,Z5408,Z1559,Z1559⟩,(R u109 Z2412 109)⟩,⟨⟨Z309,Z3262,Z309,Z309⟩,⟨Z1118,Z4757,Z1118,Z1118⟩,⟨Z1655,Z5577,Z1655,Z1655⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3375,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1306,Z5091,Z1306,Z1306⟩,⟨Z1995,Z5730,Z1995,Z1995⟩,Z2809⟩,⟨⟨Z699,Z3639,Z699,Z699⟩,⟨(R Z1471 u21 21),Z5221,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R u44 Z2198 44),Z5874,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2950⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3173,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z995 20),Z4152,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1577,Z5451,Z1577,Z1577⟩,(R u104 Z2481 104)⟩,⟨⟨Z335,Z3280,Z335,Z335⟩,⟨(R u85 Z1168 85),Z4802,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1782,Z5607,Z1782,Z1782⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z533 u12 12),Z3420,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1338,Z5127,Z1338,Z1338⟩,⟨Z2022,Z5760,Z2022,Z2022⟩,Z2833⟩,⟨⟨Z724,Z3733,Z724,Z724⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,(R u44 Z2248 44),Z2990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3034,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,Z3817,Z775,Z775⟩,⟨Z1522,Z5308,Z1522,Z1522⟩,(R u109 Z2321 109)⟩,⟨⟨Z270,Z3208,Z270,Z270⟩,⟨(R u85 Z1051 85),Z4509,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1600,Z5502,Z1600,Z1600⟩,(R u113 Z2515 113)⟩,⟨⟨(R u104 Z386 104),Z3300,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1235,Z4867,Z1235,Z1235⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5652,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,Z2757⟩,⟨⟨(R u76 Z593 76),Z3512,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1380,Z5161,Z1380,Z1380⟩,⟨(R u104 Z2075 104),Z5807,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u104 Z2874 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u44 Z3058 44),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z809 76),Z3847,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1546,Z5365,Z1546,Z1546⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z294,Z3244,Z294,Z294⟩,⟨Z1094,Z4580,Z1094,Z1094⟩,⟨Z1639,Z5541,Z1639,Z1639⟩,Z2575⟩,⟨⟨(R u1 Z426 1),Z3319,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1262,Z5070,Z1262,Z1262⟩,⟨(R u34 Z1941 34),Z5711,(R u34 Z1941 34),(R u34 Z1941 34)⟩,Z2786⟩,⟨⟨(R u109 Z657 109),Z3606,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5191,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5858,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u49 Z2911 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u109 Z3134 109),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z922 84),Z3881,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1563,Z5414,Z1563,Z1563⟩,(R u109 Z2422 109)⟩,⟨⟨Z318,Z3267,Z318,Z318⟩,⟨Z1128,Z4765,Z1128,Z1128⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5582,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u84 Z2661 84)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3382,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1318,Z5099,Z1318,Z1318⟩,⟨(R Z2001 u40 40),Z5743,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2813⟩,⟨⟨Z711,Z3645,Z711,Z711⟩,⟨Z1479,Z5235,Z1479,Z1479⟩,⟨Z2230,Z5879,Z2230,Z2230⟩,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3186,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1006 20),Z4176,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1581,Z5459,Z1581,Z1581⟩,(R u49 Z2492 49)⟩,⟨⟨Z343,Z3284,Z343,Z343⟩,⟨Z1173,Z4810,Z1173,Z1173⟩,⟨(R Z1789 u33 33),Z5620,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z537 u12 12),Z3427,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1345,Z5138,Z1345,Z1345⟩,⟨(R u104 Z2059 104),Z5766,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2837⟩,⟨⟨Z741,Z3756,Z741,Z741⟩,⟨Z1504,Z5271,Z1504,Z1504⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44),Z2999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3021,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z757,Z3765,Z757,Z757⟩,⟨Z1510,Z5280,Z1510,Z1510⟩,(R u45 Z2309 45)⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3197,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u84 Z1011 84),Z4269,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1589,Z5465,Z1589,Z1589⟩,(R u49 Z2499 49)⟩,⟨⟨Z349,Z3289,Z349,Z349⟩,⟨(R u84 Z1209 84),Z4832,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1800,Z5638,Z1800,Z1800⟩,Z2734⟩,⟨⟨(R u76 Z544 76),Z3460,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1357,Z5146,Z1357,Z1357⟩,⟨(R u104 Z2064 104),Z5778,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2844⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3044,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z791,Z3823,Z791,Z791⟩,⟨Z1527,Z5322,Z1527,Z1527⟩,(R u109 Z2326 109)⟩,⟨⟨Z276,Z3216,Z276,Z276⟩,⟨(R u85 Z1063 85),Z4536,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1605,Z5521,Z1605,Z1605⟩,(R u49 (R u34 Z2525 34) 49)⟩,⟨⟨(R u104 Z394 104),Z3307,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1242,Z4894,Z1242,Z1242⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,Z2773⟩,⟨⟨(R u76 Z603 76),Z3559,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1385,Z5167,Z1385,Z1385⟩,⟨(R u104 Z2080 104),Z5813,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3083,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z819,Z3853,Z819,Z819⟩,⟨Z1551,Z5371,Z1551,Z1551⟩,(R u109 Z2365 109)⟩,⟨⟨Z299,Z3255,Z299,Z299⟩,⟨(R u85 Z1107 85),Z4616,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1646,Z5549,Z1646,Z1646⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z443 65),Z3324,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1286 u81 81),Z5078,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u104 Z1964 104),Z5721,(R u104 Z1964 104),(R u104 Z1964 104)⟩,Z2796⟩,⟨⟨Z671,Z3612,Z671,Z671⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5212,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u44 Z2191 44),Z5865,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u109 Z3147 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z962,Z3890,Z962,Z962⟩,⟨Z1569,Z5435,Z1569,Z1569⟩,(R u44 Z2454 44)⟩,⟨⟨Z324,Z3273,Z324,Z324⟩,⟨(R u85 Z1158 85),Z4776,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5588,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3390,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1324,Z5112,Z1324,Z1324⟩,⟨(R u104 Z2009 104),Z5748,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2821⟩,⟨⟨Z716,Z3686,Z716,Z716⟩,⟨Z1485,Z5246,Z1485,Z1485⟩,⟨Z2235,Z5887,Z2235,Z2235⟩,(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3025,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z767,Z3773,Z767,Z767⟩,⟨Z1514,Z5284,Z1514,Z1514⟩,(R u109 Z2314 109)⟩,⟨⟨Z261,Z3201,Z261,Z261⟩,⟨(R u84 Z1015 84),Z4348,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1593,Z5483,Z1593,Z1593⟩,(R u113 Z2506 113)⟩,⟨⟨Z353,Z3293,Z353,Z353⟩,⟨(R u84 Z1219 84),Z4844,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1812,Z5643,Z1812,Z1812⟩,Z2746⟩,⟨⟨(R u76 Z548 76),Z3472,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1370,Z5152,Z1370,Z1370⟩,⟨(R u104 Z2068 104),Z5784,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R Z2865 u40 40)⟩⟩,⟨⟨⟨Z35,Z3048,Z35,Z35⟩,⟨Z801,Z3829,Z801,Z801⟩,⟨Z1533,Z5341,Z1533,Z1533⟩,(R u45 Z2332 45)⟩,⟨⟨Z286,Z3229,Z286,Z286⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4552,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1609,Z5529,Z1609,Z1609⟩,(R u49 (R u34 Z2532 34) 49)⟩,⟨⟨Z400,Z3312,Z400,Z400⟩,⟨Z1251,Z4899,Z1251,Z1251⟩,⟨(R u109 Z1906 109),Z5699,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2779⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3595,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1389,Z5182,Z1389,Z1389⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5828,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3099 u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z827,Z3857,Z827,Z827⟩,⟨Z1555,Z5389,Z1555,Z1555⟩,(R u109 Z2409 109)⟩,⟨⟨Z306,Z3259,Z306,Z306⟩,⟨(R u85 Z1111 85),Z4729,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1652,Z5572,Z1652,Z1652⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z452 65),Z3328,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,Z5086,Z1295,Z1295⟩,⟨(R Z1975 u98 98),Z5727,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2804⟩,⟨⟨Z688,Z3633,Z688,Z688⟩,⟨Z1448,Z5218,Z1448,Z1448⟩,⟨(R u44 Z2195 44),Z5871,(R u44 Z2195 44),(R u44 Z2195 44)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨Z194,Z3163,Z194,Z194⟩,⟨(R u84 Z970 84),Z4025,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1574,Z5448,Z1574,Z1574⟩,(R u104 Z2475 104)⟩,⟨⟨Z330,Z3277,Z330,Z330⟩,⟨Z1165,Z4797,Z1165,Z1165⟩,⟨Z1765,Z5602,Z1765,Z1765⟩,Z2675⟩,⟨⟨(R u106 Z505 106),Z3415,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1333,Z5122,Z1333,Z1333⟩,⟨(R u104 Z2013 104),Z5752,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2828⟩,⟨⟨Z721,Z3729,Z721,Z721⟩,⟨(R u85 Z1490 85),Z5263,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R Z2239 u108 108),(R u106 Z2986 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3031,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z772,Z3813,Z772,Z772⟩,⟨Z1518,Z5301,Z1518,Z1518⟩,(R u109 Z2318 109)⟩,⟨⟨Z267,Z3205,Z267,Z267⟩,⟨(R u84 Z1019 84),Z4432,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1597,Z5495,Z1597,Z1597⟩,(R u113 Z2511 113)⟩,⟨⟨Z380,Z3297,Z380,Z380⟩,⟨(R u84 Z1226 84),Z4857,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1817,Z5649,Z1817,Z1817⟩,Z2754⟩,⟨⟨Z558,Z3501,Z558,Z558⟩,⟨Z1377,Z5156,Z1377,Z1377⟩,⟨(R u104 Z2072 104),Z5792,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u104 Z2869 104)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z806,Z3842,Z806,Z806⟩,⟨Z1542,Z5358,Z1542,Z1542⟩,(R u109 Z2357 109)⟩,⟨⟨Z291,Z3238,Z291,Z291⟩,⟨Z1076,Z4568,Z1076,Z1076⟩,⟨Z1635,Z5538,Z1635,Z1635⟩,(R u113 Z2555 113)⟩,⟨⟨(R u1 Z417 1),Z3316,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1259,Z5058,Z1259,Z1259⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,Z2783⟩,⟨⟨(R u109 Z648 109),Z3602,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1393,Z5187,Z1393,Z1393⟩,⟨(R u106 Z2172 106),Z5834,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u49 Z2901 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3103 u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,Z3874,Z908,Z908⟩,⟨Z1560,Z5409,Z1560,Z1560⟩,(R u109 Z2419 109)⟩,⟨⟨Z310,Z3263,Z310,Z310⟩,⟨Z1119,Z4760,Z1119,Z1119⟩,⟨Z1656,Z5578,Z1656,Z1656⟩,Z2626⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3376,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1307,Z5092,Z1307,Z1307⟩,⟨Z1996,Z5731,Z1996,Z1996⟩,Z2810⟩,⟨⟨Z702,Z3641,Z702,Z702⟩,⟨Z1474,Z5224,Z1474,Z1474⟩,⟨(R u44 Z2199 44),Z5875,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z2967 u42 42)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3176,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1002 20),Z4156,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1578,Z5452,Z1578,Z1578⟩,(R Z2484 u108 108)⟩,⟨⟨Z336,Z3281,Z336,Z336⟩,⟨(R u85 Z1169 85),Z4805,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R Z1786 u33 33),Z5609,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z534 u12 12),Z3422,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1340,Z5134,Z1340,Z1340⟩,⟨Z2029,Z5762,Z2029,Z2029⟩,Z2834⟩,⟨⟨Z729,Z3737,Z729,Z729⟩,⟨Z1501,Z5267,Z1501,Z1501⟩,(R u44 Z2250 44),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3035,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,Z3818,Z776,Z776⟩,⟨Z1523,Z5309,Z1523,Z1523⟩,(R u109 Z2322 109)⟩,⟨⟨Z271,Z3209,Z271,Z271⟩,⟨(R u85 Z1052 85),Z4516,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1601,Z5505,Z1601,Z1601⟩,(R u113 Z2516 113)⟩,⟨⟨(R u104 Z388 104),Z3301,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1236,Z4875,Z1236,Z1236⟩,⟨(R u44 (R u34 Z1833 34) 44),Z5653,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,Z2758⟩,⟨⟨(R u76 Z594 76),Z3515,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1381,Z5162,Z1381,Z1381⟩,⟨(R u104 Z2076 104),Z5808,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u104 Z2876 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u44 Z3064 44),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z810 76),Z3848,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1547,Z5367,Z1547,Z1547⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z295,Z3246,Z295,Z295⟩,⟨Z1096,Z4584,Z1096,Z1096⟩,⟨Z1640,Z5543,Z1640,Z1640⟩,(R u49 Z2586 49)⟩,⟨⟨(R u65 Z434 65),Z3320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1268,Z5071,Z1268,Z1268⟩,⟨(R u34 Z1942 34),Z5712,(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2787⟩,⟨⟨(R u109 Z659 109),Z3608,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1429 84),Z5197,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5859,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,(R u49 Z2913 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z3139 109),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z923 84),Z3885,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1564,Z5415,Z1564,Z1564⟩,(R u109 Z2423 109)⟩,⟨⟨Z320,Z3269,Z320,Z320⟩,⟨Z1129,Z4767,Z1129,Z1129⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5583,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u84 Z2663 84)⟩,⟨⟨(R u76 Z486 76),Z3384,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1320,Z5101,Z1320,Z1320⟩,⟨(R u104 Z2004 104),Z5744,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2815⟩,⟨⟨Z712,Z3647,Z712,Z712⟩,⟨Z1480,Z5236,Z1480,Z1480⟩,⟨Z2231,Z5880,Z2231,Z2231⟩,(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3189,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1007 84),Z4193,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1583,Z5460,Z1583,Z1583⟩,(R u49 Z2494 49)⟩,⟨⟨Z344,Z3285,Z344,Z344⟩,⟨Z1174,Z4812,Z1174,Z1174⟩,⟨(R Z1791 u33 33),Z5621,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u113 Z2719 113)⟩,⟨⟨Z538,Z3428,Z538,Z538⟩,⟨Z1351,Z5140,Z1351,Z1351⟩,⟨(R u104 Z2060 104),Z5767,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z2838⟩,⟨⟨Z748,Z3758,Z748,Z748⟩,⟨Z1505,Z5272,Z1505,Z1505⟩,(R u44 (R (R Z2265 u12 12) u42 42) 44),Z3003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3022,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z3767,Z758,Z758⟩,⟨Z1511,Z5281,Z1511,Z1511⟩,(R u45 Z2311 45)⟩,⟨⟨Z247,Z3198,Z247,Z247⟩,⟨(R u84 Z1012 84),Z4272,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1590,Z5473,Z1590,Z1590⟩,(R u49 Z2501 49)⟩,⟨⟨Z350,Z3290,Z350,Z350⟩,⟨(R u84 Z1213 84),Z4833,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1808,Z5639,Z1808,Z1808⟩,Z2737⟩,⟨⟨(R u76 Z545 76),Z3469,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1360,Z5147,Z1360,Z1360⟩,⟨(R u104 Z2065 104),Z5779,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2849⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3045,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z792,Z3824,Z792,Z792⟩,⟨Z1529,Z5325,Z1529,Z1529⟩,(R u109 Z2327 109)⟩,⟨⟨Z283,Z3218,Z283,Z283⟩,⟨(R u85 Z1064 85),Z4540,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,(R u49 Z2527 49)⟩,⟨⟨(R u104 Z395 104),Z3308,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1245,Z4895,Z1245,Z1245⟩,⟨(R u45 Z1873 45),Z5664,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2775⟩,⟨⟨(R u76 Z612 76),Z3560,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1386,Z5169,Z1386,Z1386⟩,⟨(R u104 Z2081 104),Z5814,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u104 Z2882 104)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3085,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u76 Z820 76),Z3854,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1552,Z5372,Z1552,Z1552⟩,(R u45 Z2383 45)⟩,⟨⟨Z300,Z3256,Z300,Z300⟩,⟨(R u85 Z1108 85),Z4648,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1647,Z5550,Z1647,Z1647⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z446 65),Z3325,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1287 u81 81),Z5080,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u104 Z1965 104),Z5723,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2797⟩,⟨⟨Z682,Z3613,Z682,Z682⟩,⟨(R u84 Z1438 84),Z5214,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2192 44),Z5867,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3153,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z967 84),Z3891,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1570,Z5437,Z1570,Z1570⟩,(R Z2459 u40 40)⟩,⟨⟨Z325,Z3274,Z325,Z325⟩,⟨(R u85 Z1159 85),Z4780,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5593,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3395,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1326,Z5113,Z1326,Z1326⟩,⟨(R u104 Z2010 104),Z5749,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2822⟩,⟨⟨Z717,Z3697,Z717,Z717⟩,⟨Z1486,Z5258,Z1486,Z1486⟩,⟨(R Z2236 u108 108),Z5888,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3026,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,Z3774,Z768,Z768⟩,⟨Z1515,Z5287,Z1515,Z1515⟩,(R u109 Z2315 109)⟩,⟨⟨Z262,Z3202,Z262,Z262⟩,⟨(R u84 Z1016 84),Z4365,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1594,Z5484,Z1594,Z1594⟩,(R u113 Z2507 113)⟩,⟨⟨Z355,Z3294,Z355,Z355⟩,⟨(R u84 Z1220 84),Z4851,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1813,Z5644,Z1813,Z1813⟩,Z2748⟩,⟨⟨Z551,Z3473,Z551,Z551⟩,⟨Z1371,Z5153,Z1371,Z1371⟩,⟨(R u104 Z2069 104),Z5785,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z2866 u40 40)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3049,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z802 u12 12),Z3830,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1536,Z5351,Z1536,Z1536⟩,(R u45 Z2333 45)⟩,⟨⟨Z287,Z3234,Z287,Z287⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4556,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1610,Z5530,Z1610,Z1610⟩,(R u113 Z2549 113)⟩,⟨⟨Z406,Z3313,Z406,Z406⟩,⟨Z1254,Z4900,Z1254,Z1254⟩,⟨(R u109 Z1911 109),Z5700,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2780⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3598,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1390,Z5183,Z1390,Z1390⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5829,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3861,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1556,Z5393,Z1556,Z1556⟩,(R u109 Z2410 109)⟩,⟨⟨Z307,Z3260,Z307,Z307⟩,⟨(R u85 Z1112 85),Z4753,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1653,Z5573,Z1653,Z1653⟩,(R u113 Z2615 113)⟩,⟨⟨Z459,Z3372,Z459,Z459⟩,⟨Z1298,Z5087,Z1298,Z1298⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,Z2807⟩,⟨⟨Z694,Z3635,Z694,Z694⟩,⟨Z1453,Z5219,Z1453,Z1453⟩,⟨(R u44 Z2196 44),Z5872,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3169,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z971 84),Z4121,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1575,Z5449,Z1575,Z1575⟩,(R u104 Z2476 104)⟩,⟨⟨Z332,Z3278,Z332,Z332⟩,⟨(R u85 Z1166 85),Z4798,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1770,Z5604,Z1770,Z1770⟩,Z2681⟩,⟨⟨Z512,Z3417,Z512,Z512⟩,⟨Z1334,Z5123,Z1334,Z1334⟩,⟨Z2020,Z5755,Z2020,Z2020⟩,Z2830⟩,⟨⟨Z722,Z3730,Z722,Z722⟩,⟨(R u85 Z1491 85),Z5264,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R Z2240 u108 108),(R u106 Z2988 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z3814,Z773,Z773⟩,⟨Z1519,Z5302,Z1519,Z1519⟩,(R u109 Z2319 109)⟩,⟨⟨Z268,Z3206,Z268,Z268⟩,⟨(R u84 Z1020 84),Z4472,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1598,Z5499,Z1598,Z1598⟩,(R u113 Z2512 113)⟩,⟨⟨Z381,Z3298,Z381,Z381⟩,⟨(R u84 Z1227 84),Z4858,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1818,Z5650,Z1818,Z1818⟩,Z2755⟩,⟨⟨Z564,Z3503,Z564,Z564⟩,⟨Z1378,Z5157,Z1378,Z1378⟩,⟨(R u104 Z2073 104),Z5802,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2870⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3053,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z807,Z3843,Z807,Z807⟩,⟨Z1544,Z5363,Z1544,Z1544⟩,(R u109 Z2358 109)⟩,⟨⟨Z292,Z3242,Z292,Z292⟩,⟨Z1091,Z4572,Z1091,Z1091⟩,⟨Z1636,Z5539,Z1636,Z1636⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z420 1),Z3317,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1260,Z5062,Z1260,Z1260⟩,⟨(R u34 Z1930 34),Z5706,(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z2784⟩,⟨⟨(R u109 Z653 109),Z3603,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 Z1422 84),Z5188,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 Z2181 106),Z5836,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3104 u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z920 84),Z3875,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1561,Z5411,Z1561,Z1561⟩,(R u109 Z2420 109)⟩,⟨⟨Z314,Z3264,Z314,Z314⟩,⟨Z1121,Z4763,Z1121,Z1121⟩,⟨Z1657,Z5579,Z1657,Z1657⟩,(R u20 Z2646 20)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3378,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1315,Z5096,Z1315,Z1315⟩,⟨(R Z1998 u40 40),Z5741,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2811⟩,⟨⟨Z708,Z3642,Z708,Z708⟩,⟨(R u85 Z1475 85),Z5231,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2209,Z5876,Z2209,Z2209⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3179,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1004 20),Z4157,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1579,Z5453,Z1579,Z1579⟩,(R u49 Z2490 49)⟩,⟨⟨Z340,Z3282,Z340,Z340⟩,⟨(R u85 Z1170 85),Z4808,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1787 u33 33),Z5616,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z535 u12 12),Z3424,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨(R u104 Z2057 104),Z5763,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z2835⟩,⟨⟨Z730,Z3738,Z730,Z730⟩,⟨Z1502,Z5268,Z1502,Z1502⟩,(R u44 Z2259 44),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3037,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z777,Z3820,Z777,Z777⟩,⟨Z1524,Z5310,Z1524,Z1524⟩,(R u109 Z2323 109)⟩,⟨⟨Z272,Z3210,Z272,Z272⟩,⟨(R u85 Z1053 85),Z4520,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1602,Z5507,Z1602,Z1602⟩,(R u113 Z2518 113)⟩,⟨⟨(R u104 Z389 104),Z3302,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1238,Z4877,Z1238,Z1238⟩,⟨(R u104 Z1850 104),Z5658,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2759⟩,⟨⟨(R u76 Z596 76),Z3553,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1382,Z5163,Z1382,Z1382⟩,⟨(R u104 Z2077 104),Z5810,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2877⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3079,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u76 Z814 76),Z3849,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1548,Z5368,Z1548,Z1548⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z296,Z3248,Z296,Z296⟩,⟨(R u85 Z1104 85),Z4588,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1642,Z5545,Z1642,Z1642⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z437 65),Z3321,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1282 u81 81),Z5072,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u34 Z1943 34),Z5714,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2789⟩,⟨⟨(R u109 Z660 109),Z3609,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1431 84),Z5207,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5861,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨Z139,(R u109 Z3141 109),Z139,Z139⟩,⟨(R u84 Z924 84),Z3887,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1565,Z5416,Z1565,Z1565⟩,(R u109 Z2424 109)⟩,⟨⟨Z321,Z3270,Z321,Z321⟩,⟨Z1139,Z4768,Z1139,Z1139⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5584,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3385,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨(R u104 Z2006 104),Z5745,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2817⟩,⟨⟨Z713,Z3649,Z713,Z713⟩,⟨(R u85 Z1481 85),Z5239,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2232,Z5881,Z2232,Z2232⟩,(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3193,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z1008 84),Z4212,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1584,Z5461,Z1584,Z1584⟩,(R u49 Z2495 49)⟩,⟨⟨Z346,Z3286,Z346,Z346⟩,⟨Z1175,Z4817,Z1175,Z1175⟩,⟨Z1796,Z5622,Z1796,Z1796⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R u76 Z539 76),Z3430,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨(R u104 Z2061 104),Z5775,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2839⟩,⟨⟨Z753,Z3759,Z753,Z753⟩,⟨Z1506,Z5275,Z1506,Z1506⟩,(R u44 (R (R Z2266 u12 12) u42 42) 44),Z3006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529628 ok529628)
