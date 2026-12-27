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
private def s529628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634616894) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 6420178585559972954128) (lf 1318945) (lf 1318945)) (node (lf 35738356244527) (lf 927851486883987514) (lf 35738356244527) (lf 35738356244527)) (lf 1892581)) (node (node (lf 1663115) (lf 9482770506746634698944) (lf 1663115) (lf 1663115)) (node (lf 128655344124076) (lf 9371909838938003128336) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197695649) (lf 9371954907919625748556) (lf 141300197695649) (lf 141300197695649)) (lf 110016824868412175078228012)) (node (node (lf 88520417992845) (lf 3162431) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 963880282023968798) (lf 102816619585683) (lf 102816619585683)) (lf 131405532717255) (lf 132507192107185)) (node (node (lf 12416376981) (lf 3211639) (lf 12416376981) (lf 12416376981)) (node (lf 16711622837) (lf 9150503890549486485550) (lf 16711622837) (lf 16711622837)) (lf 23086432352) (lf 135805189939383))) (node (node (node (lf 1597579) (lf 9445881521099733975230) (lf 1597579) (lf 1597579)) (node (lf 15100813471) (lf 6641611572038928285712) (lf 15100813471) (lf 15100813471)) (node (lf 69823216672799) (lf 8265060184905422045248) (lf 69823216672799) (lf 69823216672799)) (lf 16443580645)) (node (node (lf 112710479126669) (lf 3178765) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 8264925057125391384604) (lf 103915728511117) (lf 103915728511117)) (node (lf 1468229559387799623) (lf 9372026966613175435342) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 9298240007368016167116)) (node (node (lf 5570453523) (lf 3211591) (lf 5570453523) (lf 5570453523)) (node (lf 134702859460787) (lf 9371909846634584522782) (lf 134702859460787) (lf 134702859460787)) (lf 7584096335) (lf 16443662547)) (node (node (lf 10671579275) (lf 3244417) (lf 10671579275) (lf 10671579275)) (node (lf 12819325083) (lf 900825490670485556) (lf 12819325083) (lf 12819325083)) (lf 2056347) (lf 136905775554745))) (node (node (node (lf 1543626759) (lf 70926889590849) (lf 1543626759) (lf 1543626759)) (node (lf 12148121765) (lf 9150404794865009737744) (lf 12148121765) (lf 12148121765)) (node (lf 140200551866551) (lf 9372081002112122585152) (lf 140200551866551) (lf 140200551866551)) (lf 16577781927)) (node (node (lf 81604190059559036492267526) (lf 3293461) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819226767) (lf 963880281889751068) (lf 12819226767) (lf 12819226767)) (node (lf 15570903238) (lf 9372081019704308629600) (lf 15570903238) (lf 15570903238)) (lf 110621361578709332567638062)) (node (node (lf 1243022086335799300) (lf 3293529) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 34638307680279) (lf 7896071249239915102252) (lf 34638307680279) (lf 34638307680279)) (lf 16309215443) (lf 16980549875)) (node (node (lf 103914386137229) (lf 1144021518340046878) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 8855301946572114755638) (lf 35738221977629) (lf 35738221977629)) (lf 17114603743) (lf 17114816747))) (node (node (node (lf 9731907717) (lf 141304358969537) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 1080973871396290576) (lf 1368201) (lf 1368201)) (node (lf 70922862583841) (lf 1117010368754810966) (lf 70922862583841) (lf 70922862583841)) (lf 15906726091)) (node (node (lf 96217938911367) (lf 3293473) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460881) (lf 900818892124225566) (lf 12953460881) (lf 12953460881)) (node (lf 7315496973) (lf 2097280) (lf 7315496973) (lf 7315496973)) (lf 140203773452463)) (node (node (lf 10256777044239291965458) (lf 3162479) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (lf 135804653068487) (lf 113039213253971786519461942)) (node (node (lf 88521357582479) (lf 138551888470140) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 9150512902146787754038) (lf 103916399665325) (lf 103916399665325)) (lf 140752589668572) (lf 141304224653501)))) (node (node (node (node (lf 90119) (lf 141304358953183) (lf 90119) (lf 90119)) (node (lf 35736342732817) (lf 7526983229984559317008) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356211743) (lf 9150548933142830039098) (lf 35738356211743) (lf 35738356211743)) (lf 1925351)) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 9371954874934276915216) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595545760) (lf 9298276018015710412876) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127639757)) (node (node (lf 88520417976457) (lf 3309887) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089971177462849682) (lf 1135017067864358942) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 122609439662223) (lf 141303419347121)) (node (node (lf 12416458901) (lf 3309943) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 9371873826633658515502) (lf 1531963) (lf 1531963)) (lf 1810635) (lf 9150697582724241866934))) (node (node (node (lf 73733) (lf 2105473) (lf 73733) (lf 73733)) (node (lf 12953329821) (lf 7600842263873569800208) (lf 12953329821) (lf 12953329821)) (node (lf 96114251527134608856891422) (lf 8265069192104676802624) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1099008067021611172)) (node (node (lf 112711552966797) (lf 3293453) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884109) (lf 7600869292068403839004) (lf 130304812884109) (lf 130304812884109)) (node (lf 12027736550504854511622) (lf 8855446079352376918102) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 9371954882630858309662) (lf 103916265447573) (lf 103916265447573)) (lf 6510190609) (lf 16577880243)) (node (node (lf 18143888187405) (lf 918841536031588368) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 963880283500363828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101305037) (lf 141303956283577))) (node (node (node (lf 10134560903) (lf 70926621089889) (lf 10134560903) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 7600896307069098344464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015642808479) (lf 1080976074177642572) (lf 105015642808479) (lf 105015642808479)) (lf 15638257865)) (node (node (lf 81605370723245044590043142) (lf 3227927) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131403384938639) (lf 9372062967922403770396) (lf 131403384938639) (lf 131403384938639)) (node (lf 15570903176) (lf 1163278) (lf 15570903176) (lf 15570903176)) (lf 132507192090831)) (node (node (lf 10537312389) (lf 3162467) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 9298023798844391161900) (lf 105015777091763) (lf 105015777091763)) (lf 14765670548) (lf 16980549861)) (node (node (lf 8117414157133615939724) (lf 109964250579008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311901) (lf 927851486615552054) (lf 68723839311901) (lf 68723839311901)) (lf 14967038111) (lf 70926889607277))) (node (node (node (lf 1646729) (lf 141304224751857) (lf 1646729) (lf 1646729)) (node (lf 1908901) (lf 8855355968876922372112) (lf 1908901) (lf 1908901)) (node (lf 96718788228421268019740704) (lf 1117015866312949856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1958123)) (node (node (lf 7600770206283894702214) (lf 3457325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (lf 120960038027404) (lf 8855513644349823500462)) (node (node (lf 12282159251) (lf 3285391) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9371783754641110941742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108007568553951430) (lf 140204444672243)) (node (node (lf 122606352326799) (lf 1008919579315667022) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 9298122883533751631926) (lf 106115557138605) (lf 106115557138605)) (lf 140752589668512) (lf 9445872513900345131228)))) (node (node (node (node (lf 1106053) (lf 140204578889967) (lf 1106053) (lf 1106053)) (node (lf 10625756967207516225564) (lf 8855148803294062952464) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 69823350956063) (lf 918844288031883328) (lf 69823350956063) (lf 69823350956063)) (lf 1925315)) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12685025453) (lf 9298275985030361579536) (lf 12685025453) (lf 12685025453)) (node (lf 1663171) (lf 9150548944137946316878) (lf 1663171) (lf 1663171)) (lf 132507057823917)) (node (node (lf 792721505079378060) (lf 3547567) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 33538661834773) (lf 9298077834343338311710) (lf 33538661834773) (lf 33538661834773)) (lf 999912930287337614) (lf 1153054011731804336)) (node (node (lf 101165808402568) (lf 3219847) (lf 101165808402568) (lf 101165808402568)) (node (lf 105016045559963) (lf 9298239972726016966702) (lf 105016045559963) (lf 105016045559963)) (lf 1827019) (lf 70926621139061))) (node (node (node (lf 303109) (lf 70927023841345) (lf 303109) (lf 303109)) (node (lf 123708011454621) (lf 8855247882485865283600) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405495) (lf 9371873836529263165504) (lf 106115691405495) (lf 106115691405495)) (lf 7986798663)) (node (node (lf 7527046286980976582794) (lf 3244303) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 8855256896282189807644) (lf 12819243183) (lf 12819243183)) (node (lf 118210990497927) (lf 9372026971011221946454) (lf 118210990497927) (lf 118210990497927)) (lf 69826572574767)) (node (node (lf 12013756563) (lf 3244369) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 8855220876281263800364) (lf 134702859460757) (lf 134702859460757)) (lf 1513262256589733904) (lf 13724936103172250681444)) (node (node (lf 85837127663781805736280084) (lf 1116999919636250640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 8855446060660679245876) (lf 68723839311931) (lf 68723839311931)) (lf 2072797) (lf 1121531563521933496))) (node (node (node (lf 13355835527) (lf 116061638510497148659695712) (lf 13355835527) (lf 13355835527)) (node (lf 15503646887) (lf 8265006115321614434320) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588751548590) (lf 963883583377424462) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16712081641)) (node (node (lf 87420906365063) (lf 3375389) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583834161) (lf 6715398556030482104350) (lf 7583834161) (lf 7583834161)) (node (lf 13758980235) (lf 1458226) (lf 13758980235) (lf 13758980235)) (lf 132507192058031)) (node (node (lf 12147990677) (lf 3309923) (lf 12147990677) (lf 12147990677)) (node (lf 135802505339063) (lf 963880282963492908) (lf 135802505339063) (lf 135802505339063)) (lf 1761367) (lf 2023543)) (node (node (lf 18144022421519) (lf 112163608428579) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570745373) (lf 7896125297933001785398) (lf 68723570745373) (lf 68723570745373)) (lf 1843297) (lf 68727329366077))) (node (node (node (lf 9597722763) (lf 141304224686273) (lf 9597722763) (lf 9597722763)) (node (lf 1515657) (lf 8265069165716397735952) (lf 1515657) (lf 1515657)) (node (lf 141300197744825) (lf 1144046260170244208) (lf 141300197744825) (lf 141300197744825)) (lf 68727060930667)) (node (node (lf 7600842271574514024582) (lf 3227955) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 63225878470707) (lf 900825489194090526) (lf 63225878470707) (lf 63225878470707)) (lf 1695823) (lf 1974385)) (node (node (lf 100615985488019) (lf 3441009) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 9371810776238875213870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108007568553853078) (lf 140204444672183)) (node (node (lf 105014031999119) (lf 6346382602065745772560) (lf 105014031999119) (lf 105014031999119)) (node (lf 7084401006900703232156) (lf 9298167919530025418806) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 942181) (lf 9335178535360133824700)))) (node (node (node (node (lf 1138823) (lf 140204310257855) (lf 1138823) (lf 1138823)) (node (lf 88521357631633) (lf 7084324422609508073488) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823216705583) (lf 1080973874617516096) (lf 69823216705583) (lf 69823216705583)) (lf 7852630117)) (node (node (lf 112709673787531) (lf 3318163) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218149) (lf 9150296715071022415900) (lf 15906218149) (lf 15906218149)) (node (lf 178127595208708) (lf 9298167932724164952142) (lf 178127595208708) (lf 178127595208708)) (lf 139104127590605)) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 8855364983772758523934) (lf 101716973740181) (lf 101716973740181)) (lf 8781650092016033906830) (lf 7852679219)) (node (node (lf 10537361555) (lf 3383707) (lf 10537361555) (lf 10537361555)) (node (lf 16845873339) (lf 9372080992216517935150) (lf 16845873339) (lf 16845873339)) (lf 2056403) (lf 8121131113))) (node (node (node (lf 11074117765) (lf 70927023743041) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454609) (lf 7527091316375616405520) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117039) (lf 9298239982621621616704) (lf 140200686117039) (lf 140200686117039)) (lf 16577847527)) (node (node (lf 17043571204107) (lf 3178773) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221903) (lf 8265006121918684200988) (lf 131403519221903) (lf 131403519221903)) (node (lf 7896134315035445444742) (lf 9298240000213807661152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 69826438094895)) (node (node (lf 1243008891726479364) (lf 3178841) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9002839869819446395028) (lf 7896026213243641315372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1513271053890715664) (lf 13724936101522781798452)) (node (node (lf 103914386186381) (lf 783713199668355102) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 8264979114614571089974) (lf 33539064438813) (lf 33539064438813)) (lf 16980353181) (lf 17114833147))) (node (node (node (lf 7305658333200028598407) (lf 141304359002337) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 89464347826477860477239304) (lf 918844284810657808) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9371806279240076607646) (lf 1135020369217814606) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1925227)) (node (node (lf 113810124972175) (lf 3178785) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 8855220868584682405918) (lf 16174686383) (lf 16174686383)) (node (lf 1679437) (lf 1933420) (lf 1679437) (lf 1679437)) (lf 140203773485263)) (node (node (lf 30238650327047) (lf 3244397) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802505322675) (lf 1144024268058640428) (lf 135802505322675) (lf 135802505322675)) (lf 65426780905495) (lf 69827109511223)) (node (node (lf 34636696838159) (lf 117661167542358) (lf 34636696838159) (lf 34636696838159)) (node (lf 95509714830349899516968988) (lf 9371864823832450269238) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 794657) (lf 141304224719085))) (node (node (node (lf 10403045515) (lf 141303419248833) (lf 10403045515) (lf 10403045515)) (node (lf 12550791341) (lf 9371873810140984098832) (lf 12550791341) (lf 12550791341)) (node (lf 141300197728441) (lf 9150512914241415659596) (lf 141300197728441) (lf 141300197728441)) (lf 110016824881924623630630988)) (node (node (lf 2214731791) (lf 3178813) (lf 2214731791) (lf 2214731791)) (node (lf 92487031319405306755432466) (lf 9298023791147809767454) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 43435743043599) (lf 8657969261)) (node (node (lf 118209782145159) (lf 3228021) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515703) (lf 1117002670428586030) (lf 1515703) (lf 1515703)) (lf 23086235734) (lf 135805995245751)) (node (node (lf 8191210140627843104918) (lf 900805697044971536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 9298276005921082507318) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 843811) (lf 70927023792191))))) (node (node (node (node (node (lf 90117) (lf 115457138711701987074490430) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 6715326490739862650896) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244511) (lf 1008916280176803898) (lf 35738356244511) (lf 35738356244511)) (lf 1925349)) (node (node (lf 1155085) (lf 9482770504547611443392) (lf 1155085) (lf 1155085)) (node (lf 128654538801290) (lf 8855446040869469945872) (lf 128654538801290) (lf 128654538801290)) (node (lf 141300197630113) (lf 9150666036628746534988) (lf 141300197630113) (lf 141300197630113)) (lf 110016824881924623227781164)) (node (node (lf 97316511015053) (lf 3211583) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 1008916278297755678) (lf 133603213631667) (lf 133603213631667)) (lf 113813078204559) (lf 141303419363561)) (node (node (lf 10805764233) (lf 3228023) (lf 10805764233) (lf 10805764233)) (node (lf 1581241) (lf 9371864819434403758126) (lf 1581241) (lf 1581241)) (lf 104576584825608356753915930) (lf 9372063017957968363734))) (node (node (node (lf 1597587) (lf 9445881521099197104318) (lf 1597587) (lf 1597587)) (node (lf 106113677910161) (lf 7084333429808762830864) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216607263) (lf 8855355995265201438784) (lf 69823216607263) (lf 69823216607263)) (lf 16443613413)) (node (node (lf 112711552868493) (lf 3195149) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 9150368772665060474908) (lf 130304007577741) (lf 130304007577741)) (node (lf 1468220762757849094) (lf 9298276019115222040654) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 9298240007368016167084)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8855446048566051340318) (lf 99517816152213) (lf 99517816152213)) (lf 6510206993) (lf 16443662515)) (node (node (lf 12550660251) (lf 3277185) (lf 12550660251) (lf 12550660251)) (node (lf 16845889723) (lf 8265006135112823734324) (lf 16845889723) (lf 16845889723)) (lf 9224371956932425629850) (lf 141303956300009))) (node (node (node (lf 4764852231) (lf 70926889525345) (lf 4764852231) (lf 4764852231)) (node (lf 11611185285) (lf 9297978747454954586128) (lf 11611185285) (lf 11611185285)) (node (lf 105015911243935) (lf 927853686846767180) (lf 105015911243935) (lf 105015911243935)) (lf 15503777959)) (node (node (lf 81605370651179753903570950) (lf 3326229) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16040583343) (lf 8855355975473992138780) (lf 16040583343) (lf 16040583343)) (node (lf 13490503816) (lf 9372063014101892137072) (lf 13490503816) (lf 13490503816)) (lf 110621361578709332299202606)) (node (node (lf 10537312403) (lf 3342681) (lf 10537312403) (lf 10537312403)) (node (lf 65425170161715) (lf 8265006130714777223212) (lf 65425170161715) (lf 65425170161715)) (lf 16443400341) (lf 16980582645)) (node (node (lf 121506572181645) (lf 878307491996762156) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 9150449851752004452406) (lf 68723839311925) (lf 68723839311925)) (lf 15101321375) (lf 17114816699))) (node (node (node (lf 13490004101) (lf 141304358904033) (lf 13490004101) (lf 13490004101)) (node (lf 1908903) (lf 1117002668415320080) (lf 1908903) (lf 1908903)) (node (lf 70922862567457) (lf 1135024767264325718) (lf 70922862567457) (lf 70922862567457)) (lf 1941739)) (node (node (lf 113810124955783) (lf 3326241) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174817457) (lf 7527091324072197799966) (lf 16174817457) (lf 16174817457)) (lf 130305886871693) (lf 140203773255855)) (node (node (lf 10256777044238822162438) (lf 3211631) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 8855446056262632734764) (lf 135802505322663) (lf 135802505322663)) (lf 122609976533143) (lf 113038991888536552793096246)) (node (node (lf 105014166282391) (lf 139651400097918) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399665309) (lf 8265105215404137693238) (lf 103916399665309) (lf 103916399665309)) (lf 123709958095008) (lf 139104664527069)))) (node (node (node (node (lf 155655) (lf 141304358953151) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 7600770206279531741200) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956087) (lf 8855446063959214129210) (lf 69823350956087) (lf 69823350956087)) (lf 1990887)) (node (node (lf 80999653353768227677749252) (lf 3195139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 9150666003643397701648) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602264933595480224) (lf 9372062994310682837068) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 130307900154029)) (node (node (lf 97317584773261) (lf 3326271) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376486105234) (lf 1144024267119116318) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 131405532684431) (lf 1153054011731837160)) (node (node (lf 87970997764232) (lf 3342711) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638710399027) (lf 8855446057362144362542) (lf 34638710399027) (lf 34638710399027)) (lf 2056413) (lf 9372063017957162926262))) (node (node (node (lf 1409392645) (lf 70927023841401) (lf 1409392645) (lf 1409392645)) (node (lf 15100813469) (lf 8855220860888101011472) (lf 15100813469) (lf 15100813469)) (node (lf 96114251527134608856825886) (lf 8855365002464456196160) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1892455)) (node (node (lf 6346382602072256233604) (lf 3326221) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 8264952078723155656732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118211393167559) (lf 9150593984532266614870) (lf 118211393167559) (lf 118211393167559)) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 3539279) (lf 10403111059) (lf 10403111059)) (node (lf 134702859493557) (lf 9298239963929923944478) (lf 134702859493557) (lf 134702859493557)) (lf 7583932433) (lf 16846315699)) (node (node (lf 33537319477269) (lf 927820693310300176) (lf 33537319477269) (lf 33537319477269)) (node (lf 1548349) (lf 1135017069340753972) (lf 1548349) (lf 1548349)) (lf 16980386013) (lf 1153058410315284712))) (node (node (node (lf 13355786375) (lf 70926621089857) (lf 13355786375) (lf 13355786375)) (node (lf 12282355879) (lf 900825488254566416) (lf 12282355879) (lf 12282355879)) (node (lf 140200551833775) (lf 1117004871196672076) (lf 140200551833775) (lf 140200551833775)) (lf 16175145189)) (node (node (lf 81605370723245044522893318) (lf 3277079) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458745999) (lf 6715389548831227346974) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302231115) (lf 1212436) (lf 5302231115) (lf 5302231115)) (lf 132507192090799)) (node (node (lf 1286293) (lf 3195235) (lf 1286293) (lf 1286293)) (node (lf 101717107957911) (lf 9371810775139363586092) (lf 101717107957911) (lf 101717107957911)) (lf 16376283284) (lf 16980549813)) (node (node (lf 8117414155484147122316) (lf 927848738507571264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33538661785629) (lf 963880283634581558) (lf 33538661785629) (lf 33538661785629)) (lf 17114587343) (lf 70926889558125))) (node (node (node (lf 1138699) (lf 141304224751841) (lf 1138699) (lf 1138699)) (node (lf 1515697) (lf 9150503874056812068880) (lf 1515697) (lf 1515697)) (node (lf 106115691421857) (lf 1135030264822464608) (lf 106115691421857) (lf 106115691421857)) (lf 2056427)) (node (node (lf 7600842263877932630150) (lf 3506477) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 8855256897381701435422) (lf 32439284441139) (lf 32439284441139)) (lf 129756131049612) (lf 9372026984762365821102)) (node (node (lf 12282224791) (lf 3309935) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7600923345159537033262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 999917328870719638) (lf 136905775538359)) (node (node (lf 122608365609119) (lf 1117005970372755534) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472885) (lf 9371909859828724056118) (lf 139101174472885) (lf 139101174472885)) (lf 140752589652128) (lf 9445872513900345131196)))) (node (node (node (node (lf 1138821) (lf 140204578889919) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225552) (lf 9150296708473952649232) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148511) (lf 927851487286640704) (lf 34638576148511) (lf 34638576148511)) (lf 1990851)) (node (node (lf 81000834017453136196747268) (lf 3260675) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686285) (lf 9372062961325334003728) (lf 11879686285) (lf 11879686285)) (node (lf 1728707) (lf 9371909873022863589454) (lf 1728707) (lf 1728707)) (lf 139104396091597)) (node (node (lf 792721505079378056) (lf 3178821) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 64325524299827) (lf 9371864810638310735902) (lf 64325524299827) (lf 64325524299827)) (lf 1071970524325265550) (lf 1153054011597586608)) (node (node (lf 101165808386184) (lf 3391869) (lf 101165808386184) (lf 101165808386184)) (node (lf 138001528627387) (lf 9372026949020989390894) (lf 138001528627387) (lf 138001528627387)) (lf 2056415) (lf 8121147509))) (node (node (node (lf 9463472261) (lf 70927023808625) (lf 9463472261) (lf 9463472261)) (node (lf 12953329809) (lf 9297969740255699828752) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405487) (lf 8855446067257749012544) (lf 106115691405487) (lf 106115691405487)) (lf 16040927463)) (node (node (lf 7527046286980775231620) (lf 3260687) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702671) (lf 9150404801462079504412) (lf 11879702671) (lf 11879702671)) (node (lf 127008023109831) (lf 9298276023513268551766) (lf 127008023109831) (lf 127008023109831)) (lf 62129856700463)) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1513271052682756112) (lf 112434676557187077582389300)) (node (node (lf 85837127663781805736280076) (lf 878307490923020316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 9150593965840568942644) (lf 33539064504365) (lf 33539064504365)) (lf 1810589) (lf 1153058410315186360))) (node (node (node (lf 11208417415) (lf 116061638510497148659695680) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652230) (lf 8855301925681393827856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9371810785588751548574) (lf 1008919579651211342) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16175145161)) (node (node (lf 96216999387271) (lf 3473693) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702701) (lf 7084333437505344225310) (lf 11879702701) (lf 11879702701)) (node (lf 15772278987) (lf 1540156) (lf 15772278987) (lf 15772278987)) (lf 140203907735759)) (node (node (lf 12147925125) (lf 3342691) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 1008916279237279788) (lf 135802102669463) (lf 135802102669463)) (lf 7986667591) (lf 66528440377431)) (node (node (lf 34636831121431) (lf 112163609403468) (lf 34636831121431) (lf 34636831121431)) (node (lf 95507501207548606221221916) (lf 8265060179407863906358) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 794719) (lf 114852675792889672121417788))) (node (node (node (lf 10403029131) (lf 141303956250849) (lf 10403029131) (lf 10403029131)) (node (lf 1908921) (lf 8855364976076177129488) (lf 1908921) (lf 1908921)) (node (lf 141300197744817) (lf 1135043458961997944) (lf 141300197744817) (lf 141300197744817)) (lf 68727060930661)) (node (node (lf 1187857) (lf 3277107) (lf 1187857) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 7600923336363444011038) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7449731143) (lf 70926084202605)) (node (node (lf 118208171532435) (lf 3482023) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 918844286823923758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798001593970114710) (lf 136905775308983)) (node (node (lf 122606218043535) (lf 6420169578360718196752) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 9371954895824997842998) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 827427) (lf 9445872510601273245884)))) (node (node (node (node (lf 1204359) (lf 140203773386943) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 900814493138124816) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216705567) (lf 1117002671636545600) (lf 69823216705567) (lf 69823216705567)) (lf 893029)) (node (node (lf 86321394720901) (lf 3326211) (lf 86321394720901) (lf 86321394720901)) (node (lf 12684992653) (lf 7084324429206577840156) (lf 12684992653) (lf 12684992653)) (node (lf 21744091140) (lf 9371954909019137376334) (lf 21744091140) (lf 21744091140)) (lf 139104127590573)) (node (node (lf 3422724115) (lf 3293509) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 9150512888952648220702) (lf 134702591025331) (lf 134702591025331)) (lf 6510207053) (lf 7986896947)) (node (node (lf 10537361547) (lf 3408255) (lf 10537361547) (lf 10537361547)) (node (lf 12819325107) (lf 7896026217641687826484) (lf 12819325107) (lf 12819325107)) (lf 1728667) (lf 8121131065))) (node (node (node (lf 11074183301) (lf 70927023611969) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624773776) (lf 7600878292670588829712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200686117023) (lf 9372026958916594040896) (lf 140200686117023) (lf 140200686117023)) (lf 16040911047)) (node (node (lf 25840603766799) (lf 3195157) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 8855301932278463594524) (lf 12819226791) (lf 12819226791)) (node (lf 8486430125394151096454) (lf 9372026976508780085344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110621361578709332567834702)) (node (node (lf 1243022086335799314) (lf 3211609) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9002857884217955877012) (lf 900825490133614636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1761491) (lf 13724936103172250566708)) (node (node (lf 88521223348365) (lf 109964250300446) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860077) (lf 8855274924974350483510) (lf 68723570860077) (lf 68723570860077)) (lf 6375989279) (lf 16980599019))) (node (node (node (lf 9731907719) (lf 141304359002305) (lf 9731907719) (lf 9731907719)) (node (lf 1368229) (lf 927851484065415184) (lf 1368229) (lf 1368229)) (node (lf 1581121) (lf 1144027568472571982) (lf 1581121) (lf 1581121)) (lf 7449976939)) (node (node (lf 113811198713999) (lf 3211553) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953460909) (lf 9150368773764572102686) (lf 12953460909) (lf 12953460909)) (node (lf 893005) (lf 1949806) (lf 893005) (lf 893005)) (lf 140203773485231)) (node (node (lf 47832447049751) (lf 3260781) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 7600977387255553949740) (lf 100617327796375) (lf 100617327796375)) (lf 135804116164807) (lf 66528440148023)) (node (node (lf 86441664234464075638292494) (lf 123158725681248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 106115557187765) (lf 7896134305132256542774) (lf 106115557187765) (lf 106115557187765)) (lf 8657838113) (lf 141304224719069))) (node (node (node (lf 1171595) (lf 9482770506747171700960) (lf 1171595) (lf 1171595)) (node (lf 15772115117) (lf 8265105194513416765456) (lf 15772115117) (lf 15772115117)) (node (lf 106115557105825) (lf 8855401037858544992332) (lf 106115557105825) (lf 106115557105825)) (lf 110016824881924623630630956)) (node (node (lf 3288473615) (lf 3195197) (lf 3288473615) (lf 3288473615)) (node (lf 92487031319406406267060242) (lf 9371810767442782191646) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 52232104501263) (lf 111225898279995991999184944)) (node (node (lf 7896026205551422750854) (lf 3277173) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 1135017068938100782) (lf 16711622839) (lf 16711622839)) (lf 189124053827670) (lf 140204310323415)) (node (node (lf 8191210140627843104910) (lf 7526974222785304559632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808193998979228) (lf 9372062982216054931510) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 942187) (lf 70927023726655))))) (node (node (node (node (node (lf 155653) (lf 141304358985975) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 7084261372214724771856) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956091) (lf 8855355991966666555450) (lf 69823350956091) (lf 69823350956091)) (lf 1990885)) (node (node (lf 24740152582149) (lf 9482761497348356702400) (lf 24740152582149) (lf 24740152582149)) (node (lf 128655344107658) (lf 9150593946049359642640) (lf 128655344107658) (lf 128655344107658)) (node (lf 7121298999747529801888) (lf 9298239989218691383372) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 132507057873101)) (node (node (lf 88520417992841) (lf 3244351) (lf 88520417992841) (lf 88520417992841)) (node (lf 837769598330101906) (lf 1080973872335814686) (lf 837769598330101906) (lf 837769598330101906)) (lf 131405532717199) (lf 141303419363505)) (node (node (lf 12416458903) (lf 3252619) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 8265069182209072152622) (lf 16711688377) (lf 16711688377)) (lf 1827037) (lf 9372063017957968363702))) (node (node (node (lf 873778601320824964) (lf 9445881518900173848766) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 123705863954577) (lf 900815592649768976) (lf 123705863954577) (lf 123705863954577)) (node (lf 96111964126363120197550110) (lf 9150503900445091135552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676901)) (node (node (lf 112710479093893) (lf 3244301) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 9371729701549977747484) (lf 103915460010125) (lf 103915460010125)) (node (lf 1468229558850871302) (lf 9372062995410194464846) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 3260743) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 9150593953745941037086) (lf 134702322573477) (lf 134702322573477)) (lf 7583948817) (lf 16846348531)) (node (node (lf 6862900449933387776138) (lf 878288798419763216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550824091) (lf 918844287226576948) (lf 12550824091) (lf 12550824091)) (lf 8389369885) (lf 141303956299961))) (node (node (node (lf 4764917767) (lf 70926889525313) (lf 4764917767) (lf 4764917767)) (node (lf 15369412773) (lf 9371765723749927010320) (lf 15369412773) (lf 15369412773)) (node (lf 140200551866543) (lf 963882483865796684) (lf 140200551866543) (lf 140200551866543)) (lf 16175145191)) (node (node (lf 81605370723237347941498886) (lf 3162391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16040452239) (lf 8855364982673246896156) (lf 16040452239) (lf 16040452239)) (node (lf 127556839325832) (lf 9372081028500401651824) (lf 127556839325832) (lf 127556839325832)) (lf 110621361574202983892762670)) (node (node (lf 1220755) (lf 3359067) (lf 1220755) (lf 1220755)) (node (lf 65424633258007) (lf 8855301941074556616748) (lf 65424633258007) (lf 65424633258007)) (lf 16443482261) (lf 16712114405)) (node (node (lf 6936696433977169445004) (lf 109964250431534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221912093) (lf 9371810780636921724982) (lf 35738221912093) (lf 35738221912093)) (lf 14967038159) (lf 16846315707))) (node (node (node (lf 1187977) (lf 141304358904001) (lf 1187977) (lf 1187977)) (node (lf 1450149) (lf 7600977371862391160848) (lf 1450149) (lf 1450149)) (node (lf 96718788228421268288241696) (lf 1144031966519083094) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846282987)) (node (node (lf 113811198828687) (lf 3162407) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 7600878300367170224158) (lf 16174686353) (lf 16174686353)) (lf 130306960629901) (lf 9372026984762366017742)) (node (node (lf 10256777044239291965446) (lf 3244399) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 7896026214343152943150) (lf 135802505322647) (lf 135802505322647)) (lf 135804653068439) (lf 113039213253971785714155574)) (node (node (lf 122606352326807) (lf 927853678659469347) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 8855401025763917086774) (lf 139100906021037) (lf 139100906021037)) (lf 1153045214564941984) (lf 139104664527037)))) (node (node (node (node (lf 155659) (lf 141304358887647) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 7895918111459421437968) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356146207) (lf 9150593969139103825978) (lf 35738356146207) (lf 35738356146207)) (lf 1892547)) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532865974057410572) (lf 9298239956233342550032) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 9445602264933327044768) (lf 9372081008709192351820) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104396091621)) (node (node (lf 720655664502898824) (lf 3350935) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376620322962) (lf 8855355976573503766558) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 131406606491791) (lf 1085498367919587504)) (node (node (lf 101165808402580) (lf 3449251) (lf 101165808402580) (lf 101165808402580)) (node (lf 105016045559987) (lf 9150593962542034059310) (lf 105016045559987) (lf 105016045559987)) (lf 1810587) (lf 9372058511608756486326))) (node (node (node (lf 106501) (lf 70927023841393) (lf 106501) (lf 106501)) (node (lf 106113677893777) (lf 9371729694952907980816) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251527134608588390430) (lf 9150512907644345892928) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 7986864231)) (node (node (lf 7526974222789667537028) (lf 3162383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 9297969746852769595420) (lf 1433647) (lf 1433647)) (node (lf 127007486189767) (lf 9298167937122211463254) (lf 127007486189767) (lf 127007486189767)) (lf 1957999)) (node (node (lf 12013723795) (lf 3178833) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 9372062969021915398174) (lf 134702591025301) (lf 134702591025301)) (lf 7584096273) (lf 2007157)) (node (node (lf 33537319477261) (lf 927848735286345744) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026805) (lf 8265069185507607035956) (lf 35738222026805) (lf 35738222026805)) (lf 15101304989) (lf 9445854497302812360888))) (node (node (node (lf 10134610055) (lf 70926620958785) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 7527136352371890192400) (lf 15503581351) (lf 15503581351)) (node (lf 140200551833759) (lf 1135019269706186828) (lf 140200551833759) (lf 140200551833759)) (lf 16712016101)) (node (node (lf 96216999387275) (lf 3293463) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 7084324430306089467934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893214411) (lf 1228822) (lf 13893214411) (lf 13893214411)) (lf 140203907735783)) (node (node (lf 1220741) (lf 3228003) (lf 1220741) (lf 1220741)) (node (lf 135802102669491) (lf 918844286689706028) (lf 135802102669491) (lf 135802102669491)) (lf 134155184259220) (lf 16443547829)) (node (node (lf 8117414157133615890572) (lf 1008913531800387648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 1008916279908368438) (lf 68723570810925) (lf 68723570810925)) (lf 14966972575) (lf 70926889558077))) (node (node (node (lf 1006739467) (lf 141304224751809) (lf 1006739467) (lf 1006739467)) (node (lf 1450121) (lf 9298077826646756917264) (lf 1450121) (lf 1450121)) (node (lf 141300197744829) (lf 1144037464077221984) (lf 141300197744829) (lf 141300197744829)) (lf 1925323)) (node (node (lf 7600842271574581174410) (lf 3162419) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 30240126951443) (lf 9150404802561591132190) (lf 30240126951443) (lf 30240126951443)) (lf 1062970472097464460) (lf 9372026984762097385646)) (node (node (lf 14429708439) (lf 3342703) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1108007568553951382) (lf 140204444672231)) (node (node (lf 87421577519247) (lf 1144027568137027662) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472877) (lf 8855446061760190873654) (lf 139101174472877) (lf 139101174472877)) (lf 843877) (lf 9445872513900345000124)))) (node (node (node (node (lf 1204357) (lf 140204310388959) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516209168) (lf 9297870661063897497616) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823216705591) (lf 963880284305670208) (lf 69823216705591) (lf 69823216705591)) (lf 1089999768121016514)) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906250925) (lf 6420178592157042720796) (lf 15906250925) (lf 15906250925)) (node (lf 21744091212) (lf 8855446074954330406990) (lf 21744091212) (lf 21744091212)) (lf 139104396091565)) (node (node (lf 792721505079361672) (lf 3195205) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 64324987412501) (lf 7896134291938117009438) (lf 64324987412501) (lf 64324987412501)) (lf 1071978770998050958) (lf 1990771)) (node (node (lf 2080612379) (lf 3416479) (lf 2080612379) (lf 2080612379)) (node (lf 12685107379) (lf 9298276001523035996206) (lf 12685107379) (lf 12685107379)) (lf 1826971) (lf 8658034807))) (node (node (node (lf 10000343173) (lf 70927023808609) (lf 10000343173) (lf 10000343173)) (node (lf 15100813457) (lf 9371756716550672252944) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372719) (lf 9150593972437638709312) (lf 106115691372719) (lf 106115691372719)) (lf 16577798375)) (node (node (lf 7527046286980976582788) (lf 3293455) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16040468655) (lf 900825489059872796) (lf 16040468655) (lf 16040468655)) (node (lf 118211393151111) (lf 9372062999808240975958) (lf 118211393151111) (lf 118211393151111)) (lf 61030076637231)) (node (node (lf 1220629) (lf 3293521) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 900818893063749676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12396716473472877428752) (lf 13724936103172250681396)) (node (node (lf 86322065875085) (lf 109964250284060) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 9298167918430513791028) (lf 33539064504349) (lf 33539064504349)) (lf 16980353229) (lf 1153058410180968632))) (node (node (node (lf 13355901063) (lf 116061638510497148122693696) (lf 13355901063) (lf 13355901063)) (node (lf 466993) (lf 9298023783451228373008) (lf 466993) (lf 466993)) (node (lf 9371810785588751483038) (lf 1080977173689270350) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16712016073)) (node (node (lf 113809185431687) (lf 3490077) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460911) (lf 900815593589293086) (lf 12953460911) (lf 12953460911)) (node (lf 13893197963) (lf 1556542) (lf 13893197963) (lf 13893197963)) (lf 140203907735727)) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1080973873275338796) (lf 105015642841255) (lf 105015642841255)) (lf 5839052823) (lf 66528440377399)) (node (node (lf 34636831121423) (lf 113263120072739) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714830349899919687724) (lf 8855355989767643299894) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 794717) (lf 139105067245805))) (node (node (node (lf 1155211) (lf 141303956250817) (lf 1155211) (lf 1155211)) (node (lf 1908873) (lf 9150512881256066826256) (lf 1908873) (lf 1908873)) (node (lf 141300197744801) (lf 1144050658216755320) (lf 141300197744801) (lf 141300197744801)) (lf 68727060930637)) (node (node (lf 18143082831885) (lf 3309875) (lf 18143082831885) (lf 18143082831885)) (node (lf 92487031319406406334308386) (lf 8265006123018195828766) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 5302181903) (lf 7584211053)) (node (node (lf 100615985488007) (lf 3178869) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 927851486078681134) (lf 12416639157) (lf 12416639157)) (lf 8120967255) (lf 140204310421719)) (node (node (lf 7010483411371519295630) (lf 6641530507245635469328) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 9298239977124063477814) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 876647) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 9445881521099734106334) (lf 1597575) (lf 1597575)) (node (lf 10805829777) (lf 7527046280379342618640) (lf 10805829777) (lf 10805829777)) (node (lf 34638307647519) (lf 1135017070146060352) (lf 34638307647519) (lf 34638307647519)) (lf 958565)) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906349229) (lf 7600842270470639566876) (lf 15906349229) (lf 15906349229)) (node (lf 178127595208708) (lf 9150666037728258162766) (lf 178127595208708) (lf 178127595208708)) (lf 130307497500845)) (node (node (lf 3422740499) (lf 3342661) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995749) (lf 9298086841542593069086) (lf 103915996995749) (lf 103915996995749)) (lf 7583948877) (lf 16577896691)) (node (node (lf 12550643867) (lf 3178881) (lf 12550643867) (lf 12550643867)) (node (lf 105015911276699) (lf 7084387492795500675124) (lf 105015911276699) (lf 105015911276699)) (lf 2056395) (lf 141303956300021))) (node (node (node (lf 738671712145571973) (lf 70926889590897) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 417827) (lf 7896026197850478526480) (lf 417827) (lf 417827)) (node (lf 105015911309487) (lf 9298276011418640646208) (lf 105015911309487) (lf 105015911309487)) (lf 16040911015)) (node (node (lf 43432789811215) (lf 3227925) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 918844285615964188) (lf 11745419407) (lf 11745419407)) (node (lf 8486466154191170060422) (lf 9298276029010826690656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 110621361578709332567834670)) (node (node (lf 1243022085866012676) (lf 3227993) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424645268) (lf 7527136367765052981292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1990867) (lf 139104933028083)) (node (node (lf 103914654638229) (lf 927848736225869854) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 7896071254737473241142) (lf 68723570860061) (lf 68723570860061)) (lf 15101321431) (lf 16980598971))) (node (node (node (lf 1122439) (lf 141304358969585) (lf 1122439) (lf 1122439)) (node (lf 1450151) (lf 963880281084444688) (lf 1450151) (lf 1450151)) (node (lf 35738356260897) (lf 1008923977697722454) (lf 35738356260897) (lf 35738356260897)) (lf 16040960235)) (node (node (lf 96217938911371) (lf 3244321) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (node (lf 630797) (lf 1998964) (lf 630797) (lf 630797)) (lf 131407411798191)) (node (node (lf 10256632915856606773254) (lf 3309933) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968418983) (lf 8265060173910305767468) (lf 135801968418983) (lf 135801968418983)) (lf 118211661586583) (lf 113039213253971786519593046)) (node (node (lf 88521357615255) (lf 131954818703472) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187757) (lf 8265069186607118663734) (lf 106115557187757) (lf 106115557187757)) (lf 8657838113) (lf 141304224719037))) (node (node (node (lf 13624270987) (lf 9482770506747171700928) (lf 13624270987) (lf 13624270987)) (node (lf 15772115119) (lf 8855401004873196158992) (lf 15772115119) (lf 15772115119)) (node (lf 141300197728433) (lf 9150548943038434689100) (lf 141300197728433) (lf 141300197728433)) (lf 110016382146554406048989228)) (node (node (lf 2214731789) (lf 3244349) (lf 2214731789) (lf 2214731789)) (node (lf 102816619602099) (lf 918844285750181918) (lf 102816619602099) (lf 102816619602099)) (lf 61028197523471) (lf 132507192107241)) (node (node (lf 10805764245) (lf 3342709) (lf 10805764245) (lf 10805764245)) (node (lf 12953526453) (lf 1144024268192858158) (lf 12953526453) (lf 12953526453)) (lf 23086432342) (lf 140204310323383)) (node (node (lf 8191210140627843072142) (lf 7600761199080276983824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 900825491073138746) (lf 1564735) (lf 1564735)) (lf 942115) (lf 69826975227967))))) (node (node (node (node (node (lf 286725) (lf 141304358953199) (lf 286725) (lf 286725)) (node (lf 35736342749201) (lf 900806796556615696) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356211759) (lf 8265069188806141919290) (lf 35738356211759) (lf 35738356211759)) (lf 1876163)) (node (node (lf 24740957921293) (lf 3162371) (lf 24740957921293) (lf 24740957921293)) (node (lf 128655344124042) (lf 9298167898639304491024) (lf 128655344124042) (lf 128655344124042)) (node (lf 9445602264933595545776) (lf 9372026965513663807564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057873069)) (node (node (lf 97317584773263) (lf 3277119) (lf 97317584773263) (lf 97317584773263)) (node (lf 1089973376620331187) (lf 1117002669354844190) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 131406606491847) (lf 141303419347177)) (node (node (lf 10805747849) (lf 3277175) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 8855364992568851546158) (lf 2039993) (lf 2039993)) (lf 1810643) (lf 9372063017957968232630))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 7527055287578597376016) (lf 10805813393) (lf 10805813393)) (node (lf 96114251527134608856891438) (lf 9371864829330008408128) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16443547813)) (node (node (lf 112711552835717) (lf 3260685) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 6715425576528734748700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1468229559387742214) (lf 9372081009808703979598) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 3293511) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 9298167906335885885470) (lf 134702322573461) (lf 134702322573461)) (lf 7584096333) (lf 16577880275)) (node (node (lf 1286173) (lf 878307490117713936) (lf 1286173) (lf 1286173)) (node (lf 16845856947) (lf 927851486481334324) (lf 16845856947) (lf 16845856947)) (lf 1843421) (lf 141303956283625))) (node (node (node (lf 9597689991) (lf 70926889394241) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682631049348) (lf 7527109330774125920272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551866527) (lf 1008918480139583564) (lf 140200551866527) (lf 140200551866527)) (lf 16712016103)) (node (node (lf 81605370723245044590043146) (lf 3211543) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131404458746023) (lf 8855446047466539712540) (lf 131404458746023) (lf 131404458746023)) (node (lf 127556839325832) (lf 1146892) (lf 127556839325832) (lf 127556839325832)) (lf 140203907735787)) (node (node (lf 12147925139) (lf 3318163) (lf 12147925139) (lf 12147925139)) (node (lf 65425170161687) (lf 9150449846254446313516) (lf 65425170161687) (lf 65425170161687)) (lf 16376365266) (lf 16712114357)) (node (node (lf 8117414157133615939732) (lf 927848737299611694) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311917) (lf 918844287360794678) (lf 68723839311917) (lf 68723839311917)) (lf 17114587351) (lf 2072701))) (node (node (node (lf 13490069641) (lf 141304358772929) (lf 13490069641) (lf 13490069641)) (node (lf 1351817) (lf 8265060158517142978576) (lf 1351817) (lf 1351817)) (node (lf 96718788228421268288176160) (lf 1080987069293920352) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16040943819)) (node (node (lf 6420178585566483398790) (lf 3424553) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8855301943827497320592) (lf 7896026205547059920926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129757137707210) (lf 9372026984762366017710)) (node (node (lf 84023517546408279781031942) (lf 3260783) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 900822191732899886) (lf 135801968320663) (lf 135801968320663)) (lf 135804116066455) (lf 113039213249465437307715638)) (node (node (lf 105014166282383) (lf 1080976068271767587) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 9150548930943806783542) (lf 139100906021021) (lf 139100906021021)) (lf 1153045214564941984) (lf 139104664395965)))) (node (node (node (node (lf 9518673074317735018500) (lf 141304358887615) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 10625756950164884652048) (lf 8264852992934283558928) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956079) (lf 9371954898024021098554) (lf 69823350956079) (lf 69823350956079)) (lf 1990891)) (node (node (lf 81000834017446539126980612) (lf 3227907) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532865973856010252) (lf 9372026932528314974224) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (lf 132507057823949)) (node (node (lf 792713258540826760) (lf 3375425) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (lf 1071978770998051014) (lf 1153054011731837104)) (node (node (lf 101165137297544) (lf 3187075) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819341499) (lf 9371954891426951331886) (lf 12819341499) (lf 12819341499)) (lf 1827027) (lf 2039929))) (node (node (node (lf 172037) (lf 70927023841377) (lf 172037) (lf 172037)) (node (lf 123705863938193) (lf 8264952072126085890064) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251522628260181950494) (lf 9298086860234290741312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7449927751)) (node (node (lf 7527046280383705464964) (lf 3211535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61027123585039) (lf 7896026204447548293148) (lf 61027123585039) (lf 61027123585039)) (node (lf 113812943986823) (lf 9371954913417183887446) (lf 113812943986823) (lf 113812943986823)) (lf 69826572574799)) (node (node (lf 14161207443) (lf 3211601) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 7527055302971760164908) (lf 103915996881045) (lf 103915996881045)) (lf 1513271053890732108) (lf 68727597867061)) (node (node (lf 33537050976269) (lf 1008913528579162128) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 9150512901047276126260) (lf 35738222026797) (lf 35738222026797)) (lf 1810637) (lf 1153058410315284664))) (node (node (node (lf 11208351879) (lf 70926084087873) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 7600923328666862616592) (lf 12282290311) (lf 12282290311)) (node (lf 7084410014100092207262) (lf 1144026468960944204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15638241481)) (node (node (lf 113809185431691) (lf 3326231) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477613) (lf 8264916051025648255006) (lf 4362477613) (lf 4362477613)) (node (lf 15772262603) (lf 1310752) (lf 15772262603) (lf 15772262603)) (lf 132507192058063)) (node (node (lf 1482901) (lf 3260771) (lf 1482901) (lf 1482901)) (node (lf 105015777091735) (lf 927851485944463404) (lf 105015777091735) (lf 105015777091735)) (lf 16376365204) (lf 9298276040563618513076)) (node (node (lf 1302559) (lf 1135014321366990912) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1144024268729729078) (lf 68723570810909) (lf 68723570810909)) (lf 17114587295) (lf 70926889492541))) (node (node (node (lf 1812062219) (lf 141304224686305) (lf 1812062219) (lf 1812062219)) (node (lf 1908913) (lf 9371864802941729341456) (lf 1908913) (lf 1908913)) (node (lf 106115691389089) (lf 1117024662405972080) (lf 106115691389089) (lf 106115691389089)) (lf 1941613)) (node (node (lf 7600842271574581174406) (lf 3195187) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 63225610018867) (lf 8264979101420431556638) (lf 63225610018867) (lf 63225610018867)) (lf 129757137707148) (lf 9372022478413690945710)) (node (node (lf 14429905047) (lf 3375473) (lf 14429905047) (lf 14429905047)) (node (lf 9076626847213796245654) (lf 9298023799943902789678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1108003719927611542) (lf 140204444672215)) (node (node (lf 105014032031887) (lf 1144052852273938467) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 9150593966940080570422) (lf 139101174472861) (lf 139101174472861)) (lf 876645) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597573) (lf 140204310388927) (lf 1597573) (lf 1597573)) (node (lf 10805829789) (lf 9371657637358869921808) (lf 10805829789) (lf 10805829789)) (node (lf 34638576082975) (lf 1008916280579457088) (lf 34638576082975) (lf 34638576082975)) (lf 1876069)) (node (node (lf 95117487743115) (lf 3293443) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611185293) (lf 8264852999531353325596) (lf 11611185293) (lf 11611185293)) (node (lf 21743894532) (lf 9150593980134220103758) (lf 21743894532) (lf 21743894532)) (lf 132507057627309)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 8265069173412979130398) (lf 64325524299797) (lf 64325524299797)) (lf 1071978770998018190) (lf 7986913395)) (node (node (lf 10671595675) (lf 3359103) (lf 10671595675) (lf 10671595675)) (node (lf 12685107355) (lf 9372062977818008420398) (lf 12685107355) (lf 12685107355)) (lf 1728715) (lf 8658034805))) (node (node (node (lf 10000375941) (lf 70927023808577) (lf 10000375941) (lf 10000375941)) (node (lf 15101075617) (lf 6863008529720864587792) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117047) (lf 9371954901322555981888) (lf 140200686117047) (lf 140200686117047)) (lf 15638257863)) (node (node (lf 1171471) (lf 3326223) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 7600923335263932383260) (lf 131404458762415) (lf 131404458762415)) (node (lf 8486466157489772093634) (lf 9150666047623862812768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826438291535)) (node (node (lf 10182836931262867980292) (lf 3342673) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 900819992575393836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1513271053890732048) (lf 13724918087124272316468)) (node (node (lf 103914386186389) (lf 927827290380066844) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 7896044233139708969014) (lf 68723570860085) (lf 68723570860085)) (lf 14832738461) (lf 8523849851))) (node (node (node (lf 13356032135) (lf 116061638501487749844697152) (lf 13356032135) (lf 13356032135)) (node (lf 860217) (lf 9371810759746200797200) (lf 860217) (lf 860217)) (node (lf 9371810785588483047582) (lf 1117005970708299854) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9150666052579048063176)) (node (node (lf 96217938927759) (lf 3522847) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 8634004080183119200394) (lf 1622086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507191861423)) (node (node (lf 47830836371475) (lf 3195245) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642841239) (lf 1135017068803883052) (lf 105015642841239) (lf 105015642841239)) (lf 7986667543) (lf 69827109511255)) (node (node (lf 34636696870927) (lf 113263121031246) (lf 34636696870927) (lf 34636696870927)) (node (lf 95509714816837451367415836) (lf 9150503894947532996662) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1056865) (lf 139105067180221))) (node (node (node (lf 13624254603) (lf 141303956119745) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009300832780424) (lf 9298086833846011674640) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 106115557171361) (lf 8855365009061525962828) (lf 106115557171361) (lf 106115557171361)) (lf 68727060930605)) (node (node (lf 1140973581) (lf 3326259) (lf 1140973581) (lf 1140973581)) (node (lf 92487031301390908245950482) (lf 8855301933377975222302) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7449731087) (lf 8657969263)) (node (node (lf 118209782210711) (lf 3195253) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 1008916279371497518) (lf 12953526455) (lf 12953526455)) (lf 189124053827670) (lf 140204310421687)) (node (node (lf 8191075032088930599054) (lf 7084252365015470014480) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401632412) (lf 9372026953419035902006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 942183) (lf 70927023792239)))) (node (node (node (node (lf 1204363) (lf 9445881521099734106302) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 8855211853688846254096) (lf 12953329823) (lf 12953329823)) (node (lf 69823216672815) (lf 1144024269400817728) (lf 69823216672815) (lf 69823216672815)) (lf 15906709733)) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 7895990175650529263644) (lf 15906218125) (lf 15906218125)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (lf 139104127393965)) (node (node (lf 3422773267) (lf 3162439) (lf 3422773267) (lf 3422773267)) (node (lf 103915996995733) (lf 8265105202209998159902) (lf 103915996995733) (lf 103915996995733)) (lf 5302231057) (lf 16846332147)) (node (node (lf 10671579283) (lf 3211649) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610995) (lf 8264979113515059462196) (lf 138001528610995) (lf 138001528610995)) (lf 1663131) (lf 136905775554793))) (node (node (node (lf 1105927) (lf 70926889590881) (lf 1105927) (lf 1105927)) (node (lf 3557138469) (lf 8264961079325340647440) (lf 3557138469) (lf 3557138469)) (node (lf 105015911309471) (lf 9372062987713613070400) (lf 105015911309471) (lf 105015911309471)) (lf 16577781959)) (node (node (lf 43433863667727) (lf 3277077) (lf 43433863667727) (lf 43433863667727)) (node (lf 16040452263) (lf 927851484870721564) (lf 16040452263) (lf 16040452263)) (node (lf 8486466157489704943750) (lf 9372063005305799114848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110620845065368920025317422)) (node (node (lf 10182836931262867980292) (lf 3277145) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 7600923344060025405484) (lf 1499191) (lf 1499191)) (lf 1728659) (lf 16712114419)) (node (node (lf 103914654638221) (lf 1008913529518686238) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 8265006136212335362102) (lf 35738221977645) (lf 35738221977645)) (lf 15101321423) (lf 17114816755))) (node (node (node (lf 13490004103) (lf 141304358969569) (lf 13490004103) (lf 13490004103)) (node (lf 1515687) (lf 1008916277358231568) (lf 1515687) (lf 1515687)) (node (lf 70922862583869) (lf 1080981571735781462) (lf 70922862583869) (lf 70922862583869)) (lf 16846266603)) (node (node (lf 113810124955787) (lf 3277089) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 9371729702649489375262) (lf 16174686381) (lf 16174686381)) (node (lf 7315496973) (lf 2015350) (lf 7315496973) (lf 7315496973)) (lf 140203773452495)) (node (node (lf 10256777031044682629126) (lf 3342701) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968418967) (lf 8855355984270085161004) (lf 135801968418967) (lf 135801968418967)) (lf 135804116164759) (lf 113039213253971786519593014)) (node (node (lf 105014166282395) (lf 136352865214584) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472891) (lf 8855364996966898057270) (lf 139101174472891) (lf 139101174472891)) (lf 141302345474209) (lf 141304224653533))) (node (node (node (lf 1269899) (lf 9482770506747171569856) (lf 1269899) (lf 1269899)) (node (lf 102266259734666) (lf 9150548910053085855760) (lf 102266259734666) (lf 102266259734666)) (node (lf 141300197728417) (lf 8855446073854818779212) (lf 141300197728417) (lf 141300197728417)) (lf 110016824881924623630434348)) (node (node (lf 79724190736521) (lf 3326269) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 927851485004939294) (lf 102816485367955) (lf 102816485367955)) (lf 100949364644899552838074382) (lf 141303419363565)) (node (node (lf 10134659209) (lf 3162487) (lf 10134659209) (lf 10134659209)) (node (lf 1515701) (lf 8855355985369596788782) (lf 1515701) (lf 1515701)) (lf 189124053827670) (lf 140204310192311)) (node (node (lf 8191210140077751713934) (lf 9371648630159615164432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 8265006138411358617658) (lf 35738356244535) (lf 35738356244535)) (lf 13060808272824844976162) (lf 115457138711704186634747966))))))
set_option maxRecDepth 524288 in
private def p529628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc00280011cee33240e88e1102ba39ee4968e79931e231273bc48f00a2142c25f4e11800a000c00081d101f205742988539119213c4378889101de22c47084e7582023322739c5a90bc139c63fa88071016336c66a84f31cb63364331829f19ea188c3ec86c30de21a8a737c5db0afd39b630e84949cd71c5c3c9875c860b18644ba8733061e0e6c1824e698c32001c2ff865b058a336a733c6190e2e001c00280011afa26044c4888d1132252c46685ff02ce196c0ec8e6599b60b0c66a4e638cb235126bec7171af93986002800102c5397e31784f30dee35a272ec1a7037a02441458cd29c8b0a2403d8e449cb71bd432d86ba99d303cc0138289010a331c0388ce89cb3198c3f0829d0d45355600380051aa9395e34b8685050503be31c86ec81db03b400c80ee9cab0244729c95d1ca3251c4544e4f800a00040e9815e9c9b133c26686ee9c970014000815e9c9321c443c8c6a9c8f0b14144828b198e01c4722c6690505390e2eb85309c830ab433486e89c7f0014001800102be38f66f380ca9c77379c0614e398cd21b9271bc5d71c6b1be42974e338c5e196c37a86be928322644a04e3183220d441c387849c5f058c3b38e2d919a251c4c44e2b910233826e7c88319c1248e6e789229b33366466a4e2980e204040dd80ac9c4f263c48f4e25842623144c788d89c4725a44994e21858a3322094c129024a168a70fc2c501d538760b18e1b924a232a70cc389058a370270bc92d1c2b263c4564e1380ea0092708c2ad0181383e2be891f1c1b263c49c4e0b901e3352704c9270bfe22644a84e07911225d43984e058bb215e2701ccd31c030c7c66845678ace335a263c653098d37fe4588dfd930a248a45ac8b5128e25aa6fdc1cf02bd37e61428389071e360c6694df78e5233426fac6191be719f433c82890f8e0fea6f8c7c70e6136960938da49bdf0e246c18d4319a537b66df8cc69bd70d643c64de982ba379e4588de5930a23226f1c5d90b0137864c581631bbf22744674ddd8f1a337a6c1c007000a360a6edc9390af937662a8878288df25d439c445786a211bc22b4dd782160b7c05545018a02335a6eacdc1198d374e4c387669ba3263c4ba4dcf930a25926a1c0750536350a6e6c8f51b52058a6c1c7191b05052e0a58cca9b971f446694dc98c3233b26e3c127063e0e341854d9f8c72367a6e2c39b1b81347609387291a39370e2ad85610b45370603a8669050d36fe03a82869b7b1c5c30c8dbb911a252c2ff4db98c5618fc2528cd69b6f001c002871b05f536d64638db3932223ba6d8cda902b936be2ab8dad8f2615f26d5c127063e0e341824da9913223320a8c1511995369e3318d449b4b1ca41864da38032198c1cd82849b43226445a4d9f902e1bba6cec06d1b370a7c6634d998bde17b43fa880b0d761bdc6704d97823a0c4409e4d958bde17b43fe82af0d8933de08c8cf69b270e2c17a4d91823215540b14d8f8be217b46c6c5530ecd35ee2f985f1071635ea6c5c01b067e0d1c6c4c3090e52337a6c3c34702cd36161a381609b070c4c17c4d8185ba043a6bfc991115d35f63c987629af704746aa4d5b8032356a02accd700aa33326bcc34102c535c66b88ccc8faf175c3ca857687270e4c3eb83f68283198c14f828282770504002813a9aef0e241434d7588ea333a28bc8b90271144e28985910a2d35ce32e86ff0d4535c60268cc89adf04fc00680929137227444d4d6d8b82179a6b5c0fd0a6135a6252852f185b30b448f4d6785ca043a64ec887185b263c496484b993a30b464b884b185130b6424884f1859327664e8c95109a30aa6b2c30519a12e1e17282e1170e213c5b54d5d9aba336a6b1c7671ac3261c492c9691249357e22b8cd49abb197437f86ea80a7014c6664d5b8cc60a0a6abc2d71aad356652d852d18a5355e02d80d3021d35561a082fa9aa726444904d5199a20e546694d4f81ee03126a6c01d0c7234ea6a5c31b064a09da6a4c45f0f9a0f526a3c02d1a16138448e8093115722744554d4580f60b041cd82869a870e3c13f4d41835204e269ccd0b1a4e34e269fc127004a0c2401d831904ed34f609380249a771ca430a4d398c7e123c0168d0b19b234d466e8d378c3a126a69ac71d0c461852699c61b1a63244c24a4d2f804e126a696c29b053a331c6858cd89a57185c30d8d298c2a349e3318cd89a4b00bc24d4d23801200340b34d21835a04740158d1f862204da68ec39b0619346e1bc837082cb10bc4828891119205860b0800b02c91d863b085f70ec9346666c87e119a5345e3188d1589ea344e02184a49a23154c2534d0f80a2123c285863b09753436315862d0c62336c66b850b091e014425d4d0b805a1384684c61b0931341e2f685f50d0134162f885fb0d01340e19f834519a21c8c680c327024e0c2267fc357025a05ea67ec7170f26155c3b04cfb8c3a33e626e8494863b1ca4186835d063933de2aa815e863b1ca4186830b069a0c7413b4ce38cb61bd46714cf5855a0abc679c28319e301ec6644cef86260c5c6688ccb024e00dc012477d861e0c4c18b8cd119961ca409386150efa0c22676c23d0e3217fa675c39700fe0a12674c1bb0155339e22e81d5085533961c4838b19a20d7c096830c812b0a2c0d780918122000c04a40c983aa031e06380090191338e30d84db0cf1) (ReplayFast.packedGroup 6 0x3b3466e4ee38c761bfc32e86e69dc335f47368edf92fe3b764c789129db33b6475e4edb930a23c276cc557000a00043cd8dcd1b6d3b5e3f084d90e36398c6be876319ba1e3c198887d0d2e0fec0168ec98382331a731c71b000e00144bf89811112223445088ef1d1e0bdc6db8cc7061e0e240e083f497ef337c2ab8cd91cc633541a38bf719a63afc6688ec91a36337276ac2af131a07642178ed391663b464b489069a373af409387231a02123c01381551c26015c68d4ec98aae1c5c3c98d7d0c321f44703897e9d7f0d1c00280010e360e2c6db88ef111a231c4c081670ece073c0ec87fd1992336c028850b00f60b140784bf799be33541a3855717ee3344093831f1cc2233444c89891afa337439189709b933a546644bf799be33541a3802702aa0ba46e48cdd06621f740168cc703820a6c75f83fb19b611fc23c86f50ffa333c1b68bf70bb221e45f94ebf8cd2070414d807507f60a0c055847f08fa0b1403281129b930d1c2ab8005000235f44c08989111a2264477894b119a36dc6e48e4f02ce196c66781d9082e106c2018cdb08fe33241628b709cc7336400381551d7e334c7648cd1024e399c19f8d0319ba1c5c3c98619060a22244a485ff0cb2196c1cd8cdb0c760b0c73186ef08a21164143850708ea06840fb43058fa20c12733ccd909b2399c75e495b912a256a733c557004e3a546648ecf19ba35f430c87d11cce25fc66d88890dea196c4aa86789d9f049c766c3270e463b2e1cd830a9ccf155c7338dc49d93336475e84d91d7e334c1a28557000a00047628cdb0dea196c74683450aae001400089551b9a3b1e38d8007000a0bdc6db83b7076619fa762c3450aae0b0c6e083891b6e23bc44688c71cc13b0e6d989809d7f3af42ab800500023afc6688dab1b8e0cfc3918cdd02c638b46be4ebf838211b42ab83451d7e337419887dd1d830e3c1fa4ebf9afa3a044c88980805300a475ec02d198d3ac6001800101ee13dc75880c308ea0744667415b82b6334275dc78f0e613a863e886190e323a8275cc6810d06196432d86f119b60b0c37341ef9d2e07bc2d14eb79d2e332275ac2c308a13ace331807b0c2a009439281289d63000c00084f7018a030c15681cf08a93a5e028863f091e158428484be9d1f001c00282fb05ee0e2418780fb07ea03f46e1c1bd199d021632d86f5091e009c30c808519a60a2c33e8955111222b44768e9f19a2056c66a8ced9d62263600180011319021630c8007010a22244a48dc90bfe334438a8dc2810b186446c89550cfa19e414480850f8e3a3c66a82131d2e001c002871919da253c44a88f305ee0bec187838907e5084e23f821303a6333a747c619000e0014236815b071e0fcc668830f0e3233b474782f69d633324028807b1a793abe001800101ee076406180c109e20ab433486ee9d3f001c002871906260bda74bcdcb19a137e66688def86b236aa6e5c7291b87049c18f8971872a0c2a07dc0fb07e9084e22d847f199e1764109415b86b2347207dc3f3034e0a2404840298c7e009c001800109b200a419f8ea719ba18747368913122a2464444888d112a22b44768949125e24ec4bd80fb19b2138c272815b19b625c466a834119a23a54664898d89ee3a4a4b8c8e719a233b432c8075053e37e20adc00300021bfc32e86e70dca0ab4278850b19923a7c0658ccf02b607642be857919aa1e3c2e88475110503ee19f8dcb19a237bc6e4865b19b500a626c802919b603ec66c84e309ca25c466e871d0f3a188c3ec814f0e9d1e6e1c480750cc61e6a4b8c0270006000430e8e6d1226222445688ed129223946688e95199213dc4738e9319a9239e394863f06b236943c6839d073e370a472c007000a1c6467682fb0cb20e2403a879b853e0a1207dc63f09b2096407d8cdc8f3301d414142598c3639b44898919111222544bd8e96805318fc24784d90052337438e824919b2188c32e8614849318fc07dc71d0f3a1e0c2a8800500023a3430d84d91a6100c61618e4c80531ab4018863f105200a40038003000218747368913122a2464444888d112a22b446288e5125e24ec4bd8e9719b21bfc32e86e70dca0ab4278850b0492332474c80c50196333c07980fb039e07640dd8cd508ea08ec2e885810a5e1e6c3cc86fb04b225c44c688e69d2f231431f80271cfe334409387291d2a332475781d919aa0d646d583090f0a334c187878f1d2d3abe002800102b937be1a08def19a9372e093872906121e14187831f0f1e372a756ccd11d57049c394831f06113aa6187838905f13a9e38e879d0f093a960ec815e9d471f44750c3130e7137be1618def1b813a7e2ec80f90a7214c437884f10dc93a76247800500023a640b18cc90aa2014425e4e9b83b2335274cc005000207440ae4e978fa21cea74ac48f00e2014469e4e9383b20abc0654e918c32001c00286790cfa1f1c3e8828919a611fc1fd83f7061e0c7c1c48cd105e63724747c8f312d2253a746c8891d1723140b14e8980e20404028850b01d13a1e3348e13096a1b9273fc94911da39fa742c1d902b9372e6e5873a9d07186400280010ba215d4398815d0e6e1f1c3e881cf061e334c23f823b01460fea740c94b11de39fe00380051b921c6432c82f705f60c4c1c48075050a39f614d8cd29cf7001400081d101f2057473d85389c23)) (q (ReplayFast.packedGroup 6 0x1fe466d8cd50c761b9437786970d2610f45b08cb30776302242bc8570e7e1cf242bccdf19c218dc31d87b319b60dec3fb8bea8e7b123c30a46898cba1a1466d86f70fee32c21dbcce119be1e5431185d709b21a242e28f0d10ae182c1db86930e7a32dc3728f0490af338466f8795091e215c65f87f71959215e2478f0f0c290ede00380050e2a1c8c3b18cd112fe2604444888d114226744778db705ee1e6c1d683b707660ed46638857193214940484f0f99be338431b863b0f66336c1bd87f717e53c3632e868519b61bdc785c7f719753c2667085d71ce61a2429d856c995b1854654c63b19b51a266708cdf0f2a188c2478cab17c632a41bd86890e7a1ecc31b8614836b06d466344358c4633842eb81550fca0cc47838cdf0aae1e546818cad1e1232ac65f8cbd0e9e2fbc29d87f70ff220c4305860f0ada336c66a8c350b8a10d43774f099e0e337c2ab8ce11a0632b419887e50bae0554654853b0ada16142c884e903820aa41fc83fb070a1ecc1318655179a10c41b84cad86621f942d485e10bd616440de84e9055208dc1fd4ca999c232bc5f18cad105a0dec65486510f653c1e2478dab8c7e198c69a47af867e0d1c1a28cd51b5633423d5c7ab04e61eba782c6f719b53c0e75e855b09ca151a780c0291dff338466e8ee98f2e175c26c83059cda2454446893b0b0109662478259060a340c66f863f1b7d399e6708cd919a61f3c31f871d0f1a158473987850f3e1be42eb8ee109ce167401887ef0e1632e26dfcd0319be0cfc38e87850e3a15143a28bcf9dd2139a23cc0e919910e7e38e87451dd10c1612c833f0052338466c86f90bae009c0aa8bcf060a33541a3834119be334431f87291d2a36943c687851992158423c81d91ce62c8c0d181fe860b00a45e78ce119ba1e5c66c861904b20cfc003839f19be0d1438b8cd1024e36ac6698305111225242ff86590cb60e6c6df82c319b50e7e6708cd919ba1f2c3cb833f0df2175c26c863f1cce334c77f8cd10e5237ac6d287850ac20e7c23c8e730fd632e277fc7cb0c321c64189873312ea25dc4bc8889111a2244476899f12b2360c42b83af1d71399e6708cd919ba1f2c3cb861909b237bc66887191df92f3e6708cd919ba1f2c3cb86f90bae2f3c7338cbd08f232e277ece6d0e623bee48c896912f511e6328871304d61ed212cc02919c211e466a825919be155c3ca87f91dca1d9277cc12719a1096623c802902aa3bbc12c4ef59dae2552779c4b700961322777c71d0c7e123c77985611ce620ac2da84e7099e393624787490c2920ae67085d71dd6338466c86f910561c2c2678e4d1dde0b6431087129de71c7431f848f0f1a1e0c3d0879f0e1e0da42a2874509ce133c69d470f891e098412784c9097909660148cd909b2337412c8ce119b233743e586f90bae2f3c3878e678b5217842c884ec8e1f338466e8797197a32e45f8837b0e1d11e60148ce108f2337c7338ef319a5399e3ca855719b21be42eb8007000a1f3c7338cd10e361d8c4bf8981111222344ce88ef10ae0bdc1d68db69de7136467085d719b21be466f85571de633740aa8dc719a23bd42da84e70b22165c739856d1def338466f879518ba2f8c6548cab0ca60dec3d94dc78e46371a77ac7950aae1c6c3b1897f1cc6222423589391cde333a706ce0d11893bce3ca87171afa18643e5897f111225544ba899d0d0619e439988570512196432d83bf19b6334c1c782c3050111e623c8ebc9dd3133c30a4bcf8b6a13b42ce87e88e1f19443da447999b21c3c66e871d08f20d646804479805211e4669863f179e15847398ee90b6a1fbc778c59d09cd3ba666c8ce10f9e1be42eb882b18d61c2c32980311dc2139a387c4d904b111e631f802919c2336437c85d7091e13640e08def19a22f3c23c856119ba39cc1988ee919b61c2c5f68c6719761dcc2558cb7192a20dc35c8c33086a2e2a385c70f04de1c2a415cbed197232ec3b9882b196d3bbe38e86149dd31c7477485b509ce133c2668e4d0dca0adc3898eed8c961852774cee91dd716bc2734ee98e3a133c2668e4d0dca0adc389864b0f3e1d3a76bc88911d937ae3948dea979f18fc0148ce119b21be42eb8cd1179e334c3e78ed719ba1c743c1879f1dc2139c2c8859d006239cc3f7870b19713b866708cd90df2175c2d485b518d632e4264826d0e253b5e3e786191d3e0c4c3cb87191d9b23dc399889d12f92f3e31f802919c2336437c85d709b2070423c8cdd0e3a1e0c3cf8ecd199e11ac1c78bce9d9b18fc67085d7091e136473d8cc900a212f45fbc06909912f3e19881c10e860fd223cc619071e39fc3cb87cb0e3222244aa8975133a1a0c399885705120c3c22d83f0805300a45fb8ecd1d7a337c66a83470aae009c002800102aa13647708cdd0c461f6423c8e95064e1c8c6648d010e9e07643d4816706e2232412588911dc622c44c68cda88f3337c66a83470aae00140008cd10e3611e4669838b1b6e23bc44688c71302393c0b38767199e073c0ec87fd19923a2466d447999a2136466f855719aa0d1c7708cdd0fb2188c0aa82a91dae35cc23f847919b60db43fe8bcf00d20642766c02917ee337c2ab8ecd1a063374773c7931dcd077e0ef8cce9dcf13647368ed9922a223449d857c9d9b155c76c8ecd19a13b9600280011bc13b3609384d91dc2) (q (ReplayFast.packedGroup 6 0xa241c783f684f733642fb85f50bda001400083b919aa09ec66987d10d12255465688890aea3a2a344c7d10bb2333c001800109b219e434086f50a5a14841458cdb198e391c0dd8cc903b2030c45688b1111222444ba88c91d06398213dc5d9199e174466c862b0bee17d42f68cd70006000426c81bd08fe25c4344827b19d21f1c65686790de21bd42968cdb0dca1b9c28582ad19921cc40ec80c11c2a25d2674c5f70bea17b444083f50de20e246f9839512aa334444488ed1aa909ee26c8cd90bb2333c23f89710bee17b4674827a8d130c3c18f868919a109ee1fd827b07e90ee62ec8ccf19b217d42f684d908ea25c46998cd30fa232b433c86810dea0a241458cdb198e19a41dc4d3389b233642ec8ccf08ea25c42fb85ed037a37bc6688689061e3b04674c7c71df932b62fb85ed1813256444889790e6125c62e885f50bda0014000878f0aea220c43f81630de21f1c4678679113a257a344c5f70bda001c002843785ee0216476888912ea1cda014c005000200a43fa808519c21a244b8848f0d1236ac21b4bcf8c461f94198874e886f1a24014808519c21fd40028001086e25c666f85570f2a340c6f08760886f1a2401480850eca123c31f82a1886e33546708cd90df21d942eb87f509b20a8466987cf08be21544cf888d12ae25c430186170c4219e43418ee109de139c32d82890b3a01dc66d87ef05061b5465c42a199c2336437c87650bae25c43018621005a331c1508bf718cd0a860e083310e3a18fc38982a105c639341fd49718e3a18fc24785af179d10de6708cd90df2175c40b88130e1610dc5f6897119a61f3c65c85b50fdd25c66598cd106622ec4175838f181510de2eb8cd90df21c743b88437196e30cc4208cb90a8a1d245e747a7867e0d04756479999c233743cb85d70fea136466c86f90c321f2c428899f111a255c33c85fb1df91d962e08e728d13021477f43b985861e62042c0290fea055404283b90c461f644b88cd50d12337c2ab8d030eca334c6048cd1064e1c8c680874f0f521e9c2a183710c861c3c2e3856c98131c6c1c587671d8635523b2cd030aae1f643118331181233443918e610e9e23343c7889913121d92604c3311a06155c3ec871b005a1d9c66389810552070444683f911de0e246db46898fb2188c3fa848f004e18fc38e880710121e7442b8cdb0e9e16bc6698327005a334466383410716138c76a8689199125c63fa80050002202c6598cdf19a2155c681871b1c5d0ee604280290fea136466c83b919be155c6818c0919aa25c43918cd11d7e32b4669497189b2336466f85571a06302466a87f512e2334c75f8d1b19a125c61988cad19a2049c4b84cad8fba340c2ab80270e3600b43b38cc712fe398c0e080750536222405588d901e6084a604c7f5101e336c37a865b1812334c6568cd119671c8c19381271a0232c6220830a995b1c6c3b3897f13022224446895511de3b1a604c46d1b8e1f74668871b1cc61d9a5ddc127064e3b2a1dcc08500521c744058cd50772235619f83411a0233421dcccd90052201c66d865b0dea202c66a8805010a1c7431f87f5091e009c26c83b911aa15443bf8d0119a2239466982110716333c76a8cc900a21854310802d198e06ec08080710156009409283a917762d8616f870c91cb336432d86f509b20cc442b85450c2e13bc0e084951226245448b8889111a224445688c511b625644c68e4f0cfa37cc6648ccf19d2084a46ac029101633544038cdb0c7e33643fa848f09b234cc44488ad12c2263472d8cc909e2014425f489f8c7e123c42b85450c42139c2668ef3097d0ee62678eea8423001400085d908ba074c0ae88c51192222444888d912aa24141088429077a0ee433f48578f3a1c7419887dd0e9d021666e80850cc7337c2ab8ee68777227c46a408589b200a466e8027100e202c66d8cd5010a09661a08cd1005a331c7368e951226332444488ad13190216014880b19aa201c66d84d919ba021466c8f030776218c42c866304b21a8c14f8ebc8d1301447594259804e185c0168cc71cda244c44488ad11da25244c688e504b118ee74a8cd0877700a426c808519b2202c4048805100e336c1dd8cd50fea198c31d8ccf0d12334c42b87291297334474f8435886a23b242bc63f091e009c0aa87890c2a189430f86990d1e1c3c442802d06ee120c663836904ee138c74a804b0a2a12fa344c63f091e1f840de847f110a1bc434b868f07ee34ec1c48cd11daa1c646aa8cc911de014467a888d097e258c27886c28c77001400084d903a6057446284359112244c73643bb99aa18fc3fa848f004e1da433186150d3a00b466384e309ca01d40948025050a01441dbc3891daa3322042c7f5000e00140008619010a337c2ab87170f261d744c08989111a22644a588cd0bfe196c66d880f19aa0d1c0b381cf03b233240288e690a1601ec07840858c32123c01388071016336c66a86f50cb6021419f834119a2049c7558cd30fa219e44aa8889115a2634664805100f60092042c65b0dea186401380050002021466383bb1112255433c87d119a607047488ccf03a6057446388c9111a224474088b1076d0eee01388ad1cfe0ede4c682599b923342014c1550052338412c8f010c4610d46698f0719be155c3ca8d031e120edc2df85bd0d12215c5f38cb50fee) (ReplayFast.packedGroup 6 0xc1666a802919be18b466d87930aae3364315848f02aa136418285d1195a1a242c88597099a37442b686f110f221cc43784bf072a2f9c02b831f06e51a2666a8cdf0c5a336c3c9855709da0ca4462888908eb24e42bd43299c9e392c66781cf03b23a2466443058052337c3168cdb0f26155c66c862b02aa136473088c9112222c41828cc709da3abc2c88597199215b473b4305918a22244ba85f70bda07046f8843680f7336401484d902b6139c2d485b700f5056e66f862d0d12336a03dc46d19be18b466d855719ba398467487c71d82220443f83290e061ec2018ccd70062136466e8cd919c21f2c01485f70bda1e5c2fa86f912e100c666e8cd919ae00a4315848f004e055403d833f060a334c3e880310b521ca42c8859d0b3e13443f884750fa2136444187bb02b51ca62d48cd90fa20cfc014862b0bee17b4247802709b213b45da8cd506823344093872906123a543c2878d061e33243c788730e6625d444488ad131a3a1c66d4bb58fa2239c66887bb110718ac2fa85ed0cf21bc437a8cdb058619a437347bb862617dc2f68959112225e439c403199ba336466987d1067e00a4315848f004e05543dd85890b2216742cf84d10fe200c423accd5068233443948d3d0f1a01442588cc903fe0764584403199ba334c3e8862b0bee17d42f684d9006211d466d81270e520c2437a8785061e2ed23ddccdd067e00a431584d90f7609ee66a834119a2049c39483090f0a0c3c3c7827a8f77336401484d90f7616d468e84748f77337466c8cd30fa200a431585f70bea17b426c84ed11ce334418984750fe21c943dd87bd0f0a1e3c399897911222564340828900ea0a1223accdd19a6334418987d10bee17d42f6888308ea220443f86f1176b1e3c33c873312b222a64c28978910733746698cd10626055466785d9176a0dfc0c8826706690c1603d8cdd19b2335c014862b0bea17b426c83050b5222a43e3886f09ce374466d86f5110522a62d48029067e3aac668834119aa11b466c85f7000e001426c88a90b22178c0de8e11198e39b4489888911da3b047548df49c2311b42fa85ed09b21a2466d86f5071e0fdc229828903ce19f4664895f1d6222de44e88b6915316a4273430599ae337403d83050b6a22a42cb85469c0f1c0c66d48a98b6a139a182c029067e3aac668834119aa22a423684d910fe1e3c18248a988da336431585d111521bc437a888119b616d470348a999b217d42f684d911521f1c44148a98bb2333c0de85d108da220443f87a3071e0fdc16f8eb50e1909ee2fb85ed1cda084e77d873680f7337466c8cd7005218ac13d807b19a6084c2d48e11115134ce2fb85ed06263a7c237c8ed111211ba46cc1d902cd084e66e8cd30052084c46c85b51de21fc246cccd90fa218ac5f888a90de21bd443d888119b61dcc23a8e7719aa33240ec821f164d22a666c87d10bea17b426c867912aa22244768e9f19a21ca42fa85ed0cf22564448897912aa2224462862b0bee1cc43c787830aa23982109ccdd19b2334c3e880290c56000c00084d9199e084c2da87f10b3a1eec27688a90de21bd466d86e50dce13c428582ad19923a640e88e3c912b225445948a98fa217d42f680271a6619e407c89551992222474a88ed1d3e3342109c15517e20de40c8806918d501ee66b802904f6336431584d900f616a410988d90b52336431588a91c231bc47084e1987320e5c2d14df585360fda454c47f037a17dc003800509b20e54187831f19a210d417b43958bee17d41fd83f51bea25544ae829b072a222444c8cc719a223b44548e8e91b31f1c43788d91c231bd466d8e0789ce374626784cd0dc9236666c85f50bda1364441c67912b20fb644889171cd9084e66785e30ac23a5c6648e7b1c221bd466d407b99b200a401384d900f633546568437110611fc1f68ccf0772231444488d9042603cc07e80f9198e332403880aa9107136466c8cd5195a10dc3e385f70bda33a41dc8ccf1ba203cc69986f1110613643c78efc99d317dc2fa85ed118a22244aa89750cf21bc475d8882995b069c0de81c1199e331c0e983b901fa2324107889111b910de013843708fe333c1dc88c51112236410980f301fa03e46638cc900e20a6c05544378bee17b4003800510fe33a43c7830f063e10dc66843b9800a00040e9815c80f73364014862b0bee17d42f68007000a13642368def19a20ee43e385b51b9232b43c788830de219e44aa8889118a23b417b82fb061e0e241f882df1bc21c3413a86531d3a333c6e880a31ace13b403d82c1099e0a1a6f0ccd90bea13642f6867912aa22244628dab199e3744051868909d9374600280010476073c0ae4dab800e17dc00285f50bda19e44aa888911da0bec4628d331d3203f46648e19198d32b66f78cd10c5617dc2f68dab061e32b26e4c5b50f8e336431584d9037a07046678cc709da03f426784cd1a661bc437a8dc78dca336a699c5f50bda19e44ab888d125e14e2656ccad1a6536ae2fb85ed000e001476682f69aab37444764d3389b2302475c4cad9bde3344003800505120fc41c482fb1c0e23b24b8cc090cf10ee62368cd900520554440887f0f461e941dc81bd0b6e070427686890e1a09b40c846898c5600c21dcc46d11021bc46f78cd10bee17d42f68007000a1364760830f05ee23b444489550cfa)))) (q (q (ReplayFast.packedGroup 6 0x1bcc33c48e78e32046c18a87391aaa0be2472c98f110d23663c28cde853f192c3a4868d0c51029e42680170c02004425d8cd700260274053829f19b2136c62184f309ea336c70f8cc891ab0f2439c48cd8f763362464cd5918a9227e290851b189122660e7847891231e0c66f48838cb61bcc3e7867a8f131e2466f48818c62129242ac53b0a910c2e1858cd0909b193c01984c8906f1d142a7482b8c5e20aa25fc4bf19ad20be38d85fe8887110c66a482b89fa344a219c43319a9204e1a5835b04ed0fe61fc8cd28fc3337c4098cd48f77188c2a7454b8082003a0e0c53b0a9502ce013802f0166070466547a78c9e194c35247998c5e1bc427986c28f1b14ec2a346ab891e172c2e384b68a9f153c2c3854a8553334c1548cc6858b192432986e6839b0b147224111822209b4086419d80fe067414241c5839a16340e246a78d56180c3534465802a007c055425588ca095423340e185fa0da206ec0e101ba009235bc33f06823be435b47038aaa1c0c66b404d809a01c4012478b8c12190c16682d305091e1e3c3860b0f151ca6255850f0b2e15a2381c48f0aa2155c25f863f8c7e337a35bc341068e3624668466382fa0604242446d8b1616144118639104110de1c28861090d0ee6391874e876f066c0ce8286875b0d64183432982de0de40c743058ca61c3436486cf0c290b066688cb106110a861508cc3107632da150c84d106e32ea13dc389050909260598cc684230b0466441bd905e20b4633415b839e07c40f18cc9199e01b407a80c280630d0c3af402999ae00c475e848f005218ac0ad8623037a337c3168cdb0cba09646688d030bda1364108824884b31c8c30a42498f3636da108c43711d906f6783815b99ba198c66e815b1dd233820adc0290bee009c26c81bd100e202c66d8cd502b6334c12c824882b71e9c0ad41bd805218ac26c81bd067e0844669827b09b23af427184e511ce39b466889130f3622244768d82842306f419f80290bee1f847558cd1068233542368ebd000e001426c82a903820fec1fb8e6d061e0e2448e812705f106f60de8cd304223354124cebd004e001400084d91cda244c44488c511da3a7c6688e951d0a3322108cebd09b2138c27288e7129506f601485f7042233540adcebd037a1f8426c82a91cda244c44488c50772333c23f815b1c020fea108c7e1005217dc2368def19a23af40adc007000a136415481c107f639b4187891d05ee049e44e88f68063335c0aa8cd90062056c0938cdf0aae340c1088ce10eca175c37c8ef70b8e15b42c3859709cd0846014812719be18b466d815b101e33542ab85ed09b20ca2093c15b005218ac24781270eca0a82093c71d02b61fd466c802909b2201c4058cdb19aa092466988d50dea17d41088ccf1d7a009c0dd830519a2049c1938e95076e0c2a182c6f50bee17d42f68027000e00141c582fb1daa23b46648889020201c44aa80ab051219f2124c15b101633544038cdb113e1544472415b99b200a42fa85ed000a000426c830519a6056c67086f90f9e19e44aa8889118a092466f85571a06058a124ccd902b6338437c84d90bae00a42fa85ed060a334c3e7867912ae223449d862b02aa1c74124833f0f1a1e1418fc5510f1e15fa124ceef1d7a136466c8ce10df217d42f68cd30f9e19e44ab888d125e38dc4cf8955111223b42eb85f7000e0014733835919a20bdc17d8389075a215435b8cdb058637020adc30519a600a431580050002092466f85570c5a340c66d815b19aa346c668838b1b6e23bc334888d118e059c0ec8cc90a160b14377415b8052092466f862d19b6056c2758ec51d9e3342124ccd9005218ac753833f04910c16014862b091e36fc01485ed09b20c1466f8557063e33843ca85d7092a1a262bb857b922a0e7e4c8893a863f00a41828cdf0c5a336c2ab85ed09b20c7c66a8329873e0ca44628437911234c21cfc5af09dd0c7e3ee833108da056c76085b7038213b2182c155060a3bbc2d78def19a233641828ce10df2175c19880290bea17b424784d9063e1f1c6e4867912ae22344978e37073e17842c884e6873f336467086f90bae0e7c66d870b0d6e32ea18fc31f038213ba1cfc0070bee001466c86f90bea13642f6867912aa222447682fb0712175c6d58ccf08d637841f8431f8e3a0cc43158ec108d617ac273839f10561e0a182c24919b10a6e2368cd48063336466b80290bea17b426c8cdd00621e6414d8cd30fa20c7c1828cdf0c5a0d1c1cace0b19b50c16405830519aa0d04668431f8fa21fd42fb85f50bda00140008d3319a20c1466f85570c5a1e4c67e8cdb1812262440786811132335472388cd11b23322182c48f004e201c4058cdb19aa1bd433c8955111222b4676429b8fea337414d8cdf0aae1e4c3d78ee50ec10a6e3cc880b19aa1e9c6e58cd10b5e337401484ef0bee0a6a0dec1bd195a1764667429b800e001426c80750536139c2678285071239b417d807b9dae244a018ccdd19b2335c01484d90062337c2ab862d0f26336c03d8cd30bee17b43e8862b0bea302444186790d02335437882890516391c6638cc900ea19a414181d90dca0ab42788e3e80f7337466f87930aae336401485f50bda13643d7807b19c2175c37c87cb0cf2255c446893b0af501ee66e8cd90052136403d8cd5060a16a42db85b5086d) (ReplayFast.packedGroup 6 0x1d1c66e433d875604d4396833c87c70f8c669433199ba334c1988cca865f334c1978cca87d30fa466943e187c2334a0a3c14719950bfe17f8cd08313332c0c48cce842f085c667422b8456333a114c229199d07ae66a81eb199d077e0ef8cd488ef333c23b8cd28377333c66581bb198d05f66668ccb02fa333a6d5cccf1cea331a10cc219199d089e1138cce837f334c66381bf199d366e6698dc319951ec639687510f610c7666f8cd3063a3342314c72d0cde18a2262c49f0989130624f84c09a7f332c69f8cd0896f12dc66b46358c6a337a31cccdb0c72337a320c64119bd18fe31f8cd68c6f18dc66b4ca99952335a31ec63d19b51c7666e871d19bd0d7e1af8cde9b1337dc66f481799be335440b8cda9a9b336c66f8d4d19a1159e666856719bd0d966668cd506ca337a1a5cccd069633421acccdf19aa0d64668438d99a633441c68cd49adb380c6654d599df2332a180c30119a133fe66a8ccd19fe3342374c6e919b51a863508cd88d4f1a9c66c46a58d4a3362342c68519b11a2e3458cd889cb331c2728cd8815302a4663469d8d3a336234cc69919b113b6041866f09d913be041866f09dd027e04f8cc689c733642718cc689cf19bc27342ab8cde020c1d582aa904b20a4356875107fa2092289c0b70d5a127c289405982aa02dc24f80588987127c2614ceb99d6334a14eccd9053a334a1cdccd1073633526a2ccd519a23514664438f99a60e3c66a421184223352699ce7d198d34c66cd8cd88cd319a466d4ce599be339466641418ffa19c466c8013028134760228cf71a37126c76e88c49813004c3348c089a27094413b863506e133b631687fd0d790d261aa834904ed1eee15680e781ce3322053c0370f76029a1a6c34d06ba09da674c783027d32b64c788b898130ad41414bb5847a046c38c831505ed230e09e889d913a230a444c2f711da222445c813c96c30c3c18a8308919b002c09e435f999a0d7c668417b82f6333244fc49b111b20dc250416f82de333243dc87b19c120be11e882e90ab126c426c4a5106f389c48943fb87f604f2407c23d0fa2239a3c2c89d12511e0e76b88b88e9b39e445c43fb879e19ea184c30919a10b0e0208119020307440af40e9855a0b0c74d80c6814f029c3478cd909b621343008037002e00440748cd7097a14ec3a98c47106e04042a785490bb2175c31087490e9a16cc6678ce1189a2e9455e83cf19a611fc44283fb0da62d82338c62d1cb5040626d88370ea614ec6238c4f189620d4670854f0a9217643a4874d0b66333c626887f174a2af423f83cf19a503a6053868f004e185c66c84db093a2454446892f122622244a4891f09e221343028601006e127c08080e90592311c2978ce10dea336c3388753106e1e0a3a9c5a710a919c64e8880710b2217c66f8c4d189618c433884a10ea617fa080c0a70d1e009c30b8cd909b6127448a888d125e13c442686050c0200dc01c80f3013a14cc5a686f90cee1bd46708c4d19b616c43a486290a9a19342c785970a7614443c180db01b2203c42d8b7315fa33542068c1081d3029c3478cd909b621340748a590a5a3122074c5d1014e1a3c013861719b2136c24e89131112258448f84f1109a1814300803900260044325829f0c521d1407481010e1a1b4c36b889f1992039c3c185510942128c318804519be33340bb87848f07313c6258783188a1d5c66f489f8086345c2518dd919bd1a3e2d784cd09cd0406171870510fe336c3fa862f1cb503a6325860300261c4c16f82d90505029e4268039113e338408080a70ba21a3c46688c901d20a7c3898c5905c6211c60948cd99c21a3c66c86f9002e180400884bb19ae004c27984f50a46336c6648a6101d6192c15c87128d1f2334290851b0a4629643478a60919b174452d88c90a521a3c62140a7913e338430b8027109a005c30080110976335c24d8915111a24bc01b80a7199213d416488cc8dcb0d3466842c989b638d2074c64b0c3e315437c8cd8814f213400b8601002212ec66b889f0202004c0538bb5059217ac67080e903c2086c66680b1008a136472f8cdb020232b22f3c68f0e250b2600b8601002212ec66b801318a6297c27a85250a3e33246338c4701d6192c34782d90e25040644f8ce1109a005c30080110976335c3018037007200cc04f8ce909e613d466d8cc90202040c66785dd0dca192c389862318121bbc16582c919aa09dc2308ced0b4e179c2c7854c99db0e0c60b4c09806e213400b8601002212ec66b80a7113e027c67484f51992180c2798cdb02021b9400986d505051b966708ccf0bba1b946048c470a3a319a604c5a71ad9227e42680371812027c44f8ce99886136c466489f9812027c04d8617004e213400b8601002212ec66b849b122a223449d892f0c0613cc27a8cdb199204046678ce9113e1b944038cdf0aa615e2674c0f30de21bfc66c84db157a14e4105820518222bf443280d70ddd30266748c0919bd33a601b854f0022004c42680170c0212ec66b8617004e126c4898889123e345c66480eb055a25843118cd9195a336c658c4f31c6532b600980111c3d302601b88370026029c5da8617004e213400b8601002212ec66b849b122622244b08605006e153c2a4853b0f06201c738862f19b52ed62d985af0161267e7538cde92e30fec669494b8cb6)) (q (ReplayFast.packedGroup 6 0x2b60568cc69b83332c7648cd2814302846634cef99de331a04dc09b198d02960528cc6806f332c01b8cc6813b0274663407580ea331a038ccc900e2331a319c63319b51b463688cda8e0b336c3828ce08e03336c3808cd8856b0ad466d4d8b9c42336a1cac39519c11b2e3658cda8d931b2466d46c78d8e336a258c4b119ad190e3218cd680af015c66b404b8096335a25dc4bb19ad123e2478cd69a1b343466442bb85763352681cd8b19a10ba66658d0319b904ce0aa82e9026a04ca386c66f0d5a1c323f4c8290cde1cb43f447eb90520eac396866f0fd51b7636e8cda8db71b6c66d46d98db2336a333c66719b519863308cd88cbf197c66c46658cca336a32eccdb0cba336269cccdf1a72335a1eec3dd19a51236414820107fa123243ac87519c121de43b8ce087d70fac66943db87b6334a21dc43b19a9121e41483fd0756121a10fc21f199d11c666a847119c1219e4338ce090c3218467043df87be334a242c20107fa0eac2424489905208041fe83ab0911122e41483fd0756080424543ef87de334a11bc237199d08c61188cce88d7334c667846b19a908e611c8cce90cb2194670485b90b63382240cce10902333a43cc87919c121b64368ce0887310e466a423b8476333a438c87119c122164428ce0900f338466d880719bd1f7e66c87df19c136fe7038ce090bb2174670486990d2338223fcce1199e11fc669470799c21c1c66c479d99c2337c3ce8cdc8fb3338466c87d919b91f6e67087db19b91e8e67087a319bd202e66a8ce11016337a37fcce119b61bfc66c4d7599c235d466a429b99c20a6c6694d199a323382227c44f19a903c60788cc88ac3335c2b08cde901333844048cde901b33844068cda902b336c40a8cde8ac7335c2b18ccc83cb333c0f28ccc83e733340f98cc88acb33342b28cde9037336c40d8cd49033335440c8cde83d3333c0f48cc889d7020c33784ea8adf05543a8849f0add1fce414872d075619bc3f947ef905219bc1d587ee8fe319bc1d5872d0fe113a604184e8845b08b4667422f845e333a06bc0d7199103460688cc881a7034c66442238446333a10ec21d199d08ce1198cce846b08d46674113840202dc08941158106080408a41118402020c05b8110821b02dc04182010219043e05b8083021d359e05b80831acd355e0418d568213333c0848cc6820b333c0828cc88147028c6634097812e331a04cc099198d033e0678cc888a7114c66a445988b233520e4c083075608040e441cb826a020c1d581ca838f0eac09a8201038d0ea61fe83ab05d20ea236fc6df19b512ce2598cd68da71b4c66d46cf8d9e336a282ccdb0a0a3322286ccdb0a1a3322280c50119b51b8e3718cda895b12b466b40e581ca332236bc6d719b5141e66d850719ad144605b849f0a21146624f86ad016e146228ac0b70d5a1452071c0e31991143e24f86ad0a1d036606c8cc881ab035466440df81be332206dc0db199112d625a8cd6895712ac66b44af895e335a285ccd719b6142c664450999ae142466440eb81d63322186c30d19a10c1e1838cd088ab115466a4d5d99c2357466c46e78dce336a375c6eb19b51bbe3778cda8ddb1bb466d40ed81da33226adcd5b19b11d0e3a18cdc8a9304d42a4414d829a332a0a2c14519951d063a08cdc8e931d2466e47458e8a33722a2cccb0a8a33720a9c1531995153e39681350a9d150e665854319b9153609a872d0a99151e39685468e971d2c66e47878f0e337a25ec4bd19ad1dfe3bf8cde8f031e0466f47798ef2337a3b5c76b19bd1dc63b88cde8eef1ddc66f435399be0d4c666436d8ea2055417483fd06d911362268cd48dcb1b9466f417582ea33320bcc17919990dae3a883fd05d20daa1b7c75102aa0ba41b7437382aa0ff43a882e906e50bf617e8cd0886310c466a444188823352181c30319a10d4666f835119a90d3e66a834f19990d5e66a8ccd06ae334221fc43f19a90d5666a835519a10d7666f835d19a10d8e66f836319a911262248cd4887b10f466a444b889633520b4c169199921f643e8ce09a1f335c66d8d0f199103fe66480ff198d079e66a8ccf03ce3322281ccd70a063322165ccd519b60b2c664404f809e3322023c04719910146664805119ad12e625c8cd686e30ff43a8815506e106460aa820103210da60aa83fd05d20da2199c2e9075604d41994339826a1cb417483388327080409a8192831b055410081350319063e0aa8135031d0cde17483ab0e5a04d419b403d826a020c01e448399c2120c667447399c211cc66a470999c21c2466c447b99a611ec66742b999b60ae46644107999e041c66442b799aa0adc66d42b185623352085cccf0216331a081ccc70206332223ecce108fa334a159c2b3199121fe43f8ce08e9f1d3c66e4d7399c2336c6b98cd887ef0fdc66943f587ea334a1f9c3f319a51a8e3518cd88d531aa466c46878d0e336234ac69519b11a7e34f8cd88d2f1a5c66c4d81816e020c6c042998532336214ac29519b10a461488cd285270a4c66342a399b20a8c66342a599a60a946634297852e331a153ccc7054e3362154c2a919b134b66968cd2864733441918cca864f3344665832719b90c866698cdd064233426a5ccdd1a96334218ccccb0632334219ac2e90e5a0eac19a433b85d204d41d5872d0675053e0a78cca8e8f) (q (ReplayFast.packedGroup 6 0x8ac0c5814a80bb01540258b4301de2d042ba8b3b168e19541c3818f0296053c54d8b3300ba1ed43a18b49079e25c202ecb4301de2d0402a804b0aea2d1c1c3818f0296155c6048b3f00a2004427b805c81df12c459d405d9812015402b805d0f4a06443ce87a3029e03bc43486ff16921f444b840ef900e18fc71580ef1b8e16c430182470a8e09dc2c7859b05ae0adc0ff823a981312bc59d4b4b8a9a05f2414c00f112604f44b488be902713d465447a790c621cc5a58757168d1e3617281128f17254424c8751928e246a396c04509491ade15685151a4e135414141418282331a1fecc0919b505560aa83fd1a250d3666f834d19a10d2666a834919a1029e0538cc68d5b33444098ccc81d303a466d46ab8d6e332a070c15507fa0382160c2c119a90eb666f8cd5075a3342162c2c519b511b641483fd08d902de35683fd19ae02dc3c5468f8d56335a331c7a719b1056e666815b19a902ce66980b3198d0eae66683ab07fa198c66545e79052179a06ec0dd199101366668cc9009a331a1dcccdd07723342337c72d0f1911962328cc6839b336c0e68cc8860b19bc18243298cde1a3a09ac13506511ca635687510e511d4e09a875283831cb409a81c0886f0eac1fe843681f703ec669425999a2096466e4ce199a234ec66f41298252332a39ec73d19ad267e66e899f19c11ebe66987af199537e66698ccb19aa37e466f4e039996334466f8eab19a503be66f80ef19b5380666d8cd719b23b8c6704df79cae33626facce119a6396466c4bbb99a2332c66a8bbb19b907be66b8cdf199207bc66a463b9992332c663863b19ad37ce66d8cd71cee33226f8ccdf1d6e335a659ccd1199633746598cd48ecb20a43b24def905239ca6f5ccdf19aa37ac6684bcf9996334c66e8bcf19b11c3e3878cd68f37331c3cd8cd89b733864669485799a6337466f8ccb10ae3382667cccb1cba333a014c029199536766ce8cd888af337c66a8457199d131e6dc8cde893f127c2634da5999633446d28cde9b33366466f4de19c92338269ecccb1a7a33426ebcccf1bae331a100c20119be33540aa8e309bb338e466d4dd5999e332c6638e29199137467098cc69b9733247238cda9b3f335466f8d9f19b537267208cda9b8b33546688cdb1b8a331a6e1cdd519b5350e6698cc71a8633526d3cdf319a5368e66a8cd91992369c6684d0199a233546d18cd88bd7080441485ea84430884667421b8436333a112c225199d078e6678cd503c633320f8cccd19aa07c4664417182e233320f0cccf199a078466445e1905217822f2c829040217922f4c201105217a2410c8290ea20ff441041f9840205541fe81f88bc708042f141ff82aa0ff405b81fe83ef08040aa80b703ed07f6100815507fa02dc0fe45df99c2177c667486390c6338242cc85919c1207e41486ad07fa1d4440f48278d5a0ff43a88826904720a435683fd1045207641486ad0ea22072223c44719a907b666681ed1991077666781dd1999201666f880519c1204666d881119bd0e4e66c8cd50726334a039c073198d01f603e8cc880f301e4664407780ee331a1d3c3a719a10e961d28cd0872f0e5c669439d99aa0e7466843a3874633521d0c3a119a90e4666a839119a50e661cc8cd28dab1b5466d46e18dc2336a222c44519a903360668cc88abf337c2af8ccc82ef05dc666477b8ef6337a3bac77519bd1dbe3b78cde8ae7127c3a881550ae51576666855d19ad05b60b68ccc8ad3127c3a885688adb1d440aa856c8ad7055424f856a8ae3127c0aa87510ae1156e66b855b19bd11462288cd48f6b1cb441487b48f5b20a43a8872d0f591ece41487510f65217e42f8ce090d721ac670487390e633823b9c77319bd1db63b68cde8f571cb43a888290f551da63b48cde90df33446658d0119b91c7e38f8cdc8e431c8466e473f8e7e33723d2ccdf0f4a3382196cccb065a3372195ccd30656337218dccdd063633423d4ccdd0f5233823d0ccdf0f423372192ccd1064a337201dc03b199500e601c8cc68e2320a43568710859b1ab405b83fd059906d60da8cca836f332c0db8cd28387332c0e18cc68373334c0dc8cc68293052466547ed90de33823f3c8290e5a0eac3f647d599ba1f5466c47e399b21f8c66e43e787ce334a3eeccd319c21f7466e47e599ba1f9c66943f199a633643f28cdc87cb0f9466940b5816a331a058c0b1198d02ae0558cc6815f02bc663413182623342092c125199505ce0b98ccc825f04bc666412b82563332091cccd0246332a096cccd025a33420fdc3f119a507d610080b707fa07ea0e2c20102aa02dc1fe81f4810704d404183ab040207120b5c16b199906166668185199d060666581811999050e0a18cca8317055409a820103150d6e666835b19a10afe15f8cda857b0af4664436199aa0d84666436799be0d9c66642c799aa0b1c66d479f99ba1e7c66f41879996061c6674183999e060c66640338066331a0bfcccb02fe3332024c049199900d601a8cca9a6b336466e8d3519bd1c9e3938cde8e4b1c9466f472b8e563342391ccdd0e463342366c6cd19b51bf666d86fd19b11a4e3498cd88e1720a433786ad0e151c4e414866f0e251a363468cd88c43188466e46278c4e3372311ccdd0c46336234dc69b19b11a463488cd88c3f187c66c46258c4a33623bec77d19bd) (ReplayFast.packedGroup 6 0x25f430e8736828b0c4c38c845308a2073c0f382ad008205340a581450049052e278806b019622c44c2861d12f21cda086c4ab095a2d94257812302f621cc0f8817d02460c4c0a78069095e123c0a6814b1ba206b407a810d13e921ce25584af024605f40bd8e21095a2d9418988730716382c22e8b9d10ee17645cf4b9d829e2e72710c4ab095a2d94189887304aa12bc3c385cb10160d041c5812302f605f470585d919a22e7a705c1a307512e7e0a78b9e9c0f39943734803832235d212ac4ad0956200c12a8b649a7706840124beb99e200925e9c4d50a2a33c25dec4db0dea2f525dbc03700492e6e2d3854696cb1c743ce878884ab153c12a4b33928e23024cacd310d51095603484ab04aa217e487878684ab095442f8803132a17642ba85890b0a01a44038515121e16bc0a68bd709ba37524cac9950e4e151a557c9690082266e449800e932f145406f485f90be26544348d88932b01a44c9c4ad095625be3c4890f8caa1322439c8050e4a3772436c38908a521ae26a850900f2168a42fc069100612b425784ab091e05140a684c9004a195426a87890f0e1c9c2e588070a8e14542d385af10be01c2434c61d005e2ed403dc07b0935217e26e8bd29007101425684ab100637743c486550bae123c41887b50e8a254c37b8bed0e22216613684c8906309c426448038bae101438e879717de19544e1480192d224623ffc1bf01611f4e3db86d30e161bec35447b78d42136c37c87cb19091bee36982df0e2119d615486a88bab053c18445d3853a1a9a293c719047a187439b897512f6263c4b488ed12320bdc002849a88d3188c35044679a4e34d212ac2550956175c5f184058b7e095e2d385e084ab12b425582550f121e1c38e87271016095c40342d18b5e13a212bcb330b962f9412b8be310b219d42d4854684af176412b852d177a08cc51e4255895609542e5880b10be201c430885d17c62ef45f282578a4e14b45e88a3d099a145406d80d916ca103457342558f4a1e7432a84ad095637745f5860f0c0a1c946c4872704aa095c2df887710d621cc5de8675080a104426685a9176e2b9c0d185a284af2fac5f185d904ae0b4443a8bbd081e10142088b65176e2b9c36b82d90b9a03943868515099a09e435442d197d238ac23f83130fa22e6c35182410669095e4368869177a2f9420284110a4e2edc5738bd10b9a068c26685b50b45095625684ab0baa141c40b87871bd637745f586550e3a1f4c3d2825717c6174c2ec88031aea265c5de8999121e09541898b9b066a0cdc1208b39078a054455742578e3a205c5f5878710ee21ac4398bbd17d22f943db82d10ffe265c4cc890f12de19d42d485e308ce11a43e882570df519d65f28be90c0a183c33a8bd08fa7175c3da8be3070a17845de85ab10622fa22eac4ab1c16387c69d84ad1c0e38845f185d50ba6175c4058d75177a38bc28a85cd1abe114c3e98be50a5a38a23e9c80b17d621a416c8be90e1a1edc400899b132a264c3e983c704f22ce2717cd3b099a2f442948e29969228f2710ce070b7e14542c484d3099a17845e8880b10d621cc6ee8be917ca181433ac6750d41387e2ec8be31c2716fc2f185890a29382e25684af095614247058e070bb2384c5f181f102f617a409187a51c3301a40c94e0b8956142c69d84af042233c47054e1380d20e1c0c84e0b83ce039c0838e0b101638466ba8d5e9c171bdc3888be49c0f1e243c38be70e3a1e5c4054d3b8caa194c3c38be50dee202a689c555008a128a66ecddd11222d1e1bd86550f692d1632e865f10452d0e0238190968333c423c45718b1e15c206ec1f1031605240a180dc9677263c4a485fe93870e1c3da49538dbe1b6430a40b18162004c05a47a78b62151a29ec9530bfd03be02284a880bb01740778b3a80bb1e9c5a0853d00ca270c5a28b470aea2d0c59d85a9046a178c26184c90b7e017432484be91b7264446d4cdb8b6a13b2669c0d5019e00925a2cb3b167f19545fb47a78a7a01946698b3f0f4e2d0c2908b3b0fda2d123d3c5a90b7a178c11a453d943214f46698cdc8a7b286429e8b430a5a336a29eca190b5214f407e80f704421e9c66fc4cd09d11e9e5a08a1913862cfc076852516762d14034865305b2131402e84bf0c7e32a438887a68a7b286429e8cdd967e149466dcb3b16662d1229ec5a9138616fc2f1822b08ca2cec26184af0a7a336601b8dd08a7b16a426685bf1bde14f459d806909ce1324327854f0fb2349c3514cd78e42302229ec5bf168214f43d386cf0a1e18fa66ac011003202aa59ec5cb0a2903be59e8b33168a149c2958b43143203bc11a4b4980ca1322599c0690fdb194c264453d968217843d387ed10e6218c5a48b47112214f438e854d0e5e053c5994cd3967612ac261c4c104ea130a668c5a70bc533364a3895c99971f643514cc9813213442744cc78fb221f22f3c64b0bcd302638f85a2959b0c3c09f4a9b8b6215343a146ed824600dc02640ef968a2cf4077851d0b562cfc375c5bf0bc50ade445800e8403003c6a9888a83ef1bb430486ea81df2d1459e8b490cea1a9a02ec05d00a2015402580ef1682155c31f8b3b0b4e0adc2578b3f040207440fb85c3159908061108235159a02f450c41f783a206442f28acd06f20dfc0fe81f71666202c10081a3133e362418981fa856f))))) (q (q (q (ReplayFast.packedGroup 6 0x32ea74fc5af09cd3a7669982828f83136c37a870b1046162c3e087c30f72139c64287cf1d3734cc1424e9985b21c4274bc0b5095a12ac27882c91d2a3a44718c5d709b638c274ac71d0f3a202c4484e91891e12b405a8466859302d425684ab091e3a0c16484669d1f16fc6f742c98dea0abc38e84f109b6186c164879d11221fd43608e2f12c90b262eb86c3059225ac49ac947126938c630d8e3105913a2e33486149d073a0c5fb4e898e3a1e74743c80711213a163ce88909d0702d438e84ad0956123c32a864f12a62242740c65d1a6939fe1f886a69ce700dc7394e7d85a60b322a5c23d023a152a6c9c719047a0c4c6c94e7b83aa03d40634e7780823a1273ac5e11a3139ce6ac8dd09ce300ac09e4e698422039a733c6690dcd398e12e826b06d1236e46d88ba9cc30de40c84e5d89e214c429780f90dea142a72cc071015d393668c8d7299bb03cc07b81bf08c911be30c8719047a0e2c3e8846f05e916062d485e2860b123c5f540b5821a0cfc25684af0956123c278858117ee09bc13a86530c9e02d40b4836506be05ac434817d0df60c144bc8cdd09ba374266ec719047a39b4489898f11da0bd41898df492f3176426d8e6d122a2644497852f0a621bd407c8df2860b0e2c6e88beb1bea009426e810f01fa075426a84eb141102d65fb86530caa09cc13182750b02043419f8191060a08f438c811d06d2202c6ba887d1b9e1f1c1158221046a02d417b82fb06260e2468c845509b639b448b898512b225e205ac7190c3a23cc47b8969121a24644be8e6d19f61ce426c84db1a5e02d418982a8860b2fdc327865504de160408684ad095e12ac2478d8919c2224433485cb1c8a245448b8991130a24bc4ac83051a4d1f4e27887d2860b362427884db0dea0c14671852f0f8e1f442e885d908fe22143b88e2a8c53385448945818c3a043425684ab091e13c42c08d8906be0d6466e85cb1c9a180c32784c904ce18a472c8df30dc6243c03a89a29cb3208c2c58e578b32151a726c5cb1b1233844a987c1104516062eb87970c3a043419f84f10e32149c18980690b02132449f893b0ca625a44c88933123225dc1648e6d19f61cc426c82a90f8e1a9a0dbc0f7122a06dc2994e33806e38ca725cd271a6233d2724cd2719e9391630e8e448d870abc37b87fb0d831b042fa86c29c8f00dc69e4e4599f234945ce4e418b5e337a71cc4d90491037e06f80249aff0de41b4432f9afe23ba152c32f054a091a0a5c07505060a4c0a54e359cca370a472c02d19f223942a542a785460a9c13b4e339b820aa41244e31926238be4c289170929152e036854a932f349c4cb490f808207645cf41a59aa20c2a086c10d095a12ac48787891b12069438e811b002a2d84435490f834a018c4874e2983e205ea710c71912dd2d8618a8d8916c12e8e38c83150e6d06960868ba3034a0464435830f062a0c5c6c48d51060d2e8e25684ab091e13c438e8b650f121e3c2eb8581127e25a449982c908752e3618a896e873f0e7c45d499787120e2c4c9c29d050925be017861d0426126a439c985122d069625684ab00d225bc0d2812d022e043438e831510d5203e30c880e90d700bc30e813d10bf126c3f0c801117d069608684af0956123c0bd8025034a1edc1c887870d6e205a1c8c069070e064a0d2c4af095605ec03481e30442087c0d2885e84ab000409e41a584aa264c38e87690d6e201c37185d70f2e2e342038c34821b095425684af0956123c278810d1c0606941a0812302f605f41c88b650fa71bec01287b78b9a037c0d081f48df7176401b84dd01fa33ec29881b712291ade2e684d5132d0e4625584af04aa043470181a50682048c0be85d902f617340348181095a17a42308873121e1e24392871d10461e5c6f98c3501f212341708a84834b12b425581a5167e1e220d2c4ab095a1f84086860f0c0a1c743938ba30ed206920f7ce21122906de4c8892e834b202c40b86f70b961e5c2eb81b70bc232dc32986fb0e221c2c16c8b8d0d6e06920dbc5af036e194c2d887b6836f16c43e941a58a0621ac09481ef0b460e440db81a49c432644497852e9a53019c0874bd380c613225d1c4ab167e1e1a3f0c7250fc23772472c8e5122527d62a3871c821b12ac256810d1b1237743c4865510de356418483810f6a201c2e584af091e13240318d3d13ea2faa5cfccf900da03dc48a8d7f01852e7624780370c7634f44fac4d50a29268e698828292f3338c732477d85c61c420a2c60f17a60a1a086c255028a0d0408684ad0956123c27889a30f121e1c30786050e2a1c743be87cd0f2e205c3fa85d70dee21444ce89a1131e26144b089791b321cca4d1c10d095a12ac4d1838710e5268e32a878f04aa05141a0810d095a123c27887f5102e1da42eb89c308761bcc3e78851134625a449982c88877188c6944145821a095425684af0956123c091817b02fa06042e685db08c605144398447087617a45ff82eb174605440a98ab9035a3742439c7871bba19543da871c828b118c2ed85cd071612240a281f50a1617a43fd8bff186e1f0c1d441458bb616340d185e517fd043625584ad16ca0954710878f0f4a04341a0880b02890a5e06380cb01e603e407b806b1b3a06ec055414b852e09da0a2c11d06261c6411e84af091e01a40c88d75028a0e2417c88f7121a) (ReplayFast.packedGroup 6 0x186426d89791cda39d40dd8915123226444b4892f12f638dc39887370f8e1f44187847f1a6625c26f3c66911bd250e0ff813103460c32499c1a303e9237e03a811b047a0bdc17d831107123a6a456c1ab04191136391886e819303e4064436d85be1c4a164c92d1262263c4c288ad122e030c107c0010931077607c81d1018503ee25584ad1be602d424784f10cba113431182590e360b240ee80f700da083c1a28de701f5083e25584ad1be6077403680f7059202d4247844d0cba188c12c871b0a02141c25784f1041e0db419f88df04c209c41b580fa91bf123c25584af095a141c280865d089a0b240ee8df301ee01b4107836d067e02d431182590e3613c446f80fb8056046c11e84dd092e244c48a8917131e26444c288ed125e229417b82fb0a620c3c18883890bb20fc423580fa91bf123c25584af095a141c280865d089a0b240ee8df301ee01b4107836d0c46096474180b4919f098c139836a86db00ac311817b025601a43f184c909ba194c24b86a3122e0a244c288a5011d083e256865d091e1134311825909e212ac6f982c903ba083c0b588ce841f073c015806d01ee046c32e81e306da17640d484d9041e237446f898512d222f449988a7026e14dc04583110de20a2473f48cf80d202d4247844d0cba12b43118259068612ac6f981dd0e1f03dc26484dd04de043c7208a3883bb123c226865d095a188c12c82c9023602d438d823d095637cc0ee8041068a155c0b188cf118e24344c8894311de0bdc17d830f06220e241f882a907f235cc0df87951cdd077603481dd0e1e0d3c19f82c9016a123c226865d095a188c12c871b0c46096408d823d0992194c0c98eb305ee0bec187831107120fc415481bf07f13ace017811b11e623d44b489471232230424b813d09b20c441f884688e1f0774247844d0cba12b43118259016a12ac1bc836b04c61c3a0eec2c9091e113432e84ad0a02141c25584af03b930266988eb886e701a426482730325077675b817b00d21324034862304e6194c0c98eb303ba224a1b6c06d01ee073c0f181a9011a2284451898f132222b449780c70a6614c415686f10bba0e54373412f86da097c1b9412b825604bc60486149d73188c3f184e50d513ade311812b025e185438f85a30fc613944ca489399ae1852164c48f089a1974256862304b212ac6f980b509e20b2426e802d01ee01b42a5802d09ba188c034817d099217643298531125e2644451808f011a0a240d6875b87e21a8a2a5c06d0e3608f408e8041068a152c4458887112626444c78969115e228447980c5011e0bec156828907120a02164c48f089a1974256862304b2141c2558df3016a13c4164875b1d6b3ad4264870f04e20dba75ac26304e60dba3adc48f095e12b42838501089a19743118615024600dc38f8721004a01cc39fc5450b450b2632e862304b21c6c3ad83450aae0b2430a873f17ce1e541ca86ff0fb221ec43e8eb30bc635d23adc06902fa13242ec80f904de195432981131d66178c51f8a7b0eb62a12759c7e309ca11a2758c30f03f53abe1c48e34836b06d40e185a29bcf0d0c08e804103b2155c0618de702cd37167328dc49d5b3994140444d816a1c5c25584ad1be613c43c98e750a9e113273ac61d09ba00b407b806d19f2245448b8919132226144b4892f114a25ec298808d011e1cdc39885d70bb2069c144830f079e1f1c3e0c47f12e1113622687c09ce70ab45d1c07505052d1e0df89708fa706a404647c1895e198e2478e72889b187428384ab095a37cc05a8663005a33e44898919131e25a4443897b0a961f02224c44d08921b9a3e0c61d0f262e8c75646638f82197428384ab095a37cc05a87d3067e21a43c98527061e0c4c1548dc10cc6155c5a3829b1a3225c25a3cb470bae095c6554663855201a40be84c90bb203e413786550ca6193c33181130d46139473a8a848fa71c5c6f987d3068a1e4c5c68ead80d205f426485d901f209bc32a811319a22a123e9cdf310d220c43e94eab9cca3802418c7930aae2f9c32a88310f611f4e034817d0f26132407c826f0caa044c52047c18c3a02d438b865d095612b46f984f1068621a43e987c11d2301a4741c3790992098c1b547d3921e0b223e0c4af0956123c091817d0fa605ea164c037047a047402081d900ea265c17d8d31050623bc1568991115e0a5a086c7dd08fe221205ac10d05920d641af80b5095a12ac2788e83193a3a4432d86f509b6186c3e0890f1a16244c48b898f130a25844ac86c10cfa0ab4678828905163a5e6a8827e85931f0401684dd0592142c25584ad016a3a5c74a86f709e2175c2978ea992623a9e4c28917092d3a5e164850b0f8202d438e810d067e12b425784ab091e13c464e8e85847a1374695843b19e233e432d86f51226245448b898f132226144b088ed125e25643608e5b0a6619f415685f701e603f4144827f01ce0e240f0811d05f5327638e87f50ff63a12164c7c1047a02d408684ad095613c403680f705920d94020811d1d2a175c26e802d001e32742984e319226320e4c789608f8302d425684ab09e23a443e08e311d291f063e084ab016a1e7474b850b1d221bd428184f109b6186c42c8e9f190631ec2ba81ef83de125242cc65310b21c323e0ce970a163a4403885090a06175c38587fb0dea136c3e08c871bde)) (q (ReplayFast.packedGroup 6 0x183c18540fb8736359205ac12d06ae0e6c186401589e212b407d86f5122e06dc30d84db18f6005405a862d095e12ac6f38373092a244c4c789611cb61ff40f18cfe9bcf04b45cec48f19b1245e00a8c7b095a02d407d84af095613c42848c090ffa19c44b28985122e2e726b5c1cf08a5333e26684e70b0a14520dbc4db036e342a63dc0b50aae03ec25686f50956136c42c832918f52e7630d84db1a1612640178b9c92ff0b5c08744ad92fe12b405a87930e2e005407d84af09e239d42a78b9d0b0a163c2a34be5923a22ac047497f816a03ec25584af002a2f9460487fd025a142431684ad0e2e39144898915131e26444bf893b0f261d7c19f817b1bc60782663ccf11a4e0acc14a8282981307c467f4be5802a02d45f283471b452f9605a80fb0c5a2f942ab84ad17ef33ec76f8d7c97a3263c4bf44ad802a12b45e84be5802a03ec25684af17ca2f425f4c273031d2f462478bd097cb14245ce811900e2349c69882851aa22f8e18b886a97a31c8c21d444b9da2259a00ac0b5002a03ec08e8345105e112a4a4cd33015520be37a865b0e3608f431684db0c361e2c417802d005e25244a7898f12d225544798ce30cfa0bdc17d87c705120f3418783891b820fe248cc29d0501152e07b84dd005a349c2a5490199e2265a478c5d90afd222611e888891830c440d781368897112c05a8015068a12b425584dd0aae3ad47208bd0916708446938cf29063263c480468b92d222cc062444b816a00541a284ad095e12ac247844b0a0614242ab8eb5106223043458069031e09cc264468b9b56188c03880370376375401280ab09ca1a2c09288929183176475b85a717c521a60f38e6888cb1fdc35d444b816a03ec00a844b068a12b42558d310aae3ad44188bf7095603ec70f8623016a19543298be711e21e542df87d90a2a134c351444b868a047438d823d0c5a1ff403a899705f623bc4c889810aae1d9a182c7c3104d0b264a388c1027108de04581af053905066b38d810d49005616480b501f621a408d802f02821e2c1b9801517ee00bc26e8497123225a445f8915132224bc31180fb016a13c432a865311e2174429786f70fb2177c66f84690c1e1d3c095c30f0279005625780b5059221a40a083050a06142407d802f0f160dcc0f880711b56039c03480fb016a12b425784ab091e132432a865311e208dc115801502f6112c12b8cc6802b188c00a8465015a1394345812a91e323c46ba87d9110923c637b87950bae32da3c5c62d0cb6136c30d878b105d0c160a0886917ee03ec1b980b50caa194c18285bf0b9623c459ccd751b9d23c637b85d71e150c1647880fa828321a4017811b016a1c6c11e80fb0c5a13c43fe8343060a050400f899705f623bc479899112d2258c48c849b092e17bc26e894d9c961b120a0c94d10d20b2407d80b5095a12bc25580690281253643484f1016a03ec3fe8305068600bc08d871b047a12bc255894d1672007c4cb82fb11de23cc4c8896912c624646ca849a96733a440bd494d8b9a23c628a85890b2e152235bcd2718110c16316865b0c3619c44178965048726144a641418236123c278824306f20dac12d824b028200f4182414180e20502121c3430ffa046c278817b0d6e03940128141007a3a14121860f050505061a1871b047a01340a08965130a23c417d8389071634cc13f4a3d9db62412434c2c9091e13c40be85d910d21bb426e802d01fa3aa429848ed8b52337a462c14f0e9d21a6255817d0bb203ec05a80f900d2132413786550ca6044c43485bf0b9629ec5428757151121a607c85d90a2a162426984cd0bc62a0c37a86f70e1f1f6423446778e3618b43fe83430ebe3b0c5da42c9895e123c27882c9067e21a433b84dd19f624544c8817d125e17646b5467782463362331c29d05050b2605a871b0f262e3427884ab095e03ec247812302fa05ec37d86b7004903ee05a84ad095637cc07d82c90e1e19dc08c8557008213c426d861b005e126c4898915131e2644462892f02c6057c1618e37067e0d1c0e78d750736198a33bc2c90e1e02d425584ad1be619dc07d871b068a23b2387c70f0cee12b4247872300d225e6264864f1d151c3e33b82c901f612ac2568df3016a1c6c387833f11db046c11e84f109b6186c017849b1226245448b898f13222614476892f114a0bec17b8a3d1c6e0e2418783110fba11fc1fa81a7037e03dc451c06d01191f064c888a28e1f0b2407d8501095612b46f980b509e2136c30d802f0936244c48a898f132223b44978a3d1c6e25e41a187c101ee1c3c2758067147125e60f18e651cfd1f0638d83431bcd19de2a782c88cc7113c3718452859303ec25584ad1be612bc4bc82c90cc603dc03684df09e2342c0168915122e26444c2892f114a38dc51e808f199e0a2414583310fba1f02164c2c9016a03ec25584ad1d6a136c33b8915132224bc0be8a3d8bb2397233bc61b09290b264bc80fb0a0212ac2568df3016a12bc74184df01ee0b242ab82e917a228f427680671ace36042da8be5167219dc5f442c980da048c0bd817d039e17641644e839d06155c1748eb29d6f17642f18be29d67136c1948bd09d0700dc24781231ba10b2607c84f109b6186c1648e5c92f303ec25584ad1be602d427887170f2625e273fc3951c2139be07b85d902222a142c08a6a92f3) (q (ReplayFast.packedGroup 6 0x38246e94f93890e3072682c80112f621cc4ac87d11a0a1ce27c8cd891ab20c6437283089f1f12547c6c837094d3e2e24884e709b6274a7c4c7cd0e613e1e1a381d302cd3e1626c8e6c9f0713f414b8f819bfe20aa7bfc7070cad3df627a8f5c9ef7197431c86ff100e371a7bcc05502de12e27bbce7902c13dd61cd82849a0307440208f25006e356427b8297112a01d46988d2719b20a14680890707121ff41a3845d08513dce26d8e6c9ee324f44584f6f89e6275a7b6c65d0dfe0e546e34f6b80e211e27b4c6f509e6136c2ec8d689ecf073c0764eb789b23ada7b2c4f31eb93d8e16580ec8fe71fcc2c587ea9ec30b2c7afc3951ab93d7626d8c430fa231642da84e70b3a1fc27adc2d705993d661bc83709eaf15442ab805509713d562108afe9ea70ad41414f518e320c4c75782f896c31e6c17c47d381fa1f4a466cb6111993d3e6788f1f9aa20a74743cd27050925a630e802d0936244c71384a5094618ac2fb862f0c6215446c48e8712d219a40368f1e92d3187424d89131c4e12943188d890bf217dc315891d113625a408b81190f1e0d7c5b0896e9e3f01ac78f4f4d8c6212822eac35f0ba93d2e6b681a4933701b407a899a9e930d246b2830d0632182c13b82bb050e3d1e00c82529ba718bc0228559094a368c49283470ffa374a7a2c08f01ea05f248dc7d112353d0e00c82869e83201c3734f218e320c4c7904f3f9a4e33c479c4f3d9a16196c3a888969e772484488849a9e7308441434f37823a0d1417b4f358aa21282799c0430aaa0402788c6310aa61e4c7884f319d5e3a8c6aa8d829d471c647514f2f92ea263c3534f2d8f36360a795c65b0d893ca608d831505f2226c1c4806b1b3a0a12743c61d005e126c400897b062e25bc39c878f0f9a3a1a793c82b1e4a24a445b80ca9e4b0ab44d1497792ee1292791c3591b493c863e687329c1318bc32d8e0909491e1608e80450f0a0be278fcd8b1aa20a1a78ec3a7061926163fe89849b0f183c186499b83aa030a4c8c0430ab2361a4c7c7c70e7126161a3876683e712440f9850e9307000424d49779242244424a49738686364a4b4ce27094a128c2fc8551110e1e2408c835e928f022c046828909b21a92486c4dd092d242e486890a91ff243447f48e3921a238a007c947001d23864a388e0924f251c49345ff92d217fa4b3c969133525464b48966911f2614447493d930a24f245ec9851179253e4c28982856f264415b4915932225da488c991122923ee4c888fa9177264445d4887931e221a46bc91111ad23a64b988e88bff253c2ff489792a217fa007c897001d223e447800e910f221c00749a380ea349c4d1499980aa12f24a2c63f097b12f400a84be8b0726644a2858290df010443740dd81ba085a449c07d1125222608d88889a3b00bc68e4f1b823204e205bc0b719513b5676a81f081d303a46c547998f321bfa6cccd99102d239e11e88e69e0f011478346758c4619d2232c62d08c93ade1458eb6999b18c46664cdd823a3912152c03b05491b0e27b86c2993b1ff464e437581f23372059c02d016503861ba80e099ef011467b4dc9855e372217cc23d05f10bce11e82f285ef08f417b42f5847a0bd217dc23d05f53c666c48f189dff19a477f439d82620e72744c6391d1118ee01b863a893f127c00a4d038682340a25ec48f097912fe24784be8973123c25c44d78922135a25dc48f097512de24784b69be732a46f94f198c720d6477c4f1786160c241c4833f084d3c5615f82b504ed3c4e26d861b005e1262788ce0f094908562ee846304293c3e78480149e1b18e47454f0b9a660922784c4cd0a2216142764f07823a0d14782c55902c53a0631c8e808e1f1bfc387467587e219d2387c65d0e1d3bae08d83110e3608f477582f69e0701fc1434f0188be109a77fc639102e381a77ec639067e0d0477cc81711b13bde32987129de717142e588909de339946a14eef8caa1eca757c38b1d5d3bae17c83431d5d3ba603a82849dcf1ef43f74ee58b6a1fba771c26104c61312770c63900463a0276ec045023208042524ed5823237ea445c38912422644445800f00d63b363348ecc9da333c46c586629127008403c88929d9f23cc453c969114d3b366c582869d9719a46c58e9c9d9318f41294d91808a3642763cd8b05053b166b881f10596039a760c26106d53a4e38d823d0c6204741a280450f0a0bea6c3c1d91b0d119632d86f308c921be391886f1d262eea437c72310de0cfc6918ebf83b22eea75ec1d102c13aee40588f69d73144c00a4eb7851201d40574e7b9cf605f275ac02f10a9354e6938d310d49333638d8559068a1d9a656cd7117d5037e1af812d1ae2037c0bd4c099ae23022160c8270581226e44d800e92af26444ab439d86b20e741864243848617fa477cd5311dd246e30d8d0b09c20a2c48d8ccd0d01247e656891e9d67186c68584e11236333433c4dd5806e3752754cd3111653a4612083329d0b09c413984c49d0709b473ac26f0989365e0178d969cd3349c6788d77842235da72ec5530eba35842504e45847a0e2c1a082f291ef0d943c3478591ee1e142524e1f84da13126f3c961098933fe2df850f18f716242f049618c9e18d430a4917925a14da460c02b11811ca62e28728895f130c00a44ad899a143a255c7d910f50dce6998d51050a) (ReplayFast.packedGroup 6 0x31cc7e6cd8903493eb60e981609583371c37487f5055a10ba4f1c6310f5e01147d64781916e262a2eac00715821754226835f008a1e0414584e10aaa342c48988731c4e256468984a71a0e1f3c7e2478195821754226835906be0c9c7c885551f96117c693878118a2276460a8e81090e13f4663478188be1dfc3c087731a6a277c4e489e31066121c17189dc9cbf155402284dd0bae397c740849313b2276c2de856a9f97188c3ce8fc98fb20ee27e3c4f518b13e2630c828b005a1384682849a8bab35645608d891f1217527dbc6391f6d3e265608007008a15547c44fc589ea13cc31c8fc38cd2201c7e0cd8b0ddd3efe2d887f09f1300b430e849b12262004713897b094e17d42fb862f12363dec3cb8f889f7b18e44374fbb9efa2292679cd8b19e53ee60ec80c09f6f19746704fb38c72205c32e82cb0ddd2b060038d5918e611347d983571a022b027d8c921124a24444c3849b092e363c26c87fd1f613ed66b881e1195a33c40788f6f1b152b060b5816f02fa2c044ec81ad03aa2b040a48cac9f6731cc3918007005a113419f8631008a15642538921124a24444c38d0b1776125c24d84d90be2363c4c28fb18ff21c3a7d7ccf101e13eb62538fab9ac235f27d4c60f1a893e763fa875c9efb21cc24e43cd8c3a00b424e891d100222ac4bd87370e620f341e78092909b010c27a884d19f13d9e3c887f51ab93d761cd8f278cd239941434efb922a260276cc61d093a3bec39c4ec78fee1d72639c0071a0231ca75fc4f5157d395e02184f5173d38e601681ad01fa137467c8913123a389c455808d0122002403582890516129469384f31d8d374e67a82850712109a639c793005a1874626ced9093521be6c586e8885319a46a24373895237fc06142a78fea10a2128c25100ae12ea068c63f0975001e00380d11ab20c9c1b940d19ab2001c39183270616113419f85450a860344247863b054e05f443783590c7e076425b84bb0aa2158400c8161119620041d283a71a56168c33684d709b2125260dc6691d161bbc31386211e2921be1538d59000e0c9c0be818901a218ec391830b0a8a150c2268d0110de313475f8c1a989b1c8c1578bba98373564391832706160e24226833f17761ff40b2486f837632a425b84bb0ada015c2c885c706e210c421e86ef0cba136c2738abd174a0f0460842a781a2001c22682a706be18fc25d804b1cc10a9e068863b091e3564003844d1a020a9c7888d590e460c9c1858389089a0cfc0e88bbb0ffa0abc0b242a7995212ec0258e6100a90346003844d067e0a9c31780d102fa155402284a7124224a448888b71bbe058c002849709b2375427e886e9307386c0b042a7800e356439183270616113419f854301a206ec0c4817d030e15544c1835906ba0a9c0ec8161119624945a1c4f51a250a9e0dd803700e236ac6ea80ab09b20a9c30d8495122639e40b082791ecd0a9e31c82a70f3e3e624c1c0450aaa18c42b784a718a22ea4560892112520f044888ddf182a058c119800514ba147c24b40d1800e113419f80d106be0d642aa81d302c239e449c8e0481a3001c6ac8723064e0c2c1c4844d067e340431880d10086129c4948ddf12163af41ab845d03aa109415689a30c3607f626d8f8e81a3001c6808543089a00dc6ac807101a201346b883570696276422e8177139203c416a848481a301c42b789d91c8e0de45a140079ab23e740fe8007006e034431d863f096e12ec33780190b5e16cc12484f71eba34c2068c0d1037607f401b8e3903fa18740388dd509b23dbc4bb803f1c8d03460fe80071f2203443e8898309fa31642d885470b321fc2068c1fd0c5e001c6c4861d01a213f4021882b10aa24a400280031bbe3c9c79981d5016903460fe80371ab203443d3cf6f009903460fe80070c3a011406841fd9ab23e7400386391f2207f425b866f0b5e16c460d87d109b631320fec1fd000e3e4460d87d10f4e3df43e8861d006e35646ea8dcb009a13642aa80451cda3e3c68387518ea2257260dc6390cba3dec3cb87cd0f4e338430f87b518e616c472b87e683fb35647ce80070c723e440fe84b70976159c025819083fb001c7c881fd0fa23df44c149e186be37724c1c7a7006e3564038804d1686391a3d3c4930f4e27820fec6390cba3dec3cb85db08c607f4670861f0f6a3c642448c1a83fb124c5cd89da800f187438b87931a0207f47d080070376260c31d8dd30fa21cc47d3c97b1f4b20047b94dd39a6213dc6288abf169e14ec1e885470b6231624c1c1fd1ba6260a7d1c7d10e613e866ac8f9c9a03154c7ab400783fa18b43c987170c3a340432d87d10e6225d44bd8b3b1002001c24d4d0183fa35644c18dd3091e3404788c05519b1374e27e80431e21260e38b861d006e356431d8f6f1ba601320fec7930c3a07f431885530afa24e44c1893e9f3f25d44bd89839c4e20044c184a683fb32a425b84bb0a7601542a385850ad907160fe859503893e766b6837380ea0dca18cc319064609da7cdcd511ecb19a474dc0751d3538e630e80431eca25dc03a8d311c713e6630f86fd0cad3e5e34b869d0cad25de31784f312ed3e561ac839b1b4903466c4863b0c5e01c401b8d5909e63dbc2528e471242244424a84d909b634c472c824901a2054457f830903a60d62704c9590cf9374e02284f313aa)))) (q (q (ReplayFast.packedGroup 6 0x3fce4898feb89c200b424e4fa7823a35e27acc38f0536114a796c0d30c32001c7968fa71d4509ee03a803704f60924336866b03693cb67ac863f096e156c7968075006e34cc6e0900504913d667968f1101a6196c3168007068a034c30c8719047a3fca796c0d30cb61864003871909c200b46b3cfeb047a2cec315862d096e12ec2b3803f00a20474036888691f301b432d80f709ee1bd426f867d11f225740148e51011d23e607b8a651ace31da069c00701a63cb447c8ff71eb13dde08e89909eb30c4c38c8f771eb13d9e11e811d204123e600380d31e5a23e414e8f6702463fdc01b89a300ea370415a80ab09ea275c66c900b8092044c0be4ff7800e034c79688f9005a34dc48989111c4e24bc7214fd58c620d0c7ea4e4389ba03dc27a8d171c863dea7b3cd2701a60a747568f2d000e23e40218719023a0d040ec8f67006e01d4739899705f613d419782969d5b0e3c7564f67800e034c79688f900da0474021823d202535266168e4291f3349c6788d8b13460a0c1438289053a0e2447c90231ae2187407881e11c161f0c377862b1c7123e61898719023a0be476b8db311f226046a486310ab20d146668f670ec535267bd8d491b3d3cb606980070e3232a468784b70976154402a8f2d1a62001c0698d0f195212ec7fa80549e5b047401f80191a4e356c1428e6507124032477c1d92015034e0038ff7201e18bc0699025008613f480a84a511de3cb2812cff71346084400380d30626403c3178037204a048c7b78caca04b40644778cdc81a7403c6938ff71a6201d4142861d134600dc6e08e33071e02ac26c84f31ede034c021897681a700dc0698dab01ae2fac57f81d30245403e7fb900f204940ae3168051042212e4813c5511309403e00383131e22349c6988075050a268c01b9027201d40960038ff720493c4624781231e21409e18983890c3a1c6408e804105f223cc47a8ed7100236a44ba87390e6e1f1c3c787930c7e12dc2a89027205307641a08166a04f10f422288d90c0a3e14354500f800e01447ef84bb024618ac807863ea04b123c6938d3100ea0a141c489a3006e1c646e08e33071e02ac26c82d71cda244c76b90111fbe336402b82cca023045c091834105f53b4e769842a9e031fec7804ff7805a3fdc3178d371226389c41590192021408e6b88cf10422407e0f880f0a03301142aa84a69fef001c7fb901f2031408679b800f11e9407e03687191fea015425d863f0f26407626e83cc9feb08f408e8ff4a037221c450500f8e3234048075019800e3fdc1898051198e12ec321863f0c6e40640918fdf006a00ec0c08276a03300b430e87191e6e137480bcfd111e5403e3c98f37068a36cc4c087629fef3fdc317900f008613f401690158c3a2152809c02d110e244c69b500f9fee403c808c17d024613cc7b786fb1959403e14e8cf11166001c4cb8719023a0d0417d8ffb9ff623ca7eac61d1faa3b7c24d4fff868618bc08e8559130a3b0c17d4ff7853a349c00387191ffe3fdc31f84b7097615442b38019007e04741428389071e40360ec83412017059c804cdb505f5401e3e386a89fef349c14e8fff200601b400384f71fee015425c855d09ba310c802c5af0a8d400e15682af20030e3c1404fff853a001c38c8051116612ec25c862b0c7e15441a187fd0ece3ff64c38ffb900233ea758c2fb05ee0e247584ff981fa05f27fbc62d09ee03dc0208345018a22c42ab894f1af93fd630e88e49fe73f542ff89869fe313840168fef9136247424e4fed805a223a7f5c91309393fa626d84949fcf0e540fb4fe5988616bc2a3859709cd3f8e717867c9f9f05fc13b4e2f9c5e25627cfc9751d451cbe397857c9ef303cc0764f778c62187468087931f3e1cda7accf7b0f9a3d5e30e83130e321ce44ba897b1dae2004796849a98e707540604c1b91e6175649284a689af24a445b80c4800f1754639844d1ef231cc3918bbb000e175422682511eb1001e6ac8c730e460c9c1858f57000e113419f85d5091e3e4431f835f06b212dc25d85510ac2156c3bf87730032012c02881d91aa20e941d38c1b0cb63ddc3e3874f0c0615142d184ef09ad3dde14584e10c361a047bb895498e73d5c0038fcf0cb6246c6394fdf891e3f6e0288bea9efb3df44ac4fcf9eae17540038ca90cd2343c25d806d0032015c02a8f5d03b23f6c7e78d591ada35447ac8d649fb717546878ca90976015400c8f5d03b2001c03686691eae36247a58fcf85161f4430c802d09c21274489891d10e6341441888ab12b20c3c04986831a060ed43788ac09e9735647a54f578baa001c6ac8fcf089a0c9c391833f005a0c2c7ed8fdd17760e9c3fe8f5709ba3f7c3c787611fc3261c40084969fbf1ff431183b90fb21e5440f8c749fbb188c2478ca90cba09627edcfcf0e4617547ecc48f0c7e10ea7ebc35706193f3e7e785d5000e3f5c38b8f570f26137467d83cd122601b45e88d0f1a1a368c3fe8e6a9df71e4c38b830b061a0c3c19f87371df635f27ebc61d0baa123c0038f910c7e12dc25d8567007e012c02b80511f2a349c0ec8ce10c3e189413b82951ab60ad427b8b9e9f9f17546ac8d6d1aa20a74693830b050a182c00c84ba8bab17546ac8d6d1f9e1c8c0d24fd59a0235f27e9cedf0ebd3f46400849c9f9b35b46ac8fcc9f9f1754639cd6d1ab2) (q (ReplayFast.packedGroup 6 0xec3b3827713162f44485899d054a1d3c3d4838506f6117c4128bc4854b1ff43e387d90faa1d0c3ca881d08be3c0465286b310a507f63ca8ec68363034c2a2854300a212e400383450ada16442e48cf109d203c426e8bc7025e08420a6ccf1071e3ce208fc0d30662001c152861b0efa359c08f803700ea34cc6e080ab049213640a681b102fa05fc24a89131c4e20ac7a981128363010c2aa81b1201e07f480685f70733175446541b18086370432d882b1242389c4ab892d2075053608f80371ace034c3be82a5000e36d403a8d331b8200dc0558dab0bb2092426c80f3023a01142aa8e431252389c6ef892d02c614e437a8efc823f034c6b3877d054a001c270802d1a16244c48e8e27106222ac0a6806d10562f3c8078121023e15440d882891e8906c63a48669066233ac1fc897107120e6422d86390cd21c742a185451d623a2c3a2878911220cfc3fa8815084e168c15680810505048603681a71b3603d4046411f81a60a943be8d0b123a22ac4398959029a001c11e8043005a01b444d8121023e244c71384a71056359c81a84a309f213ec0d88289201e2f3c70a87e51b7106c6036802d09c2351c0478d070b4a03d43e4858311a206c26dcc33107f219a42a185451b72020481c82828fcb359c3be82a501a6342c4898e27029a20ac3a4c6390e3a1f9475887491d153ac6270849109da274a0a6c0d3054a1df468580071226389c721814d1d6136e627084ed1b7215946224eb182461384656849113a615142764e43a03201142aa85f70c5e40ca6b3c77d054a186c0038d010c622fe401b80751a66370412484d91ace010c7c74d67800e034c152877d1a022fe401b8d671b6b048c02685451f15359e38d811d008a0d14417903297f318c438d861b047a342c79e89130cd2389c76b84a72032002c021902319e2362c1a19029050d1df615280d3000e08f43be904f0c7e3f9408e84bb096e010400880190aa22fe46998dc1049215147f484e7122619b473c8285201a0e3a5fcc0410c362fe23bec2a50c36001c11e871b1a021df403a8d331b823c4408e83451ace0104817865b0c5a17fc46588f31fe23ac26b3c82f1a1d2f3e11e811d0082226a3bec2a5155e01b401684e1000e1c6c30d8bcf00aa12ec3be8ca8979f08f408e80411fdd2abe01684e1000e1c6c30d8d0f0efb196c6b342a581a60cc40038d270c460fc414e86a30d521bc426c8aaf006e268c03a8dc1054a0b64142897101560e3c0798db51c861c7442b8bcf0f3e1e843be848d02123c52721cd010c62415468a84f51c4e24b42994db59a4e034c2478fd5000e349c14e8aaf00ea0a141c78f1106820474069862307e21aa40148389066237044b8871b1a02414417d8db51fe12abe069862307e2349c14e86a909b21a8c0168aaf20b21c7442b8bcf0f3e125c48989111c4e24bc82d882b1c85416e14e8d27198e33c414187111b1541660698aaf005a188c1f88d27053a1aa426c80071a0218c482a8043094e248482bc911092d4156318871b1a4e33c44598283132e0d0c6c590538ffa411e3b39041930e26044928db3208d2abe69380d3091e2abc7eac63f1a692abe069802d0c460fc4693829d0d52136419880070e363404828806d155e015425d860b0c5615147ea84e9068602041c78284955f1c6c11e811d068a2abc82050519a02001c38d80d30c460fc4693829d0d5213646868fe11166182c1a18fd49df318e41b28ef8a09f01542b384b8a09b200424b904b89b20a74354504993ae3a02714cd7106ca38a2823c2fb0016129a822c11d02c53bf60388dc1006e1c741a08efd102e0b2c3cf879d03ee1c4c08182df01553fa630d8fe8a087123c74050418082047446588f31fe2040417d8d9b07120fd281fc7950ec540f6405899ea07718bc30d86f509b613cc7b48da71c6e11fa816c63f096d3fc6020811d201a04042354fe58c7e3f8602884ba9fab2f3c3c78fe10ec53e7e17c8ed71f3d3cb627a8c5097f301b47f841fd8682047411e902f201a01ac03a902d1195034e79680d30c32001c0fe83131f123a8c79889e392f6200469b41fd97f23cb4069800713c607f47ea84f509b63f92810cf73106e40da7eac6390cd218646788d8b05061bbc37482891a6634b440386f109c221cc3e589590d0507f630c86311a023f5402181fc9fab19a46788d8b20460a0c7ea802d1a65278e3348719023a01142aa89e3201e0d048108cf11b160a0c1438d2d0712244c76b82faa0730ab4639c17d00da03d46395037808613d42514f538cd20a447a950359f8a128a819c11d0cd233c46c59025050e0d04818c3891b9b373417d502f823a19a411e9025201a232c4638db305f60e241428d3300da40b60168966a04340347d2cfa511952fe67968ca90976015401f8019096e1544687866901a6001c81083130fa240b47328f27201e1bbc1d18793068a0e542208fbf0f562fe2816ccdd1b6a4032810c0071e5a32a425d8055023a00fc00c84b70aa2343c3348719204a0d048069021118e34cc6d9828520530e2417d5025871e3c9a810cf2d1a1e01b40038ca90976015408e803f003212dc2a886690e320d040ec900d1196231c44a8db305f60e2414382ad202703dc060500f8cd239946cf500d823a40a27fbc2ad1a853cb679680d30cb6001c38c823d0c3218bc59d89131ee5) (ReplayFast.packedGroup 6 0x3e40898a5a83871e9c0a8c00702a20d040e1862f0aaa011480c89291bbe41120e1c00702a20d0406982510e3a123c7f2863f05de10ea0a8c007023a056c08f8151038613f441589211252255c6ef8f3303762afc13d82f18cb6186c26d86f519c60f4433e427b82b6047c3cd8f2518022dd46988433169e0f1460941c382a2034c128848f0c7e12ec25b80190ac209ec19f903d04a2056c01b80d309ee1bdc2eb8c5518a61c2c2f08def1a6a070c343824884f709ec0a8815b09ee0bbc5e48c011e4a10f45ba427b84a218fc25b855b0ac20544069815b023e1e6c30d82f1067e40f413d895d126a13dc26d8e3685e3056c3cd82ef02a109ee3cd87cf1106252c14484d904f50bbe30d82510c7e12dc2a88041000e047411e84f709b61bd462180290932244c4888e79110e24bc0b380b90a650546003811d04a2056c7f2862f0aaa011480c89211252377c6fd82f1208a23bc177815b04a23f940698071006e3dbc2798c01174e0cb40a88147004a011c0c88dab01da09e405548ef800e056c1288fe50aaa01143179019124236cc4948ddf05e2047417c830f11dd23e610880ec91df18bc06990191c4e24e449089110aaa094438e857d1fd215e43c786230bae1f643a742f1823a08f43cd861b0cb636ec178816290a71ff41a18d0d0e3604747ff82fb00a236cc25c89810aa21d9a3a4c61b0cb617fa128c0070e36047c0698d0104a20e2c1a1874910a6234441780430c620ecc82084a70fea1fe43b189210f1e36cc4888db705ea0c3c477861b093523be31187d90f92182c3a748d1823a0104477485386860e2c38d862d0ffa0abc3b38981131636cc48582fb19ce04740be4749800e09441a1811f0716340438d815b006e34343a487670fea1ff468786b302461df43ebc6691f811f2632e86ff1b8d1df6306804c8e93001c4c08db305f60474820877c84a33404003815b023e034c1288eaf0e921f2441790371e5a13d44908e271802244449c85431fd21f5c2b487d90dfe0e547af85bd086638aa417c0550fcb32a425d47c9823e001c0ad8eaf1a021c6c08e8345008237323a4c11f000e056c75780711a1a343c16586b31ae2407a359c3450d65094606985431a021d2427b8c5104a21f242b485bd18a61f562ec817c8f93056c78842519a02314400383450ade2f24128837906dd1d263a487a782b600dc09187a70efb048c0ad8037091e01323a4c15b00e218b40698d01000e1c6c01b811d068a20bc311879b05f61acc47a8db3091e3f8402889411302182c3eb8763004a1f643c781470e9d1d162548d610eb91cb66b184a88d671c6c08e80450ab2306c17d45e5808a18bc01684dd09e612944908db3122235ec24c45d583ce03b22c1cecf01210ece38d904685db3b0c3b341b189e61cb20adc02d023e001c1d9806d02b60a2c6858d47123a06b45e7817c82b7056c17683b301a606c427cc4f520910bb60d883b3008601b427e882b125222dc17682af1a9d0bb60ad81b1076613f44158921000e08f4036802d00860adc4948bcf06ca2f241768ba7023e05f40a881ad157d0ece0ad80d3023e001c1d984278c721c74678900f0cd2362c14382830dd21bbc16f88111c1603c400e843b1d16189c15543b38362047c003823d0c5e0ecc811838b09f2186c270828b0cb6342c79e817d1226247443981ad08ba389c41888ff12b2351c1e9867d00120bbc25286af0d66109a27cc3b31ae2048c069815b0e3a06c408f862309f21e743ec874f02a605447da8beb035a26d227cccc70766408c08f845f0ff605f40d685db09162ad460b8c1f0b5a17042f243b3836218bc003811d0aaa011480c8921125224446ef8d0b1af2331c0698623036201142aa8007023a33c40ad871d042222cc14c8dfb01e20074023804f087618d472f82770f3a1f640fec32d0e9d056e06981b1005a001c38d8d010c620ecc02184a71242389c4928911125a261c685815b03fa13e41a18fb089f339947af81f70f2a3e720fec6f109ba03dc27a853282b7034c0d88d010c620ecc02184a7124224446858925130e001c016806d12522f3c45b87c10e36047c27e858303fa056c3ec8aff09f231646ba8c1307620f1c1e48c01169e022c13c80bb16e90ece0d886311a02001c38d802d023e0ecc2ea8d7119e2408c3348bf91b160a1c1c5834301e2382c3e19041207e35722eac6310e3608f408e8345008a40644908db3056e0bec035838907163c9a1d9c1b11a02001c08f83b32046160e318871b07160d0c82943b38c621c6c08e8345203224844928cf117f236cc4c38d2705f626146bb41b181a6047c24781b10e3a413c31f8fe50976012c1d9843b1a560a2c47c43b3800e413c7f280410c7e12dc2a8806d023a00b411e89671196403480742a58e3601047b341b1829e06c403680070e3600b411e82a50c36138424e8913123a2f3c02a84bb0c5632a432d8b3a854b034c0d88d010c460a9402a84bb0972182c654856307661d3c3c784fb127e15f227dc801005a243227cc06d005a06b407a83b589ba02321d9c0d30e861f643ea87950fee207463a42a580da001c38d802d023e08f408e834500823fb44b38f67114a23cc17d83b5076603dc04541b180a212e47f086370c86182c3008d0f1a1a340400380d3023e06c42b18aaf02461c6c66390231fbe0e2c1a187fd006a))) (q (ReplayFast.packedGroup 6 0x25643418cf11b163d4c71686690f8e1ba4141871307c218843cf874e8657005c3a48fe508c60cac225847f0fc3196c31780071e26196427986f51226304c641840f0d75112e23187491fca005c37987fb08951af637984f30e163152225c65b0c5e342c4898c8309e61aea195c017000e046c070427b99ea374c101c44b0d790386270861b005e1f846a040178e923bf4231862307e236e403882a901c219747bd86a30e02080c0df8dab0156005c740420387e2188c38e846104f612341c2832b0e9d03866dc82a900e23bf41f886230e921c747f28463040606fc6d58ec701560d0400880eb132e13cc6008bc904960da4070837b0e9d080e2318db91c960aa40388efd07e2188c3a4871d1fca349c66389970d463dbc101843b0e9e18d4388879c87c71704411420389e630045ba83e307b62afc60982090406296c06b8afe9b733bf41f88623000e00bc6938db9209a23ca6dccefd0e92188c1f88fe51a4e33c414e82831b161a8c37882ad1b7217ec2f8862f09e633e471886be9b73001c08d8efd0e92188c1f88fe51a4e33c42318997053a0a0c6c5871d05f20c3c3a7879d09e636e27b3c1e101e13d160108e809aef0c3c17947499dfa001c2318d0d1aee01c43a4861b1a663d147b1cd8b0cd20a0a7a2c11b1a660d0c38d823d0ffa196c2ff8dbb11e6261c4b18e4905ee237c3af8389061e180c307878f04fe1d3c15687dd0de633b26bbc4630e363434003811b047a1d246bb8f399c863924799c8f31e5b20047894d778c363cf23a4c7491dfa001c08d84630c4633c4693829d132e0a0c7248d8b11e625446bb47d3805e1f4a3a4c46306861c6c6868007023608f4687805109721ff42a88767130e26046d98e4919e21d244cb4efd800e0c5408d886a9dcf153c0034ee59a1a0d1c80c8e1b1b213b3e3fc8ecd8f2a1d82763cd7103c2056a75fc6ff10f93ac66b881e11b993a366a88e2c9cbf0e0c2464e558e3a18e43ce88071d1205bc46c4e498e360d0c17d47278a761c9c4484e43871238b66788ecc947b28f417d4dfb8c663e626e6ccf11b1603c26dcc7fb0bae316c629829d1a4e1d943544ac18ca21c4229ec71d06be2b02121c4f30c32196c317823d0e3214f4121812712ca2ed472d841f19611e0e09f878305f135de27987fd1ace35da6dac71706860bb45da41a58e4606926bdc29d1a4e1aa26bcc5ad0bc535de14e8d271bea33d43cc4d678ff61bdc360829d1c91358e19f8343158135760e780f0834b0c840d24d2b82361c6c1a181390ece2f4445c4ac1825a0c8418446599e2638c465844f98c5e13cc2524463983613e414d80071582079c3438463204608441c78c1f008a1154317880b0ab2196267bc0070ea608ea560c007005613e414d81a90d0e13842318cf1204608441c7827f02320a24560804501da113c22a80f3067e202c04885591d1a2282673c71b16751f4e26e87d2999b0a240494179871a05e227ccc1b08c6001c27c81e70d0e084407680f309be1be47898911125e14cc2798c1f99e2409227cc4f918351f863f0849c91070d641c68882983708446a14bfd871a0c845fcc72306152f1e30c8678978b1c4c37446599f1a3c4a27cd02309f2001c0d4802b08c61964560c1cf023204e445c8e7919ed19661088f790d0e33c40a68211201e0e3c13f86590de60a24557c61b09c2395433e4923827222f445244f9a046084400381a90056118c08c80450ab2248c0768ed5118e22ec678814d071e04dc81280eb0c1e0c3c3fb801b09f20c2a491c463000e343434380f30352137c49181cd0122228473c8f070851248e37c85590fee196c27986bb124603ba4a5c011002611e2477c38d1b1205e2441cd8906191e9e1c68d89060d1a1e14e88b28bb71e4438b875c85930b244c444f9999a38b478344639fc218240a641fd820a09da0bcc12d1fad056e0388dab08f105461568d5e81a71bc4351400781a609440a881fd054605e40038e890aa240dc08fc92112223fa2003c11f03fa1f3c0bc82a3000e056c0a88eaf09ea136c7e38c0118861ef477244378bee0bea0bcc25102f2047c003815b02a236ac17786391b161f5c6e180ed1022382a177c1e71ec50a8e0ad81790376047c00381511d5e094431c80d30e3a00dc2478d0f105e12ec25b80410032012c02b85510cd2403c745834103b2403431386211bca241456081891bae09da0fec1fd01a6054412884f9208507f60a8865d04a23dec069862302b605e40dd86390e3a00dc08f80711baa36ac7d980ab08be0a8c34f869704f6371c243843703f905e60a880d304a20bbc7448639100e267c2ed811f000e056c80781d508c6048c0bb817913763362231c1d508ba071473181c315e10bbe08f82ef023e09440a88f7b08c6034c13d8489201d176e12881510c723f0c08f868705df1f3c2318251000e056c0a88eaf0bb6403c2448c1d17fa0bbc60b468784a20544069811f1ef63ecc231827b09131224135848a84f7272474041c386ee12120a8c25102b600dc08f800702a2048c827827b0716070c15784fd16ea275c60080751ba209e402982cd05ae0b540558c13078b11740dd42ef8b563b9a13dc25102a2413c0e1882b1242255c021862f02b6047c13d82f11ed206ec75f427b84a2054482781c309fa275c091815b006e3c9413d8b751d7e374415881bb0092) (q (ReplayFast.packedGroup 6 0x26ce391830b04f22cd24afc723061e0f0c185827916ad1f8e3ec8d270c460a241e383bf050a1a8c35483a50e0e352c3f148c99ae2005c00381af0b0711e40f0808301fa27e2118c5e5026204b46b88017000e00bc55d84dd198e33c41eb87230a2e0784118810501e23f947f08643055a1ff431b8d4b092e3c5c485891c8a2f06bc041811504e2018424289b317d504c600b8007005e2aec26e81af19e217942c181310a2e3c6c45c88bf1c4e39e441888a71bc603ac23c82ad039e23240d88fe50ffa0d1c21741b18c5e06c246dc2ad1fca40ac2fd8cec9193001c0d784dd005e0ebc1ff80931a4600242a884f909710b263ec80070232188c7e583b90f1e0b244af451787ae005c22f87d9000e06bc6638d2719e2188c07981050a2e3c6c45f88a701220a241e382850d461aa41d287070fc60a0c15e8d4a8fc706bc55686818b5e072a28bc3d7002e117c3ec8007035e188c18783bf1f960ee4048878f11422f444af41318b06005c0038abb035e33c41188fe500a21ff41a38131039e145c07582ad085a24144a78873205617c467c45178432088c55a42319a4e001c0d784dd09e6310c55f8c130b6e08b41188ee50d2e2322098c583002e001c0178abb035e331c6938cf10bca0f5c31180f108f20ab415e80f3020a04c41c482790a2e3b2c41886810fb21a8c3838d4b0fc5145e00b80071576349c67885e507ae0c3c28b88310d021f8e7e587fd068e374a340c8311906005c3fd86f71e021b041a388da8a2f046401781af0a2d04c60038119002e00bc26e81af1a4e33c414282890122229445e8acd002e001c55d81af19e2349c1428299198e0f5c2f287230c460c2c1838023026210ec0aa837706f60ee43ec87e303961a022c1c0070232005c55d81af198e17941eb808308ba160c1878d031a57122434045e5802e001c55d85e51ae233c469581e101e20ab476c80170716001c188811b19063b5c72482f905e63f942fd85f709e63d543624ed98622046c0d7802f1d2d34ae2f28d71002e001c18881af005e020c07e8aa909e63f9425c8d0d0ffa15446954d219142024a2f2c017071617944298fe49577408c00b80071166368c79f8211051234c41c484dd035e2aec45088b90122348407985d49bc700fc27c80509a0b00bc78d4d03805e188c3ec8139077222ec3c7893b1bc52aee00b8007062204647138ed705f217dc38d81b11fc91a0637b868115752ade6638d2719e20a0c35182bd0e0e09da4afc7fd068e34043b048ff825a0c2247cc28507121ff472483431b66240c6e948db89e63f92340c0170e2209cc32284871fc213cc55b4583823206bc01580fd08ba074c10688db026d0f6645e8f1a87af001c01785830c32340c00b831709b60f5c24e8ec7123a341408c889d1b963b6409f43d78b06005c3e88d03000e0c5c01581af05160f6472183d71d6223f408c88bd027d0f6600380171a06160c3e8861911f20a2c26f81af062e196c37a868112aa257c64188ff07ae0f642008cb119da3f9247cc28b09be079c47c8e5112ba1a0c10888cd8dea233247cc09501e623e24bbc89d12f9160e6818007002e0c5c017861d0b06197424d891d115622744bb8ec71c63046409e4d6f9a1a34424bbc02f09ba06bc6798d6e8b07001c30e802f0b06340c00b831712ee36ac7638d3102323de409f81a70162136424e891317a23e3477e4977800e18740178017062e13740d7849d122624745e8889d027e002c08c89771c613b660d38d031d8e36ac003861d005e005c18b828907a202c426c8ed90e2e3f947c6c04512ed3de6003861d10bf00bc42f4f69835e04ea679c28919e53bf67f280510972343438b90269dcb06740e54ecb82323a5e45c813e9c6335c47f284b91a1a1ff42a88e6a9b7340ac7f24d678ffa374a2c1cd03000e079c017861d0b0636ac0ad82ef007e014431784f310a9160e00b8d63000e06bc68181e7062e408c1088da31e7e04640768719071203cc26e858305f1358e14488b29a07001c017801703560c5c30e849b18ab247444e813a955311745548ab713fa0b841be848498030c5c5e4c11910d5233637886f91fcd0cde1bf83369133038468e8d0311311f862aa857c88c700bc69b43e185123a5a00bc0170fc20f8400384630a7a3a32412c119008a221a29ec62f09e6207c190853d008a13e44908dfd122225947898d671f95207e017861d10aa126c022891d025a0d7c44e88cc8fc3005c746846307c2207c41287fd09e61bd43f0874910ca3152412c017000e207c23188250e46186c1f0802f1a023b9424d8d6312262f4476748258c3600bc38b87cb0f221cc44bd88010935207e00b8f4e8e9313cc62d447d904a164c40f43e188c6343c7f28051097211f41f046bd8b5e152223ec7fd000e136c23e43e180a212e47f08fe508c6343c3fe800707c23464225847d8a7615242c2858b0b5e209c627444b8c12180482543e19fc2014425c8fe51a1e118c00387fd0a761d4c2a485d708da31b2070c02f1a36364200bc0e1002e0cae0388eca802f005c3a48fe51dfa118c195862f000e3c4c27986f50fc2244c62a847d10ca389c3868c5b094218d42a88c9c8657005c3a486bd1fc9080e101842a81c3005c3a48efd000e046c19580e107c21f743ce8e89100e11fc3a9887e87c3073431c84e10c361c7478986f910e6) (ReplayFast.packedGroup 6 0x77e03a8948812b00ac1458095114239444ae867d0be6221a01ec017007a400c00c86090975034606282ef1b4217e44b586be8173005c27b800701a2077c1d78d31002e001c27b80d103be0ebc52d839300d602e469389a3050a110c57f4393800e005c27b80d103be0ebc1c9802f0082046444388b900ea349c1428d9707350ebe0178041023201b407b84dd035e26ac80d808c83bf0344003801709ee077c6988017000e13dc06881df1e4a03cc017804102320e4c177806b1a4e268c158828507360ebc00383110212063e0038ba706fe063a1d7c06502250e4e11e81fb80ea349c7ba41df81e600bc020811900da13740d7808d1142385444380c5047a26dc4f282ad1a4e0e6c2db8cc9050d0346003802f002e13dc020811903f6034479282a9075e03e423581bf072602c427184e519aa077c0f5827b80d609ea0f5c007005e005c27b862f13aa3b720efc4b919ee07ac0ef853b0b450ebe4d5827b00d60bbe17780c481a307ec003802f002e13dc020811900da03dc26e89ab111e22943e9808f08d60a2406841fb83f60aa403a827a85df223c458427b871e3a1a0fdc0f3002e0444235829d01a3137400b806d000e00bc27b8041023207ec00c801f04f622844ba808d034e0bbc4418bcf125206c406842ef89ee152c1c68bfd07ee027430e8717131d09ee70a80c51a4e400a106c317027d07ee01e80c51162223c11e8f1e813b0c3c18a838d03f500f6156838f04fd005e0038017007a02740d781ab00e23b1c6d5820d1a1e0bbc30d802f0232349444c891d061e230a106c017000e027401e82f102e31d44789409d82e209ec763801700e20274199845d1ae200f40038f13123a238c6c580eb01e203cc0e7820c866735c4165901e84f7001c01e8f1301db247444e8d04813b05c40768ec704f635c4038809d01d60ab4199409d807a136c0b880ed1d8e09ec6b8807106660ab4078809d09e62afc0508c42866700f437a865b000e19647f28d0119da259449e8e0484f703b481140ff85120f5a076c0ed02e201c401e800701fe09ec7898837036109ee01e84db0dea179432d80171fca3f8402887fd068e18240758479055a073c1998ced051225b413d890b075e10ba076c17101fe01c4003821101d903fe003817101fe062c6d54427885a10ac19f838906190f661c1848487af3df433e43c182320c4472243b186820bca133c045068e3c12076c0eb01da011c0c581e682e3005c01e81711ae20ec46788d8b0cd23ac4075828305ba0aac1338114876305c46b88007002e33c42c18017007a1bd432d828b01e62aba164c11b06220e2c17c4171859200f400b800707ae05c4687804519e2362c3348283076203ac78989131c4e3b5c1e08d6f0c723534374862705be0aaa1e0c09b084d0ec626f80f3012a22941ccc8731e2505c6164803d09be005c145865b0dea33c40b880f30c3619f44aa8e2719062f440d88de311b603aa199c65b0ffa33b41a3896312da255c485867f085a0ec421743258e363cda164c21103da408c0b8c03d09be05c20f6c0f301fa17520b8c0070232005c01e802b1246025204dc11b0716392201ec017000e07b401e81af03563b1a01ec1ed1ae2026c01e865d07ae005c0038cf1198e362c758828304623734075845d0532145c04181151dc204b40b8827106220d0c1998aa683db00f40f682319b16268a10ac4d9092d080e00e8e8083db00f46878007008a046404d865d07ae005c0d78cf309ba33c46c581ed012203cc07580ed003a073c7408d0d068e15641cc816683db001c01784dd1d4e2292098c8251a41026e811803d1f6634341658f611a1e005c00380450ab2129c49089290f82377c4718ed501da03cc04d8dab09ba06bc6b18090813706ac10a403d826235c401e8071013611e40f68ec7002e001c0d5809d09e62afc2d981c6813b35c40b684b88137080c00b8007007a04c476381ab15760f5c31180f3020603fc1188723025a013404f8039013a026c16487d90d4e1aa438386090d5a3f8418484f3061e2aa2164c01708ba001c0d58d2a84632aec00b803d02623b1c22e8007035601c41eb811b0622349c35b8d3111f23f942798aa9033a071a101cf6f091d04c655d803d000e00bc1eb8623002e04c422f87d9040622e47138c8317a206c469389a31a62034c46d4203802e001c08c8203078204f2101cf1b000d04c655d8231007a392c03883d70c46005c0038131034e06ac6d58d27134634c414280ab07120e9c01c80331296073c0f482030fb20b2418d8ab685ff0c3c164cfcb0ffa0d1c680816482632aec118803d00e2001c1eb80170262349c35b8d31050a0e94164801100a202ac27981c70452304a164cabb046200f40388d271a620a141d283a70712268c1eb86b70c4604c47258007005e11e41ec81cf03d2080c3ec82c90d520c6c19282ff09c62adc2d1803309263742101c5e50ff6080c411842b0bf61d24482894f1b71080e3fd86f704051796315862f1fc10f661eb8abb007a04c403884790462005c0038d270d6e34c414283a503f2071c2e484b909e62afa118c017000e0c441c5885319ba3f944798925036104c6003802f01e636ac0e9820d07b2237201ecabb000e0f5c00b85e519e2331c0988d71025a2324118845d08be078408287d901e20af43f1895f13660c9401e8fb51fbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39944d14de3847a00bc30e87190936244c48e8ed71e5136e606180c700da36747394db59c3603ba6c2c11b05ee0bec1888389053611526b7c6010c061b9a6aac4f109ea32a425b48a3835200ac45148c38236230a5ddc7231775353e26d861b01f20754298892d1262385443984990002000c06140d39c961ff43608d271a62034a695c0fd09ba14c2690c3dd0d45038e6ac8071006e2724723804d01c6074c5784679806e186433c867d0fa20a246e080aa9a3f1ff43384d1584e2044a686c041201906e66a88e9a80e701cc0dc8f0a9a071c64679c31519e533de38c89b319e7046c17c4ce78c0218144484cc999e20a12621c2ad00ea19a474e4bf982260b5c17281f687ab0a243e883d4974f15042b4871c96c3073c6c281e696af00ac0d780f70119224e1878325064d15c62c885970ad913be277858909d515be2b8856e8cbf0c2c1258371087901e603e80791126168c276865e969f16142c884e68af715dc2bd8496967708446af4b35857a094a57fc4f70ffa29e2566c6191f4519ee33d8eb70cf12afe261848e9577185c39b4ab7892615ac24746898d1239b255ac68919f521b638c811d05f23374436421b9af2086a557c06d155b00ac2254aa98682364a553c7690c29296e38b87fd0eb927e66e8802509a213b24f2c62b0c5a3a2a4eac5510aa61f8a2b3c5671289135e81b84f50086135a4dbc6310e590a9e22f82a692171c6448549b387120e2c7b249ab85f2264e47a8b330275257e31c878892bb167c288494b833e17340ff4179802a05e24a4c71b0686154c318804309ea345c3968921083636cc72448f98ac61f8a164c71b06860b2447c492380ce39d4089490b9b2623e647182fa91df0abc06348eb8aa2155c2aa89448cef1e4c33b48e387123a6a456c45d115914fe40b881b0ad9066630c8ea31aaa3d420a1ce650ddd04ce29f81990266050a46ecd1905360fca0c6c3450e361d8a0c5c18b04e2063246dc217043a02b211ccd75047223262eb8c94869f0d3c2388d5e91870c445b04899872a0a6c68c8ebe8fc732a425e46c387121e0a35bc0e709e20ab4362453d8c62345c25084f1066512e63178b3a878318fc1ddc05109790b3e38e8fd8851b19746e341798c7e159c02a84be80df005c06884fd008600f4157800702f20f04154802f0a7a2d3c41589d5023624844948dfd056e22dc4b2806f01921b0c23f81bf1a32304c55f8c59059e169414681b3077623aa1e0c06d0056010c15784fd05fe22bc225853c85ff01b46a74179802e034427e87e281a305e406880550976190c30486010972158c2ae904f01fe005c01e800705fe153c35b854885ff0abc0d780f705fe0b3473e8f5b05b227f435185b91dc90bfe0d787fd17122a7441383b70b16072a176c09b06861c6c176417981a2001c00b803d01fe413c05c8055097618043048179025a182c3168898831f354448c41798ffa18b415783430e3636d414e876707e2261c35189510de21b02068c179002e00f40ec8041000e046407f82af0172034471f88cb118e39e44a88895117636cc36180cb018e0f04035806d1b3a03cc6938285031e0e2430e82ff027905e600b803d000e046407f8179002e00f40ec80d1802e0104003811901a105e60ec8041055e232c4638951112a36cc36180cb0192346423f806b00da36740bc81bf12e2265c1a08d76913306946a8861d1df505e60358f1e82e3265c46840ff89ee005a01ec017000e05e4317804309fa05c407f803d03f734c40fd48538e4602d201ec0ff002e00f4003817906221e6c08d84fd008618bc75a882b0be224846d982f882e3186c75a403d81fe001c017801702f213f4021862f007a1f8c415885511de248430d844b055209ea07fc00710a606bc00b817909fa03fc3f18abf02e216cc0e54853802e01b4003802f02f213f4021882b13aa248415b844b022e25a45fe47e3800e3404628853b0ad216142a4474d9a4e0a748014749910e3a5a33fc95b117d03fe036802b008608f408d8887117206bc01581390276045c08d80fe8cb318bc65889650bcb37f468a444b847a046c15b43fb847a339a1e4cd311dd105e60bc803d00aa12e42ae8017000e13dc3a9854918a616c42d985d70bb2316455f8d750792304a1cec11b1a3d05e601e80550976182c25c855d209e0e740bc43d785521ffa1cec007005e005c27b878b0a9e15241f885af0896310a0f5c61b031e0a2430d802f023222e44aa83fb1a09063e01788b91226341424e81a709b202c20b8cd89073903fe1cd85d481a3057c05cc5511a0240b204acd27071e264a01ec0070172196c37a802f0c36136c07f8007017205c415680170cb61bd426d803d012a01d427b80d1050505c605c84db0c361bd432d8007031e0a240b8867c831f02e401e81eb000e196400b865b0dea136c04a807509ee0f5c25d804b050a0e6c188818e83d7005c27b80d0812b010408c806d01ee025201ec03d1a6602e401e8017071e01d427b828501a319b426d8e9f188500f605c84db0c36001c01786f50cb6005c27b8041023201b407b81eb01a200f4144808f1ca619f22eac30f062e2fe22c1c119117e232c0b1833f1aca0c3c718454b823204dc3a6815e87af18241eb82b10505145e44388b887af1bd4304863f0c6e0a0c142870d073610f41a28bde875f14ec2b64393837e) (ReplayFast.packedGroup 6 0x1ba4278890e82bb18e408e834106d205744638de51b6624146c9871d1d120a9c6ee43d587120334101818702fa197c0ec872109e20f541a08d0d11a2232c2f885f7095e2004492901909b6243c24c803700ea00a446d8afc8e670a2c73943d59b1213c433483890e660f5481b848f11250f560ec8041124224a447d88b71bbe057c0b0800d067e1aac06180cb089a0c3c07b8e73080e0f52449c6690c72338430b83a50a0e07fc27881d9121e2c0403a84b51c8d1cce00a8abf1bcd1c860be865f0cd20e240668187000e2afc3908d8906dd1c8655f83410e42234232fc669019a18e41018d8b19e20a0c32f80070fae1ba41b6c36d100d197e0be84f10a16011425189291bbe3e9c28584f102fa011425189291bbe24844888203019a06240c38d0b1baa197c26c81cf02be0014684465f9b1619a46788dab01ce013c6a68ee11ee618821d7cd590e460c9c18540cd819a080c0be82510652136c1288557188a17141d745418b6e13b40dd452b9c4624fa066c17d0aae080c06687950bae15fc151893e819b080c0668987054720047f44147922a36cc1878893064a18643c987171ada1f4439940cd829e03320a1c6691e2a1bba066c17d028e1c5c3c98557019a0d146ed811d1cf23b5c15182fa819b05f40a38cfd098600546548d59019a050c1cd830a8287183c0a140cd9ab205f40a38cfd0f26130c00a8ca90aae2cfc1a3852b17c22f9c18484b10c1e15046e386ef0ada36fc2e485bd17a62bb45f78ed903b2148c0668a408a5705f40a38cfd09860054654818906e2092c33486ee828f130c00a817d157e06240c3852b072a051c32f844d06e2098c264465f82fa0ba42ab811d0e3632cc17d88d111ea01446d48b611b99051e0be82e90aae051c1988153064e0e2c38d88d11fb514ae261814f02fa061c0c4865f0e360ba400a8ca90aae14ac7328cb311a21f5a659c38907162c1a32fcd59064e1134391865f0a552c1e6cd847f0fba0fd2295c01503ee36fc26442a3823a058c0208e42840705f410182a30f26155c2958e0f1df914ae0be82030546155c3c98ca91b5e24e449f8e7917a238544008cb31c7e2c1c278852b055a380467ec7f5072a0d1c67e452b80820bfc01b82970c3a126c0ec8f9900060314079852a9c7f24e45e88ca90aae1e4c2eb87ab1c7e3a7c00a850718d231842f085870ad93a7e631865d028538fe49c8bd118c61eac49d89150aae1c5c3c987f519fa1d743d785ed1f3932ce2ab80510a162d8467d815a98c7155c1a38ece960f3db43e483470fea1d82151c17d054601142aa8203160e2ff65fe8bcb8c3a130c5e58cf897fb375426c84c31cda2f2e003891309e2389c2514b07854605f42aa8203206e2484713891112722c1c73685290af12de601b81d91a6239cc14b4b07854605f42aa9037125222dc27a80450cba2c1c0ec8db8960f080c0c48187201e3bfc218c49f0861298e3cb87ed8dfe3bfa151c20303120a8c80780150a163bfc218c6ff0dae1bf43cb85d70f6a31a45bc82350442298c05d8b068547061c151848f0cba10c4390c71506dd0a8e101865d02fa0a8c68784f10082076430e8b9f006e06ec6988e73052e22c4439849b1f3238fc124853f803223aa218c6390cba061c00a84310fda371a218c48f030e05f42188fb70c3e1322218c11d068210c400c8051132e402473b4431891e19743f1877506df2584264420382fa0dbc10188eb1d020f0e1e18abf000d0f0e25789d90b8a2ada1b7c189030e05f41b785571ab20c9c2268fdd0e460c2c2b7853f0c7a18cc1b88cb317fa10c426282511752319460a86cf0786317c63188390fb114fe7ee856f0aae188c32e8259157e27621b7c6230cba2fec2478ca917961854097836f04961c8412787e30ada14fc28386ee97f701147838e1b1d3d2f2e17485570c4619742478ca90c2a1c8438f8bfb0a0e00542b68bca97f732a438d8557000e3e8c7d8856d0b8e1f247778bfa9f6332a425e8df3003205c25fdc7f90f2a2fec5f385c710413e8e2ab8f6d0f2a3bbc5f3856d0b7a175c5f74f9d8f9a1cc479087171e3114ae65480371eda1bfc38780150a1639b407c852b0a5206ec63380ad0b4e00642a3853b0fc53e6626c8029092d259e01789669ed701447b540ff89e203fa795c62d0ffa0abc7954f8d8fee1bdc79286c09efb18d413b4f7980a203aa7bac6530e213dbe02f806701d53d9608d8f6090d333c44344f61932e39227aac5bf0a291ffe07980f71a661ffa7a8c6a50d4e1f9c3114e998dee328474c8b889e6f0e3c74d43c99a4e0f22794c04301893c0e1d08f0295f707543fd8461055e2bec56f8e7505aa097c16647a7861e0c5c18a87a69e2f1ee441145d38f8e1f342e94f0b808a15643a24f059b163c0667880ea9dfb011474f4efb8b5213b2768c65d1da13ba667886629ac318c42ac80ef1ac20632445c631047a011408e86b311163a7a770c6691b16052a76ec463006d3b66309802499ef0c5467b4ead8cd23ab244bc23d0c621c6c44b4ed5849208bc057495f86be36244af48f7902e23da765c11d068a059a75fc02d0932342c30e8fdc9d6f068c0ff4eb5868a0bea753c3891c923542751ce791ced3a7e3188559094d3a7603590249c070cfc1a08e029d0f08f408e8fec9ceb0b542464e539b9239cc1b6c65306d92fe60338bf89c8b)) (q (ReplayFast.packedGroup 6 0x36f461185390fba102420185d1110a041c60287a906d6354248ac6f509be13cc2578c7684171bd412e826b05ba0b5c08184df04162d7c1458cf104fe35441c78e6306d635c47418566841713bc08141078dea245416e82e505ae0b845e0895f020e040c26f8bd519e20a0c33684ed0b6e16a4558820b17d9257e27b8eb917bd245637a889312be00545ef84f7122a2ef45a785810bb22fb24afc6f5112613cc2578bde922b1bd40838dab1126137c2778bd49127194c386445180a218fc67886691b16343c28586e90dde03ac32982e508a121de18b8f4e827306bc09c484799be13342c2850e8eb31fd42a88cfb122621cc5e889590d5e349c30a87750c5a39aa357c4dd0c361bd432d828b0cf91a6e279892d125e389c3e084f91a260004004808d035e05f2327c553133115762ae8a5114a6210c52a455d8aba213c4238a8c8abb2a0c4228a8689572a244278a8e8873015403c80690992192425e85bd19a10b4621c807919a216f403484c3097a18dc264407985a212ac088807889570b4403c89231e2101e603c8abf024632b2168c079157e048c12880f901fa0132128c1230bb226bc168807904a2009421cc4c300a90b462ec8a5e84a3176425784c314e21d6435784dd00fa0b44533407997a6130c02a8567012e09442ec826f04ea193c32986490caa12f42b1855d10ee03f408a84dd150a29c453387950f261abc27784ab0fb222142d7807909d203ac23c859d087205dc413869a90ef09d41378123091e00dc43b87590226013243bc0f900991d6601b80970246123c2ec8a710d5e013204bc123091e176400a809704de09d43ac8037009a03e40898a5e8eb303f408a8a5e812f005424785d9012e03f43ac801310ee297a3acc1230bb203f452f811119a5025e3ac8015024601542b3848f0bb200dc012804d01f2297c449809703021eca449c8931a2a1ec243bc12300aa123c5db801502460154247811101b6036443b8024912709ac13787b090ef04442ec8035022a137416e82e116ee2c0c6238b53182e10342778d628fb70cc44b84759802a13c409180550ace123c2ec8759004a00dc01a80fd09ba297c6238c690df6045426684e90f2a0b9417087db11091d662ec80550246123c009875910ee03e4542811119b121de0268cd301fa2a123acc013002a048c02a8567091e17643ca8793012e013466980fd14bd025e26a801501f2297c08880970132311c26d870f0fb2188c28a86a90b8a182425e46af80aa159c2ec80f909e213dc41787e3167e1abc033811304de1322357ca850f2a05bc51f875915120e540b681d5141d1a6e51f844d06861d641ca8a88870f356401b86af070e11746b68cd10b7e170c2de8007157e01a434d88770d5606447308f910aae2b9a43bc04d01f2044c4498a0a8d5f356401b8383091a219c43c887719a216fc2e185bd000e2afc034869b0322013407c8113142e28445058a13141a1abc3ab895e870f24541bc8f91070e06042268793068e2f0a48acd59006e33442df85c30b7a001c55f80690d360644579804d112713d427b87219952266234dc1d503a6013232fc02d008613d426e82ff116221cc6fe84990bda12921d3c66905020aac6e142a7808e2faa14fc7cd0cd20a9c34c869b053e16c414083a71ea10f562788b9e878700d40dd80751a620424055436d8b621f9a153c797139e30f4745864d0f69080e31c86ff1e81062632986e8830f004c01b803b05560a0a0aec17d030e062410180cd02ba0db46d283af1e460cfc32f81d9054e3e940b0430b8c72201c38286e6854f19a46ac8d8906160c8c2a888eb003235341438f15054e193c371800686db057471683c302fa05741b688eb00323c9c020811d0682076473b8669050e232c46382ad112a36cc485806d20250db60be804107861c640ae80cd0c72080c1ea834103b2343446888cb0cd226cc44a806d01ee030c06084f1055a3724003828106da1bba228c713100d0f560be8203019a057402083c3023a205c1ea833f1f4a058a1eace6508a10f0e0be88930aaa0f541e1872087ab0574066817d122a205c0f382cb1c86116419f83d4922b0d0447dce4307a9224e247865f0e43033438e817d023a08f40ae86390312061c74586170c42189c4728f151b851146228821f08b1197e716815d8cbe080c39084af09b6033438e84f102ba205c31c8189030e05f477f86691cca1bc44498e271a26123c6878e8b036e188401b81bb00ea375c389814b06c6267a449ce650cd23bfc30d88170c72244c4968cf91c6e267c6df83630295197e32f815d07120334101817d0c323e5408e871906263e7a390c15d019a403a32fc15d071d17de00386531b8d0a9e3268ce682bb0e24066817d02ba380c153811d07aa17dc38c82fb11ea36a473b8df300a2142c2a88161039e37322fbc17d071203340ae8e03054e0f5424786390312061c38e85f712f2343a2fbc11d047a39dc46588c7100236cc17d86691d1617c4313862111ca34b478a8ba287ab04742aa804502c6232c46389251b660bec2fb9018854f35440aec389019a06240c3817d0cd20f542a8855511d637cc00c803f00ae07640ae8d89074e0e946a682a7091e19a406681870cbe0dbc003465f82fa07641018507002a07fc3e88fbf16110a9e30b86690c7211343138621069a3c540a5828305be) (q (ReplayFast.packedGroup 6 0x136c38a862d00c6196c4e8861b1b750a8610d862d0dea02e4278865b055a1afc4b5893512ca22f411c806309b614bc2998e37189217442ec80f301ee35d40f1823b183205f40d381bf01522d541df813a847302e403186f504720b3416c82a104361ff41048c70854307641108b0484730abc05c806304721ff41048b7c84730abc05c80630436076456a82218b9a07fc2cf8514843701542b342098b96209c2ce85148173018c003803d002e13dc05c8f2b073225920f5c0570c8612ea05cc063041202e400b84f7007a0abc00386f50cb6413c31f80410232076425d815f0022232c73c889501920bfc08180f303d60e4a104c063002e00f4157865883d3172c2e68454838319b4779850e82f303f40d48090821b33c41438d4507121c6c06ec11d1d69027e1578ff680c7196c30d84db0dea130c00a806309ee2164717867d0512338c63b81c101f203dc0bc809f01ba06fc1c98375034a335401380370f1625142ad86bc81bb136c30d88590382018c07c84f70986005437a865b0cfa0bc41e38ac5045230aa031c4c3002a027c0288239098601440e08015091e027c37a80630a5217642918c770b5e186c27784e7092a01c4763859712261c0c2a48e79006e0ce2031c4c300a2005404f86f501ba325408684df18ee018c77d84d108f104362618015013e3dac26d806281bb130c02881c102f20054247809f0dea086c110843f00e203ac086806905420e0c619820903d2037456341e9986611740f442a180d206440c9843883d330cc23082090fba2b1c44283911b8104360e0821b0a3e1bd4110817903c207a40f38b3f196e087c61984cf021a21041508f171971133e37a8c7f098630cc22f88850f8e0ef43a88ce2887f070410d851f0dea13bc63f42218986014400a809f1681086e0e0851f0986014400a809f1682018e2618051038205e400a848f013e1bd432d85c30436186c110807101d60ab405685a90b02139c0f081e7099e0ef4489887319062564676867d0e3a0a24055806306dd0ef630d8f1304ff00a424c40ad816202b41448d2f0ea219f2110c61b0dea196c2778d0b158621cc0438e088383130c04f86f503820ef427b827f09b62a0c00a8051087e11e42e18a690b02088221fc07100fa137c77d8a68877b130c00a809f0dea0ef20e0c4c3002a027c37a81c109ee0ef642c8a7286d716dc4fc41c18bb205e42618015091e027c37a805106d63b1c0ad80710e0607a407581c114e629f428d8a690b5e14ec03484e70ada1324267871d12c10dae04f86f504fe137c2778a6884ff130c13f433988f234f40e781e70682058213fc051002a027c11ccf0103830b6444941798c32136c71784db0986005404f86f50cb6338c3e881c109ee014411c80710cf203ac0178f13055a244c48e89111906227449d817919da306a0bcc179078215443978e308473130c0e084f700a2136c00a809f0dea196c2778d0b122633c464180eb055a08441598ced11260f042ad8a690a462e6c63f41c18986005404f86f50382224c16c8239036e33c47bc42398382224c16c826b04ca0b8c67187d10f8e136c2618015013e1bd432d80750cf23c4c488892f0a663de432d86190dea19f414480f9037e369c1fb83391aa1070632d861909b61bd433e828919c61f442618015091e027c5398c7709de07041ba80f9037e33542a78cd88383130c00a86f509b631dc277809f0cb6014403880eb0cf20ab478989131906070435f862b077505ce30c87d10cf5035e23f887e813f1bd432d80f3077a027c27b80d70c5e20ac2898e271bfa24b44b285370d7e396c15787f50ba2019c4918239098a175c32a8dce81af027c1de801501ad040e0ec88ee81af1bd427b80f30c36136c0db853318ee02844968931125e2b1470a887312ae0bc478984991e220004001898d1fee031204fc4c3157e1ae408184d9077a03cc37a865b002a01441b5809f1b56028c6e885d90a7224b473c827f02e60ab406b8ced02f237c40e98581164505ce0288cf101e20a0c0cf8609077617240fc817284ff33c4108902301e20a0c13f8703039e111c304860f073610fc59f8161068a236235cc10309b203cc37a896b126a14e42ec836b1b5519ae3e38bc70fb90ef61728892820f0a24083436b89de040a116c4f3008a14cc61684f8841735c47b3410785160e3c678827e82071bd408184df045a0b7417282d705c22d7c1058b7f18460a2c0838cf104fe101c1c74103820636ac44985d9095e1bd426d8c7709e6019c0798539126221cc2648f1304e6064421c422d9126019c37a84df022a24541b58b5f0cd6035c58682790422301420d84030826321c6118107045a2b0c23b847d08fe216c1de8c848cd7137c4498067022a245400a80510cd6079c7d7466b8dea005463b8b7f0d72321c0288cf101e207a41118c23080e10040838c050f86209c23bc77f07810dae26f86f5122a005463b805105120a2c678836b08ee2dfc141827f01e21ae4304866b1aa20e3c0f48c8707760d04413877f020d11de26f891505160dac37a82ad01ae0af41088b0d12be0f044bc8341020e1dfc1b48c8708ee104461149799aa2301420182331845257e37a865b19da25943d4c8731a150dae6788051002a1bd44f380f30cb60784811817901e22c3431687fd055a0af46438ced08fa25ac4b1847f126a) (ReplayFast.packedGroup 6 0x1322052c1ff141101f62cb8591049e018c31e826304c223ac03e84f5098a15ac62884cd09b6311203ec6670b2e16443f185010ada1dfc377406389b601f412e82630e1a018c37a8c490172029403e864300ae12f42e284cd0a2a02b42d484e6814b01f412e82630e1a02e403186f50a2602944ee84db1892133428785850b1e17142768c5f0aa6155432083670dda15345b2407d817213c437a865b02ae18bc28980a500fa03cc06780db09b614cc496892f1c4e320c76b87c112ae12946588e5b0016000400480a91b560234047869b034e0a2408383e108fe19ac4b8841f083235da054c1570c5e02e4278807d01e61bd4031851309b614cc4968e270942154c2a88c831cb632c411680d9014a1764054850f0b7e319c58182e508461c343288eba80fb055c05280b900c6064403e85d90152143c2e685bf1606297c1038c168153176405c80630b22162426685e309b6311a052c0b919fe0a8203ec0b90c5e090c03e85d10b7e177c431850f0b2e13340b480b90a2618bc27886f509b635a42978045125a07847138f35015101f605c85130c5e13c403180a50a1e165c266807d02e6136c6238329094231146fe856b12ca35c40f087bb19610ca62a985750f3a312a0b9c5970b1218bc0b4c16920322d2a0b4c92112223dca052c0b900c616142c785c50b96173405280a91696155462e8c450a522972054c06309b630446278afd188a10442a985550f3a3aea052c0b90b9a08ec0d385cb0b8a16442c2851300c61bd432d84ed014a150405481bf02e605a443f879d0e8e154c19441698b8a163c3a0874b153605a4194cba9182a0efc5a841698b9617142a985550f0e3bcc0b4877c848702e403186f514c2090c63385291892133428785850b2617142e585cd09da317c6e78e2b0476154c3ce87f1037d090e05c80630dea16fc1e3850e8323055c05c80630dea06442df850f0b1213342f08879072506460ab80b900c61bd40c882a1090611fc6ba8329048629842948c49099a2d3c2874243890235d423f848302ae18bc05c84f100c61bd432d887510ca21c438682690c96191412186bb18ea25942ba8dfd0941090e0ab80b900c61ff419c850f0b8a3bcc3c38c9d1b120da4121817c86731244269861519c21c7418983350fa22eaa194c2a10172018c37a8c6710ca1c346f08c6d0c8a1f4426d8c9d188e171425641918172144c03186f50bb2276c6338a5f05c61c3407e827504e6064c0c886ec85e3156c1e041ef84ea2fa20b9c31702e619fc09d415782ae07bc056c06309b602e427886f50cb6186c0568f73122221cc49789590a5e14cc671867d0bb21f4417883391baa366c0438abc85e302e427884db0dea02b47b98911125e14bc2ec82f110e6256467187d108fe196c30d867d05121f1c29980f3123a227401783bd12e208ec1878e3103c102b630d84db017213c437a865b07223c4c488892f0a6603cc21f8071077a0ca405643bd80a2136c37a80b909e23c4c488892f0a6603cc29785d9123a22744898c83034e0ef221fc05109b61bd405c84f11e262444497853301e614bc2ec865b0c3621cc4ac867d123a22744898c83010e0ef64348d051a3e086a1c8c61b00c6136c17886f50cb60ce462385d91baa342c75988730f8e256433e86af051211fc6cd87da8673186c26d80b90a061bd432d84e709de16dc03880370c760ce405582890cfa25544ac8873077a086c31683fa867313bc26d80b909e21bd40798dab0a66025c4988873077907be26d80b909e21bd42e8861b03dd0bc605c850904ae0a862eb870b00c61bd463342398e3a18520abc0b900c61bd40ab870b0bae06dc63341e989b631fa0dbc5bf18f63d520abc157017216fc7aa85890bc6135426685d109e21bd432d861b09b606dc2978931125e21cc4ab8d2f0cfa0a2476a415785e20a8411c80b909e2018c37a843f08e211cc28a85c50b9a0e440f484db036e311c57e8c4502ae155c2ba839b0c7e0ce474a44738172135426986f50cb6186c26d828305123f8a238c2a1091e02e416c870d0c96191432884710b8a14542c4859709a615c44fa861488e3018c26d8c4b188a15d4623443f999e02e21c8c473072209d4386439188e2200a19cc7190b9a172c0f48d5f07120cfc17d8ed712ea2b346a142f18172018c37a84db05e214545a78c4885e302e403186f5099a3122150c23901721bd415082f1072203e40f1843f0672145426684db16fe02ec586443f843602e427886f50bae11944b5893509b614ba1c8c21b017213c437a83910bae11944b5893509b614d21c8c0b900c61bd41c88515078f13341c9c4db18910e4610d80550172018c37a85c50b9617342df84bd069e18dc62f8c7118ce1d5c2ec8c6f1aea1ec43a18e2a85e30a8402a82390172018c385839105e214542e285cb0b9a12f41a786090c6e1c3413682df05ca286c51290030516052a178c70b043602e427880630dea133426984d509b614cc52c892d05ca0a1c6418ed70e1a0e6c33882750e361fd4087878d05e10e4611c82a10e1602e403180f903c60ce428a84cd09b62dcc05d8afc867308e407c81e301ee0a8402a80b90b8a172c25e834f0c1218dc0c1814a85e335d40f18d5f067e361478842a1843618b424780b909e21bd432d82ad0d7e258c15082d90e1a192c32289990b8a145426684d30c2a)))) (q (q (ReplayFast.packedGroup 6 0x5bc59b417580da096a0b9c0b900c61c14135807d03d60b9c0b9845d040e1034203840f08020a4c33484df061608b41218a65148e29bc51c8a0913521f0c70586df06060dc430a817502ee185c72b87e28487018c116806d0486096e02186310aa60dca121c0630cd232a43738dc9101a13342768efb0b1a16dc11d81ff02da2662116c4f109ea32a46e442078172018c38281eb02e6117417382930cd2137c1858a27019a06bc4f983b70d0107ae05c807d09060b6c137826d04d6018c334814b07fa0a0c26f828b035a006400f8021143a0dac4f8417380c6288c173829309be29340b98f0f149505ce6e48813149d02e6031845f017205cc17282df05c619a450c8733144505ce37c845f0172018c0b9866914a628ac16d8733143d05ce137826d04d601f403182e105ba01740b4c28b01b319a40a540b988be1f3c37c806301720364332816902e61c4c325864504d209cc24389cf0c2a1f141d3416980c61ef43dc81690e2609a41d341698cca16742c981f70dce144465440d981b216c43f740d982d2018c3e786f902e61c4c36386d301b105ce22f8b911872121c245837704462fd420e8b2a82d3018c0b486390df205cc0ab81910e26399a0c8c63908be1f3c1348273090e30e44e78b6f0c96108c33483a715f2382c670417382d2117c3f785ab0b6a0644389865104e605cc26d8487184220d4612419180c618e473341698df21fe40b481570fde16d40b9871309b6321a0b9c1570b6a117c139848709b6309a0abc45f0f9e1be46208157198905a63e786f900c620842c285cf0b961fbc0b487130d8e03620b4cb2b193e02fc5c840d988be1f3c031827504e618cc0878487183a394c5b740b980c605a433480b90ff203643dc87ef0b0a208206cc45f0df2295c0ab8a8e8173018c0b480b9043613d406c87ef0b6a03bc26d8a6482d3117c3e786f9151a29540abc71304e6121a06cc6390b26167440885110ddd02e622f87cf00fa076405c8341071603645018a43146e1ef470540d98df20da413983770e26294a05cc0630c72117c3e786f901721b942438a55134e294c3f98ce10c421c4a05ccd8903b2018c31c80d91406280405c841f1022285a06cc9430b9a173c37740b980c618e43e786f9134a284450a8ce10e261fac310407d80c60974130825f00fa3b2400c8053017203e40e8811301b207145018a01068e0d0420f84070cd20a1c50b8a051aa2121c40340d984ba098405c811300c601f4764805303a203e402b84f5007e006431e825f04b6098c0ab88170cd203641438f5d204a3bfc07783a30e26267c3e8833506261fc4519415782d23d7205cc06300fa3b2400c8157017240920b4c5590c6236d476540b98172018c03e8ec900ae014c0b5866902d105ae2e685110b3e07fa0b4c06300fa3b2402b84f500a618f4131825d02d5055e05c806300fa3b2402b84f500a618f4131825d02ae05a4334816b8dde1ba42e7871303fe201c2cd8559068e15cc5ed416981b2055e05c806300fa3b2402b80190022096c12e85cd0a22199c26682830556236a05cc06300fa3b2402b80530032098c12e80b90cd20a1c07781571eba409473f83a30df21c4c3e787ef1dfe0d145fa415780c601f476480570172014c0ec81690a222d3c0ab4169899a055e26d84af15f903be2c285890a2102e6031807d1d92015c27a80530c7a097c12d826304c2097433480d902861ba40ec871310ca2b5c579840715c901f6031807d017203bc0ab836106b60d9c131826102ba05bc08d84c50aa62524580415780fa05aa077c07d017203e412e826102260d840ea80ee826b121450241078f6e1734499828681df0d9c1318261098a154c503817714b902e603e824f00c605bc3f140a58192057203ec0b903b2029427a826104ba018c334807d1bda0a1c26f80f7021e01fc0838a091e12282a03ec0ef00c619a405c80a500fa0cfc31e826304ba0e246a8812f026a20544038511178904d608e80630cd20764020863d04be096c131826104ba050c37385110b8a1c4c744871905f636c447a41078c7a097c12d826304c2041a077c0b9014a01f4031863d04be096c131826104ba0e9c07781a3020f07fc2e685cf028503be031813503b2098c12e80ef020e1be4389845f15ed03be0ec84f5067e0d743188559130603ba09ac4f504be09742438485020e0d74318855901de24a46ef899102320572083c63d04be096c1318261025e201c0a185110b2616541d440b9814a13d4020833f06aa0d8c08e86310ab2387407740a58082093c19f825b04ba018c3f18551014a0d541b1811d0e36036427880b9020e40c41d34107872a01048128d43071e0a6c03580f708aa073c71d8eca8173018c33480a5049e1f8c31e826304c2097437c871308921b9c2208e3501ee043c05c8a1081b3018c334863d04be096c131826104ba050c3748713072902e60e8813502b9029605c80a503b2093c03187e30aa2123c020833f0c7a096c12e866905060a1c6a8830306020aac74580251c8e185c013811909b6059c7e888ca8173029412780630fc61544247833f0c7a343409788cb0ef21dfc4ad86691d160a0c37382870c2e0a24378838909b623442fd867c8153030407c815c814b018c05481eb0a0e136c0ec826104ba01d403f80f709de043c05240ad973e3362054c26304c2) (ReplayFast.packedGroup 6 0x10342118a5705ca30ea083c0230df2385449685d70a69033e14885a7052211b40858269020e033c121817500461be426f829b05ca0a7c0e680f705250a7e5ad8a1d0a462d7214dcdc9039a2d7a148c24302ea19a408382ad050633c40858269019e008c37c84df05220b941168c768523041c156824302ea19a4085829100460a0c678826901ee137c149c5d714cd0a462e085e0821709a408382ad048605d401185af09da199c2688282820f05d4071802302ea090c08384ef0df2038c334828319e203dc26f8b7f05ca289a083c1750569033e0ba80e3048605d437186d302160b9c06786d900460a4c083847b05160a42149c1cd0521041e0ea80f5020e2802085c0cf02ea1b8c369802302161be426f8b7f0eca175c5c542918df22cc2085c10b0df217740b98b8a819f05d4071802305220b840ba86d3019e1be426f8c230eca175c61940cf8b9605d437182430db20a043e18821050601fc0408291019e00643698023080e103437c85110fc6086c3bf81ff15d50a460ba86d30486008c37c829101c6137c5af8a6901ee0732148c023099a13ac134c17501c5090e0ba80e304860a4212dc50509be1be466d8c228487090c16d82df0046096c3dc87ef0b6a137c37c8c2284b7008c3e7824305b60b7c37c8c388487117c14841eb88c2117c0df417580c6008a0b9c5eb0b0a17a205ec5cf1041008e137826b198e349c14a80230e020ad40718281050602040b987c3017a05d412d818f03d611ec12186e90c7232a441087ad09ea1704425424389e2172c28888210436081e020819c83d705d405e82951a4e008c15a828101c61c0466381d50bba044417383df0d461a9c30086e911da041c507419d80da076474388b11b7105d60ba82951a4e008c15a828102e61f0c141807f075202040108cc701c61c04274858508da20843748ce109e203bc30b890f043505d614a8d2700460ad414081730f860a0c03f83a908be02f4071870104d6099435286010c0a188c37484af09ba2964170829e82e70a546938023056a0a0c04080e30e0235bc35286a30b6a13a205ec02301c603dc6634023998e09bc15787fb004602f427b8e98817b0674103802302e61fec66382af03d6173457d826902ea090c05e847b1876212461b42698046331c0f585cd15f6163c2c2819d040e03cc0b982951a4e116c22f823b1b36153412dc6230eb505d60118cc703d6173457d819d040e1fec12d847b02e9096e0f585930b0a008c3fd8cc7055e096c3f387cd17320b54620425b9a4e0a540ce82070c461d0c35141eb833a081c663829503d502f60ce8207004605cc3fd8cc7055e02f416a8b8f10922e4a05ec45f033a081c01181730ff602f44248c3a848730fc16a8b9683d703cc69380f70a2a0f24271859d0b123d440f542079a4e331c137826d04d6097416c820680470a546938cc708fa090c16c80230b96208c2c5859d0f861ee428c82850d460064311866f1289008e0ce8cc70046208c3e180f70791008e12182d905aa11f40b98d27198e16142c7802309fa123c31f85471a69008e2e385cf1a4e09bc135884b0ee21db412f8023003a096a12fcaf3162e213c58c40239a4e331c137826b03b205ec011825b8f6a34d2121c19d198e349c137826d04d60974103c0f7029506760b987fb198e0abc14a8d27033a11f41038d5b05021f0c41185cb0b8e251427e8b85170e28a2103c2af0ff6067423e82d705aa0b642ae87b91046173c2e585c7040e118422f823b07ce0a1400c894509fa282c2018a48840f281452781d909fa086a0cec19d05ae0b5416c84ab14ad06765c78a2d05ca0b845c9884f16e105ce3fd8cc7055e05cc0ce8207145a0b9437b8b92840f0b5c16c86f7151d05ce14a8d270b82208c0b985990f720a0416c86a30d4e4014311419d998e03dc0798295198e09bc13689a307920b5416c819d03d6138c2648f5500dd07ae35383e7016106763fd845f02eb1bdc61d41738f860f8a05ec2951a4e331c22f80bd15ea05cc0d081a3050905ce22f8cc71a4e0a5405e8af502ea1c040b980e2817b09bc136826b04ca07640ce8f1505ae1fec5288c37017a11f4614821b0b96208c2ce8518833b07645b68281050602fc2118081185230dc2e587c30a2205de410821a82e7331c0b98175056a0874173417588be1fec61b847d0b9e208c0ff87c30f7e33945ff417388be12240d68ab9198e349c0ea819d15ea07d42c281c881c719a412e826b04da05ca02fc6f9090e09cc1bb871317d9016601b807500c63d740ae8d5900be336402c8cad09ea17646a7405f80c63e6c7c8815d00ea3d74334805f01c609740b9c26f056a052a071c45d1f2218e424283871392273425784c50bba201c2fb405f88ba09b42428069139101660318f9b00ea3d740ae845d1f220164136804700b6017c24280f91495016603180e300b20afc03e40e3803a3e6c03a8f5d02ba11747c88d890cd2013c770826f12c212140718006826b11746c58f15056a03e40e2805b026905a627a8f28817301047dc405d80fa018c0b982e105ba05a405c805c82d309bc136826b02d102e605c817305ba117408584df051613bc59740b982e60b7417080b900c61c14137826d04d601f4116866902960a0c185828b003201fc02e840d080e05d465487e30dce37242e3801502ee0dc40ff8aca82ef)) (q (ReplayFast.packedGroup 6 0x1ef42dc87e6820f028c05080990df2017c15483d70d4e02c423080f907de2942074c31702b9028e05080990dee1be425780a318da1b8c4d140a3804620e4419882d182e31a46358385091a121c11183df1606106c60140a180be008c07b84dd14ce043c0338c46813312bc633405f8132133474780a10bae028c02f86e30b961b6428880e91bda1f0c0d0817681d3028c2eb80991d1e008c07b810b1505017e05185d70142026474784f109b232ec3fc86391cce0ab402f80f700da14d44968e1501d205a410d405f8146026474785d7099a1fe40838bed01421b7402f827916c6068410d835f0a22164c2ca85cd07522c8c0ea81d7082206fc6198ac707b60f7c5d88cb9047e16940d988d311d22d3c14741a183b22c8c2e68eb680bf008c1e48e9b08be017c6194107884210545918c0b0b9a3adc288821a8147175c05080990146041c37187f91d1e06842e285070aa632ba0d0c6e30ff23a3c2668511002a31b2083c0a30ff21be401180991d1e175c4d1810701ee2a24085c065021d041e2e588210b16337a051c0a10df219742eb80991d1e133431c80a30a22172c2e685c5020e050c08584af13b5050e6c489e08217026474785d70df2028432e8639014603bc26685110b26172c2e68e81021617142ca8143067e108420984091bba303c61b860507520f7c69041438df2028474080991d1e175c32e86390146133428885cb0b9a041c2e281430c2a22446ee861f06a61ed20a1c099099a028c28885cb0bae3a3c0a181a1105a20f45f9876b197d06865f88cc10ed620cc65e414381323a3c2eb86f90142197431c80a301de133428885930b961734740810b0fce050c5f9876b0f2e32fa0a1c8391066106c0a1876b186a0f7c606414397720f7c5df410b965220e4419882d15ea2c9459386990fce0f7c30a8aef0ed61054574410783b226fc5948833105a2c9459386990c2a33843b5834115d1028e05086390df219742eb80991d1e123c28380150436028c0ec8c6d160606f475b81ff18d6300c0d08699132e3382051c6f9091e086c2788e81002a1974371861d121e2ddc6988e728143026474784cd0a2a172c2eb81748133050c04c86f709ee232204cc1070286042c37c865d043e18e44088dc90dd2026405085d7180e068c3b880a317ba104c58b41a393d234d44258c97107a32642da87e70d320fac30a8ce1175a1ddc1758bdc814718e432e89e91a6a301c3b487710c2a2f7434e869907fe326461487cd070a39d41118a7101ee0dd44d9830c8143175c0d181d5043e050c08387f502161be432e8639102a37243748099014220444f48d350146093c614884b08121dc45ee424f849e16d43f383de83470e240a181070216087c31c8dc90df2197437480990fea096c4f481a284b714b44278ed3018d068e0a1810b0df2197410f8639020e372437480990fea20540508d350146204458b81a31c1607d412783df0d322a9c425424f8e32326441e8b8d02f9028e37c8ce11b120d7c34c88ff0bae326442287cd07b630a2050c38903b23adc4de8d35162e097c4218ce10d322c7204cc815102218e437c865d0fea008c27a85210a4a123c10d81d9049e0e2475b8a0f160634d4033810f09ca028c0508099159e2a5c12d8f1f04bf0d0408e8719147a10ba12dc7e707a22c9a127c21b03b220541278a0f03fe16342cf84e90791093e10d848f102a0a3402e819f0f2e3a020cfc1d90c7219740118c0d18d22c9403381ff038a088c087819f186a26cc22f8ce10c3e0c7210fc10b0df21974083814309b209a4127821f09ea14842478ca900aa27543ca88f910421efc30a86890c45087e14888210b421ee412d81f5043e210c296884f14ee088c617421f9932211410f8c2884b70a4c37c865d04b6097a149c0550bae1e5402e8c9684b70a4441087b90f7e1be432e87f5008618c412d8551095224944c385db0c460a4c424884319462cfc62c429393d2301c30a84170dc22e12148c5c704b61c8212fc043162e14b46dc8dff1101093e0ec834705220a4c2e785c704be2b9458a83770ab20dc412787e28527076441085a10f7207fc58e8843162d0a460ec86f90cba008c27a85210a4a32a43748291104216840ff8a0f1606019c08783c8852307642e785c7141e1f8c146cd57079109a6085810702861f0c41085cf0b8e09a40ec8347051a14842ab8b1e851b008c58b825f15ca210c1bb848707be2c72134c72109ea096e2eb8553191d042e0a188c9028613d42eb810b043601543ca805d196d042e0838143045a175c5c586db09ea32a424781d91646173c0ff85a10b1a167c0d181a1033e20842738c0b1a6a265c3cb8d89061a1dc465b41078286042c12188c909ea041a121c0230df20a3431c8ca90c661fe427a8c9b1092210c4278ca5194e30c41c287ad090e0fc20bac7fb0dee32ea0a1cdef0eca033e2de80cf02171fec37b84f71941033e067810799523762067c4f5019e18e46ec40cf8ff2154c649405d99522cfc25d402382ea038c01186f9019e05d402e82b90cd233c41418f5305be0b6c22f87cf03ee096c61c405d81ee033c0ba826f04da09ac132810700ba13c427a8ca90285041e0ba8669056a033c137826b00860104654821b0f661e5437387f905ca2a4a02ec06d01ee008c26f86f9019e05d415a805d020e266c06180c508f6) (q (ReplayFast.packedGroup 6 0x19440b886c919c20d041b480a282e3017c0398011099a02f400d821b03b2008c3fd82af04420b3456f40bd967a1b4a051c01b043601cc0088e8f03b218fc247805f0046175c5748bef04421e5c36480ce80e7006c10d863f00be008c0ce80730cd2028c0f785f68147006c10d863f091e017c01180110bce06743348ce106823a2c38a8713014612ec25b80190aa205c2051c02300be006c10d863f091e00442f3819d0cd233841a08e8b019e175c3cb81a3128a01742b087791bde2fba039c02300be006c008819d0daa18fc2f3848f1d161dd405184b68037017c01180110bce123c0398ca91d16006c36a86d30f7e20842e3868f014712fc32980190e2637da00dc073195219a40d086ef057e00443fc80bd00360d1c3fc85d70f2a2fcc0518cbe817b32a44cc8563105e37bc05e41a180221fe474780150bae31b2039c7f90022017c01180630e220abc0ce82090d26098c3288e8f059a2e5c5c7883f1731006e0ec87f91bde06842ab85bd1641004602f80110ca601cc10d801b11d6068e02584c8833f23d46d48e768037123c039802300be00447ba801b09b63a043cb821b03b2175c00a8b3f03462c9464b8cab0a3e15845428eb7033d068e0d081d900be194c58d851f1692284a0d0c5c30bc216340ff40bf994a2cb428f8225152501ce011805f00223dd403986d5055a005400d87f90f2a02f405f81d90082318c1a38557130e262459f88951b523294691851f018102fe65489990ac6095a05ec7950bae2cfc65f40998b8217842c5882080e7006c26d80988023008c02f801b09b600443fc8073017a1c44157820904c619441668795172d02f602f801b09b6004403986d7013313744d1407380be008c0ce8ca901310046039802300be006c26d848f0c7e086c008819d097612dc8218fb70032154405f4011843601040ec801b09ba004410d81d900be006c26d8d3100e6123c2eb80bd128a17140d08b03129634ec0ff41a1836e178432e85ab0d5102f600c804b015e09243c6822f04322c0a008c21b002200dc08c85d711d615e4706815e80e7006c26e80a70036136c3118ee7017a086c0ec802300be006c26d86910c061374739864b0e22188c34685070dae2b545bd81ff0f9a01ca05ec02300be006c26d86910c061374739864b0e2218043fc80990da61b5c5be4099897612dc003882f003200fc2a881d90179006e02f80230132067400d87130ca6001c0f7882e817f0d0438c8170817b04643fc834702ce231c6ef8db313163d943b087911fb9006e011805f0132067432e8ca9091e068400d80bd04b218543c8872b0f561fe46458c790daa20845c085cf017e2c3a05ec01b0342008c02f8099033a197465481b3017a1e540d140bd86861fe4011805f01320674654805d00aa1cf40ec812f0e3e2f6405e8ae2836732a43c887ab03470d0c3fc848f19162f5c30a812f0f7e26642b1882080370684011805f01320674311879100360d0c3d58bd7025e01542eb89d50d11006e311879100be1a3430287f9004602640ce86fd034601743d6801b06f60e0418441a38cba322c64486d503650686011805f0132067432e86fd195206843fa81a30c0a189431181bd037e15442eb87970d1106fe25f8ddd00960d320dec617043608f41a0811d11ca10d448541a38046017c04c819d195219742478fb70c2a086c1a0802300be02640ce871d03461f8c02e87970ef22f5a0d1c715043604741a0802300be02640ce8ca90cba06843fa86ef055a07643788019132e0bec4798db31c46240c212846108be20ec3ff85388343086c0ec802300be02640ce865d1952123c0d086ef055a033c0d18fb70c2a0d0412f8bd9132e1de400c84be8347008c02f848f01320674654865d0342033c10d81d916261a443468c8d0f9a068c2e185d71901068e0ec8b1319d607fa0d0c21b0cba32a436a881503421814348868d0c46068c3bf8d5b097d068e0ec81a30682250c58881b38f9a063a0d1c1d915c63adc14041a1902a086c32e8ca9091e3edc1a0873d043607643bb877515c612fc75b8f42833b018c7ba80d08133123c02f80230132018c38887fb055e098c30f8637059a2e0c2e5847d168a185439288228133026402f86d3033a1fe43c887ab1915067602f86d70d9232a404c801509e2123c011821b033a01f438982730c961944670834106d21e5c5eb419d8436123c0ce86170d222dcc4878e7282ef01040bb419d80823edc0bbc9a301ee067204cc015091e017c011809919521b4c3648c4f02131fe4067c71d1d02185432587128133123c02f802300c61c443fd82af0c46098c31b82cd1706172c23e8b450471017e04c85d700bd028e1bd83708143164c2ce85108133095c2e085bf019d017e011805f0132028405180751a6604240bb80af0492044c0df417782ee1be40f44177806e01d46938d53079219d478f86170712174c4734109804609c401980af0492016c084806703d612340838c28814303dc050810f00b6019c629810789ee13d43f240a38132017c011845f0146041c087827100ce121c60b41078132017c08386f90dee090c6a98d310792188c35387c306d9041e02f80990146117c0118c33091608ca051c0a101ee05dc37c8c950a3e31fa050ca8314e21474533409980be026437c80a10146041c0bbcd531a620f2431186a70162) (ReplayFast.packedGroup 6 0x14426286490311006e008805f09e2006a034c01100be13c400b8b3f00d200442eb806f00e602fc04c80a2817f01cc072806900de1b54008805f09e2005c32985d709861324028821b1ede23ac0388ab51e8901be008805f09e2005c0348abf00de004402f84f1002e039432984c100d2017c27880bf0022005c0728653157e175c6f9855102163a045a48a850a3e1a22085c0111be2095a05fc05f09e2175c00887f9197e05cc08585bd0bc237bc2c385ad191615a42b68ac9017e132c0ca85bb09fe076c46b892a821737cc2a98cb481cb01a432e801100be13c400b80e51b8e18e465486330ff21e542628cc300ce149454940e581ca170412b40e580e601a432e805f09e2175c0088fbd0147028c2e38df30aa632aa051c5d700d200440518820819f2afc1b740a38f86390c606407380d2004402f84f1002e2afc037c7970f2a3a02034c01100be13c400b8abf0bae008c3fd86f709e60674034806f0c7e0f046f880731046162c2f080a30f2e0392039c01100be13cc37b802309e20674034806f1be2175c12b817480df1fec3ca847d198501a6008805f09e22cfc00b405f821601bc03980cf0022017c028850b00ba01a2085c06f00e6033c02f85d7002211f40ab8069021632fa0abc023158201bc23e86f7019e017c2eb801102ea3284085c5a70a121782037c01100be01ba039c05f00221e54037cdf104ae004402f80730e3a18fc247806f0a160426031843a81cb018c072817480df004402f8df10c7e033c039848f0bae008c00b8c9b00de0424072cb451a69033e039801100be123c2eb80230ff61fe46878df104ae01bc0848e8080e7004402f80510bae1e5c03987fb0ff2142c02e8df101c901ce3cb801100be175c0398df1019e005459f80e584ae325a067c0111be20f0431f8797091e175c0118d0f04ae028c3b78ac102e9028e37b8063004632fc65b8775168a3bb438840738f2e017c2eb80110f5601a4284850b08fa095c65f40698bae325c04c8ca480bf01cc3cb805f0ff218c438b8e5c80bf008c02f807300d2130c31c87970bae042c008801718d2028c63386f90cba033c3da864d0c2a1da43b58c6d0dce2f3407284211605033e1bd8385179a305c205840718da1b8c5bb40a38f2e31a432886d30dae1ed46368b7706f6107c5e640698f2e175c37b806918d22b0463340698dee1e5c2eb80691eea32da039c5d700be042c01180730146042474086f70e22033a085cabf13b5042637c8713019f319c2578c948147175c31885530f2a1284713847480e7017c2eb80110c4201cc3cf86510caa1fe42a98c67002e276c6368c5d0dee172c5d3895280e7175c0398795192e12bc63440738c42175c38e863500de005c4ed86570c2a0704364406f8e3a175c55f84af0ca632544b086f90dee197202fc01100bd01a632a807280bf10142618016803701a400b4011802213d400d806f00be1e5c4e184c318ad01ce3da82710989017e00d805f0ca61944037801109ea1e5c62b406f8036004427a805f004601cc03780630e26042c32980a30daa1b2c4eb810918b5028e27a8b7480df01cc00d801109ea017c01180a30e223dd4037826304e6117c24382cd16d5028e31180730036004402184f500be197408580cf0fea1b544e38e8104b218c405140cf80be004427a801b00e6042c0118157019e2afc4eb41578036004402184f50ff218c44f68170821718e436886cd0ff22e22039c157055a008c02f80730e26042c4d14157855a008c02f80730e26268c07b8623055e19a400d8011008613d44d68e810ff218c453c86cd02e101ce15786690036004427a805f004609d4319864b00e603dc08789ad019e09641a188cf147501ce02f865304e60abc00d801109ea008c621845f090e304a00dc01100be008c28980ef0142006c13986530dfa01cc0ab8c4308be1f3c3f78f9282af0044289805f00361bf40ab84db04ea1b2436986cf004603dc784810f14de26a4084415780e60044289805f00361bf413a86d70da6028407786f100461f2c3f481b31886055c3fc8190836703dc26f8f09021e29b2039c0110a26017c00d86fd0ca21b5c05080ef00e61f2c3f48797172901ce008851300be006c32986d70da6008c03987f916f901ce36b86c90d9e06ca00dc05f0022144c36b86cf00461c4c039801b095e1c747a28176836727140674177934610ec6fb84dd13a5006e039802300be1c4c00d80110346144c36b86c90142010c27a8177039e07544d181b3050e198c1d4896902b906ce2898019003e0204288856502f60de40c18430834716544ae41778046017c38980110a261b5c364804309ea1bc42eb89a301ee36e470b853681770e241c5891880e7004427a804300be008c38987f900e61c5c31887910aa61d12039c5130dae1b2436986cf0de212bc311817700e613d468b8b7d1c4e02ec49689a30343137429941778c62010c27a85cd0a2212440b8c25901470d0c38d85530e5901ce25785130da62c2a00dc05f0022144c36986cf008613d40ec816b00361fe43188559068e270439687150e2e10ea00dc01102d6076402f85130dae008c00d861d1cae268a00dc6c90d9e12bc4dd80ce8023017c011848f0022179c00d821b00e613c405187130e221a147db86d702ed028e02f80730022006c10d863f0046179c247826304e6))))) (q (q (q (ReplayFast.packedGroup 6 0x61411281a500261ff4029835b00fe020c0c2821703960e940b781e50336266430480b7076d085e15780110bbe16e471581c701ee28b20e3c2d90599061603f8013034a06bc0c281c7039616142c58826838f16542d08826830b13dc07b820913f9020e029835b0022120c1668013034a06bc3fe82af010608a4552408380a60d6c0088483059a0abc008886110ce004c0d281af04522a84551857502de2a7a03fc05306b63d6c00981a5035e1ff4157806309ee349c0c18d8105060a04040807f010616140e58aa504122a72041c4f70ffa0abc18285151711014e3fe81a5002604b40c281c700a6020c130897f030a04b400981a50ffa071c0298083049a01b4157821704c603dc26b8aff1502158c28a859f0b12072a10bc013034a1ff40e38053035e0892041c1af00220b3473e8f5b05aa0b640418217044b03dc4ff4217842e177c2dc8e2a842f072c77283a51b0d020e0d7845d01ea020c4fb4053802606940e381af030a04b412188270b0a16542e785c10b96171c0e5817b00a601541668f5b09fa0b544fe80f50475071e09682430026071c41385cf0b8e05ec02a81e589fa0a3a0e3c12d0486069400981c7062e07940fac71709ee07d43e382171226118a10bc7fd0c5a320c5e880d30c02098c73541f58c3a1ce40f9897a83cb004c0d283170ffa18b432d87d10c32085c7df89ee838f06140968723061a09e413e8063032f004431187d90d4613dc38480d30382259412c8dfd1a2e123a0c2c1a5002604b40c2819703ca07d40e381af00c6268a10bc7170fa217fc11241f5860a09ca0e3c185002606940cb87fd055e085c55241978ffa0abc0d581c70b2a16840cb88271549071e0d581f50b0a173c0e38aa4830b1ff431682af00220694009812d030a06ac22e81d515a22b7c54a89b915a62184041885b10ca2b6c4d18add15b21d5432d87d10ce617fc3918907084d06160d28013025a089c1c4830d1aca183c39182810482061419e4227855e06940098063134601b407b81af044e154c26b42278ffa04b402a817b0ac60a341828a2d044e2a92147c62d0086154c25489211bfa24444b28d951a490a363fe8b6904e70c34395882684d303d445142638aa2193a12dcd190dfe21ea129c47f168d093e3c9857d127e07ce4008462834b004c096854f0349054e02982c704a505263c9873081bf0a2c0d68d46819b18c42a98d7d1dbe34da009c12d02a6004c06f8079000d004e00980cd0c5e13cc031833f06ae0d7c00885530ffa12841278921124a37f431187d91222261c4b280d31b1e33e206fc013019a13cc0a98d71025a11340be86fb029215442a9817b03e6037a0a4c013019a18bc27984a11c4e24e4702817c819b054c009812d02920d5c604817d089a15442ec8079000e13c42bc8939127e389c40084a3000234da03ccd7102fa01e406685c30b7a05ea127c33f06be18c47d584a08293004c008814102a6130c00384f10a1a093c226835f0c621284490891102921bb4249856913b1052626180071a1615140a4424f82a63a340a980130986001c28684f1002205043348cf11b160a0c12786ed1a62124c4ec856900b1093e30e802d113e17d4318891b0405091e02184f51a2e131c25185510282050c008881682a7004c26180070a26010c27a81531a2e128c7ca80110281054e00989211252244445b8fe902a633ec69b8edd1cda01d46988f25000613640b480f3015d054e49089111fd224a445b80130986001c077851309ea1c8c05a80a500223c940a4ccdf0e1d05062a885530c72201c0a140cd99a201e2009c013000e0b440be4025822a05f2009c0550436123c0968015049e033403184dd0292198428184d5099a03dc012801314b200d431181408293093c26e80cd002a086c096824704b6337c0098723089a0c9c1d783570ffa313c3e185cb0581004e00984dd00c61c5c3c9861d19f620040a4815312f62af45d28f1f079e1cc212dc24709e2151437d817c848f093c26e80cd002a123c096824719a639047fc8a58819b086c02a80cc849f015410d848f0dda391c03b8247019b23e40668cd1012d091e7aa809702f9090e3958f1c847f18dc4cc41bd8c4a0a640de42398e463d2a119c61d027e22e444e888712fa17f439c413b835204ea117c7cb0cb61bcc759422592f61ce210fc341043d088e6c586e903ee18ac31c87f50686154c1d9421f8aaa234210cc23d005a342c4898ed7110e0bec0368e4283ff226c48e8d0a83df200468541eb80da03d40d68946801f010c00741e9932e010429f900c83bf05f40edc11b1181075e0ec825e8383093416641bf8c4a06f601d8246836f138424e41b39a4e33220cec4910cce18520cacd710c820d9c59a4191835a05f20c4ce15133605f20bac8d9063e37720b8cf2d12f5055e1af805e821726cc072c34111a102fe01b8dc103bd028e01781191a36057a04cc4d9015d01ce0218631094d01be391831b069623fa034c0430082086a02fcd8911fd008e7c080ca8037390c17d40118022008c2eb805f09e2005c03486f91dee006c23081731cbe30ca00dc0230022017c278801700d23bdc037801b01e601a426f86f90bae14e43d489308037004403480630036017c27880171b1633c433480eb0dd2014431984c480df006c03480630022017c278801700e236ac6c5866901d6) (ReplayFast.packedGroup 6 0x155c21d86370c8605946788cc700a23d3c0c1811901a6065c1878d4b01fe26243b385fb005e04f445c8e7902c2073c0e981050d6e11e207fc1191b522ccc12a816281a71ff400887d90c461e3c59f876101fe26240698b33005604e20c1c01300221134193837106f6065a0b2c0930026055c2ab83470ffa07641578183071205920c1c2af0126004c44a83c900da02e607b80b882af04ac16740938256024c167812d86820474316871b0aae26144c489811b5236cc686890105f5024e095812d0126055c07f8179887205f20b8c389071605c20abc3430e3618b43fe811b02ae1d9c17689811b6639241c48171853a13dc0d9415782360d0c38d862d0ffa00443ec862304c61824305864302ae0c3c188874f0f1e1d7c4c08db31c923d9405d8cf1038e37d20abc3430e3600bc4444093825a0d0c38d862d0ffa254400887d90c46034c0a5838b01261d9c3af82630f1e182c3a7830f05ea23d4599814f023639c2049c62312a204b43fe814b0716349c00887d901a60d0c45389811b66026c7248db7001a055c35086a309b20a240c8809282af254409680110fb2188c069862d0ffa200437886bb0bde33e20a5cd27002237d414e86f119ea1b02095c9250256249400886ff0cba055c0a58efd0025055e0088925025a3dec2788d12829718c42a98925094201cc2788e43044504b600887d90c46004c38e879d0e9e04b47bd8d730c72201c03786ff0cba1c3c10184af04823e5c43e836706a60b4c1f48e911f9d04b610d89250257200400884f90002125c26c84dd0335017e02f80110fb2188c009811b1c921c743ce874f061e0be42f889131a49017e00887d90c46004c08d8ed71c921c743ce874f061e0be4008871d0f3a17c43ec86230e9e217c02f40b59002349202fc013023600bc09540278aa2009c10d802d0e3a1e74037862f09ba13cc01cc88d092d00ce016892112222432013c71d0f3a01bc01380390436157c2b280330986018c00384e50a91013603184e28067133428c4027843600cc38e879d00de15446b8804d004e017c091817d0efa40f42798cd90c0e215c22e83ab014f272425789ca80bf086c3178551005e017a013c21b0c5e009c02fc2151226389c27984a080a7247c09f404d8e3a1e74037803980c6066a019c21b0e3a1e74037862f0aa200cc03484fd0952248402689111d0600e40178f13042a066a026c21b0c5e13f42a8806909522484009806d155a3a0c01cc513000d00ce38e879d00de086c019862f1d06005c27884a1124224446858cc68067086c38e879d00de18bc741801709e212844908911198e04b478986110dd9004e02981570066067400980b500723a0c00b84f1034a01346c4835f04d6099402f833d014e1824096c26f04da09ac12e82b30295029e008879d00de18bc46c8b650fea1544250889f1bfa17bc30d8965129901be31c880711b10136741801709e218c42a9889f0c36331a019c05302ae01346d58d7100e2078407382ad014e12bc01984f1007202d40088013033a04b46c582bd0c5e01bc1af805f02f6154444f861b103e1e746a586210c6a3dfa037c62f0aa61ff47a6889f1bfa17bc4b286c4809b029c25781a5016a1174019801303260dfc1c1806f062e2e82019c05302ae004c0d2812d0066013424981830a9206ac2d989b4814f00e402981570026005c7638e851c3100e6029815700260694096848f0436013401980391d8e029c0378192814f0c5c3c9871712dd00e60298157016a086c28587fd00c612bc096848f009a00e401980130792349c663808303963194259854f014e09620abc1e50e46004c0d281af033a014c6b8812d09ba125c489891d106222ac0b8830f0baa055c184833f06ae07d4049809102f201ac07981e108f2039c2578d8b04f21ff40418b5883eb0a240e6828b077e33c46938d6682e3004c0ce84dd092e247444e817083cb004c0d281af062e315467d41cb8aa2154c131823f0c86182c356827706fe23fa05ac0b500a63ea20cec02f0025066e31187d91a4e26520cbc6231f91020e2e5830480a7014c0418852830b073c0f180f90185054e31e815282e33da40d24141855a0a02041c05301061c5405a40838282004c0d283170105050e02184f50c6221520a0c0531b1202d2041c79312dd01fe017821b00aa27543ca85d70af501f603680f709ba3eec04640538026069403e81af005601b402980f709ba023445288731d7e01f40368013005606940d784dd01ee02344508e2700a6091a03ec14100a60044009807d0cba1bfc7ee87d908d2091c26c8921005e415a03ec14100de1c8c03f8053002604b478989131c4e091c247805501c6020c6e886270c4200cc13b8f1500f9050603f87930e2e004c0d2831712dd020e029801101062754039848f19523a2a05bc043094d020e00e803f00aa27940a084a680ff014c00881a5002636241af821b00be18e4403830f133e23640a1878f0f4a159419e8245033a01fc2888f7a80ff1f4430c81710e75014e029821b09fa18bc03482af00fe0bfc2f288b080ff018c6938053043613f40348011002634c4031862f005e13e440f89210fb2188c48882150d51014e0d2801300a6018c69389a31a62065c18b81f480a7014c19f87fd055e0694009807f08ba075407a842d12122384456407f802606940d787fd00fe)) (q (ReplayFast.packedGroup 6 0x129c22e86b50aa210ac0e7817a836f201c10d806910160abc0c88f8118e506ce01681ab0c3a0644403880b0fea06cc11e8719039606dc0e0862f1a6e1e943d1885d1e7a244c6fa8e270c4a20ac0d88cc7032a3f3a0e5c1ab03661c6411e802d0c3a0644403880b0aa2072c10d811d1c060794034806d1a1a0adc46341e584360474016849b12263b5c17d80631201072e2a881ab005a1874403862f09e6227a0e0c719047a00b430e81b70c5e34dc79e89131a4e0a747138c8319ea20ac0d88799198e048c0ca8df50c021814303861f0f1232b41a980350c4a09da0dbc23d005a187410d83c1128a0474157806900da076400c889b04be24740db8996836706447e641ab8322202c01383af07121134018832700261aac40387f5035611dc15781d9085e24144398d38835706c441b8d0a834b046409f88b91c4e06c20cfc179033b07cc47941978232009c1a0819f17690646403880b00c6153c018418380d23a92068c0630a2a03420bcc0310e32265c6794171855e13f436240e1823218740708d1d067e21ac0ec87a6825f370401b8248822f0c541ac87a681eb045c08e888281bf06043da406f80c6343a02fc0110062009c02f806f0f1e004c2ab861b01be00bc62640df804e08e2037c3210fba004c1dc86011fd2244c7138efd077614ec2b685850a9208e202fc02704720044018879d004e1f747f489131cf21c8c0098073100e3a2403785510ea60cfc43f816103a611fa013c05f004e086c01880df0aa203d468682a3119503d602f80270062018c228409b91ea2ccc6cb40278062017c008802700c63a22013c09b0062009c0318e42804f009c2a880f5067e05bc08d80451b22232c46389251b6610dc253402781ea004402f879d0e3a01bc01383411b22386c0d840f581ea130c04d80170b8a150c2b540f58022017c07a409b80be0044034809b1252377c06f8551201a03d60b7802681bf017c00880731d11026e415809a817700ac036888e8137004402f8e890127154481b407992263c4a02fc0730062017c33483430e3601e479988de80f300c402f811b00f20d0c38d8011005601b468584e11226247476b88ab05ee026c7538269061e1f7423f83f507e6069c66640798062017c039811b1e7101ce031803080bf00c4031805f025e0d0c039803100220e244d98e430716138427781d906622b8c0e28b0680e701cc02f80310aae047472488f51b5223cc400861b06861c6c46880510a16362c685807101d636ac7c384db041d01ce02f8031008a18c408e83430e361acc10c89b280bf01cc1a1871b047a00c432d87fd0c5a01e402f8d8c80f318b4018865b0c360fec7f98f1080e706441a1871b0062004403c8093071226cc721838b00da2c1c0ea80f502ca154c03980431252249445b8987018210643b3407982460d0c38d8011061e0cb4198838b05ea23cc49281790aa6128403983b309e21fd40038d8b03ee36fc03c8ec10989024e0498ca904c602ea049c09306861c6c01880110aa6410405d87630c0218343c7874f0fba186c06f81711241037e25384a100e6002427886ed01be3ac205dc17900620d0c38d80bb0ece1fd40c18921094201cc0c9c4f10fad060e30d8171922236cc6db849a8177260482081828127024c0188e4911e6200405d88010c16098c0188d0b124a184c37680b71e2102ee31881708127182c1318093017606463188179806205740b2c5d90872343c00384f11a9d02ee305826306861c6c0188613012602ec3b3800b02ca060c45780310c363c440528179105d0296278850b014a108c5cf4183922205c66858f1082cb00c430d800b000a182c131812b9e76129a05dc9871002249468586ed00e63c42049c3430e3608f4018865b0ffa18b43b3805f930e186c2ff40318022188c3ec809311e6261c095803102ca02ec02f87fd0c5a392438d8343023a1d9c17a830f0e9e182c131405f80be00c400887d90c461c7446240bb82ca04ac311801107120e2c3cd81710306349c6fa81b3132e02ec38480f7004207041668d3504c2092c3fe8343021e28ec1048a4480bf059408d812b0126261c47986230022017c3fe862d1c9204b438d834301360e240c187671bea349c0d982630e12070405d405f82ca046c11e8031025600443ec86230e3a1d3c187805f07121e6c0b881831a4e00bc1678cf5036601b402180f705dd017e0b2811b012623cc1d8805e82cb00c404988bf0022004c0cb830f064e055e08c802f027900c60958093130e00443c7879d0ffa18b40188013068e155c3b040318e3600c2095c0110fb2188c6b9812b1fba060c0b2821b0686024c4798e491b6e017c38784d90cba1bfc24b891d115634c409c81570539059600887d90c4635cc0958fdd0306024c479811d06823924179871d0f3a0c3c3a7412b80221f643118d73012623cc09589131c4e05940098e550c62060c724800b1a21060e1c5829c82cb04ac4898e2700223bf438e879d1ef618e44038e891de61c9c2b5412b80221f643118d73025600b4698412b802208543874093914e00443ec86230256024c6b986ff0cba1c3c14484d91a6204e46ce80f7005a023a0abc65d0dfe001408e81eb02f904e6654850b10dd0416028850b1e09034e08d829d1a620c4404d81af19d1024e095848f12a2004404980130e46055c3fe83470c5a) (q (ReplayFast.packedGroup 6 0x1e3c6938ff5079201d479283890536025414983130c5e1e1214dc11d03b20d04065832f04810a4e31f80751a620f244d1811d047a01346938095087a110c2198263026223cc302880112ce3d5c7cc90068523073c19f8458851f0a741c788dc851b229445e81da82b71e5c0ad427d9a4e0a54158828084f70c8c6ac839b06320d2415d830d050e182c7a340d3868600c438b861d005e2ed418a849d01a63b5c26c8f2e84f318c41a385590ec6261c4928efc84e7156c802866f0fbe1a9a0d5c3130e321e4c04281aa84df35fc039426d854a05f2135ce651ebd09a60318f8282eb01340ba42658b06004a131c31310d9098677e853c82b70c540ad4185830a07c212fc6310e89097630c8f3084b3213471c425780860dca011c043004505c63178170841b00bc106407d805a01f2086c2110219093667e804c84972aec31142478c623c2a122c4651f19090e0368b56813b0c5c04e42419216009a11fc11b059108e63168a5a824304846e04101808204020eec04103b908d63168984846711bc01341df83be004a117c027064d08ae67b802683db03dc0f642298c621aca113c4f11f8908968088d588447013422b42199552009a09cc6690271020e041804c820f13c408342038cba080a10bc4f71aa908567b78016841f349c774409f813e310a104c7af1c0507de6938662831f349c0c741d38716238a0dbcd9d04f506d61458d62835725cc01341a59b26009a0b9cd89075905660268dea82a701346ee4131809a2362084c81d0099035602688908113155c131407786c2054a039c04d0f0d015e187802b035e015c009823d023601cc034806d0e9101ce02b801300e63a44459407383e20d94026837d1675015e0d7802b061e015c03b8fb31ac60354039850b09ba04c203bc06d00d204640d7802b00ee3d14044823d1eb902260368069023206bc01581d71d2d015e08c81af00560c3c02b806900da069416780778f9a08ca02bc30f00ae01ce0d7802b061e01340048da31166084414c8e9106760d441be82cf1abe15540e7854a80af04640d7802b1d2e035408c802b104a123c31f807708cd01360268011102e015c38e8073091e18fc084405780ae06dc0ac4057809a1e5c04481b50356015c00888170fea13dc0fb87cd03a626744d08c83115236647904159809a01cc3cb801107821dbc10485d71032095c0a78bb2811301342eb8011102e1bdc039821b00ae206401f8069128a11dc3b7817303ce02240ac8bef0456083a044cb251bde08d41158b0f1426022454c4209809a175c00888170dee1e5c0da80730436015c40c8313041200fc034894508ee1dbc0b981e71b36083c0ac82571649083e5f78ab31bde08d45eb8089148108260da83130356015c0268011102e1fd40fb868682e7175c07e8173196e2a141728065022907de27b8d27053a400c03788b505fd075e0168886836b06ac0268011036a368a0e9c6f70bae21420dbc0730782154402687970436015c008802b022e04640c841b5809a00447ca807304360134008811700ae00ac036806903561e5c71888bf113a25f410d81191b1218fc2478d270c2a259c2fe8aba835701340088817045e015a0c8c57d073e04f20adc71902361cd44bb813e825306bc4c98d0281ab08f46d140ab87423cfa03bc11710d501ce02b804d0022206440b80730a1e162426685e109ba12bc2eb8c4680e701340088817007a01cc7ba86531c3d01ce0268011102e13cc37b88190bae095c64a4057809a004440b806300ad01be37b84f70d81015e4d18445079101363fa880b101220144038191035600dc0398057009a01bc72c80631a6101be6ea8071000e036c06a80630062392c719879b00de143c248859f16ce0ea4723406f843618ec0e9825e809b015c0c88073000e06ac01b8807100a2024026806f00c6143c272848f0252334a037c807035601340c88073000e2024037850f043501be0c881ab006e015c038880b00de074c0dd80ab00ee34c2037c8070356015c0c88073100a202440587f500de018c725407780c6201a037c071000e00dc03b80ab02b6086c037863b00620aa41c5825e82b70134287800680ef01340da850f05e1015e0c88073000e06ac403880910161fd402b804d0a29015e0318031055e001c01b879b0a2a144c24880770436076412f8d311c8e02bc6ad80571eb501ce403880b00e606440d5880710161fd40db8fa102b6018c3cd41b78356201c40587f5036e0e2c0adc4af00c6130c0eb8e4b0436014412f81cf03a6056a0ebc0631c9607dc0eb821a83ef018c7718e83059a268a0dbc807101620240c881ab00c6130c0d9c0130c76076431f848f1b123e446ac80371a4e01d46e883c91a62268c4b086150096015c75b86251eb609dc05582d50376117407c8a048357201c40581ab036e06cc157806d0c3a00b424d89131c2a02e20fac8b110e633ea011c4fd004507ce6638d590c0e187c312834d03cb00d415341b3836e06cc0d58191100e202440581e50ef61dd43bf8ab70c3a00b424d89131c4e3b5c0d88aa900a233c403187591a7a331c30f81eb806a2cd469f41e5836e06ac40383c1039706c449081c1922233ea0dbc1b303560644403880b0fea086c0db8d710c5e004c189838b0e3208f4091861d005a34dc4898e271dae20c425c82f505f20cfc005817d202a) (ReplayFast.packedGroup 6 0xc03480110046012410d811d0682021c05082ff11623b6c6f281e905f502861a0811d1a4e09041978b78810f13c427b8f7a8093004400b871900060134693808713460f2469881d3014e18e43e480a103460ea472686070c4a187c10f8123030233640248f14814f021c00b80e90005021e00180738cbe008e00882ad055e080a00bc003002e13d40098f9503b201a4693861d1cae2de44588dfd1a25005e0098f9503b236247a58f9100d2349c247863f19c2185c312861f002e054c4a2801900960d342648295000e085c1418b9f1e2a0b5416b8cd504420f145784017891e349c31f8ce10c2e004c7ca81d9002236247a58d5900d2158400b8f7b000e13dc5cf81b2802f123c27884b50159000e6938cf1198e005c24783c10c7e014401180031a8a36240c28d3d00221e8c3b981ea8007008c00b83c10aa2086c0018719023a01cc187808706261aac0088901053a346417d88f311ea20044a08cfb11e2094a039c0170436047438c80230c7e123c0018d2700e60044480834105f623cc76b880112ea092c30a8725014e34640df40a780a2123c67d812480e71c6400b821b19e202540cf8ea88047005c6788023062a01cc18a821b068205e407f88f48047005c10d811917c63d3a00bc023010e005c18a8876810f33c469380950626351200bc023061e331c0018d270022032c1138017002636247a78d591f2206c4184861d124207cc4888cf91a62029c09a8155069a33843d189eb095e277a00bc01100460c4c67881f7053a032c261801701b6021a011ccf10006349c0598023012a351438c819511e624940d88d1309e2403a011c003004602cc2aa80450022032c0d88e27127223c45fe40b399e2349c00987190c3a1cdc4ba897b1dae200467d8e6d093634c475481d309b2360c059402399e2008c009811b00e600440bc80cb11e623d44928b3304aa13e2039ccf1012a033c75440239a4e008c6a280110196000c0d88e2712721f82011ce210007349c0018cf1004601cc0a68f1f0682240438c811d05f623cc4008463025103fe1e0855101fd04a6094800319e201cc78f8d27029a240438c8023023a0d0417d88f3124a20040088d191da206c409881bf9f0a35ea094c00319e201cc78f8d27029a240438c8023023a0d0417d88f3124a2004768829d062a06c467d8f99025d01ce001878f00e604a418b8313030904a6001807300a218fc24780230f1e349c09481850e3204c430a8725024a067e7fd8195823a337473482f8824b0f247548cd9024a0ea2098c0230f1e000c0c2811d0e320f042a8863f0c2e1814098833f05ee23cc47a88011b5233ec24d8f991d52393c6ea41858c7e123c6938d8919c207cc09841299792008a067cf3f071204a2039c023000601cc0088227019618bc0678719062624043c240cf819e0a640ca8135864606fa067c1951b12000c0c282bd00e600440658227198e1e3c6938d591f2204d405382770c3e18d438380cf0cad029e01b8cc707860a9c22e8485014d065600180730022032c3178227103d061600180730022032c4d181358396008a065cd8b040501ce01180031a4e351479f82110e320474189838905f223cc49281b10195008e0018cf10f1e0134009821b004604d41b280951d5202ac4598211204607c403983130532357c2b2850f0f2e16241a78d750dd60cd40e481ad0bb22aaa09ac21b0046000c6788135032a0a740c2801701b6067c043c017017e211c26e8b4d14b2021c07e8d9b1579067e0cf8012832b086c0118003032a071c25780130c5e33c40cf861d02fa117412c89c90dd9071e0018013198e33c40cf83aa832b000c00b81858986086a09ac0110046000c6b8821b002633c43c7804d1a4e083c1438135030a164c2c5859d0f7a143c43f85e3041506161d48e0b0b2a167c28780f0826b000c6788d2705060a64009820f0626268c0088023032a331c3c7804d030a071c10581350c3e18d42578656838f03f4242827106fa04545188a210d6228d20c2c0110e0e0f6409acd7103c212040fe80e68047000c6c580ca80071e3c02680030026086c01183c9026a18e453180110dfe1f2405081a301de0ea412d8d190dd611fc43e41358436004c04c80e98a2601d441589211b6605e4072c4c3000d026610d806b8a26130c01e40238006086c27a801300d2013403680230a2601ac15682af06ca00f44158797124224a455788b705a20614708406b843613d40348f8105fd008e001821b14c6004410182ad0cbd000e3c7800300461c64035809914c5032e3cb8202813303dc31c804d1a4e00443e484f1040d01ae4d18e4513660afc072855104dd008e31c804d1a4e362478c81310022076437287c9040613c42578ef300d637ec1e48d3100ea06e417e8eb715c226ec18b8cef01d206fc09a40038f1e13dc001806b004501ee00f809480d7362403484dd0c3a00b424c890f12260d6471384c70261008e0358d8909ee01a44d18d3100ea07ec79281d90c3a008c065863f116204c4439835d1a5e39b47ad809880d713dc034806d03f63c940ec806b0c5e207c01b826880d7362403681fb00223674693806b050618fc09880d506ba071c139400389ee01a4149800300d601b46ce861d1a4e0a141c4811d0e320a6c03d82f88537349c6f1861d06260e3c24d862916f10a4e38c84f700d2)))) (q (q (ReplayFast.packedGroup 6 0x22744bd8dd311aa0832007c0110006003c33b86fe801f000c0068d27047e23cc40080d2801b003c01a80030e2e00341a18ffb034a3b443fe862d0f263f4c67d400d801a00d400180a70c3a1c5c3c9821319f5003e00f800301ee008c2a8800f00921c840be811105a209447098d008093008c2a98002801f003c024838f00f5012601a803f851a00f626e8242801f008c2a8806d01ee007c0068035047a000c1a1803d0056046c5da88f311ea2544453800f0e42266427b82af0ffa180436086f1009100f62a8855306861c844cc84f7055e1ff43008e7b116222dc76d896d034a052a011c06d01ee003401a8003004618ac318862d007e1e4c1a181c1130222bc3b087f50f92380427882ad018a031c005841b1ff63922011c0350006008c1a18bf68047000c3c9801f001a00d438b80a71ffa1d8c3ae833f0fea008c0328eab007a01f4709806e80fb078c6ba817d1eb2114c015811b035e1b0a037c0f70222176404b8a7b145e0cdc0b68f5880cb000c38b87931ffa1d743fa80f7006a010c27a80171795008e00187170f263ff43ae87f50ec60cfc03680f7003e003401a8b3f0046010c27a84d7002e095c15682d1039e3842011c035001a029c07b801f002a09ac27b8a75175e04440f1817d066e3d6200fc00d006a000c38b8345023a007c2ab8023014e00fc1928ec300c900fe693862b0c5a1bfc056401f806a000c1a2800d003e23cc093892513163bf401f862d00cb155c6be403f8dfe04e200fccf1023a349c7b0810c801b00d400180110f22003407980f701fa084443481ed00a235c42788d60801b00d4008801f00760c4c00187910e2e00fc79f838900ca3b5c17c84dd001a0f32032c9750c3a3c8201fc011003e00ec03680030f221c5c80e403b9a4e0a74800401f80061e4400880350e2e0ab41088e6509ee18b43fb806f12ca25ac4a788bd1b421d7c3ae82ff018e0cfc1a28551007e073c0bd801f0246076c04a40358006349c00980871a8a03dc0368041006a00ec1568e6509ee1fdc06288b500dd00ee03e8087013200ec693839b0102000c01a87911a8a03dc0c782810f9a13740328a910d3e29aa04cc081000600d43c8809d010e0e6c13e8d271a8a03dc009871704ea043c54586f71cca37ec31982c50dd21fd427882470029020600187ab006b0274043839b04fa004c6938d45008201b407b807d1ab2000c01a82750c3e043c3c9855701321954323800709e202b43168081091e185405982ad018a22c44a78d7d067e053c6b240b3850e051400c85c5097902b61ca8e068133349c04c83951cca0b146fd40818a262cfc01e403580fa021c01d82711a4e0e6c13e8035013a351407b801300061e4c2ab87b101020e547328e010ade29fc0338c60810303dc00980990222019c02d80070a26123c69e80811eaa14542e58b38813b021c1cd827d1a4e351407b807d0026000c04e87070dfe00d401d87930aae09c43d880990222019c02d8d75000e1374289848f1a7a02047aa8515017a171443f869318f902662ab84f714ea29fc39485130ae2026204ec087073609f46938d4501ee01f40018791013a09d430f86450ca61bf4328810f000e1fdc4d88a930c2a172c3958108813b000c3c88087073609f4693807d0e2200ec7328271031e0a043d687cd0d2e1a5426e8c8881331714068403b873609f46ac8d2704f635940de8348806b0e6c6ac803500763d22043c01300061c5c2ab808701ee026427b82350f02040a04cc013010e0764020806d01ee004437f809d1162253c04c409d818208b4061409980061c5c009879304f232a400886ff0aae021c0ec8041068e349c6be824d0bda0f546e3408780061c5c009879304f2155c1a38f4f00a2137467d83cd122600340048e7917a2059c11c81cf0a16373203ec01300061c5c01581190f26155c043802300fa3d3a011c0f700da010401140878026000c2ab87930056349c6a2839b01ee01b40208087053a02540c78ead003e0ab427b868b04c9021e08c802b00fb0c5c0c8407b8056000c38b861d09ba01f424e81a7035206bc400846b053a25ec1fb809d131d015e78d8012809300ac6938df5035e251a011c1d9068e00440b388cb1bbe22544c580c3018208d437f822c802f046c11e802b00da003c05d82ef11ea22c41568d03176a030c1c4829080070124001808700d2005c01181f505fd005e02b8003009201b400b8069022e01ec5e4801280f7045c015804d023601ec718813b027e0d940f181af1eb101ee08d823d0a2d015e00b80490056000c03680f7010e01a40088057047a046c03d81af0f9a056a03dcd27053a3ab480182ee80af00446c4839b02e60d6402b807b0619021e04380110165012600b800300d2349c02481191bc6005c6938be30371012600b800300d2349c6f18012802f000c02480ad1c8a02640018017009202cc0568d271e6e39141e489a30866110c21e82ad006e01d46988069009a098c4798801124a22540d8829703a206ec7cc8248816713c427b900e815b005c05680b3000603dc0248069043613d40678eff0de21bf406584a30aa2037c47b40cf843613d407b86f71056032e71385d7122d02ce001804900d2013404387ed0166086c1b28513105600f449482d1116e078c6ba815105fd02ce00b80ad9fea000a053c30f06260a3a024c0170e32) (q (ReplayFast.packedGroup 6 0x4401080011e2206ac7f58913122220045e88ed71c2a24ec4bd87611c921cc43fa800b0f8e02942bb816500ba174406b4021862a0214681401f802600d4013401d804e0d0c2a98d7c801b0c4c119400980c60002001c5570f2624844928147130e35f40c6833f1ab203ea000c05700060034000802119e208446638f3f01560e24004860b003a01441dd801f0b8a140c023401d8e3a184c1088cf1177608a40f88d71024632b401280e68013002402b800d09ba008c31784f3003a00ec2a8802d00710076011805700423cfc1c48cc7042233c4001800d00022eec69380072046085400f8229003a379a01dc00300ae003400084dd095e00240118847004202ac693814d007606b455e8545039100ee622855502f9008e02b8021198e0844678800d00a2007c02b800d0002000c2a180211e7e0e8c05585030a121cfa004c057004208446788003001a00045dd80091a1e00b4011888b1dfe1c7431c8176804700240118057001a00040108d27029a331c67884dd02463b1401d89d3195a00960308024807733c476281230b6e05740d68115136a0792004c057004208440068d27095e367c01680088047015c0108f3f074602ac001800d0002001c282850d0a86168a010c00300ae003400084dd01ee008401d8007009203bc66f870f13a6008c740404980ae003400180010076001c0108e651a4e3c0c024848f195214042838615008f151466b403b80ae0084732800d01ee000c00084dd1776349c2578f5f1b3e008c65486e90dde1bc43fa881b00762f440448795167e39bc3b0834502f900ee07b892d0bae14e2011c4f500863524440402180ae003e00680f700da000c00084dd0092349c00784f70a26010c00384f9124224a471387c1116e24b406185310a66073c2e886f10dee1f643518289052a02440d382051aea34a411d400d801a3aa2000c00300ae349c0008e6500423bfc6cf871d0c723d1425781768043015c0008e65007606bc69380211a8a390c08d83110e3626aa010c0570002399401d80030092349c0238281050e008c01088a1114a389c45e81db00261c8c7ee855913ca02da023c0570002399401d81af00560e241cd811b06221c6c3c14009895e015c7328d2719e2351479f9023111632a402886ef088e03c2000c00300ae349c0008d45029a3cfc08d831107120024167871b05f223d459981da803f03ac10a80f1022a079a004c4f300ae000479f838911660a64693814d198e08446a28003051a002407980fd03ce21a400e8d71009e011c7498d3504463df2004c4f30c5e015c0008d27029a06bc6a28311023606d4015808b0012014c25240018056015c693806d01ee0004021882b124224a43e0844b116e008c1cd814102d1000607b806d005600044b58e510046016c00f83b480b700044b58e5100da1f4a02bc003006101260018622807b1c6401340358c32000a011c00d005601b407b8289046d007e0018031034e06bc1c7846b07e20fda007c0010046000c16780311776003426e896b1ca2259476d806d01ee023c0468289034e003c0d683cb064a05f2007c00300620e3c1f8833107f1000627b8003001a01b4018800f1776007c0168001115624dc01a80411d0d00d60be85d91a55007e00688a5005a0006001800d001e13740188bbb00021d34167806d01ee023c04681ad079609b2007c0010e9a003400788a50079003e000874d001a06bc01588bd073a015a000c4f70006003407b86231a4e003c37886f70fb21a8c234828909b2007c03688a51162000200fc00d01ee13dc0018623001e1bc469386f70fb21a8c144846909b2007c29880031a4e1f6423484d90c461a8c1448df509ee003403680f70046023c4508e15018a01042ec88bd03bd008e016800c803f01b4496892f1c2a1f04000c0c50002023a007c003059e18b427b800d0d7e17bc007887319f1003e00680f712620682006c0030062268c72282ad09ee003c0118965001a0b3c3168245003e1afa011c0030062391476d8dfd10560f241c48d27000600c479b81fb059e1c6c46180dd1e21007e001819b09b200c41e4838903f617bc2fd800d059e007c7888345023a0bec479880104fd007e2fd85ef0006066c26c80311a4e3cdc0fd88c3005e405a007c0030062391469886231a4e1bc437b8cca801b000c018806b1c89000e0078003003e0572001c00d1346007c15f8e450462003c01b82ad00ea34c400180f903aa008c05f80af08ba136401a80c909ea3c441a381c5140628141bb8370806b0fb44584023801a007c0718e450462003c1e4838913460ab400187170226019c02d8107019222c476d8dfd044a345c5ce401f801a000c693861d004613dc00f8011048a1e440fd8f3712ca22a479040238006003475487fd0c3a18b438b87930046154c279825f0002227a011c00d1d52003c0018f11025a18ea00fc00d001e00dc03a8d310792000c27b8793003e123c7888557004600d40fd8d3d0ffa07640418221096a2c8201ac041001e003400180a1068a029c29340239e22123c01b8075000e2cfc64884b10a76336472390050266092200fc51301c9003e00683c90712003c0fd819d1a05003e0068003001e004c00f823108c60d1c08c8ea31225007e693800d001e06e418b800300260d1c08c80751a621c5c3fe861d08c6244c48e88011062) (ReplayFast.packedGroup 6 0x432d801b008a156431884a7124e186c44b40218016004c010801b008a156431884a70002000e0018bba8043002c5fd801b801600240108013004a006c31d80271c860d1c38d811d05f623d44a08df30aa21e4c01b40258016009400480210a16014400d80111952041471687d71b9a0e5c40681f90439009600980251ab2008400d80110012000400981391b1619a47ef8705030d009600084df001200840e6801b004e00fc37881388043002401080471f36008400d80470012004c38d803d017e038c2a887e30096044c01240478016000426f80f70036076400480130aae057408881c50bb228345048a0f0ae23bea021c00b01f2071422e81d9091e038c66c804b022628140e18a02807b042c00540218016006c0ec83470012004c0ae845d001603e42ab8ebd0bb2389200dc0210012307c00480210a16343c6548001007a000400d87d10c321c5c00480210596142c4668dcb09be1a0c4ac88a90291006e00480210a1600046878ca9007a002c00982e900120084214801b09f623ca00dc00b023a1c6c00d4021801200e46e2800b00120d1401085570f26009475e8e0d11e1008601c80090042371201ece6501c619a437786e91dee0e52010c00b0026000438d811d05d200e401e82fb0712008201ec00b0aae004c00488f51b52010a01cc009000201b401e80f70071010e75e815c807f002c00086190fa20c4c3418ef5064900f6144828b1d5900de478815c8063002c0ae88f11ee20772012c01302b900760ee815c802f07440ae40138016005c005801d004a00c400980630aae0d1c03880791b1600da00ec0250026007402f403b9c36099a01bc00b1c4e39e477e816100a2142c6ae40258026009401ac00100c6307a012c013004a00040318428803b002c0d780ed00390096005831101360c92009c00b0aae046400983471cee232c73c8801127236b478980308027002c02081190aae004c0b188cb1e5a0002010c0631c69004e0058001068a018c0098dc4802f155c1274013801601b4020811900260d1c73b88cb1002259c2f98cf88027002c036802b0082155c08c80010c363fac489891d1cf22f440eb889d179e0b0c0b1815f0bf2341409e839b067e073c0d7830f060e11ac39184530fea39aa005c0210012002c00b8071066613c47628dab01e635c400085d90026048c01b8ed9006a38a477c85510f1e136c012857e806b005c004800b004201c47628dab0bb20ccc27880f3000200ec713892d007d004e00b8009001600840388ec51b56176419984f101e60b2c0f88001002600d401d804d06ca18e422c8389007a00fe26d8530807b24b44988ed7127a340c38e8174807700840048017001635c403883330a1627541304035800224844888f12804b14ac2984021806a00ec00480250016005c000801300421c7477c879f0f42005c005800900ee05fc73280d88077004c012821b001218e40058365002e00040108f130e3a244c0a98e27012500d600b800900163bc2012c0010c36136c01280430c62154c7c74025802e3c4400980170002002430d84db005e3c4c0a18913122201543f1807f1dae24ec4ea8eeb1c0a002c0f18009072a05bc7ac40178012005c0058c1f0012005c00081cd00160b2c26f80250bb203f40d68091115624dc01a8530804b05f4004800b002e307c005801703e200241658025009a0d9422c83891abe116c00081cd00260c440d783d3073223f2012c009002e002c0128c1e806b14e427888cc804b005c6b8800913aa004c38d811b00160c4472182f9204633c4479850b124a098200bc001002e00d400f4017802e03dc00084df02fa0b440888251035a001c2df85811af227ea00fc0f700da00e200bc0f700da00240058013047a046c0158025009a0d9410d863900d213d400f80170aa21c740a940258056004c08d80f700da000426f803b006a023c45088a517a222f40128d41001611ac0f18009071e409422a844f00321fd41ca833f13aa3b3201ac009001600d201dc03f002500e601684e117ca342a01ac2891d590096004800b1cc9007e0348201206d0076015890c8017002400e800b004a0caa005c00b0986002400e80e300ea002c00f8001006e048c00380251a6602fc09780ef1f16402c4fc40258002004c004801d004e008612e89e31d410076010806d0016010c009803d09ea03dc01283430c62154c00e89b70836095a012c00b004201cc0048639009a002c00f802101ee13d402184df004a0ab433486e70de214cc0c4892c804b002c00f802101ee13d402182ff1c2a24b43ea85308043004c013802106263e24000401d807a0d0c318855320820072010c00b0012004c013800119e2362c7168f6307ba138401684c309de30445b9840f080e313c066804c803f0024005801f002600f401380110002009401a8cf11c8638b47b180211a06203c1ee83e50f1e1e4c479804d1c4621f443f822709be1bc42e8852e806b00ac0138315023608f4021806d1051009611580b511e5008e2a8833f02a5002e00f8013007a009c11e821b06861e4c005862d0ffa1d7c4c385ff0cb60002005c0130016000472189b307160e2410d80270f260d0c00f803d002200b42708feb122624744008ed7115625ec5da81210e6e1cc418787c707ea059423f400b80aa086c4ea8013004e1e4c1a1801f007a))) (q (ReplayFast.packedGroup 5 0x2c000803903b203dc03680110082001c27880c3116221cc7b98026805b002c27880150aaa000c002800b0c72076400880410cd200ac3738d0d055a38f2015c003001a3f32013c003001a1c740138f4a803f018c7784013801a06dc0318e9c8023000c005801101c2000c00581190056362431f8013003e232c40084630021007e0058003003d004e001800b001a18fc008802b02320d641c68159022e154400988c71176055a009c00b001a0014020810102be11ac6b54011801a000c005802b1b120c84009801103b21f743ce874f0c2e3474002800d0006002c190801300221e746c487dd0c7e03543a9887f031611fa015c00b0056065c004800d1de100ae005802b000208f408c800b008201b40ff4023801a1e3c3cb8898803f39dc01181828037344c005400d800a002c001801f001a000430d80090c72006c3eb845109e2344c49089111b6633e410c8058803f000c005800d001200046e5861b023200bc24d8913123a21cc713889d12b2341409e83cf09b6341c80c8450801b002c001802d003600040068555003e40840138058801b000c0168001001218e400d801f09b600cc736800d122236246ac893b02ba010c2ec833f02e900ce00580090036009c1178d590d56010c0ae401f80020a2c00f402d8016000c00d81d90082000430d80090022028c01685511d110036005801b06820032016cc010015009605c800a8037000c0058009003600947ca811d00020664001800b201e13c471a80e3005a047c689402d80061c741d183a1201e3bfc24785011e1a18843898e890a8a000c2ad85610b450096004801b1b8a002c000861b10be365a010cb430015006e001801b1f2a002c0008009023a08f401080030016001402286391a1600b44898e27110e344c03681928043000400480030516007c228401b800206bc010801b001600ac08c8137061e004a010c00103b6006e0f788be8027000c1cd8172800b0134001c00b003601142ac8631094e24a46ef802500060084002832b1eee3e6a002c00b0042000c00d80450ab218c42538dfd12ca24944c380010cb61ff411a81710e2e017a001c00b000a004c00d80450ab218c42538003068e24a46ef8fad02b90016005801b008a156431884a7000624944c382350be200cc002800b003601142ac8631025500ce005801b008a1564318803b094d000e0058025003601142ac8631094e24846d98003006e1c5c6e2811d068a00ca01bc00b0006004c1748bbb0016009400d80450ab218c425389211b66047438d80339d5e0bea012c00b003601142ac86310066129a001c00b0002004c00d80450ab218c425380030016) (q (ReplayFast.packedGroup 3 0x4e0098000801f00340078015003d004e031801102b9003e0068003001600446fc823d002603d4020800f0cba00646cf82ad002e006c4588dfd00420074014888e803b00140068011000e00541548dc101622fe40ae401b8016004402080a8802f002c0078011002d0066001800d0016003c32e8015002237e411e801301ea0104278801d116237f400d888f005238cc33a8019004623ac018401d89e2003c00580110026007200ac00d000600140058015001218e400880390412076403680410cd200ac377811d055a37a401240158016009c00084df001200e40ec80f700da00b47878015093e05ac0338a08804f) (ReplayFast.packedGroup 2 0x34001800f1f9a00340048007001600040078005041223ea002c011000a0004004850b0fad004600480030c71003e2a78007001a000402f4007801a00d4000c00b001a001400a800f013e0764008800100c6004c07c8017018e13c405f8bf9000d005e005800d0022003c10480151162379473b811d1f41)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1014 := (m.upC 19 1 [17, 3] (by decide))
  have Z1015 := (m.upC 19 1 [17, 51] (by decide))
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h44 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u36 := (R u44 (R u40 (R u34 Z1829 34) 40) 44)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3234,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,Z4769,Z777,Z777⟩,⟨Z1555,(R Z5664 u36 36),Z1555,Z1555⟩,(R u113 Z2506 113)⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3314,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4893,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1651,Z5810,Z1651,Z1651⟩,Z2759⟩,⟨⟨Z381,Z3606,Z381,Z381⟩,⟨Z1273,(R Z5271 u36 36),Z1273,Z1273⟩,Z2015,Z2870⟩,⟨⟨(R u76 Z594 76),Z3852,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 Z1435 84),Z5478,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44),Z3045⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3260,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z810 76),Z4799,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1572,Z5720,Z1572,Z1572⟩,(R u113 Z2550 113)⟩,⟨⟨Z288,Z3372,Z288,Z288⟩,⟨Z1116,Z5097,Z1116,Z1116⟩,⟨(R (R Z1786 u33 33) u36 36),Z5834,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2781⟩,⟨⟨(R u1 Z426 1),Z3644,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1321,Z5302,Z1321,Z1321⟩,(R u40 Z2038 40),(R u113 Z2927 113)⟩,⟨⟨(R u109 Z659 109),Z3889,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u85 Z1487 85),(R Z5532 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u109 Z2327 109),Z3082⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3277,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z920 84),Z4835,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1592,Z5752,Z1592,Z1592⟩,(R u113 Z2616 113)⟩,⟨⟨Z321,Z3418,Z321,Z321⟩,⟨(R u85 Z1169 85),(R Z5151 u36 36),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5868,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2811⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3730,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1353,Z5367,Z1353,Z1353⟩,(R u109 Z2121 109),(R u106 Z2978 106)⟩,⟨⟨Z714,Z4252,Z714,Z714⟩,⟨Z1512,Z5604,Z1512,Z1512⟩,(R u109 Z2411 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3297,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),(R Z4864 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1616,(R Z5776 u36 36),Z1616,Z1616⟩,(R u113 Z2713 113)⟩,⟨⟨Z343,Z3473,Z343,Z343⟩,⟨(R u84 Z1225 84),(R Z5225 u36 36),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u34 Z1943 34),Z5890,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2831⟩,⟨⟨(R Z535 u12 12),Z3818,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1384,Z5405,Z1384,Z1384⟩,Z2232,Z3022⟩,⟨⟨Z755,(R Z4584 u36 36),Z755,Z755⟩,⟨Z1531,Z5629,Z1531,Z1531⟩,(R (R Z2482 u104 104) u108 108),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3243,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z791,Z4775,Z791,Z791⟩,⟨Z1559,Z5695,Z1559,Z1559⟩,(R u113 Z2511 113)⟩,⟨⟨Z262,Z3318,Z262,Z262⟩,⟨Z1076,Z4897,Z1076,Z1076⟩,⟨Z1655,Z5814,Z1655,Z1655⟩,Z2768⟩,⟨⟨Z390,Z3611,Z390,Z390⟩,⟨(R Z1285 u81 81),(R Z5275 u36 36),(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2021,Z2881⟩,⟨⟨(R u76 Z603 76),Z3856,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,Z5487,Z1447,Z1447⟩,(R u109 Z2315 109),Z3049⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3264,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u76 Z815 76),Z4805,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1576,Z5727,Z1576,Z1576⟩,(R Z2574 u98 98)⟩,⟨⟨Z293,Z3378,Z293,Z293⟩,⟨Z1122,Z5107,Z1122,Z1122⟩,⟨(R Z1791 u33 33),Z5853,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2785⟩,⟨⟨(R u65 Z441 65),Z3651,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1326,Z5306,Z1326,Z1326⟩,(R u40 Z2045 40),(R u113 Z2934 113)⟩,⟨⟨Z682,Z4016,Z682,Z682⟩,⟨Z1496,(R Z5545 u36 36),Z1496,Z1496⟩,(R u109 Z2357 109),Z3091⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3281,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z962,Z4841,Z962,Z962⟩,⟨Z1596,(R Z5757 u36 36),Z1596,Z1596⟩,(R u84 Z2664 84)⟩,⟨⟨Z325,Z3425,Z325,Z325⟩,⟨Z1174,Z5191,Z1174,Z1174⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5874,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2816⟩,⟨⟨(R u76 Z496 76),Z3765,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1368,Z5371,Z1368,Z1368⟩,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R u106 Z2989 106)⟩,⟨⟨Z721,(R Z4516 u36 36),Z721,Z721⟩,⟨Z1516,(R Z5609 u36 36),Z1516,Z1516⟩,(R u109 Z2421 109),Z3160⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3301,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1015 84),Z4872,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1631,(R Z5780 u36 36),Z1631,Z1631⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z348,Z3531,Z348,Z348⟩,⟨Z1235,Z5242,Z1235,Z1235⟩,(R (R Z1972 u98 98) u104 104),Z2836⟩,⟨⟨(R u76 Z541 76),Z3823,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,(R Z2236 u108 108),Z3026⟩,⟨⟨Z759,Z4632,Z759,Z759⟩,⟨Z1537,Z5641,Z1537,Z1537⟩,(R (R Z2486 u104 104) u108 108),Z3205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3248,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z800 u12 12),Z4780,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1563,(R Z5708 u36 36),Z1563,Z1563⟩,(R u113 Z2516 113)⟩,⟨⟨Z271,Z3322,Z271,Z271⟩,⟨(R u85 Z1104 85),Z4901,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5825,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2773⟩,⟨⟨(R Z403 u104 104),Z3620,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1294,Z5283,Z1294,Z1294⟩,(R Z2025 u104 104),(R Z2891 u104 104)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3868,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,(R u109 Z2319 109),Z3053⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3268,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z819,Z4822,Z819,Z819⟩,⟨Z1580,Z5731,Z1580,Z1580⟩,(R u49 Z2589 49)⟩,⟨⟨Z297,Z3385,Z297,Z297⟩,⟨(R u85 Z1157 85),Z5123,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1800,Z5859,Z1800,Z1800⟩,Z2796⟩,⟨⟨(R u65 Z449 65),Z3691,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,Z5323,Z1333,Z1333⟩,(R u40 (R Z2052 u36 36) 40),(R Z2967 u42 42)⟩,⟨⟨Z694,Z4040,Z694,Z694⟩,⟨Z1504,Z5577,Z1504,Z1504⟩,(R u109 (R u106 Z2361 106) 109),(R Z3102 u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3285,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z971 84),Z4854,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1601,(R Z5762 u36 36),Z1601,Z1601⟩,(R u84 Z2672 84)⟩,⟨⟨Z331,Z3451,Z331,Z331⟩,⟨(R u20 Z1200 20),Z5209,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u109 Z1906 109),Z5879,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2820⟩,⟨⟨(R u106 Z504 106),Z3773,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1374,(R Z5376 u36 36),Z1374,Z1374⟩,Z2189,Z2999⟩,⟨⟨Z729,(R Z4553 u36 36),Z729,Z729⟩,⟨Z1520,Z5619,Z1520,Z1520⟩,Z2435,Z3176⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3305,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1019 84),Z4878,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1639,(R Z5785 u36 36),Z1639,Z1639⟩,Z2736⟩,⟨⟨Z352,Z3557,Z352,Z352⟩,⟨Z1248,(R Z5258 u36 36),Z1248,Z1248⟩,Z1977,Z2840⟩,⟨⟨Z550,Z3828,Z550,Z550⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,(R Z2240 u108 108),Z3032⟩,⟨⟨Z767,Z4752,Z767,Z767⟩,⟨Z1547,Z5645,Z1547,Z1547⟩,(R u49 Z2492 49),Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3256,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z805,Z4788,Z805,Z805⟩,⟨Z1568,(R Z5713 u36 36),Z1568,Z1568⟩,(R u49 Z2527 49)⟩,⟨⟨Z277,Z3326,Z277,Z277⟩,⟨(R u85 Z1109 85),Z5070,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),Z5830,(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,Z2777⟩,⟨⟨(R u1 Z408 1),Z3637,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,Z5288,Z1317,Z1317⟩,Z2029,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z651 109),Z3881,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u85 Z1482 85),Z5508,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u109 Z2323 109),(R u44 Z3066 44)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3273,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z823,Z4829,Z823,Z823⟩,⟨Z1588,Z5748,Z1588,Z1588⟩,(R u113 Z2612 113)⟩,⟨⟨Z302,Z3412,Z302,Z302⟩,⟨Z1165,Z5143,Z1165,Z1165⟩,⟨Z1813,Z5864,Z1813,Z1813⟩,Z2807⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3725,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1338,Z5346,Z1338,Z1338⟩,(R u40 (R Z2056 u36 36) 40),(R Z2971 u42 42)⟩,⟨⟨Z705,Z4193,Z705,Z705⟩,⟨Z1508,Z5593,Z1508,Z1508⟩,(R u109 Z2365 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z139,Z3293,Z139,Z139⟩,⟨(R u20 Z1006 20),(R Z4859 u36 36),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1605,(R Z5766 u36 36),Z1605,Z1605⟩,Z2681⟩,⟨⟨Z335,Z3469,Z335,Z335⟩,⟨(R u84 Z1215 84),Z5218,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1924,Z5886,Z1924,Z1924⟩,Z2827⟩,⟨⟨Z529,Z3813,Z529,Z529⟩,⟨Z1380,(R Z5381 u36 36),Z1380,Z1380⟩,Z2209,Z3006⟩,⟨⟨Z741,(R Z4568 u36 36),Z741,Z741⟩,⟨Z1526,Z5624,Z1526,Z1526⟩,(R u44 (R u40 Z2453 40) 44),Z3195⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3310,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1051 85),Z4882,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1645,Z5793,Z1645,Z1645⟩,Z2755⟩,⟨⟨(R u40 Z362 40),Z3598,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1260,Z5266,Z1260,Z1260⟩,Z1990,(R u40 Z2854 40)⟩,⟨⟨Z558,Z3845,Z558,Z558⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5470 u36 36),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u44 (R (R (R Z2264 u12 12) u36 36) u42 42) 44),Z3041⟩,⟨⟨Z773,(R Z4758 u36 36),Z773,Z773⟩,⟨Z1551,Z5650,Z1551,Z1551⟩,(R u49 Z2498 49),Z3218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,Z4771,Z780,Z780⟩,⟨Z1556,(R Z5667 u36 36),Z1556,Z1556⟩,(R u113 Z2507 113)⟩,⟨⟨Z247,Z3315,Z247,Z247⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4894,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1652,Z5811,Z1652,Z1652⟩,Z2760⟩,⟨⟨Z382,Z3608,Z382,Z382⟩,⟨Z1274,(R Z5272 u36 36),Z1274,Z1274⟩,Z2016,Z2871⟩,⟨⟨(R u76 Z596 76),Z3853,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5480,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u45 Z2312 45),Z3046⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3261,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4802,Z811,Z811⟩,⟨Z1573,Z5721,Z1573,Z1573⟩,(R u113 Z2553 113)⟩,⟨⟨Z289,Z3373,Z289,Z289⟩,⟨Z1118,Z5099,Z1118,Z1118⟩,⟨(R (R Z1787 u33 33) u36 36),Z5835,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2782⟩,⟨⟨(R u65 Z434 65),Z3645,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5303,Z1322,Z1322⟩,(R u40 Z2039 40),(R u113 Z2928 113)⟩,⟨⟨(R u109 Z660 109),Z3890,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1488 85),Z5537,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u109 Z2328 109),Z3083⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3278,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z921 84),Z4836,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1593,(R Z5753 u36 36),Z1593,Z1593⟩,(R u113 Z2617 113)⟩,⟨⟨Z322,Z3420,Z322,Z322⟩,⟨(R u85 Z1170 85),Z5161,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5870,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2812⟩,⟨⟨(R u76 Z486 76),Z3732,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1354,Z5368,Z1354,Z1354⟩,(R u106 Z2172 106),(R u106 Z2984 106)⟩,⟨⟨Z715,Z4272,Z715,Z715⟩,⟨Z1513,Z5605,Z1513,Z1513⟩,(R u109 Z2412 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3298,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1011 84),(R Z4865 u36 36),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1622,(R Z5777 u36 36),Z1622,Z1622⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z344,Z3475,Z344,Z344⟩,⟨(R u84 Z1226 84),Z5238,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1960,Z2833⟩,⟨⟨(R Z536 u12 12),Z3820,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1385,Z5408,Z1385,Z1385⟩,Z2233,Z3023⟩,⟨⟨Z756,(R Z4588 u36 36),Z756,Z756⟩,⟨Z1532,Z5638,Z1532,Z1532⟩,(R (R Z2483 u104 104) u108 108),Z3201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3244,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z793,Z4776,Z793,Z793⟩,⟨Z1560,Z5698,Z1560,Z1560⟩,(R u113 Z2512 113)⟩,⟨⟨Z268,Z3319,Z268,Z268⟩,⟨Z1096,Z4898,Z1096,Z1096⟩,⟨Z1656,Z5815,Z1656,Z1656⟩,Z2770⟩,⟨⟨Z393,Z3612,Z393,Z393⟩,⟨(R Z1286 u81 81),(R Z5276 u36 36),(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2022,(R Z2887 u104 104)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3857,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1448,Z5499,Z1448,Z1448⟩,(R u109 Z2316 109),Z3050⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3265,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z816 76),Z4809,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1577,Z5728,Z1577,Z1577⟩,Z2575⟩,⟨⟨Z294,Z3380,Z294,Z294⟩,⟨Z1128,Z5110,Z1128,Z1128⟩,⟨Z1796,Z5854,Z1796,Z1796⟩,Z2786⟩,⟨⟨(R u65 Z443 65),Z3688,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1327,Z5308,Z1327,Z1327⟩,(R u40 Z2046 40),(R u113 Z2937 113)⟩,⟨⟨Z683,Z4017,Z683,Z683⟩,⟨Z1500,(R Z5549 u36 36),Z1500,Z1500⟩,(R u109 Z2358 109),(R Z3099 u108 108)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3282,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z967 84),(R Z4849 u36 36),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1597,(R Z5758 u36 36),Z1597,Z1597⟩,(R u84 Z2667 84)⟩,⟨⟨Z326,Z3427,Z326,Z326⟩,⟨Z1175,Z5195,Z1175,Z1175⟩,⟨(R u45 Z1873 45),Z5875,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2817⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3767,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1370,Z5372,Z1370,Z1370⟩,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R u106 Z2991 106)⟩,⟨⟨Z722,Z4524,Z722,Z722⟩,⟨Z1517,(R Z5611 u36 36),Z1517,Z1517⟩,(R u109 Z2422 109),Z3169⟩⟩,⟨⟨⟨Z194,Z3302,Z194,Z194⟩,⟨(R u84 Z1016 84),Z4873,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1635,(R Z5781 u36 36),Z1635,Z1635⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z349,Z3533,Z349,Z349⟩,⟨Z1236,Z5243,Z1236,Z1236⟩,(R (R Z1973 u98 98) u104 104),Z2837⟩,⟨⟨(R u76 Z544 76),Z3824,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1389,Z5456,Z1389,Z1389⟩,(R Z2237 u108 108),Z3029⟩,⟨⟨Z760,Z4640,Z760,Z760⟩,⟨Z1539,Z5642,Z1539,Z1539⟩,(R (R Z2487 u104 104) u108 108),Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3250,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z802 u12 12),Z4781,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1565,(R Z5709 u36 36),Z1565,Z1565⟩,(R u113 Z2518 113)⟩,⟨⟨Z272,Z3323,Z272,Z272⟩,⟨(R u85 Z1105 85),Z4902,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5827,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2774⟩,⟨⟨(R Z404 u104 104),Z3632,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1295,Z5284,Z1295,Z1295⟩,(R Z2026 u104 104),(R Z2892 u104 104)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3874,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1477,Z5505,Z1477,Z1477⟩,(R u109 Z2320 109),(R u44 Z3055 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3269,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z820 76),Z4824,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1581,Z5743,Z1581,Z1581⟩,(R u113 Z2602 113)⟩,⟨⟨Z298,Z3386,Z298,Z298⟩,⟨(R u85 Z1158 85),Z5124,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,Z2797⟩,⟨⟨Z455,Z3692,Z455,Z455⟩,⟨Z1335,Z5329,Z1335,Z1335⟩,(R u40 (R Z2053 u36 36) 40),Z2968⟩,⟨⟨Z695,Z4148,Z695,Z695⟩,⟨Z1505,Z5578,Z1505,Z1505⟩,(R u109 (R u106 Z2362 106) 109),(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3286,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u81 81),Z4855,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1602,(R Z5763 u36 36),Z1602,Z1602⟩,(R u84 Z2673 84)⟩,⟨⟨Z332,Z3455,Z332,Z332⟩,⟨(R u84 Z1209 84),Z5211,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u109 Z1911 109),Z5880,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2821⟩,⟨⟨(R u106 Z505 106),Z3774,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1377,(R Z5377 u36 36),Z1377,Z1377⟩,(R u44 Z2197 44),Z3002⟩,⟨⟨Z730,(R Z4556 u36 36),Z730,Z730⟩,⟨Z1521,Z5620,Z1521,Z1521⟩,(R u44 (R u40 Z2440 40) 44),Z3182⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3307,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1020 84),Z4879,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1641,(R Z5786 u36 36),Z1641,Z1641⟩,Z2745⟩,⟨⟨Z353,Z3559,Z353,Z353⟩,⟨Z1256,Z5260,Z1256,Z1256⟩,(R u40 Z1983 40),Z2842⟩,⟨⟨Z551,Z3830,Z551,Z551⟩,⟨Z1393,(R Z5464 u36 36),Z1393,Z1393⟩,Z2241,Z3035⟩,⟨⟨Z768,Z4753,Z768,Z768⟩,⟨Z1548,Z5646,Z1548,Z1548⟩,(R u49 Z2494 49),Z3210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3257,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z807,(R Z4789 u36 36),Z807,Z807⟩,⟨Z1569,(R Z5714 u36 36),Z1569,Z1569⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z284,Z3327,Z284,Z284⟩,⟨(R u85 Z1110 85),Z5077,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z5831,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,Z2778⟩,⟨⟨(R u1 Z414 1),Z3639,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1318,Z5289,Z1318,Z1318⟩,(R u40 Z2032 40),(R u49 Z2908 49)⟩,⟨⟨(R u109 Z653 109),Z3882,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u85 Z1484 85),Z5515,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u109 Z2324 109),(R u44 Z3068 44)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z827,Z4830,Z827,Z827⟩,⟨Z1589,Z5749,Z1589,Z1589⟩,(R u113 Z2613 113)⟩,⟨⟨Z308,Z3413,Z308,Z308⟩,⟨(R u85 Z1166 85),Z5144,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,Z2808⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3726,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1339,(R Z5363 u36 36),Z1339,Z1339⟩,(R u109 (R u106 Z2110 106) 109),(R Z2972 u42 42)⟩,⟨⟨Z708,(R Z4216 u36 36),Z708,Z708⟩,⟨Z1509,Z5594,Z1509,Z1509⟩,(R u45 Z2397 45),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3294,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1007 84),(R Z4860 u36 36),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1606,(R Z5767 u36 36),Z1606,Z1606⟩,(R u49 Z2682 49)⟩,⟨⟨Z336,Z3470,Z336,Z336⟩,⟨(R u84 Z1219 84),Z5219,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5887,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,Z2828⟩,⟨⟨Z531,Z3814,Z531,Z531⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,Z2229,Z3009⟩,⟨⟨Z746,(R Z4572 u36 36),Z746,Z746⟩,⟨Z1527,Z5626,Z1527,Z1527⟩,(R u44 Z2454 44),Z3196⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3311,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1058 85),Z4889,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1646,Z5803,Z1646,Z1646⟩,Z2756⟩,⟨⟨(R u40 Z363 40),Z3599,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1261,Z5267,Z1261,Z1261⟩,Z1995,Z2862⟩,⟨⟨Z564,Z3847,Z564,Z564⟩,⟨(R u84 Z1429 84),(R Z5471 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u44 (R (R Z2265 u12 12) u42 42) 44),Z3042⟩,⟨⟨Z774,Z4759,Z774,Z774⟩,⟨Z1552,Z5651,Z1552,Z1552⟩,(R u49 Z2499 49),Z3220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3238,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,Z4773,Z781,Z781⟩,⟨Z1557,Z5676,Z1557,Z1557⟩,(R u113 Z2508 113)⟩,⟨⟨Z259,Z3316,Z259,Z259⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4895,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1653,Z5812,Z1653,Z1653⟩,Z2763⟩,⟨⟨Z384,Z3609,Z384,Z384⟩,⟨(R Z1282 u81 81),(R Z5273 u36 36),(R Z1282 u81 81),(R Z1282 u81 81)⟩,Z2019,Z2875⟩,⟨⟨(R u76 Z597 76),Z3854,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1438 84),Z5483,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2313 109),Z3047⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3262,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z812,(R Z4803 u36 36),Z812,Z812⟩,⟨Z1574,Z5722,Z1574,Z1574⟩,(R u113 Z2555 113)⟩,⟨⟨Z291,Z3375,Z291,Z291⟩,⟨Z1119,Z5101,Z1119,Z1119⟩,⟨(R (R Z1788 u33 33) u36 36),Z5836,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2783⟩,⟨⟨(R u65 Z437 65),Z3647,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,Z5304,Z1323,Z1323⟩,(R u40 Z2040 40),(R u113 Z2930 113)⟩,⟨⟨Z665,Z3984,Z665,Z665⟩,⟨(R u85 Z1490 85),(R Z5542 u36 36),(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u45 Z2339 45),Z3085⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3279,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z924 84),Z4837,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1594,(R Z5755 u36 36),Z1594,Z1594⟩,(R u84 Z2661 84)⟩,⟨⟨Z323,Z3422,Z323,Z323⟩,⟨(R u85 Z1171 85),Z5168,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5871,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2813⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3733,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1357,Z5369,Z1357,Z1357⟩,(R u106 Z2181 106),(R u106 Z2986 106)⟩,⟨⟨Z718,(R Z4332 u36 36),Z718,Z718⟩,⟨Z1514,Z5607,Z1514,Z1514⟩,(R u109 Z2419 109),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3299,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1012 84),Z4868,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1629,(R Z5778 u36 36),Z1629,Z1629⟩,(R u113 Z2718 113)⟩,⟨⟨Z346,Z3498,Z346,Z346⟩,⟨(R u84 Z1227 84),Z5239,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z1970,Z2834⟩,⟨⟨(R Z537 u12 12),Z3821,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1386,Z5437,Z1386,Z1386⟩,Z2234,Z3024⟩,⟨⟨Z757,Z4589,Z757,Z757⟩,⟨Z1535,Z5639,Z1535,Z1535⟩,(R Z2484 u108 108),Z3202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3245,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z798 u12 12),Z4778,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1561,Z5699,Z1561,Z1561⟩,(R u113 Z2513 113)⟩,⟨⟨Z269,Z3320,Z269,Z269⟩,⟨(R Z1100 u21 21),Z4899,(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z1657,Z5816,Z1657,Z1657⟩,Z2771⟩,⟨⟨(R Z401 u104 104),Z3613,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1287 u81 81),Z5281,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2023,(R Z2889 u104 104)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3861,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1474,Z5500,Z1474,Z1474⟩,(R u109 Z2317 109),Z3051⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3266,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z817,Z4812,Z817,Z817⟩,⟨Z1578,Z5729,Z1578,Z1578⟩,(R u49 Z2586 49)⟩,⟨⟨Z295,Z3382,Z295,Z295⟩,⟨Z1129,Z5113,Z1129,Z1129⟩,⟨Z1797,Z5855,Z1797,Z1797⟩,Z2787⟩,⟨⟨(R u65 Z446 65),Z3689,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5311,Z1330,Z1330⟩,(R u40 Z2050 40),Z2946⟩,⟨⟨Z685,Z4020,Z685,Z685⟩,⟨Z1501,Z5561,Z1501,Z1501⟩,(R u109 Z2359 109),Z3100⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3283,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),Z4850,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1598,(R Z5759 u36 36),Z1598,Z1598⟩,(R u84 Z2669 84)⟩,⟨⟨Z329,Z3428,Z329,Z329⟩,⟨Z1180,Z5197,Z1180,Z1180⟩,⟨(R u109 Z1899 109),Z5876,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2818⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3769,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1371,(R Z5373 u36 36),Z1371,Z1371⟩,(R u106 (R Z2187 u98 98) 106),(R u106 Z2992 106)⟩,⟨⟨Z723,Z4536,Z723,Z723⟩,⟨Z1518,(R Z5612 u36 36),Z1518,Z1518⟩,(R u109 Z2423 109),Z3171⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3303,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1017 84),Z4874,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1636,(R Z5782 u36 36),Z1636,Z1636⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z350,Z3553,Z350,Z350⟩,⟨Z1238,Z5244,Z1238,Z1238⟩,(R Z1974 u104 104),Z2838⟩,⟨⟨(R u76 Z545 76),Z3825,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1390,Z5459,Z1390,Z1390⟩,(R Z2238 u108 108),Z3030⟩,⟨⟨Z761,Z4648,Z761,Z761⟩,⟨Z1541,Z5643,Z1541,Z1541⟩,(R u49 Z2490 49),Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z803 u12 12),Z4782,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1566,(R Z5711 u36 36),Z1566,Z1566⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨Z273,Z3324,Z273,Z273⟩,⟨(R u85 Z1106 85),Z5058,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42),Z5828,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u42 42)⟩,Z2775⟩,⟨⟨(R Z405 u104 104),Z3633,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1298,Z5286,Z1298,Z1298⟩,(R Z2027 u104 104),Z2893⟩,⟨⟨(R u45 Z622 45),Z3875,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u85 Z1478 85),Z5506,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u109 Z2321 109),(R u44 Z3058 44)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z821 76),Z4825,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1584,Z5744,Z1584,Z1584⟩,(R u113 Z2603 113)⟩,⟨⟨Z299,Z3388,Z299,Z299⟩,⟨(R u85 Z1159 85),(R Z5138 u36 36),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1809,Z5861,Z1809,Z1809⟩,Z2803⟩,⟨⟨Z459,Z3694,Z459,Z459⟩,⟨Z1336,(R Z5330 u36 36),Z1336,Z1336⟩,(R u40 Z2054 40),(R Z2969 u42 42)⟩,⟨⟨Z702,(R Z4152 u36 36),Z702,Z702⟩,⟨Z1506,Z5579,Z1506,Z1506⟩,(R u109 Z2363 109),(R Z3104 u108 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3288,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1000 20),Z4857,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1603,(R Z5764 u36 36),Z1603,Z1603⟩,(R u84 Z2674 84)⟩,⟨⟨Z333,Z3456,Z333,Z333⟩,⟨(R u84 Z1213 84),(R Z5212 u36 36),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u109 Z1912 109),Z5881,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2822⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨Z1378,(R Z5378 u36 36),Z1378,Z1378⟩,(R u44 Z2198 44),Z3003⟩,⟨⟨Z732,(R Z4557 u36 36),Z732,Z732⟩,⟨Z1522,Z5621,Z1522,Z1522⟩,(R u44 (R u40 Z2446 40) 44),Z3189⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3308,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z1021 84),Z4880,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1642,(R Z5787 u36 36),Z1642,Z1642⟩,Z2748⟩,⟨⟨Z355,Z3560,Z355,Z355⟩,⟨Z1257,Z5263,Z1257,Z1257⟩,(R u40 Z1984 40),(R u40 Z2843 40)⟩,⟨⟨Z555,Z3842,Z555,Z555⟩,⟨(R u84 Z1422 84),(R Z5465 u36 36),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u44 Z2248 44),Z3037⟩,⟨⟨Z771,Z4754,Z771,Z771⟩,⟨Z1549,Z5648,Z1549,Z1549⟩,(R u49 Z2495 49),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3258,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z808 76),Z4790,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1570,(R Z5715 u36 36),Z1570,Z1570⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z285,Z3328,Z285,Z285⟩,⟨(R u85 Z1111 85),Z5094,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5832,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,Z2779⟩,⟨⟨(R u1 Z420 1),Z3641,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1319,Z5290,Z1319,Z1319⟩,(R u40 Z2033 40),(R u113 Z2921 113)⟩,⟨⟨(R u109 Z654 109),Z3887,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1485,Z5521,Z1485,Z1485⟩,(R u109 Z2325 109),Z3079⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3275,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4832,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,Z5750,Z1590,Z1590⟩,(R u113 Z2614 113)⟩,⟨⟨Z309,Z3415,Z309,Z309⟩,⟨(R u85 Z1167 85),(R Z5148 u36 36),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1815,Z5866,Z1815,Z1815⟩,Z2809⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3727,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1340,Z5364,Z1340,Z1340⟩,(R u109 (R u106 Z2115 106) 109),Z2973⟩,⟨⟨Z709,Z4224,Z709,Z709⟩,⟨Z1510,Z5602,Z1510,Z1510⟩,(R u109 Z2409 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3295,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1008 84),(R Z4862 u36 36),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1609,(R Z5774 u36 36),Z1609,Z1609⟩,(R u113 Z2708 113)⟩,⟨⟨Z340,Z3471,Z340,Z340⟩,⟨(R u84 Z1220 84),Z5220,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u40 (R u34 Z1937 34) 40),Z5888,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,Z2829⟩,⟨⟨(R Z533 u12 12),Z3816,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1382,Z5385,Z1382,Z1382⟩,Z2230,Z3020⟩,⟨⟨Z751,(R Z4576 u36 36),Z751,Z751⟩,⟨Z1528,Z5627,Z1528,Z1528⟩,(R u40 Z2455 40),Z3197⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3312,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1064 85),Z4890,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1647,Z5804,Z1647,Z1647⟩,Z2757⟩,⟨⟨(R u40 Z368 40),Z3601,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1262,(R Z5268 u36 36),Z1262,Z1262⟩,Z1996,Z2867⟩,⟨⟨(R u76 Z592 76),Z3849,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1431 84),(R Z5472 u36 36),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44),Z3043⟩,⟨⟨Z775,Z4760,Z775,Z775⟩,⟨Z1553,(R Z5653 u36 36),Z1553,Z1553⟩,(R u49 Z2503 49),Z3229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3242,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,(R Z4774 u36 36),Z785,Z785⟩,⟨Z1558,Z5682,Z1558,Z1558⟩,(R u113 Z2509 113)⟩,⟨⟨Z261,Z3317,Z261,Z261⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4896,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1654,Z5813,Z1654,Z1654⟩,Z2764⟩,⟨⟨Z387,Z3610,Z387,Z387⟩,⟨(R Z1283 u81 81),(R Z5274 u36 36),(R Z1283 u81 81),(R Z1283 u81 81)⟩,Z2020,Z2877⟩,⟨⟨(R u76 Z602 76),Z3855,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5484,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u109 Z2314 109),Z3048⟩⟩,⟨⟨⟨Z35,Z3263,Z35,Z35⟩,⟨(R u76 Z814 76),Z4804,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1575,Z5724,Z1575,Z1575⟩,(R u113 Z2557 113)⟩,⟨⟨Z292,Z3376,Z292,Z292⟩,⟨Z1121,Z5102,Z1121,Z1121⟩,⟨(R (R Z1789 u33 33) u36 36),Z5837,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2784⟩,⟨⟨(R u65 Z440 65),Z3649,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1324,Z5305,Z1324,Z1324⟩,(R u40 Z2044 40),(R u113 Z2933 113)⟩,⟨⟨Z671,Z4008,Z671,Z671⟩,⟨(R u85 Z1491 85),(R Z5543 u36 36),(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R u109 (R u106 Z2356 106) 109),Z3089⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3280,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z934 u81 81),Z4840,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1595,(R Z5756 u36 36),Z1595,Z1595⟩,(R u84 Z2663 84)⟩,⟨⟨Z324,Z3424,Z324,Z324⟩,⟨Z1173,Z5183,Z1173,Z1173⟩,⟨(R (R Z1869 u104 104) u108 108),Z5873,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2815⟩,⟨⟨(R u106 Z495 106),Z3756,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1360,Z5370,Z1360,Z1360⟩,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R u106 Z2988 106)⟩,⟨⟨Z720,Z4340,Z720,Z720⟩,⟨Z1515,(R Z5608 u36 36),Z1515,Z1515⟩,(R u109 Z2420 109),Z3158⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3300,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1014 84),Z4871,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1630,(R Z5779 u36 36),Z1630,Z1630⟩,(R u113 Z2719 113)⟩,⟨⟨Z347,Z3510,Z347,Z347⟩,⟨Z1232,Z5241,Z1232,Z1232⟩,(R (R Z1971 u98 98) u104 104),Z2835⟩,⟨⟨Z538,Z3822,Z538,Z538⟩,⟨Z1387,(R Z5444 u36 36),Z1387,Z1387⟩,Z2235,Z3025⟩,⟨⟨Z758,Z4605,Z758,Z758⟩,⟨Z1536,Z5640,Z1536,Z1536⟩,(R Z2485 u104 104),Z3203⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3246,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z799 u12 12),Z4779,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1562,Z5701,Z1562,Z1562⟩,(R u113 Z2515 113)⟩,⟨⟨Z270,Z3321,Z270,Z270⟩,⟨(R Z1101 u21 21),Z4900,(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5823,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2772⟩,⟨⟨(R Z402 u104 104),Z3614,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1288,Z5282,Z1288,Z1288⟩,(R Z2024 u104 104),(R Z2890 u104 104)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3866,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u85 Z1475 85),Z5502,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u109 Z2318 109),Z3052⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3267,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z818,Z4821,Z818,Z818⟩,⟨Z1579,Z5730,Z1579,Z1579⟩,(R u49 Z2587 49)⟩,⟨⟨Z296,Z3384,Z296,Z296⟩,⟨Z1149,Z5121,Z1149,Z1149⟩,⟨Z1798,Z5856,Z1798,Z1798⟩,Z2795⟩,⟨⟨(R u65 Z447 65),Z3690,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1331,Z5318,Z1331,Z1331⟩,(R u40 (R Z2051 u36 36) 40),Z2959⟩,⟨⟨Z688,Z4032,Z688,Z688⟩,⟨Z1502,Z5563,Z1502,Z1502⟩,(R u109 (R u106 Z2360 106) 109),(R Z3101 u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3284,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4851,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1600,(R Z5760 u36 36),Z1600,Z1600⟩,(R u84 Z2670 84)⟩,⟨⟨Z330,Z3430,Z330,Z330⟩,⟨(R u20 Z1193 20),Z5203,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u109 Z1905 109),Z5877,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2819⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3771,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1373,(R Z5374 u36 36),Z1373,Z1373⟩,(R (R u106 (R Z2188 u98 98) 106) u108 108),Z2994⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1519,(R Z5616 u36 36),Z1519,Z1519⟩,(R u109 Z2424 109),Z3173⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3304,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1018 84),Z4875,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1638,(R Z5783 u36 36),Z1638,Z1638⟩,Z2734⟩,⟨⟨Z351,Z3555,Z351,Z351⟩,⟨Z1239,Z5253,Z1239,Z1239⟩,(R (R Z1976 u98 98) u104 104),Z2839⟩,⟨⟨(R u76 Z548 76),Z3826,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1391,Z5462,Z1391,Z1391⟩,(R Z2239 u108 108),Z3031⟩,⟨⟨Z764,Z4729,Z764,Z764⟩,⟨Z1542,Z5644,Z1542,Z1542⟩,(R u49 Z2491 49),Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3255,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z804 76),Z4783,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1567,(R Z5712 u36 36),Z1567,Z1567⟩,Z2522⟩,⟨⟨Z276,Z3325,Z276,Z276⟩,⟨(R u85 Z1108 85),Z5068,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u42 42),Z5829,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u42 42)⟩,Z2776⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨Z1307,Z5287,Z1307,Z1307⟩,(R Z2028 u104 104),(R u49 Z2895 49)⟩,⟨⟨(R u109 Z648 109),Z3880,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u85 Z1481 85),Z5507,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u109 Z2322 109),(R u44 Z3064 44)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3271,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z822 76),Z4826,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1586,Z5746,Z1586,Z1586⟩,(R u113 Z2604 113)⟩,⟨⟨Z300,Z3390,Z300,Z300⟩,⟨Z1164,Z5140,Z1164,Z1164⟩,⟨Z1812,Z5863,Z1812,Z1812⟩,Z2804⟩,⟨⟨(R Z480 u12 12),Z3696,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1337,(R Z5342 u36 36),Z1337,Z1337⟩,(R u40 (R Z2055 u36 36) 40),(R Z2970 u42 42)⟩,⟨⟨Z703,Z4157,Z703,Z703⟩,⟨Z1507,Z5592,Z1507,Z1507⟩,(R u109 Z2364 109),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3290,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1004 20),Z4858,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1604,(R Z5765 u36 36),Z1604,Z1604⟩,Z2675⟩,⟨⟨Z334,Z3467,Z334,Z334⟩,⟨(R u84 Z1214 84),Z5214,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1920,Z5883,Z1920,Z1920⟩,Z2823⟩,⟨⟨Z525,Z3811,Z525,Z525⟩,⟨Z1379,(R Z5380 u36 36),Z1379,Z1379⟩,(R u44 Z2199 44),Z3005⟩,⟨⟨Z738,(R Z4560 u36 36),Z738,Z738⟩,⟨Z1525,Z5622,Z1525,Z1525⟩,(R u44 (R u40 Z2452 40) 44),Z3193⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3309,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1022 84),Z4881,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1644,Z5792,Z1644,Z1644⟩,Z2749⟩,⟨⟨(R u40 Z357 40),Z3561,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1259,Z5264,Z1259,Z1259⟩,(R u40 Z1987 40),(R u40 Z2848 40)⟩,⟨⟨Z557,Z3843,Z557,Z557⟩,⟨(R u84 Z1425 84),(R Z5468 u36 36),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u44 (R (R Z2263 u36 36) u42 42) 44),Z3038⟩,⟨⟨Z772,Z4757,Z772,Z772⟩,⟨Z1550,Z5649,Z1550,Z1550⟩,(R u49 Z2496 49),Z3216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3259,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z809 76),Z4795,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1571,(R Z5716 u36 36),Z1571,Z1571⟩,(R u113 Z2549 113)⟩,⟨⟨Z286,Z3337,Z286,Z286⟩,⟨(R u85 Z1112 85),Z5096,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,Z2780⟩,⟨⟨(R u1 Z423 1),Z3642,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1320,Z5298,Z1320,Z1320⟩,(R u40 Z2034 40),(R u113 Z2924 113)⟩,⟨⟨(R u109 Z657 109),Z3888,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1486,Z5527,Z1486,Z1486⟩,(R u109 Z2326 109),Z3080⟩⟩,⟨⟨⟨Z88,Z3276,Z88,Z88⟩,⟨(R u20 Z894 20),Z4833,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1591,Z5751,Z1591,Z1591⟩,(R u113 Z2615 113)⟩,⟨⟨Z320,Z3417,Z320,Z320⟩,⟨(R u85 Z1168 85),(R Z5149 u36 36),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1817,Z5867,Z1817,Z1817⟩,Z2810⟩,⟨⟨(R Z484 u42 42),Z3729,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1341,Z5365,Z1341,Z1341⟩,(R u109 (R u106 Z2116 106) 109),(R u106 Z2975 106)⟩,⟨⟨Z711,Z4236,Z711,Z711⟩,⟨Z1511,Z5603,Z1511,Z1511⟩,(R u109 Z2410 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3296,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1009 84),(R Z4863 u36 36),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1610,(R Z5775 u36 36),Z1610,Z1610⟩,(R u113 Z2712 113)⟩,⟨⟨Z341,Z3472,Z341,Z341⟩,⟨(R u84 Z1221 84),Z5221,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u40 Z1940 40),Z5889,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2830⟩,⟨⟨(R Z534 u12 12),Z3817,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1383,Z5386,Z1383,Z1383⟩,Z2231,Z3021⟩,⟨⟨Z753,(R Z4580 u36 36),Z753,Z753⟩,⟨Z1530,Z5628,Z1530,Z1530⟩,Z2477,Z3198⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3313,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4891,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1648,Z5807,Z1648,Z1648⟩,Z2758⟩,⟨⟨Z380,Z3604,Z380,Z380⟩,⟨Z1267,(R Z5269 u36 36),Z1267,Z1267⟩,Z2003,Z2868⟩,⟨⟨(R u76 Z593 76),Z3850,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5477,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u44 (R (R Z2267 u12 12) u36 36) 44),Z3044⟩,⟨⟨Z776,Z4767,Z776,Z776⟩,⟨Z1554,Z5658,Z1554,Z1554⟩,(R u49 (R Z2505 u33 33) 49),Z3233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529628 ok529628)
