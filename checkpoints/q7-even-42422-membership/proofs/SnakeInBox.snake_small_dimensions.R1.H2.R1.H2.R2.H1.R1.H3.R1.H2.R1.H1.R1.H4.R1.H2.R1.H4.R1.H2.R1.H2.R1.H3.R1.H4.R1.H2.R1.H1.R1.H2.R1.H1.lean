import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s529656 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654621708470) (lf 57349) (lf 57349)) (node (lf 121508719730837) (lf 3252619) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126003273486450842) (lf 9298023798844391161900) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 12470512451469747699730)) (node (node (lf 909811796654784651) (lf 17114587327) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 123708011454621) (lf 1080973872671359048) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638307647519) (lf 8264961099116549947444) (lf 34638307647519) (lf 34638307647519)) (lf 14832738461)) (node (node (lf 18143082831881) (lf 3383707) (lf 18143082831881) (lf 18143082831881)) (node (lf 130304812884133) (lf 9371810759746200797200) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646725) (lf 7527172407557188288576) (lf 1646725) (lf 1646725)) (lf 2007269)) (node (node (lf 14429642899) (lf 3326269) (lf 14429642899) (lf 14429642899)) (node (lf 134702322573461) (lf 6715398556030482104350) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322848423588720623630) (lf 9150666047623862812768) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139653681889454))) (node (node (node (lf 1335435) (lf 17114833147) (lf 1335435) (lf 1335435)) (node (lf 86441664369572614550765582) (lf 783715955024183312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95507501207548606221221916) (lf 9371954890327439704108) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14430134471)) (node (node (lf 95117487743115) (lf 70926889394241) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282355879) (lf 7600761199080276983824) (lf 12282355879) (lf 12282355879)) (node (lf 106115691307167) (lf 8855446060660679245876) (lf 106115691307167) (lf 106115691307167)) (lf 17114587295)) (node (node (lf 114910844559501) (lf 3227925) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819226767) (lf 9298167898639304491024) (lf 12819226767) (lf 12819226767)) (node (lf 113812943986823) (lf 8855401031261475225664) (lf 113812943986823) (lf 113812943986823)) (lf 1941739)) (node (node (lf 10805764233) (lf 3342663) (lf 10805764233) (lf 10805764233)) (node (lf 11437260579666835947558) (lf 9298023791147809767454) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 53331750412365) (lf 1622086) (lf 53331750412365) (lf 53331750412365)) (lf 17248952497))) (node (node (node (lf 1543626759) (lf 141304224768189) (lf 1543626759) (lf 1543626759)) (node (lf 7010483411371519295630) (lf 837764099630121004) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557138589) (lf 7527136368864564609070) (lf 106115557138589) (lf 106115557138589)) (lf 189124053827656)) (node (node (lf 43432789811215) (lf 141304224751809) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450151) (lf 7527046280379342618640) (lf 1450151) (lf 1450151)) (node (lf 35738356260897) (lf 8265069186607118663734) (lf 35738356260897) (lf 35738356260897)) (lf 141302345375905)) (node (node (lf 10403111059) (lf 3359007) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9297933718055750565916) (lf 1466419) (lf 1466419)) (node (lf 5302231115) (lf 8855365006862502707272) (lf 5302231115) (lf 5302231115)) (lf 110016824868412175078228012)) (node (node (lf 10537361555) (lf 3293529) (lf 10537361555) (lf 10537361555)) (node (lf 7010591510958326464662) (lf 9298167906335885885470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53331750363153) (lf 68727597867123))) (node (node (node (lf 13490004103) (lf 9445872510601273245884) (lf 13490004103) (lf 13490004103)) (node (lf 87046201075363972919820304) (lf 918834390481076278) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 8855364992568851546158) (lf 35738356244535) (lf 35738356244535)) (lf 2056403)) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 7181131823) (lf 7527082309176361648144) (lf 7181131823) (lf 7181131823)) (node (lf 106115557105825) (lf 9150449853951027707962) (lf 106115557105825) (lf 106115557105825)) (lf 13060808272824844976194)) (node (node (lf 12147925139) (lf 3260715) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 9371810766343270563868) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007367613317292)) (node (node (lf 85835946946058649289785356) (lf 3244397) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228358203) (lf 7600878308063751618604) (lf 4228358203) (lf 4228358203)) (lf 132506252353743) (lf 16712114405)))) (node (node (node (node (lf 90119) (lf 2039929) (lf 90119) (lf 90119)) (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 7600977387255553949740) (lf 35738222026797) (lf 35738222026797)) (lf 14430134419)) (node (node (lf 24740957921293) (lf 70927023841377) (lf 24740957921293) (lf 24740957921293)) (node (lf 8265006124671624773776) (lf 1144026466477916236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96111964126363120197550110) (lf 7896044232040197341236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8523620447)) (node (node (lf 82209907429036952849055752) (lf 3260685) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1062952877965025444) (lf 7896125277042280857616) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 125358017413252) (lf 9298059838636526469184) (lf 125358017413252) (lf 125358017413252)) (lf 1612345848116068390)) (node (node (lf 12282159239) (lf 3277119) (lf 12282159239) (lf 12282159239)) (node (lf 134702859460773) (lf 7600842271570151194654) (lf 134702859460773) (lf 134702859460773)) (node (lf 14966989007) (lf 9372063005305799114848) (lf 14966989007) (lf 14966989007)) (lf 62129722499121))) (node (node (node (lf 872488965) (lf 17114816699) (lf 872488965) (lf 872488965)) (node (lf 88521357582479) (lf 819734301515366416) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899516968988) (lf 8264952088618760306734) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 14967038103)) (node (node (lf 95118293082253) (lf 70926084087873) (lf 95118293082253) (lf 95118293082253)) (node (lf 466983) (lf 7379409277394614468624) (lf 466983) (lf 466983)) (node (lf 140200551866551) (lf 7896044233139708969014) (lf 140200551866551) (lf 140200551866551)) (lf 6510321745)) (node (node (lf 7674638247921714299016) (lf 3162391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7583703057) (lf 9372026932528314974224) (lf 7583703057) (lf 7583703057)) (node (lf 963883583378350214) (lf 9298167925027583557696) (lf 963883583378350214) (lf 963883583378350214)) (lf 1925323)) (node (node (lf 828750302433935496) (lf 3490127) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639155) (lf 9150485867354883948574) (lf 12416639155) (lf 12416639155)) (node (lf 62127843434569) (lf 2097280) (lf 62127843434569) (lf 62127843434569)) (lf 9445818463007429755056))) (node (node (node (lf 13355786375) (lf 141304224719037) (lf 13355786375) (lf 13355786375)) (node (lf 8191210140627843072142) (lf 837765199141748782) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472861) (lf 9150449847353957941294) (lf 139101174472861) (lf 139101174472861)) (lf 778267)) (node (node (lf 81604190059559036492267526) (lf 141303956250849) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450149) (lf 8855211853688846254096) (lf 1450149) (lf 1450149)) (node (lf 96716463925156082222497824) (lf 8855401025763917086774) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 9445746397716005126304)) (node (node (lf 14161436819) (lf 3211553) (lf 14161436819) (lf 14161436819)) (node (lf 11289920815357227335731) (lf 9371729701549977747484) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 15772278987) (lf 9298122893429356281928) (lf 15772278987) (lf 15772278987)) (lf 132507057823949)) (node (node (lf 10671579275) (lf 3375457) (lf 10671579275) (lf 10671579275)) (node (lf 12416639157) (lf 6862972516317008347180) (lf 12416639157) (lf 12416639157)) (lf 101553310987325458780586000) (lf 112434676557187077582389300))) (node (node (node (lf 1187977) (lf 14093889002893577273406) (lf 1187977) (lf 1187977)) (node (lf 88521357631633) (lf 1080963973643788342) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356211759) (lf 9150593962542034059310) (lf 35738356211759) (lf 35738356211759)) (lf 2056347)) (node (node (lf 96217938911367) (lf 3285391) (lf 96217938911367) (lf 96217938911367)) (node (lf 1342130966965354506) (lf 8264961079325340647440) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 7121298999747529801888) (lf 8265042167208377647162) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1990891)) (node (node (lf 12147990677) (lf 3195187) (lf 12147990677) (lf 12147990677)) (node (lf 64324987412517) (lf 9371873816738053865500) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510062301325) (lf 9372062994310682837068) (lf 121510062301325) (lf 121510062301325)) (lf 17114734799)) (node (node (lf 88521223397517) (lf 3285391) (lf 88521223397517) (lf 88521223397517)) (node (lf 3959840795) (lf 8264979109117012951084) (lf 3959840795) (lf 3959840795)) (lf 132505178579145) (lf 9298276040563618513076)))) (node (node (node (node (lf 1106053) (lf 17249018101) (lf 1106053) (lf 1106053)) (node (lf 34636831121431) (lf 3383707) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064438813) (lf 9298077842039919706156) (lf 33539064438813) (lf 33539064438813)) (lf 1810581)) (node (node (lf 42334217805837) (lf 70927023808577) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020201989) (lf 1080987066810892384) (lf 3020201989) (lf 3020201989)) (node (lf 96114251527134608588390430) (lf 9297996781644673400884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101321423)) (node (node (lf 114908697059469) (lf 3211535) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707709976289488437388) (lf 9371864802941729341456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 56630687948871) (lf 8855355995265201438784) (lf 56630687948871) (lf 56630687948871)) (lf 16712016101)) (node (node (lf 118208171532435) (lf 3506497) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7084360459103108497438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13893197967) (lf 1146892) (lf 13893197967) (lf 13893197967)) (lf 13577380161131920359472))) (node (node (node (lf 9463472261) (lf 2072701) (lf 9463472261) (lf 9463472261)) (node (lf 122608365609119) (lf 1008895936393117712) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 8264961095818015064110) (lf 139101174472891) (lf 139101174472891)) (lf 8120967255)) (node (node (lf 7526974222789667537028) (lf 141304359002361) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 466993) (lf 8855148803294062952464) (lf 466993) (lf 466993)) (node (lf 105015642808479) (lf 8265006136212335362102) (lf 105015642808479) (lf 105015642808479)) (lf 70925010214945)) (node (node (lf 1204243) (lf 3293463) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 7084261378811794538524) (lf 16174686383) (lf 16174686383)) (node (lf 1646665) (lf 9372026958916594040896) (lf 1646665) (lf 1646665)) (lf 68727060930637)) (node (node (lf 101165808402568) (lf 3260753) (lf 101165808402568) (lf 101165808402568)) (node (lf 12819292339) (lf 9371864810638310735902) (lf 12819292339) (lf 12819292339)) (lf 62127843434513) (lf 16846332147))) (node (node (node (lf 11208417415) (lf 139104664527037) (lf 11208417415) (lf 11208417415)) (node (lf 53328528793629) (lf 1008901984982138926) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 7600959373956556062766) (lf 139100905906333) (lf 139100905906333)) (lf 1810635)) (node (node (lf 81605370723245044590043142) (lf 9482770506747171700928) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1515697) (lf 6862972500923845558288) (lf 1515697) (lf 1515697)) (node (lf 96718788228420168508112928) (lf 8855446061760190873654) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 876645)) (node (node (lf 10182836931262867980292) (lf 3326241) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816619602099) (lf 7896026204447548293148) (lf 102816619602099) (lf 102816619602099)) (node (lf 1679437) (lf 9371954905720602493000) (lf 1679437) (lf 1679437)) (lf 139104127590573)) (node (node (lf 6862900449933387776138) (lf 3195235) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (lf 101553901350691461164236816) (lf 13724936103172250566708))) (node (node (node (lf 1006739467) (lf 141304358985919) (lf 1006739467) (lf 1006739467)) (node (lf 12953329823) (lf 1008908582051905594) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956079) (lf 9298239972726016966702) (lf 69823350956079) (lf 69823350956079)) (lf 1843421)) (node (node (lf 7600770206283894702214) (lf 3350935) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094009357) (lf 9297996761853464100880) (lf 4094009357) (lf 4094009357)) (node (lf 9445602264933327044768) (lf 9371864826031473524794) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1876069)) (node (node (lf 47832447049751) (lf 3326259) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 9372026939125384740892) (lf 103916265447603) (lf 103916265447603)) (node (lf 15906480269) (lf 9150593980134220103758) (lf 15906480269) (lf 15906480269)) (lf 17114685615)) (node (node (lf 103914386186381) (lf 3482023) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648923) (lf 9371783753541599313964) (lf 103916399648923) (lf 103916399648923)) (lf 123709085524113) (lf 17114800343)))) (node (node (node (node (lf 1138823) (lf 17249018041) (lf 1138823) (lf 1138823)) (node (lf 52228882882575) (lf 3211649) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311901) (lf 9371873825534146887724) (lf 68723839311901) (lf 68723839311901)) (lf 1761367)) (node (node (lf 81000834017453136398098442) (lf 70926889590897) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8412526040113556504708) (lf 1144037459110920259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117051) (lf 7896134304032744914996) (lf 140200686117051) (lf 140200686117051)) (lf 17114587351)) (node (node (lf 88520417976457) (lf 3326223) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819243183) (lf 9150512881256066826256) (lf 12819243183) (lf 12819243183)) (node (lf 98531217785703672605851654) (lf 8855365002464456196160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016073)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 14966972559) (lf 1310752) (lf 14966972559) (lf 14966972559)) (lf 16175177905))) (node (node (node (lf 11074183301) (lf 70926889492541) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 783715955963707422) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399599773) (lf 7600896323561772761134) (lf 103916399599773) (lf 103916399599773)) (lf 189122443133000)) (node (node (lf 7527046286980976582788) (lf 141304358969537) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 860217) (lf 6715389541134645952528) (lf 860217) (lf 860217)) (node (lf 9371810785588751483038) (lf 8265042165009354391606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141302345490593)) (node (node (lf 10134659219) (lf 3391773) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 6420241642551826022428) (lf 12953460881) (lf 12953460881)) (node (lf 13490512009) (lf 8855355999663247949896) (lf 13490512009) (lf 13490512009)) (lf 110016824881924623630630988)) (node (node (lf 3959660571) (lf 3178841) (lf 3959660571) (lf 3959660571)) (node (lf 105015642742935) (lf 9298086841542593069086) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192781) (lf 1990867))) (node (node (node (lf 1140924421) (lf 9445872513900345131196) (lf 1140924421) (lf 1140924421)) (node (lf 53330676293661) (lf 918833290969448500) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401632412) (lf 8265060175009817395246) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1827019)) (node (node (lf 96216999387271) (lf 9482761497348356702400) (lf 96216999387271) (lf 96216999387271)) (node (lf 1908921) (lf 9150368766067990708240) (lf 1908921) (lf 1908921)) (node (lf 141300197744829) (lf 7527136375461634375738) (lf 141300197744829) (lf 141300197744829)) (lf 942183)) (node (node (lf 10182836931262867980292) (lf 3457321) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8929061901273753084066) (lf 7600923335263932383260) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306155323595) (lf 8265105227498765598796) (lf 130306155323595) (lf 130306155323595)) (lf 9298240007368016167084)) (node (node (lf 18143888187405) (lf 3342691) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 7527082324569524437036) (lf 16711688377) (lf 16711688377)) (lf 114912858316945) (lf 139104664576181))) (node (node (node (lf 10403029131) (lf 2089211) (lf 10403029131) (lf 10403029131)) (node (lf 123708011454623) (lf 900825489529700416) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705591) (lf 7084369478396991160372) (lf 69823216705591) (lf 69823216705591)) (lf 1810637)) (node (node (lf 7600842271574514024582) (lf 3424517) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 8265006115321614434320) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679561) (lf 9150593969139103825978) (lf 1679561) (lf 1679561)) (lf 1908965)) (node (node (lf 10256777044238822162438) (lf 3195197) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996995733) (lf 8264916051025648255006) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523139655) (lf 8855446079352376918102) (lf 44535523139655) (lf 44535523139655)) (lf 139654084772014)) (node (node (lf 121506840682637) (lf 3228021) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844221082) (lf 7896071249239915102252) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855378520966094717072) (lf 17114751159))))) (node (node (node (node (node (lf 90117) (lf 136355683942582) (lf 90117) (lf 90117)) (node (lf 121508719730829) (lf 3424633) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126004372998078618) (lf 9371810775139363586092) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1761491)) (node (node (lf 1155085) (lf 2105473) (lf 1155085) (lf 1155085)) (node (lf 12953329809) (lf 1117002669690388552) (lf 12953329809) (lf 12953329809)) (node (lf 69823216672815) (lf 9297978767246163886132) (lf 69823216672815) (lf 69823216672815)) (lf 16980353181)) (node (node (lf 26940249612303) (lf 3178765) (lf 26940249612303) (lf 26940249612303)) (node (lf 130303739076749) (lf 8265042144118633463824) (lf 130303739076749) (lf 130303739076749)) (node (lf 1876173) (lf 7600959383852160712768) (lf 1876173) (lf 1876173)) (lf 1876133)) (node (node (lf 10671546503) (lf 3162431) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447573) (lf 6862972508620426952734) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448523) (lf 9298240000213807661152) (lf 14027448523) (lf 14027448523)) (lf 1974385))) (node (node (node (lf 1335443) (lf 16980599027) (lf 1335443) (lf 1335443)) (node (lf 88521357615255) (lf 810737552788455440) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899919687724) (lf 9298239971626505338924) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 14430134423)) (node (node (lf 112709673787531) (lf 70926621089889) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745419399) (lf 6346391609265000529936) (lf 11745419399) (lf 11745419399)) (node (lf 140200686117023) (lf 9150593965840568942644) (lf 140200686117023) (lf 140200686117023)) (lf 9371954918370892693662)) (node (node (lf 114910844690577) (lf 3277077) (lf 114910844690577) (lf 114910844690577)) (node (lf 855780697969049742) (lf 9371954874934276915216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118210990497927) (lf 9298122889031309770816) (lf 118210990497927) (lf 118210990497927)) (lf 16846266603)) (node (node (lf 12416458903) (lf 3457357) (lf 12416458903) (lf 12416458903)) (node (lf 11437260579666835849238) (lf 7527172388865490616350) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 62127843434573) (lf 1704016) (lf 62127843434573) (lf 62127843434573)) (lf 16174948529))) (node (node (node (lf 4764852231) (lf 139105067245805) (lf 4764852231) (lf 4764852231)) (node (lf 8191075032088930599054) (lf 864785697394393132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472885) (lf 7600923345159537033262) (lf 139101174472885) (lf 139101174472885)) (lf 778333)) (node (node (lf 43433863553039) (lf 141304224686305) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515687) (lf 7600833256674315042832) (lf 1515687) (lf 1515687)) (node (lf 70922862583869) (lf 8855364996966898057270) (lf 70922862583869) (lf 70922862583869)) (lf 1153045214564942032)) (node (node (lf 12013723795) (lf 3490079) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 9371720694350722990108) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214411) (lf 9150512912042392404040) (lf 13893214411) (lf 13893214411)) (lf 110016824881924623227781164)) (node (node (lf 10537361547) (lf 3342681) (lf 10537361547) (lf 10537361547)) (node (lf 4362543159) (lf 9371954882630858309662) (lf 4362543159) (lf 4362543159)) (lf 62127843385361) (lf 68727329415221))) (node (node (node (lf 9731907717) (lf 2089087) (lf 9731907717) (lf 9731907717)) (node (lf 10625756967207516225552) (lf 918834384642531382) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244527) (lf 9298086850338686091310) (lf 35738356244527) (lf 35738356244527)) (lf 1728667)) (node (node (lf 96217938911371) (lf 3227907) (lf 96217938911371) (lf 96217938911371)) (node (lf 1342104577880981514) (lf 7896017190651223769104) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 141300197728417) (lf 9298023806540972556346) (lf 141300197728417) (lf 141300197728417)) (lf 1925349)) (node (node (lf 10537312389) (lf 3309867) (lf 10537312389) (lf 10537312389)) (node (lf 64325255864371) (lf 7600959364060951412764) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832771277) (lf 9371954907919625748556) (lf 14832771277) (lf 14832771277)) (lf 17114734827)) (node (node (lf 85837127663781805736280084) (lf 3260781) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124083) (lf 7896026213243641315372) (lf 4094124083) (lf 4094124083)) (lf 123709085573265) (lf 16712114357)))) (node (node (node (node (lf 155655) (lf 8658034805) (lf 155655) (lf 155655)) (node (lf 8117414157133615890572) (lf 3416479) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738222026781) (lf 7896125292435443646508) (lf 35738222026781) (lf 35738222026781)) (lf 2007251)) (node (node (lf 42333143965709) (lf 70927023841345) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351843) (lf 963883580894396494) (lf 1351843) (lf 1351843)) (node (lf 96114251527134608856891438) (lf 8264979113515059462196) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6510338079)) (node (node (lf 79724190736521) (lf 3293453) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062946280693858444) (lf 8265060158517142978576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (lf 8121098345)) (node (node (lf 14429642887) (lf 3350935) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460757) (lf 8264925058224903012382) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448463) (lf 9372081019704308629600) (lf 14027448463) (lf 14027448463)) (lf 13577380161132188991568))) (node (node (node (lf 1409359877) (lf 16846315707) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282391) (lf 837759150552727568) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557187765) (lf 7527091332868290822190) (lf 106115557187765) (lf 106115557187765)) (lf 14430036119)) (node (node (lf 112710479126669) (lf 116061638510497148659695712) (lf 112710479126669) (lf 112710479126669)) (node (lf 319497) (lf 7526983229984559317008) (lf 319497) (lf 319497)) (node (lf 105015911243935) (lf 8264979114614571089974) (lf 105015911243935) (lf 105015911243935)) (lf 8657838161)) (node (node (lf 7674638256168252850316) (lf 3211543) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 9298275985030361579536) (lf 11879702701) (lf 11879702701)) (node (lf 113263121064070) (lf 9371954901322555981888) (lf 113263121064070) (lf 113263121064070)) (lf 1941613)) (node (node (lf 87970997764232) (lf 3178833) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819308727) (lf 9298059819944828796958) (lf 12819308727) (lf 12819308727)) (lf 44535523123217) (lf 1990771))) (node (node (node (lf 10134610055) (lf 141304224653533) (lf 10134610055) (lf 10134610055)) (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103915996946589) (lf 9298023799943902789678) (lf 103915996946589) (lf 103915996946589)) (lf 1007643)) (node (node (lf 81605370651179753903570950) (lf 141303956250817) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1515685) (lf 9150359758868735950864) (lf 1515685) (lf 1515685)) (node (lf 96718788228421268288241696) (lf 9150548930943806783542) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1153045214564843680)) (node (node (lf 7748434236364146507923) (lf 3244321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920813158069854226) (lf 6715425576528734748700) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 13893197963) (lf 8855446071655795523656) (lf 13893197963) (lf 13893197963)) (lf 139104396091597)) (node (node (lf 12550660251) (lf 3473761) (lf 12550660251) (lf 12550660251)) (node (lf 12953526455) (lf 7084333445201925619756) (lf 12953526455) (lf 12953526455)) (lf 101553901283135817486237712) (lf 13724936103172250681396))) (node (node (node (lf 13490069641) (lf 1720445434923302974) (lf 13490069641) (lf 13490069641)) (node (lf 106113677910173) (lf 1116992774085738550) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356211743) (lf 9298167915131978907694) (lf 35738356211743) (lf 35738356211743)) (lf 9224371956932425629850)) (node (node (lf 113810124955783) (lf 3293443) (lf 113810124955783) (lf 113810124955783)) (node (lf 1342130966965370890) (lf 7084387473004291375120) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 9445602264933595545776) (lf 9298059835337991585850) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1925283)) (node (node (lf 12147925125) (lf 3227955) (lf 12147925125) (lf 12147925125)) (node (lf 64324987412501) (lf 9298122869240100470812) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 8265105228598277226574) (lf 130306155323533) (lf 130306155323533)) (lf 17114734767)) (node (node (lf 103914654638235) (lf 3375473) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559987) (lf 8855274919476792344620) (lf 105016045559987) (lf 105016045559987)) (lf 114912724066449) (lf 17114800371)))) (node (node (node (node (lf 1138821) (lf 16712114409) (lf 1138821) (lf 1138821)) (node (lf 34636831121423) (lf 3506559) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860061) (lf 9371864818334892130348) (lf 68723570860061) (lf 68723570860061)) (lf 16443482261)) (node (node (lf 80999653353768227677749252) (lf 70927023743073) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148121765) (lf 1117015863829921888) (lf 12148121765) (lf 12148121765)) (node (lf 96114251522628260181950494) (lf 9150449850652492824628) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17114603743)) (node (node (lf 97317584773263) (lf 3244303) (lf 97317584773263) (lf 97317584773263)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 47834057990151) (lf 9298077853035035983936) (lf 47834057990151) (lf 47834057990151)) (lf 15638241481)) (node (node (lf 118209782145171) (lf 3522881) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966972615) (lf 1163278) (lf 14966972615) (lf 14966972615)) (lf 16175177961))) (node (node (node (lf 1122437) (lf 68727732084845) (lf 1122437) (lf 1122437)) (node (lf 87421577519247) (lf 1080953530431176720) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 9297978763947629002798) (lf 103916399665325) (lf 103916399665325)) (lf 8120885321)) (node (node (lf 7527046280383705464964) (lf 141304359002337) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401417) (lf 9297870661063897497616) (lf 401417) (lf 401417)) (node (lf 7084410014100092207262) (lf 8855301946572114755638) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 106390194929471084095471648)) (node (node (lf 1543675923) (lf 3326231) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 8264852999531353325596) (lf 12953460909) (lf 12953460909)) (node (lf 5436416071) (lf 9298276011418640646208) (lf 5436416071) (lf 5436416071)) (lf 68727060930605)) (node (node (lf 101165808386184) (lf 3293521) (lf 101165808386184) (lf 101165808386184)) (node (lf 100617327796375) (lf 7896134291938117009438) (lf 100617327796375) (lf 100617327796375)) (lf 53331750395977) (lf 16443662547))) (node (node (node (lf 13355901063) (lf 139104664395965) (lf 13355901063) (lf 13355901063)) (node (lf 53328528793617) (lf 1080959579020197934) (lf 53328528793617) (lf 53328528793617)) (node (lf 7084401006900703232156) (lf 8265042160611307880494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2056413)) (node (node (lf 81605370723245044522893318) (lf 9482770506747171569856) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450121) (lf 7084333429808762830864) (lf 1450121) (lf 1450121)) (node (lf 106115691421881) (lf 9150593966940080570422) (lf 106115691421881) (lf 106115691421881)) (lf 942181)) (node (node (lf 1243008891726479364) (lf 3375401) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816485367955) (lf 8264961085922410414108) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928820162573) (lf 9372081006510169096264) (lf 59928820162573) (lf 59928820162573)) (lf 130307497500845)) (node (node (lf 1286173) (lf 3228003) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 8855220876281263800364) (lf 1515701) (lf 1515701)) (lf 114912858317001) (lf 139104933028083))) (node (node (node (lf 106507) (lf 2105599) (lf 106507) (lf 106507)) (node (lf 15100813471) (lf 1080966176089964602) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956063) (lf 9372026949020989390894) (lf 69823350956063) (lf 69823350956063)) (lf 15101305037)) (node (node (lf 7600842263877932630150) (lf 3375365) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7315365933) (lf 7379562399781945344016) (lf 7315365933) (lf 7315365933)) (node (lf 9445602263833815416992) (lf 8265069188806141919290) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7852630117)) (node (node (lf 10256632915856606773254) (lf 3424565) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973740181) (lf 9372062967922403770396) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306960629901) (lf 9298167932724164952142) (lf 130306960629901) (lf 130306960629901)) (lf 15772278959)) (node (node (lf 88521223348365) (lf 3506545) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001394393267) (lf 7379562415175108132908) (lf 138001394393267) (lf 138001394393267)) (lf 132505178546321) (lf 17114800311)))) (node (node (node (node (lf 1204359) (lf 1153058410180968632) (lf 1204359) (lf 1204359)) (node (lf 86440483642843358226989070) (lf 89619861889040) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33538661785629) (lf 9298122878036193493036) (lf 33538661785629) (lf 33538661785629)) (lf 6376054855)) (node (node (lf 81000834017453136196747268) (lf 70926889590881) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1368103) (lf 6346382602065745772560) (lf 1368103) (lf 1368103)) (node (lf 106115691372719) (lf 8265069185507607035956) (lf 106115691372719) (lf 106115691372719)) (lf 14967038111)) (node (node (lf 114908697043081) (lf 3457297) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702671) (lf 8265105194513416765456) (lf 11879702671) (lf 11879702671)) (node (lf 98531217821732469624815622) (lf 9150512907644345892928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1117024664621449416)) (node (node (lf 10805764245) (lf 3227975) (lf 10805764245) (lf 10805764245)) (node (lf 31339772796951) (lf 8264979101420431556638) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191291231262545068174) (lf 1458226) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17248952553))) (node (node (node (lf 1220741) (lf 68727329366109) (lf 1220741) (lf 1220741)) (node (lf 122606218043535) (lf 1008895937332641822) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 8264979110216524578862) (lf 139100906021037) (lf 139100906021037)) (lf 189124053827670)) (node (node (lf 1171471) (lf 141304358904033) (lf 1171471) (lf 1171471)) (node (lf 860169) (lf 6862963493724590800912) (lf 860169) (lf 860169)) (node (lf 9371810785588483047582) (lf 7896125297933001785398) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 141302345474257)) (node (node (lf 10403094675) (lf 3440925) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 6641602571436743295004) (lf 16174817457) (lf 16174817457)) (node (lf 15638077641) (lf 9371864833728054919240) (lf 15638077641) (lf 15638077641)) (lf 110016824881924623630630956)) (node (node (lf 3959676955) (lf 3211609) (lf 3959676955) (lf 3959676955)) (node (lf 12819292327) (lf 9150548917749667250206) (lf 12819292327) (lf 12819292327)) (lf 53331750395921) (lf 1990835))) (node (node (node (lf 4899020805) (lf 9445872513900345000124) (lf 4899020805) (lf 4899020805)) (node (lf 10625612834976808796176) (lf 1008905283517022260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9298010295745849426076) (lf 8855355985369596788782) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2056415)) (node (node (lf 113809185431687) (lf 3162371) (lf 113809185431687) (lf 113809185431687)) (node (lf 1908873) (lf 9297942718657935556624) (lf 1908873) (lf 1908873)) (node (lf 106115691389089) (lf 7600923351756606799930) (lf 106115691389089) (lf 106115691389089)) (lf 942187)) (node (node (lf 1243022086335799300) (lf 3162411) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 8929043885775664726162) (lf 8855301932278463594524) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (lf 8855504637150434525356)) (node (node (lf 33537319477269) (lf 3359079) (lf 33537319477269) (lf 33537319477269)) (node (lf 2039993) (lf 7896017206044386557996) (lf 2039993) (lf 2039993)) (lf 123709085573321) (lf 139104933028069))) (node (node (node (lf 13624254603) (lf 17114816703) (lf 13624254603) (lf 13624254603)) (node (lf 10805813393) (lf 1008911880586788928) (lf 10805813393) (lf 10805813393)) (node (lf 34638576082975) (lf 7527091336166825705524) (lf 34638576082975) (lf 34638576082975)) (lf 2072797)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 8855301925681393827856) (lf 130304812916909) (lf 130304812916909)) (node (lf 15369609417) (lf 9298167921729048674362) (lf 15369609417) (lf 15369609417)) (lf 16443613413)) (node (node (lf 10256777044239291965446) (lf 3244349) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702859460787) (lf 8855211861385427648542) (lf 134702859460787) (lf 134702859460787)) (node (lf 52232238784583) (lf 9298167937122211463254) (lf 52232238784583) (lf 52232238784583)) (lf 131957100495022)) (node (node (lf 121508719763613) (lf 3277173) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126004373065261234) (lf 8265006130714777223212) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8855446076609906966672) (lf 16309215415))))) (node (node (node (node (node (lf 155653) (lf 139654621479094) (lf 155653) (lf 155653)) (node (lf 6936696433977169445004) (lf 3449251) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (lf 1990867)) (node (node (lf 24740152582149) (lf 70927023841401) (lf 24740152582149) (lf 24740152582149)) (node (lf 15100813457) (lf 1144024267454660680) (lf 15100813457) (lf 15100813457)) (node (lf 69823216672799) (lf 7084387492795500675124) (lf 69823216672799) (lf 69823216672799)) (lf 1826911)) (node (node (lf 44532435656719) (lf 3195149) (lf 44532435656719) (lf 44532435656719)) (node (lf 130304812884109) (lf 9150485859658302554128) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679493) (lf 8265042170506912530496) (lf 1679493) (lf 1679493)) (lf 7047274567)) (node (node (lf 12282224791) (lf 3211583) (lf 12282224791) (lf 12282224791)) (node (lf 134702859493557) (lf 7084333437505344225310) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027448519) (lf 9372026976508780085344) (lf 14027448519) (lf 14027448519)) (lf 62129722695761))) (node (node (node (lf 729663413244969092) (lf 16980599019) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88521357615247) (lf 810727102260609040) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919622172) (lf 9298276000423524368428) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14967038151)) (node (node (lf 95117487743109) (lf 70926621089857) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282290311) (lf 6420178585559972954128) (lf 12282290311) (lf 12282290311)) (node (lf 105015911309487) (lf 9298167918430513791028) (lf 105015911309487) (lf 105015911309487)) (lf 1843297)) (node (node (lf 6493974569610265067656) (lf 3293461) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477615) (lf 9150666003643397701648) (lf 4362477615) (lf 4362477615)) (node (lf 118211393151111) (lf 8855446067257749012544) (lf 118211393151111) (lf 118211393151111)) (lf 15906726091)) (node (node (lf 10805747849) (lf 3490125) (lf 10805747849) (lf 10805747849)) (node (lf 105015777091763) (lf 7600959365160463040542) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523155985) (lf 1933420) (lf 44535523155985) (lf 44535523155985)) (lf 141303419347153))) (node (node (node (lf 4764917767) (lf 139105067180221) (lf 4764917767) (lf 4764917767)) (node (lf 8191210140627843104918) (lf 864785690951942188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557073053) (lf 8265006131814288850990) (lf 106115557073053) (lf 106115557073053)) (lf 761883)) (node (node (lf 25840603750407) (lf 141304224686273) (lf 25840603750407) (lf 25840603750407)) (node (lf 1368201) (lf 7895981161854204739600) (lf 1368201) (lf 1368201)) (node (lf 70922862583841) (lf 9371873831031705026614) (lf 70922862583841) (lf 70922862583841)) (lf 1013431976714698912)) (node (node (lf 14161207443) (lf 3522847) (lf 14161207443) (lf 14161207443)) (node (lf 63225610018867) (lf 7084333436405832597532) (lf 63225610018867) (lf 63225610018867)) (node (lf 15772262603) (lf 9298086864632337252424) (lf 15772262603) (lf 15772262603)) (lf 132507057873101)) (node (node (lf 12550643867) (lf 3473755) (lf 12550643867) (lf 12550643867)) (node (lf 4362543157) (lf 9298239963929923944478) (lf 4362543157) (lf 4362543157)) (lf 62128917192721) (lf 68727597867061))) (node (node (node (lf 1122437) (lf 1720445434923532350) (lf 1122437) (lf 1122437)) (node (lf 10625756967207516209168) (lf 1008906383028650038) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356244511) (lf 9371873826633658515502) (lf 35738356244511) (lf 35738356244511)) (lf 2056395)) (node (node (lf 113810124955787) (lf 3252619) (lf 113810124955787) (lf 113810124955787)) (node (lf 1342130966965370924) (lf 8264952072126085890064) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 141300197695649) (lf 9371810782835944980538) (lf 141300197695649) (lf 141300197695649)) (lf 1990885)) (node (node (lf 1286293) (lf 3326251) (lf 1286293) (lf 1286293)) (node (lf 33538661834773) (lf 7896134290838605381660) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906513101) (lf 9372026965513663807564) (lf 15906513101) (lf 15906513101)) (lf 16175161551)) (node (node (lf 85837127663780156267462668) (lf 3309933) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124059) (lf 8264961094718503436332) (lf 4094124059) (lf 4094124059)) (lf 132505178595473) (lf 16980549861)))) (node (node (node (node (lf 155659) (lf 8121131113) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 8265060173910305767468) (lf 68723839311931) (lf 68723839311931)) (lf 1728661)) (node (node (lf 24740957888517) (lf 70927023808625) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368227) (lf 1008919577168183374) (lf 1368227) (lf 1368227)) (node (lf 96114251527134608856891422) (lf 8855274923874838855732) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 8523604047)) (node (node (lf 88520417992845) (lf 3326221) (lf 88520417992845) (lf 88520417992845)) (node (lf 1062952877965025420) (lf 8855355968876922372112) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 47834058006599) (lf 7600977398250670227520) (lf 47834058006599) (lf 47834058006599)) (lf 7584161865)) (node (node (lf 14429905047) (lf 3375425) (lf 14429905047) (lf 14429905047)) (node (lf 6936804533563976614036) (lf 8855220868584682405918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 13893198023) (lf 9298276037806919712880) (lf 13893198023) (lf 13893198023)) (lf 13577380161132188991536))) (node (node (node (lf 1409392645) (lf 16846250171) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282383) (lf 900809545336029200) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187757) (lf 7600878309163263246382) (lf 106115557187757) (lf 106115557187757)) (lf 999917328870719638)) (node (node (lf 112711552868493) (lf 116061638510497148659564608) (lf 112711552868493) (lf 112711552868493)) (node (lf 860199) (lf 7600770206279531741200) (lf 860199) (lf 860199)) (node (lf 140200551866543) (lf 7600923349557583544374) (lf 140200551866543) (lf 140200551866543)) (lf 6510223393)) (node (node (lf 7674638256168252850312) (lf 3227927) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953460911) (lf 9372062961325334003728) (lf 12953460911) (lf 12953460911)) (node (lf 117661167575174) (lf 9150666030031676768320) (lf 117661167575174) (lf 117661167575174)) (lf 62129722712141)) (node (node (lf 101165808402580) (lf 3211601) (lf 101165808402580) (lf 101165808402580)) (node (lf 12416639127) (lf 8265060166213724373022) (lf 12416639127) (lf 12416639127)) (lf 62128917192783) (lf 7852679219))) (node (node (node (lf 11208351879) (lf 141304224653501) (lf 11208351879) (lf 11208351879)) (node (lf 1318945) (lf 900815593925050414) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 9371810776238875213870) (lf 139100905971885) (lf 139100905971885)) (lf 104576584825608356753915930)) (node (node (lf 81605370723237347941498886) (lf 141303956119745) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1351817) (lf 9297933711458680799248) (lf 1351817) (lf 1351817)) (node (lf 96718788228421268288176160) (lf 9298122883533751631926) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1153045214430625952)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 11289920815357093109778) (lf 6862999529118679597084) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 15772246155) (lf 9150593976835685220424) (lf 15772246155) (lf 15772246155)) (lf 132507057627309)) (node (node (lf 12550627475) (lf 3514795) (lf 12550627475) (lf 12550627475)) (node (lf 1515703) (lf 7527055302971760164908) (lf 1515703) (lf 1515703)) (lf 101553901350691461298487312) (lf 13724918087124272316468))) (node (node (node (lf 1646729) (lf 1720444884831944766) (lf 1646729) (lf 1646729)) (node (lf 123705863954589) (lf 864793393975787578) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956087) (lf 9371954891426951331886) (lf 69823350956087) (lf 69823350956087)) (lf 6510321741)) (node (node (lf 113811198828687) (lf 3318163) (lf 113811198828687) (lf 113811198828687)) (node (lf 1417261) (lf 7600896307069098344464) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595545760) (lf 9371846811632964010042) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1990819)) (node (node (lf 1237015) (lf 3277107) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 8855446047466539712540) (lf 64325524299797) (lf 64325524299797)) (node (lf 15906611405) (lf 8855401038958056620110) (lf 15906611405) (lf 15906611405)) (lf 16174932143)) (node (node (lf 86322065875085) (lf 3441009) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 9150422824656682041388) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556881) (lf 16712098007)))) (node (node (node (node (lf 1204357) (lf 16712114361) (lf 1204357) (lf 1204357)) (node (lf 17044242358287) (lf 3539327) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977629) (lf 8265069181109560524844) (lf 35738221977629) (lf 35738221977629)) (lf 2007189)) (node (node (lf 81000833945388945089052676) (lf 70927023743041) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369347237) (lf 1135030262339436640) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405495) (lf 9298023803242437673012) (lf 106115691405495) (lf 106115691405495)) (lf 15101321375)) (node (node (lf 114909770817679) (lf 3260687) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288719375) (lf 8265069165716397735952) (lf 3288719375) (lf 3288719375)) (node (lf 98531217821735768226848834) (lf 7896134310629814681664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16712081641)) (node (node (lf 118208171532423) (lf 3547567) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 9297969747952281223198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609439662223) (lf 1212436) (lf 122609439662223) (lf 122609439662223)) (lf 17248952557))) (node (node (node (lf 10000375941) (lf 70926889558125) (lf 10000375941) (lf 10000375941)) (node (lf 105014032031895) (lf 1116971880478695440) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665309) (lf 7084387489496965791790) (lf 103916399665309) (lf 103916399665309)) (lf 8120967241)) (node (node (lf 7527046286980976582794) (lf 141304358969585) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 860209) (lf 6420241635954756255760) (lf 860209) (lf 860209)) (node (lf 9371810785588751548590) (lf 9150449851752004452406) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 141302345490641)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 9297870667660967264284) (lf 11879686289) (lf 11879686289)) (node (lf 14027399367) (lf 9372062987713613070400) (lf 14027399367) (lf 14027399367)) (lf 62129722466349)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (node (lf 12282388647) (lf 8265069173412979130398) (lf 12282388647) (lf 12282388647)) (lf 62127843418185) (lf 16443662515))) (node (node (node (lf 13356032135) (lf 139104127525053) (lf 13356032135) (lf 13356032135)) (node (lf 53330676293663) (lf 837768497676632116) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697964) (lf 9150485876150976970798) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1810587)) (node (node (lf 96216999387275) (lf 9482770506746634698944) (lf 96216999387275) (lf 96216999387275)) (node (lf 1908913) (lf 8264925050528321617936) (lf 1908913) (lf 1908913)) (node (lf 106115691421873) (lf 9298167919530025418806) (lf 106115691421873) (lf 106115691421873)) (lf 827459)) (node (node (lf 1243022086335799314) (lf 3408169) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 133603213598867) (lf 9297996768450533867548) (lf 133603213598867) (lf 133603213598867)) (node (lf 12249052440094493458444) (lf 7896134317226884448332) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104127393965)) (node (node (lf 18143888236557) (lf 3260771) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 9297942734051098345516) (lf 16711622837) (lf 16711622837)) (lf 123709085573325) (lf 16712114419))) (node (node (node (lf 122891) (lf 17249067231) (lf 122891) (lf 122891)) (node (lf 106113677910161) (lf 1135009371618508858) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576148527) (lf 9298276001523035996206) (lf 34638576148527) (lf 34638576148527)) (lf 16980386013)) (node (node (lf 7600842271574581174410) (lf 3391749) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7315234829) (lf 7527136352371890192400) (lf 7315234829) (lf 7315234829)) (node (lf 581699) (lf 8855364999165921312826) (lf 581699) (lf 581699)) (lf 15906709733)) (node (node (lf 10256777031044682629126) (lf 3359031) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702591025331) (lf 6862963501421172195358) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132620) (lf 9150666037728258162766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114456239)) (node (node (lf 103914654638229) (lf 3178869) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911276699) (lf 7527136367765052981292) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609906966728) (lf 16711868599)))) (node (node (node (node (lf 1335431) (lf 8523849851) (lf 1335431) (lf 1335431)) (node (lf 86441664234464075638292494) (lf 774708755769425936) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (lf 6376054807)) (node (node (lf 81000834017453136398098436) (lf 70926889525345) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6912598055) (lf 6641530507245635469328) (lf 6912598055) (lf 6912598055)) (node (lf 106115691372703) (lf 8855364995867386429492) (lf 106115691372703) (lf 106115691372703)) (lf 17114587343)) (node (node (lf 97317584773261) (lf 3178773) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819226791) (lf 8855446040869469945872) (lf 12819226791) (lf 12819226791)) (node (lf 98531217821735768159698950) (lf 9298086860234290741312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1925227)) (node (node (lf 10134659209) (lf 3260743) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680279) (lf 8265006123018195828766) (lf 34638307680279) (lf 34638307680279)) (node (lf 1712209) (lf 1540156) (lf 1712209) (lf 1712209)) (lf 16175145169))) (node (node (node (lf 1351813) (lf 68727329366077) (lf 1351813) (lf 1351813)) (node (lf 122608365592727) (lf 783720897659125804) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100906021021) (lf 8855274920576303972398) (lf 139100906021021) (lf 139100906021021)) (lf 189124053745736)) (node (node (lf 43431850270727) (lf 141304224751857) (lf 43431850270727) (lf 43431850270727)) (node (lf 89464347826477860477239304) (lf 7084324422609508073488) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9371806279240076607646) (lf 8265060179407863906358) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123709890896033)) (node (node (lf 12013707411) (lf 3473693) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 7084324429206577840156) (lf 16174686353) (lf 16174686353)) (node (lf 14027399305) (lf 7896134315027861192776) (lf 14027399305) (lf 14027399305)) (lf 110016382146554406048989228)) (node (node (lf 85231410240267290920763402) (lf 3227993) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292311) (lf 8855446048566051340318) (lf 12819292311) (lf 12819292311)) (lf 62127843418129) (lf 16846315699))) (node (node (node (lf 9731907719) (lf 9445872513899808129212) (lf 9731907719) (lf 9731907719)) (node (lf 10625756950164884652048) (lf 837769597188259894) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9298023808193998979228) (lf 9371864819434403758126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1826971)) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560118009300832780424) (lf 9371729694952907980816) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 106115691323553) (lf 8265006138411358617658) (lf 106115691323553) (lf 106115691323553)) (lf 876611)) (node (node (lf 10537312403) (lf 3195179) (lf 10537312403) (lf 10537312403)) (node (lf 8929061900174174208146) (lf 9150449837458353291292) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15906480331) (lf 9298122895628379537484) (lf 15906480331) (lf 15906480331)) (lf 9298240007368015970476)) (node (node (lf 33537319477261) (lf 3178861) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 9371756731943835041836) (lf 1531963) (lf 1531963)) (lf 132505178595529) (lf 16980582645))) (node (node (node (lf 10403045515) (lf 2089183) (lf 10403045515) (lf 10403045515)) (node (lf 12953329821) (lf 1135012670153392192) (lf 12953329821) (lf 12953329821)) (node (lf 69823216705583) (lf 7600878312461798129716) (lf 69823216705583) (lf 69823216705583)) (lf 1810589)) (node (node (lf 18143082831885) (lf 3482023) (lf 18143082831885) (lf 18143082831885)) (node (lf 130304007577741) (lf 9150449830861283524624) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758963845) (lf 9371954898024021098554) (lf 13758963845) (lf 13758963845)) (lf 1941733)) (node (node (lf 84023517546408279781031942) (lf 3277117) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523106831) (lf 9371954913417183887446) (lf 44535523106831) (lf 44535523106831)) (lf 1144046262452601006)) (node (node (lf 103914386137229) (lf 3309941) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 8855301941074556616748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8855446076609906933904) (lf 17114521783))))) (node (node (node (node (node (lf 548869) (lf 139654218825910) (lf 548869) (lf 548869)) (node (lf 8117288054694580748428) (lf 3187075) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026805) (lf 8855337969871575646252) (lf 35738222026805) (lf 35738222026805)) (lf 1728659)) (node (node (lf 42332338626565) (lf 70927023841393) (lf 42332338626565) (lf 42332338626565)) (node (lf 15101075617) (lf 1008918477656555596) (lf 15101075617) (lf 15101075617)) (node (lf 69823216607263) (lf 7527109350565335220276) (lf 69823216607263) (lf 69823216607263)) (lf 6510338135)) (node (node (lf 44532435656717) (lf 3244301) (lf 44532435656717) (lf 44532435656717)) (node (lf 846773498580074636) (lf 9298059812248247402512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15369609349) (lf 8855337980866691924032) (lf 15369609349) (lf 15369609349)) (lf 6912794663)) (node (node (lf 14429708439) (lf 3244351) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 7527055295275178770462) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858267791) (lf 9298276029010826690656) (lf 114912858267791) (lf 114912858267791)) (lf 70926084186193))) (node (node (node (lf 1089541) (lf 16980598971) (lf 1089541) (lf 1089541)) (node (lf 105014166282395) (lf 819744752043212816) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714816837451367415836) (lf 9372062976718496792620) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122609976533143)) (node (node (lf 112709673787525) (lf 70926620958785) (lf 112709673787525) (lf 112709673787525)) (node (lf 819750800901554310) (lf 6641539514444890226704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 105015911309471) (lf 9298276004821570879540) (lf 105015911309471) (lf 105015911309471)) (lf 6510338129)) (node (node (lf 7674566190327676371080) (lf 3326229) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7583834161) (lf 9298239956233342550032) (lf 7583834161) (lf 7583834161)) (node (lf 117661570236615) (lf 9150593972437638709312) (lf 117661570236615) (lf 117661570236615)) (lf 2056427)) (node (node (lf 12416458901) (lf 3359055) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957911) (lf 8265042151815214858270) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412361) (lf 1998964) (lf 53331750412361) (lf 53331750412361)) (lf 141303419117745))) (node (node (node (lf 9597689991) (lf 141304224719085) (lf 9597689991) (lf 9597689991)) (node (lf 8191210140627843104910) (lf 1008900885470511148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472877) (lf 8855301942174068244526) (lf 139101174472877) (lf 139101174472877)) (lf 1007711)) (node (node (lf 43433863667727) (lf 141304224555201) (lf 43433863667727) (lf 43433863667727)) (node (lf 1908903) (lf 8264916043329066860560) (lf 1908903) (lf 1908903)) (node (lf 70922862567457) (lf 8265105215404137693238) (lf 70922862567457) (lf 70922862567457)) (lf 1153045214564941984)) (node (node (lf 12013756563) (lf 3178785) (lf 12013756563) (lf 12013756563)) (node (lf 11289668611578937106450) (lf 8855220867485170778140) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 13758980235) (lf 9371873840927309676616) (lf 13758980235) (lf 13758980235)) (lf 139104127639757)) (node (node (lf 10671579283) (lf 3318163) (lf 10671579283) (lf 10671579283)) (node (lf 8120705081) (lf 9298275992726942973982) (lf 8120705081) (lf 8120705081)) (lf 101553901350691461298487368) (lf 13724936103172250681444))) (node (node (node (lf 13490004101) (lf 14093889002893577273406) (lf 13490004101) (lf 13490004101)) (node (lf 10805829789) (lf 1008906378532118582) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956091) (lf 8855446057362144362542) (lf 69823350956091) (lf 69823350956091)) (lf 1663131)) (node (node (lf 113811198697611) (lf 3260675) (lf 113811198697611) (lf 113811198697611)) (node (lf 1342130966160048138) (lf 9150395787665754980368) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 141300197630113) (lf 7896107285733515526202) (lf 141300197630113) (lf 141300197630113)) (lf 1876131)) (node (node (lf 1482901) (lf 3162419) (lf 1482901) (lf 1482901)) (node (lf 64325524299827) (lf 8265069172313467502620) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432077) (lf 9298276018015710412876) (lf 14027432077) (lf 14027432077)) (lf 16175161519)) (node (node (lf 85837127663781805736230924) (lf 3342701) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341811) (lf 7084387488397454164012) (lf 4228341811) (lf 4228341811)) (lf 123709085556937) (lf 16980549813)))) (node (node (node (node (lf 9518817189505810874372) (lf 13872528070710125199416) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 18144022421519) (lf 3359103) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504349) (lf 8855355984270085161004) (lf 33539064504349) (lf 33539064504349)) (lf 2007261)) (node (node (lf 42333143932933) (lf 70927023808609) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466531) (lf 1008923975214694486) (lf 1466531) (lf 1466531)) (node (lf 96114251527134608856825886) (lf 9150422829054728552500) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15101321431)) (node (node (lf 97316511015053) (lf 3162383) (lf 97316511015053) (lf 97316511015053)) (node (lf 1062952877763625100) (lf 9150503874056812068880) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 56630151028807) (lf 8265060184905422045248) (lf 56630151028807) (lf 56630151028807)) (lf 16175145189)) (node (node (lf 100615985488019) (lf 3408193) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 9297942726354516951070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 113813078204559) (lf 9372063014101892137072) (lf 113813078204559) (lf 113813078204559)) (lf 13577380161132188794928))) (node (node (node (lf 9592469058911473827845) (lf 9372081034555501134010) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 122606352326799) (lf 918813493921603600) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 7896026214343152943150) (lf 106115557187741) (lf 106115557187741)) (lf 6510272585)) (node (node (lf 6346382602072256233604) (lf 116061638501487749844697152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 303113) (lf 8264852992934283558928) (lf 303113) (lf 303113)) (node (lf 140200551866527) (lf 7896071254737473241142) (lf 140200551866527) (lf 140200551866527)) (lf 8657838113)) (node (node (lf 7674638256168252833928) (lf 3277079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 117661570228358) (lf 9298239982621621616704) (lf 117661570228358) (lf 117661570228358)) (lf 62129722662989)) (node (node (lf 101165137297544) (lf 3244369) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642841239) (lf 9150503881753393463326) (lf 105015642841239) (lf 105015642841239)) (lf 53331750412305) (lf 2007283))) (node (node (node (lf 13355835527) (lf 141304224522429) (lf 13355835527) (lf 13355835527)) (node (lf 35736342749213) (lf 927837191689322542) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971869) (lf 7527172397661583638574) (lf 139100905971869) (lf 139100905971869)) (lf 1827037)) (node (node (lf 81605370723245044590043146) (lf 9482770506747171700960) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1908901) (lf 9371720687753653223440) (lf 1908901) (lf 1908901)) (node (lf 96718788228421268019740704) (lf 9371909859828724056118) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 843877)) (node (node (lf 29139004465171) (lf 3293473) (lf 29139004465171) (lf 29139004465171)) (node (lf 11289920815357227327506) (lf 7600878299267658596380) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1053955576194228362) (lf 9298167929425630068808) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139104127590605)) (node (node (lf 12550627467) (lf 3162467) (lf 12550627467) (lf 12550627467)) (node (lf 16711622839) (lf 7600842279266732589100) (lf 16711622839) (lf 16711622839)) (lf 101553901350691461298454544) (lf 13724936101522781798452))) (node (node (node (lf 1138699) (lf 17249067259) (lf 1138699) (lf 1138699)) (node (lf 10805829777) (lf 900822190994817082) (lf 10805829777) (lf 10805829777)) (node (lf 35738356146207) (lf 9150666020136072118318) (lf 35738356146207) (lf 35738356146207)) (lf 8389369885)) (node (node (lf 6420178585566483398790) (lf 3326211) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7315267629) (lf 8264979093723850162192) (lf 7315267629) (lf 7315267629)) (node (lf 9445602264933595480224) (lf 8265060181606887161914) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 133056612303010)) (node (node (lf 47830836371475) (lf 3309875) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593222676) (lf 9150593952646429409308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832738445) (lf 8855446074954330406990) (lf 14832738445) (lf 14832738445)) (lf 17114685647)) (node (node (lf 103914386186389) (lf 3457393) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001528627387) (lf 9297996777246626889772) (lf 138001528627387) (lf 138001528627387)) (lf 132506252353737) (lf 16712097975)))) (node (node (node (node (lf 1335429) (lf 17249018089) (lf 1335429) (lf 1335429)) (node (lf 34636696838159) (lf 3178881) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738221912093) (lf 8855364991469339918380) (lf 35738221912093) (lf 35738221912093)) (lf 134155184259220)) (node (node (lf 81000834017446539126980612) (lf 70927023611969) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369412773) (lf 1144037461594194016) (lf 15369412773) (lf 15369412773)) (node (lf 106115691405487) (lf 7600977391653600460852) (lf 106115691405487) (lf 106115691405487)) (lf 14967038159)) (node (node (lf 114910844559503) (lf 3293455) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228243471) (lf 8855364976076177129488) (lf 4228243471) (lf 4228243471)) (node (lf 98530627489893313900199942) (lf 8265069192104676802624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175145161)) (node (node (lf 118209782210711) (lf 3162439) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 7896026205547059920926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 13893165199) (lf 1228822) (lf 13893165199) (lf 13893165199)) (lf 16175177937))) (node (node (node (lf 1155205) (lf 70926889558077) (lf 1155205) (lf 1155205)) (node (lf 105014032031887) (lf 1008895937198424092) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 7527109347266800336942) (lf 139100906021045) (lf 139100906021045)) (lf 1549304248956272712)) (node (node (lf 7527046286980775231620) (lf 141304358969569) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466953) (lf 6641602564839673528336) (lf 466953) (lf 466953)) (node (lf 9371810785588751548574) (lf 7527172402059630149686) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123710025113761)) (node (node (lf 3422740499) (lf 3375389) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 9371657643955939688476) (lf 16174686381) (lf 16174686381)) (node (lf 15638012103) (lf 9372081002112122585152) (lf 15638012103) (lf 15638012103)) (lf 68726792233005)) (node (node (lf 2080612379) (lf 3227987) (lf 2080612379) (lf 2080612379)) (node (lf 12282388631) (lf 8855364983772758523934) (lf 12282388631) (lf 12282388631)) (lf 44535388905489) (lf 2056435))) (node (node (node (lf 1122313) (lf 9445872513900345131228) (lf 1122313) (lf 1122313)) (node (lf 53328528777233) (lf 900818892459933748) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298023808194401697948) (lf 9298059828740921819182) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1827027)) (node (node (lf 113809185431691) (lf 9482770504547611443392) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515657) (lf 8855220860888101011472) (lf 1515657) (lf 1515657)) (node (lf 106115691421857) (lf 9371954895824997842998) (lf 106115691421857) (lf 106115691421857)) (lf 876647)) (node (node (lf 1243022085866012676) (lf 3424553) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 6863008549520194945170) (lf 7379562406379015110684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027432139) (lf 8265069198701746569292) (lf 14027432139) (lf 14027432139)) (lf 9298240007368016167116)) (node (node (lf 33537319477275) (lf 3309923) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581241) (lf 7084360466799689891884) (lf 1581241) (lf 1581241)) (lf 132505178595533) (lf 16980549875))) (node (node (node (lf 9597722763) (lf 17249067199) (lf 9597722763) (lf 9597722763)) (node (lf 123705863954577) (lf 1144016570873266234) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576148511) (lf 9372062977818008420398) (lf 34638576148511) (lf 34638576148511)) (lf 15101304989)) (node (node (lf 7600842271574581174406) (lf 3416479) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 59927477723149) (lf 7600923328666862616592) (lf 59927477723149) (lf 59927477723149)) (node (lf 680003) (lf 8855446063959214129210) (lf 680003) (lf 680003)) (lf 16443580645)) (node (node (lf 10256777044239291965458) (lf 3178813) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 103915996995749) (lf 7084324430306089467934) (lf 103915996995749) (lf 103915996995749)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (lf 139654084772046)) (node (node (lf 103914654638221) (lf 3195253) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001528610995) (lf 7600923344060025405484) (lf 138001528610995) (lf 138001528610995)) (lf 8265082710607389065360) (lf 17114751191)))) (node (node (node (node (lf 1204363) (lf 8523833403) (lf 1204363) (lf 1204363)) (node (lf 86441664369572614550798358) (lf 774698305241579536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570810909) (lf 9150593961442522431532) (lf 68723570810909) (lf 68723570810909)) (lf 5839052823)) (node (node (lf 86321394720907) (lf 70926889525313) (lf 86321394720907) (lf 86321394720907)) (node (lf 6912663591) (lf 7526974222785304559632) (lf 6912663591) (lf 6912663591)) (node (lf 140200686117047) (lf 9298122882434240004148) (lf 140200686117047) (lf 140200686117047)) (lf 14966972575)) (node (node (lf 114909770817677) (lf 3195157) (lf 114909770817677) (lf 114909770817677)) (node (lf 11745419407) (lf 9150593946049359642640) (lf 11745419407) (lf 11745419407)) (node (lf 118211393167559) (lf 9371873836529263165504) (lf 118211393167559) (lf 118211393167559)) (lf 893035)) (node (node (lf 12416376981) (lf 3293511) (lf 12416376981) (lf 12416376981)) (node (lf 30239992635415) (lf 8855301933377975222302) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535523156041) (lf 1556542) (lf 44535523156041) (lf 44535523156041)) (lf 17248952529))) (node (node (node (lf 1105927) (lf 114852675792889672121417788) (lf 1105927) (lf 1105927)) (node (lf 122608365592719) (lf 810742501865848876) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138605) (lf 9150422825756193669166) (lf 106115557138605) (lf 106115557138605)) (lf 1549304248956272712)) (node (node (lf 25840603766799) (lf 141304224751841) (lf 25840603766799) (lf 25840603766799)) (node (lf 1368229) (lf 7379472327789397770256) (lf 1368229) (lf 1368229)) (node (lf 1581121) (lf 9150503894947532996662) (lf 1581121) (lf 1581121)) (lf 141302345474209)) (node (node (lf 14161191059) (lf 3490077) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 7379472334386467536924) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1044949476249747592) (lf 8265069196502723313736) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 110016824881924623630434348)) (node (node (lf 10671595675) (lf 3277145) (lf 10671595675) (lf 10671595675)) (node (lf 12282290327) (lf 9150593953745941037086) (lf 12282290327) (lf 12282290327)) (lf 62128917192777) (lf 2007157))) (node (node (node (lf 1122439) (lf 9335178535360133824700) (lf 1122439) (lf 1122439)) (node (lf 10625756967207516225564) (lf 900819991971561526) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 8265069182209072152622) (lf 1564735) (lf 1564735)) (lf 1728715)) (node (node (lf 113810124972175) (lf 3195139) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959808045) (lf 6715425569931664982032) (lf 3959808045) (lf 3959808045)) (node (lf 141300197744801) (lf 8855301948771138011194) (lf 141300197744801) (lf 141300197744801)) (lf 942147)) (node (node (lf 1220755) (lf 3244331) (lf 1220755) (lf 1220755)) (node (lf 8929061901273685835922) (lf 9298023790048298139676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13758980237) (lf 8855446073854818779212) (lf 13758980237) (lf 13758980237)) (lf 9298226494919463764140)) (node (node (lf 33537050976269) (lf 3195245) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399027) (lf 7084369473998944649260) (lf 34638710399027) (lf 34638710399027)) (lf 114912858284177) (lf 139104933028021))) (node (node (node (lf 13624270987) (lf 2089151) (lf 13624270987) (lf 13624270987)) (node (lf 15100813469) (lf 1008916278633300040) (lf 15100813469) (lf 15100813469)) (node (lf 69823216705567) (lf 7896026217641687826484) (lf 69823216705567) (lf 69823216705567)) (lf 16980353229)) (node (node (lf 44531361898509) (lf 3514795) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915460010125) (lf 9298023783451228373008) (lf 103915460010125) (lf 103915460010125)) (node (lf 1876169) (lf 9298276008120105762874) (lf 1876169) (lf 1876169)) (lf 15906676901)) (node (node (lf 10671546515) (lf 3309885) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 6641611579735509680158) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322848423588720623686) (lf 9298276023513268551766) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 139654084542638)) (node (node (lf 121506572181645) (lf 3342709) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126004373065261210) (lf 9150449846254446313516) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8855446076609772716176) (lf 139654621708502))))))
set_option maxRecDepth 524288 in
private def p529656 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba40dec71f1b4906d60158d9500b200140018001042a06d41f48d9b051e04f41f280c91222244c47088e5126a24b40de817307ba0e6472843e587ca39f618b8d9e87cb0fa46cd83b1062600ac6ca83e91b3606d410a8005000639a46ce8e5d11c224d41f281bc9cbb016400280030002244449580cb02ea15dc72e43e9836a085400280031cbe238449a83e90379397e02c800500060004488892b019603240b981750aee0c4c1cc839d1cbd39ee00287ab1c860d3273cc11f0ace02c20dac1b9042a00ac6ca80291b2201640018001036a0324733c90f1222237447089f512ba0bac17186d10db61c7438f82ed1b4a1bf42b8875b0ebe1e5430a88311b5219166d381d790161f1a0dac1b5037208543228059000a000c0008313062e367c0eb839902e624ac49688e111ca25744b48913019615dc1cc802b00520adc1578005000621fc1d887811b361c741a3834f05d21eb420d836f03ce25cc502893a83af399c18b8d9f0372074c10a81d71262366a73bc02b1b2a00a46c880270e3e39d67368da4926300ac6ca8e691b3a00a46c88027000a000c00087bb10fe201c73686191b4a05d438f82f312620ba447689629ce70d3c738c92b1ccb28244b441d79cce0c5c18981b503a600ac6ca80291b22016415b82b3004e075c6ce8e6d1b4a0bcc7324e6f92c6192c0b94e6d8dfa15c4390875b016e1d7c3ca86110c2a008442d88230ddd399e18b8d9f03720854002800300020bb4733839902e624ac470895d12d20ba436d834f1cd70ec46cd4e6785da0c5c18981b5042a39947338d9a9cd304f4147837907d60d5a733c02b1b2a04f414782ed1b3e06e402c8029056e0acc0eb87bb10fe0d6c730837d0ef21bbc19b86fd0611399618b8d9f062606d40dc821500b200ac01482b705660014001800110fe075c6ce8e610f0215dc065891112262384472895d12d224b417481750db618641a6880706ce398e3d78da69cc3001400180010dd21c7440382e90c32258c0ba864b91da24c20ebcd9f10fe366432586490c8a101426b81e7097624dc49c890111ee283c4c7886d099209bc58041b583ae36740dc82150052364402c8005000600040da82ed060a369438f82e912ba2384488892b019603240b981750aee0c4c18b83991cbf18641d2ce551b3d06d612681b903a6085405d80291b22016402b8027000600040da80c9122223844ae82eb0e3a1c7c6d286fd0ae21d6c05c87970f3204b20dac1d71b3a09340b6802b1b2a015c18983171b3e06d46cd828f027a0de41f58357074a06c20dac1d71b3a06e410a802b1b2a01640028003000206d41b0838b1b4e1eb41a6896911c2244449580cb02e605d42bb83991cbb186472ac87f1ca906d60eb8d9d0372074c10a802b1b2a001400081b502e624ac47089691cb70d3c72cc7ad1c5106d61268215036a05b405d80291b22016402b8027000600041cc887f1cae12ec25f84d909aa134c6d48e590aee032c48788dd128e1abc1314e598efe1e0437186e90dd61c8414c88010e2a0b743d482a70ace006405b4e5784861a6c34f8e55900e1ba43c04e5382d23652728c7bb06bd393e1748e4d9206392e503895a9c8f391c4b14dfd87c637f2724c4df1b51391e066891791da245a722c87f0f01390e1b38e4186ca372e6e58da69c7f0bb41744e3d8e8e1bba71dc13506ca0f7c1a64e39862e38e26dec1331b7937a66cf80531b2e0e746f48d9a9c7301d40694e3787be0d2270fc6cf007e387c7138d929c6b04cc30f81789c670d9c1a64e31866a04a2717c95d1c5b28244884e2b8a7e0b640d84e298c2a369a713c5330afa1462712c6d105da0b9a711c317007e0334064857d042e38866d080531b2d387e36a86cf007e012c0278d971b42187c299851a9c0f381c6cb4e1d9412257270dc7bb06b5386600c80110ae202da70bc2171c2b0c5c0644e1386d60d32708c6d31c1f0f8c1a6415b82b600140aa4e0d82660552705c4df1b31382639087950eb1381e0258d929bd31c846f44e0586d6055a477c8f111dd380670089969c070cf40944e01940e26aa68dce011a3635c44528d169a37228c4548d1a9c0335d46b788a71a3137fe1ab8d9a9bfb0bc41744dfb93d226726fcc4bb1b3d1df639087950ef937de0288d969bbf04dc6ef4df5873a0d3a6f9c5191be325746f7ca09133137b66c98deb81fe03326f4c01d1ba5379e2b88d909bcb00b40074de38da20bb418282e900e636426f0c4c3106e108a6efc39d1bbb0f9c1a745298a6215dc30c850d1b42013c294490d91e224326edc58b0f2e1dea6ecc04509ea24a44cb81750a2e08342bb80f89baf07640a94dd5827a00923d2c7a51b49374e3dd86ee9ba320c43a0417b8f5e1bec377417782ee002c0bd403b806e00ec6c881d91b29373e41887c70f961bcc1b68dcd9b4a21346ce4dcb8c2a36526e4c03b1b29371e02785970a55371636786d70e81370e36986db0e8137061c0813d06b5145627a85149b771eec147835f076a36ea6dfc1310286365c02282111b7b187c0ba4dbb8f760d7c1ae83a906ee0b726dcc1110bf536de6c88037016d36d61b3836d1b363654147813d006a00926d9c5090076185a6d8c7ad0dc1146627a85189b5f013c2c380f29b5b012c08a822901e1027617b81df01330264001809c81a3084c067c0cf001203426d5c1111b21) (ReplayFast.packedGroup 6 0x2ba550c3dd068200ac6ca80291b2207cc02c805b004e001437787ab0f6e0d3c20089670cba199c03c81cd11ba39e401289ab0b360f942908508927321fc26b84bb126a0fb41f783dd005636540148d9103e6016402d8057004e39141dd83ab0ef21e0c49c86f90dfa1c0438182dd1b4a369c17c811d0f4202e46d4856f09f620d442b8b06927300ac6ca80291b2207cc02c805b004e0014000861112721bbc010897302f224a449588dd11c226ac4ae83e5042a02da4b9caed0c3e1834335894d8b1a368249cc02b1b2a00a46c881f300b2016c013800500021eac3dc834f12ce25a44b588dd11c223944d5892b12be0f940bc821515da02dc03d866a926b00ac6ca805900b6015c25e84b909ae36741f184df09ba135c1e583bb0ef224d417089378df21c0c16e42e18c220b843774935851629bc38b82dc85c336a46ce87af0f6e369c42d883705062bc20dac02b1b2a1ba43758169042e367c0da8d9b1d2a367430a8da7027a1c74106831300061c846d282f3107a0b841cc835b06be0d841ee82e912b6237443f8977097619be25f842285c300ac6ca86e90dd605a410b8d9f036a366c74a8d9d0c2a369c3908da5107a0bcc3948727027a184438e8313000a000c000866f07ba0fd4174895b12ba237447089dd12563a240bc893712790ace2c9866a855f24a410cca0713e906d638e86e902d2085c6cf805b00061c846d281b507c60bcc174895b11ba26e410c839910fe3a0c403421980061c741f187211b4a0bcc17481e192be23944b58e5a836b05a41078d99042e367c0638219041a0c4c0da8d9d09ae24d40f0839910fe12ea0f0cd9f1b3a01646cc84d7129a0fb43948727005200ac6ca8611000a000415781e105660b84470892b02f224de57682b78c1a19aa159cd991b3e367426b802b1b2a00a46c881f300b20adc1598b4f15422d64254828509922da45b3898d112e2404507886a86df25bc3258178855f367c6ce80591b32135c4a683ed0e521c9c39080291b2200ac6ca861100b60adc1598005000224dc49c893b120223dc47d8a0f131e25cc26482af12d2238449581790c1a19ac576888106dd2bb62c9861f1b410dbe68f8d0315ee1dfc435833d023e1c5c44187a8855f00ac15b82af000a0d1c1a787ad06dd253625c88770ede1d8c6d48cdb15da33d414288a919e524d60b482171b3e083418983dd10fe12e21abc7ad1c6507960b28d9482d30794189802b1b2a00a46c8835702d207cc0f68e7d02da3a141cc8d9901760164001800110fe391472b85770976032c25f891504b623a44a6416986ae05a418988fd1cf924c638086ee91fb3a141cc893086af05a40f28313005636540148d91000a000c00086e90dd61c7439087271b4a0c5c6cf835703fa367417982e912ba23844958e5d073205ca1abcda500563654308800306ae366c30a8da71d2a367442f82f3107a2cd41748b55094e25745048e5c86af397c49a88e105c325a472d4169862600ac6ca80291b220f7418b82e105be367c47e8e8507323a2c0fe8d9d07c6366c147813d02d20d5a745ce8507320f740158e931b293a1602c8005000600040b9892d11ca244c06585771c8923f60148d9107ba00ac6ca86e90dd623f40fe8d9d07c6366c09e816906b923f637586e907ba00ac6ca88fd07323a3474548fd8e42369437586e907ba00ac6ca8059000a000c0008173125224ac49688dd11c223944ee89691226032c2bb893d1d1223f46cd813d0c2a0d746d38379134720f46ce48fd87ba0f8c47e8d9c927b1e0c43f877e91fb00ac6ca80050c2a369c3d682ab06c20d2a0f2c313036a00ac6ca8059000a000c0008e8502e624a4495892d11ba238447289dd13a2244c06585771d320f7418b82e105be367c72286e90dd607946cd813d0cdf0ec41af41e587c60792155c831106a115c26c8da883cb1c846d285770056365401482bb0556001c43f877f0f063a2433781e5126e24f448088fd13b6268c30a8da70de636c439e87090a8215f42aa4db18de636c274cc02b1b2a00140008e8502e60164001892d11ca244c0658577125623844b4895d06260c5c6cf8e450dd21bac38e872105d236941798d9d1cb63a5e6cd8e95827a0de41f5835c9cb700ac6ca80051cb53a160e98313005636541cc8e8507ba11d46cf8e939d1a3a466cd8e51851e04f47284e8d805236441ee839902da02ec02d800500020f8c6ce887f096a12f425f84d909ae395c6d48d9900f23a343748807100218640ba89291d1f23744dc8e7e9d1b00a46c8805900b6009c00180010ef21e043c185770196243c46e89471356098c1f286b1016217962f28da29d17366c09e835e9d131cec743c6f31c513a1673e839903a60c4c498c9351262366a730c71f0dc124c602c8005000600043dd887f100e18640ba8931125a0bb44728e6112261e042bb80ca926b0e6472e88e112d2257402c805b000a000c000887f126a18640ba8929125a237447289b91226032c2bb87810dd23a0e73f88009d031884312866a9cff202430c863c926b21fc05d802b1b2a00a46c8805900b6015c01380050006000472a8807100a15dc37286e90dda1eac3d780cb0ef20d346d3890f0f061c541b0836711ba36744d5821505320f9405b80b900320cf42f282a7025a0fa60d382dc87cb15442b385cb1b45085600182ed060a)) (q (ReplayFast.packedGroup 6 0x1e4c14c83e89cdb1bcc5764e5f8c7a18e440585a11cbb36a45aac79f1b452bb639e873905da20c422e42e1804e00a46c8802b1b2a18440f9805700060bac17082150e3e006403d8da50cd615c428480b90eb6047c3b687930a7e1894297458d805636540148d9103e605a402c8027000a000c00080c91cbe244c47088e512ba24b417582e1042a05d438f807b0c323694335857115da1a8c14280b889b700ac6ca80291b2207cc0b4802700061bbc01084db05d60b8c170871f05da39d226dc02b1b2a00a46c8805900b6015c0138003000225744708911019a15dc3bb81a716a90b860148d91004e000c17582150e3e02dc2b88da4836b2d9c0f0831d063206f41cc805705c21b9449b81b509b6083425b42e1805636540de83991ca2366c66d8b6700b2163425b84d709be0b84515c3e31b390b8617082831455163601380291b2200ac6ca861119b62d9c0f981bd073205a402c8057000a000c000820d0462089c06481b512261edc3dc88e50cd624b42af807b02ea14242a78e790c32163440287190a7d336e5b381bd073205a402d80030dd21c7439081b5100e20046d2820d02e2202472e84b707ba0bac66d895a9cbb016c00184d71b3a0bcc1738e599d1e256a5b3c1bd073205a40b68059000a000c0008d99041e032448988e5125a05d430c880500ae2d9a719c4bf09b238cc1314b6787b606c2322c3e306ad13ce38a83d9119613cc16e82ff070e0a620dec87f03c20c7418c8e5d166a083c6cc820d02d200ac6ca805900ae06f472c83dd0c8a366c147813d0f761bbc400835b07aa24da322c02b1b2a00a46c88b35041e36640f98169000a00045b385770eee19144ae895f11c22394495896b02f20d3c30c87ab100d19160158d9500523644013800500060bac17186d10db61c7c176834f1b4a259c37e85710f2a39b446e875f1b5227d441888510c89396625b84d709b6137c6ce89371cb20f8c7484e5994ba0b820dec31d063200ac6ca80291b2207cc02c805b00ae009c00280030002126c25283b10756366c0de895b12ba257c46e88e111ca2774488896b019a15dc3bb878316aa39ec1a7834b07c60d846ce845708a620c417683051b4a1c7c74441bd805636540148d9103e6016400180011cfa1ddc2bb80cd122223844b48e59037939f602b8937005636540148d9103e6016c0138b55005636540148d9100ae009c30886ef0f5e1edc73e871f1b4a1e4c16e830305320e1c7364e7d8056365402b800305ce0bac17683e31b3a114c22c838705ba1e4c3cd88569cf71eac3d68930837b0014001834f06960f8c1b08d9d08a60bb418281bd05cd397659a820f1b3208340f081690e42369438e86e9000a000c0008e5d100e18640bc892b11c2257417382eb05e60f746ce84d7096d39763908da50e521c9c3b980291b2200ac6ca86110e3a1ba40f980050006000424d84a507620eac6cd8e5d02f224ac470895d12d20b9c17682f31b3a114c1b0838b06961eb46d34e5d8c3218343ff861f1b42149c29787190032006c0e8866b0d461ae472dc6151035395e1ee82ea9c671abc6d44d1f8762201a5b3c059000a000c00080cd122223844ae8969069e1b6c1754b3582d20164002800300020324550c173126b244c47eca011259078643f8935073207840158d950052364455081f3166a366c68f83dd11fa08345b34d1f896a09c425e4b35805636540148d9103e624d40f08e450aee38cc1068e8d11f92a8649a839903c205a40148d9100b2016c0138005000600046cc820f0192243c48988dd11ca26ac4dc892d02ea186449ece45100a1de4403857710121e0c37283e50a1217746d186ad0c8124e64788932926b21fc0f08e85041e36641068169005636540148d9100b2016c02b80270006000468f8d9b126a0f747228b3512721de42bb8b551b3a033448888e112d20d5c73d89319262369a49cce450aee24e20f0c87f0e4236940158d950c221c9c374816900b206d4106820f1b3207841cc84bb09ae137c6ce8da910ba20e41418ada83c300ac6ca86e9036a083c10687211b4a1c740b48059000600040f08d9d05e60b9c4ad895d0c2a23744708da713ba244441e80cd1d1215dc49e41e19b321c7437586e9005636540018e9509ae366c25c83dd03c20baa0dac16900b2001400180010192244c472892d02e605d41cc8619100d05a605d8169042e083c06381b515410d5e0028356954300ac6ca8d991b3e08341898aa11c66366c43f8b669c670e640158d95005236440f9805b00ae009c43f8e45166a1de425e84bb16aa0f7425f84d709ba137c71986e50df21c0440d88009c6736a46ce8783005636540148d9100b2016c01380050dde1eac3d78da706ce20dc1a6896711ba25dc4d5842307ca0bb42848e6d0e2e17743d44aa19b32367c1898aa11b3621fc68fc02b1b2a2d9e30a8b6699eb24a466dc8dd16d326e431e4b67851e1eec1d88b350dde200425d86f909be206a550cd991b3e0c4c0158d950052364402d8057004e0014000887f126a0f7472289390ef236743c18b3516aa2a8437286f10dfa1c046d28da7107a1eb41b3834f12ce25a446e88e113ea24ac3e48179101218643ff4b5583e60084145828d15e22a0c16e4aa1954236625a7c9f50f9d2cd61d584db09752a0e38b87150f3618545418da91016369a578c11d066e) (q (ReplayFast.packedGroup 6 0xc4c106839d07ce05cc74a82e2945b009c0148d91005636540f980511b2601dc73c810d1b42016402d8057004a1bac3768a2d0a7e2a0c38c87770aee3a626eac28f1ba93a764318005000221fc4398d9f1b5208441ce83e7098a05cc246892d1402261a737c02b1b2a057c7374e9980b6001c00280010ffe200430c83990a2e3a7c0bc4e6f9b42366474c8d97005236440288d9300ee00ac6ca8027004a0a3c37386eb1b361844284860d0c3e39bc2cc858b0d8a18b46d186ad151d39be02b87770f021c5c737853f0e3e1e5e3cb8da49d33365c0288d93005636540148d910aa2159c2b88da31b4a3a6409f813d0276366c74e85770b3207846ec871f1cdd37660148d9100a2364c03b805900b600146ec87789d3f37ec4974e9d8056365409e8d9b00a2364c0148d9100b6001c00280011d36367c108839d02e624ac49788e111d225a44ce83e7069e1b6430f851a9d3704ec09f80770642391407c823f03c13a660148d910ae236942b38da30aa2365c0288d9300ee016402d8027000a009414786eb0e3e366c73787810ef215dc6ecc7830b9626ac46e861f1bb139be0288d93000a000c00083130642367c1f38211073a39bc1754e9592ba28244954e93819a3a364d58e8b940e243a742c31301913a0e31e8e7d932e39de50389b890ef36a443b8d9e9ccf033472fc90f11ba386272dc6fd1b4938664dc864093af154435685c8933f267c37088ed13ad2d5637386eb0a121ddc38b828b07c92cd646e862b93ea1f1a279c60d03c105a6356863880a300ac6ca81691b2e066c028423d9b3a0de46cd405180a2367c6cc821304790f960cf82dc847b01446cf81691b2e00ac6ca80590006000418b80c907ca0f741f38d9b076e3942028c02b1b2a05a46cb819b00a1014e3158da080a301446cc81691b2e0ef40158d9500b2016c001800110fe08f41ee83e501920334106857700a6186431586290c4636842be8da309e61ddc3cb879f1b4a36a438f86af05d6256c4cdc8dd137218e2279c87f00b61ba459a8e591001014e2bb8139100e20140cc86e90f5e067c02987771b421c542be8b5510350f960158d95005236440018e66847b21fc02881691b2e0ef40158d95027200a46c8805900b6015c0138003000239446cd83e506320c7411e820d096e28ac27980cd121e244448988dd11c223944fa895d12d2266c7198807100a06643d587af1012014c6d38da10c8a14646ce86cf0dae07f426c87c705ce36a417688351c323692279c57709e618ac3148da10afa368c72f87771cea1e743cf81b510020f6472d4a2b80f207b40e844f3900e13cc2c6c6e90eed08f61f28319005636540b48d97077a39446cd887f00a2366405d80291b22016402d8057004e000c00080c9121e244448988dd11c223944a389691336163471988070dd21ebc5158da7096e191411a823d1b3a06d40fe855f00f639d40588583025938ce00380010c3218ac28b8da0945701643d78e331b4e19146ce458d80b2000c02880010192243c46e89b910fe36640b48d97077a00ac6ca80291b22016c2bb858d096e08d411e8e5f0eee39d40da88071002186431588091b4215f4515863e836b1edc3dc81b49ceb157c03d854e9cbf1ba40f08623100d16362bb80590006014400080c9122223844ae890f11ba251c1f2831d063200ac6ca81691b2e0ef47288d9b10fe36640148d9100ae009c25f82630b1a1ddc279862b1b4215f4515c6af1cb913ce40388050dca1bb4279458d80b2000c38e8e3314560baa1f2c87f02d2365c1de858d041a12f2028c1691b2e0ef40158d950052364402c805b00ae009c0038001062621fc2c6820d018e12f425d80510c3218ac31486231b42145c4cb899911ba23844d589b912ba2cd472287790f060f945b385090dca200466dc8090c792d9e38b85dd0a7d2cd61ee802b1b2a000c38e872103c20ba46d283ed127b0bcc6ce458d9b3205a46cb802b1b2a00a46c8805900b6009c003800300022cd449e86190c5618a43118da10b1a21fc2bb857d1c8a1dfc6d186e303c2159c03c81c5016217cc284493d90fe05a46cb83bd0052364402c805b004e000c0008e55100e15dc37480cb121e23744d589b912792cd643f81691b2e0ef40158d950052364402c805b00ae009c0038003000212d425e8235047a014430c862b0c4636840f08e450aee163606585171226136e500899a83c31c9c39481b58c2219aa028c807100a1b9437486ed0ef20cec2798051054d05a60158d9500b2000c0008169036a367c10b80c9166a24541cc839d11d2366c4c4828f027a1eec728835b07ba0de46ce81e1092f218c24784c307d321cc6d441e1836a367c10b80050002016400181690192244c472892d02ea186459a839d1b361eec1cc8806837b08340ba41b590fe078418e83190056365402b8b67036a069c49b41b5836a0f7466d8b6709b606f4170c7bb1b3506f65b38cdb036a0f7426d87af1b4e00ac6ca80291b2207cc0b48003037a3674322896b11ca257c17582e305da39da0dec1bd03c22d9c66d81b507ba12ac24b84db0f5e369c3dc87b70f561bb401380291b2200ac6ca861103e60c7418c816900b2016c02b8005000600041f6858d02e20b844ad895d12be237447088e513722774488896b019a0d342bb83610eee1e0c72f83e91b4a1c7c73643e9860a) (ReplayFast.packedGroup 6 0x18e46e187830d4a235c271893c9d7b15c46d28da7000a000430c8e011b263af446e89291d8e3b146cd4ec7939e3ada75ec6191c02364c6d3800500023aec75e8ec58f763b0e40383b11b3e3b0610b81729347268c3e84ebd9b4e15442b88da51d6a366430c8ebb13ea26e44d58e011b2607cc2b7855f004e366c3d68ebd09f214b42938019003615dc2c985c70b921e0c07d80af000a00040b98641041a085c4048d9f0ffe137c3db81b511a228ac21d885e9d7f0d843e64ebd8de6001400086a50c621f1c0b987cd106220f410683611b3a138c14480ad08b93aee7008d930ae236940018001125624b447088e512263ae46cd87bb100e0ec46cf821709f2149c2bb831701a53ae64e88eb7800e1c7c6d84eb5800a00043568e850c3205e44cdc99b12513a1600280011c02364c1078e8502e626ac759ca07125138060278e009d0b00140018001041e04140b985c90ba224b42bb878311ca1dfc4898e849d6304346c94eaf8ce61b0a756c8391d570bcc3a04ea98d5e18fa753c6f313ba3a9638f87409d47001400081789d43074c0fa809905ee36726fac58b0f3e1dfa07bc0051be903d607a801901ed3a7e379883d05ee07743a0809913ca242e4e3890a9d3b0bd47244e9b800a000410881749d330f7c1ab4e87909a138c46a4e498e3e000c173873d13af256c50389dc87cb15142a1878080b724d4069405980061c741734057926a032a028c0030eee1dfc38e831305cd00ae35587870b8d00a601380291b2201446c9805b009e00ac6ca8e491b2e04e402b805900ee00944eb861107c927067378da491db23b44e04e6f8e461bba730c1b107560f6c4004e4980a2364c02d804f0052364403b802b1b2a165c7248d9f064203e411b823f09e63912724c05b00a2364c02785970a5e1864013802b1b2a00a46c880771baa366c30a8da70f5a00140008e33873a0f9c739817887cb368c0cd8d990d5a0a34145804f1b8e165c29b852f0c4e1b14518810f07c938ae02780770b2e0f9c07983211b3d38062cb852e9bb33a1c39e4aa991aa36a2541cd93144f13e46e349b191ae36a225dc077021a07cc0584111940e265a02dcda1005236440288d9300ee00ac6ca805900b6015c01384bb0096365c088887f10e621f46cf8da91362366408681f31cf202c46d185710ade1aac6d286c316061e1c6ec8b1c936308442628059000a000430f86af02ea098c15bc929140e251a112c9e9136104466d080511b2612ec0258d970052364403b802b1b2a016402d8027000e00140008111021a07cc058855f0ade187c5138d9f056e08942bb8517133a23a4497817902ea12142408adc856f009c0158d95005236440f980511b26012c6cb861f144e367c0868077016215c46d280af05da154473c8da300b2016c003800500060004189871f05ce256c4ae88dd11c22774495899902f205d470f851708d6121439e8b010b5a0a1c59142258f0203d43938225045e0ada513c0291b2201446c9810d00ee009c0158d9503e602c42a88e791b46016402d800700020c8411680f50aee145c4cb88dd1356172435286ab1c920a220b2c0070de63982088c0511b2612ec0148d9100ee00ac6ca8057004e289c541811101b60592541c07701b20592513c0511b2612ec0258d971b3236840148d910aa2159c6d18a83005236442b380511b2612ec0258d971b3238046cf82111b42016402d8057144e03640748e2b155138060288d930976012c6cb804d003a36840148d9100ee00ac6ca8057004e0c8470081110aee036c2cc85910b1602c405981ed036a13cc74c86ef0ef21c5437e8703066e0b7440c87a8822301dc3c0877f0dc6142438b853f02220592700c0511b260c846cc804b1b2e00a46c885510ace368c5138a838aee016402d80070002187c35685171c021722513c0511b26012c6cb87810efe1ba43c180291b22159c6d1855100b2016c00280010c3e1ab42e889ab135e23744728929137a05e431f86c98732202440044bb805236440288d9300ee00ac6ca8059004e289c09c80250c22066c25d89d710fe21cc43e86c893af01dc088856702cb059405846c99b32367c6d484c51b461b243588a7b14620ce41eb84f08977366401380291b2200ac6ca80511b2601dc5138139004a1b9c30886ed0dd60a341458dd51b36368402c805b00ae2a0c2bb85990b16368c25d8d9f07ce38cc46e89ab13ae14243628b670d5a1de40708a3093af162c6d1857713ad38ce002800112ce265c28c8e330db2201c5aac399069d12ee1de83210472200425d87790e2a067c19d82dc950700a46c880511b2601dc013802b1b2a289c09c80250dd60a346ea8d9b00ae1e043bb831306420c6c3c18d9f07ce2a0c5aa4dd98e2e14fa541c0291b22016402d80030aa2159c2b88da31b4a1c7c175895b11ba26ac516c6ad0ba1289e013802b1b2a00a46c880511b2601dc6ea8d9b00b2365c5168e9d10fe21e443e8d99021a07cc058855f0ade289c012813f827e04ec3354a279b36365c6cf839d051a289c0d383c0945b36846cb8027005636540148d9100a2364c03b80571cde04340f98e79016202bc6d185510abe0bb45168023027e04ec54185770b3206d40f086ef0df21c0c6ec81a706360c7c16e4a83804e00ac6ca80291b2201446c980771baa366c002800300023a6c07980f11b3e)))) (q (q (ReplayFast.packedGroup 6 0x366c147813d0f7639441ad880106c2202476e88dd121e367c0138e171b26013c6e38dd509f601f46e9872707fd3b7637989dd13ea370c3e44edb8aa236943798d9105ee20f475289e111ca27e44ee88dd12b63b546cd87bb13aa200436d8ed790121f1a76ac83d0de61eb476b4165800e0e643e08d911b463b7c6cd839d1b3e0594426c56d109a23744878ded800600043ca87210ef21ddc18983210aee37b2426cecb109a369a766c7b70e4620ba712cebf1b2521364fa884d09b2000c0008da30f2a1c843bc88d50eee0c4c19085770b26364c36280ff019a38bc712416587323b7c6cd839d1b3e3b2c6d387ad1b4a059476689dc82cb0e647658da71b4a36442a88ee71b361eb46d28d911db63b540b289649db713646d2855107ca15d433986810cfe235438f87831db93b5600183130e3e0bd417340078f8236446d180071d023692767c7bb1d913afe02786250b2a14ba75bc1f51b313a0630a8da70dfa000c00087950e421de43bb8dd3062615dc2cb8d9b1b2603fc066890f1222244c46e88e111ca27d44ae8969125a3a0475e8d989d0338946d88d9c9ba70a3c6e94e258f2a1bf4001884d03ea138c70488d105da3894171880905ce0f7436d8ebf08ad38a61f182e893ab000c1d88e5113a30f7417449cf89c63a041088d98800f38a437989d111ba243c4ad89cf000e367439589a313a936c600287ad06ce0d2a003cd910006368c75b8d9f000e366c147813d0f760de41ae83dd144f1c7c17a82e8800f001c00180011b62289c38e8d9301fe085c06580c90aee0c4c3c04eb79d6e3b0e6cd8a83876239a24eac6790ae927463798d911b4615444ee89d11b3e27546cd8ee30f7604f4147800306f20d741ee871f05ea0ba44ae88e112222a0c70bc003000203fc70b49d58f5a36440028da3144e364c07f821713aa3772740c4bf09c63664356826293ab001c001800112d225b447088e91222275406580c91b6215dc189871d0f0127464fa89dd0de636446d185511dca364c07f8ee71b361eb47618edb09b23b3c3d689f512061bcc00280011dd20d847408eb70f8e3b544e84ee98f5a0014000834b0f9a25a476ac6331da93b9e37983b11cd23b8e6ce82f7107a3a92761c9f513ba1bcc3958d910aa21eb47618d9d05ee20f41b389a30e861f242ba8783101219cc33f88ce9d873b3c26c87ad1b4636442a886f313ba3b946c980ff1356240c3958ee706c23b8c74086e91d6e3b0c4e98d9911ca3a844af845708a619fc17685750e86150c3c180509dcf27d44d587cd0f9e202441888d111a61e0c35285d09dcb165c190877f05ea1e043c1871d0e793b8e76784d90f5a27d448186f31b2200140008da30aa203fc74087c710121ffc30c8eb713a23b56470892b02f13b3e3d6800507ba0d3c4b8816582ca23c44ec4e8190620aac22a81d305da02625b4c7bb0762394440383f507ee3a024d1c5510a8a150c1f2877706261e0c1798e488f8300140008da30aa215c42af856f1b4a1f041cc8ecb1b4e2da42988dc71b26268c46e8929139e3adc6cd87bb100e186431286211d8a3b3a4d1c53107323b2c6d386f313ea3b546cd828f027a1eec1ad880106c20de440489a29dab27d46e38d9307323b2c6d3800500023b8c30c8ed51d6e36644e8820f11c224ac0ba4ee387323b2c6d387ad13ea27743798003100a202475b89d30f8e1f34472871f0686257c771873305d13b8e37983990e7220f46ce81fd1dba3b866cd8edf851e04f43dd837906b53b763798739107a367439e82ed1062001c002839d0f5a36c46cf89d509b223a4736845912da0d841ee834c9d971ebc408880096d315c46d2856f0abe009c00280010aa2369c76586190c4a18845b488dd1252273c75b8d9b1d6a3b146c98ecf9b3e085c0ba4b699d9618641cc89b913ea3b3c6cc8ed51b361eec400880916d13b5631086250de60e641ce87ad1b3e3b543db81b5027e3b4476dcd9d1db320f476bc3670f9d3b563d6880110123b5409d813f03c205944ea88e912da19146ce88411da53b5637987c7106220f46ce8ed10cd60784769c3ef105d3b461138a2b87da28aa767c61902d13b2e1cc8e01100e20146c986e90f561eec4048d9b073a367c7658ecd91ba273c0b24ecb8de626ac4fa8ec31b3207cc26f816513a6275447288e912be25b43228d9d0f8e20c43e683610686085422e4ec38d5a04142e885c90f0615dc3bb47c18c2a1f0275cc00500023af40bc8d930c32013c29647c19b461f042988da70ae2369400280011b8e364c75c88dd12523b1c6cd81790f76001400086191d853af600280011d77083c0b94eb99b4600140008ebd02f2369c3e089f51d72366c4ee892b1d7623844e885711b4a157c2b787bb0c4a18847648d9d107a15440b282f31b853b2609e828f06f20d741f883f30cd53b161d88e5107ea0fdc3354ebd9b4e368c3e089f51d72366c3dd85311b8e364c00280010c32201c1d88d9f042e3aec0b94eb98ae236942b7800500023ae4470892b02f21eb42988dc71b261bcc00280010c3218cc29387cd02e61f1c1b08367042e36746cf81fd05560fbc1f689729d6b01dc0278dd48f83369c00280011d7a1f0446e893d925205e23e0c7c11d45043603b810d009e165c07847c18aa215c46d28eb51b3224ac47089d113ba26e43798b691012059436d87c10e72) (ReplayFast.packedGroup 6 0x33ee36c86cf000a327e1a58be592ce237451bc9f50f99259636b86cf0006117422b8aed05da0f744f3874785d21026478896487171bec428838b0fd1001e30a8007146e320c6d18da91b4e2f944558d9f10161aac4318c9f1b3a20dc26188ad142e23744b38e991b360a3c3dd86fd0dde1d1c2044c9f9b3e327c1cc839d1dc1327e40586ab172a327c653ca930fe62992455cda91b4e202c6d186ab10c622aa64fc7210dfa1bba641c6931d5d2f9643f8006972b1fac3fc8cd2915715446d287870de620d44558a1911c2277c38f87388f5f20443d7838b10921fa247fc8ff127d2dbe1478d9a948f1b8c6f483ff039e375251bc873000d128675a8d9a879325745048984870723744ad8ee6800f185400341ed83da36421abcd9f1cd2366a003c0071b52369c40583571b461aac1e483990ada116c30686fd0c4a3abc0468d9d106e0e0c4008d870f6e216a1c1cda71b52367441b86ab0fda10243a38dd30dde366c250836714b502367578da31b521aac6d3880b0dfa15c46c8856d0aba0e6476f8d9b073a367c766866b16de07bc1f687ed07062e543aa87470dde28dc0468a46972b36a43558409952a10221c1cda90d5620c41c187210dde2a444438a9688b7368c6d486ab1b4e15b41cc8807100a1eec3db8d9b08b6367442d883706ce12846528c9f0d861a540b88b9489430f541c782cf1035116e1cc88070f76366c3dc87b70f561ba4372880508b60f6c40d87191dfd116e1ce8d9f1b4636a43558da7101615c46c8856d0aba000c0008eaf0cd607bc1f6845b09421d2c70087770ef2364c2bb831301fe0334487891111ba23844fa895d0f8e1b4417583430f9512866d48f031b1633ec1c1889506861d64694843f1949116e1ce8d9f1b521aac41883830eb2116c443889f1afa34ac3bc817109422f0a22dcd8519ee222c1a18d25087e32821c1c74d0e2a0e0c22d43c9800e36a46d3880b06ae368c3558be51b3a20dc1e486251d5e1bf46418cd319aa29943f68e3c99071fec3fa8a931c7a361a1e4cda7000e36a45f28d9d106e0d5c6d186ab0ae21bf42b683c9100e20143dd87b71b36216c1b38cd519061b0c34883d51e0a149a1e4cd911b4e36a46ce88371016368c3558ec70ffe1eec3db8d9b10b60d9c6c38ca70d860f241c78ebf05920b346c9812901fe2caa5f2c0071b52369c40583571b461aac2b88d910c1a1bf4574862516a73abc5f28cd316a629943f68e6e97cb3abc37e8da31b521aac3fd87f516de2a4c7374ae997ca367c6c886fd0c1a36a46d3880b1b461aac77e8ec7100e1ba43db8b531d7e3c1c6c98ae9042e1e0c5cc869f0eed3bf66c8860d0ffe1ba43db8efc9d8f0f3c3f78ec697cb36443068da91b4e202c5f286251d9a2d4c3fa8b6e9d9b0fbc4228ecc97cb36443068f0b100e201437487b716a63afc7838f0915d3368c6c88d9301fe36a43558ae919a21c5470182d710352d4e2b6855d1b4636a43558eaf0cd6335c0f78b53011a2f943aa874d19aa221c6684f0b9b4e364437e860d1b52202c1d58ec70dd21edc3f78efd96de3afc77e8f098f06164c3bb4efd9b4636a43558f071b4636446c980ff163e3604701804900d614b25b7c56d0aba368c6d486ab1d5e19ac6c481ef16de023460f87550e9a361c4438d809d8f1ffc40d87190a5a0074204c7210ddd0d5e30a835681e303c46c943579d8e0e640038da91b4636943c386ab004e05b477e83571b3e0e746cd87bb1d6a394440388011b26189478582171d5e2ef40e5824a86af001c7638da91b4a369c41a880b0732368c3c386ab0aa23c246ce83571b361eec68f8e51100218941fb8f0b1d5e21646c14357906a1bcc3d683670f9227d44fb89f911ba23844728967143227841ab88af08123a92784cefd15063c246cd4efd9b5236946d388351016368c3c386ab1dfa3c046c38f0b1b053c266d48da51b4e20d44058da30d5615bc78486251d5e3c343db87ed10ae361a786cda91b4a369c41a83991b461e1c35588011e162a446c18857104e209467b86ef06861c4465083838706206a785c7150f520b4440d4f099b5236946d388350732368c3c386ab100e20143db88571e061b0c783c69109f2149a781cd830e2a0f6c40d4efb827a366a763c6151d8d3bd677b89dc9d8f001c6d48da31b4a1e1c3558da7106a3c0c7638d9d0ade3bd44308d9b1df61eec36186910d9a189429387ff034e3c1629b881a9e0736a46d28da7106a368c3c386ab1dfa3bec780c6730d8619642ba4efb9b52369c4058d871b0633541e78efa9d8f202c6d2855f0ade18347638d9b0f763b2427c86251dff164c2934ec7906a1bcc76387ad166939de73b89289dfb19fc2ba866510ad3bee38a881a9df31bbc00e852e9def23744b34d1f8f76347a77ac8390de636c41b3880b0f5a3bce4b887c911e227fa113c2271b313bc647089bb0c793bbe3ca87210ef13bb6500896a9dd707f46c84ee9922a27a44c44ee780063b9638f82f305d13a9e41e82f31d4d278e47489e29dc7277439c4edb9dba0ba23e0c2e902cb23a44b04007804e1f0400383991d96369c0b28d9d1db61bf46f68d9f1bd20e746cd8e511ba6375439181cf07fd37b66c8856d0aba3b2c6d38da316d237b46cd4edd92d628044af4ded9bda244447089690c893b6e6ce83991b22368c2a88da505ee20f476d8d9f073a)) (q (ReplayFast.packedGroup 6 0x27542af82f71b21016e6d38da51b3a20f400386d70d9e000c0008da302da154402d81f50cfe217c32d86650cd22094413857503e60acc3c187770ef215dc2cb83131b2613946cf824b042e2e6c59980d30822246471e874089cb2da426f8d9b11ae0de61b3880912790ace0f9883d0dae1b3c39c89dd11ba24a44b38e2b1b6203ec6cd8cfb1ca2374c27384e5076a069449b41f59b4a20f466a80f70f06233c46a87f509be38046cf8d93042e09c45e040f79b4a20f436b86cf0aa21ce44ee88dd12ce36c46cd87bb0dae1b3c39c89e111ca27e44ee88dd12521b643e388090ffe1864751405b9b4e36946ce883d000e000c0008da30aa2366407b867f10be1994412857503ea1e0c3bb87790aee165c1898d931d7a083c02d429d91d224520fac83d0dae1b3c01389330e7204144ee8d9311ba3ad44b38db11b3503de6cc86d70d9e05b466a83cd036201b40348eb91a9e2c8449485c311ba3b8a042cda1000e0aa46d286d90dae1b3c0138551056619cc47b81f50d7225cc6cf8085106221044618a830aea18343358079050a03dc057896705da23744ee874081ef3b3c6cd83e701ed021615489731b3e138c35c81f50ce6369436c86d70006368c042878311a2202454185750c1a0a741ee8ecf1b3603dc4b588e512be0854174845d0e660d8449e429d800a115c22c836106f2366c1a583e712da059410a408589c607d412684050db21b5c367814d000a15444b2836106f2366c1a5896712d225ac46e88e111ca26ac4ee891112be1ce439e883b05da11641ee82910dae36840148003010a00bc14e88f9119223ec49d81e716b639bc5b84085810a385c2e88d930a62371a14ec2910dae00a4001802f11e623e448088fb13b624ec0f38b5d101a1c2414e82ea96bb000c5ae8b731cdf11c417549738d7219cc4b988411186327e54189cf8c1a273a541c5450a861dda4e7c575027e3b4433549739506366c26c81f51b4a1b64367800512e61e0c4688809139e0d8464f49cf8db21b5c002800308ba115c17683dd131f3b6c1a749739506366c36c86d70d9e00142a8896506c20d2c4b388dd13ba1cf4176860d08b20fbc1f6866b05ea24b62af8d9091ef368c6cc86c50c4a1a4429385311d090ace6d28007004e368c2a882b31b3e24b44c7897309c6111c6cc88f7125223744a389cf01f6041c0828b359b22364c03b80ae92e715446d18da51b3e24b44c788410cfe20c436c86cf166a23dc6cc8cfb01f638ac3c188d7101225cc1b08379127a366a4b9c8091cde366c147813d0f763b7c1ae83f11d461fd427c89730a4d39be002862b11ba256c4b3834f07ba114c17680ad00a2150c2ba4e2b8dae1b3c00280010e72277c47089ad0ba2173429885770a4e37a630c8178966b1b6436b86cf125223744ee89f50e721e0c76b88d6925b074c0fa81fd1b32364410888f7020e24b412e88e51295263e36c8027000a263c2718d9911ee24a449588dd11c2251c4b489cf020e04146c88d931d6a37746cd498f8db21b3c00288d31afa20241b08379193e366a47bc00500021a1610881728567369400386d90dae1b3c002855109b22a0c6cd82b3106219fc4c788f71012235c3c1873913ba23744b3834b069e0d841ee84531b4a1b5c2a886cf0e72277446e89291b462cd46cc8cfb015a1a1267dc00500020a245acc20d02e52cd636c80050dae1b3c39c89dd11ba259c1a7892912663af407d81071b2638ac6c848f79506366c36c86cf127a0d8447b498f8cfe20c46d28da30aa207d40fe8d991b2215d408385450a8624cc3c1877692671b5c367873913ba277c46e88e1125226b475c85310ba123de47b8932927b1b6436780051de60d2a10cc21912cd24ce2a88e691d4923de5418d9b000a0bb422983dd069e2cd44b348679cd21ce2159c4d91b4a001c46a878305661a040fe86859b2215d4268c6cf0aa20f941898e9c8567136446a87831506366c22f840511061b6436b86cf029a00a400285511afa0d841a5896712d2237447089dd12561ce439e883305da0a44306845907de0fb417a82ef1b2200bc2b7855f11e623d4335890111ee1a1475f8a0f131e364c4338ebd099a34aa154cda50dae1b3c6d0800500020acc6cf82a91b3a20f426889dd1cde2374318893c89a320f42a88eaa8553368c3568d990d4a369436c86d70d9e05346d08003000215440fa84e3126633ec1548d7d106239bc39c87830b8a1ddc3bc85970626364c3e3821701923a2c4fa42a98aa236946d186ad1b32138c49984050d521a9444186d70d9e00a42a28d7d106219fc73785750e721d0404187850f1216b4148802f11e623d447c890111ee23ec4ed898f12761c240f382a9053a13445a2877316b133ee1b0837919f6366a159cda30d5a36646d286d70d9e154426f89330566367441e8e6f1d550ace2a88da51b461ab46cc84df12661a9436b86cf029a07d45418d9b19f637a41b08d7d106219fc420860d1cde1ce43a0878305da114c3bb83ed0a860aca737c6d90d9e39a64f088e513f21f1a499c6a50dae1b3c0028001101218c446b88d302f21e0c41889330e7238f647889e69bd333ec1b0836906c615142028da30d5a366426f845f0d521a9c35288831b4a00a42a88d7d0cfe15d4041802f11e623d447c890111ee23ec507898f127621ac26581e716c135f646a878312c9) (q (ReplayFast.packedGroup 6 0x158e2b18da28abb15746d245578aae368a2b2cda30aca36923a4c7491b4915ce6c885731b4915666d185591b491d4e3a98da48e9f1d3c6d245eb8bd6368a2bac0830e5616742ba40a7814e36422b0cda50ac236422adcd910ab6368a2b5cda51b2215ac6d14b2f9bce36922b3cda30ace36422f4c5e91b45179e2f38da286231cac041840506210c3e3958083080a0c3a186c0830e56101418647018e02369a574cda51b26376c6d1435d8f6a005c00a83dd07c20d741bd8d9c8d0b04cc3424a47802214aa077c0ef1b250ea61d483b505b928ae09a836b124e268c0ac4927826a1eb41b5834a91e323c44934a0b869623764b388dd123a055a4edc36106d60d6a1dbcd97076e366a0ccc1991b2d2756449888d1ac21cd460f418d831a365a467c8cf1b51273e41e88fa93473bdc48e497380ea0b9a1fbcd9b07ee367a1adc35b1b352596020813312ab083c0ba49538752366a49ec7490f51117622e8d9c9277061414449338e3e3ab2480c399051d23ee3d6813506d623e63e788f784320d3247ac7ad026a0dac3e788f3801e27d450388da893312646cf48e98e3e1cea43dc71f05c91e7e1ae8d9a8a5f14bc6d047618f3e36a2255c4ab1b3d0ece1d383b305b91d7643d8d9e8dfb010400743058e261c5c3ad420b806e1bf4284412b9b3a0c146c8412782560b4c09342058416195410244cb8ec21b8c3ae42b1802a007c05740e989960ac426640e381d2038c01248e587320e7477d828e91af187c46b8da08097012c03b802491c31ba43ff479f8f3e1dda46bc6190a5d235627a85770a2e010c2c58d92851f0e746cd828f1c3522ae2a1869d0cd521ce0cd819f09d1219e3da87e8909b21344338b4908de2cda433c47108e62cba426cb61168a121c598455f806e02c4144855f0d7219aa406c1cb094e0ffa1d8c3b106b11f0616782d506111eee16682d306111e161e681ae8e471d9437747098e12363c44b8d808e13229c4488d848c2b083407a8d930c2a2b5c0638b168c2b030405f8c608ae3176c36145299422250205bc0b71b2113960208eba89bf22244438d4a89b3083411c822b1b26366403880fd01951346368845b80e60ba2208c5291b25016e0a381490cd5001e6d0800700b50e0e14787b50ddd001e30a8006853f0334046c91111c2257417340079b4e001c36c86cf070636a4405808d1b3a20dc37e87211ba6366c1b3829e811b10441cc8edf1b360e746cf887f07061044306845b0c4a0232208cda7070636a44058da30d561bf42088c83172a1c8465386ee8823368c6d383831b521aac2b88d910dfa202c57486250c422d4a1c1c873004e0e0c1cc84111b3a13446cf839d1b36394437e8dd30e46291a268c5711bd910461c183991b463b7c6cd839d1b3e15c44268d908707368c2b88e811b21016e30a805a85531864404863e83eb0a34377413d941226ea07bc4d91b3d016e07b805a821b1a9431d40f790e622aa042c10d1b2500be01782bd11ea282c4aa405b9b42016c2a88da31b4e36946d48835000e1b64367880b0dae1e1c433405b9b4e36946d08007004e368c0b6805b073202146ce883d01ee19cc09e86590cca199c2a1854710be07d46cf839d1b361eec6ea8801100e013c29188c91b26092c10b8bab177216a45e241f5907a1b5c2a8838313ba0aa446e8d9b12b607d209ec6731b4a20f41cc80070db21b3c2a8813d107a2da46cd82a907071b5c3678eaa85530d9c36c86cf13c223944fc87ce81ef369400380f71b3a1b3c4d140f79b4e36946ce883d0732001c36c86cf01ee04f66cf839d1b360a3c09e87bb06b60d7c400836107ba20243e4838313e903de6ce8da71b4a001c6d18551055219fc07b828f027a1eec1af83dd07063a9a154cda71b4a367441e80070db21b3c6d1855116d2366c1b380f710be1edc4008809053f1f244fa88dd12ce191207bcda71b3a366c1b3883d0db21b5c36780f709be2354469878310121ce43e489e1052328044fc40f79b4e36746cd836702da36643568ca507a606c4166838e810b016c1cc8da11dbe366c1ce8d9f01ee19cc0428841117e230c4028625193e1b12042c00707323b7c6cd839d1b3e3694148808483fb23c448c40858ce607f435c8085139d07f633986c50c4a3c1a07bcda1000e369c02d8da501ee07f4148c55f1b222a0c3c184d083fb210433f88311b4a368c2a8857507323b7c6cd839d1b3e0e6c14f86d90dae1b3c6d0802903fa1ce43a087850f120a4438482bd13b628444a941fd8c1a27744f088dd11ca24a44fc81fd1dae20120fec005000218643128175027e19ac1068a2a81ef001c1cc8edf1b360e746cf84d91b4a154446a860d01ee07f4340856f1afa36441b08387055103de3c180f683fb136446a87831b4a1b3c2a8857503fa10441f783ed0cd618942c98e5509561a8a208c459096a0bb41898e488553104422c83370551104636c86d7000a000c1ee834d056725b417a87c085530c2c22c40f79b4a157c2688d90810b1edc3938ed280b7369c6d28da1000e154415480851b3a20f402d867311ee03dc3c18a830aea10446cd82b310be20942818dd28567009c41e84111b363ad46c98673000a00042a882b31b3e085c27288dd125205ca272c83d0dae1b3c4ee8eaa88231b6436783671b620de64b388dd169d0ace5b484df1b360de446841f596d2) (ReplayFast.packedGroup 6 0xd04202845f07f5020604180bb0101052e0b68341029a052a29dc53b1b4536ae6d08d931b5e368a185c0830e560c2a42bc8830e561efc42b4859910610143df872b10b11c963928da48e431c846d24d8f9b3a378c6d245359b4614d46d0449d893a367a222c4451b39111e2238d9c885b10b46ce44f19106093422f84f09197232c6d448cd919a36a2221c4431b3910ae2158d9c8947128c6cf44eb9106117c20284ea84d709ac6cc427184e2366213cc2791b31127e24f8d9e89a736742698d9e917322e46d4443188623672274c24d08be101427444ed9106093422f840509d913be441845f080a0934277444988923672143c2871b310a061408d9889af36746cc84d71b3d10be2178d9c918f231c6d448c1918236a2144c2891b3117fe2ff8da28beb17d46d145f78bee368a462c8c51b51236646c8da8909f36a44278d9c909736944258da88f371e6c6d448b5916a36a245ec8bd1b51138e6d48d9909c63672408cda91022369a423cda91b4a211c6d34817902e36a23cacda90f2a36926becda91c16367a07bcda901ee3672652cdcd1b511e966d487a51b4512ce2598d9e81f303e46c946b99b521ae46cc46258c4a368243ac8751b51189e6d086271b2d08ee6cb823b1b2518a63148d96910322046cf423f9b3e08fc6c946b79b321adc6d1422f9b3208bc6c945898b12368a35acda90d6a368a430c8830f7e1014395886090bb220c395840510b9185e0a687bf0c2d217e39584050f7e217a06ec0dd1b25036606c8d9284eb09d46cc426f84de3662141c2831b310a161428d98824b02ec041824d024904b6126859d017604b2097c0830b3a09340974127849a020c2ce80bb024d04a605d859d010604a264fc0bb0106167470145e38bc6368a08ccd99023236422efc5df1b4502b60568d90814302846c845f38be6368a08fcd991b46047c6c84c619b2636ac6d1411b9b22046c6d140a38146364206bc0d71b2512de25b8d9e897b12f46cf43ff880a117c1ff440388be0d0420143f98682117c20283f8841310140a6824d04110ff622f840506820ff22c8c5911b2516662cc8d9281db03b46c945938b2636822cdc0bb0a1616742cd40eb81d6364a06fc0df1b25036e06d8d9281cb03946c940e181c2364a292c5251b41147e28f8da08b0b36842c28da28a4314846d045979b42165c6c945879b42368c2c38d928b2b36842ca8d9281e703cc6c9435f86be366a1acc3591b3512e625c8d9e8efb36a43be8da481eb03d46c947dd8fba369a305c60b1b4d057e0af8d948faf1f5c6d347e58fca369a3f0c7e11b4d183e3078da68c2736543098da682d705ac6ca46118c223652306c60d1b291f9e3f38da68a5b14b46d043ad875a365a1a8c3511b35125624a8d9e895312a46cf43ab8756367a1d7cd9f1b2e0ebc6cd44a7894e367a1dac3b51b350eee1dd8d9e896312c46cf44a5894a367a0c9c1931b2d126e24d8d9e91a323446d44c1f9b9e36a25e2cda11b8e364a085cd9302163642116cd9f1b3208b46c9458f9b42163c6c943219b3e0c846c9458b9b26162c6d1404d809a364a023c0471b25013e6c9804f1b4106c60b6824d03610f060b6845f06820f021c6c341080a05341c64393829a1efc1a08392835309340b6814d035106ce126814d036506b60b6824d029a06b20d7c16d029a06ba1c8c341080a1efc0a68390860f020c202830689cf36a42738d988f4f36a43d38da289bb366426e8d9e89c336742708d9886370c6c6c941139b32044c6c944d59b3a13546cf43198632367a3d1c7a31b4504766cc811d1b21048e6cc81231b45045e6d181171b25043e6c8810f1b2504866c881211b45234e4698da88fd31fa46d34b739b5238246d2445988b2367222bc4571b39115622a8d9c8eb31d646d2475f8ebe36923aac7551b491d363a68da496e302ec2ce80831c6102a60548d9085f3367417c8d90860336741808da485f7369417d8d9c85fb369417e8d9085ff367417f8d90860736441818da4825704ac6d243098e56101418447d98fb2369a1bbcd9b06ee36721becd9b06fa36521c0cd9b1b2a0e046d3437b9b3a369c1bd8d9a86e736541b98d9a871f0d043df8405071d0e561a0814d080a1efc1ca416782ce36523f1c7e31b4d10de21b8d9c889b11346ce444f889e3672220c4411b390e5e202814d0f7e0e5a21ac4351b39112e2258d9c870f36741c38d94887f10fc6ce4433886636720b0c1611b290d4e1a98d9a834f36540d38d9884cf099c6cc427f84fe366213ec27d1b3108c66cf82311b31089e1138d9e83e736646ca81f31b21066e6cb8d95033636625b4cd991d623642134c2691b3109ee13d8d9883ef36746c881f71b312d866ce8eb71b291af66d186bd1b311b066d48d990d82368a08acd991b2604546d14b5d9b32365c6c98dad1b452d6e6ce8dbb1b3514fe2ce850b0a7d149e2938da096a71efc6d945fd8bfa368a43fc87f1b3d014e0298d96877b365c1de8d9e87e336741f88d9a86e336741b88d9a874f365c1d38d9a969f39ac6cf43eb9b3a366c1f58d9e847b08f46ca4b499df6365259bcdbf1b351d5e3ab8da48997132c6d2475b8eb636922fdc5fb1b452cce6c98d911b72368a2fcc5f91b451d163a28da48baf175c6d145d58baa368a2ecc5d91b45174e2e98da28bdb17b46d1456f8ade36422b6c56d1b49))))) (q (q (q (ReplayFast.packedGroup 6 0x3884024801900220f6c0d88273050a09fc5bb8abd015e2cf406080ff01162fdc2ea8bf4927738840248bfb148e2fe4317863117e62ffc38c83db035e07940b38b3d17ae24ec3df87dd1802107e20f845c92772fec5238bf91c420124318893a948f2fec2918bf30c6a2ffc1ed87f11806291c444889318022ff43ee87150f7d291e5fd8e21009218d449dcbff07b606bc0f28011127524f645e845c9277206440b8bfb12762fdc02a805f14860fa449e8bf90a462fcc2d38e5d0ec217f43bf86e3065e059c14c82dc927b204430c852702ce24f445e8795180220f422e493d97ee2fec5fe85ad0a6924ee292852111cb2fe43178bf29107057c303861690e718d45ff480d8a1a149a1aecda706ba366a1d4c3a91b351f065238da08f0b366449d8d968767366c1d98d9689b323946ca43b19b3e0ec46cd4305860a36920b6cd9709b2367a0a6c16d029a1e12202c4051019082e6c8820b1b491cae39584050f811eee202872b0f75117e6cb840508be21cc6ca459d9106167449e455f9b5236642af8d9081c7038c6c9404b9b2e364c0258d9091ab23546d148679b4e219c6cd42b1856236422b8c8830ae11d863b08da29bb337646ca43839b360e0c6d34dd39ba6366a09fc13f1b29382e77c8da09c13369c7658da89c0736546cd8ec51b3d36766ca8d9d1d92366a700cd951b363b3c6ce4df59b3a36547618d9e9bdb36546cd8edf1b39379e6d28eef1b51378e6d48da31bea364a250cd931b2a36442508da09bb736847008d92810b36446d080851b3137567128da08107020c395859d11063c026e7cd9f1b4a3b346ce4c8391061674641405b80b6366a6e6c8830b3a3aba6e3cd991b3a367c6c88ed11b29347e6cf8d1f1b350e2e6ca8d9d1b4e0e2c6d247af9b3a369c6ca87af1b5133ee67d8d9896cf36547508d98800f36542ce80068a17142c5b34dc19cea36426dfce911b2936ee6d48d9d1b4a3a1c6cc41b5836a36520f0c1e11b2913ce2798d949b733a246ca4db59b2a37546cd4af19b322bc46c8424d849a367c0b68e609b67368c6cc8e791b2112ee6cc8d951b2212ec6c94db19c8a367a576caed1b3922ee7368d9c8557367c1558d9c8d9b36746ca8e971b3d0d5e6ce83571b2908566c882151b391b2e12688830b3a1b32139c2731b3109b61368d9884ef09dc6cc422b9b32367c1158d968473365c6cf82391b25063e0c78d96845336646cb82291b251b0e441859d0d851b1e441824d0d8d1b1612688830b3a1b2a122c24d02da117c122424b849a167436240bb82da117c05d824a848709340b680bb04850926126816d08be02ec12446bb9b461aec6d446bf9b521afc6cc48b3917636a2438c8b31b5112be2578d9e8467365c1198d92846b367c11a8d96846f367c11b8d92844736641118d9690df36a44388d9e903721bc6d4407980f2364203fc07f1b2501f603e8d9280f701ec6c843f39b3a0fcc6cd43f59b3e0fd46cd43ed9b3e0fb46ce43ef9b3e0fbc6ce44ad895a367a073c0e71b25035606a8d928c47188c6cb4197832e365a0cac1951b2d061e0c38d968c5b05b4285862c8c4318846d044b5896a367a3dfc7bf1106206a45bc8b71b5122fe45f8da8919323246d44daf9b3636546e08da68f631ec46d347b38f66369a3efc7df1b4d1f563ea8da6903320646d443859b3a0e146d343759b4e0dd46cd4815902a369a1c4cda7071236721bfcd9b06fe369a01cc0391b290c8e22f80bb064507a66cc81e91b2107b60f68d9483df36540f78d9c83ff36540ff8d9083d736740f58d98887310e46ce41fb9b3a07ec6cc41f99b3207e46c842039b3a080c6c842019b2a08046ce41f19b3a07c46c8416382c6365204fc09f1b2122c64588da89187230c6d448419b3a21046d4485b91061efc202885a9087369c4218da48fa71f4c6d3443d887a3672424cd9d1b5221246d348539b4e214c6ce48559b3a21546d2445188a23672428cd9d1b4a21446d348459b3a21146d2443b8876367205cc0b91b2102d605a8d90815f02bc6c840b3816636420a4c1491b35051e0a38d9a827704ec6ca41818302365a0bfc17f1b2d06460c88d96828b05146cb41418282365a09ccd97027236520a1cd970286366a229c4531b39091e12680bb08be091a120c24d02da02ec22f8240840f0534041824d040d08160a68083080a09341024185830a365a0d1cd97034636620cfcd95033e365a0c4c1891b2d062e0c58d968307060c6cb415d82ba36520d5c16d029a09340d543b99b3e0ee46cb43bf877e365a18fc31f1b250c7618e8d9e9027204c6d341a59b2a06946cc41a19b3206846cb4031806236420cecd95033a365a29bc5371b41176e2ed8da28be317c46d145ef8bde368a29ec53d1b4505ee6d2817b1b4d1ef63de8d9a8f6b369c3da8d9a86ab0d546cd47938f2636923a5c74b1b491ea6441859d0e561ea22eec5dd1b4517862f08da28f3b1e746d147db8fb6369a37bc6f71b4d1bee6d386fb1b491d463a88da48deb1bd46d246ff8dfe3692058c0b11b2136b66ca8eeb1b3902ae0558d908ad3368c2b48d908f4336d46c840359b2a00d46c840a5814a364201bc0371b2101de6c980771b211e663d08da88f2f1e646d245838b06368a29cc7971b45148e2918da08a5714e46d0405580aa3682024c0491b4110062958da086830d04202840087f7) (ReplayFast.packedGroup 6 0xe8c34784fd0fba19c43f186c704fe107a27ec3db0f7d0936043824d08010e8e04387b0868b300c4438c01111a2ffc3ee80870f06300c4438c010cea1ddc41288570e410aee371877682131dbc3774087810e13f45fe810917fe0aec5fd889d11260f6c6008c030fba1efc3f8871911c90aee043821d0baa178c34886710d8e2fd455e827f055b2cf404580b5816a004c05c4109810e13f45fe821d148622646d4888d1146202c6008bf918062fec731867b0fca1a5c30188210baa178c36386ef17ea2af413f8549167a19ac04580790169035e0f28187101a066a043c4fd043a035c04385db07d226c2043c0d717fe0424043860309fa08745f9863517f6175436086bb148e185c42487e503b6142459e8205006d042610e81e51b922cf41568bf30c6a2fec2ea85e302110ab659e821d0ba6177c084cbf5157a022c05c40d7810e186410e880910221fc43f687f501ae14c428f8e8311a9035e5ef83db0d2e13f410e8a4301ae17542ec854317f62aa455e867f1106180c1298617033607940b38503051e0a2437782271419035e5ef880909fa2ff410e8a4317ea291c41888bf0bfe180c33d8617110637240b38b5301ae2f5c1ad86f10dc6396c1a2872d0f8e27d4503895b0ef20c4c4b9408789fa08745fc8da917fe021c5f9862f1b35021e5fc8da917fe20441ed84fd17fa08742ed85d30bbe01b45fd8bf5148e2af4343866d11620ca46018e170d6627244e58a1113e225d448d89ef010e2f7c3c8821d05720ab415d810901162cf413381e516ee06bc24283a2810f2fec5fa866d043a1a1c0368abd1c2e1acc4e589f112360ca41cc8def057604240458087167a07940d78a2b076d385e12b81b303ca2cf26f7c66d0d0e1acc4e589f113de1e426d4c21d0c6618c46d449d993b21b826d4cbfb0bb62fca6cdcbfb0baa22fc5234a0d904a19aa27ec4fd141a22f410e85e10bae17742f28d9b1b4b07940b3841e9b372af45fd83db17e618bc5fc82530c06366c144867d0c2e20426d0c36506b5366e5fa8abd04ce061c59e81af011600c405c425384ae094c59e8b7703ca06b40c34a0d843a17742f084fd17e62fec4a2c7150b6718bc5fc83db0f7e1fc43ee8da11805169e3df87dc89fb08742ee8bf317fe178431a8bfa843b13f45068bf70b4e08745f945a78b4e13f45fa85b30b6e2512506c5a709fa2fd42d085a5128b2fec1428abc8b4f13f45fa86ad17f6366c6d1869117ee167c2d28bf3157a01b438b833d0a7e04b46ea44fd89fa2fe42d38bff0c66369a41fc265120a28244a445bf8cfe15d206bc0db01ae00922d3c5bf0b4e19fc41f8bfb09fa2fe43178da6907f0a1436588be8b4f20fc2d3841e907f16fc07d855103a609ec0558099120a28244a486ad04c9169e1ed84fd17f216fc03484f917e618bc5fd82850366059a27ec5bf09fa2fdc41f8bfb0b4e369a20fcc01083e2cf241fc6730d1e092c14245bf957a16fc27e8bf70b56369a2dfcabd0b7e2fec2e08da68b7f2af42df8bf70b5616c45f98bfd00da1c5c29f824d0a5d16fe55e86730b7e2ff42e18da68f671ecc3c74745806e012a2dfc6910b7d18160088019015d08765fa821d17fa16e42de8bfb157a366c142421d97ea1c5c10e869117f616ec55e80690a7e164a10ecbf509fa2fe4521806d0c0a2fec35586a90d4e1ab42dd8631157a2ffc13d826f117a22d459e8b771802300c40e821d0e8a1f8c20fc41f17ad1d161ed871709fe1404137827b0a7e1484441802501ae152c64f874500f21c8c0d781b4843b06dc1ed871709fe1404137833d04f614fc2908611035e1d14094855303be087441f8945132a28323a2c0b7003e06643f787228c0b19c42dfc6c3118623244598c0117fe1ffc3028e630c2e1f140b38bd689fb1a5c2df8abd1b4a13f45fa85bd0b76022c2a98bfd17f62cf433b86c30f2913f627c84fd0b7e2af46d280ff0d2e290c5f985c10b8614cc2db8bfb17fa14942c78bf50ce615d472d87450dde180c6d4802500fa1edc3354da9910605ea27ec5bf157a13f45f985b70a0a2fd227ec0330b7e2af428f84fd0a162fd42de8bfc9b4b00dc2df8abd0d2e36945fa80b30b6e01dc2a58bf30b36147a6d2cda51b4f13e45f94da58d2e16fc6d28abd0b82170c5fd8bfd04e609fc5bb80af00ee02fc3b68bca9b4b2af4082810700ee1ab45fd824b0ce619dc05a45bf8d2e16fc3568bfb1b4719c4125480d96ee094459e47d58fb21bba2dfc80d17e614cc292828514862fec2df85b30c6a2fd45ff85430cf214142818da316d2035c2ba80250e8a1f526d1c67900d2327c0518765004a1f5637788830fa92036035851f050a142c2dfcbfd17f616fc2dc8bf309f22fd22cec70f0b391ec65f98bf7101a2fe23c7c7b10cd51e2e33d86170fb90ad63c582b50f1d36864448c009b3f04e401a804a9b372ff45fa8a470b4619d45fb8d998d22092a6cbc8df001d365672e85fc9b2336440074a03940a280a6c8cdef11bd065634d862d0329291e5fe8bf5180224ee39884ca849b24ec0278e210092291c5ff8d9517f218cc5f986711b2214845fb8d93041e093434a8b769b2b24ec0278e21009214943478bf70ce236441268d9384e60a145bb80c11579093610781b10d8e2ddc1e683d30492090c5eb8877049a072c70482e106ce114a6c8c27f03560792523c93b009e)) (q (ReplayFast.packedGroup 6 0x3b7410a47e594c616ec2dc8a2914d2327c050893c8faf010409b88df11ce28244f4892b12da05cc1a7820d0fa7085c39747b191ce003a0b7c16f0b66147c298878d05c2249c4b48a091376190440482b88f1b16cc28f83e9100d1dbe40d87b7100d1ace776834a82df3724306806d0b66115429a82530a42147c298816702be079427f84f90c2200942a582b91012206432089b91376281c504896713ee0fa440386e90f561edc17086a702de232446688bf0d221d5c33586f3039e1f1c41e845682df320465e83670d661a7c5cc8199042e05bc0d88d7d069e1cbe1ee84b68d67152c33580790aa61e5465287568d4f152c2ca869980fa19aa2d9c4550a3e16cc2f688068d0f1efc3f081088bdb13fc08445b38a6a1aac2d98e631016334c38c84fc8b671a441a285348a0707dc05a44cd82561d7a22ac5350a3e1bb4403869d07d21aac1a28a64883f1bec3ab42538b0a094c28f86ab198e104634883458ce21b0a129c51f04a60ae61f4880484a70fa4129416382c6057401242539032204428f8807199e1ba437287b705c21ee429a82b9068a1a4446688bf119232bc129846708e6150c3398ca9172e072c3354345999e331c35683450822232c65784710eda30ba208cccd1552138c1b3883d18fe1d641d1c293071d0d1646088bd195e332423384730b7232a45cb8cbb0d3e072c2a1867f0cd50ae628f859310fe201468f8807199e1c64731834510320ae466386a70d5a21ac6be8a0f195e28444c680e906ce31fc1c7839105262f8c20b8e5316a10ae6731887f199e201446688bf119232bc6668cc9103a0c9c4328a0f142226344f582530ce6092c26684cf107a0ae43c642539992333437286e904a632ea1a2c6ab0f7e331c1ec86c3195e19d44458ccc855b284450742538e621d5a126cd7d1bf1081e27a861f008a145a0e1c3cf0e321efa0dbc1b717f2070c5fd80d70076021c5fb821d0c6218bc3578bff17e6068c38c87bf0fe61f8c3ee841f04f6099c55e8b770182381c5ae801f0331070e06b803b010e2fdc10e86930ce21b1c142827f1b260ab420885e717e506de0db80d7007619c433d8bfb1802226c0e141b78316061c301803b0d32035c0438bf7043a06dc5fd86c7050a09fc6c982ad01e2155c03e88790cd506de0c3803b01ae1abc34381b703871fc45ff41b781ae00ec451876b17f9035e01d8a43036e21c44588bfb17fe18c45fc867b0c06070c0c6818101ae185c42487d70fce36845eb40d7807606dc4388bfb11622ffc3188bf901ae070e01d81b710e22fec4588bff0c622fe430186990c6a2fcc10e862d0a6906de01d8087043a06dc5fd88b30d821aec52385ed157a36942b380fd03b22cf41028207037e07140e180f508aa03c428183d3008e06c20dbc1b7043a1a9472e88d8836f00ec45a8a471b4e00ec0438bf7036e14343f88bf8836f14c4126403b80762fec60181b7112616cc5fe41b7836e2fcc01d8bfb10e60d140db803b17f6021c10e83db04a617f403483a3036606c40f281871019094e0db8087117a1ec41ed834500762fec1298da5157a01a40d94345836e00ec043821d068a09bc2fe8e5d0b6706dc5f9803b17f6300c44786b2868b06dc5f9803b17f6300c34385b306891ace4a28bfe8d0f2ddc0438bf7043a2f2c063811501e90d161a281b7074600ec043821d14861a1c2fe89b1155217d41978069103220443fa88170cfe0c743b082bb05ba12dc3938721007a0a6442f84368d0f087472e466d9022234a1a2c1b707462ddc01d8c03043a12145ef87f5031a234c10b8115068a0a222d9c21d1126223c5fe8bff0f3a16ca1a2c34516ed15fe3018616836f00ec5fd8c03010e2fdc10e8a43036e224c444888f17fa30045ff85e90be61c5c55e82ad0d5e0f6c13387bf16ee1f4c3ed80c10dde15563b380f4868b11fc5f38827087a07141ff41b789f200ec10e8e5d010e17ec03583450aaa09bc0db42b58db21f1a0dbcbf5010e087472e803b0bf6047c59e808f17fa2fec5fb8c030d1a19b435989cb13e227bc15a872f022a15044e48a11134e15fc0218a0f128201c45548831136229145bb81b707b61a1c0d781df043e212424288f5076e2f7a343c19b042e21aa2aac21d010e397401d85fb04f60d16043821d1cba00ec2fd806b0efe0cbc4d88c030aaa2cf41a281bf038a2ddc5f3847f06420f6c09281b303d9155601d821d1cba26c45fd808704a22ddc1ed81b1030a061c3bb85058dd2201a1a2c087043a397401d85fb00d61dfc19789b10e320aec521834516ee0f6c0d98e5302c60a6416e831d04260c7a1a2c087043a397401d85fb00d61dfc1978bf513622aa45fe8bfb17ee300c06e8125068a27344f98a13056a141412386570cb61a0c3ee878b10be36b2282c08717ee1a342558869103e2f9a1a2c5410cda26942aa403b810e2fdc601868d043a0d1436086b50076179c2f785f117ea291c5fe8abd055a150445f832917fe1c2c3c889eb1422269c507858101822ddc0df824710d500ee10e83450d761ad436080871cba1dfc15d83a3049a180c31687770e521c9c3358503148e14245a988491b9600dc01d82051679140e0a08087043a290c2f685670a0a2af407e80e31c0e01f407842ad957a0ab45fa4345843a0d145fe85ef0f3a0e8c126868f0a062ffc4058e630c062004316818c8a07) (q (ReplayFast.packedGroup 6 0x18c603886fc8b2b08e40cc40818a0202022c7c36b05c2276a11ac7ad0469128e3d582e1046b0dac3e640e58256132a040c0e5046a147c29580811cc6200c147c815035d020611a852b01ca020428f858f09460e7414782e110060f540d744a3846a0394295851f10fe201425185948bdb03a44ca89928947147c251458f846a03942c7851f100e008c2f64595903206ba2c7c2e10f7204f60a586550c2d039611a80810a3e039409881430c62201440387ab0f6e398c09e8001000600b42c788b9100e398c1b587ab100a202411583db101a35f425b8df907ba0d344b6897113d2262c4b089ff0f9a307c36886f31039163e404814306d605040a2801f026215dc45c86870b1e1654455867d0cd51a1e34387e50f9a11dc47b48ab8b1e16545b488ab0cd51f9634387cd13ea281c4b3890f069a11d406946878da20f9c1a68edd0f1904f628f8631100e398c11a8531100a20243d580e502860dac29a81310d0e1f343e586d10de620c409e87e507ce23d23f2c807100a08ac1ed8157101a24746be8a07096e37e44ad881c827b1ab40ab8641027a247a3c6c075062e0baa343c78d13f918c607280230a3e1f940d186310d0d246e307866a91eb055c439c9a3069918c63f281a301ca05fc036814302820514011801f026208d404085210a3e1eac3db8e630fd60dac29a85370c2e19f43188393052621cc0168157123a281c4b3834d07ce21fa439c56f016d18c61b58631050e0a0c43f8873069a25bc4e3892502ae00b4455c56f016121ce23b83df17261aac271463186d618c40ab891d140e259c1a6887310fd18c601686311155237637989ce8c630dac1f183411912323c31886170ce2322a455c8ab05f20bfc16e8775054d1f96072817f00da050c0a08145003e04c411a80810a3e22e440187ab0f6e398c1b587e503660f5c1e98873069a25b44b789e9138e2584492815702b600b40e981db042a22ae05b845d0cfe22aa439c47708c22e423f2ce6306d61a7443b85350d6222e403681b310e6202c1e98ca281cb08d4290851f03321f9401280e5119a22c445cc06d07b606ca072c5210a3e066407287e5041a08d4040822b04de09cc0d182711172201c3d58e6305c20dac09a806f0aee161418b88f5069a11e423088dc91eb25a44b78a09138e244449280d311cb00040ab48dd989a2c04695876d0b76171427c8d649173020445c8e630fd616141f487750d56202c63484691a4d22e628f868790061c6434383e88fcb147c290806d033208d45b786ed100e200c1ed81b3045208ac111831707ce1dbc3ba8a488edf20a420142358102148428f82351bda14d43f2839d027206640cd86ad11721dbc6e488cd004a1bb41f38807100622dc53881cb0805233634f80e50392091a45cc51f0a42020411a8ded0fca0e7409c853503361ab40cc869f033e1b1426288b91006398c4058ddb1a4e04142788339163d22e638c889a8fcb147c3f28807100621dc38c83db11351f9643f87e49167277c50489ac8fcb147c40288b30fc922d650089bd0c811f9645a86ed0a4237243f248b5846a152c2c988b5039206d245ac0f70a9612dc1f681b4894722cc40243799b5a02c211ac5210a3e08d45b782e11b5e2d246df880710060d6c414871907aa1efc43b837902d636d211ac51f0102128c1ce8235116321fc4024235846a147c45888b387b62032458c08109460e7443f489b8f7e372a3ebc3450bb5128e11a85210a3e04e40cc819b033e1a7c35784c70fae203425784a310e60f8c66e48738d8a176a406c805100e1c643df8e628faf131c34f83df09da1f5c12385968faf1abc32a81cb0d8e337211ac51f02de1dbc040880d1012206411a839d10ee201c37687b90fad20763728b7306260f7417682e48faf04dc1b387ad0a4214c403681b11afa1f5c1ee834d12d225c4504898b137627fc32087cd0f961a9437988310f2a2aa23ebc4b70d3e089c6e487d70fcb057c01247d78a96117e308866a846b203428f816f0ede148409c819908be21dc40386e90dca1bb43dc83e3046a1a7c0cd813906820d9c29087e5103a059c6e481e5004a2d342a582590cd619c43eb47e59182232c46687d70d5a174c3ab883d02ce324222fc51f0a4204e40cd8199101a20640b783670ede0f7c3f284c1103a22e446088cb119a117c40387d705920ccc37486e50d5a0e3c3ac85d3191a32443988c86903b059c642480d8a3e05bc1b3876f01021484402869d10ee0e741ef81390332066c3f285350d5a368c3eb47e583960ff23ebc167191516ce372880688ab35f425b40818a3e16cc040816e86f3073c1ff42b986f20d2a129c6710c2d05be73188111005020615c808102de16cc129851f0c620fa422a47d386d6249c01688dc8f1b055c353c9c71249115640386e90dca1eac170836b026a249c4b6896f12e227a44e3898b12c224944ff815b02ae307c3e587cd000600b436886f30ade1d7c176812b08260ba215cc6110103094c2d9816f0f1a1eac17087b90c2e01b428f876f08aa14d42908dc90d5a18c40cd8137110613e40b381e5004a152c15c83e90d4e0204721834b169631ec4b885bb13162b7c4ff82830f96106463c4081808201bc09b86a509c61f5c3f2800f010220c465286f30f8e27d4503892912ce33ec0b9834f04de1f4a040c45d08ae0f740e7834f0102) (ReplayFast.packedGroup 6 0x21dc1264c0381fe1ab40938b1f12d62c3a5ffce4b13e92ff633a86c297f31ed45b7871f0f1a0f741f0837b0f3d2fd605d814703960d7a5f9c1cb048d096e0ed825a80af0414107805697c72dbc3da8dae83db07cc0f6824281a304140684aa19542032a5efc10517b3083c0654bd790a2107a5cbc2d903652e4e4b4896d141227a44d689090b96025c3c182ed0eb12e4643b87788f1f008c0a081450f1e1bba4c9c07513252d9e3d986ee96a321443ac4b1186c2114a570c1ed03fe19aa54fc3d303652a7630880790cd5298e0cc88cd0335290e5b7836106da0fac6ff4a2f9de227da1fbcb6f07ee1ef41af4a2b83ee1172512c1d9012927e618b80ce8103020429a491983ee06cc6d6451f85ce275c39d408f8c1e016a040c51f011e14ac0408919076d24fe390817a8a3f147c2cb46318cf215d228fc631011e020428f857700e203fc4fc83bb075624fc731853110fe1ffc38c852b1426154c3c3802b135a0bd438f8a09120a277c04b802d1bb1284e43f872102f60a2c16e8797141f0c643bc49f9811e18c407f80710a3e15dc298852113f2154c01589ab140e256c17a871f07ce0ba24fcc51f011e148435585930e4205ec18b828d0fae2944518832f064518c6318859693970fec53949b389d210ba4b3c52b123118c604780810c620ef41d5852b035e372a49fce63102221dc3ff4919829a372a48ac6911b99243e4e389b28c63023c731851f0aee14c42c985210d5618c42a88dcd0a6e1c045978787005626ac503895b11ce2a44377871d07ce1e32473c7690eca1db43d4833b0dde29ec5288471152d21b61f389448c63147c04785210d56164c73185370e0200dc3eb86310f0e1aa454886ef0ee61ace18b8c668d531d943d486ef066e0cf401080b28c631c8418b817b051a29443b6832306561d6a290ce6310220fa43ff44dd862e0fec524408f811e14d21d1c2ff05f20ea215cc7ad06ce38da159c21301fa033a0f1c0411d81023e040808f169e28ac487851f0a62078c2cb82e10aee010410b807101fe032c48989191402262c4fc89b513ce05543798553005617242e586a50f060fa43ff8809056620f417b8dc30f8d0ace1f486f309c62aa441887c705ea370a0f1c08f121e14ac04085210aee00dc0aa81e3029a12820f1cb4f05c20e64020821703c604cc0b9892f13d2245471c41e396de2d246da806f062e1c7c0698911141225743c683dd07c208f43cf41559cb602e63908dd2811f165c48781370f5a28ac2958081073205540a680b901fe154c0478b6116ce0d9c3598906811f13e40aa80810a56243c5158a43029a02e42a98071075604dc0478b7102520b2426e81e306ce0bdc1c78bd883c71bcc3d683990372114c22c836110620ae20dcc3dd069e1c7c159408f82aa0204295890f1486053405c855301fe0eac3d6839903720d9c17b808f07462b020dcc5310aee0204295890f1456290c0aa814d017203fc2a98a2f0a3e298c30e81370f5a0e6426b8631069e154c54f81b909ae2bd42c9887f1622207c4368a13141e2734508893f131a078c07486a90fae2c2a318c0ff026e25a44b68a0913d224ac4d688e70b9218c43528cfa8fa70bd456040b982aa020452183ab0776243c09b8a2b0a6e14ac1cc84f903e600dc37987ad0172047449b82dd051620741b3883d057102e601b87ad017202c4176806f00421c7c27f86fd06ce0f8c76d834a8dfb20744e54155921e04dc040839902aa1f4c0f28155121e020452183ab077628ac27c80ff1cb614dc29581670dfa327c5b887210eb51bf63d68399011e0d9c26b89a308a6117465284a7127a0a22047c13706962a745708a2512da023c4f488e70c61055648780410102290c1d583bb026e14dc29583990aee14c401b8b2f00ea1f9437e892706d621fc4b4896f12ce28244e38a07122224940aa81d3017203ec06683131bce202c3558e188dfb14ac29b808114860eec1d587e5165e00dc72d8a2b03e61bf4010816701720a645a5c11d05b92cf60398dfc94d30a2c16e4a638aa603fc5848b7105ea302a523c5c91d1a032a37ec0b1016e047437e4a438aee02041cc890f1486165a522c95f1dda0d3a521c7ad1155270672d8611004604fc3db89c09457243c2958a0d010128a63ae8dce941b0f340d849ef90621ce24e7c0770165272e17c82dc939332945b949a78cfa185a4d2c0fb01fe07dc15849a385f60c0416e499587be0fe452a4993862e0b8a4b8c82710bd251638f878c921f02041db83bd0732147c2bb890f128a066c2cb810504260f9c38f83170f1a38bc067496b8ce6092a4a2c92712da27a44b083e70e3e1e346ed490f81020edc1de83990a3e15dc487819b026a249c1b5896912da25bc50489e9138e24444b0892502b6055c0e980010006009c0168b2f07ce376c18b80cd05c603ec17680b8921f165c04083ad0a5606cc29885770c2206141db83bd0732084c4a283e7121d2516356880b03861b2c5df490f8426041435687ad062e033c4898919121e28044c58a0712d626f44da8947069219042e7826306ce20243c184bf07d232944684941862e2a9249ec6910fad24a601a8db491ef0bb42a880b68edf072c3b748f5879a0f02455c217008204dc1f38075062e0d3c0698e2d12d120761c382ff053120361c382ff08a51f9617e86fd86060b72343c0f71361)))) (q (q (ReplayFast.packedGroup 6 0x128c73142ab907a0aaa266c6fb099907c603c81f0951f04dc6fe481d80722072521c36b148526564ca8b6e901b36b440649a5820a26921d8cb6f0761274e01b8db2933b1c84574499787d2378a4b4c13b1b8d15c634885708c0301146de44f789ee180228ec4f50a39146e27a851a92bb010c713451789ea145a49ec2e11279051e0a389d286bf2dbc1af435996de0d621adcb6f06b5128601a84a08a17142c040435d87ce0d72366cb6f0d99256e0438bf685330a2c14c479f96de1e7a49ecb4f17ad237e5b7879f06b60f741cc848a908713742a4c7210df6374a26ec0810716010c27a85770a6213742a48dcb1bca237c4718a09140226644af85170c32398c421886d0d5321fc403454989ba1c04040838b008615dc29880370c1e15242e985df0b12160c6e581350c16398c03a86a9127a21e4084866b004207c249ec5310aee0204421804309ea200440386190a2e3a3c4cb4843826a010c1cc88431332267450489e912ba24bc4368e350779210e1cc8043040e14641de86d914891aa672182f307c625844b4834c8a931374040838b008613d42bb85311cc615241f488110a42382454786190b36145c32f89990c5a28241de895d10d9152673184dd071602042bb85310a9215442a1802b0b3626ac34b869d140e201c4cb895b040e21b41de45498d5613743c387011cc600dc1c58081127a37bc3548a910dde15243b9859b18ce1a5c18b88071af2187c1de46a98e2e1aa226ec70107161c8449f828b1c62323c2e985dd0a7614f44e5875b083e0c1c42182d109b9323e49f8e630716020407f8c8f0a86166c3488697151e148438c86ab0a7e01ac5184c8f871603fc3908701190e24f43558a3100d6323a718c93f002e183c01087210e022cbc30584cd190e24f474e8e310bbe17742c485830d5e02c420f81e9108619aa643c795190d3a763808721165e1334355893d1c632cbc6e5893f0516390c7188a5a899b21442664de5826a3792714c2f300ea1c7c7144c878e42321a74cc31905b937ce6978d29114634ca570c66b00f22b824b4c6db0db237cc174496192d225b450489e91332258428c86d705d13a5e17681d301693a4636c834e9bff01d438f83e305e60ba476e8346995f0e641ce8bd790fe2002509c7170f51137673183e30e421bec377828b051a0b74509832b09b92a3e34b869d0ffd272e3908bd6924b218c44a870891cf131c21447d7826a32ba1c5c38b1cc62dbc38081090b1616640408da91b36398c4708801076e182c316438b8b1602046d489cb1cc61c041c5871f151e381c2cc8591010213d42bb85310fae0fa429088490f5e200430c86230fd204d41cc83bd032613e4307850106c20f9c34c8347004225a44b6896f141227a44e3899912c2249428b80010012056417481d305da0bd405b47d78b162a3c1c58e070e02398c2cc85910d561e1c307860b0a021f5c3c78def10020ef434c8a910e2e239a34cc6ef004a1c9c34c4def8ed22a4408449cb8b160e2c2cc808105e6272c38c88110a7e1aac3c382d30f761ea43eb8c1c9397398c38083e307160bcc38f858b010213d42bb8531139618646ff83e910020e647218dcb026a0d1c4b4896d141227a44cc89611bde145a6ffc58b0716166435588391c861f5c6ff8a5b0fce2a526ffc8390f0e1aac3808e630dde37fc3b28d829d13209c42e4dff9cc61c0437787270c1e21721c5c58b01023a246d488510c1e1c843808e630b161664040838b0fd213e41c2841f0ebe1e5428586c300d637fa744c58b010236a47318701127e183c145858b0b3213e47218dcb1c621fa442386ab0d86296a718c72101021f9c1c6841f05ae142a547ce890b32020430f8e310e02398c2c585990a422a3c35587d70f0e1bbc3b28d789397398c1f185210ffe1e1c43f876910f2272c0844e89927e1664040861f1c622a3a743c87f0ef12a3e2c585990a421aac3eb8a8e9d0b21fc19087789d0319fc42e4e79804624fa22dc2f508b539d641c8e6f8f0e1cfa736c75b066a0c1a735c1330379263e38f807307ce263a730c6ed00492d9e010807d16cd24264f489089cab041c04c42a7851a0a9a5cbcb970a7d39460228e349c8b381c11c832101dd38f610781769b9f21dc6e74e378566066a6f2c0711bc938c6301862c9c5b2dbc1ad835f06c20f742134e2b96d202c2712c1331c31274e5b789d291df23bc00749df9412277a4e9cb4f07ea0d7a370c9d30dc107c60f880b086f301dc01a8378897700d425d4e1b845213c411c4e1989ea01146c882069bff10fc225806d035e06cc6ff4e1785260e32570c03515c202c26ffc229051137f61ef839d068d37be00482e89b9f0ef44024daf8e261bba6d4c7191b4f01b429f4ccd805a33326d2c3db035d368601b80249b371c041c14d93841a12da6adc4f91ab521be437882e9acb0b640d74cfb8d5a18fa667c4d703d60fb422b4ccd86ca077c0a84983940e260a664c3ed03a1331e26b84b8997b04d465dc02d1bad32be1b28e0e99530f8c4af8c919dda0d32647cc9f16e21d6a646cd7d1361274e50089d299133bb44c34c87908e107a63fc6a50c8131ee38080370c1e30be01286ef00f230ba3d9c6ed0f6601e40124c7980e20252482ca0912091e3e0a081450f1e30be393866a948b0f9c5228944983f281c4ad82e6981712cc3ba84b6849b) (q (ReplayFast.packedGroup 6 0x3b3e1ee8ecd80e6289a765c29d01913b1e3bb877b10c60c4c2494bbb9776372a755c2910fa117d637981ed05ee20f45a482e106b60d8438f8e2512be392c148897713ba38b469e873b03ba15442a987830bea1b04718c80b0fa12eee5a482e1177638c242fc67b10bd15662ac854e9c4f085c0644bbb9d4607b40398a0905e2187c6e48eab0a663ad441e86f30e3e38944af89631c9623f4485897713ba34f439d85510f0614242fa85f90c1a1be407d8e271d8e077436086b7022a09dc40587bf0c5a085c5dd4ec78126109474d84c30d81389e1708b491c4d3aae0f680450c3e37241788ec7137227740aa883d0de61c7c69e873b0aa2154c3c185090bea1b8c3528eab0c6d3b2641e89d78e3e34f44eb8e249d8f0444725851b0dae3892762c2e306260c5c4ce4ec390fe1c8429c87769d8321fc39083210f012d5e32d865d07fd2cfe2608b3f16ae0ccc2744e4f80e61c7c727809a96c714cc2be8b629d7f01c41f082f1062e3af60498e4d05c525fe485897e9d771e942fe44098812276275cc0fb1d6f15442fc4eb59cb615942844eb181f6024a757c8771cba1dfa246c3c909193ab61db88069d57202c71a4249823e02d2120c2490cba0902753c07b0a9d0dce1b9837d05b93a9637a87930e351d363a687530e353a8e1708b4906e6254c1ad4d958d823652750cc610a7215ac2fc4e9d8e421e541f487769d1f1b8c3c04e038e421e5443b87769b3b0e6450681770236017c106820f1a8b01dc0784861864203d242cc8610ca62162494c07501911df619088770ef907b60f6803f125201dc0218400978f24b46e086e30a112ece179873a974b3a540bb455f842e2eca0f6c55f0416372c01a8ba50a4e100400c8e211a8a159c28486110c1a1b8c37286f91b8238d43128e01101620d474e8e0310c2085c5e3824903da274a6a2c40100aa01242938dcb04161bcc01a82e10c1a18943088d450a12374c2a8892d0e3a3674701883d14120bcc4a289d70e8135161708b490dc61be43818dc11b3a351474383a91d1e24da6a2c83d10f20fa43f8885f10161aac3618d869a7b1c7c7554ba58abe082c6e5803516922e9469e85670a12184430686e30dca1be46e08e35076e202c41a8e9d1bda0d6c49e8803100221841b984c30c5221e46998ae109da047a69ec55f174a082c6e585330afa18441db8ded1b7e20f44b88d44974b082c6e580350c3e2e942b385090c22183437186e50df234f471a880b106a3a746bf89e910ad3a765a487bf079e3a3e1b9835a9c6b0fa43b04d3d9a9218b443e868f0d361d842fb883510ae047c10786af17812e9630f8b490a6615f469e860d0c5a0b8434d8ba5042e389e5a78e269a93196c330862c960f0bcc28f46cd8f320c6c3bd455f96922dbc3a284a10c3e01dc49480470416372c01a82e11c6a14cc3668dad1bda08f4506879f0c2218345b484bb07e20fcc057892d0cd610ec216822f0512157c34788351a911b362508e350a662d245b787450c3e1b341058dcb107a18443068b071a92218442f83e90e4e27a445e8776960f20f4299862d0cb61a3c42f8d4f0d5a16bc5b48b069d0f1e0419887769cd71e0c3c383e905751b365a48b6f0e8a128430f820b05c238d429982071a7a39ac4cc89a11bda08f43668e1d12720e643fe879f02ee351c0bc83dd090e003438f82ea84172cbc1054e6b8c3e34f46e5883d1a8a1844306885f0cb618b271ac2e100ee24a40238035169231842b380b10a1217e472986f90e061e8c1d4835a9c1f1eb41b38e0e944b041c5124e31876e389e0b3835a89bb01c407e84dc97b301c407e8bd89c4b01cc1788a0905d138161768096955703f41238213155537ce07e819a9bdf0fa43bc4a058f5a0d9c5024de58086187c4aa4de386260c5c7434dc78f5a3b626dec399096936ce40487d09b2f04d47024a1196920b840e98a1103e5323e489891109b6387428c86d70f192e0e71c8e2f05c5284671689bd09822d3a504c3dd07c2281e5a78dbe940b20dc3e44a018b062b824fbc31d096927c60b28e2892c3010c03a8960933f13d44cf851893d31edc43c87fe92c30bb44b044dd8426032a1c5c0810a6215dc26e838b16de1ed4021884300e21c046cd893f02121c7417a8dcb005a38940a183b706be201c1ee861905d237c428b49cd934207f471c49c59072271471649c79b962fe40a149c5937a130c1d749bd884a10a41ee83610f3d210e26e87b50716210c2ef85890b06174c01b860f1b361dcc393860b0cd601e40f8814701620f8418b81e9038a06fc1098b829087210c26e87b516de0e2c04087011b36042439487650ee6166c34b86910a42347c3c386ab0d6526de1ee894507d5262e10b86009303262c4c0495193162542007c9c7001d253e4e3894e8f6327a43d848db9402236a27bca0109ed26a650089bc9243280449049799412365a4baca0913ed25665048978923f282448f461d940e18724abc9cd1351250e4e68942857b27c415e48e3940a238a475ca1112e919364e2864c89ef26dc27b42bd92b20af2471c9570579003e475800e91b7238c007461d91b6003a30dc61b0c3a388430c852d8a5a020429746fd806a1bf20dcc1b907d5263e17a898e96cf01fc5b34bf596de2fd2505c13514152a7603d8a9c97f304cc0a948d99be623625fbce6b04712ba64368bf88947) (ReplayFast.packedGroup 6 0x202c3e389fb13c623da523c20b040306f401581ed0f5a01cc100836707c60bc45e2840101fe388409b834d12da059414e8e2905c6388c39083131b6108060de802b04021bcc5e28401002200fc7108eb7135b2a0c371872911ff18c428442018056100402a801d003600640088527178a1c840de8e9d0c4a18844058e5b0a121bbc2a8856d0aba1edc3fb87ed040219ac76d8c0307da21be11381d0837b00ac0f68efb037a1f0e5e284011c5238844af81371dda383a366c5670a111b2608f8d7f041e244c47e8174837b07b43d68efb00562f142008e210c8600fc0de80350ace3c442844643826e0e7452241bd83da3bec379871f1d3606f22abc3ef10dd06f60f6802b0802388409b8efb178a00fc75b801b00320044293861905ea1c7c03987ad10fe1b3431286211e1e23f43e185091c6a158c2ab87270cd608041f681bd03a1093e703823903cf0c8407c419590ee1dfa0b0ce07047203c2015cef10e3e1bcc0f68c1f006a3c14015883d05e63c0c734402b9de21c7c3648c1f1e0a14cc6d6803510fe058402180750afa2d8c6a3802b0aa2142437186f91cd60aec6d88e870f520c4c07b8d03032a1ab40828e930b9d00ae43f8d47005603dc68181950d5a04141278a46832b03a44c68991055a23fc435864303cd00ae37988350f0e00ac459873882c321fc299803503da0c8403b8db10efe1b8c37486eb0f0614242a8860d02c202b472280f301ea011c0ca822d141a0e920b0c0771b5a00d437987ad015e03ec5b486ad0ba226ac4d789ad1dee0a444ef8ed70e7203dc4188aed08b20d840b083dd0f9a0d240258809195d3c1660f80350d923bc438f86f303da1eb42b385091e0a159c78380431e23159c78380751b5a1b8c38f86f310fe0aec6d88e351d0e1e0c189831d106a3b5c28f89f505da3a2c05a811b1afe067c49b4f0585e63c14781c3e31e053c3e38f86f312be278417383131d5e1dfc41a87830e753c364058f0b9dae1abc4fe88ed0c8135fe07d811f041e032260fcef10e3e1bcc0f68c1f1afe3a6e59e895f0522371a60fcef10d921bcc6e48a830dc63a6a541c2f500e61c7c5418db113ba0c4c60f4d7f9b923bc417a80730d921c7c37981ed0f5a21fc36685090aa2158c2ab860d0f8603dc71a8eaf1cba1c9c18982e712be392c14889dd0e8220c44688aa910121ad43e682010cd60d841f682aa8f8720d44058eea8d9b1b8c17a80730e3e1bcc43f8db11c6a1f0c15d46c983da0f9c778871f0de61b2401a8d7f0d9a20f41798f031cd3277469e873b0aa239ac28446cd9afe07b41f38ef10e3e1eb436683170afa1e344558963122e03440cd46cd83da1eb47788d7f0d9236b401a80771cd20fa41b7813900961bac146828b0d9a1ddc3cd819f1e13067416e436f826e01141ce8ddf0c3e0dba734c0350e3e1bcc41a8787101639a447bc73911ee1cea734c7ad1cd135fe36480351de207b42b385090dc61c0c6bf8c611e0e273c2fc8337061135fe1f3871f0de61eb43c6895f1c6a0a446bf4f0798c20de2782c9f51b8d3c0e7258ef705d200347074ed98d4a18e271bce0701e51b260f683e71de21c7c37984f50f5a01cc17a82e912be258c7258eed13520a44370891713ba377c6e486c91507154c39e87831cd61e1c28483e9150618c2364cdc902721bcc0f687ad1db20fa471a8e5d0dc61ba43bf8509062615442b1860d0e823c0c71b850f0a223c141a486c90f993c163e2863c9e070fa472e877f1c6a1ca437586e90dc6381c07186990c521ad43514f0181f603d277fc21301913bee6e48eb49de33bc41054ef990161902455c39d115508060f782010cd53bc677880731b92396c75a85090aa215b477c8efa9dfb26840fe80cc9df714cc3908e9d1d8236c435580430afa03fc1898efa96ab18640058b5503313be62998ef91d393bee74985c89df31aac0ce819b098a041c3658b031a0a0ce40974ef38d561902778c1ed1b923ad4299861f1de2187c2998e9d1d821aac405857d0c6e39f41034ef18f5a377c4b788ed1ddf3a74355880b0c6d07b60f68dca9dd71bcc28485511cd21d02771ce4b13ba34f2770c5510a111f0e41a85f58f060c4c28f41ed82aa07b43e185270802014c01f804f1d6e05545a785f51be93ade17a871f00e61bcc18b821705ce258c725891713ba032407d80ff01fa365441a873b0e821e0c75b4edf812e393672682e69dbb0ebc1af4edb8e423b4e3c08e8706452eee10780fd01911f0e6e581ed02aa2d245dd823d1da637244fa89dd0de60b846f683b70f3e011430f8ecf0e3e0bd44af84db0f8614cc2a9851b0e7a3b643c18e6b07d21ddc74dc5090e5218442ba47c383da2eec0aa8b49047a0b843cf8ecf12be23f417a871f00e637b41db861f1bea3b4c6e489f513ba240c37987c31db238d41f48e5d0dc61ca428485510ac618343a08e0110621ad42fe8aa901f6138c74d80969db31b6476bc6f31aff202c41a87c68f8707b45dd8155169208f4170879f1d9e257c38f8ded076e187c76989dd0de613d43e186e097b7045414447c383da2d2411e82e10f3e0bd438f83f31bda37243798d7f1c6a0fa472e86e30e5214242a885630c1a1d0470088310f861ad44678aa90fea10b45ed4d7f9b921bcc40588351b861cec2a887830a120aec30887fd0fe6215c6bf4ed39c963b3c768c2e10f3d))) (q (ReplayFast.packedGroup 6 0x1c0441f874513361b3241fc4450d0a20fc5e28161005625241324445907e1a140b0887300ee00dc3a2821113b21b3463085670dc6273c05881f10bee38d42288445098a20d45d0869504892766342802b02c22f1443987451337084435685330c3e266c300474596de050c3a24873907e1a145e2816110e600aa4a4c1d904223cba439c1d9005a2dbc4398cbb02b62fe40988eb090e70b8448e89231d66392c7958b371d9e0edc1af47478e3e01cc3a389d88d0b20fc5e28161005604d4342870110e61b3430786ad0a6625247a88787098a1b2c6828d4b06763d6e1eb84f09ea3398c7a7c81107d214840c6880092930114108839d0c3e266c0b9487382c20f9c0158135107e00b40ec82f50e3e01cc174894912bd1a160b083e7005604d441f8bc50f5a0dac1a6896d02ca1a147038f4f10e601dc01b8c610ace03cc4e7831305da21ea439c87300553d3e015816106d61eb409a83e7069a25bc353896d1212059441f8c891e9e3d441f48e8f0e3e0c4c175800302ad3d46379883511f53d3e01b836b0f5a04d41a68ef713ea1bcc284867911f608d441a880907d2185c72ac6030f721ffa342c0450d0932260ec82f50aa6395241fce5b017220fc105802b026a24fc00b80731e9d2896644834e907f396c7a880b88067082c083802b03b200cc41f8a24806700cc79c8f49065e04ba7a8c02b041621ce3d6836b02c200ac09a81d9005a21ca342c39d0d0a3cb6738892684cb398c1db826490e70f9c43981589d630edc2c74e4d92163ac2336c8490cd932f603982f50a3d1b3601b86cc935b394424286008f4b15442a980370a11064603b8745032203c2324c2f51dbd09960a1837b06b505861328f4d04ca01dc32481610c92099403b802b06423d2a324c26500ee093c132802b021606aa110c56b0f4a132a10dc21b0c9208822a3ce4d01351026795892317f10996015802d04ca03dc7ad8e0704723d8417a871f081226b42a380131e923ce45ae831301f63d624d6c6e3064236c2204cf5b1ec21c7c17a8073047200ac01681d91ea23d8413284090d9e0c844d6899688133adc27a802b03b23d6c7b0871f05ea01cc11c802d04ca03dc65e8093013603ec2a880f50a120c4c37886e50e020b9c7ae87ad081132f638f82f500e6240c4838e4b12420b9c1898cbd1e593d86132877c9ebf396c28486790aba19aa7aec3eb1db93d6e015802d04ca04cc5e283210efa13d40228eaf0aa63d6c07d81071e353d6e03982f50c3a240c04b4f598aa63b7a2a3c2f500e600ac01685090cf215442a380f501e20c4c03f82e70aea258c360890b0512074c04d45478aa20bd407d81151dbe15d4189854701f13aee36081151d753d5e48480929eab392c1754edf80e63b7a7a0c3eb07da052a04ac02d1e8202527a9c02d1e793d4679c8f4901f60c4c72680929e9f07640168eb51e8228924a4c92102a5158e33585630a11099613289491e9b2da478d494984ca08b476083211e9203d408981151292142433c85750e5236c27a4c011002603e2132c26500ee093c760826500ee2f1401583211e923d2e079804703553d266d886e910fe1dfc01580450266318408787a90e2a24f44708caf0c3205e475989b90a6605a279acb4f07d63cd27a3c2ff07120a627a1c7b50f3d3ca66fd8f289e031bcc39c49498dc61be43d4877a84cb3b04015802d03b23c0411c871f05ea0994430c0fb10c109960398239077a024c48189051c96252417382e906260f7425984bf0d5e0992780c02b03b23b045e28133008a3c041068f2f808a04cc01684f50e3e0bd40398f2b001e248c497896302a205cc174836107320f741a18f2e9e030c847808f429e8b0bd4039800f12c60b9a7a1c02b005a3b045e284f51e793d060a98921120d3cfe17a871f0aa61e1c39e86f111fd3cf617a8f3b80e6187448180929e73004400980f09e6f0fac1708edc944b00b47708a249e6b0b841af4f33969e3cc61f58f2f85c20d62796c3eb075e12ca770ce5b1dc13cae01680731e453ca6299851a9e4f15942fc4f2596ba004c75a4f2389ea04cc02287b09dbb050c76e4f2180ee2da40784f1f862637e278ec8271d013c6e11688609e3319d442e44ed89da0b4427741bd826e01040de4f178e421e543bb4f159c421002789c22d01e93c4634986c69e1f36c4782c31d1d3100ae0158dca97af0ef45eb45959c0e0ef42ca4f03862612e277fc4011de3007449f4edb90ee3822765c041026e2d8c4aa84d69d6f013c2004e9b8cfe215a749c82710bd39a66a3819a9c7b1eb476b4d4780e203f477f4d03808614cc2be8516983f2a3c7388b63826e2d8a601c4b509720e64106817c978f205c38d42bd86d20d8c15e43d187a213aa0dec21703792d8e10b839d02f9299e0698a479dd2123a3e1c0450c3e146a100c19f05b907b62998206837b39cc0be402b83da1eb401584011c422f14523864310fe149c310862504021f0c6d6871f026e0154024803f003a006430c8075006a06f45e388f701ee299c1cc8b63036a07845768caf1d0e206449b4b6392d20fb4082820f096a05d41898b119d9624ba533c0f71b5a04dc01a86110aae25a471e8a67125e24ac3d88e65000e2a0c05882f90259155e0da866b03c221042ab4a678d5a092c5068a6695db06d40f086ee95070d3c1a583dd162123de37988350f0e) (q (ReplayFast.packedGroup 6 0x114305861f1cc61c7c342881107d21484400862d045e3c841e68047035d0ade0158089006602745e284090bee084426086ad0c020adc12f44098056027403b832108123d2c78d40ab82161c0401b87450a120d9405680ab153e2cea4a4c7010f4917de38086cc881300ac04e810b03562da204ec20500660224015809d144e10247038bdb0aa21c042848013007a183c5ae894901e217e42fb823b0d8e39725edc3e105ee00b47274a278112081417b802b005a00cc190840904721c7c0398a2701ea39344b14409978a1024015494989820bdc08b894917b606da644c491091e0e641ee835e97b70f5c274497d86ca0f7c210486182660d946fe409d8112081417b802b005a154c430809c92930cd418844c781f6041c789409d840a154c04482f7005600b401980731c9e026c1ee83e3120e1ed404e8edc840b0224015820503be131a102c2051d41131e102808917b6131c26084c31d75131e0448bdb040a2f1429c872105e225240158033098e03ec79344c780e600b404984c712120d944be87b5028626f44188565083d2f6e1028bc50a7202241788949064208e47a48eb4967f26a431c4949805600b427a8133008a252475c8f3a944f01cc1788b3d17b60ba2289ce7d0c710816044802b191208140ef81db09a108160448ec1040a130c74e4205991202247608bc5006600ac10582f10a2600b41028107098e0d841b287b502860d6c1d38533167d252627a80731292289a644cbc5011200ac10581df081300b42044bdb87ba1ed476e4a279206026a48dc60b123528664bb84268efb050c1ad409d92422fe2019c0890efa20f4019802b06da027408a82f31e360f846ca84c31bc2256450c8a270ace17e42fb87830d4a202c4574a27811200cc04e81151e360f843be82f300560db46ca8de112ee392c5c949e586da056a04ec02b006602745b484d101121df441e86f31e9a00dc1f082f306da279421381d300ee02c42a881331a7a27744f08e4b12423b9c0ab49e581121df417986f3107a00ac1b6897b12fa0a444f187cf0de61b6c6e1873b1cd61e9204ec77d0de6022441e8033005600b40ef855305ee0274430c3e11c9d02762a9822d013a242c4f28d3c813b218404e49d991e227fa4bfc97f12bd239e09981568efb082c039808905e23b041f08bc50056077c016803306da1df411488e7123a248c725890905c6026c1898f491dc1239e015808906da082c0ef815a8efb00b409989d88067022401984c1144e00ac0ed836d0efa20f4179842912ee392c77b88e717270bcc048c3e100e602423bec77d0112082c72d85651d6a00f439085391cda17e24bfc92102b51df604480330982289c01581db06da1df441e82f3085225dc4be8ef712123224473c745026a383a3bec0890066130401581db06da082c0168107098f0f8403982f1012625fc2104033944e08e470380890056076c1b6832101f203d47a4806f00ee03ec01682f1012624244be80331d5e239c75a4033944e08e419080f501f6381c07c8077011200cc38f85531d3d00ce51382391c0e0c8407c806f01121df435884c70065239e41e88e6944f2f1402284f5005602240ed836d144e20f437982f317b613042148b9312f52f6e04482f3005604cc0ed871f06422f6c39d87410f0606542a885f901f63d4c6304bdb8056076c5ed41958f061e1c0ca4bdb93c22e4e4908e0c944f00ac04481db0266082c01689d99e56248c0a8439187a60e42026c31f009a0a9a4a4c133008a1872439c2ff05b9163e10682111c0e03c2222c017127d0e161c287e882c3008449f4089978a1114044816100ee082c01b81f716d21d1438f89d3016202bc022855105da163c380837b0c3e1a14424881110cd1a1629987870d5618e44df89e31e521b3c39e458f888a05840fb803700ee2da405782ed016215444e9808904161c7c3a28bc500560b8437980450c3e14cc2c7820d0c0224bc7598dfb13c626e428b873d0b5a18e22c7cf210036011c0a681af07a60d6a0b0c08916de2f1427a8161005600b4039858f04ca24fc09980451e560bd438f88db125e257c17482e708f618022c7c08916de11145e2816100560b840aa82f50d0a381c0a18229076e0d7c1ad858f03323b3c21584350c32257c4d48291107e0fa440088090c7618f4352853317b520fe37988351c611a1638f8073005600b427a81330bfb011479588db125e257c17482e708f611d40b94089888a2f140b0802b011201dc0fb89d30a661344022839d1ca2187c497892b1bf6399428d86d91bbd134670382291e4102260b083e7088a2f1401580891cc601cc2688e070452144c17a871f05d2258c725890b13ba17f43428f4e8bfb08a4703870116ba045400f8013004201fc07a86ef0c16183c3b386990d6e17f2342c073005600b42a9809701f63ce4078807f1e7d144e1148e071e4a24fc74e853300421aac078828514fd13461ce8f2b125e39420acc79511a102260b083e7005604d42228bc50f5a0dac1a6896d02ca1a140398a270111024638f82e881131eb4015813506d60d344b786a70e42396c7928e9d02b213d401687ad026a0dac1a6896d00e61ec477b89f512de23b40b285330d56202c11a87cb0c6e13444188513011202445c94159805600b40ac46858f5a0f9c09a836b069a3cac4b64445978a05840158685088a) (ReplayFast.packedGroup 6 0xf4c1918b7e87270dac2cd857d0a7e0b3c16c87170726326c64e85b9192d098e08d84390282050c147806b0216008c1c58263023e04747318e6b0afa14fc1638daf062e1c9c1f38403064630e2225c6270a59098e08d843902860a3c085802304260e2c07d8e6b008624fc18b807510da38bc064419380d604b416a853e823710e409c828f00d6006c6308b69023618645cb852c823731845b486ad08720a3c03580fb09fe14c4085803702d226e477b811b041a064a12ec9270f5a0dac23b834c832704e40a1813107ce064c3d68e128327008c00f801b0c1e398c1c58e6b01f214fc38c8daf0e521dc43c786290ffd046e4e189511376247c4dc8e4b0272050c00f81310236097413181d3098a02dc1f3821502ae0dac1f485210326382221cc28f0a62042c00f801b006e0e5421c8c6116d20844356863913723acc0bb839d035636d221cc01b072a03ec08581310082085c1b8892f053a0c5c49443958c32187c2964371842e01040ba436f8c0e269c0ae428f851e00dc28486e30416042c011801f00360dc46da8e7b0c860dbc5e24371851e00dc30385090e02082c085801f0c2e193c32a867d0ce202dc05883710082085c05d81ab13a604641ca8ba3175a18d40d783db175d0e561768395174e167c046439585da168404643718066162c5e2899b16d10a3e01b86070a121c04371820b0216008c00f8131028604e473d836b0c2e19f405b8b4d07ce0d344b6896f02ca1a9c10a815684b7248448941818872112c1ac413d862e25ca08dc4c104b5023638f831700ea023471c410b803e04c401b8181027a01141b8887f1a3e0a3c37186e502be201c1dd83ab126e3cbc05881190236042c03a857d17be244c47e8de4851f060409e861f006e142400f818110fe0dc468f8f2f016201ac05b82ed072a04f438f8531008a0a3c2bb85df0a2e266470e853f0a161c644708e851bc625ca147c01f10fe347c79780b10f7601ac29f828e8f771c6438b867b91c21dda147c87f0be631842f8828e8c13372c3808e630a12201c3ff853107160e6440488d719ea394224dc7291b810dc643f8609027a060401b862d0c9e1a5c1b885090056185c38043718c1204f40c0862d0d2e1a6c0f383950d1e186401b8371051f01d4022801f02621dfc3bb83130dd219ec2be828f0e32200424d8f268cf71b242fd4371806e14c4304813d030218b434b869b03ce01d430c804509ea0e5400f81310e2e0a3c29e85f30162057479789f7127a1f8c73f89b91c9618741b887b507610dc61ee8ee71e810a3e03a80450afa340c29f89a100d607f405880b317be1eec0fb413d803e00dc09e87010a12020443f828f06323aec3bf428f827a372c0c080370e02142429b852b0102183c00d852d0c1218641ca8023003e04c43128e630dde1ca4393805b0cd63cbc0e380b703ce01041478801195e0eec1d5817905ba24bc4f882fe83cf007c00d81e682bf0c6475d8778827b006c2968609072a060400f803702be14242008bc50dc61b9438186f90b0a164c4a6887f17b604f42bf893d169e19f4338867b016e02c419a83091e820ec41b8843f0f7e3a845544bdb872a1bcc00f8131003600dc6da813b0c22057405b80b105da0cd45a685570e3e01d43c387a9106a378c28f4b4d8de6371c10c8e0e82bf006c29685310a5614dc0af89f78c120e540c0801f006e04f42bf867d016e02c443f82e1127a1fd419a88091cfe26ec4ba8b4d1e820bfc1d88371087e27dc16e4b4d8de6007c00d883d0f421f421cac01f006e0e540588e5b03023cbc05c4395841601ac30385310e42396c0c0801f0262006c01b83950aee0e2c040850b040e1d5c3ad89990cf604ac73286171c1e36d21cac395023e082c03587211cb60604011801b1b822d3429686ef0c4a398c170813d13812d36390853f0e2e21fc3bb439584160e542ef8ec2872b396c5ed820b00d6181c0c0801f006e04b419081551e5e02dc181812b07c6390c0af801f0036052c0ed81cd1cfa2d341ca838a9e5f181c0e0814b02b92f6e390879717b504f6303813c9e5331840784843908625220d6c0750a3d06ae0d582d703593c9e68d887713613c961d5887710322002789c6ab1add3aee19b833d0165056643b80f7194a056275cc7cf1b8e20c441a80f710ee234a758c1f713a5212e3908795190e1d5c4258616910703dc39741818302220a750c76d0969220e1de803711061424354c6e50d51220e00d852d0272007c1de806d11621c6445c853f13a607e444148b1877a22c2441c87f100e220c7314e9f8ade24b43354e7d846e03e2736c7210eed389659e8e249cd7014c710852e9bd701c46f54e4d87ce06f2718c2dd07660dc41ad46e18f5a1b82706c13511b537f609a89789b87244c26d851c97b70cd43ad4b3b8256140a0a3c2e1028d2a7e3788701107a1d02513c6190a4d21be0f5886e90f7080c05842b786c20db47a14205801e258a04ec0750113033446d8912806700ac0448033013a077c2fb8089005602740ef81db16d2134410281d3006625245e2804505e601dc01b80af0c3e398c38f87bb0d0a2044055c3e9029a200204ec09d056e13440448077049e13041f08e07040a0bcc019802b0e8a02ac4be80f312ee392c20442b7813a00cc15b85f688130c4c43d42b7806608144a482b70056022404e8bc505e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x188431287bf04f6139a392c7ad1155139e1068e9d0936226c27384a1045a1eb41ce8ddf1ce205da273c4e7039602ec0f084ab0f01139e020820d06be1eb409b864302ea089c49781e102ca3c3c714880c82bb0f6c036871903a214fc02981b10fe21fd43f686210c4a1efc6e4872f04f6057439280fb023a139c1898a23063a16ec16e89370ece0a2c3774a2387b601b438c81d10a7e014c0d8827b0e5e3c843fa87bf042e010474e807501920dbc48881371c3a37b450489449137008c09d889b15d9139e15382dd126e0a2c37786110936139a392c1f30512232c2ddc2bb09361ddc30886eb09cf1c9c09fc13f185d05761ed806d0e32074429f805303621fc43fa87ed0f7e09ec2dd84e70c6a283c144815d1ca6288c48083191bf118d619e832f0efd16ee1ed806d0e32074429f805303621fc43fa87ed0f7e3724397827b0e4a16ec14181290c6a2d246da835b01aa0a9c1b94635873a0c846fc45bb941e18d4144815d1ca60d6c48083671bf216ec189896d02ca01cc30446359afa230426c839d06fa2dbc6df8db50c6a073c52c472587b601b438c81d10a7e014c0d887f50fda1efc6e4872f04f61c945078a23051235f44608a3916de2d246df8db506b6073c1be863514b31bbc416c82d07fd28e63d682b907be25b40de816501ea03c4189806f05e20b8a511c15d1ca60d6c1b38c8118fa16bc56f4a0f89c62d84144472587b601b438c853f00a606c43f887f50fda18946e4872f050604a45078ded0f5a04dc5118e5b070e0a3415386ef01aa1c944e08024870f0b744d183870531288e039898f037212da507c1290e321fd43f6872f0a62283c16e893705161bbc38e8e591c49283e18f82a686230c442a982f3158127c62a989d6934f27d43e448b7873a263a44dc4fb00b11cbe29180610a7d151601188c903a21a3c3f887ed04f61cbc27d86ef0a8a15d44e0472f803e1cbc09f82bb00461c9c377472f8e52153a31ac4fb1cb6154c41e82f7062230422ddc7ad026e0d34547872e8abf36d41af8dd3039e20b42a6866a882f1ab40828b1484f71c6413d41d18e32074413dcda70101074613d86a50e322024298806d0c7e14fc4dc8e4b07b614b46ed8019003638840d781b104e609fc44d88b711921afc35c877f0eee0c4c38e87270e52183403a866b05d60f740e844158aa63a7213dc7191b4e09ec04089f10d561ab431a8ddb082a09c42af8d7c882b14b402a83db00da18d40d78ddb13e209ec0408d150e3201b41ed8a8b0d56059c0f2841709f213fc64c8b651ada355420a88bd0b7611745898b710df9105e2dc84f91aa909ee4f885a10b5e283c6ed852d00aa288c00e89f10d5a1c6403683db0b4216b4355828304f6356c19e88bd0f2a327c49b82dd103a372c41e89a71aba2dac20b80ad1835288e27c8b0893e327c46d48a0f80da0f6c0d789f79c4214b24f8c7191b92079403683db0a7e02046e584f91ad61efc6ac852d1bb6168c2d2801900aa35e458d8e9d067a22f464f82dd1af602dc41e82fe938725bc1a349bb873a0ae24d3cd210f2a22f441e8d2293371a0c42b49958f2e1c8443f8a0e92a3014c29649298e421d7a401cd030afa010c77e478f91da27f2313c31d054d18266be8e0310ee1c7c72b84b686df01043c7415f80b200dc01286e716de142409a853106de057c1ca860901f62da402080750c4e1e3e10b831716220dc2313c0370dce2dbc28485310c1209ec05b811d023e01ac376878f0256189c1b0836b035e0f6c14282d90fd221243c386ab0f522a42313c11f00d6189a3c7cb6f06ca189e37681af050a0f4c79286ab14b5182609a80b10166074c0fb82ed06ca0f8c0ad891d11e2248477b89c312f621841a3834d0c7218f421083990f5a229c76d415f806e016401286e70a1218d401b836f00b20094373850900da068c5b7828b051a1bac30481e903ee09ec13f836507c60e345118a59132a296c52a85bb068214ec414815f05b9182601b86e70a1201b45b786eb016e02c44e982ed01f62da429f857d008601d438b860907c604ac38f829f0dd6378a304c0431bc60e4e03a8e4705c50dbe01b8059004a1b9c28481ab07260dba303c6710d8d0e4e3768187117201b40d983cd10050dbe01b8059004a1b9c28481ab00da06cc1e681990c3201b40d982d1079a22e40d585310dda0dbc29a8801072604444dc863908731abc1f44393851a1bb446a8bd71e52084c18b832314710dbe03681b305b2098e29f8634838307dc715418f83a6076c715417f8f5a37720a0c96f0d4e056a08dc6ef011a1c82085c6670b35016614784ff0216008c00f8131003600dc08d80b10166074c0ae836f05da05041ca8f2f0f6a05fc1b8892f1256059448f81530dde0c5c02c417f803e0a3c01b811b01620dbc1c5801b01e203cc08580b302823cbc0ae8395038213fc0bf83e103ee09146ea869b0d4218220bfc20d05da05fc1cc817701723a54204417f8f6a19f40c0820904cd05061b7838b003e006c0a0817f01e105060a1836f071614c40118e63028218a449f887d0ffe201c1f389451012063c4af86a3135231fa0a0c36f09fe0e2c24d867d0f1d046e30384390272046c131836f0c2e193c3288671006e007c05b81410272050c147806b021618d41c986268c6b02047354627866a01ac08f8317048e06cc109836b0586) (ReplayFast.packedGroup 6 0x36d454f807d105a374a457c2f30e3e010410b894500ea0c5c401808d12c6392c1cc891713ba2f8c06486f3107a16943a04803842e2e944a247f187ba3b941f547ed9cba17ea36ecb490f6a0e043cf45b9844a26fa1c3c83d0f910d5e1798d3d0b721cea0d6cb490de60d5c1ad883d05e61ba438f87770f021e0c18981ad064107fe1ee832107c6331a04ec5850a6a00aa01ccdcb0e42066c01c861f008a027429c80bf03fe26e4088851b11aa1b6476187f102a907fe022861f0c7218f43528809101638d41f4857711aa162c3bc8c8d13420c4c10b81fd1272034c0068174817f14c477d409d833600e4022861f1b961c84299809d02aa02fc4dc8a1703fe24bc6fd82070aee3bba0ffc13702f205d41cc839d041a21fc1908e851bf209343c184bf09ae202c3558837115d02fe09b80450c3e0444759820702f215dc1ce8ec0813b00e40cd861f1b96340c4cc8e65013a03ec07f8155165e04dc7078b3a813b00e40cd861f1a0626840fe857d013a085c4fc409d807214cc0cd861f013a372c39081a7034a2a040ff850b017d07fe03a8de3100500e604e8dcb0e42069c0d2819b03fe14c40158bc50aee16144a685930082396c6e4820b0a1205543068a7913821bbc07f8071000e15b409b816710fe26543db866b02521b7475283871016379c189831d00710e1e51a8ae701120d9c189838700aa0eec15346dd844e1fb43f7852d003221bc1b38ae315be05c455341ff813a372c39081a7034a066c52f887f150215dc04085970b0a010405f87791bc601d418e80391d4a202440b86ab1cce03fc10540399502165c03a80410b0a15dc4ca872105ba1bfc01c86ef01720e1c3d5813707c60d9c1a6896d02ca0a7417582e31bd6033436e82ed0f62001c0ff40bf8f2a1db43c9880b0d561efc6a68c55050a09cc58280bf17512a064ca887f0e4200ac74e8db11d821ddc4058313063a01d438b82dd0f7e372437f893d1cf60e1c09b83e306ce0d344b68ef702ca27d417586d11409297e6e58a8114be1eb40aa4a8586360b72540c19b00562f142bb858514f3085c020820b02aa03fc0388137073a2a8252fcdcb0336055409b839d14be013c535c3e71ce6078a52fc0811d3a202c1ca863d13721fc677b8dde813b372c39081a7034a066c00e828d16de1eb4735852d013a29e41e0839d14be020474e8e5910161fc45354a7990fe26542dd87931cda02042c28a8515023a9440b86ab112a29fc1438a78813b2dbc09b80170dce1c84298802b178a15dc2c280411156265410585090b7604a407f80070f26286c6f1809c9cd700741ca8b6f008a38cc7358e7d8a6214cc77d4e6b932a16ec7358e7c9c6704dc7194e7d8f2600741ca86ed0e4221fc74288011c8e202440b871902222a1454089b9112618fa735c04516de04dc00e8395051a1c841cc83c102f2265449785bb1bf61e4c7238e849cb31ddc74387170b75395e03b83210b2e03ca0ffc72101f602d40ff81f31b5a04142c285391c0639b43ae8e129c8f081c68185771d8535160278d449c57018403580f292f313d402289789c271d6c265885b0df537763d8892290471b943ab875b1046216c2234dc1808603326d2c57701a535ee2f385d5006535e62f785e1006535b61b0836d06d63cc212ec13504b935ae0398979805a04cc4bc4d5d89f61bba2bac6730ae9331e1168cc69ab71e1c17a85530de620d43a14d5990fe0eac4024d55815e2bc43d487e49a4314c42bb80329a2b0d9c6f04cf58e421de264fc8350de61f3a584c36b1611156e2ad85830e523a9a0a7c14f11b532762b3805899331b9c01244c987c23b72237c46f064a13222f8c5f10bc600aa1fbc3af07ed325e0e580ba990316142934c7d8aa63b8263cc553012d30be38f87390e76154417682f303ee02da60dc399073a37b2072c831106a20dc29c856b01c9304619684f0940300ac2ea85e314012f6e2ed85ef0eed2ebe38f851e97470f9c47d4b8385da01d4095831707c22e0a31ac06b0c692e5e348802a90df0fb44374b7f96e239ec4554b71842e2dbc1f388ab1c721b6c4888e1d0f192596298820a90831b8c3bc405780ae2592417c5770afa149a40dc1d9005a31e2283cb6f00b61bbc28380248f7b1c9c40d88410f7a0fcc4174b6b885a1d625b2c04116c52c6e45985cc96271eb4588c36b151d2c263d683e7151f04d41a64a8b85da02340954a698dca1ffa52cce5b0ead28e65a483730f3d18d631a812c9447396c5b948c9907a108a45bc28b071a2dba304c06d00a63694304472f8dd6038a304c71900da098a2ddc28d14d1157e27182888a9b0bd42a2c5531c9d139e012854d0ddd105e30786c284f71e1c3d481d1981e1aac04187870f5230720aec57d082d014e6e587191b920744397827b00da0f6c29f87bf0c4a18843f687f102ba23242dd853110120574352863f1372392c1ed806d0e32074429f805303621efc35f827311921fc43fa87ed0c4218946e4872f04f6151474e877f05760c4c2af8073113618220aec3db00da1c640e8853f00a606c43fa87bf04f62024298815d041a139c74e86f30aa6288c020807101fe0bd438f8a3902ea04dc45b4a39925e3acc14e89e31372032c39e85ad0c7d288e379822d113622de7648dec91371eb409b88b689cf0f6c036871903a214fc02981b102ba09c43f887f50fda)) (q (ReplayFast.packedGroup 6 0xba117c19b07ba036c6fa813f092e0e6430f81e700ea010409b84d707de2d8443f811f0ac624bc0ba820d1bf20a24117877317b5158e27a81650f6208542b380b4845f162408f80350732135c6fa8b6110fe069c0d2819b1bf20a2418c831d0ee6175435e80b1016a280401082ff0f720b7465787110ddd06e60cd83dd01b637d409f84970732187c0f38075008200e438f813709ae0fb41f7887f034e069417a82e912be23f426d81751a0637241068df906320c7449b822f0ac6180c0dc4563834e036c43f83ef07da04fc0cd861f07ba37d424b839900721c7c0f3807505ea0ba44af84db0082340c26b813711fa05d41068df9063a069418c8937045e26a45b0802b0a62158c3748e7f195d158e3bb8bdb0be60a22117cdc9100e201437487b90372214c3df8e34837323542c185890a62158a09fc0db03ce01d40cd80390e3e37d409b84d716c221fc1ee813f073206e4296880700221ba437287ab1cc608bc17a82e912be258c7258eed121627741a6809d06c203fc2a988bb012e1e0c00387770a470204284422f81b621fc09f83990372201c3dc86e90a5a015400e801900220fb41f7852310a6164c51a41b9827e0e6406d81e700ea066c01c871f09ae0fb41f78b6110fe0f740d381a50c32189431081b91b9608bc17482eb05da0bd41898df904de3a7c05a422f808237d409b887f12be258c7258eed11fa26a448b890b13ba0d340ba820d1bf20c4c18c831d045e22f44048a35005614c431e4a35929a117a45ec8010dd21b94376881d05ba214c040876d0e35214e01587170eed08be379807500821c7c17a809d1bd603fc2a981290aee025c3a0802b000e1f140298b0e8373036c1178df4827f036c0f380750336010401c871f1bea04dc26b83ed07de2d841ee81a7034a04fc2c9894d0372186431081790cd624bc49581651cca0ba41a3834f05da0d843d6885308b906e601c80db1bea066c09b81e7008206940d38b6109ae01d409f8585037225342c983ed10fe0f7429680110032007402a8523117a06d43ff48bd9026205c37987ad0f0e20d41a78ef5185d1fd63888a688a47036c26b8b6110fe069c0d286fd0dca29a440384a510822bc429182dd052a0a5c22e41b980ea08bc0dc46fd96c2069c0d2881d0dfa2d2c057413f9bea04dc1f7887f07ba00ac09f852d0f76007402a87f50dd21b943d58f0f037220723fac87f00561eec6fa87ff100e12943bf8e8f1b961eb43df81b90f32169e40e82dc8a47169c45e413f80561c7c6fa813710fe186431286210a4605e4497892b02ca399417482eb068e0d3c17682f506260d843d587ad08ba00d46d88e8f10a61bac394813e83cf036c26b8df510fe0f7401c819b045a0c846fc8399092e376c0278bc50b2e375431087fb0fea03e478d81e71e921dfc747802100fe044c08a82850e2e1a643d48a0f909e234a06dc3dd0072066c1c38c1b01b604dc24b8dcb0f5a0d3c4b7864b03c6376c02785970c3205dc106889b1e4113fe04e8497826e187c0228179125639941a7822f8f5a372a06dc19b070e306c1ee8039146a187c022880309ce036c76782f512be258c6e588fd1352242c0bb81790c7218f410686a5092d036e0cd8039070e2d8460d8a3507ba187c4018dc9045e139c06d802b09f212ea06dc019008a187c38f83dd0aee036c10389991342387449c8ecf02f202bc0068e3e89cf14c4299858b005508be0cd803907ba0e1c60d8a350c3e200c117802b0aee162c29982071b6a266403b8e1d1d9d08be0cd8039070e306c51a83dd0c3e200c50782e116922dbc0d381a51b96183427f861109ce1a64117887d0b321eec3ff86a30a7e1efc3604a0f808a187c301862d0d361a3c34b8f2100563b3c17a853112be258c6e588fd1352242c0bc863d092f202c5078497022928d651a8ddb009e37543108dc91b6a184403f8e00946b0b8460d83dd008226dc10b8075062e200c4af89631c3a18644d48917130a38e406484930aee218c01587ff0a62202432085af0a692706306845e91930e7473d81bc905b24dc6e94497801a001407d8c7916d10e1e1ee803903361c7c17983f9105a187c02288af070e15dc2c585330a2e26644d08e1d12720b94174800d02ea12040bc438787ba0fe40cd882d0c3e01144578039034e069401585311192257c26d851b0d9e0e1c106849701ea3ce418d831f1382275c1b982dd126e0a6418685670975275e29d802a9383187c1fc82e116de2d5c029853f1b5e1c9c3b883ff0ffe198e331862c892f2da408a855313ae20f46e5438785e6125c1c348c985e61c7c174809100de00d40f98b69097602bc395853f0acd125e4af8e4b11fa25dc0bb839909b211a45f1836111910e1e02282e105e61c7c172895f1c3a23f426d8291130a05dc28d84970732136436786d910022f8c1b08809070d22be01c82f30e3e066c10b894500ea0c5c40188af011a258c725839909b215dc48b897713ba2f8c1b080c90de620f46f080fb0e82397436089bf8aa217ea416c3f905c200e417983dd033620b42968ddb007e015410b894500ea0c5c046895f12c638742bb89a9122e261401580c90a6203ec1fd83ff038a072c24b87ff100e20241cc8489097e31fc14443fb8e4e21e476943f987f219a41fd482d8c320bcc38f83dd013a22bc02784a10aa602447258dc913ba) (q (ReplayFast.packedGroup 6 0x57416a82cf05b21c5c38c838b163e202c1f488cf13620d5c27c80b30162111c72984e915ca390c49e435782ba0e2c40586ad09f22c2c2a98155194a0e3c7218ae485571ab4581853305dd0646356835703222c7c38c819d0a7d06461ab801300321ab451881391012064403681670a7e13e46e58ae50e2e2c2c40587c5163a373c59085a3162a298c46683b7155e390c1388553194906466e583570d5a202c0c884f91615064631480190322152c142859b0aa61e541f480e719e906463568a31055610540c8435780322542177ce2112a10aae0c9815c850b152c2cd807684e3084c108804a835b02bc2f580b6834f1e546f7416b90161efc6998333184900e61f487990ef100be01781a7140e066c0b5821700821b7401c8b4905c21e7c11e883d0de6036c38f807514120bcc18b88af05d2023428f839512c616c448b8e2282d700bc0d386dd00722d24170879f047a20f40b58e530de6281c06d81a503360f844f8807709422da405784e70e5614fc02941a7805e00e40cd8dcb0f5a069c142871f0b2e376c138861907ce38cc6ef889b001225b401a81f300ee2da405781651c7d069e6e580390de6066c09b80db005e0104177839b072a004426c887f0e3e069c0d6839906ae2d8426b84b9041a05cc497816713c60aac22982ed09750d5e1b38dfe834f066c017803901b6372c26c871f0de60c4c27f896d034e0bd407f8553073e3b7c725864513ba2d843a081670555069e27f89fb12da00e406d8dcb033600bc1cd839509b201d41898357063221fc17780550c321eb409b81a7034a383c40682dd0fea148c04087ba8a4700ac3b6871b1dae205a27fc19b007200bc06d8dcb07360e5400c84d906321c7c1778055003a00443d681a7034a05941cf8e29126e0bd45b088f70dfa14dc3cd8bc689b31eb4321439b8336372c3d680390c86066c01c802f01b60bbc0208dcb0f5a1bcc09b887f07360e640bc892f125605944f18e65069637241b0836716c2135c54182ab05da0e7c38f84bb8e761d043c181950aa22104291439f86261c7c4b9439b80821bcc09b81ad06261c7c03a8357096e08341338175125e059414e89e31c520b9c06480d305da16942d889ef08b10d5e38f86f31afa135c41a8787160d0bbe02081370c3e340c4cc89a11c3a24e45b2817902ea21fc1cc820d096e38a426b4285805e066c142887f045a0c840ff84bd0732125a142c39d05070f9c24b427190fe08b41908f1b050612e20dcc5670bf506b625a82710979036e06d8dca827f24bc0b2886c81b700e4379802f034e06940cd871f027e1e0c3ce87a31cba16ec41a87bf037206b443f80db09ae0a1425a880106260c743728cbd0b4d0a1626b81b9026e1c7c1cc83bb05ba203403982f5197a1cec18989dd198e010414241b985c236fc1da8a38827f00bc01c813f037206b411e8dbf14120bbc41e83e90fe6202c42c8cfe835b066c1ce81ac85df04fc0dc836100721bcc017819b05c208f46df8a0906fa20f41cc83b505de2514401895f0c320a446d987fe85df069c0d2858b0efe275c54241b9805e066c26c81ad16923b420d6c19b07ce13fa09fc0390e3e1bcc017819b10fe281c09b87ad01b62d8426b813f03fe010403a81ad03ce08bc0dc83430c560a167598e4b02e60b9c1068f0283731eb40dc89a6845f20c441a86c11551079e404880b0d8232320dcce4b1dee0b9c1a583131b7906b626b8b6105da059c229413f89ae1eb409b86f3027e0bb4229845906c220c447c413f89ae1eb409b871f0de604fc4af89631c963bb448b89dd069a0d3c1b08399055612dc25a8741041a09cc116826f0626154402080751b4a17ea09fc2e905ca01d41898cc681b700bc50387ad033604dc01c871f05e60d9c1f1834d12da059471481b90b163c6a029c61f107a33ac6738d4910bd00be01c81a7034a066c1ee80db10fe00bc09f81ad0b0a162c30f80530de620f438f82f300ea0ba44af8e4b09b6277446a8d3d0e7614c42a887831b92142437c88410e063c12029c13f035a161401780db10fe014c0cd41ad9b9604fc2bb802f07ba00e40cd871f05e606b44ee81111c960ba403a859709ce081a0d6c039005e0bcc38f883d0de604fc2bb80db10fe0f740cd8d3d0e7615442a985bd0f0616d425d8dc9008201d41c982e90626257c42084db0a12081c040413f805e036c1ee803903361c7c179813f035a3c6c020807505d2392c4ee8dcb0de620f439d8d3d0b4606542de8313072506b609f8039005e0bcc38f83dd050a06e40d68dca83730ba4712807516d106b641e86f305e61c7c72589dd1a7a1cec1ab85a31ae618444b8413f8072036c38f802b0a6200bc43f83dd027e1bcc0dc811f1c4a257c14881671b8e2d3c0d641b9907a1bcc179871f1e3601d4174895f1c9626a44ee8d3d0e7615443c185fb0d4a3be4360413f805e036c015887f033614d4029c3dd00a60e6424b8b4e80a7398c5f188071a920d0432e8662805f372c0cd83dd01b637d409f84970732187c43f81a7034a06e4017802b00a6079c40086e90dca1bb4429881d1e1d079e08f87190f7e159c36087ec80a700ac29f805310a61ba4400402f8372036c6fa87ad00721bcc0cd83dd027e125c1cd839f0c3e079c03a80410e3e04dc2bb822f0a66340c4cf8e1913321c140148e651c3a0d34174836905de) (ReplayFast.packedGroup 6 0x1e5c315831705660cbc19687a101fe17ac4318e870c061a443618dcd10aa132a301c6031126225457c4603963a225c57d45eb865a0cbc3cb87210f7617ac1ab86030eea1f4c58e8b171466229c2d08b25161a1fac3b947d3914a22a45188b1f162a1fac2d186ef0e9e2c2a2f5c32f05aa0b4440587bf0bd62c943ba8c831632168c58747bb96022bec3ba8af70b5a168c57c8c8315e91e8639082fb0f3b1e5c32847738e9e1bba386c9250e1a34b44498d268e1b223c4468d248ca3159430d42b38e420bec3cb86510c8e1dec2628213062e1e5c390857705660a743bc898910c6123c37ec3e702a9194639082fb0f2e18ac18b82d505a203fc3bd87790d3a202c3df86508ddb396c37746638cc631144518c468cc7229c4528c668ca32b646378339189222a444f8c6917fa31d2323c12309c20cfa322c5ff0672048c0ee8213048e2cc2315c6fb16a1186e72d875a8c07180c197832d06620aac580460398da2b7419e833918e622a462645eb85aa0b443df880b165a0cbc63b45a7899610f405a441d967637342b542bf8d421a7c3bf41e9898607a42768c45067e07e618b810e83d30f8408e81f903d2106c6338cf709020c440e58bbc83f3047416882c90ad617fc05a84cb0bf60e2c0f981f906da216c1cb8827191507a608e82bf03d2106e1f083e50e420c443348655165e384a1f2caef0b7a2cbc67743118e420ffc413882910821d620f4c3e1183a334467b83f906a2328420e841b1b062db441381e907fd0afe3c382f318390a9e1b281351cf60d32152c57d1b810a6e0208e2682372fd434f86a10f0100fe16082c5054a0a9c6fb811b020a083c096803f0482250201fc2a5054e00fc6fb80550afa046c00d807517be244c48888fd1c3a09a409b8de484d30b843f8835e82370c4415282a702360a6c03a84d70b4e08c402a8df700360b0c15f82c7058a0b04787887f1e6a166c3bc83e5096a04dc3d48e090bd609a42a980ff02521f4a2f5c7ad07ba1c7c17682e9005e257c5218c908623046c14d84d70b4e08c415282a700aa15f46fb801b05860b1c16282c10dd21ca42cd81950622330c65687a90ec603a466283a1931a0ab418ac86b0c8e2192188c3a51e6a32bc30c8609035e00aa14dc11b0b4e083415282a700aa15f46fb803f00360b1c16282c105360c5c71c8c2d0bd6244214dc69f0b36199c05d411b8b4e083415282a700aa15f401f828d058e0b04188829b02361e043bd87a907d1046e37186e905e6046a14dc3110b4e0a9415380550afa0afc14d82c705820654113830905e62f3c5f08c17062a1ea443b8d7d0f0212d401d872706820f0c267898d11d60e82188c5a7054a0a9c02a82bf058a0b0434f859b0a860c2413480ff02520c42134c019002202cc13480b68be3193c328859a8b4f0a9415380550afa37dc01f801b058e0b1416085a7042e0c5c71c808d1702244417985eb873a38744db8b5a8b4f169c15282a700aa0afc16382c1049a1e1c3d4887f0ef237e4394872709ae166c18482f31072193c42e8c228bcb154c42145a7854a0a9c02a857d1bee0b1c16083bb049a1ea443f877e8777085c18b8b88854b0efc02082a50afa0eec10b8e391222387443683b4854b0a941dd41a983ee06a46d64563806e02ba09fc619027d0a96152852d0c320ed409fc13f16c9157e18b8b868a47154c0d2450b8e5214b44a687fd0f0113fe3108dda897707dc2af438988ae11641c4830a8897301c2e08ac888730b6c6b2428f8aa601dc14744158aee38e21edc05508010e6e17083b7028626dc1af4329806e273a147c5510aa61e9401b828f193109be379883d1765095e4188f011091069601b80590049060e76f802d1c921bcc6e540db8ffa376a06cc2f5181d030e6b58998814b2e8406d83db014a2bfc06c8d290d2a19c436381671b92079464a8b5f0736072c0d285e70bb6344c68e808b016201dc0618247030506960e58b5f0d2a029457f8d09005617542f08d131a5e022c194870d016201dc4668243095e061c69b8d230c361e4443582ad13d5036612b80d881b72e841378aff01b609cc0d28d290b5e17142e08d1d1a5e142c68443db8d5a34a434a8da2830712ac62540a582c6029468485f111b234a40c18ba100d20f6c0d8862f030e348a0c1c25101b307945af40a58be2058c69485df014a045406c84390efd02960b185eb082a0cd403585f111b234a453e80db024a028405280a916be09445d083db036204e40c18024882b344c6978c010e6a132a0b1c5e50be600aa06cc5f11a5229f408a80dd01b203545d0825102c62d7a1cdc36103a6338c2078456871f19dc3634379948e03221abc35715f22bec44e8afe86af0d5c45488a1164d0d5e58e889f16410aae59188a91651064e3298655080506460368105025a062603681890e3214fc71087190a7e25420c4c1890096368c225804b0ce21b2c6d1868f0d2a1a442be8aad0426373a0c4c06d0096368c34786931c42062429f87191009012e0c8806b009604bc16a826280970644025819305dd012e0c8806b1b9204e4356804b0dd60aac29f87170e322a4c1ab838b01c2202c6f7435795222a342d184f9150d0aae7038950832337240ae81050272041c02580771c0e1ab427c8dcb01620de472987a114b5057609c86ad14620aac6e48191004a01847108e070a7e)))) (q (q (ReplayFast.packedGroup 6 0x44a1abc357062e162a217c21301fa091c55843578ed2005c0f48787071e320c1ab438f871e0c5c194438f8aa603621abc1e90a8618c40f48787002e1dd43b4833f062e01dc1ab84e10d62307416f8cf7085e158a1abc83905e6198c611401783d20cd419b8333002e0e3c225835705f20c5c41c84510b161e1c57d8d2f05fa198e4108e8088a3142c0dc444b871e005c1958333066e0cd40f482d505a2311c6228a4b0cc61e1c44e8c491896208422584510bf619fc42b87dc88a31fac084444b8f7e1f6a1abc38f002e0ccc19b833503d20c5c22883570d96162c3c38d2f1a4a20d42e0844a8d970cdc1c7833503d20ccc00b850b0bf6181e18b85bf89f200ca228c335062e07a41c7801706660cdc22880330a1613e42fd450b8f0e2bec68c85af1a4911462c585910aa61e1c2df8d10871f005c1958333066e07a41c7830f05f220e420e8c4b1a5e0c5c3c3858a883b208478c430f86560ccc19b833503d20b5416982c9061e142c18b8c4715a61e1c2ea8450871f07a438f801706560ccc19a82ed10c60e3c09e83171c3a310c56989850182123c5c283e105f203f4139438f8d260cac19a82d505a603d4019841d00ee03cc008804f0a7e35ec058838f04d9107600b832b06660cdc0f486070aa61e1c20e8d108c0f07a4164830f002e0cac1998337066a35ec3628607188e2b4c228cc410e62022c625845116891b1629a80328c0f07a4164830f0e3e1a4c00b832b066e0cd4176886301ea08343bd86e90d8a181c11446c589ea01cc022848d08ea306c174802d02660812246c073091a0f741f386151ca225e44954615969208f43cf448d891a0ba2285c5970b16164429985530aea1e1c29f8d38802f0bb40f484c30e3e0be4039850b08c60ba472589dd062e1314195833505a60b4400b85eb045203d42c58d5b0715005e38f80330b1616442a98d5b0f0e3cfc39e8e63002e1bc408445eb835e00ba2dec6a10d3a03d2285c4c30bd610ec2de88a511520cac2858c6918761fcc2308c308a1721f426185eb089a10ec41085bd114a07a438f82ed05f201cc173895f11fa0cac33a88571cc6185423283e704ca1e7c36e83590c02006c285805a8c2b1f7461f45eb8b7a229444f88a9098a0cac6358c750fe630cc2358273171d16f60f484c30e3e0bb417c807305ce392c4ee832b066e0cd456b85bd05da20c4228873f01162d1a2dec1e9066e0cac52984c5066a31c441a88a11cc61c0463381090c2a09cc5c6456d85ea07da20dc4c517d6308c23288a116f609b460e43119042116217dc4c5098607da159c7bf19c107a6159831b133a0acc18d87970e420b5416881e905f618ac188833909c21ac415f841b0f7e2c7c6c081070b7a2cbc6b0441b857e1ac4390862b0836041c2b68c67183a0b7c67b84310856360c3e28ca08adb1c842b685b79cb61d622b6c43108920f9405a83e70e9e02e220dcb1d158e2b5444c82df164210c457743118e4207a417d87970c560acc18d833f02261ac426282bf05aa0b4440587bf1a4d0afe365864f0d8907a6159831b0f2e130c20d81e9057e0bc410e83350eaa10741ab83111a4a34bc2d785c1106e3464225c38b1a0d10766e68c830b321dfa188c3570b8a170c2d88d051a52345c41b838a83d3106c159831b09da0ccc19c85eb03d22cbc17886ab158d07a619c833308360acc18d879703d216bc2e2831105e22cba188c3e10e42305c5f5844b07160c4472d856d0cd210720f4c2b30636106c27683390bd60ccc3cb81e905e230742e185b10b6d17ae13c8dcd0b3203d22dbc3e105660c6c3cb872103d20bc46028be9182a0c441c586690caa396c20ec85b0eb1106e26182b30f2e1c8420d83330c35106e18d879705aa0b4c15f82f1043a0cd417e8afb15ea168c2da8af708362bca17ec2d505a60bf468885a50b6e3464683841b8a7e165a17ec2d505a6170c2de85b11a02343429f8080857f0bf4087833e85671e5c39082b309860f8415f841b065e0cb4195821d05e21074597838719b216f466f441d87c2130c39087bb15d6180c5ab8dcd070d106e15f82b309860c5c16a82d305a20b0420d87e5066a0ccc07f8ad288370afc15983170f2e107420d82f101fe2ad220dc3e1062e17ac61e8ad10b8a16f42d8841b186e245461c45eb8e422cbc1c3441d857e0acc1f084c3062e1e5c19c8bcb186a0bc45ab83110caa107215fc2b309860c5c15f833902420cbc19a82f117950afe15f832b0e421e721c3c4cb104e0ffc32a8e12857f0acc1f084c3062e01d43cb872105aa0b4c16882c1057e0cfc5698c3505da1f941fc82e31c9625dc1c38c41011610944188837083d0e1e3a980b8857f0acc1f083170f2e13b419982bf05e22f2418881c51672077c1c342bf8e421dca159c79705f60acc2f582bf0ad604843e984ca857f17ac159872105f61e5c18b877b057e132c3ad885510821a7420e87d3867e112405a441d823a0ce435884c50fa50afe3cb831705f617ac20e82b30ae60afc08e83390d621314626887d0fa7092c62242bf867e138410986b1020a2a9456a82bf12d517ae20e82b3062e0bec3cb87210ee60cbc39082fb0f2e18ac2f581050f432cbc59d441d85661c8417d87970c560b5416888630ef23a1c197832d083a1efc38647738ad6186a20ec72105f61e5c348841d0d8a1942159c72105f6) (ReplayFast.packedGroup 6 0x22c5a141458226162400b80230f4607a410986c70caa19dc33a8247022e03f4555842f0e622aca08bc2f90169044e00b87a303d20b4c168877f0bf20cb41958113016a0bec01d82f31231044e00b802305aa0b443d1877f00ea07a438f832b065a0bd401d813d098a130c4af88fd052214d427a80430eee1ba404381131c7a372c0168e0c822709941db80d98f7e2002043c2170c0200ba011c7a30636162c3bf4017822619c40e681450046021c00b81e9022e1e1c2a980d9067a0bd46048ac10b5e303208bc1f9062e045a089c1cd028a008c1898087002e07a418b82f503d6044c07a85bd0446154c6048ac10b5e1b0c60642238f4607e413c833e83f31e8c2fd41eb83d2051417a8023062e07340438017098a3c440f586b10f46045c2fd41eb981a2fec2a98339067617ea0e6c023010e181a0a2c0230626021c00b81e9062e01dc08780f501e616f40088e070c0a02cc17d81bf0d0209140fb81eb04d620e41118c008047021c00b81e903f2008c0e68355087a04740a287871906107417984e106220cfc144876306a6116422e81cb08ca100c41a837a88cb318c56d85af18d50d4e33f88571cc60d4c5108ad315aa1bbc45387db15b10d4e731835314a224c21a9c5af0b82293c6ae8c50828b15a40a2883905e60d4a21ec1e9002e021c0fc8023039a0d5421e814510720bdc3318bd4887b07a400b808703f2008c0e683550f0e320c17a841d979e2f4c5e8833d0b5e2ad21aac435083a1e1c2a98354883b1e8c09185fb028a107441c82f717a910d608e80b486ab2f3462d82f5067a02d20e6c02303f2005c0f4871f03d607342a88681040620e41a9cbd50447208442e420383a607dc5b08073005a151a0f5c2f30ad9073601181f9010e005c5e78bcd039a2f2c19c833b05022ad42d285fa839b07a426182fb0aa605163d18646804707e4043801703d20cbc198831b0ee21c7c03a82030986088c00f8023039a074c17d81fb16c207ac17a802d05ce258c4858093013626942a885fb0a9e1a4c43c866b00b6051473d8642839b088c098801b0406130c18d807503d21c7c3b88331065a0cbc0fc8087002e0ac417a82e712be258c725891713ba0c441a98355039a100c0a18b4900820a6c01689a511b617e420dc4f50a690d56261845908a60d5437987e686ab20c438f807505ea0b9c4af88fd0a3e1e1c2fd864f11ae0dc2188c82906210d4e2a880230e3e106c0e6840306aa0d4c377845d0de2374220dc55108b2114c418867f0e82215c37887d48447080c26181e90e3e0c6c196832f002e088c4a28ae9027a0f7417a82fb016a11644108e9a8447080c0fc81e904460bd417d802f03d2021c197832d002e02d4302841b06360cc416982d10ace1e1c64186ab035e35bc0c3857d0a5d106e14486931b9a159a111c9631216080c261831b00ea1dc4198832d065e07e4043822308361a4c14481d305f62d840168093013603fc4df441b802e18c44b1890b12be23f42618075010e106c21e81d305f6071421a8b61005a100c049809b05c203fc2a8835b0bf214d41cc8e51076d10f621e895f052201d40f482d305a20a2422e802f06c206bc17784f50086119441f826488cb257c09a81930806236c3618464887b257c03a81e905a60b4421e82890cea00bc0d788570d860bbc13284f5008604d420188db08cb073c0168eb08837130c0f482d305a2106c3228453051200bc0d7864f16f611945f5464f89861e1c45286bd10ae09943ef83e717d91916261844f1336398c3cf83e70e022904377441b8986106a318c4c31052208420dc4590836227c5f7846516f9088e350820d1c3a261410184c305aa0b4418d807503d21c7c3b88331065a0cbc0fc8087002e21e431883e71d8e0e74111840314822fac44f88a517de2fb43f587bf0fb61bba318c20d1c9627744b1891705c2112c05d83b705de09941af835b00861bcc41a8437086a1d045a08551016a022c064444b8caa072c0df845908a6215c1bd4203863601d40f4871f065a0cbc00b88630406256c0db8abd05ce030470e8b77130a1a8405d848f038e0f9c1708c8884070cc4196832f03f2021c00b81e905e60bd40fb80b50ace320c28541f9810e005c0f484c504060cbc19683310636112c2b182f303f20afc28541f9810e005c0fc4563842606dc1208b7688970bd407e8abc8407131400b81e904062f2c22887a3067e0bd422544518d620afc6224203898a021c00b886303d20ce419d820308a2193c32a877b0dd21c7417a8073156a0b9c07e895f1c3a03d447e8985041a091424782ef07ce2cdc6444451840607a400b8f110d5e0bd45e8420383d20cec1ab8339010e005c27681f983f23c440dc41f98ad2080c05a4087802e07a43b4877503f2021c19f84510ac613841ab84bf0aee218c2c5858500ea084c0218e3914ce0a741ee83e713120b8425f8491073232241ac84410561158e0fc8775002e07a441c82f307c22f545e4882110ba19541ff4451802e1dd43b48087067e12fc0fc869d03d2158c22884e110720bdc5ea8bd31042107442c885d0f0e0e2c32a867f0d0619122b1c2f50b161e1c5e9445181fa0bd455a408783f21dd43b4801703d2112c17a833903d22f4c0438787098a048a225c121023a0d5e3c386b1057e319a0fcc35703f20d5c19c801703d20bd418b8087098a)) (q (ReplayFast.packedGroup 6 0xf7410b804116e2325c0bd8bb502d622746e9874f1771016e43e88790f0e1c8443180130afa16b42d885a905de085c05d83dd192e28ec5578ba702f601ac09485610ae6029c051816b00b6009c012416b873a04dc3d68a25092502ee177821710fa004c05d8aaf15de0f9c1708bf5076a0c8a05dc2ef10fa004c013852d029e1ff405d880b127e1524089c39d14c902ee10b8721002633e46a68bbf00d602ec1208275038e349c1f384c31ba61bd45ad40ef818203bc789410f85c20edc0a1835e81df15f4177808701820c5c3558c670ee215f40098217177a1a8405d86690caa199c0e581c9038e33dc1f38dd305c2141c1af8953076a1c0c37c804905b9021e06080130efe03bc04386191e2615f43bb86e906460a841ed86091001021e06086ab010e03be3c38e6c810f1dfc0098d6f0afa021a060cdcd1906005e34a868f00261dfc00b80878a5a009e02a8322802f1dfc009857d1cda1ddc3c386e9176e201c1918217077d004e16982d503d2005c04387870026009c07782f90182131417d811d022e1814087811302d63734347852d0afa14cc29f8d4082d71c240a7857d1ade225c6bb414f8a5a100430c8608822712fc16982d10a86245401782890d3e166c0a7410f80260304262811d01de0be417d8605022e12fc0138317010e005c0f48331021e15dc3b28543122a0a2434f859b0a5a061c02080bb16fe19a4225410f897e0b5416982d1021e00bc14481130afa053e29681af030d044e632889718bd043e6e6868f0a5a15f4299853f18a1030600980ef05f2009c18b808703d2030419d8331067a114456981f7022e18140878c430afa16bc2968c450d1e3732087c9150d563112060c787021e311c1978afb020a07dc08b80c1122a1aac69240c18f0e2bec68c850b0182373434a8b9e821f0cb41ab84e081df004c0138075062e07a438f80870f0e130c41c82f307c2147c09e86f31c96183c4bb89dd084a39d46dc81db0aa20732013c08703d2009c19d833701de130c179821c81df009c0098077021e021c16a82d305a20b0407781f7006e3552077c013021e0c6c03b814f01e616640778113004e0cdc19d8087002e131435882bf08a208746958d2905be120c66e8cb10396209c1228403076d053e01383370026043c16982d10c0a06a47034113804e0cec0098077021e0c6c043801703d20b541698835022600cc079853f009d044e08785990b2e0e2c299814f0226373415f81ea829f22244508d0a822735444458d04804f0c6c0f480870f0e005c3bf8599004e044c27086b1057e0d5c6c2847d090e33dc5de87790862072c3938d83048a100c41a82648227009c199831b0026043c0f480870f0e20e417983e118462f4c5f58e890cfe0e3a013c013021e0c6c0f480870f0e0cfc17c84c310720f8466f8afb1a5e3c7417e401383d2044c17a831b010e154c3c380170e3e009c07d8107029e257c72588fd13ba39d46ad873f09c21c040b583370efe16442cb838b005e23fc008801301de0834300822882d7154c10e88a1111630840418c12829f01cc38f809105d20b9c270846308fa087419b8d30804f009c0f4811305ea0c6c0438017029e05ac3bf88410b22060c47f402780e607a438f82f5010e154c01380971206243472589e705d2356c1ae41838aee154c3c385310716172c4598d5a82d70cec19b833d043a11c4567414f80e607a438f82f5010e154c3c382e71dbe392c01689dd1bb1044e0f480870aa61e1c07f871f062e0bd40c140bd898a00ba045c71f062e1922043c01703d2008c04585510226021c2bb85850baa010c05e856700e21c7c18b82f5053e023407e820d09c2080c14440bd802e008c04580bd03d1051674584dd005d02f641c84c30aa21c7c17983e1027a392c4bb89dd084a24cc3798dcb03be159a043c7a3002e07a43bf832d0656021c26182f30075021e04587a3002e1dfc195832d03d2021c0a2803a810f005c3d1808b017a13140f4877f0e3e0cb40898023010e257c09e814585ea159a043c5e70e3e1dfc189855111fa159c17a85350406021c3bb82890f0a061c28240bd802e008c3d1877f00ea07a438f832b065a0c4c04585510056159c17a802d007604f476f84c50986257c4b18e4b0406242c4ee809b017a1cf444f8740817b05141ee8eed00761b4c36a86f302d61174418873f112a30645ee80bd029d05ae1b08a8f06f5051601d845908a620c43a0873f0de6225445287df184d048e1b0883f06f5044e3d1832f0bb21dfa045c017004607a40458339066a048409184c505ea158a045c7a3002e07a416a82d10226022c2ff838b10161efc0a2816b124a1c244548d8882d705ac0fc82231a6a0ccc613422393aa0ccc38641f985da1cd44ea8d6882d7360469686af09c1051616882d50f7e202c0f48835098621640b58d670e6a3632045c1130b12005c01181e9028a130c41c808b04261b1c27686550cea091c5d0408b8986005c0118585008615dc0f486bd039a01c417b830f00760cb438f8317053e2f340458281167107360f4883909861c7c18b82f307c204f47258977084a074c21a8333065630d47448c4a828b044c0a281cd03d707dc08b41cd802e008c18b81e90e3e13842c280430aee01c417a829f011a09fc10681e905ea005c0e6832b061e2134239808b18b9073601d84731826) (q (ReplayFast.packedGroup 6 0xb6438a87651ba60e741e082ef008201742bb8b71004e245400b80130d56334c40580878eca00c202ec05d00260bbc04386e90f560b843c08643013d021e0098017004e167404385271c161c5c3d48720810f01d418b8013002e0bbc013859d0c3218943558dcd01761bbc39087670f52317c38b802b18a604cc2d5836e80bb004c00b82ef0082085c013859d10c61d8c6e9839d062e0f9c249816b130e398c47e8e0b0c322d8a013c013010e042400b802700ba1c8417781551cf60e7409b8a6a815325bc32581e2813f042439083230546235c0aa83e71191021e0098017010e009c02e872101021e04177887d068a1aac00987210f0202ec49f809f101621f43908c97062e31a461d81c30fd60f9c08d409f862e085c1dd85a11715021e04f8013002e009c02e82ef0152149c77f80b90c32021a054c2ef0026005c013805d0aee29e2053c395014318e473b8174813f004c00b80271cb601762a987a9006e14dc3878508804f005c009805d004e1ea438b870f0f821422043c39d0f5a3932013ce5b00260174390808710c61e0405c802702121bba013c2ef073a017473180270a5a053c40587fb197d009e009805d0e42021c43180270f01021e17782170026005c02e8721010e1e0454483130062027c05080b8813f004c00b805d0e42021c177821717621e04372809f0d2a1aac6b1409f842e2ec464b8cf106460f9c1508bf4810f0bbc10b879300261dac43e809f0dca1bfc37d80870ffa14bc0248317075202861f3816a810f085c043839d17ea157a04fc2ef0e4202e41ce809f1c161bbc3fe8a60813f1fe4043c3171855017600b876d0eca01742bb801305de021c01f87a905b21c3c38a8dd3073a0f044058cbe810f0bbc03dc72502a901762bb801700261d94177803100822dc2018ce63127e1bbc38787a8802f005c355803080b7196c332859a802f0d143498691002d00c602d8013010e0c5c01884c300ba01ec27582c30646317c2d18c5880f7345c2d18d0e80bb130c18b801318ce349419182c309d500c618b801300b6021c06880bb006204ac3c38d6f1abe319c2d28323014e00dc02c82a301420092018c01300b6021c068803100f6007c00c8317017601743c38d6f18ce15f4191852d029e0a846c0880b1cc6200443e862118f5017602d87210c3500c6018801300b6021c0688db68063004c02d808701a207dc08280a7025a02a404f801305ae00c405980b700ba046403582fb09e2030468b40d181fe029c094805d00d603046ab8d6f0b6a34fa060c57d0801029e58e8b150b462c2a043c08707c20342043c0c1014e021c3c3805b02562cec26580b5098a04142248af881a3030405380870f0e016c1f280d10256169a068c075062e1c842bb805b070e0bb417189631c96245c4bb80d102f6107c6f0818386da00ba0bdc3f9104e0ffc32a885b0a91030605380870f0e1c842bb805b01f6396c105875b01020c5c176812b00860f841c940a7810e1e1c02d801301fe029c58580639cb6018a053c0ff010e1e1c39080130176016c2da8e5b14b21d6c0318b03071602042f880a710461bba053caf90c06131426182ab005e11343ba815506d60c5c614408780b6004c6af80870aa603fc72d8b1d00c704a4031806b0a11021e02d8d5f002602ec35987751b0a0c8c16182a105463344242846d01822ef469286590cce152c12384eb04ea148c59d405b80b6245435580a7010e1dd43594087814e1aac02d89151b0a1acc053805b122a1aac2a180c119a2004c04340c1890a11e45de8cf70d3e325c2cd82ee81770a3418b832314a1029e3c387210d56016c48a85430aee004c05380430b361a7434f86970ef202ec07780c102130a3419140ef85c23ab2060c05b122a1aac3c38721014e17c42a1859b0cb61a7434f893f01821a5c32e80ef0732121423b846b100e33f469586e507fa10c45b540ef8f0e1c84376805b0a86029c2cd869d0d5624540778109110e226466b87ef1b11042666a8d8b0fde22346c340ef80b6245435587870e42029c2f885430b36196c34e869f127e03043bc801310b603bc0438cd681df2254446847f01de1fbc693843119f103be6558431196103065e18895111a221c5ce8bbf17821d3c42d84310dde2e6c3f78479173102ee10b8b71178622344438bbf17821d3c3778dd30fde0e745cc40a78f0e1c84355805b122a15dc2c9808105de085c02080a70176170c4fc891311fa05541ce813702e502ee10b8d51174e137c64b8d4f19d21d3c1f38dd2814f1e1c17780410aee2dc449f880b0147055472d839d172a0422043c2a10645016e04380c101de1e1c3908879062e1dec02d80a30d5633cc05d87f3014e330423b8bb481772a340bd8d1b1ae222646b9867f10b61d3c22186ef1ba6326c3fc83431981029e546872102f633cc3f587f30dde33043a9874f08c235cc68b883707b2304413a8b15134a0f9c1af40a38d56028c060808701de1e1c39083170ef6016c43c8a8d02f6029c68b8d1b08d61fcc66040a7814e35cc41b842d0175029e33f885b0861028e1ee80c1010e03bc18b87870e421dec02d8863014e2a3405140a78b8a22a452380ce8147030407787870e42021c18b877b00b6218c43e80a302f6029c3b78bb481771e1c2db40a78f0e374c17083b70e9e1df43558d73113e20dc2158d168147) (ReplayFast.packedGroup 6 0xb1c084808701761dd467283f9127e0b8406c40a3802e14e439086508107005c29c872100d6028c021808310c61ddc2bb8b830ca1020e04380170ad60344247808307ba0f9c08740d180d6028c021898913060a7450b84150177005c29c8721010e01ac2b580130ef617ec084893f0d4a039440588ac8147005c29c8721010e01ac2b580130b0a0bbc3bb877b0bf6218c08486a5010624fc405898301ca285c456408389220e741708083003e3222043c0170ad613142618b3a8107123c1f383e105c204ac6448015016501ae00b856b0a72162c4ce831f18c217e4390806d00d619440aa812b0fca0f7c1fc8e4309860f5c1e98c8480d7162c29c8e6d10f215ac5998c610bf21c8403b8713060a1d5c095867510b63c4477882731e51009e14583071481005e00b80130d56021c2bb803301461e1c5098027098a0afc7ad8d24804f005c05180d105ea009c0358013010e15dc019808301760b2c2f540d1802e2da403b806b010e15dc06d80dd01a203c4302843903e5034600b80870aee00cc06e871705b22da403b802700d6028c3c386ab01a202bc0d7803481bb005c5b48077004e028c3c380870aee00cc35580130f5214fc6a2803701a202ba06dc01716d201dc01380a30f0e021c2bb80330d56004c06d84c30e560c243d4853f05160b2c0278ddb1a8a0694275869b0ade1b0c69240db802e021c2bb8077006600dc27c81c0804f005c0438577004d034613682fb04d6349205dc2f50616154c13d406b81461e1c0438577002e004c05d82cd05b61ea403584d10aa60bd418581d080d7004c05182db0f52005c0438577006601ac16b84c5057e13c428540bb802e021c2bb803301a202ec13140d18026005c0438577014600cc26882f504c6020e2a987870d560b3c38b830b181e020c60e40bb802e021c2bb80330e2e0b6405187870d56004c26282bf09e23492051c017010e15dc01980a30c121c6430c8da71bb5028e06d80bb01461dac00b80870aee00cc38b87210d56396c0aa83e701ba381c177853f00d603d411482bf01a1037600b80870aee1aac1ce80dd0dde1fdc3fc8ddb0c3e332a06ec01d0042329c07c80f3057e09da06dc0bb01461dac00b80870aee00cc38b87210d56202c37d893f02c20e0c43e8e2b0a7e105c06d811305dd028e00b80870aee00cc05d87170e42028c40586fb127e05847788e631ba61ffc4008017010e15dc019801301ba03c403583cd0b750376146880b0d561a6c0cb841707822a5c1e5889114f5028e00b80870aee00cc05d87171b4e028a068ca9319f21bbc41584030396073c07840a38e42021c2bb8781002e02ec3558ddb05de375405180d11526037458f85a51ac21d240aa86ef073a042a06eca9301ba2efc72d84850dde042e3fd8cd281a3005c6ea834481471aac05140bb8e42021c2bb877701761a4c1a240bb8176021c3558d810b46358400b80870aee16fa05dc7210d56202c37d893f10fa374c1f380bb114a22641a28a7114f62a541fc843081771aac5488a7303261b0a043c017010e37541a28017010e165c00b80d10d56004c0198a8d0a6202ec085893e81a3202c00b8087009e1aac1778dd5072a03440408609068a35c2068c0171789028e1a28d88810f021c068880b0d5614cc08d805d1ae2369c549801700260b6438b8d810f0e1c840aa8daf07ce33e40948d890eea2e540518c69090211a45df8e1b1a4d04a66c08013110e1c346c384eb0861046e40586ab002e00cc6a68a7f0236352c3c3872102521efc38886ef0fd61fbc6a88779197203b42428ba682530f3c1ec8cb91a0a11b42348d510eea314a08dc80b1a9a1c543b4876d0f7e354462983cf090632e2068c6ab0a66021c00980d1021624fc08cca8d071629fa085c7870f52352c1c58d6e81a3021c00b88130dee14cc3558e63017600cc53f87230e3502ee73186ab07161c5c5468d6f1b5e1e1c3904087802e00c42088033010e14fc38c8e63068a1a4c34787fe810f005c2088026806300c402e84110065017638c80ba8063202c2088033004e14fc38b8d750f0e1c847368c830d262ff452c402780da00ca00bc013002e009c2be805d0062021c3d480d1057e202c29984fd1a8614fc16282d700d62c6407f8b2f1676130c275831706463122068c08700620174013857d0d56202c2998d711a7e02ee3df82d70a7d021e013853300ba005c38b87150062009c2be880b1a8500c602e8027002e004c18b80870f521c5c05d8767006102ee2be853318a1021e18b805d004e15f400b8721010e1dac527893e810f005c02e80130f0200c6084803080bb0c5c013801700ba1e4c38a876d00b617c4043883510ae202c63a4087804e005c02e871700261db43b2808680bb005c013876d0eca004c02e838b062e021e2998a4d0061017602e82130026005c3d480270eda1e0c18b8075010d027e32e810a810f016c2f8857d0d5614cc043809f0b9e3a34152409f81f603fc3d04087906e216c62b857118d5017600980170f5201740138769008615f43c186ab101614cc71c89131d16136c14889ab1a0625742e785c70c321b3c07d810501fe15440778a05167501ee18b84031491017601380430afa2dc400b801300f6021a013c0170026009c2ce82ef008201742bb8b71013e1ea405c8725127d027e00b805d004e0bbc009859d058e))))) (q (q (q (ReplayFast.packedGroup 6 0x994731806b00261bbc20182f507ce1ca45f3830b0526115c33e860b0cd5072e731806b002e004c26180e502461c8429c893f0eb20a2c183412385ee20e41868c0081cb004c27581c1102a1fa2068c1df12f9029609180e501a2194c32d806b002e1c9c43c858b006602943bb878100e60bd438f85f306261c041738dcb16ce258c5ae894f098a163c35781d904bd048e072806b002e048a0e0c01307a1048e0398122832f0d8405141238e4e21e42c580a50f021ddc17a86f3106a1c7c2fa40e581a21edc03580130e4e21e4091877902121bbc37c870103820394016819683830edc05180d907aa1efa072c7b701a21c9c009887902461de408486ef0e020c4c3bb857700d601c404382ef09ea03940cbc01310f21c9c0918779021239ec3db86ef0e02396c3bb8577010e01ac76b89f51d1605ee26e819a82471c9c03582ef09ea005c29c817b062e048a0bdcdcb1b3600b409a83e70385048e00b85390f0601ac37988350e3e32f2072cdfd026a244400780d312de097206ec893173d036e6e18e3881a3034410b80870f6e004c393887901b6042419186ef058e0b0c15087010f7e036206dc06b002e1e043bc85770a720bd404640d1802e162c01986610cb6005c00985350a7a18b43db872710f227a43c08807079e0c7c1e0882c814b14e443c8e6c80d7029403580330a6201dc00b8c6101ba039409a817b01a23ac429a858f0d5e011430f80a081a3005c2b3806b1c0e01dc0af80dc80d7037407283e702f6029400b855b00d625144af8eed11fa2c2406d8567006e1c043078e630c16262c09180d1041a084c08f81f10cd621f431486b70d45034605280dd01ca021c03a83e700d625144b1895f1dda2c243808e630246005c47e80db131600dc2b3860b0bee14ec29e860f1c3a261448b817b062e156c00980c901f607c4335887d0c52201c1cc83ad077e122416e82ff01a1048e39381f507f503960bd80dd00d6005c09183dd032e039413281c1128a085c4af88fd0bee180429a41c182f6005c05281808247005c64e810f05c205ec05280170f3e0d7c1cc818101ba05ec099806b02460abc0f1419785c205ec052806b002e0704176856700b206040688317128a257c70e8291130a065c091835a8387021c03a820512890706170817b01ba029403580170ace01640c08317128a257c70e88fd130a0704068818f07320edc09981e283830b840cb835b06be063c21584371801065e1cc83b7042e12220c7c35b08660d7a0c0c0370ace0b8463080770066273c058853d0a760e8c0c0417b81ba02940358017098620e41f082f302f60b840cb81c102e6318403b84091b5603cc07a80110036381c1068567031e18044de89591255070617983e11c9625dc211842503a6076c2b3805913a60adc03c83fe832f0bcc38f872710f21e0418982e51c9625dc211836d1b3505ee17983e106ca108c4bb8e4b1dee05cc204886118c201dc71b40dd80d6004c06e84c3107200bc277817b032d06a642c86dd0c263a220cbc2f307c200d46718c0114fa0fe418482e116920a4c14a827106b6374c5d0872708090376052802b03060f9c03580dd00ee042c70e898512be0a444d483170a6200bc2628213091e122443183990d5e064c71e8e62832720041548806830737b4017806d141a0eda06ec0a500d61c7c00b80dd05da159c6d680351e0e02c4043831700ea04f407d811f12c6084c48b80c881bb00d46d681ad005503663db80dc814b029406c802e82e71c7c179813c81b305cc00b858b00d603641b6883f02531c7c18b807507c23d544fa40a582e6130c09480170b1601ac00982130d5e13bc05281db04be252c49089e50bed029641c80a502f721646e54173802e162c2c2857700d605cc10980d9106a044c3798087174638e4489891111fa3874300839a82e7005c2b381f7002e047c2c583170252021c2bb806b016a0bb454582170e3e01d4173895f1dda0a440cd85f704ba048c096c3b7014504a600b858b010e15dc035838b0bbe174c2ed853b02520c5c09681f7016a1c7c03a82ed15160b9c106821712be0a24776842d03362c24087412d802e177c2e980370716176c29d812903e217742c580870b1215dc03582130d5e091c5458bbd175a1cd45bc412980d620d400984c310b204a435784ef1a5104a603582f30986202c0098183025202d418482cb052613ac3df8c92825320d40e9842912f60a4441f411b8dae371439d85510f0617fa089c0871c72244470e810b928a21b41ee82e10c2903c6179808c81bb21e440040d9802e036206dc135010e0bbc10b839d02e503661c585f681a3005c26282fb049102e63da8375074e1df2041c5870d8901ae0aa80b900d6021c00b8083023e084c26280fb062e1c8429c83e701a2337c03a837910c6224c3bb85e319b903460aa80170a721c841fc80bb8256194205cc0170106047c0098f5a810f010c02082ee810701ac18b80170ad6004c04182131676021c1eb84ea81470b843be40878146005c2b5806b062e020c1098b3b07c2021c5258c350e4214e449f83f9070e039405c87511895028e00b856b00d60c5c04182131676021c0098109064614e416382c3054213ac05184851966223449f87bf1969028e03583170106084c00b856b16760f8403a80a305da0b8c7258a1700260c8c16184eb0542) (ReplayFast.packedGroup 6 0x23603d808d02a9051617b814481a31c7417a813c811b01ac17a80d100f6004c046817d06f60704261830d036d05f63da83b70ef905160a181df1389023603582f50e3e01cc068802d00f6005c0098133028a07e418b813d0082085c046895f12c615dc47e88db03f60f6c64083230802186451e801b02fa0c2c1bf8900828b04cc0358073005a005c29a84f50bf903460de80d10f561b6c41a86f300d601ec5b7814502860edc05189db02d63b3c0c784370856257c72582f518020a444ee873b114a1f420b5c06b0026130c42c81c10245051606886df0f561b6c035802d0266051400b816a837b034436f87ab0db601ac016807b002e043c099814502d7021c0228082828b01ac17a8073002e236c4af809105ce04f417481f908c611f423a847b091a14d2068c07b00d6005c06881450a6a3b5c4fd8f2b021d051603581c31d9d034640580d100d63b3c4af8291106a1bcc3e340d181a204cc035802d00f6005c76b89f513fa3acc35388e705c20d841ac83991ca2078c2c28eb681a301ec08740a583b2056a03dc1bd00d6029403d871d00e60f9c17a82e912be0a4471e407b837a029441a86f300f603440a289f503ad051600b816b013a00ac2c580430aee0514035416b814a06f403d836b193e27d477b83e71621034605280170a6a05ac0e5861f16ca24ac4ba80d0839702940de8017101601ac03d86f3106a05ac03885350086072c29e8013039a0a740cd84c501fa351c26e81250d5e0c4c2bb877b0bde2be458f83d909e107360de880b106a1bcc03d89fb0f8d072e1b581cb13f61f3a0b5c1bd002e029403d806b05ea0f9c2c5816b0ef610240e1c95f05223b5a0b5c783014a01ac17a81bd106a1bcc06889fb13c623a2068c1bd00f63b5a052c1bd00f6005c390853907ce15943288a59101620c4052896d1dee05944bb89f501a2070a052c721002e02942c5803302d60734004800b07ce14e40de807b069e0d341cc899d06ce01341898202839b005c022853482d71c8400b8539014a0f9c2c58033037a07ac77b897701a201ac4b6807302d6072e016813508361ec20b5c1bd03d63bdc4fa896d02ca01ec00b8e5b0aca072c4228756814b0f9c00b8539037a02942c282ef1cda0c5c10b886302d5029604381f11dee27d44b6806b00e213d40528165002e14e439081bd00f601ac0e687b1026a072a0e6c02d0397396c2b286510eae1844405883110b6070e6c787c6837b01ec0e18137073a08141f3834f12da39940b28985039a072c30f81bc8397070c10283e7026e0e7403d834f12da059400b85390e4201ac4ce831300e6072c11141cd802e14e4390806b0b0a07343bb831310c6122c261807304470b8c176862a840b070c1ce813700f6263c03541f98b1600ca0e1c3e7038507362c2877a8387070c4b7806b03f207320fdc4f50086003a0fcc07105de021c27a8dcb005a04d400741c385de13d40e681f100d607e46e5802d038507e609a8dca83e31c840fd41cd80d6005c38081cd00e60f9c17a871f05d2257c49081f9040a372c09a8e630c16088c1148b5d00421bbc0f881150aa9088e0358cbb1b9508162df81f9802e162a0f5c1fb002e162c01983e703d614e403d8b110aca194429d8a590396202c0fc42038aca194429d853d14b20bb44d1883110160b8c4af82910f960dac0cf41fb83d6005c29c806b0026072c0fd81351b9615943288efb0a7614f452c8447033e066c40587bf098a03f40928afc83f7072c1f381eb002e14e403d834d03f615944e541fb802e14e41b5880b0aca194477d853b14b207e6223843b0336067c26282b283e707cc01741f58a6215dc01541f380d613141098d471dd212220f5c07b1bbd07a609a8ccc80f71eb403d81cd8396214439080170aca14e452c407b83961eb438081cd0f561b6436d86d300d6005c009807307ce0ba44af8e4b09b624844ee81e90b1600cc298853b0a6a14f43e1860b1b9604d40f5873d0e761544418810903e616ec2f98e7b0ece03d4119823b00f507ae36d87ab0f5a073438083e700d601cc1748dcb026a005c0f4858b006614d436c895f09b614c43e1860b12421e0c0f5855103ea2d7401081f083eb32ec03541f3805a04242dd8dd703e3073c703858b022a08a45ae85fb1e72007c35b86bd0d3107ae03586d30db61eb40e6870107ce01cc1748e4b13ba372c016801712c607a42c580330a6a1b644af84db0a621f0c29e853b1216029400987410136025c418889d110e076407d810904522d742dd80f500fa39ec3b8840300f61adc67e41e98f5a372c1f386df03a300b409a81c2839b0bd403541cb87be01ac00b807305e203444bb8e4b01223b12068c06b05e20f7c68a84c301a2372a072c307036d034617880d112ee392c77b8b3d0db638ea03dce63014a01ec5b781d080f701ec73180a500d6005c00983e703961ca42c181cf039a008408480e50ab107361ce81cf051a100c1e08a5c8397029448d40e589860394091407b839604241328e63014a004c0e684f100f607460e7891a80f7005c009802100f6162c5ae41099cc620541c2407b87ce042403d41cd839609940528017039a100c1f38a7514da227c44588a114e629dc538876b00f635e20e6c1cb04ca398c052893f039a13140e7860b0cd607ec035801308060e220e7c7290ddd0736052893f0396)) (q (ReplayFast.packedGroup 6 0x4fe02a837b00262124408870110cd01560a1813f1bb61864009805510920bbc1ce81371022398c3808dcb0fd20d841f3812d138504fe0a182ef0026024409f852080ab050c17780550c3205bc0438e41183d05be0a182ef0026398c408804d12ce2f1202ac14305de004c296816f00aa23d20a1c0130a420f9c0e881430c32063c1cc818d026a0114728892f125637ec7328e9101c90746009809a835329bc6cf418f87ce004c0c7839d092d063e0c6809a828702440a1899902cf38744364153805a01c446d414389ea02441f38dcb03a2050a0a2c51b03ea14720a1c1350026398c408804d0732148430c80870122291436c851b0a6214cc2fb410f8b0a1d82048c54907ce050c087896d0122372a0a1c013108e1bec2a483e7021e25b409b839d068e398c40883610fd1043e0b28013108e1bec0878b730a920bb400983e71326165c74e412d8266192c35388e502f1043e0098847022a37ec0878e9d0aee081a08ac53302f9043e00988470df600f473188110fd23a745b983e9009a1e543908c87034e0e2c149874d11a20efc1d6832b087e385c78440918026211c37d803d026a398c40887e906c20d341a383990f56004c04840bd805a03d407d811503b204b40a940b98b1607e4190887f01ea17cc3bf409b9cc60246408804c81170f8c0ed403d811600f43a2404d87d2200201ec145009a059c0ef803d01221ed4178809b0a8a0f74264409b8a92024602682f102ce01341b681df02b6059c02681df124225ec04d8154807b0244039803c8137059c026836d107a109c1ee810e81230bc4026403d807a050c1d78167009a077c0a2809106da056c48e89231242392c484897b013615441708edd1c5a1fc40464091807a0ebc3da877d06c23b740b3804d03be02f44bf87f0807b059c02681a906c20db40c7870101220b2401e830d053102460c781a906c2059c026836d0f6a1df40a182b707ba02e400981df028a022c0488e4f12c61544485809303f203ec1c5853b0a7a0ecc3d385fb03661b020c7c1a902ce01341b68013031d06a6045858b035201340b381df12fe02420edce4b143106a60098e9c831f159464341458116059c0168744825b3d5c491410d80260432094c0771e51043646988cf067613a2072c51d1a42146a05ec5390e421bec2b287e70ead028e106822b020a032a046c831106e06da045c155011a050c04583f7075e01340b380bd10720bcc051897713ea0b8476e835b028a38b41ee83f506c2156c0e981db084608ac08f84bf05121adc48d804d0de6039205ec08d0116013443b8e5d00ea0bcc1708edd017a392c3f840bd92ee023404583af009a059c0a18edd06b60f741b080bd106220f408687e311a1043625f8d7d03b6108205ec3af02860d6c1b08edd07ba01340b38e2d0846074c0ef81db097e047c11581a88147392c04583af028601d4134408d85de013405e89990119022e0b3804d01160db400982e1076e0fa40aa880110120432045c167009a028c0ef802d002615240458e5d05ee004c1f08ebf1c9e03ec07e85510d8217fc1c585fa81df396c597884a8147004c026816716de0b841db82ef01460fa41b08e09100203bc40488190c520e5c14b8293039e043474e87950b36019a086c83d0de604a43e840678e4204b2026cf370026043c1db80a3086e0b840a1818f14463cdc00983e901de188c314861905c20edc400810f014610ac21b83f107e60bbc0868e07009a18242998033051e1644335867115521db433c8cb71a76120c627404d876e01347038f3700260b841f48801102e03bc3118629021e028c215843706ee050c5b78e5d0b1607e40118aa90ec20aec71886bb0e52019c34c410d9e6e004c1f480ef05c20edc40088090c32043c051842b086e0f74177894512be136c4d4808d1cba043455441d781fa206a067c0fb019e03341098071023d022e2a980ff01150736356863a8397135c1158c0a80c7396c52c875f066e04ac03180ff04a62c7a0e1c7010fd107062988533178906f62718a2a836f1c843ca8a5883531b041444197994a04ac11041898366135a0b5cdf70c4d059e1db8167014504b62b5875a82471b6428d404b9c0e066c02580170d2a1a3c0cc40e5875e20dc40581970fa10236021857d0a66145c30c808d01de0376009887e817b01d40a18e1d02e60edc134408d8c320fa4077407b802e066a035c1050311005e6d1804a802701ec00b812d011a01ec035823d05e201ec046801300d6005c11e837d0382130c0724017811a01ec035801703520f8417880bd06c20e046f089771c9605ac0398ec4817b01ac0d480bd05e2005c2c583e1098601ec0468b4900260b8475184eb01ba048c4ce8539062639b403988631d8a0f2446f412390b2048a0d4c1b701ba023403d82e10c2a02f40e1806b002e3b3c379883503f2257c29884db05221f0c40582b481bb02346e540bd862e0234017806b00e2070c0228217017a218c0d480170a7239b42bb80d31d16251c009807b011a3a8c0de84eb0986077412080fd01ba09820d4c01300f6023475181bd09d6130c10b8839005e06a41208ba0837b01ec17081c3008a023460d861507ba07ca05ec06b00e2070c022808d037a085c14e898900f602345a482e1017a32220e1c08d002e02720decbbb005d06de03d815482fb14e4390856514b1) (q (ReplayFast.packedGroup 6 0x2b245678acb157a0f1c19381d7049609cc13fc3a1099d09ce02c867500c2075c12588c7157a21c4567847304e62a8a0ebc059118e2af445f8871159e1a3c34a86b9154611cc0d58dce80c3016433a8013057e1b0c347869115863c6c2be882f13ee14b4030821d1ab206ba059c0b30bb62b0c2f38ac10a8217bc5648059058a2b3c3bf868d03ae0c842c0801312ae22fc46389f315962af438583270f21075e05985ef1592016433a81d70d6a0b1c56582d31b95075e13f81d6858b016433a88711e2200ba13fc059002621c446386c1159e2af4109846715462fcc55d41d78166176c2f385ef00b219d429a8dcb0c1a010c06e8ec30eee1dfc3748729104a0c4c13b885715c2258c45f86c1122e0a045eb40b3805615dc2f085d515922b0477d872d03f216140218dc90a121b8c6f180be80b302cc02c8a2305962b32059c17d00b30b140598059159a287c13f81f9059239743608ac905aa1cc40d5803d1e2a04d4021856703ae054c48342c5959a20d416282cf159509fe0598059157e2b3429982d915863c5429384010b3e1a3c0248ac1035e25ac13f828707a62a6c55e841908b90b6602c8abf0a6602cc566869105b62b042f285530ce2368c16c42db80b22afc299894d0d2202cc5668a1d0ce625ac2ba803705b20b3c3058acb0c662b1413f852505620b7a16cc83d0afe07dc302852c8167016401580b3059317842ea82d481672b3402c802b0d220b6c16c4059959a0b24059805909f20b6216dc96b005d0b665608553016a372c0468dac8167396c27c892880b30b2456682db00b22b3416482db07162b0c2be82d880b319c41c58a1d09f214043058ac10aa6126c0598059003214b434782df8f6631ea16dc83d0ce2185c32b84f904962b042a9850285b30b2416bc4f91582154c19442d595922b3449d8ac0859f1f7456682cf10210b4e06e8acf05a62b2444a803b07b21efc16d8719050e1b1c0d98b96843b0b3c566867501ba2b3c00982bf0d86196c3ee885b09ae087444a8ac905a71c5427e42cf81ba2b3c50e888711162b2401d871506760f643df82cf0f5224fa167c0dd159e221c5648715111600ec1ec87bf1cc6004c50e85e1127e372c41c84d70fc219c437786c703561d9c34783bd07490b1644282c485970afc143821d01ba222c56742c9959a179c2f78ac112762b22163c88d058b037456742c38e421e545c842c18f5a0152035c12700d50ae6099804102a50ade3088d98832306440cd42a981fe0a6a065c135005a01c427a81fb02a602244b7891306262c4c49380cb07ba0aa215ac20d097907c609a81f11239086610c82348567081c30f8e82855f004c18981a6825b25bc6ed861902590aae096896e85530834152c3990979096e02081d917f2096c140429f853e3182151c03711ed0a863798eb8853f0104364419381ba064a025c1390095028e051823881b7010c06d40578082015a14bc61f1c8d0a5617a8746852735fc630428d942236b2085c1730215095e12b8ca4850301c45dd427b8082255213cc04117bd023641e808c80cf14e40334277873e0c820ffc3e703fd09d644d805484db03fc263426b80822f62134c9bb00a903062bb80c0834f1c840d342659c5600ca131c0dd1ca909861f18a0884bf0a2c40e425d85720152129c2e10761092606e8d1e847b0374403423381ba2002117c0dd0ffd08a606e85b282d70ee40b54221922a1752102c0dd1009080e06e88e083eb0bc473e8721010e03fc2be83930626378c0d387830d56173c4d581111c96257436b8e2483e703740aa83911cc624fc45b83ab102a200206ec0dd07d107c630e88f10daa27fc11a41eb9dae2764473414183be050458941db85c22d3c5a4835a83a3020410541bd85da0ca2089c0f1022506667518be3007a0e0442487af0dee01b40d883a3037902a60998055073a02a449340f38642162c63080f2816f36b401a80b682870dac5a78d6c826304c409b8f348237397434340bf80ea0a7a052c6d90f910046052807100220bbc27a803d010e02fc09a802d022b37740f440bf85de14cc052803d00220d9c3d683bd010e14c401580bf0aee1bcc41e82f70f9e27d44ff8e4b1d1626041cf816d10fe12f46fc83dd0cdd029601e801106ce1eb4298820b0de620f43e789f51c9638a2008c2ef0a6214cc008862302de005472d856516a6215408a401590fe0bbc27a8087002a046c37186e9028620245eb401580e20bbc27a803d0f5a021c00a8dc9014a1b9437c818f97ae067c3df411b85ea1c7c43f86f300e20bbc27a803d010e03dc71a8e5d0aee1de46f1839f053e257c72580fb01fa1b844ee822f0d82046a0b7c3bd04161b3437287030df205bc43b80f71e4a20040c6819d1cba05ac74c8840831b185c3c586711cba2aa20b7c6f3007a20d45eb87bf07b20f540cf88fb0c2e1e2c1ee867d08ad00461778533077a14c40b780110d521b32008c2ef09ea00f43d683bd010e14c40388011002a372435480a5906a202c38f82f51dd500563d681351dae00b447940118a6613d401e8531017e3ad409a836b005a004400a861d03322474052822a82df0bbc29984f5077a021c29888771b9e20242d98143194a04520a1c6cd00e200f43d686f3028604d41b5802d0c3a28da0a1c6cd01ee00f43d6802b1b9214242ea85d715521c7c17a88311dd5) (ReplayFast.packedGroup 6 0x139c45a4005816601cc01e82ef07ce02bc27384f500120b0402a871f05ea0a542a9845b12be258c725890f1216277439e8dc50f1220cc41d819b1dda1c1438386ad020e025c04c85c9000a00a40ea85110af215ec1a684f7057a1932059c0af1c0e04e40098e5d03f2162c4cb8e350dd61c9c3948dc9004a01f406a860d0c2213e433586b50bf502be01e805506d60bbc004801307ce2c4c47d896d12de20c40b282250d4e024c38f88dd10da116c03b80370166000c10a82eb05d20c4c3998737132e14cc0ad81d3015e03ec5168b68816700f41f38055162625bc3538d968127288c0db81a705da2cbc189807305c5019630c83990479018610c892680170dac5f28b12801300f402a86cf0da21bcc00582ef07ce0154589896d02ca1e346fd8013034e3a7418985770b160bac29980090a31002e01e80550de60bbc73e8139007a018402a836707ce1bcc3688013034e3a7418985770016257c3c68e2505ca038459781bc80171b3c77684db1c22002c28c4061807a01541f386f30de21b3c1608013194a27240be8d8f12be3bb426d895d1c3e069c74e80ed0aee14645aa851480b301c40fd403b80b2018455e827d1536135c0328abb081e2adc2098acd1afa00bc0ef80b505620f8c33f803b159e127c410835f10b61f6201dc05900c22af413e8a9b09ae019455d840f156e104c5668d7d00762b1c447889315962b243ef88590e95019602c8061157a09f454d84d71afa00ec5638499159e224c4448ac9159a00bc0ef80b50cfe3a243a5406180c2037455d84bf00b200ec5638acf01661a2444b881f04ce21a454d8a15081617b2030c4bf00b200ec5638093018e2ae456783c3112e01842558ab5064a09fa030c03b158e031c567889700c212fc04980d7008201d41ee8059005e287c1448df903a60c4c03282e3072612ec4af8e4b0aee3bb44ee80e90f0616b40dc40e9943a2b243ca87670e3e0a9c1378d9a818f12fc04980d700762b1c2568877095e2ad44548aa3018e2b243b48ac281af12fc02c803b158e08b41908f1b049a37e445487691591024e2548092818b14d42fb40b3812612da030c4bf00b200ec563803d033608ac1de8061159e225c01d8059051212dc0e283dd1bf20c4c0e980b309760d941a08ab7104e0e443f188d2816700b40398ebc80c312fc1de8ab900762b1c02c822b15461a2c144803d00c212b455d81bb0686087c55b894313220f8c22780e911422b32030c4bf077a2ae41e1803b00b208ac1448aa30336287c55a84b3105207140e9803d026a0d040fb846f005a263479d8529018a086a02cc03b158e01640598abd04aa2a8c0c280608167016401e803b158e043455c80611546094454d80d7159e12640598aba81af00ec5638059021a018455182511536035c01e8187156e0d940f2418780762b1c02c810d00c22a8c1288a9b01ae0f5c01e8e53071a0b340d9410d80b200f401d8ac7030a127c24a8aa3159e2aec1288a9b07c6035a049c03b158e2af4049805904aa0614551409380762b3c55e8ac7112e0e84017803b158e225c07480931576101c20683e3156e2b3401e83cd029a0b341cb87e6812703a42528ab5064a133c1e383c515962adc1a883910fc5019601682b900e2241c049405980762b1c50e81871536094412c8aa3157a016403283d70482091403e810c830f06ac0f2406580762b1c0e98251154601640c38243037e019459a81dd0d5e03da0dfc3d70361061e01d8ac704a22a8c1eb8a1d039204360e381b100bf017c032802481af00ec56380f70892222456640598d360162059c34307c6110455b4061830e00ec563806101661ab471a86e9047902ce03080590166075c06b80dd021902ce03081bf043a02cc06b41bf80b22b1401d8ac7093a2af412c8a9b030a06fc1218202843b01640eb803b158e096454d81bf00c2087412182051022004455f88b903c908765628239040703ac1ca41d780762b1c12c8a9b037e0914123818501da2ae42348ab4821b0184059810d118223141028203043a03b43bc410d959e02cc030803b159a075c4658acb040a0f2c10e810d01da04fc55a87c508fa2adc2158aba83af2b140eb82d4843b09040c241d780762b1c356862f0ba62afa059c061158a00ec563849d040a1ab431788c111962afc2e982d480c300ec3578ac680b300ec56386af10ea2b3c562803b158e016440c86ad0c5e2afc03681b309f2079454d825104b22a8c06b869f119617ea02cc205040601640308aa30d3e2b0c059824115461a7c01982031d3a0b5c71a40b38d3e0bbc11d857d1c69018601d8ac704aa094423f84870422035c54d8abb156a0eb419689b280b3080c102803b158e2d3c02c8aa304aa035c07b849507c62aea02cc69f096236c201dc059007621c446188bf00c202cc33a81d71b32092c347867a83af0184017403b80c202cc01d821d159500ee02c867500c202cc3618693159e0afc44882870075018603081d704e62b2c06e8287159e224455e42ad80262b2c4058e6317ad09ce03080590cea0b4c3ee41d780c2004c02c86750d8e1a3c34881ab158a27dc561850d157e22e4458406180c201644618871117e231c3608ac9159e2b2c55e870b078e0c9c3c881ab13d627b401e82ad14060c54407846709820dac55d8437156d018602c867500c2230c43888bf118e)))) (q (q (ReplayFast.packedGroup 6 0x10e40482a0806300542b3800502d6047c0fb8117016a0bfc0d181a105ba24dc29d86cc802b009400280150aa600c40e0804302720ef42ca819b0c321ab4083804b005615dc2e48b3f135d010e0028031064208e400a8025005a03741de84bd07ba018c02181d90a99018e002803104720c8406e83bd097a0f740168025002a077c2a640318062005407f806300d6049c0ae82b70055018e0cd8031802a03fc0388005007a04d401680dd077a0bbc043857d01aa032c30c8e63047900560028063002a08e4190858b049e03d403e807f02c61dfc440875d13810056031800500e203741de80870112066c07e8dcb002a257c4b18291122e00c472e80f7011615dc3bb8eaf0dd21c9c3948313047a03243148623041a12dc1f6845e811701c4002816d1e3e0332018c0251c7a00f200ac02500c602240cd80fd000a372c17a871f077a0374038803113a212d407b84d509a6005440588350a7614f43df8125055a111c595408980c6009401e82f7011207746e5883d06ce022c71440898336018e0128005007a04d4016808901ba0ef4177808709ea01644b1803100c600f40448071026a00b417784f5010e0452044c03d026a009400282390642162c17a80730179018e02180fd03b23cf2021c0050456135c6fc4031804a001417a8276804b0094018803502720014390804300c6381c19080771d0a069c7308793031d018e0188089000a26540c880250415017632b865f0b35010e6e58031804a010c012808905de1c8401887ab1cc61ee4077820b165e1aac405861700ba02cc0314031804a022400283bd047a2f5c30c860904150096044803101c6009401882ef0112038c6e48e5b000a00f40738a2901fe265401585f1013e1424306855d0cd61a4405d819a81cf0f8c0fa40e38062022400289950642066c0d38107057e02ee0ae819d025d00c6044800505de0ef406e87210176050c07180e704720c847608e85097a069c6fc85770f261aac40584d3085600c43df8ca281cf022417780dd000a00f4043857d01fe032a071c005028600f4070c3e3028102ee016803d026a0224177853300e600141de80dd1cc6058411e8bd70c32205405d80d504720c847228df900d2062206ac4f5010e364468140bb800a0ef4731823d0c3202245eb8609007a0d940f98a57127d0226002899502d6022405d80d50256067c03386ff0dea3c2206ac0d5017602242b580051d86160c2c48539132a0ef4390816b007a0f8c1b38efb02fa396c30886510a7614f430685df06060b74570866901b2209c57683d514a9035e79282dc81ab02ec0448005132a05ac37d8e6300ce2f5c0ce8303102a204c16e40bb81121c8429c80bb007a04d439080050a723a14761857705de0f8c06a80111c1e258432840d5811215ac0028539077a1c84731841f047a2f5c311878a81131c840028539132a05ac04480d51df6194429d853d0602080206ac0890e42001429c8e85010e378c7618577007a0bc41f18df30725022639080050a723a140438de300ea3b0c2bb82ef09ea0ef401e8135005a054c02c808912be25bc07e80cf03960f745898222819f0bc41f182e2818f1aac3618118816700f41b587d7011a3bdc4fa87ca815f2cbc266406390aa018a03dc07d1991010e03b8e0700532cbc0af402799522cf2012c06b0335005e7148bff1da900261a18156800b004c17780af0272001401a80091c0e01dc06e8017004e00a403680250a7e1bac4294029825238d43978996804f005c05780090b16166403d401785de0014057800909ce00d409c80771c0e004c015819f004a1b9c00b8a4d06361db40ce8bc70b75005e0578009000a037403b8139006a381c01286eb033e004c189877900721e6c0ce85ba801300f417780af0086005c00284f500120154009871f02160c5c4af89630dc2245c01385310a66143c72e80cf0ace38e42ff82130d81009e1778009007a015427a80170e3e02bc021810b12be1b8438287071c9627744b1891713520c5c03a80dd000a0f9c01a81390582004c01385770a2215f43b08e5d0dd21bac0638271019203ec080810300520d8c1b488e313da18f431c87910f8a1a944df8738805326a47768349073208f473f804c804f02bc01e82ef07ce009c0cd4017807a00141f380af05de004c3ca87211cfa037474e8577002e329409581970eb2132c37385611b3e166c01386911b75005e009803d05de0f9c0578e7d1d3a15dc1fc819b002e009e0218213191e38e200bc013007a0bbc00283e7015e39f474e858b0b32005c0d44005815e0bbc01e8013000a010c01380b31cfa3a7415783e70aee146436b80290f1902ce057819b016600141778043007a15dc26e81671221031e057819a81670bbc05780050086004c74e8317021600a64b189171cd1009e01e80050026266470e80270aee21b474e4027934207f417780af000a010c0bd4005815e372401e80af02720f9c002802905e2381c004805500260fe404c8e9d034e0c6c0738027004902662a9883d1dc62e4a014c2f101ba0f9c009858b132e008c3b08e9d0dd62e4c18683f91b92038c4af8b7517e23bb4242825c800b02bc00980b3000a1e543908e9d194a069c2cc80e10052138c083815d1cb625ac3ab4029802600f41f38005194a1e5406e88d115522024014895f012500a635280af05de) (q (ReplayFast.packedGroup 6 0x257c47e80f10aee004c04e85350266289c13d8d948123001406e80010026024478b81550aee09a43d6896d115637ec2c5859700df07b40024031925e05940b940299012021a013c2a90009000606e800104c200a4179871f004e00d40188b4f127a076c1248be310120d8430c86f3107a02cc052895f12f6278413b82e9051a108c69e873b00de01d425f85510f0602c46fc80df0efd0296002804509b60a44052814481671bcc38f84a100ea02cc1744031800a00a409b8b4d006102ce755895e815b3bdc4fa8ed4806300046e5400389ca0012000c0290062050c379883d015a24f41798809017a0004001800501ba092430c893d10122d3c379814302661f444fa8eb31c9605d413b87f1056902b60028029006204cc5a64031800a00a40138e630e02183c38f82f300622dbc5a78147127a366c12481cf01361c9c30c808d015a182402280ba815b398c64e87e306b5023631086250cd500c601482f3004e183c01b83e306ca023405980051cc61c7c0998031008a187c05688110c1202ee4a486848167009c03b80370b16318405c85671e3602c411b8208815b001465780871ce20d1a018c32100ee165c6ea804f0106395c0af8031029e03e435680ad12d608cc2538be8811b00141b28e630e0204cc7148dff12be392c1cc8caf1dda26a44ee823d0136384449985510a1214c473f4087800a08cc11783991bd100a60aa8005004e04dc1f1802906ce1eb41a6896d1bf6021c76089650aee081c2cb4087804e2cbc002802700520d9c1f181370f5a0d344b68dfb016602dc0028029004e0d9c1f181370f5a0d3477b89f504160234043880b0f9502de0028e7d052d02ce002836707c604dc3d6834d1dee27d4597808d0f962024405826301dd00a66e58ef102c200a4013c0dd016e009c50381db169e0b845a4807305e20d841c080b30de620f43f8871f13e2257c725829112ee2774716873b03ba1e0c0f387d081670554013c0bb06ce1eb40598005026e1c7c01340b3800a02ec3d68367026e02dc03982f107c60d344b68ef702ca25dc0678313034e20dc05984268177372c05bc02d016e02ec0a186f3107a030449e8809017b001405e88e68177001405b81df0182051c12480bb12463cac31280c681770014016813302a20d846cd871d0175031e5b78e630e02366c0e780c38e4e246a060c0b703d22474725871f167902f64ec87d081772d3c731825306b60f7422d895f1242271a05bc0b7028603840aa40b7932a398c73c80b7169e07cc1ad40b786ca0bc449f828b060e28fc1e9838c8167077401740a38b461cea04fca0d005d022e0b289e304ee065439e40898de620d43558b1b0e85021610682110109021e0408e0280ff0b440d8407984f200ba02bc0050a5a030430c805680c7135c17c8319023a1e6419f403f863a00fa02ec3dd16260faa02dc07112f1012e5b7804f178a13e40d2403d8e2e14fa018c22d1e4100961b582ab124d005e38f84d703ee114c22b82ed106239bc424401590ee1152008c4f5018500160088005002a01dc12785771c8a2da407d8e0701e600940e086ad002e04e401a8e610b2a2f5c30c88090c120a3c03c863e802f005400280111c0e01dc0798e4516d21ab40e0824f0aee03ec1908239007a03741de84bd07ba005c4d589af1dee26a45898e630325005e2e4855102bd004600283bd002a00c409c80350096004400b86190c52188c30480d904662a740c58e60802f0bbc00283bd1b520812008c2ef009615f401e80630f5a005c00a80311b5a009438f800500ea021c1de802b00ba027c02d80110c3218a46818e9f050a26644d080b7054638740fe82ed01ee028c4e88c0a8023012c17780310afa00140318011077a0094102822910121e940cd86ad020a190403cc5b90b91012e00b8015006236b40cf8035000a05ac2ad8567009614ec29e807f0c52188c04481ad016a008403c8121126e2bb2044c015000a05ac17c8872809700c40cd800500c60044012803d0f5a0bbc015807f0c32188c02588d5022226e466d8005002e03dc72e802b0b120ef406e801501b223444d8884f140101fe0188015033a005c0cf8005077a03740b58205045208f412f86e900fe397440b8e990ef101fe00283bd040a2024018819b00c6004401e87ad1e160092031cdcb0063001404382ef077a00540318011006215f403f85170c3208146d4806a80ff0bbc018857d00c600f43d68005002e01d404383bd01ba00944cc89a11cca25d40fe8b131dae028c441406b806e08a411e80438a121ee42b786168063018c002814300220094379803d0f5a005c17783bd01ba00c4035807f0112188c021804b1c6a03dc374818d17ad012e405804a80870094379803d0f5a00142ed88d5133225d40214089840a08f44048a2f094501fe0358017006200141de861911720812035c063002e00141de80150d9a08a4311816e80c70bbc00283bd004a398c04d87010c1e08f45eb86190c52018c299857d0f0e1aac3048417018e352c3918d3e80c700147318bd7002a005c01888b90bed005e0318025007a005c6e54063807a0f8c01288dd00c60bbc00283bd004a00f4731823d0c3238a46f88d0280c7005401e8135010e0bbc00283bd004a2d3473185f7047a14c430c8e2912be3bb426d81230fad010e02187cc80971abc76b878f0c6d) (ReplayFast.packedGroup 6 0x14d436686e3021d006e00280dd026600241708015002e24bc14e81650026006c08780d102a9006e0388317004d005e0328004802b0014000800b00120b840998f35169e051c1f582490286006c00f8149046618643128809001a24ac759891f1372239c31d802d02be327474f86ab0f790036002800101ba010413d817509ae364a005c00100120b841bd800b0026212440881c2801700047994009800a000402080a9001a00241b587ad002e005430f800b1012202c00e80f70dd200c401085310afa01bc4cc811112ea26e476c82a08043037472e8bdb1361002e000800501ba005430f80090f5a003437980a9001608d403083dd13ea0e6475986011d96364a00ac005002e002400686f30152010403a8021002a14c404080371012182411a80610c3205c44fa89fd07320e9474588ed0626034c32085af019100de00280dd001a002400b804101521bcc03a8021002a020424d85370a5600743748e870eee1ea40d5800101ba03dc01b86bf141d00de00080dd01ee1edc01b87fb011a0fb411384b6806f00140a68204802b00143d6813300620074404800b046a01841ee89f513fa0e6475988ed00d6186431d81cd02ea1aac1068014806300dc3728042804303740028001006e04cc29a85670d9a16146408e8f0802289c2bf831300320a7c43d401d800a04cc119808707323cb200bc001000a037400487ad06d600340548133008201c401688e70062282c0f5891d10120e6407b8eb31dee0814589861907ba364c0ba4009800a002473180a90266010400b861f003a15f429980b300dd0076002800101ba01042fb8531003a083c05086a50d5e03dc336401d8002182c64e855b1cc6135c0fb8eb1023e00640108c7b04621adc1444017800a0024054800d0266031401f804b125e24ac75989e31cca26e40d58001018a1c0401b80531cc6005c298852b0a6e0074119822f0756186416e86390d56018a00ec8091de6204200bc005000203740fb84d7018a1c7c7318949003a005c65783610fce0d1c1a583dd0da61164176873d0f061e1c468404b800a02a40068009018a00fc380803700a601d473181330082021c0258813102a0c6416e80490a56015c00e405380023d1a00ec00103ee135c3f187dd08ae333c00e4017800203144a4801707da00761f7801c80970014004800d015204cc02081ab0002037473180871022031401b84d703ee011c1f683ef003a0e2c0a7877f00322bc4509401d8c1e00dc38085090c1624b474f808d0b26149a004c005001a1c7c01682f500ea04cc00e897900b23c8c49589631246394400482e8803b0014006871f005a02a417a804b0626096c00e80ff1eb1007600087011cc614d42c28c810802189400c801b003a21bc0e780c30ddd012e0028001001a1c7c01680a905ea01d40998041009603fc2a98095012e076448184d71d66392c026c9d1008d012e00080050a6a161464084011b62189400c801b0e4e1ca448d81ab10dd011e06e8005096a12e41cc8b58801b001400080a9008201d4006836b0f5a396c3908023006200b4597820b025614c44e480670ebe1aac41886410f1e1f2a018c00506d607c44734023800220244058158801b000439080af0002001449f885102fa3bc41ca84451cf2058437d81091cc602a403a8133008200b407f80d50a5a1884312800d125e1ec450d8069035d0036002800114520104043827b0c1221bc7af4001800a0374000803107c20244179804b1b9202b46e5883d0de6023c022861f09ce1c7c01189f100ee36d4023807d08120ba400680530c1214fc0268717125e1dfc6fd85770a2d014e00280dd012200c4179871f00020f8403e82e5009602b46e48dcb0de620f401189f100ee36d404784e70066014c7498d5301d6121c5d5407d800a008c048871f009600c404784e70c3e01146e586f3107a0bcc4af8e4b09b6277428b80a31a790136002808f015a0b840008013009a0e6430f804502f1008e06e8005011e187c02580ad1d462d241708dc9000200c41f0809105e6004c72e858b03f2008c4cb8777057614f429d8409063e1c9c51c895f06e60b741ff88fd06b60a6403e81c5061a36744e9408f8122012c0568dcb0de600c400084a101320272025c00501ba000401883e1012204cc05682e1014a070405d808f107a012c022861f0136021c4d6860919da3a4c6a9409b800a023c1b6800107c20244497892b02ca247c77388e6809700c403b804a811f001406e8031014a02ec03b80ad00020f8404882f30026026c1cc808f1ca224bc0b28dfb081201bc2bb803d80661dfc132803c811f366c39382e116de1c040e7803109fe3754027808f18f502ee00083e10122077c016854c81670acc4d088091272021a052c005015a0b84099800100620f8404882f3002607e44cb80830a621024022861f12be23f44d48cdb010d00c600280a50002085c02080910062372c179831702e601d4078883d0de62ebc4b185b1122e3852056c0050122000413480ad00a900c60028091000204cc05482e100620014000806583c601941b840a5800a00040098e5d042e0104048871f05e60c5c0b9807501e2257c4b18e4b0aee23f426d89a9122e277406480fb014a187c4c581450d9e143c6e5883d0e82154476c85fa814b001402080750002085c18b809102e6258c48b80c901f6))) (q (ReplayFast.packedGroup 6 0x4600380050016000c1ce836b025a249a007c13702fd00360168f448017001c000813e8013004c003c0010006001409880090016001c03b800d008a187c19084e7001e00542bb85990b2201bc4d08111127226e40da8011005233ea008c009005d003e000800301ba3c1c2c581f90bd21dfa003c001000a000c004800702620034022861f06420bd4273871f001e154c6e586f30022081c2bb80331b62022c30486e9125e021a008c00300020014004800d001e372c03980070e3e0bd41908045026226644d08e1d13be24e44e88d5b01ee011a007c0030642002c2c580b91b6208fc279400d800600240058bc509fe3754040832103c236c2004c001000a000c06e8131001a01dc00780450c3e0c840088533002a15dc03789991342399449c8e5117ee005c1cc80090979005e0028577008a398c01482b2802b0374001803c8023000c0008005001a0c84007861f008a01dc09881f90172265c7588531041a1abc050400f800600140068077178a376c27f804f010218640078609064224f407c8db1046e1bac0a58da0801f000c041400d800a000c00080dd000e04c4016800d09ea011430f801101ca0c8417a86d700e63cac007892f12c639445fb89d105490046002800d008a0042006c00301ba00b40038bc51bb614c404086190106154c304832105ea24f4039819504da025c481890d1c9626d476685d10d5a07fa005c003000204ec0f7823700f50026000805c800f0014001800706423b040e082c30aee165c355861f0a2601ba003c0030b163b02001c00500060c5c0058017020a001c03a829a800f0054004801b0007000400280dd0262002c004800d005614c400b86ad020a00642a8800712263a2c47e89a91356000c2e883990f0616340c940078002001406e8009000e0034015801909f6097c005801700da0414107801d002a00fc03a804104f203242be83130a6e36c43bf86e90f32035a00cc0dd00020014004800b001a00ac00b86350d5a083c2988131000e36b401a804101620064053401d8012003400a802f01ba001400587870d56002401581050c6a01b415f8b1d00fe284a006c001000a005400580091bea04c42bb800d122623f426d829100de007c00e800304f60e6430c8395040a012440c81b0803b00042c98007001225a4308801c803f002471e8dca803b0004004894d0c1a155a00ac007002a2cbc06e8001001200ac003812b1b5a002c05a8635005d005600580070aee003448984db00de0742006c577000a0024005807500f1001e0038071001600240068317021638bc013400d8002001c009807100160abc65280271222387437e8092800f002c00a80071d3a0bd40068195062609dc717801c801b00040028015000e3a7438f800b05ea154c098800d0de6022c49780f700e2010439e89dd1c9609dc0264007800e14c4004800b01fe1aac00f855305ea1c7c3c385d11166376200fc00b0d560054003853100121c846d883131b96202c72f801d800a0024020801c802b001c00580710aee020403789a103fa0052003c00b01fe00240158577000e154c17a8dc91b96007c01085090a8623fa010c00505ea010400580ff0e3e02fc189803f0dc61b9438186f900723c9416e830b00d200ea00fc7870111001e0008005001200ac2bb800b01fe01c40208721003e32943ca8de31bd6244c48884db120a01bc6e48a23036e001c63e8e04803f00340118009005615dc00580ff00e21aac6e48e5b18fa142400a89131d16136c4d585cd00de001400080dd0aee088400a89130522002c35580091bea1eb40988041000e236c36a8a99110e1f1a00ac0050016002403c400b800200140058013001200540cb801f0056008426c81828043000400980550331007e00280010016004c0cb8217001201042bb8112803738bc0854015800a002c00980090082005400d8e9d062e042c4b18917003b0a04017401b800a14c410b80410aee02044e68206802b001400582170012010401585770b0a187c71c80db1226244436c8eed1c3a377c08581548017000400280091bea00343d6800b0262010430f8017041e37944978eb31bf626e405b80150a62001400080dd026218f40508f0d10121a9408d40158002001406e800b001204c400b8de5125e37ec05b892b12ea0a741078df5001a1eb403a8015008200ac2bb80d306261b344208ed71cb9005e004802e802b001400080dd00160024098861f001a005400b82f5003615dc00e8e5d00a2257c47e827b005d007600080050012006c2bb802b0a620034005861f0262202c0178de51cee3aa200dc005000200240058131005e00146f2893504d5005e00280231cfa3b0c2bb82b2802b000406e80050c3e13d403880091bea04c402081fb11de1ec44b189a1125e02dc0a28ecb05ea1b5c4e88277180500360048dca80170274004c001000a010400482e1002a187c005898b125e24ac0aa81651bf60a7448f89b71a06003418b8c9d0ace1e7c38f807506c204f41498e9702b5003600280150016262c02d892a80170004002800b002a187c00481331e6a2d3c1f58143001a24bc4958dfb123e340c473802d19390056000800500120b840998041002a085c00b892f1d66059414e89b900360c5c00e81550e3e01d471c813d019216ac2d782ed01f6041431c81f70c0a0e5200ec0dd0026) (q (ReplayFast.packedGroup 3 0x306c1414009800a000c000800d178a14ac004809f1bd9002600480dd000e000400280030b2e3c5c6ed8619001a306c13a800b12de192c0bb8007000a000c042400b800a001c007800a801b001400180dd00120004099801109ea011430f800d0382004c17081550e3e00542bb80330c12021c4978eb313c626e40b4863909c61a942d685a104ae234a00ac003000a004430f801305c213d4022800d038204cc05985168027001c0058005073a0092006c0050012037400080030266162c4cb87611e2e0c4c38e8013001a0602009c00b000a001c3d68e328023000c0048005178a14ac6ed86190106182400882e10155) (ReplayFast.packedGroup 1 0x700060004002800d1836002430f800b16de0b846f68b490c2a0554017821102ee24bc0b28ecf00ee017c506400b8002001c002800d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529656 : (runProg 6 (evenMask 217) (s529656,get4 s529656 0) p529656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 51] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h44 h55 h59 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u98 := (R Z5882 u34 34)
  have u119 := (R Z5887 u55 55)
  have u123 := (R Z5889 u59 59)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have good : Claims4 f s529656 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u123 (R Z3047 u115 115) 123),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z716,Z3854,Z716,Z716⟩,⟨(R Z1498 u85 85),Z5371,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2107 u42 42)⟩,⟨⟨(R Z244 u85 85),(R u119 Z3257 119),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z819,Z4574,Z819,Z819⟩,⟨Z1570,Z5516,Z1570,Z1570⟩,(R u109 Z2364 109)⟩,⟨⟨Z358,Z3341,Z358,Z358⟩,⟨Z1120,Z4858,Z1120,Z1120⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5708,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R u76 Z542 76),Z3604,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1324,Z5209,Z1324,Z1324⟩,⟨(R Z2001 u55 55),Z5863,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3134 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z749,Z3990,Z749,Z749⟩,⟨Z1521,Z5411,Z1521,Z1521⟩,(R u123 Z2229 123)⟩,⟨⟨Z276,Z3280,Z276,Z276⟩,⟨(R u84 Z967 84),Z4760,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1587,Z5577,Z1587,Z1587⟩,(R u109 Z2424 109)⟩,⟨⟨Z395,Z3415,Z395,Z395⟩,⟨(R u119 Z1175 119),Z4896,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1798,Z5739,Z1798,Z1798⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨(R u76 Z596 76),Z3651,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1363 u59 59),Z5266,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2032,Z5883,Z2032,Z2032⟩,(R u119 Z2875 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3188,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z771,Z4266,Z771,Z771⟩,⟨Z1538,Z5455,Z1538,Z1538⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨⟨Z309,Z3303,Z309,Z309⟩,⟨(R u84 Z1008 84),Z4790,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1609,Z5627,Z1609,Z1609⟩,Z2481⟩,⟨⟨(R u65 Z443 65),Z3460,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨(R u45 Z1873 45),Z5764,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2759⟩,⟨⟨(R u109 Z651 109),Z3730,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1388,Z5305,Z1388,Z1388⟩,Z2048,Z2947⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3210,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z801,Z4434,Z801,Z801⟩,⟨Z1554,Z5484,Z1554,Z1554⟩,(R u109 Z2323 109)⟩,⟨⟨Z336,Z3320,Z336,Z336⟩,⟨(R u21 Z1038 21),Z4817,(R u21 Z1038 21),(R u21 Z1038 21)⟩,⟨Z1646,Z5660,Z1646,Z1646⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨(R u106 Z495 106),Z3522,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1288,Z5147,Z1288,Z1288⟩,⟨Z1960,Z5808,Z1960,Z1960⟩,Z2786⟩,⟨⟨Z692,Z3813,Z692,Z692⟩,⟨(R u21 Z1449 21),Z5344,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2064,(R u106 Z2986 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3052,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z720,Z3868,Z720,Z720⟩,⟨Z1502,Z5382,Z1502,Z1502⟩,(R u109 Z2122 109)⟩,⟨⟨Z261,Z3267,Z261,Z261⟩,⟨Z827,Z4618,Z827,Z827⟩,⟨Z1574,Z5526,Z1574,Z1574⟩,(R u45 Z2385 45)⟩,⟨⟨Z379,Z3376,Z379,Z379⟩,⟨(R Z1124 u85 85),Z4870,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5715,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R (R Z2600 u55 55) u59 59)⟩,⟨⟨(R u76 Z546 76),Z3610,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1332,Z5214,Z1332,Z1332⟩,⟨(R u119 Z2011 119),Z5867,(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2856⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 Z3147 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z755,Z3999,Z755,Z755⟩,⟨Z1526,Z5426,Z1526,Z1526⟩,(R u123 Z2234 123)⟩,⟨⟨Z287,Z3284,Z287,Z287⟩,⟨(R u20 Z993 20),Z4774,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1592,Z5592,Z1592,Z1592⟩,(R u44 Z2446 44)⟩,⟨⟨Z402,Z3422,Z402,Z402⟩,⟨(R u20 Z1201 20),Z4900,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1813 u97 97),Z5745,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R u76 Z612 76),Z3686,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u123 Z1371 123),Z5274,(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨Z2036,Z5890,Z2036,Z2036⟩,Z2892⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3197,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z775,Z4322,Z775,Z775⟩,⟨Z1542,Z5461,Z1542,Z1542⟩,(R u45 Z2305 45)⟩,⟨⟨Z321,Z3307,Z321,Z321⟩,⟨(R u84 Z1012 84),Z4795,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1627,Z5639,Z1627,Z1627⟩,Z2485⟩,⟨⟨(R u65 Z452 65),Z3470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1257 u17 17),Z5101,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u109 Z1911 109),Z5777,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2772⟩,⟨⟨(R u109 Z659 109),Z3758,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1422 84),Z5315,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2052,Z2968⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z3235 u55 55),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z805,Z4455,Z805,Z805⟩,⟨Z1558,Z5500,Z1558,Z1558⟩,(R u109 Z2327 109)⟩,⟨⟨Z343,Z3324,Z343,Z343⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4833,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1653,Z5667,Z1653,Z1653⟩,(R u113 Z2515 113)⟩,⟨⟨(R u106 Z504 106),Z3555,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1297,Z5171,Z1297,Z1297⟩,⟨Z1965,Z5815,Z1965,Z1965⟩,(R u119 Z2821 119)⟩,⟨⟨Z699,Z3823,Z699,Z699⟩,⟨(R u21 Z1464 21),Z5358,(R u21 Z1464 21),(R u21 Z1464 21)⟩,Z2068,Z2994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u123 Z3079 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z730,Z3881,Z730,Z730⟩,⟨Z1508,Z5388,Z1508,Z1508⟩,(R u106 (R u98 Z2180 98) 106)⟩,⟨⟨Z267,Z3271,Z267,Z267⟩,⟨(R u20 Z895 20),Z4694,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1578,Z5530,Z1578,Z1578⟩,(R u109 Z2410 109)⟩,⟨⟨Z383,Z3384,Z383,Z383⟩,⟨Z1128,Z4875,Z1128,Z1128⟩,⟨Z1782,Z5721,Z1782,Z1782⟩,(R u84 Z2669 84)⟩,⟨⟨Z551,Z3618,Z551,Z551⟩,⟨Z1337,Z5224,Z1337,Z1337⟩,⟨(R u119 Z2019 119),Z5873,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z2865 u55 55)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3158,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z760,Z4030,Z760,Z760⟩,⟨Z1530,Z5438,Z1530,Z1530⟩,(R u44 Z2248 44)⟩,⟨⟨Z295,Z3291,Z295,Z295⟩,⟨(R u20 Z1000 20),Z4780,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1596,Z5603,Z1596,Z1596⟩,Z2455⟩,⟨⟨Z406,Z3428,Z406,Z406⟩,⟨(R u84 Z1215 84),Z5062,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1818,Z5749,Z1818,Z1818⟩,Z2748⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3692,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u123 Z1380 123),Z5284,(R u123 Z1380 123),(R u123 Z1380 123)⟩,Z2040,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z781,Z4350,Z781,Z781⟩,⟨Z1546,Z5465,Z1546,Z1546⟩,(R u109 Z2315 109)⟩,⟨⟨Z325,Z3312,Z325,Z325⟩,⟨(R u84 Z1016 84),Z4801,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1632,Z5643,Z1632,Z1632⟩,(R u49 Z2491 49)⟩,⟨⟨(R Z480 u12 12),Z3475,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1262,Z5121,Z1262,Z1262⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,Z2778⟩,⟨⟨Z665,Z3767,Z665,Z665⟩,⟨(R u84 Z1431 84),Z5322,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2056,(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3241,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z809 76),Z4494,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1562,Z5504,Z1562,Z1562⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z348,Z3328,Z348,Z348⟩,⟨(R u21 Z1084 21),Z4847,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1657,Z5679,Z1657,Z1657⟩,Z2522⟩,⟨⟨Z531,Z3561,Z531,Z531⟩,⟨Z1315,Z5189,Z1315,Z1315⟩,⟨(R u98 Z1969 98),Z5829,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u119 Z2828 119)⟩,⟨⟨Z705,Z3830,Z705,Z705⟩,⟨Z1479,Z5362,Z1479,Z1479⟩,Z2074,(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u123 Z3085 123),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z742,Z3888,Z742,Z742⟩,⟨Z1516,Z5396,Z1516,Z1516⟩,Z2189⟩,⟨⟨Z271,Z3275,Z271,Z271⟩,⟨Z934,Z4707,Z934,Z934⟩,⟨Z1583,Z5560,Z1583,Z1583⟩,(R u109 Z2420 109)⟩,⟨⟨Z390,Z3390,Z390,Z390⟩,⟨(R u119 Z1164 119),Z4880,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z1788,Z5728,Z1788,Z1788⟩,(R u84 Z2674 84)⟩,⟨⟨Z564,Z3644,Z564,Z564⟩,⟨Z1341,Z5242,Z1341,Z1341⟩,⟨(R u119 Z2023 119),Z5877,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 Z2870 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3173,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,Z4194,Z767,Z767⟩,⟨Z1534,Z5446,Z1534,Z1534⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨⟨Z299,Z3297,Z299,Z299⟩,⟨(R u20 Z1004 20),Z4786,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1603,Z5612,Z1603,Z1603⟩,Z2471⟩,⟨⟨(R u65 Z434 65),Z3452,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1225 84),Z5073,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u98 Z1848 98),Z5757,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2755⟩,⟨⟨(R u45 Z628 45),Z3725,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1384,Z5290,Z1384,Z1384⟩,Z2044,(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3206,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z793,Z4386,Z793,Z793⟩,⟨Z1550,Z5476,Z1550,Z1550⟩,(R u109 Z2319 109)⟩,⟨⟨Z332,Z3316,Z332,Z332⟩,⟨(R u84 Z1020 84),Z4810,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1636,Z5654,Z1636,Z1636⟩,(R u49 Z2496 49)⟩,⟨⟨(R Z484 u42 42),Z3512,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1283,Z5140,Z1283,Z1283⟩,⟨Z1953,Z5802,Z1953,Z1953⟩,Z2782⟩,⟨⟨Z682,Z3774,Z682,Z682⟩,⟨(R u84 Z1438 84),Z5331,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2060,Z2979⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u123 (R u119 Z3248 119) 123),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z813,Z4514,Z813,Z813⟩,⟨Z1566,Z5510,Z1566,Z1566⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z352,Z3332,Z352,Z352⟩,⟨Z1116,Z4854,Z1116,Z1116⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5699,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R Z536 u12 12),Z3599,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1320,Z5203,Z1320,Z1320⟩,⟨Z1978,Z5853,Z1978,Z1978⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z712,Z3845,Z712,Z712⟩,⟨(R Z1494 u85 85),Z5367,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2079,(R u123 Z3038 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u123 (R Z3049 u115 115) 123),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z717,Z3860,Z717,Z717⟩,⟨(R Z1499 u85 85),Z5372,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u109 (R u106 Z2110 106) 109)⟩,⟨⟨Z247,Z3264,Z247,Z247⟩,⟨(R u76 Z820 76),Z4578,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1571,Z5519,Z1571,Z1571⟩,(R u109 Z2365 109)⟩,⟨⟨Z361,Z3372,Z361,Z361⟩,⟨Z1121,Z4863,Z1121,Z1121⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5709,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u76 Z543 76),Z3606,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1326,Z5210,Z1326,Z1326⟩,⟨(R u119 Z2006 119),Z5864,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2840⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3137 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z751,Z3994,Z751,Z751⟩,⟨Z1522,Z5413,Z1522,Z1522⟩,(R u123 Z2231 123)⟩,⟨⟨Z277,Z3281,Z277,Z277⟩,⟨(R u84 Z968 84),Z4768,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1589,Z5578,Z1589,Z1589⟩,Z2433⟩,⟨⟨Z399,Z3417,Z399,Z399⟩,⟨(R Z1176 u85 85),Z4897,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1800,Z5741,Z1800,Z1800⟩,(R u113 Z2712 113)⟩,⟨⟨(R u76 Z597 76),Z3675,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1366 u59 59),Z5268,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z2033,Z5884,Z2033,Z2033⟩,(R u119 Z2876 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3189,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z772,Z4270,Z772,Z772⟩,⟨Z1539,Z5456,Z1539,Z1539⟩,(R u45 Z2297 45)⟩,⟨⟨Z310,Z3304,Z310,Z310⟩,⟨(R u84 Z1009 84),Z4791,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1610,Z5628,Z1610,Z1610⟩,(R Z2482 u108 108)⟩,⟨⟨(R u65 Z446 65),Z3465,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1236,Z5087,Z1236,Z1236⟩,⟨(R u109 Z1899 109),Z5765,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2760⟩,⟨⟨(R u109 Z653 109),Z3732,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u20 Z1399 20),Z5306,(R u20 Z1399 20),(R u20 Z1399 20)⟩,Z2049,Z2953⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3211,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z802 u12 12),Z4435,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1555,Z5486,Z1555,Z1555⟩,(R u109 Z2324 109)⟩,⟨⟨Z340,Z3321,Z340,Z340⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4820,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1648,Z5661,Z1648,Z1648⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z496 76),Z3524,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1292,Z5149,Z1292,Z1292⟩,⟨(R u98 Z1961 98),Z5810,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u119 Z2815 119)⟩,⟨⟨Z694,Z3814,Z694,Z694⟩,⟨(R u21 Z1452 21),Z5346,(R u21 Z1452 21),(R u21 Z1452 21)⟩,Z2065,(R u106 Z2988 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u44 Z3064 44),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z723,Z3875,Z723,Z723⟩,⟨Z1503,Z5384,Z1503,Z1503⟩,(R u106 (R u98 Z2170 98) 106)⟩,⟨⟨Z262,Z3268,Z262,Z262⟩,⟨(R u113 (R u65 Z866 65) 113),Z4626,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,Z5527,Z1575,Z1575⟩,(R u45 Z2386 45)⟩,⟨⟨Z380,Z3378,Z380,Z380⟩,⟨(R Z1125 u85 85),Z4871,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,(R u20 Z2646 20)⟩,⟨⟨(R u76 Z547 76),Z3613,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1333,Z5217,Z1333,Z1333⟩,⟨(R u119 Z2013 119),Z5868,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2861 u55 55)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u109 Z3150 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z756,Z4002,Z756,Z756⟩,⟨Z1527,Z5434,Z1527,Z1527⟩,(R u123 Z2235 123)⟩,⟨⟨Z288,Z3285,Z288,Z288⟩,⟨(R u20 Z994 20),Z4775,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1593,Z5593,Z1593,Z1593⟩,(R u44 Z2452 44)⟩,⟨⟨Z403,Z3424,Z403,Z403⟩,⟨(R u84 Z1209 84),Z4901,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1814 u97 97) u115 115),Z5746,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z2734⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3689,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u123 Z1374 123),Z5275,(R u123 Z1374 123),(R u123 Z1374 123)⟩,Z2037,Z2893⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z776,Z4326,Z776,Z776⟩,⟨Z1543,Z5462,Z1543,Z1543⟩,(R u45 Z2311 45)⟩,⟨⟨Z322,Z3308,Z322,Z322⟩,⟨(R u84 Z1013 84),Z4796,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1629,Z5640,Z1629,Z1629⟩,(R Z2486 u108 108)⟩,⟨⟨Z455,Z3471,Z455,Z455⟩,⟨(R Z1259 u17 17),Z5102,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u109 Z1912 109),Z5779,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2774⟩,⟨⟨(R u109 Z660 109),Z3761,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1425 84),Z5316,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2053,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z3236 u55 55) u59 59),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z806,Z4458,Z806,Z806⟩,⟨Z1559,Z5501,Z1559,Z1559⟩,(R u109 Z2328 109)⟩,⟨⟨Z344,Z3325,Z344,Z344⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4838,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1654,Z5670,Z1654,Z1654⟩,(R u113 Z2517 113)⟩,⟨⟨(R u106 Z505 106),Z3557,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1298,Z5181,Z1298,Z1298⟩,⟨Z1966,Z5823,Z1966,Z1966⟩,(R u119 Z2822 119)⟩,⟨⟨Z700,Z3826,Z700,Z700⟩,⟨Z1474,Z5359,Z1474,Z1474⟩,Z2069,(R u123 Z3026 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u123 Z3080 123),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z732,Z3885,Z732,Z732⟩,⟨Z1510,Z5389,Z1510,Z1510⟩,(R u106 Z2181 106)⟩,⟨⟨Z268,Z3272,Z268,Z268⟩,⟨(R u84 Z920 84),Z4698,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1579,Z5539,Z1579,Z1579⟩,(R u109 Z2411 109)⟩,⟨⟨Z387,Z3385,Z387,Z387⟩,⟨Z1129,Z4877,Z1129,Z1129⟩,⟨Z1783,Z5723,Z1783,Z1783⟩,(R u84 Z2670 84)⟩,⟨⟨Z554,Z3619,Z554,Z554⟩,⟨Z1338,Z5230,Z1338,Z1338⟩,⟨(R u119 Z2020 119),Z5874,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u119 Z2867 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3163,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z761,Z4034,Z761,Z761⟩,⟨Z1531,Z5441,Z1531,Z1531⟩,(R u44 Z2250 44)⟩,⟨⟨Z296,Z3293,Z296,Z296⟩,⟨(R u20 Z1001 20),Z4782,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1600,Z5604,Z1600,Z1600⟩,Z2459⟩,⟨⟨(R u1 Z408 1),Z3430,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1219 84),Z5068,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z1823 44),Z5750,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2749⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3694,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1381,Z5286,Z1381,Z1381⟩,Z2041,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3203,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z786,Z4354,Z786,Z786⟩,⟨Z1547,Z5468,Z1547,Z1547⟩,(R u109 Z2316 109)⟩,⟨⟨Z326,Z3313,Z326,Z326⟩,⟨(R u84 Z1017 84),Z4802,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1633,Z5644,Z1633,Z1633⟩,(R u49 Z2492 49)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3508,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1267,Z5122,Z1267,Z1267⟩,⟨Z1940,Z5788,Z1940,Z1940⟩,Z2779⟩,⟨⟨Z671,Z3769,Z671,Z671⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5323,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2057,Z2973⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R u123 (R u119 Z3242 119) 123),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u76 Z810 76),Z4498,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1563,Z5505,Z1563,Z1563⟩,(R u109 Z2357 109)⟩,⟨⟨Z349,Z3329,Z349,Z349⟩,⟨(R u21 Z1085 21),Z4849,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1658,Z5682,Z1658,Z1658⟩,(R u49 Z2527 49)⟩,⟨⟨(R Z533 u12 12),Z3566,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1317,Z5191,Z1317,Z1317⟩,⟨Z1970,Z5830,Z1970,Z1970⟩,(R u119 Z2829 119)⟩,⟨⟨Z708,Z3831,Z708,Z708⟩,⟨Z1480,Z5363,Z1480,Z1480⟩,Z2075,(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3104 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z745,Z3895,Z745,Z745⟩,⟨Z1517,Z5406,Z1517,Z1517⟩,(R u44 Z2194 44)⟩,⟨⟨Z272,Z3276,Z272,Z272⟩,⟨Z936,Z4752,Z936,Z936⟩,⟨Z1584,Z5561,Z1584,Z1584⟩,(R u109 Z2421 109)⟩,⟨⟨Z392,Z3395,Z392,Z392⟩,⟨(R u119 Z1165 119),Z4889,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨Z1789,Z5729,Z1789,Z1789⟩,(R Z2675 u115 115)⟩,⟨⟨(R u76 Z592 76),Z3645,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1344,Z5253,Z1344,Z1344⟩,⟨Z2025,Z5879,Z2025,Z2025⟩,(R u119 Z2871 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3175,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z768,Z4234,Z768,Z768⟩,⟨Z1535,Z5449,Z1535,Z1535⟩,(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨⟨Z300,Z3298,Z300,Z300⟩,⟨(R u20 Z1005 20),Z4787,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1604,Z5619,Z1604,Z1604⟩,Z2475⟩,⟨⟨(R u65 Z437 65),Z3454,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1226 84),Z5074,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 Z1856 98),Z5760,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2756⟩,⟨⟨(R u45 Z634 45),Z3726,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u123 Z1385 123),Z5300,(R u123 Z1385 123),(R u123 Z1385 123)⟩,Z2045,(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3207,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z798 u12 12),Z4402,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1551,Z5477,Z1551,Z1551⟩,(R u109 Z2320 109)⟩,⟨⟨Z333,Z3317,Z333,Z333⟩,⟨(R u84 Z1021 84),Z4811,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1638,Z5655,Z1638,Z1638⟩,(R u49 Z2499 49)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3517,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1285,Z5144,Z1285,Z1285⟩,⟨Z1954,Z5803,Z1954,Z1954⟩,Z2783⟩,⟨⟨Z683,Z3784,Z683,Z683⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5334,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2061,Z2983⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u123 Z3250 123),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z814 76),Z4534,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1567,Z5512,Z1567,Z1567⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z353,Z3333,Z353,Z353⟩,⟨Z1117,Z4855,Z1117,Z1117⟩,⟨(R u98 Z1750 98),Z5700,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z537 u12 12),Z3601,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1321,Z5204,Z1321,Z1321⟩,⟨Z1982,Z5855,Z1982,Z1982⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z713,Z3847,Z713,Z713⟩,⟨(R Z1495 u85 85),Z5368,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2080,(R u123 Z3041 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u123 (R Z3050 u115 115) 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z718,Z3861,Z718,Z718⟩,⟨Z1500,Z5377,Z1500,Z1500⟩,(R u109 (R u106 Z2115 106) 109)⟩,⟨⟨Z259,Z3265,Z259,Z259⟩,⟨(R u76 Z821 76),Z4586,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1572,Z5521,Z1572,Z1572⟩,Z2382⟩,⟨⟨Z362,Z3373,Z362,Z362⟩,⟨Z1122,Z4865,Z1122,Z1122⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5712,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u76 Z544 76),Z3608,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨(R u119 Z2009 119),Z5865,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2852⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u109 Z3139 109),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z752,Z3995,Z752,Z752⟩,⟨Z1524,Z5415,Z1524,Z1524⟩,(R u123 Z2232 123)⟩,⟨⟨Z285,Z3282,Z285,Z285⟩,⟨(R u84 Z970 84),Z4769,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1590,Z5579,Z1590,Z1590⟩,Z2435⟩,⟨⟨Z400,Z3418,Z400,Z400⟩,⟨(R u20 Z1187 20),Z4898,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1809,Z5743,Z1809,Z1809⟩,(R u113 Z2713 113)⟩,⟨⟨(R u76 Z602 76),Z3677,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1368,Z5269,Z1368,Z1368⟩,⟨Z2034,Z5886,Z2034,Z2034⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3193,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z773,Z4271,Z773,Z773⟩,⟨Z1540,Z5459,Z1540,Z1540⟩,(R u45 Z2301 45)⟩,⟨⟨Z317,Z3305,Z317,Z317⟩,⟨(R u84 Z1010 84),Z4793,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1616,Z5631,Z1616,Z1616⟩,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z447 65),Z3467,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1239,Z5091,Z1239,Z1239⟩,⟨(R u109 Z1905 109),Z5766,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2763⟩,⟨⟨(R u109 Z654 109),Z3738,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u20 Z1405 20),Z5308,(R u20 Z1405 20),(R u20 Z1405 20)⟩,Z2050,Z2959⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z3233 u55 55) u59 59),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z803 u12 12),Z4450,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1556,Z5487,Z1556,Z1556⟩,(R u109 Z2325 109)⟩,⟨⟨Z341,Z3322,Z341,Z341⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4821,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1651,Z5662,Z1651,Z1651⟩,(R u113 Z2508 113)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3525,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1294,Z5166,Z1294,Z1294⟩,⟨(R u98 Z1962 98),Z5813,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u119 Z2816 119)⟩,⟨⟨Z696,Z3816,Z696,Z696⟩,⟨(R u21 Z1455 21),Z5347,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2066,(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u44 Z3066 44),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z724,Z3879,Z724,Z724⟩,⟨Z1504,Z5385,Z1504,Z1504⟩,(R u106 (R u98 Z2171 98) 106)⟩,⟨⟨Z264,Z3269,Z264,Z264⟩,⟨(R u113 (R u65 Z872 65) 113),Z4630,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1576,Z5528,Z1576,Z1576⟩,(R u45 Z2396 45)⟩,⟨⟨Z381,Z3380,Z381,Z381⟩,⟨(R Z1126 u85 85),Z4872,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1770,Z5717,Z1770,Z1770⟩,(R u20 Z2647 20)⟩,⟨⟨(R u76 Z548 76),Z3614,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1335,Z5218,Z1335,Z1335⟩,⟨(R u119 Z2015 119),Z5869,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z2862 u55 55)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3151 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,Z4010,Z758,Z758⟩,⟨Z1528,Z5435,Z1528,Z1528⟩,(R Z2237 u108 108)⟩,⟨⟨Z289,Z3287,Z289,Z289⟩,⟨(R u20 Z995 20),Z4776,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1594,Z5600,Z1594,Z1594⟩,(R u44 Z2453 44)⟩,⟨⟨Z404,Z3425,Z404,Z404⟩,⟨(R u84 Z1213 84),Z4902,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1815 u97 97) u115 115),Z5747,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z2737⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3690,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u123 Z1377 123),Z5280,(R u123 Z1377 123),(R u123 Z1377 123)⟩,Z2038,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3199,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z777,Z4330,Z777,Z777⟩,⟨Z1544,Z5463,Z1544,Z1544⟩,(R u45 Z2312 45)⟩,⟨⟨Z323,Z3309,Z323,Z323⟩,⟨(R u84 Z1014 84),Z4797,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1630,Z5641,Z1630,Z1630⟩,(R Z2487 u108 108)⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨(R Z1260 u17 17),Z5103,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u109 Z1917 109),Z5780,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2776⟩,⟨⟨(R u109 Z663 109),Z3763,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5318,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2054,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z3237 u55 55) u59 59),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z807,Z4470,Z807,Z807⟩,⟨Z1560,Z5502,Z1560,Z1560⟩,(R u45 Z2331 45)⟩,⟨⟨Z346,Z3326,Z346,Z346⟩,⟨Z1076,Z4841,Z1076,Z1076⟩,⟨Z1655,Z5671,Z1655,Z1655⟩,(R u113 Z2519 113)⟩,⟨⟨Z512,Z3559,Z512,Z512⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R u98 Z1967 98),Z5824,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u119 Z2823 119)⟩,⟨⟨Z702,Z3828,Z702,Z702⟩,⟨Z1476,Z5360,Z1476,Z1476⟩,Z2071,(R u123 Z3028 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 Z3082 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z735,Z3886,Z735,Z735⟩,⟨Z1512,Z5392,Z1512,Z1512⟩,(R u106 (R u98 Z2182 98) 106)⟩,⟨⟨Z269,Z3273,Z269,Z269⟩,⟨(R u84 Z922 84),Z4702,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1580,Z5540,Z1580,Z1580⟩,(R u109 Z2412 109)⟩,⟨⟨Z388,Z3386,Z388,Z388⟩,⟨(R u21 Z1132 21),Z4878,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1786,Z5726,Z1786,Z1786⟩,(R u84 Z2672 84)⟩,⟨⟨Z556,Z3620,Z556,Z556⟩,⟨Z1339,Z5233,Z1339,Z1339⟩,⟨Z2021,Z5875,Z2021,Z2021⟩,(R u119 Z2868 119)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3169,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z762,Z4039,Z762,Z762⟩,⟨Z1532,Z5443,Z1532,Z1532⟩,(R u44 Z2259 44)⟩,⟨⟨Z297,Z3295,Z297,Z297⟩,⟨(R u20 Z1002 20),Z4784,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1601,Z5605,Z1601,Z1601⟩,Z2469⟩,⟨⟨(R u1 Z414 1),Z3443,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1220 84),Z5071,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z1845 98),Z5751,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2750⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨(R u123 Z1382 123),Z5287,(R u123 Z1382 123),(R u123 Z1382 123)⟩,Z2042,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3204,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z787,Z4374,Z787,Z787⟩,⟨Z1548,Z5470,Z1548,Z1548⟩,(R u109 Z2317 109)⟩,⟨⟨Z329,Z3314,Z329,Z329⟩,⟨(R u84 Z1018 84),Z4808,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1634,Z5645,Z1634,Z1634⟩,(R u49 Z2493 49)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3509,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1280,Z5136,Z1280,Z1280⟩,⟨(R Z1946 u34 34),Z5790,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2780⟩,⟨⟨Z673,Z3771,Z673,Z673⟩,⟨(R u84 Z1435 84),Z5325,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2058,(R u106 Z2975 106)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R u119 Z3245 119),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z811,Z4506,Z811,Z811⟩,⟨Z1564,Z5506,Z1564,Z1564⟩,(R u109 Z2358 109)⟩,⟨⟨Z350,Z3330,Z350,Z350⟩,⟨(R u21 Z1086 21),Z4850,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z534 u12 12),Z3572,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1318,Z5196,Z1318,Z1318⟩,⟨Z1974,Z5832,Z1974,Z1974⟩,(R u119 Z2833 119)⟩,⟨⟨Z709,Z3842,Z709,Z709⟩,⟨Z1485,Z5364,Z1485,Z1485⟩,Z2077,(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 Z3108 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z746,Z3986,Z746,Z746⟩,⟨Z1518,Z5408,Z1518,Z1518⟩,(R u44 Z2196 44)⟩,⟨⟨Z273,Z3278,Z273,Z273⟩,⟨(R u20 Z943 20),Z4754,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1585,Z5562,Z1585,Z1585⟩,(R u109 Z2422 109)⟩,⟨⟨Z393,Z3412,Z393,Z393⟩,⟨(R u119 Z1173 119),Z4894,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨Z1791,Z5730,Z1791,Z1791⟩,Z2681⟩,⟨⟨(R u76 Z593 76),Z3647,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨Z2030,Z5880,Z2030,Z2030⟩,(R u119 Z2872 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3176,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z769,Z4255,Z769,Z769⟩,⟨Z1536,Z5450,Z1536,Z1536⟩,(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨⟨Z307,Z3301,Z307,Z307⟩,⟨(R u20 Z1006 20),Z4788,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1605,Z5620,Z1605,Z1605⟩,Z2476⟩,⟨⟨(R u65 Z440 65),Z3455,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1227 84),Z5077,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1857 98),Z5762,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2757⟩,⟨⟨Z639,Z3727,Z639,Z639⟩,⟨(R u123 Z1386 123),Z5303,(R u123 Z1386 123),(R u123 Z1386 123)⟩,Z2046,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3208,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z799 u12 12),Z4422,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1552,Z5480,Z1552,Z1552⟩,(R u109 Z2321 109)⟩,⟨⟨Z334,Z3318,Z334,Z334⟩,⟨(R u84 Z1022 84),Z4812,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1640,Z5658,Z1640,Z1640⟩,(R u49 Z2500 49)⟩,⟨⟨(R u76 Z486 76),Z3519,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1286,Z5145,Z1286,Z1286⟩,⟨(R u98 Z1956 98),Z5805,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2784⟩,⟨⟨Z685,Z3810,Z685,Z685⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,Z2062,(R u106 Z2984 106)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u123 (R u119 Z3254 119) 123),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u76 Z815 76),Z4546,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1568,Z5513,Z1568,Z1568⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z355,Z3335,Z355,Z355⟩,⟨Z1118,Z4856,Z1118,Z1118⟩,⟨(R u98 Z1751 98),Z5701,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨Z538,Z3602,Z538,Z538⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨Z1984,Z5856,Z1984,Z1984⟩,(R u119 Z2837 119)⟩,⟨⟨Z714,Z3848,Z714,Z714⟩,⟨Z1496,Z5369,Z1496,Z1496⟩,Z2081,(R u123 Z3044 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u123 (R Z3051 u115 115) 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z719,Z3866,Z719,Z719⟩,⟨Z1501,Z5378,Z1501,Z1501⟩,(R u109 (R u106 Z2116 106) 109)⟩,⟨⟨Z260,Z3266,Z260,Z260⟩,⟨(R u76 Z822 76),Z4602,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1573,Z5523,Z1573,Z1573⟩,(R u45 Z2383 45)⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R Z1123 u85 85),Z4866,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u98 Z1757 98),Z5713,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u76 Z545 76),Z3609,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1331,Z5213,Z1331,Z1331⟩,⟨Z2010,Z5866,Z2010,Z2010⟩,Z2854⟩⟩,⟨⟨⟨Z35,(R u109 Z3141 109),Z35,Z35⟩,⟨Z753,Z3998,Z753,Z753⟩,⟨Z1525,Z5416,Z1525,Z1525⟩,Z2233⟩,⟨⟨Z286,Z3283,Z286,Z286⟩,⟨(R Z988 u115 115),Z4770,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1591,Z5584,Z1591,Z1591⟩,(R u44 Z2440 44)⟩,⟨⟨Z401,Z3420,Z401,Z401⟩,⟨(R u20 Z1200 20),Z4899,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5744,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R u76 Z603 76),Z3680,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1370,Z5272,Z1370,Z1370⟩,⟨Z2035,Z5888,Z2035,Z2035⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3195,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z774,Z4294,Z774,Z774⟩,⟨Z1541,Z5460,Z1541,Z1541⟩,(R u45 Z2304 45)⟩,⟨⟨Z320,Z3306,Z320,Z320⟩,⟨(R u84 Z1011 84),Z4794,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1622,Z5638,Z1622,Z1622⟩,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z449 65),Z3469,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1256 u17 17),Z5098,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u109 Z1906 109),Z5767,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2768⟩,⟨⟨(R u109 Z657 109),Z3756,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u20 Z1412 20),Z5310,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2051,(R Z2967 u42 42)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3234 u59 59),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u76 Z804 76),Z4451,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1557,Z5499,Z1557,Z1557⟩,(R u109 Z2326 109)⟩,⟨⟨Z342,Z3323,Z342,Z342⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4823,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1652,Z5666,Z1652,Z1652⟩,(R u113 Z2510 113)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3553,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1295,Z5167,Z1295,Z1295⟩,⟨(R u98 Z1963 98),Z5814,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u119 Z2817 119)⟩,⟨⟨Z697,Z3817,Z697,Z697⟩,⟨(R u21 Z1458 21),Z5352,(R u21 Z1458 21),(R u21 Z1458 21)⟩,Z2067,(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z3074 u59 59),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z729,Z3880,Z729,Z729⟩,⟨Z1506,Z5386,Z1506,Z1506⟩,(R u106 (R u98 Z2179 98) 106)⟩,⟨⟨Z265,Z3270,Z265,Z265⟩,⟨(R u113 (R u65 Z876 65) 113),Z4674,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1577,Z5529,Z1577,Z1577⟩,(R u109 Z2409 109)⟩,⟨⟨Z382,Z3382,Z382,Z382⟩,⟨(R Z1127 u85 85),Z4873,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1771,Z5720,Z1771,Z1771⟩,(R u84 Z2667 84)⟩,⟨⟨Z550,Z3615,Z550,Z550⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨Z2016,Z5870,Z2016,Z2016⟩,(R Z2864 u55 55)⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3153,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z759,Z4015,Z759,Z759⟩,⟨Z1529,Z5437,Z1529,Z1529⟩,(R u44 Z2247 44)⟩,⟨⟨Z294,Z3290,Z294,Z294⟩,⟨(R u20 Z998 20),Z4779,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1595,Z5602,Z1595,Z1595⟩,(R u44 Z2454 44)⟩,⟨⟨Z405,Z3427,Z405,Z405⟩,⟨(R u84 Z1214 84),Z5058,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R Z1817 u97 97) u115 115),Z5748,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z2746⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3691,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1379,Z5282,Z1379,Z1379⟩,Z2039,(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3200,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z780,Z4338,Z780,Z780⟩,⟨Z1545,Z5464,Z1545,Z1545⟩,(R u109 Z2313 109)⟩,⟨⟨Z324,Z3311,Z324,Z324⟩,⟨(R u84 Z1015 84),Z4798,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1631,Z5642,Z1631,Z1631⟩,(R u49 Z2490 49)⟩,⟨⟨Z465,Z3473,Z465,Z465⟩,⟨(R Z1261 u17 17),Z5119,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1920 u97 97),Z5781,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2777⟩,⟨⟨(R u109 Z664 109),Z3765,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1429 84),Z5319,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2055,(R Z2971 u42 42)⟩⟩,⟨⟨⟨Z194,(R u119 Z3239 119),Z194,Z194⟩,⟨(R u76 Z808 76),Z4474,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1561,Z5503,Z1561,Z1561⟩,(R u45 Z2339 45)⟩,⟨⟨Z347,Z3327,Z347,Z347⟩,⟨(R u21 Z1080 21),Z4844,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1656,Z5675,Z1656,Z1656⟩,(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨⟨Z525,Z3560,Z525,Z525⟩,⟨Z1314,Z5184,Z1314,Z1314⟩,⟨(R u98 Z1968 98),Z5828,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u119 Z2827 119)⟩,⟨⟨Z703,Z3829,Z703,Z703⟩,⟨Z1477,Z5361,Z1477,Z1477⟩,Z2073,(R u123 Z3029 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 Z3083 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z741,Z3887,Z741,Z741⟩,⟨Z1514,Z5393,Z1514,Z1514⟩,(R (R u106 Z2185 106) u108 108)⟩,⟨⟨Z270,Z3274,Z270,Z270⟩,⟨(R u84 Z924 84),Z4706,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1581,Z5551,Z1581,Z1581⟩,(R u109 Z2419 109)⟩,⟨⟨Z389,Z3388,Z389,Z389⟩,⟨(R u21 Z1143 21),Z4879,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1787,Z5727,Z1787,Z1787⟩,(R u84 Z2673 84)⟩,⟨⟨Z557,Z3642,Z557,Z557⟩,⟨Z1340,Z5241,Z1340,Z1340⟩,⟨(R u119 Z2022 119),Z5876,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u119 Z2869 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3171,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z764,Z4170,Z764,Z764⟩,⟨Z1533,Z5445,Z1533,Z1533⟩,(R u44 (R Z2263 u42 42) 44)⟩,⟨⟨Z298,Z3296,Z298,Z298⟩,⟨(R u20 Z1003 20),Z4785,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1602,Z5608,Z1602,Z1602⟩,Z2470⟩,⟨⟨(R u1 Z420 1),Z3451,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1221 84),Z5072,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u98 Z1847 98),Z5752,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2754⟩,⟨⟨(R u45 Z622 45),Z3701,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u123 Z1383 123),Z5288,(R u123 Z1383 123),(R u123 Z1383 123)⟩,Z2043,(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨⟨Z141,Z3205,Z141,Z141⟩,⟨Z792,Z4382,Z792,Z792⟩,⟨Z1549,Z5471,Z1549,Z1549⟩,(R u109 Z2318 109)⟩,⟨⟨Z330,Z3315,Z330,Z330⟩,⟨(R u84 Z1019 84),Z4809,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1635,Z5646,Z1635,Z1635⟩,(R u49 Z2495 49)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3510,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1282,Z5138,Z1282,Z1282⟩,⟨(R u98 Z1951 98),Z5791,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2781⟩,⟨⟨Z674,Z3773,Z674,Z674⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5329,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2059,(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u119 Z3246 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z812,Z4510,Z812,Z812⟩,⟨Z1565,Z5507,Z1565,Z1565⟩,(R u109 Z2359 109)⟩,⟨⟨Z351,Z3331,Z351,Z351⟩,⟨Z1096,Z4851,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5698,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z535 u12 12),Z3598,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1319,Z5197,Z1319,Z1319⟩,⟨Z1977,Z5834,Z1977,Z1977⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z711,Z3843,Z711,Z711⟩,⟨Z1486,Z5365,Z1486,Z1486⟩,Z2078,(R u123 Z3037 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 Z3121 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z747,Z3987,Z747,Z747⟩,⟨Z1519,Z5409,Z1519,Z1519⟩,(R u44 Z2198 44)⟩,⟨⟨Z275,Z3279,Z275,Z275⟩,⟨(R u20 Z945 20),Z4759,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1586,Z5575,Z1586,Z1586⟩,(R u109 Z2423 109)⟩,⟨⟨Z394,Z3413,Z394,Z394⟩,⟨(R u119 Z1174 119),Z4895,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1796,Z5731,Z1796,Z1796⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R u76 Z594 76),Z3649,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1355,Z5264,Z1355,Z1355⟩,⟨Z2031,Z5881,Z2031,Z2031⟩,(R u119 Z2874 119)⟩⟩,⟨⟨⟨Z88,Z3182,Z88,Z88⟩,⟨Z770,Z4258,Z770,Z770⟩,⟨Z1537,Z5451,Z1537,Z1537⟩,(R u44 (R Z2267 u12 12) 44)⟩,⟨⟨Z308,Z3302,Z308,Z308⟩,⟨(R u84 Z1007 84),Z4789,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1606,Z5622,Z1606,Z1606⟩,Z2477⟩,⟨⟨(R u65 Z441 65),Z3456,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1232,Z5078,Z1232,Z1232⟩,⟨(R Z1869 u108 108),Z5763,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2758⟩,⟨⟨(R u109 Z648 109),Z3729,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u123 Z1387 123),Z5304,(R u123 Z1387 123),(R u123 Z1387 123)⟩,Z2047,Z2946⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3209,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z800 u12 12),Z4430,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1553,Z5483,Z1553,Z1553⟩,(R u109 Z2322 109)⟩,⟨⟨Z335,Z3319,Z335,Z335⟩,⟨(R u21 Z1025 21),Z4813,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1642,Z5659,Z1642,Z1642⟩,(R u49 Z2502 49)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3521,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1287,Z5146,Z1287,Z1287⟩,⟨(R u98 Z1957 98),Z5807,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2785⟩,⟨⟨Z688,Z3811,Z688,Z688⟩,⟨Z1448,Z5341,Z1448,Z1448⟩,Z2063,Z2985⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u123 (R u119 Z3255 119) 123),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z816 76),Z4570,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1569,Z5515,Z1569,Z1569⟩,(R u109 Z2363 109)⟩,⟨⟨Z357,Z3337,Z357,Z357⟩,⟨Z1119,Z4857,Z1119,Z1119⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5705,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u76 Z539 76),Z3603,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1323,Z5208,Z1323,Z1323⟩,⟨(R Z1998 u55 55),Z5860,(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z715,Z3849,Z715,Z715⟩,⟨(R Z1497 u85 85),Z5370,(R Z1497 u85 85),(R Z1497 u85 85)⟩,Z2082,(R u123 (R Z3046 u115 115) 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529656 ok529656)
