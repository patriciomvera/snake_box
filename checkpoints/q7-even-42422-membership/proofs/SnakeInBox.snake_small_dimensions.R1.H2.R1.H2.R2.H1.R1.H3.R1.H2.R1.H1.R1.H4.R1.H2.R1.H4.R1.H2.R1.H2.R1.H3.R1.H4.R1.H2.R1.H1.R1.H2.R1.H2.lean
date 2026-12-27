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
private def s506131 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089889) (lf 57349) (lf 57349)) (node (lf 7010483411371519295630) (lf 9150512881256066826256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672799) (lf 9150666042126304673878) (lf 69823216672799) (lf 69823216672799)) (lf 17114587295)) (node (node (lf 1155085) (lf 3326231) (lf 1155085) (lf 1155085)) (node (lf 1342104577880981514) (lf 7527172388865490616350) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 98531217785703672605851654) (lf 16175145189)) (node (node (lf 88520417976457) (lf 3514795) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 7600878309163263246382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 13893197967) (lf 17248952557)) (node (node (lf 87970997764232) (lf 1008916278633300040) (lf 87970997764232) (lf 87970997764232)) (node (lf 3959840795) (lf 9371909862027747311674) (lf 3959840795) (lf 3959840795)) (lf 1761367) (lf 8523833403))) (node (node (node (lf 1204363) (lf 141304224686305) (lf 1204363) (lf 1204363)) (node (lf 106113677910173) (lf 7084261378811794538524) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015642808479) (lf 1458226) (lf 105015642808479) (lf 105015642808479)) (lf 1153045214564941984)) (node (node (lf 112710479126669) (lf 3309867) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812884133) (lf 9372080983420424912926) (lf 130304812884133) (lf 130304812884133)) (lf 1646665) (lf 68726792233005)) (node (node (lf 10403094675) (lf 3506545) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9371810776238875213870) (lf 99517816152213) (lf 99517816152213)) (lf 53331750395977) (lf 16846332147)) (node (node (lf 6862900449933387776138) (lf 8264843985735028801552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 9150548936441364922432) (lf 33539064504365) (lf 33539064504365)) (lf 1549304248956272712) (lf 141304224768245))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 7896026204447548293148) (lf 1368227) (lf 1368227)) (lf 96718788228421268288241696) (lf 1925349)) (node (node (lf 81605370651179753903570950) (lf 3162431) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11745419407) (lf 9150422824656682041388) (lf 11745419407) (lf 11745419407)) (lf 13893197963) (lf 9298240007368015970476)) (node (node (lf 10182836931262867980292) (lf 3391869) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691405351) (lf 9150666020136072118318) (lf 3691405351) (lf 3691405351)) (lf 114912858317001) (lf 16980582645)) (node (node (lf 103914654638221) (lf 6715398548333900709904) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665325) (lf 9150512912042392404040) (lf 103916399665325) (lf 103916399665325)) (lf 1728715) (lf 9445872513900345131228))) (node (node (node (lf 13490004103) (lf 3211535) (lf 13490004103) (lf 13490004103)) (node (lf 1515687) (lf 7527055295275178770462) (lf 1515687) (lf 1515687)) (lf 9445602264933595480224) (lf 15906676901)) (node (node (lf 7600842271574581174410) (lf 3359055) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (lf 15906480269) (lf 17114652847)) (node (node (lf 10671546515) (lf 819750800632234030) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 8855446061760190873654) (lf 12416639157) (lf 12416639157)) (lf 8265082710607389065360) (lf 13798705061769037660214)) (node (node (lf 34636696838159) (lf 9150422809263519252496) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (lf 16980353229) (lf 2105473)))) (node (node (node (node (lf 90119) (lf 116061638510497148659695712) (lf 90119) (lf 90119)) (node (lf 8191210140627843072142) (lf 9150548910053085855760) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608856891422) (lf 9298240000213807661152) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6510223393)) (node (node (lf 81000833945388945089052676) (lf 3490077) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1342130966965370890) (lf 7896134291938117009438) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 127007486189767) (lf 9150666052579048063176)) (node (node (lf 114910844690577) (lf 3260771) (lf 114910844690577) (lf 114910844690577)) (node (lf 64325255864371) (lf 7084387489496965791790) (lf 64325255864371) (lf 64325255864371)) (lf 14966972559) (lf 16175145169)) (node (node (lf 101165808386184) (lf 1117004865827602499) (lf 101165808386184) (lf 101165808386184)) (node (lf 138001528627387) (lf 8265042170506912530496) (lf 138001528627387) (lf 138001528627387)) (lf 5839052823) (lf 17114816755))) (node (node (node (lf 1089541) (lf 9482770506747171700960) (lf 1089541) (lf 1089541)) (node (lf 15100813471) (lf 6641602571436743295004) (lf 15100813471) (lf 15100813471)) (node (lf 7084410014100092207262) (lf 1704016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 843877)) (node (node (lf 7526974222789667537028) (lf 3227955) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877965025444) (lf 7600842279266732589100) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14027399367) (lf 110016824881924623630434348)) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 8855355985369596788782) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395921) (lf 16309182643)) (node (node (lf 33537319477269) (lf 7526983229984559317008) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 9298167925027583557696) (lf 35738221912093) (lf 35738221912093)) (lf 1549304248956272712) (lf 139105067245757))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 9371810766343270563868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744829) (lf 1990887)) (node (node (lf 81605370723245044522893318) (lf 3326271) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7583703057) (lf 7600923344060025405484) (lf 7583703057) (lf 7583703057)) (lf 59928820162573) (lf 16175161551)) (node (node (lf 10537312389) (lf 3473791) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957911) (lf 7896026217641687826484) (lf 101717107957911) (lf 101717107957911)) (lf 123709085573321) (lf 16980549813)) (node (node (lf 121508719730837) (lf 8855220860888101011472) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 8855401035659521736776) (lf 139100906021021) (lf 139100906021021)) (lf 2056347) (lf 9335178535360133824700))) (node (node (node (lf 13490069641) (lf 3326223) (lf 13490069641) (lf 13490069641)) (node (lf 1515685) (lf 9371729702649489375262) (lf 1515685) (lf 1515685)) (lf 1679561) (lf 1892455)) (node (node (lf 18143082831885) (lf 3244369) (lf 18143082831885) (lf 18143082831885)) (node (lf 11289920813158069854226) (lf 8265069181109560524844) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 44535523106831) (lf 1144046262452797614)) (node (node (lf 14429708439) (lf 1116988373153112110) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 9372062982216054931510) (lf 12953526453) (lf 12953526453)) (lf 8855446076609772716176) (lf 8658034805)) (node (node (lf 105014166282395) (lf 8265006115321614434320) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356211759) (lf 9371909873022863589454) (lf 35738356211759) (lf 35738356211759)) (lf 8523620447) (lf 70927023808625)))) (node (node (node (node (lf 9518817189505810874372) (lf 141304359002361) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 53328528793629) (lf 9371954874934276915216) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691405495) (lf 9298276037806919712880) (lf 106115691405495) (lf 106115691405495)) (lf 141302345490641)) (node (node (lf 81000834017453136398098436) (lf 3244321) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4094009357) (lf 9298086841542593069086) (lf 4094009357) (lf 4094009357)) (lf 127008023109831) (lf 16846266603)) (node (node (lf 7674638256168252850316) (lf 3195245) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64325524299797) (lf 9150422825756193669166) (lf 64325524299797) (lf 64325524299797)) (lf 53331750412365) (lf 141303419347177)) (node (node (lf 10671595675) (lf 1117010363385823299) (lf 10671595675) (lf 10671595675)) (node (lf 138001528610995) (lf 8855355995265201438784) (lf 138001528610995) (lf 138001528610995)) (lf 999917328870719638) (lf 9372081034555501134010))) (node (node (node (lf 9592469058911473827845) (lf 9482770504547611443392) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 10805813393) (lf 9150359765465805717532) (lf 10805813393) (lf 10805813393)) (lf 9371810785588483047582) (lf 876647)) (node (node (lf 7527046286980976582788) (lf 3391797) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 9297942734051098345516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 114912455614601) (lf 132507057823949)) (node (node (lf 7748434236364146507923) (lf 3211639) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9150512897748741242926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 62127843385361) (lf 112434676557187077582389300)) (node (node (lf 85837127663781805736280084) (lf 9297870661063897497616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95507501207548606221221916) (lf 9372026958916594040896) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1810643) (lf 141304224719037))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 8855446047466539712540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744801) (lf 1990819)) (node (node (lf 113809185431687) (lf 3547567) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686383) (lf 9150449846254446313516) (lf 16174686383) (lf 16174686383)) (lf 13758980237) (lf 16175128751)) (node (node (lf 1237015) (lf 783715955024183312) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 8855401024664405458996) (lf 100617327796375) (lf 100617327796375)) (lf 123709085573265) (lf 8121016375)) (node (node (lf 8117414157133615939724) (lf 8264952072126085890064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100905971885) (lf 9298167929425630068808) (lf 139100905971885) (lf 139100905971885)) (lf 6241755165) (lf 14093889002893577273406))) (node (node (node (lf 106507) (lf 3277077) (lf 106507) (lf 106507)) (node (lf 1450121) (lf 7896026205547059920926) (lf 1450121) (lf 1450121)) (lf 1876173) (lf 1908967)) (node (node (lf 79724190736521) (lf 3211609) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945179827) (lf 8855446056262632734764) (lf 133602945179827) (lf 133602945179827)) (lf 12322848423038629232654) (lf 1144042963649282222)) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 8265006138411358617658) (lf 16711688377) (lf 16711688377)) (lf 16309215443) (lf 141303956283625)) (node (node (lf 122606352326799) (lf 9371810759746200797200) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823350956063) (lf 9371954909019137376334) (lf 69823350956063) (lf 69823350956063)) (lf 15101321423) (lf 70927023743041)))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 9298275985030361579536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911309471) (lf 1163278) (lf 105015911309471) (lf 105015911309471)) (lf 123709890896033)) (node (node (lf 95118293049483) (lf 3162411) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511117) (lf 8855446048566051340318) (lf 103915728511117) (lf 103915728511117)) (lf 963883583378350214) (lf 68727060930637)) (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 8265006131814288850990) (lf 134702591025331) (lf 134702591025331)) (lf 44535523123217) (lf 1990771)) (node (node (lf 10671579275) (lf 1144037461594194016) (lf 10671579275) (lf 10671579275)) (node (lf 1126003273486450842) (lf 9150512907644345892928) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 6510272585) (lf 70926889558077))) (node (node (node (lf 11074117765) (lf 3195139) (lf 11074117765) (lf 11074117765)) (node (lf 12953329809) (lf 8855220867485170778140) (lf 12953329809) (lf 12953329809)) (lf 70922862583869) (lf 876611)) (node (node (lf 43432789811215) (lf 3244349) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243183) (lf 9150404810258172526636) (lf 12819243183) (lf 12819243183)) (lf 5302231115) (lf 139104127393965)) (node (node (lf 10182836931262867980292) (lf 3309943) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (lf 101553901283135817486237712) (lf 13724936103172250566708)) (node (node (lf 86322065875085) (lf 7895981161854204739600) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714830349899516968988) (lf 8855355999663247949896) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1827027) (lf 139104664527069))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 860209) (lf 8855211861385427648542) (lf 860209) (lf 860209)) (lf 141300197630113) (lf 15906709733)) (node (node (lf 96217938911367) (lf 3260743) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460881) (lf 7896107278036934131756) (lf 12953460881) (lf 12953460881)) (lf 121510062301325) (lf 17114685647)) (node (node (lf 10256777044239291965458) (lf 1008895936393117712) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 828762948696850582) (lf 9371864823832450269238) (lf 828762948696850582) (lf 828762948696850582)) (lf 132506252353737) (lf 6912925751)) (node (node (lf 18144022421519) (lf 9150404794865009737744) (lf 18144022421519) (lf 18144022421519)) (node (lf 9298023808194401697948) (lf 9150512914241415659596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101304989) (lf 17249067199))) (node (node (node (lf 13624254603) (lf 3211543) (lf 13624254603) (lf 13624254603)) (node (lf 1908873) (lf 8855274911780210950174) (lf 1908873) (lf 1908873)) (lf 47834058006599) (lf 15503777959)) (node (node (lf 88520417992841) (lf 3342681) (lf 88520417992841) (lf 88520417992841)) (node (lf 133602945163411) (lf 9298239971626505338924) (lf 133602945163411) (lf 133602945163411)) (lf 14966989007) (lf 13577380161132188991568)) (node (node (lf 10805764233) (lf 963870386754863158) (lf 10805764233) (lf 10805764233)) (node (lf 4228358203) (lf 8265060181606887161914) (lf 4228358203) (lf 4228358203)) (lf 2007261) (lf 140754200461496)) (node (node (lf 105014032031887) (lf 9150485859658302554128) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 9372081009808703979598) (lf 34638576082975) (lf 34638576082975)) (lf 17114587351) (lf 70926889590849))))) (node (node (node (node (node (lf 90117) (lf 70926621089857) (lf 90117) (lf 90117)) (node (lf 8191075032088930599054) (lf 9298086833846011674640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216607263) (lf 9298276023513268551766) (lf 69823216607263) (lf 69823216607263)) (lf 9371954918370892693662)) (node (node (lf 42333143965709) (lf 3195163) (lf 42333143965709) (lf 42333143965709)) (node (lf 1342130966965370924) (lf 8265042151815214858270) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 98531217821732469624815622) (lf 16712081641)) (node (node (lf 97317584773261) (lf 3162467) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929061900174174208146) (lf 8264961095818015064110) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14966972615) (lf 16175177937)) (node (node (lf 101165808402580) (lf 1144024267454660680) (lf 101165808402580) (lf 101165808402580)) (node (lf 8254873651) (lf 8855446063959214129210) (lf 8254873651) (lf 8254873651)) (lf 712775) (lf 17114833147))) (node (node (node (lf 1335435) (lf 141303956250849) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 9297870667660967264284) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833775) (lf 1540156) (lf 140200551833775) (lf 140200551833775)) (lf 9445746397716005126304)) (node (node (lf 112711552868493) (lf 3326251) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 6862972516317008347180) (lf 130303739076749) (lf 130303739076749)) (lf 5436416071) (lf 110016824881924623630630988)) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 7600959373956556062766) (lf 134702322573477) (lf 134702322573477)) (lf 62127843418185) (lf 16443662547)) (node (node (lf 1286173) (lf 9150287701274697891856) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 9298122889031309770816) (lf 68723570860061) (lf 68723570860061)) (lf 189122443133000) (lf 141304224768237))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 7896044218846057807900) (lf 1466531) (lf 1466531)) (lf 96718788228421268288176160) (lf 1990885)) (node (node (lf 81605370723237347941498886) (lf 3211583) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819226767) (lf 9297996777246626889772) (lf 12819226767) (lf 12819226767)) (lf 15772246155) (lf 9298226494919463764140)) (node (node (lf 1243022086335799300) (lf 3416479) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 3691405335) (lf 9298239972726016966702) (lf 3691405335) (lf 3691405335)) (lf 123709085573325) (lf 139104933028021)) (node (node (lf 121506840682637) (lf 6862972500923845558288) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 9298086864632337252424) (lf 139100906021045) (lf 139100906021045)) (lf 2056403) (lf 9445872513900345131196))) (node (node (node (lf 9731907717) (lf 3244303) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 7895990176750040891422) (lf 1368201) (lf 1368201)) (lf 9445602264933327044768) (lf 2007269)) (node (node (lf 7600842271574581174406) (lf 3539279) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32439284441139) (lf 8855355984270085161004) (lf 32439284441139) (lf 32439284441139)) (lf 130306960629901) (lf 15503843503)) (node (node (lf 14429642899) (lf 927837191689322542) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 9150593966940080570422) (lf 12953526455) (lf 12953526455)) (lf 8855378520966094717072) (lf 13798732086665336766518)) (node (node (lf 52228882882575) (lf 7379562399781945344016) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738356244535) (lf 9298276018015710412876) (lf 35738356244535) (lf 35738356244535)) (lf 14832738461) (lf 70927023841393)))) (node (node (node (node (lf 155655) (lf 116061638510497148659695680) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 8855446040869469945872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856825886) (lf 9372026976508780085344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 8657838113)) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 8265069173412979130398) (lf 1417261) (lf 1417261)) (lf 113812943986823) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 3309923) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 33538661834773) (lf 7527109347266800336942) (lf 33538661834773) (lf 33538661834773)) (lf 8191291231262545068174) (lf 17248952529)) (node (node (lf 2080612379) (lf 1008919577168183374) (lf 2080612379) (lf 2080612379)) (node (lf 103916399648923) (lf 8855337980866691924032) (lf 103916399648923) (lf 103916399648923)) (lf 118211661586583) (lf 17114816747))) (node (node (node (lf 872488965) (lf 9482770506747171700928) (lf 872488965) (lf 872488965)) (node (lf 106113677910161) (lf 6715389547731715719196) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548590) (lf 1933420) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 876645)) (node (node (lf 7527046280383705464964) (lf 3277107) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 8264925065921484406828) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15638012103) (lf 110016824868412175078228012)) (node (node (lf 14161207443) (lf 3309941) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 9150503890549486485550) (lf 134702859460773) (lf 134702859460773)) (lf 62127843418129) (lf 1126034063570387122)) (node (node (lf 33537319477261) (lf 8264852992934283558928) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 9371954901322555981888) (lf 33538661785629) (lf 33538661785629)) (lf 189124053827656) (lf 139105067180221))) (node (node (node (lf 13355786375) (lf 3391749) (lf 13355786375) (lf 13355786375)) (node (lf 12282355879) (lf 7896107269240841109532) (lf 12282355879) (lf 12282355879)) (lf 106115691389089) (lf 1892515)) (node (node (lf 96216999387275) (lf 3350935) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 7896071249239915102252) (lf 11879702701) (lf 11879702701)) (lf 12249052440094493458444) (lf 16175161519)) (node (node (lf 1286293) (lf 3506559) (lf 1286293) (lf 1286293)) (node (lf 105015777091735) (lf 8264979113515059462196) (lf 105015777091735) (lf 105015777091735)) (lf 132505178595529) (lf 9298276040563618513076)) (node (node (lf 121508719730829) (lf 9150368766067990708240) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 9150548940839411433544) (lf 106115557138589) (lf 106115557138589)) (lf 9224371956932425629850) (lf 9445872510601273245884))) (node (node (node (lf 1646729) (lf 3178773) (lf 1646729) (lf 1646729)) (node (lf 1351817) (lf 7084369466302363254814) (lf 1351817) (lf 1351817)) (lf 13758963845) (lf 860263)) (node (node (lf 44531361898509) (lf 3260753) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920815357093109778) (lf 8855364991469339918380) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 52232104501263) (lf 1080992568866095278)) (node (node (lf 12282159239) (lf 819754099167117364) (lf 12282159239) (lf 12282159239)) (node (lf 1515701) (lf 9372080996614564446262) (lf 1515701) (lf 1515701)) (lf 1761491) (lf 991349)) (node (node (lf 88521357582479) (lf 8855301925681393827856) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211743) (lf 8855446074954330406990) (lf 35738356211743) (lf 35738356211743)) (lf 8523604047) (lf 70927023808609)))) (node (node (node (node (lf 1106053) (lf 141304359002337) (lf 1106053) (lf 1106053)) (node (lf 53328528793617) (lf 9150666003643397701648) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115691372719) (lf 9372063014101892137072) (lf 106115691372719) (lf 106115691372719)) (lf 123710025113761)) (node (node (lf 86321394720907) (lf 3277089) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315365933) (lf 8265105202209998159902) (lf 7315365933) (lf 7315365933)) (lf 118211393151111) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 3244397) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93091568025198314593222676) (lf 9371783754641110941742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 62127843434573) (lf 141303419347153)) (node (node (lf 10537361555) (lf 1080987066810892384) (lf 10537361555) (lf 10537361555)) (node (lf 855787295844221082) (lf 9371864829330008408128) (lf 855787295844221082) (lf 855787295844221082)) (lf 122060220809366) (lf 2072701))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 9463472261) (lf 9463472261)) (node (lf 12953329821) (lf 9297933718055750565916) (lf 12953329821) (lf 12953329821)) (lf 9371806279240076607646) (lf 942183)) (node (node (lf 1171471) (lf 3424565) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (lf 15638077641) (lf 139104396091597)) (node (node (lf 1220629) (lf 3228023) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371873826633658515502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 62128917192721) (lf 13724936103172250681396)) (node (node (lf 85837127663781805736280076) (lf 6420241635954756255760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714830349899919687724) (lf 9298276011418640646208) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1810635) (lf 141304224653533))) (node (node (node (lf 11208417415) (lf 3178765) (lf 11208417415) (lf 11208417415)) (node (lf 303113) (lf 9150593952646429409308) (lf 303113) (lf 303113)) (lf 141300197728441) (lf 1089999768121016482)) (node (node (lf 96217938927759) (lf 3162439) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460909) (lf 9298023798844391161900) (lf 12953460909) (lf 12953460909)) (lf 14832771277) (lf 17114734799)) (node (node (lf 47832447049751) (lf 810737552788455440) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 9150548929844295155764) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595473) (lf 7718232119)) (node (node (lf 8117414155484147122316) (lf 9150395787665754980368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100905906333) (lf 9298276015816687157320) (lf 139100905906333) (lf 139100905906333)) (lf 1843421) (lf 17249067259))) (node (node (node (lf 122891) (lf 3293461) (lf 122891) (lf 122891)) (node (lf 1908913) (lf 8264961087021922041886) (lf 1908913) (lf 1908913)) (lf 1679493) (lf 15638257863)) (node (node (lf 88520417992845) (lf 3227993) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816485367955) (lf 9150593961442522431532) (lf 102816485367955) (lf 102816485367955)) (lf 14027448523) (lf 1974385)) (node (node (lf 10805764245) (lf 1008905283517022260) (lf 10805764245) (lf 10805764245)) (node (lf 2039993) (lf 8855301948771138011194) (lf 2039993) (lf 2039993)) (lf 14430134419) (lf 141303956283577)) (node (node (lf 122608365609119) (lf 7600959357463881646096) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576148527) (lf 9372026966613175435342) (lf 34638576148527) (lf 34638576148527)) (lf 17114603743) (lf 70927023611969)))) (node (node (node (node (lf 1138823) (lf 141304358904033) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516225552) (lf 9372062961325334003728) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200551866551) (lf 1212436) (lf 140200551866551) (lf 140200551866551)) (lf 141302345375905)) (node (node (lf 112710479093899) (lf 3195179) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304812916909) (lf 9150593953745941037086) (lf 130304812916909) (lf 130304812916909)) (lf 1035941177416278150) (lf 68727060930605)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995749) (lf 8855301942174068244526) (lf 103915996995749) (lf 103915996995749)) (lf 62128917192783) (lf 958579)) (node (node (lf 12550660251) (lf 1135043456478969976) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078618) (lf 9298086860234290741312) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8120967255) (lf 70926889492541))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 15100813457) (lf 9371729701549977747484) (lf 15100813457) (lf 15100813457)) (lf 70922862583841) (lf 942147)) (node (node (lf 25840603750407) (lf 3277117) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879702671) (lf 7084387488397454164012) (lf 11879702671) (lf 11879702671)) (lf 13893214411) (lf 9298240007368016167116)) (node (node (lf 1243008891726479364) (lf 3342711) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3825655859) (lf 9150593962542034059310) (lf 3825655859) (lf 3825655859)) (lf 101553901350691461298487312) (lf 16712114419)) (node (node (lf 103914386186381) (lf 8264916043329066860560) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 7896134315027861192776) (lf 106115557187757) (lf 106115557187757)) (lf 1827019) (lf 139104664527037))) (node (node (node (lf 1140924421) (lf 3293453) (lf 1140924421) (lf 1140924421)) (node (lf 466953) (lf 9297933719155262193694) (lf 466953) (lf 466953)) (lf 7121298999747529801888) (lf 1908965)) (node (node (lf 6420178585566483398790) (lf 3293511) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174817457) (lf 8265042159511796252716) (lf 16174817457) (lf 16174817457)) (lf 130306155323533) (lf 17114685615)) (node (node (lf 10256777044238822162438) (lf 1116982327450206224) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855785096552431766) (lf 9150512902146787754038) (lf 855785096552431766) (lf 855785096552431766)) (lf 123709085524113) (lf 13798732086666142203990)) (node (node (lf 34636831121431) (lf 7084387473004291375120) (lf 34636831121431) (lf 34636831121431)) (node (lf 9298023808194401632412) (lf 9150548943038434689100) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1810637) (lf 17114816703))) (node (node (node (lf 10403045515) (lf 3227927) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009300832780424) (lf 7600923336363444011038) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 56630151028807) (lf 8121098345)) (node (node (lf 97317584773263) (lf 3318163) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213598867) (lf 9298276000423524368428) (lf 133603213598867) (lf 133603213598867)) (lf 14027448463) (lf 13577380161132188794928)) (node (node (lf 12416458903) (lf 963870381587324982) (lf 12416458903) (lf 12416458903)) (node (lf 4094124083) (lf 8265069188806141919290) (lf 4094124083) (lf 4094124083)) (lf 1810581) (lf 136905574121656)) (node (node (lf 105014031999119) (lf 8265060158517142978576) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705583) (lf 8855446079352376918102) (lf 69823216705583) (lf 69823216705583)) (lf 14967038111) (lf 70926889525345))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 8265105194513416765456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 9372062999808240975958) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1843297)) (node (node (lf 42334217707533) (lf 3391773) (lf 42334217707533) (lf 42334217707533)) (node (lf 1342130966160048138) (lf 8265060166213724373022) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 98531217821735768159698950) (lf 16175145161)) (node (node (lf 114909770817677) (lf 3195235) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 8855256906177794457646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 122609439662223) (lf 16175177905)) (node (node (lf 101165137297544) (lf 1008918477656555596) (lf 101165137297544) (lf 101165137297544)) (node (lf 105016045559987) (lf 9150593969139103825978) (lf 105016045559987) (lf 105016045559987)) (lf 5839052823) (lf 16980599027))) (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 10805829777) (lf 9371657643955939688476) (lf 10805829777) (lf 10805829777)) (node (lf 140200551833759) (lf 1556542) (lf 140200551833759) (lf 140200551833759)) (lf 1153045214564843680)) (node (node (lf 112711552966797) (lf 3162419) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884109) (lf 7084333445201925619756) (lf 130304812884109) (lf 130304812884109)) (lf 7047028807) (lf 110016824881924623630630956)) (node (node (lf 14161191059) (lf 3195253) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 9371846805035894243374) (lf 134702322573461) (lf 134702322573461)) (lf 44535388905489) (lf 16443662515)) (node (node (lf 33537319477275) (lf 9297861653864642740240) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 8855446067257749012544) (lf 35738221977645) (lf 35738221977645)) (lf 189124053827670) (lf 141304224768189))) (node (node (node (lf 4764852231) (lf 3293443) (lf 4764852231) (lf 4764852231)) (node (lf 3557072901) (lf 7379562406379015110684) (lf 3557072901) (lf 3557072901)) (lf 106115691421873) (lf 1876131)) (node (node (lf 81605370723245044590043146) (lf 3244351) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 855780697969049742) (lf 7379562415175108132908) (lf 855780697969049742) (lf 855780697969049742)) (lf 1053955576194228362) (lf 9298240007367613317292)) (node (node (lf 10537312403) (lf 3359103) (lf 10537312403) (lf 10537312403)) (node (lf 4228309015) (lf 9298276001523035996206) (lf 4228309015) (lf 4228309015)) (lf 132505178595533) (lf 16712114405)) (node (node (lf 103914386137229) (lf 7084333429808762830864) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 9371873840927309676616) (lf 103916399599773) (lf 103916399599773)) (lf 2056395) (lf 9445872513900345000124))) (node (node (node (lf 13490004101) (lf 3260687) (lf 13490004101) (lf 13490004101)) (node (lf 1908903) (lf 8264925058224903012382) (lf 1908903) (lf 1908903)) (lf 9445602263833815416992) (lf 16443547813)) (node (node (lf 7600842271574514024582) (lf 3178833) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11289668611578937106450) (lf 9150503889449974857772) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 8707854109071898132620) (lf 17114456239)) (node (node (lf 10671546503) (lf 1008901984982138926) (lf 10671546503) (lf 10671546503)) (node (lf 1515703) (lf 9371954895824997842998) (lf 1515703) (lf 1515703)) (lf 8855446076609906966672) (lf 13798732083366801883190)) (node (node (lf 86441664234464075638292494) (lf 7527136352371890192400) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35738356244527) (lf 9372062994310682837068) (lf 35738356244527) (lf 35738356244527)) (lf 16980353181) (lf 70927023841377)))) (node (node (node (node (lf 548871) (lf 116061638510497148659564608) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 9150593946049359642640) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 9298276029010826690656) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 70925010214945)) (node (node (lf 81000834017453136398098442) (lf 3178785) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7315267629) (lf 8855364983772758523934) (lf 7315267629) (lf 7315267629)) (lf 127008023060679) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 3342691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325524299827) (lf 7600896323561772761134) (lf 64325524299827) (lf 64325524299827)) (lf 1712209) (lf 17248952497)) (node (node (lf 3959660571) (lf 1008923975214694486) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 7600977398250670227520) (lf 138001394393267) (lf 138001394393267)) (lf 122609976533143) (lf 17114816699))) (node (node (node (lf 1409359877) (lf 9482770506747171569856) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954577) (lf 7084324429206577840156) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751548574) (lf 1998964) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 942181)) (node (node (lf 7527046286980976582794) (lf 3309875) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877965025420) (lf 8855220876281263800364) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 13490512009) (lf 110016824881924623227781164)) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 9371864819434403758126) (lf 134702859460757) (lf 134702859460757)) (lf 62128917192777) (lf 2007157)) (node (node (lf 33537050976269) (lf 8855148803294062952464) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 9150666030031676768320) (lf 68723570810925) (lf 68723570810925)) (lf 1007691) (lf 141304224719085))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 11745419399) (lf 9298059818845317169180) (lf 11745419399) (lf 11745419399)) (lf 141300197744825) (lf 1990891)) (node (node (lf 113809185431691) (lf 3408193) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460911) (lf 8265006130714777223212) (lf 12953460911) (lf 12953460911)) (lf 114912724082829) (lf 17114734823)) (node (node (lf 1482901) (lf 3178881) (lf 1482901) (lf 1482901)) (node (lf 105015642841255) (lf 9298023803242437673012) (lf 105015642841255) (lf 105015642841255)) (lf 114912858284177) (lf 8523817047)) (node (node (lf 6936696433977169445004) (lf 9297942718657935556624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472877) (lf 8855446071655795523656) (lf 139101174472877) (lf 139101174472877)) (lf 6510321741) (lf 2089087))) (node (node (node (lf 1138699) (lf 3195157) (lf 1138699) (lf 1138699)) (node (lf 1908901) (lf 7527091324072197799966) (lf 1908901) (lf 1908901)) (lf 1876169) (lf 843847)) (node (node (lf 44532435656719) (lf 3342673) (lf 44532435656719) (lf 44532435656719)) (node (lf 11289920815357227327506) (lf 9371873825534146887724) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 12322848423588720623686) (lf 1144046262452601006)) (node (node (lf 14429905047) (lf 837768497676632116) (lf 14429905047) (lf 14429905047)) (node (lf 16711622837) (lf 7527136375461634375738) (lf 16711622837) (lf 16711622837)) (lf 1990867) (lf 1056889)) (node (node (lf 105014166282391) (lf 9150449830861283524624) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356146207) (lf 9150593980134220103758) (lf 35738356146207) (lf 35738356146207)) (lf 6375989279) (lf 70927023808577)))) (node (node (node (node (lf 1138821) (lf 141304358969585) (lf 1138821) (lf 1138821)) (node (lf 53328528777233) (lf 9298239956233342550032) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691307167) (lf 9372081032898448162936) (lf 106115691307167) (lf 106115691307167)) (lf 141302345490593)) (node (node (lf 95117487743115) (lf 3408169) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234829) (lf 9150548917749667250206) (lf 7315234829) (lf 7315234829)) (lf 127008023044231) (lf 1925323)) (node (node (lf 7674638256168252833928) (lf 3260781) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916265447603) (lf 7527136368864564609070) (lf 103916265447603) (lf 103916265447603)) (lf 44535523155985) (lf 141303419117745)) (node (node (lf 10537361547) (lf 1117015863829921888) (lf 10537361547) (lf 10537361547)) (node (lf 1126004373065261234) (lf 8265069192104676802624) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 118211594469526) (lf 68727732084845))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 15100813469) (lf 9371720694350722990108) (lf 15100813469) (lf 15100813469)) (lf 1581121) (lf 843843)) (node (node (lf 43431850270727) (lf 3178813) (lf 43431850270727) (lf 43431850270727)) (node (lf 4228243471) (lf 9371756731943835041836) (lf 4228243471) (lf 4228243471)) (lf 14027399305) (lf 139104396091565)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 9150548926545760272430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 101553901350691461298487368) (lf 13724918087124272316468)) (node (node (lf 88521223397517) (lf 7084324422609508073488) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919622172) (lf 9372062987713613070400) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2056413) (lf 141304224653501))) (node (node (node (lf 13355901063) (lf 3195149) (lf 13355901063) (lf 13355901063)) (node (lf 466993) (lf 9372062967922403770396) (lf 466993) (lf 466993)) (lf 106115557105825) (lf 1876069)) (node (node (lf 96217938911371) (lf 3211591) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 9371810775139363586092) (lf 11879686289) (lf 11879686289)) (lf 15906513101) (lf 17114734767)) (node (node (lf 10256632915856606773254) (lf 819744752043212816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855785096552530086) (lf 8855446060660679245876) (lf 855785096552530086) (lf 855785096552530086)) (lf 123709085556937) (lf 8523669591)) (node (node (lf 8117414157133615890572) (lf 7896026197850478526480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7084401006900703232156) (lf 9372062992111659581512) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101305037) (lf 141304358985919))) (node (node (node (lf 9597722763) (lf 3326229) (lf 9597722763) (lf 9597722763)) (node (lf 1515657) (lf 9150404802561591132190) (lf 1515657) (lf 1515657)) (lf 125358017413252) (lf 1892551)) (node (node (lf 97316511015053) (lf 3277145) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619585683) (lf 9298167914032467279916) (lf 102816619585683) (lf 102816619585683)) (lf 14027448519) (lf 70926084186193)) (node (node (lf 10134659209) (lf 1116991674574110772) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (lf 2007251) (lf 140754200461544)) (node (node (lf 87421577519247) (lf 7896107262643771342864) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148511) (lf 9298276019115222040654) (lf 34638576148511) (lf 34638576148511)) (lf 15101321375) (lf 70926889590897)))) (node (node (node (node (lf 1204359) (lf 141304224751857) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516209168) (lf 6346391615862070296604) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 105015911243935) (lf 1228822) (lf 105015911243935) (lf 105015911243935)) (lf 1153045214564942032)) (node (node (lf 112711552835723) (lf 3244331) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 9298275992726942973982) (lf 130304007577741) (lf 130304007577741)) (lf 1035945575462789254) (lf 62129722466349)) (node (node (lf 3422740499) (lf 3375473) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995733) (lf 9150449847353957941294) (lf 103915996995733) (lf 103915996995733)) (lf 53331750412305) (lf 7852679219)) (node (node (lf 12550627475) (lf 6346382602065745772560) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 9371873836529263165504) (lf 1548349) (lf 1548349)) (lf 8120885321) (lf 68727329366077))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 8265006124671624773776) (lf 6862999529118679597084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 70922862567457) (lf 13060808272824844976194)) (node (node (lf 43433863667727) (lf 3309885) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105872015) (lf 8264979109117012951084) (lf 105015105872015) (lf 105015105872015)) (lf 15772262603) (lf 9298240007368016167084)) (node (node (lf 1243022086335799314) (lf 3187075) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 34638307680279) (lf 9298167915131978907694) (lf 34638307680279) (lf 34638307680279)) (lf 101553901350691461298454544) (lf 16980549875)) (node (node (lf 88521223348365) (lf 8855211853688846254096) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 8265069196502723313736) (lf 106115557187741) (lf 106115557187741)) (lf 2056415) (lf 139104664395965))) (node (node (node (lf 4899020805) (lf 3326221) (lf 4899020805) (lf 4899020805)) (node (lf 89464347826477860477239304) (lf 6715398556030482104350) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (lf 9445602264933595545776) (lf 16443613413)) (node (node (lf 7600770206283894702214) (lf 3342663) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 8855337969871575646252) (lf 16174686353) (lf 16174686353)) (lf 15906611405) (lf 15772278959)) (node (node (lf 10256777044239291965446) (lf 783715955963707422) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 855784546461073558) (lf 8265105215404137693238) (lf 855784546461073558) (lf 855784546461073558)) (lf 132505178546321) (lf 13798732086666142203958)) (node (node (lf 34636831121423) (lf 7600896307069098344464) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298010295745849426076) (lf 8855446073854818779212) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2072797) (lf 17114587327))) (node (node (node (lf 13624270987) (lf 3277079) (lf 13624270987) (lf 13624270987)) (node (lf 3959808045) (lf 8855301933377975222302) (lf 3959808045) (lf 3959808045)) (lf 98531217821735768226848834) (lf 16712016103)) (node (node (lf 114909770817679) (lf 3375457) (lf 114909770817679) (lf 114909770817679)) (node (lf 6863008549520194945170) (lf 9372062976718496792620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 13893198023) (lf 13577380161131920359472)) (node (node (lf 10805747849) (lf 1008906383028650038) (lf 10805747849) (lf 10805747849)) (node (lf 4094124059) (lf 8855364999165921312826) (lf 4094124059) (lf 4094124059)) (lf 2007189) (lf 140754200363192)) (node (node (lf 122606218043535) (lf 9150503874056812068880) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705567) (lf 9150593984532266614870) (lf 69823216705567) (lf 69823216705567)) (lf 17114587343) (lf 70926889525313))))) (node (node (node (node (node (lf 548869) (lf 70926084087873) (lf 548869) (lf 548869)) (node (lf 8191210140627843104910) (lf 8855401004873196158992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251527134608856891438) (lf 9150666047623862812768) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 8657838161)) (node (node (lf 80999653353768227677749252) (lf 3440925) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1342130966965354506) (lf 9150503881753393463326) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 118211393167559) (lf 16712016073)) (node (node (lf 114910844559501) (lf 3228003) (lf 114910844559501) (lf 114910844559501)) (node (lf 1482805) (lf 9371765740242601426990) (lf 1482805) (lf 1482805)) (lf 13893165199) (lf 17248952553)) (node (node (lf 101165808402568) (lf 1117004868713644108) (lf 101165808402568) (lf 101165808402568)) (node (lf 105016045559963) (lf 7527172407557188288576) (lf 105016045559963) (lf 105016045559963)) (lf 712727) (lf 16980598971))) (node (node (node (lf 729663413244969092) (lf 141303419248833) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 12953329823) (lf 6420241642551826022428) (lf 12953329823) (lf 12953329823)) (node (lf 140200551768223) (lf 1622086) (lf 140200551768223) (lf 140200551768223)) (lf 1153045214430625952)) (node (node (lf 6346382602072256233604) (lf 3195187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 7527055302971760164908) (lf 846773498580074636) (lf 846773498580074636)) (lf 4899528713) (lf 110016382146554406048989228)) (node (node (lf 10403111059) (lf 3228021) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 8265060175009817395246) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192781) (lf 16846315699)) (node (node (lf 18143888187405) (lf 6420178585559972954128) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977629) (lf 9150593972437638709312) (lf 35738221977629) (lf 35738221977629)) (lf 189124053745736) (lf 139105067245805))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 12148121765) (lf 7600923335263932383260) (lf 12148121765) (lf 12148121765)) (lf 106115691421857) (lf 1925351)) (node (node (lf 81605370723245044590043142) (lf 3277119) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4362477613) (lf 7527136367765052981292) (lf 4362477613) (lf 4362477613)) (lf 1679437) (lf 17114734827)) (node (node (lf 1220755) (lf 3383707) (lf 1220755) (lf 1220755)) (node (lf 105015777091763) (lf 9372062977818008420398) (lf 105015777091763) (lf 105015777091763)) (lf 114912858316945) (lf 16712114357)) (node (node (lf 121506572181645) (lf 8264925050528321617936) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 8265105225299742343240) (lf 139100906021037) (lf 139100906021037)) (lf 1663131) (lf 9445872513899808129212))) (node (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 1450149) (lf 9150368773764572102686) (lf 1450149) (lf 1450149)) (lf 581699) (lf 1876133)) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 11289920815357227335731) (lf 9371864818334892130348) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 1695823) (lf 1144046262452797646)) (node (node (lf 12282224791) (lf 1116988376039227438) (lf 12282224791) (lf 12282224791)) (node (lf 16711622839) (lf 9298276005921082507318) (lf 16711622839) (lf 16711622839)) (lf 8855446076609906933904) (lf 2039929)) (node (node (lf 88521357615255) (lf 7600923328666862616592) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244511) (lf 8265105228598277226574) (lf 35738356244511) (lf 35738356244511)) (lf 6510338127) (lf 70927023841345)))) (node (node (node (node (lf 155659) (lf 116061638501487749844697152) (lf 155659) (lf 155659)) (node (lf 35736342749213) (lf 9298167898639304491024) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251522628260181950494) (lf 9372063005305799114848) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 106390194929471084095471648)) (node (node (lf 81000834017453136196747268) (lf 3211553) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7315234853) (lf 9150512888952648220702) (lf 7315234853) (lf 7315234853)) (lf 118210990497927) (lf 1941739)) (node (node (lf 7674638247921714299016) (lf 3178861) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987412501) (lf 8855274920576303972398) (lf 64324987412501) (lf 64324987412501)) (lf 44535523156041) (lf 16174948529)) (node (node (lf 85231410240267290920763402) (lf 1117010366271782998) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 8265060184905422045248) (lf 105015911276699) (lf 105015911276699)) (lf 122060220809414) (lf 16846250171))) (node (node (node (lf 1409392645) (lf 9482770506746634698944) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 7379472334386467536924) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751483038) (lf 2097280) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 827459)) (node (node (lf 7527046286980775231620) (lf 3326259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 9150368781461153497132) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 128107132035271) (lf 132507057873101)) (node (node (lf 14161436819) (lf 3162487) (lf 14161436819) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 8265069182209072152622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53331750363153) (lf 13724936103172250681444)) (node (node (lf 85835946946058649289785356) (lf 9150296708473952649232) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 9298239982621621616704) (lf 68723570810909) (lf 68723570810909)) (lf 1827037) (lf 141304224719069))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 12282290311) (lf 9150548916650155622428) (lf 12282290311) (lf 12282290311)) (lf 106115691323553) (lf 1925283)) (node (node (lf 96216999387271) (lf 3506497) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702673) (lf 8855301941074556616748) (lf 11879702673) (lf 11879702673)) (lf 15906480331) (lf 16175128783)) (node (node (lf 12147990677) (lf 3211649) (lf 12147990677) (lf 12147990677)) (node (lf 105015642841239) (lf 9371810779537410097204) (lf 105015642841239) (lf 105015642841239)) (lf 132506252353743) (lf 8523817015)) (node (node (lf 8117288054694580748428) (lf 9371729694952907980816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472861) (lf 9150593976835685220424) (lf 139101174472861) (lf 139101174472861)) (lf 6510321693) (lf 8658083903))) (node (node (node (lf 1006739467) (lf 3227925) (lf 1006739467) (lf 1006739467)) (node (lf 1515697) (lf 7600878300367170224158) (lf 1515697) (lf 1515697)) (lf 1646725) (lf 843815)) (node (node (lf 44532435656717) (lf 3178841) (lf 44532435656717) (lf 44532435656717)) (node (lf 102816619602099) (lf 9150548925446248644652) (lf 102816619602099) (lf 102816619602099)) (lf 12322848423588720623630) (lf 1144046262184165550)) (node (node (lf 118209782210711) (lf 918833290969448500) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581241) (lf 7600923351756606799930) (lf 1581241) (lf 1581241)) (lf 1728659) (lf 8658034805)) (node (node (lf 105014166282383) (lf 9298023783451228373008) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956079) (lf 9298167932724164952142) (lf 69823350956079) (lf 69823350956079)) (lf 15101321431) (lf 70927023743073)))) (node (node (node (node (lf 1204357) (lf 141304358969569) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652048) (lf 9372026932528314974224) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309487) (lf 1146892) (lf 105015911309487) (lf 105015911309487)) (lf 141302345474257)) (node (node (lf 112709673787531) (lf 3457321) (lf 112709673787531) (lf 112709673787531)) (node (lf 59927477723149) (lf 9371909846634584522782) (lf 59927477723149) (lf 59927477723149)) (lf 1035945575865450695) (lf 1941613)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 7600923345159537033262) (lf 101716973740181) (lf 101716973740181)) (lf 53331750412361) (lf 9445818463007429755056)) (node (node (lf 12550643867) (lf 1117015860944044099) (lf 12550643867) (lf 12550643867)) (node (lf 1126004373065261210) (lf 8855365002464456196160) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 122060220711062) (lf 70926889558125))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 123708011454621) (lf 7084333436405832597532) (lf 123708011454621) (lf 123708011454621)) (lf 35738356260897) (lf 942187)) (node (node (lf 25840603766799) (lf 3195197) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155279) (lf 7084369473998944649260) (lf 105015240155279) (lf 105015240155279)) (lf 1044949476249747592) (lf 132507057627309)) (node (node (lf 29139004465157) (lf 3277175) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 9298122879135705120814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 101553310987325458780586000) (lf 13724936101522781798452)) (node (node (lf 103914654638235) (lf 7527046280379342618640) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714816837451367415836) (lf 9372081002112122585152) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1810587) (lf 141304224522429))) (node (node (node (lf 13356032135) (lf 3244301) (lf 13356032135) (lf 13356032135)) (node (lf 401417) (lf 7084324430306089467934) (lf 401417) (lf 401417)) (lf 141300197728417) (lf 7852630117)) (node (node (lf 113810124955787) (lf 3227975) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686381) (lf 7600959372857044434988) (lf 16174686381) (lf 16174686381)) (lf 14027432077) (lf 16174932143)) (node (node (lf 10256777031044682629126) (lf 963849490866397200) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855785096552530070) (lf 9150503894947532996662) (lf 855785096552530070) (lf 855785096552530070)) (lf 123709085556881) (lf 8523538487)) (node (node (lf 1302559) (lf 8264961079325340647440) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697964) (lf 8265069198701746569292) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16980386013) (lf 17249067231))) (node (node (node (lf 10403029131) (lf 3162391) (lf 10403029131) (lf 10403029131)) (node (lf 1908921) (lf 8264979101420431556638) (lf 1908921) (lf 1908921)) (lf 1630279) (lf 1892519)) (node (node (lf 114908697059469) (lf 3293529) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 9371954890327439704108) (lf 133603213631667) (lf 133603213631667)) (lf 114912858267791) (lf 62129722499121)) (node (node (lf 12416376981) (lf 837769597188259894) (lf 12416376981) (lf 12416376981)) (node (lf 34638710399027) (lf 9298023806540972556346) (lf 34638710399027) (lf 34638710399027)) (lf 1728661) (lf 1153058410180968632)) (node (node (lf 105014032031895) (lf 8265042144118633463824) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705591) (lf 9372062995410194464846) (lf 69823216705591) (lf 69823216705591)) (lf 14967038159) (lf 70926889590881)))) (node (node (node (node (lf 1335431) (lf 141304224751841) (lf 1335431) (lf 1335431)) (node (lf 10805829789) (lf 6420178592157042720796) (lf 10805829789) (lf 10805829789)) (node (lf 140200551866543) (lf 1310752) (lf 140200551866543) (lf 140200551866543)) (lf 1013431976714698912)) (node (node (lf 95118293082253) (lf 3260715) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 9372062969021915398174) (lf 103915460010125) (lf 103915460010125)) (lf 1035945575865442438) (lf 59930162339885)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460787) (lf 9298023799943902789678) (lf 134702859460787) (lf 134702859460787)) (lf 62127843434513) (lf 942131)) (node (node (lf 12550627467) (lf 6715317483540607893520) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 8855401031261475225664) (lf 35738222026781) (lf 35738222026781)) (lf 8120967241) (lf 114852675792889672658288700))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 1351843) (lf 7896017197248293535772) (lf 1351843) (lf 1351843)) (lf 96716463925156082222497824) (lf 1892581)) (node (node (lf 81604190059559036492267526) (lf 3326269) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819226791) (lf 8855274919476792344620) (lf 12819226791) (lf 12819226791)) (lf 13758980235) (lf 8855504637150434525356)) (node (node (lf 1243022085866012676) (lf 3219847) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228309043) (lf 9371954891426951331886) (lf 4228309043) (lf 4228309043)) (lf 101553901350691461164236816) (lf 139104664576181)) (node (node (lf 103914654638229) (lf 9371720687753653223440) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 8855365006862502707272) (lf 139101174472891) (lf 139101174472891)) (lf 1826971) (lf 139104127525053))) (node (node (node (lf 9731907719) (lf 3162383) (lf 9731907719) (lf 9731907719)) (node (lf 1450151) (lf 7084333437505344225310) (lf 1450151) (lf 1450151)) (lf 9445602264933595545760) (lf 1941733)) (node (node (lf 7600842263877932630150) (lf 3490125) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8855301943827497320592) (lf 7600977387255553949740) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738445) (lf 17114652879)) (node (node (lf 84023517546408279781031942) (lf 864785697394393132) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 9150548930943806783542) (lf 4362543159) (lf 4362543159)) (lf 8855446076609906966728) (lf 13798732086666142072886)) (node (node (lf 17044242358287) (lf 8264979093723850162192) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808193998979228) (lf 9150593979034708475980) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1810589) (lf 1153061709118423230))) (node (node (node (lf 909811796654784651) (lf 3293463) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7181131823) (lf 9298023791147809767454) (lf 7181131823) (lf 7181131823)) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 114910844559503) (lf 3408225) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061901273753084066) (lf 7527091332868290822190) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 113813078204559) (lf 16175177961)) (node (node (lf 12416458901) (lf 1116992774085738550) (lf 12416458901) (lf 12416458901)) (node (lf 4228341811) (lf 9150548933142830039098) (lf 4228341811) (lf 4228341811)) (lf 134155184259220) (lf 8523849851)) (node (node (lf 122608365592719) (lf 8265069165716397735952) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638307647519) (lf 9298167937122211463254) (lf 34638307647519) (lf 34638307647519)) (lf 14966972575) (lf 70926889394241))))))
set_option maxRecDepth 524288 in
private def p506131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139c6844d15906e23bc6824d138aa630a2688cc2102460c12687c6a51a1b195c65b4d0b831e0ce4159802d1836016c02e8007000a000c0008ce5107624941a18c21024633846118c4f185a161c0ab887710f621f443f8837107e210c423894d10c6236449c80c109ce1d4468486690cea120c613475186721a3c3a882931855342638d86f10dd61f343ec86f3185e1da43cc875b101618a41d387309a0f1a3431e4d058ece33be2c085a699cf131c26b85391851338e001828b054a0a1c441c68d1855063602d8005000600040ef818d06fb339c05f418d831a063e15a8c24831b00b460d8ce31842048c121818d03be017400280030002341419c815510ee21e441b883b11de220c0c7837506fa308c18e83030e4a33ba682c02d1836338c610818d03be00140018ce11846339441d888306fa063a672c005000221e46724d038e36195c67ec83b120a18f2671c18d03be00140018ce31076220c1c0818e99c700140008ce2834b041426b80a8831b06340ef802d183600ac60b805b000600040d280bf19f3217c43088371076248c44d8289050218ac31b868b0d1a0a2c615865f09c21afc36187010afa1e4c6178c2d19d31dbc39741a5834a307c0c681a303be00b460d802b182e016401480050006000415a8c2519d233e419c815510f221f441d88431136229c46c8cff1842161c6808cfd18453406223831d070a0f5267fc0050e3e0bb267ccce9056a30940c681a303be00b460d802b182e016401480050006000467c8c2119c2308c2c3815710f221f441d88431136236467eccfb050e0a4c615865f09c21a3c35f8cf108ea1c0c37f8675096d33ee0168c1b0056305c02e8029000e0004318868d090630ac613867519e133e60c681df000a00041a1871f02aa33de1768cf590f233ce49f88a699e3197c270868f0d7e02bc36187010af615f401187c50f0a194a674c1df005a306c02e8005000233a419c8cf099d3077c0168c1b00ba00140008ce919e3055443b883711de15f4677cc2d19db161c675c76b0b4d33a614582b5184a0acc0c681df005a306c02d8005000600041a18c210486048c6278c2d0e363384611875119d20c0418385870ed6055c43b887910f621fc41b883b107e211c491889b10c624e414380c10c5618c434684e70e621d6c61587990f9a321c6174ce98e360ad461282b300b6001400180010c9233a406084e70de21f343ec8c2f0ed2161c0ab887910fe20ec423889b12720a1c318875a99d300140008ce790c620fc43d8ce58b0e055a3a8c71b0486001c001864d0d161a3c180828718560c1c44c889d0cae1e7441b883f1246241c39887510c7933860918243063a0e1417e4753908e21fa0d2c1a5184606340ef802d183600ac60b8007000a000c0008ce105160a94615868d050e226c44e883b107e21e4483815502ae1d6462787530c7a195c6164ce1841a06340d181df016600ac60b805b00b200a4001800119c202fc430883b11360a24345868d1856197c27086bf01621c0c382811299c30694611820d02a200b460d8059056a30946708c210486048c18e838505fa0d1c0c34ce390f20d0c0aa4ce1831a077c66fc02d18360014000834302aa21e441d88a719bb0bb438e8cb699b7053c60d4cd9850e335e4298cd5927a2262669ccd3114132461bd8c9099a7030c433c84710cd3346186830b18bf317c6164ccf82360c2c1bb82ea999b0ad46654c438232310a665c07301910b9e1bb82e699930464663c58502b533162c1876499870d140af4cc1868a056265fc30d05d532f616a810e9977226c65cc93f10c132de2be8c2c996b1dac3b04cb3894613a42404cb1984e015460e4c9f993e3072657c6070eda1682656c93f113532ae0f082b5017d327631683df07b60c1c1ba83851939050e1bd82ea827b050c002813c9953046409e4ca788a2307a652c837194721ac09d4ca18d1e1c0435e4c9f809a306264ec2eb1841326e3b487609933234c64bc93d10a5325616e810e99270bf46104c9185220a1a647c765191b24dc645c91b11b132262188c24990f1a3c38086ec80a7014c60e4c8580e20042067c2cf00be033c0874c71823a31c2641c93f11a9320660c8c7f81d6030a63ec4e1182d31ee18c832304f531e63b4875a98ef00bc0084c758c560a2c152828700e2305a639c4390f320eca638c33d18df0dfc1764c6d8942139c2c08479184e014424c485d90922172389c65d0e261eb435e4c6b834e04ea634c123004d319e3898c2a98cb1e4c35547638012003c0af415d881e231441f887b02b30564005815c8ebf1d7c319876298c71e4c39787330cae0c44630cc2b0f6a308a62fc57d1835317633684e9008a120201ec03d1835316e25084a9184e119c336804518b3160c2414c5780a2141c33a849a98ab19a43368c270a0e014424d4c538c5218c43554c518c5a18dc3554c4f86720d0c61082430e4a313619281230601312e233847c98930d3c0948170988f1c6c08b8129023e308460d830f067e0ba2622c71b0ed6161c3af4c438b0a055a620c0f70ac930fe60b803b015d30f618683111842306c1218123006e009a61dc475007a15fa61cc71d0c7912062338480986f014427b80de986b10dc0ee840a9867013407e81eb01b9024614b81ad011b02340018090818f0774062c0c50012031a618c0f7182d) (ReplayFast.packedGroup 6 0x16c02e8059000a000c0008c1f03b202fc431883f10f6235c0ab87571a16273c59286e90aba277616e8112939b18242d5480b9276056c218c849110109fe4058c2c84a700b460d864d0c9e094c19c8343189e3084616812319c20c1413f8c2284a7094c2c387d9185e1f34002800102b621fc423893906fb1db43af42538d1e30ac0168c1b0af61a4c0a7805b031a075c0ec8c1f04a60ce4218844708a2308c61787c70f3608e44e64253805a306c0158c17031a07640eb868f18561a2c0a7805b0052000c000825318460a4c1428899113615f441b883b185a243c43088d50f3a030c68784e71a4d094e60f868b0c9e19340168c1b000634642238c21085e0dd41298288831b053c02d8005000600041be414f829e07840ec80bd031a27724d2c005134927760168c1b0056305c60f8c2503ae0acc0a8805d00b200a4427833902a60d0c610857d19c230b461188b10fb21f6c3ee8c2f0eda1e644ee857b119a1f1433886df0eea2fd24eecc2d184630bc3cc876d0cb6197c3ba87c317ea2f4c60184870b2d23362be8c2d184630bc3cc876d048615ec32987c50e52164c601817f0ef122ce6168c23185e1e643b6812304860c1417e8729062e15ec2c987790f8a300a458c1bd024615f46168ce1048610cc21883910896113c22887790ed622c432486770ce20c04190827a916330b46118c2f0f321bc437488b10f861ad467848b197a6300c342854b090e12da427c02d183615f4616805d000a00043b5858702b621dc426c8370ea323bc2d346c782060b5c053431389fa309a12bc65b0cce09ea0c6c02d18361934327814f03c230940c68c211a32308c2be8c2d0246095c19c830504ff0dd43a84257805a306c326864f029e0784612818d1842346461180290056305c2be8c2d0d1e30ac3ce865705261a5434981230af61a2c15980050006000413f8375071e0a1c44c889b106e20ec487887911aa343c0ad82571a4d09fe002800106060c1c38d85870ed6056c398887704b724f4491418d831a0d0c001868b06f61a3c6158293050e094e44e883f115233720c6c14f03b2307c0f08c25017a075c159818d1846111c5118343184a308c02d8c1f088e1b1c1c386950d2600ac0168c1b0af60014000884f035e094c13f883b10f2056c12bc3130aee172a129cc1f184a308c223802d183600ac60b81bd04b6095c0028001148e10fc466884d1162094a443c8ad0ea6056a427c0050002221c42788b304a7094c453883b10f2161c0ad43138a0616146134253805a096c129800505ca0bb438e83128d8f10bc3ec86d90d8e30bc5b789dd16fa08ec4038b7a94471a3c615868b005a306c0158c17029e076460f81bd03c230940eb82b300520014000837504fa10a421783390db2161c0ad887710f221f441b883b1086243c45388d91a46349c68749a58e3a32fa0c7c14b1835053e4d2814f05660e940c7480b8cc6194a1d2c02d1836016c02e80050006000468b833906863394610883b0afa338444d8925185a308c2c3871b02ae21dc43d887d10fe20dc41f8843108e253443188d91272030468584e70de21bac3e687d90de630bc3cc87690eb6202c31486310e620e9414349a5829e1934327868b0d1e0ad46128c2b005a306c0018cdf184234646118293050e226c49f8ce484ff229c66e414f9a120acc0168c1b0056305c1ba82b504fe09f46128d111a2e0ce44d281c518460dec61082430246053c17e49a59a2e0ce41ba80b3005a306c02d805d00b2001400180010686308412181230afa33841828c2d18461924393857b0b0e055c43d887d107e210c43188d90182139c37887d9185e1f143cc8a23149a26945198c5b05aa08940894d1780b60014001800102aa21ec43e887f107e210c423886311b224e406084e71a2d34460158c1706ea00b460d864d0c9e34440e28c2306f63084091814f06053446327864d06ea00b460d8d2906720d0c6884d298d1e30ac327864d0056305c1ba802d1836016c0148005000600040aa887710f221ec43e8837107620fc421890f114e218c46c80c109ce349c6878d231842048c2be8303185a0c743ce8c229a470dd41bd8d231845349e3478c2b0c8e190437986ef0fb230bc37a8c2909ae316c23a4d23805a306c002857d185a1c7468f8d1d860e0ba2684c2b3005a306c02d800500060004684815510ee21e443d887d10fe20dc41d883f1086211c4878923114e218c46c89390182139c68e8375056a09fc13e8c251a2e1934327868f1856348c61081230afa0c0c6168307063a195c61183a31a4b1c6c39b4d238d1e30ac3208375034600b460d8029000a0dec611871f05d20c1c65b86571a3e1aac68784c70a2611d4690cc5b1851347e3c9879707b211246174c398cae30e268ec02d183600140008d0902aa016c001887b107e218c06084e710fe211c49c887d1086236443c883b114e226c15982b5184a345c326864f0d161a3c1438c2b0526308c66e8d1b98423466091831d070a0c0a66ec02d1836001466e4d17805a306c02e857d185a342c37885870f9a1f643af8769185d342e00380010cd219d4613858909053426159802d1836016c002800300020ce4685837507e63094672883b124a0d0c61082430246338417e830518460c94324864d185a161c0ab887710f621fc41b883f108e253443189390182)) (q (ReplayFast.packedGroup 6 0x30a460f816b031a34bc33a86090a0634c4059802d1836016c02e8059005234dc22284750c8215ec374861f13ba27da69bc02d183615f4616876b1852307c304816b00b6017400180010566030c699c85f106e34ca69ac65f1855111660f816b031a34bc24384ab029e30740168c1b0a0615f4616876b1852182408f80b300b6017402c8003000234cc41b885f114a03040eb8c4902e2308419c834b134a33fc3bd8c2306ea10bc22284490af6044c3118a0c9a6723bc2d54d318056305c2708c2b0d1a137c2638c1f185200b460d814f183a047c02d805d0052187c304853711ca23a441b883f120623cc6988cb700ba001c38d86570ed618f43aa85a89a63266459b8a109a5f30a40168c1b00ba348e6138c5d19f3234c41b88ef0afa30b4107c5830c121dac2d4418d985205ac60f802d1836016c02e80030002063462e8c270cea127c2c086090afa30b43b585a911de23cc41b883f10be23a406182b3041d316e6148c1f0c12137c30f898b13fe2cde04b8026831b05ac60f805b00ba000c00088d311ae20dc41f88e510c6030c159820f0c8e0634376420f8dde063637986090a7905ae60f802d1836053c60e802b182e016c02e80590052139c0b581dd017a30940c687d90fb61f7410784d70afa30b452681531a62309a0a9c05502a5083e61784e7183e02cc61484e90c1a309c02a8675093612ac312876d02ee1df459d8a0d0572044a0c6c4e7029e30740168c1b0056305c02e8029041e135c2be8c2d149a2cdc0c6866d00aa309a526c63f0cea11d46138c5b11a6160c526418d966e19b40c64b3793421b9c381870b185634bc61749a18e3600a400386410d161a3c23a8c2b18b6195c20fc8db0c7a211c485420f983e05ac0ee8c25017a139c0168c1b029e307408f80b30056305c02d805d00b200a461484e9184e015433a849f093616042c6858b0956182420f82bf0572044c441802700ee2134373820f0afa30b43b585a911de20dc44c89a118561c042bd87750c4e28324d0c02d183600ac60b802900061a34142828b052602c40e28c22841f30a460f860909c2137c04d809d18561c5c30f89a11376083c14989e90892308a441c23f1a21107e33a805509ce047c3788b370c9e01dc013416b89ce307c0168c1b029e307408f805b00ba000c000841f184a0ad405f885f10c633e441b883f06ea0de41bf88ef11ae308c61082430afa0c7461682fd02d6348c3b58c27084f160c2d3441f89ce307c0a78c1d016600b460d802b182e016c02c802911061f643ed87dd1a62309c02a86750936107c25484270572189461481130c1226aa698cc2f005a306c0158c170cda13a461484d70afa30b46978c2b0cbe1c0c2bd868f0d7e1aec15287c49a5f1da438d80070d1a195c3cb863d120634b641b8d2b92461cba694c5771099107e60f811f00aa19d424f849b0b1612a43128c290c1234a4013807900ee107a694c64f12b22774375488389ce307c0a78c1d005a306c0158c1700b601740148007000600044418055184e19b42748c2913060acc05f8863107e235c62c488389ce307c0168c1b029e307408f802b182e016c02e8029000e000c0008883004e01dc59b82b3017e217c4318837107e23bc46b8d23184e19b462c4d238cea127c24d858118b630a468bc6090b452cde2738983185213a46138675093e1bc42c6858b1099260e26b857d185a260c31f86470ce211d437685590aba1c2c3ba8c2f0ed6182c506498389ae15f461686f10dde190434786930e161c242bd847518561f04617855d0f2e1da43ba8a189107307c0a78c1d005a306c0158c1700b6000c00082430c96193c61086f10e3e0acc05f885f10c2218c67c8837107620fc1ba837b111a226c45388d71846071459b8883067210b44c18c2702d2127a4c1c05d000e00043368c5d090630a43ab8c5b13053456611831d184134460bb827a9a1720dc47785a29a13212447c4cf9805a306c0158c17000633e267dc07703720682672c4d100f213125e9c7670b4d2336342854b096d22ce431884f926a235a426c6930d2a107e2bd85ca829f053c61281e1068a2332129c1d702ad063661381538952126a0a7c84f0672094c0a8802d1836053c20f87d90fb61f742c38343189e308467088b2829f094c15f82b9109e053c0a8802d18360d0c6278c21031a075c0ec8153183e30b40168c1b0056305c0de876b0672338402e80590af62f4c1ba884d000622644698ce497a730b43b58ce11846048c12182fd060a10b418b83210e521c9c228877904f630bc3e2879917a6300c255859499cb0a24140828b19f5337e32b8cbe99bb30bc3858c28997f1a9c351828b0f260f7a5becd1511312dbe3c9872e966f10d42248a23043526961bd89a4949b1dac426427f8e321c7413f4883800a000c17682e906f60c1c61183d505160a94441828494670dd41444a238c1630ba466c14f00b600140018001017e0554458c863074b24d443d4253829e05440168c1b04a6213c19c83a50fb21f6c3ee8c2f0686313c6108c2d19c2308c3cc818d03b2054c60f88b10af623343e286750b2e2cda458cc2f185a308c3cc87690cb6197c3ba87c316890e96427833904a600b460d802b182e017402c8029144628cc6108a4d06ea0e940eb8153116129362158227086528ce1a1884e9447213c129814f0166) (ReplayFast.packedGroup 6 0x34fe69f8c2a922b210c48a4d3f8b0e358469f8c2c9ac3048c121800500060004192872506060dd43468293050e358444d4d3f8b0e34fa6b5cc2b065a308c1a18d3d80061a34149837b19fe34666b88286865b161c002800108920cb460b8d3d1842090c67083851a320ce43928c2d196a24c449c883b108e226c43f815f03ae35ac2174d3d996e0d0c38f85871a790cb62c3800500020cb4610824319c2346419c8725185a354e0ad8d2719690cb60e284490b0e000c1a18d53185a0cb43d883d907be0dd41458cff11561a346bac2871ae7210c44f4d53996a354c49f89309ae322a449a889c9adf1d9c3974c8180060004380868f0dd21b9c15982c309ce32026b6c609042d35ae00182b30d1a0a541424451886a114460f8609035608726b4c1bf183d359e1bd82869acb0dd4143421b88ae086c0ed8c1e9ac71a3414a82869957000c00080eb1955086e21a8457183e182410d4d61907621e40ad4d5f8f3a0c3439b4623906e240c3114d5d83b205526adc12304860c74181838b071a172a6acc07500a2316a079c07501e6014428380dc9aaf07840aa4d55856a03226a9c905000e1a3461c4d0b9a1621da6a8c93d10ed348e0288d229a9f03cc60c4d4d8baa18726a5c79b1a930a4c3554d478c1616a26a2c71b0ed61d6a6a1c657121e350634686aa9a7f1c6c69eccb5126220ec4828622992f001400081d90356055c0468c9710ed32d638d8cb481c70014000815a81c3038400d80e29a77195c3ce829703561aac0468d39922e34de47d885a9a670a5429a4d31800a0004688c1db02ad14d63468003050a1a9c0aec899127a243a07bc4bd09761bc202ec0050002055a02dc00300b31a2c142405591620302016c6070dea14d2015c0290056305c02a8c1900ba01440168c1b02ba307408f805900b601d401380f70af63442697c84711ed05760a8805518320174028802b182e01d40168c1b00b200a462b85070cea12a424f8d2f184a0b0c07281f903fe34a42c986f10b620572697c05d0cea015460c80510a0e127c2c08029005a306c0158c1700ea316c610857d185a1c740028001067a0dfc67bccf702b534466148173183e18243258241047e014462b85070956127c2c6861f12b203d46884d2790fe23ec49c415d8f9a01d40288c5b1842141c33a849f0b0234bc0798d2701be037415982c303ae309419e815c9a5f17e40a88c2918b6308460f861f0c12164c1a18573004e25f41b281869a4f014403a850706fe037c1618c249a47141c24f4d0d9a1a1a9a67cc82f185d31664188c2e944701d407981bd015113f66418904829724f4469405d984e015460c814b009a30740168c1b00ba001c00280010cda162424188d9108621f40ad8c4f185a1dac27e4623800e195c683414b984e00ac60b8055183201d40168c1b00ba01640148007000a000462d8c211446047c013857b02e633e407b866d0e3e052c612837f067e3164176414b9852307c3ec87dd185e188c3068981096e1db4343899481ef01d407b84d7029602a267cc02b182e015460c8075005200b460d8a23023e009c62d8c2700ba000460f866d1a46139c27d848119f230a2691c66d0c9e192c61080551832017400380010de20b0c612837f067e33fc62cc8a71076235462c4c6986720bb2511c029005a306c0158c1700aa306403a8c5b1842309c5118c1c98b7090c6344b3790f624d44624a4d93ba056a381c7031855288e02e8007000a000433685890686056c24189dd991621f24c1c89b127e21e20a7c93d10bd01560168c1b029e30740b9805491af1dac38d85a711de23c441b883b125e24943ad86290e6913f602e8007000219b42c18483088b169c0c6c8d302d724f44774055829e30740168c1b0056305c02e802900aa135c2be8c2d149a260c0168c1b0afa30b438d818d0f9a05ac60f805b00ba000c000866d0902235c46c883f1086218c49b80c103ba30943ec8c2f0ed2160c3ad4055831a05ac60f802d1836053c60e802b182e016c02e80290006000461489dd0afa30b45118c270c121dac59b844509fa1b4c2fe8c29183e0154304857d0fb21f6c3128c5b0af611d42bb84870b9607dc08f8171083633ea62dcc2f185a1dac32d865f0eea30ac37a8c06966f00a40168c1b0afa30b40a78c1d1446309c02a86750ed630a460f860902d600ac60b805b00ba000c000849f0b0216a447788f3106e20fc42f88d311d2030c060853d056607743798c251a4e1baa511c02d183615f46168c29183e017462e88d3106e23bc10749dd985206340b58c1f005a306c0a78c1d023e00ac60b805b00ba00a40018001098e138426f8c2b13ba317461380550c1214dc472883710be03040ee8c250fb21f74617862318b61bd43698993166e282a4eec02b182e1384615818d02d6307c02d805d0006000446988d7106e20fc472886319ce030437a81dd134330bc2a9c7d9184906360a78c1d005a306c0158c1700ba00a40c684d70afa30b452685531307309c27a81528aa700a402e818d0056305c26b802d183615f46168a4d02d6307c02d8003000219b424089a111ae20fc43180c30566260c374854b0a9e1c2c2a98a2313ed06366148c1f029e30740168c1b00ba063402a8d22831b30a40b58c1f005a306c02d805d00060004304857d185a1dac0c68445984a077469980c0831b))) (q (q (ReplayFast.packedGroup 6 0xae096812f0b950016613800500550c2612187250ca500162be8004848b24bc41b81c591de1682002c32d1852054461685870ed6001461787750c0e07146118d850f3217542f08c0c838b30a41968c2d000a30bc30387750d1e1dac2c3866902a2360c270865f038a22245fe89950bf2164c10dc5710ca5071632f8c29185e181c3ba868f185a1dac0e285030dce1adc359821b184a1f3c60785ef1809086e28186e70de61bc4161821b18420c74670838508260f5a10dc5bd0b7230a461786070eea30b43b582e11b021cac2f78778838b30a461786071a9a1de45fe85710b2500163b585870cd218c4263821b1846138460b84cf09ba001419c83450686309461087d908a100162c38005000207143e68552838b0a440e2421b8ed6161c3348631000a000c00087b51b06138460b865f19420a2c0e287cd0fb21d7c6128931127220ec423889b10fe0a1414383f902bd0716380868f0006000469686e70566139c2838c1901d606fe06180f790c220ec44d828481e72124457402b8afa00aa02ec93f11e100c62248c24805730ac613832d098e30b4015805d18461e7431986310c521dac018405d8f9a30b42c3876b1b0635dc3af402b985a30ac613832d098e1dac0158c230c6618a43ce86310063364c6a4402b985a1dac2c38c2b065a18c43148c29098e360c0158c2f0c0e1bd43cb86a3122220ec47885a4805730b4615832d1852131c0158c25006217542f185e1043500c6612832d0ed6161c61586691852054426380310c0a06fc02e85bb0b8212ec25e85930de6209c4118821093e228c5af8057063a0d7202ecc250ed6161c272805d10ee20dc47785a480bb34c402e8c1f03ae0784071c0f3183100c6196876b0b0e30ac3348c2902a2131c071887b107e218c0188c1709ca32ac2dd85c11832164c691403190ee20dc49186330c5207145b7821a805730ac19684c701ee00ac2ea85e3064d00ae224832d185a1dac61586330c5230a426384e501020714417802b18420c741c283d505163502015c66b0cde1dac31986310c5204cc0158c971a66091418486f7006209744258943112920be3c9882f18420c741c28d1e905f11243b586330c5200146c643278892161c61680e310621e4c6c7882f105a0c9c383877a90d324d449344d1909221a207bc4d1182e19a425e86f301ed219645582951ae9210e4218864897b12f425d86e69b1b365c1838d8c9b2f18cc318800500060f7c1ec828b06ea346668c82ec9adf134460b4d59982e306403a80a6906318cc318862910ee20dc48789230d461bcc6b78830837f068c0df81c5183e305c0ed8d9701de21ec10b883f1121086e3198029000a366422b8c1f1b2e21dc43c883710762234453821b01de03b460b8c191ab231bc6104d998c6618a4002882d1b1e1d9c183831d1b1a30826cbc005000236560ed8154992f18cc3148005192e0ba212dc25b114935062638d931a8134ce6c986a281ef19a431484c701ee0acc6994d939226364641f89270e5d363e41786f3114536361748d8b914a20dc4918734914718c4314800307be0f6465f828b06ea2464405c28710132124451455390161d7a196c57d0aa630bc616876f065a222461486070f9a054440487750b0e26545fe85f90b2615c433a868f0cbe194a444c5f31a9920266178c2d0ede30a430384c718561bd432b87971012253c41d89110d1a1a8a091c725064a048c1218c4d08360c0a2a9c57d065a22241a28552911330b438d832d0f9a161c3b58d770eb5214642888889b13090c6104d879ab23082196c57d06591de6617876d1b0e26543bc4d878ef20904121897d06ce0d623bcc6750ca506e60dc8c16865b30a41968c2f0c0e0544616876f0b0e1dd43bc8d850b5e16c42ea859317f936166168c2f18461e643ba876f1852181c6c28d870b7a17bc3e28c0c9b0f30b46178c230f321dd43b78c290c0e35342c98c0d0b861f126c2cc2d185e308c3cc876f1852181c5fe8c030c3a16f43e247798ef2360e19c83450686354e6128ce118411de62c38c2d000a00046a947758eea09dc3bc4d81985230bc3038d811852305c60c80eb141a301c64a804b00d2127206ec0dd183136062f88469092d35fe0918c2097f732dc4874bc78baa18742dd84e496bb30bc3b68bc716ba2fec5fe868506ce1df20b5c16b10ed35f6329801f093d32de41b88a499032204640872e992f22bc3988c81909224b2196c32d184a0d1465b432d898e30a42c3832d196e0ce41a18c2119c2308c2708c17099e1374228c65f048619d4380868f0dce320432985030a0e217c3948727183220dc2e580eb052222341c78451192e10b40f4c1e9183d35ee41d8d7991e2169a65bc587196e35de00280011015320633a8c809a5b19d4380868f0dd122a649a88a8996f32d465b4623838a305a196cc2b065a30941a28623184634b465b4d7190ca246c4634d6b800635863468d3f85260a1a696c5870e361dac65a86570f3a33fe696892e8c4730941a285870052000c3118c210486048c18e80e310f221fc41d8847113624e465a8c2d0e4a0c0c1ba868d050e0a2414a82b5182e356460c4623984a161c38f8345000a000c000868d06fe33fc45388a9107620fc43c8931113a057c3b2840305110cb661584c7065a308c6b58c211a7e313c616871b0c46350e3ce82931a85) (ReplayFast.packedGroup 6 0x33460c442d885a3092219c43318490746040839d041a07421cbc39d07c20e5a1cdc3e105c20e6a1c9c2e107c20e741c941d3826602041ce81d28e570b84396872a8923124461345018a023062284c509183112262448c268a07140c613450b816611dc286850a81a3034460c40d781ae3062249c493184d121e2438c2689eb309c27a8c288917122c6134507984e141c60c44f7984e30a427b8c188a0b309c2828c1881bf037c60c4305860a308217fc2ff184110be2178c24990f30bc6438c2a81c3038460c47418e8230b22bac5751859051e0a38c1a8e7b1cf461647458e8a30b22bcc579185915ee2bd8c1a8aef15dc60d47498e9230b224ec49d184d0d5e0a882e107c20d5a212c42518490d561f082e106a90d660a882e106b10d760a883e105c20d72177c2ef184110462088c248837106c61242f785ee30821a5cc25069630721a7cc25183a0d3c610441988323092210c4211849105e20b8c248847108c612441388263092415c82b185d318e6318c2e98af309c62b8c1881e330640788c1683df309460f81ef183113fe61384ff18310b0e61282c3183113ee60c84fb1851013e0278c188093012460c40519832014461344998932309a1adc3e102a20d6a0c3c151041a061a197c2e1073a04cc197433382661cb41708332831308340998188830705441068133030506160a8813303090cc6170839d0e5a04cc19842a781020e741534459985e116460f4715985e1c54614444f983e113c61244559846115460f42bb8576306207dcc1f01f6306215cc2b918491c3e3878c288207307c0818c168213307c0848c2881ff30a407f8c1881eb305c07a8c18820f305c0838c28856f309415b8c18905b20b4617474b8e9630b2650cc2f194230aa1edc3db18450f661ec8c2287af0f5c61146bd8d7a30aa361c6c3185532766118c9d18491ad635a8c2a8d731ae461546b78d6e30aa65ec0b30a1a020465e409f813e305a14ccc230532305a150cc23054230aa14dcc2b0536308a14ecc2b053a305a14fcc23053e305a151cc17054630aa152c2a518550aa634b839d05511cfe39f8c2c8637308418d8c22864330841908c1a864b308460d832518590c7e6118c2d063e308263dcc2d18f63082178c2f118410c5e60d831718410cd61708133073a1cb419a414d829a306a3a3c74718590f0e1e18c2287a30f4461143cb8796308a19bc39d02661cb419b432998460ca460d43c18782308a179c2f3184105fe60d817f183d087e10f8c1e846b08d460f42338466307a0f9cc2503e6307a0f4c1e91849112e60f844b184906f660f8c1b037a305a0b9cc1d183605cc60f4d4f983e353c60b42318462307a0e0cc23182e070460f4d69984635a460d46199852186460f461b985e307c30d8c2881fb307c60c80fd185130ce60f8c1d183230cc614477b8e5a1dea25bc50d08ee12da24bc497184d30ee3968c3a8acf159c61446738ce6309a33ac675184d0e2e611838b18410c56611831518410d2660e834918410e166118c21070a309268acd15183535fe6bf8c1a85eb0bd46104c49984a30746248c208d771aec6154441888230aa35fc6bf185515962b28c289883306460b8c411851158e2b18c288d5f1abc61545458a8a30a22a1c5431851151e2a38c288a83150461445578aae30a226fc4df182d137626e8c2a89a7134c61444cf899e30aa26acc2909aa30aa04ec09d182d138e60b84e3185502960528c1689cb020434b850d09c9133660b84cd1851136e6158c1709b630a263ecc7d1855135e61484d7182d15562aa8c2885631a5c040839d05610abe34b8081073a0aba156c0810d2e0e7415646638cc630b2181c7250032005c1ba837906060c7c6114a3b8232055451d813a9b1b04646ca4d85802619cc24d434d89ce13d4613866d0b1212121a3c34d068e09ea6c0c2b301b7036c60c4d7786c20cda6bac11b0e3a0c3c1744849909221d26aec2e9106f229441b886b027d352e183830f0601350621287df0b92081a0b8c171183934ce3f787e917be34c634e8af282db05b460e4829905230ba688c0730511338642488dc995732dc4354c9780e60a121c8cc2107223092636c1190276056c51dcd5110d5289600c801706720d0c180c3011841287e0218119124f07640ab46b18d621c5a451c119008e162468843df87be308a213c76d084d22560b3823c90ff1a346a5487b86a60d2c13d484b8eda169a423c68d0d4920fe18582ea907719b424048318d1a0a0a417c3031841127e24f8c26904f1c7c31e470b8e1630ba20ec41d18491fb61a4835104f50f761ee8c228d8b068c09d46c18086004232fc5fd0bf2125a221c03b0cbe11d2152cc23054a305a0eac67f0d0a1ba2088c11104e204320e6c1d50b6e0732220c6c50c821b0212ac0170042029a06cc44104aa110a06ac0d901aa009a026c04d00ea009a17ec34f05f91c2e38586e68fb3119c273847f008a13ec60c47b582e605dc22d47798b6a16bc3ef46f78e4a1d2a337c66f0dee28ec1f68a248def0fbc1f88a1e8cdf292451b8403144119ae04c819503a517061368273055115f613582710551154e0b684e186ca0612121c243025a065c18144bd897a304c3f98c06897b20143f68c0a815f02bc60b4465914a24f445a445180863572224c62b065b01c4143432798da306218ec2d908c9)) (q (ReplayFast.packedGroup 6 0x305c5118c18910730744418c1a99e3306c6158c17073a33c265fccbf1845337e66f8c229a3f309468f8c229a03307c60d8c25184234046114d1b9846306c68d8c2499c7308c6a98c1a989b305c6718c2282a730746148153184d189e10687e10a1a189a114c229183d088e1118c1e845b08b460f41ed983e30940f68c1c83f7307461281fb183107ae60f8c1d03d6306230ec7e10a1a1872310c7e1041a1882312c20d0fc2143431247df8fc20f843ef4205841a05441f082048c3f0834286861e841705441f080b30415080e10681510166080a104c20d02a20f8405982088c2f30a430b8c2e9037206c6174813902630ba0facc1d03ea30620fbcc2503ee30720fccc2503f230620f3cc1f03ce30723eacc2f0faa30923e9c7d3185d1f6e3ed8c2480ef01dc60b407d80fa306203dc07b183101e603c8c16871b308c1c68c20871f30941c78c20870f30941c38c22871330941c48c228197032c60c416f82de30722c5cc1d0b16309a0b4c1691839163e23b858e8b2705442c9459182a211dc2c8459788ee05442cb442b885630923bbc7e10e5a1dda3bec7e10ef9205e40b8c2e903f207c6174823904630ba3bac72d0fc21dd2623cc211836313461647218e4230b2391c72318591d0e3a18c2c8e771cec6164319985a0c646104773985a1dcc617432b985a0cac611432398420c8c61640398072305a162c3e101660b120dacc1f036a305a0dcc1b91835071e60d81c7182d06de61181b7183d0f161e28c228387307c0e18c168397308c0e58c168393306c0e48c228377308c0dd8c168133026460b41498292306a04dc09b182d024e0498c16902320446174821904230ba3d2cc230f4a30ba3d1cc2f0f4630aa3e2c7e10e5a0e743e247a998461ea461647a1985e1e8461647a7985a1e9c61547b998561ee461643c98792308a3d8cc23185e1ec461647bd985a1ef461147bf98461efc61543d387a6308a3ddcc2318561eec61647ab98461eac61543c7878e308a058c0b1182d02b60568c16814f029c60b40ab8156305a389cc2d185e30ac3898c28825f04bc610412d825a3082090c121183504960928c1a82c7058c60e416182c2307261ecc47183904ae0958c1c824f049c60e411f983a047c60d4129983a04a461043d587aa308a103c20d01660f841034201841a054405983e10401073e0998081041a073a0e6c13301020e7410681cc82cf059c60e417b983a05ec60f4177983605dc60e416582ca30720a2c145183506060a88133041a06021a8cc1d06a230821a9cc2506a63072160c2c118310afe15f8c248ee330bc3b88c2c82fb306c0be8c1e82f3307c0bc8c1c806700cc60b4175983605d460e44af984e12bc61444ab8956309a2a4c5491851156e2ad8c288ab3156461444b5896a30a2393c72718411ca63948c208e4b30b43928c2085f30be461042fb85f6308237fc6ff18551ace3598c2a8e2f1f8428686970e2d152e2a58c288a9f153c61447098e1230a2332c66518591976616865d1855196632c8c2a8cc3198461540a98152305a311cc1b0c46308a050c0a1182d136661484d9182d1c3661e8c16806f306c01b8c16807700ec60b4075983201d460b47058e1a30ba381c705185513ce2798c288cf31c0c614448d891a309a247c48f184d125624a8c26896319e461344ad895a309a24dcc290962309a02bc057184d012e0258c268733126c61342e185c20e741cc439585c20e741f0839480ff0204059807e98ab315460c42bd984a0af460c4c4f9836313c616413182a20b840998130896712cc6144c37984e306461b8c288557020434b82aa8f831f8434b872d0f811f0e3f0839d0e5a1a5c3e146918d2230aa347c68f185531d66118c75185512a661484a9184d0f361e68c2287770eec61144638fc208341f08462904b2094617445d8fc20f841ce845c8443088460f4227844e307a117c22f183d1136612844d185d206640c8c2e877f0efc611445b841a0f841ce845a88bf1f8410683e1073a117a230c7e107c20e741068460879f0f3c6114237846e307a223cc23183e111c6124453985e114c61143bd877a308a20ac415184908f611e8c1e8ad315a4614455f8abe30a22b0c561185120ce4198c2e8f6f30bc3db8c228f6730ac3d98c2e8e0f1c1c6174815902a30ba40ec81d185d115e6178c1f08ae308a388cc2f0e2230aa3d6cc2f18561eb461647af985e1ebc6164701985e1c046154ca7985e329c6124031985e00c46114c6198c230ba633cc2f18ce30a2214c429184903960728c188c2b30bc30a8c1e8faf1f5c617458d984e163460e41fd983a07f460c47dd8fba30920ffcc2503fe3062309cc1f0c2630a20f8cc1f03e2306227cc4f9185118466178611185116560a884770b291f2e3f0872d073a1a5c3e547c78fc21a5c1ce87c68aff04cc396857e8f931a5c1ce872d0f91034e0698c18845708ac60f4225844a307a11cc239183d08ee11d8c1e821702cc040820d0215044e106850d0166044a08ac0810a1a083408a4111841a020428680b302210436059850d01020834086410f81661434040810e992b02cc040850d192915462a88c28819f020428680ce8203307c0808c1681f3307c07c8c188a9b153461440a38146305a04ac095182d15762ae8c28820b307c6148105182d30c660c8c311851025e04b8c16819b) (ReplayFast.packedGroup 6 0x188456389b5046a02c65168083015b02b400a80b08a9f1db4238c4930a9e2b142388ad10b3a1dac2cf8acb159a17dc2b585430c3615442c789b50cc613dc23a80e9007511c62a78ac508e2207c5668599159617dc2b586f90b2612460c78169185a05ca238c54f158a0854249895f18321d142a184bb0bb62b3467c85990bfa2b2c614856b157212442bf859308e211cc39d874702c6194c01383af0f1606542e5454f842a124c2a08c190a9e2b441b986870ef61d022a7c4930a922b3410a87670b36316456585fd1852121a2a2c90d0c7908563f68d85102a2b5440e8ad30efe124c2a78acd0bd2151456385cd0a962b1468989b506e6166456582130c1e23fc4a189410e8a17dc10a4745831e05341d74215936a2b341b98ac50b322b2c109856b158e17344af8215047a177c2bf87450e761d1c3cf84750b262acc00b816d1b0f0c2c1804215958e26d410f8169145a061404180330161084e10a8213145a295c0c7818302d136163f68d838d0635f61b9877c9aef1d3c55b47ed8926152c5628ad10a9e167c56646af808e1212249c4931afa2b243f686af15891fb63f68493158e14842928d769afb1fb42498ac70a2214546bbcacd047626d23f6c493158e18245668d410b5e1fb227fc5b90b7e04c2249c493159613fc568859d1ab5223e10e851990aa24fc44740d18bc21392066c0d1019a009a27fc4ff0a3217846bb8acd09262b2c2cc8d5a9aef08ec313881e8a3335dc28c83ae9aef13fc07384c7034608c4050808d10aa24fc4478609043914661b98493159613fc0338469158a1664566823b03120532249c4ff09262b2428c8acd0a2e356a1d7cad3075e28b228cc5d50bde187c11d44ff936a13fc2498ac90a32356a27fc9b509fe2b342978d5a9aa7178441644ff936a13fc56485190a3e2b14567806b0d0a12dc0d88675093d21464a58851035d13fe4da85d509fe2b3c2988d5a98431c8c37d48cf8076013227fc5f109fd1d36009801b014d1abe56386af159e149c2958acd136a308411d46af958e1a1435785f1159a14a44da8067096e140a357cac709262b2c3578acd0c0e1824294859b136a2b44118881d145a2b4c3a68747075f0ebc559474d86e61a143bd46af8ba613fe565861d0e99124e2fb88cf136a354c2498ac70a5614a404184c9159e2b3451685d90c3a1c02249c4691aee233c4da8d5301d617dc4af8ac50a5e14c42518525159a2b3c249849109fe2b1c2ea8cfb09ca208c69a86af15a2194c2b58d7d004e01ec2e5876b0e4135f62b5859302c535de46789b51aee2b142928473158d35de01a88cf136a121c2358477158e14ac5674d538076233c4da85f71aa62b1c055852500ea1304562850b090d354e6a98d5b88d22b126a9c5f7119e354c4da852f0a622b345678229046a295c0538075016e1b5c5524d53936a03b407780750c122b3430f85d50bb202b2467c5f7119e18245668d418ba6187a616ca57042228b2615c73f0ca5233e6168ac50946124c248823b12be2b3461585210b3e2b1c56884bb0bb611cc2388d411a9e033427280270d5e233a6a0c5db00ce325404b86c9004e233e32988cf0e7530b60348487047611dc615cacf159a14b42938ac508d22b1a286c6810a191f865628ac90fc22b2a37dc7210b951be62ee857f0e81096637c82590df530a62b5858e984f327c027835a984b047c01b804c98432b3c5638c190a26175c5648c1f8be2187a60ec8390021306e66e85668ddf004464188388ddb1bbc32386ec98332b3c5638ad30d321102442c7d7040e26820d8ccb10362161c56541b1836232c42f787e58ad6164a2f3c2290476295c05c89b4875f0ebc1ef41b183622b2c24ac587196106c65668ab91592179c658804b092a123c56285170b3e2b441b9856b030e06140c7814d145a2acc2e785930b5e16f427085fb15aa295c0c587e50c1e23fc4a1888503620ebc569881d0e82157c3e484d48fcb1f9460bc7750e822b4a55cc49309162b2c2cc8ac4919f051c44ac56f0afd21ee2cf8ad08fdb187c31385f10bde2b245658513159e1d3640d882315aa1d3456847e188f2125a3bcc16902ce2bbc55c875713422bf2396c5ef0b1d1a5e42888ce860730b41818c208cbf3614613439d983e225460e434d869a30a21a3cc25068e3082099c39d0e5a04cc6bb420d98421fb460e40b38fc208340598d408487090c61042fd984a307417e8c20863b1f841ce820d06390f863f083e10ef1138632f8c2682a3054409984e08887305c2218c2a8b831a5c1ce85c08afb0e7434b857c8f6b30741ce83e10f6a306a358cc2510f63072286c7e10a1a1ac206ac0d51831013660e8c19009a305a3ecc7d918511bde61686f7184119ae099839d0cd5095612a8c168aa704cc2a9470b8e1630a2686cd0d18350c266108309185935366be8c2696bb1f845ae4c239846360c60d4d2d9836308c6ad8c20985f309c6158d2d185d348e60c8c1b182e361c6134bc7984e348c60c40e3982e309c0718c1e8103020434b850d0fc22f1a091cc21183630b40918c2491131f842868888805700ac6104cfb8fc214346a640059836143400248cd983633ec60b447788ee2332672cce5182d339e6738c16909b213460d4d299a52306a687cd0f1835316e60d8c5b18411b1e60f86c7182d06966148c1f034a305a511cc1f1836)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc39385ca90f734d42bd848709122f1c63e82b50ed612ac38d868f0a06139c19f837f103a361c1b38c2d19221afc35d8b1110f60a926c3c76b02e605dc304861f0ef62d8a6c2c3070e6d360e6c4830706220e146494d7b934210ba6bbcd7b1249356e6c483910e4e0c121b3c68706ce1dea531c1e100ee082c15a8d5714c5101606280ed03820f7c1ee843506ea10126abc24b058a09bc1ad445988b220ca6aac1a70111342615a80c48843109421086e8832b065465cc6071957173c5fe4c9184960b141378354985b1b4c36b87010ed21f3c5a383670eed30a63d88457106530660e081890c450576142815d0d49305e2ed84e497f70b3c1624ad58be233ea568c37f11c12b3e15a8b3895970a2c0554ac78f761102360c11d0d810b9e38e830d05cd2b160218d56957701b46aa4ab997f61a9255bc02f027d2ace38e82e905da0c1c1868375088e0f62432c37505da1a34432494190362502516c0711921257e11f827a9297227445482ec928f0d940c34451808601bc02a8450928b139c29b80ed0a0d250e03a80aa92830a6413d492198c2328248ec5df0afd243607380eb03820952480c29b054209ea47fc377072625b247ec2b505012386346874491bf175430f487b8f0e0e52439c03d0c22009a40fc03718b520760f08043023a0dfc03982b505da032465c88a690370ca414f8248902b0a74151827a90270a9405746c180de1b023f6c71d061e1cd23f0c2a508811e7e2db857e8f03182409f85ab00bb0174436474580e60ad414447098af2172a37eccab05d51be6035837303111b6645388ad127e23ec4308873019219ee000813e8c2f1e341cd46118bfe035c0cc82068c1f244449f88e68bd7140c2e545e991d224d447985aa8bcf188c05445cf892215222e6c2b306ea0a2c14145ad8af6172a2cecca70859166e2e9857e8b3323ec4394597908200422c8c07b0b95155e0e080ac89db0a9436144998cba1aea248c5d30c390ebe0878c7c859322bc68485a68427329c64441cf88ce1614023847e832b0d9c343877681ab32c424c40b1832a2b2c0588acd01aa166c2cc860b15a22b140bd81b18d0e1df2058c0d501a6085456484930be6174c310823b046a179c05883270aaa2b120cac19501aa174c2ef85dd159a2b4c1d787f715a21dd43a341958ad6034c2fc80d5092606545668621047608d405885550b1e06c20cac16901a617e406a82150926182c0bd8597032a2b443be858f0cfa054a0cac0d501a6200436a8ace81ab034c4af80d5102620445668ad10b362b2c2ee856b032a05b40b181cf0afe1ec439e87491b0e2aca0e7c0d301aa204c566881115a2166c5658491032b034c06a8813159a2044568859b159615ac2fc859f158a124c2c884a881ab034c10a849304262b3440d861b0c2e30642ab89b50e8a135c07481a7145a07340e78191032e065407083d701ba03541b58049030d084e10984930c0a3374419421381a6205460c8d5b01a60854564821308f22b2c2fc8c28842712840d840d385922b3456a80d30fde167456740d381a62b141648acd10f613b406982c9159a085424983730426159c03386d90312061c0c781691859084e0698ac5042a2b2440e85e906e613b41648acd04261d144da8067031113b606982c9042a124c27682250ace33742cec2c9159a2b543f58d8315a1165e52b82151592124c55280bd0ab303f407044ed94ae034c1648ad509261564276840308022a9436c8cdd156e31641b3824b06b605b2276c55901a60b2410a84930db233742b38cf90abe041411884ed0bc228b40b981ad02921ec22acc2c9159a2b5424987ef0fd62b3c56887091af913b61648acd046228b42e7849301a608545648ad50bd6183c47e894711c2251436c87d10b5a13b4277c5950b72165a265c93d120618f20a4c56b0afd034e1648acd15aa034c3f787eb159e2b443428d7c81a711a4164849319ba316434380d3029208542498cdd059215940828a2d19f231641b98259035a1dec3d8425986e608463bd8c5e8293124c10a8cdd0592159411880d3842a124c66e82c90aca01a437682cf18b22b540a48a2d01a606440cb8a5715760ff41618373021606240dc41498592124c66e8c59159a2b541088a5706e6061c0b38169156e1d5c56540d3842a124c66e82c90aca01a437682cf18b21a1c2a7895f01a6295c1b9818919b60524124827b057e077416040d3842a124c66e82c90aca01a437682cf158e316467c8acf159a2b2456a80d30216132c48089211296096427782070b7216f42f287410df21f2431144ef842a2b242f5841d0fa21e0455d44cb8972173446f84ca859308545648ad50bd6124c2ce861b0c221e7c2aa85590ab62b1c60c8acf136a02c425c881f05922b44376867b0dfa24744a388e109de02e452b8191040e10846bb479f8926167430886d9185206c206ac127042a124c4af855709ae11cc4da80e901aa327c03d80dc816326d40588ac68b3b124c2ce8acf0ab21c243cf876d15a11e7e36c85ef0efe1d042e987470c4208d41d7477f86e61dda0d8c21503621b7e33a83988db32b1410a8ac90bd32b2c3f084790ce9167656a87e315a61fa4568874115aa1fa43ba8ad08a9f18fc32086e688e31b7c36c8652842b11c410a8acf0a9e2b442ce8acd0ff6305a2cec4710926150c2a885f10ba6) (ReplayFast.packedGroup 6 0x43625684870916122428183130d1e0be44ea8359178e04340f383390cba0c2427384a1042e0d2c1a984ab0af20624017806f01d6046c38f865d0d1e0d5420286bd09322404263830b12a20ba2202c0eb0e02325439f43558f5a1eec3b686070c3a1df439f81ad0462294a10bc4870916122428183130d1e0be44ea8359178e03ac037810d03ce0ce432e830909ce22bc329821706ca0d5412f810f080a1ee426e84990da61c043b687cf0efa286a202c02f02361c7c32e868f0942101439f87010932131c4a88c6e8e7f1db4303861d0efa2832202c7ad0f761cfc303861d0616274210bc26504ee0d520f3c65d02e215e437d410d89121a3c17c865d061212842738487178e27541ac81e702ce04320f3c1d7005e01bc075811b0d1e07b46ca8609034e131c10b8891112624d448d886f11d6216409c853d010e0c2c379828b158d043603582f90d1e122432e8309067e121c5e3835901d627541898503021a079c32e868f043e0894114899f12aa275c0d686530c0e1eec610870109ba12621acc2f90d1e122432e830913aa046c38f8487178e12841ac80430686161c0ad888110f2232c49f88f9114e0ba4176830706160dd43dd82a507ba32840e0876d1a8d0d660358359080a0d4c1a582f90d1e122432e8503095631f440a86c30f5a1d0439e876d0c0e173c4ca865289c71eec24c440586b20ce417c868f0912197418489d502361c7c1898503090e2f1c2458d8f06ca0d54120865300761c8439180270af21e7a1acc9d505f21a3c244865d06120c4c2818487178e122c27384050eae05c409386fb0b6a0d6427186d30dae0a9417084328eaf07b40fb86090cba1a3c2ba85790b96187c61087db0ca626644be875713191b6613b8188880b1974184811b0e3e0cfc6c7817103ae01cc15a837f05da229c36c893f060e0c2c43088c30f760a942024951914e22ac49f891b11ce216429c808b0de60a2c35e48af81d6090415a8c9106aa22bc4a84d9580de03ac0eb81ed034e02244298855127a24fc42f88e7018a14e429b82b30de618341aec9a10dd10436075810d034e081c0c8899e86af0d5c130835c8df70094093812b0df6194a271c65d0f72138c3614d8f8cba0c24012812702560dfc32982ed0e4222ac2e5891b0f72138c44f86c3051633c603988fc96931eec3a549d585f2317a41bcc210ca515b63dd86bc86b31ee4271849886670c1c1ea41c78372071c2e542f98d1e121c2448bc70916139c25684ab1a6a0be41ac83331b12194c394856d106e05441a74837805e01bc075876b09421e0402181190b0e169c47788f1127a24fc43b885f10da287c0ab80c3027e075c1598311070a111c214478181d6312409481ed1b0604340c486f906d6274a2b6c76b1a6a1a3c63e857f0ba6177436186bb054a1c0430387750f323032199c76b1a6a1a3c250811b061e0ccc01787810ada0ce441b8d748adb1dac2b689758686161c4dc8b5e8adb07b40b880250256194c39585b50afd0cce187876b1a6a1a3c63e8b4906ce27542b68653047e25d41b0833296930c3c3b58cf10686161c5af8b4906d61dea678c30f0ed61a3c4dc89d50ade15b40b8865303da25d4538c36b03112756187876b0afe16d42ee872b0d86194c15282a3066a25d24dcc3730ef50d6617c876b1a6a12ac256868f0626140c2438489178e122c01e83591b12316c32987270e52256c07589b9069e0d9c2c38a09192a32f423486be937300f462d895b01d61dac671887b0b0e26e45048cbd05222bba4dcc0eb0ef609bc134810f054e0a444dc495b8af61e7e03b85ca86b30be43b584ab095a0c4c281848709122f1c245879f01d625e41b3895b0b0e2824087825f04de0d624adc03d023e05cc0758609021a256c506861f0b6e366a4bcc0eb0ed621ec1a1858716be27543bd88af84de043a43dc0eb0ed6047c0b881ed02ee1824086877b141228344ec87570c4a268450d479f85f21dac69a84ab095a1a3c18985030912122c2438c7d0af615dc3cf8367115e161c4c7819510f6194a457cc7d007a34d434783530696205435f870304f608fc40d824919b633c23cfc76b0d1e1e7c1a1858712f22d7c329877510f71cac3c28d948f3f1dac08f81711b0e07b40fb81770c12187c2e5877b17fa1f6c3ab8c0e85f31dac69a84ab095a1a3c1898503090e12245e3848b09ce21ec6c788af1b12194c393872914e20be46c4879f08de366e03f802694e303ac6cd81e1068a04642c3845114e208944ea4d9b8ed622bc075868f025205c46cc81e7045205ec11285cb0ef628342ed85dd0c0e36526ccc0eb021a1be40d382070322268a6c7c87b0ed612b4281848709122f1c245803d1b1e36246bf8c5b1b2e0d9c6cd817303c2161c6cc8a949b3703ac0ee810d10e626ba6cbcd9703c20d142c38a711b3306641054d9782e218440b94d8f890e12245e3887b00de03ac3b584ab095a140c24584e7067e22c461683671b1e05ca6cac7010d75363e07581dd021a059c4d748b1867e047402181e10b0e0304458815e985b047c0b88d8702e616dc103487b8ed634d4347848709122f1c63e887b115e362432987290afe177435d86c30da61c0415287cf0eea1e6460a48af867e0dfc6ba88ab115e246c465889f125a1d1431587ec90f734d434783130a06122424585770af621ec6c4881f0ca6)) (q (ReplayFast.packedGroup 6 0x113c075806f005e04840f684c90d1a0a54045885310aa24f449f889911ce28b4142802d10ca111c1598d7a889f121c2458489021a036400681f7095a116433184ab0626140c01d8579082217a4308873f01ce15d423486c10c9e08fc011844f0d6202ac0da82b905ae172c3ed86e8889f121c2458489021a036400681f7095a1164281803b062617a4255823f0d62113c15c80230c9e1cfc073839d0d8e173c1ae473f807615e433184110c220d2c2ba84690d82193c11f80230d62040c05582cb05ae1cfc1ae46c1804e194c03b84048c2319446108077004d17a61a5818888b30e9c5e3442180de02220fbc00d01b204341898503090e12245e3848b095a07da20ec02f052a022a20dc7670eda2684653882c824300bc26481a70242022420cc8e7082b24fc42a43a782360e0a0fbc663023615e41c1841102e207b40fb81890df21824076861f184209bc1b5874b074e044c4e8876d06161ec2208c12702561bec202c6930b950e9e076860903121be4137811314190e0e38f833f07030dfc4a588e083c707b44d08ca7035e10b415983750d1a3442006c0d9021a121c2448bc709421c6c32b876b03c6003402185870232169c47788f1127a24fc43b892502b6055c50f87350e5e0ce41a281d706221e5c1c2844704272684216400d890e04343b58489178e00341b384ad04261324075846913fa32f414a8ae4842712842438489021a03643b5800d06ce12ac256848b0cae078c1a8834f069204a46c48bc70076009c3468073056a062423684690706084c30282350b5602b4477828b127a22641424213856a0e0410985290a4e272c36b8a1287070d3c15a83511b12040c04a820d058a0924557829306350e0615a8bdf1656181c37286d7058a0b3462c4213856a2cec36b82c5180e0b2c698400d8942121c24580d9021a195c0f181290ed6140c2448bc702e201ac00684c901d61e042558d99044a05ec3bd846913f9003624384a109160364086865703c604a40b881d71b121dac38d8489178e139c255803b004e1a34039821303da08940bd821f04520ad43bd838108d202b414582851136227449f893510c223c44838abb0b4e00343ac863c870327645b184690a522d5a109c06b01da184437c81891b0609bc1b5811313a5078e3b5871b02360c3c3f68923124a24f449f88a511e20bac6ba837506720d0c19f89cd03da077c2d58607194d077e21486e508590486304894481b3317c08683130a06121c2448bc709421dac25680d9099203ac090833906ce06540b98587082a2f6c50484e50baa325408785e108b1048624584e7090e12245e3810d0ed600f40908c5b1afe036403780eb099212ac25685031b2e338c43d8d430086161c49e885f0186030415981d703b206bc3038775195506be4d082128243043406c84c90942139c2438489178e1dac25584ad0626140c245812106720d9c0ca81af0b0e0d5c20a8bdb1342329c27285d51aa506be2438489178e140c3b580d9021a1324273848b095a12ac090836702e6065607586090222283446f89fc824301bc0758979067e22c461640d98942121c2448bc7021a1dac25683130a06122c06c8d89103e065419c8367035e161c5318415128e329c0de8ba1149e048468d839f074e2dfc1778b5282431c9c09041af890e122c2448bc70a060c4c086876b01b2207c6bf819506ce36241a7835102e60ad4076887303ba299c5fd89ae832b1a340368d7f1b121dac32b871b1b2e338c6ad879d0526048418283750e5e0a1c092ccd512450486394895a81b31284273848709122f1c086871b0ed600f42568503091601cc202833906ce10440218587023a0d5c4c88415134206540108121024a251c42681bd194e293c5d080d916fe0bb420c8417114e22ac54a8b350dd224fc48d80b70de6239c420889f19ce00440578d3d189903661bd8381035e1a5c06c41958942121c2458489021a2f1c38d876b095a10141b384110b0e0d5c2818339082a2684602898f023a010c01e8313004e251c0de8a4f032a2a540f181df19ee0e0c1bd88510fa110563b586f50c0e1e5c5ae8c030827175c30e4195837a047419c81d70832057c5bf88790aee0dec49f819512b6229c3d28ab288232f1c3b5803d023e10540b98bc709ce140c30480ed0826104420d85e90a7a1bcc37a842088272f1c0768609023e139c28185e90a7a1bcc37a89a1083a233469486e9082610864158c590bae187a20ec1f71a52108220ac68d056a0dfc648896712d2238459a8b11004e227403b89350c2e241c5a38755187110162508487091204343b584ab095a122c4ba84e7178e1dac01e8503023e05cc0bb81710c1203b43bd81d7080a07dc36087570a7a1bcc37a8d29110a1ba415f82b9083a105412b811304f627844f6818f1106268c1cf881a8eaf01cc346876b11ca23a449e893510be240c47980c10b5200343ac8c388d8305dc3bd81730c12047c0b8803d0ed6361c4bf89d916c6137c01386250bae2d5c04a8b670d421de2202c33f18590d663928d890d1a1d141ba8379063e20ba1aac20b025a066c18242f981da076402a42039b121c9462341b9837a06e410140c781da031a10bc0ed03b203020f3c6d719f104362438489178e1a3c17c865d0612275408d8359005e043402183430b0e056c43e84ad12362104360815112f5) (ReplayFast.packedGroup 6 0x1f344d0833f0ec9229e38f8cf9105200c43b3833f0ec1209e3b685a10eb6182c3f987cf0fde111c5cf41e388d21284032800d18ba236448d887d11aa24fc48288a71136234c49e88ef0b0619b44cf804508ce317c08d88cd131a345c0e08caf0f62115c4d784c10a161a3456885f1104e078c1ce8095193926be3d8803b133e019400680a900d211dc25b8ad10d0e268441549a3823a0d0c66340d98e0203624cfc68f001a0194022846709ce1284336871f0902235449f8839114e267c4738c5e933f198c63e8c5f0dde13b63dd84ec91cf046c473498d852601cc3468d6681b31a3c06c41c78b9601dc0e3489f914e22ac49f891b11aa227c2408631050d25ee342871689c71a3c27148778f9a1fc425e4875887a0ee240dc0e9010d1bbe08d844e8b23194c01386930b211b663c387c688fb17843e34065801a119c27384a10cda1b646c4872500ca1bbc18f881b025220bc1ba868d0b0611f446a893f1136233c196c2950659206e36c87251b121bbc18f800d0cda139c25080470902236448d887d18be332419c8345070a0bfa377c065001a19b427d846709ce128414986ef0992160c23e88d3127a214c62f802f035a01c404747798f9e1d72377c6d91b1200ec377812900991bbe36c87251b12198c238800d0cda13ec284850109ce128402385890902236448d887d18be33241a2804700ea317c66483390af20b0c1298875096e1de434981d488071e6c06bc6f50d51019636c868f00ca1eec23488510d9e1262032c65d0d1e1b643928d89001a19b427d85090a02119c27384a118be21dc0d6885108e219fc36786e30dde206c0948c9f12f6160c25b847d04e209ac03288d5004e15e449f806d01ae0a441bc82a703a6226c1408a1d080628d24bdcc9f0252362403d81f5004e036c235803f125f1afc16a82a690371284273800d0cda317c43b81ad005e011c08c8481194a234a377c1ad005e19743928d89103601c426384990d7e1e9c3dc802b0dde0d3c0fd830119120c8c16982a68ddf119c02381190dde120240dc46700e20a440478853127a234c240847d0082011c2c0881a90ef1a3c36c84fb0a1200344288c7d0d9e12642ba87ad0e82160c2c7876d197121d6030806901b5094e08c82528db3003433684fb09ce128438f86d918be046c0178875052a21dc497833f12cf1a34038837f1a3124be4b384c90e3e19b423381fb0586160c23e88d311aa24f449f88e5114e00b44d08031085e32241ba8c6890eb317c08d871f001a19b423384e7094224bc43a84a109ce003436c8c5f12f611a44c649998ca2009a4c8c3890f2126363dd868f0cc613ec2848501001a126434286cf096e01a42bc8837128921d625084e7001a1b6462f802f02360c2c0d6866d08ce05042c1887519c211f24bfc07106f60a44043897505d525ee017811b12cf19b42338966906f008c03d883692f300bc08d830b035a01c41bd829105d6023c4bac8ab10b3246c42c496981de02324b3c0470902254646a893f1072321236cc71f001a19b423384e70942317c08d86d9125f0cfc1bf82ed114e24fc46a858308f91b6625084e7001a317c497807509f6251403486d91a9d252e120867704a121de346811b06160a4c1bd82eb114e22ac49f891b11aa227c43b46d98db212da4a3c0471991240e49e89031a0d251664f81fb0586036a497c11b0cda0d0c0238589149a1202488c87d02b5241e0f08cc291ef07640ac48eb8f621d2a473c06f18ed23361a18cc891831c7c2c483430ec922c66c48301060a0c1c1ba83b6915f353c05448a591b2246c43e88d3127a21ac6c480470232332409c8339060e0c0244ccc9f1035224e49f89108243048431e4891860e21c409f488588ce1c7c2c182eb08fa320c4534883926e1d6a27ec4670b06209c27e847c8bcf01d401b85e6910300dc51141c7806e071c054487b83d608f243bc48100120a1a439c68710bf01ac25b45e9805e17a242dc7cd1059003600684a890ab0dcc0c248518cc60c22426c15108592106167810e903707ec624479f8ed6161c3c0c93911f623dc2d347798e4a36240158575060a0e3c2e547599b1200ec2bc802b004d1d5e49e892e8eab09dc0c2473f87562d42228c1d908a11b7630485a88d23111c0db838707b117a618581ad0271173e49e88c0837701d40fc81bb070e0682245c447085d122608d8487805e31aa227c30b028510763b68607180d0d5634885ca83ef329c62c4121926a241a086c8a9118903663d68498801b1224245848709ce12845e385030626043406c800d03ee010c2c38119083a1c9433183090dba01cc22784c901d600bc14a81210116214c42a893d127e21dc473815b02ae00b40eb833906aa06ba227c66306121a4c3928d890af200ac2ba845886ab36240f08355068a0ad452e441d81b207dc08c8587090e12245e38043001a0c4c281871f0686056c2568879127e229c17682e906ea0c1c18581510cc6161c0c2818106de0dcc5af876d0f621d2c1ec87210e4615e40db85ca83ef003406c810d0626140c2438489178e122c0fb8d890e4a04a4256866306121a4c039844f069e0d6445088fb10b615d422c84c901d6107222cc663007615e4360444f82521c946c48305060205c40cd8319063e06241cb81ec83ef0364086848709122f1c27384a10e3e046c0fb833908b2))) (q (q (ReplayFast.packedGroup 6 0x136c2b14aaf91e6218a54ec68f0e0226843734a9592122312531c07501b91f2e3e5848494bb0b0c07048db89061f2e46d892a8f871f2c2da87c2949b01cc05f49a98586260e4d08c868d131a3c37f86e70d121f343b3875a883f107c020881f00ea011436f49419ade3394320847481ab16042c380d488a7260c0ac441f935224d462f8037083e114c26b84750af615dc3208675073232c424b876b0b2616f427085ef0bf61c2c2b087750f2e1f0408281d91539247e30e8c0c88a719d41cc8cb100ae012c24b8581126a317c01b8d890ed615dc2c984e10bde247c23a84c7149a188c68a8a5d0f261e5c229818708ae33e41ef87071281114e2298373105929763b5871b0cae1cbc494892b122a34bc34685a50b4e14b43514a4d8e36195c3ce872f12522454492c68d1a91247e6bf86410c86196c33386f1127e095c18b83011aae0d1a20fc9a9083e00dc26b84750cb6190c320863f0aee15ec48f893518be35fc2c1876b0cda24945268d1511a605dc0b9830103ba1dec0b38a94949b1dac38d86410c7e195c3ce872f12461d5c6a287cd0de21b9c15986f3149924963b5858f0b7a17bc2fc85610e1604143ba87970f82182c606441f935224d462f84e90946195c38d866d0d1a107a48fc93518be00dc52e84d708ea190c2c286571afe1c6c3b5866d124a24dc4988d73116e1cd439783070f3a247a492c76b0e36190c6bf87610672249252ec585094613a45dd85770b292936039868d05260572511c70505761baa4d4c8d908ce35fc6c488cf00ea24d462f80370b0a19b449e8483094630c426b818f015124f638d8657127924fe37882d10dcd24f62a488d4926b31f422141438e3a0c340a1493381de3552493c66d189524960a68300923f226c417454180de03a42a0491b81d2081c0ee89a88a971c74186854a920f04741a182e8914b01142c289268f731c746af47af8b0a19b41a18cb48d8b046436247a7999a32ec140454b8f321cc2240c8ab1ae6263220fc467083e12022a4c68d19f915060ee80c083c701142c4890680cb1afc35d828b0f260eda016c427001a019402281e30e4a362425084e70cda120446a88dd195a10c4016854d09f213cc2a0854b0a92198c62f84710f4e1ebc18f889b105e0bfc0948339128d1ebe62f802f11aa225c656886d082a01bc3928297035a021c07487b9114a242c3d78cf906b2329a3d7c1ad0e4a1e4c3d788b1105210d462c839d0e86090c0e9490b8f36242c45847b998be275409447a7805e235444b87250d1e036427186bf0d7606b414587930f721e9c01588b1114a242e4148439069d00b627384a1001a0194022866d0902052c47288d5082a109c0f187251b1203ac33184711216132462f802d0a7214dc04886f30c0a18243d8845719f1242e27384a1001a0194022866d09022374268842700de03ac06182b30cc6078c3928d8908e21a3c0ea885e8afb021c2be808890530ed41dc87a186ea0c1c417457d8516131c35f4427801a019402281e30e4a362425084e70b0611fc0a588ef0cc600ec2bc8471084e153426b84f909e6152c2a485750b1e2f4c392857d10521d243d0802b0b9620bc0cb819f015115f63b685a118021fbc602442788d2078c27384a1001a0194022858308fe052c47788d5195a109c68b8caf0afa0c7c3d881c111f7115c1ec889b86ea23841c2457d894200342c184e700ca011423f814b11de00ec3318caf03c6345c3928d8908e2235465684270afa142c2f888fb1136040423b84b718b219fc653885106f21a2c3a248fb89422f4a44dc03b084e019400681e30e4a139c25080450b0611fc331814b11de345c2be850b0be232bc46a8cad113619fc42f489b8cc61c946c4847110a21b2444d81f68afb362434a80790ca619fc25b81010afa02aa465c1e1133d232646588c8917f232c45f401191f6004246dc8fb11b518f648d863c8b2f246c2cb483d926a20f2479c93511e521be49a886e921324d449948d1927e307245bc93f1249225e49f88b690db24fc4364835927a20d2445c8d11115097648f825c8c7b242431e4845921618f212ec89704b900464228010907b20f40084835906a004250eccb114131274006849e928300dc4a0486590ca0e124b3c29512cd20de03e883689fb19b427e445181d211424f0c11b1ab9256e03c895a93ab046409d420f8946083a129c25303f50d6656883588167180405949d38f3a347a4d1c047134513b632e84ec918319b446049d1861e360a47fc8ff1b112436076890c85fb04a417e49af9ad234020d2c03b03491abe23386ae933f011c621448588ce1212241c467090524160228cb288ff119c23f43059b120c12473cd8919250bfe6c482fe8603362418048d9806e348a23bc47700190c0e1bf830291a7362468d48cd842a2b22124c23f049109461208250905f362441748a78cea2f1a44dc2b50d1a01cc1ac8285002e008456548398f1a1f7a413c2930805109e250800d09ce0194022866d0902234c49e88ef104e150421380d8904f1a3c0f1800d00ca011427384a110a231f433480d90902160c46c8caf123623d20f1c00d00ca011423384e70942078c62f88e7107224fc46a858308fd078e4cf800d00ca078c2a4854b09f215d4250866d0e3e160c690858f11a6235446c893d127e246c477889b126e263441387b1114e) (ReplayFast.packedGroup 6 0x16041a1876b02b621e467988b7120e0bb4397830706ea274a2ddc04b1269153e60b8474809702344a4825d0cea0e646588c570082311c33a83991962012c009849718ae03ac26482950af615dc2c985bb0fba139423a86410cce153c49f82ab192a26da4c6ccfd1969252612e808d0cea125c2b58cf6834307a40d0425d811a0eec68c825d0fa319d462b8399131a32c444e811d1152050a3d7c4d708e91ade0828d4303b2218c1d2815684bb1adc3118d19006e02341dd871d0cea315c24b839900e6006c0208cb1023a0e041a184d71a7a09721c0c11d067a0e023cac1250e691ade68c829500e202341dd867518ae125c1cc80411962311c08e834304bb16042bb85930fba35241d2815a811b0eec38e8467011a195c3468d2b0cda240c2a48545121e2354498880904ba0d0433689050f5e01d4275cc9f03f6129e16180e4894b162435743418d1a195c038829509921aac35382850f2e1bcc159833b93421bb212ec08d0d1a119c1dd871d0cae19b42a288090c7a22ac6958d5304ba0c344c68907051d09766a983bb0e3a023432b84670cda1524498868d024234ac06a876b1992351419d834104b90a3e6188075051b327c0fd80dc84bb1f3432b84670a9223544818923121e1a3435b804500e6120c2428d49094a129c275828d051e1cbc12e87950f2e25243e846b78c4600dc32b82c31a62351c5b384c705161ada6a9c08d0d1a119c1dd871d0cae19b42a48931024234ac038829501aa35143e68d498d1a195c44e8913050a0acc5b386ed0f2e1bcc3524d47986235626a1c0e7020a076405f4d2b811a195c23383bb0e3a19b419f85491a55221e08e8047067a31c42c288869a7b0a2c0574d319862179a396c6050b451ade3cb86aa811b24d433683bb0e5a1c7401e80d50ed61adc04681729a5724c46644d2383ba02fa68cc03d18591cb639689348f031e0465a49f39156322c241481d867a2072396c03d1a6a30b406a85771a321cb46308ca113520a2c4f947118e221dea396c4a30ed61dd43038bcb0e5a2f3a68cc03d185a128c3b580d50cda01c41dd833f06fe2b5c3a847798ed21de23d0c8dd09a2030a1ddc3bb18bd138632b8475098e364c355441f99aa243c49243bb8e36346420f82950d1a01c432b83bb1afe19d462b8399008232c4623876b09c2132469188d30f3a1e844924d238cea0e646588013092e190c39485930b5e16ec272847489c31dac20f8d19077619d41cc8cb118ae010462380130e360a5434680710cae35fc69184e111a61e743d089251a53131c23a44e18cea0e6465884970d1a195c32687290b26138438586e70de21e5c37982b302b9348e3b5841f1a320eec33a83991962315c0208c47092e1c6c14a868d00e2195c6bf864311a61e743d089250d4a131c379855f0aee347e2f785928f43243c4898cd510d20a1c3d08730988f0a5434680710cae0ad40f0828511423354433890f017e039c07580e915921e5c35286ab0de6311a68ccd1918bd346e32e86750d1e0c2268cc3bb007a15dc6168cf7083d34460458d0799ae0a12680c34f060933de3b586750d1e315c24b839901d6015c658859309c217bc67b86f1153a033c3ba8607141932763b5871b105e0c1418383390e6a327465a4cfd901224ea67bc68f0de224fc1624c6983b203a405f43bb8776317a56bccd50eae1d843af86370f9a1f3c634828887772b5c68a8467083e35fc1dd866d01aa339e38d86570d1a15240908931113a32d45ea8ce18672239a66cc6570ede1e5c3974cc981aa32d25eac37500e2358a5ddc843017d0eee01e8c2d094615dc06a8ad7177632ec1dd876b0eea1f3c5e58bd5099f17e42c743bb807a30b456b8d3509460354347857708ea133c26e866d077619243938ad718c234d401e8c2d094603545dd857708ea133c26e841f0e023284373828b0fae27cc2e58c9f00f6316a1ddcc610ed634546bf8301105e34b419c8cb5127234bc2d0870119421f5c30283bb19f12eee3368c23008e2eea65dc34f19c532e60ed843b081932ce3d686f68e731dbc39c47c98bba1f22655c1d1144132960f080be95af2b5c62f4c938b7a16fc1cb4c4384860742517c437145e2914169845a979301c43468cd9011d2b5e6498ca502e527ce3b584a309d227cc5e0827504f21dea4f9c0eb094613a44f98cbd15ad2eee2418ad9991a32d235bc047007a1dac06a871b0cda119c1488c431a6a30b423a84a30aee120c2ca814b17762b6447786b70b42146c5e44ca5808e035401e876b0e3619b42338c43185a128c2228482993b22dc4984c938e3619b420f80d50ed600f40464c87917e24b2642c85d125902360d584670522310c69a8c2d08ea182425180ef098e16840468c8390ba23e263bc06f06f20a4415a808719ae0a0245ecd37117931a61598c8698b3319c2b34c4d90121512624c0e7188f131c2b14c438cae1e7461cc9031a5530b669a84d508e92dfe1a281db16fe32d260ec6570a912d4633684a316a2083a60dc0e7010d2fee6bf86490ce219dc18b830097a7121445980c0973f10540434b7f92721d4c0ac4b67934233743764b5d8f3a1cba5a9c33919692d46477814b090503562c180d4841316bc2c94201841216fc10044c580f2131218bc317064209ea59ac68f0dd52b2e2e4820a9593186c60d4abb85861bb2559cc310cf2)) (q (ReplayFast.packedGroup 6 0x34c2447c93516a2315a195c93501de012c0d38db3111e0caa6d9c0351b422114167811496a3012c0d3802f01aa2d44107800b1b6623c26eac9351b6b36d44514dd3806a062237ec11b0e3a0c3c1bf86fd0281374669b8c1a99af335c0474dcd9b5a21c23d7c03b0f5d371e19c833f0519371626384c9007611d26cbc1d701c934c608d871f067e04ec3b2875710d5341e14a8d1098f31dac6cb428d82520c7c18041bb8376370c0dd807518f20a3463c81bb00ea012c1618daa98f306ec03a84eb0376012c07881808ab30c1c4f0448989b6319c22043419a0e023a15bcdad10e227520ddc04b005e06ec0188dcd193e07ec6e882950d1a0adc6e38341097e00544228da118660acc0738dc4868307ec32a86430cc6373c38e866d08ce1a3414a807109960484487889d0682156414242b79b9a3744346829500e207ec025802f034e31e415b866d056e119c02581a71b9a3744346829500e207ec01781bb00621224043808f01ce131c0708475056619543218663050a373c38e8c4c89131a3414a807110a6215c66a886f050a0acc2448c9a856f37346e8868d03f6012c69886491b9e046c15b4dd1837626a207cc03f01f603e40bd827a9b9f0e146804dcd809600bc0dd811918ae0b0c4d48467008e2d9c2648dc91b97039c0778d869b9301c414a883510a6022a6e3c1ef009600bc0dd80311a62014431f8295097e21146d082b301ce03f46e2c4c91a2112fe14a8071009600bc23a85db098e12fc07080dd056601f414284e51142186c69b823d0346023a25fc4c7052a039c07e8d1109ca0acc25f80e498b3186c07e8c589b7321640434d1180e234426d8c385070e04c269cc02f1b760222323c02f1b5d0ade038863f0096069c01782b7052a191c63ccda1108a039c1598d07010d191e0178475098e04ec6d8808e856f01c40dd804b18c231e401a8da10c8e211415b81148c8f191c31f8c6709aa1aea63cc1a7005e30b46dd832a843b21bc09d41bb843a06ec63c8c9f1a71156615985589a73012c0f78d99005e01c414a82c31b0e211407280e701fa01f42648db91a72022a63cc1bb18f2370e6a78d8698f306ec0f78c5700960b0c07080fd01ce111c62a8c78908b004c00a80e48377211403a81bb09d536ae06f8049030129761c283048377315c023821d108a1a340258c550b1206ec129887d0586297403a80df002624546d584d71286158c23a828b0de6195433187970d4936ae0238daa94bb011c2c48c551b5630c20ddc845037629726e0c3851b7f0c7c4a0c725105d06ee62b858918aa011c025811900ea087461880f505860394009801d037625046e0847509be36ac43e89a302b60e1419c8dbe9b57322c6d54dc18c7e190432d87170dd536fe2198d5b060a1f7439485ca9b7b039c52e4dbb827636c64378856908b012c0d3802f043a315c2338c55058636c40fd868d052a01c407080e7010e214c42b8d3719aa21bc14383750912340438c87250cae21126dcc2950d1a132437a86a71b6f19542a74db18586012c62b80470b1236c407082531b6b36b443e4db198ae012c6d8821c9b6721b409d4db188ce00bc0d38119008e039c6d7c2951b4701c441a8853010d3686009801501b90cae0178d271265087662b804b18aa0b0c10e844703de361c0738d4f01fa03ec07c8c79193e039400a85830656326e1c2834f08510cae38f804b0236111c19587cd19361db43ad4c9b927234bc3b686070b490cae38f868f0de210bc644863f0cee19c41ba8339069609ec48082ed049233cc1958931193531e6038802f08ce046402385891b5a20f446888ab126e215c46a86af0906143c044808b03460a2c0468385085e0f543e68da9063d023638f8343011908761618c550096087464f81fb01ca0384036801500ea039c01781a71b5e215c4378c790b02368444c4c798096069c6d788530eae368c1c2834f1a0210cc38c87250f9a31e26d1c04b034e36bc42b886f1b4536be025802f0112349e69a8d28843b315c02580470b1208741298daf10f908760258c5718aa0b0c69383850b12011c08c80e101ce08743e68daf10fa24dc0ad8da906720c7c39282fe9b5f24d46d6c02f00e2367a10ec04b008e0464376842f086619e421a83390c1a056c6a8888d043a069c49a4d278b12011c69389a30f9a21f43768c8b0cf236ae25184829b531da438d875a9b4f13542b14da5986600546164d279182349c4d14da3805e368608d813a9b3f119c08c80470b2d36761c28d9b863e0bfa6cbcd971a8934060948d009b3301d46a780dc9b2f24e46cacd2f0b49363e3c3847c9b0f07bc52e4d838bae1f1a22fc45f04de11826b8c68f0e021b9a6b3ccb10dbd27ce1a189f29ac7192c0264d5f890a3576646875a991f323c24249f38e3e0474023858913e60bb26acc1ef01c1354e38f8d529aab17cc310481b80de06ac40d4d538eca351e49b8931191633cc6a3404b8096317a6a4c43b02e5351e1768d438016120a69ec03107b1091630582449a6301441cc4d2b90b20222691c5e10f8133de38e8cd8988f01bc0748d229777011425184e908fd0da61b4845c819303246b8840a9293011c3e8c585090516ee679893119690eee0bb827a86672eec43e408d85da0ba41ba83328097012c1dd808d0b761f44311871d0cea0e646588c570702195c08e8041092e) (q (ReplayFast.packedGroup 6 0x21d404383070616214c42c87250252160c45d882906021e4c19c874b0ece2b5a517c02f039a03bc43a830706161c9409483010692128c5174d6b88ce01c46d28d6a9b6b315c01a804b126a06b415bc02f056d035662b8035009626a41618db5193e07ec07280e100da01d4073802f035a0a44043885711e603526dec3750e4a340206ac0d5094632ba6dacc57008e012c08c8467006a24d401781ad0522372c6d14d6b90a6023a33ec1290e4a1bdc180867d0419203e2ba870888f704a4180432b90de2752048c03508f61e74195804b0622024407e82931b0e0de4564843918e6225c4a78d6b09ae158c2b086f30c0a1dbc4074d6b806a0cac04880fd1b0e0de423d829300960c445648c73116a3354497409180960cac0488d4f148a00d423d879d0cae370c01d837905260c446da83b7034601d405484c702322494487891319aa21bc6b5813e9b6b00d423d86570f3a012c18888b910d234926d9c3b707ca0ee2048c47b0cae00d43ce832b009600bc0d684c9052e024448bc3791791024626481ef012234dc48b8924812336f40484d3b909224b2447c88f113922f608c813e88f724d40388035052211ec1bc8c57009606b4017832b062222f40f58d3b10d621c466a88590502023c15988451a4d34ee0258035062224d4654c1ad027922f601781191b65191e01788b9117621bc42c8141001e021a23dc32b009600d41888935005e06b414880711352361c38d87690f32039c043885710d21cca195c035065610dc323804b03520c4423d879d05260ee445a8cd5196e22f4497c2930a8b0de4038854488f711ec01a89351a6a1354616803f0d1e19e44978562911f21bc09e447b806a0cac21b8647009606a4188888f0f3a0a4c1dc88b5117632dc42c847b117b202c08d814290eb0de40388291010e22f41d8432b8c8e07ec64f8035009606a418882c301ca0384422806d00ea039c0178291010e216445d832b16ce21d4616432b8c8e07ec16180e101ce327c0728075006a0cac34684c91a750cae32381fb193e0b0c072806d006a26a4306843d065521d63ce88748c8f315c0238467009600d40d483111b6a1e7432b82930c8e10dc1dc8ca91171191e01a8293009604640d4868d0586374c35286ab0de60cec263856301ce191c6184dd3809606a46e9433b8de61bd419d4dd3922632a64378ca89b6b012c01a81a9023224d40178db39b5a21c409c4465876e1194175494b89be0522160c27b009f0b04027894a9b4b046402388349b1b0d146e34d318e361e5c3b48c389a17240c4914cc98b861f7a5a8c7570ebd2cde59b8d8c90f7075c0ed8c9f01b90c9e30d887a843b212409d41bb86fe1a2201ac1bb0096315c10e8327006a01d40e0880b034a1dce2518772922318a4353477398aa0d144a4873993ba251a25fc6570f2e181c3b786ab0b4234bc48b4035864e2d4418f872518ae06ec0258739122204a46e38583105e2f5444e890906fa0c9c5a8831f0e4a012c0dd8c57122204a4180821d03d6327c39c868d0cc6115c3d884bf0dee1dc401a437d8f9e0df239cc32716a20c7c331821d18ae06ec025868f0f76214437b86770ce224446be89210ee605e448043f38cae1e5c39c4155808e36b441e887d113a0a1c14283f907e605525a8c07118ae119c0dd804b18aa1c6c488858316a20a5434686571a060f440908931113a0a141fd83f30ec92d4610e81eb064e327c62a8c5703762d446d24035806a00fc42282bb04192d4669a868f0b06012c2518b5118c21c0449086bb05420a6c26e81291b1215fc0a4872902e2194c0bc867104192d463e78caf1a8a291e3ab88ee922304640238dad068a16244884327843a315c0dd804b064e01d40e081a509462914023833d128e161443e8879191633cc241863318e1291664f81eb1b3125d66d6887d128d0c9e19381bb06fe012c08d821d18aa1c7c19f868919e624c44b387bb01aa1d843b287670eda1f3422b86fd8e0220aa2a2c68d050d0c9e02581bb0e3a0dfc08d830f05d633cc4988c55067e332210ecc570376012c10e85450cc60c9c40588a30f5d0c9e10e8327052a012c0d3802f0a8a0c7c392866318ae06ec6da8129105e0c041ba83491792131c6e984748a8b0c9c10e868d18ae06ec02586570dfa151440548a383b6182425185851a16267a2a2c46718aa1c6c45184310a89202e6c48129119d1bf61938c5708ce06ec03882950cae1a3462a871b0a9215141e88931101233241f9828487a31a34038880b0a89087662b81bb06fe0f44331821d0f5e182425186fc92d30dbc23146fd8096046c34480d5115a34bc2d1421d83760dfc025811b064e00bc0d382950d1a01c4143821d11391a2638f833f05d911ee0d38295099225a21e8c71d064e195c62b84670376012c62a833f1aea22ac346863c864f315c0dd804b0d1e24d469a802f034e25d461684d50cf2005c01a803f0ac6138c35d86bf01ce03fc6ea8c6107a60f1c1e683d10dfa10ec03888e7148e2914417857d041a11ec19386490e32214c3ab868892eb012c49a81a7005e34d462b888f0f7625d418f8c550dee1d9c06a86090946169447788f1029621b4241800b027525d6025811b126a03bc0d3802f1a6a06ec38f833f16a22484145807106fe021c4ba82ec96a3315449a87cf16a1043608682ec96a3012c0d3802f01aa) (ReplayFast.packedGroup 6 0x8400e813118b609fc1c0888718ad04c66ac803b0ade11d43318935012200842bf85af0b6e177c2e980af015204c402181e1041606040d28101028e2a04542859f030a0dcc54341478516051c541850f01ed051e145851101ed04c601a84fb18ae228c6a7412b856a325a07bc68d056a01cc07b8ccc81230bd40958147008e119c09885890cda11dc04884a10906235446e814b086223bc4098c5f005a267c4a381d70b4e168c20e87670eda1d3c3028a1f17d207dc2748cdc812311dc0a3866d025616242338131007611d432a863f0c82198c38d8d310a92235435784e7012213a43854477828e19b40958589026200ec3e689a10fb61f7423b84750caa198c38d87970ed233fc6d444778cda16240238021003a12842418c8b126e23046d48759005a113e34a8ce485eb15cc0a385950255051e0958021003a00ec6d18573028e198c23a800d08960bd415c844f0dd9112e3ee859285eb051c095803b0cc611d4255800d095200746d186750262317c3318475094215cc2c081170b2617bc2fd84ff06121c94346841d0302010c03982f50e8e34144778d5119aa056c19c82ff06ea34fc6d842f5866a0bd220ec021003a129a19ac6f50e2e107217ac1f7194e1b2c0d782f5085d082615c844f0dd1050e32b87b904b6050a0a3c01d1b46051c2b98209025504c60958021007615bc09880a9028a177c0c983350afe346a19ac021007604c405481450bbe04ac49a84a1008e16243368483029623bc44a884b01b104c649a80690ade12843478d350256008408b801d007604c4273802d001a11dc0e786bb0d7e23542ee82a519e615fc0a18c5a826304c46a78105126a01a4250868f1a6a04ac012801d0076161c19a86751b4612ac3298a9d0b0e04142b7868f0042164c65787dd11de1bc466a82b3057e250440a844b0ee525062de85af015e1b0c0e087c50e791dce6a780730ade0a2c14083750ee6051a19ac4a1096e2eec33f814b153a23bc6574131926a04ac08b8131095230c445282a390fa07e66458d20826334d44a0893500d215bc09580210076044c1618db5032602bc15182a506f633440a38021003a04c40d4819d03f228f419a802c832715bc0c98131028925063478703128136d600e803b0042316c2b78dbd008e36d26dec8a71a360826104857e9b6b24d425085890cda120c0a588ef1a2d36ae1a1871f0ec1369e61880dc884f1d5425b4225884e0caa0c1c07302b906060c082750305087e10f8225015133d63038bea889f0b5c16e80aa889b0d0c668815b19ea21d21a5c34b089a3222095c12b1ab204a40b1871f0942047c0108117003a368c2c18da711aa052c67988ef089e169c2d187670eda18144d080310f6220b237ec9a10062318437e48138d1a340a095c11f02520c3c0b1871f1ab204ac0108117003a1dac6d185831b4e235467988b705d61fb432b88129b4f12846c387d91a4213aa2ddc5bb1ae9368e33a8a08902700ec1bd857f0396204a6c3c66d18ba312c27384ea9ad707040d247b38d1e1c0406c86bb0f6615fa6acc1631ab1132e233866d09953566094803b08ea198c31f80250c8209fc32a801d093a119c336811f02520c3c49a890312461dac39a41f983f2039266bc68f0dcd31fe0378c7e998f00bc0d68cc581d631da63dc1ad18ed316613d820d062a0c02624c5df03a52e7e5cf88d494e321a439a4a2f82362342514c26f0311250616a86be8aaf0a942ab484d8522368a418c31f07b106860db81a08ee7164c2fd85f910990ac61838311128107f6317883481ab0c1c187838507a9028e061883d10c500d602580350122028c0d682b7006a012c05181ad0352353c6c38a450ee6315a051c1fd0562291401a807509d610dc1bc8c9f01aa0a4c048804b1016028c48b80df116a335433242b183fa024415882b68ccb0acc41842b18096315c3b9804b03fa01d416182b11b56361a051c0f10cc600ec40584750616028c0508a711451116e3928c7b06020d9413d866504910cae3318dc4856f198c3d742b1809607f407881811a9d07f606a8091006a012c195845b056e327c51784c70cc611d400a803f0af230cc15880dd0ac615840fe862119b928be1bc8297005e2f2222dc03501aa0a5c025802f01220b0c15b81fb0d1a01c451780e11ba2228215bcc57056e012a158c437052e03fc158845b01612b5e206840b06722ace1ba830488b70dbc22d491786160ddc1d84907808e0d14663432b806a035414b804b005e132448b832a85630b5415848758e3e241a422c0e701de3562195c0d5099200d414b804b005e02440388bc9011e0dd41bd88570e4a0cac68040d5806a012c06a81ad1089035606a8ab2908b035401a884510ea10dc21c8c5890eb00d442280d518ae19e4347829115ae012c048887501ce369a43ac071005e021c43a8859061622ec392812910521e4c26a8498908b035462b8679006a0a4456b82c303f621146164ad7809600bc2338119008e35ac6248da2945f01c41488a2d1b7a0a1a06ac035009636d406a81ad0352291206acdb5006a03541bc8c570122012c51784370872291406c802f052201c462a84c7011e214c66a8757050e0a0431b83ef07d23312517cdb5006a03541bc8c570122012c49a802f052201c451781eb18aa2b5c07380e11b420acc6938cd705012b5e038802f0cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac2bc8c2108b109461ba837911ce0c1418f83070e321dac32b8250859319543218d350cc6352c38d876b0e6a248c66a88e115a22aca0f3c1e71a6a199c32d83a70419079e23a84ab03cd0b1e5dd84e9008a1e820f3c4a1096e00340f3811b06fe32441c18689115a34bc65786750d1e1c0437541e7856a08341a88249058a0c8c18d82ef0ed60d9c1bc8b10836701640a3809302060404082809500ea01dc03c80230076016c0f384a105c20b2430385a311de052c65b8bbb09561db46be81b3069e046c17a41b383da08ec11c8ba715e62d8c5ef8a9b14a60d7c1d482c70ba2062c21f869703650bd619c834f0d621c7c68e824885930414080810305c207b401d82c90af200b42ba82f502da08ec6d189a1096e180c33f8c210d810bd62bc8ca703da05c411d82f5091a163461085cb0ca61e2c3c7842c85eb040408284b70d0e1a1426781f68593128417a8339069e35d43b582c885eb329c0f689d102e205ec11d81490bba0bd4343868510650bd625088d70ef6216a170c4a10caa198c333865b0d62274438d876b04a335dc39a42099a5e24aa0f3c4750c7e199c32d86b102f6095c0b0c2bf04a101660a3810501ce01d4036805b00760464021816100b224d423a86550c7e190c331820903ce21f46458bbb073212742fb87e483cf010c08c815702b6075c19c82e111de079c2518cea83cf329c1cc849d0ad6052422585d30bba079c0d742e18296053c5dd839909ce030c15981ae84131a3408c86070dea1e5c3b785a511de23d44788d51122a22dc0ad86a50fda0ce41498a5c80b3016c0a3806d00ea039c08c81610086040408284a10412218c474805905660b8430385a311de052c6a88bbb0a1e055c00680bd0a7a1bcc37a8b3485c3010c0a881af03ae07cc06084e90fca368a02cc05b028e01d4082810100da039c08c81610942082444e8863008602fc06181d709ce13a433a805902b6354447785a30c0e05441184059820a051c03a80e7008601b402d8101023205841048863018613a433a8da309ce02fc0eb889d012a0ce411886070b4623c445b82e1068619d46e088511a360a4c02c42e180b627441f98d3504671a3c36185dd029108c66538a9d13421a34519842c8413010c08c83a511e6056c2d38339030a0dac1a1830103271dac3924161808608220a3c05b0076009c0a381610b0e064a104c1e1056a0ccc17a4193807619146c48475032608c40578d4f0086040c08280690ca208241528233060e0c3c0c28373047609dc3a587b10dea181c38b8992846701a46c4818502a20dac1a1896a843f12ac13d42099b12069608d844c832702a40d181c1061604f44358cb710e905860a3803b00b6009c6c4811b0c8a11d411f82410c9e192c0bd806b043e058400684ab093e16346728a4504f615ac2a98103015202ac0da85df0466205416585cb070610a43c68c8882c300ec0a3805b004e191423a806b02f6362411f82410c9e192c0b081b5038208c411a830b06f60cbc4a9896f11fe25cc4b6852905c212cc3c6820904f5058601d821f0c8a11d40358d890c9e192c05780a9034a0a2c0738d4f05aa08e425b84e9008a01cc342816103260dd41bd82a50d1a06fc0228d89056610a421783390f9a1c7c2c1866d191d064e02284a1023606043368885061e0acc01686ea830301cc669828082c301cc02284a11b12046c120837f056a0b1444f895d12c6129c01641478076016c013864508ea06040b08d890ca2191432581690df201ac0c48a0906d6160c4b88147131d058601d805b004e191423a81810942193c325806b03120d9413b81710b0205842fb858d0bf212dc6d38d21029623bc2d3876d0e1505862b581610b1e12a20b0c06b03120dac37c8d890ca219143048d41132a25cc0a3c76d061e33444754145838222ba098c1a3035222ba048c8ad0b3204f202dc13108da128404880250042045c01d8381015202ac0d18145028e0a2c0b0858703261c9423b82f510fa21e46b98c8b10da04ec2878653056a016a287c669129219d223bc021026200ec1c080a9028e00b400e80dd03ae037c1598145012202ac0b085870516068c236856f022e0d140ac887d10f210c46b9886d127604ec1be8003050a1a343d94161828e00b4010801d08ee058406e4477828e11b40948117067e1c7c23b88ab18dd11de01684a11916348462e875887030244010803b070204a408f850f08ee051c38e830f015e0a2c61e876b115632dc6b989230e6a18ac09544778a1e0e04098846d012211dc082802d0252039c25081170ee61ee43acc579089e1d623dcc71f067e160c336804509d2317464788d507fa33cc3444773805a15e422787590b0619b402284e900e62f4a3acc01d0cea10442cfc58d1b4511de2878381023e04c4034847709521656514811288ef0e0409480910a1e047c098846d0ade128408b858308ee182c1c187b288ef11dc2d1457380d2044c13984b68a1f143c2c0801d0a23160c6d1450f9862353c1c081310942024423b8d16894f35d438e830f07ea0baa23bc8ef196e04a408b81ba870304c425080910042007401d8587070230c46a781db0c12168c4778d5102b20cf40c08c5a8703161c0738091022e010c0f082f510fa210c15a8a4c85eb07840218156828f15bc48e81448263356401d84750c8218fc49a8091004a) (ReplayFast.packedGroup 6 0x34a4075806f000a15dc0a68593011a214c477808901161694145852d0c0e1c0439f8920811b05cc62f8819094612840258d35007a063c23a800518ae24d403780eb1a52010c27385870ed632dc0a78c7f01820acc0f0808d0116215c47985a50c0e207e4d08c2e811b0a2c1488447011a26ba40cc8110b0e1dac2d388ef0296127440bc4f50952012a24ec047093920462508d188fcb31f444047e18a52168a3eac4a1094634623e9c7990fa31c6c39747b980ea0b0c28380de8f4f014453147a1823606ea384c467008e1c223c8c6bf08821f1432e478f8c861aec35f87850f8a0f322aac5550a8600d23c5c0470b12357a3c0c667191a23023b9cd5d0ccd1abe3e687cf1575199e2c480470cda127433386ae8eb301c4384c02f023223422eac5d509c9122e0f7848a8d8f1bd414a86c68df719b42c486af191a36aa363c4c90cae1e5c35646b188ce011c08e895109391a8e33680470b120d0c24e8697991a1d8233fc0a70d8e1c5c40a46678942139c01a4645861a31ca266c7970cae1cda197c33f0f9e0cbc34444c5899a13cc34a84c4826b04d441e461189ae016a2adc3791a0115462ad85510095180e1a78d5a8ba304741a1815e8afb06b4185897e8adf066c10545118cea13d424b44cf8992349a261c2b50819129e32e8652894b1a3435186a5098e0a2c14981c1015d127633687d0891b1e4c3cb87990cf2136c3f04387851601cc15282b506f21e9a0dbc069036d06861c381a084ff11b413f881c88db07846c4837f103a333431b8861195a1d12235cc5d089b128449a43319352139c16189a102361c7c198844d03f60ba419c8c89086600c41ba883e889b19b42c489a313ba1aba198c9a909ce268438082c3084219b44558c8b089a129403a868f13421c0416186e90ce219dc21081fb0696251407880f5102a09ec4908ca10072092419887ac889b22ac42c868f01de069c01780710af90ba608d82e905da0c2c1ba8031085d108631f86410dd10be617c8a1e87d7069c017842086e71c3443a881e811b0474046432f99e6230c20442e18d261f4c3d28727071a1e42164c71d057b0c3c11c423b88ce19b4681423982360baa119c28b01ee0a92118cd350d7506de197811282c734d465040f991ce0ce43b585830cda1e0204dc64d0df61842030c06b04a22154030409984a2018403488548123075c66081ee80c3094437c82510d0e0b2403082e100d60dcc0b4816d02c612dc246858d0b161dec0d88091047608e404c81b701f6026c11880cb057a03e4013423181ca322403d807d0faa1c220dbc1b7059e06ba0dbc10f013600ec11940998d0e06c43bd8099036e08c4087809b0467016404b802684630b3c16e82b504620cfc392874708f508c65818b010a362c120dbc46b007632540878cbd056a0b3c37688110882132458a8aff07d6298204cc0fb013611bc3318099004d026e120895e81231a1c0358373096e1dec33182c90b161634246816900c20b8404880dd013315e403e807b080a20da048c3730d0e01ac25b81b10ef60b242c5858d091a058c0b6816904a2018417084a1089a08c40d7877b013208f4048803b01d60ad44e289a707d6270204cc819104a1bb2048c2b5036e02440138d89067e2582048c09901360244119423186e601ac3438231093a129c11e85df036e113c0da8c210b96116434987d3048208fc49f827a836f068c01780eb18ee06dc23686511b1a2552236c663004e11b403f44a79032115c41286e70c9a193c34a8cc708b11276014846b007603ac24e823d18f6115a24ec1a300520c0c06c8477852a0ea2118c4a1046111b639d83a6846301cc1598b7d046111361b9877b0ece181440b88230b5223bc66a86ed089a0d646b8444d856601cc118443f805e06b4075808887e70a4c22c802f035a0ea62648bc8874f009c2618652870315e430e43678e3e19b419f837706bf351c3b04355860e21d419243338dea1c5c571860701021bd438b8af0865f0b7416786ec865309ec480832904910bd632b8b5c80c3123c03084b685c31a1c17042e580de00bc51742e190be0032164c25110e601ac1b9818504bb32c46d142518d0e09620f3c66d008e0d142418c8d0ebd02de25084a3016e094462f8975056d02de25184a108ce010c039834303ce317c15b825d023236b401784c709aa21f441e868d052a37244cf889d016e0a120f3c4a3094219b423385870592346449e81e685931c6c1a283390946128433684670b0e010c0398119059224d43d7868d1026195c31f88d510f2048431e8485114a267c44e8929069a02f40eb8cd904610b2608c8343068a0ce433685871b5a00bc438887d126e22f4243899f1a8a0c440eb87cd070a111c216425d98be198c39282b7005e046423a8dad11222892128c4a30cda161c65a89371272322c3a9894703cf19b402284851a42139c12e4091823601cc15a837f067e1a2404888ab015a35cc0d9c28b050106362d1818d18b9024608d81a303820c2c1bd809105c9016602c806d8b02144202cc103020204140a3809501ce01d4011806d00b600ec02c81b3056a0b1c0f382c908ea128433a8a090466162c08d837f07061a244568d2f195e1eca119c03b00b6051c0118075059211d4250807700f228242c5858d04a208cc03b80790af20d54428425184a2238444e88f30b4e)) (q (ReplayFast.packedGroup 6 0x1360ba8069007a047c304804d02fa12dc3428687132a06643b5802c8333264c4c5851308d226120bec03d023e01346b18c9f0c1228242c08c5f00c21dac4ca4175807a025c076811f01de013403a8c9f0c1211a462f80a90bce336c3868972812f025c304804b13ee128c03f40978c12025c0be8a0d0d0e05d425b4097812e317c304876b1372283204bc07f0956012a03fc07f012d0276077898113ee0444066409784b2025a03fc09718be12943ba860904da196c3418673098232c450485f7007a003423a85db0aee12ec08f809d01de13944ac80270a0e03bc4ac868f0ca615c40cc85c900fd066639585cb03320a9c4d581dd197515c64dd8291124102766588a090bee00f400684750bb615dc25d811f126a141c07689591416009c360895b013a1e144dd869b141d130604b8c5f094a05dc3bd82790226141a252c26f04e61dea04bc11f196218242b88097007a009a04bc609196200342b8811f002a13040be85a901da28340888095012e01dc49a8af317be11d425282930d4218fc32d85770af60b746068a090e2e1e942fb85ca8b53013406680ef141915c60be8994894b317c49a876b15e62f7c34e8c06891f32c403684a51ace018424744a59962182407684e71ace01b433a859f1b4601842c584a5022201a4089826f059e0b74375803b0c9e1a4c0c4811f12b6009a252ca0d0eda05b44eb874f142226840b481dd1355123e304817d17d9114e393882e88570dd411943a18ede1ddc5d982d315f50e56159868d192d0e4e26b856486ab10ac1138432869b135c05643478942169a17bc4a1094613ec02542518aee16b20cfc4c70ac9063e1c985c9072905fe0f0845311c102360a6881702e602340a6825108ce19b424e88d5102605cc046814d031e067c17b8251093a237421888d5195a011c1ba858702fe313c016820302b2056c0eb800f064a078407e8c271b320a5433280e0864b0dd46b0838485ef094424e88dd08622354656866d008e119c1ba8587009613ec44d8813189e056c0078d6084a3128402584f5016e13ea0cfc18f1afe05340b98587011a08cc12884a1009613d423380470cda0d3446a8c8b033e24dc5a988e684a3063c119871b0ed635fc0a681730b0e023440b849d04a2235419c819f11cd09463368697093908ce6bf8725064a20ba0c7c14d02e6063c02584a109521c7c62f876b0d45063e27384f50df605f63b58c5e829b05cc0a683430e3e04740be804b09ce161c0468c5f0ed61bec62b804302b621e467988b7033e21d4176830d06ea35a40468c5f0cae0944397845705ed05360be8173011a317c32b876b0e36053449b89311ae622dc0cf82510466128c62b818f05ea1cbc22b889b05ef1e4c1ec423382e6317c38d879f029b0bdc6bf817d009605cc2c3808d02fe317c01e876b0af615dc0a6823308ea190c32d83010ef60ce43b0866d0626140c2c98d2d17b62f2c3ce85230a42300c600882117f908ce0be804b18be1dac0b982f7029a15dc2bd818f011a195c01e84e70b0e131c25d84e5068e1cbc17a87931846115c3b083d907be31541c2804303c208ca1a3c76b0cae161c494892b122a34bc2d385a5094614b428185931b46006c252879d08ae1a3465f42f782e6161c3b6860704a236544954251811a336462f417d82e6161c04684a102fa1db430385a911e222dc62f86570f2e1f4210dc11d0e3e0d0c0ad82ed0ebe010c3e682be82fb05cc2c3817d127234bc2508ceb18bd067e45b8cf3060e0d5443a86570ed61c6c68a879d0e6105f60a6817c83071a3414989250a4e1a920bec17318be0ca438d876b0b0e12840be8343188a1d4408e8d51196e0e84176417d82e6317c194871b0ed6023432b821b001a19d42c38d7f033e060c19c8cb50c6205f441788d3082e1e74149833b1b261a920bec08d0306195c0be864d0c860bdc37386f1127e1bcc38382b305860d1c01e807304920a2c0ae879d1ad2274a0c1cd7f0cae338c180879d0526193434686e70de21bcc15981830585067e6bf817318be0ca43b5821b001a19d42c38251068a067c5ad8b5f0602123c32685710de2164c2fd85ef007a29d45b1899903c2147406589d8833f35fc0b98c5f06521dac10d800d0cea12842c3808d02fe0d6c02b824b007a368c62d86f10c9a1a4c4178375033e0e5c6b484570aee169c2c988ef0bf617bc66a823d11c22f546a7473f92ce366215fc375057d0e861ba811d02b2056c1fe8043057f0b0c1bd848a84371284046817308ce19b424e809191aa204c62f408d82e6317c3b58587011a0244222849c812302340b9817d18be20642c3876b02fe19d467688ef1aa21d5c0a7809104361cfc273800d057e0acc61783298f9a26841a28c44857f010c63f8934843723c445b88ef0eae335433a85870ed6181c3ba821b057e00342818bcf179618742d88592857f0df42c3871b0ed61a3c025893f0de21b9c15982bf0d0a09ec039803d0cc20ca43cc8823196a18a4318873105120e84142482386720d0c6bf831711ce09241ba81b2843723bc3ab88f1116e161c38d876b0f9a31143ad8c230c521f4a048c6750b0e1dac34780510a0e229c0488d350e7e0df416186f101ca112c011821a86fb161c1a2837c8e7f2a746b883450f9a1d7a046c17318be20642c3876b0942128c0258c571a6a00f449a850308ea) (ReplayFast.packedGroup 6 0x2afc57c83e70ffe29641118af08a5718042f9823c87ff1e0c1ed408581a602144f843ad887610e40e041b58eee2dd20cbc27304e209bc12f868f0e06065c15d81b501fe13ec37686eb01c218fc1ff87df0f1a1e0c35e86bb12020b4c2aa843906f22dcc5b887fb16ed06d6381868f04e609bc0da829b0ada0eb416c84550c1a0bbc3128777141a301c077852b18fa2f7a312c68f0ed215b21d6c68f036a0a6c381856d032e0aec16f80fb0c1a10ec177827304de1dbc3bb8ba685df189c2d78624836b065c15d870308721fac0da83ad0522124c16a86b90a6209641778ba5175e14742978799172e1bee0168b8a8a6333ec44485090dd90bbe12c85330a62147c5c48ba9172a1e6401641b58fd6065c15d845f05a60b6441981b518fa0a4430389ba836b0b6416987eb032e0aec38181b50a3a14cc177829118f90bbe1bc868f15d62afc37d802d05de34d426e85c9100906d60cb82bb0fd6117c16c883305a61c0c0da829115e214c428f8824906708bc67d850901c120961bc819705761c0c34781b505222b6c55e8ae905de00b42e485b71a6a20163e286bc8fd710e40cb87030d1e1fac16988188fd70aec381827304e20eb4148849305aa1e944f589e50a26148c4f387eb13c51e9613982710f4a2e4428a8525172e2e2c3f5c4b70a0d1e9613982710a6214ac28f8b87171a12dc00643ad853a03d416f41978e061a3c3d2843906f2065c1d682cf059a0b2c24982910fd631f43c88b6d0a562dca3f5c37908721a3c44089db0fde324c67d8790875b065c3d28439056a09cc138826f04be0eb440a82d505a603ac4e243ad832e1e9415a87030fd60eb414880eb13650eb61bc82b5100a2c3c4e185330a56147c1d68b0b15aa2c32402c68f18fa1e423f5c1970f4a0de421c82b50e060b645528b090522324c17785b710b5065e3d28439056a065c16c8107059e0b541488aa4832f065c165868f0fd51e462208787072e16dc3c841978f4a0de421c82b500e61c0c347827304e209bc12f819705be271414588150502335445a8805162a020c1da87930f321262402c703163609cc13786b9163e1fd43be8b1c832f1e941bc82b50e06117c169880505222a8c1778197144e06b404648058d1e212a3d2c703053620143d2882509b6041c4428440904b1e94402868f05361c0c2b682b5104a20cc22086bf0f7e10842fe885b110b0b7c1e780ac90b7040c16c860d08762212419c68f0e060ad414d856d0f4a209442d80e71065221630f8b1890b70b7c22a81dd0c1a03b44d389c707fe237a3d2c7cf100a0ad414d87030d1e212c167868f05361c0c2b687a501da31f42ab484b89b62062402c68f05361c0c2b682b51096216c07587cf0f491fbe40287ef0fe227a2402ca0b0fe627aa3d2c2cd059e1c0c139826f11021e944428a0b100a1ddc509488584e609bc40188070eee28323d2c2cf04e609bc3b787770f4a284c37288891402144c4fe488193e227ac37289e70a36144c4f4888913c9216e347829b0fd71c0c42a47e990ee1fa45d687ef174d1fa63f587e91749215626a881890971a3c14d87030ada0ad4425882303ba215442d86ed0dd618fc35e87690f06299c439c6010fbd216e07482b50e0620ca42ac27304de1dda425c68f05361c0c2b682b501d620cc412483f9a6a194a41bc8371632200458d4837900a200c59c483384e609bc3e787770ed2272c5a08b4705b217f458e87df0ffa1e0c5a2482584e609bc37586750eee1da42748b309047042422a82de904315a416c8109035607741038a208adb19742b648199a6a1afa3e8ca7b1516201c54647a584e609bc3bb876f14360b3c5a343c988820f2405643ff8c0217fc37641b5887206d422f8b1905be070e15a80f4836b0de408181c3036a0eb459c8b8307fe0bbc0cd8a988387040c137826709b615a405684410aca00b40de81c306221f1419b8787169506d608187a5036a0eb61bc83ab0d1e0bbc2e485b718fa1e421d5c9df0a5631f45bc42ef8d1e0e5c3c3878d08421af20dac37915e22d845c1818f05de2d541d683ab181229443c381b5072d1e9637a829315e11e7e0218ca48eab1a4c2e285bd0dda1ba428586748ea31e0c3e385af0fbd1c3619283048b6716bc2d9850a844b204c26482248ba3031c046405580aa1742383c03b014d1bee56e852f13791a8613c87548d3709c40c444b180ae12c41cc46978076250a32dc46900b517de01d805b004d179e19f880a8a6b344401785350bb7195c62f45a9852a2b8a2c8c65d063e2d222b8c04708ce199c2aec75911a91396689855d009513062ec8620891f1e342478ba30fbe17f43008b9b14fe13044f780b909c913063c6848f0fbe17f430085f31752182c53f8b9b174613045d786d5163e02f4272c583114d13063c687df0bfa2e6c2f98ba90a36180453f848f174603f40f080bd163e1b84252c5831439123e2fc87de84b308444f489eb0ff627ba108c211100e1ffc50a421194161ff450741999422201c50b417d993e298a0bac17502ee1a1c108417582fa01346a0859f009a35042f884e902ea317a0bec06b009a35042f88cb1193e12dc27480ed0ae6317c34381758ed62802026c11f007a05d4034804d0222045464f8273059e0b7425b807f0cea167c6d186eb0b161904326864f0d2a15ec2c8404d82ea01342b9807f091d))) (q (q (ReplayFast.packedGroup 6 0x9606480d1032e070c012819d073611f408181170dea22241e9829308aa0bcc31f411789b2045c3cd8293068111f60cb80d10192070c012819d0736130408b879b052e11f455844c1832e034406481c3004a06741cd86f511120a541e9caa9155a2aac16e851d13650e6e1ff83d30dea13241cd43d38e1e04242b2811707a61e6c14b8ab087ff040c056439b954e2ca414a82dd0159067601281c301a2065c346819f033a131c2f182150f360d0655882fb8f061f1a10ac1a3038235a4038802f0681067e1498626833b00940e180c901a22aa4553819d154a0b6416d8237136614542b2419d832e10e41d684c9022f1c3c4114025838603240688197059e0b4415d868d00e6085421c819f004a068c1d68d69052a00bc142889d1142213c69b8087011e243426382fa804b067c08b821508720aec03981970d1a1b8436d82d1059a0b3c06480d104aa0a54142889d11423354433890f05e600941ff819d073604a46bf80430f3e00bc486883d0ac6127e23384a887ff10e41ed83d507fe195c3a443ff8f261a340398295050a2274427815d0dea0bee690856285e71e341ff4025898e0094346849f033a0e6c17d82f30ca60f7c32a8c64893f131c1ed83d50f26178435587c10caa30aa0cfc2150872065c34682bb059a0b3c068819f11c20d640958375052a0eb405683db0f06348a0cfc2150386065c0cf8295075a02340cb80c9059e0b3437080d1015a1d3426082bb05a209c413784d70dea2224303818517d605a4274849e8c4b2b2c3ef44c1847a17cc67d84d6833f228469b821508720aec03982d1059a0b3c0e180c9098218942f9823d03460eb46b4802f010e023c075819e8c4b03443ef84390f1a1e0c1ed86250ffa2b0c1f38a5a8983085421c82d1059a070c06886010fbe1e343c183db0446189440387fd15e9066e2db819b03220f6c1ea87c1063d085615d8073032e1a3416682cf01a21f3410a88cd016226d414280b9195a230c1a2840c842b0b4416682cf03860324068819705260a540e080ad09ae222429841c3819203440cb843b042a0b3c16682d105761304100829303860bbc29841c3819203440e1420183ba02c41008a5689830a5407489b4842b10ec0688197042a2a941e5870f05be0a5426043cb8c1a0bbc58c421587c208521c9c5b50fbd085610a819701a235543058295155508560cb82db04220b6406480d108be070e0e18d550725070e26c81cb0159032606881970da61b940e1821505be1bec3838455042210d42fe84e70f9a13ec27a807303ba011466680c910860dd41bf88c707961c9c3ef43cb886a103419c8ad705fe0f2c12a470783861b9406881970f360a4c1bc8ab115461e0c3e385b7072d1bee06886e50da6085416f8435038617f40cb87070df611543cd829715622ab43c183d30f861f1c37a802d0b6e17842f288208e0f0a5427d86f515591bee0748295136508560e186e50da603440cb84c1052a0b640cb8aad042a1bd421d81088983041c08182118dea18341778b38838708440e1821105b203440cb8295056a085421d80fa8423084415a84fa877b077407482071359084636980d1032e1bd413e8889042109f613e82b50d2d09f626485a88423065c25d8c17032e1bd406886e50da60b7c15a8075042211543068af104fa2e0c1de870684231e6c149847d15f103460cb82d505ae0b4c10884c10df6034414c82b50f361d0427d86f513d62ebc3d2847d8f0611f23a0c53107251bee260821105960b4c16b82d5032e2c6c58c88370dea1fec58e8b1f0f061bec2b285e10f821d0237dc4f90fbd0346260821105a60b5c16a8197056a034412c885b09f61bd45d78ba50f2e14bc37d485b85ae130416a819705a60844298856510670ad42eac4690069034616a82b5032e130410882d305ae034401a853108d21592298c6f513d62e5c28e8ba481a313ec28084c90dea03445c844c184220b2c16982d7032e130415782990f360f4c58f8baf056a1bd427d43d38f06360a157c2cb05a60b5c16a819704e609c413382af0baa0ad458d89c50dea150c1e944c1832e1a3410882cb05a60b5414587cd098204ac15a8cad162e271446180b90816297c1bc829901d208a2260c5f305960b54139827101c200d4298807501be004c02884b70aaa02a426082228a63084416582d305ae065c41984c90dea14c45c848339066212a1e9cb150d32020c58f83d3146d212e2548034906717cc10882d304e609bc3ef877d0eda160c2e1858f1741209638488788a5735fc68a882e84230b2c16b82d5032e09cc138843b08720a6429582b50422175411480e08bab141c27d8501094613242ea86f5096e2ee2108c28b032e10e4346829900e214ac1f28287113a213c1f682b505960b4c16b82d5042120160c2808c84231fac21d86b904221f7c349878d100a07ac33386750a0e1baa402c0e114ee29e429984fa8fd718042fe80e08d7310e421d878307a618fe3ef8601047914ae21c843b05a60b5431f878307a614ac3ef463f8c7e200c3fe82cb04e609bc3be8b448c7f065c21c868d05160a64038828519aa243c16582d705aa272431f86b916861ffc3ef85f316711ae6145879307a61aa40418a388c7f10e416582d7032e09bc12f878d0f121e0c5878b4307c60dfc3cb8b05063e20bc1ad81288c4f0a540e046258876) (ReplayFast.packedGroup 6 0xd8c2c4835b049e368a08bc1e10fbe17243c1820b15221fec5454103868a078437a868f09d2146c33a86eb022e1f7c2e4820b0205045e1a281e10c02040e6ab8a72816b03d401480db004a1e343ef86010bf2040c0f08345022e13a415a851b1b4602d45324117804a2a2c3e88a6f0ff60d8c22e83bf1521040e12e84e901f7181c2c18be681eb036c67a80db09d2181c07a8cb10eda041c60340f58052036c30381e1153202e630086248053036c01286ed017200a42c08cf509d219d466b82c504ca12c403083348053036c01440b9804a1bd466b86750ce21f3c2748bf110021fec4038bf717f22e741b8877708ba1eea014c60701721bd466b80290ce902e6376802517d613a405c40db99f62224068c5ef004a1bb401480b99b4602d602b82c4805313a43e7858317d100961388273032e009405a86f50052034406d8299017210ec1d6810301fe1d3407a80fb022e33ec2f78da309d2128c25b8bbe822f12f408384e917d61fcc5f941078cea368c1cc858100c103ee21a827104de12ec56a808d047a17fc285810681eb00a405c843b0206036c14c83ad0e9a03fc21a80d1056a02d4012819705a203d427386cf0d9212ec56a823d0bfe142c6d181690086082c13f85c9033503d621a827304e209bc07a808d047a03ec27481079b4606140b440fb96661fcc59740f599f617bc6d184e9094612dc59140b98052036c14c80d1056a02d40cb80b905b60b4416e83cb138a070407f874d01ea2c5c274851d1b462c642f78cfa81eb2b543038b1881731bd407a8b1b059e27ac07681c101fe02e456a8607174902e637a89eb172e14c405c8cfb0bea29f207ac2cd0422115206dc02901a201cc15a81970d1a02d437a84390f360a4c1bc815d0256195c66a8579116a243c1da84031a1e06a4263819c81a302d40cb80d105b60b5c06d84390526124a06dc0d1005201d407a80b504e609c4137825f01b6070401d867e81b7034416d80b5004a10ec30682ef0f9e2eaa068c197016a1bd401280d101b6115430682ef01ef1f3c60540db81a20b4c15d802901ea065c05a86f50f360a4c1bc8af9155a2afc36c85e104f9034601480f50576065c05a86f505be0a6421c879b06f22dcc4f58baf1b1e1e92014c19701a20a5415d80b509921bd4012868d0052039c07780f7113a33541d2890f08061b1c35484550cc603ec16b86ed0a02141c016808d0a9e004c00a80db03ae267c0f540fb8992124c3ff87e715ee020457340f780e21a342a28287050a11541f283fb09260b5c5d840298052065c0688295057602d401280f701f61bb42108501020e153a014c071032e1a3414a80b5099200a4045885310ba335448c82870d8e0c0a083c4e709921bd4250802d0a72183c36340fb85b60b5c16e849307de26fa07bc071032e1a3414a80b509921bd41428d1119aa00bc4878d0c81a3065c05a84c90dea03ac34682b5052a14d2064c68d056a341a05ac025032e032407d84c7020e02d427384f50a86011406884d700de1a3415a8295037e03dc07481d708aa085411e40d1804a032407d80d1032d034e46e84d101a504260a780d38a820232068c79b0872131c346829306f204ac66a88b5121e0ed443f865718be06b426b40b5804a03ec05a81970d1a0324068889d02560a5426b40b5804a032438786ed00e6065c34682cb059a0acc07d84c70096135c14a802f01a604ac688843b087222744508cd5042a34dc487808f016a1a9c3fe86aa816b04241ba88a901a618b43178657022e0f7c3c986a90fe22bb455a80b50269045e1838239063d042606983db07aa1e4c35586a90cae1fc4401874315f9041e38782cf0a8e1bb207dc0250192065c07d82d905aa041c084843b052a080207dc70f004a065c139826f01f6045c2b4802d0ede1ddc0cf81c310ee12f44038c0e8387070c102822f176a0b4c57e422f9a660b4c3f4420585161a746998be48387301c5d6860b08a9067e13782730eee1dbc0cb879708721f0c1d08be30d3a304208bc0fb09f200940648197022e10e43cd819f03ba188422f85b70bae081c53f419f8872009406484f5008a139c0cb8619033a01bc14b82af01a60b3434682b5037e2a9c0418237144d06760cb879b08721a3415a829306f204ac66a88b5076a068c1ff82d305962c2436c8b1e822f03ec08b819d038203fa0cec02501920ad40cb868d08aa13d402284e700de0a540df80f7046a075c0cb8295004a067416582af0cde0fc40418b2c833b034c1f88ae7010628d208bc0fb09f20094064870f032e077431085b70bb2175c10380ff01d2246c1de8699136103fe14c80ac81f70094387819704e209bc3768563059a0b2c07d80ad075a034c1498c1881f7009406481970d1a0a54095889d01a3213c69040c98e1e0aec27d86ec804b03ec2e9819d022e009406480d1032e03fc37a84c90b520b7414a8adf136e147457040ff83860ad407f40fb833a045c01282b3019203440cb82b5052a067c07d80e10fd608142648adf136e147430e8ae0840b1c3c0e1822f05bd070e3878564833f065c08b8295004a0ad40ce80c901a210ec6aa819f0c1a1c3c07f8564833f2b8456684c905b20b6c2b2419d804a03244194117804a0acc06480d1032e0ad403a80f501c2037c3f58013193e1d3405583ad0322178c10281c1033e08843cd82fb15a5)) (q (ReplayFast.packedGroup 6 0x10ec1778463174902ae0558034812700a402f84e7006a024c055c0610d0e160442f88a681271a3c0148607015602d4366876d0126265405c8c9f00da2ff42fc87df0f1202bc25340b98b0e2ff42fc8cc90b2502d63b6804180be139c30380290f9e303c17780b50bde187467d85b10bb22f942c7859314aa010425c818b0bda13c40f2888b11c502d64538583180902ae347802900be139c01a80ab0dce19d433887cf0eda12dc60980690a3e286a055c0ab0be61242055c76d00be181c603851301562f7a057c5b50b8617143c1878d0f1230345c2879906fe15fc69640ab8052017c27385d480bf1db43e7802900be014428381070c0e2fb40498bf680bf128c303866d0b061db4625814b038900ce035803480530094014803309d202ac02f80af0e2e02d4177876f09461dfc5e084b704c609d40348a0101d631f42ab843908ba0ad41628b1c816b02bc02f80ab006613a4303876f09462fb45de877704ea12da057c033094602ac01486850d06017c01984e90ede2f0202fc0ab006613a40148025056a017c38b8685015e1b5405a87cf178902d62518032815f13a42518b2280bf19743478029006613a405582b5015e00cc02284e90f9e19b402f40af8da21b343e78b3281570ad4019802901561a1436b86d30f9e128c59240ab806613a40228029004a1c5c3e780ab0e3619b43b485831abd02ae36486cf0cba19b402284e900bf0c2419f871f0b06323a019c2b50f9e00cc014867500be32c450e858d0c0e1db467d80ab167e303c36b810681571b5436981071675017e15a80290066078402f88890daa02e43038a6480bf0d1402181e10cea0ad43e78029004a00cc286805f0156139c00685030d921b5c2368b25167e29a458386530a5e1834105856f06ae273c2e485b703222c4c18482f104560de41ec87c10d65017e0f087cf19f6017c2c385ef152d02ae33a82b50f9e00a401280ab0de22ccc59f868f0a2e1c5c3428b2481570d143e78033005200941628d5704ca09345b28717020e1acc5b487f716d5025645687531589017e2fa861d0b6e082a020cbf7153e14541168a1a806700a4020805f0daa0acc00680330f9e1db404a80ab03c2010c1be83450b0e24dc49c806110861d4c5fb87630a2a02fa055c675143a163424840958eda181c0068c0f00c21254083405f804a00a4019805f00821a3c33a800d0de2181c04980b5012a1f7c2fc860104ba07842c38a92812b1e2441f40938be60e4c30e4041804a00a4019805f00821f3c28186d3004a181c22180eb00c6124450840418cea010202fc4c90e2e00ec255868108e900ce01480250066017c38b86850d02197c23a405f806619d402f80418732125c0258d67008216040f081190f9e0d140af8879086233cc49d87a10ebe1da468d405f805200cc34786751a6a017c6c483090ca61da439387750f9e2f945ec86d50fbe2cac30080bd150d017e69a868f0cea024c04a876d00bd025619f87cf006619d403081070b0232c46a681e106ae1c845ac887314d9024e33a87690eea017e19f87cf17ca261c5ab865306ae1e2450e858d0fbd00ce01486d30dae1f3c15a8b2c805300cc3038028806712442f985f101a100a60148025018e0ad4019843900be024c22e8261058a2cbc2898b2681272e542898b8e80bf10e415a802516722e94162826108b900ce15a80250052031c07b80b500660a9437a8beb17ba2ce428a82c501b600ec02d824d012a009a019c025018e00cc00d805f0dea2fac27480f5020e12ac19a405f80521a3c40c40338066009401480c701ee30fa019c0250052031c07b81c101da036c089809f0126009413a8033015602bc02f810100d20eb423180f5172903de07580db021e017c03480f517ae2fac2918bbc81eb13a436f40db941627fc28989fa818f036c1bc80c681b703dc07a80db0dea00a41528557088202b421d80ed079e27a2063c0f701ea036c37a80290756031c15283c8818f01cc15a868f09ce00a43c8828b0502228466a8867116a031c07d849918e60c4404640fb831e324c3c383970b6e171c3e2850b1a3503de07a80db0dea1a3c273802901ce34d449a86bf001a0ad414582a5008a0de40c040f581b61bd4014802501d603d44fd80639a6a018a07ac0eb01b61bd43478025016a00a42918d3504621afc03189f7005a00342d980f5079a1e3c3e284710ca61b8c3aa40f593d21fbc35c819880c7043c031806908e9036e3e780f7181500a60148ad50c0e036c07a80f78dca2b3a07ac0db0c0e00a456a80f681b7181c0148ad5004a1bd43e780db0dca0b141318c7d01d6043c50840db8dea00940148ad50c0e02d415a87cf167e17f43ef87890f0611c459e865d0cb21ff43fa8b1916760dc43bb40b584820ad4162896481330cf408e871d021a103a014c0f50dea00a406d8025016a040c04c84e90a36147c6588d670eda041c5068069075d026609a87df0b921e0c04c820701f61fec2998807140608ac5cd40fb97de1ff41138b94813303ec04c811681f732c4303876d020e2fb204cc1350fbe1e0c3c486f50d1e1f34022866d01f616042428c8b126e36a432e815d10021fec299852d17ea280c04c8bc282bb262c5bd865307f21b8459741358bf203ec12e4117808a2a2c299852d1a1222cc41d410383c20d1408181170c0217e43e88a6f1512) (q (ReplayFast.packedGroup 6 0xc041e0830480831a34149812a8073135c0a3402180be10ec046805f087202bc1d6843500421e4c01c837506fe20c201cc05f005200e421a843b08720eb405780ab00421fe43c9810500820c7c1ef828b018e24dc49c8d730ea62384332807509f630dc4a38c3280831c7c08d82ed01e624ec063402180be10e405780ab087600e4014802100821c7c08d82ed070603cc03a84fb12760df46194041805200e402f8435087610e41d680af00421a3405584c5020a1f3c18f80db071a03dc1ef828b008208f4309876d018e1f7c49b8aa11ae60fb414140418052017c21d8439015e008407b8229015e017c21c831f0e4a010400e816506020d94127835a8083017c1d680290876041421a8439098a02bc06d838b071a0c7c39280ab0f9e00e4020847b16d603743ef4041820a0e741b280dd06b6082c1258075008103de02f8439075a00a421d8105098a02bc06d831f0e4a02ac21a8039078e02b412a830101ee00a42aa876d018e33f444d40f7873a0d941ad826302a103760f8858702fd036e21c831f0e4a10ec21a87cf00520f5441783d9025204b409787a90f7a172c3098587047a1ae42fd8b8080430dd41bf8725063e20bc0108d6a815f017c01c87690e361e5c32b80af0e5e0f8c4918757018d02be01c80290f2e195c346871b0ed21cbc4918cd509962384054405f80be0ad401c805f015e036c06e83f50cae1e5c38d87690e5e248c66a88e081bb00e43e780af0ed21c6c06d8339068a0cfc06e81290cae1e5c205837511ce0c1c39888b7129e20343058029020a02bc3b480390f2e1c6c32b83070e62248c66a805f06f20704346812b05160d3206ec6570f2e364446240db807202bc32b87970e361da4068ccff01671da406340af80721db405980d10e4a1f3c0128339068a02ac23d812901261e6c22e8305015e2ed43a88bb281a302cc3b6805f0f9e00e40638937127635cc46484c303c204a41ac40c78f9e031a059c76d00be1f3c19f80b3018f1d7c1be85810173160c12e40b386fe0cfc498893b19e6232434484c30236077404640af8e86123c5db40938e4a0c641a4847a80bf017c1bf80290072024c3b4871b0f2e195c05484670cda30e2054c4f71095024e02f837500ea00a461887cf046602a41a2809309ee1e9c61b81d70566103454a837c81531c941ba8129105e0de418f409386ea024c03a8029068a199c023858902322374218815f03ae13ec6d340938f9e00740288c9f0cda199c3c08589191624dc6d48725060a20bc1b08c2680bf01d40148c310072024c46288c7118622a41d2884f1ae6017c15984fb0cca00d4149868d0512003c34480af015201443338c9e815f08ec25440a980ea369c0eb87251b1a02a42c3876281530c7c392816708f5017e462884f00be30da049c02918621f3c05482b30126327c1a2840903ae13ec0704093812602a63e78407068a179a049c029186201d4159804080bf199c64f804189f6037a01cc02909b61f3c0208093186201d405c805f0516250c01c8013006e0cfc3d0811b19e60cbc46181d71b02101a02fc0b30172024c03a8029186201043e784db0cf213ec01a8c41094218143b680af0152068c02f80c70566037c61b8c9f0b12079a063c40708160d1443d8c3280bf19e434784db1186173c44b894d076a017c05ec793093102be01a84a100ea004c6d080df00da075c15985a10816232447c4039816600a40498c3109b6250c0578017007200dc34786790f221afc182882f02661972059c02909b6024c61880b2817300a40498c3109b60de4059c2a50d2d024e02087cf0052136c15a809306ea0dfc1bc82a5015e14ac05a80b300860d1459b8cb8816707743e7802502520c141a48351058a118c59080b314bd02d626d81050aad02be014864d0c8619e435f40ab867e0d143928dc6812700a433c868f01260cfc1a281290672136c05584410d7e190c182847b0f220f0a055c073005219e43478093067e0d1419c82b500821f3c26d828b054a0a0466a8cad116a230c61a80ab0d761e4c1d9830708f6023418887248157190c32e847b060e31ca049c02900821f3c15a8407118e35cc26d80930c6e1d12020c02908760414020409380e600a433c868f118a231c4848d730e8a0a04318828b0ef2197435f40818d1e215202fc605091a1dbc40640418052136c21d84390aad00ce63e85f6805300a4012860700be139c01a80930dea25ec019843b05de25a45d240338052024c057829500660104012805f09ce00d404080ab04d22012057c0291a9e01d4020805f09ce02d405c80af01ba1d3435081bc815f00a402f84e7006a02e434282771a9e01d4019804101261bd430380af014e061401b40b98052353c03a803301261bd402f84e7006a181c0128717096e1e9c01d80af014d02d60148d4f00ea00cc04986f500be139c01a8607004a02d421c85c105521c5c25b823f04d2014445387a70bee11742fd84df0c3a2e9205ac02900be139c03a8035007611a40a240338052017c2738032815f088c1d68221174902ae14a82ab09920cca020c0250052017c27380930156010417780af06690106012802900be139c04980ab0dea00d452284c9052a020438b876d00820cd44448be08103132437a860704da1a141558ae301022bc2057c02900be139c01a868504ee024c37a8607004a) (ReplayFast.packedGroup 6 0x1f4a07dc4a318b9027604e80ed02e50376346823a813b020c04e8c5f008a13a42518c5d0cda160c38d876b11ba322c6af84d1126e34242008cb4813b020c094834f1976180c1018173007a128c30480dd009616cc60f809d126a1e743e48bd081bb15cc0ba40db816205ca05ec1b7016703b40ba408382e632c4041859f009602c66a0804c810b05dc3bd40839962167c0a68d4100fd00a61bc88e1024a0bd2012c0b10166352405980b102e6009406e87cf016200a4119876902121dd45da4029816202f404181c9004a02cc3e7802100520f1406d80fb0aa227c404280e902bd020e01287cf004200a40aa8109149203ec4f880e90106057e2aa8b928213009405980b100520f8406dc0db09f235540844155804a02cc3e780b10052154407d80db09f204260bb804b0eda182c0d88ba681f7182c5d54025816602c4012817708c605ca05ec0b3016200943da80b3016205cc07d80dd017a1f3c01081ab14921db43058bb517561dd42ec8725188503ee05980b100420f8406d85bd0b7e17e407d8c9f06f205cc0d581d1072e01b452140fb816202cc06d86010b7e0f8401081730356077465540db81ba02f40588d7f0fbe20e422940bd816203740108d15052203740588025004202cc68a832101b610e407d40b3816602f43338c8b126e0df2059c2b5004201bc05e8047016202cc431890906f902f60588029102d02ce634808c816300a405984f5016600a427d80b108ce02cc27380bd004102ce010802f016202cc0d689d5016200846e68109006a00a42544109816207840218021016606b40178345147502f602181e1199a1d6443040b3804201c405e81090162046405980dd004200a468d882502a9042605880bd0166037439285910f9e1d9c250858703ce346a05ec0b10232008401480bd126e24e46d687530952055205ec3450f9e3112058c029016602c405cc6790d1e135411840b1817a02cc3df87ab0f9e02c408487690eea052405c8c0482131f7c2dc80bd01661eac3c98109016102f6058802108721e6418881ad02be059405e8b4c82cb009422e846102f502f621c87cf017a2d3a0afc021035a02c43cc84390ed21f3c06d80c717662ed405ec7830179031e1b6833704da1dda05ec4390f9e1f142d785e50fbe2922058c0dd0e4a02f449d80c701ba024c39281290042009421c81ad08ba0a4405882a7064620bc64987cf1072292412181d30b6a0e5a05ec02100e203743928129016600bc014885d101222fc0af8439035a0a4404788290d1e19e426380bc82bf008403880dd01261c940948029063e20bc1ba815f02ca062a0afc725036216420aec29702b905560c581e100860d140f1815f0b021442059c021052a02cc06e8029004a05540c784b3096a064418f80db08720ab40584191812604a4331872508f620bc10681b1007e092437b82ad078d063e06e8021052a1a3405987250052062c095889d19aa242445a815d018f371c063415d825206b4485415580420a543468071005e00a408c8155031604ac02181e1113a22841d280110a221604661415582320084038802f005212a4233815481671c6c05940d1808e02a2059c76f016600845ea889d10d21e5c32b872e816702cc66c89230eae0df2059c7970cae0374094876901a21cc4491875701660ce418287270e5204263ba87690f9e15fc2d785dd0fbe3052081c1a70279034606e876902521e5c32b830711ce0ce406841018c8620ba06ec10300420374080868b00e20dfc14a8287113a21a467b4101820603743cb86570e3e0404084892319d10426014815d102e012c27d804509ce0424010415d81ba040c38f830f099a248c65b837f05790406080810300520cfc6908c8d0165040608180290952128406e871f00420a541bf84fb02020514332889d10d233620a2c6eb0dda19a43e6833f0b06354a080c6f301ba008414a81030f2e195c0808929122a211a080ccf702050376081871f00521a3c33c837f09aa2154118876f0f2604044558cb71ae622d449180dd031d0406080800b0375040634780290cf205141bf84fb006a040c0808cb7116a037401088ab00e20574017811b093e165a0aec103020232dc49188ab1ae61c7c0148d3509aa06443d586ba828b0514079893b02b9064669a84d510aa1aec2bd876f0f261f140c7cc750e5d062e27d8034830b24dc49c8c8b002234840c0c4f51acd05fe33a84f502a505f633a84f50dd5059634786790ada0a2c47e415d867e031a008c467008a00420a2c68f0289040e010810300e20dfc14a868d050e22744548c5f026b046c34441178cf2138a080c145005213ec01a837f022e19e438f82bd09aa2154259823102021dbc09a4145822e00a433c8021004a04040a2811b18be135442a8d19096612d411883cd02ee05cc3b78777087603a408589ec828b04041bf8117005219e438f82eb028a13542714145805219e4187876f09aa215468c84b3046204d61e683c702e605dc21d81b482671284273804a822f1c7c638410d823617a2081c1010f761a3c01484d50cf208c2063c76d018d040601080dd116a33543ab8a2d0c6218dc08040dd80420a441bb86450872037462f41018f9e0cfc3b6875c81f70a9c05840dd8522037445a8cd5196e28b431b8cce81ef1a5432940dd835a245a06dc02506d102be0fa817c80bf))))) (q (q (q (ReplayFast.packedGroup 6 0x40c0128021001604a439a89231256052c66a85991a5e03ec44d8cb10cea2874182806d0c8606ac22b81b1001a37140b485a7027a16940d186050a5e08f40d9894b00b106ce01780c8836302143b5892b1a5e002c491814b01f632c403683471acd040e0b2800b004204a41a783851b8227446e788e70e361dac32b87350c92190c18d8315124624ac0cc814b0eae166469781031776014c0d5844703da067c64d8d67057205e410f41ab8c1216920cfc44703da077a081cd210f5e040c22381ed085a1f346a2866d030106662c084a482cb059463080b900420594630800b0332020c69a84c718fa1a3c01780eb00e63624329866912420a2c04588530296241433a41998042059439287290326059e630808282cb05940058021025200941a78dc113a2373c3ba864d0e52059c3038175832605d43df857e832713742bf41759a6a08c436182d7054a018c075859b1419059e05c84d50e3634d43c987bf0e6630ec491805f82963482027c4e7094211e42af8ac90eb6131c0738d2b126d002e02780250016327c094880b00be132414a806d024a059c0308175001a097433a84ad0956064c0cc86290c66067c182882f06720d44183831b18b20aec38286ed0f9a0c7c3b5873516a2248a0cfc02102521934511819f0aa6239a0cfc31b062a0bc416041998d1a066438c87250ed6195c0cf8ce70c7a0c1c4948734833f11a44c4419380e20084017837517aa2f2444e88a10346069c4798d3708ae07ac04580e70e5a08f20bac00b00be04944058071193e01b414a84c9004200bc02781290cda05d40cc8bd5113a228442788f31a6e312c045851d0b4505d633684670d1a1c643928657047605b41e8893107ee35120b3c68d006a315462b84e7124e2354656823b17aa1c940cc405f8016017c092c4a101f3128c62b405f901601c40b2804f004a3184010802f0016020c263805f139a320c499405f809e0094630816305420a6c041868f1a6a07ac234805f063e0c240bc867c80bf327c0368129006a315c2738509024a05c402f87290b1d020e34787010461013e44c85810252370438d834f004227441c2800b009e1da430385a511e221b445b813d0e6a18a463c880b0f9a0b0c0d3848a809f07ec01882c31935002e04184e7006a013c04184e7006a12840108129004a059c0ba880b095200bc336819d032604f409d83070016120c46a8cad17aa066407c8724832721ac4248cd511f22f542d38193033106760d181a708ae03f4193419b8c3608f20ccc82f063e195c64e4175806a160c2544167804a020c273803518c2319c09484b3096a1354220823105360a84326820d00bd05963b3876b02c31c942c8415598c20a942444083993e01b40c5804f004a337427d8021025201ac0aa872501260c7c0428189105e0d440b3845701fa186c6148083073a36843b882bb078a116a0aac4a10ed6169c477814b124e12a2042c7250519020e035802101c203f40c486f901260dbc3b58b9916620fb4547404f804204a41a7838503f60b0c473806b08520c540c484468043008468a8cbb009e139c041812909ea13ec022866d010a121446a8cad02aa0ce418088e70c860dd41c5889b00e60ad40d9817482ab0084027808309ea19b427384fb008a02142428c8b126e23546568cbb196a08cc1ba889b00e60ad40d98164810b013c041858309e90086027808309ea160c0418085009e13d44088021069e080c3ec80d3829623bc675402180420554042804f09ce020c27a8583008a2044069847e82ab013c04184fa80a7014c0b04021810a15dc2bd8083009e34642a684db025213cc27c80b9038e180c01087a2810b013c04184f502aa202c0228c5f009e139c0424155809e055404184f48323317c38d8190832f21a40c8c76b0e5d0556233866d18be0a5c6c486570f3a1c6c1e8890306ea0de44918d8505f9021638d866d0ed6160c3e582f4810333542a2404f81020a2c0aa804f010a19b4233834906a20d3c19c804b010612cc25a858318be1c6c0b68cb50ed6240449b893106f235cc45b844916de02e20c7c2b3050105d6012892119421e8c1cb4081809e02143368467069e0ce404185830102317c0b6ccb5102624c2040c02518ce02020b2c02502c9055602780850cda0d3c01283390096128404181291b12309402281550b06120c46a8c8b195a24dc65a835902cb1a3c3894155809e0d3c6c48c25056a01cc04280450672012c250828b02a9057e020868d189905563368583090623546458cad126e0a0465a842a829b136c35f409d82da0972042c0850095013e025804f010b020c254404f8106013c2338203009619b42c1871b1a42235464589371a8a1f3460e804b096a135433c868f1a6a1bb435f8cd705962fea027c0851b1200f40948c9f004e01ec40581730106012c25a84b304061dac0278cbb058607ec0bb80e116ce154418e843d0c162e9a027c5830cda119c1018025009e34546738c610171013e101876b0b06013c1bc8291035610dc04e8397192616d42e181d10b1e293a04ec8e716ea2b041698316810b020c02584b3010a080a041c09d010604a42c18c5f029a012c0aa83390cda32d449c8d2f041e05ca0aacc9f02e6013405885f50bde05c20a6cd89007a0274094880b0a12033404680ef1a82025a092c3390cda2b6462541098ede) (ReplayFast.packedGroup 6 0x4a43928301064601cc042865d0016346c02280c501f613a425188dd0296134447780c10b06031c68b87ad194206bc06c8c7d05720a9a063c4a30b0632ba062c6790d1e197426a87490d7503060eb81ed01da0302029c67700a501e601080c5005e002c18880c710e2216403c8291103501e603c871b0042002c188876b005232c406280c7109224b439a86290e661e643c988f910d61d5c042834f025207b465381710b0205ec2d28d450c0a1f3467c87111059031e0108ca90015031603c871b196200840058311010a00a41a78129126a31f425084a90ed6022447889cd03da33bc0b84089916e020c3994079810a008400583110e36022449a8c7d0106027446a88b700f102762508c5d1a41020e3c9879901050226010800b062200a41a78d89035a022417e847b071e1ca404e857f0b5e160c2c78a3e813b002c62480208113002c1488021035a021409480290c060d3c1b5833704ce09ac123808903da02742ef8c49071e340432480c5018e1e643e2876915f5031654e8ca703bd02760058021066e091c136834f145602743bd8a30813b1da43a789a1146902260d680e9039a042c4ce4085810a04a40148603069e002c01080890f360a4c04e88b512460314680830102ba22c41ba838f060e13140d181a9076607b40828435047a184c407800b0cae0422062c79b0e321c9418886570ed21cc204eccd5010a00a403983251a021c9432b809d02fd022604280290016268466e808900e60a4c34680dd1a02031466a832481bb119c324864d0e321c9437486570cda31341ca40c5916a0214014834f001600840948d0106020dd418380c50f261e7406e87471055037621a8ca703520ec2062c34f02520c041838d0106ea002c01088b10766068c0d681a9086a04140f6819a813b335401480730d1a0c9426587191a0102260bf80858052002c01081291b12021404e8cb10cea09742cf86070b1602243b6879b0f861dd460685d302910216042809d813a037446a80fa813b00a43928d0100e60c9444e884f01f50216014800b004204a46c48cb10cea09742cf858b010a022639286631a0203dc1ba83f2810b32c4036802913420d3c005879d0cae1c6c3b5872f124624ac66a8d2f035607b4653842d00e60c92014c021005200bc00581ad198a05fc0428029004a002c01084670cda1c6c062812101720274690876b01122352090c00b010a19b438d802100520484022865700161e7401083110b06236c39b41218942119c336871b013a0316347865702bd0276037802f035a0c44064802519ba048432a86570d7e1aec1458793013a15a42af80e709ce021c3238853076e0ee46d9814f07ce0312090c06f0192009466e814d052e1e74090414d80de03240128cdd017221543c9828b02431cdc04e89290ad2216460d40c9898e135414b879d0cae023c6428736810b00840058029035a00bc01281211a36032404241218cc600840058029035a00bc037802502421a3c38087ad093219b405c86bd098e24141458c99011d0486010800b005206b4017806f052e04840758b9f01f504860d6802f004a021666e8084813b0094302861b086e0774074881b0a320862042c297004a0de463b8bc901ce03a4263861b0ad200b42b2402980520094042868f0e021eb463e8498810b00a43928085001600ec2bc86630242027407d412182523624658867504ba167c1d3858b0d8100a6005871b0ed600a40108025024209742c5812b9a6a31f43d94121804a1c04347876b0e36008404280fb11aa31f41188089916e318a042c0890109040e336804509050216042800b056e348404ec8d5195a0102044c08500161c6c3b58028810b0094005802109b603641888d35004a136c06c871b056a1a3c66e86bb00ee1e4c145807306f20a0444e886900f31dac39940778d1e053202cc08b01120a2c0d183d4809f03a41f5400b82ca002c0818059009e226c15a868d113a2284427890910ce01dc392831f004a1ec46e3817f008a160c3318d210e961ebc66e8767188e1d7c22b861b0f9a33e203bc71b0cae0274090846702fd013e02c809d0206009402c8021001605940948dbf0ed6195c042819900ee3374017806f0e363274326817f008a01e4241848509ce1c2c15a87cd1a8a24dc4988843116e311c631873508ae186c18383d90346013a03cc71b11aa322c45b89370e6a1d841838ce080ef04a46df81650cae1dac02c868d00f21c6c094830511ce190c18387351246132c03b4079825236fc0b28657010a066402c833900f20276336817e80f3195c64e816d0c86119c03bc4a90f5d0166010810302ca002c0948059013a01dc6df8657010a066434680250e361dac32b81ab08ae070403c8c630f6e248c2658149143901e61ed83d905160c1c3ca812a80ef059404e868d00b2040c01282e10042002c0948d8911de23c40a58cd5116e03ec0958359196219d450e859f05161c6c3b586570076162c6318735004e0c1c03c807707ba072c2e5409d82ca0084081800b005e0322042c6490cd219d42c18c9c80b301640b2800b1136227442780fb01390166081802502ca008400581291b1202143b58059060e352c47386491136066444e8cd511e6243c0d584570361032626480eb019106c634686570b4e1694296852119be189c353405982ca021432b876b0e36)) (q (ReplayFast.packedGroup 6 0x194c00c8d291a72169c29785a4840f002c08d821c840b002c38f811b02661d9c03881a3035a069c348844703da0f7c1ec828b06ea0e241028207101203cc14082ed05660ce46be81ae840f069c0d684470e3e01c449d88f90ec21d6c19c87cd040e063c6444207805e228469b85a70b4a1484297808a840b19b46b383130bd505963a387670232059410081a3035a00c41ef83d903ea0a2c1ba871f06860bb445580f31ae624ec6b286311b55080608c802f0276212447c85a70b4a14842978d3883eb068c0d6838507b105963a3802f0ece1df430383710b4a23bc4788d510eae32dc4368165034606b40d383d904360e120f8c2eb115a166408641eb8e3a02ba0f3c11101650006037885710c6030c000808a83cb05cc03fc04b00fe078e2bd8c1e83bf1da439585b50f0a247a0eec06f01d604640178311035a22f406f8d391092148447c85a483a7096c3f641cf839e161422241d181ba22b20e5c1cb10ad0736424892d0e69072e437810c838f071c61841c98cda0d142c480470ec224dc49c8c8b0ea6199c46580c08137192404d41c780861ada0e1c49d1b0d06fe02182f8837719b46af41b5808a2f4a04cc099015d06ce336878a836301bc21f40d5862203520cec4671b4904c60d681308337010c10b41998d8a188a0b8c58716fd05be017893282db1a34413416593aa317a041c79d010501de33c807682bf0e54161415d86fe0afa0a9c71f0d4505360758844828b19b44f9414186b2024a07ac4e701e904e618582b0826b0b9c05741338b0e0662029c35300a504a656a8542824332c42cf410b8c0e03bc1778c07141a0b74033811481f312a468c40df8b4e017409f4095823202bc19e80951ae902ae16184fb1862037a032c073037d008601280af001602ac2c380f90ece317c01085a70942019446e8431128e315a032c0af0016199c62b402191de052c010806100c903e618f87b10cc61bda060c48302661212057c09318be046c1c18c5f02360cfc38f809306fe1a2445588ad19161d4c0108065005a0304028806d015e05640eb81db0e7d02be0498c5f02360dfc34488ab1916008403280c1095a229c33a802d0cc60cfc38f80af0b1a15e42278a450c3e104430488cf0aa625f2060c09318be046c1bf86891156322c0108065005a12844568d2f067e1c7c33380af148a160c68b40af8236259a032cc57006a139c07c8583124d0086054866700ca0082042c4f504ba32c40128c251862021432780af02de030430b8976818313d438540938216346c1bf8121018222ac0498c5e8243042c68d837f018222ac08e86888217009406c80c110fa317c63e810b119615c2085c0c11156002c1bf8092818335cc01287ad0cba03046508d1b05161a3c01287010cea0dfc67885070dd6042c159800f0501042e19f871f0cea0dfc34480f3127633c4028850700da1b9c37587cd05661d94318828281bb04643a985990cf6056a060cc8b004a1eb432e8ca10e021a3c14580dd0182127400540dd894602e2060c66d0b06322c6b98c4b0906139c004837f031e0512049c135001501960128065033a002c08d802f194632dc0dd4065801606b4185811b005e04e40058377023621ac65b8688807f1284273802d0073195c27e4029805e038407380fd034e030409d402180ea327c01c8c5e801700a440580dd001600840d6803f00ca1c94148809307520dd42ad40938016042c0328021035a03740148c9f01260de4012829100e2036468d806d098e19b4047885310b233543ab88bb05020a1c1d883e90c6e0fbc3b2409380160a44038810b00ca024c3928021035a00a41a781fb1a0211ec1ba8323024204a444782810566058c0d7869b054d04a601f8607005222642c0810b007e008400581ad027a212447c81250b45048603287251a020dd401488990b02002c1488071021600fc01081ad01ba1e4c1db88b51172052c66a886f050e04ec31881251a86346a085c00b052201943928129060e0c041a78025001600841588375007e06b406e8029193e324c1d480790aea1eb46c4806d024a036468d816300c21374239858f004e19ac525406580160a44010800b062206b409e8021007e002c0d680dd10e2212442c88f900e2023c04385250a521dac2d5403f80ca01c401f40c986221e7432b8d2480cb0a44005403f805200fc44c858102520d3c010800b035a03740328311027a21ac438884910de335442c88f91172023c04384c701ce251400a80c91a0222c419280828193190c23a80818ed60d1a032c03f069e1c9423d83071a02008400581ad018a223c192403f8042002c03283070622020433180c904ce00fc15682488193020403283070042002c188872508f604a41588375012600940d680dd005215145e488a1098e34dc043818b01ce00b425984b5041a1c542b281890c350206032802100160c4401280c880cb00a403286690cda13ec0a94065805213ec01480250042002c06e8c9f00da0de403280810193135406c4081805200d400584a9010200a401a84a10042002c0d680dd0192050446e8d428103020443540c9801620242a24065835a1dac38d80c900ca1e7417a8c87076d019666e868f017234d46318c8700c9042642c80fb811e149404340dd80520084017880a818336e4438408580ea369a03cc65d196500a603c8029069e) (ReplayFast.packedGroup 6 0x400781fb058613ec14a8071005100460bf806f00161c7c017811b0002003c233866d0b06011400882e5106a061445088d510d6121408684e700c62d9c3b6875b0ec21f3419c806901d2069c6d74069801e07b42238c8880c70004007829502bd00060078001023e01a401b8063193e0b0c03a8d63015613ac4a282070a0e353c30682ef184a0bdc026898080c700040348085089a018c04180b5017605ca05ac00100d205dc152800f0dfa248432c877a81631dac303877502d1020e031876b010a01a4005871f010611ac46a8c7d0161020e034868f001e002c65881211b4619d42c589351a6a00340418a9c810b01a4000800b0e3e136c031876b010a160c3ea810311aa052c47785a10162055430580b481630c34044408580d219e4000868f001e014c0c084af093605f404282b900ee19841dd408580d200040078053030212bc24d8177102901a60008173000201a4042812500c61dac01e800f058607ec08f80ef017626844d48207069614243258671019a1dec05889f881771dac303877505de01345e7408580d201c4000800b0e3e003c07580630ed6021433685830faa01142748c5d058e06ec0da88d519160acc3e681d719e6105444b8937196a0ce4644843306ea02ec018844702220bbc04b40bb886a003c0058291061a269440d83b30f32329a042c00100d202140f240838ed6181c3cc877503be194c4ca8413133501a6005871f0d1e003c33c806903f6327c16184fb031601b40be898301c21abc250866d0eda03f4122875a80d319e4000800b0e3e1a3c031876b02fe346405c88550cda160c6908793051623546458cad116e24dc399872f0ec20b8c224406398be0006000800f0016018c2268069193e01d403684eb128a139c2838d4f124e1824198814b0eda0712034c00100c6002c38f868f00d20c3c3b58d3518fa020c15286c30f2617743998149124609740a5846a8107002c18786ef010632dc491873280d30004005871f0d1e01a43778c7d09d901a60008063089a22ac4568c8b1a5e11ac6588da300da162c657812a80c70004007806309f60a3a031c00109b619e4005871f0d1e018c187876b02fe24d442a809d054a022446a40638002136c33c800b0e3e138c37788ab1916348449a401981de049a000c163005e002c08d8019061e1dac0008c9f024a01b406f400182c6002c031800b0e3e058c075816f00320c3c69a876b005e1a3c0078cb11b4619d42c580691242059c40f8a9d0516131c15984e71a2200043158a7080d31dac303877502e900660b1800b0e3e003c099801903f6327c161812500da02ec336810f00d2268419886fd035e05743b3833906bd01a605d8c9f00da049432e800b0e3e1a3c3b6860700d21aec234866d006a139c0948c4b17a22f3464587e3110501a605d800f058607ec37f8189096e00b403480e083131bfc303876d024a00d42848d7d02d312445e7410f8016046c185837b03e102ee00782c30d1e141c090867509d61bc403d807d0fb6203a00cc16300160064031c4670cda241402282e511a900660b180eb1962368c00c816900c5006633a800b0e3e05bc0998163001e2a7437e800d0ee20062031c12100161c7c0b180eb02de04cc32e802f02361a3c007876d0c0e018c35e86bb0536131c67d80bb1afa301c0ca8c0d088e1ff45d340bb81d609e413b810f0312111c12c40638c0e1db4658806d024203ac0318061095a32542488a0c80c71bfc38186f30c0e1db40908cb101d601c46b380f50dae35f403184c719f614ec54d8b3b132e239405d883480c703ac0318381141905be017811b0af9058e005811b0e3e058c187876b01721e4c399892b0b322ada0b1c00b0e3e04cc05c405d890e01744e6412782de106429b40f3801e049c0d0408583ce05ca007c00f010a002c07980450cda160c1058c8d018103ce005800f010a0dfc17b80f2826b13243ce841f125d03ce0f5833f0cda160c6a3820a801f002c057800f03d60dfc3b5820c817b074c6ba408580160dfc00580af03d6003c3b5820d067e00940428135017a20240bf817301b633c4470828b18c2058a06dc1210162315a05ec00b03d60cfc057800f0ed60834658806d127632d43af86310f9a036c15a87451142219c658817f0ba205cc27380bd01e9036e0908c5701b612a2042c00b015e07ac007876b041a32c4036867502420cfc01288ab01e635cc49d8cb50ebe18c43e6874518ae141c6b8832d148a02c4042420d861e362c164400f801602bc314862b06fe003c16488ab1ae61d1464f833f00da16ea007c00b015e195c007804b041e1f54106420f801602bc1bf862b0c5232c419f850700da26343a2400f801602bc1bf86570c5618a4012820f1962003419f87010d1e19d403686eb196a0acc49b89311ae633cc144800f0d11083e250820d801602bc106876b0b060d9a106c00b015e0dfc32b86550c5200944908c75113a2424105c0af067e160c65a401180de0042103c68f0e020d720d9c6a50de61ba437587cd1342139c37a81b302f9081639487270b59001e6298c51040a001c0178c5f0cae240a102c04300de081408c868d0bb61aaa102c1fd0d5618e441a413382361e4c3dd81ad06f60c2c148846480331cec0498c5f0e8e15d42bc8071026605941028767026600bc005820711f2046c32e80710d1e))) (q (q (ReplayFast.packedGroup 6 0x1b2c00e8cf90e920c0200cc001007e0d0c331800f0aea000c039803b08ea1c9419c832b0086161c08c830505fe0074183874901ea06fc00c887110fa04f40ab81d7008a3354487816d009b26842ce404580020a4c346815f050e06bc21983a30c0e22242258bfe8033000414985871ae6322c48a815f177605b40d78da303e6164a007c001007e0d0c3928339008604640378019001e366a01fc0010086161c08c803f02b621e4218893510da1d6449d802f0c6a18ec3b087670eda04ec0d686fc807f0004001833906861c9449a80eb1b3a002e000802f008604640d6884d08ce346a001c0010232000c01f800b068a0a8c562403f8002000c25085870ed6169c02f88ee8017000400180430b0e046400582a302b5002e000803f06720d0c3928d9d00020d0c19c800b00061844690830511aa0dd43468073052632b4143403f8002000c0218587023207e443e815b0002002c19c83430e4a184406283008063169c18387670eda01e2005c0010006010c2548d2108ce1572001c0010b0e04640058003004a0d145628d5111de011438d876b0392169415a84f519ba181403981c70acd000e000800b0086161c08c803f008a1c6c3b58657000601341c280530672056c43c8d51086222dc477893b0e6a336439785a5196a0c1c0188c6313a6181433683d7013e029427a856080a7011401f8657009a002c00186110f5e190c52e404d80021dac1a180bc8007000432b876b0e36161c18880c90026248c495800319aa32dc06e86110f5e21d419c86430e19011600582b6807f24d4005c0010086161c08c802f001600941a28095158a21f443c84311ae621b445b893b007e31b409f80450346069c0d683070e361dac22b889b18c60f62022c001005e010c08c8c6d027e068c0d381ad060e1ec447d403f80020d142c380930eb200e631a8cb480170004037802f0086161c08c800b00721c6c3b586570022004c0078307007e0ce40ad8c6d10f2068c45b89d30e5d00fe187830713a20bfc00b812f0c8611d4269857e8073000401785870232006400780390e3e008a01cc00102323704392831f003a0bfc19c815b10fa367c33a84f50731008e000802f0b0e04641a189e102b631b4183887d0862068c0d385971276111c31a8dab07b21db43d840198002198c0178587023206b414b813b18da21ac43883390686335442c8725064a023c18284c7002e11d2009c0010232073409f4011800200bc08c81ad05ea34ec09d400f80020e141a1871f10c9002e000806f0b0e30b4009800b0ed602e42ee81491b461c2405b8d788017000426a8c2d005e010c2c38117017206b43a4873d144a31b2000c011001e002c64f8075015625146a78609024a13ac283846709ce039c000866d003223540a588e5044a14da00cc00b0022003c64f807501560494275850700da070a00ac4df0afd002e00a800100161a3400c8023094613a42ed84fc8047006400a800f02e601fc006804d016606dc17789a0803301a400ac011001e005401f80e701da07b400c81c1088e08f430280230b06128c0c64023802232c40908da30cea162c01c8d67089e128401140399962368c2c5867502420c4c01c403f802a002c38f8001001e006403980450942014c233866d0b0613a404e82c7036a23540a582b303ae32b4472868d0a9200fc19d85390a7a1a7c30486071aca111c6bd4053808a128400c8015002200040058cb10242368c33a858b001a01b42278053004701b4005871f0002003c0f6844700461dac32b80bd0fda083419c892b06ea34bc2168caf134101160078073002a002c38f8063008a19b42c184a309d20b1c24181b5056623540a581d719e623bc68b80c7134206bc19c82e880c7006400a8001001632c40908da30cea162c1cc806d062600e4029c0530ed6195c3f682090355014e30480110076198c2bc809b0822187c22c895900ce165201cc00b0e3e000400780230ed6195c05e820d06720dd40cf4023802200ec00786630af2026c20884590c9e008c07985cb0fb61ea44c8401980161c7c00084810ddd0056007817f0b06006401c8053094234840a588ef0b46169c30587670ed60052029c01102fe19b4233800b0e3e000415b876b0cae342c3f640398022135c0078053020a070407f80ad053e05ec0bc827b04ae12cc3d740198016046c38f80110002050c37782b703f222aa00ac9a119ba1ec4018882a802300540088063024a000400782c303f6002c346801901b600e401f806b096e0384139811480730004005804b18be139c01c401982e60056017801100c604940008295001e0b0c264807b0d1a01c400a808b10ba01f44768609003214fc273833a802b00440318125001e0b0c000800b01ce05344a284e70a0e140401f80151b6e13f203ec85310ba33543ab8919010501ee005871f00220004264897880c7018c00880eb00f6079c088809703c6012a03dc17300c700bc005811b002203ac0378001099201ec03e808b10a6215c42e8cd50eae21bc48c806318d6020e005871f0002003c0f684470d1a359421784290f9a268419c86f50eda24443ae407d852a000203dc00b0002004426481cb036100460078011010607ec16184fb09d6038403d807d09ca1bb43ee87db04a1020e0088069800205fc233866d0b060114014c09101810046008800b0236) (ReplayFast.packedGroup 6 0x6b400a837908ed0056000800f000600840d6802f068a161c636800100060342007c0010006161c161802300ea003c0a580270cce0d0c01c400f800600c4092800f11de0052013c00102963544333815900a2141c6cb40238002003c01a8dc1000600c40138071052a00bc0928587002a008c47781a7033a07bc283841c806b0004001800f0062009c0388295099200bc09282c30d62141c0a6808b10ae23cc00a40278062003c001802700ea0a9449a8c7d0d2e051c56380f100a21a1425b40278002003c3dd80310b0e01c40138161063e1d9c10081a7088e07d2013c001000615c4028802f001e1eec32e80310b0e0d0c38f803500c212b401d8649007e2f1c0ff84ff0bf217bc32e87bb005e018401d86510c9a1284038846f08d2009c361828b0046068c0d384470aa63224065823c807715643a5403580021c7c1a180030ae200bc01a8505007e156401d403f800219243918593178d00ee00080030ae200d4282800f00621eec02880710cba161c3a5857502ca164c3398a0880630004007800300621c941c2831f05fe0ce405487390ccd00c600080030152268c00cc9dd0ccd004e00080030ae202a2007c0010006161c007801300320a4c09280310072011c33388dd029610c4477894704a60ce40008003024a0b0c2c38caf1a2e06ba01cc579007601d41618d8900a2141c33a802701ca113c428812f025a07fc2024031835a01c401140198002003c001801900ea24d463e81470092109c02840198002161c0d6829100e20064011c001005e046409d88711092216447c808f0fc2021a00cc00100e200bc08c8dbb01f5004e000858706860c2c0e88874801f00040018587001e1c94009868d0152119c023866711aa23746568431128e094c19c8759056e184426b803b186200b418289430b9a038200bc1ef1b31004e000800f0006161c05484d50ae2199c15b803b00ea23540a584a1026221b447780310279003e0008003061621d44558c8b0017199c05440038002161c08c80430006002c1a281e1158a21f46a88d731916210c4778bbb001e1dac2d385a50a2e3332007c001012a024c33a88510d16010403982b502820a143cf828b1219002e00080030086161c08c800f0942002c38d876b0056169c47788f11aa21d5c45b8a1f02b6055c19c81d700260e142238429085a1f346a288d70c522744397804d0daa1b6c09787930f2e064c118401380020c440ee803918fa0222005c0010b0e000c00784a100860464009800b0e4a0e1418f82ff067200540b5815a801700040018587001e010c08c834302b621f46458bbb095a054400540158002161c2d385a3195e345c30287b10835002e00080030016004c02181190b0e0d0c0ad887d10b221e46798875060e1c7c1768375002a01cc6a888ef1ae6003c250804f1a2e04dc2ba8044802b01cc264801880270004001800b001e00b42c384a10086046400a8013089e01cc14980170672056c43e8d511ae6322c477815f064a143c42886930002161c6578d171342329c21781e903e6203a00bc0010016161c001800f00c2010c00980730942046400b8325113a0e9442788f3143e055c28781d710a200042c385a3195e18144d081af0d9607da00bc0010016003c00a804300261c9432d8304802b0004001811900de132407581ad1a71002e00085870006003c030804302321974039800b0f7605841a1871f02b621e4679887505da0c1c1ba84690e96008c32684ec8017000400784a10006010c005801318fa000468d80d909d21db40e740138002161c0d2400b81d6002c38f816e801f000400180430b0e0464007871b0ed600ac00b865700720e1400980150672056c43c8d51116e23bc39a872f03560c1c0e089d2802b00041c28043023200541838735124624ac6a88d2f143e055c2d2844703ae181c109401585fe239c394801500b5004e00080730cae046401784c901d6004c69c83070346274c00c8c850e5d00e632b879d05ea24a449589151a5e060c2d240178002003c015876b0006010c2c3811900e600fc1c28935005e005c19c815b10fa10c42cb893b0071005e000807300561dac38d8043023200bc00b8307027e004c0fe886a802f34d417f88e70e52005c0c98474807f00040ee8934805700042c38343061e07446ba400f8002000c02185870232003c0ad887d19162eec331867500a63624392885101ee1a4c01f8dc10af200aa01fc001008604642c3800f02b621f46b9803f00a6000c6458bbb0cea198c3928073064a2144349868b1b1203dc43c886d122a0cac149816d0af20a1c4d08575005604e4417813d0e8e1d240d4839f0746329c5d18d1f105900ae33a801d0056140c1cc4053800200fc00180430232161c007815b10fa3544446887919e6245442c832b0e3e21d4176830706160dd40398019009e04dc02981d901da35b2029c68d088e07041ea83d905161e4c06b87b0809f000438f81190b0e056c43c8cf305da0dd443a830b060e10c449d886d145e066431a87610eda1ec469e40458002111c0e083d514820a2c225815f06a9006601780eb009e111c02c400f80020ce41a187251b3a000401f8343001e198c01d84751ade000c039872506720cac2c38019071e0e44192880f113a33543ee83a5109e243c50f8bbb02da07cc33a8503194e06bc30a88510732)) (q (ReplayFast.packedGroup 6 0x195c38d80070586141c007833b0526132435681971225001e00080050006001c009800b0012188c61183851a2a02344e98001000a195c38d85870ed6320447b40098002001414980130f3a01cc34680030cae003c2c3876b002a002402584a10dba23bc47a814f122a00440cd85130d490026000800f000e004c001801501da1dac00282930f3a01cc34686570e3600dc021867509ce00340cd806510c20acc449800880170004001800b009612841a18013001e161c3b5801511ee05ac36e400b8002139c0398003001e161c046800103b203b400540078002001414a8007001e13242c384ad00c2004c3b5846901d627f465e8ae4802335cc48a815f06761a9a007c003102d001e00080050026195c001804b09ea13241898295007a153c321800f11a61e740c8892312522454003400f8002000c02584e7023a0d0c228808c801700040218054800b000400280930e36002c3b581c88017000400280250e021a3c00186750016003c46c850706fe1b9c37587cd056602640eb81db01c5003e0008003000a0d1400580250e021a3c33a800f001a1bac37387d71aae00446d185810f9a12840498c45148e33aa007c001000a078400582b50086000c007863101261c6c012804b09ce2074665838710c232b43a2837506f214ac3218920801719d400280250e021a3c00c8c570a0e229c25086e7001616043e68001000a024c1a280030ed6311449c8d2f00371b740464019800201c400786310cea001401287010d1e024c38d8003056a0064373800b01d61e7c43189090651006600082b50086009427384f5103a31fc0758d7f10c20194656828b05221d1468a892106ea0402008c00103c200dc00d8057058a0a7416782cd014e188c0de81b9086e29aa007c001000600140498171011900160008005001e199c0a588ef0b12004c04080010006004c007804b1a32139c3b584a3039d003e00780050586207a007c001000a000c00784a100261c6c3b4801905861a3c008801d0b12199c0a588ef0dba1f9200ec001058601d4001805111b219d40068107002e0d0c37880e505de18342128b62803300040028003001e004c3b4871b0586004400c86670b1219b464589370ec2308c3478da90f9a075400082910b12018425b84ef04e209ac1538aee80331a3c1618675001a229c37880010ad6112a008c0010d1e13ec2c386790d5e05f43368772801f0014009800118ae16240c58769024a1dd42778bca800b003c002801300221c0400c801d0002128424e814b11de161c3b5806109de31f46008bdb0a4e168200ec675001a2a7200cc00100260014001804b09ce003c0398587089a1dac000808d0dba2abc0cd40118026003c00880010ed2181c3ba801501da0bbc0358a0d022609bc0c3401180260014008800e802b000c04640118006012c3b4844d0c0e1dd405885f1179d0016000800f00e6000c07580050b1219b427481b503b20232002c00100260014347800f000619d40068a9d0ed212b42c386070eea004461180150de6042c04640158d1e03ac66b86eb084621044ec40119a6a1da40018799002236243298727002a13743e28c0d180617bc30e40158f3203ac2bd87c50462325450c401180020a443b4830d06f621d44558cb71ae6248c224854a800b00040218003002600142c4866d0182052c477876b016e169a002c0010026000c02584e70d1e003c0758073008619d41898503007a34d423a84dd0b0e001426785770b26368c00d801d003e194c0088701103e0acc06780c313ea255c5038861014614b420a811d140a022c1028c1f05220682008c0010ed6161c303877502522ff2007c00100e6010c0018015001e12842c38011001619b406980c08023000425086790d1e136c0018c4f0cba045c016807700220a2c08e871f06f60bb40a288ab02fa35cc0c740158002010c001800b0b1219b406088d5191632b445b893700261c6c3478679001e128405c88550ed632d43c9828b02a60ce439787331afe1124183837511cd004e0018c5e8023048c1018233082e1bb2007c0031a31002e00180f8801306cc32084e08007000408c85870006003c3b58011068a004c03a800b024a169c4778d5119aa1d5c013815b02b232d462282b3001218c41fe828880270004007876b0e3600440e483450006161c0548013024a0a542d3868d00e223bc6a88cd502b20cb41fc8284802700042c38003001e1dac38d8011039202a401281250b4e23bc0a587570a1e0ca42838d7080230004007802b1b121dac38d80030b0e004403a800b0026195c34681250b4e23bc47884cb116e014417a87350e5e1ee42fb8385060e02844e940138002000c0088075001e00ac6c4876b0b0e11342d388ef0296199c02880328017000c00584a10315002e000800f0ed6000c2c385a711de052c00540118002003c015876b0e36000c2c3811900260054346801109920e141618125052a12fc02e89a1091500560008013005e003c015876b0e36000c2c381190ae2005400c85a701be01744788307088e21b445b813b034607d406a879318c21ad439786070c5231e428386ae8033004c0018124802b0004038802f02320c440d68291117a037c0848870801f00040018119001e005400c8906802b0054007800300ea02bc6c4805118ae11a42fb4015801e024c0018021005e) (q (ReplayFast.packedGroup 3 0x315c250876b0035002e000800f0012002c0038021114e160462b84a1068a000c3b5808d03b61b740b581588017001c0028003001e317c32b81348013000400383450006010c0f082b5001e023403980ed017e218c1d2858702b1001e0008003000e01441618c570a0e229c25085810012308c007800b00ea005c00986090ed6009c0e2400b8002001c1618507000a003c19d80090d1a000c61188a70b02315c2508295099201c400986570ed6004435388f5126e243c36e8c4519aa07bc22387cd1aca10ba004c001000e141c1618051000a000c149800f0676004c32b879d001201d41b9868d1571002600280130f3a) (ReplayFast.packedGroup 1 0x8003000a001c23380470b1219b4014400780020024001800b000e2364057837f068a1c7c08e82ed102e22b469788a70b02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok506131 : (runProg 6 (evenMask 217) (s506131,get4 s506131 0) p506131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h44 h55 h59 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u123 := (R u59 Z2999 59)
  have u98 := (R Z5882 u34 34)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s506131 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3281,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z771,Z4880,Z771,Z771⟩,⟨Z1572,Z5857,Z1572,Z1572⟩,(R u109 Z2424 109)⟩,⟨⟨Z247,Z3430,Z247,Z247⟩,⟨(R u21 (R Z1044 u17 17) 21),Z5268,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,Z1788,(R u84 Z2667 84)⟩,⟨⟨Z390,Z3763,Z390,Z390⟩,⟨Z1285,Z5435,Z1285,Z1285⟩,(R u119 Z2019 119),(R u119 Z2868 119)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4570,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u21 Z1464 21),Z5697,(R u21 Z1464 21),(R u21 Z1464 21)⟩,Z2189,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z806,Z5062,Z806,Z806⟩,⟨Z1596,Z5879,Z1596,Z1596⟩,(R Z2484 u108 108)⟩,⟨⟨Z288,Z3524,Z288,Z288⟩,⟨Z1120,Z5312,Z1120,Z1120⟩,Z1818,Z2754⟩,⟨⟨(R u65 Z437 65),Z3831,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1322,Z5463,Z1322,Z1322⟩,Z2041,(R u113 Z2924 113)⟩,⟨⟨Z665,Z4763,Z665,Z665⟩,⟨Z1505,Z5740,Z1505,Z1505⟩,(R u44 (R Z2263 u42 42) 44),Z3185⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z5121,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1629,(R u113 Z2507 113)⟩,⟨⟨Z322,Z3606,Z322,Z322⟩,⟨(R u119 Z1174 119),Z5360,(R u119 Z1174 119),(R u119 Z1174 119)⟩,(R u109 Z1912 109),Z2784⟩,⟨⟨(R Z484 u42 42),Z3874,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u59 Z1356 59),Z5503,(R u59 Z1356 59),(R u59 Z1356 59)⟩,Z2057,(R u106 Z2984 106)⟩,⟨⟨Z711,Z4800,Z711,Z711⟩,⟨Z1531,Z5765,Z1531,Z1531⟩,(R u109 Z2322 109),Z3205⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3384,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1009 84),Z5213,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1656,(R u113 Z2555 113)⟩,⟨⟨Z350,Z3680,Z350,Z350⟩,⟨Z1235,Z5385,Z1235,Z1235⟩,(R u98 Z1969 98),(R u119 Z2831 119)⟩,⟨⟨(R u76 Z539 76),Z4318,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u84 Z1422 84),Z5643,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2078,(R u59 Z3023 59)⟩,⟨⟨Z741,Z4846,Z741,Z741⟩,⟨Z1553,Z5811,Z1553,Z1553⟩,(R u109 Z2363 109),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3285,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z775,Z4891,Z775,Z775⟩,⟨Z1576,Z5864,Z1576,Z1576⟩,(R u44 Z2453 44)⟩,⟨⟨Z269,Z3456,Z269,Z269⟩,⟨(R u21 (R Z1049 u17 17) 21),Z5286,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,Z1797,Z2675⟩,⟨⟨Z399,Z3771,Z399,Z399⟩,⟨Z1292,Z5443,Z1292,Z1292⟩,(R u119 Z2023 119),(R u119 Z2872 119)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4611,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1477,Z5712,Z1477,Z1477⟩,(R u59 Z2209 59),(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z35,Z3311,Z35,Z35⟩,⟨(R u76 Z810 76),Z5074,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1600,Z5884,Z1600,Z1600⟩,(R u49 Z2490 49)⟩,⟨⟨Z295,Z3557,Z295,Z295⟩,⟨(R Z1124 u85 85),Z5319,(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R u98 Z1845 98),Z2758⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1331,Z5477,Z1331,Z1331⟩,Z2045,(R u113 Z2939 113)⟩,⟨⟨Z683,Z4775,Z683,Z683⟩,⟨Z1514,Z5745,Z1514,Z1514⟩,(R u44 (R Z2267 u12 12) 44),Z3191⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,Z5147,Z934,Z934⟩,Z1636,(R u113 Z2512 113)⟩,⟨⟨Z326,Z3612,Z326,Z326⟩,⟨(R u20 Z1201 20),Z5365,(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z1940,(R u119 Z2816 119)⟩,⟨⟨(R u76 Z496 76),Z3884,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1370,Z5515,Z1370,Z1370⟩,Z2061,(R u106 Z2991 106)⟩,⟨⟨Z716,Z4809,Z716,Z716⟩,⟨Z1536,Z5775,Z1536,Z1536⟩,(R u109 Z2327 109),Z3209⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3390,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1013 84),Z5221,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u106 (R u98 Z1749 98) 106),Z2575⟩,⟨⟨Z355,Z3691,Z355,Z355⟩,⟨(R Z1259 u17 17),Z5392,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z1984,(R u119 Z2835 119)⟩,⟨⟨(R u76 Z545 76),Z4359,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u84 Z1431 84),Z5651,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2082,(R u59 Z3053 59)⟩,⟨⟨Z753,Z4854,Z753,Z753⟩,⟨Z1558,Z5827,Z1558,Z1558⟩,(R u45 Z2385 45),Z3269⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3291,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z781,Z4897,Z781,Z781⟩,⟨Z1580,Z5869,Z1580,Z1580⟩,Z2469⟩,⟨⟨Z273,Z3471,Z273,Z273⟩,⟨(R u21 Z1084 21),Z5290,(R u21 Z1084 21),(R u21 Z1084 21)⟩,Z1808,(R u113 Z2712 113)⟩,⟨⟨Z403,Z3811,Z403,Z403⟩,⟨Z1307,Z5451,Z1307,Z1307⟩,Z2032,Z2877⟩,⟨⟨(R u109 Z648 109),Z4683,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1486,Z5721,Z1486,Z1486⟩,(R Z2237 u108 108),Z3153⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3315,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨(R u76 Z814 76),Z5085,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1604,(R u49 Z2495 49)⟩,⟨⟨Z299,Z3564,Z299,Z299⟩,⟨Z1128,Z5325,Z1128,Z1128⟩,Z1851,Z2772⟩,⟨⟨Z455,Z3852,Z455,Z455⟩,⟨Z1337,Z5485,Z1337,Z1337⟩,Z2049,Z2968⟩,⟨⟨Z694,Z4782,Z694,Z694⟩,⟨Z1521,Z5749,Z1521,Z1521⟩,(R u109 Z2314 109),Z3197⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3337,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,Z5183,Z988,Z988⟩,Z1642,(R u113 Z2519 113)⟩,⟨⟨Z333,Z3620,Z333,Z333⟩,⟨(R u84 Z1215 84),Z5370,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u98 Z1957 98),(R u119 Z2820 119)⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,⟨Z1381,Z5573,Z1381,Z1381⟩,Z2065,(R u59 Z3008 59)⟩,⟨⟨Z721,Z4821,Z721,Z721⟩,⟨Z1544,Z5781,Z1544,Z1544⟩,(R u45 Z2338 45),(R Z3235 u55 55)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3417,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1017 84),Z5241,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u106 (R u98 Z1755 98) 106),(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨Z380,Z3726,Z380,Z380⟩,⟨Z1265,Z5408,Z1265,Z1265⟩,(R Z2003 u55 55),(R u119 Z2839 119)⟩,⟨⟨Z564,Z4398,Z564,Z564⟩,⟨(R u84 Z1438 84),Z5658,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2121 109),Z3089⟩,⟨⟨Z759,Z4858,Z759,Z759⟩,⟨Z1563,Z5831,Z1563,Z1563⟩,(R u109 Z2410 109),Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z801,Z4901,Z801,Z801⟩,⟨Z1591,Z5874,Z1591,Z1591⟩,Z2476⟩,⟨⟨Z281,Z3517,Z281,Z281⟩,⟨Z1116,Z5303,Z1116,Z1116⟩,(R Z1813 u97 97),Z2748⟩,⟨⟨(R u1 Z408 1),Z3817,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1318,Z5459,Z1318,Z1318⟩,Z2037,Z2893⟩,⟨⟨(R u109 Z659 109),Z4706,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1498 u85 85),Z5729,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u44 Z2247 44),Z3171⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u76 Z820 76),Z5098,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1610,(R u49 Z2500 49)⟩,⟨⟨Z309,Z3601,Z309,Z309⟩,⟨(R u119 Z1164 119),Z5349,(R u119 Z1164 119),(R u119 Z1164 119)⟩,(R u45 Z1873 45),Z2780⟩,⟨⟨(R Z480 u12 12),Z3856,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,Z2053,(R Z2972 u42 42)⟩,⟨⟨Z702,Z4793,Z702,Z702⟩,⟨Z1526,Z5757,Z1526,Z1526⟩,(R u109 Z2318 109),Z3201⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨(R u20 Z1002 20),Z5204,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1652,(R u113 Z2549 113)⟩,⟨⟨Z343,Z3647,Z343,Z343⟩,⟨(R u84 Z1225 84),Z5376,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z1965,(R u119 Z2827 119)⟩,⟨⟨(R Z535 u12 12),Z4030,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1391 u123 123),Z5624,(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2073,(R u59 Z3019 59)⟩,⟨⟨Z729,Z4835,Z729,Z729⟩,⟨Z1549,Z5793,Z1549,Z1549⟩,(R u109 Z2359 109),(R u119 Z3246 119)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3424,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1021 84),Z5254,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1770,(R u113 Z2617 113)⟩,⟨⟨Z384,Z3732,Z384,Z384⟩,⟨Z1277,Z5413,Z1277,Z1277⟩,(R u119 Z2011 119),(R Z2861 u55 55)⟩,⟨⟨(R u76 Z596 76),Z4446,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u21 Z1449 21),Z5675,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u106 (R u98 Z2179 98) 106),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z764,Z4865,Z764,Z764⟩,⟨Z1567,Z5837,Z1567,Z1567⟩,(R u109 Z2420 109),Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3282,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z772,Z4881,Z772,Z772⟩,⟨Z1573,Z5860,Z1573,Z1573⟩,Z2433⟩,⟨⟨Z262,Z3443,Z262,Z262⟩,⟨(R u21 (R Z1045 u17 17) 21),Z5272,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,Z1789,(R u84 Z2672 84)⟩,⟨⟨Z393,Z3765,Z393,Z393⟩,⟨Z1286,Z5438,Z1286,Z1286⟩,(R u119 Z2020 119),(R u119 Z2869 119)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4586,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u21 Z1465 21),Z5698,(R u21 Z1465 21),(R u21 Z1465 21)⟩,(R u59 (R u44 Z2197 44) 59),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3307,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z807,Z5071,Z807,Z807⟩,⟨Z1597,Z5880,Z1597,Z1597⟩,Z2485⟩,⟨⟨Z289,Z3525,Z289,Z289⟩,⟨Z1121,Z5315,Z1121,Z1121⟩,(R u44 Z1823 44),Z2755⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5465,Z1323,Z1323⟩,Z2042,(R u113 Z2927 113)⟩,⟨⟨Z671,Z4765,Z671,Z671⟩,⟨Z1510,Z5741,Z1510,Z1510⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44),Z3186⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3324,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5132,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1630,(R u113 Z2508 113)⟩,⟨⟨Z323,Z3608,Z323,Z323⟩,⟨(R u119 Z1175 119),Z5361,(R u119 Z1175 119),(R u119 Z1175 119)⟩,(R u109 Z1917 109),Z2785⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3875,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u59 Z1357 59),Z5504,(R u59 Z1357 59),(R u59 Z1357 59)⟩,Z2058,Z2985⟩,⟨⟨Z712,Z4801,Z712,Z712⟩,⟨Z1533,Z5766,Z1533,Z1533⟩,(R u109 Z2323 109),Z3206⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3385,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),Z5216,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1657,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z351,Z3688,Z351,Z351⟩,⟨Z1236,Z5386,Z1236,Z1236⟩,Z1970,(R u119 Z2832 119)⟩,⟨⟨(R u76 Z542 76),Z4338,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 Z1425 84),Z5644,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2079,(R u59 Z3024 59)⟩,⟨⟨Z742,Z4849,Z742,Z742⟩,⟨Z1554,Z5814,Z1554,Z1554⟩,(R u109 Z2364 109),Z3266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3286,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,Z4894,Z776,Z776⟩,⟨Z1577,Z5865,Z1577,Z1577⟩,(R u44 Z2454 44)⟩,⟨⟨Z270,Z3467,Z270,Z270⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,Z1798,Z2681⟩,⟨⟨Z400,Z3773,Z400,Z400⟩,⟨Z1294,Z5445,Z1294,Z1294⟩,Z2025,(R u119 Z2874 119)⟩,⟨⟨(R u45 Z622 45),Z4630,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1479,Z5713,Z1479,Z1479⟩,Z2230,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3312,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z5075,Z811,Z811⟩,⟨Z1601,Z5886,Z1601,Z1601⟩,(R u49 Z2491 49)⟩,⟨⟨Z296,Z3559,Z296,Z296⟩,⟨(R Z1125 u85 85),Z5322,(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R u98 Z1847 98),Z2759⟩,⟨⟨(R u65 Z447 65),Z3848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1332,Z5478,Z1332,Z1332⟩,Z2046,(R Z2942 u123 123)⟩,⟨⟨Z685,Z4779,Z685,Z685⟩,⟨Z1517,Z5746,Z1517,Z1517⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44),Z3193⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3330,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z967 84),Z5151,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1638,(R u113 Z2514 113)⟩,⟨⟨Z329,Z3613,Z329,Z329⟩,⟨(R u84 Z1209 84),Z5367,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z1946 u34 34),(R u119 Z2817 119)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3885,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1373,Z5527,Z1373,Z1373⟩,Z2062,Z2994⟩,⟨⟨Z717,Z4810,Z717,Z717⟩,⟨Z1538,Z5776,Z1538,Z1538⟩,(R u109 Z2328 109),Z3210⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3412,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1014 84),Z5236,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u98 Z1751 98),(R u59 (R u49 Z2577 49) 59)⟩,⟨⟨Z357,Z3692,Z357,Z357⟩,⟨(R Z1260 u17 17),Z5393,(R Z1260 u17 17),(R Z1260 u17 17)⟩,Z1995,(R u119 Z2836 119)⟩,⟨⟨(R u76 Z546 76),Z4370,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5652,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u109 (R u106 Z2110 106) 109),(R u59 (R u44 Z3055 44) 59)⟩,⟨⟨Z755,Z4855,Z755,Z755⟩,⟨Z1559,Z5828,Z1559,Z1559⟩,(R u45 Z2396 45),Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3293,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z786,Z4898,Z786,Z786⟩,⟨Z1584,Z5870,Z1584,Z1584⟩,Z2470⟩,⟨⟨Z275,Z3472,Z275,Z275⟩,⟨(R u21 Z1085 21),Z5298,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1809,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z404,Z3813,Z404,Z404⟩,⟨Z1314,Z5453,Z1314,Z1314⟩,Z2033,Z2880⟩,⟨⟨(R u109 Z651 109),Z4694,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R Z1494 u85 85),Z5724,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2238 u108 108) u123 123),Z3158⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z815 76),Z5086,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1605,(R u49 Z2496 49)⟩,⟨⟨Z300,Z3566,Z300,Z300⟩,⟨Z1129,Z5329,Z1129,Z1129⟩,(R u98 Z1856 98),Z2774⟩,⟨⟨Z459,Z3853,Z459,Z459⟩,⟨Z1338,Z5487,Z1338,Z1338⟩,Z2050,(R Z2969 u42 42)⟩,⟨⟨Z695,Z4784,Z695,Z695⟩,⟨Z1522,Z5750,Z1522,Z1522⟩,(R u109 Z2315 109),Z3198⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3372,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z998 20),Z5184,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1645,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨(R u84 Z1219 84),Z5371,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u98 Z1961 98),(R u119 Z2821 119)⟩,⟨⟨Z531,Z3994,Z531,Z531⟩,⟨Z1384,Z5574,Z1384,Z1384⟩,Z2066,(R u59 Z3015 59)⟩,⟨⟨Z722,Z4823,Z722,Z722⟩,⟨Z1546,Z5786,Z1546,Z1546⟩,(R u109 (R u106 Z2356 106) 109),(R u119 Z3239 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3418,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1018 84),Z5242,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u106 (R u98 Z1756 98) 106),(R u113 Z2604 113)⟩,⟨⟨Z381,Z3727,Z381,Z381⟩,⟨Z1267,Z5409,Z1267,Z1267⟩,(R u119 Z2006 119),Z2840⟩,⟨⟨(R u76 Z592 76),Z4402,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5659,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u109 Z2122 109),Z3091⟩,⟨⟨Z760,Z4860,Z760,Z760⟩,⟨Z1564,Z5834,Z1564,Z1564⟩,(R u109 Z2411 109),Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3298,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z802 u12 12),Z4902,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1592,Z5875,Z1592,Z1592⟩,Z2481⟩,⟨⟨Z282,Z3519,Z282,Z282⟩,⟨Z1117,Z5304,Z1117,Z1117⟩,(R Z1814 u97 97),Z2749⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1319,Z5460,Z1319,Z1319⟩,Z2038,(R u59 (R u49 Z2895 49) 59)⟩,⟨⟨(R u109 Z660 109),Z4722,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1499 u85 85),Z5730,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u44 Z2248 44),Z3173⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3320,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u76 Z821 76),Z5101,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1616,(R u49 Z2502 49)⟩,⟨⟨Z317,Z3602,Z317,Z317⟩,⟨(R u119 Z1165 119),Z5352,(R u119 Z1165 119),(R u119 Z1165 119)⟩,(R u109 Z1899 109),Z2781⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3857,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u59 Z1345 59),Z5500,(R u59 Z1345 59),(R u59 Z1345 59)⟩,Z2054,(R u106 Z2975 106)⟩,⟨⟨Z705,Z4794,Z705,Z705⟩,⟨Z1528,Z5762,Z1528,Z1528⟩,(R u109 Z2319 109),Z3202⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3378,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z1003 20),Z5206,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1653,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨Z347,Z3649,Z347,Z347⟩,⟨(R u84 Z1226 84),Z5377,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1966,(R u119 Z2828 119)⟩,⟨⟨(R Z536 u12 12),Z4038,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1392 u123 123),Z5629,(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2074,(R u59 Z3020 59)⟩,⟨⟨Z730,Z4838,Z730,Z730⟩,⟨Z1550,Z5804,Z1550,Z1550⟩,(R u109 (R u106 Z2360 106) 109),(R u119 Z3252 119)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3425,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1022 84),Z5260,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1771,(R u20 Z2646 20)⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨Z1280,Z5415,Z1280,Z1280⟩,(R u119 Z2013 119),(R Z2864 u55 55)⟩,⟨⟨(R u76 Z597 76),Z4447,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u21 Z1452 21),Z5682,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u106 (R u98 Z2180 98) 106),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z767,Z4871,Z767,Z767⟩,⟨Z1568,Z5853,Z1568,Z1568⟩,(R u109 Z2421 109),Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,Z4889,Z773,Z773⟩,⟨Z1574,Z5861,Z1574,Z1574⟩,Z2435⟩,⟨⟨Z263,Z3452,Z263,Z263⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5280,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,Z1791,(R u84 Z2673 84)⟩,⟨⟨Z394,Z3767,Z394,Z394⟩,⟨Z1287,Z5439,Z1287,Z1287⟩,Z2021,(R u119 Z2870 119)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4602,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1474,Z5699,Z1474,Z1474⟩,(R u44 Z2198 44),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z808 76),Z5072,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1598,Z5881,Z1598,Z1598⟩,(R Z2486 u108 108)⟩,⟨⟨Z293,Z3553,Z293,Z293⟩,⟨Z1122,Z5316,Z1122,Z1122⟩,(R u44 Z1826 44),Z2756⟩,⟨⟨(R u65 Z441 65),Z3843,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z5472,Z1324,Z1324⟩,Z2043,(R u113 Z2928 113)⟩,⟨⟨Z674,Z4766,Z674,Z674⟩,⟨Z1511,Z5743,Z1511,Z1511⟩,(R u44 (R (R Z2265 u12 12) u42 42) 44),Z3188⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z897 20),Z5138,(R u20 Z897 20),(R u20 Z897 20)⟩,Z1634,(R u113 Z2510 113)⟩,⟨⟨Z324,Z3609,Z324,Z324⟩,⟨(R Z1176 u85 85),Z5363,(R Z1176 u85 85),(R Z1176 u85 85)⟩,(R Z1920 u97 97),Z2786⟩,⟨⟨(R u76 Z486 76),Z3880,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u59 Z1360 59),Z5506,(R u59 Z1360 59),(R u59 Z1360 59)⟩,Z2059,(R u106 Z2986 106)⟩,⟨⟨Z714,Z4802,Z714,Z714⟩,⟨Z1534,Z5767,Z1534,Z1534⟩,(R u109 Z2325 109),Z3207⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3386,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1011 84),Z5217,(R u84 Z1011 84),(R u84 Z1011 84)⟩,Z1658,(R u113 Z2557 113)⟩,⟨⟨Z352,Z3689,Z352,Z352⟩,⟨(R Z1256 u17 17),Z5387,(R Z1256 u17 17),(R Z1256 u17 17)⟩,Z1974,(R u119 Z2833 119)⟩,⟨⟨(R u76 Z543 76),Z4350,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5646,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2080,(R u59 Z3025 59)⟩,⟨⟨Z746,Z4850,Z746,Z746⟩,⟨Z1555,Z5815,Z1555,Z1555⟩,(R u109 Z2365 109),Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3287,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z777,Z4895,Z777,Z777⟩,⟨Z1578,Z5866,Z1578,Z1578⟩,Z2455⟩,⟨⟨Z271,Z3469,Z271,Z271⟩,⟨(R u21 Z1080 21),Z5288,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1799,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z401,Z3774,Z401,Z401⟩,⟨Z1295,Z5446,Z1295,Z1295⟩,Z2030,(R u119 Z2875 119)⟩,⟨⟨(R u45 Z628 45),Z4674,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1480,Z5717,Z1480,Z1480⟩,Z2233,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3313,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z812,Z5077,Z812,Z812⟩,⟨Z1602,Z5888,Z1602,Z1602⟩,(R u49 Z2492 49)⟩,⟨⟨Z297,Z3560,Z297,Z297⟩,⟨(R Z1126 u85 85),Z5323,(R Z1126 u85 85),(R Z1126 u85 85)⟩,(R u98 Z1848 98),Z2760⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1333,Z5480,Z1333,Z1333⟩,Z2047,Z2946⟩,⟨⟨Z688,Z4780,Z688,Z688⟩,⟨Z1518,Z5747,Z1518,Z1518⟩,(R u45 Z2309 45),Z3195⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3331,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z968 84),Z5155,(R u84 Z968 84),(R u84 Z968 84)⟩,Z1639,(R u113 Z2515 113)⟩,⟨⟨Z330,Z3615,Z330,Z330⟩,⟨(R u84 Z1213 84),Z5368,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1954,(R u119 Z2818 119)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3887,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1378,Z5540,Z1378,Z1378⟩,Z2063,(R u59 Z3005 59)⟩,⟨⟨Z718,Z4811,Z718,Z718⟩,⟨Z1541,Z5779,Z1541,Z1541⟩,(R u45 Z2331 45),Z3211⟩⟩,⟨⟨⟨Z194,Z3413,Z194,Z194⟩,⟨(R u84 Z1015 84),Z5238,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u106 (R u98 Z1752 98) 106),(R u59 (R u49 Z2589 49) 59)⟩,⟨⟨Z362,Z3696,Z362,Z362⟩,⟨(R Z1261 u17 17),Z5396,(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R Z1998 u55 55),(R u119 Z2837 119)⟩,⟨⟨(R u76 Z548 76),Z4374,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u84 Z1435 84),Z5654,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u109 (R u106 Z2115 106) 109),(R u59 (R u44 Z3058 44) 59)⟩,⟨⟨Z756,Z4856,Z756,Z756⟩,⟨Z1561,Z5829,Z1561,Z1561⟩,(R u45 Z2397 45),Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3295,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z792,Z4899,Z792,Z792⟩,⟨Z1587,Z5872,Z1587,Z1587⟩,Z2471⟩,⟨⟨Z276,Z3509,Z276,Z276⟩,⟨(R u21 Z1086 21),Z5300,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1811,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z405,Z3814,Z405,Z405⟩,⟨Z1315,Z5455,Z1315,Z1315⟩,Z2034,Z2886⟩,⟨⟨(R u109 Z653 109),Z4698,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R Z1495 u85 85),Z5727,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R Z2239 u108 108) u123 123),Z3163⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3317,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u76 Z816 76),Z5087,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1606,(R u49 Z2497 49)⟩,⟨⟨Z307,Z3598,Z307,Z307⟩,⟨(R u21 Z1143 21),Z5339,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u98 Z1857 98),Z2775⟩,⟨⟨Z465,Z3854,Z465,Z465⟩,⟨Z1339,Z5496,Z1339,Z1339⟩,Z2051,(R Z2970 u42 42)⟩,⟨⟨Z699,Z4788,Z699,Z699⟩,⟨Z1524,Z5751,Z1524,Z1524⟩,(R u109 Z2316 109),Z3199⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3373,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1000 20),Z5191,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1646,Z2522⟩,⟨⟨Z340,Z3644,Z340,Z340⟩,⟨(R u84 Z1220 84),Z5372,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u98 Z1962 98),(R u119 Z2822 119)⟩,⟨⟨(R Z533 u12 12),Z3998,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1389 u123 123),Z5577,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2067,(R u59 Z3016 59)⟩,⟨⟨Z723,Z4832,Z723,Z723⟩,⟨Z1547,Z5787,Z1547,Z1547⟩,(R u109 Z2357 109),Z3241⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3420,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1019 84),Z5244,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u98 (R Z1761 u97 97) 98),(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨Z382,Z3729,Z382,Z382⟩,⟨Z1273,Z5410,Z1273,Z1273⟩,(R u119 Z2009 119),Z2854⟩,⟨⟨(R u76 Z593 76),Z4410,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,(R u106 (R u98 Z2170 98) 106),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z761,Z4862,Z761,Z761⟩,⟨Z1565,Z5835,Z1565,Z1565⟩,(R u109 Z2412 109),Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3301,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z803 u12 12),Z5057,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1593,Z5876,Z1593,Z1593⟩,(R Z2482 u108 108)⟩,⟨⟨Z283,Z3521,Z283,Z283⟩,⟨Z1118,Z5310,Z1118,Z1118⟩,(R Z1815 u97 97),Z2750⟩,⟨⟨(R u1 Z420 1),Z3826,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1320,Z5461,Z1320,Z1320⟩,Z2039,(R u49 Z2902 49)⟩,⟨⟨(R u109 Z663 109),Z4752,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,Z5731,Z1500,Z1500⟩,(R u44 Z2250 44),Z3176⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3321,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z827,Z5103,Z827,Z827⟩,Z1622,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z320,Z3603,Z320,Z320⟩,⟨Z1172,Z5358,Z1172,Z1172⟩,(R u109 Z1905 109),Z2782⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3866,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1353,Z5501,Z1353,Z1353⟩,Z2055,(R u106 Z2978 106)⟩,⟨⟨Z708,Z4795,Z708,Z708⟩,⟨Z1529,Z5763,Z1529,Z1529⟩,(R u109 Z2320 109),Z3203⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3380,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1006 20),Z5209,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1654,(R u113 Z2553 113)⟩,⟨⟨Z348,Z3651,Z348,Z348⟩,⟨(R u84 Z1227 84),Z5378,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u98 Z1967 98),(R u119 Z2829 119)⟩,⟨⟨(R Z537 u12 12),Z4194,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1393 u123 123),Z5638,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2075,(R u59 Z3021 59)⟩,⟨⟨Z732,Z4841,Z732,Z732⟩,⟨Z1551,Z5807,Z1551,Z1551⟩,(R u109 (R u106 Z2361 106) 109),(R u119 Z3257 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3427,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1025 21),Z5264,(R u21 Z1025 21),(R u21 Z1025 21)⟩,Z1786,(R u84 Z2663 84)⟩,⟨⟨Z388,Z3758,Z388,Z388⟩,⟨Z1282,Z5416,Z1282,Z1282⟩,(R u119 Z2015 119),(R Z2865 u55 55)⟩,⟨⟨(R u76 Z602 76),Z4450,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u21 Z1455 21),Z5683,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u106 (R u98 Z2182 98) 106),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z768,Z4873,Z768,Z768⟩,⟨Z1569,Z5854,Z1569,Z1569⟩,(R u109 Z2422 109),Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3284,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,Z4890,Z774,Z774⟩,⟨Z1575,Z5863,Z1575,Z1575⟩,(R u44 Z2452 44)⟩,⟨⟨Z268,Z3454,Z268,Z268⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5282,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,Z1796,(R u84 Z2674 84)⟩,⟨⟨Z395,Z3769,Z395,Z395⟩,⟨Z1288,Z5442,Z1288,Z1288⟩,(R u119 Z2022 119),(R u119 Z2871 119)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4610,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1476,Z5708,Z1476,Z1476⟩,(R u59 (R u44 Z2199 44) 59),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3310,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u76 Z809 76),Z5073,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1599,Z5883,Z1599,Z1599⟩,(R Z2487 u108 108)⟩,⟨⟨Z294,Z3555,Z294,Z294⟩,⟨(R Z1123 u85 85),Z5318,(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R u44 Z1827 44),Z2757⟩,⟨⟨(R u65 Z443 65),Z3845,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1326,Z5476,Z1326,Z1326⟩,Z2044,(R u113 Z2937 113)⟩,⟨⟨Z682,Z4769,Z682,Z682⟩,⟨Z1512,Z5744,Z1512,Z1512⟩,(R u44 (R (R Z2266 u12 12) u42 42) 44),Z3189⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z920 84),Z5140,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1635,(R u113 Z2511 113)⟩,⟨⟨Z325,Z3610,Z325,Z325⟩,⟨(R u20 Z1193 20),Z5364,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z1924,(R u119 Z2815 119)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3881,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1368,Z5507,Z1368,Z1368⟩,Z2060,(R u106 Z2988 106)⟩,⟨⟨Z715,Z4808,Z715,Z715⟩,⟨Z1535,Z5774,Z1535,Z1535⟩,(R u109 Z2326 109),Z3208⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3388,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1012 84),Z5219,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z353,Z3690,Z353,Z353⟩,⟨(R Z1257 u17 17),Z5389,(R Z1257 u17 17),(R Z1257 u17 17)⟩,Z1977,(R u119 Z2834 119)⟩,⟨⟨(R u76 Z544 76),Z4358,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u84 Z1429 84),Z5650,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2081,Z3052⟩,⟨⟨Z751,Z4851,Z751,Z751⟩,⟨Z1556,Z5823,Z1556,Z1556⟩,(R u45 Z2384 45),Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3290,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,Z4896,Z780,Z780⟩,⟨Z1579,Z5867,Z1579,Z1579⟩,Z2459⟩,⟨⟨Z272,Z3470,Z272,Z272⟩,⟨(R u21 Z1083 21),Z5289,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1800,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z402,Z3810,Z402,Z402⟩,⟨Z1298,Z5450,Z1298,Z1298⟩,Z2031,(R u119 Z2876 119)⟩,⟨⟨Z639,Z4682,Z639,Z639⟩,⟨Z1485,Z5720,Z1485,Z1485⟩,(R (R Z2236 u108 108) u123 123),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z813,Z5078,Z813,Z813⟩,⟨Z1603,Z5890,Z1603,Z1603⟩,(R u49 Z2493 49)⟩,⟨⟨Z298,Z3561,Z298,Z298⟩,⟨(R Z1127 u85 85),Z5324,(R Z1127 u85 85),(R Z1127 u85 85)⟩,Z1850,Z2763⟩,⟨⟨(R u65 Z452 65),Z3850,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,Z5483,Z1335,Z1335⟩,Z2048,(R Z2967 u42 42)⟩,⟨⟨Z692,Z4781,Z692,Z692⟩,⟨Z1519,Z5748,Z1519,Z1519⟩,(R u109 Z2313 109),Z3196⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z5180,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1640,(R u113 Z2517 113)⟩,⟨⟨Z332,Z3618,Z332,Z332⟩,⟨(R u84 Z1214 84),Z5369,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u98 Z1956 98),(R u119 Z2819 119)⟩,⟨⟨(R u106 Z504 106),Z3888,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1379,Z5541,Z1379,Z1379⟩,Z2064,(R u59 Z3006 59)⟩,⟨⟨Z719,Z4812,Z719,Z719⟩,⟨Z1542,Z5780,Z1542,Z1542⟩,(R u45 Z2333 45),(R u59 Z3218 59)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3415,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1016 84),Z5239,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u106 (R u98 Z1753 98) 106),(R u59 (R u49 Z2590 49) 59)⟩,⟨⟨Z368,Z3725,Z368,Z368⟩,⟨Z1262,Z5405,Z1262,Z1262⟩,(R Z2001 u55 55),(R u119 Z2838 119)⟩,⟨⟨Z557,Z4386,Z557,Z557⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5655,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u109 (R u106 Z2116 106) 109),(R u44 Z3064 44)⟩,⟨⟨Z758,Z4857,Z758,Z758⟩,⟨Z1562,Z5830,Z1562,Z1562⟩,(R u109 Z2409 109),Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z799 u12 12),Z4900,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1590,Z5873,Z1590,Z1590⟩,Z2475⟩,⟨⟨Z277,Z3512,Z277,Z277⟩,⟨Z1096,Z5302,Z1096,Z1096⟩,(R Z1812 u97 97),Z2734⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,⟨Z1317,Z5456,Z1317,Z1317⟩,Z2035,Z2892⟩,⟨⟨(R u109 Z654 109),Z4699,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1497 u85 85),Z5728,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R (R Z2240 u108 108) u123 123),Z3169⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z819,Z5091,Z819,Z819⟩,Z1609,(R u49 Z2499 49)⟩,⟨⟨Z308,Z3599,Z308,Z308⟩,⟨Z1163,Z5341,Z1163,Z1163⟩,(R Z1869 u108 108),Z2776⟩,⟨⟨Z476,Z3855,Z476,Z476⟩,⟨Z1340,Z5497,Z1340,Z1340⟩,Z2052,(R Z2971 u42 42)⟩,⟨⟨Z700,Z4790,Z700,Z700⟩,⟨Z1525,Z5752,Z1525,Z1525⟩,(R u109 Z2317 109),Z3200⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1001 20),Z5197,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1648,(R u49 Z2527 49)⟩,⟨⟨Z341,Z3645,Z341,Z341⟩,⟨(R u84 Z1221 84),Z5374,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u98 Z1963 98),(R u119 Z2823 119)⟩,⟨⟨(R Z534 u12 12),Z4027,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1390 u123 123),Z5622,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2071,(R u59 Z3018 59)⟩,⟨⟨Z724,Z4833,Z724,Z724⟩,⟨Z1548,Z5791,Z1548,Z1548⟩,(R u109 Z2358 109),(R u119 Z3245 119)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1020 84),Z5253,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1765,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨Z383,Z3730,Z383,Z383⟩,⟨Z1274,Z5411,Z1274,Z1274⟩,Z2010,Z2856⟩,⟨⟨(R u76 Z594 76),Z4422,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1448,Z5661,Z1448,Z1448⟩,(R u106 (R u98 Z2171 98) 106),(R Z3100 u123 123)⟩,⟨⟨Z762,Z4863,Z762,Z762⟩,⟨Z1566,Z5836,Z1566,Z1566⟩,(R u109 Z2419 109),Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3302,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z804 76),Z5058,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1594,Z5877,Z1594,Z1594⟩,(R Z2483 u108 108)⟩,⟨⟨Z287,Z3522,Z287,Z287⟩,⟨Z1119,Z5311,Z1119,Z1119⟩,(R Z1817 u97 97),Z2753⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5462,Z1321,Z1321⟩,Z2040,(R u59 (R u49 Z2908 49) 59)⟩,⟨⟨(R u109 Z664 109),Z4755,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,Z5739,Z1503,Z1503⟩,(R u44 Z2259 44),Z3181⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3322,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5109,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1627,(R u113 Z2506 113)⟩,⟨⟨Z321,Z3604,Z321,Z321⟩,⟨(R u119 Z1173 119),Z5359,(R u119 Z1173 119),(R u119 Z1173 119)⟩,(R u109 Z1906 109),Z2783⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3868,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u59 Z1354 59),Z5502,(R u59 Z1354 59),(R u59 Z1354 59)⟩,Z2056,Z2979⟩,⟨⟨Z709,Z4798,Z709,Z709⟩,⟨Z1530,Z5764,Z1530,Z1530⟩,(R u109 Z2321 109),Z3204⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3382,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1008 84),Z5211,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1655,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨Z349,Z3677,Z349,Z349⟩,⟨Z1232,Z5382,Z1232,Z1232⟩,(R u98 Z1968 98),(R u119 Z2830 119)⟩,⟨⟨Z538,Z4270,Z538,Z538⟩,⟨(R u20 Z1399 20),Z5640,(R u20 Z1399 20),(R u20 Z1399 20)⟩,Z2077,(R u59 Z3022 59)⟩,⟨⟨Z735,Z4844,Z735,Z735⟩,⟨Z1552,Z5808,Z1552,Z1552⟩,(R u109 (R u106 Z2362 106) 109),(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3428,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u21 Z1038 21),Z5266,(R u21 Z1038 21),(R u21 Z1038 21)⟩,Z1787,(R u84 Z2664 84)⟩,⟨⟨Z389,Z3759,Z389,Z389⟩,⟨Z1283,Z5434,Z1283,Z1283⟩,Z2016,(R u119 Z2867 119)⟩,⟨⟨(R u76 Z603 76),Z4458,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u21 Z1458 21),Z5695,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R (R u106 Z2185 106) u108 108),(R u45 Z3108 45)⟩,⟨⟨Z770,Z4878,Z770,Z770⟩,⟨Z1570,Z5855,Z1570,Z1570⟩,(R u109 Z2423 109),Z3280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p506131 ok506131)
