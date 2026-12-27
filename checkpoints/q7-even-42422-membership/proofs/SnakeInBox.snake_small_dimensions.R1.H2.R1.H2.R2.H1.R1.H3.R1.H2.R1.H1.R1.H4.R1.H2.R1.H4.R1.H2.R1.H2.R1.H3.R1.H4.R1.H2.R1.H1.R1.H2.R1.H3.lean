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
private def s529061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419347121) (lf 57349) (lf 57349)) (node (lf 18143888187405) (lf 3293473) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543157) (lf 9298275985030361579536) (lf 4362543157) (lf 4362543157)) (node (lf 53331750395921) (lf 7896107289032050409536) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 122891) (lf 136905775440087) (lf 122891) (lf 122891)) (node (lf 53328528793617) (lf 3195235) (lf 53328528793617) (lf 53328528793617)) (node (lf 106115557138589) (lf 7600923336363444011038) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108003719927611542) (lf 8855446074954330406990) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 113811198713999) (lf 139104664527037) (lf 113811198713999) (lf 113811198713999)) (node (lf 163831125229612) (lf 1008895937332641822) (lf 163831125229612) (lf 163831125229612)) (node (lf 96716463925156082222497824) (lf 8855364991469339918380) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 6510321745)) (node (node (lf 10182836931262867980292) (lf 141304224686305) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6863008549520194945170) (lf 6420178585559972954128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1044949476249747592) (lf 7084387492795500675124) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16712081641))) (node (node (node (lf 1204359) (lf 16577896691) (lf 1204359) (lf 1204359)) (node (lf 103914654638221) (lf 3227955) (lf 103914654638221) (lf 103914654638221)) (node (lf 3959840795) (lf 9371729701549977747484) (lf 3959840795) (lf 3959840795)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 24740957888517) (lf 8121147509) (lf 24740957888517) (lf 24740957888517)) (node (lf 123705863954577) (lf 3285391) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244527) (lf 9371873817837565493278) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 9298276029010826690656) (lf 1810643) (lf 1810643))) (node (node (lf 44532435656719) (lf 141304358985919) (lf 44532435656719) (lf 44532435656719)) (node (lf 130304812884133) (lf 837768497676632116) (lf 130304812884133) (lf 130304812884133)) (node (lf 141300197630113) (lf 7896026214343152943150) (lf 141300197630113) (lf 141300197630113)) (lf 9445746397716005126304)) (node (node (lf 10256632915856606773254) (lf 3227907) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996995733) (lf 7600842263873569800208) (lf 103915996995733) (lf 103915996995733)) (node (lf 13758980237) (lf 9150512901047276126260) (lf 13758980237) (lf 13758980237)) (lf 13429788193594314358860))) (node (node (node (lf 1220741) (lf 13724936103172250681444) (lf 1220741) (lf 1220741)) (node (lf 34636831121423) (lf 3408193) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026781) (lf 7896134290838605381660) (lf 35738222026781) (lf 35738222026781)) (node (lf 8855446076609906966728) (lf 8855365006862502707272) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 95118293082253) (lf 1153058410180968632) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148121765) (lf 3309943) (lf 12148121765) (lf 12148121765)) (node (lf 96114251527134608856891438) (lf 9297942734051098345516) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 8389402717) (lf 1933420) (lf 8389402717) (lf 8389402717))) (node (node (lf 114908697043081) (lf 70927023841345) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015105872015) (lf 1135012667535679552) (lf 105015105872015) (lf 105015105872015)) (node (lf 47834058006599) (lf 9298023799943902789678) (lf 47834058006599) (lf 47834058006599)) (lf 1892515)) (node (node (lf 118209782145171) (lf 3260685) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930803) (lf 9371765723749927010320) (lf 34638441930803) (lf 34638441930803)) (node (lf 5302214727) (lf 9298023804341949300790) (lf 5302214727) (lf 5302214727)) (lf 9298240007368016167116))) (node (node (node (lf 13356032135) (lf 69827109511223) (lf 13356032135) (lf 13356032135)) (node (lf 105014032031887) (lf 3293521) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 7379481342685233922078) (lf 68723570745373) (lf 68723570745373)) (node (lf 134155184259220) (lf 8265105227498765598796) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 43432789794823) (lf 68727329366077) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515687) (lf 810737552788455440) (lf 1515687) (lf 1515687)) (node (lf 140200551866527) (lf 7600923344060025405484) (lf 140200551866527) (lf 140200551866527)) (lf 6510338127)) (node (node (lf 3422740499) (lf 70926084087873) (lf 3422740499) (lf 3422740499)) (node (lf 12953460881) (lf 1080981565829988419) (lf 12953460881) (lf 12953460881)) (node (lf 127008023044231) (lf 9298122879135705120814) (lf 127008023044231) (lf 127008023044231)) (lf 974951)) (node (node (lf 2080612379) (lf 3326229) (lf 2080612379) (lf 2080612379)) (node (lf 100617327796375) (lf 7896134284241535614992) (lf 100617327796375) (lf 100617327796375)) (node (lf 999912930287337614) (lf 9372026953419035902006) (lf 999912930287337614) (lf 999912930287337614)) (lf 1648386740367179822)))) (node (node (node (node (lf 90119) (lf 1153054011597586640) (lf 90119) (lf 90119)) (node (lf 51129237020685) (lf 3424553) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622839) (lf 9150296715071022415900) (lf 16711622839) (lf 16711622839)) (node (lf 62127843385361) (lf 8855355995265201438784) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 10403045515) (lf 135805995245751) (lf 10403045515) (lf 10403045515)) (node (lf 53330676293661) (lf 3342691) (lf 53330676293661) (lf 53330676293661)) (node (lf 103915996946589) (lf 7527172388865490616350) (lf 103915996946589) (lf 103915996946589)) (node (lf 8120885321) (lf 9372062995410194464846) (lf 8120885321) (lf 8120885321))) (node (node (lf 96217938911367) (lf 9445872513900345131196) (lf 96217938911367) (lf 96217938911367)) (node (lf 163831125229578) (lf 900814494413422636) (lf 163831125229578) (lf 163831125229578)) (node (lf 106115691421873) (lf 9150548925446248644652) (lf 106115691421873) (lf 106115691421873)) (lf 70925010214945)) (node (node (lf 12147925139) (lf 141303956119745) (lf 12147925139) (lf 12147925139)) (node (lf 8929061901273685835922) (lf 6420241635954756255760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13758980235) (lf 8855274923874838855732) (lf 13758980235) (lf 13758980235)) (lf 16846266603))) (node (node (node (lf 1335443) (lf 16846348531) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 3359031) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399648923) (lf 9297969746852769595420) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709085573265) (lf 9372026958916594040896) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 80999653353768227677749252) (lf 141303956300021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15100813469) (lf 3482023) (lf 15100813469) (lf 15100813469)) (node (lf 69823350956087) (lf 8855446048566051340318) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827027) (lf 9372063014101892137072) (lf 1827027) (lf 1827027))) (node (node (lf 82209907356971112272592904) (lf 140204578889919) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1062952877965025444) (lf 918834384642531382) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 9445602264933595480224) (lf 7084387489496965791790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 942181)) (node (node (lf 10256777044239291965446) (lf 3293443) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702322573461) (lf 9371729694952907980816) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306960662733) (lf 9150593965840568942644) (lf 130306960662733) (lf 130306960662733)) (lf 13429788191944442740780))) (node (node (node (lf 1543626759) (lf 13724936101522781798452) (lf 1543626759) (lf 1543626759)) (node (lf 86441664369572614550765582) (lf 3162439) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33539064438813) (lf 8855401011470265925660) (lf 33539064438813) (lf 33539064438813)) (node (lf 8855446076609906933904) (lf 8265105225299742343240) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 112711552966797) (lf 16980598971) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419399) (lf 3219847) (lf 11745419399) (lf 11745419399)) (node (lf 96114251522628260181950494) (lf 7084360466799689891884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1843421)) (node (node (lf 114909770817673) (lf 70927023743073) (lf 114909770817673) (lf 114909770817673)) (node (lf 855780697969049742) (lf 1008918477656555596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 98531217821735768226848834) (lf 8855337970971087274030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1089999768121016482)) (node (node (lf 10134659209) (lf 3211535) (lf 10134659209) (lf 10134659209)) (node (lf 65424633258007) (lf 9298023783451228373008) (lf 65424633258007) (lf 65424633258007)) (node (lf 114912858300615) (lf 9150503894947532996662) (lf 114912858300615) (lf 114912858300615)) (lf 9298226494919463764140))) (node (node (node (lf 4899086345) (lf 113039213253971786519593046) (lf 4899086345) (lf 4899086345)) (node (lf 122608365592719) (lf 3227993) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919622172) (lf 8264925058224903012382) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7986667543) (lf 8855446073854818779212) (lf 7986667543) (lf 7986667543))) (node (node (lf 81605370723237347941498886) (lf 141304224768237) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515685) (lf 900809545336029200) (lf 1515685) (lf 1515685)) (node (lf 140200551768223) (lf 9150449846254446313516) (lf 140200551768223) (lf 140200551768223)) (lf 15101321423)) (node (node (lf 14161191059) (lf 116061638510494949099438144) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1117015863829921888) (lf 1466419) (lf 1466419)) (node (lf 1035945575462789254) (lf 9371954891426951331886) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577798375)) (node (node (lf 10671595675) (lf 3277079) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322663) (lf 9298086833846011674640) (lf 135802505322663) (lf 135802505322663)) (node (lf 62127843434573) (lf 9150449853951027707962) (lf 62127843434573) (lf 62127843434573)) (lf 1648386739695894574)))) (node (node (node (node (lf 548875) (lf 1153054011328954544) (lf 548875) (lf 548875)) (node (lf 85837127663781805736230924) (lf 3244331) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581241) (lf 7084324429206577840156) (lf 1581241) (lf 1581241)) (node (lf 101553901283135817486237712) (lf 8265069192104676802624) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 15944059559947) (lf 9372063017957968363734) (lf 15944059559947) (lf 15944059559947)) (node (lf 10625756967207516225564) (lf 3244397) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7084401006900703232156) (lf 9298059819944828796958) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 189124053827670) (lf 9371954913417183887446) (lf 189124053827670) (lf 189124053827670))) (node (node (lf 7600770206283894702214) (lf 9445872510601273245884) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7315365933) (lf 837765199141748782) (lf 7315365933) (lf 7315365933)) (node (lf 141300197744825) (lf 9298239971626505338924) (lf 141300197744825) (lf 141300197744825)) (lf 141302345490593)) (node (node (lf 1482901) (lf 9482770506747171569856) (lf 1482901) (lf 1482901)) (node (lf 64325524299827) (lf 7895981161854204739600) (lf 64325524299827) (lf 64325524299827)) (node (lf 1053955576194228362) (lf 9371810779537410097204) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68727060930661))) (node (node (node (lf 1409359877) (lf 16309182643) (lf 1409359877) (lf 1409359877)) (node (lf 8117288054694580748428) (lf 3326269) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844221082) (lf 8855301932278463594524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 114912724066449) (lf 7600977402648716738632) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 81000834017453136196747268) (lf 141303956299961) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15101075617) (lf 3277173) (lf 15101075617) (lf 15101075617)) (node (lf 34638576148511) (lf 9372026940224896368670) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 1212436) (lf 1728715) (lf 1728715))) (node (node (lf 97316511015053) (lf 9445881521099733975230) (lf 97316511015053) (lf 97316511015053)) (node (lf 8707709976289488437388) (lf 864793393975787578) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15369609417) (lf 9297996778346138517550) (lf 15369609417) (lf 15369609417)) (lf 942147)) (node (node (lf 14429642899) (lf 3375365) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 7896017190651223769104) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832738445) (lf 9372026952319524274228) (lf 14832738445) (lf 14832738445)) (lf 132507057873069))) (node (node (node (lf 9597689991) (lf 16980582645) (lf 9597689991) (lf 9597689991)) (node (lf 88521357582479) (lf 3293511) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 9298167905236374257692) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728659) (lf 9150593976835685220424) (lf 1728659) (lf 1728659))) (node (node (lf 7527046286980976582794) (lf 16846315707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 303113) (lf 3359103) (lf 303113) (lf 303113)) (node (lf 140200686117047) (lf 7896026213243641315372) (lf 140200686117047) (lf 140200686117047)) (lf 1810637)) (node (node (lf 7674638247921714299016) (lf 70926889590881) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7583703057) (lf 963883580894396494) (lf 7583703057) (lf 7583703057)) (node (lf 98531217821735768159698950) (lf 9371864819434403758126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906709733)) (node (node (lf 10805747849) (lf 3326223) (lf 10805747849) (lf 10805747849)) (node (lf 101717107957911) (lf 7896107262643771342864) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609573945487) (lf 9150548930943806783542) (lf 122609573945487) (lf 122609573945487)) (lf 8523751503))) (node (node (node (lf 1122437) (lf 113039213253971785714155574) (lf 1122437) (lf 1122437)) (node (lf 8191210140627843104910) (lf 3359067) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472891) (lf 9371729702649489375262) (lf 139101174472891) (lf 139101174472891)) (node (lf 135804116164759) (lf 9298239989218691383372) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 87420906365067) (lf 139105067180221) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450121) (lf 1080953530431176720) (lf 1450121) (lf 1450121)) (node (lf 9371810785588751483038) (lf 7896107278036934131756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17114587351)) (node (node (lf 12013756563) (lf 141304359002337) (lf 12013756563) (lf 12013756563)) (node (lf 11289920815357227335731) (lf 6346382602065745772560) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436416009) (lf 9372080992216517935150) (lf 5436416009) (lf 5436416009)) (lf 15503777959)) (node (node (lf 10671579283) (lf 3490077) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 9371909838938003128336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 44535523123217) (lf 8855355991966666555450) (lf 44535523123217) (lf 44535523123217)) (lf 8657969257)))) (node (node (node (node (lf 1138821) (lf 7852679219) (lf 1138821) (lf 1138821)) (node (lf 103914386186389) (lf 3375405) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638710399027) (lf 9297933718055750565916) (lf 34638710399027) (lf 34638710399027)) (node (lf 114912858317001) (lf 8265105220901695832128) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 42332338626565) (lf 9372063017957162926262) (lf 42332338626565) (lf 42332338626565)) (node (lf 123705863954589) (lf 3162479) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298010295745849426076) (lf 9371864810638310735902) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 614427) (lf 9372062999808240975958) (lf 614427) (lf 614427))) (node (node (lf 7600842271574514024582) (lf 8658083903) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 1080959579020197934) (lf 103915728511117) (lf 103915728511117)) (node (lf 141300197728441) (lf 7896017207143898185774) (lf 141300197728441) (lf 141300197728441)) (lf 141302345375905)) (node (node (lf 30238650327059) (lf 3162371) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447603) (lf 6862972500923845558288) (lf 103916265447603) (lf 103916265447603)) (node (lf 12249124504285601153036) (lf 8855355988668131672116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129722466349))) (node (node (node (lf 1122437) (lf 68727329415221) (lf 1122437) (lf 1122437)) (node (lf 8117414157133615890572) (lf 3277119) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1126003273486450842) (lf 7896125283639350624284) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 132506252353737) (lf 9150503904843137646664) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 112709673787531) (lf 9445854497302812360888) (lf 112709673787531) (lf 112709673787531)) (node (lf 1368227) (lf 3211639) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 7527055302971760164908) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 1540156) (lf 1663131) (lf 1663131))) (node (node (lf 97317584773263) (lf 2105473) (lf 97317584773263) (lf 97317584773263)) (node (lf 516143) (lf 1008911880586788928) (lf 516143) (lf 516143)) (node (lf 1876173) (lf 7896071250339426730030) (lf 1876173) (lf 1876173)) (lf 1990885)) (node (node (lf 12282159239) (lf 3383707) (lf 12282159239) (lf 12282159239)) (node (lf 9002857885867424759956) (lf 7379517363785671557136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436465223) (lf 9371783759039157452854) (lf 5436465223) (lf 5436465223)) (lf 139104396091597))) (node (node (node (lf 11208351879) (lf 16980549813) (lf 11208351879) (lf 11208351879)) (node (lf 122606352326799) (lf 3178833) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311901) (lf 7084324430306089467934) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007261) (lf 7896134317226884448332) (lf 2007261) (lf 2007261))) (node (node (lf 43431850270727) (lf 68727732084845) (lf 43431850270727) (lf 43431850270727)) (node (lf 860169) (lf 3211649) (lf 860169) (lf 860169)) (node (lf 105015911309471) (lf 7084387488397454164012) (lf 105015911309471) (lf 105015911309471)) (lf 14832738461)) (node (node (lf 1204243) (lf 70926889394241) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1080977167783411779) (lf 16174686383) (lf 16174686383)) (node (lf 127008023060679) (lf 9150512897748741242926) (lf 127008023060679) (lf 127008023060679)) (lf 1941733)) (node (node (lf 101165808402580) (lf 3195157) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802102669463) (lf 7896125277042280857616) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191291231262545068174) (lf 9150593966940080570422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523669551))) (node (node (node (lf 1646729) (lf 136905775538359) (lf 1646729) (lf 1646729)) (node (lf 18144022470673) (lf 3473761) (lf 18144022470673) (lf 18144022470673)) (node (lf 103916399599773) (lf 7600878300367170224158) (lf 103916399599773) (lf 103916399599773)) (node (lf 135804116066455) (lf 8855401038958056620110) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 96216999387271) (lf 141304224653533) (lf 96216999387271) (lf 96216999387271)) (node (lf 1908873) (lf 1008895937198424092) (lf 1908873) (lf 1908873)) (node (lf 35738356260897) (lf 9298077842039919706156) (lf 35738356260897) (lf 35738356260897)) (lf 17114587295)) (node (node (lf 10182836931262867980292) (lf 141304358904033) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816619602099) (lf 7600761199080276983824) (lf 102816619602099) (lf 102816619602099)) (node (lf 128107132035271) (lf 7896026217641687826484) (lf 128107132035271) (lf 128107132035271)) (lf 15638257865)) (node (node (lf 12550627467) (lf 3522847) (lf 12550627467) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 9371954874934276915216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53331750395977) (lf 9298239979323086733370) (lf 53331750395977) (lf 53331750395977)) (lf 111225898279994892218925104))))) (node (node (node (node (node (lf 90117) (lf 132507057660081) (lf 90117) (lf 90117)) (node (lf 33537319477269) (lf 3326241) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416639157) (lf 9372062961325334003728) (lf 12416639157) (lf 12416639157)) (node (lf 62127843418129) (lf 8265042170506912530496) (lf 62127843418129) (lf 62127843418129))) (node (node (lf 9597722763) (lf 136905775308983) (lf 9597722763) (lf 9597722763)) (node (lf 53330676293663) (lf 3228003) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557073053) (lf 8855301933377975222302) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108007568553853078) (lf 9150593980134220103758) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 96217938911371) (lf 139104664395965) (lf 96217938911371) (lf 96217938911371)) (node (lf 163830319906826) (lf 1080953531370700830) (lf 163830319906826) (lf 163830319906826)) (node (lf 96718788228421268288241696) (lf 9150512896649229615148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8657838161)) (node (node (lf 1243022086335799300) (lf 141304224555201) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 8929061901273753084066) (lf 7600770206279531741200) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1663051) (lf 7527109350565335220276) (lf 1663051) (lf 1663051)) (lf 16175145161))) (node (node (node (lf 1335431) (lf 16846332147) (lf 1335431) (lf 1335431)) (node (lf 121506840682637) (lf 3277107) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559987) (lf 6715425576528734748700) (lf 105016045559987) (lf 105016045559987)) (node (lf 132505178595529) (lf 9298167925027583557696) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 42333143932933) (lf 8658034807) (lf 42333143932933) (lf 42333143932933)) (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244511) (lf 8855401012569777553438) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 9372063005305799114848) (lf 1810635) (lf 1810635))) (node (node (lf 44532435656717) (lf 141304358953183) (lf 44532435656717) (lf 44532435656717)) (node (lf 130303739076749) (lf 918833290969448500) (lf 130303739076749) (lf 130303739076749)) (node (lf 7121298999747529801888) (lf 8264961095818015064110) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1153045214564843680)) (node (node (lf 10256777031044682629126) (lf 3252619) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702859460787) (lf 8264925050528321617936) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832771277) (lf 8855401024664405458996) (lf 14832771277) (lf 14832771277)) (lf 13429788193594314358828))) (node (node (node (lf 1351813) (lf 112434676557187077582389300) (lf 1351813) (lf 1351813)) (node (lf 34636696838159) (lf 3506497) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311931) (lf 8855364982673246896156) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265082710607389065360) (lf 9150512912042392404040) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 112710479126669) (lf 8523849851) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148056197) (lf 3342711) (lf 12148056197) (lf 12148056197)) (node (lf 96114251527134608856891422) (lf 9371729710346070769708) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6510321693) (lf 1998964) (lf 6510321693) (lf 6510321693))) (node (node (lf 97317584773261) (lf 70927023808625) (lf 97317584773261) (lf 97317584773261)) (node (lf 104465417232550) (lf 927851485340483656) (lf 104465417232550) (lf 104465417232550)) (node (lf 43435608825863) (lf 9371810776238875213870) (lf 43435608825863) (lf 43435608825863)) (lf 1990891)) (node (node (lf 118208171532423) (lf 3293453) (lf 118208171532423) (lf 118208171532423)) (node (lf 34638307680295) (lf 7896071233846752313360) (lf 34638307680295) (lf 34638307680295)) (node (lf 6375989319) (lf 7600959378354602573878) (lf 6375989319) (lf 6375989319)) (lf 9298240007368016167084))) (node (node (node (lf 1122313) (lf 66528440148023) (lf 1122313) (lf 1122313)) (node (lf 105014031999119) (lf 3342673) (lf 105014031999119) (lf 105014031999119)) (node (lf 95507501207548606221221916) (lf 7527055295275178770462) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367))) (node (node (lf 43433863667727) (lf 114852675792889672658288700) (lf 43433863667727) (lf 43433863667727)) (node (lf 1368201) (lf 810727102260609040) (lf 1368201) (lf 1368201)) (node (lf 105015642808479) (lf 7896071249239915102252) (lf 105015642808479) (lf 105015642808479)) (lf 8523620447)) (node (node (lf 10134659219) (lf 116061638510497148659695712) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1117010366271782998) (lf 16174817457) (lf 16174817457)) (node (lf 1035945575865450695) (lf 9371909855430677545006) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 843847)) (node (node (lf 3959660571) (lf 3162391) (lf 3959660571) (lf 3959660571)) (node (lf 135801968418983) (lf 8265069165716397735952) (lf 135801968418983) (lf 135801968418983)) (node (lf 1712209) (lf 9372080996614564446262) (lf 1712209) (lf 1712209)) (lf 1648379043114500142)))) (node (node (node (node (lf 155655) (lf 1153054011597586608) (lf 155655) (lf 155655)) (node (lf 85835946946058649289785356) (lf 3522857) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953526453) (lf 9371657643955939688476) (lf 12953526453) (lf 12953526453)) (node (lf 62128917192721) (lf 9298077853035035983936) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 13624270987) (lf 140204310323415) (lf 13624270987) (lf 13624270987)) (node (lf 53330676293649) (lf 3539301) (lf 53330676293649) (lf 53330676293649)) (node (lf 139100905971885) (lf 7600959365160463040542) (lf 139100905971885) (lf 139100905971885)) (node (lf 8120967241) (lf 8855446079352376918102) (lf 8120967241) (lf 8120967241))) (node (node (lf 113811198697607) (lf 9445872513900345000124) (lf 113811198697607) (lf 113811198697607)) (node (lf 1417261) (lf 918828887084392492) (lf 1417261) (lf 1417261)) (node (lf 106115691421857) (lf 8855446056262632734764) (lf 106115691421857) (lf 106115691421857)) (lf 106390194929471084095471648)) (node (node (lf 10537312389) (lf 141303419248833) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 7084324422609508073488) (lf 1482805) (lf 1482805)) (node (lf 15772278987) (lf 9150422829054728552500) (lf 15772278987) (lf 15772278987)) (lf 15906726091))) (node (node (node (lf 729663413244969092) (lf 16577880275) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 121508719730837) (lf 3178813) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393267) (lf 8264961085922410414108) (lf 138001394393267) (lf 138001394393267)) (node (lf 132505178595473) (lf 9298276011418640646208) (lf 132505178595473) (lf 132505178595473))) (node (node (lf 81000833945388945089052676) (lf 136905775554793) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 123708011454621) (lf 3178869) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356146207) (lf 9150593953745941037086) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827019) (lf 9372081028500401651824) (lf 1827019) (lf 1827019))) (node (node (lf 82209907429036952849055752) (lf 140204310257855) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1062946280693858444) (lf 1008906383028650038) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9445602264933327044768) (lf 8264979110216524578862) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 827459)) (node (node (lf 84023517546408279781031942) (lf 3318163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 6715425569931664982032) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510062301325) (lf 9298167918430513791028) (lf 121510062301325) (lf 121510062301325)) (lf 110016824881924623227781164))) (node (node (node (lf 4764852231) (lf 13724936103172250566708) (lf 4764852231) (lf 4764852231)) (node (lf 88521357615255) (lf 3211591) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 9150548916650155622428) (lf 68723570860077) (lf 68723570860077)) (node (lf 8855446076609772716176) (lf 8855401035659521736776) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 6346382602072256233604) (lf 17114816755) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503581351) (lf 3391869) (lf 15503581351) (lf 15503581351)) (node (lf 106115691405495) (lf 7527082324569524437036) (lf 106115691405495) (lf 106115691405495)) (lf 15101305037)) (node (node (lf 114910844690577) (lf 70927023743041) (lf 114910844690577) (lf 114910844690577)) (node (lf 104465350049934) (lf 1080976071694614604) (lf 104465350049934) (lf 104465350049934)) (node (lf 98530627489893313900199942) (lf 9371846805035894243374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876069)) (node (node (lf 12416376981) (lf 3244303) (lf 12416376981) (lf 12416376981)) (node (lf 65425170161687) (lf 9371810759746200797200) (lf 65425170161687) (lf 65425170161687)) (node (lf 114912858300559) (lf 8855364996966898057270) (lf 114912858300559) (lf 114912858300559)) (lf 9298240007367613317292))) (node (node (node (lf 9731907719) (lf 113039213253971786519593014) (lf 9731907719) (lf 9731907719)) (node (lf 7010483411371519295630) (lf 3277145) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714816837451367415836) (lf 8855220868584682405918) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 65426780905495) (lf 9150593979034708475980) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 81605370723245044590043146) (lf 141304224768189) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1351817) (lf 927831143100301328) (lf 1351817) (lf 1351817)) (node (lf 7084410014100092207262) (lf 9298023798844391161900) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17114603743)) (node (node (lf 10403111059) (lf 116061638501487749844697152) (lf 10403111059) (lf 10403111059)) (node (lf 32439284441139) (lf 1135030262339436640) (lf 32439284441139) (lf 32439284441139)) (node (lf 1035945575865442438) (lf 9298239972726016966702) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15638257863)) (node (node (lf 10537361555) (lf 3293463) (lf 10537361555) (lf 10537361555)) (node (lf 135802505322647) (lf 8265105194513416765456) (lf 135802505322647) (lf 135802505322647)) (node (lf 44535523155985) (lf 9298023806540972556346) (lf 44535523155985) (lf 44535523155985)) (lf 1974385)))) (node (node (node (node (lf 548883) (lf 9445818463007429755056) (lf 548883) (lf 548883)) (node (lf 88521223397517) (lf 3260715) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 7379472334386467536924) (lf 16711688377) (lf 16711688377)) (node (lf 101553901350691461298487312) (lf 8855365002464456196160) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 42332338626571) (lf 9372063017957968363702) (lf 42332338626571) (lf 42332338626571)) (node (lf 10625756967207516225552) (lf 3260781) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9298023808194401697964) (lf 8265060166213724373022) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 189124053745736) (lf 9298239994716249522262) (lf 189124053745736) (lf 189124053745736))) (node (node (lf 7600842263877932630150) (lf 2089087) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7315234829) (lf 918829992434565166) (lf 7315234829) (lf 7315234829)) (node (lf 106115691323553) (lf 9372026947921477763116) (lf 106115691323553) (lf 106115691323553)) (lf 141302345474257)) (node (node (lf 12147990677) (lf 9482770506746634698944) (lf 12147990677) (lf 12147990677)) (node (lf 29140480991253) (lf 8264916043329066860560) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679437) (lf 7600959377255090946100) (lf 1679437) (lf 1679437)) (lf 62129722662989))) (node (node (node (lf 1409392645) (lf 2007157) (lf 1409392645) (lf 1409392645)) (node (lf 8117414157133615939732) (lf 3162431) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1126004373065261234) (lf 9298023790048298139676) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 132506252353741) (lf 7896125307828606435400) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 81000834017453136398098436) (lf 141303956283625) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 123708011454609) (lf 3309941) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576082975) (lf 6715398563727063498796) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056403) (lf 1228822) (lf 2056403) (lf 2056403))) (node (node (lf 114908697059469) (lf 1153061709118423230) (lf 114908697059469) (lf 114908697059469)) (node (lf 1433647) (lf 900822190994817082) (lf 1433647) (lf 1433647)) (node (lf 13758963845) (lf 9371783754641110941742) (lf 13758963845) (lf 13758963845)) (lf 1594336947097862210)) (node (node (lf 10671546503) (lf 3391749) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 8264952072126085890064) (lf 134702859460757) (lf 134702859460757)) (node (lf 15906480269) (lf 9298276004821570879540) (lf 15906480269) (lf 15906480269)) (lf 139104127639757))) (node (node (node (lf 10134560903) (lf 16712114405) (lf 10134560903) (lf 10134560903)) (node (lf 105014166282391) (lf 3342663) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723839311925) (lf 9298239962830412316700) (lf 68723839311925) (lf 68723839311925)) (node (lf 14430134419) (lf 9150666034429723279432) (lf 14430134419) (lf 14430134419))) (node (node (lf 7527046286980775231620) (lf 16846250171) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466993) (lf 3383707) (lf 466993) (lf 466993)) (node (lf 140200686117039) (lf 8264961094718503436332) (lf 140200686117039) (lf 140200686117039)) (lf 2072797)) (node (node (lf 7674638256168252850316) (lf 70926889590849) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 963883575726948419) (lf 11879702701) (lf 11879702701)) (node (lf 118211393167559) (lf 7896134300734210031662) (lf 118211393167559) (lf 118211393167559)) (lf 16443580645)) (node (node (lf 12416458901) (lf 3408145) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669491) (lf 8265042144118633463824) (lf 135802102669491) (lf 135802102669491)) (node (lf 113813078204559) (lf 9298122883533751631926) (lf 113813078204559) (lf 113813078204559)) (lf 8523751471))) (node (node (node (lf 13490004101) (lf 113039213249465437307715638) (lf 13490004101) (lf 13490004101)) (node (lf 8191210140627843072142) (lf 3318163) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 7084360459103108497438) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804653068487) (lf 9372026965513663807564) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 96216999387275) (lf 141304224719085) (lf 96216999387275) (lf 96216999387275)) (node (lf 1908913) (lf 774704902311346204) (lf 1908913) (lf 1908913)) (node (lf 9371810785588483047582) (lf 7896125292435443646508) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14967038111)) (node (node (lf 14161436819) (lf 141304358969585) (lf 14161436819) (lf 14161436819)) (node (lf 11289920813158069854226) (lf 6641530507245635469328) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14027399367) (lf 7084369478396991160372) (lf 14027399367) (lf 14027399367)) (lf 1108013067185733798)) (node (node (lf 10671579275) (lf 3522845) (lf 10671579275) (lf 10671579275)) (node (lf 9076653869361651925142) (lf 8855446040869469945872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62128917192783) (lf 9371864826031473524794) (lf 62128917192783) (lf 62128917192783)) (lf 8657969233)))) (node (node (node (node (lf 1204357) (lf 7986896947) (lf 1204357) (lf 1204357)) (node (lf 103914386186381) (lf 3440941) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228358203) (lf 6862972507520915324956) (lf 4228358203) (lf 4228358203)) (node (lf 123709085573325) (lf 8855401031261475225664) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 24740957921293) (lf 9372058511608756486326) (lf 24740957921293) (lf 24740957921293)) (node (lf 10805829777) (lf 3211631) (lf 10805829777) (lf 10805829777)) (node (lf 9298023808193998979228) (lf 7896134291938117009438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1007643) (lf 9150666047623862812768) (lf 1007643) (lf 1007643))) (node (node (lf 1187857) (lf 8523800639) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 1144009973803499566) (lf 130304812916909) (lf 130304812916909)) (node (lf 106115557105825) (lf 9371756733043346669614) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214564942032)) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740181) (lf 7084333429808762830864) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432139) (lf 7896134304032744914996) (lf 14027432139) (lf 14027432139)) (lf 68726792429645))) (node (node (node (lf 10000375941) (lf 68727597867061) (lf 10000375941) (lf 10000375941)) (node (lf 1302559) (lf 3326271) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 8265060165114212745244) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709085524113) (lf 9371864833728054919240) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 95118293049483) (lf 1153058410315284664) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466531) (lf 3228023) (lf 1466531) (lf 1466531)) (node (lf 69823216672815) (lf 7600842279266732589100) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056347) (lf 1556542) (lf 2056347) (lf 2056347))) (node (node (lf 114909770817679) (lf 70927023841401) (lf 114909770817679) (lf 114909770817679)) (node (lf 385039) (lf 1080969474624847936) (lf 385039) (lf 385039)) (node (lf 1679493) (lf 8265006131814288850990) (lf 1679493) (lf 1679493)) (lf 1876131)) (node (node (lf 14429905047) (lf 3178765) (lf 14429905047) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 7896026197850478526480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535523106831) (lf 7896071254737473241142) (lf 44535523106831) (lf 44535523106831)) (lf 139104396091565))) (node (node (node (lf 13355835527) (lf 9298276040563618513076) (lf 13355835527) (lf 13355835527)) (node (lf 122608365609119) (lf 3211601) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 9150359766565317345310) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810581) (lf 8855365009061525962828) (lf 1810581) (lf 1810581))) (node (node (lf 25840603766799) (lf 70926889558125) (lf 25840603766799) (lf 25840603766799)) (node (lf 89464347826477860477239304) (lf 3244417) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 140200551866551) (lf 8855274919476792344620) (lf 140200551866551) (lf 140200551866551)) (lf 16980353181)) (node (node (lf 1543675923) (lf 70926621089889) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 1117005968225271886) (lf 12953460909) (lf 12953460909)) (node (lf 118210990497927) (lf 9371873826633658515502) (lf 118210990497927) (lf 118210990497927)) (lf 2007269)) (node (node (lf 101165137297544) (lf 3227925) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642841255) (lf 8265060158517142978576) (lf 105015642841255) (lf 105015642841255)) (node (lf 936862535504150670) (lf 9298167919530025418806) (lf 936862535504150670) (lf 936862535504150670)) (lf 6912860207))) (node (node (node (lf 1138699) (lf 140204444672231) (lf 1138699) (lf 1138699)) (node (lf 35736342749213) (lf 3514795) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 7896026205547059920926) (lf 139100906021037) (lf 139100906021037)) (node (lf 1108007568553951430) (lf 9150548944137946316878) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 113809185431687) (lf 141304224653501) (lf 113809185431687) (lf 113809185431687)) (node (lf 8560118009300832780424) (lf 1116978477548462108) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 70922862583869) (lf 9371864818334892130348) (lf 70922862583869) (lf 70922862583869)) (lf 9371954918370892693662)) (node (node (lf 1243008891726479364) (lf 141304224751857) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 100617462112403) (lf 7895909104260166680592) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912455614601) (lf 8264961099116549947444) (lf 114912455614601) (lf 114912455614601)) (lf 16175145189)) (node (node (lf 6862900449933387776138) (lf 3178785) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825655861) (lf 9150666003643397701648) (lf 3825655861) (lf 3825655861)) (node (lf 62127843418185) (lf 9372026955618059157562) (lf 62127843418185) (lf 62127843418185)) (lf 141303419347177))))) (node (node (node (node (node (lf 155653) (lf 141303419314385) (lf 155653) (lf 155653)) (node (lf 33537319477261) (lf 3178789) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526455) (lf 6420178592157042720796) (lf 12953526455) (lf 12953526455)) (node (lf 62128917192777) (lf 9298059838636526469184) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 10403029131) (lf 140204310421719) (lf 10403029131) (lf 10403029131)) (node (lf 35736342732817) (lf 3260771) (lf 35736342732817) (lf 35736342732817)) (node (lf 139101174472877) (lf 9150449838557864919070) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510272585) (lf 9150666037728258162766) (lf 6510272585) (lf 6510272585))) (node (node (lf 113810124955787) (lf 139104127525053) (lf 113810124955787) (lf 113810124955787)) (node (lf 1342104577880981514) (lf 864785697394393132) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 96718788228421268288176160) (lf 8265105209906579554348) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 6510223393)) (node (node (lf 10537312403) (lf 141303956250849) (lf 10537312403) (lf 10537312403)) (node (lf 8929043885775664726162) (lf 8264852992934283558928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5302231115) (lf 7896044232040197341236) (lf 5302231115) (lf 5302231115)) (lf 16712016073))) (node (node (node (lf 1204363) (lf 16443662547) (lf 1204363) (lf 1204363)) (node (lf 121508719763613) (lf 3309875) (lf 121508719763613) (lf 121508719763613)) (node (lf 105016045559963) (lf 6862999529118679597084) (lf 105016045559963) (lf 105016045559963)) (node (lf 114912858284177) (lf 9371954901322555981888) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 42334217674757) (lf 8658034805) (lf 42334217674757) (lf 42334217674757)) (node (lf 10805813393) (lf 3342703) (lf 10805813393) (lf 10805813393)) (node (lf 69823350956091) (lf 9150548917749667250206) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 9372081019704308629600) (lf 2056413) (lf 2056413))) (node (node (lf 44533509398541) (lf 141304358953151) (lf 44533509398541) (lf 44533509398541)) (node (lf 130304812884109) (lf 963869287243235380) (lf 130304812884109) (lf 130304812884109)) (node (lf 9445602264933595545776) (lf 8855256906177794457646) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1153045214430625952)) (node (node (lf 10256777044239291965458) (lf 3260675) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 99517816152213) (lf 8855220860888101011472) (lf 99517816152213) (lf 99517816152213)) (node (lf 15906513101) (lf 9298122882434240004148) (lf 15906513101) (lf 15906513101)) (lf 13429734148748914294828))) (node (node (node (lf 1105927) (lf 13724936103172250681396) (lf 1105927) (lf 1105927)) (node (lf 86441664234464075638292494) (lf 3522881) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 33539064504365) (lf 9150512887853136592924) (lf 33539064504365) (lf 33539064504365)) (node (lf 8855378520966094717072) (lf 9298086864632337252424) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 112711552868493) (lf 17114833147) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 3449251) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96114251527134608856825886) (lf 6715425585324827770924) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241755165) (lf 2015350) (lf 6241755165) (lf 6241755165))) (node (node (lf 114909770817677) (lf 70927023808609) (lf 114909770817677) (lf 114909770817677)) (node (lf 96768768655502) (lf 1008916278633300040) (lf 96768768655502) (lf 96768768655502)) (node (lf 47833655336967) (lf 7527172397661583638574) (lf 47833655336967) (lf 47833655336967)) (lf 1925283)) (node (node (lf 7896026205551422750854) (lf 3326221) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680279) (lf 8265006115321614434320) (lf 34638307680279) (lf 34638307680279)) (node (lf 5302181903) (lf 7896125297933001785398) (lf 5302181903) (lf 5302181903)) (lf 8855504637150434525356))) (node (node (node (lf 1140924421) (lf 69826975260727) (lf 1140924421) (lf 1140924421)) (node (lf 122606218043535) (lf 3178841) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919687724) (lf 7600842271570151194654) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7986667591) (lf 9150548943038434689100) (lf 7986667591) (lf 7986667591))) (node (node (lf 81604190059559036492267526) (lf 114852675792889672121417788) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1908903) (lf 819744752043212816) (lf 1908903) (lf 1908903)) (node (lf 140200551833775) (lf 8265006130714777223212) (lf 140200551833775) (lf 140200551833775)) (lf 8523604047)) (node (node (lf 10403094675) (lf 116061638510497148659695680) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1117010363385823299) (lf 16174686353) (lf 16174686353)) (node (lf 963883583378350214) (lf 8855446057362144362542) (lf 963883583378350214) (lf 963883583378350214)) (lf 843815)) (node (node (lf 2080595979) (lf 3211543) (lf 2080595979) (lf 2080595979)) (node (lf 135801968418967) (lf 8855364976076177129488) (lf 135801968418967) (lf 135801968418967)) (node (lf 44535523156041) (lf 8265006138411358617658) (lf 44535523156041) (lf 44535523156041)) (lf 1648386740366983214)))) (node (node (node (node (lf 548871) (lf 1085497268139327664) (lf 548871) (lf 548871)) (node (lf 85837127663781805736280084) (lf 3162411) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515701) (lf 6641602571436743295004) (lf 1515701) (lf 1515701)) (node (lf 101553901350691461298487368) (lf 9371864829330008408128) (lf 101553901350691461298487368) (lf 101553901350691461298487368))) (node (node (lf 909811796654784651) (lf 140204310323383) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 10625612834976808796176) (lf 3178861) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139100905971869) (lf 8265042151815214858270) (lf 139100905971869) (lf 139100905971869)) (node (lf 1549304248956272712) (lf 9150593984532266614870) (lf 1549304248956272712) (lf 1549304248956272712))) (node (node (lf 113811198828687) (lf 9445872513899808129212) (lf 113811198828687) (lf 113811198828687)) (node (lf 7315267629) (lf 1008900885470511148) (lf 7315267629) (lf 7315267629)) (node (lf 141300197744829) (lf 9150593961442522431532) (lf 141300197744829) (lf 141300197744829)) (lf 141302345490641)) (node (node (lf 12147990677) (lf 9482770506747171700960) (lf 12147990677) (lf 12147990677)) (node (lf 31339638579221) (lf 7527046280379342618640) (lf 31339638579221) (lf 31339638579221)) (node (lf 13893197963) (lf 9297996781644673400884) (lf 13893197963) (lf 13893197963)) (lf 137454793089226))) (node (node (node (lf 1089541) (lf 16577880243) (lf 1089541) (lf 1089541)) (node (lf 121508719730829) (lf 3195197) (lf 121508719730829) (lf 121508719730829)) (node (lf 105015911276699) (lf 8855256896282189807644) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709085556937) (lf 9372062987713613070400) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 81000834017446539126980612) (lf 136905775554745) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953329809) (lf 3195253) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956079) (lf 9298167906335885885470) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056415) (lf 1146892) (lf 2056415) (lf 2056415))) (node (node (lf 79724190736521) (lf 1153061709118619870) (lf 79724190736521) (lf 79724190736521)) (node (lf 1062952877965025420) (lf 1080963977066709046) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 581699) (lf 8855274920576303972398) (lf 581699) (lf 581699)) (lf 942183)) (node (node (lf 10671546515) (lf 3326211) (lf 10671546515) (lf 10671546515)) (node (lf 134702859493557) (lf 7527082309176361648144) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306155323533) (lf 9150666023434607001652) (lf 130306155323533) (lf 130306155323533)) (lf 139104396091627))) (node (node (node (lf 4764917767) (lf 16712114419) (lf 4764917767) (lf 4764917767)) (node (lf 88521357615247) (lf 3227975) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 8855446047466539712540) (lf 68723570860061) (lf 68723570860061)) (node (lf 1761491) (lf 9150548940839411433544) (lf 1761491) (lf 1761491))) (node (node (lf 7526974222789667537028) (lf 17114816747) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8486322024707295297670) (lf 3416479) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691405487) (lf 9150395803058917769260) (lf 106115691405487) (lf 106115691405487)) (lf 16980386013)) (node (node (lf 6493974569610265067656) (lf 70927023611969) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477613) (lf 1080976068271767619) (lf 4362477613) (lf 4362477613)) (node (lf 98531217785703672605851654) (lf 7600977388355065577518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852630117)) (node (node (lf 10805764233) (lf 3260687) (lf 10805764233) (lf 10805764233)) (node (lf 93696104730989123407757334) (lf 7527172381168909221904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609573945543) (lf 8265105215404137693238) (lf 122609573945543) (lf 122609573945543)) (lf 8523751527))) (node (node (node (lf 13490004103) (lf 113039213253971786519461942) (lf 13490004103) (lf 13490004103)) (node (lf 8191075032088930599054) (lf 3293529) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899516968988) (lf 9150368773764572102686) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 135804116164807) (lf 9371954907919625748556) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 81605370723245044590043142) (lf 139105067245805) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1908901) (lf 927820693310562320) (lf 1908901) (lf 1908901)) (node (lf 9371810785588751548590) (lf 9371810775139363586092) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15101321375)) (node (node (lf 12013723795) (lf 141304359002361) (lf 12013723795) (lf 12013723795)) (node (lf 63225610018867) (lf 1144037461594194016) (lf 63225610018867) (lf 63225610018867)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (lf 16577781959)) (node (node (lf 10537361547) (lf 3326231) (lf 10537361547) (lf 10537361547)) (node (lf 135801968320663) (lf 8855401004873196158992) (lf 135801968320663) (lf 135801968320663)) (node (lf 53331750412361) (lf 9371810782835944980538) (lf 53331750412361) (lf 53331750412361)) (lf 8657969261)))) (node (node (node (node (lf 9518817189505810874372) (lf 1990771) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 103914654638235) (lf 3309867) (lf 103914654638235) (lf 103914654638235)) (node (lf 2039993) (lf 7600833263271384809500) (lf 2039993) (lf 2039993)) (node (lf 101553901350691461298454544) (lf 9150512907644345892928) (lf 101553901350691461298454544) (lf 101553901350691461298454544))) (node (node (lf 15944059559941) (lf 9372063017957968232630) (lf 15944059559941) (lf 15944059559941)) (node (lf 10625756967207516209168) (lf 3309933) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9298023808194401697948) (lf 8855355976573503766558) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1549304248956272712) (lf 9372026971011221946454) (lf 1549304248956272712) (lf 1549304248956272712))) (node (node (lf 7600842271574581174410) (lf 8658083959) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 59927477723149) (lf 927837185984978990) (lf 59927477723149) (lf 59927477723149)) (node (lf 141300197744817) (lf 9372062976718496792620) (lf 141300197744817) (lf 141300197744817)) (lf 123709890896033)) (node (node (lf 12147925125) (lf 9482770504547611443392) (lf 12147925125) (lf 12147925125)) (node (lf 64324987412501) (lf 9150359758868735950864) (lf 64324987412501) (lf 64324987412501)) (node (lf 59929625501773) (lf 7896107282434980642868) (lf 59929625501773) (lf 59929625501773)) (lf 68727060930637))) (node (node (node (lf 9592469058911473827845) (lf 68727597867123) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 8117414157133615939724) (lf 3211583) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 9371810766343270563868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709085556881) (lf 8265060189303468556360) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 86321394720907) (lf 141303956283577) (lf 86321394720907) (lf 86321394720907)) (node (lf 8265006124671624773776) (lf 3342709) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823216705583) (lf 6862972516317008347180) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728667) (lf 1310752) (lf 1728667) (lf 1728667))) (node (node (lf 88520417992841) (lf 1153061708849987774) (lf 88520417992841) (lf 88520417992841)) (node (lf 401455) (lf 1008908582051905594) (lf 401455) (lf 401455)) (node (lf 1876169) (lf 7527136368864564609070) (lf 1876169) (lf 1876169)) (lf 1892581)) (node (node (lf 12282224791) (lf 3416479) (lf 12282224791) (lf 12282224791)) (node (lf 6936804533563976614036) (lf 9150395787665754980368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898132620) (lf 7896044233139708969014) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307900154029))) (node (node (node (lf 13355786375) (lf 16712114357) (lf 13355786375) (lf 13355786375)) (node (lf 122606352326807) (lf 3375437) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221912093) (lf 9372026939125384740892) (lf 35738221912093) (lf 35738221912093)) (node (lf 2007251) (lf 9298239987019668127816) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582788) (lf 9372081034555501134010) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 401417) (lf 3408255) (lf 401417) (lf 401417)) (node (lf 140200686117023) (lf 8855256905078282829868) (lf 140200686117023) (lf 140200686117023)) (lf 1810589)) (node (node (lf 7674638256168252850312) (lf 70926889525345) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953460911) (lf 1008919577168183374) (lf 12953460911) (lf 12953460911)) (node (lf 127007486189767) (lf 8265069182209072152622) (lf 127007486189767) (lf 127007486189767)) (lf 1908965)) (node (node (lf 828750302433935496) (lf 3457297) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091735) (lf 8855337954478412857360) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609439662223) (lf 9371909859828724056118) (lf 122609439662223) (lf 122609439662223)) (lf 7583948847))) (node (node (node (lf 1187977) (lf 140204444672243) (lf 1187977) (lf 1187977)) (node (lf 8191210140077751713934) (lf 3375457) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 8264952079822667284510) (lf 103916399665309) (lf 103916399665309)) (node (lf 122609976533143) (lf 9372062994310682837068) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 113809185431691) (lf 141304224719069) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515657) (lf 864780749122306076) (lf 1515657) (lf 1515657)) (node (lf 9371806279240076607646) (lf 8855355984270085161004) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114587343)) (node (node (lf 7748434236364146507923) (lf 141304358969569) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920815357093109778) (lf 6862891436130552741904) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 15638012103) (lf 7527091336166825705524) (lf 15638012103) (lf 15638012103)) (lf 16175145191)) (node (node (lf 12550660251) (lf 3359007) (lf 12550660251) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 9150593946049359642640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53331750412305) (lf 8855446063959214129210) (lf 53331750412305) (lf 53331750412305)) (lf 8657969201)))) (node (node (node (node (lf 1335429) (lf 8255332403) (lf 1335429) (lf 1335429)) (node (lf 88521223348365) (lf 3162419) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124083) (lf 7084333436405832597532) (lf 4094124083) (lf 4094124083)) (node (lf 132505178595533) (lf 9298122889031309770816) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 42333143965709) (lf 2039929) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953329823) (lf 3244399) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 8855364983772758523934) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 9298240000213807661152) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 18143082831885) (lf 115457138711704186634616894) (lf 18143082831885) (lf 18143082831885)) (node (lf 130304007577741) (lf 1144009971319988270) (lf 130304007577741) (lf 130304007577741)) (node (lf 141300197728433) (lf 7527091332868290822190) (lf 141300197728433) (lf 141300197728433)) (lf 1013431976714698912)) (node (node (lf 30238650327047) (lf 3195139) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702591025331) (lf 7379481334988652527632) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306155323595) (lf 8265069185507607035956) (lf 130306155323595) (lf 130306155323595)) (lf 59930162339885))) (node (node (node (lf 1155205) (lf 66528306044981) (lf 1155205) (lf 1155205)) (node (lf 18144022421519) (lf 3350935) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 8855355975473992138780) (lf 1548349) (lf 1548349)) (node (lf 132505178546321) (lf 7896134315027861192776) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 112710479093899) (lf 1121531563521933496) (lf 112710479093899) (lf 112710479093899)) (node (lf 3020201989) (lf 3252619) (lf 3020201989) (lf 3020201989)) (node (lf 69823216672799) (lf 8264925065921484406828) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 1622086) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 114910844559503) (lf 70927023841393) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228243471) (lf 1116998268757762112) (lf 4228243471) (lf 4228243471)) (node (lf 125358017413252) (lf 8855301942174068244526) (lf 125358017413252) (lf 125358017413252)) (lf 1925351)) (node (node (lf 100615985488019) (lf 3195149) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 8264961079325340647440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376005711) (lf 8265006136212335362102) (lf 6376005711) (lf 6376005711)) (lf 132507057627309))) (node (node (node (lf 11208417415) (lf 2023543) (lf 11208417415) (lf 11208417415)) (node (lf 87421577519247) (lf 3244369) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 6641611579735509680158) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443482261) (lf 9150512914241415659596) (lf 16443482261) (lf 16443482261))) (node (node (lf 43432789811215) (lf 70926889558077) (lf 43432789811215) (lf 43432789811215)) (node (lf 1368229) (lf 3277185) (lf 1368229) (lf 1368229)) (node (lf 105015911243935) (lf 7379562415175108132908) (lf 105015911243935) (lf 105015911243935)) (lf 1826911)) (node (node (lf 3422724115) (lf 70926621089857) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 1135020364117164099) (lf 11879686289) (lf 11879686289)) (node (lf 127008023109831) (lf 8265105211006091182126) (lf 127008023109831) (lf 127008023109831)) (lf 1876133)) (node (node (lf 101165808402568) (lf 3277077) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015642841239) (lf 8855355968876922372112) (lf 105015642841239) (lf 105015642841239)) (node (lf 999913480378728590) (lf 9371954895824997842998) (lf 999913480378728590) (lf 999913480378728590)) (lf 8523472943))) (node (node (node (lf 1006739467) (lf 140204444672215) (lf 1006739467) (lf 1006739467)) (node (lf 53328528793629) (lf 3539297) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 8264961087021922041886) (lf 139100906021021) (lf 139100906021021)) (node (lf 999917328870719638) (lf 9298122896727891165262) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 96217938927759) (lf 141304224522429) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959808045) (lf 783715955963707422) (lf 3959808045) (lf 3959808045)) (node (lf 70922862583841) (lf 7896134299634698403884) (lf 70922862583841) (lf 70922862583841)) (lf 1843297)) (node (node (lf 1243022086335799314) (lf 141304224751841) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 102816485367955) (lf 8264843985735028801552) (lf 102816485367955) (lf 102816485367955)) (node (lf 15638077641) (lf 9150404814656219037748) (lf 15638077641) (lf 15638077641)) (lf 16712016101)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 9298239956233342550032) (lf 4362543159) (lf 4362543159)) (node (lf 44535388905489) (lf 7527172407557188288576) (lf 44535388905489) (lf 44535388905489)) (lf 132507057856721))))) (node (node (node (node (node (lf 548869) (lf 141303419117745) (lf 548869) (lf 548869)) (node (lf 33537050976269) (lf 3375401) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515703) (lf 7084261378811794538524) (lf 1515703) (lf 1515703)) (node (lf 53331750363153) (lf 8265060184905422045248) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 13624254603) (lf 140204310421687) (lf 13624254603) (lf 13624254603)) (node (lf 53328528777233) (lf 3309923) (lf 53328528777233) (lf 53328528777233)) (node (lf 139101174472861) (lf 9298023791147809767454) (lf 139101174472861) (lf 139101174472861)) (node (lf 8120967255) (lf 9372026966613175435342) (lf 8120967255) (lf 8120967255))) (node (node (lf 113811198697611) (lf 9445872513900345131228) (lf 113811198697611) (lf 113811198697611)) (node (lf 163831125213194) (lf 864785690951942188) (lf 163831125213194) (lf 163831125213194)) (node (lf 106115691421881) (lf 8855401020266358947884) (lf 106115691421881) (lf 106115691421881)) (lf 8657838113)) (node (node (lf 1220755) (lf 141303956250817) (lf 1220755) (lf 1220755)) (node (lf 8929061900174174208146) (lf 9150296708473952649232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 13893214411) (lf 8264979113515059462196) (lf 13893214411) (lf 13893214411)) (lf 9150666052579048063176))) (node (node (node (lf 1335435) (lf 16443662515) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 3326259) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001528627387) (lf 8264952078723155656732) (lf 138001528627387) (lf 138001528627387)) (node (lf 132506252353743) (lf 9298239982621621616704) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 42334217805837) (lf 70926621122617) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953329821) (lf 3457393) (lf 12953329821) (lf 12953329821)) (node (lf 35738356211743) (lf 9371909846634584522782) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 9298276037806919712880) (lf 1810587) (lf 1810587))) (node (node (lf 82208726765350394861289480) (lf 141304358756543) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 846773498580074636) (lf 1008905283517022260) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9445602264933595545760) (lf 9371765740242601426990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 843877)) (node (node (lf 10256777044238822162438) (lf 3285391) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702322573477) (lf 9150368766067990708240) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432077) (lf 8855446060660679245876) (lf 14027432077) (lf 14027432077)) (lf 13429788193594314162220))) (node (node (node (lf 4764803079) (lf 13724918087124272316468) (lf 4764803079) (lf 4764803079)) (node (lf 86441664369572614550798350) (lf 3547567) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 8855446076609906966672) (lf 9371873840927309676616) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 112710479093893) (lf 16980599019) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282355879) (lf 3187075) (lf 12282355879) (lf 12282355879)) (node (lf 96114251527134608588390430) (lf 6862999537914772619308) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8389369885) (lf 2097280) (lf 8389369885) (lf 8389369885))) (node (node (lf 114910844559501) (lf 70927023808577) (lf 114910844559501) (lf 114910844559501)) (node (lf 104465417232526) (lf 1080973872671359048) (lf 104465417232526) (lf 104465417232526)) (node (lf 47834057990151) (lf 7600959373956556062766) (lf 47834057990151) (lf 47834057990151)) (lf 1990819)) (node (node (lf 10805764245) (lf 3162383) (lf 10805764245) (lf 10805764245)) (node (lf 65425170161715) (lf 8855301925681393827856) (lf 65425170161715) (lf 65425170161715)) (node (lf 100948774286038799349235726) (lf 8855355989767643299894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007368015970476))) (node (node (node (lf 4899020805) (lf 69826975031351) (lf 4899020805) (lf 4899020805)) (node (lf 122608365592727) (lf 3211609) (lf 122608365592727) (lf 122608365592727)) (node (lf 95509714830349899919687708) (lf 7895990176750040891422) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 5839052823) (lf 9371909871923351961676) (lf 5839052823) (lf 5839052823))) (node (node (lf 81605370651179753903570950) (lf 141304224768245) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1450149) (lf 819734301515366416) (lf 1450149) (lf 1450149)) (node (lf 140200551833759) (lf 8855301941074556616748) (lf 140200551833759) (lf 140200551833759)) (lf 15101321431)) (node (node (lf 12013707411) (lf 116061638510497148659564608) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1080987066810892384) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1035941177416278150) (lf 9150593962542034059310) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7986798663)) (node (node (lf 3959676955) (lf 3227927) (lf 3959676955) (lf 3959676955)) (node (lf 105015642742935) (lf 9150512881256066826256) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750412365) (lf 8855301948771138011194) (lf 53331750412365) (lf 53331750412365)) (lf 13503584177087937364014)))) (node (node (node (node (lf 155659) (lf 1153054011597390000) (lf 155659) (lf 155659)) (node (lf 85837127663781805736280076) (lf 3195179) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622837) (lf 6715389547731715719196) (lf 16711622837) (lf 16711622837)) (node (lf 101553310987325458780586000) (lf 7896134310629814681664) (lf 101553310987325458780586000) (lf 101553310987325458780586000))) (node (node (lf 1155085) (lf 140204310192311) (lf 1155085) (lf 1155085)) (node (lf 10625756950164884652048) (lf 3195245) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139100905906333) (lf 8855337962174994251806) (lf 139100905906333) (lf 139100905906333)) (node (lf 189122443133000) (lf 9298167937122211463254) (lf 189122443133000) (lf 189122443133000))) (node (node (lf 6420178585566483398790) (lf 9335178535360133824700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094009357) (lf 819750800632234030) (lf 4094009357) (lf 4094009357)) (node (lf 106115691389089) (lf 9150666019036560490540) (lf 106115691389089) (lf 106115691389089)) (lf 123710025113761)) (node (node (lf 1286293) (lf 9482770506747171700928) (lf 1286293) (lf 1286293)) (node (lf 33538661834773) (lf 7600833256674315042832) (lf 33538661834773) (lf 33538661834773)) (node (lf 15772246155) (lf 9298023803242437673012) (lf 15772246155) (lf 15772246155)) (lf 1941613))) (node (node (node (lf 872488965) (lf 16846315699) (lf 872488965) (lf 872488965)) (node (lf 6936696433977169445004) (lf 3244349) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001528610995) (lf 9150404801462079504412) (lf 138001528610995) (lf 138001528610995)) (node (lf 132505178579145) (lf 9372081002112122585152) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 81000834017453136398098442) (lf 141303956300009) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15100813457) (lf 3228021) (lf 15100813457) (lf 15100813457)) (node (lf 69823350956063) (lf 9298239963929923944478) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 1163278) (lf 1826971) (lf 1826971))) (node (node (lf 88520417992845) (lf 1153061709118619838) (lf 88520417992845) (lf 88520417992845)) (node (lf 1062952877763625100) (lf 1080963973643788342) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679561) (lf 9150422825756193669166) (lf 1679561) (lf 1679561)) (lf 843843)) (node (node (lf 12282159251) (lf 3350935) (lf 12282159251) (lf 12282159251)) (node (lf 103915996881045) (lf 7600869285471334072336) (lf 103915996881045) (lf 103915996881045)) (node (lf 15906611405) (lf 9298239976024551850036) (lf 15906611405) (lf 15906611405)) (lf 132507057873101))) (node (node (node (lf 4765048839) (lf 16980549875) (lf 4765048839) (lf 4765048839)) (node (lf 105014166282395) (lf 3260743) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 9150593952646429409308) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990867) (lf 8855446071655795523656) (lf 1990867) (lf 1990867))) (node (node (lf 7527046280383705464964) (lf 17114816699) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 319497) (lf 3539325) (lf 319497) (lf 319497)) (node (lf 106115691372719) (lf 7084369473998944649260) (lf 106115691372719) (lf 106115691372719)) (lf 15101304989)) (node (node (lf 7674566190327676371080) (lf 70926889590897) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362477585) (lf 1117004865827602499) (lf 4362477585) (lf 4362477585)) (node (lf 98531217821732469624815622) (lf 8855355985369596788782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13134604257418583777316)) (node (node (lf 12416458903) (lf 3293455) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091763) (lf 7600959357463881646096) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858267791) (lf 8855401025763917086774) (lf 114912858267791) (lf 114912858267791)) (lf 7584145455))) (node (node (node (lf 9731907717) (lf 113038991888536552793096246) (lf 9731907717) (lf 9731907717)) (node (lf 8191210140627843104918) (lf 3342681) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187765) (lf 9297942726354516951070) (lf 106115557187765) (lf 106115557187765)) (node (lf 118211661586583) (lf 9150666036628746534988) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 81605370723245044522893318) (lf 139105067245757) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515697) (lf 1008895936393117712) (lf 1515697) (lf 1515697)) (node (lf 9371810785588751548574) (lf 7600959372857044434988) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14967038159)) (node (node (lf 14161207443) (lf 141304359002353) (lf 14161207443) (lf 14161207443)) (node (lf 11289668611578937106450) (lf 1144046257687216240) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436416071) (lf 9372062977818008420398) (lf 5436416071) (lf 5436416071)) (lf 16577781927)) (node (node (lf 12550643867) (lf 3391773) (lf 12550643867) (lf 12550643867)) (node (lf 7010591510958326464662) (lf 9298122862643030704144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62127843434569) (lf 8265042167208377647162) (lf 62127843434569) (lf 62127843434569)) (lf 7584194641)))) (node (node (node (node (lf 1106053) (lf 7986913395) (lf 1106053) (lf 1106053)) (node (lf 86322065875085) (lf 3326251) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 9150359765465805717532) (lf 1531963) (lf 1531963)) (node (lf 101553901350691461164236816) (lf 9298086860234290741312) (lf 101553901350691461164236816) (lf 101553901350691461164236816))) (node (node (lf 24740152582149) (lf 9150697582724241866934) (lf 24740152582149) (lf 24740152582149)) (node (lf 10805829789) (lf 3342701) (lf 10805829789) (lf 10805829789)) (node (lf 9298023808194401632412) (lf 9150503881753393463326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 189124053827656) (lf 9298276023513268551766) (lf 189124053827656) (lf 189124053827656))) (node (node (lf 7600842271574581174406) (lf 70927023792191) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 90673421238059478307602444) (lf 1008901984982138926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 141300197744801) (lf 6862999539014284247086) (lf 141300197744801) (lf 141300197744801)) (lf 141302345474209)) (node (node (lf 1237015) (lf 9482761497348356702400) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 6715398548333900709904) (lf 64325524299797) (lf 64325524299797)) (node (lf 59928820162573) (lf 7600977391653600460852) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930605))) (node (node (node (lf 9463472261) (lf 66528306159669) (lf 9463472261) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 3244351) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1126004373065261210) (lf 7600959364060951412764) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 132505178579089) (lf 8855355999663247949896) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 95117487743115) (lf 1153058410315284712) (lf 95117487743115) (lf 95117487743115)) (node (lf 1351843) (lf 3162487) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 7084333445201925619756) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 1458226) (lf 2056395) (lf 2056395))) (node (node (lf 114908697059465) (lf 1148555360443547838) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243471) (lf 927847081589628992) (lf 4228243471) (lf 4228243471)) (node (lf 1646725) (lf 7600923345159537033262) (lf 1646725) (lf 1646725)) (lf 1925349)) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 6863008529720864587792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1695823) (lf 8855274924974350483510) (lf 1695823) (lf 1695823)) (lf 132507057823949))) (node (node (node (lf 10134610055) (lf 16980549861) (lf 10134610055) (lf 10134610055)) (node (lf 105014166282383) (lf 3359055) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311917) (lf 6715389548831227346974) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728661) (lf 9372026963314640552008) (lf 1728661) (lf 1728661))) (node (node (lf 1171471) (lf 2072701) (lf 1171471) (lf 1171471)) (node (lf 466953) (lf 3178881) (lf 466953) (lf 466953)) (node (lf 105015911309487) (lf 9150404810258172526636) (lf 105015911309487) (lf 105015911309487)) (lf 16980353229)) (node (node (lf 7674638256168252833928) (lf 70926889525313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702673) (lf 1080977171206242382) (lf 11879702673) (lf 11879702673)) (node (lf 113812943986823) (lf 8855364992568851546158) (lf 113812943986823) (lf 113812943986823)) (lf 16443613413)) (node (node (lf 87970997764232) (lf 3178773) (lf 87970997764232) (lf 87970997764232)) (node (lf 135802505339063) (lf 7600977371862391160848) (lf 135802505339063) (lf 135802505339063)) (node (lf 999913480378728646) (lf 8855446061760190873654) (lf 999913480378728646) (lf 999913480378728646)) (lf 8523669583))) (node (node (node (lf 13490069641) (lf 136905775538391) (lf 13490069641) (lf 13490069641)) (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 9297969747952281223198) (lf 139100906021045) (lf 139100906021045)) (node (lf 135804653068439) (lf 8265105228598277226574) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 87420906365063) (lf 141304224719037) (lf 87420906365063) (lf 87420906365063)) (node (lf 1908921) (lf 927827290380328988) (lf 1908921) (lf 1908921)) (node (lf 1581121) (lf 9150503889449974857772) (lf 1581121) (lf 1581121)) (lf 14966972575)) (node (node (lf 1220629) (lf 141304358969537) (lf 1220629) (lf 1220629)) (node (lf 11289920815357227327506) (lf 7379400270195359711248) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 13490512009) (lf 7600878312461798129716) (lf 13490512009) (lf 13490512009)) (lf 16712016103)) (node (node (lf 12550627475) (lf 3490079) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 9298167898639304491024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62127843434513) (lf 9298167921729048674362) (lf 62127843434513) (lf 62127843434513)) (lf 70926084186193)))) (node (node (node (node (lf 1138823) (lf 7718199347) (lf 1138823) (lf 1138823)) (node (lf 103914654638229) (lf 3195187) (lf 103914654638229) (lf 103914654638229)) (node (lf 4228341811) (lf 8264925057125391384604) (lf 4228341811) (lf 4228341811)) (node (lf 114912858316945) (lf 8855446067257749012544) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 42334217707533) (lf 70926621139061) (lf 42334217707533) (lf 42334217707533)) (node (lf 15100813471) (lf 3260783) (lf 15100813471) (lf 15100813471)) (node (lf 35738356244535) (lf 9298086841542593069086) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 9372026976508780085344) (lf 1827037) (lf 1827037))) (node (node (lf 44531361898509) (lf 141304358985975) (lf 44531361898509) (lf 44531361898509)) (node (lf 103915460010125) (lf 819754099167117364) (lf 103915460010125) (lf 103915460010125)) (node (lf 141300197728417) (lf 7600878309163263246382) (lf 141300197728417) (lf 141300197728417)) (lf 1153045214564941984)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995749) (lf 7527055287578597376016) (lf 103915996995749) (lf 103915996995749)) (node (lf 15906480331) (lf 8855364995867386429492) (lf 15906480331) (lf 15906480331)) (lf 68726792233005))) (node (node (node (lf 11074183301) (lf 68727329300533) (lf 11074183301) (lf 11074183301)) (node (lf 34636831121431) (lf 3375425) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738222026797) (lf 9150503880653881835548) (lf 35738222026797) (lf 35738222026797)) (node (lf 132506252353681) (lf 8265069196502723313736) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 95117487743109) (lf 1153058410315186360) (lf 95117487743109) (lf 95117487743109)) (node (lf 10773348927599370608644) (lf 3277175) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 69823216607263) (lf 9150368781461153497132) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 1704016) (lf 6510321741) (lf 6510321741))) (node (node (lf 88520417976457) (lf 70927023841377) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015240155279) (lf 1135012670153392192) (lf 105015240155279) (lf 105015240155279)) (node (lf 1630279) (lf 9150449847353957941294) (lf 1630279) (lf 1630279)) (lf 1990887)) (node (node (lf 118208171532435) (lf 3244301) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 9150404794865009737744) (lf 1499191) (lf 1499191)) (node (lf 5436465167) (lf 8855301946572114755638) (lf 5436465167) (lf 5436465167)) (lf 139104127393965))) (node (node (node (lf 13355901063) (lf 69827109511255) (lf 13355901063) (lf 13355901063)) (node (lf 105014032031895) (lf 3260753) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810909) (lf 7084333437505344225310) (lf 68723570810909) (lf 68723570810909)) (node (lf 2007189) (lf 9298086866831360507980) (lf 2007189) (lf 2007189))) (node (node (lf 43433863553039) (lf 70926889492541) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450151) (lf 131952334995523) (lf 1450151) (lf 1450151)) (node (lf 140200551866543) (lf 7527136367765052981292) (lf 140200551866543) (lf 140200551866543)) (lf 6510338135)) (node (node (lf 1812127763) (lf 70926620958785) (lf 1812127763) (lf 1812127763)) (node (lf 16174686381) (lf 1080981569252753494) (lf 16174686381) (lf 16174686381)) (node (lf 118211393151111) (lf 8855401021365870575662) (lf 118211393151111) (lf 118211393151111)) (lf 1892455)) (node (node (lf 101165808386184) (lf 3293461) (lf 101165808386184) (lf 101165808386184)) (node (lf 135802505322675) (lf 9150503874056812068880) (lf 135802505322675) (lf 135802505322675)) (node (lf 999913480378695822) (lf 9150666024534118629430) (lf 999913480378695822) (lf 999913480378695822)) (lf 1648386740367179854))) (node (node (node (lf 106507) (lf 140204444672183) (lf 106507) (lf 106507)) (node (lf 35736342749201) (lf 3162467) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115557138605) (lf 8855256897381701435422) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108007568553951382) (lf 9371909873022863589454) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 113810124972175) (lf 139104664527069) (lf 113810124972175) (lf 113810124972175)) (node (lf 1342104577880981514) (lf 783713201077731358) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 70922862567457) (lf 8265069181109560524844) (lf 70922862567457) (lf 70922862567457)) (lf 6510338129)) (node (node (lf 1243022085866012676) (lf 141304224751809) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 102816619585683) (lf 9150287701274697891856) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027399305) (lf 9297978767246163886132) (lf 14027399305) (lf 14027399305)) (lf 15638241481)) (node (node (lf 15944730714125) (lf 3244321) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639543) (lf 9372026932528314974224) (lf 8120639543) (lf 8120639543)) (node (lf 62128917192781) (lf 7600959383852160712768) (lf 62128917192781) (lf 62128917192781)) (lf 141303419347153))))))
set_option maxRecDepth 524288 in
private def p529061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db419b882d0e920e243c4878b086e16fc1a586af03ea1774632405d9d76011475f805d1d7a016c02f8eaf1d66056c12181a113ce268c4e58f93866e16fc7c6c08101dd017675d8ebf1f1e293c4d3805d157e3b1448d8f4e80bb011475f8f8f149e269c4f48f8b1d66017402980571d76292c4cf8a1f1f263adc2b7853f0b720f942ed8f8d1b86347c2c082f306913e4e394838f1f2310641b84f8f8e4e011441e8f791d5d3e3602289e9066e3abc02b8eb31f17056c33381a69e9f1ca4393866510e53cae75f8ebb00d63ae47958ead1e9e20f47c4ca4b1f0f267c5078ee89f0b008c01083bf07960e144168ec49e9f3afc75d806b1d723abc7958ead00fa047c7a74f6d879606aa7aec39106e93d3e19b8f4f1eb93da61ae81509e5701ac75c8ebb0e96007c00b8ebf0b6614f47b4830b08363cac0c780cd02363db4757833701020c047a7cf4f1efb283c7b7cac913913db6036805b025e160417b81dc9e57015c02f8eaf1d7a0cdc2dd8f2a9ed3063c7b4406b9d7e01ac7588f6d1d5a0c941138f689edb3aec7b689a7157e3dbc02b805b107a3acc75e8a4b0cce267c507807f1efa3e0e19c83089f0322847bfc65f1d853df639487270046008420b841f1d6e0e841c38381104e20b41df8ec31d8a3dee450886e9edf3aec7b689a7157e3abc03e811f066e3d3c4e4899f141e3dba7bcc56f0b7615327b8c30b06053dbe3948727004600841848417083e3adc1d083870702209c41683bf1d863b14450891b10d53db64e68a4f107a3abc03e811f066e3d3e02280e901ca16ec1218f239d7a017c759483d8e561c9c022805700b63acc75e86670ade153a035cebb0e963afc41e806b144520f675d874b1d7e20f4035c9a71ede01ac7b68eac80d705dc75f8f231ed23d3c035822d044223ec48084871d6a1c947638ec30e0a13f44528e21082a077a7b6c9cd134a011403f8f491d66015c02f8eaf1d7a16ec08f8f6c9edf284c4d2804506160c94756807f1edd3d567aa8eb29edf3d241818eb3066e3d5241ecebf1d7627a441e8ec31ede3af42b7874b12023d3c75680330e561c9c022802300423dc403f83390b721534525899f133a283c00a830902ba105c75b83a3070d3dce38188a30d193dc6394882710423adc762815d078e02527b7c0450046008402d805f1d5e3acc0ad82430346068433483bf078a3b1475b882107460e127a7c0170b660c947918f690a7a1f2c035822106ca1e0c0aa805b0b0120f653589dd0e96007c00b8ebf1ef23dc47a78ead0b66034c29e82210ada3ad43828183107a1a5a7a7cebf0e4e01140198f4f1d7a15bc7b98eb300ae3abc2dd807d023e3dba7bcc727008a0c2c1928ead006601fc7a78ebd0ade3dcc75980571d5e16ec19b854d1eef3ca41814f759592283a7b8c1fd008a3afc7b48ead00663d3c75e856f1ee63acc02b8eaf00fa047c7b84f7394d627740ad866702fe20f43494f718ade1c9c2dd8f6f8a9a29344d189cb1edb0cf40744f4f93d2277402280230042016c02f8eaf1d66090c0ad81a3034205fc3348f4f077e0e2c7628eb71ed720b41c24f69803e005c2d980d29ecf1ca420b84231d6e3d961ca83749ea71ca424d84970716105c2118f529ec7109c47884969ec31ca47afc41d06e93d7619b841b0611060e0c1800502f93d6e0ad817c9eb3145c75a4f579336177e4eb817a8bb7176c35585de9eab015c7574f5386ea3ada7a8c20105293d3e0ad8f4d872a05fa4d6c9af13593d2e0198f490162266456389ba9e931cac019815b00293d1e2a6860d1e8b38445244f4186ca0542708cac714b125767a08f431d0625747084f4392b6258470a4f419d0a3a044af8e129e7f0e0475b4f3d80fe3cee18783069e73056c0c04f37957e3cd65508a4e9e6713cc75d4f3180ba3aca797c35700d603e40a84f1b82c23c6a796c3c506ed3cae185874b0e4e011400b85b3064a14f475c856d08360c042a68f29941e3c9e5648a4a9e4b047c0744f23803e005c2d980ce9e4316cc7564cc5873a0e9c17d4cb38066005262bccb3198a315c255846f199d3c7e1858325060e01fc7564f1d89f623742324f1b878a025620f83768123024404a80149e3315b42db86630a823af402d8564938b26bc4e24f17840205ea78ac16700553c4e3ff8ec09e2320b43a44f0f8b5a1ffc3234f0d90421d5c3a44f0b8012003c0d54f09840a05840198f07871e05e2782c38f06e506a64d189e7034b069400581a890db21b439688709e07235c42088450e9a0e5c780cec111f63ae277fc65f1d613bf6025854c808301047584efb8ada15cc75e852d0ece012c332854e9df3016c2b34ef78e521ea277ac3bf07923adc15d88271de70ea40b383849de314b42a44eef87ba05b40e24eed902e05640b681631d6e3ac41ca83c706e53bae40b88a10cd221b2774c33908360c3c1804ee78cce068a772c1330c8d3b8e18583151d5a00f40694ee187220e5c75b8eb10576059c01d802a9dbf0e2c1c883971d6e3ac441681670e9222341c24edd86721fa276dc53d0082198276cc8190e651536296854c9daf016c2e781129dab13e412084c49da7015c09d825102213b4620b84191d6e0f940b683889d9f0c44766c33908360c02059c315040e02be057800301653b2e08d8133028a3abc75a833d01db0904075c0eb001203b2764c1331d59) (q (ReplayFast.packedGroup 6 0xc0328067005e3ab480d823d1d6a40a407489cb1346279c0d38663149a08ec8108eb70cd23b144168f4920570f7c44d502180ca4084813c417204d40a62df85c51d7e3af40a285731739409e03280030002409607489c92047267c5078308a04313c42858eb9083a0ab45cc4fc58b6e16fc2e28fe91d7e3af439a8fc4a03b406c11e8eb504760cec0178ead00ca00b4002800300021cdc7f480e91392272c4e7899f134626ac50789e71546069c33186691d8a407480fc913124a1fa43f28ec70ec63f9e3f98fe69fcb3f9475f501d8e861cf4001889b07be3adc1848417083a13c42858eb8a0370cec03280050006000407290198342405e4e59015957a279a5bdcec506760194002800300022dec072501389da0a7427a50118e0a1a5a807cac3034e40364d789ec9fc73f8c761500b914621b2804c33b00ca0014001800101ca272c4d189e70342068c1df86630cd2401e44d8ec49ebb00147ae500593c6400e4cd900194ca1a4a7ffcaab10913ff61eb850f09e53fee0a1835f01953fe633481a69fef1d543ae82fa9feb2b1c5554ff395763fc655e8a9c9fdf195c35e4fed944a11840d34f5d90323d727f5c18f1d613fa62df85c51fcf3afc75e8fe58b4e15cc29e4fe38eb61d227f0c38b06e53f7e40b88489df73bec75f4fdd91ae236c24a850d1d8d3f6e3a68ed89fb33adc7ebc1670742108c1c34fd58b261e827e9c99b14ca3f2a7e8c62b1d7d3f3e3a68f7e9f9b19b433986bc9f9722747e4c6630d253f1e2c985a70c223afa7d0c0031f413f162b985629f87237c4b24fc18cd23b127dfc8171f771d347d5c99f15021cca7a5c065000a000c00089c913ca039c0d081a30b6e0f243318ec50b7e171475f8ebd0ae61db42b14f498ebe1db42a68ebc9e5f05142d380cc9a0f142c1d08423092133ce002881b06ed2fbe1bb8bc393ca2ec65648a1e96f7272c4d189e70cd2068a41ec16705760e84211838088c326ac4f5405d88c210f41df805d008a008c0108ebf011e2dec08f81231d5e3ad402b805b107a095c7598ebd1496199c4cf807f061e26745078f49060e0c0c758841706660e241c084eb104e20c4416839b074a144c28b8ec30d023b1419388bb114234225bdc08f08c210f41df8ebf19e6341c757807d1f562dec762830b0e96008c01080171d7e0c9c17482eb05da0b047b483850702209c20b8ec3117a0c1c4508bb5141e20fc4cf8c0114961eec3df8f8f17f614f45ef8ebd0bd2155c5f34b7b9d8a017475f82f105e60d745bd858100be155c2ad8eb30cd216fc5f04b7b86ba0d4c1ad8ec500fa0c2c3a58045002e14f42c987bf1e5e017c75986691f762f0c5f7845308b22ec47a58b7b1f7b064c7584fbb8c9a19fc37886f309e53cbe7628ebd0ade16ec3328bd1179e1934377867a9a0f0c2c04780450046008475f805700b6014441e8eb31d7a292c333856f133e2674507807f060e3d2420b8eb107120e041d28831105a0c9c34082f306ba16045e84cf38e96008c01080171d7e0c3c03f8f2f0a7a01b4679805b107a16045258783133e1f145078743060e105c1c44cf38e96005c797853d00da0c3c0478ebf1d5e3eac7628cf31d7a16042dd82f302a2176c5c74cf380da3afc02f85570ab63acc3348cf319fa2e442f48f411a0d3cbe03f830f0046008475f852f1e5e3abc02b805b107a3acc75e8a4b0cce15bc4cf8cf1141e19341838681082e3ee641683889e5f164c1878023004201f47978ec30cbe209c75883890066105c0568fb7860e3ed64dd8fb3958e2832797cebf00ba3eac762807d0b5e167c2c9830f0e521c9c022802300422284797838b070a0e04418882f082e10b418386bd141a283c4cd899f137629944e48a4b157202bc7bc82051d7a3ad402f825b1d6619a443486930d22244c38185ed1d8e03a428b833309e53cbe75f805d1f563b14450807d1e5e3ec64cd8a0d1f5f0cec1814f2f811e1ca44dd8aab015e211410288dd08b23ad4763851717163cbc19d8cb69f5701f40228023004220b41c484170b7e0c3c183833b1ec33eac50a4461877e3adc2308f611d793eb620e8f3a9ec3017c02d8f611d5d3eae0748fa99356273a7b0ceb302c23e7c7b08fa79442268c508841d1f4b02047d1c33b06113e7e1c8838f1dff3bfc7614f9d8e4e244c49287df0fe63b1a7cbc33b0fc53cae0b0838f02fd118675b843d00ba1d2c39480171d7e14fc7c78a491496266c4cf89bb141e287c7958eb1083a3e5c1ba8005001e0584759805700a63abc2308f9d0a7a16043c187850cbe196c3bc8f9f1f430c2c1834f9f8f8a1f2c3a18789121624944494f9d8b2616cc756811f061e02b27c0c7b30e91118675b8ebf1f1e3cac7588ec51f023afc75b8f8f1496267c50f841d0e5229244cd8f2b1d623e5c1ba81611d66015c75785bb00a6003c0028aab137614fc21e84610b021e1417682f70cbe0edc2ed8da088c31d2c39480170a7a197c2c985b31d862114756811f015611840564f9787223dfa795ca4b133e287c035c15d071e3d8202ec74b1d7e3aec0358eb91e563ac402e8f951f2e3af27cdc91b067a1fa27cbcf8f149e269c4f48a4d13462a744e580450b723e5c7738eb300ae3abc7ccc3371f193b9e0ad8ee69f2f1c9c25c84bd0fd13e561df8ebb0046008475f805b00be01847578eb304860f141e58eb71d8a) (ReplayFast.packedGroup 6 0x3ac42668eb3005e3ab4032802d0006000419e82d501d227244cf8a0f204e105c20f8eb707ca3ee2164c0311d62133475981c705910b3e2d38fe485933ad42668eb3005e3ab4032802d0006000419d82d501d227244cf8a0f0612105c1648913124a0b3c76342d59f8a1714168c6791d790b3e2668eb300ce272c4d18a4d059e19e480d85c51d790b3e4e789ab1546272c4d18a4d099a3acc0178ead00ce00b40008fc51e921fa43f287630fe63af475f805f0ae615a2164c4cd1d660fac0188eb102c6035c032806700060004167823b09ea13bc1aa834505920b2c0e2903b01d2331c80d42cf80623ac42668eb307d63ee475b849d10ba00bc756806505ae0b5416882cf000e000c00080e5138e27244cd899f13f62aac5078a1f15020c24181841d06163ae41139021092e124446b838b07663b0c40c8f71079a28a44dc8a19062e3f6c3a6875f0ec6210c75e889d0cf22262810c0652041410e4cd8a650d1d41064d78a6ea067021410b81faa037001c00086630cf2152c75e44cf905220ac2674fe78b42021c2c8462b8c5605527e0c7830c461602663c9cb16f72af452644cf8cb61af2266c0311d62019400180010676133475d824301ca406c4e483bf078a0f2c4cf8eb71d8a283c8198fb8899b0cec0188eb11f82133c1df8cc71d8a0f2477a8eb71d86205c5bd823b047a067c75a88a100623ac40b382bb0ec200bc756802d099a0e247f3873912263fa481fc869203b3fcc3f444cd80623ac40178ead043a035c032802d0006000420b84cc9fcf00c4758816705760e2427787390a2e3b1c48a8fe696f7331c5bd4f4b8fda1f92663ccc7124a3b1c7e084e909a6244c267833b01ae00c4758802f1d5a0194016800300023d2c11e819f1d6a087480e834505920b2c7f387591d821fb481d903d81d240c63f2901f939e29cc5514fe7805e3ab40328067005a001c00180011fd203a44e589cf134626ac5268aa30a963f9c3f24f4b80623ac426783bf1f82331c26f8fb91d6e24947638913067600bc7568065005a0014001800101ca3d2c4e589cf133e268c4d58a0f13ce2a8c0d186631f8a407c818502f8476068a663c0311d6200bc756902f1d6a08747e0833b01ae019401680030002331c20b84dd099b1334813901d141e0d144cf82c905962724074903b8b6e16fc2e28ebf1d7a40262b98566998f40bc75a84cf077e00c47588fb91d6e40ec39a87390eb21d6c3ae90091d823b0c11d84ef0a16143c2898eb9076e0ca420e83910622331a81dc0311d62133c1df8fb91d6e00bc756902f1d6a087419d806500ce00b400180010cb63fa407489c91396267c4d18a0f149a409c1818f49083a0c2c75c850b09de08ec12d824f201220a441586bd0b42021c069502f899e0efc19d802f1d5a0194033802d000a000c000823d01ca271c4e489cb1336267c4d189fb1556283c50f89e7149a068c3318fc5205e3d2475b889b11322054410889d1d8600c4758802f1d5a0194001902717720c0c20b836b1d720c2c1139021092e235c4225039905a3ada81bc74d20531e943d0830b11ae126a801d00314193f4e7e98a0ca04313dc286902105252ee620e8f5c899f3f0419d802f1d5a0194033802d000a000c000901b047a3ad4267891309ca2ee407489c91396273c4cf89a31356283c4f38aa3034e407c81b4bb78ec21fa2267c33b005e3ab4032802d000e00140018001099e3b143b08bb70e961d6c76188170e662a044cf89c913ca03a40d386631f892ede19d802f1d5a01940168005000600043348fe9034e405c07444cf805e3ab480d823d1d6a08ec7e0833b00ca019c00280030002133c5dc80e91392272c4cf89a3143e279c52681a71e92198c44d902f102a3adc1bb8417176d2ee62df85c51d7e3af40a2857317712ede277850b1d7210741568bb6899f00c4758802f1d5a087406b8065005a133c1638345203b035c0a1835306b2032c06a82b5010e169c2d98ebf1d8216fc3f78be50dd217727dcc2bb02ce3ee2809c81510323f8a7b8c00500060ddc1b9841d07163ae47b884909fcb3afc3f78fc69f830cec0178ead00ca019c0018001203a0efc7e08eb5205203a44e489cb139e267c4d189ab141e29345518fe52066404c4899037a0623b1c3f48925206b1d847625033882e409e00183089fcb00bc7568067005a001c0008737203e152c75e902712261fa43f287611d8a249476387f31fc9409e001902d20253f0680e83bf067600bc7568065005a00140018001047a03944e389c91396273c4cd899f134626ac4fd8a0f13ce293455181a30cc63f1480f902720663b1c4928fc0a067244c818c02f1d5a000c18187e506161fac3f987ed1d7e3b042d387590f89409e33183bf00ce00048138eb71f8240be4168f491135409e1df8003204e40b620b8308a04f019400184ed09ee0c24149841d1d721434810c7071d8d407e33187370e7a1d0c3348ec5203e226a80ec33b00623ac40178ead00ca019c00280030002406c11e8eb5203a40a407489cb1346279c52681a70cc6408448990271d6e0aec0b3865f0cd23b144168f4907be24941c28749112e0e6c3aa88c0a04f000c000806500ce00bc756902901d2273c4d58aa31392267c50f8a0f00623ac410e9027000a000c18183090fd20c2c20e872d1d720dcc285838b0921408600080050676))) (q (q (ReplayFast.packedGroup 6 0xc4758805f1d5e0b3c03380631ff2196c2e985d520da3ad475f8705032e016c041871d20e2133c2a98b45030e00aa267c76d0ad215d426782b705721d1c17d84151121133e38e8eb51d7e1c140cb8f151d6e00ac0b284cf20bd41ee7e78ec09ff300b40178ead00623ac402f8eaf059e063c3b6805b00c615ac339865b1ff141be4d58a6c9ff341b475a8ebf0e0a065c041871d20e23fe415c874716da2d543ee8ae906862c5a7fcc71d1d6a3afc38281971e2a3adc01581651ff2417e0cb8eb51d7609bc1e2823f20be31f27fcc4cf1fce1d0c57444cf899e2ba27e7c7890e912ba60ee83d7082a224a167c05f1d5e063c02d802f1d5a020c0188eb100ca019c01685930b4e16cc2d88ebf1d823f3c48982cf1d66058c01581c71d6a1c143f7861714b2266c54c8ae91d8a1d843ef87e10b6e0ccc19c811904c63aea574cebf1d6a1c143a0805b20de19e4179856b20ea175438e42cf9f9e244c0178ead005a00c4758805f1d5e020c0c7805b1e2a3adc0328067000a00047fc812f043a032c574830b059e3b1440d83c90cd21d840d3887320e727ac5398ac0859f020c02d802b02ca05a42d98ec10b4e3afc3f785b10b42164c3b6907b0b6e175416786bd099e296c466899f0e922a3c3a587a49ff300bc75685b31d82169c75f802d00c601940188eb100be3abc0c78fcf0fde065c2c9808300b63c5475b8067000a000475a87050c2e29644cd89e320e63b141e48ff8a0e7169c75f85b31d821fbc2c98eb50e0a185c52c899b1532244c2d885a100b6020c839802b02d2059483d85b70baa1f9435e892906723aea83dc76d0ace15ac29886f1110a1af483cc8cd0e91417e20381dc9f9f00bc75685b31d82169c75f8593005a00c4758805f1d5e020c0c7805b1e2a3adc0328067000e3f3c76290791d66071c75a87050fde1d8430b8a59133629fc82f50759d823afc3f78aef20ea2d9a708ce1114fd41e67e78ec5005a00c4758802f1d5a017c7578083031e016c78a8eb7079216cc7608007000a000433481a713ca267c540876120bf3f6c7bf4fcf805e3ab42d38ebf0b6216cc02f8eaf031e016c04180311d620194033802d0eda3f3c75981630cf200ac2b581c70baa3ad438e906f0e0a04c45774fcf831e00bc75685b31d82169c75f8593005a00c4758805f1d5e020c03280670fde417c097821d01960c2c57490790b6e3f1c52d899f151e3f3c3d250798106016c015816502d204bc10e80cb0b663b042d38ebf0fde1db42d885a10ad6159c08981110ce615d4298835304ae133c35e880d1d761d245ff88c712320a7414f907793263b1a574c5b31d82169c75f87ef15d22bc42ba8ffb1019417e0178ead0b663b042d38ebf0fde065c0c7876d0b42164c02f8eaf00b6020c0188eb100ca019c031802d1d6a1c1430b8a5914ba266c4d189e314d241cc015816520be15ac2ea84cf1122226c20481dca0eb04c4406505f831e1db40188eb100ce001400086630ce6069c34a84cf20bd41ce2d885b30b4e41bc838c2ef03b941be75f8eb50e0a3b043f7805b20de175438e8b4516ce15d4406506f9d7e3ad43828ec10fde1db42b585670ce615d438e880d16cd41a64ca8ec6a0931f7c7f8cff11499063e02f8eaf20d2015c75990491d8a063c016802f1d5a00c4758800100ce019475e906720da3ad432f8ec30ec6020c00380050cce153c5248a4f1336269c53289e905ae068c75f823f02663aec06689291256249411382291d8e1c7c4858eb90e0e23745fb5069a0923b140c78913005a00bc75680311d62017c757800100ce3af432f8ec30ec6020c0038f151d6e206482e8ebf0b7215345258a4d133e268c5408a9d0e663b747cecf9d1d7541260188eb11d7a197c824418f80be3abc016802f1d5a00c4758800100ce019475e906720da41a402b8eb31d6a1d8c04180070cce153c524899b14ca0b5c0c78ebea0db020c097821d019941a601680311d6200bc756805f1d5e020c000806700ca3af483380631d6a41a4759816300561cec3a0874720ba14f42c08785112606ec448506b9e4e2a02834c02d00623ac40008067005e3ab475e876300be3abc00386670a9e29244cd8a6505ae417475f50678ec6169c2d98ebf1d8216e41678f450a9941965638a48a0c72a8452f50499d8622848245061800e1d34399418f8266063a82fc3bf113a224a82ec0830266169c0c7c18f0199416e1df8376a0ab1c1430b504f82d2059435e4f1585763c524e7c9e7157a28da266cf3513d10b265078ac913c9017e0188eb1005e3ab4032802d000e000c00084cd1d660b247628761209e3af402f833b20aa197c761881720ae03a44e389c9139e266c4cf89ab1556283c5408aa3204e0c0c39987e30fd20c2c3a5874d0fd624547608ec70f96235c47d88a11d7241662228844a0af3fa439a903aa0ab00bc756833b00ca019c00180010b4e16cc75f8ec10b7e0b3c074905394b2414656389c6a09f0b24762876100ca019c00180010b8a153452689a31396413619d80e8a097228440b869314ca299c4cd899f156e2ab44348727108d4126033800700021d9c332854f208f1a4c5249045958e2992810c7591d81406e332870511421a527f2c7050c293dc602f90089453294439989ab150d28664cd83cd9556210216bc7050d1d0b5675c83a11d6d0b261648ebb0062) (ReplayFast.packedGroup 6 0x167c32b88fb1fde3aec0c9811f02463abc75a90fd043e147c8808495092e0e8487c8eb71426438485b419391f627ec4dd865f1d86195c85990191d5e43f40c99101882e43ec50889a3144242dc87fceb721e320b486050b7903243c20c9c9bb216e0e8475b881921e228844d18a11032643e424b50fd80b61db433985d50ad543ee19c9026a1f30c2c19c9080a03300140008fcd048640627f7c11721da3b0447d89bb0b263afc756865f1d8616bc2cf876d0a1a20d475b881921e2287c510899f1346279450881911fdd43de2c98ebf1376167c2d788351d6e143447d865f1d8620648788a211346284450f899f13ca272452c86570eda43d4757805b032643cc87b8eb5084e109412b86bd0ce61c442ea86faa1e7001400090f2a1ef143447d84970616143447d85af0b2602bc84081fd0666125c27887bd04d2095c38e8992a1eb000c00085bf20993fbe28688fb21ea046c08f81231d5e3ad412b821f056a12543888427084a3fba87aca591376001400090b7082e409c19d8f1f1d5e126c02d821f1d6a43ce38290c7034e15b4331860f0b6e15aa878c00506ee0dcc20b838b216e125409190ef843e3ad2788c2bb1e2143b67568ebf0b2643747bf50eb883a0c1a86ec7ef0e9a437475c83150f4a2a344cd8a0d143a437c75b90e721d33ba475d4fcd800600047e650e780060f7c7dc90e5882e0c1a86ec74d000e000c872899b141a29fc7ed87331d6e205415d816707420e1c20b90dca1cb1d34871ca8d21af0c4c3d250b38a3e435c11f8eb49db33b648598372a1c32a8451150df800a20641c88372a1bb0c4c18350db9d6e43661ef883ca16f42dc24a50d789ee147c75a8705052543464cf89e5034d418640c8005082e0ddc5139061135e2a2285bc49303fa0c2c0574fcd8b7e42da41ac82d0eda0f7c7dc889b085a10bc7e641179d7e164c2d985a10b623b0441a876d077e433c761874d005a001c3f790d1151a266c4f18a7f15323f6c3998eb7102a42f444d8eaf0cc619cc33685bf217e045c75d50d18e9a0efc3d088e11d72089c86890d59d6e434e15d8167105a0e841c250d18e9a1e844708eb90f4a0c2c46b8007000a0f1440c8fdb1d762a1428689a7206e125c511838b082e0dd2867c8211152224a866c2430345432e47090c98722212285cc24f206710948194e11933629fc83048358cbe16cc760876d005a3afc2c98ec31c2215b43f7883513362a648218eb7217a3abc2df8f96906b1fbc3a6802d000e299454687a111c23ae411390b51d6a1c1486389e513ce267c4d18a81215a272c3998eb7102a20d415d90bd1fae1a447578ebb0cc642e2863c005000243140d38eaf0cc6016c2b450c5800a0004861c23d034143060b382bb07420e1c214842b0d7942fe1ef8fb9085a10bc35e4e119d8616cc760802d000a00042c98e111d6a08743f790b5151a2a3c4cd899f13c62a648218a5b1d6e42f475785bf0c221f8c06d81a0a17b020c85dc05b1e2942e6016800300023f1485bc243067a03ba85ac74d000e00143d087a511ae23841858eb90a3e126c24b838b0742105c75b836f1fb642ce5118aa1150942c64f181a6a08729fc82150af84860682856ca812087001c7ed4e11800a00043828e110cc6069c82189e2a157016c7574e118eda00b400387ef21523abc041805b1e2a15ac75b85b71fb6384430650a9800a000411e81210342185c52c90a7958e278a097c12f1d5d4296365871aa14716e476e50a186221ea284fcf7f213b205c4508868a1371d3454687a8a133205c84bcf7b212b2ae44cf8a8120c1424e19983bf07960f2475d8eb7107a402475c508f877e0f2c8478eba9ef7205c7bd5091877e0f2c1e48ebb1d6e20f475c830f015e081475a908f84ae145c279508d800a00040d3508b8ec616e43f98f46a1131d8c003800120921542843c1fd043e02bc18a8eb8a10b1fbc3ef5083882e106c20f8eb91d6e087c1d08498a103000c181507f800a3cb208bc7df0fc6001400084bf097606aa08ac115003e045a4e1ca73138541f618984cea0e30014000905f847e068a82ec4191eb940260018ff9861e0c0a33cc8fb0a3e264a267c00306060b3e3d2818f941a019e5638a8c80cb001400180010346405c0774063a02e039a02fc7030fee1832018c7630fde1f8a017c02d00c600bc01880651d5a3ac402f8eaf0106063c02d82cf20da3ad42678eb302c600ac15b82b90e761d043a3905d0cb614f475f870500ce3b1433c856b0baa1c74577813120fd019e016802f1d5a017c757818f00b600c475882cf010641748368eb51d7e1c1432f8ec31e2a3adc03380070ec2228434b8a651336287453f8bb91fb63ae47608227064a034a267c2cf00be3abc0c7805b00623ac40178ead00ce018c01690091d8a1db42678ff920da41f432d85d30baa3ad475f8705032e020c02d8f151d6e1c74838905f00560adc15c8747168a41fe3b685750aa60bec20a8407112d417e0b4816520be24a435e507d8eda41b402d856b0ce6223c43e907d0cb61c7283ed06d1d6a3afc382865f1d86020c78a8eb7030e00ac5958b69078a229475d89251d8d402601680311d6200bc756805f1d5e020c0c7805b1e2a3adc32f8ec31032001400083c90cd21d8445081a720e621ba267c05f1d5e063c02d876d099e3fe62e79008899f063c016802f1d5a)) (q (ReplayFast.packedGroup 6 0x2302033c05d1d8e019c75d8b711d8a19a44518917224e21c2804c1671d6d2dc632f8b709eff3fbc5464b718eda01747638ebf1d821fdc3818ec311b641147bf8eb90b622dc44888eb7201220b438d86e90e4a19cc2b1889103a6423e2ba88c0a08b3b1c7608ec311b63afc3fb870320c24024815c6cb0e361aac2da50099d8e3b0c4528ea11d3a376c20490089eff22943b68ec10b423dfc75b82bb02ce20b41d08387085614e43c68f109eff236c3a6904310322862033c0671d823b1433490991efd3f5e15d88271fad045e82289e280cf017403381170cbe3b1c75f8ec10fee1c0c76188a511b641848158673214a376c4418ea0a0c31b5c2da86b7120d40ae7638ec3114a374c74b8e9307ae40263c088c0822f3b0402e8ec720123ae48158ec31042045c15d83df1de540ae5b88eb70b4216c441a5009a1b2045a407c80f05e62022033c65f0cc61db477a8eb700ba3b1c75f8ec10fee001c2c98ec30e9a236c7ed87a100ce29fa7f7c99b14393bd6416902a822f017475b81171d8e3b0475b8eb91efe2dc646f874d21be0e4445288190f57289c42189af1569045e02e8ec71d7e3b043fb87030b26089c7bf874d20c2410c45288db1032266c5468aab15ae1eac421896b06160e2c27b849080bb045c762805d1d760f2c7f749ab84b61af202ec5931d7e045c76289ab1fde0efc1e48eb7107a3ae477a8ec3102e16cc756859f0b5e00b40038003061e402420b842d085e0c1c5068a111336268c4dd8a830e66017478a808d225a0e6c1d2908f06820cfc08380f3064e2dc40e882fb0ed615d42b34b719d5a3ae475a8235024608145b8508fa11e42440918eb4a25b059c15d83850e7e20c435e85d50a5e159a804c3bf107a3ae40b382bb005a001c75f838107120e6c1d2873f106220bc8969009141e28444cf89a313922a0c87087331d5e017478a80890d7a09a42ea84f50ace0d0419f85750aee0bea896c333067613d4757826104d21af2895c24f1d6944a64cf8a670d253fbe3348fef224f0014000900ea24b2af451051238236185a7f7cf7b1efd33ce1138eac93573b147608fef1d760f2c4d58eb919e63dfa890c33d1f9a090c264911f939a44765508a38a237000c868c311060d33ce334881711423dec3a688e114322ada4d5cec51d760f2c334802d000633cc75b82bb02ce0e8484689e513d6267c4d58a0f15823dec7618827070e105c183830906260cdc75690b7a17a3aba679cec51d7619a440d83cb000a000c000841f19e6287c510899f1346279455c8a11035621cc25f83089fdf3b042c98fef1d7242dc75b90d11dea3b0c40b8e119c22426e4708311213543468688ec0a22f019c4f14a93934e2a4a868c66921a2445c76150d182ce0aec002800300020ea44138387082e0c4418390d1141d445e3349098a16f3b047f78eb90792000c188841d222d425e5d88ab89fdf19a400280010a1a3fbc75690971d6e0aec41e84231fae0efc4138ec31ef62ae4560899f1356283c4f581ab047642dc27850979efe0f2440d8669212d3fbe334800500023fbc75b82bb107a3f5c1df88271d8644660d390731ef53fbe113850d0cd2000c1e48fef1d860ecc47b84950936105c185911799e64456511910f860e43a64d38a129fdf3dec8568ac91571045e016876d022e3fbc1df90cf1d8643a475c910f0eb2444c75d8f95078a3adc7dc8f111e2a1e240fc8436a2273ab42d7859f0eda433c7618835220a3ada870c0030002047c2df90e101ce145c11e8eb4a20b2ee4882911194422af45085105883a4412887ceb9077e3ab43b685931d820c54470910f1d760f1475b82bb02ce20b47dc83851126105c1c5889d2222266c50690faa2231d345468aab1dee210a887c5931d821d34756831511c21ea454889a3155e2a344cd8a0d2192439c75b50ff913a2102864c8e10e9a206486450e99fde0efc08b8ead0cae1db475f90d31d6e0f1475d850d21d2167c2d788fb21da266c4e38a0d21fe4422876c8fb0a1a195c75f89fb21da283c4cf89c92212109c886c4250d7a43f4757910b823e43d2884c4ef2202440c757811f21c1440e87e82610d794406414878911a943b632b90ed21ff105c2138425204e1af419d90f3a1fa3aba876c4ed09de0ccc11d90810616025c0508497043e3ad4382828ea1d30efc8698eb7219e3b0c40c8ec121d2384454650e9877e433c7618ec10e9a3ab475f85930fde435a85bc003066642ae18983029fdf045c7568ebf0b2643b4760859f0b5e197c7618fef1336271c4f18a0d143a42ac75c90df1d6e20d487450ab8cbe3b0c32b88fb21563aec7e68eaf21fa43ec20f90fea1571db4002850d106a3adc40c90b706ee0dcc4de84170716267c24a8a5b043e3ad409190c5215643ca7f7cebf022e3ab48768ec10cbe3b0c2d7859f13f629647f78eb921f23aec80cd10120323aba880c7590cae1db4016805b21fa3ba450889a31442437c75b8f111e2a1e2404486bca1f3197c76185af0b3e20d475b90df143e28844cf89a3139227945089101023e048c7578eb504ae145c87c910709e144063b6859322064404883c417220b000c79d510389ee145c75a8705040a0a52880d0e11d5e016c8798eb504ae13c487cc3332011438600180010b7e03a40738333047613c27f7c9bb0b263afc08b8ead21da3b0432f8ec30b5e) (ReplayFast.packedGroup 6 0x205c02e89130cd222848938868936f26dc4f84e1185763ada6bfc5931d7e01747618b6b1d8200b43b68925123e3aec6bf83bf078a3adc8698db39f7236943ac8f109b4b1cdc7ca843703f23c526bfc05d124a3aec48f876d0b263afc7618b6b1d82244c6d28db31afe3ad44b88e971c213a9685e8eb69d2f1ed484190fb2242283c757899f00b62a6c2b585b71db936967618913111e31da6bfcebf00ba164c5b58ec1124a248c48f8d7f0eda244c6d28ebb0eda38463ac8f111bef2dc475b4db3800a00042c98705047e06844f189e71336268c52c89cb1f9a3abc02d856b0ad216dc2b6860f02463c826d2cebb0e861d143d987af112e265c19c8b7109ee3adc1f18da51d72106c87d84c1141e2b2451a4da582ce3aec19c81970a3e14741d08eb506860e1c382823f085209bc6344d7f922621fc63bcebb005a2dc475b90d31f72105c21b912103f242ec7574b719032107c83f911121f52dae4898b6b1d8a19a440b88a1212a21a25b5c74d124a3aec3f78b6b077e0f1475b90d31f723ae420b88e10f422a345b6c99b141a446a5b5c7ef0e9a00b4002800121ba3ab45b6899b151a1e844708eb9044e42d475a823f034227944f3899f134642b44e58b6a96db00b44e3904316d73f3485b8eb680bb197c02e48b7922a3a7a350c64d0cfd085e10b8eac80cf1ebc63b405d9d7e01747638703032e3b0c45280671d8a19a43be88b716d61a7c35086cb0cfe3a325b5cec31d8e3ae446e877d114a3afc3818b6b16da1ab4373890b1d412db67618ec71d7223743be88a51d7e1c0c852867f1d421acc4854b6b9d863b1c75c88dd114a3afc3818e8d1d2e1c6c356890a916f019c76288b712d70efc1e583c911773aec41e8eb6916f019c76286691d86001400091188efb22dc17b88ba80cf01747638ec3114a019c75f87030eda1df41df85af1112195c3ac8673214a1efc75c88dd12d6224c7508829121525ae7618ec71d7223743818877127a1ecc78887491d6e2dc41c88b26927b2dac3a487af0fe63a723dfd0a51d7e3b1c3818ec3114a1d642d98ead0b5e167c1df90d31d6e0f1475d902b0d7a25ac10c842510ee24f45b687bf0f661d2457c80a116192db6763870316d6126463b8748927b3b1c38188d7093231dc3a48b67127a2db263bc7b51afd222675f8ec70e063b0c2d783bf0eda226c44c882d10523adc4448eb9121623741c88b711b56369438d86ed033e31da5b8c40f076e0bb44604889877e1db444d882d1d6e20ac41487430e72226475f8ec70e0616cc756888921fa4114757811f082a230417982f90f0205443f98bf291130f1475d8ebf1d8e1c0c2d98ead0b5e167c85286bd043210944448b710f7e1ee46bfc7f31a1602846264b719d8e2dc47528df70932252c1b587c31c4611fc6d548899d8e1c0c46b84990f861fcc74f8df512820dac70f847f1b4d12663de8781225a12623bec76d00ba3b1c76188a500ce3afc3818e111d7223743be8673214a1d644448dd91bb62cac43b8f80911322244418b691f023a823becec300ba3b1c7088eb911ba1db40338ebf0e0616cc2cf85af0efa226c44c882d10523adc48583911bb635fc38d86e9081e423c2b1477d9d5a3b0c7638eb911ba1db44528ebf0e061df4448882d10523adc48583911d4236cc38d8403076e43f417382eb1d5e0544600c11f180138463b6805d1d8e3b0c45280671d7e1c0c2d98ead0cae1d6443c8673214a2ef46ec8c2b165621dc7e74bbda14a1d6475f8ec70e062224441896b16d23f3a43ccead0b3e195c3b68ec71d86229475f88790efa2ef444d48799d5a195c3b68ec71d7e22444148e108efb102443c88c105ca1df27aecead0cae3b1c76188a51eba19cc8158c2b110625aa815c42711e244027aecead0cae1db47638ebf1eba226c44c8bbd905230ac87e90450fe63afc7568eaf023e3b1c3818bbd1bae1e047a082f5118130ae2d7859f1d7e3b1c38190a50d7a377410c8c2b0142334c3df87bd1bb624f46eb4f5d9d863ab42cf86570eda3b1c4528ebf07ae0fa43be882910f238464b590fd0fe63afc7638703208a3afc7568eaf023e2fd474d8f4100aa01dc2b4496b8b5e167c75f8ec70e06429435e8ea30432313c0508d0d0f7e1ef4750893d1d351df63b68ebf1d8e1c0c44888c105e61e043c285630ad2016c75785dd068a1fcc374833b1ac9019e32f8066887f0444757406780ce0efc02e8ec71d7e3b043fb8703005a065c815843f1d760f2c1e28ec51d6e1db441690bd1f72226c4498eaf0ce6426412190a5195207d413a443f80ba3b0c7608067077e164c21f8ec50792205c75b883d1c223ae221fcec71d823b0c46d88a5077e3afc3fb87030b261db43be8eb9087e3adc4168ef51f72224c339842f213242944848e9c887f236c3a688190722210c5558aad155e266c4cf89a3143a2b645488f5d12d610fc3d4477da05643643be8eb6a0573b1c7608ec311b6229475f87f70e0641848158ea121323a723bec76d1d8e3b0476188db114a3afc38185b1212219cc852877d105221dc4838ea08efb3b1c7608ec311b60efc75f87f70e06224c84c8b671d3a241c46488c71bea1d241b5877d1b4e44b61d588c0a1331e0440982ef118142463b68ec71d823b0c46d83bf1d7e1fdc381889b113220a44838b710e364116374852f0ac52dc674e8781082a)))) (q (q (q (ReplayFast.packedGroup 6 0x1b724d5c49709da0c2c19984ce89e73b0475f87ef1d7e1c1475a821f0dfa143476087270b2626ac46b86d711d61e84546899b138e283432b8ffb21521684756910b1d5e095c27784f3082e0ccc8134ffba1fa096c75782b5023643d24d5cebf0e0a3ad410f86fd0a1a434c75b8ec1005a164c7468993132226561c583af115e26ac4ca85b11d5a410c24b835f1ff5410e39680050006105c1ba8fff94460c4c8874ffb8656125a4d5cec10e4e164c2d08ead101a0d6427982571d5e0cec83e49958b6a087c32b880d06320d647fd849709e6021421389aa806b3b0c75e803513293f3e39687270722437c50cca1d13363ffa4d3c83521ce168418a8eac932b3b0c75c805d1d823afc3f78ec111c21c9c2c987a1151a266c50e90df1d6e20b439387a11522268c5578a8d1336278c3af872d108222744488663211902464d389cc806b3af402e90431d821d7c75f8593006a1b2c4ca821f0e22286475d8fcf11ae26043f78ec10e5a1c9c003800500023afc2c987a1151a266c4cc89e3143a425432b809121e23adc20f907e9f9f3af48218a191d763b0475f87ef0a3e087c2c98e8d074237da50cc7110d963b0475f850d1f9e235c47589810fde286262ac6572151286686c8eb7043e3b043938007000a000475f859314321e8484a8a8d1336266432b90a9012316842c38ead0122310c3eb8c54a15316d482790b90d793f3e86c8eb70a1a087c760872d0e4e001485487eb131e2274858838b1f9d42c639680050006126c24a830b082e42b688a8376a153436475b872d0e4e00142c98e8d07160dcc50e899b151a1e941858657092e109c21286bd062629062d08eac94331cb4393800513c627944cd899f151a287c7f09028932b3afc75a871d0ce643f43748eaf0ac615b43f790a8806b3b0402e802d1d7e164c01a8ebb1fea29044ca851f090a3ad450c89e3133627ec859811b0246048484ccead1d5e020c06549958b263afc7608ebb1fea290446b899514323ad44d9811b0fde42563af8727000a00043d08a8f133e296c30b86130ada16dc2b1908f8cc6069a4cac72d0e4e278c4cd8a8d15561e843f590ff13293fd60fe821f044e3ad4756823f1432048c4f3828f134627fa520c72d005a0014520851f1d6a28644f189e51336267c4fd8a1f2166048c0908ead1d5e42f404a8eb694831cb439380051322417444e838b07423f3c75b4a19800a00043d5c23f034100d6760805d0ebe1cb439380050b26143486c8eb7006a235c50c87ab113a26543f587a1151a266c4f18a1d06e60ddc1c5841709220d7c40682ed0f06431c75a89b3018a0caa4d9c00500020ad411d81a08f57436475b872d0e4e1eac1c589b29433235c7608ebf0b26087c1138eb51d5a048c3f7875f0e4e1e845468a8f1336267c4f18a5b218e15b430b49b3936626d23d5c72d0e4e00143d5837293733fd450e49b58b26424c3d449b3a1b23adc002830b0922105c1bb8a19143926c684987a0806b1434760805d032e264c4c888af116200d410f86dd901a0bc40ee40358a1a264c3f590d91d6e127421e893910ba1cb43938177005e00142c9905d07160dcc50e8a1f1336267c54689e50f421e9446c830b057a195c24b8427084a0c4c1868ead006a16c42d089b113661af44dc89b50dba43f45688a411d5e247486285051c49410e7608727000a00048218eb911c2423c546909513361a1c858508f91c2164c85050439d7e1c1475a86fd1d821c9c2c9821f0a3e423c84c838b0742410c75b5099a0ba235c84a87ef0f414256396872721272a44848c9a3155e2102847c6fd0e4e0014000889d0d0e26544c881a70fd6235c4f690618f4226bc54b505d93261fac74650438e5a1c9c0028fcf86e628744cd8f819556211a746c7270006126c24a90290616105c54b8d7f860e24f64d78a1689331d5c48083b310b5017632f805c831b3e046eb405d80ba06345b58ebf1d8e1c0c0cb8ec3114a12644f8893d1d8a1df43348e8d0de219fc3598930927b3aec452870312261db46bf8eb911ba13ec4b38ad71336287482e8eb7057620b43ac87490f6624f26bfcebb1afe3e561df83c521a935fe3b688a50e06221c74b8d7f18ef244c46687af18ee1fcc7c0c87f1d353a5e5b4887f165527c67638ec3114a3afc381891313e112660c68ec71d86229402e8b6b1d7e1c0c0cb84991d8a1df43348e8d0de219fc359892c9aff1d643a44b6b8dd6429224cc05d122606345b58ec71d86229475f87030eda24ac49490a50b66195c3ac859f0b5e3ab435e80a11d72242c46e8ea110ea24f2050cec70fe63b0c45287030432109403384990e9221d474d8c4f0f7a0284686488790ea221c6ec44999d8e3b0c4528b6716d21ee424c4b6b9d8e3b0c4528ebf0e0627c62c98ec10fee1d3446d896315b2267c54787a089b7136c1c3483d86be20320c6c65f03191a86507824f95922a6a0c6c05d12263afc0cb85931d862dac7608d7f1d8a19a440b88a110d22ae44cf8a0f13e20efc1e583c91d763adc490892702ce20f42d98eb91d5a1d642cf85af1d2e1a841e48eb702ce0aec1e58ebb077e063439f83890cae10b435e418d877e0f2c75d83c91d6e20f475c8167057619a43a488310d7a10b41c0818d0a2e093c84984ea831b3afc75a871d0e0a08140c68c469d2f0aec3a19107071127c67618d7f1d8a) (ReplayFast.packedGroup 6 0x12fc60349958b36172c2c84993810a10e247dc3df0705226e05d81ed046d22263a485551fcd221e17582f1065121e60dd8835880e076a416c2bb02e207bc1c344db9d6e136c1c247bf8f7e3aa44a68e9a8f7f257c4a38e9e8f6708ec08a8eaf0f662e940718be48f67037406d8d568cbf08ec08a8eaf0cbe2f9c0718ba68cbf036c06e8d588bdf2b4c4fa40d381a63ab22d9c0492185168611d826304a63abc75a807d023a039a28bc07f060d14361e3886a843f3c64757405d82e205cc35e4005800e001440c83951db100d675e805d0069019e15d88270e91017632f805d00ce40d20c9c0e9014327244cf8a0f0605019e761805d0ebe1cb43938ebf03263b1c45280671d7223742d987591d5a02847888eb70722145a050c7b50f661ebc3f9830f1a21019e76181931d7e01743af8067077e434c75b85b30eb2167c2d78657078a3ab475d821f16d624ac49480a0843f3b0c0c980670cae01743af88890ce61efa033cec303263b1c4528ebf0e0601743af821f0eb2019c5b5888718ee3a5c3a440679d7e017476181931d8e1c0c10f8ebb1fea16cc7568759114a1d7c43c86730cda42945de8067165630ac4148748843f1d7c75f85b31d5a3d745b5892b12521d642cf85af0cae028605086bc832701743af802d1d7e064c4928923123e3aec10f8eb90bde0efc1e28db31d6d087e2cf85af0cae16820c9c05d0ebe00b40c983bf043e3ae42868ebb078a3adc7dc87591e221e246d2450d8b66444a10fc193077e3afc47d90d31d6e0f1475d850d205616cc756859f0b5e195c876899b138e443488441939d7e064c75c821f1d7617be2d98ead0b3e16bc80c421f9d7e16cc756911307be3adc86f8a1d133627ec52c90f883273afc2c9821f1d7616cc756859f0b5e195c0c98eaf21fa16868788df68327047c7e690510325087e47d805d0e5a001475f850d21b240ac75b85b31d5a167c2d78657043e42c41c58373143a266c87b811f02463abc75a90fd04ae413c35e8425011207ea10fc657043e086475a86bd21fa3abc885901721890e864d78a26806b197c01a42278cc6227434a41679592299a088c50d1d7500d67608ebd00ba1c9c75f85931d8600d44f881111d7223841139035124a059c75d83c51d6d089e470872d0e4e3f3c75b81671d8a22841134167805a249475d87ef0f422a344cd89c7141a3f3475790bd1dd23ab2088c9131d8604447628669114225ac893886c822327c44928ebb1f2a3b0475f89f1124a3aec489805d0e4e164c0b381111d6d059e3f7802d0576059c41683a1070e105c8908eaf067241f485e8eac822327c4761892516e23aea01acebd006a0442113d0932141044681a805c806b3af401a85931d7e3b0c7608ec711b601743968727114a1fdc4d840359d863b0475e805d0ebe00b475f8197006a0efc0888eb911c2089c36588350d561adc35c85870b12243c2d08ebb078a3adc4168f151126226c02d855b130a3abc13a82431922327c2f78cae8b4323842c98993151a16844cd8eb7141a269a41ac6cb1d8223841df805d0ebe1cb43938593132a238441a8eb70b42264e39390a08b430e4439687271522268c5578848844f3b0c7608eb911c20efc02e875f005a3afc0cb89930d461aac35b86b90b0e162448782271d760f1475b882d1e2a226c02d855b1d5e09d41218c91195a17b464f42279d863ae4470875f0e5a1c9c2c982270576059c41683850fde224c1c585a093273b0c7608eb911c20efc02e875f0e5a1c9c4c989959d760f1475b82bb02ce20b41c2838911260e2c20b889d10862db455549939d723b0c760805d1d7e164c4c986d7044e0aec0b3882d0712105c5b6909a93273b0c7608eb911c201743af872d0e4e3afc2c988351d6e0e44113890f1052224c44e851790862aac4cd8a1d1771089e7618eb91d6e0e44470872d0e4e089c28b899313221fac2d0c89d0f42210c279ca9104b72af455742279d863ae475b8391032e3ad43828dab081a077417583b6822300d41df8ec11d7a01743af87271d7e164c8698eb7078a3aec279825b0d96089c46b88eb12fa2264339871d18aa161c2c487ef0f422a34547899b133e271c52d85a11d5a442c757805b04ae159c77c8110844f1b2c02e83bf21a63adc1e28ebb1d821d7c3938ebf044e1aac38e821f1482143439385930fde3a341c59043092e13bc18582570f4a3abc54b90e10dbb26bc4e842278d9614347608ebf0b2616d411386dd0e22315421387ef13551b76365871d0ce6411212dcebd00ba3b0c01a83bf21a63adc1e28ebb09e614347608ebf0b261b7410f899511ae1b5c475825b18aa29042c3875f0e4e164c3f787a1151a2a3c4cd899f138e296c8858eaf00b6095c2b382b51df315b4891425b84b63fec27789c708ee1fbc4cd8a8d206d265610f83bf21a63adc1e28ebb0a1a3b0401685931326264482e87eb13291b7675e805d1d8600d41df90d31d6e0f1475d84f31d821d7c3938ebf0b263ad436e88d72066161c2d08ead02461fbc3d08a8d151e266c4cf89c714b6442c30b8eaf0ada3be2819c8eb0dae235c75e83bf21a63adc1e28ebb1d821d7c39687271d7e164c2da86570fde1e845468a911336268c4f18aaf206643fc44c5033800a000433186730346413c35e823b20651b761df90d31d6e0f1475d850d032e264c4c888af1162)) (q (ReplayFast.packedGroup 6 0xf5e76283d71d750f5675d83d51d650f7675d8eb307ba3ada26cc4d91d750f6e75d83db1d6d0f8e76283e31d6d0fa676283e91d75138e2718eba89af135c75d44e589ca3aea0d7c1af1d6507060e08eb2931f263c7634f039e063b1a096ceaf025a3ab212bcebb1d6a095c75745d39d7a174c757405980b23aba028c0511d5d016e757805b1d7915962b28ebc87ef127442e819707ed07760cb827703b90fbe0cb849d06d20fba1dac369087a05dc1da43bb82ee20cc1b483ba83ab09dc0cb817703a9077e13b817703bd07660cb827702ee07620edc19702ee076a1dcc369087a20cc0bb83b8864f023c21e83268a433b1c2908eb48a2b3b1c28a8eba900f3b1c4038ebe90033b1c4008ec08a273ad42898eba8a373ae428d8eb482733ad409c8eae8a133ae42848eba90073b044018ebe82873ad40a18eac82973ad40a58ebe827b3afc09e8eae82633ab40988eae8a3b3b1c28e8eb8828f3ab40a38ebe867f3aec19f8eae93232644763485b90b63b0a24bc4971d71125624a8eb88927124c75c47c38f863b023e4c7c91d813d4e75c8f531d751ec63d88ec08f771eec76047bd8f7a3b027b4c0d70bc6023c7b440c181823ab218cceb906323ab2190ceb906423b0218dcec106363ae218ecec1063a3ab218fceb9063e3ab2191cead06463b0211cc2391d810ca63c7843d06510e7e75b839f1d710e9675b83a51d610ea675b8eb107523b0a1d1ceb91d860e8c75b4cc59d86331475b439b9d620e6c75b43b786d220cc21e83b683230644758485590aa3b0a23bc4771d71122e2458eb8891b123475c448189023ae21dec43d02ee20cc1de447588ea3ae21d9cec31d720ecc758448989123ae21d5ceb107563ae21d7ceb9075e3ac223fc47f1d7111ce2398eb886f70dec75b418983123ac21bec37d1d6d074e75881d31d690a5e14b8eb485530aa475a42a7854e3ad2861d12b1d75143e75a850f1d75087675a8eb1043a3ab20e3ceb31d62071c75a412f9d6a04bc75642a5854a3ad2110ceb91d5a088475a50bd9d7243bc75847159d7e1c5475a47199d8e3ad438c8ebe82773ad4757813b1d7d3b4e75a8eb31d5e3b4c75f48bd9066217445e45818bc614fc2c045638ac63af276dc8331db519263248ebe8ed31da4762476f8ede3b123b6c76d1d791dae3b58ebc90433b0c4108ec487cb0f947625039a0723b12168ceb305a23b121f5ceb31d760fac76244299d7210a475b43999d720e6475b43d19d660f4475b43df9d8a3aec1ef8eb688473ae475b84231d750b5616a8eb0a0134024758437f86fe3ada777cebb1d663bbc75b47c18f823b02282c5051d811f163e28ec08c8f191c75f4ee59d5e3ab47728ebe8c8b191475f47af8f5e3b023dac7b51d81187630e8ebe8c37186c75f461f8c3e3afa30cc6191d7d18d631a8ebe8c6718cc75f46378c6e3afa2d8c5b11d5916be2d78ec08b47168c75f459f8b3e3b022cdc59b1d7d169675f85a51d811ede3db8ec08b533b042d48ebe8b3b3afc2ce8ec08193032475646318c623afa2dac08f0f1e178c2da45ad9d823ab42d68ebe9e433c8476045a79d7e169c756462f8c5e3afa316c62d1d7d0cc63c7808f087a0cc2197c78f011e10f4197432d811e1e3c21e832c926b24e442e849d12691dce29f885d0ee5176e06b85e30a7e176a3adc75b1d853b467628ed11d650e1e413801d0036105c20d838707463ae285dc761216f246c76e4fdf91c23f7a85ac0170ed615a2099c91b02663abc19e87670b8a1fa480f8eca8f57056c3d550b3858e0d0a858c0170ed6159a854c76112361f8284dc3db079e0bea84ac333021f043c75743d387a60f8c17d509382ba0e5483f90190301423656389d6a0ff057440c839506e526be4d789e0a0fb0dcc4cdca1d133641764eb817ea08b0e2c1ca8384a087002c0bf43e59d660f9475b44e789ce24c435d8270a07b198c0e2c1c51d6506ee0dd8eb2931b2634763503581020c22656c8e1195940ce34f86a30bc140667f789d69ff710741804ff581020c0a217ceb7085e3aea7e7c15b02f6069c7cad0a713ad3dae00e801b077e0f241c2c3851d6d3d76024815b1e3308f40d14efd8ec2421277cc3d31d6d3b662dc80309d2f433c762449b89363ae2746c1b5056937de4f8868e9b670efc15d4dab87ce0f5417d4da58fda1e82656c81902ba0e5442489b906e9324600a8aab158e2662449c8931d8931de4518692912322447624c558fda237c3d1483d8c4620f244bc8971d8930ae1c38eb6980f1d8c603456b8ad63af260ec04b01020052605c81b0e65137626e8eba980f171477e4c0587a20f8417d4ba78ec21fbc7cb49299d8a24a475d47ff83fa05ea3f3c04900291f2e3b187eb0ffe2e9c3f347c78dea1bc42b14759807a1d6429e432581020cec81e42399d720c94756415382a60bc40a7422f84721a9c11745058f961cdc3e345038036009406542d38a060b4c28241098212040c0154bbd877e0f1480482ba93e3199c4f88ebc80af015c041802a87030f741c048998e7a1d0c4484895912a1cfc44c4bb98b9e159a5d3c5b91d7d2db62a985d70d6219ea4f8c6630cd215ac3b6c76d1d8926c629685b70ec6152215dc3c507963adc76282bb1ed526ae2c386f50d79269e0e381cb0a45268e413885a933f267c4d18c210956302a4d1c4ad095e30124cfcc35183a) (ReplayFast.packedGroup 6 0x23be75c88ef1d85239e76388e71d8523b676188ed1d8123fe76088ff1d8511f623e8eb891ef3ae476388f71d85240e76189031d71241675c89051d81123e2478eb892033ae476089011d8523c675c88f11d8111ee23d8eb881ab035475640d181a23ab2065c0cb1d59033e0678eac82e705cc75b417182e23ada0b2c1651d6105a60b48eb0836306c475941ad835a3aca0dfc1bf1d6512467768eb282df05bc759416b82d63aca0b1ceb302c63ac20b6ceb302da3ada138c4911d7109ae13b80d7093a09c2118c277032e035c24e826a811f05dc0478277046108be0bb808f087a09dc11741b5836a3aca0e7ceb3039e3ad20e5ceb103963aca0dcc1b91d6506ce0d98eb2830b061475841d7832e05dc13b81d687c33acc1f08eb687cf3aec1f38eb287db3b141f68eb291673b1c4598ec291573b0c4558ec483a33ac40e88eb4839b3ad40e68eb2806f00dc75641c99d620724759405380a63aca2bccebd0af23afa2bac5751d7918863108ebe8c7718ec75f46398c723afa2bfc57f1d7d3c367608ec31e1a3b12415c82b1d8920a64148ec4905f20bc75b483190623ada413cec3104e3ada3d6c7ad1d811ee63dc8ec0901724e43c7880a901f24e43c785e3101d204e49c85e30f1e204a311c6231d7d189e3138ebe8ffb3b043fe8ebe8ea71d4c76147579d861d5c76047518ea23b0276fcedf1d8903360668eac99e73ac46798eb88187030c75645ab9d7e16ac7564ee19dc23ab2063c0c71d5900ee758803b1d5902fe05f8eac807b00f475640839d5e020c75645598ab23af22adc55b1d7915862b08ebc8ee31dc475e45778aee3af22bdcebf0af63af2030c0611d79015602a8ebc8acf159c75e434b893a035c1a5443986d210f421c443386d210f424e8432811b023c06b808c9ecf3aec7b38eb886833aec1a08eae9f0b3e1475b4175832e0da40bb81748afb15f475f4ed79d7a3abc76b8ebe901324e43c785e3101120363c785e310190cae047878f0655241e49c878f1066241a484c939087a20cc3c789088f171e2c76047898f123b0278fceb91e3e3b022b9cebf0ae63af2241c4831d7112162428eb88a5724e413b849d0a55261e4c38ec693132624763446f88de3ae226ac4d51d75149649c849d087a149214ec29d1d690a8e1518eb489a3134475d45119d76144476345079d72141c75d497792ee3b1a238c4711d71148e13b849d087a148a293c93904ee127421e85268a5324e424e843d04ee14a2243c4871d710ac61588eb485570aac75a450b9d723ad42858eba85670acc75a45199d8e146475c498b93163b1a4c1c9831d8d25fe4bf8ec689a7134c75d42b5856a3ad2325c64b1d7d19063208ebe8c87190c75f4997932e3b1a47ecec711fa3ae247ccec111f23b1a4b9c9731d8d25ee4bd8ec68a3f3b1c75a851f1d71201676388051d7d1fee76387fb1d8122a67638ec511523b0a479cec71d8223cc76148f59d8e23d476148af9d8e22bc76249259d763b1c4928ec49eb33b1c7ac8eba82233b1c0888eb89e033c047634f0f9d7e3b047568f0f1d8d3c4e7638f131d7d13ae2758eba98af315c75c411982323aba388cec70e223ad2339cebd0ce63b12491cec712463b1233acebd0cea3aca133cebb04ce3aca12aceb504aa3aca132ceb304ca3aba33bceb30cee3b12495cebb12563b12134cebb04d23aba493cebb124e3b1a387ceb50e1e3afa12cceb504b23aba386cec70e1a3afa340c19710ba14fc3404911927220cc21e878f1221243649c878f087a2432330c17710661982487c78f087a20cc48740fd81fa3aba07bc0f71d5d03e607c8eae85370a6c75a42ad855a3ad2157c2af1d69053606b808f04ee05320aac2770bc6035c0aa4157811e178c13b815682a709dc04785e301ae054a0a7c0d70bc6023c13b814e82a3035c2f1808f02a13d0606b808f0bc63d02314c6291d7d04fe75a813f1d5904d675a81351d5d052675f81491d6918963128ebe818b0314756463f8c7e3afa078c0f11d5d02de05b8eac8c7b18f475f41459d6a3afc0a28eac9d933abc7648ebe82833ab40a08ebe817302e475640f581ea3aba09bcebf026e3aba277c4ef1d7513d627a8eba846b023c21e8277046910de21e849d086d10ee24e8369087510c61b4849d087a10c211bc177011e10f411b4233887a05dc13b8232886b127421e836908691e363c7878c8abb157475e45558aaa3af2086c10d1d5d176606b853f0bc617622f0c53f01ae17822eec0d70bc617722ebc53f0bc6175a07fc0ff1d5d03ee07d8eae820b0414757410182023aba085c10b1d5d157e2af8ebc8aa7154c75e45578aae3af22e5ceaf0b963afa2e4cebd0b923afa2e7cebd1d7e173c75745cd9d7a173475f45d59d7a175475745d19d7e1744757411382263aba1c4c3891d6d0e0e1c18eb689e313c475d4115822a3aba765cebf1d963ab2428c8511d85195632a8ec2830f061c758484f909e3b0a42bc8571d85214e4298ec28cb31964761465d9d6219747614195832a3ac232dc65b1d61195e32b8eb090b321647614895912a3b122b4c5691d79223e4478ec490ff21fc76243d99d8a0f64759488d911a3b121f9c85d032e0da424e83f29df33be476243f190ba12741b483f087eb21740cb836907e90fe60cb849d10ba0da41fc437986f23ada265c4cb1d750f3e75d83cf1d6d))) (q (q (ReplayFast.packedGroup 6 0x1e044194eaf99ca3c8c02a868b19d210540ed819119923fac7468ce111521f441c88ce71d5b25ec24d4e8d8abe155c6d5cce30d0a3372684c1870ca2198266bc661038d32fe1ab83448c6f00544d2817f15422772272c7710eda16dc2df8cd7197e2e2c31e863f19ca18dc675896f118a24bc49686f90de23164671856501c63c8c65b819f09ca333a66bc5bf0ee21db467689150fba201c1a28cb68c6f235c3b887750e7a1cd465f8b8b0c6e0d9431e87c9101633744b98ccd8d1633a265fc0df01ba32dc62c8359069213a262dc71d0e4a1ba43738ce119c617a46738bbd92f22614676885f19d1264e02d8568929715042b1426784ce264c5de8dab0a2a33a40e3894b18b609ec7f58c16929706dc0da82631a12335c4338d1509d20cec65f426785e60bbc45c889f1326064444f82ef05e622e46d58ccd0a1233a45de8993038e1c1c686894b18b6099c38f86cd0d9e126a4a5c7071a1a09fc13d8b95182e0d941158d0f0e3e252c3758d14999b0bbc1738391076e33326d5c2ef05be0f1c1f88cd6980b1b9c33d4bbd85de0b7c1fa83c919ad26564db8a4293270bbc17383bb072a333249cc35f06b6265a1c3cec3070e3ada47dd0b51d7904ce75f81331d590f4e76283d31d6d127624e90b2913342c475e485d9d6a3a3475944e79d76426c75b42779d6e301475940d7927209dc42e80d709cd14fe29f80d7206520b64168eb687033aec75983811d6d221e5de8eb089b7136c75d48359d8a3aec47d8eb68f97226476247c79d8e1f2c76045a19d7e2654757443d8f8e3af20cbceb30b423aea0bbc19702ee20d21b4c369087a264c75647599d5a1d64760478f887a1e3c44349a79d6610f424e89a71d612ee675d8dab1d6520f63c7883c8213042475740579d663abc02b8eac96db3afc7578bb91d79268e76189a31d6d226e0bb843d1135140e2818eac90f305dc43c45e38bc621745b648899d5a222475e504fa13e3ac20c6c18d1d89019e75b80671d853c4675b8f111d893ae68278eb09d2f3b0c74b8ec692d73ae44b58eb0a17f3ac475b8ec5217e3aea860ceb11d72430475b50cf9d623b1475b90f11d71431e75c8eb11d76436c76250c59d623adc76290d31d713f5e7588eb91d6e3b0c7eb8ebaa1733af47628eaf22063aea752ceaf1d623ab47528ebca14b3b148798ebca1073ac48418eb4a0573aec7608eb920563b125b5c9390bc62daa02ec05d1d6d421e49c85e3214941d675a8eb91d763ab485c8eb09deb3b1475d8ef51d6d12667588eb91d86126476049b393663ad2836ceb1210e3ad201aceb10bc600d2315c27701ae18aa7fecec51d763ff475a4f499e923b127e0c53f1f813f9e7f38eac9f8b3f147564fb99d623adc7dc8ec49f3b3e747625057a0ae3ab233ccec71d723b0433c8eb4a0cf3abc3c785e320ea3ab27e3cfc71d593c567588f151d6d3fa67f48eaca06f419c7564ae984ee3b1475d819715d13cbe75f8eb51e5e3ab2814ceb51d623ab48368eae9fbb40a475c4fd9a06e3ae27b8cebb1fba3ae2683ceb51d623aec75b8d071d713d8e75c8eb11fb23aea45dceb911763ac2779ceb31d7e3dc475e472584ee24e42f18724853f0a7c75a429985323ad2150c2a11d69094e75a8ebb04a63aca131ceb31d76098c75741bd837a3aca128ceb51d66094475747219272178c13b87208e3724e42f1871a8e3f24e413b871e8e4709dc49c85e30e4524c649c885d093a24c2137c277032e1274137471d84ee178c38e4275832e127406b827484db09dc0cb80d704d909ce13b8197093a035c13947139d7e1c4c76347179d8e1c5c75a497992f23b1a4b8c9711d8d24be49c849d10ba24ba49bc49d10ba24da499c939093a24ca496c93910ba24b2270c4e11d750976759825d1d5d097e75d825f1d65098675d82611d5d092e75a824b1d65093675a824d1d5d248676389211d75247e762891f1d8d23067608ebb1ec63ae2042c0851d59022e0458eae811302247574087810e3ab2215ceb908563ada216cebb085a3ada212cebb084a3ae2213cebb084e3ae2274c4e91d75137e26f8eba8207040c7574107820e3aba079c0f31d5d19c676286711d65222e4458ec4910b2214762487d90fa3b12337ceb30cde3af20e1c1c31d6506de0db8eb28cf714fc42e867a8cff21740cb867e8cfb065c29f867c8d0714fc0cb885d0d0519b675e866d1d8913b62768eba906720cc49c88c0917324e442e8833117122fe49c885d117d25d64ba8ec692fb25f47634985930a3b1a440c8811d89220e4418ec490f721ec762477d9066217449c877c90ef21dc762487590ea3b12776ceb71d623bcc761482390463b0a412c8251d8521364268ec291633b144588ec6875b3ae41d68ec2873b3b0c1ce8eb6916b3b0c45a8ec6915b3b144568ec287633b0c1d88eb8874f3adc1d38ec2807f00fc7584343893a0d0a408c9390bc620421a4c0d7093a0d221a2c0d706890d1e24e80d7068d084e75a82131d59085e10b8eb084333ac410c8eb884533ac41148eac842b3ae410a8eb488f311e475c42259d72089475a42239d6a088c756422d9d7208b4756422b9d6208ac75c421b9d72086c75640bb81763ab20c5c18b1d6102f605e8eac816b02d4756496d92da3b1a4c0c9811d8d25be4b78ec691d73ae44758ec691d33b1c4748ec0921724e4419843d1215) (ReplayFast.packedGroup 6 0x71c76286a90d6215cc2f08f55025709440e2400599ca337c35f82450dbe01e45c587f90e1629e455489d506a20efc00282d90256027404c8c111fd6076c84983e48ff30a1c0ef8feb182100161df86bf0dbe1c2c53c8aa9154e1fe43c987cd21e6071c42e83e503fa001484950f38cce15ca877c2450d121a1c8774a8995121cca877cce50c42337262dcce50c3625f42b04a77918e1af2371cc5b21de25cc676897b19d6230c122862719ca1b8c30e8cdf0d7e188c66e8fd1171610543428ce321e21c2c53b8acd159643dc37790f2a1ef3fac0c8845ea1e72e2c672841519ba1a1467190f10c9a337c35f8b0521e60ad436a866110a622a4426885511c614f433f8cc9003606ec87ac38f070943ce66f8b8b052e06dc60881db013a00dc06a50f1850e0a046088c591fd607640db50ef848a188c3138c5b19ba339475fc7810d0a338c20a88bf106621f44288ebf19d943b620a90e79066214275bcce919ca1fac1228ced128a3c4c4c8874d11ae1e8a62dc2450c46337467486270d1633922f8c04d0aa109162f890e719c2316c1228cdc98b7316c2f88cdf0bf217f475b50e798b617c466f85e70bd63ade67282af1715316e2f88cdf0e0a339475b90b10d3e1ba467085e50bd633745c580790f060d9462d858102aa4292327c6a90d5e05d22f8c64f19c617c4674868921a5437e07d80f5005517c62f890df0dae439c672864f19c61a1486950e7855e1c944be50dfa1ce437c22f50e78be2046c2c981fd054a030c05789bd159227f43828294a1bf10543278ce30be201d42978cdd0d0a339415781df03211ebe39e87c28c9f17c43d78ce10c9e33942f690d2977b06ec33f888288bf33ac22f8c108c9f1b2c373871d055d17c65c5864f0f5e33842f890d28c9f2e2c3278ce50c0e434a327cb8b0d96437c091811f053e193c5de50e182de1af25decce31716338408a85f10bee337467380790f060d642c0843d0ad61db44088bbca1bf338c5c590df19c217c42fb8cdd19ce01e43c185811e4210f42b5876d101e2ef286fcb8b0d96193e2c386e9210e193c673860921a543764129032a1b700f402b464f8dd2338c3278bbd0bae1db286cc017003e032a86ac257021d42d637a85dc848b337c1228ce70bfe180c6728b8b1d6e0aba122ccdf0f5e338c3c182450dd21bdc6728c590e0a18045c58075054a0d942c085570baa14dc7a080d3004a0cec65b8345058e333c84dc19f038909163c18cdf0f5e338c58280790b02155484d8ce50e061c0437f87050c021a1c5c58ce9054a0a6c4bd8973182231646758ced1186091485a885508bf117c66450b58f0614dc2c085571a1200ac07a89f98b1a1772122c1e1082a0d94351865b03b642d40a88597040e091447289f9148e2b3a85ac5dd025d426e364864f99c61c6c5de8981130a25e46758ce91122193c41086611076064466447af8dde426c5c590b50f5e154c86a8cdf0c06180404e859719ce339460890210d9e1c6c4c087c90b16175a86ac52f0f5f435484d8b8b216a047c3778b0519ba181c304856f0bfa3394673855f0aba174c66f86cb210e16d44c290210f5e33a43a4864d21b200ac04486bd1046228441450d98c9a34240d8867f1e19435684d8b8b21aa33742fe853b19bd435601c909b1716154c2998fc119be180c67350b5807a426c5c586ef216a337c06785fd0106163466e85d90aa542d685a90d38a5e337285ac5870dde426c85a8b8b0c0e339415480cb0bba020a85acb8b0242048c041870519ca1c7436586cf01a1426e377909b0e0a3394858c6c90e39427e62c827d1821426e84f8cdd0dde15bc2af855d055e2c14672909b0bf21a2c66f8ce90b0e1b4429d8539216604bc07a85b500561ebc85850b38b0e1772858c7491a12213284fc0770aa60abc7e0909b99ce339430285ff19ba14bc66f494b99ba33844a58ce2a067208c35e4ec787160602762c6d31d8719844284ec18c9a19ea75fc93f19d53af620b84f09d77058c01d80569d6f339c66f85610bd21b346708eb58dd21c72758c99d00293abe2a88ae9802a3c9c4ce41c38de619f40e1456199ce337c67587950a0910f621e805b1e4601547578ce90ac2338c33486890eda33743648eb10aae3384759823d15d21bb462c4561887a016c79180550abe15843738ce10d92193433f8eb115d23ace14f82af18b203745c54ae9847a077438f8c59080e1034139826d1992249457481f51d2e40e41c882709d630aa40eb8fea9d5f10f402d8f2300aa007c00b841503ba0a7c15782a918b22e2c0658c1101ba047c04e8ce10c36337a21ecf2300aa339421e8ce30d0a1a1c66e8ce90f0a10540ed8feb032230446648eaf10662144675845f88be126a757cce5087a338c79180550d0e33a420a81db1fd63044361819103ba19a47468ce10dc2016c03085bf0e1629d45698ad11d5e33b443f8925110e333a757c5bf11521f443ee8ce7196e25ec4038f13069233ac46c891c887b33947468ce10dc23c8c02a85610ab633742f6868b19d2105432681dd03b63fac0c88c1119921b0c757867f0d3e1ab421e86f319da31640f08eb10e1629dc56689ef041a117c675897b10a2190448785a49d6324fc3be885119d53abe672855b19ba3c8c02a868b19d210540ed819100422c1443e888310ee33b41c28eaf127e25246758ce710a2)) (q (ReplayFast.packedGroup 6 0x1a61248cdd05b233946668ced000a338431f824919ba0014670897b00d2338c4a5854109ca087a034c41500d20b6467290f121ee2e2c03a81de80d3092416c8ced000a33841228069053619242e3891b04ae171409445c7848a0b64672800519c233b43728069052e30443618249053619242c2870b14ea2b4c5688cdd0c86215c0db8ccd0492215c1228f13000a338467686e512f622a44418ceb11b2333c470891d078a43143688daa8b0b092466e82d919ca33b44a2858480d3092466e82d919ca33b407180691292251467385859d7e33a2071cc59000a33841228cb701c6057e09d811480d333b40028ce10c7e0ccc2c2806904920b6400282450fd63c4c0af86430b26171c27784170602285c51e8a970f4a1e9c3a688d70d0722a44c845c78492215c66e82d919ca220c6664585849201a442b8c5905b233b412284bd199e220c0dd8991048604ec53b82b480d333b448d8c59000a33840af8b8b01ba04541248cdd000a338462c858502be2e2c06e821f19c60b641228643056a1b6467687d119ce2014582835900d20d040e681c7039e3b4c43c82fb003207b404184ef046e14e423a82c482bf09140af813a8b0b245467641e58d521a0a0afc24919da001467087d10b8a339c094c4e5087a159a034cc590492337416c8ce5000a338467686e5048a046c06e8643056a087c36c8ce3122a01a4385868b0d8233a46758feb0c9a3b0a034c245000a09246768ce101ba337403483330dca2c1c53a8a7915a62aa44fa8a5713aa091c094869902be07942e383030a86284455e89a1002a00cc7f5424985b233940028ce119da1b941228b070ada1f443ee87d719ce18bc31e8cdf17161b7c35f858518b61a6c48d8e8d0e160a5c53a8c5915a603744fa8a570492171c123804d0cd6153c0f28f769d6f24f41814e8d99da1a6c48d8079048a001467087d119ce18f45c587dd196e0b64672828118b2138c667886110ce33a4671841503ba06da34dc07905b23394122800519c233b43e88ce70c5e18f436f8b8b0fba32dc5828e8d0d360a0462c81e91d6e1714272843d0ad606dc379826c9d6f098c0eb818b030a042234dce8d18b60b646728245000a338467687d119ce18bc66f86bf0c7a1b7c5c586e50e160a5c53a8c5915a603744fa8ad1048e1a6c48e4e8d80f209140028ce119da1f446738c5b1e2618bc31e86df17161f7465b835905b23394746897b116222a467588e11d6e0a5c62c84bd093a333a75bcb050502077c62c818b030a33cc08e81089d1b09140028ce119da1f446738c5b0c5e18f436f87dd196e0d6416c89910db629dc0f482971d6e3a341a381029d6f0b6462d899119d209140028ce119da1f446738f130c5e18f436f87d7160e23dc2468eb70e9a3324546883714ff2b1c53f87329d1b08d4119818b019d29de53b8c589b5719343304c5b800a338467687d119ce1e0c16c8ce5127e251467590ed19d12a9e43b874894ef12dc66c88c908fa253e0f7843685b300146708ced048a0b6431c863f8fa2339a16cc24505b21c4c38c8ced000a338466e87d119ce18cc31f898513022e2c36f8ce90d12338c32690f70cc21d6c29e8017003200f401c811d011e075c12e843e90bb05ac0028245160a18d42d3853b171604740848f55011210fa16cc24505b2339c319863f0dbe1b3c31c8ced122a215c373871f0551215e66e800519c2338c4a585410ed91b7e5c586df19bd1b8e20a883285b3001467087d119d9001600286e319ce0b64674885719ca25544a4841519d633b4428877d106621f43c28daa90af0014122861b0c521ba4364871f19be2e2c15486df98220274068c0d10032035216cc0050dc6339c1228b05129e43bc4a1895b114622946758ce319da339441086d310ae1bbc326888b118a186c314871f0e92337c5c582a90b16304435e809d010a0342002c245000a0b6466e86df19d21a24450868b19c63394377864d0c361c64314867b17161d6c2e7853d023a00f236fc2d919ba001436f897d19ca1a1467186ef0c9a3b1433f87cd9fd606dc84f81c68dbf0b6466e80050dc60914582856121ee186c2c386d119ca41dc34286f519c63b043268e8d0aba198433f85390a76213442a81b10e9200ac22f88cd03da1af216cc6e3048a18642b0800505b233a420a8785117a214216cc2450c42339400286e3113a1a1c8348ce30dea3b042a940058dc616dc12280050cc61bbc16c8ce90c9a1b7c3e6856d0c4201e42a9906910f226c433e8913124a333c52681b70ec62af462c8a9d0ff312e43f447cd85b233a436f80050c9a1b8c1228cdd0d16339430d87190e26158433088f710ae080c29e8c11045e00f236fc2451fd6010460887cd19ba1a2c672861b0c521b7a3e6cc11048a186431286df99be2e2c04e80d485b30014331889d115221f443b888311020b642b68553208e26c21a8d0c51032210216ccccf082a1bbc3718245160a0b6430d861f0b0e339483b8b8b0dae342432690f10cc2071c7f581910a720aec15a8749218629da16ccccf19da22743718ce7160e2c142b088d70c9a1b4c3308d0903223b6c66483850e960db44208aab158e29fc3e68732800b1b8c1228ce321de33a40028cdd0d0a316a002cce321de33a445484150dc6339c12286210c32189403c8ce50ac22e2c4b68ced0da634243fc800521e6) (ReplayFast.packedGroup 6 0x155c2a9819b0956275480388970dea22c40ed8a559a1214dc330802b038a1ac44fac5dd02092756255819b10561982255c19b0ae61a7c35184ab20720e540ae907f144a29cc4ef818302fe07f401680330b62177436480831af6034c20682c1077512ae351869f033601e422e85730aaa154c2b69007112e24944b9896d12ee227445889750bba375c6de81db03be1fbc34b82510b5e14145328c7d06162b1c25584a3141a0c024a5c91f1052401a48ed12506e5066e020865700f2117434d8573094a15542ab85530ada06440c38feb0a6a14bc32d802b0b1a214c44e88b10d2e29945338ac71592287455687ad200e1d0c40a8829207221740cd8985131225f437487c10d7a1d340fc884111c212520cdc9f90dee31f40e28243033607747ac837711cb105c27748d99e021f0242ec58d0baa215e04486bc8f5b163437a891f0f59214e2c68897112a20a437a87ad8d7a17740444777810600aa37fc3651021117637f869b0ae615542a98777200e225c3c287ad08ba20cc32c445d8f0a1bd438185550f5a20cc428885310aa376c3a48d7b0b1623343f989331bae1b7c4088cd306c6117424986550f9b109435e47ad8e060bbc3f988111bad1dde2b987030dfe20844528dd90f0a1b8a37fc6e909ca15ca372c22101a11b7e1af88108d8308e43e446bf86ca0d64087469b8ae615542a98747200e225c37a869b0e061394595469b85721cec3a2892512ea25cc4b6833916562cb458787ef0c160d0c3e1835d15c915063c6874889a71d5c3e044a58aa6129434d86210c46173c2e68dcd1b9e25244b089551baa36ec6e988c51266134c2a0469b894a154c3818dcd0b071ba4272c6c90e3512962aa8553094a225c44a8dd1104240e449285730e721d0c272896f0f06374c41d8d79081a06441dd852f0ac30b9c160880d0f91139637a8dcf09ca37344b8852f0ac1139638284e50c1636ec1568bba894b154c25286f5124a25d44b6897712e637346e98dbb1b9e139430c85cf1b8a0cf43ca8d210a0a0d4c1a3418b8316061401544e58bfe182c6e28bbb0b0e177408080ff1a4212ac63d44a5916222a42aa8553200e37543a18739105240e4415857309ca160c374898912fa26146dd8561094a12bc2c386cb1b6a31ec0fa86bc8b0737546e687050b061a6c4c38dbb095a12bc6908c7b06b20d1c086469b9ba641dc28f839111c235e43e1859985820eda2c1c97f12f636ec6e784a5095e17fc6da8c7b1b8a1bdc0fa85870dae1af22b0cdcf1ba61ce43a1869b1b89150619d8d2089cb154c2b0863f09ca15542a086bf1b9a1c0437f8703124a3d6477a90071052160c2ee86af0dee3ccc27785991b9e1fbc2ff860b1b8a2eec03b835702a23c822ccc9251baa25ec1ac8dd3101a230c48e8ad5159a2b2c21c88e48b071c0c4928dd50dfe1c0427285830b0e371430085ff1776373c03b897b06ca3d046e9880d1186166448e8a5515a62b4235fc5410dd21774351858b0b0e1c6c6e2892512fa26148038dd31b9e1ce434dc7950f8118fe3828dcd0c6b1ba438e86a30bb915862aa85570aa617542b085410e0a18d46e68263038a1c8c0b188b100f2077a2b0c55309ca15542ab856d0ac1171e49288948ac3095c2a0889d0b8e0cfc31f8561038e3bbc454907f0d33289c82086928b8f095c2e3808901ea020c5dd8699124a1c0c3f985611b9a373c5b5835f1b8a027c66846999dea401c79984f5105210e4285463f8a82095c199833f0ac224944548f591dea13bc40c8161082e0ddc50f8a2315922a844f28a13061200240d3463580f210540ee45c784ae043c09c8561124a16167ac8f328ac31fcc4088dce8a83225c44a8dd11042229449244e58f0a1e0c44a8dcf0fe6249222fc339083e0c2221ec52d0cce01342a542d98ed216042aa42498f1224ca122c8cd1259038e7918564800b038c671824919ca04a4034800519c2091434386850e0e33a466e81cf0f0a22fc419887f10aa214422f82a5052e2e2c62c80dd1eaa3b4c01281c4849304a4034800519c2091437586c90e3e0abc1548eb30dbe087c3168cdc81c704a403486f10492038c0e3871f0e0e3392124c12900d21b2436a86d319ca33ac22f895119d221f43be885481c7193403486f102520914330875b01c6339438f82af05521b7c31985a50fda339a071c1b700d21bc40948005048a1c1c0e780e3049233a443e88bf0cf61ddc7794249825201a4582895b12a2228c3458ce719d6222c4428cdd06b21d243c1880b0f5904a60348b05025225c44b68ce519d21a1c67186d30c9a09240dd81b105b2198447b884f10b243d466442d980d204a44b88ce512da33a43438ce30f9a0926034812912e233944b68ce90d0e338c32686f10d163374122867d0ae504a60348005048a04a467289790e321c4c2b08635171643dc2d3811d04023044117808f03d207bc0f68115092610fc42e840d00a20772094c12919d201a40028ce1048a2c1437e868b0d0e265c66e8ce30c5e18f4789864d21ee1bc436f86d50cc215cc3ad85c50cfa19ec7aa81b71042247c445843f0e92022c3c6412980d225cc2b090d300d2001467081290a82338c3788ec110f904a6002824500d225cc4ba856d0c92339c67087d5196e15b40028245082a01d487b843d03be159c09d8771197d01a616c8ce519da01a44a4858519cd))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c3f78c5b942e1f9462cca3d154929d656581ad00f205b40b5816f004a05640ca819b0aaa154c6118897102a20a4410839514ea077c208840d166a0dd45118a25154229cc50989df02fe060c01981fd04063e84612c0d309361b5c4d54b358962127c6394a7590420e5437a89250ae61c24611807903be29d4452840d1b512b2e2ab8acb166a00aa611c079082a077a59ac5570aa62cd40e24c11800205fa59ac9f50ae52b2e2a9855700f207140ca85551c221d1c15c9007112e10540ef825104a6092c19b841f12d20d2c5884969919e10ea0cac19b0aaa155c2a98195218a15cc4b483c502c607140e387051596252c0208b8b00561d1c20f9007112e25d459a81f508752e2e37b810503e609aa4fac6f70b1a27d2565c5530aae066c0ca90c512d20f140b181c50dee072c2aa8a551596225c568c82912652b2e3c28ad092d315542a98969200e225c4928785082a2b424b4c5530aaa2b2c2b98195104220ac4b48875171530065478ac914b52e2e49287f30dea2294381865b0e363a6c3c1881106b2359c19d8a578ba6217475c8a56965f33cc11c87c50dfe034252bd0b90d7a109410c81fa92d3154c44a855512d2295a595c38b1fb12ca655e8a690d2d2c167be80ee94af2c143a385570082295a582c1950222154c2b98557160a1634012807b0b6e177435786e90dee07142778f3300920a24199808d141e33cc56489c901de03a411e8b0782360ad2582c105020e3cca573c96911292b2e4148929200d15861d983ab1065135667980cc8513105c7d141958aaa155c2a982891c2240e477690091f72401c44b8385119e1e142078833124a15840ca8f14886b0d8c40842898aa6155414485b7033610d41e284d5112a225c40a88210e861d1c39c8edf11ba15cc557c8a512261c0c3f9896315ae2b6c5638abd15322abc7ce884289ab0a242aa855309aa25a620a8a5489ab2b9c44e84d5033610d41e281610512155c2db856d12261bd44948acb160a1c0c3f9841d160e25a44b1845308ae2cac5508a2306ea1cb43ef8aa3153629cc5648a61141e1854594830096572a7c52f8a130fca1854594c30706660cec08d807b021d2c1e56b8add158e2a8454c8a5f0fca1854199833b023613ac08781f908712c1631086251fd60ad2573c7850512104c568c8331dfd13560cd8435078a0a242aa855315a2135444a841314a92b4637b828915a22b56272862095a3066c21a83c505121bdc565825703a60a6c14b8573033610d41e285530aaa0a2452a892915a2177435185870b1a010477f80cd11ba2294485883318012b4638182ed05ee1e143c1877f14aa225c3a1874710421fcc76f83b71b4d2b2e2aa85530e0e13fc53a807903ba105444b8e21114a208221ac2890aaa155c2a98163038a071c0e586f70e0e13fc21a8a5509c2135453a841d1bc929d6391862094ab225480387851066208221ac4ff0e0e1bdc20c852714aa09ac2e787231232379471288cf0869295638386a703ea1c7c6f242898aa61554226894b033629d444e88b105120f1449290070e8e20ac52a4aa98e721d0c1998a790f861fac3f14a798666105c53bc30b060129560b083911032155c2db856d00f207747ac8a55082e0dd450f8a27159228f454d8a67156a1a5c42388450dfa1c9c46b90770fd61f8c1998f330676095a52ac4ef0dee430c0208a5514af061c0154a558b1a1e5632d86bc851329d42a98555089a252c2ab8163038a1e5449290070e861ce43a3882b083a097c37b81c702c610e41c8855714ae29dc0c880411fd600ac612858d05121af43648a5494af25fc4c3898914aa1c1430c87c111c206446c647958aa6155c0b181c7038a29d44588555089a0e444a5841914ae13e453b897712fe261c4c489a7200e2954173835b0e861ce438283b70f8618646c48d8d0f2a360a53bc1911b0129d62a98555089a0e444a5819b0aae225437a8925078a10640b181c5038e295c2b987052162295252bc1f5086929560c88d8694331ce480349b387220adc1db8b268d373d64277445d83ba3d620cdc5550aa611740cd844c8ac307e421b44ab94320dca252c6c90cc1113641088a9112d066e34d84ab033615cc25285550aa61a1c22688970e861ce481c86d30da20e542ba8dc91afa17fc20683bb0ac2377a226c57309561a7c351845d0aa6155434d819b094a1a1c22685dd0e0a1bf403c8557116225dc0ed82510daa071415a815902da04bc4cdc39520fe00cc4cd485382fe1eb653989de889b401c3a18739102a40e41ca815d20fe288c5128a27154229cc51e8a1313be2ad40c1817f1e062114423800300661d342d887c9061608e422683068d37196c255c4a508ba066c2558815207220ac33080790aa615544a5869b0ae6155c02087050d0e071c0b08d090a5e06447f5802b10a61eb442e89b31f3e0dcc6118d75144e180451e8bab156a0ab442284591ae526ce024807b02c21bf428f8a5714ea005453b88d71e021d344208aab158e278c50e89b303420ddc14d8a5494ef126c24a841706ee44447d04a75965218042ff8ae7165e3d0405b8eac94af01240b0899d134a2b2455089e5144606841bb823b14ab090c47249d5934a0052255c07908ba1a6c2b985550aae154c80388970dea22c4684853700561eb432b81db0aae154c52a419b80f2117434d85730aaa) (q (ReplayFast.packedGroup 6 0x15dc0ca83bf0fce05dc557811f0b2e0edc85e906d072224744df43b78a5e0eda255c81906e60ddc1c58391082e142c24a43b78fce06542bb82791b4a214c0bb8aaf0b2e01f41eb816115c63da40a882e70a2612ac1c88315076e332a255c74d10320efc5b98271092e0e2c46b84aa96e7105c7ff837695c706542bb82790fce05dc557811f0aea165c57187ef107a2f72571c31317192abe3f3819510a60f5c1f4827902c236942ba8577077e14bc10e803d0e9a206455781431fee0bec15b8ae7072223842554aaf807a206406a80cd061601ec013853513360e4420e911506e5266e5738d748fcf09e40b08195077e2abc4cd8feb00822abc13c819510a60f5c1f48da50a5e1f9a4d2c81906e60ddc1c58391082e142c67682708fcf047c81085750aee155c0c381910fce3d047b487c50e8a162c01585dd0d5e02323f3c819077e1f9c1c8850b19da09c424d8f0109b2334c15a47e782c20dcc5b98bad15c6288c0518aa1134a1f9a557c2790092065442983d707d205842ba8577077e16dc01e8f2101022b2c557907f072a287c5128ac914e627244ef817d03fa035408d904c955f15dc2ba819510a60fa41eb8acb1e4200f48108da5043a2abc013819101aa0b147bbc14305f53dbe03f8fac9dbf04e486f8ec3856e0bea75fd05301cd2abe06680d302862aba759cac91d1b2724074485384f215dc0ca81770b6e06541df82791b4a3a340b088190082214c1ec841f1d5b2844892837690a7206410e8083025e40a406585931e420c2c3a687ef0f4a214c5464e8d903231ca6e9c2df05de0fba6ded0210cb636ee0148eb9105241ea6d2c2790aee362c0ca4d8d925240aa6c5c40703b93616024807d00c616ca6c1c5b70fde18326bec11b024235e604180ce9aeb0c6417d4d739e4204bc0668d218daa1982676c31b06420bea674c9050f91339620c84311641338e85e82210066424a670c6cb0e3909e60ca83e507d60efc13c81c702ba41fc1ca8a23144a2a845398a1313be05fc5e2c00308bd0f6603f845e84f306541ec857703be010438281b5035e0fb41f585750aae196c7f58ce10baa0ce438e8ce319ca0adc57c8b1705f609ec13c810106aa2f12672c02b00ae437c08381231745338e5808c69020e00aa670c1950b6e0f941f5824102420cdc04080eb13922b24507845e99bf0ce403f902c99bb1bd478888cd1265334e3748ad4955300ec5544cd191b63692667c33d0fe624643f24cc980763c524b4c105021a00ac3a3841f0672224458881f512d132b64b48b1098fb101c1f74c73848601240b0841f01020cdc1bb80ef1ede287a573c3af063e0b12565c31d155f0c8c17d4aa999e629d611c80d294ab1fcc38486148fcf01f43f34853958e287404a46e384c607120cac53703290aee1ca90392089066e40c8395108d065642981950aaa154c2bb819b1042225c45681da8337065442985770aaa154c0cd838b072a0e5c7089039200e225c1c186f5119e108c4998aa8833715d42b981950aaa154c0cd88151032225c70882bb081e22c41c2817314e90aee2bb885303b606520cdc1950aee214c0cd85550aa61b8c52a83c5057640e444b840f03b529560ca88530aea15dc2b9815b0aa616dc52a8895155e2aa2522ca4714892abe2a9855515cd29564928aaf18e6237446b88db02fe05f401981fd1e4208e406a86ff0a091b8e0ca88530aea15542a98a55200e225c56586e312492b2e2a98555112e065442985750aee15cc0cd83c502e629d4554c8b103b5295681c882b10eb05d4353866090a706542aa85530b6e2b2c0ac816d10ea2254803881510522084429803318fa308c8038821072a205444a889d04a6105452a8f5909de3ccc20b8375143e288c5138ac9154228f454d8a13156a211c78187270e9a2aa263ec16d072a05ac0b7802502b2308c63e85d30baa32b436a86bc995b174c2ea812f195a1af263ec41f06ea444459a48538aa6155443a9007104206542b68895113a2054565816d072a15cc0ac85b710a6211c42287270e9a235c6648ccf083e31f2667d007112a094c20a817f14aa275c7ac8ac709de3ccc54c8a0d15513326382817f0d2e059e0b389d8966b020419b830890a7214c5594a7590660bbc20787030fe620442528da690eb2b2c0b5816f02da00a40128159032a066c2aa8553035a29d40e78875112e1e1459a8cc8999b0cec3f44cc98dea15543ad87490b16233463ac6590d792cd644b8819072a20cc492897712da2cd40fe818313ae2b1c50e841f06e92cd61ca881918ea2cd41ba8a23144a2a845398a1313be43ec0bf4c75872a20641dc83bb0582198463a84970066105c63ec17f184b40641ba487594ea073c56581ad00f205b40b5816f005200940ac8195033615542ab85530b6e2054414882110ea0e542b985750cc21b5461283bb058231d4019817f13ae2b1c50e8375083e31ca63ac5b101a530961ca85b7184a0ac41568c7d18ea0dd45128a7313be05fc0198cad8b62033263ec9250a1623745574c758962106463a87030a3d31ce4f08a3d156a275c5638a9918e530961ca85b7184a05fc4eb89e1158e28f454c8a1d156a0dd459a8c73924a3e744528846984b00cc0018c73184931ee3a68cac98e70e5420e84391b0a362c34386610d92361a612c9130b6e30941858319063e08e417d82cd0666) (ReplayFast.packedGroup 6 0x446e0ca88a104ce445488d816f2242177434f8660a2431a8c330511b832a22842ab8553038a1bdc1298c230a6e448288ac81b0ec2246c1e3886b212e41fa133c195114215d42bb85570aa6058c02091191efa446c1f381c70e0a359c2ea91152246437c0ab836506ba1d1439d8b6904ce1c7436683130f85448e0918705195a2fd288ac7050082058c88a80569acf0cec382812122421ba46b38cbf17e9448638285dd0d46163438e8b690055446e0ca85530aae15d488c83bf1142206c3b085b7123621ac55f8aa1153e3b7288cc04102c622840e281c703961bdc4fa8705117a00ac88acb69195b196c38e4b1b8672107c6568b1aa227085435e510f8e8e4374042802aa21b0f540ef510b8066442618980aca20f296c881cac9137944060ae90fca1ff048438281df18460bbc0aa8bf4a1fb206c1e3841f1d5a2cd287cc6d90b69360e3828d82a1ef1c1438e8dcc9ba33ecc5554421879219a44508dd084171074210820b132a0b4a87ac8271c222cd420b841b074630aa879c27502e207d41c450f183ea09aa031c121047a018a877ce11104e3bb2076c12101d93afe75f8610a1db105c1c450d3824242e611e80e6a15f23cc48088a30e061c6c45f90af040e0a9462750af91461c0c38d88bf17e9427e18589dea1270bdc0ef507b8fd60c2c3e143f999da124a1f9c3f305c20fe2819c02902d605bc8198748a0f3240442d4bb5a1ba1d224e3c38b04e108a641188d4842f085c11486bc829f00cc03e811f114215b40a7804902b619a43498a6514ce2b1c56489e3138e27647ae81a301d205fc11d8333072e108c28584ea829f047c777816d04a63ffc0a781df184610345da4dd1a0c23742836c40d03bd418620a88bca0a7196c04286bca08307145c581c6a057164c0fe80aaa02f0f1c0b08049048619a40739017035540661c588489fff38441c5839708463cfa7d6d12915593e46708842f105e0e227bfc51f09353df63c284091179374e10080aa87e30b1c1a482ef07e106560ca857294c723dc28f899686470c4437242798606063c3d14195864609e42bb8a630329369642e802a94c7298c1f246bf8d7e2042191c279064615dc0ca83d719c60faa191c32304f206541df85550aa616dc44489689aeb1b442da4a1380fe0ce462d845e92d301fc20f845f141e28445648abd1536288476e872d1dfe05741bb48899042244c48c8a128cbb2b1c54c432384f206546ba888906461fbc04185d50ba609e441081950aaa155c2a989691152224448f85770aea00f432e852f007a020c77f86550cb21af46dd87050e3a36926ddc083025e084c0664da596ce00ac0bb816a8cbb20341ac83651ba619724b4c88906461fbc2ea82791042155448c880f0e061d6c56a8e9f16ce41e4499432384f206546ba855504f220843ab8889010617542e98195077e155c2a985b70ada0ce420f8da5115223cc448885b12260e2c2018f211dfe0c8c0ae87eb06de1f94127c24f143d197608781bd12d10c8e3ab84d30a0a1d141918239076a00ec32e8dbb0055369648c87f30e061f945518a9b153e29cc5648aa114c2283c51c860d0c2a0c0426484c10b26046c13f830b09f61b926c4c3591021222613c8195111235d61f583d70aee338e0ed8efe99a7161c667c33b1a9d332e41088a9124a22425d6c3590689298e0bb8efe911309e44108195077e15542a985b714c61fbc3ad8bad112222244544bad867a16dc48987e515362b8e5648a0f14ad22263f787031232203c44486e90dea3a7a444c5dd15aa162c5b38888955f29cc5304a6390421d5c040841f08be283c5088ac9157a2a6c5108ccf115223cc448885b12260e2c76e872d06e1295e20f8b34942722a444849df9202141213cc2790ae5214e18f831907a50ee640c83911f210ede02490ae84f306541db83e307be369413c85770aaa15b41dc88530ba61754509874d0b2e1fbc0bb89df1dd223848308a16942715b42aa857704f236941db819507be0f8c1dc885314263ba45088abd13b6295c0ad8033072e05fa52bc55520423c443c485570082195c78a865b10b9284e2b685550aee09e46d283b7032a0f7c1f183b910a617542e9817713bf195c32d90ce90a716dc024824300fa047c07389d1139228f45648aa514c6283c42985970fde1842429c11f0b6e4084788858b0bba0cf4667834b1dd21ba437b86f517023d0433c43b9876e09e42bb81950aae16dc01e83b902ee3a921dcc3df20720efc02482430772056c0d0850393d22a844e68f98877338448048f1500f60cdc07789c91592283c59a841708360b5461543b79b4a09e40ca83bf1032058442983e907ae0edc1dc8503123a0e441b989a594462a845098f6e923b07f46714503832a369442983e907ae0edc1dc825704f2058440c83bf0b6e15b4281874d0fde165c48e839111c20c541b98f7f0f452476285891d0c22183408d86fd0569247652c8a5b158e2b2450e8a8f06e60e2c7ee4503832a369442983e907ae0edc1dc827902c215d42bb83bf134a288c5128aa114e6284c4ef8503072a1f9e019817e8a0706541eb83e90aea15dc32b8f6f0a1633b4460865b0baa295a1dcc2570aea15dc2ab803d010604bc08784d7067e3fdc17d82b700561f9c28182c504420ee410e47e786460c7c41e82c10fde0e4420e8d88876f09e40b088191b4a))) (q (q (ReplayFast.packedGroup 6 0x1f7a268c239010210741bb91111f45099e0b0912281ab233c49b405f832a1d842aa85570aa616dc2b682670aee15d406a85d30c561fbc02f85971442094453081c72272443489585b50dae1b5436584d1004a043c08d81390c22203452c8a5b158e2b2454c89bd210a02cc48989150a1641da268c251038a073c1f38edf056a144c7ac84d11e094436128801b221a0712895c1c704a2165c3f785d50ba61d6c2db86550cb244ac08d80f5027218444068a5b16962b2401589bd02d640cc05986bd119a234c89fc50b09e144ae128912b22770094087513986661f8c03f83131d6f3adc552512b84a217542e981c51f62009c083808910ba43743a488cd11a613c42898f5905623c1640688b694c31fbc40d876112360f1c77e8a9d15462af45398abb14c221cc43586870c192886315805f0b2e099c2b68d8314ba2af44ed8eff142f0574404c0331e2d017e31587ef01aa099c0ca881b0ec2155c2db856d010600f44048251025e043c19987e3153a2a8c54d8abd14e62b2455d8a2114c2283c50b81c702ba3c142c9860d00be1bf47ac82b504423fee1c78f5e9e0b033c066830b1ff6088250bc03d10361d8448d83c710e621ac343860d0b263bfc066815d1e0a0882404c2670cb200f406a80830c5617542e9875b0aea15dc0ca85550aae154c382871d1012285c0b5816302de40cc35e88cd11a6231c89c852f225544e61318101035e13d2895c0cf019a20f411988b720cf044483b4a1784c6020c01581c520ce046c7d8480981aa175413386590e3a1c1401e80830c561fbc2ba81950aae16dc2b6891b078e3bf45518a7314c2360c30a85931afa20f45b38dd7035e00aa315c0d50baa174c133875b0aea15dc0ca85550aae154c2db862b18b2285c12881c5038e073c40483e7221a196476f8fb1004e0224894d0dd0caa1d243c4885ca21b094400c80431772442e09c833f021d3ec6015810f056e0cfc5dc4a17942e098c1b48efe98b31d6c0b7865907e1285e3b085b707b2267e50b8c59216d20260ae91208c571d6c2ba8577010600f432c8f211dfe19540ae912104c60fc40e28369039e0f9c0978acb019d0fc60b5913320650da688681c481ab099c0ca85b70ada3ec435686af0dd21bdc37a862b133e1fbc06a811f00fa165c3088eff14b62b244de910a81ab14bc0ca85751f621ab435786e90dee1bd42db82670c56267c1f8803d01aa22dc7ac907710a241a206ac809101a20f48578f5902860d6406a84f106d208824cfc5770ada44a44cf912b16eb22dc5ba512b933e071c019815d00fa047c3f5833b1b722a745518a9b157a29cc56489db14c2283c30883031783029c0bd499f823e246c19e8bc1055a0a947a08f6902a20d5c6a1899f116e19e422a8cc2a253020419d83f11b722a6c5648a0f06063e8c1858417083a24042858221092d36e63b087e90fc624543f58b7591e63d6483b43f18676246c1e3841f087636e41f88d328c5706542db856d0e0a048489f8fb10dd21c14357869f04ce18ac89d8efe8c5706542ba8fb10dd2048437a86ff04ce23cc38286af0d5a1a7c2bb85531e423bfc5ba8505100218ac5f58bf910be43fa7d8c2670eb615dc0ca87610b6e15b477f91392252094c7d887ef2256047c03e85970c22296452d8ac715922a6450689bd210a1f8c05989130666142c14484f0a2573ec489c856d032a15dc133875b0bba161c77f91290b1a162c2ba85550aae154c2db803d215e44ac8a3c2a9055e0332895c2532256050c8a3874900520adc8a4cbb90389451e426884f226a3d644cb512b8fde094c0ae881b0ec203340fe8221071e060c4eb8ac71532287484287e306e60dd44898333077e105c27a50af901a20f40a180ce9f6315b40ca857704ce1d6c2ee85871dfe44a489c858b0d4615d42db912b023e01f485786fd0e3623cc26987c90fd60c2c30a8fb114b142be03e811f1dfe00cc129875b039e42bc26987c91e820d7c408830b1eb20ad40fe914581523ec44dd512b8ada06542bb82670eb6177477f912902ba16342ba881b007a44ac185823901020cec181838f228710748a0ca11224a0dd2894c5dd0d461ae42db870502421c7489d9129227f1fbc30a8a59227b2b1c54c8ba6a27704841008153011e2df2894c58d0d7200f4894513984ce3bfc0ae90fd03292f0619e83c712362f041f88ba8a26f0e2c0bf51358fe6228c3818e9aa2671e2435e513186ba055a897c289092d44b67ac9068916f1fcc38188b6a2571d5c2c58587019e1f143e48143102223ca894c6b70d46162c2c38b75019e1f141b2815496eb048411c831d040608cc20e843902aa2dd237fc7f30e12245474f86ff17f1449e54e8a83957a2a0a891c5b722430f1c40d90bb153a2af45108094a237449451b49d193a228f46b9caa51db9289e0c8885a93c323cc2694267832a206c3b0856d1142099c1ca911513c20efc7be907f143e289c5648a3d1572299c55a886b20222114489891511ae3d644c886fd0d2d27860ca88a104ce44541ca815d0aea15dc40d87610aae154c2db856d2236098c0e2801b004a05bc89081cf117a35cc019817f13ae27644f08ac7159228f454c8a1d14ce2ad483f86970d26211437e870310ce235c7ac87df0fd6265a6b9c12f1ae6043c3f7874d06661f8c0cd825b153944863828c2303be10346d486c91a11) (ReplayFast.packedGroup 6 0x44427644538baa065433485750aee111402f85550aa61d6c0338eff09ce246c22988cd126d139e02f84450ba6065477f85550eb6019c2ba85770aa6139c3c6483d8a5e398a273c669085e2334229891503ae095c7ac817709dd114e3f78e95101a0bbc0ed444580be06542aa85570aa615b4273844508a620f42ba89e293cf0d5c0a849e39236228440b816d1c221d842db8edd153a2a6c55e8ac9157629a4507886b20222cd41df849f082e07141c481cf0dee0a7441788bd126e38b24e6c04122320f847be8d67038d20f60ca85530aae155402f84e7088a114c450816d1c223bbc37b89f504a601e42ee802b0d46010438e90fe88a705b470887610b6e1d5c41380670b160cec2ee86e90dee1bd477781c512363b741f08a9b06962b246b18d69141e1a1c59a8d6f082e2154615444589ce06543b085b7009219a422988171142111448d83cb04860cf44358abf15822a8453989cd13d63c2c077444589ce06543348453114201243b0856d088a056c3498a65158e278c5068ab71eba068c0d3909d04760efc48989151eb2132e2778f33082e0ccc81a444589ce065433484530aea012402f8e110aae154c2db8041201200ac2c685dd0d5e01ec80490211142205c70887610ada0cec0468f2109962b245078aad06120c0c20b84450e863d8c615838908923ef47be8c4a888b0c2c3e488d7108a11145978f0089972a6c4e48a670fc603a4305868c88a7065433484e70092017c2aa85530b6e1d5c033858b01020cec2ee86e90dee1bd441e85770aea114c0ad81d71b722dd454e8a9b157a2b244f38a0f034e0c241df841709de10d47ac4453a012209c70883a91dda3f5c61584d70996357468c8d390e06114c4798d6089cf017c70881950ec215542ab855309ce05b43bb891b194e361640b88a10a6e246c3b085b70056041476e81c5153a0efc6c1cabd157621aa653ce110b6e44a40158edd067200f41c38bbb953601fc811477784c63bba273c05f032a1d842ab856d0aee15d433484e711422eec84e8f7b1226245448d83bf16ca1ddc47c865b0d92075c7ac906113211dde2ea85d31c220174653815b0d263ffc5338ac913b205fc01680330eed329e2ea85d300ba384402086571b492eee450866914db2b045398a6d0d252d963c4882f085e23a45afc92111a9139e0ca90210aea15dc2ea85d300be15542ab85532252019c3c484e7077e0f2c530c65914bf209c708805d0caa0e2421686bc89cf1e243348dcd0cb2209c3348e1100ba195401586bd0082010c273891b126e05dc6ea44e7849a384421683892216139a50ece11007a196402e802a8dbf0e2c4d1463f873a076a210cac7156d0fce36a80cc860b0bdc0ed4267a23a2a7a02fc1950ec216dc2b6881b00be05841e482670fde0fcc02483050b2e047c03e8a6115aa184475f8a5904762b1c54c8a1d210a1b5c3f1837712263d641998ebc860b065402f83c904ce19a42ba87610aa60c144508f7b157e2a845428fdb08423df45b2430587e6065402f83c904ce19a42ba85770aa616dc31f86df0bba1ba437b86f5060a20f648d8243194d0c1618282210a160ad40a1880d116e23dc83b4305974e0c44040833b083a2a9449e83048dbf154c02f81950792099c2bb866907e618fc01e85750fde155c35c86b10b0e163477f90af02ea2d7c01543f3832a017c2b681610792099c33485770fde206c3b085530b6e0fcc2cb8a6122721b7c7bd8abf15722a845648a9f14be287c84286d71b060ddc4898f5904ae3af236fc5970ba619a41e48d751dfe05dc6e243f3832a017c2b683c904ce19a43f787610aae16dc04183f311423dec55f8ac1154229cc54f8a6d210a1f8c895891b066604bc86a43f3832a017c0b083c904ce00f404185d50cd215d42bb87ef0aae154c2db875b0cb21b7c09783f30442032c41e8b5f1b9e448412b810f068205dc0e9899a87e70f243b08bbb12360fcc20c8dd501aa36d25ddc257021e0ccc3f18311083a2a9449e83008dbf362c87b4267832a017c1e487610aa616dc13386df0092047c03e85770cd22eec7bd8abf154227348264bbb8b6e05841e4811f15aa01f480b86691b0a24042858eb30bba1ba437b86f516ea3d045dd82b502ee42f2759c757023e162c2c38eff0f923da40bb8bba9b0b206c76f4ad5847a361248ec015133a0cec75946df832a017c0b085b72242065402f83c90dbe206c0b086690ec23dec55c8ac9143e0dcc1c8856d11422b045398a6d225624741bb84170716175428584ab04e23c043dd877d15aa44d2895c7050d291b7e0ca805f02c216dc890865900be099c2e985d50aa606541e485770cd2373440d912b1dfe00cc48090210aea0584297865520fa0e2c8a590dd0d7a1e2436f87c8a25340842ea85d3004e022432c9128a297142c10a842509291b7e4808789084e235426986df124144ae0b08ede9e0b0e3c10381789dbf3dbc20e8eac94672b1c51949ed9f663dba133c19500be0f240b087610b6e15b4334826701020cec02481a713d227b45508a3d153e273453787e301d22886305868e8c7f362c31f42679e42155c01e8577032a017c13383c902c2206c2a985d501063b7c09782572052043c067833314413b7e3348dcd9b161c1487b86c91b9928861858239071e10741b99111060126f621281fa8daf1d843f9862b922a)) (q (ReplayFast.packedGroup 6 0x15b42db805f00621884311818d1dfe0b0c2bf875b091e22a44cb8a6310b6102c0ef448f8ec614b440d866503de15245278aa1157e123c44e88691226246c833448f931a265c4898111078e3d3a238c9dd02fd0b0e2b685b700be00c431086190c46063477f847102ba18943b1838f0eb61214454898d132e216c49284f708160b0c20c8033040e0c540c0846313b62af45174485883a1212238c15d0ec61d5c47987c10a0a1d0c238838f083a1214454899710b6102c6da44858a5a206c33283750a9211fe7938a1e88e311c4454899708fe216a238c7630a5a206c33291210a920444527899720ee2a8444e8913157e21a20f7c52d0cca302c8358548831b00c42e585d10c46189430c862100be15b40f787ed1dfe15fc6d6818d120623bc29b86550d7a02244a084851a161c1c1268215056a104423881db02d607ea242c485091e253438382011899253612682b49283086c066418d8ada017c01886210c32189431181ef0ec616dc6c288210fda3bfc6d6875b0afe057429b86550cb236c40198bfb10b62274456818d1b5e342c49f87070fbe2a7455e89db02f607f44a6849a831b16dc0ae803303b636142e585d10ec606343838251128224fc3ef8a9d157a276c0bd81fd056a2536509850a928339c45fe8caf013a314c2418479042a389c6fc86bd129a128c4948eaa831b3a746d38e6917e60274626848308f2387c6fa894106d6063474f4bfb875a21546e28daf1a1625445fd8e6f013e343a6d8c0831af2033424482211846216a685cd0b1cd2027c5f94daf9ce22ff404f8d109b5b16dc3f688df071e36bc32c885110b224346d68da7118a25146d84daf871e05743b1852d1d3a36bc42a8ea70d0e25142a490891d7f05fc75ed08d14911356041803b09a90fc601d902883df00c42e585d10c4a18643108eff02ba0fc4476890111fe21641c785370caa1af40f78eb38066081c0c0885793da275a0f7c089083a36ec066870703de361a1f8ceff02ba1d5c2b685b700be361401885cb0ba2188c30c87c10a0a1cf43a2878907e208e4019807f1b9a3d5462c85370caa196442b802a9bab04140154dcd8a5a0134574843c9b8b11fc244807903b6077c6d143f18eae1f043c487450e7a15fc29b86550cb21af40448dc5115a076c7aa83f1005537163ab85051042216c6dcc40d1b6b0b041da42178076085c0664da384a20ad26c5c3bf07d6246427d8419098136163b1852d1036228c48a866510d23cdc2a44d61883234661e2836e85870ed416082c31af12dd61018f0693d70fac44a477fa24e1f7a018c05f13d600c42f1c783101a0b661788580806327ac3f785e31042017c3b1852d0b6e15b46b088a905b2198c37785490bae292452686a30d6216345638abd0cfa296454e8f55210a00c448983330efe1bf438e861504a234623bfceff02ba1d6c3f785b71b0a41a442c88f71f3e369c38283391eb10b6602f85e31042358445489eb0b6e15b477f8d8b0dd2175c35c807900be22a45ba88210b020b64179877f1122225c6658913093a2c6a6c5c15d0eb61fbc6c2885911ee3e7c6d18da70d0e36b26c2c76310b626341c58913210a2a7455e8a4d13b630442a64d67803a01cc3bf85809ac3017c3ad89eb0bc620846ae89cd0fde1c0c02f8d5d16ce1d8c29685b70ada198c37785490bae2934358858b0b1a2af433e8749153a3d5416c803100ee0ce41998263021d357637485d71a731a8c38d4d198236043a653c65d15191dfe3bf87690e9127ae02f89eb0eae178c02f89e1194e1bbc2eb858b0b0e134c3e28eff11e624043f98703071e2d9c6d38f0d05820b6417a83b4994f14bc3ab805f194e22a44798b750f81329e02f89e1104227364e68c4b8f0a2a0603c8580939b017c4e68667150201e416c4b758b161f2c37a85d69503224444b86f507d6175c35b8932933f0ccc27545e380be267c2f18783101a27d61788fc08bc716dc02f856d0ec614b43328549149a2af454e86d714962b245408c0b0bc61fbc297879b9cc61e6c74988f710b23e7c6d1499f80be267c4f5c0791f81278e0198f04933f017c4f0899e8bc71bbc2f149e18dd2175c351858b0b0e1c6c4f049cd8fe61c0c745499f8b6e15b402f87630a5a19942a48a4d157a2a745258ac9141e42dc36b88f30dfe161c79085d71ede1bd483346ff8b6e15b402f87630a5a19942a48a4d157a2a7436b88f3216e3bfc269858b0bae1bd45ba8c2309cd155e48989908aab048c37f45539eaa098c8a444e791e62632229c23913bd017e02f8572888b10540ed41958ec202044cf845e829f0c0c7b7909e80bf06542aa85570aa615b402f844508a627ac2ba84e7156e278c4e6855500be154c2ab8195088a114c4f584e7156e15dc0b68e110b6e0f74777814f13ea2cbe01e802a939b06542aa805f0aa6155c222845313d6139c55b88a10aea05b44e64ab78eb6019a4f5c05f08a605b42228e11032a15542ab85530b6e174c3bb8d8512363bf454d8ac9141e1d6c03388271c221e344698c2b1d9e0e8a229c44500be06542aa85b70ada114c33489eb11421a4c89e8a6495330efc506c23b09dd27ae3ad806709cf162c2ee86ad0f19114e22287ef00be06543b085b70ada19a422988170e9a22843498a6514ce2b1c5648a99156e2ab484286d70fc63dec420891312360ccc1df88e10846) (ReplayFast.packedGroup 6 0x3fea530c0890055100e04481fa87df100c1f74a5f8626145a527c07f016123fe48b886a91db23b447f86bc94933d5c5244a4d82b640ba507c07f083e42b24f0c7470055270603f841d061e02a44e08374939b009c0448bb49383288c4cecaa1138121861028123015d188e8498580896f0f24035c04d1f1500c602f856d0062176c60386190c4a188c5258ac9133a283c0358eff10c212dc03e8033104e38444f0816d07ca0a241c444b790c23bfc6038a4d157a2a744e58a4b1592283c02587630b6e00f425b89cd180e293c55089e914962b245078667143f3d744fac08106761fe41818311044112de4138e1101020cec7d1830301de1fa420b830b096e20d442c850493c314b40ad8c1c90c33bfc6038a4b1592283c43089cd82da209c708808121ea3e8c1ee90ec90c319946038a4f154227a45268abd153a29245638a6500961d8c2db8f8b0d262184666487184863db2315c7ed0c55152620b8fa4890b08f40d2445391462454438406b8ada017c0188c07149a2af454e8a4b1592283c4ce8a49158e29944eb85db0c46189430c804b0ec614b42db806b10421d6c77f857f02ba12142a484530ff207f44e6822103060e2c4f088a913d723dc42d49e18ada1fb438387df0d1e244c48c81d71846198c4f549cd980e292c5648a0f0a5a012c4ce8eff02ba12142a487f903fa292456389d7071e060a446c92513d51fe606680d100f60c2c7d744538102114c3bbc41d1f451dce0ae8b74891f1fb43ef406b8ada017c0188c0714962b2450f85db0c4618843b185b71dfe07bc035848e8a9301f4659448f9b0a23dc24744db83fa060a242c02d007a01f400a4093861643aa039c81b0cd60f2443940318a5e01cc01888271c22017c3b1852d0b6e15b404986630dde15245258ac9141e121426d83e502da3d541c283890746105c29b805700560c5403d830689b7193433e448580be1dcc04942c39c220e141c4838b082e11aa049c17d0062017c3b185b70ada024c4548eff0a6e2a0c026843d149a293c55e8aa1153a27a47738f8b077e225448987f91249024e039817d0062209c708805f0ec614b42db856d0cca15245248a4b149a293c5638ac9157a2a845328a0f153a27a477f89cd11ea239c47b82c30caa216444690850c4a17442e5805d0d7a136c6158089105a399c5f884171dc603340498306858716dc2b6805f0ec614b43328549149a2af454e80730062209c00b802d0036006401e8655040e0b0c3bb891b210a1fa431285d10b960ccc24286bc939b00c40be80730b6e15b402f87630a5a19942a48a49158e3bfc5278aa113d2293455e8a9d14ca196444690850fd2188431185d10b9627347aa90b70eed27360268ee71f161a4c25c83bf113a297c490898c911b199448d8d0b009a3e2c430869280e714bc0be88f30eae00c44138e1100be1d8c29685b70ada01cc33186ef0a92292c5648a0f111a22a442d86550a6e0e8c33e83e502da0e2402b84171e79223602f80730ee71bbc76040739dfe05f447987570062209c02f85b70ada01cc454885b0a6e0e2c1d18a830cce013421e8a49149e2b1c55089d714ca27a40c1868f1dce07f4103827d01061bfe09780cc80e73bfc0be803100be16dc2b686ff0f063f04171807300ee1dcc55b87b1111a00cc6bc46ff8b6e15b402f87630a5a19942a48a4f154227a45268abd153a3bfc0be88f30062134c2c58789216e342c0268f8b077e1bfc2e88a608dff017c4f086fe911b23cc3ab8827111a22a4226885b07ca0dec4fa843c911b1d8c29686650a9229245268ac7157a275c54e90b71a16056c4fa888d02f6006c012807f195d05f62db856d00be1d8c296817d0cc615245258ac9141e00c44138c77139a174470886550a6e19f41f2816d1eaa0e141c4805700560e8c20b807b1e750b0e5278aa113d2292456389d71c2201340ad8f8b058605e24faca4f154227a45248ac713ae3844026815b1f1605fc161c3bf07160e120bec031104e31dc4e685cb0ba2188c30c862100be1d8c2db856d0afe0b0c3f685371506199c21e89f5149a214455e8c0b02f92a0e70883e502da3d546ea81c493eb1fb441387631d263a2c46f893f0746314c3ef42c39dfe1d6c4138e110cb219544fa8ab709a62164476885100ba1af4605838505862a0a4fac8270f1227d402e86bd115a076c541488d82b63732161c88d0cce0b0a4fac73d0f96225c66e83de939b384402f89cd0dde175c358858b0b1a19f46b3816d1eaa00aa4e6c9f500be35744e649f580be1e0c4fa881098ef017c3b1852d0b6e15b4332854914922b1c5328c7697f738445fd4d0b9eaa1dda26dce11126e136a3bfc77f0e6532be0fe80cc98a738443b1852d153a2a6c55e8ac9149a283c2a68549008a0024026866302da1ddc61584171f0526b64d68014951f2b2454742c385863a52605c91312322ff61ef889497f70f7c216838895070f947aa890384ba0712242c25d021d0b0e748895b1d3107a654e818d95061cca0beca9d0fbd00c677f818d058623dc1c788e711ea235c2b6805f006218640ae85cb0ba218942bf86550a6e1af47598089071e05742db8d791b760334185820303d207ac0be89d713b62b1c55e8a49145e26c421e846b0cc63d5420c8368858715b42db805f00621884311818d1dfe05743b182c31042123c1c784848587)))) (q (q (q (ReplayFast.packedGroup 6 0x41361f2904ca1ef051406850f591c22102879c66501c543b653f8aaaa1d7046c07450d58cba1f8a139ca7b15b908c613986af04610e6e1cd83a505f5432e7c886bca1731aec49950b7831a2a443d250afa07240241cd8ef9070942b66638c06a13f1fec3c350939e4606ec2b2508da1d23e92844c1451e1d41f65238a36a0af020c21f491192221542811ca290aa1327e53f8a8c92232944559490992221a944844b5d81020392164c03b1dfe40a483582c9008a3324041804b009215942b386750cde198c168873f0cb62d7486042c9807641ac1648c9f20ae196c32b876d204641d62b18673219d41ae5208fe70e6e14f282bc2c9193e1db42b3806100aa007c81c803b2012169c29e87550eba415c1c283d3028e033c1af8644a0af169c01d839b1f7a3fdc0a380cca04740a477f88e10592327c3b685670ac619cc16886630cae196c811874d00761fbc2df90570a7a164c52087a1217e2a34548833d04861974853905104b61f8c077872d1e1621241c58daea0af16fc3f786570cb61cdc7f390bf04863e644e48a8f1dc70c443d14c9f8592408c8148eff0076205c450876101c62d7467982d5193e373429e85930b4e3b8c5358abf0d2221bc382896b038d3b8e3f787610e9a29ec8748a93210a29cc3d0891b1d31327e16a90090e6a1ce42b383851b5a0184791840707ed038e331866901c52d7645088170e9a23844208ab115262aac21087610cb6402484e886f12360efc7c8890f16ba16fc6e68df50fa2169c39c801f0f460e147de8ee296bb2d7439942c9a04640a477f803b2012171482b85a70a7a1ce48358c9f218a0b5486383bf07ca30ac121866714e60b240d24c9f9dfe40a481185c50076415c2d3853d0e7241ac39b8fe70cae196c8048c9f1ffe23843338e7d121e1ab435d90bf04ea414e1218c9a993f3bfc81490230b8a00ec82b85a70a7a1ce483586570cb61d8c331855114963dd464f83e50a923ee264fc8e120a619f448786e70de6190c64f823d028941ae3b1874d102e1994450855114963cd45058abf10824274470891b1b59415e3b19023205237145bd8a9d06763b627f4c3df1fd1414e35686b30cf9410e1888278a04740a401d90091c22020c6da90db1992014482190390cae070c76485a7019e033429e864506be3ef43aa875d2045070e33387630ade1fbc2dc843d1c7a39045bd867d0386203c54e89230dce322c8428ed91c7e12fc199870507be1612821cdb501063bfc814874d0076205c821904f8ade16e4564504d87160e12821cec90b4e3fac0665035902e1d3451450299e421d62811c3d307093d7e40c83911ebd406e7908aa9202f3e7c7af4dd38246374a7ffc3e51fd306441c244d9985613641c24fdb80fa047485c4fd79eea3f1681c900900fe3ec486382d506723f068168c2a9f6301fc1878eb1060d3e2e0b083c906e53e1651584629ef3198c7784f7199e61fe27b6c04b0cce3c627b1c81921953d5e333876707923dea7a6c7632086153279fc15d1e991ffe0ad87fe9517402481c81fd043a0b0c54584f907bd3ac620b841b159b0f7c7dc4ac98ec62b1e2968a290a992b1648d8abc90e3012c3358870957b0f2c4394abb8c4a18640684aad8cd6292c2f84a9f91be2a7c1614aa19dfe3acc0b64a9f951613ec1ee4a8b88d211b4543c417071630aa542c51f092a29ce20b8b35084528f61218dd4947728f451d4a31947a28c2501ca3d140500565398014940329cc5004a5194e62942399caa10e65275655089d494f72a8454f49a1957a2682534cabd14d1276e55e89da948f2af455d4a2d95923ac2505cac9155928265648a2c93b32b244ec4999958e2662502ca47140927ce52389f293ef29ec4fb42db958a0b6a4f7cacd13dd1d3e545874e8e672a143994a07950e1cca16dca0905b5281650582da9353281c16d42bf940a0afa00ac9a9002926864d080149333266400a4f3d861608e403f83029e5f3c8c5384ad38eda29c62b4805f0ad51a765698a710d393c9e1318fb0933700ec4cd420b883e082a5b9cb7308453c1e00b910c941f0c4c50749cd811627320f7c76703dd362e6c583e495ab047456a4eed9c2243ca773c15d20f93b3e04390529d8319a48274eb382b605ea753c56f2035314e6298996949b293413144538ec2114a049c09304713a9652b90f481af1be406b4ba78b7e2e9a74cc8e11ee132ce0268cb28d831d5c360462b8ec218aa039c76700e5250604289409d2b05846b04ae7807e2b9a4d9c9b31c213a461ca8ffe99cb33947084d7d824635f2668c74d19a1222648d888896372c6c70848359c2220d21c0c16d0701341e85e8d069ce300f479745f18a5a17c2733c16520e937e601e8fc49beb00f482b4dd5809a3b9a6e6c03d1fd1154629685508a9f14b42a74dc580963de22a5c52d0a952fee0b88bfa871338441c44dbb9c223cfa1c1ce1107050e1670883849b6b00ec7524db19f82017a2d0c08b0b4136be1e28f84870f107c1c34dad9c223d8a162c2b705890b3615c82cc985738446154da79c2230ac1c28417077e13026b3c8cf1261343e40d9077131a044444e83c710dd337634f85b4996705841e48caf8cd6069a360c9010d8131de188808121d5314e7138e2312b638aa60ec4fb0981085e35e8085042d302e37786f511212fc63c288be976b04740544b7582ba) (ReplayFast.packedGroup 6 0x46a65558f62a34f3ecc7f78307001e3d7a8d2c6fd0d1d3a3615083ab0e9a206403f8dac9b27058c02b4599823604521d5d0291a1e0a841d58391061e15bc2dc8d9319de166416082ef064d390e12080e49a1f010489443ab875640a2639c59302360342602c04b0a5a3eac19d85c51d192a1e5368f7a907f0f1463943ab950e010489490f30cae3014780856f11421d9c15085b903de38f47218ef11c8a19ec79a883f0de21b9c55f8d931a1e0eac726c7fb117930162b788a10efa1c0c7268c051ca108ae10c822b0d793e3e12f89bc91ff227c47f4a87950e058c03f8041204244a429e856f0b5e167c32b8f8f1b1a16e45a1915b0096301c19d811f2347294c36e80e8a2b70fac7aa82630056071482dc0890cee1af27c7c56f02c601fc1508819083e1d8c19c845f1b5a16e45088b431a8e2dec8928f8f180e3bc42a681090cc6002c82d81c4a27b1c1c34b509183fa42f409180aa9b5b14b43b1914908bd2a1e543866b008244a42b7915a950f0134150816100fe20640209021225214f42b786670cae2a1c3b185b91592153c71e8a4b0cfa2ec449586e71c7e1c0c38281111e0219e485e87bd1ea52a1e40c8f1b144643a422f49b58e321922150c2a11dfd1ed63a689b50a790b260a58719100e1922150c7b505420b2403f8313227a038c8d08a871b5a45b2543d13d11420a8440b87b505920c4c03f874d2012238484885670e6a1cfc54390a10b26010429e50919142205c02d833b060642445084dad859201fc3da8313227a0a8407191a10ec236b44b5873f1ef6159c55f805b21d23eba8d0c76112360ce484e918b0605467e2c9853ca33b1b9c33f4a87951a2a447d9825b060e2a1c421513d8f6a0b24189807f0e9a0a84857876d0ac6159c168804500aa016c89e833704860c0c50a8fb303ba3ea45468f9901ca45fc2df811b0e32192432187eb0b261e9289ec7b507be44f4863519b8cea1af23dac7b51dfd432e3ab891b06720c245088a4708a621b44799075913a216a3dad02105421ed407180410cae14f42cf85af0b2644a483a82c900fe0c3c8c790cb1e46016c01a833b023e466605691979f6a0c0a865c2a101c6010416490091c22159c2b2802b0e7e432c04686af085a19fc8cac3dd0711432e804808923260f7433a90caa3271d8403f8593006a19fc37886e70de6464c18183070666105c27a8115077e046c7bd80ad138a2b0a8c9c7611422285452389c31d8202b405889150236048c0fe91919eb20ad28c7c76112363ba48c5909c8f6b010481086570a7a167c2d7912920ea0a84164876d1e22158c2b387b50ce6018402d830f217e0cec2df834b19754636450881718560e241c583bf108e45547bd516f913a21b283ac2a10592402416a807f00824084894853d0b5e167c32b907501c61d848b785670aca1cfc6d68c2b2182246c19c84170cea3b04184918b927a2b0a8b7c76100fe0114791805b12d60cec08f85bf1ef645bc074507585421db483a5189946a13228bec23d023a0392150c2a11dfd459e48d886c85430a8416a852d059240248b3917d0ece43cc8c3c8170e9a3eac0c68ab914223dec8bc9185877e36ea8bec2c922ce402415082d5207243141f28c2b009a199c8bc8a1116f645f42b785b90a9545f63b1917ca3071d3445288db108145f616482a122ce402416a9039185645e47ba8a3514222dec18990c507ca199c1df83e3218e42bc8be8041151a1d342f883390b8a45fc8c187d10f4a164c29e865b0cae1cdc2d090cf0e1a19043218807026e3fda8c1d00905aa30ac20b84c91b4e08ec11f84f7217a1c648c0c13b056945fe3a688db0fda1e8a8becfb3084245e46dd8c2b077e40e43b3917ba1e63dea8bcc41714bd45de04880e4a2cf0a841649177218a0f940268667008244a42b7876322ce3f128bbc041225215bc87982a122b645b43b3891b0b7242748bacff3217545ce378867aa2e3022478a515b8ece25ac026915aa2df1b74561516d87ba22ea8b5c23f09fa131a8b4c23f09fa130a150c2a11dfd459e794854ea2cb23cc4d1516384b6212a89ec74d05920c54470900920720e141c58fb114223ecc12d8a2b151a0b0c85087a3040a164c2cb87eb0c821c647ffc8a510950a86804913d20720a847ff50718da6243a2cec59d0b213fa62c980b0994b090c07242a1a27a42bc164807f1d620c3c333804122c615bc89488e10e9a3ec45088a151f6640544e18a2b151a42843d185930fd614f432086450cae1d5408d8fe920e2081438c870f02760a8445288330cfa090c6525071815211a483884fb0e313fa681c90091fd1458e0268667059244f47d88a1116f61d8c2a7418fa142063c7d8516191c2428289ed13d1dfd457e35686af086d454641682349f6f01fc7db80b0a27b454489e81c6a2bb0bd417c88bca2b7153c8accf371ef544f602690f30082228440b87670a5a44f4894856f208e153a8abca8d084221ba8aaca0b1571454e48a8868a2a3205c3b382c921e6228402082050a5a0c3c89e9021225214f4382856f0246164c34680af138a29ba8a7c07d08360c3c19b80a91f6a0bfa8a6cf130c91452649e8a88a27b1d3447083cd94fe0f3288cd119213944a681085a50a7944761e5823f223a3dea893c11b015144765608461034944663ee8302a21b1db42b3510b9d92033287fc3e5200d)) (q (ReplayFast.packedGroup 6 0x475435e51e18aa2477e79b8868a3bb095c08a5097a12e21ca8edc4f909894766375871ea3af002c1ba51c98ece206c20c83c7239147562d484d2a3a7105445f4bb580fa08145da4edf90363b7a8a9c8a322a53b7e0b083c91dbd4746040833b0fc6407c07751cf8fda1f828e4c91b10e62afc55c8f3517624722009c0131dfd473679182d10ac9472e27e81c68dc73d541f586e2a3930ddc005854ea38f0b1417d4f1f892a126c20b8f1ea38b227440d807f10de2afc55c90e9133a2ec422f837704c6105c8e28495092607f41858f3d01520ccc2cc51c58222141c45f51c3882e12528e0cf751f4946fe4928e96a37b1db42b151bb809205848758f190a1546de3b691ac9d5b3ab47d251b58a0e102427751ad80b6159a8c9c1c71c8701f408e8e428a97012c2b785bb0a9543ae0b090eaa3171d348da8a90a2ef334427991828817102c29245558486155223fcc0508fe3a5288fc663158943ae12183c503553cb60ac8f2d02c53f760778e99a23e131260ec9191839301602686670a9d271e40c90f3138d2fbe5d88ab91ef5271e4508f8b07922ec455c886e8aab2fbc0d543aba2ee27a2150c8eb16bd06261bb8373082e271a009c01307560a8440c918b0e9a1fbc0c48391083a23841888e990f461d845468fb314fe004418341898aaa00ec00983ab19e606243b68567003e011402d8081067616fc60280cd01a6046c1858192980b004c8c587ef075606243b6856700c2016c2df8af706760204150856305a20584022801f0aaa33cc01d8593006a30144d0830b139643ac0654b3783d21f8a57bc33b162a2eb45ac41898aaa33cc009918b0fde1d3415088190ec20624040833b0b7e2e9c0ca8a9d15462a6c0c68fa91eea003457b8b5901d23e9440781210222082c59b41898542155404183ab00b600ec2b387410056058c1e487350ec233cc009918b0fde1d3440c853d22f6164c0c48abf15722a4c5d88cd11fba3c6c088518ba05215562aa830f054210741c8807f00260eac40c8f6f220a3a645088a15224a270c7c58f230ace1cd4020853d0b2602b409181c68aab01fc00985550626165c60250919aea14f2602c74d00260eac15088190fde1e945468a911f66108412d8303060e0cec02d85670aca1d7c3b6866311423dec1b588468aab01fc00983ab054220642aa811f067616fc602876d0ac6159c16886730cda005c00f8021008a058441f80e91b1a272c4e490210a7a3dd42d7859f006a0a2435e822b134207ec861815315d9301600985bf0676047c03f83ab05423014791856711421dc43b59091117a0bbc17a834502a22e82848c33b1ab232fc5f34c058ec216fc08f8049079203a44e58669148e3dea2aac07f00260eac150805b0ace159439a873d0e7e1d043af876d0ed6198c2aa81630cde19d484880410a7a00ac2d7859f01121af4478842716be1df438d9135180a1ef421a8fbd092542461e3845f23163dea602c8f116be1c6c89a87bd086a23022aac3ab00b6159433185670ed61db43af873500fe004c150881902c20f24020853d1ef6164c01a864d157e2ae433f90e9133a2ec437886e708be3e2c1bb91930716105c1858555212209c22aac50b0aaa0442071d0c303f5004e1d582a11032301401d8d0f0e9a038c1c8841d06223a643b091ad18ee2844892818d00260dd28d6c05b1d92020c2b38ed7087e1d041998109060205648a040e3980a00ec1d580e31e46159c39a8d938b4e14f2071c2a10756301401d8d0f19e646b43b0874d103205841e480e31b2546c60a287f8a35b1db42b185670cc60b4400f804500b60584040833b216e169c06650b7828a46e411e902f939640540d14e998eda158c2b382d100b6058404091411f4530161508d0f0e9a46dc68783130e9a01fc1d582a11032301407188a1234240bc0b18f230ace159439a873d0e7e1d043378675008246b429e87b50056168c46b8b5f0b3608ac35e842501123a6419d838b060637444234b5f884e2d7a817c761103205841e48d93a2f62afc560873308c200340d34c059a1e0c4c03f83ab054220643b685630ace198c168804500c2016c0b0833b0606284450a8fb3202a44947d48a8d1e3645fc4928111180a0efc8be82c9068a40bc7994c0582220c4c03f833b0606284480a8b73090a06ac164823b068a13c21d5c2a107561d346c98c050ade16e40f74e8d8e9a0c4c85b4c059d1a30128d4cec9234f020c827cf551eaf098c21f4e8d875614b415088190e9a364c3b38a89127a3eac55c8e8d00fe0c4c18183070666105c879917b1eae42741df891309ea0cec1314d93a34e46c401d83ab0e9a0a8440c856f0b72413c5a1804b009a364a8d3d1b1180b0eac3a682a11032469c2d3803b0e9a14b467991af01021d8c5448c05127a046c3fc51a7862246a420e91a6a1333b2484c51b98236051411e80e4a3630eac3a682a1236246de7b78a11236b096c7b150b78b2e14b43b187ef216d46c61d5831300fe3a343a6852d054220643b18fab14fe2a244f28a8d127a45fc1838303124a044420b833309da13c41df83eb047605840268667035546b646d88a50f693a36150881907561d34746856f23593a36746803b07560a842d3853d0eba46c476491af1af219148d9c35f065146c63a68819010236b28d7cec909a946b66d685b900122b228d5c7eb131d) (ReplayFast.packedGroup 6 0x22408a8333067e0d0491491fb07d61b8c48986770ce213bc0e681cf084e3fdc35e85a30a79481e0ea82570a16460402692070106088409782b5244603342c986fd1ce215bc845520783aa095c8c0852d0a8a0134009815b006648d408a8e310275166600b8019023107562a291810b3207548d48e318fee38c20eac1d5230215142cc8083240e04540898269002e48ea921c3df0846487a920c3b1058948fe4d78a88a47b108c1c4523ba47647c42d383191af148ee3f687090b72203c3918e80a40f1fb47648e318b72203c2b78e4083ab38c400985990a8a4604199833f03aa199c2a291810e2a47c601e85a70c8a14f43aa880a8e2b1d8c2dc87151db107563f6876306663b2409680fd0b72203c76c8c9d153a07545bd83d70be2067c6e54e31a30201342a2859900261d843358e31149a27a453d91f7240e47c291cc423185547c60418113002e2a4c8f885a71af2191429e830b0fd61d2c3ad88db0f4547c602691f0a40f0134335876123e23b228fbc333122a473a718d1810cd61d84009815b0b32020c2a28e31087e008448a87ed240e47dc91bc42324430e8c90bc827185538c68c087610a8a38c476451f19e6a47c28b7c74d0f4116662a2801300660804910859904c60c4c03f916f023604549118333060628547d989c3151a02c48bf919f8eb6467a8b7c07f04c60fac05489bb22063ecc4fe8303060e0ccc20b84eb09ee1c1c14a4599a442004c10085452302056c0268599047601340ad80330a5a0c4c03f920d002a27744f48a1502f20684183838b077e105c1b592168b3346042968545002600cc91a859922dd48d6199831300fe0054919ca15060545be00980330a8a4604296916ea46300cc29e8593015e48be0bd922d93b626fa910c013040200cc2a291810a5a1d84914922104c60c4c03f8115023602a44dd89bf13863ecc4ed8307082e285c8ca8815104e1d3450352218a8a1d849148013230201343359221022a2934915d20d13d148a619989150fda489e189922580fe47ea910d1810026151429680330402056c026811b22df0c4c03f8999137602a2718c7f70cd624542dc87df0e2b3fc42f845458a8a095c38a808304720884097922301951c562a282570a1645bc6c6918124423d549129223087e009404580890dc619dc33886bd044a0ad438a90870b7215bc9078e30a44b04ec2dc87030ade0abc71f5221802600cc8c0807f0a8a095c910813b2252488e00b8019087d4886296815b009a28b45258e458ec616e433385f08a8b45bc91089470a8a40a24a3c423207246522a2c07f00260804019922104c63d540ae817b13ba26742a28947087e0064894893f8066483c6e94545802600cc03f815d230214b48b7922104c608040bd89d7133219747aa87630cc615142a386e3186e00940b5808f0232241436783331c8a38fc49f87e8928f01fc009803304020574910826302f627744ce811b01563d548c089470232006490749478066080403f815d02f6046c4ec8a6713fa14b44eb89990cba1d8c19987070d1e1a4414a8543128e1fa2910d18100264814814521fa0720e2290ecf450c2948160ad803304024834902521b87be48662119217a0720e0a90ac42307ba13aa909c7030d21483e810919ea41b00cc03f91fea3e315bc2a7516fa30247c42858257241e108c8b783dd232a342c277883122e545be48a87610cd6483490889010eae0e8c413838313460efc8b75211913e205c434520d922a1d8455f8a7b241a04ec08a83330fc21fac2d28644a41f460433291810ec247c440d920f22a540ae7a9902b0f91483e48a9207157e29ec905920d8b721b5a905ced3003244a28f8c76123e148261c58494a40f01cc8398cb2a40b27740bd5203806648060ae817aa3ff14b40ad804d13a947c648a90f30e0e228c8f5869114ca10848a98453102a47c28fec42323e70e8c1c151eba3d642728c0c013236e46b402d8761122a1cd48c087ed23e6095c8fc803300fe0c4c8fd83330232045400c808b023604ec2cb80ad13862a54668853d0cb216d28f9d1ad00b61594331873f23e646da8fdceb70fc147de46d889f102e1d344348abf15821084399846115ae00344b189650506068a8f9c9150ec21c1c8e19153213a114c8f8c81b07460efc2118382a387228c8f55181a35a016c2b286630ed61cfc39a91b7122a1d8400991f304ae47e401991c30846465412b850b23e2228c84e8ac120de1eb48c0519582da46528c0c15b0d2205ec37e870303fa46028e1c05b236e46b42b2873d23e6095c8fc876b0e7e1cd4009881b04ae142c33189150ec2228c8a991c3157e2ae453d90e91762282c8fb51f9810604bc21f51c392021d84331881b22a62ae45d88ac10f5a2afc874815d04ae142c019807f238619d48fc8417084e0ddc184892d077e0ccc79951f980fe00cc48082570a1644dc249885b061622fc1818409133d470e40d815d07923e2c0bd8377071607f48e151f782ba0e5483f884506ea0efc46b841709d60ccc3f08f3d23eb1fac3e151f38cc61dac39f873523de108c8f6881723e324041d189a307060f3c45f51ef8cc6206c8f6c7610e0e228c8a991eb958241bc34851e98b5a034288bd1170f49149e29382ef0a51479e6038ae395c6292a8f2c593019915560b080490aa90fd620383f4a3c71d0402b51d591da))) (q (q (ReplayFast.packedGroup 6 0x3a3645091ea9c8b05b41d1838481e3016c2b281d5236e1d848d687350e7e198c27186750ed61dc43a0873d205220e478092291c8a3a340df80f1005600e49264e8d8e0a004c8148201235a1cd402d81190b32022429e83390b5e1c740478c1e9c8b0d5c1a148398cc647bc8f6816d102e24041d189a3070a102445f44e3923608fc1e581a508c22b04562886d102e206c44e83a31346114c47b41d589c620e412b812f23f23d540ea805a938f1d8c2dc854c9073138c0418fc7209e004c7e384e3007a3a3429691c501061d8c0ea823b1baa27a44f289c7152627642d38d790a7a1914066830b0e961d6c3f581fd0f461ccc41c8182938f27a479a8e4483ab1d8c271803d238a020c0ea8111002610fc08a802100a20164199833f240a169c6bc853d0c86191406687390eb63fdc4bc848908f230ac2778395138e0f5a7e3c4e3007a3a3429691c50106046c764924b1eaa098c08c83331db21d8c3f785b915462abc92b875b0a7a15bc7e352578e9a2cdc40a88190bc9492e2718013025a075a902c6670e293a36271808303aa46b402d85650e6a1d04746843f04c609a413091c7240948ee1c58ee6a40b004c01e906b0a7a00ac368864d02ea01728e3c73f0e7a0a82746d1ad0e821cd48db805b09c6471404181d51d921fbc2b28111002600f4835853d00561b443268593018a030c8e384271d19471e24b827111ae23dc1c5874d102e212427987a0a38b138c814519b8b5a465e78985049d1b1094902919a96bf02b4055830b03fa3d4a50bd19701611fee1ca881902ba48fc0c04679903629fa2a2d20d13ba3aca271c0130066075408884e31eaa098c33c83130ff649642a2924f003216649118ed30666046c92b454584c61d2c39c875b0bca20643b1852d062601fc0c68a111d1a151418147fb89c619e4189807f04c6004c019820124921fea459cfb501511fee3fd87630ff614b4009820109c619e4189807f04c600cc0ea8111116602a4058811b0b26045429e83330e961ce43ad83030bca20648a448b3862601fc4dd89bf1f66276c1818333142e48523fdc4e304c6004c8d6873f0bca0574925467989c601fc13181d51e022d7c3b1923b0cf2006c00c859924463b4c199834124c216e493186630a761fec282830b060628445bd87bd8ade3bc233cc4e303aa3c045af923b24b640841318f55002600cc0889129241e14f42dc86d10b3e471419f83410cf210fc01292630c9a1ef492e867b1b191ef632686d10e22249c4c890770cc207340e788b310aa1ef48e351c5a04214f42cf86d103aa2d7c89485b909c63c0491d876304c63d54088801302320094931921524ca05748e252658222248421384f0a4c71b8c332856f1c7947161318f550232009c012925b1e0200cc08886630c9a1af48ad8711124e26447998661116621541df91c48cf3046c92d8f011eaa0ccc07991990616498c3f587c30e8a1e24015816f0d7a1c444938678a4c716e43b187e315462abc2b78610a47701fc13180130066080449f80390b32488c199833f0236055c78985a50a0a46061859246927f1d8c894893f0b7226ec8329181001605742a886631a152d7e0ea8f0109c6098c7aa91ad0aca1cf439f87710ed619d43378b5f2476496c92e922324c3010c09c813524bf073c17d525da04214f4368859f0d79496e131816b0112109410a81faa477004c27191ad0e7e17940ae826324751796211919489c7004c0ad803309c6095c2f292590a5a013491a8115023604ec2cb807f062626644dd80aca4b3095c009803303aa04448d6805b0e6a0c4c927859924460ccc08d813b24af165c8cc524f862601fc00980330a7a1b442c9924f022a10fc199808b060616d450a871913860ad40fe80b0a49f164c189811b027646642da83330b1204622f2c4e30026056c01981d500fe1794296804d135a294c722914d8e3204ec8a645e583aa3c042718257002646dc8d6805b0ec21cf491485650cc6493c2cc92230666046c03f9021006614ec3e487c106161fac181919914223dd45348a9b0fc6179c2f2868ea4ab4084019853b02f61f24929c9dd061649464ce80a8a49f46b439f81d51e021cf45af805b0aca1d04810825700260444907853d0da219342cf924f022a046409a80890d7a1bc443c8f32a49f1934368805b00fe3c0412b815b00660444199924f087e022435e86e70de2198415a8679132207f43de885502f6124c4eb84171f660c22927c33300b601fc0ad8033023603cc015920523320c2c24b81fd1ed5466603f9198a40b108c21281749ed700cc91780aa89c7004c90280130402056c01991b7235a016c39a873f0aca198c03f924b0476493c1899245003600640d48113023602a44dd89bf214e276c0d2817907163daa0d4c23b0666138c26e8303071228441e481a8a49f01fc009815b230200e40eb524d82ae0c6c1b287c2a49701fc39a8013040200cc91d8313248a4926911859902360ccc923d19701514916019853d0b2605ec91680b0a47701fc0ea80131e02460401c92232452166419f8156a4531cf439a8f13240f16943e05181840200cc894922f127d38c64ed817a8a8b0ccc0af41d5a40e075412b8f5523f215148c087630fda38c400c85991da616e489c4e318a8a1fb48c0876303aa095c9038f5523f201fc189850b1c623b4c09d80250116) (ReplayFast.packedGroup 6 0x4c4ff87fb010600f48358ec90b4e364c4a08113087e190c32280cd0e6a1cec13281090d9e0d640df816f037a47c44a586bc8ff71d8c2968013040200cc3a687fb1c220f9481c816d23020e244eb8e479f6645e24ffc5b90f7a0f9481c816d071238441c290db08ea11cc189820118291ef62dc874d0ec614b440c8a89031a0e8454e907f210a12ec76c4295826601cc07881d5002640a401982010f7a208491591290b4a006c72391f309fa0a544ff89db02f6060c0ae904ca457004c2dc81230ade2f3c03a81df05de055a3dec01320520804019813300e607543de91290b4a391c27e922a984b057440c8395083e30940c0522b803a006c00991f3230227644fe8295852a0a4408d823b244546060bd818302ba0f9415d4e47802600cc7808f130c8a141419c807f023646023ded02901e216e400982010ade1c1461b8e3f0d92198435a808e826701cc7aa80f10ec6075448d813304a247e43de8e47027641ec8e2c7eb0fda26d2723c1d501e21ef448d87630b72391a3dec073026607540788763241616e43de91278b7242ea71ec965151e2b62099ce3d03aa246c078876321e6449c09985a71b26190c3ad86fd1d19449e00991c51c7a075448d80f10ec60804915801300660ce403f831320f60c0c3f58a150c8a270c893522b80660804913c593142f0ce403f8313142d3ed67da80b0a38b38f40ea807301e240a481091290b4a004c100803312361d8c87991f31d1a24049138f130f8201fc1c38743248e47141d190caa44f246c3b18e8d11461a44532842110d2114c40a9246a3e71bf43838f130c8138f60ea891b01e21d8c2dc8e3d1c8f42143deca9d16f643cc3de4e3d81e216e40ea891b002640a410090f30ade1c147238e3d186e38fc37890758d9e1c72039c0f10cce01ca56ed20d13b910a621483888e431fbc48c880f0e123a1c72d8e810dd61b2c39047dd80fe3b744d68aa480e703c4009876303aa489c9158add00e641d409d87190c8619243ee85a6a0eb01cc00981d501e2489c026876320be27a453d91f31d92169c32287eb24992cae10a894c8fbb1fac83d407395ba004c0ea80f1244e48ac039875b0fba04ec38c86430c92164c2d387eb16551f76026815b0ec6417c4f489e51e6a43a44ec85f10fba47cc041803d1d92169c6bc80cd061607f4840817a80e7244c56e801303aa03c403992272456364c925813b0e32147c32186490b261fac59588f70d052cae28f803302b641d44f489e5152627640bd817f03fa2caa92cc07f062609e2925d2271b2647ce026924a9b2700f46c94add80260754078922724561d8c48c87ed23e61d6c46d925913d22b740358dd5114a129c4b252598fda246492c51f38026075407892272456496c4f491f2a4b71fb40ea891901e21d8c92c51f3802607540788073244e1d8c026922b24b604ec3f6891900d637541df83c5047612e481c92230fc214f454d85930b4e3dd45478cd122f247ca92dc7ed1232417c4f4925994f6493619c87e0a45703c402681d5002640a4894924b0276488c11d922b1ba9492e01982011d663e5482f52278ec616e42f88a5316f6403454e85b90ec645ee83a8edca0bf056c82f507580d612f46ea407381e20134009815b0ec6075433580730eb6205c5628ac108c241d2039c0f100e6075283ac3cb034d3fa653d89e880e70f2c335891b0ec6004c035846115822b14039845322f621b440a83a311ee41d2271c7630b7217c47f8908481e307548db91ad00b61d8448d877101e2138c12891f91fd23b4c09d8019022a44a483d83430fda0b227f4c0f100b6138c12891f90aca19d433191ad0ed61cfc39e873503aa46dc48d876100263fa48f5c7ef20f70ce49134fe980663fa4780807f20f6491c92b507ba3d641ec8d05247877e0f1c72251eb923647ac84e4fe992361fcc92388a30e0624d432c871b116e3a8c40882ef117d138e07891ad0ee207548db891b0ec2016c2b2924b09c604ec19c8fe905921c641a186430c92044c2d387eb00f60c4c8fd4fe98796198c3f691c3153a291c22944e3a49603c402d85650cc646b439a91b70ec2075400984e31fd1413e2c98597007a14f27f4c7ef0796246c8278fe9158a4274436881b11ee4932827c11b025e00cc2cb904e89c746dc0ea83cb00b6159433184e2a49703c402d85650cc646b43b8873d0e6a46dc3b081d5002640a4925813b2252169400c86450226200c1a1524b80fe0ce401983cb24963c0492b8817158a2afc53d90e9238641ec181525780fe496492b90bb0bee470a92cc33900fe495c85d91c30fd617a43e1830b2331495e48d8a9d1536291c7ba886d08be493644e83a31345492e1e584e2a48f246c90891eb957e29ec8e1c33921513fa61e58abf158229ec23081a50476045419990a889c71c0c8e1845281e3016c2b28663235a1d0439a81d5236e246c3b0801309c603c441c81bf006608048f5833900fe0c4c18191fb142a1fac4e18fe90c8906fe04190db037e10fa8f5c0330b2e048c827483980261cd439f866309c61dac48d9029107200cc1008f0124521c1474691c502da0e8c615838500fe105c1df90ca81e3004c0ea91b70ec246b439a805b0aca198c271874101e247ac0d890daa3d7046c0198201067201fc1899246a38b057440d83c702f621cc21089d6a09f0ce47e3c3132331)) (q (ReplayFast.packedGroup 6 0x30a67638a3198560e0c01283bf023208ec0d2446d8caa31d2148c03905f504ce0998c2900e6004c814820700663ba403f8a11142a276c4e182910152048c7598250826730a403980132052081c019807f026611b4131825702b6048c054922d02f104ce0d4807300260e2c1c7882702660f7449fc16d070904ce6148073002640a4103803303521d5c09982570522136625689be8267004c0ad81a900e60e3c413838b040e048c918801b09b204ca25ac8b503b512b64ed8eb2835306a4256813b127e12d4041803d1b26169c3aa86450c86033c1af880b0e3112d6039893f11c21d342568311035204ec8e287a300e6004c1038a9113b60e5c0c144ad80e606a449f88e10e9a42849248b4300260e5c3f7926b0f462a3454b865d084228c479c87630b723b6484284ad096a1192935c93f24d30c440395249825e095c8fc81150fde016c1998ed906222a6c54787a2a14324fc3a6807311c206a40098033040e165c18a90a1246b106c7db50a18b2e095c05989c3152a4282059c315040e00cc05980b10236003c0048011246a04528e7c9af1569447e56e8a109f0b056c0bf4f5b840e060a79cd1b700b615943b08817223d24fe6148073002640a41038033127e06a41cb8ee9142228544ed89c305223ce41284c2980e60c3c814493f8352095c0098073072e11b60399029061e004c103829115ba26fa148c0730026081c019807f01621924907428d8d9e08ca0d4c073051a13e40d4801304060e5c49f88e1062211b45158fb31fde0a4418885178836145a49fc28d00e640a427c801304060e5c49f4c19945e2b764ed8182927f3ba420d830f065f3ecc7c24291928205747af428d8352098c146852d00e6004c10183970ec60a448d48033045e0c3c324912911c224fc0b683dd1f2241c460c8c2905820cba49fc74d061e206420e882a8c9301fc924429183520a343b1852d00e6004c1018397052223843a683110fde1e8c5468a9714fe28c440a881908d6105c8ca429184c6004c814807f026624fa146c1a91eaa01cc0098203072e46dc8d685650ec2205c33188a10306275c4ec87ad0842299c55991530d22211c78187050e9a48a20d4c01300e60e5c0d491cf0e9a23841018add09f208fc9348f5b13ba276454989fd05220a3437e811b0c9149a60268f5b13ae276483289fd138e0a44303828c95bb004c03983970352473c3a688e124d62b74016803301063b246c985a7019e19143ae91b295bb004c039839703522b748e788e10e9a49a493583df20720134296815b040605e44eb90a724da08ec6ea526d93b628bc4eb807311c2266403d926d007a3b246c985a7022a033c3ae833f065149b691a831502320084161526b84061fbc7718a9113b63d6a8e7c01300e6080c8e752698352004c0398203072e205c8e78f5b0e9a01cc4708013072e1eb45598848a39f056c8148033241a3c264ee817895bb004c0d488190a5a01cc10183970ec62b743a6873313ba3d6a56ed02915ba3c220d4c01300e60e5c8db805b0aca198c8d6873f0e6a056c10192691b2600cc8e7830f00fe05e408d924513ae006c00c92231f66044c77481a8a4d30e5c934803d0a7a16c46d552698406048c8e7c15b006605e44ee899d061e01fc0544fd59232473a390c9190ec61c82324c6490c861fac7ea52678b260c2c068526382b601344cc505f809a417a0dac0831d9206d421f525b8796491a927c3a3104e0ce48e182671b4d24d619c8d431c520d641a1459d8f16022c2ce492f926a1ab4497524d863e0bea925c6631111273e11d82b48f57273c3d55181a3021312905c23b047e3d5421f51f18e32368a8c0c2670fc10eb61d6885aa2371bac499504d90e62ae45d8900b883e0b3a7ffc7270f493dce3b083cb1c8b301471fc4cd00d51ea63a688db0e0622943d4868d20de2a52718c917201537fe3a688db1ffd370e7b9909d1aff10845324b439eaa09448fc496993d201aa4a5c94b0a792506708816d21b520ae03f8d7f15111ef6208852a8b3338c450842cf90360f1c1bb424f800605fa0eac64d105622420ded11b06ed04ce01c92230b320d5c0ab40f1978641fa039c0f103aa1d8c0398f55026606f412891f9059e1d6c0df87bd049e3b4c00c87fb0a3e493a127c7630b7215bc3f7801302ba20846458e41101e147c47b88a91bfe216c25784a709460e2c842824f06dd1ef60398133059e06fc0de8f5504a247e407881d5241616e42b78c8b1282147c6ff84af094e25a2167c1bd00e63d5412891f9026603c43b1852d03aa004c5a1874d059e3b4c09d807b004a0ce4189830314223ecc0c68a8d102a20648bf83e50e32147c1c4838508ea0ad2167c74d0fde1ef42cb83e5207205b41c48313059e45e25a1c073037a04cc078920b0b723d5412891f903aa15bc6458b4307ca40e40b68389070a370c23784a71bfd2d0e009803303aa20641ca89410a3e37fc2538ee6928324643f98a12852b1e0440841bf90420f9472241bd837a1d6c0df8d930266208414a80f10ec607543fd88f71152216c1d6894093ff247c49186bc9283004c3ad8d93040200cc4a0894b8072077a4a0d2270a791fee48c87218fda41ea0dfc1bd0eb60a54099807301e207542dc87ef209e1c84454922b0ade1c145a18e3f1c82436c4bc81af036222520dec295026601cc7aa80f103aa) (ReplayFast.packedGroup 6 0x171481d89f10eda1dc48a982c906894516039833b01020c4c1818fb3151a004c019891d0f4a443608d91c49d5f01cc009902900663abc1038eb320db275c7ffcfb31ff301f419d8ff89d5f02cc6b0d129002e1694039902900fa004c019804902b60cec7ff864100e60124009815b13e2358429687631d5d190603986430c82046c3f58c0c9fff40842d29129002e01cc2e285650c9a40ec3b6875f0e7a0cec814807d0cfe1a7c3738edb0c8224043f58f130f9224547e3c30b23f53b460398c2986760c4476840b380e60cec0594a99840604845bc40b380e602cc614830b1da22a627dac38b072e485a7c5c5b1019207ec35e4f739ffe1f8a768c7ef0b7e02041818fb31eea2a3454d87e30e4e09e43d28ec791c230da677ca7b13aa1cbc3f14c29953202cc3f780730b7e020419d83110606340465d8f7506b22a6c902834500c233ba58ac08101d12a66614803d016601cc2df804906762c540018a9921a603a4110811b1d8e0c2c00187ef00e616fc1818f7515361f8c6778727003e47942674ec780e616fc0248b15000630a419d8a9921a6142c074811b044203bc11d82b5016643649028d618ace15943b686e70c9a19fa54cc00301661fbc03985bf0092004c0ad89cb13923ea480a8f7515460a2476c87e30fca1d7c48985630cc63c6403281a70a162a6258ac07318520cec01e80b301021fbc03985bf0092004c0ad8c0d02420884039801302b601242df87ef181a046c58a801f21b203341858593060628447d989a1151a1cac3d24b158fde01cc2df80490026056c6778a9d134214b457b8b150596159a677c0731db22e9c8864c29816601cc0098033023e165c48e4c198e562662606c0e903523ea43978aed95461f8a48ec33b1f8d136604081a8816702cc8148013040e00cc03984d92052047c03e8443861e02a2059c0732052047c03e8013006616fc024815b01662bb448e40b380e640a40a9850b016607f40098033095a01cc08f807d0b7e012419d844301d224044e484971eea0a22256d029023e0c2c7b4833b0072483c8cc444380e6047c03e8013006616fc024833b01d2272c4ed8f8507160e542118270816701cc8148013006601240ad80b30676070e296811f00fa16fc0d4c0e91342272a059c0732052004c019811f016601f41859144816701cc814811f00fa004c01990210b7e0cec07489c9220602ac2c9920f002e00e42b38f410e7a1f12039c4ad1f6a01cc00980b3040e080c0978b43010604cc0d48523088619542b78f731852070c1c7847e895b04cc03980130166081c101812f1686020c0fe825723f20454911805b0666033490285a6816702cc2568b4300e6303427c813300262504188838f18321922606c0b3095a2d0c7aa8133010606a4039801304c60c4421f812d0eb600f44a0853d071e0314061906d1819329e6538fd4995f3dd48c447a786223b3419c8f750f4d110e0d48133186e016c21f823b088530de3ad904e9853020c0998113066627c438a444382661fbc03983111d9a0ce42218f75236e1e9e54d8ed8895b02cc25681a90a471d6c6c944ad8166020c0d4875b007a14f432a84ad0a461e9c2dc856f19de032461b47a7a36e016c2b2843f0de619fa291d269026512b600980b3026f04b40eb812e816712b40398133062a06a409b8f5501661e9c2c9875b0a7a006402186591da613e42918113087e1914321835904ca1c7c198898b0251148e27c8315027a3b4429180048f4f1e9c0594c15898e13141df8c13882e0e22291c4110a4519261c7841908c502ce09b813300e60c5400980330352098c8508649142a270c8cf80b295e7056c1c78d608a8b01341e58cae843f3ecc7744137895a06a40098137043e164c3218545236e016c2b286552339087e03f801302b601cc0998315006606a47db8ec70162105c20e91b700b626ec4df88270cd2429c7d989db06060ccc614413780fe004c0ad8133095a01cc18a80330352046c09d813d015208bc19689bb15e630546098fb31332498c10f8f6f008a46b43b8876b026d12b60398133062a004c0198597246a12b2768c35d06611e9e039801300663ce2221c91b21520f2c54d8aa5151e28ec3d384c70886132257ac81b1f1528c608d812323b912b6099859700e60c540098033035201fc7db80b1082e10744df8827095a4652146ccc5070904ce09981a900e6004c7da828d03fa081c10180831d9216b48a68645019a1fac00b9223022608ec12b833309f624641c39180851b3ed409981a900e6004c5188f55248a020c76485ad23522d0c21f920b0c8a190c19c84f904ba1fac4018f13051a2464294924915ea20847689180a493246c27c8529125e30d2922c013006628c47da813300e60c3c91682630c9244a2850c07f061e3dbc850830694633ed4099807314620ce420d922d1d9216b432287eb10063c4c27d8919230208ec11f811523f248c602c8342a45b0ce40098033061e01fc7748f39142a164c4e180a9023619143f58f13123247ea518d029002615149164137904e01fc019811b026e04f40548cc51376429c7d983070606105c1998a30a45b016c2b291b700fe01cc18780130066056c0d48757248a192413486550cfd3b1e296807f24c63b1a2a2c0330a89428620b882723293ed63af876323593ce6774807f061e3ed2763c9bb0161)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c5bc910c95db004c103807300660b22117c1a900e605242e2804b0ec602cc576822f023e04742d2912904a6191400b801b0072010c40187fd17720714331855114962de67ba8ff8845f2bb40d48013040e01cc0a485c5179e2de4117856f0b4a0aa43214aed8352004c10380730066046c16441a980e605242e287630a5a02cc5768eaf03520cec8de8d930a46169c3a587390c8a17943f58819166d46f619d901f8ec63b6454e8b7b1b8906a67578aed00e6004c019807d0352047c08e91c5067601cc0a485c500961d8c29680b3002644343f18a9d16f6154488990f3128d3abe57680730292171402587630a5a02cc08d901f067602040748eaf1396364c3a587350e6e1ce439d818d202617928d6c8190319407e08d81a995da01cc0a485c5009614b40598013006601f480f850b04a646b41f5894702ba26840d48a1106660a2427551ad80e605242e2804b0ec643cc2a88a4b233f3dd4815501f80e6004c0198aed0292080419d901ea127244c3ef501f80fa1714025876301d227247d49103154602a405587990fc53abe2e2804b1db2407c0744aed80e605242e2804b0ec614b40598013205200cc03e90931d5e169489486430c8a005c00d803900861b243f588030ffa0cec5dc8aed04a607143318dab0aa248dc525911382ba28b2576c07d023a03a47d48aec9d5f40a4039811f1d5d42ae4e58b7b0aa1424e08d8073205201f40a485c500961d8c05980131d5e44a400b801b0072424c129833b01d2272c5bd85510cc619941f581c4a12705347ffc2ef03bd3abe039807d002600cc0a485c500961d8c29680b32456371428582531496294c51686dd02ba03a419992148a273ecc256c08106760c4418142c980fa0c3c4598ff882933ffc25680b31e46159c3b587710e7a1cd42b2867500e6004c6c9803300fa081c0a483151d5e02a40588bb50236164c32186450e32202c28982c89d5f3ffc0598f230ace1cd47578d928293364c03985a5225200e402181490c86191436488031e260bec38f81ce829300e42d28149029a0d941ae87c49fff12b40398c2900e612b40099029006601f408f820708863abe25680731ffe26ea4dac15d0282051c0bd817f03fa0e2c1ca88f710b6126c45a924c8dcb08e4372491d9e2626d2256c0b3239a3c8c2b3873f0bca206c2b286750cde43cc03984ad1d5e467c8558253238a444c849891ca227142c38c91c70c860ad42d1859b2225424e3b09153122a2afc53d87e101be18aa164d1c50166094c039807d1e46159c3b891cd0ec20cec18991fb12262454164834521263cca48ec0b32156467c79185670e6a3abc6c984ad239a4714039807d002600cc3b0833b062624748fd8593122a1c64321519f80e602cc79185670e6a3abc6c98013006612b43b58771023642ac0a4853d0b2624720a4c1490086158a855c07301663c8c2b387351d5e364c256873f0bca004c0ae8f8f20d73ecc815c07d067642aa7c7c9d710113abe25680b3239a3c8c2b3873f0bca206c39a85650cea19bc879876100e6004c2df904f0fde3abc01e906b067614f43f185b1153a291c8a991c70d7a05ac042821b1f1d3abe08f8033123912b60598f230ace1cfc2f2876b0ee21cf42b291cd21e601cc009902900fa12b42d291290072010c757864510063c4c17d91ef039d3abe02180390bca206c0ae811b0ac608048f68f0124a9158e0a5925e895b004c814803301663c8c2b3877100e616fc08f8563063612b419d83451741158e009807301663c8c2b28675205216fc757850b006647342b3873f0bca206c0ae873d0e6a43cc2b1902b137619748cf502ba052047c2df807d0ec2467c54e8aa3153640ac7d48fab001a03a28cfc7610dae1f8c78091f4a0571d84523912522a63c048154eaf823e08040a9870516f241d45f14bfb8fda1f8a320d03917f5158e19d8072816702cc3208eaf235a00f42d380130a460e5c03985630ec6199c2f88a4b14a627647ba900d03063d740fe91b08ac7364c39a85230026159c8cf8562a35b004c29180730b8a37d46fc919f803e01546d586d503ae39c2757c6411d5e02cc0098033040e467c7598013040e0c54039807d006601240ad89d713ba41444ce8a931fb602c405485930236190c38c8c1918a9467e03985c50c82004c1038eaf062a01f4019804902b626b48c489d713ba429c4ce81a301ba02a28c4c20700663aca8a6c39510323b9a886c9c9153644340395145834626b633190f32379038e10a80e28c833abc0599145231200f42918d930b4e1cd48c4807306760204024801302b619044d687630cce17c485b8065149608f47ba89f4935b01cc024801302b6158c8a685668c8301cc024801302b619043648dab0ac614b43b18667135a294c2f8518980e60cec04080490026056c01983130606284450a8f7513423ea454d872f22fa4436074910d0fc54516039833b010202cc024801302b6451401e85231bea169c6fc914d9b56007c331822d216e03328a2c01300e60cec0408eaf016601240ad803306260c0c5088a1513b626847d4872b22fa45142c9914d002e008429e817f0e721d6c1c5839524714536039804901020cec7578313060628547d4917d0a16004c019815b14222684398872f148e40542e280b3207627c48a6876d0346069c11d83bf0792108c275514d80e6) (q (ReplayFast.packedGroup 6 0x355a127c3c91f3e069c5e18af482fb00840b68163179e15b40d8817d049e00c43cd8a23144a43a479a8a7b0f5a41bc3ce8a710ae61cf443187ef174e2bda5a9c3d50a223cca57bc761004a008413191f902320b5c808833310be1f82431c6c1071e10747d2826323f2080c0c1479d8cca33323cdc24f007a05b40d8817d10362f3c0b1802502b200843cd8ffb0d8208e439e80cf13be29c403b87830b0218f23cdc1b102fa1d84127875b179e00c40b6881b0ada00845f78a710ae61cfc3b887ef0f36218c6fc8ba7153a1e7457b818c8f3b2a6c7ba8b53067602046a6879d06052d4e3f7833301020d1418183590f3a396a431c7ef02da206c01281590042098c8fc843f02322d4c54e8a6920222274451886306ee0dcc20e838b13d52d4e1998761103647dc3f0886706ee0dcc20b841d0716044447b84950182124a3cdcbcf02da06c40be824f00621d6c5f78573004215d43b0881b0ada1e6c5a98a07031a41bc54e82d704a62e9c8fc4b61877e3cca5a9c7ef004a00845b08b53101a37341b28f568f371fbc0d8817d0ec2093c3ad8bcf006215b40b68025004233f46e6826323f210fc08c82d702622994406865d23ee1e6a67ec7ef1cb239e43ce880d06be33f25f7c761103615b42968665199a292c5bd8fab153a2fbc2dc87ef0bc639e25f7d1a91bf239643c98f9694eb2fbc83f424f836205f4450816d103605bc0b18761007a0e5401281591ac229d433083750daa288c51280d321d21eb412780929ac30e543a6819b15562acc53f87ad000e05fa53ac03d083a19841168a7495bb37d456e4ccd8ec6301c7788c8b8b6e16e48d448ef8ada198401891a91fce37d460386bd14963dd42a484ef09ea23541aa88ef11da2164473880b071e1fb46cf4bcf836205b401e853d0eb61cd4014873720261d2c010817d0ad214b43b3816302da0e5453f8aab1142211a5bcc52d0ec629fa0bec16d02c600a401083eb007a2b4c296817d0a7a1d2c39a87370e721d6c8098897072a22744238b1b8ec643b20bec02115a6058c0b681590ada05f411d826304a62c6c44e804b0ada37e46038a4b14a641944ec86dd14ca2de4454839502fe060c34b8003050e039a5bcc56d227905f62b6802115a6058c0b6802500f205f458d87851846160473881fd04420e3c6038b37949627640c14b1b87d622544898df915b905f61f5802115a6058c0b6802502fa308c8fc8b1b006105f61f5888d112a244c495892902f92c6e03c803d0f0a1054611858110663d6409d8e71124a13bc7998d790442105c1a08c7b15952b763b18c0716f62a74666417d804a00841f5803d13f6098c3b1817d0232043c2db811b1d9204bc3f985d70d462b742b68a5515db296432e87de95bb14f4684875a82fb1d8c296816d005200f4199817d00e640a429e85b70fda1d2c39a873720262cda0bec33304c61d8c0b1816d004a00f42b68aed1d9246a406685b702fa07f43f4839515ba2a72576c763007a1fcc2dc87e1153a2a8c5bd8aaf138e0114004804d23f60714185816f02d628cc6bc811b14aa04ba519c5b114821af24fdc76d123b016c53848998ec6301c7f887e8907317146038ff10fc919163b0881b22a5190e4898b1b0d5e42e2099c149069604ca2b2cf6f1f6110ae3b682d11e4615aa1a5c34b05be0d1a0e1c073051a0524009842b20521714025852d067a00cc03e84f313923dd4889903903860f940b682890711070e019804b067a056c0e144f380fa3c92215c073051a0524879854b16f62a74893428da05213cc146842b239a1d840a48013040e48b2279c28d00e6052400990290066081c08f914e851b13cc215801300e6052406c91cd135a3c8c2b387350e7a06540b687710e7e159433a9029032a00cc1a5891b067a356c3218937077e0a32321c91b0ec20cf41a590bb1ab62a744978a471e02427492b442b80e60524121804901b20cf421589e901223e32215c0730292090c21545639f522a8c85d442b80e60124009815b22890a36215838881c343a452b40d980e616fc0a48013205216948948033002e006c01c8043113215942b386630e7e1d7c3b68771123606a427982071072036407086430c8a1b244018dab04ee0a32070c07302920cf408d85630482390c8f9905113f60a3a06cd0290026052448d80730b7e44a402180390036169419e800b01b2038451985630c8a2474401892f06922ea2519c4f91f1e28cc60a483982b6012412183cb1d663e540d544f38026052489480170aca198c2b3875f0eda246c0d487710e7e22640218039003601cc41c834b1ac208bc18d851b0296200c1b3422f85f609dc1cc83848353057420f83c71036425c1674149845e05240d48aed01662de41298b792052004c5e78d930a46169c8e2874b072e238432183110e321e8c2798dfe979f01cc2e287630ade37145e78c8b16f6036c54e8ed896f301cc2e28013040640a45bc8d930a46169c3a5839711c2191418881830fd61e8c757ca9313b92de603981210ade2f3a576c22f0292046c5768145028615bc81487ef007a01cc2e2804b206e390429e875510192bb60d48013040608bc814807302921714025876315da364c291874b072e23840c189d70f5a419455985510a9a1a244254aed845e40a476881a8845f06a41178073067601cc0a48aed023a047c03e85c50096) (ReplayFast.packedGroup 6 0x226448988890382224a56ec16d004237d40ca41a992361d840d44a03851e2c540b1817d00ee280c2b98fff02a9280e049828f0482046c0be856d0042301c6638adc8c4701dc0aa82f30b010a3e58a816302fa01dc08d856d0126008401e8ec9025e1c145ac866316ba0a3c34b8623035a280a311c8a10c452d7658a816302da024c0128159007a08ec5018939072a2d740698a23144a43a43d6817f083e3e82501cb590cc63b2458a813102fa01dc0498025004200c408c8a030cca15ac3b883428c47188c5694b599d9204bc3828b15026205b40be8077023615b40498159007a0b5c5328fef051e08ec8058b5896bb41fc40c839509620dd25acc16302da056420f8a0310323d92501c025004200c421581190b020b941a1428f94de280c5328fb302da009414781fd01a60c2c20f833906012c560be856d01260094010803d10ea2c54764812f047e1c143478a65214e06941e281d71e292c5601088750236024c0ac8049048618fc4f48091066e2d7256ecdf5143f0cf407548758cc619a43338ad28c7f090c02481a282fb024c0128021007a14f43ad863f1272034c1858875009237d40be4875804a00f429e875b1272033443a863e92731944690818490eb04bc0eb81868f8f32a464a85f9191d18fe01e86510a7a1d6c39b8735012600a4012815902da058c80983950cc21b54069841f06ea288c51290e90f5a3e840bf44b793b6272a1f9c47909120e0a0f8c3371fe905f612180a1866e02040508f98826f3cd477d40b38ca207ac0ba8184812707c405990290ada05f40128159004200f409b881907e62aa480d8185083a288c51280d3019a43a479a906f01263e940048ec907e2271c382805f1bed0fce3288874826f07c4059865102fa0094010803d1e2a198436a80d3019a0c2c11c811b1dc20fcc4eb9051026e01246fa84b586762c521f9c11b1f0a060c0008003040604bc6fa833b1ec242020f8c0b30ca240a42b6902102fa008401e8eff0cb200c44f881f107e612d43478a6514ce3ecc4ec87c702e2209c25b889d0c7e268c49c88a311e518fe012815907160e8c0bf818303fa080c06980cd061604bc19d9080896f00f40be80b30ca23bfc814856d004200c44f884b50d1e29947d98a6713b21f1c413817114d22b6c0f883f30aea15dc32c90210c7e215425b91d312731db45698673106a3c44217878b0d7918fe413863f11ae23cc3f98963122624543b683df11251f1e012817503d6034c11c809300063caa31fc63f134514fe1e484e7903621ba25bc8b51dfe05f40599029004215b401881f107e615dc0ed44b5816640a4010817d0ada3bfc01881f107e615dc37e87050e063d6425a88f3205215d42bb817d004219448108991124a249c33f8a710e7a1cfc3b887c910b6103456543f393e21d8c026854f14a641945bd900d14ca2a746ea82d70d261a3c11d91f9113a1bf4381833b11e63d644cb899112261f1a0f8c0b302fa0084814803113e23bfc328856d0ae61d8c026854f14a641948068a651baa1a4c347823b113a1bf40f886810cfa24ac1f98f1309cd0fce383894515ba47e20f8c0b3205215b40be8021006227c477f8573009a1d8c2a7906514ca1a4c44e8a53201a01ac1df868f0ca2009425b882703e2225444b892b12521cf47f38a1c83e305f405990290ada008401889f11dfe15cc02687630a9e41945328693113a1944529900d0d1e12dc37e857f0afa408445188f31e26268c28289390a7e3312059c17d004200f40f880b31dfe148c018856d0ae627c43b1804d0a9e292c5298f75201a375411d83f2906f3b2421f453f85c2076a25bc06b077e009425b8175112a07ac49287071ce102ce05981f102fa0094010803d0e9a14fc0a489f10ada15cc3b1804d0a9e294c832900d14ca171c78a8819143d171e0358693077e227445088a50b8d14fe0128021007a16dc5ac8f1502e614fc2b685730c4a10f433380cd149641940fe89d914ca060c3498837143d14fe0128021007a14f439a86610ad21b5429f910a96b3206450f853d0e6a15a429687630cce28a42f840b38166061a50fc56d0ae614b43b18a29180902ce329866303e205f401e80b30ada15cc3b18c050cfa292c52986ef0de63dd480683f387e605147ae8ec887e700940108a1f087d02ce01e86530cc607c40be80250166148c2db866107e6046c0a28ec91eba08f44f48091067603aa57bcfbf10322ff20f8c17d004a00f40f8818703ae2bdc29e875b1a121a7c35186d50bba1bfa57bc05f00f2218e18285808a1f175c02f41d9807a218c57b87550a79075e0eb82f503b107c60be81490a1e07c412b8079179d07c628781f1007a00940a48af702fa00844f887ef1bea39e4379826d0f370a5c14d80cc8a1f00f4012814915ee05f401089f10fde1e6c19987150aee14d45e1855916b22f3c8fc8df5004a061c0ed850f082a451c5f7c95d124a41a25e1c02113e239e46e68bee96b319440a4853502fa00844f8879b06661c542bb803d004a2bdc3f7802914e219fc37886e7116e2f0c3a48b5917df47e45e7c1d7030d2d663b08df516b232743f1823d15363d647df884d20d12f0e35686ab0f190f5e1eb89251162224a3cdc03d004a05243cd8af78f06218a3cdc021004a04646fa87ef0f350ace7ac82b30e063a02431c80d06be0d94067479b8676))) (q (q (ReplayFast.packedGroup 6 0x3bfc73b88bd0d3316fc4fd463f8ec221b4437891b1036342a2ecca2506dd171e1e283b88ad339e43058be088ab1b6c483442b902e246c43443fd8a1613ba0cac15d01020cdc20f83c7059e065451180d121d20c2c17f42b7810605dc1f8424f85a22b4a0cac15d03fa08841c7841d03d60dba09fc1770106021c03d8065007a02dc0a2813f0286093c3318875032a094c15b8eef038a05741f383eb07aa0abc3328ff714e2017c2ba875f067637d41a28d4d0ad2355451185ff069b29ec3f1419590ea198c0a2811b00ca0cdc0ca85bb0096199407489c91eea2cd420b841f07ca487a0cac065007a050c09f8ad314e21cd43b58df50a7a06541fe829b0389093e0a1813f028a05dc05b811b0106009c03d8065007a093c1a683370aae10ac22a853d16b2171c88084908b8f017c3b885590b8d124601e806502ee009c04184550a7a2d642b68a710cde19d424885d9114236ac34986d314ca141432e87eb2385176604280870cb244cc55b449189222cd449e8aa5174d124620b841b1b760e241d1838b102a22843a6849088ab1d2c39a87390eb629c482282d1102e22844238aab1f662cd452b8c12885710ac39a875d0eaa29c413b910105a110ae29e805f0aea115421545578a9613462dd804b2345115688083fd866e09dc1f082c506920e9c1cf837911423df420d8d2e869b093c0bb80b5028604fc0a280b7010602140438027007a019415b856d09a2155c381868f14ca41947f7854b00be15d421588a323a60d341ee815d0ad10d3612982af055a38846868dd91cd632ac62783fd08aa0d3436281e10a0226541074569877e0f745dc881b1fc20b122abc145027e050c2688557006219542b483e70376171e19d8df5068a354a2b4c6591eb2094c0e282af0ad2156433a90dd0d7a1d24466856b91a613ba2b4c13f028a16043bc87850f0646fc8b9912c8aaf15b41298569038a155c02f86ef0bb115a61df83dd07d641fc45086988aaf3d641298e91038a073c1578dab0da6155c3c28783132d155e2b685810856412c45e855689a315b43a5875b0eba1d542c08bb900be10ac7488817114212467d68846856f094c29e875b0eba1d545dc81c51b561a7c2ee8148849f05dc0a2811b0106021c03d803d02b6093c15b853d0e6a1d6c24889e91e6a1342248c56914ca12442b785c70c9a36ac34f867c8ad34194268c54b0923159c2b486ef0bb90ade0bb8083067601940bb8087010a020c0a2813f00f6046c0ad824f0ada0adc4e580491bea03a215bc04902b6449480a8b7b14d2068c0d3854b0d1e1a4c11d83bf0dfa1c0c44e8f5903b6103415b838520720eae4508826856f0efc1e489250eda2b4c2778e971322224c339866d11a23d7c47e86bc849f0124127417780ca00f401587410e76384429e815d0ada124415b887509a2046c0978049010205dc127c243066e0eac31f4177807a1cec3a08e110a7a15b426882a501a604bc0248143028a01dc3a3824f047205dc1c5839503b6105415782f710b623dc3fb870310262d9a0bbc14500ee38440ed81770ad610341e48b1e849f38440ae838f049e15ae3a3874103b60abc20683d70e062c9a268c15d019a033c0fe822106160e3c20e818313ae26bc4ed8fef14de28bc5798af506de0dd4347869308c60efc40c895f237d0ade248803d00ca00ac708815d0e7614f415b82b90e8a1d040e780790f36134402f8575085615ac33a8fe716860bec32688790286033406782130daa0a9c1a986bd21fa13ac4678f3289a300f4248879b00ca00ac39d853d039e38440ae82b70e8e1d1426881fd04261b5411082a505520e3c20e83b515c22c8c6728b271642060c300843913ae15f435686b3119e3fbc1b783bf11dd134601e80d3019a39c4185811b025e16ec02580810676064a248c03d00ca00ac39d853d03ae134470887470e761d040db8c2300f2077c2038a71112e10343328b2509222d8a268c03d00ca00ac39d853d03ae38440ae82b900f2077c208840705de0bdc0e284d10cee1bbc33a86f10b0220dc77d8a4b1762402c1a28f3289a31934331807903be0bdc17784070822308c0eb856d1c220ae43a3873b0e8213442b9867b11261bfc52590651eea2764532868f0e0e249420f834321f63e94087877313691bfe15c89b1199a20dc120833706922bf2268c07903be103417b8c231c221d1c39d8705216216045b48b2700be10ac248c8a3072a3e7c4f5423383fa080c37f4095903202520f5ca250f5a060a032c17d012600940ac8021007a0a3c06680cf03fa0614248887503d618fc4f289d902f6090c6fa833d00c907ae012817d007a0a3c06689390062008421f81130126033c24880b3030a07ac1a9849d104e1b541f98233052d124649c8031004a008424881ad087d12460b6856d0922479c5ac449182da05641e3881b0922288c04a449182da206c1e3815900423cd453d8efb1bea246c77e84d0851f19440498025007a2c540b1828f111224e433080d30d3e1a8c364830b1406124451190e903e1280e01e802501a605ac0b1816d02fa01dc0498b5914062b725acc05f08552b761ae8077028a0cdc13581df04820e54170840d06923172501c3950bb216ec2c082ed05ee1e0c1dd8d9d1b3e17fc6cb4889851e2c540be80770ada024c0188a03028a2b7421585bb0b021de43c283371042) (ReplayFast.packedGroup 6 0x16045ac88bd0eb62fc4169866f0cea15640d881bb036e01b429a808d168610fc044808b244606540f6c65903d9124628f82b483db022c04489cd0d7a1e243b0891b23d50656013875b1eb215ac0f687170569023620a878500f216045ac8bf1117a0b4c33786750ab206c40dd81b7030a01b429a856d0996163c0468f59017b13ac79987610b7e105c489833b01773e9435087e8811b22f405d82b5011a00f408f833717362e042538b96817725dc37f408d866e023405d802b1c220f1c58740bb817602f40ca84908b1f105403c834b107d02360fe8033023e453c10a808d0e8e496c572408d8eb600ac2c7808c907f1d6c3c28f59056a07f441f802d00320074299803d023e16fc1648bd7044a08542cb856b0b231e2c2c8483f9eb20ad441f81ed00560ae417d83590b7e2bac5aa860b16ad07b63ad86d5004e07b42b5858f909a163a2b5d0dd0d7a1d24490856a907f0b9c16e83448997227437e82b112ea1a545328fb3107a0d2c265483d9e661bfe19b891b0b7e356a2c7c02b0b1e1d22362c6590e351a061c58af5075118fe35586b10cfd07960f286808aab29a434a45318b7618fa0c2c1851dfd0cc633f88a8830b1e14169806d0a6a22742b68079082a160441988bd05a2220c43e81dd030a1bf44c4829f0d2a29947d99051066247e402485bf01023e8c19d841701de090c27743318ada22740c286fd0d2a29947d9841500f21e1445e82d30b020b440ee8833053e262443e8883053b01fc7e2845f09de3ccc20b81f986660c220c2c41500f21e1445e82d30b020b440ee888310ee156444e856d030a0a6c14b829d03f208ec1988257129a14c41e29005034914c670890c51f7210dc4698ee90e923ecc3a59021151a165c8b04331809201f408f85bf01ce272c4e490151eea068c0b08fc483f3105403c8785117a0b4c2c082d103ba061414b829b0476220c43b866d0ce6010429a889d0ada07e42df8331218614c48048fb91f22137419d8a33174235543008d4c8a6301240b0900503450ebe185849686633bb440c883e83f308ec6da825701060fc41e280cb0b263c840d2830b0e9a1fbc88b4185882a01e43c288bd05a6160416881dd10fa220c419806d0a6a06148fc804903f2046c156833106660ebc27784170a4316fc1dcc08120490ebe20a80790f0a22f4169858105a2077429a806d23f221f444182430b7e31e465084a9190107e68fc821d056a3d642908243066e16fc1a38c64830b105403c8785117a0b4c2c082d103ba21f44418877106614d40fc8521075e21a415a81fd030a3ef446183851b6620640b083911e660cfc882811f13810ebe09c835706633ccc12182ff867a16fc63241f9882a01e43c288bd05a6160416881dd10fa220c43b85591066010403682ff03f20ab40a883b9078a0cc42778f3306820bec7fb83af058a222423d86fe8773402478a838501e60b341cd4331903205841c8853083f321a40fc82b5030a3ef41c28391134a1b120fccf5912fe221c1e283a51c223ee478a833103f20ee217fc41500f21e1445e82d30b020b440ee888310ee1564419804100da14d441e886911860ad47ac897f05fe38448048fb91e2a0e140fc83a506620ee63a488d3086d0bfe40c83b90832288c2aa90e9022a10fc199807b061e0bfa461c1851f7a0e141c88d7b1aee17d45d548698a3e42f415a483d882a01e43c288bd0b020b440ee887d110621dc3398559008201b41568151107a431440c816110d2408444482b9059a1d24079878b1b7a00aa444c2fb19da0ebc162486980fe283c5b984ee907b1e1445e856d1fa61592380c74d21e9063e2cb818e8dff203483b4531883a0dd451190e91ede3e94097406d8ab601b42c043318a6240842cb88e1062a0cc467c46c5903205841ba8e9511c91a6683a82988c7f1c140908be28a6b1e1429a45ff80fa15a6019911285a71e1416985359502017a169c2d30dfa1e1444e856d00f2105434a858114ca414429a897d12ea26142ff85bf1cfe39e43e987ef0ad2011403084f31e422b2c28245698b7e39e43f790210fa629c42b4873d0ee22f843e1811f159517fe37e856d113a1a545328421082a01e43c2805b13f622f4671863f077e17fc6118efe8bff0a7c15781c5004a10fa29ac535117e1a622b4d021023629c439e87c10f86164c790830b0c1e29647d99081233114d63f98e7910220bbc1ac88bf1aa60cec4fd42d38f0a2a0436287010e061c143c2805f0dfe105429a88bd0ad2383c2ff897312f639fc73e82d317c2180441e42d391860a6c1528c9b188212bc22c88e305a6291456745ff80be17fc73c4569855a261c2b445358dfe017c36287030e0a2d644fd8535053a414c7ac453595a6018420a807916b2076c4fd86c50dfe017c707878500f210545a8870303223fac2ff852f0a6a366c6208e791cb211444bd860109362f847b4899a8bff17fc41ec52f1cb11bfe36287850dfe16fc20a89fb0ee722f477f46ff80f210542f385f500be1c140ed8f2314e216fc39a873d0ee22d0c37f852f17b11bfe38285bf0bce17cc3818139054a20f43c2841500f225ec406852f0dfe30e2362c7850d8a14d4625805f1cee01e42978e610bd617a45f58e8b06ca10540ed8c231e462d641528a71027e2fc4623880d0e7a1dc44bd86ff840e33b43e446c58f0a01e420a858100be)) (q (ReplayFast.packedGroup 6 0x68a593ce9901c92c066e08e1d0476067c7aa81c5004a10fc57cc6f512652bbe3328f2e93672fe44b08bfe92f73d5482b48d18dce42c241dc079024205540dcc07903721e142c08f2303961dce3c285810ee6093a0dcc1b90a6242c4374883b049e16fc6978be6907714c4364872521621b9c37686e90b763bfc5c18be71142090444641b980f214c485886e90dce1bac7918f55037216042dd81210c463bfc3c28be711422252298c5311076054c7aa807702ae0bcc2c0824f01720d841ae836506ae1c144bd89b3197a23446b249b38672098c3ea8e1f195209ec7f58c4c92f733fc74088d186260c3c3f98f01132e366c77f483b8a6201dc382883b02aa188c1ab80b90b7e0cec6aa483b8a6201dc02081630e0a015c41d858105ee1e0c3c28b6911a200c407f8101136622945808b1719e62be413d8b3906720442468cb6716aa17a42978b48907701040b1805723c63d54382824f14e2198c77f808d11422da2298c0410a6204840b1812300ae020c7aa87050a5e3bfc06684d51f7a3b84593453182c61c1457788d1008220ec0158f231eaa176c29848d18e0a004c5e9856f017120ee38288d110762fd43c281c90b0120ee4688019003e1c145778163113a25ec5f5866500f206442c0852f1dfe2ecc3c18bdb114a20ec5f9888d17ee17a45f1904117160f945c28f9f1b12165c780497b9a5e234433b897b0b1a143a4bdc7050b722f8a468c01f11a2093c77f8705114241845fa48d1817215d400940b98172365c791824f20c23bfa05cc0411e46093c6cb8eff1b361df402f870505f20bb43aa87810ed614f44688d9d02ae02e2468cf2314e21bbc020805f0a7a1b4432b858702c6367c09185b515de00ac2ee885d020a041c3c488e917461d243e1833911a2232c193897a9b3f3c8c53886ef0082017c29e858702c640a42ee8d9f00ad36766cb805f02c63c8c12787051b3a00ec0158eff2052072c45e87811b3f1fbc5b34d9d9b2e3c8c1278eff1b3645740ab4d9b85de0bcc45e4d9782c63c8c12787051b36365c020802a9b2f1c14791824f00be366c0b180190b1a36746cf812117ea054c05b80b9010a40a46868e6b0a7a365c188879f0e6a1d5432b865b06ca3a84538881311d61bbc35e4d9f80ae437c0918bf49b3b3c8c697824e9b3734bc5b44d979dfe40a44508d0d1cd61e6474d4d89848208fc02b4d7b8da6242a3fbc74d1eb2142c46d87f720850e6e81c8fb907c60e6a6bbd0391855358644e88a50e3244b2573c56d0d25266e85e81d303a22b9c4cd8f77019510ce32b8794886310c435d84329aa7105c86884229a6b402441383a9185534be4508efe8b1f090c2c746d98db216d410e468194162ec41c5868115ea1d34450881705aa23844214d2591ee1252690ca4b1f7e3bfa68ec669079638c2684c5730025270602689c099fb003c0d14cf98ada343a672c6010d1d338e2b6856f1a1d333602d905681b316dc06c4cc78ec23e6a599c0811f5d10e621c8b3299431e0c4084c9b963e2a6c3ef4c8f82ba402a640c60d013e185263cc52d009a2c52632c0010325317637485dc826704cc6a34c4f843a0332625c7f31d0e36246ad4c479d6631064ea89dc9873007c0674b05960a3e92611c4870a09300602580e897fb020419d85c5009603ba5f0c8db0fda35aa5ecc5c518c92f3e20f83a297870c5462a4bb98c5a186c03946398c72189c039442982e210a25d5c8cf12652e5e1c58397072a48625b1c4ff11ba11a25aec02122752d464628932964b013433591e091db1d5c35e88ed0f121f02591d1df164319ac026876713822b942f84b1f80fe2c56019815b14592c3e08d861295fb1b2c2da4aeb84ae44fa572c56d15c316dc0394add87223c72567c74d1091130e1e3891709860b3a37fc3950dfd2b2e2d38064950f05b40e290f10711291629687671036281a47fc73b005518ee40b88fe8c5318ec3148012941f0f747c84a0382c20f240d549eb83ea09d24e6c597241d27063b3866b0a9d26d61df83c52189269681c900681c710940714995877e3b9a4c3c081133125fe2b6902892fb05741b98377071e105c4bdc11109e1018e0318f5c92ef0efc0e2496d807a478c0b5816f146525361c5818289872ec451a84c2927300ec3a687a10f4a23841858cf3019523be0918f5091c7246c77e48c38036497243bc04921d5086e042821b01a600ac022858e909b1fbc3d08c010c2520fe40c86df872a1b7a41ec52d0ece3efa37fc819083e1b7e0ae83748b1f0c2c05045598f821f243f5830b0672489229ad0210f810e6e804839b1855132e1ae81310b2e1412169cc2b1b7640e41df88a10cca1d9c54341ed82f6060c0ae86de830b1d0c819910e811b01e40c28445011902f60c2808d00ee1112046c185184606143c282d300da14d403c8415036e06ec0d885810ab22d6433a866f117a2fc404682af055a07b405e8139032a132c079834124c200aa265c1191e660224045892118e902f62658357017915ae55287e8899705440ca803d0b1d07b63c2858116b22fc445e81ed099615ac0a881950b1f04fc05c802a8ad70d5c1b283370ad60f1c4138855127d15ae6918d1f0be63492265c533007a3d040a88f69066e0d5c41e896d0a0a165c69a8d1d094e318a0f6cb430272065429b875b03da00aa0cac2b91d8502363c28079082a) (ReplayFast.packedGroup 6 0x24f45468aa5017a1f945d3822112262d6406889f1061602348bf87a311ae263a07bc03d00ae017c05a87ef01ee016c6668113027e05340c5852f00ca2d2c084418b807a164c2f5806515e204220a6c05700be03dc05a805b022604fc01e87ef16ae00ac2978064827f0d6407e40f780ae017c2df80f7025716fc01e805700be02d43f78593019a07645f2860102420aa474040f78a5e1fbc0ec8e5a817b1d344708ee280af02f42dc80b50ada1fbc2f180f7025600c45ab814d007a04fc5a1897b00ae1c14132806519c23a0209fc5b9027d053609580310bc616e43f78597014d04ae07b80bd0ada1fbc0a68f5503ea198c33281a5138e0024108894102da0f940c5812a84231d3440c8dac834b03dc2dc87630fde06920c5c123031507d62dc87631de206965bd8a9d06721f8a0a6c0f70b7215b409fc43d0cce294c2718715201a12ec25f81a481ef02f42dc87630ada03dc018874d027e4214489814d087a01343338a4b011a07d4377867d0d62143a0fac74d0ec614b457b8ac8829b16e43f787630ada02f407b80310e9a04fc3f183330bc602d47aa8263021e2d7400c80270116020c28785970d3e1aa435686ef0b6a456c3328e62827f16e43b1852d153a2a6c5bd8ef1087a198c7d588191a1503de2f180bd0b721d8c05a856d0fde03dc19991391db22a745bd843d234d03de08a826904ae1c148588e80817b16e43f787630ada02f460340b581ee16fc2b687ef016a301c3b180bd96f62a747cb40b581ee16fc0fa811b0ada1fbc02f80810676355c1ab8345058e053405a861114b219748288ba701d603a40ce8b58816b03dc2df805f03ea1fbc19d8d5706ae0d14163814d00c20b2c5388663017a3a141ff807702aa05441a58b570b261654049803d00560acc05b80b51c263404621830d0622140452189b7027e084213ec243143d09ae46b916f11ed08363a6881916f107d61b280fc836716dc2dc805b023103de29780f6833316e402686111e8a271a07bc7ef01ee165c0d9835d06ca066207bc1f501ee04c407e8083025e1fbc049803d00561d04106891d0e0a23445b3420d8fde2b7c708811b0ada1d8c2dc8b57006203fc3a6881916061ccc5038ab1155e3d8c52a861502220a0c59d41f5825e046c2b687ef008a016c4e385b920ca29647f240f7826203f4041812f0fde00f403281f5004603dc07d8d89193a16e402d41f580560ce415c83431631079e01e80650055078e1e389408367046c3f78597062606cc19991990066133c0e8c74d1dfd06ce2cb80fd0fde01dc0ab831319ea06cc02f8e5b0b7a353c0e88257192a0cd4196832b0a160b047048d990802140451f85ef048e079c0f08df108f230f20e8c7ef0672353a0dbc88f13f506ce3f78597169a046c2b687630b72184472d8a5914b600c407f810120ca1974547874d1f7e32546a7854d0fbe29fc3d284bf009a206418a894683330c4c67a418b8b2e1fbc3b185b90c22296452d9065220615340008009221105363f7814d06ba0d9466a818b062604c20c5c5bf1b96176c02f414d80ee1fbc07e818b00be372c2df814d02ae020c02d8b2d007a1c140158dd700ca1b2c061871d0e4a30b437586e70dda42946f08dcf18fe217c13d8ddf131236fa0c5c7ef01fa2cb403b85b91b96176c0a680ff02ae31fc01e90df00ca030c2c38c2d0a1e09f43748dd6829b1fbc09c812f01fa165c2978dc681fb1e0c40640f98eae0e8c83c40df809a14b459080bf963e292a053c52f1cb5028e64380bf01fa028c5e480a71c461bb40c880411fd6363c619844703ea053431686211c16385c04e80cd0106037c13580f8829b30cc0518bc90026186c3138e0b1c4e02740668b8b09c2137471787d31a81029e14380a6817f321c14d8bc9017e0a7c0e88e230bea182c3038e171c4e36c470240bf97920a7c14b81c70322061c0208e231866363c22d844703ea062c0cc8e0500261a1437b8e1d0c9a053405f4199852e30cc5e48b3f0332389c0d9809d1c16186470b87d10faa38bc6a084e1069604220d9cbc90332169c14f864707e21e6c37b805f010e17820ccc297186607441af8db10c5e385c705809d07e2037c6a0834709b9062e0fa8e231c56314c34586871c0a387431786f31c1602741f8814d867609d407c40fd8e0a388c37690b081f313746a040bf8de6094412b867f110e220c6e040a38316028c702862918a6388c05f8c8700ea10540ee8685036e3872060c0a3002618a4711813b01fe321c05fc27d014f3fac61940a38316389c3128e17014603e43ea8d408147062c31880a706ba01dc3148c531c462cfc051814d016e02fc0608c3304fa321c20a81dd02c606cc01540a381460a9461940a79c16389c67587990a09028e3188e0b028a029c675814b0c52062c62980a31b1e0b0407e40a39c160514051814b088e066426b418b9fa218f400940fd864e0cac3148e2319f2381403b863d0c4a1e147138e170dc21f443ea8e2f1a8203e40a68347217a137c61981e31bd503e63148e23167e04ec07e80f901e6321c13e818b1865078e36181fd082e078c24a820d0ac227cc53e870a89af321c26b8337068e350226bc4dd067635020ccc417028a04ec03e8b41038e01241218fa5067628446a089a109ae06646e04447871607f46f584470929116e6198ceb1b1e116c24d4b3993d2)))) (q (q (q (ReplayFast.packedGroup 6 0xe3613e81211eb2094c08f811b0566015c374838c8507203c15980570506046c08f8121066a094c7ac8c5d071b0ad461482208507203c1278f2305660a0c1088f75066a31742ee86ef0dea29c43b5830d0dee2d4c40680b905e2077a19ac2b30b0e16340ec430d9eb2094c2a484f08507093c3b082b30b6e1fbc2cb919f1536296c55c8efd0c26244c34587050d0a094c7ac8f33077e139c1ee40eb849e1d843f782b30b6e0ccc3f18a9b04fa0b7415985b70ec21fbc19987e315463ea4075823b15363dd45578057010212b4084834501d214241ab800d1f7e30dc30986fd0e0a0a0a16ecf750566046c08f8121007a094c25689f50442142c2c38c5d056909f61a58247867a0acc02b87ef048e352413e891b049e090c1918c6a84fb0cf42db87e51ada2a8c37a82c11f521774127827d0d72161c12185fd04ea3252123c33d056616dc16e8761198e246c1608a9b163a3efc1238efe85bb203c19e82b300ae093c12182dd0abe0c34191c6f704ea1ae42ee430d98ce3184344868518da261463442dd849e090c19e82b300ae2b4c37785dd0d72161c2c68275016a318a127cf23049d091e19e82b30b6e1fbc123875f0ec20b4479783230fca2a8c7d4830c85a30cf433182d105ba01240ad8243205d0c8e4898f2f02b60c344e59015076e0efc1e289a4861b090c02482b3059716dc7cc4247867a0acc2db87ef0fc62a8c7d482cb12361db416e824685970cf43f782b3101e015c1658663061a0b046a586890d0a35bc4c28d68861b1db4123c2471e5d0b2e19e87ef056616dc3f18aa31f522a7480a82cb0eda0b745698f2f008a056c86642dd8b6e157c37782d10bba01242c3858d09e605da165c33d0fde0acc2db87e3153a291c02b909d186e0b046b18d510dde42ca160c6f5126e1adc2ee42b380ae1fbc0a48073067a16fc159891b05820d2c6ab8d5b101e25e44b98d550d163562160c05700e616fc0a4833d0fde39046a3835906920b9440642b380ae0acc4d680730b7e052400991cd0092056c121850303450ace02b807302920cf480f41098fde165c08442a58dea1bdc278429b8b0e33742ee428384420ad2123c5bf0092090c8e8421195362e9a0facd831539069602b8c2882fb1cb4424414d9816175a09fc5970fde19e4871412b8fde07645ee86071cd104960198efe82130c4c03f83031f6624f45468aa51ee503f63b0891b20f503de01e8d78816b164c2cb904f007a05f447f40a78626165c5468a950cba3ecc4e1862b1dfa42ec1838913082e13c408888611eb1015e29781250212029c08f803d01fa04842df80f700ae017c05a87ef1cb604ac300801f1d020cec4fa8d57127a0d2c1a28aa50ee20b1c5d38a71237e1b9c36241258212029c08f80fd024216fc02b805f016a1fbc297833b1aae0d4c1918d008207020419d8303095a0c2c11080ca81fb029c2df805700be04fc07e833b0a5e353207ec0fd06be0424053811f027e04842df805700be02d42c980d104420cec1888cba814f042402b805f016a016c05380fd027e0d7c08980830116165c5188313067232e465d8afd0bea32f2053c0570212017c3f781030c0217d4053410380ae016c02f80b50fde0494740814d0b2e396c0818afd0b1210fa0a6c05700be02d466680830299062e0ee81df1d75049608481250bd61fbc2978e68824b04242f585bd00ae016c07b805f016a1fbc0818ccd087e0454091812500f60094045833306260c0c50a89c315fa3bfc64a8cf500660d4c19580b1065a0b741d881ff0686366412392370a160e344fb8e0914861402081c6ed00ae016c08480f700be02d43f781030226020c04586c5024628c438b83390b6a353a081c103029a048c14f414d8dda1a6401e852f0199042602b805f016a1fbc08481a50b7e016c0a68bf303ea10fc08982110b2e062a108cbf300be016c0fa843f0dda2f74670829e83eb020c045859715fa2f720a6c05700b6017c05a80fd027e0d7c08a81130106165c0a6831304ae09a45c68ce117250696084805700be02d43f78be517c6203c07e898106be2fa45c7879f0a5e2f5a084c05700be02d43f781a50b7e04220d2c05700be02d43f7805b034a020c089813f17ca179c0fa41a58e0a015c02f80b50fde069409f814d23b906962cb81f4829b02d407e813f06be0c4c19c8b8881ef015c02f80b50ada1fbc3a680f70b2e053402d81a5101e03f41b1813f06be0454089807b06261e940948a8d152a3ecc557830706061284518905504ad069607b8597016a1fbc0d281f58a5e2f720d2c0f7062603dc0d285f500ae053402d85970e9a017c3f787a5151a2a4432e89db14d207d401982110cc627c479f89fb2386342a108c56d0d1d07d63a680f70b2e1fbc3d28a9114d22a347d98123034a17d402b814d00b6017c2b681f50f521a34450852f16b215d42bb8b4d19ea08440c688191f8908463ed87d71a9e39cc53c8353124a06dc1cd83c51b8d07d64f881c6834b03dc2cb805700be1fbc0538057029a03dc02f80b501fa04fc1af831319762e3c19c8a30829b03dc02b805f016a1fbc2df811f02132f9409f833b174103de02b805f016a03dc04185bf0676042407e813f06be2e8465d81210622088429780d0821314bc07b8083067616fc02b805f0fde355c1a5807b016a2f9409087f7003e00f43a689f51f66) (ReplayFast.packedGroup 6 0x9f648f875b1152239c74b837b1345083e01e86610eb622a40978083053e0ac4154810f01960d4c10781db05d609f44c78343124909f619488f6841f22a4410840d080e216c4b88e9683c3007c4fd866d049e04bc15985d3007a020c02b805b048a03ac2ea87ef1dfe1b646da829b1032032c546918b1f663fbc28f8f1b04ae399c08786bd14f223ac0c88494824f007c15985d5034a33842e98afd025e020c36586fd00ae016c12280eb0fde1d8413e8875024e3bfc6da829b102e22841e49156824f21d4097803d01060a0c708802b02e6017433f8e4b17da15c4330829f05620aa44738ca31c363124749834f03c211643638127041e27bc4e94283879229d432a867f07ea373a13ec761003e04bc041805700b6091407582b30baa16dc3f78251021e0ccc3f18a9d15364494547827d0cc6157414d894102ba1d8419987e3153a206c097808322420cfc141429b92723bfa141ca69224a057401e8539202e088406581cd039e0c7c34882fb113a1e1a13ec9411036264c0e3873d0e7e25b40ae900b202e0a820d2c05700b6091407582b30baa16dc3f78e370d92069438e8eff0eb6195429e801b007209f41418e6311f619a43448f071cde246c4ba8e7285071d8401e80190cfe09441579139021d09f64fd876d049e21e40ed91bf1b8e10346d942458b2e020c05a41a58566175407586c90e3a016c2db80570fde2d2c0d280410cae0fc414f82b10552061c0c88e09187a00ac6cc8451020e2174084833924c906966d5899313f6398c3b588a10cd239bc0e788bc81d70acc2ea84e50e06203c15985d50fde2d9c14d80eb061a069412288b6834b0acc2ea880f0e061fbc5b38057053603ac1868c371cd21d6c77f891d0ba6016c3368659034a16d474e8083007a237c015828304f90c363ad830d10421d22075c7030fde203c15988db01d61b4c74e430d916e44d449688cb0efa3f8a14dc76d0ed6474c89a428390461aec38188cd11a622dc74f824f123205d41d1883484fb016c0418b670056174c2ea86bd02d621d4745855d0cfe20842a041a58e061fbc40782b301d6174c3ad8b6710a2213c89a876d0e92231c3c640eb96ce229446d8e9b1d3a1df4483890913f61db443e88291192231c4418e9f0e9224643aa88330a0e46d408684ec803f0acc02b87ef01d6007c40787030256393c10885dd0d3e1ab43778e8b0d1221d474d8055082a076c0d28efe84231c0c40782b300ae1fbc35b86a30b0e39a461b81a591b6241c74e412b8dd234e462e401f856616dc02b87ef003e04ac37e86e918ba1a8c35885870b1a1c7419a838d0b2e184c8cf8a5a8257007c075827d056604ac5d681a50bba1bbc37b821100ae0a0c406877b11f614f2141c2ef05e20d940ee82b503b63faa0d2c1a5066a165c08f8283101a0d9419d8b9e8507047c17c87811e822f7c3458bda834b015c19a8597023e2f341b2828302a104ae00f80eb04fa0acc2c3829b0bba04ac1088bad0349084628a821105070be440641a585661bdc37a82a51e660efc20b8049056616dc84689e9090a06941108b0704d904ae15985870bba1bd4377801f01d609f433488750eda332c77a805502c208445d6812a8423144422e412b90321bdc37a82a51e66105c1df8eac803f03ac13e82b300ae1fbc108812b050631742ee869f0d521ab437786f5061a0a6c01e839b168e392c727866910ea1a1c382876d1996007c7298f590cc214e44579077121e266a1cdc2b3042204ac14185dd0fde015c62e86ef061a0a6c01e86f70dea1ab4354869f01d609f41cd8ca916ce3a2c11e866910ea3d64896876d199622bc00f9077121e198429c899a87371fbc3038685197e2fb2186ce371cd21a14731428381d60acc02b87ef0d561a8c35885870b16163471b8b4b05060e345ee830d06ae39a434586851cde398c03a84150aba18fc7fb8aa6871b046c08f803d0a7a03343ad866104390c363f782b30b0e1aac351828305330abc5ee412b84220acc3f78cd302550a0e382871d1cd104ae13e80eb02560acc3f78c5d0bba1bdc1418705047a32a2141c0490b6e3d64152841704db0cec1dc421181d60acc02b87ef0b26165c61b803d209e1cd43aa875d04da31742ee869f0d521bbc37b866114e21f1c00f8055047a0842136c057209e1d743aa85930b2e00f461b80eb05661fbc35586b90d461ac42c68661016a01541088705047a09b438e8ca884230874066814303a60bea095c2b300ae046c08f812104221a8c35885870b1a04ac61b803d0cc2313a108c1211eb2046c159805718ba177437a86f7054a41dc15a8c2908f904ae090811f02360acc02b87ef0b0e163471b8d4f01b600f40958c9505320332075c27d0566015c3f78f2301d60a0c108812104a60c341c685dd0b0e163405a8d4f01b63252186c24f056616dc31582dd1535084612782b30b6e015c3f782110e06245431588a3154619745578ad70c26258c46d8c3684233c8c15980570fde08442ee85870b1a02d46674211849e3c8c15987ef0dde1bd437b86e91dde206c1088bb11eea0c3438280b91d163a7c433897c850703ac791827d0566015c141839b07fe17743778a710ed620341b2833b17390ffe1418f230566015c2c3858d016a0cec6a2439b84fa03ac141880f1e460acc02b812104a60e342ee85870b1a02d46a280db1911)) (q (ReplayFast.packedGroup 6 0x25cc4b78efd1cd62a7445089db0eb607b20ddc7611cda246c211913909e106a64fd876d0cda27fc6d58e971cda12bc1ef418980ae016c12280eb0566174c3f7815d02f6275c4ee865d1fde2a4c135818513f619b44ff8dab0d05061615985b70fde1d8440d8efd0fc6244c48d833316c225f20b9cbdb21f22df2057c11b00ae016c122817313ba267418980ae82e7015c02d82450236480c3f78313015e26fc4e289db152e05cc3d2874d074505ce01987ef015e26ec4e28fb3152e45e43d2874d02f6209c0ac8c2a8167029c0598207062a00cc00f805700b6091415985d301ea05cc1cb875b2122006c1758fb482e7081c18a803300ae016c122818313ba267452740f582ba215c4f140b3814e007c093805700b6091407582b30b6e1fbc041803d0166093c4a0838f01ea05cc065818504a20a0c8c84185871e1c141018db9184d05ce08d812f0e0a080c3098183027f276c52e40f58106015c12287ef01ea04bc061870503b239a207ac941071e057440d8083056616dc1889121083a098c1ba810f14460ccc87483008167029c02b801f007a020c07582b30ba6175402d87ef02ee16c40eb812f01ea04fc0fe82130192041432a86bd0622195443a80b30d16181c5ca8331172102ce32a8875161233c4015855d0cfe02cc13e413f803e029c041803d03ae04bc09f40f5803e049c0538083007a075c09780eb05661fbc07a813f827e032a0b4c2f9060904fe3c781db05de0ba419440f580b6020c0bb85b110ea00f42e985d503fa032408280f500560c4458640f584260a9c07a4105872e02f4757818281eb194405986bd11ce03d433f8e191d1e115c68240f58eda09f2053c01f024e015c02d8245056616dc3f78eff0e9a029c38280f511c21e844268123231636d207ac0571dfe1d3402d8245020a33cc07a41058e0a0acc2db87ef0246184c52d8a8f21ad03d602d82b3017221d402b8eff048a03ac3f78db501ea1d84450911d0a7e044455f8ab915261a047ec40f59b6a0acc05c870500ae016c12280eb0ba617544fd866d01ea235c0b08eff1032020c3a682b30b6e1fbc082811b01fe04043098a5914b63fbc5478f1b0f4a24940888f33077e0c2c0c441059dfe206402087ef0536032c54683191fde3c6c492811120ee26443c0880c81eb3bfc40c80830e0a1d3402082b30b6e1fbc3d0884d151a046c7f784d501963c6c08880f518a20a1471140f58b62020c475847b0d7a3ae41308f8a814f029c85e80f4814f007c02b8eff0e9a010402d82450fde23843d0813f23162a347d9805b056616dc78a807b020a041c0538fc4827f007c02b8eff0e9a1fbc02d824511c21e84548825b010636d41f88ee1103216c442188a1030903d600f812700ae3bfc02d824501d60acc2db87ef01ea04fc1f8812f127216c44348a8d030a095c32e88e2827f0acc07580f500ae3bfc3a6804100b609142e985d50fde0c4c3d28a8d1f663fbc84887350e7624740158169027e23f44758eb881eb03d40828868827f147c78a802b103205640b1867f027e095c49284ab077e0a7209fc16302b226d47968373082e4822093c6c900ae007c02d82450566174c2ea85b70fde05cc0208eff0e9a049c6da8f1500f6041408381090626195c19c87a5014e42fa093c05702e63bfc3a680410566007c2ea871d01d6049c4c5898500b609142e987ef03521d84450813f010604bc10e893901962a341858fb30cf2004459e8afb04160c1a09fc7610b6a2d3c09f41a980ae05cc77f88190e9a0104159801f0baa1c74075812712f2016c12285d30fde06142da853d0eaa20341af8359062633ec3d28cb916162a443ec818c830b007c0f083f082e70acc00f85d50e3a049c0b9818513f606ec6d5801f025e020c127876d13f603ac0938981130a25e402d8e970352095c0878359101a0be443c41bb803e049c0c2824f13f619b43b681730566175438e80eb130226144bc80570ba616dc3f785b5006606ec12b8dab0eb6208474b853d10b60f5c1df801b0032010c1c583b51dce038c39686bd227249920ddc3c5229a06a63ad88211d2e0fbc42d418582e60acc2ea871d01d6262c4c0898512f21bf402b805b048a174c3b0881b041e1d6c0c285b50a7a00640dd891b035238ec3448e748377015c12282b30b6e1fbc12b9139021e3ccc08d83bf0c2625f48928a5c830b1d6c40d876102ba0acc2e985d500b616dc3f78083007a04bc32a828304ae043c19983590fc6203454e8775224a247480b867f04420614065885b08e606ec277428382ba448c159420f90361d840ae82b30b6e1fbc3a688a1072a066c5558ab10cba3fbc54987e306ea0bf43d2417381d626044c2897900ae016c12282b30ba63844107828305622bf4041803d005605cc33042b1914239d46d5891b1cca19a4685428381d625e44c289811316083c15985d50e3a015c02d82450eb6209c4d1865507460e74141802d007a00e429d8315040e076c12882b105d7105c7db42b1a32a246c64c8e0d094637ca141c8270eb6384415985d30baa016c02b853d15fa020c4a08a1d005619fc1be89930e7a2352107ce1100ae016c15985d313f61db4127866d2072224c77c86610eb6268c1bd820f0a7a00ac57e8082841f00e40ed4127803e03ac15985d30baa016c0d28ce10d962bf409389fb0eda093c336820f03c1) (ReplayFast.packedGroup 6 0x1b2438e80b305721fbc2e981a515fa020c01e812f0056043c32982a3049a19fc35e89ff11060f8c4c7817511ce23ac8c5893880af02d4056801f05be0b9440680a70d9202cc15980590ee2018453886ef05c20ae417180570fde0b1c06185d3034a041c086834115fa00f401586530cfe031c0628c7e818f031406386bd13fe20a44498de1131212bc6df40c783ee05c420f8db6818b0f140ed8db481871c742ee86b10b0e16341c68298816b029c37e80b300b20acc2db87ef049e1d8405a83330fc62a8c54d8aaf0c26030c1a582dc81870acc0538059049e02d400f82df05ca203415c85d3034a0d0457e894105063aea05ac0a700b2007c3b8806114e20b7c172880d05720acc16681c107ce091c2e981a515fa436a053c7ef0566007c16f82e5101a0164030877114e202cc05382e305721bbc05a80c30ba60b84368853b0b6a020c01581b103b6061a061c6ef1cd21a2c3038e6f17ba19340808bbd059902d62ee85870b1a39a43038bdd02a20a3c59740ad8566016400f877100c229c437780eb0bba04ac10840a781660acc02c801f0ee2018453886ef05be0b9440680570fde38dc0539087015902ce1598059003e1dc40308a710dde015c05a89f90489029e159801f05be0b9440680570fde38dc2c38d75003e0b7c172880d00ae1fbc71b82b300b21dc40308a710dde161c2ee82e105c6029c6da81db1281029e1598059003e1dc40308a710dde0b7c172880d00ae1fbc71b85870bba020c17082e30b6e029c37e8ce10c1a04bc52c8a5b0cba3fbc547829b03b6093c12882831eb20612053c2b300b2007c3b8806114e21bbc16f82e5101a015c3f78e370b0e177404182e105720b8c72785b1007a1c14015812f0ca6029c33f81db1dfe3ae414d891f2316147c4759076814f016400f806101060ae401e802b0ee206c45384059803e0b7c172880d05720acc02b87ef0bb615bc0618059048a38dc2c385d70d3e1aa437785b51c961994333876f07da3aec330844c803f0acc2db80570fde007c3b185db0ade029c08d80fb048a184452c8a5b20ca440c2a68001001202cc884812e8167007c3b182b30b6e15bc053811b0fde015c2ed80fb048a184452c90651de21994331865d210a3b640cc80ff01861c1406285d70dd2393c6468365097e20343c0888c814f007c061856f0566015c05380b30e0a03142eb86f70dd232345e9827f1c05031638282b300ae1fbc35586a30b0e1c7471a8e4f0b2e0cd2061c56f0566357405640b38ade0acc3b180b301861bf4374871712f2175c3588587018e15bc15985db0ec616dc02b87ef186e3d1c306804d14b209448328f790189030e059856f0566176c3b185b700ae030c2eb86b10b0e022c0648c371c6a04147788e3316f619f454e8f5504a2425476c41058cca1a1c4548e3881931ac4351856f0ec6031e0638c0519ad031e3a687ef14962a3c19a859721ad030e2b782b300ae1a7c35486ef0dea1bdc06180c519ae199c7248e330c022f42062c56f00ae30dc6fe8e3b191238cc25786650cce22a444640c385661bdc15a81fd0dea1bbc355869f0ade176c02b87ef0b6a031c36c80c90442041406189911152215433280c481871bbc354884f10b23b1406180c59b2a38042278cf081871bd437786650cce225460581af23c502ce2b782b300ae1fbc5ea80b31c9e180471b85870bae1a7c35686ef0dea1bdc2da8e4b20d241dc15a86651152243c11040b38ade0acc2ed80570fde1ba438b85d70d62161c71b8597186e19841f840a7803e15bc15980570fde029c37485d70d46161c38e871b0a3e260c4c58e551d8e38da053c01f0ade029c0568f590a3e1e9c00f40ad80ae1fbc40787031c9d029e2b782b30bb6015c3f78705168a393c5e98363101a048c17c82f70315007e00f8127014e02cc05680c30566043401e80c502120acc08680ff0106015c3f7822104a2032c19c831902d220346a48ba50c0e3592084c03d0106016c3828339162e075c0d6802a818b095c0eb82628187029c02b801f024e02b404180b300b6091407582b30baa16dc3f7810902360404096812f0e0a184c0bb8a5914ba296c06180c50cba3fbc4ed8a8f04d605cc24d84970716060c0c4833924ca10942118a33030a06a633689fa831331a413d8d3a82e714640ef4109814e015c00f8127015a020c059805b048a03ac15985b70fde043c08481110a3a0d0a084c05b010602bc0bb810f066600f40eb824f12821d840ae87e3153a2a6c4ed8f75151e09ac08481fd019205ec0c18003071640b424941098666032c1858a79210244dc24a40af84421242056c0b3014e049c00f80af01d6015c02d8245006607f4100851f056616dc3f7807f02120c4c19c8257056a046c09c80ad137627147d98a97060e09ac3d284170e9a125424b83b1065502be05380330166007c093805700b6091407580af02e61c1428f81a9031205ec0ae815b03760ccc50b921483770acc2db81088313015c12282b30b6e27744ce8189021e0ccc084418980f606220d4c01f024e029c05981730e0a00cc02b805b048a08ec128887502b605ec4eb89dd214e26740d1800903130c4c058417380ae016c12282b30ba605cc6ba8c3a82e702bc15985d300ae016c1228173024603ac28f80330b6e1fbc11282150b6a39a47038297192606240d481bb1226))) (q (q (ReplayFast.packedGroup 6 0x387a05ac0b5118a387c49982810df2320a07dc8df1c4e231436d890c818f032c6738c3121b203ec5d580c70892379a07dc6f90dd61bd464182b50482415a065c4fd09f602cc064c0c70df21bac15a40c7975624cc46284968137246404787ed0136031c1ab835506a60d647398bff1a2638a404f80b301a1031e04d8919011e007c3f680c90196031c06880b301ee0cf46b683631a85032e48c808f0fda0d7c19c8d6c818f031c04787ed003e246406483391986027c5d440c9827a0d9419e8d6c818f026c48c83391aa101a6034809f1795031622a8850816713f427d822081370ce448c808f003e1fb404d8d6d06c618cc6a18d6912be25646b78d7105e60bbc873409b9232023c00f87ed06ae0d541ac8bff1c5213f404d8bb90c363a1c14f80dd1961026e48c8355011e1fb41ac8e2909f613f41a98d1306ae0bc43df809b06260d2c04182211686032c222803a8137246404787ed06b20d547148e9f12b23aac3df85930b6e1f9454d8a8f19a22142047c2f305be246419c808f0fe6026c05980c50d5a1abc063835706aa0d641a58bff126a2dbc27e82591962129c2518de11bf610ec1bf80c90dd2041c0858e9f0056181c2998e5681931fcc19c8919189616e48528ccd177642a2063c9190672023c04d80b3018a1fcc17982ef05be35b421a87b9126a35c44ac89531ad235bc37486ed117e0322059c09b01f6023c3f9833912320bcc16f80c7198635b46a8843506ca049c49a80b31751031e04d80fb011e1fcc48c82df06ae0d541ac8bff126a39cc68984fd09f6027c37240c585e61fcc07f8c4b210e161c063850f018a181c08440ff81fe421c06385f502133a7c1ac8d6881ff03fc1ab835917fe17ac73940ff9ada35441b285eb175103166a583591cad026e07d809b018a092449988c520421f2207dc2f305e20bbc16f8ced06b60d4c09340c5813624bc04787f306721be437586f5019203141ab83530696429491185b91af234045f2809f1cb5032604787f30672246407d409b925e023c3f983391232026c37c86f5019203ee1ac8365022a070c17f82430ada20e412740c981361bd437c808f16d624bc3f98339018a0d541a590a50b723274709895d094e21fc6e540c58fe635946358d570e121ecc2df81388137023c5b58bab049224cc462809b018a0d4c08440c5811e1fcc19c8d2d1aca35ac20d870912b2146c69e409b9266231446586b70492023c5b5892f06720bcc21a83590f6e190c04d87490eda21ec2eb85b91ab2257c6aa409b9a7635043a4895110f634fa047c803011e026c18d80c50dd624cc05a86a50a0a1c7c5dc834b01fd03162d2809b0636200c19c891905e60bbc4ef80c51066229408d8d151cea03ec059c09f09fa1b9204dc08f1006246427d841b01360d5c1aa835306962ee428280b3061e034405a8ded018723244a740b58dd62d42059c069016a336204dc41b011e0ce448c812706b60d84293870f055647a41878cb51756330a047c803067224640a1835506b60d8404780c71ad2330c6b689551ae2026c20d830f025634ca04dc3550a36121c1438c20811f050c1b0835b06aa200c19c80b30a36026c04787071979026e5d580c30df21bd408a811d04822e02047c1430166146c497836106aa200c19c810d083e40e43838ba3019216a42d6809b183e12044168c2b011e4022086cd2b1a5a2e644aa82871a62121c60d40b382860d841ad835510060ce420d80b3021a32d4696830f12aa16b40688d310c8e192c36d88c5121600c2059c339197a0c3c05941439232050c0b484fb083638940868de482d3050c2d280c98636200c19c89190a0a032447889330df21bd4323813d06ae052c1208c688287200c19c816902862eac37c86f50b4a191c09e83570296090427e8c5e8287050c19c89190b4a032618d88030192277a061c5ad018505a60a18803067224640b481751c5225540b98e2e82eb246419c880312c225647558173819224020b4c1430636200c0b486f502e613f40a5817482e7200c0a1831b02d21bd419c81731a7a0d5c0bac5a50c8d05ce4018143063605a437c86f502ea24bc19c82f305de256c4aa81731202061420f88331bd1061681c8389185621fc1f2848d1a7e32141ab823f056905d619c8021004a05d407f8c5f048204620bac02500420d5c1a5843e82e7321c7158deb096221fc6e04169849203aa0a1c803123213ec20d812706ae0d4c1a581431bda379c66c8955061e37ac2d68ee5118a1744499414389f624648af8bab1c5201a44aa830f1c5e04ae2d688c9129e0342093c41b09f60ce448c8d431a5204368af8baa821340843e141058e4a1a7c39140eb8b4a03aa07fc14b0a360d9a07dce2d06aa35ba075d0210f89032617982ef114a20cc7548ea31ade25841aa8e2c818f031c1ab835506b226cc5e540c79ad22ea41b283611ada25846a140c585e60bbc41988a518060d5c6b740c38a0a11f406840b5919e446a059c4fb0166149c69d8367066e04c2059c41b01661fcc19c8d648167050c17782e70b5a192c06885050c8e00c410e8223072e242c1de88c91b0d02b62dd8c00814f012465240599aa60e2202bc83d1495007e159801f00b201843b88a710dde02d402b82cd014e1774123863f07d1029e00f805900c21dc402b82cd016a0acc53886ef015a0b7c172880d014e) (ReplayFast.packedGroup 6 0x61420b841f083608e40cc809b034a035c02483cb0f5645aa06bc241122e023c0b6838907a20f841a4852b1a86035c62f41a58b5a05143724199922e1d0c39c88270f8a1f2444f87eb11ae470c0c4c27312c9061619b8127019e245c06485ad030a0efc1e583c7125e062411c81990e861ce43e287eb1f4a1a848e1419982da0e2449f846f0696350a0c5c3c70796209c9234189819e24bc0c283c707960efc19b8127122e023c0c48827127e0e7429283471a8506260678127066e06141df83cb078e1d840b6908d122e28e455f84c5242208ec33181c50cca3c8a0c2c127019e245c19b84c1029b423451c4127819213f40a2814c819f03240678337024e046c0a284fd0482061420f814b123202045934185830a033c0a580c9024e051412084fd02360cdc047808101ca27247ba83470482317c11881878a9203ea0c2c0c9024e051404787bc8297012c024824e824f033c06485ad011e052c12086e5024e10442924175a07224fa093c175019216b4067814b0482049c3724175819e023c1a3414b8192033c19e814a82e72744077414b8b5a40843ac8573010237342b6804b028742b407740cf819216b4764808312320ce40a680f7061608e476680cf1eea050c51a823b0295033e0b9823b0192173c3b185b7067224640418ec90b5a3b7454e8a9b154a2dec7ba8a3b02ea106c7668c1d06120c2c1df8009019e154400b801b0cc6426a0bac23b0106032476485ad011e46bc11c86e5019e005c01b810f06860b840ef41738192173c3b185b71d92053419c8919010616b476e82670295053606485ad09fa13ec372414b898a107c20d90390472305400d80ce8287020c0648ec9011e20dc91881148257106c8c0410d80860e7c162410b8eae208483c40cb9e42079a064c0c9021616dc381808f12321fcc2dc810d0256050c3b689fb214a032c49986a50e36052c45281728197032408585b90fe6023c2db810d0256050c852870309ca032a0a1c919114624bc754412b8192042c2dc85b700e6023433189fb082a2fc2085c143029a24640858703019224bc0c2812b02ea3a8a0c2c08f052a050c49787f31232042c38180c901963a1c0bac6c90baa1c6a0a1c0c90216050a0a6c10b0192228c0a1d0a509ca032408590a502861db448c8703011e007c19c817310220b941a18d69162e05320b9c7f3003e2d9c065814d84923c320a1c9190216050c06490a513f61db44528703011e13940a5887d052a032a0a5c7f3003e023c5b48ea31d36221412488110ef61d220a1c8a502161c0c064877d0256175449784e51d4504ae3818e8302963a22085c08f0256050c452856f0e061fcc0858e51052a393a085c7f3114a1c0c0858ca11d35050e381856f0256023c0a187f31022393c0188e80828704ac2b787030192050c3c087850fe6393a0a1c56f0e06050c4518e83006239420a1c7530ade1c0c4108769028601cc5a287490b1605320a1c70300621e0c3f98e80825703240b9858300e604ac2c087850ef2050c451882109ca1bac3738890825703242c1812a82e705cc085858300e5042e3c2810a82e722942c1814380e604ac2c087830fe63a12095c07900e5042e41982f50b01032600f810b0192023c65081c28217176c064808f10220b94095810b0b0e42d40a1824f0486023c48c833d06460d246384143922e0324047814282d3289423083b68217023c0648ca10215052e375871b0d4a24c2085c08f0192042c48b81438256204419e82c105ca1e041a488a31add04ae064808f0219042e04780c9021a042c29e801700820b4456941178d1e045c0d1410b811e032408590210b2e204c01e85750ef614f2085c08f0192042c086c01f19420a32085c0c9011e007c4088919067a0b943a8876b0692354458986f5125e0924568874881930324381810a8193139437586e9019101be810806e82171fcc085406f82a201bc03b853c8217023c19e83471ac9042681c90fe81ff0f140b08819037a132207dd03907ca05b41c440cb92321fcc74f40c992321fcc2df8e86818f205c77f40c58b5608b406840b58ae601ca04dd00905aa30aa047c08f0fda026c05a835d06be0d4c06384fb018a0c645d5893306721fec69688cd118a1d7c20f8be1156d031e05a835306b60d7c04787ed067234f205ac09b011e007c3f680b5018e032437c86f501960cf409e81148197032c1b083630f6631aa065cd3d18be34dc1b2811501ba2e6a064c0c7016a026c497808f0fda2eac49986bb118a0ce407d80c90196236c07f836309262f3c69440ff9a5a107c0df826f047e31aa065c0cb1a8103ee04787ed024e237c065c3631ad5032628d8497196e0c4c11040c7816a026c047801f09ee13f40a580cb018a2eac49988cd118a0ce418987fb196a03fc66040c589fa13dc49786ad0df21bac37a82b5022a0cf4063895f12b2032463780c518d9032619e84a70486197c127887f0b8a347a063c115174631a406e8d54816b026c1ab8355018e13f427d80c9018e13ec27e808f01360d5c1aa8359016a07f485e803301f62eac49988cd118a1fb418987fb19b6344407fc75f083e236c55b40fb86b20d5c00f86eb0dea489c32340c7811e026c1ab835506b202d43f6831319cd02d63f680cb178e031c07d8221016a389c46d80ff1756379c5e7849281ff1be43758c830502)) (q (ReplayFast.packedGroup 6 0xce41338a111f6624f47ba89db13422a9451a804f008e3b743f085b70b8617043f587f50fe201cc4ef857d0afe0c2c67683ed03fe13044ab89610462446c6ed41ff816600cc40e881f0e520f041b682bf1352480c10481ff0d3909be06485a5016624642ac426b8b8a01ca133c33d04b3171444c424d8e5a1fec05941738d7605ca123c3c523fe25a20f0c0b3048e02cc187841915ba13ec0f08efe84930c9c00241e1861e0784123c9ed145509166d38c2b1472105c874830884630ce448c80c91bc6349c4ab89590696378431c8ddc844f208445683ac83eb08140e341e1840e19220b9c173049e07d40f086b70d661a943568763123202cc064807f0672078c18785a523f61fac47641e183ea05cc12787630eb6078c0f0421393b605fa0f0c919016603242d281e083ef023c20541f582e6093c3b189190166032419c81e30b4a40840f08ee908360c3c7d98f75145628d478e8add1b160e2c0ba41e18f1207d20b9c1730e5e078412180b300fa052c06481f7123215cc19e82230b6e26b41098012844701f407789c90dba2c545528f4b1a1d05ce0f08243016601f40a580c903ee15cc48c833d044616dc0b94223935a004c146815b1faa3fa40d142138066056c4ea8b38841742ac7cc41f783c2090c3568275011e0cdc35b86ad0bc20d1c5ec41e1816603240f085b70b9e2464296804d0ec607dc3f586b70d661a9435682111936284c86741f7819207842e781e3105207840fb820b0f1214d406485a484233ba4107c6a11db9082e06485cf1232078c46288c90d6e1acc35286ad0166032404785a51a1e23b489488f10066081c11b801b09f6309461a8389080a14920fbc0c903c2173c3b1804d0b6e02cc2b6854d14963e1c0fb41e180e615b405980c90ae61d8c6028a4b16f607dc4ec918903c107de3b18919016603240f187890b4a40840fac8f10ab1078e39080b283c302cc50881d980fe117c7e241178cce045a0e1c38508e60e220e0c03d0b4e40e4764808300e635e4066857f0afa214c1f941bd9126089c80341898b6e030a095c3e502e9033e0a58f9913923dd459a8a57082e40e404d40c386220282059c0b3018603240de40c3838204ac0618189067a3f5454e8b7b202a033c0a580b30192023c0ec824f0386090c0ad81a1034621d44d6806100aa36bc2bc8cc483b3301c2b68522838705740a5824f04860f140d041c181663bfa0c4c0b31dfe06247aa8083019206ee2d3817683130624064812b0166030c0de80730ada070454e81ba83832dec60241bd8062148a0c4c08301923b2409580c3019e023c12785cf1dae27ec66691b706660d0c331823b0af63f541708a9d1536076c80a8f751b6a117c1e28f0a8257030c3f68919019e03240478763049e04ac76480830b9e3b5c85291b7093a0d0c2bc857b05c2202c0ed8db5078a107c6f08bab1b6d04ae0678763049e030c3f680c9011e04ac2db81bd00c20d240e0880b0af226b40c441c184860cf448c8c6b1ada1be485c82748313023c3b181bd00c20d24010812b0b6e033c1278243067a052c05980c301920704009815b034606244f441c18fda15e42ad880b1abd06f66fa812b819e1d8c1278243067a052c06187ed12321f945518fa91f3102ce061812b01660c2c8bf8339194d02ce09580c3016606ee19c8fd48167030c46d87ed12322a6c32e8a8f15ae33442c980b3114a2592095c72d0186460c0958ab1061606c6549917e8257030c46d87ed123245dc45291830b26282c0598ad912c9040e48c8fd5091e0cf457040b3819213f405990f6819f030c06480cf01661fb4081803d0672470c35080d682071d8406780c30942127c0938a9d148e18ec1c38761019e127c06184a1024e2a74523863b15363dd45bd8417019213f40a284fb011e107c41383a318560e0c012816d093a040c5908ed681af2cd4180830b2131033e06180cf01ae0cf409540d7819e245c06188a30362209c19e87ed01ae049c121865d02da2b5c7e1924e8363228c06780c310360f1c48b833d0ec207d409341ad904e0e741e8893e831343a475240d7922e0cf40938aa51476131c60a83cb02d9033e067841f0192030c06b889f102e236c3a680b50a5a1d9c1e6412b91b6227c48b87ed0312049a05ac5cf0169035e06784170106032476489171a6a04ac1e580d70b9e333476b823b0666131c83e8d1c8257209c20b816d1856106c1d140d781860f2c590804d0cd6056c5298b7b201a2a740d584b3024d033e04180c91d92245c06180d7147229ec0678333024f1d847ea40cf947229ec51b8b7b1dae1d9c06740d78672245c26083cb03c5033e5908f55022616dc24740c3819216b40678917024e035c7648083035a04ac1858d790186005c01d83c7191e05745d884c3146a08ec84a84c0825706c40d680d7010603247648127019e245c19c8ecd127a3dd45528a35217616dc26084c50796482c76940c38192035c76485ad1af2006c0678127033203440d881ad122e023c497833902561fac28280c307121274699412b8672033c3b0801b002e06c40d680d7010603247648127122e023c8e1812b153a2a6c552823b16f63dd451d8837021e0c2460e85b70b9e127400483cb207a15420d8c0c90b5a035c0d7cec9030906b606480d71d9216b420d8185847203da06bc127019e245c06485ad066e) (ReplayFast.packedGroup 6 0x140348d35113e05cc3be8e2c80d300140fb8249011e011c04d80c10256245c05980c908f224bc1228629179601a408e826e8493023c023809b018204ac48b80b3019209240b98c35048a2f2c08e809d04df2ee47064249811e011c04d80c10256245c00280c90c5224bc122c7071c49023e04d8005011e072c29581c683ef026c002808f134e026c00281c702e6011c04d80c10256245c0598205186a228c3838e2d1c4a1df4367882722a105ce023809b018224bc09540c1800a011c05982d5061e011c002808f0166026c16a83a503ee13ec124409b848a0a0c1438919013613ec1228005008e03240478173215e149413783a911ba0a5449986f10df21a7c4858c87051e0304580429591ba35ec717428f813623740478047000a42bc292817309f61a7c4858e2f10fe2294715426f808e40e41228005201236cc615841704de026c1418763123202cc2db8210813709141418047000a402405982d51b660a3c81c809b082e24643b181d904de24f42db8d72851f0914141828796423cd455f8d1c848b090c059807d050601340238005067a171407782451fae2722141c0050166032402085732252004c48c87ed0b6e173c03e804904860cf481880ee84df02cc00281d91eea28d419c8919008e032404791690992307409d823b218a127408a424584860124059807d067a03f62b180ee81d72a9485d40058166032400280eb09f603f42db82450b9e246419e807d0092090c20d8fdc848b03f42db80b301d624643b18210846f118c234838b11ae216a10fc7ad14290826103815b006641b40bd40eb841200140ad80b30066032404780eb02e6246419c849d01fa16dc57c8b1d043e173c0268236843f01241218f99163e272207ec0b300fe001407e80c9048a31e410f82239496088c03942458ae60a32075c209000a03f402380eb104e03e420483f705ca22fa104c20901fa011c41380f907460e141c184170036008444e80fd016601fc00280c910ea0ce489483090ada400a104c0b300fe00140ad8033041214b40268c791496087c11180730b6e246411bc7630fb9088e2b687631809087e00280b300fe31e44e4824317f9082602380eb207202cc00280fd019215cc0cc81e304860cdc8948919051a03641a5801b0b9a088c1c489eb15fd078e2e791b683331db4022814b16d903ae00280fd016603240758abf14f648342b980d9217503ae1e589171dd5001607e800503c6032407587fd04121fac3b0889f102e245c023816d016601fc19c91c323f62a7454d830b148e3dd44358309082e127c1c485a503310826497889f122e011c04783d111720ce424e8d6e81d7078c4978005113e245c04780eb0672127412240eb81d6078c3b0821f008e05b407e80c904121d0c39c826e8413070c10440eb83c624bc10f8005113e205c48b804702da03f4064808f046e03ac3a18339050612741c2847707110a0e44f82458efa35ba11bc761122e011c059830b08f6122c03f83391b760c0c1df8d831421087e00281e3016613ec46e8397040e08dc122821f1b1d091604785250a52073a10fc4fb122e087c6c842378166081c00288dd09f6078c44f891703ee08dc7158e2d043f231410f4237881e0ef417688b8843f13ec48b890b0d3e1b6c4988c3483c70014023816d1c2240e407d83e5049e24fc822841701fa02cc06489190ec6078c239847700fe0ce4184893d154a1f843f582098b4a14120f1c417016613ec46e820708ce087c5154005808e06b407e882702da02cc047807f03c62a9400283a3120206fc49f891704120f8414083370692091449789171ae2255c8e14005808e06b4413816d0166023c27d82070a4a0c3c0028327074e24fc61583e522be245c6b38c35105a08dc352843683c702cc49e8ee9008e209c0b683a31856105c0f1428180e616dc85d4209904e2fc407c41e3816601fc7c141e1862a05b41038a9e81fb02cc01980c90fda01fc18987fb03c603f419c875f0e5e093c181815b14222684022814b0ae62db2081c7631c89013e1008182808f013c1048046809f011c02780c903c2343c009820f0b6e1fb4023874d1232040c3f2872f067a0a02107c2831539078648c8047019215b42b98763114a078419c8a11127a083c5348aa50fc2255434b4285883e1b7a141c25b2305011e023804f048e078213fc72f0fc1049e2b68c070ae50056296804b0029011e13f833d01660f6449e8aa5024e011a140c04f019216dc2e789190fda1d8c3bf427f8192011c13f807303c615ca13fc0c903c6173a126c61f0c6201ca093cfd5024e1d8c1274047808e288c87481e0808f3bfc0ae80b30066013c03f841f06ee0dd416783c307820e4c127852d123209341ec83391b5a284449e89a1154a011c3f087f50fe228143a7427d8ada16dc009427b84aa1bea13ad155108d09ce127866319f2153a135c15d13c509363b08763049e0f64123d1111e3508c67d983d8841f229448c804f01660f645088fb3224a2b5c78d81c709fa1c1c4b34209809e02cc0ae8395083e45041ec41ffa2920f62027c04f0ada093439680b3067224641ec893d154a1fa42db826b01b1013e126872d01660324027857312320f6406c820e83c30f64059404f90362064126875703c2240411381730e621cb405980c90b4a3bfc019815d00fe107c123891908be))))) (q (q (q (ReplayFast.packedGroup 6 0x19747d9899d1dba470c7c183030bee17a420b830b015607f424b424992361d8403f803320222994535865d133a3b748e185e91ba50916685866302da48dc40b83dd008e3a440638245113e1c0c3488a6514ce108450588470e4e454a122cd0b0cc605b413183dd246e011c7488423018e044490a84ef0666244c3b0909d20963a3455f85ed0c0a0d32063c04702da384406385b700e615b412283dd084648dc7488d0b04c60e0403c86630732412c0ef8913122a147c2774245818e16dc039856d008e05b40028245049225042b980330ece0a5414b818302f60e2c005854f14963dd48bc828305a6209a14bc9d7135e3ecc53791790d260eac141429583fa080428f813b23e10a3e38c82b4851700cc0bd868f03fa080437e851f0276368a141cc2b07461d348c6424980e619942b94245800a031c2db80731e023c4c0fbc16d0afa15fc2d285050a6a0c6c190874304ee070a0fac89d114206e641380f8836b3c0411c919a818f011c0b68761018e0f7421192371d22342c13186630212044490a84ef0666244c3f48ff32139042645088170ec2454c48a8abf15723a3453d8a0b0fbe03264aa8844818f1d840b6891b067242ec54e8a9b16f6291c7ba80b50cca42742a88827074600247e04047808e032408482d50256031c0da86650b9d06d608482d5025645b406485b721762a6c7ba8549019216dc084916d05aa04ac85d8a9d148e06d41df8761123634d440b88a110d5031e0da83bf02120b54095916d01921d8448d85b7048a291c0638872836b042416a812b22da03242db816d1c2236ec20b833921762a6c7ba8b35061201fc75d410982120f740fa81b50192011c0fb81b90b9e33e412489b11e523f120dcc1f5019216dc0dc41f7821207d406485b70cc6342c0dcc1c706760c3c03e811d040a31941644109821207d40da80c9008e343c2b6805f1f12301a084c1b5204204240648047036a07dc0dc86251a1d042606480470b9e1d8c0fa81b50b6e1cf477482111422244c48d8b7b0212198c67c89b083ef032402385cf0ec607d42db9039123608420dcc047036a0a0c35a85a5008e06d406485cf19f207dc0028f130b6e1f04479828b03720f92145c16d086e0e22141c1f7008e03242e885cb1eaa06d40028f1303ea0a0c3e287c111f21af4044825d021e0d4c24e893f074a0c9a141c047036a16920fbc047036a0014789878911d2481a0fac1b5008e032468789410ada017c0b9830b1fd62aea0dac1f51dfe25043a688e1036a093c0fb8dd1095906d60fa894100963bfc06485b7036a0a0a143c0d12366192a141c3e5032205d20dcc665037107d606481f5008e173c1278eff11c20a0a0fbceff102e07da141c8170e9a40ac508825b03ef228442041f58a5a07d43b38eff062a38443a688e1102e20ac53f841708362aac80c838083eb0c540b6903907ca15948778fb311c228ac0fa82c2836b205c3b388a10cca244438041879f66145a064c1f7036a03241f281870ece14b41e883e107ba0efc00980470afa15fc3328eff04de463c67641f7836a03241f281870ece14b41ee83bf008e19940fb8eff04df3dec7df8ab883ef199403f8767000a3c4c0fb8f7b157e43a42d285051dd23c020fbc827075234d420b90ca836b03241ee83e51236061c009856d008e099c7aa81b4829b0cdc20d814d1da9061e0c380128193004c0648187808e15ca064c0c9002643bc2b68c070ec6292c79a8f7514162afc0c38665102e2284215916d02e63e942259058819343bc009856d008e05b40e3894100fe1d8c064826f207203ec0ba90c51f8a105c1c5830f040a284450a8fb316f629a44e18a2b0a9e2d8c0fb82c284df2504064876300fe14b4877804702da0924002918f23420b548c3830b1e2616947808504849343bc45080c900fe45b418790010ec641947d9842122323bc20fbc4630002235c47084f9015248a4492828b037903260e386630cca342c07d8175218a3f1420b838b09f20c3c102832e808f05b4064804703ee07240094047808e1d8c2dc856f07ba0f943328ef116f6091654e90ba83ef011c064804103ee198c3328a8283ef011c2b787630b723bc48328a6505ae071a0e5cea7038d07267aa81c70a6202cc37686e7038906e61df83e50ece456477840c9819204840e34173980e3ca459940c9808e176c00981c70c4606e2060c121037102ce8588530808f011c0098f23003e02cc41381ad21de0ea43ab83dd000a23cc42d81c90ee502ce0238013049e3844450808f01663aec19d85bf1ab2071c41d812106ae2f9a059c24f008e004c04788a1013602cc0e381230a62030448d8c030dd624dc352871c8183011c00985310246093c04788a122da342c102867520ea2dfa059ce111e4605b4020802b008e004c12788a1011e026c0458089003e01dc07980b312360ce46b780c102ae071a060c1390a621bac65640b3808e004c03b824f011e22840b6916d141e342c0e386750cde14c40ab82050d7a041467090750d9a20042658c3e8137047c2df833b17ce356403b89e6811f1e140e588bc808f093c3b0808f0b6e3c8c0b68e11008200ac2c686570cb6011c42e85d5141e20bc48d82112181023e7918e111d763324043804798ba02e40e34005800a026c8e5809b000a011c0e340698ed63cba023c08f008e026c060812b122e) (q (ReplayFast.packedGroup 6 0x46543a18831025216948108b330616198436987c882531d9c0258128826717143b3804b1f4a04a65088b7b0cca154207dc04b01ba014c1ee816d01f6105c3b185c51f4a09b419d8a11142a24f45bd8fa9154a301c2a88bfd0fc615b4331823b0c1244a400b81c481bb00dc2898037008e2aac06e8815104e0e5c4708ace81bb28ac00f8053006e0c4409980dd11c204cc0299195082e3e9449e8aa5006e0c4419d801f07ba05d40e187eb0252244c5db892483871f943f189130ebe1d8474b41bf8e4e1e443f181758b6e17142b981488267014c8ca84171f4a24f4552803706220cec5468a2b008e1fb462a81e10e4e1d2c6e687e2825328ac00f805307ba00dc023816d232a0e1420b838b01ba235c470812910aa263a094c4f71eb2080c23140dd87ba05b41c2838b232a105c01b8047058611940fe8207040613dc0a28253051d035e38c80d58c9600c43234071872e3f7a037c67504f5014e19e8005006e011c20d8fa5069624f47ba8aa5146a014c48d90bb238605342df87eb0e3201c4037891b006e106c002816d0476092c12a84c509ee035c06a8437119241da06bc91b1a660e24417893680e3106c7d2893d154a42ec2df891b029a3dd451a8a1513860d2c040833d077e132426080dd00e22e640a28033040e110a038c91b22be03541bc8ba91a3605142278451006602a2037c03708363e9449e8aa500a642ec2e28f23123605343b08a11148e0d2c19e816d038a198c33a909d104e0e2406a8d2718e203745d484a7055a350a029c03708363e9449e8aa5142a3ea45088b7b06960cf400283e5049e052c3b185c5180e2ff41dc85510fc61fa41208609097a1c643428d22806f011c0b68e1100de40e407d83e5049e06fc4a38417208a070c3b1833902661d3401b889d00a62cd42e2834b1422285449e825b1f522a944258bfd0fc61fa411d8797097a315a029c07100de0f940ba839902da011c7aa81c504ca014c1284071806e22740378133003e251c00280fb049e198c03886fd0e3207c434889411c8e2992038c03700de21f4331824f0ec6251c00280fb07ca05d4237847708ea105c83b87eb00e2052c2e2826d041607c408d89ce80e304cc00f806f049e1d8c4a3800501f60f940ba846f08ea40e40b681c3008e250414a831320f604a42548c0e806f04cc00f806f037e251c07d824f0ec600141f2817508de11dc023807101ae244c445822f132e1fac402907b006e3cc4166834b128108be00287131b5507c63b1814b0b8a090410540d78ec600144c8898f0c721c643f5814b0b8a09048e840718266007c0378947000a03ec1f2817508de11dc1cc9039008e225444b891312461dbc3b48037132e1c64029c1df00de251c1f2903900a62a1c0388079150601ca01bc133003e01bc4a380fb0672093c3b1800507ca05d423a839f082e40e40b687eb100e1f8483d822f153600dc7ba80d6826701bc4a3800501f60f940ba8477207205b40e1824f026615bc063413380de093c4a3800501f60f940ba846f08ee11d481c816d0386105c13a8133050607c44a08f2101a2052c08d826c83e301bc4a380fb0672093c023903902da06fc70883e5208a105c0f842838b72171478980730a0a18b44cb413380de251c00280fb07ca05d423b903902da070c12781330b72031a099c06f128e0014457827501f60ce412783e502ea11dc81c816d038604cc54080c684eb01bc4a380fb0672093c00283e502ea11dc81c816d0386011c0df8e11208a105c2db80c70bb625040f8c03300fe0c245088b7b13b63d32063c5a5232d01be03780c703e20a0c13a841714e60cdc508893d1eea2dec5238aa5146a0a5c4138761248e0a7c02586650b8a154214fc0051236331c85484c90b6e1fac120871914c62274436857321e50a5e523881711421d343b0818d0a5a15cc2158cc70b6e43ca13ac28303e201bc063816d244222843a6827501d61d842158abf14f6331c2db85c51de509d645088170e7e1d7c1c48c2b12360efc1c5827510d50a0e00f806e83e301bc063804702da0f7421192371d22179440b88a10e9a211c39f873915562acc075906508421eb400f81f083ef1c1434841f19df6364c027850b04a603b627789130ec24272075c66315dd01be063806f1e0203b42d282831e2607dc29a850522521d0c18580170bca07c481d893d01d503b6023806f1e02031c040829f0bca16fc19e90bb153a2a8c54d89db1f523dd40768b331f46147c14b429f808e01bc06380810e86209c41882a303eb3c0481085350f9216fc3b0833b0fd60c2c75b87e280df07d40638081008e05b400283dd246e3a442f2877d0e8620c414f8703054601bc4828660854716bc330406fa04214d43e4835f047201bc08f84a517e90a7e14f876105310a7e2d288172042235c48288451db62aac14dd0651df50a662d290210a6a1f2419d89150fd63f1a141c73f0bca0014780922884931d6c42d4245811209740fd40c7818e007c4a08245000a031c0238f0100fe09242b680730b6e0ce485d8a9d15462a6c4ed8a011eea3e0c181841706160a0c27b851f0e0a23ba124c94100fe07d412280051e02011c01980c70ec2246c124851f01561a5c14c8edd0be6470a14cc339153a2a6c4ed8f751f060c0c14bc41706160a0e24984970716136a055c33912361d8403f8a6514d6) (ReplayFast.packedGroup 6 0x3fbc3158873122625f2125c75b003600945ae8119049a00c429e42459dfe1fb43ad8763000a216c32c838b0fce275c4d790650cba3ecc53780fb00120914100871f0e0e1a3c3488543091e44e4489893b09ea11d462842458a160c4c1838303082e267a0cac127000a19c433b8663006e3bfc0ae8033032a042c0f689d7226d06563ad8901044e3bfc2d28127000a363433886771156220442a8659032a01cc29e85cb00721af40ef914a832b1964018857f0a6e16740ca41ed8eb6240411385a51b1a098c08583b10cb207b439e85a10f921af4244847302d6100a0f6c6590b4a1d6c7aa8821049e224c48981ed0b6e01cc2ce857d0afe14dc0cacc59032a456a0f6c65d20ca1d8c77887df0fd215b43f583330a7a1e1c1668290824f19c44108663006e22a409380d502da1d6c0f688f31dfe216c0ae8033071609149149137237e08c44eb4245806600dc0ae824f0ec616e42b78ebf1de107b601b801f1dfe07b42b6824b13ae19747d98f6f00e6172c2db875b049e2084454876311ee089c42d865904aa09741228bb9129509164c6899713fe11bc240816b0489097641088a90eb623dc42d83b1044e16dc3f588050c3a1f7c29e891300723a5c3b782fa84ab23dc38c8a630a3e1fac8498990849700cc01b815d03f309ac14a817a83db093c3b181ed13ae092c83280090a9d07b63ad88a90066007c0e18a651f6607e447b829503d9092e41088a9003e1d6c127803713ae41947d989b100e615f42bf81f911ee089c42d83b105f61dbc22f91be83f33dbc01b41c3806600dc0ae8f05051506b675e818081ab051c77f80d51eaa020c0bb41478b4e007c79040d5849e1d8c2e28663029615448328a6514963dd43ad803d006e14f42b680d505ae295c7d2892504a63d6447240d58eb600f429e8031049e1d8c2e28663029615445bd8a9d20ca299452986dd14963dd406a81450e3227d478740d58eb600f429e857f006215b477f868f0dfa03543f5833b0385035645480d51d962fbc28881de824f093c3b186710cee198c093814b0b8a15448328a6502da06b400f8147100e148c2d3856d03e3469406a41ad91e6200418e81879e4214120b6c037049e14b40a587630b8a198c2a88a4b027b01f42b48efe824f2084454824f006e049c3ad816d003e04f440381870ada06b442d838b1dfe14bc0ae803301aa1bf40bf81670d1d06b600f813d006e049c47b8eff0ada201c0ae8033071e081c297818101aa26bc37e8a6f0d1d061e01b824f02da007c09e8f551dfe01cc0ae80330b9606b447b88e711ea0e3c18882070d7a022412e810f0302061c19f41ad9dfe201c3ad82f105de0b9c4548821006e216c1da851d04aa265a0b6c75b05de0b9c454882111e6200477f885b076a0c6c4ef80c70b3e14bc2eb8072824f049c127412b96f62a7476e412785e60bc4029801f0b0240a2029c0831eaa06ec77f403780a600dc4a0404783f2043a01bc037061e01fc09381ad008e081c0f8812b000a0ce479c8ecd142a24f44e18aa5015217ac30190bb07ca070a095c07f0256049c413824a825700dc1878127104e05b41c5838507ba00dc023812b035a081c0f8807f06723ce448d8761042217a48fd4127806e0c3c0238037072e081c0c18047035a00dc10381f113ae27744d78fb3133a29bc03f80b1015217f43008697114240e47668126835b09d403f81ac84eb0c3c01b42518b9e01ca0d6c053035a342c3318047006e081c0f88251072e060c4eb89dd135e3ecc4ce8a6f016202a42c9811b04ca00640938739207214f4136c8a115cd09961318f55021e0ccc1814251835a0f74413893f0716092e0238037040e060c4eb8fb3024d06b6023803704960e2c1cb82510eb606b41738043065a0b120d6c24b0716011c01b8397104e24fc0b68fb5082e06b40958005040e07c402985171f6e285449e859313862a940548281023600c42be857f04ee201c323825583be1c62128c24b0716011c01b8397104e24fc1df816d1f6a105c0958005040e07c478988f31e72432c2c980eb0e7a134a125c047006e081c88f8ecc830f061c4eb4241933a08be05885fd015107c60298047006625020f0d25113b9049e01b9195082e3cea07dc55115ca153a06ec75722c9014e02980fb104e465420b8fa51422276c1ee816d070a0e2c0f080dd00a603ec4139195082e3e945088b7b024e148a06bc7610fc61fa43f5891501ad037602980fb104e465420b8fa5127a2a9450889db16f60cec1ee816d070a0e2c21680dd006e011c70885bf0266093c79187610dae07843f187e90fd6244c479865920523c840f3865510aa00c42828087016e226c476898d15321c42099c7631b8903ee0238133006600dc1cb81e113ba267407d830f176903ee07d824f102e011c01b83971142014c791813303c226bc55a88470e4e211446e88d714de275c21080dd07ba05b41298f59038a198c0e78691213a1bf448990771c9a26420f0c0471eb600da099c0fb049e205c7918047006e0e5c06e805307ba05b4814856d0ae622840948a672022094c7e481c482533dd450588451666112c7d240fb8b8a03ec02580dd00a60f7401b8081067604a42ed81490ada05cc603889906160c3c5258a531226245401e8f211eea1b747d280e917fa105c6be823b0d3504a62e280fb01ba014c0238133082e))) (q (q (ReplayFast.packedGroup 6 0x51c3fc40238046008417342eb9f2615ca174c14b21990b9e1c582bb030e0e12172c01f0bba0a32171c6ff00d90b8619e82df8b8a1fa216ecf1311b10b4601e82d085a700b401982d1828e14f2167c4170565034e679803b01a50b060bf82bf872a0f7c5cb42b782b2058492141938102064a159c08106762c12153c2b700fa0a9c127852d006e052c159815d0066310413542b3849e15bc01b82a70722206467c874d11c20acc42442b7806e0a9c1c888190ada40a43a688e110922aac7d98c76854f093c2b6856f054e198c33b8671056e40842d28edb0d4617840a442b7849e14b401b881902961d342e2876320450ace5bc8aaa854f093c2968037103215b415982a720521d3458d9182854f093c296803710320fac0a5856d00fa0adc15f8013008216dc16082a712261d8c166c20f091d0b0646d88a506261ed215fc81902ba460c0198c90856f15bc29680370ada33e4894815d072a00cc00b801b133207144eb804f04a50ace127856f0a5a00dc1f5814b0ada2494446889d054e364c1598cf91e021694789815d051e1414508830b16650ace6c9807d006e20643a682b302ba0e5401989991f010ace6c98111006e206400980410a7a186c30e90770626235c3da42a78e6a286214ac56f0a5a15b467c85ff20510a2e02d801f16d9062e0028187006e0a540c586690516227477f82a71e6a2afc8b342a780da007c101428b874623dc1454295830e0e8c00288f711520a2e3ad89a2830f08340c3829513f6198c002828b11ee093c1e28161115220843ad8eff10b60e2c20f829f0bb10a560c3820d067a093c12183c50eda107c52b8a111eea405451a887724961322148c01f00d90a2e036801f030e08341458663049e3bfc5798a2508c221dc05a428b830e0834127876d000a2b4c226806118f9083677f8291041a0f141418296841b0a44002806d041a007c029803305160a54900428380da294c528900d00d60a0a148cae31dfe05740c3814b180e15b4036801f0a5a0a441478522852305743b1818702961714603856d067a01b400f852d000a22a44e58a9d0a4600cc03e8e4313aa09544ee826a851f00cc03e89a084fb153c13e8550840702d4590828f00a5061e3b0891b078e206c0c3887315722ec46478efe830f1994036801f016a440477f40e1878e206c153887281bb42f47bf406d800a1d5c47980e114462afc159806d030e037448d8761059e206c1e3816110e60dc41c5885b0e7e03aa06ec0dd0566001447987571042289a0c3c41f00d90376036815d01c2288c805806d0566001447987571042216c1c5841f00da05740708a231a320a42036c2b301c227740028037104e037407c838b0752056c0c382bf077e060c0bf82070406000c19c841b028e40a41848a11142a2dec7d482970eda15cc2ba889700da3f3415b42bf830e00dc00282b301ba0ea41c580e102b627a44ee806b076e05fc4fd8001211d061e01b8005056603741d4815b071603844f489dd0796061c33480368567038455f8005113a22a448d8761056600dc1e5866910d90ace40d850c856319ac55e429f82b611843d681879822069a070c2b1053e29ec79a90bb01b203842df8efa81c30a7c53d82b1217603648e180e1006e19a4413800511e6061c20d80f9011a02d20c3c7eb067243a47c1830100fe0c2c0c342b181c2209c14f90e9000a1d5c3b688a91e2203e43c5878908363ba47d2808300b6429450e40e1853e43a400288f30eae03840b083c5055a2084454841f14ae117c42d805b00120e2c43a8fed06dd0ab63b0881b0cd22b14153cab917623c6a070d0e9000a23cc3ab80e112361d8440d83c7054e0ab4439886b01d6227439f8a26855b107c155c3c7103643a455c8bb106ee003c22f42a7878e206c3b0891b02ba41341e3881b0ec2246c00288f30eae03ac39f82a70716216c44e886b15722ec464742a7878e206c5e28ee6853f29ec79a8297006e038433290bb0ec63cd487485c5053e03ea14bc7630cce01342f885c501f503861278f3521d200dc07082970ade271c14fc00908bd0a5e01b83d900a50a46148800511e61d5c01b815d059e2084454885b07160dd41b783bf006e206c12789d7102a001447987571152216c1c5815d024e225444b89130e8248a42b782671eaa05fc0198083028e079a148c00511e61d5c01b815d0cba3fbc16788211152216c1c5837506de001441088a9077e1cb41278127112a225c489800511e6428c914420d8f5a275c01b820d0507007c1418052851f00141458295006e057401985df1fde402a145c037040e0e3c0ae803302f21eb4141c037142a0f62140c7e90fc6244c8d541c3803e02d4332803710361d840ae856d04f6070c00283c7123647244398ac10f5a41bc145427b8ada16dc018874d03dd070e131801f016a199401b881b0ec2057403f831303c20ccc1818a11148e276c5349153038509de103829484bb00cc08d813b040202a20f0c033022a046c09d820103c205ea0fcc01f016a014c77f80730ba209740fc86550cf5097601b881b0cca16dc13a80330ec214b400f9139020e040403f831304ca284450a89db031a270c3c9826b052a02c20fcc0371036007c05a866500e616dc13a80531dfe00cc0ae82631eaa092c0e283bf04ba275c0fc42758ec218ac7f9915284bb206c3b0865d0842) (ReplayFast.packedGroup 6 0x686017808300a608e401680050b6e05342dc8ec91af2005c91184e902250536029802f01062aa40a0c05b02ed00be0168005005e02f62df8174805f00b400280530472020419d814b122602f43f587f30fe21fd428289df034a235c0a087e90e4e1cb439787630eca093c15b823d01de272c4e4901504b626847ba802f16660af418b8a1b05b6229c0d083fb10850506016800501020cec0a5891315463ea4077823d049e04ae1538898817b014c040833b0296244c3f28aa31f5203bc074811b0dca08f4127897f1071014e01680051226007c3f680530eda03fc0ba80930ae6148c16887370e7602f419d92430fca404c10740bd805a0014029801f01fe15cc291874d062202f207fc0830b9e3b2476b84e9199902f662a8a8d1f662cca029c02d000a014c05e87ed122620e42b687630fc22a745bd801f0a460a5c1534053805a1d8c48987ed017a1f8454d8a8f153a2dec00f8ec901ee0c2c8bf829700a502f600f833b1d9202f4067c30b01ed02f60168005003e244c19d8ec9017a0ccc3f680cf151a45fc29180530062013414b8667022a294c8068a4c819f1d8c832865d0fbe16dc14b91a8817b0cec01687ed003e244c1f891af11be13fc77f88a51c7a02f2051c0c3019d00b601680ff002616dc106803b123e248c49289131dfe051c81482d100ca007c3a687370e76196c32b812b029a093c2e48243042e27fc0a08145043613e40ee907111c21044051414d8a5a1d8c1708a9d16f646b414b80368257019401d90df0b42085a07fc20d005a247c4918925122615b40a38eff0256053420c839101fe1d8c23f82671d760fc415c84f9067210c45988b1106aa0d0a07fc419028e3bfc12785c717620ce451a821101fe090c1f8414d828e15b40a680d304ce020a069ccf30076034c55480cd0616007c0b98ec8829b051c32b8573003e3b3c554412b805a08340a3891f124624944898037215e04ac862865700f207744478ecf07e2034c0a58df90b1d04ae01b812b0ae60a5c5298a3b14963dd40a38339083608447d283f08257007c095805f029904ae01b876302560a5a108c23f23b504ae2dc812a829b106c01b8db50296090c0a682b30b7e1c64844420d924a084c108820d051a0cf40a5807d048615b40a185730b7e08c2146c925005a084c108820d048601f40a5833d002616dc118c0ef1f0e27220a1c5c5028508361088213041a00b448f892504622214447804103b228448928b7b0b8e0a5c804838900b645c421b42318422084c49289fb1f120a5a108c213041a00b44928913006e058c127881908320e44296876304623d540ec81ff042228443a685b70b7244945bd859d06e20dd432d83bf0016195c139890313fd08c6127814b124a0cf40168913051a464a109c213049e1d8c296820d006e206401681631226249402081d903fe24f43a5874d154a3c041188edd1eaa16dc2dc859d0b4a156432d86570e8a29844ff428d8dba2a94118c76305c1084e492802d041a08c410982839032091e12381d88427249401689b5122643141098243036d08c614b8a4b04473dd40ec4213a0120b546bb81d90672105c657420d9dfe00b6492802d04260834111818b004600cc103815b14920a5a011c1871c22062c4108083028e00f40f382970466292c14189d9077e008c0c1422392262494016820d009a08c4111828d0b72056c3b1852d052a271c2b687dd20510a564898925005a088c2dc876302550a362dc8763006640a42b6812b138d088e4898925005a084c106823104460e5c19c841b051a409c7948296851b0a5c52589d91f09088e0ad804d0ec614b40da80330fba2c7c2db822284632494016820d1226248c48f8213003e056c0268763052e199c5258a5316f627648068a9d00d6068c82f83bf078a12e438c813b1c221fa43f085b70fd6191c0a3859b0b4600cc02e82bb1f090836492802d042600dc106839502ba0a34019823120b90a367aa80830517051c0bb4285806e083440c87630a5a1d3454483a10509084e01687630a5a2494489814b02e200dc1068213180e0b8454e8a9b235a1d3414a4213841a20645258bb1050905c614b84cd147900b6127876d124a244c01689fb15a60cf40a5805502e205a481c8213077e111444b421384860cf40ad83b713d2279404889d902fe000c0198df901dd05a60ad8187078a05a483f41718042090c0ad838b1b5e0edc80a8a370992105c6bb8395030d00b648f8923124a198c442888f10fa0a340b8856d00b6093c0ad876d016a007c0369021003a00b401280290e921e2c03d805d0daa23e42d781e70d9200cc109880902fe0e2c1cb851f132e1ec424d421380fe0ce44eb89af1f6629bc774830906060b5c28f8417075d00b61278339005a01ee40c83c5072a2dc4773402d80b6093c0ad8e1107120aec015841700f6020c18480330426284200ec06d049e056c016801b003a00f415d817f067201fc4eb8fb307b2304c1844171851a223c442866d049e056c3b6891f12462494145806d204240a416982cb02fe275c7d98fef02e20b8c66f838885cf49743538daa82e3006c92e82e302e10b2e1c58397072a10a44618384851b223c4428663049e056c492814b04860ba44f489e521d202444ec82eb0596052c19e824f02b61db42b3828d002e007c011817f0306000c01981fd2372)) (q (ReplayFast.packedGroup 6 0xabc6e4809d177d0326017807f027a00b40178027114a061400287f31226032402389fb10fa01d433181a90e0624ac4948195034205f406c8adb0ada155203ac7030246041474d8bf506ca01d40ab41a1805a0014064813d0722244c0178185008e009c4fd8663035206dc38188a5125624a40ca817d15ae2b6c32e825b1f3a0d420cac391217a142c1c588d72296125424d830b21ca2844534868d008215b492e40478fe6047c02341858192009c0c289d7029a009c127802f005a001401982bf1f090616017802900fa052c064802d114a009c127813d02c200140a68033057e3e140afc999135e1cac55a819a827b009c017802d000a244c09e88a502b23f148638acd02263ecc18788dd1d62138426f838b14562b5c235820502fa173c0af417d8fe61c0c4b14159804e27ec331802d114a093c017800500660afc0ad8f85024a26bc2b68a6f2426078a09ec0c9004e093c017802d000a04f43f9815900660afc7c289d71f663fe42b99243003644a20acc02d027a1fcc0648027029b15cc687413d805e01f40168005122604f47e290c702260cec508830f11ba0e2c12d91fb0e4e05f209ec027049e056c0168005057e00bc019814b12263e144eb865d067609fc4c340c9805e00b43f6874d11b60324029412b8cba2664397848e81f7460c8e78f8481930cec92c4053803e00a605a8027805e00b40138029006e206402987ed0e9a236c1898b79151a1e8a029c02d004e014c00280c90b6e229401480fb1eaa098c1f589290b3a04ac02081630cb607140e391d90cae21f43838b6922b504ae0168027000a03242db8149114a15b40148037005e01fc2968033057e057409585470c6d04ae01b815d024b1a4c0b3817e819300a407d8f55005a00141318027006e20641f580530ec614b40178913024a15b40958033057e057409e91290036071433188a502fe275c4d7865d14de2ad43ef80c90d2104f63a681e9091d04ae092856d005a00a401380371032014c3b18913059a343a092c02901f63d54016800504c60fac0138763024a058c45281c50cc6411c7784125805a00143b1891300a6009c01480fb04c63d5407f8a9d0fd20ccc0178037137e0fac03f812513ae41947f78ef1107e198c17e81c504ba2d72092c029006e05740168005004e0afc3f3802e81ff0fac5bd89db0a9a3bc400580010cc60714160816281f700a4013802d000a244c2e2833b025500a6013802f00fe014c01687630a5a229414b8667149641947ba8c7914ca3f1440c8fab0e9a33e43494027805e03ec01381250309009e296802f006e056454d8027029604f2013c15915363dd4013887b10fa1d6c410802f00fe00b4002805312560534371833300520c0c3a4831301fd0566013887b10fa1d6c410802d000a014c3b1892b1226033c0a686e3066600a43f087490fda03fe3c58c5881f7009c43e802d000a00bc48980fb2142284449e89db154a033c371815901fd03ee2968195005d009e296802f004e03ec0cac04d052e292c7ba8b1f0ac903ee0178027005a00143b189132142284449e8b7b13b62a9406781a10cc603ec00580ff806e278c77f40cf8676033a013c02f00fe244c77f8033030a00dc0ae80270676005407f4027805a001401788211dfe00cc0c283eb00a624ac49480270dc6225c0b5873d0b4211b2013c02d000a00bc77f8033030a0fac02980270b4a0654401831b13bd0686016800507d620840298763125624a4489814d0dc6225c199816f02d61cf43f085a10fd61fb48ea4185805e01fc296802d000a013414b82b715d1009e489802f00fe00b400287630fda0c4c8fd83331042014c49589290cc6222c44780270f1a1ac42e5867d1dfe00dc131815d03c1009e3ad80050e92168455b8029004e11b477f842504c2057412284eb090e07ea0a6c2631eaa092c3714113a0720f7c8048384817724043e44093806e00143ab8499040a0c3c20e90a109fe3ecc515823680a700b400280930bb600bc05d812304ae046c49585d70b1a16e43f98763122615bc0298f55021e1c0c199807f0fd247ec5518aaf1901014e02685b90ec6014a05dc02d0b721fcc3b189130e0615bc5768614812700b40028149012632843c182d8812700b400285b90fe624ac38184e51d01014e82489c6805f051c01740478b7e0c92017c02d1226014c023833b0176044c0178093026315cc81440938fe616fc3f2402f808e00b4002802f15363dd40494113819e3fc414b40939f4a105c20e903907be024c1c440ff9546033e3b182de8177011c19d802f122600dc127841d0ec6171405d4047805e00b40028913010603fc3b180471d92044c01b826323523d5420e85b7021e0ccc3f48a9b1eea033c1804113808e00b407f8053009a3b240028083007a40a407b80cd0ada0c2c0fe82970cce292c52990651eea27648068a6502263bfc0188eb3149a04541999080822722943494047805a014c01780ff0ec6244c2dc87f30fbe2a745bd8aa3155e2a6c7ba85b90fe61d8c00280830e0625fc14b86150a9a00dc1318f550236002420e804681ff014c016800501fe016c098811300be40a2089c083022613a482b41318e06016c041812f026204143f9902903ce32845b3402f829a0684017802d00a6244c3b181af0fe61f7c5518aaf030a046c097897f14a906be029802f035d) (ReplayFast.packedGroup 6 0x276c5528373009e1fa41df891304a5054e1c7815283ff18ac1498a9c830300dc1c7824f103605740a9c41d22823fe2016c15d02fd00261558037001206040048285055500260b182ab0ec614b4016803702a6010420f8dad1f5607fc007800901021ccc5258ab91d76478c511827d05da1d1c1bb80c98cc60efc06442ab805a00dc0a98187049e0f1c4508761123621ac55f8ab921d23eac008845e82eb0aec83f402d806e061c3a6802d0302093c45081748303107c0c3883f144643a459a8187083e20fc51287ad14463cd4874839502ba001419c83d9204e0bac041803d1e4206040fd81b4805b00dc0c3841f0e9a1d2c020802d0026343c29e859f0556338c2eb86ad0d5e1ba421d81c70e0a37ba155c0370556061a016c037030e00b4155c24f11420f1c20f872702a6246c43582ab157d00b62b68037030e107c3a682f1005a284459a83d901063c84069402d8a5e15b41788037030e00143a6912516f61c9c52382ed180e107c3a58153005a002c1bb83bf0392010432b865b1eaa3c040b1804524520b743a187450f12032482d802a805b3c042b6804104fa271c331857d0afe031c91482dd06361d0c01680c911620fb444442f1806e061c19c841f072210c40e384f90322360468b8355134d0bb60c383c70cca3dea175c3d908be1d8c2dc9029001215b42a6401580fa00520f5c83f072a07aa171c8a9006e061c44642e1811a011c4544287811a26143d7804683e7004c38c8f591a1e0b842d38d93043a051439b87390eba39c414382b50cae196c0f9858d05421bdc35e42e19a1e3bfc3b081c705c202d4296903516410b866878eff1142004c2db87190ec23d6433482df20120cec8158a11127a291c5528f7b1d821f8c1df896b12261fac7c8907120ed0b7e02481610792403c29f42db803e02d205dc73d205201fc77f80330eae0804091920113ba26740d080a90b260c2c18780ba85b31d9c63c8aac85a70d0419f82fa859b1d84437419590aa22740ad8195059607f4103811109361254162830b082e206c1e48377144643a487242cb82b600cc0bd89af14de1a4c34885f90c0e3daa162c1fd040e108c24a419590aa00cc44e88bf0e06104c3488a6514ce10844ec819503fa081c24a86450845054e40c81868183054c060425384a61612160c1c7002602e432d8eb4857b01f408f815b00660e5c1038f85024a3dac4d785f914de1a42053c11f014d057e0ae815f13ad0aee4dc819a857310f4333904685630a7c51242a9a04215d484f429d9fa218f40a4429982223c042498fbd092d0a564d78ab5108d0a4e4ed826a83bb01241008eb3096e0772133c2671d910a363b383cb0cd601344378abf15823cd42308b2104fa056c438416d915205b4446427f9eaa3c9a138c0810531099e02490b6829f01fc0a7420f841e3bfa0dec027037907260b181c884bb009c14e424ba05627d20dfc01f037d082e025820a80e31d3403840638092018a122c9c10f3908de189882a84671d9c8f04231a3723b2210fca8b19e5086e01c8f068287012c0a142178ece0ac2109c365099508463b38b24841b0cec29041fb840e08ca0f4c01f2389078e3b0915283bb01f48be41d580923c620dbc04921a506be334911c834300cc6e9419d8ec22b120caceb31dfd061608f8a3082f301247ed4175a22a061a0acc0271ff9052e2e38186827b25ac4da412b804e0752082c41d1d6103e681c883481d7009c77a40c9804e401a03ac0271d2d019e013889280a7009c44840478cd203aa022c5cb0b3900be0138894805b009c3e5402982b6081c01991ff1e11009e0168005125224ac01780270eda093c02280750066056c014820700a61d5c023830f071605e44eb8fb31ede2ccc3208067035201563c58c7480a700bc03a8029040e009c127815b006600b44898053029601f4623807d003e00143958bc302ea04ac5464047805e01d40148207004e093c0ad80330b3200bc014830f00fe00b4002804510423dbc18383df082e0e0a014c027049e01d40ad8045005e00b400280470052052c06487571202089c07c810b10fa22ac569801700aa018467682c505f6200c2d289de81f30cec03e803307160e8c2d280f90fd605fc10f814e81f305d46778470819300bc014807d0296011c013824f00ea056c019802d000a244c3f681750256275c54680f9226e032207cc2890676316a064c07d02b600cc07c87df0e4e1cbc51689c9019103e60ad8033153a2a8c1478fa90e5603267ed850b0ffe125413888d706161e8a014c029008f009c127807502b600bc0198045104200b4002892b1252244c00f87f30e0601fc02381b713f6016c0d4866310fa042c07c838b02fe275c4d789d90cba29bc4fe868f0ada052406c86590ba61f7c3f2885d0d7a1cb43978333084a09847738999021e13ac0ce811b09ee0a4c2854047805a00bc489814b008d01d677f8045808a056403a4045805a22940c28045005e244c0234075805a009c4528185000a27ec43e80c90e0624ac27281911b5101160168703000a1fcc013824f005e24ac022814b15a606dc43e807504ae04f40ce8dd90552041209eccab210e0abc1548c97170e027460440c9805a061438180050fe6229409e8027049e00bc4958391019201140a58ad3036e21f403a8257217a04140ce84e5195504166ec8c2f210e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c3f989151146030452c8a6515ae258c46b80d50ada017c2ba8115030a185c2c9821310221a34006853481ab030452c80850fe61c0c00f824f0012001c13180d90dae2a74523804f00362d744e68b0e8183108432e8085049e002400382630dae013c01281b2815b05741c7809ba2863dba042c007016900fe444803f05f5013e3b080371036001c7aa800904c6245445181e310d6198c4bb404b80fe00dc1878f6f040a22ca00ac11b0276093414e82010a0a494c0bd4007801200dc003856d0096007c2df833b0102013c0428763180e05cc5258a5316f60c2c7ba86dd153a3e9405687e3082e107409087f304423d6400a4085800e017c791824f009e012c00f833b0b7e0024042809b0aee3c8432b8eff1142023c5ad8d5903ce030411c8cf302223c0446084970a0a034476784df10020554037c71100dd030601b8f9f03223682042c24f0ec200dc40d8f23009e012c00f8081067616fc00480bb04723c8404d81111e0207d4282873d0e8a1e243c587eb1e5e079c3f186750cde021454d86bd1eea1b54897409b8096093c2df80070ada1b5c38188a316522a72027c04b023e020419d804f09a204ca027c04b000e013c06081c6809f093c01b881b000e017c025811f0b7e00240c08153022215dc2ba804f072a228404d8d9b117a05442078bae809f15d42bb85bf0302007c40d81531e0205743b0833b0eae013c06a893d154a1fa41408913116a0b8483b877119da0a1a06ac01f067614bc0a7404f8066047c19d85bf0ada1fac3f18a9d15462a6c4ed8aaf1eea18445e08b328097013c003856d001206fc1358763009617146038b7b153a05b40c680d482db09ac2e28763037e00240cb816d037e001c2b6826b180e292c0278292832f09ac2e2804b037e1d8c0278037032e094a0dfc04f000e15b401b833b010209ac02585c5180e294c36e80e9038e047402bc5ad041d013e02780070ada002402b85730ec617146038b7b153a06fc06ac3eb04660a8406a82e2837f013c00380570ae615b46038a4b0b4e2dec54e85c500961d8c004803704f6065c0f7883d04b20cec47b87e3037e1e4c72f4259800e015c2b9856d180e292c01b8f7518ed015e02780070ada002401b85ad06760204135876300961714603817304b2050c02b8a4b14a62dec185891304760fac7ba86dd153a3e9407487e3082e107408d87eb09de308c068426b8ae6001a027c03702ba001c2b6807d006615cc296804b15d2301a006c73d008d001e003800d003e40a2003c26b009e012c3b18007001205242db818d04a5049e09382e285431fb47cb4293907a3bfa135c04f0096001c0068009029216dc01b85ad041e338c603420f8076292c5298f750dba3e9425a841d02363dc202bc08100961d8c33281970aa206d45258f750eed013e02b8007001a00240a485cd0b923c8c12785b7006e013c29185a705a2196c39b87390e76195c0f380850d7a0a8463b8dd12191013e40d804e80af0534003c009029216dc00680070ec640a4107804b0cca154402b8522841f08cc2914007849e1d8401b881b001a083c291839511421d344238aab156629fc3d680070059083e006902881773e9c5ba40159e02125a006c0150012052400681c70bb618d405c400d802a00240a485b7017600343b1804b041e09ac0b6c23302d909ae3b18009029216dc0c6c6650aa2015c77f400d8176005400481490b6e00dc127881b0ec205340f98eff023a1d34815833b062628440c9800d0319097e3b09077132e244c44e903e8177005400481490b6e00dc05d87630096065c10782539dfe08ce0258009006e0a9c40c874d158d083e00a8d0e832f206c48a88a30cca08ca05dc015001205242db8037049e206c0a6804f841e18aa00ac037002a007c00481490bb6093c40d815300fa16dc0c081972042177402786ef072a005400f8757009e0e2c004807d006e00cc08f833b0292176c127881b0ec2054c2db81811e020444797873d0176471c0fa914b0b26161c2d786551356466462e907706161fac24987e30d420a22027c009006e005400f81490bb6093c40d81530b6e060403e804f1e5e1bbc17281978b0e162c0fa404f801201f401b8033023e007c19d85db049e206c0a985b703023c04088873d0ee207d42c985872332177418587c310020d14152804f051106063b0881b0066057448a86d71146094a00ac037001205242db81810a5a1d8c02585ff149627242a88197006e0574296803300fa012c4ea89dd002a2854004826b0cca0a240bd802707d608041fe415382ba054a0c0c24f0ec200cc01b815d001205242db818104be40ac19d8a11127a276c552862b0fd21f8c08889130fd60aac1ca88f720ee3c5c38c428582f6035e03e89d713ba19744ce80b10152164c08d811d01ad097e0c0824f0ec200240a485cd0b9200cc2db803706760a4c2d29021050a044478082dd018e1e24185831b16660d14508893d058e276c55282ab0fd20e54489846d04be109427742ab806600b6016803685270cec0c0824f0ec200240a485cd0b9200cc2db80370b4a408414281111e020b74063878906162ccc49e804f154a0e543f4846d1226097c21284f0850b0cec1278761006e206c0ae891511461fa4129ca9d1536291c4ed8f7510d63e941b5817e809f1d8401b881b02ba0024508893d224a) (ReplayFast.packedGroup 6 0x2a4418987a28167021400a87ed001215b4019803702ba00343b1852d000e098c03f831303c20ccc89c830323f6284453489a10a8e1a4c4a2868e802b002404783eb004e00fc042856d006e0574006800704c615f42bf9021002a0afc40c88a50fce275c4d78fef16f229bc7b3869309de198c2838833005d005603f8033120200c41138015022a488c1a082d319da4902047c0850ada003401b8665114629b43224085801a1d8c004800704c600dc03985b7010a007c03f808f007e044478080b3004e0fac2778f33082e0ccc1848a11127a4494552883f01c722a414040c1801a199401b815d0ec6002400382631ece29d484e83bf0173244c27740b3801a1d8c00380730b6e02142b786651de22dec54e8f35157e292c4ec8f75176200dc00f81ef1036023c01f8f0100120444019815d04c602cc1df8f4f059a244c44e897d06660a02059c17b03fa3c7c7a98473133e3cf2047c085001a15bc00380730b6e00dc0ae800904c601be6c2802707d600fc03f856f006601bc28582010246295409f817a810b00240038263006e023c13b803f0222021401383eb09de105c0f58126810b02140038033001a002401b81f9072a1d3401687ad1489023e042800700e617442e585b7001a1d8c0048263006e1fb489c808f0166009c1f58f3309ea142c20b8427084a08040f5846c8167206c3328274811f001c004800d0ec600dc3f691390626098c1c7820703fe060c01383eb13b63ccc27a8a2f09ee105c2314085800e00cc01b815d001201fc04282772252006401f8f01002a031c0bd830b13ae3ecc132408580fe001c03985d10b9616dc019803702ba00347aa800904c644a400d8019008600e401f808504021c1c1b4817b0cc619344eb89af0cf629bc1f58691113a22940ef82ef03d902160038f550012098c09d850b01c6043c19980851b1a1b8c2368dab0da60602042c00d0ec6245480e804e80df1d8c79984ef0666105c1848a11127a29a455287e30fd225244a18696807f03d401b400d801a058c0428007007e00ec8f18f2f0cea01bc02f80b3168501be003803f001a058c01d91e31e5e19d4042801f12fe3aec041803700e6071c05c8eb519c21a943538aa9083a10e201fc00d010a007c12780070012408403782c10aee15d406081111e02071c77f808f039202cc1ea83e7124e00fc06ac801131d0306042800d006e071c091804b220a3bfa037c085003e408403f800d02c6093c003800904c600dc38187f3122a228c0278121157e108419990e920c62b5c06a8f6f02fa15b402f85770aea235c08a81850c2e07242c9821307aa0f9c01f400d800e00340418085003e01a67aa80479e4205da006c037049e206c042801f015a01fc0ae8761000e3d54004826320420304199833f0242041c450804700d215b402f816702a210fc0a9814f00de15d42bb856d0a5e093c0c8800d21c105462ba85770ada0094297816a80d300240038263049e1d8401b881b010a007c056807f204203041998121020e011c45083951e020444019815d00e603640b9810102a201a2023c009022200dc8e38921084e011c27783bf14e905461008809024626bc0cb8a6f202101a603985d50ba6408401b824f103602b4019807f1eaa0024131818d029e16bc35e816f0cde01a40e2821b039a09fa083c085003e01fc81080c1066604840038009067e00dc127881b015a3d54131816d020e017c2bb8151087e055c0a9800902da053c236806f924e01ba0a9c59f0b21054601280890116054c23641078012021400f8037049e206c056807f20420304199812102da19540ae8761000e01cc06c81070ba6175408081510402048c38281a116ee41d45e941a1824608040cbc03300fe05ec7b589d70bf643520b6cf011242109c3c482288243021400f824f0ec200dc40d80071eaa002413187030fe6245445187e123f62a7432e830b148e2b5c02781e312c60094331804711ae01a439e86bf0f85030601b824f1036021400f80ad02ba001c7aa800904c603040888f0124ca05b4090805f0aee15d408a8119004a0224045815308da2284297819102cf20240b39010832304e40b5c037049e206c0568f01204200240068dab1e5e154c39e83210f91003681088a1006e0e5440d80ad1e020024088803300fe05740c08321024a00343e441539eaa002413189270cea1bec1b487108243001c1278085003e002401b881b015a03040888f0104c649940b69021006601fc0ae8f5501b205ac03985d50ba6408403f803702ba3d54004826302421954087815102361c140a985930342441c307416da04200dc127881b015a00cc03f815d1eaa0024131856d02da05ae1ca8173021e046c0c88153040205aa0c8c033006e0e540b980730baa174c810824f103602b403f8009029e06342d786bd02de19bc79780690e82086c86f418d801214f402181811b5601a410d4181806e0e540ae86d5039e05fc1dd89d7093612547d9830b21c905ce03985d5006e093c40d8f550012098c0128019011249743378995038905b62b680730baa174c01b815d1eaa00241318121021e19540a8811b040215b4810807f02a605ae2c98f6a82a7080429e8f6b0072084c0ab4151a0420024099814f0b5e1af20a7c00902d6038a099c53d0036038c2364121811211b2060c085003e093c004800704c6)) (q (ReplayFast.packedGroup 6 0xfc60c89d6803740841c18dbb1062006c151853c80b3000415e9028809f000433483c9072a0ac483f40458006007c00080490cd2056c0408045034e27a44f2900d21d240a44ec8b1f158600cc397873110de228c479817b03fa0804103817f0a160e2c1448494808b000400183bf0792209c814811f23fa00de01982070591000e01b8001000615b433488a10d260a6c53240378002000c024866902b604dc4f481a7000200dc00183bf0792209c5658efb0712292c20b91c0806f000400180490ae63bec005c52d017d000e000866902b6000c1e583b7201a2b0c02288170339000e00080490cd2056c0228003077e069c8068ac30ec23dea001c045006e1d34027800b00062b2c6c987392479013e00088a1079205d2001c0010e9a228440b8669072e01c401f8aab1566000c7d98fef053e2b2c6c98af5077e1ce402c40458016148a01bd02900170004024866902b600cc0058005079605a41db89e913ca43a44ec8a0b1f9e05fc01b81fd0402081c1c588171142147c5398f03092900de00080330092056c7e7817f03fa0804103838b11ee2a12016c72f1ef5005e00080330cd2056c1e48ee7034e3f3c1c589e9201a07f410089d51586142c397853f092a228c47b400b8002002c01980490cd2056c3b08149017a005c40b88a10e9a09d40168111006e00fc1c58045058a05ec83589d6808b00040ad88eb11fa3c0c5559065214e0a5c0d385c90b9a0efc02e8e90807f00040ad829502fd00de0008669079229d2016c0010066056c1038701239e05ea00bc001001601f40ad8017005a000421183c910362dca016c001017a00cc024866902b600b441383a307060efc0d38fcf15aa27a40fe850b14f6125431588f6805b000405e8033009219a40ad83c910363b9c7e78ad504ea0e2c0fe850b1a49005e00080bd001600cc334815b040e0c54759800100fa01244eb89dd01ae429c4ce81a301b602a2005c00b102e000401986690ec20cec05e81dd001a142c00a8915203a078a00acf131e021c6412f400d84120002005c0010b4a408432a9129002e01f43b08149017a0b642e6867f14e21cf4005890104e20b72005c001067600cc0ad8207061e0a12004cd2104f9001e7809066800300343b1852d000e3d540048037002a058c0058001010600ec4f091e3008a00b402783eb038e00fc7788a4b20ca29940de8707016620647dd403f8ada00fa027c00700020024016801f2352003401b827b007f000400a80071d761cec168402d80020114003801502c600ec8f18f5501062784005800d0ec60024131803719c600fc1f581c71de2292c8328f7514ca06f438287070059011600680070012322a01fc015001a338c000803b02c6001c7aa800904c600dc1228a4b20ca3cd47ba8a65157e013c0e3802d1d4e3bfa016c0831d9216b40da810f1af210741998a768003005400687630a5a00240038263006e00b4000804507d602cc40c874d151224f401f804b82220972022c0151dfe00240168037000e003400a800b0002206c01f81110ec614b4131883d0e9a09bc55c8237077e427420b80b8807f1d8c296841d03a208da000c02d0016005400687630012001c131803719c600042dc8ef114963dd47b78111007e0fac12e403f801a1d8c00085b9002a338c0058ef120ca29940e58efe801700540b1800d000e002433186650dc50006016801502c600240038263008a3c4c00081111e02002c01f802707d61b8c6c6907709de19c438987cc807f00240168f1300020444780800b002a058c00680071a1e15f42bf80c706360c8432b867b0aa5002e493870d20ed0006016801502c600343b18007001200dc7b7841d142244945bd800101661b8c40c839123ae09ca000c0371ede28544e18a1114d22dec892841d005a00540e38205061e3c4c03f800d19c61d8c40d86650a9e002c0008375009602c41c8811b0b2607c2016c015001a1d8c2968037005a0c4c77f88190e9a327c8bf402d802a058c0068763000e002401b8ce3005a16e438187f31b0a1b8c0e3866302464874778402d805a00540b180070012098c022803f0dc6363433b867104561e54034c089137900fe00a800d19c6058c33288a314da013a016c015001a338c0b18007001200dc1878f6f083a28447d98a4714d228ac02786e3038e198c102870716c61a54410889d01250056016801f002a001c0418068805b001c00a8f55010606ea00ac03702ba00240038263002a01fc016802707d602cc01f82bf103204442778f33082e0ccc1ba9111061100b6016801f00fe003404285b9002a15b4019803702ba1d8c0038f550012098c40d866503de02b40468ef102223c045258f3516f62ec48818abf153a0304140816d00620ccc08a8119030a01dc044808b16be16042c982130f06055c4cb871108d900b600a8033001a1d8c2968009006e01bc04780b3057e20643a6923f005902ce00483eb024d023e0428007038501be00a80850012001c1318f1300de009c1f5803f02223c042be857f018e263c799832111620b4a037c0151e26001c13b80850ada00cc01b815d001a002440d8665015a3c04088817b135e29bc34786930dfa22744cb4015810a15b401b815d001a00240038263002a16e40374015810a023c00a80b30fda15b40068763000e3d5400482630b6e00c407f88db0e9a) (ReplayFast.packedGroup 6 0x46840d782d51e020c2c06e40158002005400d8b2120ca2994335804f04da0004001804f0036004c68785b7114215bc15c401b809e1d8400a8003003636d44bf88a1006d006e000804f0ec2006c00a8003005615b40168669114202342bb8575008a017402c811111760b5421183db079e0fe202cc05b00823c540448b650aee0c3c038869f00b201ba038c05b00823c540458089086501be7ac89270e22264202ec001114219a4001816107923b7c29f8ac1157241bc5d8912b217a12aa022c0010056000c027802d0aee0104334808d1142017c00a805b003623e47808edf061e3c54044808b00b223a447c86570a5e011435e40598246081411a8b7f2262305a022c9270e2244b43dd8cf71a1a179c681402b8002005400180130baa006c02090210a7a16bc32b867f123a1d0401591c71dbe2d92015c5d50ba6016c75c8da48037005400d804f113e15b43b089150056000448a87610cd2370a015c001102e19a4591802c803700540278001113e205c00180130b6e1d8448a821104a21b5c54e8a470cd2484200ac001009e011400a80030b7e40a479086691142023432b801b0bb6079473d401b8002019404680031142006c2df87610076012402f8e5d16b639ec02c855b0e0a1804015821d1eb20b7c1068be7016e311470a84411a0d006e00085bf0ec2012448a87f30dae006c8e88a9d033e291c84e401b867616fc00d4059800239ec8ce8e82808b000400a811f0102012400185bf067608340c980e9082e0c2c18789cb0dba449455286d702223c04249838b15ea0b5200ac015000216b4001803b010201243b0833b008a15b4334802d04fa050c525823d1eea08748d840158002013c40b8003009200b4335876704fa2dec54e8a530dba292c7ba85c50676033c7fc8179122a044400a404f80063bfa022c0031a1d00b6001814c80370004334876108a6245480e4017800201f43b088170092227c3158915153a2a8c54d8a471f522a3c908886b19a245fc0cf809f01cd000e001801f0002011401688a1102e006c334897f0d262994210819c8007000401688a1102e006c1468003002e15b41284045800200b4450881700360a3400180b5003e00043348003005a228440b801b051a00cc05a800502b600fc78080450d26059c28f80aa808b0004334856d01b245d40ce401b808a007c00080030036020c016804f1c222284334897f0d2629948328b2100b6032a022c001003600b440b8003002e25fc16d87610e9a14b45148b20802f000401688a1000619a43498a6520ca005a00dc045003e00040228033005a013c45088170cd2056c01f801b0d2604940b38a6514ce0e2c285842113b205ec16281e31e01006e0008669005a2284022803f0006037c019804f102e056c2b6876101b2006c1df8f7b157e2b0455c8a7b0f5a0a7c50586d702f60e2c78181110589006e00080450006037c2b680d90ec200b40278669114200fc211803300360e2c7c2810913ae26bc088842114de42740fb891304ae13ba01fc00100fe00cc0ad8397040e0c3c7c2812504822772016c02d00da007c000802d0006056c05a8203099a1512016c059003e01640168003007e020c11c90291e4203dc0bb89df025a016c3c18580807f0004016890100b219a403f803f03720e8c44e82cb0402142c162403f8002000c06f805b006600b4480875700b219a41e4881b00ba02342bb80710e7e01bc48e82690c9e1bc43738757120200cc04680710e8e1d0c2b6807f0a6e14bc01587c9061600fc0fe82010a1621e479980f3056901c691d885a80bb000440d83c90006037c01980730baa01bc91d805c80df000439f88250cfe247202ec0010006037c03985d5005a0164480805b00fe1d5c334885b0caa065433f876b14e10166000802d00060164413842307460e0c1df80b51c7e2c8202cc001000602d465984cd1641014611c8ec90b5a03da022c0010006037c05a4037800219a43498d7f0a7d00b6016801f000200b40018037010640a4790817700a2218c02d4037800219a4103830f00fe00dc01fc0010066056c0bd89dd135e267453780b119ca02a201bc00100fe00cc0ad922f045d00b600080030cd200b441380b50a5a01345908a4b14a63dd4806806b149a0efc58f85231596169c01e8ec900620e246bc8a79022900b60008003071e2bd45118f35002f2c8405a4003800219a40ad80490006005c1e58243076e27a4853809114ca0a4445086930d2217b47cc401780020124334815b005a15b400b88171142013c3498a6514ce429c2108f5d034e068c1df823b006e108c28580ec806f0e5c09440178006007c0008669000600b4046804902b61d5c0408037120206e41e4881b034e27945d88af506ee0e2c20b852f10b6005c3a186c0806f0004016856d00060124334815b0ec216fc19d8037034e27a48538a7b012229943f18a21096900de0008003009200dc01f8f21067616fc3b08065104e0efc1c48385082e21647d28045127a21942b54045800202043348003005a02343b085bf06763e940318a11127a291c55281e31eb20a0201fc0010cd2056c1e4881b1fda2dd201bc11f006d00b6001801f0002011402788a100060124334815b010201642119029006600fc1df81a713d240344ea8ac3005900fe0008081009e228440b804902b600cc00d838b02fe))) (q (q (ReplayFast.packedGroup 6 0x340b48049010200441ca80bd0676056c01981dd1f0a142c4eb815f0cba261c44e88a50e5e3c0414040118006003400087571202089c0b480bd0022008c814807903b5008e000800d00060cec480808102b60124019811f09e6136460686dd0e5e1fcc552811101c50046006800102b6012400881b52052069409887070ada08f408b40118006003400085a506761d5c0b480811b1a056c0248033002200662968ae9052d0046000800d006615cc0a4853d0b9217340ee80190265003e1db80c905d100360008003001a003c008803b028e3bfc011801f11c200a404183111d9202d4066829714962ec4504814b043d00a6000800d048600a43b186670b8a082a014c001001a090c0248023003e00442b9803e80470004008800f028e3bfc006841b067200a401183f11b6a08fc0268667052e292c5298f75201a33f4184402380020124011403f8312004a011c001001a090c007841b204237341594011800200441cb800f0046020c01e81470089008e000800302b60034024824302e2008c00f857308362cd40618a110b6e40544d682e88047000400682430092003c20d81310b7e0aca008c00300020034036801f001e148c2b981710045003e0008003001e004414b8a4b1eea1592007c00300020044007801f062a00342b980b50026066412185b70141003e007800d1dd2284450a8b7b1f52004400dc001000601fc19c90391c220a5c3b6814d008240843a487890f16005c4fd805b1e2a022432d802a802f029c0004011800200347748a1113b64622007c00d0036061a006c0010006003c00b801107be43bc470874d0622007c006803b007e0a5c0138a4b1eea282454784ad043e3bdc0418ec923c900fe001800f002e00441ef90ef11c21d34089838b207200343b68db500ce12b444e9163142100460008003001e005c0b0803f0e9a23841c88819062204141ba8a2321d22a4c18383010f4600443e78732804f009c0004047877e069a01fc0171dfd00de2d98000805b15e42bd82fa8057000c33686730d79005e0018001001e007c006802d07be40e400b8083007a169c03280b503f60e1414b838b166d005e0018001001200b481c83df001e007c0068049002e0afc3a688e10b4e019405e8389082e3e94159831101020cec508823d04f2096c015402d8002003c00f800d071e00b400b8083007a169c05a81fb007d00b6007841d18f5005e007801f001a1d6c6c9856d0ae6005c6034015800600040338053077e423a007c0030002003c006802d0076044c01b80831b6a199c14b906514ca3c8400a8fbd221500b60018001005a003415f8037010600f4790804582ee07ec02d803f83063af414b40378002000c007903907be00340248f212052019405e856d0712105c7d28a1116f629a47a480eb1f96019a016c0030002003c1ef90ef001a00b401b8297149627640a38003001a020c007903907be00f403281fb129a0e1201bc00301061d5c3b690a500b63c443c4878b143900b60008003001e0f7c81c800d00923c848148065017a15b41c48385082e21547d2806714222dec7a4400f801a003c014c001072210740b0881906ea28948378a231e6a43a47d282970106016c43a8047016a051c00ac97f0029003e006800f1dfd005616b83f0801f0004001803d1e4200545258a9b052e1db4098800f01060502007c00100060e3c20e8161067602ec7d285bf0e5a28443f191250fe6003c1b74015871e10747ba89d91f4a060c04181fa801b000c004800d002a2b3408983df2072402403f830f07160ea4014874d11c2354c0c78a111f66096c5158a8d05861e8c102802b8fd6358442540298002000c00a800d159a10bc81c864107be3f145088b7b052e1db407580670cc619cc3368041029a023492e4015802a006e1c888190035009e296876314520a5a00dc00102c2026a00aceff001b000c0068033040e005415f874d11c2006c1ef80270006000481c876d00ce3e1444e91cf1095006e01980011f0a473c864401580060034019820701ea0f7c00a838b0036009e000815b035a0a5a00dc00310421db442a8066802b000c1ef882101f20e1420b8a5f1422276c550400f877e01d2006c003000201fc07a800f057e00a4001903907be1db407580670cc62274006803f0169003e000807f001e31e45258296801f000c3ab80f50c821db40758f110ce619b43c480548013009c001c00100060054007852d009a19ac3b38008802f292c7ba84ac801f00040018761002e00b448d800f1b6a19a4070400f805a005400f80030056000412180490796331c00d8a9d001e405433481aa805b005400f80b5002a007c2b980010006004c2db8049002e005400f87610cd2013c40b874d114209d46c98acb03e61ce411e802d059e4632016c0010a7e41cc5014017802a007c05a8017002a007c001807d003600ae2db8d088037000419e8243009203f200bc015003e006c00b82508037005400f8572802f013c00a8003002616dc00b80010006004c2db807d0092005400f866903e608f40bc89cb139240547ba8681140612146a9900923090056000801500da205c00187611236006c026866b04fa3cdc10b401b8002005448d87610006006c016802b055a36d2015c0010672012412185bf13a23e3200dc0010ec200540368005000601fc33482ad231e) (ReplayFast.packedGroup 6 0x42940d4925d0d7a017c0458152802b0b5c000800d000e000c00790c7056e142c85e825704ba0efc25540118002000c006800f056e0044026866719c60a5c5258a5320ca3dd48068a65002a068c0d3868f04760efc383804a802b003400380030002003c15b850b04ae011c12e4011800e02d2007c00103ae001c006800f025e051c372400f8002075c00080070012003400182b7006601fc00789fb0cc6004428580171e020054039856d011a264437e868f14ce27640bf838b057e042a00ac007001a000c0048f0104ae142c4fd8d8d0ba600540808aeb1e661094441802b0e2e264200ac003000e003400480010ba63c0412b850b13f6198c02d81a91b1a005438b802b10ba109410a914b021e125c277838b06660c2c1df829f2465005e0018001000e003412b850b056e00cc03f800f13f6198c0088d8d0e061fcc00b8073011a00846508023055e00243df8e1e8047000c003805b13f610fc044808b00561b2400a4021800e095c19f81390229005e0018001000e003412b850b214a174c2728015026a04040ac81da802b000c003800d13f62cac15a822500550046003800d00a200340018001000e01fc01982b7016a003e000804d0031001e008801f0002003400a8243000a003c0038cf30022012411c90291e0216fc79080d10a0a0acc03b880102aa420a00ac011003e00340038239002225fc0078cf30b7e005438187f3002e414452c801318e6183200bc001001a000c00a80110b7e001c19d82391b1a02040078cf30076012407780e9036e08ec08d850b1cce1b9415a802121b2164c365908b00562b4a00ac001000600340038239001e431c04082b719e60444780849b092e0e2c1d98417051220648a040078006001c008800f002a00a2003c00d0002004408f800f0092007c2df833b041a13cc20b819320a20c2c52c80070ada0a64009c7030fe61852003c003000200340048011003e003c03e80490b7e0cec8108041002e0adc08f80130a7a167c01a8c5d181a1fac3f98006802300040078011004600b40098081066e15b41218024805b00040068003002200140da8243001e01242db80a28047000403e801104860cf4011856d004b050c2b9402380060004008833d00fa003c1218049002616dc077801584462722008c003001a000400790c70046206400885c5002a012414b80270e9a015a011c0010006003400885c50ec6005419d800f218e0adc0248667052e294c5bd8057201a2a740ea87e30fda22a412a4011801a0004001876d002a0adc0078049029a15cc291874d1b260cec05e87390102008c11e80ef1396009480a801104cd008e00080030012003400790c71032005419d876d19e600ec15b80490a16399c0d28145004202040118719015e08ec0e9802501de16dc0a4802d018a034486c862f14e241dc475802a805b000c0068001002a0adc024830b06320c7c599802d1422018480a8875034500960068001001e33cc02489cb139240547ba81a3166621d418590d88047236c3f6917724ce09e2010ca41010e033200ac015002f000c00680010b8a01f415b804900320a5c5258a531eea1b74000807d00920cec181809701d10056001800d001e431c0a68eff1032008400b801480430004006800f029a02f403e804902220c4c815833b0326285408d811d1f5242f438c89cf01dd005e8bb9183014a06c455840158002000c006800f218e3bfc40c814d017a01f415b804923061fb4558833b19dd00460648036801f00040078171001a000c0008015001e199c008815b24860f7c21182bf004627a44f28f3513b2152c7c280331595003e0018001002240e40ad876d0042003c4f490e90122005c01280298002090c0248f92804b000c000803d066e090c3b680490b4e02047cc8b33046240ec1858c38802f0004001815b002240e43b68021001e27944ec89e91526024400a80331f0a05ec404838b002e15cc000800d000a147c0fe807d0486012419e80e501de046c04e85b701b207a47ec401780fa0cdc00b400f8002000c007402180060004006876d002a00440ad924307be108c07582bf00420094331802313ca27647c280330515008e000800d001201240ea81a30a16283200ac00d0006004481c83a3002a001447b88a90491005600680032435004600880290e9a206401380230052004400180010eda00f43a681690092007c05e8147067615cc6c987390102005444e819b15563ecc82880ef046208f412540158002000c0ad8067002a0efc0784023801a000c0008009005220641ca801102d2056c024807d00663e140118ee701f6275c44e83bf0222429c7f7802f107e198c20b8a0d034500a6000800d002205a40ad801f017a00a4291833b0ada00c42b98763052e199c15c8a5320ca2dec44e900d14ca2a747b691bb0d1e1f8c7a18254805300040018169017a0044410815b009201f401980190eda0cec8158a11127a40541478aa5002a1cbc5fd88a880330064000402380020e540af8f848023000400681690102004419d80bd0046051c014803f0cce155c031811b0dc900fe0008003001a08e40a3803d204201243b68045025600fc33089e9045a43a404887f9023612d2022c001205215dc222403f8002000c006815b002a04ac3a18ce90cc100a60068001205215b419d81a5026208f40a140238002)) (q (ReplayFast.packedGroup 4 0x2c0018001000e00340048015016a007c0028819048e004a004c001001e002c00a8019003e01ec00285b9002100160038003001a0014004903920423c043b689fb0aee15d4331808d00ce3be41f18ced002e003408640198006001c000800b001a00542b685730a5a013414b80110206292c2db83c5163e070200ac00f0016000c0008019002a007c81481d9142228545bd8fa90506006a00ac007001e0034001801900e6343c05a865b0ba2172c00a8657219d00660038001001e002c001800d000a002403985b700221db416d89fb03524294780902100f640e4788878905ce010c01c801d11060aa400bc3d30a3a0352008c00100161d8c14b8a5316f6403454e917a801f002c006800703150016002800b801a000c008800b218e003c77f80158e9a2064013400b8002001c00680090022199c026800b0106003c00f82971d92294c806806b149a00f42d383bf01ee033423c848309dd002e0008011052e0004008804d0015004600382db001f0034003800f0022004e0418f2115510046001800d0002003c00880171dfe15bc333804d00fe0adc14b8019149641945d88f7514b229940098f010029004e00085b90ade013438180130132422a00bc00d0006003c0108d8d0082196c00b4021800e00340b2821904c201a200bc003000e) (ReplayFast.packedGroup 1 0x8003000e003400a856d0012001414b8a4b1eea002c7e28083028e034a005c00d0002003c0058005052e292c5d88009027a058404a4005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529061 : (runProg 6 (evenMask 217) (s529061,get4 s529061 0) p529061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h44 h55 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u98 := (R Z5882 u34 34)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z682,Z3473,Z682,Z682⟩,⟨(R u20 Z1405 20),Z4901,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2045,Z5711,Z2045,Z2045⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z3033,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z786,Z3767,Z786,Z786⟩,⟨Z1538,Z5260,Z1538,Z1538⟩,⟨(R Z2239 u108 108),Z5828,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z336,Z3202,Z336,Z336⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z4234,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1627,Z5393,Z1627,Z1627⟩,(R u44 Z2446 44)⟩,⟨⟨(R Z484 u42 42),Z3304,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1282,Z4769,Z1282,Z1282⟩,⟨(R Z1869 u108 108),Z5521,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u84 Z2672 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u113 Z2921 113),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z711,Z3557,Z711,Z711⟩,⟨(R u21 Z1464 21),Z5101,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2061,Z5744,Z2061,Z2061⟩⟩,⟨⟨Z264,(R u44 Z3055 44),Z264,Z264⟩,⟨Z812,Z3823,Z812,Z812⟩,⟨Z1555,Z5291,Z1555,Z1555⟩,⟨(R u109 Z2314 109),Z5866,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z362,Z3241,Z362,Z362⟩,⟨Z1120,Z4374,Z1120,Z1120⟩,⟨Z1652,Z5437,Z1652,Z1652⟩,Z2485⟩,⟨⟨(R Z533 u12 12),Z3321,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1320,Z4805,Z1320,Z1320⟩,⟨(R u98 Z1957 98),Z5563,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z2755 u53 53)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z2967 u42 42),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z732,Z3615,Z732,Z732⟩,⟨Z1503,Z5166,Z1503,Z1503⟩,⟨Z2077,Z5764,Z2077,Z2077⟩⟩,⟨⟨Z287,(R Z3104 u108 108),Z287,Z287⟩,⟨(R u84 Z920 84),Z3856,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1575,Z5325,Z1575,Z1575⟩,⟨(R u45 Z2332 45),Z5886,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z392,Z3268,Z392,Z392⟩,⟨Z1172,Z4547,Z1172,Z1172⟩,⟨Z1770,Z5462,Z1770,Z1770⟩,(R u113 Z2514 113)⟩,⟨⟨Z554,Z3376,Z554,Z554⟩,⟨Z1342,Z4837,Z1342,Z1342⟩,⟨(R u55 Z1989 55),Z5606,(R u55 Z1989 55),(R u55 Z1989 55)⟩,Z2781⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z764,Z3694,Z764,Z764⟩,⟨Z1520,Z5212,Z1520,Z1520⟩,⟨(R (R u106 Z2185 106) u108 108),Z5802,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩⟩,⟨⟨Z318,Z3176,Z318,Z318⟩,⟨(R u84 Z1009 84),Z3994,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1595,Z5365,Z1595,Z1595⟩,(R u45 Z2384 45)⟩,⟨⟨(R u1 Z420 1),Z3284,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u84 Z1225 84),Z4679,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1811,Z5497,Z1811,Z1811⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u45 Z622 45),Z3420,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1381,Z4877,Z1381,Z1381⟩,⟨(R Z2029 u119 119),Z5649,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u55 (R Z2809 u53 53) 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z2887 u119 119),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z689,Z3510,Z689,Z689⟩,⟨(R u84 Z1429 84),Z5070,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2049,Z5721,Z2049,Z2049⟩⟩,⟨⟨(R u65 Z231 65),Z3041,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z793,Z3774,Z793,Z793⟩,⟨Z1543,Z5268,Z1543,Z1543⟩,⟨(R u44 Z2250 44),Z5836,(R u44 Z2250 44),(R u44 Z2250 44)⟩⟩,⟨⟨Z343,Z3206,Z343,Z343⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),Z4274,(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨Z1634,Z5405,Z1634,Z1634⟩,Z2455⟩,⟨⟨(R u106 Z495 106),Z3309,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1287,Z4784,Z1287,Z1287⟩,⟨(R u109 Z1906 109),Z5528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2712 113)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2930 113),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,Z3572,Z715,Z715⟩,⟨Z1479,Z5113,Z1479,Z1479⟩,⟨Z2065,Z5749,Z2065,Z2065⟩⟩,⟨⟨Z268,Z3079,Z268,Z268⟩,⟨(R u76 Z816 76),Z3830,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1560,Z5303,Z1560,Z1560⟩,⟨(R u109 Z2318 109),Z5870,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z375,Z3250,Z375,Z375⟩,⟨(R Z1124 u85 85),Z4435,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1656,Z5443,Z1656,Z1656⟩,(R u49 Z2492 49)⟩,⟨⟨(R Z537 u12 12),Z3325,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1324,Z4812,Z1324,Z1324⟩,⟨Z1964,Z5578,Z1964,Z1964⟩,(R Z2759 u53 53)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2971 u42 42),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z749,Z3642,Z749,Z749⟩,⟨Z1508,Z5179,Z1508,Z1508⟩,⟨Z2081,Z5774,Z2081,Z2081⟩⟩,⟨⟨Z293,(R u109 Z3141 109),Z293,Z293⟩,⟨(R u84 Z968 84),Z3868,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1579,Z5329,Z1579,Z1579⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z397,Z3272,Z397,Z397⟩,⟨(R Z1180 u119 119),Z4602,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1786,Z5469,Z1786,Z1786⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨(R u76 Z593 76),Z3384,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1357,Z4857,Z1357,Z1357⟩,⟨Z2004,Z5622,Z2004,Z2004⟩,Z2785⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3020,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z770,Z3727,Z770,Z770⟩,⟨Z1524,Z5217,Z1524,Z1524⟩,⟨(R u44 Z2199 44),Z5807,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z323,Z3186,Z323,Z323⟩,⟨(R u84 Z1013 84),Z4010,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1599,Z5370,Z1599,Z1599⟩,(R u109 Z2410 109)⟩,⟨⟨(R u65 Z441 65),Z3289,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z4698,Z1235,Z1235⟩,⟨(R Z1815 u97 97),Z5502,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u109 Z648 109),Z3427,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1385,Z4881,Z1385,Z1385⟩,⟨Z2033,Z5660,Z2033,Z2033⟩,(R u55 (R Z2813 u53 53) 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z2891 u119 119),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z697,Z3521,Z697,Z697⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5077,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2053,Z5727,Z2053,Z2053⟩⟩,⟨⟨Z249,Z3046,Z249,Z249⟩,⟨(R Z800 u12 12),Z3813,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1547,Z5275,Z1547,Z1547⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z5856,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩⟩,⟨⟨Z348,Z3210,Z348,Z348⟩,⟨(R u21 Z1085 21),Z4322,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1639,Z5413,Z1639,Z1639⟩,Z2471⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3313,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1295,Z4793,Z1295,Z1295⟩,⟨(R Z1920 u97 97),Z5541,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2745⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2939 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z719,Z3604,Z719,Z719⟩,⟨(R Z1494 u85 85),Z5144,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2069,Z5753,Z2069,Z2069⟩⟩,⟨⟨Z272,Z3085,Z272,Z272⟩,⟨(R u76 Z822 76),Z3847,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1565,Z5309,Z1565,Z1565⟩,⟨(R u109 Z2322 109),Z5875,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z382,Z3260,Z382,Z382⟩,⟨Z1128,Z4470,Z1128,Z1128⟩,⟨(R u98 Z1750 98),Z5452,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u49 Z2502 49)⟩,⟨⟨(R u76 Z542 76),Z3329,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1332,Z4820,Z1332,Z1332⟩,⟨(R u98 Z1968 98),Z5583,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u106 Z2984 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z755,Z3649,Z755,Z755⟩,⟨Z1512,Z5185,Z1512,Z1512⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5780,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z297,(R u109 Z3150 109),Z297,Z297⟩,⟨(R u20 Z998 20),Z3880,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1586,Z5346,Z1586,Z1586⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z402,Z3276,Z402,Z402⟩,⟨(R u20 Z1201 20),Z4626,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1791,Z5480,Z1791,Z1791⟩,(R u113 Z2549 113)⟩,⟨⟨(R u76 Z602 76),Z3390,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1370,Z4862,Z1370,Z1370⟩,⟨Z2012,Z5640,Z2012,Z2012⟩,(R u55 Z2795 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3024,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z774,Z3733,Z774,Z774⟩,⟨Z1530,Z5221,Z1530,Z1530⟩,⟨Z2231,Z5812,Z2231,Z2231⟩⟩,⟨⟨Z328,Z3193,Z328,Z328⟩,⟨(R u84 Z1017 84),Z4034,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1603,Z5376,Z1603,Z1603⟩,(R u109 Z2420 109)⟩,⟨⟨(R u65 Z449 65),Z3293,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1257 u17 17),Z4752,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u44 Z1836 44),Z5508,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u109 Z657 109),Z3456,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1389,Z4893,Z1389,Z1389⟩,⟨Z2037,Z5676,Z2037,Z2037⟩,(R u55 Z2845 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2902 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z703,Z3527,Z703,Z703⟩,⟨Z1448,Z5086,Z1448,Z1448⟩,⟨Z2057,Z5738,Z2057,Z2057⟩⟩,⟨⟨Z260,Z3050,Z260,Z260⟩,⟨Z807,Z3818,Z807,Z807⟩,⟨Z1551,Z5284,Z1551,Z1551⟩,⟨(R u45 Z2310 45),Z5861,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z352,(R u55 Z3220 55),Z352,Z352⟩,⟨Z1116,Z4354,Z1116,Z1116⟩,⟨Z1645,Z5425,Z1645,Z1645⟩,Z2481⟩,⟨⟨Z524,Z3317,Z524,Z524⟩,⟨Z1315,Z4801,Z1315,Z1315⟩,⟨(R Z1949 u34 34),Z5555,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2750⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z2953,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z723,Z3610,Z723,Z723⟩,⟨(R Z1498 u85 85),Z5159,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2073,Z5758,Z2073,Z2073⟩⟩,⟨⟨Z277,Z3100,Z277,Z277⟩,⟨(R u113 (R u65 Z872 65) 113),Z3852,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1570,Z5318,Z1570,Z1570⟩,⟨(R u109 Z2326 109),Z5880,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z387,Z3264,Z387,Z387⟩,⟨(R u55 (R u21 Z1144 21) 55),Z4534,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5458,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u76 Z546 76),Z3341,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1337,Z4828,Z1337,Z1337⟩,⟨(R u55 Z1983 55),Z5597,(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z2774⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u106 Z2991 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z759,Z3689,Z759,Z759⟩,⟨Z1516,Z5197,Z1516,Z1516⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5790,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩⟩,⟨⟨Z307,Z3163,Z307,Z307⟩,⟨(R u20 Z1005 20),Z3888,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1591,Z5352,Z1591,Z1591⟩,(R u109 Z2364 109)⟩,⟨⟨Z406,Z3280,Z406,Z406⟩,⟨(R u84 Z1215 84),Z4635,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1799,Z5485,Z1799,Z1799⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3413,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1377,Z4870,Z1377,Z1377⟩,⟨Z2025,Z5644,Z2025,Z2025⟩,(R u55 Z2805 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3029,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z779,Z3761,Z779,Z779⟩,⟨Z1534,Z5239,Z1534,Z1534⟩,⟨Z2235,Z5824,Z2235,Z2235⟩⟩,⟨⟨Z332,Z3198,Z332,Z332⟩,⟨(R u84 Z1021 84),Z4170,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1609,Z5388,Z1609,Z1609⟩,(R u109 Z2424 109)⟩,⟨⟨(R Z480 u12 12),Z3298,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1262,Z4760,Z1262,Z1262⟩,⟨Z1850,Z5515,Z1850,Z1850⟩,(R u84 Z2664 84)⟩,⟨⟨(R u109 Z664 109),Z3467,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1393,Z4897,Z1393,Z1393⟩,⟨Z2041,Z5703,Z2041,Z2041⟩,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z683,Z3475,Z683,Z683⟩,⟨(R u84 Z1422 84),Z4902,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2046,Z5712,Z2046,Z2046⟩⟩,⟨⟨(R u65 Z221 65),Z3035,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z787,Z3769,Z787,Z787⟩,⟨Z1540,Z5264,Z1540,Z1540⟩,⟨(R Z2240 u108 108),Z5829,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z340,Z3203,Z340,Z340⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z4238,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨Z1629,Z5394,Z1629,Z1629⟩,(R u44 Z2452 44)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3306,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1283,Z4776,Z1283,Z1283⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,(R u84 Z2673 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u113 Z2924 113),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z712,Z3559,Z712,Z712⟩,⟨Z1474,Z5102,Z1474,Z1474⟩,⟨Z2062,Z5745,Z2062,Z2062⟩⟩,⟨⟨Z265,(R u44 Z3058 44),Z265,Z265⟩,⟨Z813,Z3824,Z813,Z813⟩,⟨Z1556,Z5299,Z1556,Z1556⟩,⟨(R u109 Z2315 109),Z5867,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z368,Z3243,Z368,Z368⟩,⟨Z1121,Z4386,Z1121,Z1121⟩,⟨Z1653,Z5438,Z1653,Z1653⟩,(R Z2486 u108 108)⟩,⟨⟨(R Z534 u12 12),Z3322,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1321,Z4808,Z1321,Z1321⟩,⟨(R u98 Z1961 98),Z5573,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R Z2756 u53 53)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z2968,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z741,Z3618,Z741,Z741⟩,⟨Z1504,Z5168,Z1504,Z1504⟩,⟨Z2078,Z5765,Z2078,Z2078⟩⟩,⟨⟨Z288,(R u45 Z3108 45),Z288,Z288⟩,⟨(R u84 Z923 84),Z3857,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1576,Z5326,Z1576,Z1576⟩,⟨(R u45 Z2333 45),Z5888,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z393,Z3269,Z393,Z393⟩,⟨(R (R Z1177 u85 85) u119 119),Z4558,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨Z1772,Z5463,Z1772,Z1772⟩,(R u113 Z2515 113)⟩,⟨⟨Z556,Z3378,Z556,Z556⟩,⟨Z1352,Z4853,Z1352,Z1352⟩,⟨(R u55 Z1994 55),Z5609,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z2782⟩⟩,⟨⟨⟨Z141,Z3009,Z141,Z141⟩,⟨Z767,Z3696,Z767,Z767⟩,⟨Z1521,Z5213,Z1521,Z1521⟩,⟨Z2189,Z5803,Z2189,Z2189⟩⟩,⟨⟨Z320,Z3181,Z320,Z320⟩,⟨(R u84 Z1010 84),Z3995,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1596,Z5367,Z1596,Z1596⟩,(R u45 Z2385 45)⟩,⟨⟨(R u65 Z434 65),Z3285,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1226 84),Z4682,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1812 u97 97),Z5498,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨(R u45 Z628 45),Z3422,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1382,Z4878,Z1382,Z1382⟩,⟨Z2030,Z5652,Z2030,Z2030⟩,(R u55 (R Z2810 u53 53) 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z2888 u119 119),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z692,Z3515,Z692,Z692⟩,⟨(R u84 Z1431 84),Z5072,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2050,Z5723,Z2050,Z2050⟩⟩,⟨⟨(R u65 Z233 65),Z3042,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z797,Z3783,Z797,Z797⟩,⟨Z1544,Z5269,Z1544,Z1544⟩,⟨(R u44 Z2259 44),Z5853,(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨Z345,Z3207,Z345,Z345⟩,⟨Z1076,Z4279,Z1076,Z1076⟩,⟨Z1635,Z5408,Z1635,Z1635⟩,Z2459⟩,⟨⟨(R u76 Z496 76),Z3310,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1288,Z4788,Z1288,Z1288⟩,⟨(R u109 Z1911 109),Z5529,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2713 113)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u113 Z2933 113),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z716,Z3598,Z716,Z716⟩,⟨Z1480,Z5122,Z1480,Z1480⟩,⟨Z2066,Z5750,Z2066,Z2066⟩⟩,⟨⟨Z269,Z3080,Z269,Z269⟩,⟨Z819,Z3842,Z819,Z819⟩,⟨Z1561,Z5304,Z1561,Z1561⟩,⟨(R u109 Z2319 109),Z5871,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z379,Z3256,Z379,Z379⟩,⟨(R Z1125 u85 85),Z4450,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1657,Z5449,Z1657,Z1657⟩,(R u49 Z2493 49)⟩,⟨⟨Z538,Z3326,Z538,Z538⟩,⟨Z1326,Z4813,Z1326,Z1326⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,Z2760⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z2972 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z751,Z3644,Z751,Z751⟩,⟨Z1509,Z5180,Z1509,Z1509⟩,⟨Z2082,Z5775,Z2082,Z2082⟩⟩,⟨⟨Z294,(R u109 Z3143 109),Z294,Z294⟩,⟨(R u84 Z969 84),Z3874,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1580,Z5331,Z1580,Z1580⟩,(R u109 Z2357 109)⟩,⟨⟨Z399,Z3273,Z399,Z399⟩,⟨(R (R Z1181 u85 85) u119 119),Z4606,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z1787,Z5472,Z1787,Z1787⟩,Z2522⟩,⟨⟨(R u76 Z594 76),Z3385,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1360,Z4858,Z1360,Z1360⟩,⟨Z2007,Z5628,Z2007,Z2007⟩,Z2786⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3021,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z771,Z3729,Z771,Z771⟩,⟨Z1525,Z5218,Z1525,Z1525⟩,⟨Z2209,Z5808,Z2209,Z2209⟩⟩,⟨⟨Z324,Z3188,Z324,Z324⟩,⟨(R u84 Z1014 84),Z4018,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1600,Z5371,Z1600,Z1600⟩,(R u109 Z2411 109)⟩,⟨⟨(R u65 Z443 65),Z3290,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1236,Z4702,Z1236,Z1236⟩,⟨(R Z1817 u97 97),Z5504,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u109 Z651 109),Z3428,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1386,Z4889,Z1386,Z1386⟩,⟨Z2034,Z5661,Z2034,Z2034⟩,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z699,Z3522,Z699,Z699⟩,⟨(R u84 Z1438 84),Z5078,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2054,Z5728,Z2054,Z2054⟩⟩,⟨⟨Z251,Z3047,Z251,Z251⟩,⟨(R Z802 u12 12),Z3814,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1548,Z5280,Z1548,Z1548⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z5858,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩⟩,⟨⟨Z349,Z3211,Z349,Z349⟩,⟨(R u21 Z1086 21),Z4334,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1640,Z5414,Z1640,Z1640⟩,Z2475⟩,⟨⟨(R u106 Z504 106),Z3314,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1296,Z4794,Z1296,Z1296⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,Z2746⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2946,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z720,Z3606,Z720,Z720⟩,⟨(R Z1495 u85 85),Z5146,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2070,Z5755,Z2070,Z2070⟩⟩,⟨⟨Z273,Z3089,Z273,Z273⟩,⟨Z823,Z3848,Z823,Z823⟩,⟨Z1567,Z5314,Z1567,Z1567⟩,⟨(R u109 Z2323 109),Z5876,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z383,(R Z3261 u119 119),Z383,Z383⟩,⟨Z1129,Z4474,Z1129,Z1129⟩,⟨(R u98 Z1751 98),Z5453,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R (R u49 (R Z2505 u17 17) 49) u53 53)⟩,⟨⟨(R u76 Z543 76),Z3330,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1333,Z4821,Z1333,Z1333⟩,⟨(R u98 Z1969 98),Z5584,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2768⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u106 Z2986 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z756,Z3651,Z756,Z756⟩,⟨Z1513,Z5188,Z1513,Z1513⟩,⟨(R u109 Z2122 109),Z5783,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z298,(R u109 Z3151 109),Z298,Z298⟩,⟨(R u20 Z1000 20),Z3881,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1588,Z5347,Z1588,Z1588⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z403,Z3277,Z403,Z403⟩,⟨(R u84 Z1209 84),Z4627,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1796,Z5482,Z1796,Z1796⟩,(R u113 Z2550 113)⟩,⟨⟨(R u76 Z603 76),Z3393,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1371,Z4863,Z1371,Z1371⟩,⟨Z2016,Z5641,Z2016,Z2016⟩,(R u55 Z2796 55)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3025,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z775,Z3756,Z775,Z775⟩,⟨Z1531,Z5224,Z1531,Z1531⟩,⟨Z2232,Z5813,Z2232,Z2232⟩⟩,⟨⟨Z329,Z3195,Z329,Z329⟩,⟨(R u84 Z1018 84),Z4127,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1604,Z5384,Z1604,Z1604⟩,(R u109 Z2421 109)⟩,⟨⟨(R u65 Z452 65),Z3295,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1259 u17 17),Z4754,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u98 Z1845 98),Z5510,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2626 u119 119)⟩,⟨⟨(R u109 Z659 109),Z3458,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1390,Z4894,Z1390,Z1390⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,(R u55 Z2848 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u49 Z2908 49),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z705,Z3530,Z705,Z705⟩,⟨(R u21 Z1449 21),Z5090,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2058,Z5739,Z2058,Z2058⟩⟩,⟨⟨Z261,Z3051,Z261,Z261⟩,⟨(R u76 Z808 76),Z3820,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1552,Z5286,Z1552,Z1552⟩,⟨(R u45 Z2311 45),Z5863,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z353,(R u55 Z3229 55),Z353,Z353⟩,⟨Z1117,Z4366,Z1117,Z1117⟩,⟨Z1646,Z5430,Z1646,Z1646⟩,(R Z2482 u108 108)⟩,⟨⟨Z525,Z3318,Z525,Z525⟩,⟨Z1317,Z4802,Z1317,Z1317⟩,⟨(R u98 Z1951 98),Z5560,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2751⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2959,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z724,Z3612,Z724,Z724⟩,⟨(R Z1499 u85 85),Z5160,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2074,Z5760,Z2074,Z2074⟩⟩,⟨⟨Z281,(R Z3101 u108 108),Z281,Z281⟩,⟨(R u113 (R u65 Z876 65) 113),Z3853,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1571,Z5319,Z1571,Z1571⟩,⟨(R u109 Z2327 109),Z5881,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z388,Z3265,Z388,Z388⟩,⟨(R u55 (R u21 Z1145 21) 55),Z4538,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5459,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u76 Z548 76),Z3372,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1338,Z4832,Z1338,Z1338⟩,⟨Z1984,Z5602,Z1984,Z1984⟩,Z2775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z760,Z3690,Z760,Z760⟩,⟨Z1517,Z5205,Z1517,Z1517⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5792,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩⟩,⟨⟨Z308,Z3169,Z308,Z308⟩,⟨(R u20 Z1006 20),Z3889,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1592,Z5359,Z1592,Z1592⟩,(R u109 Z2365 109)⟩,⟨⟨(R u1 Z408 1),Z3281,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1219 84),Z4638,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1800,Z5487,Z1800,Z1800⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3415,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1378,Z4871,Z1378,Z1378⟩,⟨(R Z2026 u119 119),Z5645,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u55 Z2806 55)⟩⟩,⟨⟨⟨Z194,Z3030,Z194,Z194⟩,⟨Z780,Z3763,Z780,Z780⟩,⟨Z1535,Z5241,Z1535,Z1535⟩,⟨(R Z2236 u108 108),Z5825,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z333,Z3199,Z333,Z333⟩,⟨(R u84 Z1022 84),Z4179,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1610,Z5389,Z1610,Z1610⟩,Z2433⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3301,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1264,Z4762,Z1264,Z1264⟩,⟨Z1851,Z5516,Z1851,Z1851⟩,(R u84 Z2667 84)⟩,⟨⟨Z665,Z3469,Z665,Z665⟩,⟨(R u20 Z1396 20),Z4898,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2042,Z5704,Z2042,Z2042⟩,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z685,Z3488,Z685,Z685⟩,⟨(R u84 Z1425 84),Z5058,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2047,Z5715,Z2047,Z2047⟩⟩,⟨⟨(R u65 Z225 65),Z3037,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z791,Z3771,Z791,Z791⟩,⟨Z1541,Z5265,Z1541,Z1541⟩,⟨(R u44 Z2247 44),Z5832,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z341,Z3204,Z341,Z341⟩,⟨(R (R u21 Z1047 21) u53 53),Z4270,(R (R u21 Z1047 21) u53 53),(R (R u21 Z1047 21) u53 53)⟩,⟨Z1630,Z5403,Z1630,Z1630⟩,(R u44 Z2453 44)⟩,⟨⟨(R u76 Z486 76),Z3307,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1285,Z4779,Z1285,Z1285⟩,⟨(R u45 Z1873 45),Z5526,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u84 Z2674 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2927 113),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z713,Z3560,Z713,Z713⟩,⟨Z1476,Z5103,Z1476,Z1476⟩,⟨Z2063,Z5746,Z2063,Z2063⟩⟩,⟨⟨Z266,(R u44 Z3064 44),Z266,Z266⟩,⟨(R u76 Z814 76),Z3825,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1557,Z5300,Z1557,Z1557⟩,⟨(R u109 Z2316 109),Z5868,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z369,Z3244,Z369,Z369⟩,⟨Z1122,Z4398,Z1122,Z1122⟩,⟨Z1654,Z5439,Z1654,Z1654⟩,(R Z2487 u108 108)⟩,⟨⟨(R Z535 u12 12),Z3323,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1322,Z4809,Z1322,Z1322⟩,⟨(R u98 Z1962 98),Z5575,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R Z2757 u53 53)⟩⟩,⟨⟨⟨Z88,(R Z2969 u42 42),Z88,Z88⟩,⟨Z746,Z3619,Z746,Z746⟩,⟨Z1505,Z5169,Z1505,Z1505⟩,⟨Z2079,Z5766,Z2079,Z2079⟩⟩,⟨⟨Z289,(R u109 Z3134 109),Z289,Z289⟩,⟨Z934,Z3861,Z934,Z934⟩,⟨Z1577,Z5327,Z1577,Z1577⟩,⟨(R u45 Z2338 45),Z5889,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z394,Z3270,Z394,Z394⟩,⟨(R (R Z1178 u85 85) u119 119),Z4570,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨Z1774,Z5464,Z1774,Z1774⟩,(R u113 Z2517 113)⟩,⟨⟨Z564,Z3380,Z564,Z564⟩,⟨Z1353,Z4854,Z1353,Z1353⟩,⟨(R u55 Z1996 55),Z5619,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2783⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3012,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z768,Z3725,Z768,Z768⟩,⟨Z1522,Z5214,Z1522,Z1522⟩,⟨(R u44 Z2197 44),Z5804,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z321,Z3182,Z321,Z321⟩,⟨(R u84 Z1011 84),Z3998,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1597,Z5368,Z1597,Z1597⟩,(R u45 Z2396 45)⟩,⟨⟨(R u65 Z437 65),Z3286,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1227 84),Z4683,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1813 u97 97),Z5499,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨(R u45 Z633 45),Z3424,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1383,Z4879,Z1383,Z1383⟩,⟨Z2031,Z5658,Z2031,Z2031⟩,(R u55 (R Z2811 u53 53) 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2889 u119 119),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z694,Z3517,Z694,Z694⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5074,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2051,Z5724,Z2051,Z2051⟩⟩,⟨⟨(R Z244 u85 85),Z3043,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z798 u12 12),Z3810,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1545,Z5272,Z1545,Z1545⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5854,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩⟩,⟨⟨Z346,Z3208,Z346,Z346⟩,⟨(R u21 Z1080 21),Z4294,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1636,Z5409,Z1636,Z1636⟩,Z2469⟩,⟨⟨(R u76 Z497 76),Z3311,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1291,Z4790,Z1291,Z1291⟩,⟨(R u109 Z1912 109),Z5530,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨⟨Z35,(R u113 Z2934 113),Z35,Z35⟩,⟨Z717,Z3599,Z717,Z717⟩,⟨Z1485,Z5123,Z1485,Z1485⟩,⟨Z2067,Z5751,Z2067,Z2067⟩⟩,⟨⟨Z270,Z3082,Z270,Z270⟩,⟨(R u76 Z820 76),Z3843,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1562,Z5305,Z1562,Z1562⟩,⟨(R u109 Z2320 109),Z5873,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z380,(R Z3258 u119 119),Z380,Z380⟩,⟨(R Z1126 u85 85),Z4454,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5450,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u76 Z539 76),Z3327,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1327,Z4817,Z1327,Z1327⟩,⟨Z1966,Z5581,Z1966,Z1966⟩,Z2762⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u106 Z2975 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z752,Z3645,Z752,Z752⟩,⟨Z1510,Z5183,Z1510,Z1510⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5776,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨Z295,(R u109 Z3145 109),Z295,Z295⟩,⟨Z988,Z3875,Z988,Z988⟩,⟨Z1581,Z5337,Z1581,Z1581⟩,(R u109 Z2358 109)⟩,⟨⟨Z400,Z3274,Z400,Z400⟩,⟨(R u20 Z1193 20),Z4607,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1788,Z5473,Z1788,Z1788⟩,(R u49 Z2527 49)⟩,⟨⟨(R u76 Z596 76),Z3386,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1366,Z4859,Z1366,Z1366⟩,⟨Z2008,Z5638,Z2008,Z2008⟩,(R u55 Z2792 55)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3022,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z772,Z3730,Z772,Z772⟩,⟨Z1526,Z5219,Z1526,Z1526⟩,⟨Z2229,Z5810,Z2229,Z2229⟩⟩,⟨⟨Z325,Z3189,Z325,Z325⟩,⟨(R u84 Z1015 84),Z4019,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1601,Z5372,Z1601,Z1601⟩,(R u109 Z2412 109)⟩,⟨⟨(R u65 Z446 65),Z3291,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1239,Z4706,Z1239,Z1239⟩,⟨Z1818,Z5505,Z1818,Z1818⟩,(R u113 Z2615 113)⟩,⟨⟨(R u109 Z653 109),Z3430,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1387,Z4890,Z1387,Z1387⟩,⟨Z2035,Z5662,Z2035,Z2035⟩,(R u55 Z2842 55)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z2893,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z700,Z3524,Z700,Z700⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5080,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2055,Z5729,Z2055,Z2055⟩⟩,⟨⟨Z258,Z3048,Z258,Z258⟩,⟨(R Z803 u12 12),Z3816,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1549,Z5281,Z1549,Z1549⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5859,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩⟩,⟨⟨Z350,(R u55 Z3216 55),Z350,Z350⟩,⟨Z1096,Z4339,Z1096,Z1096⟩,⟨Z1641,Z5416,Z1641,Z1641⟩,Z2476⟩,⟨⟨(R u106 Z505 106),Z3315,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1298,Z4796,Z1298,Z1298⟩,⟨Z1938,Z5545,Z1938,Z1938⟩,Z2748⟩⟩,⟨⟨⟨(R Z61 u34 34),Z2947,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z721,Z3608,Z721,Z721⟩,⟨Z1496,Z5147,Z1496,Z1496⟩,⟨Z2071,Z5756,Z2071,Z2071⟩⟩,⟨⟨Z275,Z3091,Z275,Z275⟩,⟨Z827,Z3849,Z827,Z827⟩,⟨Z1568,Z5315,Z1568,Z1568⟩,⟨(R u109 Z2324 109),Z5877,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z384,(R Z3262 u119 119),Z384,Z384⟩,⟨(R u55 (R u21 Z1133 21) 55),Z4494,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5455,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u76 Z544 76),Z3331,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1335,Z4823,Z1335,Z1335⟩,⟨Z1974,Z5592,Z1974,Z1974⟩,Z2770⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u106 Z2988 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z757,Z3671,Z757,Z757⟩,⟨Z1514,Z5189,Z1514,Z1514⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5784,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩⟩,⟨⟨Z299,Z3153,Z299,Z299⟩,⟨(R u20 Z1001 20),Z3882,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1589,Z5348,Z1589,Z1589⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z404,Z3278,Z404,Z404⟩,⟨(R u84 Z1213 84),Z4630,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1797,Z5483,Z1797,Z1797⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R u76 Z612 76),Z3395,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1373,Z4864,Z1373,Z1373⟩,⟨Z2021,Z5642,Z2021,Z2021⟩,(R u55 Z2797 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3026,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z776,Z3758,Z776,Z776⟩,⟨Z1532,Z5230,Z1532,Z1532⟩,⟨Z2233,Z5815,Z2233,Z2233⟩⟩,⟨⟨Z330,Z3196,Z330,Z330⟩,⟨(R u84 Z1019 84),Z4146,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1605,Z5386,Z1605,Z1605⟩,(R u109 Z2422 109)⟩,⟨⟨Z455,Z3296,Z455,Z455⟩,⟨(R Z1260 u17 17),Z4756,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u98 Z1847 98),Z5512,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u109 Z660 109),Z3460,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1391,Z4895,Z1391,Z1391⟩,⟨Z2039,Z5698,Z2039,Z2039⟩,(R u55 Z2849 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u49 Z2911 49),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z708,Z3553,Z708,Z708⟩,⟨(R u21 Z1452 21),Z5091,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2059,Z5741,Z2059,Z2059⟩⟩,⟨⟨Z262,Z3052,Z262,Z262⟩,⟨(R u76 Z809 76),Z3821,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1553,Z5288,Z1553,Z1553⟩,⟨(R u45 Z2312 45),Z5864,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z355,Z3234,Z355,Z355⟩,⟨Z1118,Z4367,Z1118,Z1118⟩,⟨Z1647,Z5434,Z1647,Z1647⟩,(R Z2483 u108 108)⟩,⟨⟨Z529,Z3319,Z529,Z529⟩,⟨Z1318,Z4803,Z1318,Z1318⟩,⟨Z1953,Z5561,Z1953,Z1953⟩,Z2753⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z2961,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z729,Z3613,Z729,Z729⟩,⟨Z1500,Z5161,Z1500,Z1500⟩,⟨Z2075,Z5762,Z2075,Z2075⟩⟩,⟨⟨Z282,(R Z3102 u108 108),Z282,Z282⟩,⟨(R u20 Z895 20),Z3854,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1572,Z5322,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z5883,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z389,Z3266,Z389,Z389⟩,⟨(R u55 Z1149 55),Z4543,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5460,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u113 Z2511 113)⟩,⟨⟨Z550,Z3373,Z550,Z550⟩,⟨Z1340,Z4833,Z1340,Z1340⟩,⟨(R u55 Z1985 55),Z5603,(R u55 Z1985 55),(R u55 Z1985 55)⟩,Z2776⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2999,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z761,Z3691,Z761,Z761⟩,⟨Z1518,Z5208,Z1518,Z1518⟩,⟨(R u106 Z2181 106),Z5793,(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨Z309,Z3171,Z309,Z309⟩,⟨(R u84 Z1007 84),Z3890,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1593,Z5363,Z1593,Z1593⟩,Z2382⟩,⟨⟨(R u1 Z414 1),Z3282,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1220 84),Z4643,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1808,Z5494,Z1808,Z1808⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3417,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1379,Z4872,Z1379,Z1379⟩,⟨(R Z2027 u119 119),Z5646,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u55 Z2807 55)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3031,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z781,Z3764,Z781,Z781⟩,⟨Z1536,Z5242,Z1536,Z1536⟩,⟨(R Z2237 u108 108),Z5826,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z334,Z3200,Z334,Z334⟩,⟨(R u21 Z1025 21),Z4194,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1616,Z5391,Z1616,Z1616⟩,Z2435⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3302,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1267,Z4763,Z1267,Z1267⟩,⟨(R u98 Z1856 98),Z5518,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u84 Z2669 84)⟩,⟨⟨Z671,Z3470,Z671,Z671⟩,⟨(R u20 Z1399 20),Z4899,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2043,Z5708,Z2043,Z2043⟩,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z688,Z3508,Z688,Z688⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5062,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2048,Z5720,Z2048,Z2048⟩⟩,⟨⟨(R u65 Z227 65),Z3038,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z792,Z3773,Z792,Z792⟩,⟨Z1542,Z5266,Z1542,Z1542⟩,⟨(R u44 Z2248 44),Z5834,(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨Z342,Z3205,Z342,Z342⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),Z4271,(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨Z1633,Z5404,Z1633,Z1633⟩,(R u44 Z2454 44)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3308,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1286,Z4781,Z1286,Z1286⟩,⟨(R u109 Z1899 109),Z5527,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2928 113),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,Z3561,Z714,Z714⟩,⟨Z1477,Z5110,Z1477,Z1477⟩,⟨Z2064,Z5748,Z2064,Z2064⟩⟩,⟨⟨Z267,Z3065,Z267,Z267⟩,⟨(R u76 Z815 76),Z3829,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1559,Z5302,Z1559,Z1559⟩,⟨(R u109 Z2317 109),Z5869,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z374,Z3247,Z374,Z374⟩,⟨(R Z1123 u85 85),Z4402,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1655,Z5442,Z1655,Z1655⟩,(R u49 Z2490 49)⟩,⟨⟨(R Z536 u12 12),Z3324,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1323,Z4810,Z1323,Z1323⟩,⟨(R u98 Z1963 98),Z5577,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z2758 u53 53)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2970 u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z748,Z3620,Z748,Z748⟩,⟨Z1506,Z5178,Z1506,Z1506⟩,⟨Z2080,Z5767,Z2080,Z2080⟩⟩,⟨⟨Z291,(R u109 Z3139 109),Z291,Z291⟩,⟨(R u84 Z967 84),Z3866,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1578,Z5328,Z1578,Z1578⟩,⟨(R u45 Z2339 45),Z5890,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z395,Z3271,Z395,Z395⟩,⟨(R (R Z1179 u85 85) u119 119),Z4574,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z1783,Z5465,Z1783,Z1783⟩,(R u113 Z2519 113)⟩,⟨⟨(R u76 Z592 76),Z3382,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1354,Z4855,Z1354,Z1354⟩,⟨Z1999,Z5621,Z1999,Z1999⟩,Z2784⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3018,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z769,Z3726,Z769,Z769⟩,⟨Z1523,Z5216,Z1523,Z1523⟩,⟨(R u44 Z2198 44),Z5806,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z322,Z3185,Z322,Z322⟩,⟨(R u84 Z1012 84),Z3999,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1598,Z5369,Z1598,Z1598⟩,(R u109 Z2409 109)⟩,⟨⟨(R u65 Z440 65),Z3287,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1232,Z4694,Z1232,Z1232⟩,⟨(R Z1814 u97 97),Z5500,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u45 Z634 45),Z3425,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1384,Z4880,Z1384,Z1384⟩,⟨Z2032,Z5659,Z2032,Z2032⟩,(R u55 Z2812 55)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2890 u119 119),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z695,Z3519,Z695,Z695⟩,⟨(R u84 Z1435 84),Z5075,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2052,Z5726,Z2052,Z2052⟩⟩,⟨⟨Z247,Z3044,Z247,Z247⟩,⟨(R Z799 u12 12),Z3811,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1546,Z5273,Z1546,Z1546⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z5855,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩⟩,⟨⟨Z347,Z3209,Z347,Z347⟩,⟨(R u21 Z1084 21),Z4318,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1638,Z5412,Z1638,Z1638⟩,Z2470⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3312,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1294,Z4791,Z1294,Z1294⟩,⟨(R u109 Z1917 109),Z5540,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2734⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2937 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z718,Z3601,Z718,Z718⟩,⟨Z1486,Z5124,Z1486,Z1486⟩,⟨Z2068,Z5752,Z2068,Z2068⟩⟩,⟨⟨Z271,Z3083,Z271,Z271⟩,⟨(R u76 Z821 76),Z3845,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1563,Z5308,Z1563,Z1563⟩,⟨(R u109 Z2321 109),Z5874,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z381,(R Z3259 u119 119),Z381,Z381⟩,⟨(R Z1127 u85 85),Z4455,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5451,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u49 Z2497 49)⟩,⟨⟨(R u76 Z541 76),Z3328,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1331,Z4818,Z1331,Z1331⟩,⟨(R u98 Z1967 98),Z5582,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2763⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u106 Z2978 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z753,Z3647,Z753,Z753⟩,⟨Z1511,Z5184,Z1511,Z1511⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5779,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨Z296,(R u109 Z3147 109),Z296,Z296⟩,⟨(R u20 Z994 20),Z3879,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1584,Z5341,Z1584,Z1584⟩,(R u109 Z2359 109)⟩,⟨⟨Z401,Z3275,Z401,Z401⟩,⟨(R u20 Z1199 20),Z4611,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1789,Z5477,Z1789,Z1789⟩,(R Z2548 u34 34)⟩,⟨⟨(R u76 Z597 76),Z3388,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1368,Z4860,Z1368,Z1368⟩,⟨Z2010,Z5639,Z2010,Z2010⟩,(R u55 Z2794 55)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3023,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z773,Z3732,Z773,Z773⟩,⟨Z1527,Z5220,Z1527,Z1527⟩,⟨Z2230,Z5811,Z2230,Z2230⟩⟩,⟨⟨Z326,Z3191,Z326,Z326⟩,⟨(R u84 Z1016 84),Z4030,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1602,Z5374,Z1602,Z1602⟩,(R u109 Z2419 109)⟩,⟨⟨(R u65 Z447 65),Z3292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1256 u17 17),Z4718,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u44 Z1823 44),Z5507,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u109 Z654 109),Z3452,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1388,Z4892,Z1388,Z1388⟩,⟨Z2036,Z5667,Z2036,Z2036⟩,(R u55 Z2843 55)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2895 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z702,Z3525,Z702,Z702⟩,⟨Z1447,Z5085,Z1447,Z1447⟩,⟨Z2056,Z5730,Z2056,Z2056⟩⟩,⟨⟨Z259,Z3049,Z259,Z259⟩,⟨(R u76 Z804 76),Z3817,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1550,Z5282,Z1550,Z1550⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z5860,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩⟩,⟨⟨Z351,Z3218,Z351,Z351⟩,⟨Z1102,Z4350,Z1102,Z1102⟩,⟨Z1642,Z5419,Z1642,Z1642⟩,Z2477⟩,⟨⟨Z512,Z3316,Z512,Z512⟩,⟨Z1307,Z4800,Z1307,Z1307⟩,⟨Z1940,Z5551,Z1940,Z1940⟩,Z2749⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2950,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z722,Z3609,Z722,Z722⟩,⟨(R Z1497 u85 85),Z5149,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2072,Z5757,Z2072,Z2072⟩⟩,⟨⟨Z276,(R Z3099 u108 108),Z276,Z276⟩,⟨(R u113 (R u65 Z866 65) 113),Z3850,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1569,Z5316,Z1569,Z1569⟩,⟨(R u109 Z2325 109),Z5879,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z386,(R Z3263 u119 119),Z386,Z386⟩,⟨(R u21 Z1143 21),Z4523,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5456,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z545 76),Z3337,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1336,Z4826,Z1336,Z1336⟩,⟨Z1977,Z5594,Z1977,Z1977⟩,Z2772⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u106 Z2989 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z758,Z3680,Z758,Z758⟩,⟨Z1515,Z5195,Z1515,Z1515⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5785,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩⟩,⟨⟨Z300,Z3158,Z300,Z300⟩,⟨(R u20 Z1003 20),Z3887,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1590,Z5349,Z1590,Z1590⟩,(R u109 Z2363 109)⟩,⟨⟨Z405,Z3279,Z405,Z405⟩,⟨(R u84 Z1214 84),Z4634,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1798,Z5484,Z1798,Z1798⟩,(R u113 Z2553 113)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3412,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1374,Z4868,Z1374,Z1374⟩,⟨(R Z2024 u119 119),Z5643,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u55 Z2804 55)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3028,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z777,Z3759,Z777,Z777⟩,⟨Z1533,Z5233,Z1533,Z1533⟩,⟨Z2234,Z5823,Z2234,Z2234⟩⟩,⟨⟨Z331,Z3197,Z331,Z331⟩,⟨(R u84 Z1020 84),Z4159,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1606,Z5387,Z1606,Z1606⟩,(R u109 Z2423 109)⟩,⟨⟨Z459,Z3297,Z459,Z459⟩,⟨(R Z1261 u17 17),Z4758,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u98 Z1848 98),Z5513,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u84 Z2663 84)⟩,⟨⟨(R u109 Z663 109),Z3465,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1392,Z4896,Z1392,Z1392⟩,⟨Z2040,Z5700,Z2040,Z2040⟩,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2913 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z709,Z3555,Z709,Z709⟩,⟨(R u21 Z1458 21),Z5097,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2060,Z5743,Z2060,Z2060⟩⟩,⟨⟨Z263,Z3053,Z263,Z263⟩,⟨(R u76 Z810 76),Z3822,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1554,Z5290,Z1554,Z1554⟩,⟨(R u109 Z2313 109),Z5865,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z357,Z3238,Z357,Z357⟩,⟨Z1119,Z4370,Z1119,Z1119⟩,⟨Z1648,Z5435,Z1648,Z1648⟩,(R Z2484 u108 108)⟩,⟨⟨Z531,Z3320,Z531,Z531⟩,⟨Z1319,Z4804,Z1319,Z1319⟩,⟨(R u98 Z1956 98),Z5562,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2964,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z730,Z3614,Z730,Z730⟩,⟨Z1502,Z5162,Z1502,Z1502⟩,⟨Z2076,Z5763,Z2076,Z2076⟩⟩,⟨⟨Z285,(R Z3103 u108 108),Z285,Z285⟩,⟨(R Z908 u17 17),Z3855,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1573,Z5324,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z5884,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z390,Z3267,Z390,Z390⟩,⟨Z1163,Z4546,Z1163,Z1163⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,(R u113 Z2512 113)⟩,⟨⟨Z551,Z3375,Z551,Z551⟩,⟨Z1341,Z4835,Z1341,Z1341⟩,⟨(R u55 Z1987 55),Z5604,(R u55 Z1987 55),(R u55 Z1987 55)⟩,Z2780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3005,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z762,Z3692,Z762,Z762⟩,⟨Z1519,Z5211,Z1519,Z1519⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5794,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩⟩,⟨⟨Z310,Z3173,Z310,Z310⟩,⟨(R u84 Z1008 84),Z3959,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1594,Z5364,Z1594,Z1594⟩,(R u45 Z2383 45)⟩,⟨⟨(R u1 Z417 1),Z3283,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u84 Z1221 84),Z4678,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1809,Z5495,Z1809,Z1809⟩,Z2575⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3418,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1380,Z4873,Z1380,Z1380⟩,⟨(R Z2028 u119 119),Z5647,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u55 (R Z2808 u53 53) 55)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3032,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z785,Z3765,Z785,Z785⟩,⟨Z1537,Z5243,Z1537,Z1537⟩,⟨(R Z2238 u108 108),Z5827,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z335,Z3201,Z335,Z335⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4195,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1622,Z5392,Z1622,Z1622⟩,(R u44 Z2440 44)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3303,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1273,Z4765,Z1273,Z1273⟩,⟨(R u98 Z1857 98),Z5519,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u84 Z2670 84)⟩,⟨⟨Z676,Z3471,Z676,Z676⟩,⟨(R u20 Z1403 20),Z4900,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2044,Z5709,Z2044,Z2044⟩,Z2880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529061 ok529061)
