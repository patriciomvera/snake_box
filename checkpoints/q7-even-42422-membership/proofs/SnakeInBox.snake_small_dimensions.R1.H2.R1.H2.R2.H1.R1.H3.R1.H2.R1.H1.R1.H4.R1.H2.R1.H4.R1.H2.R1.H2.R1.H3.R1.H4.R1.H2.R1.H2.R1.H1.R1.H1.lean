import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s530017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134986279256850448) (lf 57349) (lf 57349)) (lf 1515685) (lf 1035941177349128326) (lf 16980598971)) (node (node (lf 86321394720907) (lf 86869472444446) (lf 86321394720907) (lf 86321394720907)) (lf 8929043885775664726162) (lf 114912858316945) (lf 141304358904001)) (node (node (lf 7674638256168252850316) (lf 95665565466670) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105016045559963) (lf 8929278100447367282850) (lf 3326269)) (node (node (lf 103914386186389) (lf 9372081002112122585152) (lf 103914386186389) (lf 103914386186389)) (lf 96114251527134608856891422) (lf 15503843503) (lf 864785697394393132))) (node (node (node (lf 1204363) (lf 927827290380369948) (lf 1204363) (lf 1204363)) (lf 1342130966965354506) (lf 130306155323533) (lf 141304224653501)) (node (node (lf 7527046286980976582788) (lf 8855274919476792344620) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 134702322573461) (lf 65426780905495) (lf 3326211)) (node (node (lf 10182836931262867980292) (lf 864791190456238134) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 33538661785629) (lf 1892551) (lf 3211591)) (node (node (lf 34636696838159) (lf 139646433230920) (lf 34636696838159) (lf 34636696838159)) (lf 9371810785588483047582) (lf 17248952529) (lf 13087014984))) (node (node (node (lf 4764852231) (lf 7084333437505344225310) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 13893197967) (lf 141304358953151)) (node (node (lf 113811198697611) (lf 7600977387255553949740) (lf 113811198697611) (lf 113811198697611)) (lf 135802102669491) (lf 9224371956932425629850) (lf 3227925)) (node (node (lf 10256777044239291965446) (lf 102261024423994) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 139100906021037) (lf 68727060930605) (lf 3342691)) (node (node (lf 8191210140627843104910) (lf 1080977168320561230) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557105825) (lf 16309182643) (lf 774698307187736592))) (node (node (node (lf 9597722763) (lf 864777997927317534) (lf 9597722763) (lf 9597722763)) (lf 12953460881) (lf 62127843418185) (lf 70927023808577)) (node (node (lf 97316511015053) (lf 8855301942174068244526) (lf 97316511015053) (lf 97316511015053)) (lf 9076653869361651925142) (lf 876647) (lf 3195179)) (node (node (lf 10671595675) (lf 8855355995265201438784) (lf 10671595675) (lf 10671595675)) (lf 35738356244535) (lf 8855504637150434525356) (lf 3162487)) (node (node (lf 10805813393) (lf 1310752) (lf 10805813393) (lf 10805813393)) (lf 178127595208708) (lf 69826975031351) (lf 9298023783451228373008)))) (node (node (node (node (lf 155655) (lf 9372026932528314974224) (lf 155655) (lf 155655)) (lf 1515657) (lf 13893197963) (lf 70926889558125)) (node (node (lf 112709673787525) (lf 1144001175227400222) (lf 112709673787525) (lf 112709673787525)) (lf 33538661834773) (lf 1080978823360118928) (lf 141304291786944)) (node (node (lf 3422724115) (lf 9372026949020989390894) (lf 3422724115) (lf 3422724115)) (lf 105015911276699) (lf 958565) (lf 3277119)) (node (node (lf 103914386137229) (lf 1080976068271767624) (lf 103914386137229) (lf 103914386137229)) (lf 106115691405487) (lf 1080992568866095278) (lf 107214866546746))) (node (node (node (lf 1597587) (lf 7600977378459460927516) (lf 1597587) (lf 1597587)) (lf 4094009357) (lf 1062963875027697804) (lf 139104664395965)) (node (node (lf 81604190059559036492267526) (lf 7600923344060025405484) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 6936804533563976614036) (lf 2056413) (lf 3244301)) (node (node (lf 10182836931262867980292) (lf 918834385984782390) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 95509714830349899919687724) (lf 7584161865) (lf 3342663)) (node (node (lf 88521357582479) (lf 927853679867445324) (lf 88521357582479) (lf 88521357582479)) (lf 70922862583869) (lf 1990771) (lf 1080977171206242382))) (node (node (node (lf 10134610055) (lf 783713203023888414) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 8191291231262545068174) (lf 140204578889919)) (node (node (lf 7600770206283894702214) (lf 94566053838892) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 105015642841255) (lf 14832738461) (lf 3162391)) (node (node (lf 12282224791) (lf 1144016568389910586) (lf 12282224791) (lf 12282224791)) (lf 139101174472885) (lf 110016382146554406048989228) (lf 3260781)) (node (node (lf 53328528793629) (lf 131949449314400) (lf 53328528793629) (lf 53328528793629)) (lf 9445602264933595545760) (lf 112434676557187077582389300) (lf 6862972500923845558288))) (node (node (node (lf 13624270987) (lf 86867861635102) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 62127843418129) (lf 70926889590897)) (node (node (lf 114909770817679) (lf 918829986596061230) (lf 114909770817679) (lf 114909770817679)) (lf 12416639157) (lf 1892581) (lf 3326251)) (node (node (lf 10671579275) (lf 9298086860234290741312) (lf 10671579275) (lf 10671579275)) (lf 35738356146207) (lf 16175161551) (lf 3277175)) (node (node (lf 1368227) (lf 1622086) (lf 1368227) (lf 1368227)) (lf 43435608825863) (lf 113038991888536552793096246) (lf 79170609152016)))) (node (node (node (node (lf 1138821) (lf 774704902646890524) (lf 1138821) (lf 1138821)) (lf 3154485259) (lf 5436448781) (lf 141304224768237)) (node (node (lf 112710479093893) (lf 7600842279266732589100) (lf 112710479093893) (lf 112710479093893)) (lf 103916265447603) (lf 1990867) (lf 3195139)) (node (node (lf 12013707411) (lf 9298023803242437673012) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029082) (lf 15906676901) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 113256140750920) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691307167) (lf 1974385) (lf 107215269396544))) (node (node (node (lf 106501) (lf 927827293198991388) (lf 106501) (lf 106501)) (lf 103915728511117) (lf 1695823) (lf 9445872513900345000124)) (node (node (lf 81605370723245044590043142) (lf 864785694508711980) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 9002857885867424645268) (lf 2056415) (lf 3162383)) (node (node (lf 1482901) (lf 1144014369366736950) (lf 1482901) (lf 1482901)) (lf 95509714830349899516968988) (lf 893035) (lf 3260753)) (node (node (lf 87421577519247) (lf 1080976068808933452) (lf 87421577519247) (lf 87421577519247)) (lf 106115691421857) (lf 16577896691) (lf 1144046257687216240))) (node (node (node (lf 13356032135) (lf 9371729702649489375262) (lf 13356032135) (lf 13356032135)) (lf 7583703057) (lf 62127843434573) (lf 17114587327)) (node (node (lf 7600842271574514024582) (lf 9372026947921477763116) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 135801968418983) (lf 17114587295) (lf 3293463)) (node (node (lf 1319063) (lf 9372026955618059157562) (lf 1319063) (lf 1319063)) (lf 139100905906333) (lf 139104396091621) (lf 3457393)) (node (node (lf 87046201075363972919820304) (lf 139646433427552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1630403) (lf 16980549861) (lf 9371729694952907980816))) (node (node (node (lf 42333143965709) (lf 918821191845249054) (lf 42333143965709) (lf 42333143965709)) (lf 11289920815357227335731) (lf 62128917192721) (lf 70926889394241)) (node (node (lf 97317584773261) (lf 1144009971320029230) (lf 97317584773261) (lf 97317584773261)) (lf 1515701) (lf 1925351) (lf 3277107)) (node (node (lf 1286173) (lf 105561170116672) (lf 1286173) (lf 1286173)) (lf 69823216705583) (lf 16175128751) (lf 3187075)) (node (node (lf 12282355879) (lf 2015350) (lf 12282355879) (lf 12282355879)) (lf 12027736546106405347334) (lf 139654554599654) (lf 1143993478645612560)))) (node (node (node (node (lf 1138823) (lf 9297933718055750565916) (lf 1138823) (lf 1138823)) (lf 3959808011) (lf 114912724082829) (lf 139105067180221)) (node (node (lf 7526974222789667537028) (lf 7084360466799689891884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 103915996995733) (lf 1810581) (lf 3260675)) (node (node (lf 12013756563) (lf 1080962874132398132) (lf 12013756563) (lf 12013756563)) (lf 33539064504349) (lf 7047274567) (lf 3260741)) (node (node (lf 1302559) (lf 1144027563506122824) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 17248952557) (lf 113260637044808))) (node (node (node (lf 11074117765) (lf 1144000075715575836) (lf 11074117765) (lf 11074117765)) (lf 130304812884133) (lf 114912858267791) (lf 2089087)) (node (node (lf 96217938927759) (lf 927836086473392172) (lf 96217938927759) (lf 96217938927759)) (lf 65424633258007) (lf 1728667) (lf 3293455)) (node (node (lf 10256632915856606773254) (lf 864793389479493690) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 139101174472891) (lf 2056427) (lf 3195235)) (node (node (lf 122608365592727) (lf 1080977167783559246) (lf 122608365592727) (lf 122608365592727)) (lf 141300197744817) (lf 16846348531) (lf 6420241635954756255760))) (node (node (node (lf 1138699) (lf 864777994706092062) (lf 1138699) (lf 1138699)) (lf 16174686383) (lf 62128917192783) (lf 70927023841377)) (node (node (lf 44532435656719) (lf 9371783754641110941742) (lf 44532435656719) (lf 44532435656719)) (lf 135802505322647) (lf 12987084341976316379168) (lf 3244321)) (node (node (lf 1515669) (lf 1080969471201968192) (lf 1515669) (lf 1515669)) (lf 9298023808194401632412) (lf 139104127590605) (lf 3228021)) (node (node (lf 106113677910173) (lf 1146892) (lf 106113677910173) (lf 106113677910173)) (lf 178127595208776) (lf 2023543) (lf 7527136352371890192400))) (node (node (node (lf 81000834017446539126980612) (lf 8855364983772758523934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 102816619602099) (lf 101553901350691461298487312) (lf 70926084087873)) (node (node (lf 114910844690577) (lf 927837187193028654) (lf 114910844690577) (lf 114910844690577)) (lf 4228358203) (lf 1925315) (lf 3195197)) (node (node (lf 33537050976269) (lf 9298239982621621616704) (lf 33537050976269) (lf 33537050976269)) (lf 69823216672799) (lf 17114685647) (lf 878307490923020316)) (node (lf 1450151) (lf 126457663250626) (lf 1144050111280365750) (lf 8855364976076177129488))))) (node (node (node (node (node (lf 90117) (lf 1143993478645809168) (lf 90117) (lf 90117)) (lf 1515697) (lf 5436416071) (lf 17114816699)) (node (node (lf 112709673787531) (lf 1144001175227203614) (lf 112709673787531) (lf 112709673787531)) (lf 8929061900174174208146) (lf 132505178595473) (lf 141304291885296)) (node (node (lf 7674638256168252850312) (lf 1135002771931267118) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 138001528627387) (lf 1876069) (lf 3162431)) (node (node (lf 103914386186381) (lf 927853678659469384) (lf 103914386186381) (lf 103914386186381)) (lf 96114251527134608856825886) (lf 17114456239) (lf 878307491996762156))) (node (node (node (lf 1335435) (lf 85768350007324) (lf 1335435) (lf 1335435)) (lf 1342130966965370890) (lf 130306960629901) (lf 141304224522429)) (node (node (lf 1171471) (lf 9297996777246626889772) (lf 1171471) (lf 1171471)) (lf 134702859493557) (lf 778333) (lf 3350935)) (node (node (lf 1243008891726479364) (lf 9298023804341949300790) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 68723570810925) (lf 1892519) (lf 3227975)) (node (node (lf 88521357615255) (lf 131949449314376) (lf 88521357615255) (lf 88521357615255)) (lf 9371806279240076607646) (lf 16174948529) (lf 13087211592))) (node (node (node (lf 4764917767) (lf 783713201413275678) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 14966972615) (lf 17249067231)) (node (node (lf 96217938911367) (lf 918828888426643500) (lf 96217938911367) (lf 96217938911367)) (lf 105015777091735) (lf 1810637) (lf 3277077)) (node (node (lf 84023517546408279781031942) (lf 1080966172667084858) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100906021021) (lf 68726792233005) (lf 3178861)) (node (node (lf 8191210140627843072142) (lf 9372026966613175435342) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 141300197728417) (lf 2007157) (lf 8855211853688846254096))) (node (node (node (lf 10403029131) (lf 9298023791147809767454) (lf 10403029131) (lf 10403029131)) (lf 16174817457) (lf 44535388905489) (lf 70927023743073)) (node (node (lf 114908697059469) (lf 864786794020339758) (lf 114908697059469) (lf 114908697059469)) (lf 9076653869361651826838) (lf 942183) (lf 3244331)) (node (node (lf 10537361555) (lf 927847082797678656) (lf 10537361555) (lf 10537361555)) (lf 35738356244527) (lf 9298240007368015970476) (lf 3211639)) (node (node (lf 106113677893777) (lf 1458226) (lf 106113677893777) (lf 106113677893777)) (lf 1630279) (lf 113039213253971786519593046) (lf 9371810759746200797200)))) (node (node (node (node (lf 155659) (lf 7084261378811794538524) (lf 155659) (lf 155659)) (lf 1908921) (lf 8634004080183119200394) (lf 70926889558077)) (node (node (lf 95118293082253) (lf 6862972516317008347180) (lf 95118293082253) (lf 95118293082253)) (lf 64325524299827) (lf 1080978823360118928) (lf 141304157569216)) (node (node (lf 3422740499) (lf 1135002771931463726) (lf 3422740499) (lf 3422740499)) (lf 138001528610995) (lf 15906709733) (lf 3326271)) (node (node (lf 121506572181645) (lf 112158239719496) (lf 121506572181645) (lf 121506572181645)) (lf 106115691405471) (lf 1144046262452601006) (lf 105564055601216))) (node (node (node (lf 7158066364012550996100) (lf 918820092333621276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7315365933) (lf 8707854109071898132620) (lf 139104127525053)) (node (node (lf 81605370651179753903570950) (lf 864785692227010604) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 9002857885867424759972) (lf 1810587) (lf 3260685)) (node (node (lf 1243022086335799300) (lf 927841585239539766) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 95509714830349899919687708) (lf 16175145189) (lf 3178833)) (node (node (lf 105014166282391) (lf 8855365009061525962828) (lf 105014166282391) (lf 105014166282391)) (lf 70922862583841) (lf 7986913395) (lf 1080977173353726030))) (node (node (node (lf 11208351879) (lf 8855220868584682405918) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 1712209) (lf 17114816703)) (node (node (lf 7600842263877932630150) (lf 1135001672419639340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 105015642841239) (lf 16980353181) (lf 3211543)) (node (node (lf 819742003734659206) (lf 1080966172667281466) (lf 819742003734659206) (lf 819742003734659206)) (lf 106115557073053) (lf 110016824868412175078228012) (lf 3309933)) (node (node (lf 53330676293661) (lf 1135039055815114848) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595480224) (lf 13724918087124272316468) (lf 7084333429808762830864))) (node (node (node (lf 1155085) (lf 1080950779504295966) (lf 1155085) (lf 1155085)) (lf 32439284441139) (lf 62128917192777) (lf 70926889590881)) (node (node (lf 114910844559503) (lf 927837185985019950) (lf 114910844559503) (lf 114910844559503)) (lf 12953526455) (lf 1925349) (lf 3162419)) (node (node (lf 12550660251) (lf 9371873836529263165504) (lf 12550660251) (lf 12550660251)) (lf 34638576148511) (lf 16175161519) (lf 3309943)) (node (node (lf 1466531) (lf 1704016) (lf 1466531) (lf 1466531)) (lf 56630687899719) (lf 113039213253971785714155574) (lf 79171280240656)))) (node (node (node (node (lf 1204357) (lf 7600833263271384809500) (lf 1204357) (lf 1204357)) (lf 7181033517) (lf 59928820162573) (lf 141304224768189)) (node (node (lf 112711552835717) (lf 783720899605282860) (lf 112711552835717) (lf 112711552835717)) (lf 101716973740181) (lf 2007251) (lf 3219847)) (node (node (lf 14161191059) (lf 9371810779537410097204) (lf 14161191059) (lf 14161191059)) (lf 1126004373065261210) (lf 16443547813) (lf 3178821)) (node (node (lf 8117414157133615939732) (lf 1080977167783411784) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 70926084186193) (lf 1144019869408149568))) (node (node (node (lf 172037) (lf 9298086840443081441308) (lf 172037) (lf 172037)) (lf 130304812916909) (lf 44535523106831) (lf 9445872513899808129212)) (node (node (lf 81605370723245044522893318) (lf 9298023798844391161900) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1499191) (lf 1826971) (lf 3211535)) (node (node (lf 1237015) (lf 9372026953419035902006) (lf 1237015) (lf 1237015)) (lf 106115557187765) (lf 1941739) (lf 3318163)) (node (node (lf 105014032031887) (lf 1144026463994839116) (lf 105014032031887) (lf 105014032031887)) (lf 141300197744829) (lf 16846332147) (lf 1144046259834699888))) (node (node (node (lf 7305658333200028598407) (lf 7084369466302363254814) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702701) (lf 44535523155985) (lf 9445881521099733975230)) (node (node (lf 1187857) (lf 9371765740242601426990) (lf 1187857) (lf 1187857)) (lf 135801968418967) (lf 139652943691934) (lf 3326231)) (node (node (lf 1515671) (lf 918839882200711232) (lf 1515671) (lf 1515671)) (lf 7084401006900703232156) (lf 132507057823949) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 1144052852273938528) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1663171) (lf 16980549813) (lf 837748700360425488))) (node (node (node (lf 42334217707533) (lf 8855355976573503766558) (lf 42334217707533) (lf 42334217707533)) (lf 11289920813158069854226) (lf 101553901350691461298487368) (lf 70926621089889)) (node (node (lf 114909770817677) (lf 918829987938271278) (lf 114909770817677) (lf 114909770817677)) (lf 1581241) (lf 1990887) (lf 3309875)) (node (node (lf 18143888187405) (lf 1135012667535917120) (lf 18143888187405) (lf 18143888187405)) (lf 69823216705567) (lf 17114734799) (lf 3219847)) (node (node (lf 11745419399) (lf 2097280) (lf 11745419399) (lf 11745419399)) (lf 12027736550504451858438) (lf 139654554599606) (lf 918813495263854608)))) (node (node (node (node (lf 1204359) (lf 864776895194464284) (lf 1204359) (lf 1204359)) (lf 1342104577880981514) (lf 130305886871693) (lf 141304224719085)) (node (node (lf 7527046280383705464964) (lf 7084369473998944649260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 134702859460787) (lf 2007189) (lf 3285391)) (node (node (lf 14161436819) (lf 98964100350004) (lf 14161436819) (lf 14161436819)) (lf 35738221977645) (lf 7986798663) (lf 3293509)) (node (node (lf 18144022421519) (lf 131948912312392) (lf 18144022421519) (lf 18144022421519)) (lf 140200551833759) (lf 16175177937) (lf 113262784528456))) (node (node (node (lf 11074183301) (lf 9372026939125384740892) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 14966989007) (lf 70927023792191)) (node (node (lf 113810124972175) (lf 94564443029548) (lf 113810124972175) (lf 113810124972175)) (lf 65425170161687) (lf 2056395) (lf 3326223)) (node (node (lf 10256777031044682629126) (lf 8855301948771138011194) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916399665325) (lf 1925323) (lf 3228003)) (node (node (lf 7010483411371519295630) (lf 113257751511118) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197744801) (lf 16577880275) (lf 7084324422609508073488))) (node (node (node (lf 1006739467) (lf 7600923336363444011038) (lf 1006739467) (lf 1006739467)) (lf 12953460909) (lf 53331750412305) (lf 70927023841345)) (node (node (lf 44532435656717) (lf 7527136368864564609070) (lf 44532435656717) (lf 44532435656717)) (lf 135801968320663) (lf 843877) (lf 3293473)) (node (node (lf 1319049) (lf 1135012667535720512) (lf 1319049) (lf 1319049)) (lf 9298010295745849426076) (lf 139104127393965) (lf 3277173)) (node (node (lf 10805829777) (lf 1163278) (lf 10805829777) (lf 10805829777)) (lf 178125984563204) (lf 66528440377431) (lf 7600923328666862616592))) (node (node (node (lf 81000834017453136398098442) (lf 9298086841542593069086) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 133602945179827) (lf 101553901350691461298454544) (lf 116061638510497148659564608)) (node (node (lf 6493974569610265067656) (lf 8855364992568851546158) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094124083) (lf 1925283) (lf 3244349)) (node (node (lf 88521223397517) (lf 9372026958916594040896) (lf 88521223397517) (lf 88521223397517)) (lf 69823216607263) (lf 17114685615) (lf 878307491057238046)) (node (lf 1515687) (lf 113263053914246) (lf 70926621139061) (lf 9298086833846011674640))))) (node (node (node (node (node (lf 155653) (lf 1080943083460100112) (lf 155653) (lf 155653)) (lf 1450121) (lf 13893214411) (lf 9372081034555501134010)) (node (node (lf 86321394720901) (lf 1080950780041494558) (lf 86321394720901) (lf 86321394720901)) (lf 8929061901273685835922) (lf 131955422773452) (lf 141304291885248)) (node (node (lf 1204243) (lf 1144009971320225838) (lf 1204243) (lf 1204243)) (lf 103916399648923) (lf 7852630117) (lf 3211583)) (node (node (lf 103914654638229) (lf 112155958018120) (lf 103914654638229) (lf 103914654638229)) (lf 96114251527134608588390430) (lf 1144046262452797646) (lf 98966985834548))) (node (node (node (lf 1597579) (lf 1080949679992668188) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 1062970472298815690) (lf 139104664527069)) (node (node (lf 43433863553039) (lf 864785691287486508) (lf 43433863553039) (lf 43433863553039)) (lf 103915996881045) (lf 1827037) (lf 3178765)) (node (node (lf 1243022086335799314) (lf 9371810780636921724982) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 68723570810909) (lf 16577781959) (lf 3260743)) (node (node (lf 88521357615247) (lf 1135039055815114824) (lf 88521357615247) (lf 88521357615247)) (lf 1581121) (lf 141303419347153) (lf 113260637192270))) (node (node (node (lf 9597689991) (lf 7600842271570151194654) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 13893165199) (lf 17249067199)) (node (node (lf 113811198697607) (lf 9298086849239174463532) (lf 113811198697607) (lf 113811198697607)) (lf 135802505339063) (lf 2072797) (lf 3293461)) (node (node (lf 10671546515) (lf 927843784262795322) (lf 10671546515) (lf 10671546515)) (lf 106115557138605) (lf 110016824881924623630630988) (lf 3195245)) (node (node (lf 8191210140077751713934) (lf 1144027563506466894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7121298999747529801888) (lf 68727597867061) (lf 774698308798349328))) (node (node (node (lf 13624254603) (lf 9371810767442782191646) (lf 13624254603) (lf 13624254603)) (lf 16174686353) (lf 62128917192781) (lf 70927023743041)) (node (node (lf 114908697059465) (lf 9298023799943902789678) (lf 114908697059465) (lf 114908697059465)) (lf 9076653868811560468630) (lf 942187) (lf 3260715)) (node (node (lf 12550643867) (lf 8855365002464456196160) (lf 12550643867) (lf 12550643867)) (lf 35738356211743) (lf 9298226494919463764140) (lf 3228023)) (node (node (lf 864779649745649808) (lf 1540156) (lf 864779649745649808) (lf 864779649745649808)) (lf 47834058006599) (lf 113039213253971786519593014) (lf 918813493921644560)))) (node (node (node (node (lf 1161938600137375748) (lf 6420241642551826022428) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 8560118009300832780424) (lf 1679437) (lf 70926889492541)) (node (node (lf 112710479126669) (lf 7084333445201925619756) (lf 112710479126669) (lf 112710479126669)) (lf 64324987412501) (lf 131955422773392) (lf 3162371)) (node (node (lf 10134659219) (lf 1144009971320422446) (lf 10134659219) (lf 10134659219)) (lf 855787295844221082) (lf 16443580645) (lf 3350935)) (node (node (lf 121508719730829) (lf 1135019264605519944) (lf 121508719730829) (lf 121508719730829)) (lf 140200686117051) (lf 1144046262184165550) (lf 107215269199936))) (node (node (node (lf 1089541) (lf 918820093944234012) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 1062970472097464460) (lf 9445872513900345131228)) (node (node (lf 81605370723237347941498886) (lf 864785692898099244) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 9002857885867424759956) (lf 1827027) (lf 3293453)) (node (node (lf 10537312403) (lf 1080963973644025910) (lf 10537312403) (lf 10537312403)) (lf 95509714830349899919622172) (lf 131957033582820) (lf 3211601)) (node (node (lf 105014166282383) (lf 1080976068271931468) (lf 105014166282383) (lf 105014166282383)) (lf 70922862567457) (lf 7852679219) (lf 139648916504672))) (node (node (node (lf 13355835527) (lf 783713204634501150) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 44535523156041) (lf 17114783967)) (node (node (lf 7600842271574581174410) (lf 1144008871808598060) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 135802505322675) (lf 17114587343) (lf 3227927)) (node (node (lf 1237141) (lf 102262635233338) (lf 1237141) (lf 1237141)) (lf 139101174472861) (lf 110016824881924623227781164) (lf 3342701)) (node (node (lf 10625612834976808796176) (lf 1144046255204073568) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 9445602264933327044768) (lf 13724936101522781798452) (lf 783705506442493968))) (node (node (node (lf 42333143932939) (lf 1134993975838048286) (lf 42333143932939) (lf 42333143932939)) (lf 63225878454323) (lf 53331750363153) (lf 70926889525345)) (node (node (lf 88520417976457) (lf 95663954657326) (lf 88520417976457) (lf 88520417976457)) (lf 1515703) (lf 1990885) (lf 3195187)) (node (node (lf 12550627475) (lf 1144019866924793920) (lf 12550627475) (lf 12550627475)) (lf 69823216705591) (lf 17114734823) (lf 3342711)) (node (node (lf 12148121765) (lf 1933420) (lf 12148121765) (lf 12148121765)) (lf 47833655336967) (lf 113039213249465437307715638) (lf 1080943082922901520)))) (node (node (node (node (lf 1335429) (lf 774704904257503260) (lf 1335429) (lf 1335429)) (lf 3959791627) (lf 7315496973) (lf 139105067245805)) (node (node (lf 112711552966797) (lf 8855220876281263800364) (lf 112711552966797) (lf 112711552966797)) (lf 134702591025331) (lf 1728661) (lf 3227907)) (node (node (lf 10403111059) (lf 98962489540660) (lf 10403111059) (lf 10403111059)) (lf 1126004372998078618) (lf 1099008067021611172) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 113257751363656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551866527) (lf 13577380161131920359472) (lf 1144021520621748288))) (node (node (node (lf 9463472261) (lf 1134992876326535196) (lf 9463472261) (lf 9463472261)) (lf 130304007577741) (lf 14027448523) (lf 9335178535360133824700)) (node (node (lf 113809185431691) (lf 9371810775139363586092) (lf 113809185431691) (lf 113809185431691)) (lf 34638307680279) (lf 1728715) (lf 3244303)) (node (node (lf 47830836371475) (lf 1144014369366933558) (lf 47830836371475) (lf 47830836371475)) (lf 106115557187757) (lf 16846266603) (lf 3473761)) (node (node (lf 105014031999119) (lf 1080977167783477326) (lf 105014031999119) (lf 105014031999119)) (lf 141300197744825) (lf 16443662547) (lf 702640711539064848))) (node (node (node (lf 9731907719) (lf 7600878300367170224158) (lf 9731907719) (lf 9731907719)) (lf 12953460911) (lf 53331750412361) (lf 2105473)) (node (node (lf 18143082831885) (lf 837765194645454894) (lf 18143082831885) (lf 18143082831885)) (lf 105015642742935) (lf 70925010214945) (lf 3178785)) (node (node (lf 1319061) (lf 927847081589669952) (lf 1319061) (lf 1319061)) (lf 9298023808194401697964) (lf 132507057823917) (lf 3178869)) (node (node (lf 10625756967207516209168) (lf 1144046255204139120) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1728707) (lf 16443547829) (lf 837748701971038224))) (node (node (node (lf 80999653353768227677749252) (lf 927828390428917790) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11289920815357093109778) (lf 101553310987325458780586000) (lf 70926621089857)) (node (node (lf 114910844559501) (lf 8855355985369596788782) (lf 114910844559501) (lf 114910844559501)) (lf 1531963) (lf 1892547) (lf 3326259)) (node (node (lf 33537319477269) (lf 1144019866924875840) (lf 33537319477269) (lf 33537319477269)) (lf 34638307647519) (lf 17114734767) (lf 3178881)) (node (lf 12282290311) (lf 12027736550504854511622) (lf 135805928259766) (lf 8855355968876922372112)))) (node (node (node (node (lf 1335431) (lf 9371810766343270563868) (lf 1335431) (lf 1335431)) (lf 1342130966965370924) (lf 130306960662733) (lf 141304224719037)) (node (node (lf 7527046286980976582794) (lf 7084387488397454164012) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 99517816152213) (lf 16443482261) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 837769591081353270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723839311917) (lf 1908967) (lf 3342661)) (node (node (lf 34636831121431) (lf 8053850184) (lf 34636831121431) (lf 34636831121431)) (lf 9371810785588751548590) (lf 16175177905) (lf 13086933064))) (node (node (node (lf 1105927) (lf 7084324430306089467934) (lf 1105927) (lf 1105927)) (lf 130304812884109) (lf 14027448463) (lf 17249067259)) (node (node (lf 113811198713999) (lf 1080958476085690412) (lf 113811198713999) (lf 113811198713999)) (lf 105015777091763) (lf 1663131) (lf 3178773)) (node (node (lf 10256777044239291965458) (lf 9298023806540972556346) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 103916399665309) (lf 1941613) (lf 3260771)) (node (node (lf 8191075032088930599054) (lf 1135020364117311566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557171361) (lf 16577880243) (lf 774698305577123856))) (node (node (node (lf 106507) (lf 864777996316704798) (lf 106507) (lf 106507)) (lf 11879686289) (lf 62127843434513) (lf 70927023808625)) (node (node (lf 79724190736521) (lf 7600923345159537033262) (lf 79724190736521) (lf 79724190736521)) (lf 7010591510958326464662) (lf 876645) (lf 3326241)) (node (node (lf 1515681) (lf 1144019866924679232) (lf 1515681) (lf 1515681)) (lf 9298023808193998979228) (lf 9298240007368016167116) (lf 3309941)) (node (node (lf 12953329823) (lf 1212436) (lf 12953329823) (lf 12953329823)) (lf 1459221259950292996) (lf 69827109511255) (lf 864770299735310352))) (node (node (node (lf 81000834017453136196747268) (lf 86867861749790) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 6863008549520194945170) (lf 101553901350691461164236816) (lf 116061638510494949099438144)) (node (node (lf 7674566190327676371080) (lf 9371873826633658515502) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228341811) (lf 1990851) (lf 3277117)) (node (node (lf 103914654638235) (lf 1135012667536113728) (lf 103914654638235) (lf 103914654638235)) (lf 96111964126363120197550110) (lf 17114652879) (lf 107212987498526)) (node (lf 1368201) (lf 1035941177349128326) (lf 13872528070710259417144) (lf 1080943082923098128))))) (node (node (node (node (node (lf 90119) (lf 9298239956233342550032) (lf 90119) (lf 90119)) (lf 1908913) (lf 15772262603) (lf 2072701)) (node (node (lf 95117487743109) (lf 9372026940224896368670) (lf 95117487743109) (lf 95117487743109)) (lf 1482805) (lf 114912791199888) (lf 1157564759124345024)) (node (node (lf 1543675923) (lf 1080959576134516782) (lf 1543675923) (lf 1543675923)) (lf 138001394393267) (lf 893029) (lf 3244351)) (node (node (lf 103914654638221) (lf 112156629106760) (lf 103914654638221) (lf 103914654638221)) (lf 96114251522628260181950494) (lf 1144046262452797614) (lf 100066497462326))) (node (node (node (lf 1335443) (lf 1134992876326420508) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 990906280989769868) (lf 139104664527037)) (node (node (lf 43433863667727) (lf 7527136367765052981292) (lf 43433863667727) (lf 43433863667727)) (lf 134702859460757) (lf 1810635) (lf 3195149)) (node (node (lf 1243022085866012676) (lf 927841584031531062) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 95507501207548606221221916) (lf 15503777959) (lf 3293511)) (node (node (lf 105014166282395) (lf 1144046255204073544) (lf 105014166282395) (lf 105014166282395)) (lf 35738356260897) (lf 9445818463007429755056) (lf 113262784675918))) (node (node (node (lf 13355786375) (lf 783713202352799774) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 14966972559) (lf 17114816759)) (node (node (lf 6420178585566483398790) (lf 1080958476085887020) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 135802102669463) (lf 16980353229) (lf 3326229)) (node (node (lf 10671546503) (lf 8855364999165921312826) (lf 10671546503) (lf 10671546503)) (lf 106115557138589) (lf 110016824881924623630630956) (lf 3244397)) (node (node (lf 1318945) (lf 8053850198) (lf 1318945) (lf 1318945)) (lf 9445602264933595545776) (lf 13724936103172250681444) (lf 9297933711458680799248))) (node (node (node (lf 10403045515) (lf 918821190503039006) (lf 10403045515) (lf 10403045515)) (lf 8855301943827497320592) (lf 53331750395921) (lf 70927023611969)) (node (node (lf 97317584773263) (lf 9371810776238875213870) (lf 97317584773263) (lf 97317584773263)) (lf 8120705081) (lf 1594336947366314084) (lf 3309867)) (node (node (lf 10671579283) (lf 927847084408291392) (lf 10671579283) (lf 10671579283)) (lf 69823350956087) (lf 9298240007367613317292) (lf 3252619)) (node (node (lf 1351843) (lf 1556542) (lf 1351843) (lf 1351843)) (lf 56630151028807) (lf 113039213253971786519461942) (lf 927820693310603280)))) (node (node (node (node (lf 1106053) (lf 7084324429206577840156) (lf 1106053) (lf 1106053)) (lf 3959808045) (lf 7315529805) (lf 68727329366077)) (node (node (lf 112711552868493) (lf 7527055302971760164908) (lf 112711552868493) (lf 112711552868493)) (lf 64325524299797) (lf 131955422757008) (lf 3187075)) (node (node (lf 10403094675) (lf 819754093999734836) (lf 10403094675) (lf 10403094675)) (lf 1126004373065261234) (lf 16443613413) (lf 3522881)) (node (node (lf 6936696433977169445004) (lf 1144026463994478664) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691372719) (lf 1144042963649282222) (lf 105564055797824))) (node (node (node (lf 1409392645) (lf 927827291588378652) (lf 1409392645) (lf 1409392645)) (lf 59927477723149) (lf 1062970472298815628) (lf 9445872513900345131196)) (node (node (lf 81605370723245044590043146) (lf 8855301941074556616748) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (lf 9002839869819446395028) (lf 1827019) (lf 3326221)) (node (node (lf 1286293) (lf 100063611977782) (lf 1286293) (lf 1286293)) (lf 95509714816837451367415836) (lf 1925227) (lf 3244369)) (node (node (lf 122606352326799) (lf 112158239883340) (lf 122606352326799) (lf 122606352326799)) (lf 96718788228421268288241712) (lf 7986896947) (lf 139651063988320))) (node (node (node (lf 13355901063) (lf 9297942726354516951070) (lf 13355901063) (lf 13355901063)) (lf 855780697969049742) (lf 53331750412365) (lf 17114783935)) (node (node (lf 7600842271574581174406) (lf 9298239971626505338924) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 100617327796375) (lf 14966972575) (lf 3277079)) (node (node (lf 12416458903) (lf 1144016568389992506) (lf 12416458903) (lf 12416458903)) (lf 139100905971885) (lf 132507057873101) (lf 3285391)) (node (node (lf 10625756967207516225564) (lf 138546787582048) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9445602263833815416992) (lf 16443662517) (lf 783705508053106704))) (node (node (node (lf 24740957921293) (lf 1144001175227007006) (lf 24740957921293) (lf 24740957921293)) (lf 11289668611578937106450) (lf 62127843385361) (lf 70926889525313)) (node (node (lf 114908697043081) (lf 1080959575597318190) (lf 114908697043081) (lf 114908697043081)) (lf 12953526453) (lf 1876163) (lf 3227955)) (node (node (lf 6862900449933387776138) (lf 1080969471202164800) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 34638576082975) (lf 16175128783) (lf 3539321)) (node (node (lf 8412526040113556504708) (lf 1998964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630687948871) (lf 140204310421687) (lf 79172890853392)))) (node (node (node (node (lf 1597573) (lf 774704905868115996) (lf 1597573) (lf 1597573)) (lf 7181131821) (lf 130306155323595) (lf 139105067245757)) (node (node (lf 6346382602072256233604) (lf 9297942734051098345516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 103915996995749) (lf 2007261) (lf 3252619)) (node (node (lf 12013723795) (lf 927840485727911988) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 1892455) (lf 3227973)) (node (node (lf 8117414157133615890572) (lf 1135020364117164104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015642808479) (lf 16175177961) (lf 112163272884296))) (node (node (node (lf 10000375941) (lf 1080949679992864796) (lf 10000375941) (lf 10000375941)) (lf 103915460010125) (lf 14027448519) (lf 9445872510601273245884)) (node (node (lf 113809185431687) (lf 918828887084433452) (lf 113809185431687) (lf 113809185431687)) (lf 65425170161715) (lf 2056403) (lf 3260687)) (node (node (lf 47832447049751) (lf 9372080996614564446262) (lf 47832447049751) (lf 47832447049751)) (lf 106115557187741) (lf 15906726091) (lf 3162467)) (node (node (lf 122606218043535) (lf 113257751429198) (lf 122606218043535) (lf 122606218043535)) (lf 106115691323553) (lf 16443662515) (lf 711647912404434960))) (node (node (node (lf 1187977) (lf 819742000042917918) (lf 1187977) (lf 1187977)) (lf 11879702673) (lf 44535523123217) (lf 70927023841393)) (node (node (lf 44531361898509) (lf 8855274920576303972398) (lf 44531361898509) (lf 44531361898509)) (lf 135802505322663) (lf 12987084341976450596896) (lf 3211553)) (node (node (lf 1220745) (lf 105559559307328) (lf 1220745) (lf 1220745)) (lf 9298023808194401697948) (lf 139104396091597) (lf 3195253)) (node (node (lf 88521357631633) (lf 9372081028500401651824) (lf 88521357631633) (lf 88521357631633)) (lf 5167980549) (lf 1135041812513980596) (lf 8855274904083629555728))) (node (node (node (lf 81000833945388945089052676) (lf 927828391100006430) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11289920815357227327506) (lf 101553901283135817486237712) (lf 70926620958785)) (node (node (lf 114909770817673) (lf 9371864819434403758126) (lf 114909770817673) (lf 114909770817673)) (lf 34638710399027) (lf 1990891) (lf 3178813)) (node (node (lf 33537319477261) (lf 1080969471739166784) (lf 33537319477261) (lf 33537319477261)) (lf 69823216672815) (lf 16174932143) (lf 3211649)) (node (lf 8486322024707295297670) (lf 127007486173319) (lf 139654554501302) (lf 927820694518611984)))) (node (node (node (node (lf 1597575) (lf 918820090991411228) (lf 1597575) (lf 1597575)) (lf 1342130966160048138) (lf 121510062301325) (lf 141304224653533)) (node (node (lf 7527046286980775231620) (lf 837764095133827116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 134702322573477) (lf 134155184259220) (lf 3318163)) (node (node (lf 1220629) (lf 8855274924974350483510) (lf 1220629) (lf 1220629)) (lf 68723839311901) (lf 2023655) (lf 3162439)) (node (node (lf 34636831121423) (lf 138546787385416) (lf 34636831121423) (lf 34636831121423)) (lf 9371810785588751483038) (lf 16175145169) (lf 10939531336))) (node (node (node (lf 1543626759) (lf 6862972508620426952734) (lf 1543626759) (lf 1543626759)) (lf 846773498580074636) (lf 13893198023) (lf 17249067255)) (node (node (lf 96217938911371) (lf 1135001672419442732) (lf 96217938911371) (lf 96217938911371)) (lf 101717107957911) (lf 2056347) (lf 3195157)) (node (node (lf 10256777044238822162438) (lf 918836583665827898) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 139100906021045) (lf 68726792478797) (lf 3309923)) (node (node (lf 8191210140627843104918) (lf 1144027563506270286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728441) (lf 16846315699) (lf 7527046280379342618640))) (node (node (node (lf 122891) (lf 8855301933377975222302) (lf 122891) (lf 122891)) (lf 16174686381) (lf 53331750395977) (lf 70927023808609)) (node (node (lf 88520417992845) (lf 864786792409727022) (lf 88520417992845) (lf 88520417992845)) (lf 9076653869361651925158) (lf 942181) (lf 3162411)) (node (node (lf 828750302433935496) (lf 918839883542921280) (lf 828750302433935496) (lf 828750302433935496)) (lf 1564735) (lf 9298240007368016167084) (lf 3342709)) (node (node (lf 106113677910161) (lf 1228822) (lf 106113677910161) (lf 106113677910161)) (lf 178127595175940) (lf 66528440148023) (lf 8855301925681393827856))) (node (node (node (lf 81000834017453136398098436) (lf 1080950779504492574) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 8929061901273753084066) (lf 132505178595533) (lf 141304359002305)) (node (node (lf 7674638247921714299016) (lf 1080959575597514798) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105016045559987) (lf 1990819) (lf 3309885)) (node (node (lf 86322065875085) (lf 1144019866925072448) (lf 86322065875085) (lf 86322065875085)) (lf 96114251527134608856891438) (lf 17114652847) (lf 927848736225869854)) (node (lf 1908903) (lf 126457193447558) (lf 17114833147) (lf 79172891050000))))))
set_option maxRecDepth 524288 in
private def p530017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f42aa89ef13ca12244fd89eb08060f7c38987190d1e1a6c36f87030d861d6c18f89830fce11a44c9431f8a0613ac274843313b616142c480c9049a18e4120819913ce0be410d821d0706002c2728129063e1732519ca3313252cf622c844f13112cee2f889f0967317d44f84b37851209d259ac51b07e12cce298821c96630a0c4f14b2f89d613a42c34401880227a2596c04100be0032595c5af09cd2ca627584e90c762b4656889f2964f0e244f34b25857e2c8e167820c964313ac274858e963f0d6c4f2464993e219244f34b1d833a0e1a58dc17102452c0e0838567807e00320c4c5ad005a00dc1ef89dd0e2604241468b02813f00b4019809f031227720cbc9e5047a2762080c101040a03f20c7c1970956063a2b1c56709d6158a061c0130042025a05fc0c3017e00aa024c04900c200aa13ec2cb04f917de27884f70be117ce2f984f30bed2b462d085848a4b14944f84a498a0e105456841eb856a0aec4f189f103d6292258cc5b70bad26c60f5811902ca0a0a4d7c9af136219dc4d649af8cea19e44d746618cc2275433389c88cc319dc33089cc962f027c4ec4b158dd61dc437b4b1388721002563c03f158d2c3e4f385850b1614745874b118cb2195c4cd4b0f8b0a148c122820c961b1374585c05d04412c2612d83ce9447288c4ed4b0784c20f3a582c1eb0b6e14022f5c5eb0dd52c0e34786eb04e92c0605686e18d661a4c370821e8deb1a8c37a4aff8b2211f22f5c68f0bd50ece1d989e695fb2b9438947598d2e1d642e64afb8ece1d6235dc6a30d752be657385ca95031bac3478a8095ef1a6c35b4ad995b209da57ac9d913b6018404b4af3833a04e253eca7d0dd52bc634b87590b8d1ba635186e895df193c4f342a78a1e189c15385d695db07ac4f14ac39586278a0bfc17f13b12bae15982bb057229ae4f38a6b13c52b56181861915a92ba606489da95cf1c643a7875a822304444f14a7983d616dc53c4ae58d1e1baa560cac113b5069e0d389e095c714842cc85330b0d1bbe3b386ee95c306244ec4adf8d6e1d3c3844add80062b6e298822b04412a6654c87608e931a6c3a44ad995ae0882372c69b0dc92b5e37787670dc52b562dc85350c0916f62de8ac48d9b1a5c3668138830b06144f04a1583d62852569c2fb04412b461168548959f00142d6828b04e52b36298822d04412b2e4f182cd14d50a660f581110b7a0a641404ac98c1e0a2c2e64ac7833604e2562c11103d60a641418305060e1302561c3d100c2013450c4ac180c2037c026844501912afe0d08138957b1dc43644abb81be276a55cc60d156f08ac2a540cf8b1e11fc2c340cd819a006406746ad8e661ab255ac19d02752ace36f87710e85101e20384050b1d2ac62c984728da31b44399876a8d0f1a1c4f94aaf8d1227ca556c7710e3d1cc63a787308227044c08784c0943307ac50c4aab8d9a1d9c3834aa98e9e1b3a553c59b13d92a9639286ce95471b843b986ca954302b454fc72b0d631dc43584a9d8c8a279a393c72709ce2a6e34f873e95331a3c54bc7550b8d2a564f2829913c52a4e031817f02dd2a462418102951f1ad4391c7670e452a360cc813a951716f44f14a898b4227aa528c2fb14a1299e0f5811114cd2a1e09c86b5150b1d9c36646d38d461b4a541c5f913e129460028a5095031d542e64a7f81e2097c04b443f887e27a253ec7710ea929462d68a50825f04bc4ee4a7b93c629e6088829905fe0a0a53bc40d0a89297e28f8a5e94eb14c42734a738b561414538c6930e72139a537c6cb14db1dcc3764a6b822207ac14c82ff04f929a634f86d094cf16f41424a658442298e3528a618ee21b7a51cc2fb14711ae634f86b894bf193c2c74a5d82120a2417b827494b7090c52cc05f0165295e17b827094ab007400d82b305760a042de89f094a70aec0a14a51851609d2527c6e1149b1dcc359404f93d2013c4ef4a45948a277a525c7730dc129262de828082570bec13a41258256001409243bb87762782523c5330b32157a522c04913b5290e094800b00f929062fd85e88d431a8c3504a3d87e211cc51e871e947f099407f4a3d8ee21caa4b3ca3d12ce26ec33a896292cf19cc33c8966947b27044dc867712c928ee13e89e2947308a41104a378ed21c963a7872487430e844f34a358a6616642c54a33946611bc238899094671fdc23587e682ab05544ee4a3193be05444f04a278216289a517c0d7015928b614a829f041928ae26e8225047a088402e89d894530ea43058328944f0ad4512c2fd04ed288e21883e513d20f4402683fa94431c7403e86af8d461aba50fc51f087a166c2c44a1d8a1e169430d855e943705cc0914a19822200aa50bc5a513d928562de8500891710842d2848a942716c428785008bd71c4c1ec45e787a20fea0a0c289024104f609e80090281138e2f384e30bd518864f6862113c9284628d843300820fc2507c04d07a2111429083fc941b145c28d89e9141711141e8804d07f9282601884150a0e0f72503c4db09c2152a502c4df09ca152a501c2b30572278c0f585b714030a84088828093ff0b2c08b814a93fb10441ec40e381c6122a4fdc28b051e278c4ee81eb022200dc01549f9874e067c1c1407f809203a40d480c880f701ec001807e8163067c057c0af000e02c24fbc0e313b127d6283840f0a89) (q (ReplayFast.packedGroup 6 0x13a401b80150026003c0698b3913da10c44ee80410a62017c2a187390e7e1a4c34f86b30d3a02ac58181990a81150e28184ed09ce2cac2d589e313de175414045418296277a25ac9dd0d061a2426285d113de127c2a184b48a1b1a0c4f944b5896e18d2243c3df089f0fc41fecaad0e250efe30785a4877b2b9435e438b965a276a1c4c05f043d0c2e4f1830b13cd0da60838123027e2af435e435d8502278a064c03f020e066c09d40b993d602e4274800f002e100c05e40b989d2005c00780b9017b0ffc4f440b9810a02444f689eb081e0f8c05c80c9130d02e60428091005a140c4f689eb081e0f8438a86930e5a10c427684e9006e034c0438477116e164c2a089f3131a13142e8849f095a12d422480b9017a02ec322867f11d2219c4f3836912a50326042809113da27ac20780c90fca11c44c440c9810a02444f689eb081e13b427485730173263c4c585f1130a17744f8409189861014212408589d200e400b800f07fa27a404889eb080602144f980b901920d741c48a3303122cfc2d3899704c619c44aa438993d627cc1ae89ed0b26005c274800f07fa27a4008843308b6276c3f680cb0a56091c2d3435d86ba1164227845b0fca154c3f6435d8fce28cc23385531305032605c8085002e13a400783fd13d202444f5840301910d6e16089e28397103c55841898a56142c4c9859313d9037e2a985a6819327ac00b84e9001e0ff44f4801113221fac219845d08a6276c4cd8987019614ac2a982590b4d02e604289f30a0600b400b84e9001e0ff44f4809113d6100c1ef87150d261cb42758039006a022405c843313b6037c07089e109aa032429581890b1e093412589e7041a0eac0e5431f895a127a0e5c2f312ad062600b84e9001e0ff44f4809113d600e418f84030a0600b41ef87150d261cb40428089017210cc4ed80e101be032429585a70a1e27bc4f989e109aa13b4008857501a223b445d84d1041e25040c4860302d60e544f18653037e0b4c2fa40c993e627ac4f084d506b502e64f589830172034c4f989eb0b222cfc23d89970cd62652042c01709d2003c1fe89e9012227ac20180c9011202144c1840f13da16644c180b9932611944c84085819202240428503005a005c274800f07fa27a404889eb08060f7c38a86930e5a13ac21989db01be27841ae80d30b2216644f6840f103e11f40e581c912a6219c34080b90b1d0d7659e835b930e11444cd4355820e010c2508ab4819313a4275835b019227c431f858481930d6c18f8503005a005c274800f07fa27a404889eb08060f7c389868f0e6e1c7c38184eb1422276c1aa89ef0b5628cc008800f019206640658241002e0ff44f4851b0b0a093431c89e709ce0d7422d845d13350d763de87ef0fd2085c2ef838686ab003c00b84e907fa27a4281802d012227ac20183df0e261a3c38f8a1113b6146c1ad87370e061b7c18f850f0a1a17442ea89ed0022003c06481990196090428184ed09d613a401c8035002a004c1238585049a092c31c89e7041a14c45a084e7045616bc4f289e3077e0d5414082f505660e1a1adc503005a005c274800f07fa27a404889eb08060f7c389868f0e3e1b7c2768039006a00442958b3f06b627c450889db019609641ae850f0baa27b42ba824b041a14c45a0822b13ca0efc342435d8a5600e42cc851486b713a4276863f0be102461c5848d0b4202420dcc3e1081a121a048c8170a1e27b42ea850d102a0e2c18f801709d2003c1fe89e90a0600dc4ee8039006a00b400a8013002227cc24684870b221034048841907c21c4c38b868f0d2e1a3436487470b4606e44ef8107106627941ae835b0712279c41389e1077a083459689db0496032a0dcc5030baa1234243840d07c21c5c34b87470b461c6434d86c30e261a3c261859109da277424981b910560a0441889e2905727cc28682d5106a27941ae82eb02a20f320dcc50f0a1a27cc20685a30b2213ac27481b9106a27941ae835b05d620ac106860303e2033a41ac50f13da20ce28185f98c1a08ac2a641b989da0a044f189ed09d206e4260883313e2191c2fc48338e6e140c28d85af14e920c6084812702960a240b58b1e837304240a5815102a606e409383cd051220be1ae89e4905b05240f2482b85aa0bac1e3820d06b60b3c18a48298a622ae2413c1070086067409c81eb856607aa40bc38b00721234243852b0842145216ac2d50586083240ac38b00722cfc24645a58b5a042414685cd14fa09d22a1c6070a0613b41a483390506278c02f85ad02120a342e6800d0eaa0e363b8868c87170224242859b01e6278401b89dd0072005c274800f07fa27a418f80850112150c0ba89e5090a2cfc29580f5006a004c28a85d506b60d742d0838a871313ac2748389071a163a1c5c2f3041a0f340af82d50716052a2a1c485167e16942d0859b13e627b42a1882707ca20d2409c38d13cd150e409866b102a150c4154813902e150c41645a5906220bc41488131066150c33589ed0b4a27ca59fc52b0ba2154428a431f863e021c049800f005a140c00b84e907fa27a411289ed167e2d0e24389ea968300540098011001e032c126824113ce087417a82fd16612cfe201840f07be260c3f2871708ba1a5c2aac7470a62152218fc093010e089400b84e9001e0ff44f48503006e277401680110a1e) (ReplayFast.packedGroup 6 0xaa61348317023e0aa20afc1c70266047c0af42ad84d20c5c2e1811f055908fe0358317047d0ee64f983b913cd0ede4f083b713cd0f064f283c113c1091e12389da81cf278407389da848b09144f345a38b4627aa078c9e101e2276207cc9e101f227aa075c9eb01d6276a070c9d901c2276a07ac9d901ea27aa2e7c68513e516c62eb89ee8b4327cc52389ec86b30d644f2435786ae27922afc55f13d915962b289ec8ab7156c4f6408b81162762118c9e50462276211cc9e5047227b2119c9ed0466279211ac9ed046a276211bc9e5046e276211dc9d9047627b20cbc19713d9166e2e789ee852f278c14b89e4853b278c14e89dc8543278c4ee82a113dd0a6e4f289ef0536278a2b1c9ef145a278a13dc27b13c50a4e4ee829313c50aae13485c3062e0aaa098c13113b90cfe19f89e4869f0d3c4f24347868e2792158c317023e170c158433d867a2792152c9e5054a27721a2c34513c90cee19d89e4834f069c4f3415d82ba27822b0c9e1157627620ebc1d713c107860f089e0830f27944ec818713c106164f2818513b905560aa89e081d327844ed80e913d501fe4f089df13b601fc4f543f987f227a2246c48d13d5147e28f89f08a4b14944f445218a4227a22aec9ef0b6227c20a8c15113e1156654589f08aa72bbc4f842d993be279c16c89f0860b279418289e28523279414889e2857f277c15f89e2859b27c44f382cd13c50bfe4f289e305fe279a2a7ca9513b9044608889dc8a87279c4ef89ff13c512262ae89ec8907158c4f644818ac227b2071c9db13b2038c4f5447f891227aa217c54f13d910ae23f89ea884b12044f544238aa627b2210c9d9084627b220ec9ed083a27aa20bc9eb082e27b204ac09513b1106e2ac89ec883301ac29e844b08550ffe035853d089610ba044c08913b10e2e4f6841b13b10c7e4ec841913d50b5629e844b08490b064f689d9084227aa029c13301460f8c029428393da276c4f88a1f13d5004e2db801500260bd417c828305362792157c043090d0a060838af2818f041c56340b9886210dc4f4851b09420fd2049c0c713b5021e16082d104190216084828d047a0ef4094402d805a024c2cd8085010e024c016859b084202e415980370a1e27bc285850313ba158c303828113c616b41468a8104790a0601b8039006a123c07982ed1646057a042c093005a108407a848e805b13a4007801707fe27a405c82b30126143c4f7850b010a10c428184eb006e277401c8035005a27ac20183df0e261a3c34686eb0e0608f44f1828113be041c02184870a3600344f882cd05820b444f3820d046a1674157838a85a7129418f42af8022003c070824704ce031c2c383a5033218e41c0821907090a0601b89dd0126143c4f780b90566140c01684e9001e005c1ff89e913d6100c1ef87130d1e1bac11e89e30e3e142c01c803500220b3c15f82d3041a27c450889db01c2091c0a480c6847b04242d6828d04e5052e35186c6817308f40098015006e277427680930a1e27bc28a80850862140c274802d002e003c1ff89e905aa100c4f585f513e202e428d85ab0a2a0a044f18109055e277c0a581b513b6049c02086bd0d8a1dc434f86eb0e3e1d7413983f50bbe172a157c4a10572243a11ec013002a00dc4ee84ed0126143c4f78515010a10c428184e9005a005c00789e707fe27a416a840313d6150c05cc2af050a024c21080370a1e021401c801105e20ac411e833d067e027424180b8855f00dc01c82f1055d150e00980150a2a00b414089e3021216b42fa89f1056e09cc375868f0d7a049a28ac287051a0d7216ac3df0e321a6c36182d5090e146c59c42d58012049a05cc0870ac5024e04280b9086e27a4049851b13e213b427485f50be22bbc04280b9086e27a4049851b13e210f44ed8041086200dc4ee802d096e017c12180b30d661a4c3488b2d160604240a8c9df05a6278a049c085017210dc4f4843d13b6010421884ed09d200dc4ee8515012627c42f885730b0618fc32789f313ce017c121815105aa12de0cf84b5834228c216ac849109619cc4264151856606640a480b313be1adc0838aa90271024e28a82b3010a02e421b89e9086210f44ed8041006e277404989df020e12842a1813e8127145404280b9087a276c01c82ed006a05240a889e1012614ac2d085730b4627cc16a83cd13ce067c31d83ab10c9024e04280b9086e27a40168503086210f44ed804102a2278428a814913da00dc00a8013096e12d42c1867f13ce067c2e84087810e024c24745d18a62017c12180b3108e213435985db14e112de2ec85150172021421e89db086e27a421d89ed0a0613b427584e9006e27740168015002627cc2e885870cfe279c329819f095212dc301849f0baa0a0c12189e305fa20fa33fc03713ba00b433f45d18b0617444f3867f8596278c0848531165a2cac54d869c8ba3067c31d8889110e19cc441439b8736194c25f81c08a872a941fa4515805a00dc27484ed010a02e401c85d10bea27c421b89e9086210f44ed804113ba00d400a8013001e150c247852b0aee168c28a81f70baa083414089e3021219fc1fa87210d261a44596467f8942054e0a989de8a8700b427484ed0a0617d44f889ed002a004c20683e10e261a3c39b85310a85191638983e08ba3021405c843713d200b421e89db09da))) (q (ReplayFast.packedGroup 6 0x278238fc9e713da279456a89f0854f27744f289ef054e27b236fc9dd15262762364c1c701462a42363c9dd13c6299c4f846a393ba28644f1469f93c229fc4ec469b93ce297c4f8465393ca277453d89e686bf279453589dc835727844f381ab13bd06d64ef89e7036a276a0d4c9e113be06a44ed41bf8caa17641af86528267071c099835f037d0716099835f014607120dec1c70266028c0de41c3838e04cc1af80a303850e561ca89e68363277c0d889da8367279c0d989da834727840d189de834b27840d289da8c7b18f44f946478c8e27c2325c64b13cd018e03189d880d301a44ed406780ce276a032c06513b10c1e4f2830713c50c264f3830913c50c064f3830113c90c0e4f3830313c9030606089da873b0e744f3469793c6277450089ee8b6716cc4f745b58b6a27ba151c9e5054627ba14ac9ef052a278a14fc9e3053e27ba01dc03b13b900e601c89d8849f0d7c051824e82f727840bd89d882ff05fc4ee418193ba06044f2418b93ba062c4ec417d93ca05f44f0418d93ca06344ec418393ca060c4ec408181022762309c9e50c2627ca308c9f30c2227b2318c6550b860c5c318461793ca185c4f7461593de18544f6462593da18944f743438686279230ec9e513e618744f7462993de18a44f2462b93ca18ac4f6435186a22792313c9e513da189c4f7461993ca18644f6434186822792050c0a113b1027604e89d8812f025c4ec409b813627621a9c9ef13e627b450e89ea8237046c4f141198232278a087c10f13b905160a289de822b04544ef410d93be04344ee411793be045c4f141c186a627920ddc1c701460d7c0e04191838e04cc051835f037501ae08f806b038e06420c7c11f00d60c5c0e3818e829305244ef414f93be053c4f0415982b227720a6c9df029a27720a3c14713bd04b609689dc859f277c16789e285b727c416d89de8497092c4ed42498492279a0adc15b13c100d601a89d882af055c4ee469393da27bc50989f08b7716ec4f845b98b7227c22dfc5bf13c517062e089e28b6f27bc2db89e28b2f165c4f645578aae27b22d3c655089614f42d3459f8b3e27aa2a8c55113d9144e28989ee8a1f27bc28789ec8a17142c4f645118a2227b204cc09913b11a3e4ee8ae113c9023604689d8883f27ac20f89d88d1727ec4ec403793ba00dc4ec406193b601844ec459d8b3a27b2344ca9d13e510d621a89ea8a4f2a9c4f543d18a4e27a2028c05113d1011e02389e8861f0f444f4426984d20c5c1af830e8d0b28344ed468394aa278a340c9dd140627ba08ec13304d2047c08e45e78bce27a2316c6550a7a170c316462f8caa0c5c2e1853d0c5d14de29b89ec8a6b14d44f645338a6627b233fc9e5145627b21e7c655062e071c1e7434b8696279219ac33513c90f3632a81c706be0f321a4c34913c90cce19989e4878f19541af8317078d07660ec89e083bb07744f043b593ce0ed44f94339867227921e2c1c706be0c5c1e243c98caa071c1af831707910f2e32a835f062e071c1e5434d869a27921d8c9e513c20ec44f34337866e27921c8c39113cd07960f289e0891f123c4f54485890a27aa328c68b13e518fe4f9863f13e1188e4f9862313c9187e4f6861f13e50f0e4f989e10786279230dc9f313da186c4f7464193ce27cc32089f08b3327cc2cc89ec877727cc1dd89e6876727cc1d989e48c4318844f9448b93d627b44ec848b13e5193e4f98a1713d5193654489f281a303444ed46438c8627ca31bc64d13e106de4ef81b713b518d632889e6835f27840d789da887710ec4f5442980d6112c29e84288c6719542e183170a7a18da2fac6550a7a0c5c31945f38a7a0c5c2e18634885b01ac29e842c884f01ac225842683c7078c4f041df83be27820edc1db13c103ee051806b038e03ea081c1c70896028c0814101838e01ac22580a3020103f6051844b00d6071c07e40ff8146112c03580fe8be3028c035844b147d03b64f080ed13b103de4f580f713c1023e04789d881e727844f580f313b111264ed89f713d503be4ec80ef13d5020e04189d8816b02d44ed40e593d603944ed43a38746279a189c31706be0c4a18ac35f04d20c52186c26906be0c5c1864195823e01ac18b819483270c5c08f81c703250c461af831704d20c42220c44113b5111e22389da8887110c4f443e381460f8c2258448817702ec4ed40b7816e276a1fbc3f713d1031606289da886f27a421b89ea888b27a422289da887327a44f5843913b5032e06589da850b0a144f1427f84fe278a1cfc39f13cd17be4f98a3513d9033606689da892f125c4f7449d93ba12744f74495892a277224cc49913b9127e08f85c3093d126e4ee849b13dd124e24989ee8ba7174c4f745d78be627c22eac5ef13e10b1e4f882c713bd0b862ec813304d20d7c170435b86b627c216fc5d906be09a416f42e582660d7c2ec826905c909e613c89e2857b279c15e89e2858b27c416289e68587279c16189de8597279c4ef82cb13c50e4e1c989e68593279c16489e285a327c416889e285af27c416b89e6872f0e5c4f343998732279a1c7c38f13cd17464f48a0f13b503764ed80dd13b106b64f389e1035a276a126c9e7049a276a21ec9db087a27aa025c04b13b5011602289da809b276c02689e887f70fec4f442e386be176409982e285bb04cc1af826905b9) (q (ReplayFast.packedGroup 6 0xdc0bf8098828305d40a042a98a1e186c24484830ca2126c27b85b103da0bbc154834494ff0b642eb4a7b85662ce253cc4d5146129ae30d850c94cf1c7452fc6af00f1150e0da854294af0a1c29e47618ee21d8252ac28f0b3522662b088988e071dc43814a4d80c206cc0c18301860205ba128c5fb04a1291e0108092947f04240178a1a94730a24095473b8ece1cea51ac6ef0e0d28ce30d8270943f00ac2808063143d28b602d807694571cb4353c7730d4d287e29c84c08e3f16bc15b82fd0e3e22aa50ec5b715da14c439a82f505f20a6c5984a1982ea073234bcaed0b6e1a5a058c0d90161285e06c819b150e02aa50ac00107b9284e06c8a0f833602aa506c62704e10b96344858685c30b840fd82e49417143c31284210ac922be02f88ae8d33189c2d846918c4e157a2b3c5670d221a3434c87730ee21d3c35986a50de202b4501c079041e09da500c625084209c20c5c287038105fe0bf818b098127fe5768287051e0bfc51d49fb80c61eee24c87ba86172bb418585bf050927de0f8824f04060b8a4f9ca3113e303640cf89ec93df05cc03b49ed848602ba16fc1f1049e080c16f49eb843e2acc2a349e98a661a4a4f3c2450b0d279626182d493c7124c26049e185fa22aa4efc24311fd27762ae89db8c7e2cea4ecc2370462021a2b3c10b0acd26c62d6828b14ad263e0cf80d5015d262e01f8abe916b229445a490f80ba28e238fc6e30dde09da324c6490e3d22d6118820c916318842d04239846608e410648af8486086a455c5310e6909462d6828b0c1609423c1c0370f051a8e01b86a28d6f2bb401f81a100be090c05986b50d6e1d9c3a786950e120e1c17a82f911562cc42a78033160522ae082811100660032454c16b0b29229e17682dc8ddb068401f810b05fa017c12182770166293437648a5854a08dc0f7489b83360552444c0d902a9203e11a823b04191eee24a84c08f071a3c0cb8b168f0316e43248b3a8e5f1cbc38bc7670e2e0f622b3c05b0acd1d4e0da85408ea30a342ac85148e8316b414685ca8e23065c241431986320882387c7110e1d1cd602f824304451bae019850915f20f7a362c7670e2d195617e82748be30ef413a43bf8a0a0efa2eec28d0b3700cc284812707be0fec36145958c060c522bec4750a5314a438a45798e8a14a63b9872c89b31a3c04c438d801a0e3438944d794c21c4a256c24105ea089410e44a38e661b12248c699001910be2848033047a2bf41ef43fb8e9e1c621fbc18701390c960cb856484e3143c24442518b921d5417d87710dd609c20f0c6410bad058e04688a90f0622ac45283e5009e0fea0a2c64d0ca104b609688b51162177445541378ee21cdc273412d914a023445488ab0caa0f9429240b589d213ac2c240a18afa15e4280408d915a02d404688af0ce622c204ec09d0022028208ec1a90a8102d60468aaf0c7e22ac02b808d155e22c405a85df113604740a4883d0d12067c21e411d80ae128421b40b59462229402b808d155e02d424780e903b620f40d0868881fb1d0427340b580ae22b407e808d115e109405a87ba81fb136425184d6816b094429487350ea61d442ca408d80ae22b4458898b0c9901ae02183f480af22b402b88a708be229202bc8ad016a263c08e805700d6203c0e4883d01760782035c4c9011a058c035812c80af02d44c7805701fa040c0468265101e22bc0e48459107a22a40b384cf037a051208ec0b5003622ac4c781db1462055441e813711360784202832503420fdc25083e3023a0b321fbc7830a4202f2192c1e1121e263c444856083c322a422a88a4823b12b4259811c816b02d445640b7898e106205ac8ab131e015c3c08783114a11ac22a84c3115e22a41328405136202d408185f103b607845188155010620f409b802b113607d402983f705aa108c2ab842f064a1404248849f0b3502d605b80b5005526c6261842701110c964598325101d263e3dd88ad08da2292444c8b1080a22b42b988b51112197c20c84c70b9d16d620284268b6716d42d9498d801e006404b4899835a024a192c3251131262e32f85731169243e45688af08d6229238dc71b0a9a1ccc3a540df8a56037a32ac8a511521e0c32a88aa8b6716cc26048e9898e0b5245bca4500960b8a444c5570b3219644594865821a00dc024458d8d2200322c5c64d091913c62c684f10b150c96192882e905b049c3a786c28d930994364465587ca0fe22ecc7330e35170e2ae8b3a8737097c12d8650802727bc00989e2810f27c404389e285a7278441689de817302e44f5402d805a27620e3c9e3164a277a08fc5c3023e0b4a051c655038e1764051839a908f26c44f1427d93ce277c13e89e2862f195418b81c7160d17de2fb89f0889719540e383171611027e4f2809f13b1037e32a844b01bd20fe59489ea817f02fc4ed404993be276c02489d8906b27ac4ed8b1313d114f64f78b1913c5030e06189d8837306e44f540918a7a112c048483395a227aa418c9e3160a27ba415c9e3142a27c2089c11313b9209e4f28aeb13b9205e4ee89e5158a278a2dec9dd13e2278c2de89e4902b27944ee89e7159627c214cc9dd13c627c414c89e48fdf27744f289e313de29e44f347eb93d227b457189f2819f033c4f547e993b627744ec8ac313d11ef64f48a0b13b51ce64ec89e91582) (ReplayFast.packedGroup 6 0x93a0e1c19f0a3e0fe42f981c30c7e19342c58aaf01ea0f120e1c60f074e18bc1e488628323070c2598190817f04bc3198ac5029a147c1fc8b870ab2125424c8037022214cc05f829905662cec31c86370d6e16f4219831f16ff0194205495b881a0f82149c293053a0832319c15513b22dfc2d5812f0a12146c319814d0942066c413813d16621b2a319c95b16fe183c28d85ab0a1205645c284850c9a18bc3194b85881a2d9e2988b67156d2dfe5bc895b92b60552594c50b0b2e14b24adc509025e256c4ecc52107f1256e020851b080610cc50884870e52000c35d8b28825f0534097815488970fec3ad86c50e8e183c50285cc825f2dfc030803712b61124097868f0532025c0ab89d90263167c246412f96fe256c224858b170e1fa403080370222182c05f862f075a2e1c28f8559092a126401b8111025e04c459f8b3b0132025c5828ac50c6e0c7c225819d098205ac431495b96fe2e1c28f85590fd200dc0888403170a13544ad854f102a2c140ce8b3b060a21a431b813292b7182c05f862f12b52e1e2ac811105260d6e1ad835c970b2dfc5c0c51f0ab2276a5bfcb7f02a90ff61fe83f296ff053434285ab0fd2018428484a116fe11242c585fb17021d542e386090c162e0e160878297031d842f485e3057618e412684f10e6e149a5bfc043094216ac030850908060fcc39087290e2a1cf436983d907be103420780050f062df45af85fb0c16171a5bec2bb033a050a5bdc4bf03892dde29283f892b708ac4ad45f3880610cc2f9495b875a22fc225895a817f2dc430580bf16ee2de629382c109092dde1d68403086603644aa83170fcd02fe05f840316eb11245b9c5270aa30b0423f40bf96e20eb4299851f15da02fc2ce83cf0f1a256c2a8882a817f2dc41d685330a3e2ad42c483c9033a1e3405f885896e314cc28f85990c7e16125b7c6e3043d2db602785e696d714cc2cc85850b1218e43448241074e0aec1c285ed0e7e1c1a5b4c241033203325b3c1370e852d96327848496c709340664633875a17ec2d183cf12f918be31984a90c5d2d86279858496bf093434485ee8be7103c4c1860f132e131c16a84bb0be52d76115854695472a8c09e4ab78a622ada5adc2470b112d662d585e90b920acc143835c816b16442c9863f016904ae2d6828b02552ad628f8ab493df036c4f74b57943628c23b2c50907be1c4c55683f10a36156428b87648bbb142401883df0e3a052c084828d025205cc2ee8a30965b016c06a8b2c87272c141c9835c941f016c06a8a0e96ab01741148b4704412ae628f8ab896a718fc2c34b458b5a0a2c5a24b5182160ae41394b4f8942053255cc24104862ae2564c5ad15912d362c989f49697042402f86a09637041c58d45dd820e17725a4ca5b149e086a5a3c2f505f20b343634b458c1617225a0c7010e391c9e39383f0967f147c2dc864716752cf627386f0966314c45384b2d833e02aa529c0410942294a595c6890a192ca6509814c964b0aec2f64773890212241128607065d1dc615b89b08ecf1284390806a8ecb1a3459c810702a11d5e3068a8b0e9e0ea4165473380ea1ccc03b474f865a0cc417a828716091cce112840d09011c3617a88ab05fd1c2e386870a8e031c3438046dd8e1a1b72006c73300191b6e39986da89cf1d3c27344918e9e124234ac7670d291b063b386c08e7f1d9c3b2458d8ee6163239ec7730ead1c563b987148df31dcc37c46bf8ee61afa346c7710d19139e39e84e68d3b1cfc273400d8d3a003234ac69500191a36346800c9647013c05e4b198a4a02f245ac03711692a9e1168aa69627041c0914ad995b21942554caa9036928764f08a1c814713440514ae380862b8a192c50f06492a4628d8a90914b00ec45249ff851a27fa4f4c51f13d109f608b827c850714cc141409f8062027a584c4a10bcd20fe31c883e906b0c3c41a4a498a622922583c45516792b162ac8ac493bb147c4ee46df821e1b7a142caed050928ee5768a3a84ff2bb413f435d95da0d723f4c0370fd11a0e15a868280270bf4009465395da194a05ec30f017907be0f381ee88170f4c2054401861e1002582caed16610fe618783f8958b147c1668ac496072bb4598835d05ea0acc1bf4afd8c0606fa57cc40f0a0e00cc1ee4aef881a0f6a0eac4d5075a0752575c5910a192b8e08582b915c3128409f4a338b3228ca192c62706492b4e115805f0a622b4a56ec59914d528ce2998a3295b325e44b9867312f905fe260806302fd2b5e272827695ab147c53d4ad180be14c417d822b04422b5c1374acb8a3e0acc15a8ac58aa62a0a506c53314192b0e31c86650cc12b061d68330957f035403a4a39821228e255dc6010be92ae62a98586956b154c12685868053131c2fa40278a3e009c01489e88c4b18ec2f246158c2a18942604ab184ba08fa554c10715192a9e298805d05fa2b6227fc4ff00552a760178109051205e402e82fb045209d403e86f10d571d3c3554a7581b601ea0fbc1e90a4607da39bc7710e6e29d254dca45036a09340494a9595ba0f72529c1a114a52a4e3208a7e828304240a04a918b5e128415c85ec95172bb41ae8285050e0bd41974a898ac20262416c2cd03c1150e52285428d431a8400647458ee61d1239dc73b09cd1c66416871889b3018401b84d8950f06a41e681b482ff)))) (q (q (ReplayFast.packedGroup 6 0x100c039851f0a662dc426a814d05fa0ad4513819d0de229b4398870515fd0c0e29986190606192c5b086048c4b17ec31245e58bf618ec1d58b970bc92e8e5d1814c95ff2bfc3cb4ba380e62e8c250851b0572010c085805d0b5a00c428484910d421bc43b4871d144e2a442f48b8f0c7217ec5d7c64d07662aba5d1c0730086042c02e85ad00621424248800d0d421bc438e8b8f144e2e8c34e852f0a3e149c2a98584975b2e543714bab8a962ea65ca8746902716444094ba78a1e0c3c290853310612c7603c8a6394c6087a566c2cb0509290635886a493fb16fc0df482f88220f82039c07313b11df60cd80d5015101ce039849a839f190c26040bf85ea01745664073839e16ac28d8073017e0e6628287370d4a1c4c1cc41cf80e6073c2a780bf0222156458282f50d6f0174298822d0442108e37186e714c21b1435683998e8608b402e8505006210545c78a4900f2164409ac0d3091901ce1cc8509039e108c52080bf006204442a78559160a017414c815100860bd415988150a3e14cc5b885270b1227f42c282410e0e1c2431c86370d8a1a543728af70efa2ca409a821b1566144441786b701520f9403983dc905f091c4174a418222153c2ac8b050532054440a82f50566147c2998b710a4e27f43838a85027b05540ce813c93fb161431c883f02a91df6088854f0ab22c14183830507a61eea211c0bf0062073c088854f0ab22c1402e829902a2010c18282f5102a104420189fd0e262ab453087030d1a147c299877d07e6138411182410b121e744c2842315651df6299851f017e054415981350efa2acc28585110f2e1674417c157010d1e5e2c285890c7209041c3477d88220f4c3cb877d084e0554252813287330e640a645ef905e0e941be4399817e14242d5851b039e209c2508a41080617bc2fd85e90ed21db4273870b0a5e149c0aa8b1d09e616142c4863904822e941cc835e974b06741d58384963b209c2a781110ca62c1431d82f5107f06741d583808bdf02fc0e788271482100c250805d006216ac28d8b650c42193c5b3840d01a617bc27984f709da157c11280790d4a1d842f68639106517be069864f0c42209c01885ab0a9e0444329835d160a0bd42f782250a661684274883f0b1217b412089f70eda03a43858b1c8bdf017403c85ef0d49073e0e7849a973b143c30d853c9567147c559440b882e102a5aacb950d512d1e0d080a8956714cc41541cf839e02fc2848b470c1e10542988ab715662d525a3c0bf173a073c5a38ba50a1200c4114805d174e100c5104ba7845201745cf86e714c21ab437b807d081a2d9430583a906592e7e10d824104860a0a510c031082228844fe4b9d817e073c5cf8a610e8614245ce860f082a2ada5cec0bf0a12073c5cf86e30d8a2e3c01881110ab20b345ce8ba582ee05525d1c5171743154c29985270b092e7e1148b4700ba2d5410d852f04821a6a5cec22900ba1b9c53086ad0dee01f4545840d0c162d925cdc51f0aa614cc126858e973312c4259831290370e9c408881b04b60f125c5c51b00ba08a4110821b161a13941208b8f0bda149c5c541cf839e126a532c05d0a62299403e4b978eda1c2c1c041cf839e05525cac6c507c1299e53383e097271abc38e444f808210cc201844f171f100c4fe45ef8b5629843b0821b0bd217b412085fb0c7217ba573c50907c22b9c2e64b8d8d5a1bfa5c5c63909e12e26293807716d7103424241cf839e05325b3c64f09192d6637480fc90c3034c409c40d08fd18ce39b8a968be71644278439581a601d20e7c4a10086146c05f81cf0be6016c06a819b172210cc1ca82bb17250e5605f80d502ee16ac0188509171e213c30583ad102604441ca45f3817e17cc15d8b89033a073c25085ab0a3614242018b8b0b16039407588610c662daa430c11109e61474291829306b917ce05f81110be518ce30788128be7142425081770b56146c12685f30806213c2fd860b075a08a440985330a4e162427884f30c721d3c31985e2902710545b34395909e17ec29985270b1213c4279828510260e5443045f38a1200c425080430a360fcc39087250e2a1cf43b48a090be627f429985270bf6182c2c484f316b1073e05f82b3039e2e345c9c51b0086128402d80d503362e4421981770b5600c45c5864d090a103403b86a50ec21ac42f680a90c7209042784b9187ea2a3c0554b8d8a3602fc0bb84a10566073c02d80d517192e3e02d8241015208a435986a700e9290601884a1008616ac28d83f30e421c9438a8769148217ca5c6c19b008604f43678abd0e4a2bdc36a83f5015207342198241075a213a5c5c19d0b5617ec2f4876b14d204f25c4c4a1008616ac28d83f30e421ca439287150da61da45be85ed000a18ec2f9c509141227f41ee840d16c9073e15984a1008602fc0bb85ab0a3617cc1d3819d027a1b3c55e8a690e4a1b543b583f307ea073c0e685ed08aa034c5c2c63b0b1517ce15985f3049a12842d5851b0a12100c42785fb0c162a642f4484f8d12193427846338e021db22f9c4a1008616ac28d80bf07e61c8439287150ed217a42fd8a0916bd02fe05f849a8bb317643a542d182a22a0a0e1c40d168504be06980ac817f05543198ac50a3e2e1c2ac812f0932067c0a680bf0322070c14c82d113b62cfc1218609075618b4427886304aa) (q (ReplayFast.packedGroup 6 0x100c50842e981660b9e56f838285bf283c0aa42ab801a1bca10ec40d0c0e15920c5c27704e60bd40c540838822020a109c4150062020e350871d07c101ce018869480cb276403985ad04261414032851b0e6e1c4c10e808284a309340684227894201aa10ec5050806103c1ec40fd8d1213c2041c2130a6201cc2d6850500ca146c07e86e909ce1bc410e84d901060a2c5698b5102b311240308a45036a2ba2041c0730426019428285ad0a361cdc598876309b2056410e86b30e8614c4041804100be213c2c582410e2d056628d85ad0bf6053415c84a10bd1020e34780370a0a093421084d3109e1034112825080cb084c298850500e6020c032860f045605643a1840f156d070e2bc854480cb020c109840f080617cc10e853100ca070c21988b91306023c44487e68387154c20784030a0a0934278859105d21522032c083080617cc3478037043a084c298850500e616b411282270386010421987270a32019406982ab076625544ca82e70bfa0ebc387876e8557103c3048593169a15e423b4065881e260c01b809700ca126416a41c38aa60934030869b012e2c5c29d856105aa131c0e181f78766173a0e1c60909aa267a041c2130a621414039808304560b7c0acc2fb0555020e10e8159010617cc10985310aa6147c1c8804103ee070c077873104821a6c27884eb09ee13ec2cf88b505ae2a0a0e1c1c3043a17cc0ac839107de020c020805f042614c428286090a961d0c03985ad0e8e2bec0a68a6104421b1409b8abd1136042c2d683d90b9a0fac135814283ef08742f98159072201042a980830d1e00dc109853107ce103458b809d0032008c07780f50e62090434d84f109d6167c452820d05ae07da398c05f043e293c38b43e7843a17cc0ac839100be084c1f78609010614c428280730b5a152c3a18a61026e087c120869b0a720f9c24c862c87cf22fc1f388c48723154c3478037049a112403084d30d3613c406584eb09f6167c022804b1169020e2f980370d1e0894269821d042614c428280730b5a0fbc30480830e861d1c57286b1026e1b140a683910a3e154c01b822509a6017c08587310482083c34d827709ee0acc5414731806e134c44d804101660f9c1ec44d388922bd21f7c553175d020e11285f30d1e087410980730c12020c2068421029a0e46112840d013a03cc069805f008214c4282810b03360e44120820f0d3613dc39884d30216010436586b301560fbc09d44d38b5a29b426947318a6214142d684e70de2134e56a82768723042c079805f0b5a1c5c35a86b3150a2bec52582230b9a09ac56340838426182428f821d0aa617cc29885050a8a164427885850482093412484f709f213ec29d85390082017c24687170d66292c11182f501060b64541408381de1a3c01b8053090a107c041862d00560d64089839109a51c5e0a686b781a603cc0cd80a88be71364109821d045a01742988505171e108c362821f0e8e09042f5ca490aa617ca26cc2130a6201741168423043e090410e8031082a141442786091755108622484d8843b08742018213081e141403985ad029a17ac51343038c122d32174c7170e8d087603982fd042614c4282821d04560aac16fc75515910aae5308ae50442002c095421d8556084c03982fd0a6216b410e82df0e690876347803700e60bf429885050b5a018422484d9012e162c20682250c12152c3a18a6115ca08745138241148a032a155c07305fa1adc10942518c12152a109c07304260aac181850904a201cc109830305d2100c2848a110e4229b438a842084a32d7c12882b902991cbe06980cc86071cbc174c2ab00e6084c3028b790a1200c4114805d0606149c09a82e8860708a402e82fb0d4a1aa45308afb0436090442785fb16890ba65b58078855701cc10982fb0b5a0c0c39882b70ee21bc439283fb0a12100c5c78aff142200dc299810d04a21664155804909ea1e242c2863d04d10aae14581e70f0e1e1417482aa8e630c0c397c0730426100c5b8860b0a120a2c2d685cd0eaa1d6c57283fb084329441ef430380e6084c29383030ee21bc457b8421058211fc069844901e6010402f824308f7067c054442180e6084c181877114da1d8c37883fb0dca0adc17d8b4f17150c0e039821316f20bec2d6805d04522e7c16fc6e30dde289c0a6421397461cc423d82df0a121a3c0cb80730b5a0c0c201851b0082017c50884330e421ca445c87270e2a1aec10983d9015a1034069809c8607100c284868f032e00dc0308b5f0f06025c20680d30ac2135418185910e5e11f2181c0610f060e2c210824d060613c431a8113149a1eea398cba316f1181628f8ba088f70b7c5d1868f032e01cc2d6873108062e6c020805f0866147c2998b710aa61a6c2c2899904821644302847b0aae020c4cb87e70cb603641d8895488f7142404e80d3015a1ad43588afb0e5611ec32f86590b8d18163478197006e1e0c04b840d01a62a8423b45e58e26285216fc07305fa2e8c34781970b5a181428d82b716c21e0c04e806104861794201843311d60b7c49345e596ca03cc0cf85e496c30b04201814d15ff146c0218a2709421bc439283f28c0b01cc5d185ad0c0a1cc4219814d0ddb0ad437647318a66147c29382c10b0a1e0c31b864700ca27ea302c68f032e00dc0308783012e103416080d30ac2) (ReplayFast.packedGroup 6 0x13940128713171e03a4293848c804b29843468223007a010c12081a901a1008e011802513d1139e17e86270a1e1574084827509470a1c2d841e18c4e143c2ae81090d7a2b9456a85b1050e09ba042c0650212062c34280850a0e16bc17e8531167a2d12042c0850ba216bc036818b00ca143c17e81e111722bfc201873083c3065c03082b702120bf45a286f314da29a43828355148a22c41d5863b06fe07841c0408583160adc2d7806502122a9c032818b00da174404285af006601741558a30810b05cc313850f021200cc17e805d168a1bc43558533132e149c5668a0c80db01940c585090b5a0a340368085009a128c084828d0b5a142417e85a504ea147c30486f113b618fc1fd84f7147e20ca251c109032e195401986f10de60fec25183df07c204a4201840d02e2112404e408580ca0a342d685090066062c34282b7047a10bc3788ae514da0fec27387550ec60f842e68625081a14fc5b284030ba101b6032818b010a01342f881731462142401982b5047a1bc41fd88b500da0f822f8c28d0b5a042401985f0810b16b403285090066062c34282b7010a08f40b986f114da0fec3b183e10c4a10542088a1492ab27f42c248b9948a06a43c5474b8b321a1a368c53104410dbe0b9819d0da10d2e116806502e600bc0c58a750826036c35386ad0dae1d2c2988a6505b215241b1836f03a21164235882112aa0d2c45c4b4f85e60f325a2c5af056e09da537c04314dd29d60b9822d082629d251aca3504ed2ca628e8b2894df0ad41408a6f047907262ae815103912c760e680d316852b5e0a581208be30bf42f88128810b0adc04243958d5a0e5234dc2b3056e07220f0c241033203420e4c11705360d720c5cb1d0d362c7403082510ba22b5c58e818b00ca0724126884f019a28fc0cc8713157a04ea0e4c1070066034c2248403147e103c389871d0e2a2af40a5872d0276093434484f10b2211f40e481228277010c083813b0272128415981e0963f0b043278482963b019458e8ad70ba21e1c116805d082a00bc06980e900f22e4c51f4a6394c601f258ecad7082a141c0328173005e01741168af596aa01f256bc18b16bd26564ca86c316252b362af840d044a01f2563c2ff0f192afe02e822d0d1a2a863528078942b03a45b342d980ba2c720c5c2d903161a6e2b087868317174403282d9035a062c12680cd01d2164c51f86c50e8e292216cc2d900c21a6c128ca45036a094234dca15049a1a6c2a985f6947f100c57c4983859a0bfc4c14a158ba2010c0c582d90a6201840328685094228fc55486cf049a2854065801b0a0e139c2d485ab0b5e0a6c17f8b04942b010c2508685142a019251fc2d9147e2d8a54ac2ff149f0a6c2db8b04947f17442508685008601940c58a1587fa1122397c5050a890ff620183fd15f10b660c58065005e05cc51f872f148a06d4298822d142a034c16c8ae8942b01740da8a4500ea1a94530821f0482034416cc02105b11cbe51f806502e6062c2e8810700861cbc0cc86d18086041c0178531045a01744ca800d0d861b3c37381210272088414382b305ea09ac368472f849a1cbc032802f142a062a51fc06502e600bc0c58685049a293c0da8531045a017406680d300ea1a9435486ad14c21b0411082f5147e1e342d485b70a0a1a72528c5931491293e12680650ba2010c2508a4f019a2aa44ca86ce949f1744032818b005e05cc083804301a628561168a1180ba1a3435280748023003c0088ae88317062c5cd49ef85fe15643c64997805e10444f749838ab20a12493c107005e05cc4ca8926917f0bfc368c55904fd062e2e880650d0a093436883b1035a1e1c069856101d228c402e802f020e010c25089950d2a163437887690d521c8403583f3089a01dc03c8171044a062c17f839f038218e42f1829a831716bc15c818a8da3093403286d1148a06d406880cd00b20184069802f02e6260c35486c1117e150a4c1c065005e14cc03a8077044a103420885270b1213a424046d18d0a1744032804309421b4455486cf0e4a26544cb83f308062dca368c0650ba21a1412686d105fe12840218107019a260c31c89970d9e1da409f85e305660a6c2db827e932f010c39283f3132a100c2244995805e017445a498380ca010c08384f10746149c159813f0d9e1c944c146d18942010c3688ae30c721b3c27887250a4e260e20183f28bc717ec2d585e28da32a443688ae2924f1b0c09148bf8212048a45ac107008612423f3c4030dd51e6617f829b04fd1e3608b8acc8f1701842b08ae88f1318040144787835a2d8a3c2c2c101391ade01f86b68edf141c3a1874714c21b1454a47538d9e1b2c3a48a6d15ae151a1e4c3c904060f2a36fc78b0f1a27a20d3c1a70dbd1ba629985990b0915962b286048c2b185437484c08e630adc2d785d10216010c25082770de629b4534876316fa2a440748b848e2f141c5c742ab8216010c1558a268e1f181c32846e9883a09c22fec05b02ee2afa032c065093517ce02d8171030a035403b45eb807e1a822f4c7210e2a0f6a26bc4d7043515e63cd879913d10b6652282d90ea5159602f853100e614643a38241048617aa28cc22d00e62dba026c5250099136617a8b1e809b0134200447b898e18b223bc05b01aa11ea210c41500620f821f3c19902850ebe17783c68723))) (q (ReplayFast.packedGroup 6 0x194019818b00d201fc14d81c90696141c51f840f0a621c4c3628703023a1d1c02c805d030e158405a822504220854061809703d600440cc89dd06fa0e1c32d8b4c816b15242a580b50c0e16c21a5c29b0ab20b1e313850f0b6101fe01180650ba2001c28f84030ab200cc28483df0d8a1d1c03f85310606276a11bc559022e054445c80bf0509047608380430d1901fe011800700d201fc522811702a2047203fc0650046174400384030a1200cc1ef871300d2041c021868d00b201740c38561032e025c00b802d156501a600380650316008c2e8851f0806156403481c9008601fc51f80898e262af453d828080ff0a6c57689e9173a13543d04069804601942e8800708061564019850907be1b143a380690a620c0c28f89da80d30194011818b0ba2001c201850900660f7c38e86af064a147c2ac8aed16e2065c26a83ab0092142401983df0e3a1b740a58713157a041c021819d16360a042cd81d30566034c06187508093054459c400780fe001c02480e90b150126003802300d201941638237000f008c03485070d0a17440328a3f0e26298439b85a90b560a6c00381e107fa010c08b88b9017e2c12003c07f0d0a01a4283802300ca174451f87130e6e16ac30e829b157a100c576818b06960d5408b80070bb61e8c151853c800f008c34280690a0e01942e88a3f0e261cdc2d5829b0b522af40c58355022e2c1417a8a4506960184530840f080614c457683fd000e088c12080cb0f3a26140448048858f16dc14d82c7148a045c1ae8b0505ea102c030844902922ba2163c18b0ba201941aa86cf07f601a42838065006606e41f08415089108de2d5806500d2141c34285d100660e6439b84490e2606e203fc0690d0a1744011818b00ca18ec16385b705360f7411b84a103c2045c1d5835d160a0afc1f4807f0e260fb2205c033082a08b40b98a6487db2914283806500660f841ef840d082a288c030844901962ba423f82470aea2a1c4b543e98a0e28fc2c984d50e261c5439b87770bb619f211bc023031601943428069058e16dc1ee85d107d20fb4074848d1686168c2cf840d1462141c01981070086191455e868d028601740cc823687db28fc2c983fd0d8a010c3a38a4911710fa6011818b00ca1a14034863b058e16dc1ee829b0a0e174401983ab07d2086408b835d160a0afc1f6864500ff0bd45308703017e0e04030844900fd0fb6522840d082a018422480cb15d211fc1238a870aea25b210cc63b06aa1b3c54288b50e0e20fc10c8ba487d3062c1d5802300ca1a14034863b058e0a6c2db85070ba2100c51f840f0696164c1fe84d50e261c54030803d00861c0c3968117160611f412080d301950f7615d869a858f141c2d586090bf618ca034c02300d21884163829b0a1e14f2163c06900ca00cc28482c7142a162c5b280d3089210340b9805d16aa2e22163c0690b32188416383c30ca10b1e2e8806900ca1424019840307be1c743578713157a008c576818b06aa045c163832580ba265a163c19711620aae27782a3805a01220f0c4a1146106de53086c501cb2c341f04069804601a4042c50f0536189c29e40698d0a1744032803303161424034806d0ed20fec1f083df081a100c29380e908fd01b62d58625057628c2034c5fb0b56062c31d85330d0a17440118aed00ca0eac034852700da18942f182b30576291408b8541036e02141ae8515050a1bac1838333144606fc4b5408589e62552036c5270b56019428485330ba2008c019818b0ed21dac3b183fb14d21cf41f083550b96171c2068117050e181c244847f09da142c28880e501d6071c1ae4069875617ec2d585090c7600cc20184d507be1bac3898715050e2af43b0877706aa189433e8a45022e0acc2c8835d0a8213cc2df81b7037e1612012c53700d2102a011c06d010a277401180250a62062c17e80610a0e0214026806d00ca07840c385611172010c15a82a3091a2d0c2c885a30b3e103411b819905561c1c3a385450a92089404b800f019609041be865b070d0aae08486cc846f15840c3878b0022011402584d302ba08dc10642a38a0e15740848a3f081e164c38986c515ca1d1c1378b4d0a920a1c30382250b6200b404b41e1804a008c298808503160184283806d009a019401982ab08920a8c2c881e08547112424641e18aba2b5403f83ab05fa0424163804303c204e412086cf0d962a1445a8a6d0e0e084413783810ea60a1c31c860705450b1e1d5851f05fa29140658ae9167e2cec59c824703620c542ba82c7079a24ea155c3ab080628fc207859309aa1c54396847d01a601fc51f86c50e8e1c4c3818ae505fa157408489f50c0e2b541be838104de090431c828705472c842d841e180860ad41408aab06f906a6555828080ff06640ce8a4515d100960118085009a01b4032810903160bf44ee822d082a141c02e853104421b8c53086c500e61d0c5048a490a960fa41f68669136d008e042804d00da062c2878627004601840cb853316e20c942af82c10b3a100c01281870ac2025c00a801713d10096313850f0aba0eac36f83cd054616c2011c06d010a013403281090066062c17e805d03c2286c01180250556139c52281a900fe1bc4068840308221b941fd824107ba1374111402580da0214011806500660424026818b05fa078450d805d09be) (q (ReplayFast.packedGroup 6 0x1c740a5821082430904599408981a611242b083a7033a28fc0e686dd0e3901a603281070022007402c806101d209340dc87870196033400d81990066141c044884f0c1a0eb429880690241022600e8507049a17440088065081e022451f87130d8a2af43a385f9027506e61268011003a08ac2e8805900ca112420780890a0e28fc3628554836f16dc2b1835d05da083428981ee82831b1451f4121828204842db8287072501ee360821080b30074008806500b2105417c822f005e299202cc011003a08bc032802f01d2093403d81b50a62017402c80cd072a1b9a03dc5d100f601920d2c38507060acc17a8284831f0a2417b8326811f010c15d8ae0804b16bc5a8401d8022019400e81790049007600e8b74804b00740088025011e0e9c1d48a14811f004401282f9003a174429385330452023c02e8065005e03a40c780d308fe103403e86a5036e1aa20c7c05d005e01d40dc86a50d521aac1448a610d8a1bf42db81170e9e2c34303895b04e1009600e85d10a4e00442998229011e291401280e9049a06d427880d10c9618d403384930c29023e032802f020e010c19888611421016602e8229121e0754110401d8022019400e805902f205d445c4059803a004402c808f074e28c2047c01d0022016417c85d100ca00cc201808f117208a4208805d00fa28843528a611619023e2e8840300220164074850f00ca063c0d28a330b32186c2d0808f012a1ed4410845d104906961e484d512ad063e114818f01b6206c40887b504022ac200ec0110ba203a403280430066100c140821902ea00745b88a3303c210342f4401d86de00440328281043205d42b080610ba2100c02c82f901d20d5428f855d004e1b7c00e80cb15d2091c0d283c705d60bbc54181eb06ba165448e428180b203a400883a50752166430d86508433019400880e90ba20164019836f0502100c02182f904320da40f083550e4228cc38a8aee86d3019400880e90ba20164019836f0502018420185790dbe007457481d90f6a116c411401d803a007c4f443558086019408382bb0942078431d87290da61c2c0a18b6906fd08662e8840300ca00cc021801100b203a410c8b71057612841b4421987921b7c15d82188503010c08380d30ac20e9c0ce81cd0daa1b6455e86c106aa0a040908027050e07aa1b7c5d100ca00cc008817904521044198c05d023a0cc203dc02f132901662e880e900220194126807b148a06d406880cd00b20184069802f02f208a403a86a50d5229843628b8f09ba2c3448781d585ea16dc3c6407b97361a141268b5f0ba2004403280430942100c1f987210e521a9c36986dd1552033406981d50ac210440bc822900f507560ba81d486631a9403e421180662c4a07ec11706b903a60088065051e03f4198850506de03a4115878705f2162c1088b4114510efe2828415045e112c1f0433181fa0dbc0748b7301fa0dbc2848011142a182c0748065051e05e43c3821104520ea438e870106610dbe07e806500220a3c01985090ba2100c1ef871d0d5e052c1b788b90733041c09341e18d0a07841f9436f806610440bc822914850a4620183de825300bc37d86fd0d821aac094800b00e90856148832a82b3100c2434131842a1aa207ec06500220a3c0ba80fd02b20e9c098860f05f20efc19741318262149c1b784490aa10dbe008815905f204c40328033074e03f40ba828f0be20cbc3058b6701a606e2197c50906561bec57d85cd0b5216ac024c51f009104c60328033002205d414785090262100c1ef82c78e3a052c092429785f2017436842918df60856360812483730be402e8229031701d45c6832682b304c407e801100ca05d414780330a12049436186c107f61bec1f083df081a100c0ac841504522d943058ac082632db407ec01100ca05d414781070ba200cc284859b0242100c36186bf07f61b5c1f0840d01fa0e9c0ce8b1c81fb0194008828f020e05d401981210d821bec2e8859b0806093407e884f0456183c56040fd80ca00cc2848011051e041c0ba81210d860fec1f0840d0d821bec2e8859b08062d9430583ad06620cac10a88b4811316442c980fc80d31b0c35f87490dae0734069834a80470cbc58a82748023019401980230ba2001c00880690a0e04c414d81c90a620224074818b0e261b1408e874700ba061c2468b430696164420686070a9214f4112802d09a5062e008808901d201a428382108113001c28f85d1004604c40e480430ab2062c0328089000e04c401181b90391092e28f82378ab22cea098c0690022008c003855900ca0b1c522811702a20a141ae82f505220a5c19e833b046e102c030844909a6032c01a8247049604c410642378046001c16380690ba222e42118236858f01a428380110a620b1c074858b042218243628747069712345a1859114ed0b1e03480230a6217440218065020e0044003855915da00cc0c5836f00c211240dc87130e3a2af4530814b0502049c58d82b3050e1454341827f018612b406541b98316004403285d100d2141c003836f089206e2108c065037300cc0dc40b5881a089404e40698046001c2ac806900ff0a6c1634069800e147c01185590092019428480110a4e1744019806907c2103423f80e9124e1122034c7130e3a04740a5805d163611240cb87848023008c00385590ba2) (ReplayFast.packedGroup 6 0x99a405c48f04c203e40bb819f0376202a348c50f0d2126c62fd89d513a2243433c825512fd216e42d88770cf221e2401c9b104ae095412c88030fc526c648287d104ca0984484867911cd26be24183430139265e26884cf09e105ee1d4817b0792237c1338375848603820bdc2f901e2265c0bd832311fe252c1ba827902d621fa4cbc0f1106f0b04247417b81e2265c0bd832385f20c8413c806302d605944c6809304861f3423788ec86431f54237894084f314cc18986010c062cbc2af417b85f2231c496894b04d209e448c83230642272c41b860102f60c4a4cbc5930456231a1cac3950935265601f8b46930b17fc2fa84a5037d25b62ac8811050925ae26783e3097a0712253c4a5094e0f8a0afc18702be1a3a4adc1f506d1247e17e891e917b22f423687c292ab103c4d64401809e2c621e8c05107a21002493c18703c9191620785070c892476019828d0b5a182457348bf8bb2152245cc5050c1e2d72397c6070e5e187245ac3b30ca10b6601882d890c308b402e8737154120fe0838043005e0a44389805d0d1920ce208840307b520be2938488904b10f4008480785ce02a23f0c8070fba1f7c33687e0900f209433c8671100d20963fe866f1001200e401867910111f963f987e5091e11ac3fa482388d61f92204c40907c601822cfc047163114b628f859f0a59208628f859916a50efe01883be90370a2c5684389848214c41c4430d8ab22c12134c30d097e09a240bc1a1154622aa408c2f515b60bfa150c1110b6e0a8458247eb8d121faa3dec03309211ed601e804f020e00cc03d475380861d4a3d1c481090618c4287479d820e192a3c5c43101650f3e17983ce8f0f0a1c147828d117d1e1600d8a468eef01ac51b8a9080d7128428d873d00d51d8e02e8753805e041c2c645dd880617723a7c495102d1d2e20181ca858b154c16285d68d3f025c34f85a7101d1cf621880108e770a2c51443038a620c0a27fc6090a0a173227ec4fd09fd165615b863b0b2a2d12398c1090af2017c4f0872d8c961b9a393c5b70c66141437e431f863e10d429d8b7e809316dc02447118a3616bc34e470b8b5a0a3408480330b9a0b0c3aa46fd8b5215642fd8355152d1bee2d485590b9a0d543aa46eb8b82127a370c6390c760b4232ac1510ab2102a294c0330ca9072e51f852903951b762a98a7e8db30b2c18546d787e2136c5c743b7876e099a368c0b900c915562aa849a8d9b1c4c4ad46a382d60712345c5210d0710dc1fc467d84860e1232ac50907bd192e019800c88f3164c23c429985660ad414c46338c0e1824305852705821c42239c10b00e5070e2198a3d08e613840e143a3844a017c0cb824305f22d22153c55d054d0e862d6828b159e182c540439f806614241ef8b4b0e390b0e02f868c855b0ad4217427383422bb417e86ed14b613943598a4b0e69089e28485cc81bb2d7c218824d0d1204242d780dd044e06d413982b307420e8c1d982f5166d089e28d84a115c62a9403540dd96be10c43448599049a2cbc28d86f10e4a0e7c11380610a661a242cc824d0b0e14742918b2f036a0b0c54d80dd01c2203c10688b10b4200e40f782ad0c350e7e37886ab0a66036c0b9802f00ba1cca139c10904e609dc14482f507660e7a2fccb310d6517c601985a48bd310c421989d88bcb05cc0178a2c8bc71a2c01286a28bb70a1c01242af88060aba2d2c507081e0f822caca6d0e0a0e020c9c1750326206a2c5c9971456036c20884748afb0cd42af42918a1200cc1484579808200fc2b1c521164515562848031105d15060cf80d903a61b5435889f08307018c0c18b17005600f42a045518a360d542f287268a9b16b4146810904e9150611283dd032d14fe2818403082215f45c74479881e11e229bc4e909da2cea289c5bb0981049609181250212295a1ffc3ff094e10a2269c5ad0216134a273c5ad0dd90a961068239054a07ba269c2b5154d12b615a89b0890f1674299843108662d6a23ec59d0a66147c2a989e688bb061c544444b8b5a2892211c50107ba14ca205c51f16710fde43f887308be21aa1f9c4ed09d2276a1f6c24307110fa61d38a1887bb14c4121805f0dc2296a1cac505159229f409542c385860ed41d043938d120ecc310874a86df14c453943698a4202f21aac51b026d0cc628d873685e314943de4281935e258210cc5330b09080602d8a2e83d7124436741e18b5a1cea0eac1090b1907360cb83f68373141c01983e08297141c20a822f15e904ee14d83568243003434e40e985e20ac2068c2b30509022600686e680f7017c00e4059850e0a3417f81c0803b02b434a86b480230194008801d00b205e40ba8561045601ec2c580330a0e18345a1848d081a16445d4854c80f70044032805902f205d42b0878705f222e42e88043003a08ac0308171081e141c51f84030e261b145568a610e8e048406581e1001e147c04c807b0c7e101c4f2407b8b2617e2034c5d9147d016600e80e90022019402c8061045601a452288b904a20be41d3807b0892032c0908a610dee063c2c585b7022e1d5a03dc05900d222e4008806104a20e9c17c8a45003a08ac2e88065147e1c4c38e8a610dba048406580d101a606640e640698022007411585d100b2019403482f9011204ec2c5860d07520cb403d86fa8277019400e85d1147e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0cf804114b60ba457b82f505fa1c2413f85bf037e156213fc3a5070a0acc0d2827f068e030a243c2530b0602dc031860d04560be444b888b0bfe17d42558312885302dc2c18573011a099c1d28253099a018c2438429078218341178897112a17fc2fa85930956131c265880a890f08b421e8593112910a606a822d0f71023612985830ae602dc0318375045a09840318895011a164c1d580f886eb03d407883638b26135447f425384a60dd41298261016e018c1168243011a0eac073425384a6090c21e42538ae6018c2c98253066f090c222840f08062622129c063080a10a40318593016e160c2b982670862090c030844504a60f0426a88c7041e252c19b80970e9600da129c60d045600a446740b780c6097412f825b06c6094c05b82310486183413c843d0b261f7c4bc812d005317fc014427988d21232129c36304a6096c12f89d511c502de1b1825b04be09740318243016e1f84243843d0b2609e2243c25d04a6090c1a8806306c6096c12f846908fe13a4261848689d312ec29d81bf0a3e1622243c25f04ba018c12d836308d210b423f40b784ba094c121835100c60d8c12d825f0bfe06fc28f80b70b1214ec234847f098e10b2234c5930fbe259422d896e816f10f422084130b2602dc4b043c98222153c5824363844a018c1d48531046201741e48363044229843a182430022294421e435189a21334066423587520eac2ff8351046a06fa1e4c3c90cea19e412989008793018c1d48531044a08c402e821f14c21d0c5244323845a061a11cc8cf0ce2231a11ac4d103c905f62ff835882f70eac1d4818680df14241f04063840e081410181f90a661674031824700de03ac21e828309e2162406684e9132e06fc30185ff0abe08e412d83a905f224ec49c866d127901be2ce8063048e05ec119806f04c20f040be84d50ffe1674031824702f608cc0378261078205f426a89c908de26720bec4d50a661a440be80db046a23fc463820f12960ce419989cb0b8a246211ac5330d2217ec334846f133e018419c834d0642027404b82fd0836005c559417d8ffa1f043e68669041e200419c87d480df14cc0bd82330b3a1a44031824700de099c06980e709aa0eac4b789710bf619a428f82f115b21624243862b0a7e16d4240417b80c6091c2ce83a902fa05ec037822900ae09742ad87e1046a09e63ca896e846b1f8423883c882f7018c123859d04b609840bd8279046a08a43e086730f8908d613c82f9064608d423587d284f30be43e187d7045208d20bdc26104b60be403182470b3a05ec238846d117a08a44a1823580c209e40b58165131a024a0bdc063048e096c2ce817b0452231c2378063048e16740bd8229117505f617c83a900c6091c2ce853302fa096c13084810f2613a42c484450806250c3e98471128105f6123859d00de08a402b825d025a1f7c3ec84650fb904b6096896108ce25ba096c47108d2257a037c23501c2099a031c59d00de04b4031825704aa05f41d4849f08e21e562368958893f25bc1e4c46f12ad05f61d485bb02f9018e096806f0752090c1038205040607e4031880f04ba096c06b87ca80c704b403782430b3a0f24031822901ae1ee2031c2f90486018c46b87c908e20c8a031c24304d22e6413c8aed097e12ac25c84bd00c6059404b8017006e127c4f48ba70c7606fc21983e311f90f26096806f0752090c130888d04521e52096c06f0752090c096826101ea095c12e8229111904b603782f90752090c02f83c904aa094c3d182c10452058c096821b034218e4525870507051e8e299859d05f20ea43c9889d045220da3c9c4830c020c4c25587a2879301bc17c83a90486017c2ce8533040e081410181f90792099c3e58225101e086c53086f70f26236c038832d0c0e182c13847938b3a23842ad88e50cda237a1e4c06f05f2090c2ce83c904b620dc114888b04f20594406851382f20552037c59d046601bc2898793058203d42418267069a02723c9c59d048608cc289806f0f261e56078826109aa0eac46f479384ce0f0426a80d90f99144e3c9806f00be095c2ce883704ae14cc119859d0d22144c06c81cd081a0554284803307c21c4c2bc8a31020e1a323c9c5330b3a18e431d851f0b0e09544bb406f8b3a213412b825500de035c28985bb8b76198c33287dc8b771ff433387de8a27095412b859d02fa144c3fe86771009144e33a86790ffd05f63f187df0b061f6c22c87dc80df213412a82570a6608cc2ce86910486242c2c1843508761604486848f083a25dc40180d50a2602343c9879512f625d4037866d103a05f44c045138b7619e433887b311a2275c3d8806f0c32106c289883a8b771ebc46687ad139a01bc337883913a605f60be8619083613042dd85008a2714040be851292ef2b0c4c789770cc625c24c7c65f0cba25ba486c63b1361242e2ce884d04ae1232426c533046616743488243121a26dc0cf890b09e21624274851f0abe17ec2ff884d09a206fa485c3ab01aa067c121805f0b3a14cc21884371216263c020851f0d6a2bdc2c387090c720e0c17e8559034a0414039490d8b3a090c06b890d13aa09841e084d50f9927564ea88df0ce623824eac6770cea23fa486c7cf120e098447186791201242e31d85fb0f9e241c4868261099a238c0df866f0bfe242a4dbc0f90782) (q (ReplayFast.packedGroup 6 0x3862198563034221fc22a886a811b06fc02b8b1880e310cc2b181a1048614ec2bd8533109613440e284ab05a901a601484f100c601a421983d1049d01a64dc89c30cbe2702031c5930432147c290863b086626fc33989c480af0144127402980c600a4038859301c2198407380e1075603c4034823102f6263404683a500ae090c038802904b204b420281e5099e0f8c1b4412d82be23f433388f881c3039c034823100ae090c038802900c60384131825904ca09fc47381870c7602344c6851f080e04b446e815f88660da2096c27f03ca133c1f18b1881c3164c070897712f5038612a8363078101a602b805f0486018c29880710b261834115850713d5015e0388063025a098c12f8069075208ac02b4069825a039c03080e1048e018c2988071040e081410181f9030a057c06584450346061c34f803700d22d320d1c0e701c2091c030815f0196111c0498185025a097c131807100520eac26a827f00ae25d44b9820f0c760ddc49c892102d61804099831502a1057e096825f01ce03841028203131a057c5224185825a098c03880290022111420181850cb219c44ae41859342196c4ab412d848e018c0388593005213c4223812d030a0f0426a8363139a18ec1b8837b0a3e252c43f8587067205ac29c89cb02660c5430481c8830b04b412d8247005213c403180710b26183411582f9119e22544508abb098e0cda096c0e701c2091c03180710b26099c11883a90c1a0be449d87df12f21e2409640e780c6039c03880eb8b26141c52487470d8a2e3c2e840e780c601c420980d70a62090c11682d8816f0eac0aa40718052018c03880b7081a039c0758431086e01040d181b903b2016c2988243045a2c041ee80d503320f040c281e483b310340ec8a5b0332067c1e0892683b300cc2838b950d6906e60d1802900e203ac21b8041016e10c4073806302aa067c0dc82310d1e14c452d850701861acc52588ab13c2287417a86090dfa0f220dcc02900e202dc07380eb02aa067c1d58437008210c42d180630372147c06a81d904aa2cbc2c384f709f213ec116842283b316ec3f141b9893618ec01480710b46090c4d841a3805201c405b8063081a14c411583ed14c21d0c283882882db017c08285eb022d03ae01485a3016e1234073c5a304ae109427840b7805201c403180b704c2097407a80f9075608b417440b78b46123a046c231013901c62d18247087a13c2014c16d00e200a404680b700c6090c11680eb01ce068c20988c10f7e116c46141a38b4611fa075c06300e208b4014824302da023405b83ab034613542d180eb08fd068e46188ad08260984131847e82db01c40148241011a02dc031816d0756068c26a84c3083206e4131822d1159068e0148241011a168c0dc84c3034506e625784e88347018c216807082db01c40148241016e018c0dc81a3095212ec30185ff083205b4116860d05f2228a0dcc0290486039a0d1c0710052090404680b700c6068c0dc82670782183411788c50f8e029406681d90a2620620dcc07100c60ffc2d141a380e200a412080b700c6131c2fa83ff02d905f6530822080e300a4120808d016e018c121806101c203340658351001e29144c6809b02f605842648133030e068c0ec860d037222ca014c08d016e018c129807102fa0c8c01480f104f2164c19e822b07820d1c3e587cd0cee1f3a1a3c34711f2115c476434788b611b44754279883e05b4306822b04f100a603180b7011a094c038817d06460d1c0b6860d045e00a444b434780c602dc04680710b2608b419ec891112a224c132845b0f710c8e19e83470b26104c19143478b4603e423f433d81e20272191c88f11ea08b4132809c82fb01c412980b700c614c40d1817d081a13240c2860d04f3225c0dcc5ff0be906160b88187030a01740178a62834708ac191417d80e2094c04680b71122223c0be888d04c2098c3dc845308fd05f603183a902f6104c0b6c5a3136d01c61298063048e14c402f8279075201c40b8817b030a08b4017821f0dce1ab40d1407180e2041413c83a9048e017c031853104aa095c05b80c3045a087c371817d037205b418a8117022200fc017869483730ea41ac81c1037214142e941b98c0e14c402f822d043e29843a184150a9505f6301817c80e309e41d480630a62091c12a8257016e01c44558a1d07da0bd4116817b013a0d642ff847a80e309e412980630dc61b14038822d02f605540318257016e06e404e423996f606fa0dcc40d037101c613c824704aa095c12980710dce1ab402f806303ca0ea40b8817b030a00bc0d1c41500f901c613c8259016e134403881bf0bfe08e433c866f119501c6268819914961c1413c83a9048e017c03185310afe15ec12c825504ae094c04680b70c8e01c417e8797056a068c18a88a10cf2227a038c19914c21d0c37386b90ab20d1c0e2815108020724142835d00821414304833f067a152c40c840d013a01c40544347895605ac0b08359038218b414d427984b2095412b808d04f2018a129c08d00c60eac129825704aa0964234808d09190ba60cf8163032220f2129c3ab016e018c129888d04fe168c133822d06e909fe26a88de84a70234130826300c60d8c246418d883e063404e408d816e018c2b9858304a602341338429090e0f041b183a5099a10c431c843d086e) (ReplayFast.packedGroup 6 0x264c23387ed09aa01a41d4860b12b226940ef84c507ee18c40d080550ac501a6028803500562c1c22f89930052103c20885330486065c47784810b02160c27689a70c76018e12781f11505015e0d081db10e5015625884bb07c50146015803508ca19e42358953005600d4232846b08e2135441181df096a219a01ac02b0052014412180350752015402b83c703f6093c47c845111e5015e4b1845112bd01561d48243005223fc4b7824f03f60f1a01ac029005601440738035032e164c4aa40358056014401a801900aa057c4d44055806a014402a84510161015600c815f137100d601a8029005601440738b1700ae103c299805480af00a4015805101ce090c4d688f30b26018c2bd8055805a120201ac02900560144073818701b2015c081808b010200a4104803501362c5c02a80ed02f60f34034896281cf035c02b80ff00aa01a44d489b9016311844c840698866179a02bc7fd0fee11443f9405180a20be4058405180d2015c02885930056065c0e68483013a0eac06c834d0fb902c6034805700a2164c01583210162065c4d740b180be090c299843100561e4c112821b0dce298435c86f7016202341388a29015f0a3c0aa408d84d22e643008313095612f431883e3174d01a6028808d08c202bc4d0858300d102be32e899c811b015c02885930a6610c401589870806110c2bc8563034221c41d181c50322075c2408169005a2c5a02bc02b0052035c20887f301fe07f410489870806158c2cf82bb05c624a2028c02b135a1044028863b01ce2732028c02b135a00a44ef8583139a093c0fd81f1125a0de41b380af10fe25bc25784bd03760f1c0ef840f039900ae0158051011a015c073c58313bd015e0468051139a277c046802b00a2101431d80af125a00a402b40af86f20db443f894b099e1a8c1f18400811b01440158029011a18ec0578583049e07c449882bb1342100c2b140af811a00ac02882430c76241426681bf0bfe240c3348900811b164c299805100561014014851f011a0f8c26684cf0b0e039c0788167015e06160f4824e82cf100c3d040f18ab20b42057c02b00a2164c299851f011a10141f184b1099a133c05784b301e20acc1bc836b06ca2a0c4a7897509da0c44096c3390af903c60158405011a0f8c266805101e204b432b866913a104b64e9865d139d03c601580510b2614cc28f808d094e10141f184b1099a133c4f480af0b0e00a431880f100ae24c2078c6650cba0dcc4b883391299039e0d080af91061974440408d8a3e164c299805100561014218830f088610040d0803f011a02bc23789ed0d6a2a1412582b5021604e2057c1a1134221a458886a3133e250420d82fd1055023621884430b0610040d08b1900d211bc12188490d46071446a84b905fa12ac0734069848623b2028c02b080a10c42bc8051099a0f8c1878563034209cc04685930cda11ac05781bf13d2090c03440af834212fc2ff81c510d902360158431080a014426683e30ac6160c05781bf1632023435181c5095612e412188ef11ae11b417e80e785f21ed42de408d8342160c04640af834213342c184bf038a0236121884a80a3090c028846b0cf211c433184d50fe225740ef84b510dd01a6235867908e219b433986630af204b405782f50d6a2bdc362872315f61c24078838480a30144484865f120d014601584050b0201a431d808d099e0f8c2b18b190d46014411b88a7056a247a046c0690cbe135451881a1110901a601584d5080a01a41f184cf096a221a034c02b09aa00a42218563134e0684236888710121a8c0ef895112f60d84499805783e2093a015c0690056164c299808d0a3e191c121858900ae039c0b389450f4a1e9c3498967137619a44de84c70c62106c1a485011056245c2ea826b1255059e31c84d50ce619b4238867908d615e425a812d015e1ad457b86c50e462bec384838501e2157456a40f1856603c415a85290d8d03c6200805307e216b413584db0b91039e034802b011a147c12185930a66162402b86370c72039c03882f500d200ac046851f0486164c299858900ae18e409687a70f4a03c2096c4710cf20b9c05740f18056164c299808d0a3e01a4121858900ae18e431b80e70d2603c4454887681e3164c415855902a2106c07e8a79137a19bc305833312c5039e17a81a1007e09cc351877f0d2621dc070866d1056106c43d40578866015a070c2b5021616b451a838680af00a402b8368811b00ac034808d01c210cc2b140e181ce06fc25f85ff01c206ec078866d08e219e43fd81df12d103c64de866f03ba258a073c4d101c3158c038804110ee11c423589ed151e2cd2046c1a10576023407084d110b6215443a82eb0942256c17140e1834206fc25f85ff038a21ec3368876811b0aec0d085930a6610cc22c85210b1203840df84bf038a0232070c2bb03421344046c9f710ad01c60cf8a30805701c44dc84d5011a00ac51884a1136900ae03889b909aa00ac51840538ab2054408b8284805701a4038851f048623ec2bd8637011a1ea43d589b90052068443c81c5095612f40b5816902ce251c029802b084e0bf401c803510561564142808708060622029c1f300a601543fc846d1325023603880690052158c12181a111f6023443c40718866148403480290ac601c42c480e1011b13440e284bf0119))) (q (ReplayFast.packedGroup 6 0x90c1bf87070dde09dc049c1090935023621c8010807310f40654017802e00ae00a8824802f00ac00b863b002a0b04121803905ea0bf417c8197011a0f24049809b007e0aec0d48ba48137067c31d8029022e0a1415f82cf049e0f3447380a31081024e16080f30399023600a84f709da021e293848081030adc15d85b70d3500e600a85270a66005c01c82b70576045c15982c10102120c24084ed050a03f43c9833e8103017c00a85270a66005c01c82b705760acc121802b0c760b0411281970436298452586f70e0a27e404084890c0e0ca414380fd02aa0a3c2db408189da143c07e8287145100e600a802b002e18ec121837f0e121b94160803909ca1cd2015c015075603cc015403980be005429385330e0e1c2439f86e50e6a086c27082250c4a143c2404017802a005c121803901a603cc1d5819f00d20204043808d03220ad4420885303e2015a046c0870102005c0348015007203cc0cf83ab01a6090c29382fd011a24ec02f88070cc624e2046c08705fa005429385330a3e005c034803901e6067c1d580d304860b0402f805704d2201c0f48197141a18e424184810c6614242c2860109de1c2c2188315021a00dc0c140878102005c0348015007203cc0cf83ab01a6090c014805f01521ad457b8709010e093c28f852703e202340c8885f01261b1c01981070d29024e0cf805f01521ac436a83ab05ea201c33181d2811b156408b86e10349021e0cf88410322014c0b581bb0a4e265a040c015007203cc0148b4e80d3010401f840080af0054014805f049e0bf440386390a3e14cc2938586807300542938836805b1dd433d402b802a0b041d583a90399005e00a82c10a4e10f40714015805200ac02b806905e202340ad8155020e024c04080610ac2061c016809b032e025c0618015002e00e4201808b055a1d44559850b010d026e01680570056055403482f1006b0a442ec8302805b015c0498081030e00ac2b0806102aa01a417880290aba00d42c9802d09d613e427d8011080610c405085690396269c32f89a2805b02040158093005201a403080570ac2061c01a85310b26147c2ae815d02aa0bc4046802d044a026c058882b0a0207a416e840a8163018400b83d313ca117204dc50308062be420788be805b018404b8015002e00b428040358a3e065c29980970d22005400b80348103024c046805702aa041c015806905e200bc04d80b101020a1c38c8832816300ac075409b80ae0554046802b00d220fc17840938052015c0ae83c707520554015806905e2024c20186df0b2608ac2078af90c1a141c38d40938056015c0468155020e01a4178828f0117100c2cd406d80660a4456b871c80d3015c518808b00d2146c31d805700561ddc03587290e4a1b4c3b4806d0d2e041c047408b80d2146c045863b00ae00ac15988b7011a010c250806b05c61c84394872503e21c5436987690bda137c5c780610ac20554049810707cd023602b8a308117015c0ae40698056174202bc06905e6015a040c50f0aba1a6202bc02b00ad01a60158029079a015e00884d507561e3c3c88057005600a422384450ade15cc2b4857712ea09fc31d837706e20dec01a8921127221740b580bb02661f740a880db10ca100c217405780522d3c02b819d09aa0eac015885d002202ec24f87dc80af13541d5802902a60f342b1840312ad015608b80fd147613dc276812c809f067c0aa402b805601540278065008210cc2018033073e017c3b2402b80aa013c219802b0052090c03480810aea15ac0c2808b0f36015c4cc408b8806013a040c433080623aa034c51f0ae215b431d88fc80af18ec01a405580aa013c2198a31075613542a04055809e25ac0d0802b0aee100c1218842809f00ac014830f009e037c02a8401007e01a4218827300ae169c55984e713d1015e0158069009e15cc02a84010a4a00a406f830f03fe082c2b4805680d32ddc02ac563048600ac0d080550aea15cc0288849108a11544214055857600fc0d08521048618ec0158029009e037c18780550862110c2b4857704e623c4482885111a6140423684d5038a1a8c17087d1097e12ac0b088d9106209ec0ef82f906ae18b42ab4055848618ec02a88fd120a11544784055857618ec027802b0052093c4fb81ff1262169c2ab89350cd624da028c4d10471013e02a852100560144207863b13b202f42bb85730862003c00c803d008e013c20881a10746090c04d8b1710a21b240eb40558a4a0fe42188401007e06840158051081e10441d1805508be167c58c800f0032026c58b86c903c6075c0bd885c80ab100401f8431034200ac028840f08220e8c02a8b19003201a404d8b1709aa078c0eb817b10b101a600c804701362c5c36481d710d101560078b1880a32764028802b0ae6015431d85fb13650156015857300a210c402a405790560b742eb40558802139c125405188620c3c01580290a4215cc2b4857700a218ec2008035007e09ca028c24311ed00d62ae89e90a0214ac2d3402b805600d426a805100aa117c23684030fea158c0d0887303be0a0202ac0350056015458380511312264c2078533141a09c404682f91285015601a802b160e014426a80551356015c0348a3080af158c015805100aa00d44c4846d0fea135402b4069834225ac1fb405580a200d40158b0708be) (q (ReplayFast.packedGroup 6 0x86c099c2250d21039e0738088821b0ad4085898a81ff10dc5b6408985fa022202bc0ff00ad03ee29084370b11022604486f30dea1db4003802b00b603ec31d8563021a00bc084800d8082003207dc05b00d2053401781090019022607d802b01fe015c0038119029a00bc04441198212053207dc02b01fe0adc5a2810902aa18ec00383ab033e0e043848af7025a2cb202bc53300ad0296212801080af0294084811902120054293815504860bf4003805b00520eac06a819f00ae201c0fe81fb01f60f342dd411984860bf415b811a814b090c05282fd000e016c08c80150a4e038c13a81330d22089403986e3043504ce146814c8237046c0aa412d8862019208dc0070756067c23b8adf06f904660718a26821b2a440a640ff80122d1403440ed8a2200ec0f740e3800e005426f85ad01c6029431380ed0e2603fc01883e1081a149c13840ff81c614ca076c0a501c616b42728007002a298429985270d22089407640e3814a038a076c2fd1615038e003841501da137c07f80e30e8d03fe27284df0a961524334866d0cde25c44648335068a2534136891a81db08b400340a585ee0ea4003801500ba08a405280ed0dee29845728297173e1dc424d40ed800e08a417b873b075203ae24d80a58452029437b8a6115ca243c2728a5c81cf0bf415a810b000e01741168531154e088426f86e301c71b1421040df882a0f8205ac53313d2149c1e983d50c2902960bc818e8027004c015408d80520eba009c013014a14d42dc80150052147c323808c814b001c20a851f0c8e170c078891d02990236293858715060b6c1274063886e2dda009c02b0342004a00bc66310bd004e32385390a3e01a42dc802900c6001c00a858f0b0e10c4293822d07b9001e0098011011a029408482fd000e005c034805f0e5a22aa052c0a505ea037a052c007011a005c2988013002a014c0528507002201a401981070486017c0b6864b0f7a1a5438e86e70d861ad41f083ed16361adc05a40a5800e014c2ac8013160a0a141598011011a029414d8013000e090c02f81a100d2041c5bb80330f7a1a5408e86cf0d6a1c4c0a180b307ca14a206fc017000e02340098011006602240838654811301a402f8089115502c61ae833b050902960468013002e00541d4860d014a00e400840a584560be42988a610dee1d0c196817501e6141c2a388130a9502360098064810318bc150849d157500e6298822b07d9004e0098038809f151c2068591091d00e60038015087a10c400b804f007201460348a5b0d66292c45589e105ea15641e4401380a2005421e81a1020e001c03484370862005c298873114b61c9c35a8a850025014600b8007002a10f439886548073001c00a843d00d210c400b84b7004308ac1ee401388160acc4c5400780a20eac0aa8051075202340bd83a50026181c00382f505fa04ea003c051002a005c1d583a902f6023418f80f3007200840198a31020e001c386805f0af2022201cc0150071004e02883a9002e0054009803982121c7c003c43d000d004e00a8051074a0eac0bd80f303ca005400b8051074a0eac1d4817b011a004c058808d00a20ea414d85b70072006c0a3835d05da07d4171403980a205ec00a83ab01e60e941d4831f011a00841828307053616dc040863b002e00e407e8937014a06fa01cc0f305a60bb405282e3038a07c40308038816301441d4817b002a0eac079831f011a00841828307053616dc1d280170c520d044c680c306ba079404082d313c6029621d81af1612205a010c3a9053616dc1d2863b002a070458283570036045c08c811b0c2e18a4260843b161208d44a440138a620c7c07982f505fa004c2db829b03822c141ab82250042046408d86170c5202642608507006610342a581e50e9a05b40d7408d80a2005c00a85fb0b561824282808d0b8e0d843aa87610a6218941aa85170d05023600b80150c12141429885ab0bf6171c3aa8a6106aa22ac04640518056090c00b802b00a20294058836b0a0a18242d585fb0b8e1d5453088aa8163005c31d80510bf616ac05280b107060bd400b80510bf616ac282860905760adc08b82b314760a1c2e4875501770cc42b140b18a0a18245788706814b00ac02885ab0c76005405281a1007e0e1438387230e7e189428b851b01720fe2052c01700a2141430485ab0bf6026e54c80938b561894038c51b0ac5014602882fd0056014425b80930b29014601584b700a2026c038802b0c76005c014867d0af21c1c384873f09c602941e380bd09420282052c6e50e1a017c50e80a5054101462db809b005618ec00b84b70cfa15e438486e500a21c3414d82a1160a017c052c033020a1242028c02b0136005c25b863b00e218340528051130a25fa028c02b0c762604431805102910296306863b124a2614491409b802e0acc15d82b701021a5c08b85b70c1a0a141ae82f5050e28c40ba821480e300ac31d8017013616dc05080410a3602c415982bb0102177c34b80fd022e1834143828500e20bd4518817506561bdc37f8aad0e061b6c1fa81a5014a0fa2058c0a1005602c4038802b0c7602ec33e40bd8b6e0a5415f80fc8177026c05080b1022e005c01587090dca2872058c02b008218ec00a81a1094219f43838a850e46050c08386d081430054345409b8b5e0adc015863b05fa) (ReplayFast.packedGroup 6 0x142c276864d022e123c07980ef01ea05d41d381c7050a0d7417a82b1065e0bbc3874093800e0b0451985ab048614cc32684890056181c112805f05f2086c3718afb044d023628f863f150500ae299802a809b01344f7807f800e147c31f80f0809b02c4165808d029a045c4ff82ff01421d54049804d00fe158c21985790a0a16ac03885f900be13fc1d9868914620e7406c8241015902c6046807f012601342b184330a0a16ac0388b310d6627ca049c0930e26028603f808d0a0a16ac05d409381262b1c2798b23059602340a6811713fe01fc28280890a621bec393860707660512049c08d0b5601c403f804d029a15e4049409b946203542f24093800e1934282803307c2090c206805f1662121424786b3086204ba046c07f009a053408b829b152a124c5278007143a0c1c182861d0dc614f436284970a0600cc1f085a5082a193418f81cf0a19021617a835880ff158c0a68085009a017c020807f0c42024c3278053011a13b42858511158e026c12181468137045c0428509029a00cc35a86b30d8a1a9c1f0840d0906123c11282330162034c03a81c702e603da049c0410066100c2198764811b01fc31080850a120534019804d00be193c029853311621224112840d07c21c743578079010f0354518407f822e0214284814d006616ac00385fb05960bfc4ff8ac714761f9c2e584f709da1d6c1fd83e1081a20bc1a7808680ab16dc14d85b0809b150c0038825029a158c02a85b7009a01fc0a086e280ab16ac2b1851b0a86001c412814d022e2bb401982910a121c4c38e83550e6e1abc297805509de0a8c1928a3080ab166431088b1091208940cb840d00aa017403c4081836205ba02bc6210b32143202ac0db1461014e3108197163d013608b8aed0b6e187414d8b0500fe14f405f82aa8027016c009402b85821202014c5910a4e14c445c40138452004a00bc0070aa50056284849a8027090c17c821a800f001c009814c800f00ac121801302aa001c02d80a100860684026863b0a3e18e402a80150a4e086421880b30d621b54014805700262e1c02983c7075205dc0c880d5002e074202ac02900ae004c026863b170e014c1e383a9034218340aa80810322218a029c04d0c76015c2ac80a10086004c14c83c905ea046a026c00700b602840218013009a068405080430026005435a87230da22bdc3848057002604442ac80b7034901363be8154804f10dc0324013804e0054009843c804f0044009c05502be015c014804d0b6e2e9c0098093078e0234013835a8027057c026850f00a60684003805502f20ea402b8015174e024c0098ab3016a1dec0b087788127014c0838007005e05a202ac15f00ae0214026c015009a2094029800700ba1d4c359804302be00540d0824314b6265421885270269013602a8015009a014c0d08093000e1d8c3598a5b08622dda026c4390099024e292803d00d220d202ac053020e0054073876b14d205aa029c14902c6014c2fd85ab00ae045c0af8007005e0054299852700aa0a1c04d8607069e0cfc2848ae70b9610343aa84810ec213b4068809281370154143801502be149c299814902c6014c2fd85ab00ae045c003802f0a12172c3aa875b0ec20fec04983e105661034241848909da02c202ac01502be149c299814900a6058c02b8117000e00bc02a85090136103420b841d07c21c4c530876101260acc07e8a3b09e613b42df85c105ea0c142af805d0982089421d821b0482162204dc01502be0154293853300a6058c02b8117000e120c244822509da017407e8b0505660bd404987690dca086c121882480ab00540af85270292058c02985fb0b56015c303811f00aa0acc284809a823f001c08f81731461047e0a4815f0c56014c31d816300ae045c0a7811f103a0d0c3758b04829f0eac518411f8292057c30c805302c6047c0df414982c6014c00383a90c160a3c0bc8151029e0524488414f80520f1c1e5814e82930ea431d814912250546003817902c6182c1d480530bf618ec046897d12fe05262ff83a90c7618c425284cb037e2072029c16300ae045c0038aed0ab2014c0a882f50a2a05241d4860b02f20cba0a4c16302be015c02984010ab2054407e8509002a149c003802f06760cfc241840d07c21c4c35888250486052205ac1790a1e2bb455980b50ef212940ca416380ae057c2db807f00ae02f42db8117000e00a41d48179078e08a40b1823f053e03f45828151173218ec57e881d108e06542548312827708bc09d416b904a294c34541698086016c0f58a5282bf001c00a805d0a62057c0838825048600fc28c415f800e08b42988015104a090c1f686e70d7203fc0a4c041028f11dc518413b822e05e43ab411989ca151c5028591081a1214247843101f7034c05540e7802a18ec2fd82bb09c6038e250868a81bf13b458240898a0a00bc06f405781ce015c00384d30111015e00a882505fa0054293853301ce038c02b86f10dea29b4392876d0e0a03ec15b8625012615e428b81a101721e5a07dc0150a4e039c28f80fb086e100410c8243034218e407040fb80ae1bcc003805b02761bcc08c800700b6042c09d40e781c6001c044810b056a039c17e82770de21bcc53686e50e0a03ec015805b027700c400640fb802a149c29980070a4210dc07d8585048218e41bf83a900ba)))) (q (q (ReplayFast.packedGroup 6 0x17c36e86950066205401482250a62017c201810b0b5a142403480930d6a1acc5428afb03c21a54525874507d60f5c0a185450b9a2b2c2c8826b09ee2ae411140938a3e01a42fb8087816602ac12080d3019e0272024c6070c1219040fb40298dba012401480810806226c40a8065086201a404385530125021e085805f0a62025407d8086812b142435a86b303c21a543a283d7140d024e30386090c9a1432043c5310806042c2d68509009e1d0c3a38abd026e2bec1f581430b9a09ac0be404f809e152a040c68f006e019458c80190102026404880628103055458c80190b3e1a3c01b806500fa040c031407f80be2c0203ec23101ea024458b402982aa1b745628065086200a203ac2ef062d00a60cd828b021616b4034805f05f609d437886e515ee1d245698a13016600a4036c5331571012603284310dba01a40248815045200c40aa804d941e29042fe404980b60194218806908e61ad416f402b8056001c4ee403d805e016c34a4039825a0fd2015c0010936042438f849b0212000417e8b450de20fec4128a3f0ba1000e01e8043163100060008563000e186c2878001174e0bf401586f102160ad45a2826f0aba128a000c0010e26000c00482fd009a126a001c0010e262ab401586cf000e27740358a53020e126a000c0071466103430d850f0b42089401c8001000600cc01882c1032e0be420183d909b6137411086e30e460fc4218843316e201ac0a64039800e28cc206859900561da436183e10092136c26f8a6b0c7218fc01c8009093604245ab403989422c92015c0070c36143c1fd87250d5600ac0048055093600cc2d08a33174e2b74112840d009218fc0bc806d00d500ae17e80070dca186c28785a10b3214cc56e82250ca218e431f88af074a16bc15b802b0ac614842228a270b1229b4120870506fd00ae37282fd000e186c28785a1044a22bc56e863d0c8618fc2cc8a330a661c941fd806b005619fc0cb849b005e00e2015c493000e186c328826900ea01845008095071600ac2604075874a03aa036c05f00f90136003861b0a1e00240848ae5168a15742d8828704ea137c003855d0c36143c2d882870802002408480330e3200e61ef83e10806103432782a880570454040400b82e601d2004c02b104a053403f8009009a08a40bc808700720be4147800b14620e9c06d818a80170174004ca31029a01fc015804d010e00e417c8007051e158c0ba83a7065e183c049840300da0024005873d0ec9024e21e84490915021e019814c80ff00ac2a1802b00220134015807f04560be405e8563029a10f42078a3102ea125c0488403103e064c0b2893e80ff001c05e804d0a1e186c2cc85a10ca20e6c1e28a30809310341ed83e10806141c16040398a8600ae03f8533005600e416581170b6e0d7414f828700be1e3418482f50a1e02f436c804d029a124c02485270126021c1148179005e1ccc09486a50d521dcc53086c5081a0392024c02b009201fc5d380390596045c2db835d050e1e3417a804d029a28c406c8175086614cc2878391080602843908aad075a135437c872b064e0cac23a82250439024e299831f0582149c30a848f0c6a10ec0778b0e805700e401585a90f1a0bd42d5814d009a0a3c5188175105a182c1d6832e805714240a6804d051e01fc01c82cb15da024c015827d01fa0bd427b84ed0a4e02d42e686070c162caa05ac0330eb61d7c1fd870107c21034247877302f205d40794093812614240a680330ac602c602084330a360562049c039158900ae015814d00660134147807f0a66149c05882b10452024a058c51103da157c2408607081a2b9a049c14d009a00ac0bc8033016217f40ae402b829a013403f80930a4e00ac28880e88127053403f804d047603a203fc07f022e00e4165804d029a024c306822b016a1bdc3aa80bb0f1a0d7409d8a8b05ea0a1c0b88175016e0ca205dc60d0b5216dc2ac828f0a0a17ec2e440b594c201fc01c805f10221e342db8505016a03fa049c07f00720134344864d0126017c1158531017e1e3405d8a61102102fe27984f70b5216dc2ac85870a0a146c5ac838881771bdc03f8039059601340a681170f1a0d7417a82870176181c34383a5077605d419340bb8596045c1ae82870f1a0bd4026814d15160ca40b8817902ea02de1d280f30356079205aca6100720b2c08b805f0a6220444b683550b521e32049c0ff00ff158c03f8039029a28fc3898aad072220b203fc40f0a0e013430685930ac601042018a79038500e60a6804d00fe0a3c01c8179005e1424049840d058e0f82049c007029a00e4017804d02f201fc14783bf0a12024c05885990a66016c07f804116ca123c21880d30e6601d4276850b0a220fcc11285ab0906181c3ac81530d6a0ac459680fd01f203dc0e340b1829a013414781308127016c06b841116aa01da03fc563029a01fc00380a1009101fe0a6804d007205e4017805b000e193403f85330c36143c1388353081a089403e86a90d82049203fc05b029500e6003814d00fe00e40498563014300cc20183910e421c5451f85330b32186c5778270812701fc0a680390ac60e443908715052100e62bc8093000e19340268039090a123c21880f3033e008201cc14d0066024c283804d081a2eb401c4093829a013403f8007058228cc14780930a22) (q (ReplayFast.packedGroup 6 0x12841fe400f808200f400884310d0a00cc00785090ba20abc004400f801200f408380830086128403587290da6003c02c813e801f0024037803d010601ac3908a6d00e6128402187290da62aa435f8033020e01c4299824d0a1e00442b0815b00ee05743c2800f003e012c418851d0ade203c1db81b6810700f42e8407780c22262039c5af147101be004803d002210c402e81350ba1016600482b3057216dc3cc4041904a00f602f8009007a068401f8107001a1b3c01986950d6a05ac2f48a5a807b0024019803d0082041c01f82c30c890106004806f0b56017c020803d007e041c00686c30eb600cc28482c30d2a02c438986b50a4214a41f08463089a02b407e8241026e17ec2e5828f01f6065c1d8805880df002402f8041007a00fc08380330f3a1ef435086f30d9e1ca41c88ba7057216bc51c8277018e065c313818707620212020c0090082016c01e803f001200bc083850901050106004803d01ae00fc0208009082600bc0838abe8083002402d803d008210cc09a4041801200f42908ba7057216bc1fc8ba70862002406b805b005e00fc083841100e61e7400e86a90de6280a01ec009007e00f42d5806f00be1a2c250851b00ee14c4020407780120b040068527091e1b3c06480f280df002402d802f007a16ac01f810700ee146c16181350e2610c403785050a620482037c527090a103403740778012016c01e803f086e01dc004802f020e0e340444077801200bc08385270a1202ac366848480830024284879d0d3900f6004803f020e00f4019868b0942010402f858d0d960324079818707622a340f2404180be0024345851b094201042838033007e041c29882c30456048434a858d0e861ad4371872101f2087c1fa80b9109e029c306811880e305d40914041801200f4019803f020e0b0402f858d0e421b2c02084a10a360fd4064843101e62d0a020c2c10a4e10dc242403d807a141c004805b007e041c109403d8012016c017803f020e02ac352803d026a10c42938533091a1214069840d00ee01e40bc8132807b002401e803f020e016c3de86cf02622e9a01ec0e3001100d60478aa500d50036004803f020e04f2005c009006600fc083853100be0b0c115879d0d7a1b9c1088319024d002609d800d001600f452280610126094422280090a3e2a4c0a68035019d002601e8a45001604ec0308093001a103c28380090b5e09442228431080614c42a8403d808205342bc856300120424006850700be192c29887108017053409d86dd001628c406d8071001216bc017800d0016104c2838860801720940a6857901360024084803d0d5228c4017805b01aa002a04dc22d001901d63cf8692801b0034020c13b0db90036006814c804700c4533400d801216bc09d800d0ac6008c02080611536158406e8075051a17ec3f34075827601841288a9b0ac213540728447088214cc004850f08061e7c03a8197022a1a4450585b30ade140203ac289075a245403a89568083008c2b1800900be15e41c8872100660752011c00d001216bc29382c1091e112402f85790046002408485090c960102011c57900be0b0429380090212283432586f3147100360118563001a17740044023801a00242d78023027600242088a9d0022026c2cc80f68137158c201805d086228c426a858a8047158c0178009021215e416187131065003600485af0a4e158c011802f001204242848041001a2092020c009051a16bc09d86f30eba15343a085cd05f617ec30388b48047149c02e85330276002428780230912103402081b5049a10f405280cc8083158c0048109008201cc354809a80cf019c180411582760454526403b854a00ec106413b829a158c004802b05fa153437881090276010409ec05f0f7904ee004802b05fa1534378856307f60044148843c801b016c00641378a661664172412180be0482075c43101d60552011c1090c0e189c0bc82fb051208a401141358a361d4c3b34131857204fa097c6b50d8a1552094c43116e1049614e80ec81ff1b4c07f40958de629a404a406980d2159204ac0950299013601f804c823f12643a7411b80822e4208bc72f0c410386070802a80b30a3c02c41058be61a3a07fc13d029903f601f8a1281f72c6c34740558c3a015207cc389049903de30e88b481e329bc01540eb807e283a051c0a3002d03a6256802a81cf005c28640e582ce0c3a068c5331041033e00b85c28197209c14c40c383ce229205fc017167502f600b85368177005c2eb40b7802e17da05ac71d0e52100c21986d6802f005c31f40ab80621a3203dc10700f50286036859a813f0eb44cd895704c60f3a04ec02100a1025657981548127093421e84490195021e26a8409099e21f41f5886880f7017c03480330f7a1b0c093806d851a0b343c340298dba013c201805f00d200a40cc819b076207940aa80d301e600bc08e807b0e260224293806c80531b74027840300be01a401486490c0a149c299843508762ae405986b500e61a540cb82c1006627ec04f40298dba013c2a98028809f04140858982805301a4024805f0a1200a4298822d082a01cc3a3854a805301a4201853107de147c024805f0a120c7c01486b50e8e02ac069834b009e10ec1128087131a0274061818d09d613dc27c84fb081a260c48e8037092a287a014c0690092) (ReplayFast.packedGroup 6 0x100c2cf401980120014218819b002a003401f80191632100c04383f0802f002c0aa401580160194005800d00b610c4097801380120034005803a801b002c006801300c900360078001000a002400680070c9a039c557833906920f0c3118613001600fc0328431087610d459681130d6a0c34542810c802700240008005001a001c02981a1001600fc218809c801b0004002800d0016004c07780f5017602f416282d7018614b41064013800a0034005806508760c7c28f8017001200040028015001a002c3478013086200a4284889b00be00fc206842b07b21c4c35880b3016e2ae200bc005092a12643c0817e802b002c24d4013800a0004006800b1632020400c8b82801b0014000800900b6002c40a804f007e11cc03486b501d5002e002800d000e2e04004800b000200140068007005602f402a400d800a002403d801c80170a340064001800a005400380010a0e002c11582f905e2005c20784030a621dbc0094017904a002e004800b002a068401f8001025a0082005c00b0003003c002851f002a001c06885990dd2005c06080c5048e111c220801f01ce2abc308861f0226000401b815509fa0f14175808c800300140078015000e147c3748017088a209406882410002142417c805d0452135c5c7401f800a003c0048015000e147c3748017088a20942018001020e295200bc00f0012001400a80070a3e1ba4218803f0342296c35a86ef01d22e02006c033001a0e6200ac005158a00240858015072a005a00dc51f00350076002851f019d006e00280be802f00145628005002a14cc00b824d02aa0bc455a80d1050613542c88403013d005e004810b002a017c24d812b0de22bdc00b801b086600ea00dc009000a017c29980030a4e181444d8ab90f15005e00780050012042c00a849b0256017c00186f1092214242eb82b3002e0e840944017800a00240858015093604ac031805f0de22bdc01d4015800a2b1414482fb00120014019810b01760acc09383bd04dd003600686c28027003c2a585490c0e2baa007c017000b00240078013000a010c250851b00721c841b78034800b174400480150576004c007803f0342090c00f815500be036405486b50d8a2a1409c80050b4900562e88013001e005401b801f0036008c347865302aa17042df849902ae01940488369087e110c00c801d02fd008e0078035003e019400480130c1e017c28285ab0862103c55b87430e8e1ac457d80fd015e173200dc00f00ca006c00a801f001e1a3c009803706d2006402380910132010400ec07d0205006e00482b9021600d440d8012802b003c0328437006a004c282841301ae08b402d802280270024007801b0576004c02184a10a3600e407f87288027002400d80070b3214cc0078521002a004c3f4844505fa16142c48639048203840cc819d0e71004e004801b03420054121803f001e004c27080010b56001c03284310dda29641d186b314961cd417a82f9079213b445840158ba2004c270801b000216ac00780650012090c01f8007086210dc376820101ae0444359807f1496089411487350a9e22c417a80de8027002400780130036001c00085ab057601942e88431087e110c01f824303421bb452c83a30d6a1acc57b8afb14961c2400a88b109da047a00ac0090342090c00082f9115e0df418d831d044d004e00f85d10012017400d80010b560aec003800f0486068406b89950d6a1acc57b86ef14961a9c3848a270026153c00a8621006210445388079020a089410b85ee8037002400d801d006a00940358b5f087a093409b851d0a4613d434485990e4229b438a800f0a122e3c0308393155e178c1dc83b5008a203c10680ed0bb60492012c01d003609343f5401d8036003c01a85fb104a1744201815509aa267200dc00900361a242cc802700be003c0328431003a04440aa80fd0d6a1c8c1c887eb048a09240ab8b29155e0a4c593838f14750076004800f00ca10c400d80350b560074013805f02160ae402080fd0d6a1bbc095802504ee1a3c0cb8621050e136200dc009004e017c01f800f00ca10c401e8027006a17ec00d804109aa271a00dc00f00ca110c21f8521004e007401a84310bf614cc02f83690036011c025802d0082036426a8009033624bc44087ff01460e5c3648586805b00242fd800f0566209c2f0830b0c16013407e84d5075a1ac4016404d8f760c240d3404b8012003c0328431007e042c15c8a170083003c0aa403d8942146c01c87290d7600ee07e8154806b003c24d401d804e00f400e851b0a12113a00ec009001e0194218802701ae017c01f8411006200d43f58241015a0074359810b0d4e01e41128229116213b432940358012003c0328443004e104401e843101ae0104413803506be194c15e82c909da055c01d81550202066c26a87e50f6e16d425581bc8077165c2ce803a808300242fd8509006210442d580d700be08a4305804d00f21aa457d80af0b9100f6004800f00ca10c401380d700be00fc3408411006200d43f78ba70452297c05a4035801200c402f803f021616bc2b34027804e00240078065086e128428d84310a4e0b0402f81550336046c069848e804f0024007803f003e128428d80390e521aec0758064803f009c007c009007a041c00780350ba1003e004803d0d0a010400785d10086))) (q (ReplayFast.packedGroup 4 0xf0c3788aaf07f617c432640138002003c00380568017001400582f080070024002800280230024006801d0216112a003c007001b006400a8013001a1354005800f00020ecc0088441088e007c00b85cf0c261eea006c001000a002c0088441002a003420782f108060084024899f11d2261a010c49b003f0004004800500160bc4027801d00da022c412401980120014000800b00ba0bc4001800d009e02ac3898717104900560058824801b000400580050c92005400b800d00c21e0c1c58b9b088e1eea006c00900160014000805d002a00641788003009e02ac2848713171e003200cc001000a0a9a00bc00b0002043c0c081b300cd0056000800900160014006851f049a04dc00a801309aa039429982f1009e100c0508074802b00140058009001a0bc4017805d023a1c4c005800510660bc2009c00b00020ec40d68561124d0036002800b087a2e6a005c00b025a00240008005002600340d0800b00a1004e0078001001a001c02b400d801e0004006805f002a0ecc1c98aaf0b9e14c42c8801700261acc3a2840f022d005e005812c802b002c096800d002e135400a800b1112017c0098a9f08f10056005806500020014006801709aa11f400a819700161a3c444805f006e10c400986b50d621c8c39580190f06025c206810308ea) (q (ReplayFast.packedGroup 1 0x142ac4001801200340008003000e042c04a80108003001c004800101960032003c005000e2e0400680090016003c0038001003a004c15a80f1047a) (ReplayFast.packedGroup 0 0x2001400d40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok530017 : (runProg 6 (evenMask 217) (s530017,get4 s530017 0) p530017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  intro h21 h34 h44 h55 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u98 := (R u34 Z1712 34)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u108 := (R Z5885 u44 44)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have good : Claims4 f s530017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4896 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z1013 84),(R Z1817 u107 107),(R u109 Z3141 109)⟩,⟨⟨Z275,(R (R Z5304 u112 112) u124 124),Z275,Z275⟩,Z1285,Z2060,Z3299⟩,⟨⟨Z403,(R (R Z5500 u112 112) u124 124),Z403,Z403⟩,Z1476,(R u113 Z2521 113),Z3604⟩,⟨⟨Z703,Z5752,Z703,Z703⟩,Z1576,(R u119 Z2832 119),Z4270⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5149 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u21 (R Z1048 u17 17) 21),Z1966,Z3199⟩,⟨⟨Z299,Z5359,Z299,Z299⟩,Z1324,Z2209,Z3327⟩,⟨⟨(R Z480 u12 12),(R Z5603 u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,Z1517,(R u119 (R u113 Z2613 113) 119),Z3644⟩,⟨⟨Z741,(R (R Z5782 u100 100) u112 112),Z741,Z741⟩,Z1604,(R u119 Z2874 119),(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5211,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u119 Z2019 119),Z3244⟩,⟨⟨Z342,Z5382,Z342,Z342⟩,Z1371,(R u109 Z2328 109),Z3415⟩,⟨⟨(R Z537 u12 12),(R (R Z5667 u100 100) u112 112),(R Z537 u12 12),(R Z537 u12 12)⟩,Z1535,Z2749,Z3774⟩,⟨⟨Z774,(R Z5832 u124 124),Z774,Z774⟩,Z1646,(R u113 Z2939 113),(R Z4794 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5265 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u84 Z1225 84),Z2042,Z3271⟩,⟨⟨Z382,Z5460,Z382,Z382⟩,Z1390,(R u49 Z2495 49),Z3519⟩,⟨⟨(R u109 Z648 109),Z5721,(R u109 Z648 109),(R u109 Z648 109)⟩,Z1554,Z2783,Z3850⟩,⟨⟨(R u76 Z814 76),Z5877,(R u76 Z814 76),(R u76 Z814 76)⟩,(R (R u34 (R Z1737 u33 33) 34) u42 42),Z3018,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z1019 84),(R u109 Z1912 109),Z3169⟩,⟨⟨Z286,(R Z5311 u124 124),Z286,Z286⟩,Z1294,(R Z2079 u100 100),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u1 Z414 1),Z5505,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1485,(R u49 (R u34 Z2530 34) 49),Z3610⟩,⟨⟨Z714,(R Z5757 u100 100),Z714,Z714⟩,Z1581,(R u119 Z2836 119),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5157,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1084 21),(R Z1973 u98 98),Z3203⟩,⟨⟨Z321,Z5365,Z321,Z321⟩,Z1335,(R u109 Z2316 109),Z3375⟩,⟨⟨(R Z484 u42 42),(R Z5620 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1522,(R u20 Z2647 20),Z3651⟩,⟨⟨Z755,(R Z5791 u112 112),Z755,Z755⟩,Z1610,Z2893,Z4634⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5217 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u119 Z1173 119),Z2025,Z3250⟩,⟨⟨Z348,(R (R Z5409 u112 112) u124 124),Z348,Z348⟩,Z1378,(R u109 Z2364 109),Z3422⟩,⟨⟨(R u76 Z544 76),(R Z5697 u107 107),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1539,Z2757,Z3814⟩,⟨⟨Z781,(R (R Z5863 u112 112) u124 124),Z781,Z781⟩,Z1655,Z2968,Z4801⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5272 u100 100) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2046,Z3275⟩,⟨⟨Z388,(R Z5464 u100 100),Z388,Z388⟩,(R u84 Z1422 84),(R u113 Z2506 113),Z3525⟩,⟨⟨(R u109 Z659 109),Z5730,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1561,(R u119 Z2816 119),Z3855⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5883,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1772,Z3023,(R (R Z4862 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5078 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u21 Z1026 21),(R u34 Z1937 34),Z3186⟩,⟨⟨Z291,Z5319,Z291,Z291⟩,Z1315,(R u109 (R u106 Z2115 106) 109),Z3319⟩,⟨⟨(R u65 Z440 65),Z5540,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1496,(R u113 Z2555 113),Z3620⟩,⟨⟨Z719,(R (R Z5763 u100 100) u112 112),Z719,Z719⟩,Z1587,Z2840,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z5169 u124 124),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,Z1116,Z1977,Z3207⟩,⟨⟨Z325,(R Z5370 u124 124),Z325,Z325⟩,Z1340,(R u109 Z2320 109),Z3382⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z5646 u112 112),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1526,(R u49 (R u21 Z2688 21) 49),Z3692⟩,⟨⟨Z761,(R Z5811 u124 124),Z761,Z761⟩,Z1635,(R u113 Z2921 113),Z4718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5221,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z1201 20),Z2033,(R u119 Z3257 119)⟩,⟨⟨Z352,Z5414,Z352,Z352⟩,Z1382,(R u109 Z2424 109),Z3428⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z5704,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,Z1546,Z2771,Z3829⟩,⟨⟨Z801,(R (R Z5867 u112 112) u124 124),Z801,Z801⟩,(R u113 (R u65 Z1701 65) 113),(R u106 Z2989 106),Z4812⟩⟩,⟨⟨⟨Z262,(R Z5280 u112 112),Z262,Z262⟩,(R Z1257 u17 17),Z2050,Z3280⟩,⟨⟨Z393,(R Z5472 u100 100),Z393,Z393⟩,(R u84 (R u76 Z1434 76) 84),(R u113 Z2511 113),Z3559⟩,⟨⟨Z671,(R (R Z5744 u112 112) u124 124),Z671,Z671⟩,Z1568,(R u119 Z2820 119),Z3866⟩,⟨⟨(R u84 Z967 84),Z5889,(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1788 u33 33),(R (R Z3046 u107 107) u124 124),(R Z4867 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5086,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u21 Z1037 21),Z1954,Z3193⟩,⟨⟨Z295,Z5329,Z295,Z295⟩,Z1320,(R u108 (R u106 Z2175 106) 108),Z3323⟩,⟨⟨(R u65 Z449 65),(R Z5577 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1506,(R u49 Z2578 49),Z3637⟩,⟨⟨Z724,(R Z5767 u100 100),Z724,Z724⟩,Z1597,(R u119 Z2868 119),(R Z4558 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5186 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1120,Z2010,Z3211⟩,⟨⟨Z334,(R Z5374 u100 100),Z334,Z334⟩,Z1357,(R u109 Z2324 109),Z3388⟩,⟨⟨(R Z533 u12 12),(R Z5658 u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1530,(R u119 (R u113 Z2718 113) 119),Z3767⟩,⟨⟨Z769,(R Z5828 u112 112),Z769,Z769⟩,Z1641,(R u113 Z2930 113),Z4784⟩⟩,⟨⟨⟨Z194,(R Z5258 u100 100),Z194,Z194⟩,(R u84 Z1215 84),Z2038,Z3267⟩,⟨⟨Z362,Z5453,Z362,Z362⟩,Z1386,(R Z2461 u44 44),Z3471⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5713 u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,Z1550,Z2777,Z3845⟩,⟨⟨Z806,Z5873,Z806,Z806⟩,(R (R u34 (R Z1733 u33 33) 34) u42 42),Z2999,Z4850⟩⟩,⟨⟨⟨Z270,Z5288,Z270,Z270⟩,Z1262,Z2054,Z3284⟩,⟨⟨Z399,(R Z5483 u112 112),Z399,Z399⟩,(R u21 Z1449 21),(R u113 Z2516 113),Z3599⟩,⟨⟨Z688,Z5748,Z688,Z688⟩,Z1572,(R u119 Z2827 119),Z4148⟩,⟨(R u84 Z1008 84),(R (R Z1812 u100 100) u107 107),(R Z3051 u107 107),Z4879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4897 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u84 Z1016 84),(R u34 Z1819 34),(R u109 Z3147 109)⟩,⟨⟨Z277,(R Z5306 u112 112),Z277,Z277⟩,Z1286,Z2066,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z404,(R Z5501 u112 112),Z404,Z404⟩,Z1477,Z2522,Z3606⟩,⟨⟨Z705,(R Z5753 u100 100),Z705,Z705⟩,Z1577,(R u119 Z2833 119),Z4272⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5152 u100 100) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u21 (R Z1049 u17 17) 21),Z1970,Z3200⟩,⟨⟨Z300,Z5361,Z300,Z300⟩,Z1327,(R u45 Z2297 45),Z3328⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5606,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1518,(R u119 (R u113 Z2614 113) 119),Z3645⟩,⟨⟨Z751,(R (R Z5783 u100 100) u124 124),Z751,Z751⟩,Z1605,(R u119 Z2876 119),(R (R Z4580 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5212 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u119 Z2020 119),(R u119 Z3245 119)⟩,⟨⟨Z343,(R Z5385 u112 112),Z343,Z343⟩,Z1373,(R u109 (R u106 Z2360 106) 109),Z3417⟩,⟨⟨Z538,(R Z5668 u100 100),Z538,Z538⟩,Z1536,Z2754,Z3810⟩,⟨⟨Z775,Z5834,Z775,Z775⟩,Z1648,Z2946,Z4795⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5266,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u84 Z1226 84),Z2043,Z3272⟩,⟨⟨Z383,(R Z5461 u124 124),Z383,Z383⟩,Z1392,(R u49 Z2496 49),Z3521⟩,⟨⟨(R u109 Z651 109),(R Z5727 u112 112),(R u109 Z651 109),(R u109 Z651 109)⟩,Z1555,Z2784,Z3852⟩,⟨⟨Z817,Z5879,Z817,Z817⟩,Z1765,Z3020,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5062,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u84 Z1020 84),Z1920,Z3171⟩,⟨⟨Z287,Z5315,Z287,Z287⟩,Z1295,(R Z2080 u112 112),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u1 Z420 1),(R Z5506 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1486,(R u113 Z2549 113),Z3612⟩,⟨⟨Z715,(R (R Z5758 u100 100) u124 124),Z715,Z715⟩,Z1582,(R u119 Z2837 119),(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5160 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u21 Z1085 21),Z1974,Z3204⟩,⟨⟨Z322,(R Z5367 u107 107),Z322,Z322⟩,Z1336,(R u109 Z2317 109),Z3376⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z5627 u112 112),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,Z1523,(R u84 Z2667 84),Z3689⟩,⟨⟨Z756,Z5792,Z756,Z756⟩,Z1616,(R u49 Z2895 49),Z4636⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5218,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 Z1174 119),Z2030,(R u119 Z3252 119)⟩,⟨⟨Z349,(R Z5410 u112 112),Z349,Z349⟩,Z1379,(R u109 Z2365 109),Z3424⟩,⟨⟨(R Z564 u107 107),(R Z5698 u112 112),(R Z564 u107 107),(R Z564 u107 107)⟩,Z1540,Z2759,Z3816⟩,⟨⟨Z793,(R Z5864 u112 112),Z793,Z793⟩,Z1656,(R Z2970 u42 42),Z4802⟩⟩,⟨⟨⟨Z247,(R Z5273 u100 100),Z247,Z247⟩,Z1236,Z2047,Z3276⟩,⟨⟨Z389,(R Z5465 u100 100),Z389,Z389⟩,(R u84 Z1425 84),(R u113 Z2507 113),Z3553⟩,⟨⟨(R u109 Z660 109),Z5731,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1565,(R u119 Z2817 119),Z3856⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5884,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1773,Z3024,(R (R Z4863 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1027 21),Z1940,Z3188⟩,⟨⟨Z292,(R Z5322 u112 112),Z292,Z292⟩,Z1317,(R u108 (R u106 Z2165 106) 108),Z3320⟩,⟨⟨(R u65 Z441 65),Z5541,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1497 u85 85),(R u113 Z2557 113),Z3632⟩,⟨⟨Z720,(R Z5764 u100 100),Z720,Z720⟩,Z1591,Z2854,Z4550⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5170,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,Z1117,Z1984,Z3208⟩,⟨⟨Z326,Z5371,Z326,Z326⟩,Z1341,(R u109 Z2321 109),Z3384⟩,⟨⟨Z512,Z5649,Z512,Z512⟩,Z1527,(R u119 (R u113 Z2708 113) 119),Z3756⟩,⟨⟨Z764,(R Z5815 u124 124),Z764,Z764⟩,Z1636,(R u113 Z2924 113),Z4720⟩⟩,⟨⟨⟨Z139,Z5236,Z139,Z139⟩,(R u84 Z1209 84),Z2034,Z3260⟩,⟨⟨Z353,Z5442,Z353,Z353⟩,Z1383,(R (R Z2433 u107 107) u112 112),Z3430⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5708 u100 100),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z1547,Z2772,Z3830⟩,⟨⟨(R Z802 u12 12),(R Z5868 u112 112),(R Z802 u12 12),(R Z802 u12 12)⟩,(R u113 (R u65 Z1704 65) 113),(R u106 Z2991 106),(R Z4839 u100 100)⟩⟩,⟨⟨⟨Z263,Z5281,Z263,Z263⟩,(R Z1259 u17 17),Z2051,Z3281⟩,⟨⟨Z394,(R Z5476 u112 112),Z394,Z394⟩,(R u84 (R u76 Z1437 76) 84),(R u113 Z2512 113),Z3560⟩,⟨⟨Z682,(R Z5745 u112 112),Z682,Z682⟩,Z1569,(R u119 Z2821 119),Z3868⟩,⟨⟨(R u84 Z968 84),Z5890,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1789 u33 33),(R (R Z3048 u107 107) u124 124),(R Z4871 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5138 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1044 u17 17) 21),Z1960,Z3195⟩,⟨⟨Z296,Z5341,Z296,Z296⟩,Z1321,(R u108 (R u106 Z2178 106) 108),Z3324⟩,⟨⟨(R u65 Z452 65),(R (R Z5578 u112 112) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1511,(R u49 Z2589 49),Z3639⟩,⟨⟨Z729,(R (R Z5779 u100 100) u112 112),Z729,Z729⟩,Z1598,(R u119 Z2869 119),(R Z4560 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5189,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,(R u119 Z2011 119),Z3218⟩,⟨⟨Z335,(R (R Z5377 u100 100) u112 112),Z335,Z335⟩,Z1360,(R u109 Z2325 109),Z3390⟩,⟨⟨(R Z534 u12 12),Z5659,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1531,(R u119 (R u113 Z2719 113) 119),Z3769⟩,⟨⟨Z771,(R (R Z5829 u112 112) u124 124),Z771,Z771⟩,Z1642,(R u113 Z2933 113),Z4788⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5260,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u84 Z1219 84),Z2039,Z3268⟩,⟨⟨Z368,Z5455,Z368,Z368⟩,Z1387,(R u49 Z2490 49),Z3473⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z5715 u100 100),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,Z1551,Z2780,Z3847⟩,⟨⟨(R u76 Z808 76),Z5874,(R u76 Z808 76),(R u76 Z808 76)⟩,(R (R u34 (R Z1734 u33 33) 34) u42 42),Z3002,Z4851⟩⟩,⟨⟨⟨Z271,Z5290,Z271,Z271⟩,Z1265,Z2055,Z3287⟩,⟨⟨Z400,Z5484,Z400,Z400⟩,(R u21 Z1452 21),(R u113 Z2517 113),Z3601⟩,⟨⟨Z699,Z5749,Z699,Z699⟩,Z1573,(R u119 Z2828 119),Z4212⟩,⟨(R u84 Z1009 84),(R (R Z1813 u100 100) u107 107),Z3053,Z4881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4898 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1017 84),(R u109 Z1899 109),Z3153⟩,⟨⟨Z284,(R Z5307 u124 124),Z284,Z284⟩,Z1287,(R (R Z2077 u100 100) u112 112),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z406,(R Z5502 u112 112),Z406,Z406⟩,Z1479,(R u49 Z2527 49),Z3608⟩,⟨⟨Z709,(R (R Z5755 u100 100) u107 107),Z709,Z709⟩,Z1578,(R u119 Z2834 119),(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5153 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,(R Z1971 u98 98),Z3201⟩,⟨⟨Z310,(R Z5363 u100 100),Z310,Z310⟩,Z1331,(R u109 Z2313 109),Z3372⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z5607,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,Z1519,(R u113 Z2615 113),Z3647⟩,⟨⟨Z752,(R Z5784 u100 100),Z752,Z752⟩,Z1606,Z2880,(R Z4630 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5214,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u119 Z1164 119),(R u119 Z2022 119),(R u119 Z3246 119)⟩,⟨⟨Z345,Z5395,Z345,Z345⟩,Z1374,(R u109 (R u106 Z2361 106) 109),Z3418⟩,⟨⟨(R u76 Z539 76),(R Z5682 u112 112),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1537,Z2755,Z3811⟩,⟨⟨Z776,(R Z5836 u124 124),Z776,Z776⟩,Z1653,Z2959,(R Z4796 u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5267,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u84 Z1227 84),Z2044,Z3273⟩,⟨⟨Z386,Z5462,Z386,Z386⟩,Z1393,(R u49 Z2499 49),Z3522⟩,⟨⟨(R u109 Z654 109),Z5728,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1559,Z2785,Z3853⟩,⟨⟨(R Z827 u112 112),Z5880,(R Z827 u112 112),(R Z827 u112 112)⟩,Z1770,Z3021,(R Z4859 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5073,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R u84 Z1022 84),Z1924,Z3173⟩,⟨⟨Z288,Z5316,Z288,Z288⟩,Z1298,(R (R Z2081 u100 100) u112 112),Z3317⟩,⟨⟨(R u65 Z434 65),(R Z5507 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1494 u85 85),(R u113 Z2550 113),Z3613⟩,⟨⟨Z717,(R Z5759 u100 100),Z717,Z717⟩,Z1583,(R u119 Z2838 119),(R Z4516 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5162 u124 124),Z35,Z35⟩,(R u21 Z1086 21),(R Z1975 u98 98),Z3205⟩,⟨⟨Z323,(R Z5368 u112 112),Z323,Z323⟩,Z1337,(R u109 Z2318 109),Z3378⟩,⟨⟨(R u76 Z486 76),(R Z5643 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1524,(R (R Z2675 u100 100) u124 124),Z3690⟩,⟨⟨Z758,(R Z5807 u112 112),Z758,Z758⟩,Z1622,(R u49 Z2902 49),(R Z4706 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5219 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1175 119),Z2031,(R u119 Z3254 119)⟩,⟨⟨Z350,(R Z5411 u112 112),Z350,Z350⟩,Z1380,(R u109 Z2422 109),Z3425⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5699 u112 112) u124 124),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1542,Z2760,Z3817⟩,⟨⟨(R Z798 u12 12),(R Z5865 u112 112),(R Z798 u12 12),(R Z798 u12 12)⟩,Z1657,(R Z2971 u42 42),(R Z4808 u112 112)⟩⟩,⟨⟨⟨Z256,(R Z5275 u100 100),Z256,Z256⟩,Z1242,Z2048,Z3278⟩,⟨⟨Z390,(R (R Z5468 u100 100) u112 112),Z390,Z390⟩,(R u84 (R u76 Z1428 76) 84),(R u113 Z2508 113),Z3555⟩,⟨⟨(R u109 Z663 109),(R Z5742 u107 107),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1566,(R u119 Z2818 119),Z3857⟩,⟨⟨(R u84 Z920 84),Z5886,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1774,Z3025,(R Z4864 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5083 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1031 21),(R u34 Z1943 34),Z3189⟩,⟨⟨Z293,Z5323,Z293,Z293⟩,Z1318,(R u108 (R u106 Z2166 106) 108),Z3321⟩,⟨⟨(R u65 Z443 65),(R (R Z5546 u100 100) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1499 u85 85),(R Z2574 u98 98),Z3633⟩,⟨⟨Z722,(R (R Z5765 u100 100) u124 124),Z722,Z722⟩,Z1595,(R Z2865 u55 55),Z4552⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5181 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1118,(R u119 Z2006 119),Z3209⟩,⟨⟨Z330,Z5372,Z330,Z330⟩,Z1353,(R u109 Z2322 109),Z3385⟩,⟨⟨Z525,(R Z5651 u124 124),Z525,Z525⟩,Z1528,(R u113 Z2712 113),Z3761⟩,⟨⟨Z767,(R Z5824 u107 107),Z767,Z767⟩,Z1639,(R u113 Z2927 113),(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5239,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u84 Z1213 84),Z2035,Z3264⟩,⟨⟨Z355,(R Z5449 u112 112),Z355,Z355⟩,Z1384,Z2455,Z3469⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z5709 u100 100),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1548,Z2773,Z3842⟩,⟨⟨(R Z803 u12 12),(R Z5870 u124 124),(R Z803 u12 12),(R Z803 u12 12)⟩,(R u113 (R u65 Z1705 65) 113),(R u106 Z2992 106),(R Z4844 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5286 u107 107),Z268,Z268⟩,(R Z1260 u17 17),Z2052,Z3282⟩,⟨⟨Z395,Z5477,Z395,Z395⟩,Z1447,(R u113 Z2513 113),Z3561⟩,⟨⟨Z683,(R Z5746 u112 112),Z683,Z683⟩,Z1570,(R u119 Z2822 119),Z3887⟩,⟨(R u84 Z970 84),(R Z1791 u33 33),(R (R Z3049 u107 107) u124 124),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5147,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1045 u17 17) 21),Z1964,Z3197⟩,⟨⟨Z297,Z5352,Z297,Z297⟩,Z1322,(R u106 Z2181 106),Z3325⟩,⟨⟨Z455,(R Z5588 u100 100),Z455,Z455⟩,Z1515,(R u119 (R u113 Z2602 113) 119),Z3641⟩,⟨⟨Z730,(R (R (R Z5780 u100 100) u112 112) u124 124),Z730,Z730⟩,Z1601,(R u119 Z2870 119),(R (R Z4568 u100 100) u107 107)⟩⟩,⟨⟨⟨Z88,Z5197,Z88,Z88⟩,Z1122,(R u119 Z2013 119),(R u119 Z3239 119)⟩,⟨⟨Z336,(R Z5378 u100 100),Z336,Z336⟩,Z1368,(R u109 Z2326 109),Z3412⟩,⟨⟨(R Z535 u12 12),Z5661,(R Z535 u12 12),(R Z535 u12 12)⟩,Z1532,Z2734,Z3771⟩,⟨⟨Z772,(R Z5830 u112 112),Z772,Z772⟩,Z1644,(R u113 Z2934 113),(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z5263 u112 112),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u84 Z1220 84),Z2040,Z3269⟩,⟨⟨Z380,Z5456,Z380,Z380⟩,Z1388,(R u49 Z2491 49),Z3475⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z5716 u100 100),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,Z1552,Z2781,Z3848⟩,⟨⟨(R u76 Z809 76),Z5875,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u34 (R Z1735 u33 33) 34),Z3005,(R Z4854 u112 112)⟩⟩,⟨⟨⟨Z272,(R (R Z5298 u107 107) u112 112),Z272,Z272⟩,Z1282,Z2056,Z3289⟩,⟨⟨Z401,Z5487,Z401,Z401⟩,(R u21 Z1458 21),(R u113 Z2518 113),Z3602⟩,⟨⟨Z700,(R Z5750 u124 124),Z700,Z700⟩,Z1574,(R u119 Z2830 119),(R Z4216 u100 100)⟩,⟨(R u84 Z1010 84),(R Z1814 u100 100),(R Z3077 u44 44),(R Z4894 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4899,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u84 Z1018 84),(R u109 Z1905 109),Z3158⟩,⟨⟨Z285,Z5309,Z285,Z285⟩,Z1288,(R (R Z2078 u100 100) u112 112),(R Z3314 u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z5503 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1480,(R u49 (R u34 Z2528 34) 49),Z3609⟩,⟨⟨Z711,(R (R Z5756 u100 100) u112 112),Z711,Z711⟩,Z1579,(R u119 Z2835 119),(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5155 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R Z1972 u98 98),Z3202⟩,⟨⟨Z320,Z5364,Z320,Z320⟩,Z1333,(R u109 Z2315 109),Z3373⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5609 u100 100),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,Z1521,(R u113 Z2617 113),Z3649⟩,⟨⟨Z753,(R Z5785 u100 100),Z753,Z753⟩,Z1609,Z2892,(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5216 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1165 119),(R u119 Z2023 119),(R u119 Z3248 119)⟩,⟨⟨Z347,(R Z5408 u112 112),Z347,Z347⟩,Z1377,(R u109 Z2363 109),Z3420⟩,⟨⟨(R u76 Z543 76),Z5683,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1538,Z2756,Z3813⟩,⟨⟨Z777,(R (R (R Z5854 u107 107) u112 112) u124 124),Z777,Z777⟩,Z1654,(R Z2967 u42 42),Z4797⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5268 u100 100),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1232,Z2045,Z3274⟩,⟨⟨Z387,Z5463,Z387,Z387⟩,(R u20 Z1412 20),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3524⟩,⟨⟨(R u109 Z657 109),(R Z5729 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1560,Z2786,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5881,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1771,Z3022,(R Z4860 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1025 21),(R u34 Z1936 34),Z3176⟩,⟨⟨Z289,Z5318,Z289,Z289⟩,Z1307,(R (R Z2082 u100 100) u112 112),Z3318⟩,⟨⟨(R u65 Z437 65),(R Z5515 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1495 u85 85),(R u113 Z2553 113),Z3619⟩,⟨⟨Z718,(R Z5760 u100 100),Z718,Z718⟩,Z1584,(R u119 Z2839 119),(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5167 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1096,(R Z1976 u98 98),Z3206⟩,⟨⟨Z324,Z5369,Z324,Z324⟩,Z1338,(R u109 Z2319 109),Z3380⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R Z5644 u112 112) u124 124),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1525,Z2681,Z3691⟩,⟨⟨Z759,(R (R Z5808 u112 112) u124 124),Z759,Z759⟩,Z1628,(R u49 Z2908 49),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5220,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u85 85),Z2032,(R u119 Z3255 119)⟩,⟨⟨Z351,Z5413,Z351,Z351⟩,Z1381,(R u109 Z2423 109),Z3427⟩,⟨⟨(R u76 Z597 76),(R Z5701 u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1544,Z2763,Z3823⟩,⟨⟨(R Z800 u12 12),(R (R Z5866 u112 112) u124 124),(R Z800 u12 12),(R Z800 u12 12)⟩,Z1658,(R u106 Z2982 106),(R Z4810 u124 124)⟩⟩,⟨⟨⟨Z261,(R Z5276 u100 100),Z261,Z261⟩,(R Z1256 u17 17),Z2049,Z3279⟩,⟨⟨Z392,(R Z5469 u100 100),Z392,Z392⟩,(R u84 Z1431 84),(R u113 Z2509 113),Z3557⟩,⟨⟨Z665,(R Z5743 u112 112),Z665,Z665⟩,Z1567,(R u119 Z2819 119),Z3864⟩,⟨⟨Z934,Z5888,Z934,Z934⟩,Z1782,Z3038,(R (R Z4865 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5085 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1032 21),Z1953,Z3191⟩,⟨⟨Z294,Z5325,Z294,Z294⟩,Z1319,(R u108 (R u106 Z2174 106) 108),Z3322⟩,⟨⟨(R u65 Z446 65),(R Z5561 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,Z2575,Z3635⟩,⟨⟨Z723,(R Z5766 u100 100),Z723,Z723⟩,Z1596,(R u119 Z2867 119),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5183 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1119,(R u119 Z2009 119),Z3210⟩,⟨⟨Z333,(R Z5373 u100 100),Z333,Z333⟩,Z1354,(R u109 Z2323 109),Z3386⟩,⟨⟨Z531,Z5652,Z531,Z531⟩,Z1529,(R u113 Z2713 113),Z3765⟩,⟨⟨Z768,(R (R Z5825 u107 107) u124 124),Z768,Z768⟩,Z1640,(R u113 Z2928 113),(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5242 u112 112),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u84 Z1214 84),Z2037,Z3266⟩,⟨⟨Z357,Z5450,Z357,Z357⟩,Z1385,(R Z2460 u44 44),Z3470⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5712 u100 100) u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1549,Z2774,Z3843⟩,⟨⟨Z805,Z5871,Z805,Z805⟩,(R u34 Z1725 34),(R Z2994 u124 124),Z4845⟩⟩,⟨⟨⟨Z269,(R Z5287 u112 112),Z269,Z269⟩,(R Z1261 u17 17),Z2053,Z3283⟩,⟨⟨Z397,Z5480,Z397,Z397⟩,Z1448,(R u113 Z2515 113),Z3598⟩,⟨⟨Z685,(R Z5747 u124 124),Z685,Z685⟩,Z1571,(R u119 Z2823 119),Z3888⟩,⟨Z988,Z1810,(R (R Z3050 u107 107) u124 124),(R Z4878 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5148 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1046 u17 17) 21),Z1965,Z3198⟩,⟨⟨Z298,(R Z5358 u112 112),Z298,Z298⟩,Z1323,(R u106 (R Z2187 u98 98) 106),Z3326⟩,⟨⟨Z459,Z5594,Z459,Z459⟩,Z1516,(R u119 (R u113 Z2612 113) 119),Z3642⟩,⟨⟨Z732,(R (R Z5781 u100 100) u112 112),Z732,Z732⟩,Z1603,(R u119 Z2872 119),(R (R Z4570 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5210,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1123 u85 85),(R u119 Z2015 119),(R u119 Z3242 119)⟩,⟨⟨Z340,(R Z5380 u100 100),Z340,Z340⟩,Z1370,(R u109 Z2327 109),Z3413⟩,⟨⟨(R Z536 u12 12),(R Z5663 u100 100),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1533,Z2742,Z3773⟩,⟨⟨Z773,(R Z5831 u112 112),Z773,Z773⟩,Z1645,(R u113 Z2937 113),Z4790⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5264,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u84 Z1221 84),Z2041,Z3270⟩,⟨⟨Z381,(R Z5459 u112 112),Z381,Z381⟩,Z1389,(R u49 Z2492 49),Z3517⟩,⟨⟨(R u76 Z612 76),(R Z5720 u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,Z1553,Z2782,Z3849⟩,⟨⟨Z811,Z5876,Z811,Z811⟩,(R (R u34 (R Z1736 u33 33) 34) u42 42),Z3009,Z4855⟩⟩,⟨⟨⟨Z273,(R Z5303 u112 112),Z273,Z273⟩,Z1283,Z2059,Z3294⟩,⟨⟨Z402,(R Z5499 u112 112),Z402,Z402⟩,Z1474,(R u113 Z2519 113),Z3603⟩,⟨⟨Z702,(R Z5751 u124 124),Z702,Z702⟩,Z1575,(R u119 Z2831 119),Z4224⟩,⟨(R u84 Z1011 84),(R (R Z1815 u100 100) u107 107),(R u109 Z3134 109),(R (R Z4895 u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530017 ok530017)
