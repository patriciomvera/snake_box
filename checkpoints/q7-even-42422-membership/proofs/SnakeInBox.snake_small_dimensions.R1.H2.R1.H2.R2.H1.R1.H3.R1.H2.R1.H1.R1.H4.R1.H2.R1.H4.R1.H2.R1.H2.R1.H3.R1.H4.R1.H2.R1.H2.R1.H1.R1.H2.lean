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
private def s529628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104933028021) (lf 57349) (lf 57349)) (node (lf 34636696838159) (lf 3490127) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810925) (lf 9150404802561591132190) (lf 68723570810925) (lf 68723570810925)) (node (lf 16376283284) (lf 8855446079352376918102) (lf 16376283284) (lf 16376283284))) (node (node (lf 42333143965709) (lf 17114816699) (lf 42333143965709) (lf 42333143965709)) (node (lf 860197) (lf 878297594512916496) (lf 860197) (lf 860197)) (node (lf 140200686117039) (lf 8265060173910305767468) (lf 140200686117039) (lf 140200686117039)) (lf 16980353181)) (node (node (lf 44532435656719) (lf 70926889525313) (lf 44532435656719) (lf 44532435656719)) (node (lf 11879702673) (lf 1144024267454660680) (lf 11879702673) (lf 11879702673)) (node (lf 127008023044231) (lf 9371846808334429126708) (lf 127008023044231) (lf 127008023044231)) (lf 1099008067021611172)) (node (node (lf 10256777044238822162438) (lf 3293461) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65425170161687) (lf 9150512881256066826256) (lf 65425170161687) (lf 65425170161687)) (node (lf 122609439662223) (lf 9371864829330008408128) (lf 122609439662223) (lf 122609439662223)) (lf 16175128751))) (node (node (node (lf 1204363) (lf 113039213253971786519461942) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843072142) (lf 3318163) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021021) (lf 9298077834343338311710) (lf 139100906021021) (lf 139100906021021)) (node (lf 135804653068439) (lf 1228822) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 112710479126669) (lf 141304224719085) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 878304193461829676) (lf 1450121) (lf 1450121)) (node (lf 9371810785588483047582) (lf 7527109347266800336942) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1843297)) (node (node (lf 114909770817677) (lf 141304358969537) (lf 114909770817677) (lf 114909770817677)) (node (lf 11289920815357227335731) (lf 7526983229984559317008) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 114362699792520) (lf 8265042165009354391606) (lf 114362699792520) (lf 114362699792520)) (lf 16175145189)) (node (node (lf 12416458903) (lf 3326241) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322647) (lf 6862963500321660567580) (lf 135802505322647) (lf 135802505322647)) (node (lf 62127843418185) (lf 9372062987713613070400) (lf 62127843418185) (lf 62127843418185)) (lf 1144042963649282222))) (node (node (node (lf 11074183301) (lf 140204310192311) (lf 11074183301) (lf 11074183301)) (node (lf 10805829789) (lf 3342701) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 9372062969021915398174) (lf 1564735) (lf 1564735)) (lf 189124053827656)) (node (node (lf 43433863553039) (lf 2089087) (lf 43433863553039) (lf 43433863553039)) (node (lf 7315267629) (lf 1008905283517022260) (lf 7315267629) (lf 7315267629)) (node (lf 106115557105825) (lf 7896107279136445759534) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214430625952)) (node (node (lf 10403094675) (lf 9482770504547611443392) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 9371729694952907980816) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315496973) (lf 8265006138411358617658) (lf 7315496973) (lf 7315496973)) (lf 68727060930667)) (node (node (lf 12550627467) (lf 3391797) (lf 12550627467) (lf 12550627467)) (node (lf 16711688377) (lf 7600959364060951412764) (lf 16711688377) (lf 16711688377)) (node (lf 123709085573325) (lf 8855401035659521736776) (lf 123709085573325) (lf 123709085573325)) (lf 17248952529))) (node (node (node (lf 13490004101) (lf 136905775554745) (lf 13490004101) (lf 13490004101)) (node (lf 15101075617) (lf 3252619) (lf 15101075617) (lf 15101075617)) (node (lf 34638307647519) (lf 7527136367765052981292) (lf 34638307647519) (lf 34638307647519)) (lf 2056395)) (node (node (lf 113810124955787) (lf 9445881521099733975230) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062952877965025420) (lf 900827140743299136) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 178127595175940) (lf 9371954891426951331886) (lf 178127595175940) (lf 178127595175940)) (lf 1892515)) (node (node (lf 1243022086335799300) (lf 3195149) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 103915996881045) (lf 8855301925681393827856) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523106831) (lf 9150593969139103825978) (lf 44535523106831) (lf 44535523106831)) (lf 132507057627309)) (node (node (lf 103914654638229) (lf 3506497) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 7527046288075924013086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132506252353681) (lf 8855446073854818779212) (lf 132506252353681) (lf 132506252353681)) (lf 16846315699)))) (node (node (node (node (lf 155655) (lf 16980549813) (lf 155655) (lf 155655)) (node (lf 88521357582479) (lf 3244369) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919622172) (lf 7527136360068471586846) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6376054855) (lf 9298276023513268551766) (lf 6376054855) (lf 6376054855))) (node (node (lf 81000834017446539126980612) (lf 68727732084845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 860169) (lf 1080971122617221136) (lf 860169) (lf 860169)) (node (lf 140200551866551) (lf 8855364991469339918380) (lf 140200551866551) (lf 140200551866551)) (lf 8523604047)) (node (node (lf 82209907429036952849055752) (lf 70926620958785) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 1117004868713644108) (lf 16174686381) (lf 16174686381)) (node (lf 8486466154191170060422) (lf 7084387493895012302902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 6912794663)) (node (node (lf 10671546503) (lf 3227927) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 9150593946049359642640) (lf 135802102669491) (lf 135802102669491)) (node (lf 1712209) (lf 9150512907644345892928) (lf 1712209) (lf 1712209)) (lf 17114685647))) (node (node (node (lf 1597587) (lf 140204444672243) (lf 1597587) (lf 1597587)) (node (lf 53328528793629) (lf 3514795) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 8855364983772758523934) (lf 106115557073053) (lf 106115557073053)) (node (lf 1108007568553951382) (lf 1556542) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 112711552835717) (lf 141304224653501) (lf 112711552835717) (lf 112711552835717)) (node (lf 1908873) (lf 837765199141748782) (lf 1908873) (lf 1908873)) (node (lf 70922862583869) (lf 9150422825756193669166) (lf 70922862583869) (lf 70922862583869)) (lf 70925010214945)) (node (node (lf 7674566190327676371080) (lf 141304224751857) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102816619602099) (lf 9297870661063897497616) (lf 102816619602099) (lf 102816619602099)) (node (lf 127557309112456) (lf 9150512902146787754038) (lf 127557309112456) (lf 127557309112456)) (lf 16175145161)) (node (node (lf 87970997764232) (lf 3162411) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653869361651925142) (lf 9150359765465805717532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62127843418129) (lf 8265060189303468556360) (lf 62127843418129) (lf 62127843418129)) (lf 62129722499121))) (node (node (node (lf 4764917767) (lf 9150697582724241866934) (lf 4764917767) (lf 4764917767)) (node (lf 10805829777) (lf 3457393) (lf 10805829777) (lf 10805829777)) (node (lf 35738356211759) (lf 7527055302971760164908) (lf 35738356211759) (lf 35738356211759)) (lf 1827037)) (node (node (lf 81605370723237347941498886) (lf 141304358985975) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7315234829) (lf 918834390481076278) (lf 7315234829) (lf 7315234829)) (node (lf 9445602264933595545760) (lf 9371846805035894243374) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 876647)) (node (node (lf 12013723795) (lf 3195139) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 8264961079325340647440) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510062301325) (lf 7600959380553625829434) (lf 121510062301325) (lf 121510062301325)) (lf 68726792233005)) (node (node (lf 18143888187405) (lf 3195197) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228358203) (lf 9298059818845317169180) (lf 4228358203) (lf 4228358203)) (node (lf 132505178595529) (lf 8855446071655795523656) (lf 132505178595529) (lf 132505178595529)) (lf 9445818463007429755056))) (node (node (node (lf 1138699) (lf 141303956283577) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 3449251) (lf 1466531) (lf 1466531)) (node (lf 96111964126363120197550110) (lf 8855301941074556616748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6510321741)) (node (node (lf 113811198828687) (lf 70927023841377) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155279) (lf 1135014321366990912) (lf 105015240155279) (lf 105015240155279)) (node (lf 56630151028807) (lf 9372062977818008420398) (lf 56630151028807) (lf 56630151028807)) (lf 1990851)) (node (node (lf 10537312389) (lf 3326221) (lf 10537312389) (lf 10537312389)) (node (lf 6936804533563976614036) (lf 7527172381168909221904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322848423588720623630) (lf 7600959383852160712768) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139104127393965)) (node (node (lf 121506572181645) (lf 3227973) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 7084333437505344225310) (lf 1548349) (lf 1548349)) (node (lf 8855446076609906966672) (lf 9372062994310682837068) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13724936103172250681444)))) (node (node (node (node (lf 1138821) (lf 66528440377431) (lf 1138821) (lf 1138821)) (node (lf 87421577519247) (lf 3178841) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187757) (lf 9150449838557864919070) (lf 106115557187757) (lf 106115557187757)) (node (lf 5839052823) (lf 9372026976508780085344) (lf 5839052823) (lf 5839052823))) (node (node (lf 86321394720907) (lf 70926889492541) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515687) (lf 878307491057238046) (lf 1515687) (lf 1515687)) (node (lf 105015642808479) (lf 9298167914032467279916) (lf 105015642808479) (lf 105015642808479)) (lf 17114603743)) (node (node (lf 114908697059469) (lf 116061638510497148659564608) (lf 114908697059469) (lf 114908697059469)) (node (lf 8855301943827497320592) (lf 1144027568137027662) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 598087) (lf 9150422830154240180278) (lf 598087) (lf 598087)) (lf 2023655)) (node (node (lf 14429905047) (lf 3375389) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841255) (lf 9298239956233342550032) (lf 105015642841255) (lf 105015642841255)) (node (lf 44535523155985) (lf 9298122889031309770816) (lf 44535523155985) (lf 44535523155985)) (lf 17114652847))) (node (node (node (lf 1409392645) (lf 140204444672215) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293661) (lf 3260771) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971869) (lf 9150548917749667250206) (lf 139100905971869) (lf 139100905971869)) (node (lf 8120967255) (lf 1998964) (lf 8120967255) (lf 8120967255))) (node (node (lf 7527046280383705464964) (lf 139104664395965) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959791627) (lf 900827139535339566) (lf 3959791627) (lf 3959791627)) (node (lf 96718788228421268288176160) (lf 7600923345159537033262) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345474257)) (node (node (lf 7674638256168252833928) (lf 141303956250849) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8929061901273753084066) (lf 8264916043329066860560) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15772262603) (lf 8855446061760190873654) (lf 15772262603) (lf 15772262603)) (lf 893035)) (node (node (lf 101165808386184) (lf 3309867) (lf 101165808386184) (lf 101165808386184)) (node (lf 12416639157) (lf 7084333436405832597532) (lf 12416639157) (lf 12416639157)) (node (lf 62128917192721) (lf 9371864833728054919240) (lf 62128917192721) (lf 62128917192721)) (lf 13577380161131920359472))) (node (node (node (lf 11208351879) (lf 70926621139061) (lf 11208351879) (lf 11208351879)) (node (lf 123705863954577) (lf 3195253) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956079) (lf 9297942734051098345516) (lf 69823350956079) (lf 69823350956079)) (lf 1810587)) (node (node (lf 96216999387275) (lf 17249067231) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577741) (lf 864793393975787578) (lf 130304007577741) (lf 130304007577741)) (node (lf 1630403) (lf 9371864819434403758126) (lf 1630403) (lf 1630403)) (lf 1892581)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 7600896307069098344464) (lf 103915996995733) (lf 103915996995733)) (node (lf 990906280989769868) (lf 9150485882748046737466) (lf 990906280989769868) (lf 990906280989769868)) (lf 110016824881924623630434348)) (node (node (lf 85835946946058649289785356) (lf 3326269) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105016045559963) (lf 7896134290838605381660) (lf 105016045559963) (lf 105016045559963)) (node (lf 132505178595473) (lf 9150666034429723279432) (lf 132505178595473) (lf 132505178595473)) (lf 7986896947))) (node (node (node (lf 9597722763) (lf 1121531563521933496) (lf 9597722763) (lf 9597722763)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96114251527134608588390430) (lf 7527172396562072010796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101305037)) (node (node (lf 7600842271574581174410) (lf 70927023808577) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819226791) (lf 927851485340483656) (lf 12819226791) (lf 12819226791)) (node (lf 12027736546106405347334) (lf 8855274923874838855732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7852630117)) (node (node (lf 12147990677) (lf 3260687) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 8855337954478412857360) (lf 1499191) (lf 1499191)) (node (lf 14027448519) (lf 9150485886046581620800) (lf 14027448519) (lf 14027448519)) (lf 9298240007368015970476)) (node (node (lf 8117414157133615939732) (lf 3162439) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 7895990176750040891422) (lf 33539064504365) (lf 33539064504365)) (node (lf 1761491) (lf 9150593980134220103758) (lf 1761491) (lf 1761491)) (lf 13724936101522781798452)))) (node (node (node (node (lf 1138823) (lf 66528440148023) (lf 1138823) (lf 1138823)) (node (lf 7010483411371519295630) (lf 3293529) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399665309) (lf 9150485867354883948574) (lf 103916399665309) (lf 103916399665309)) (node (lf 118211661586583) (lf 9372063014101892137072) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 86321394720901) (lf 141304224768237) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515685) (lf 1008895937332641822) (lf 1515685) (lf 1515685)) (node (lf 7084410014100092207262) (lf 8264961095818015064110) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14967038111)) (node (node (lf 114910844559503) (lf 141304359002337) (lf 114910844559503) (lf 114910844559503)) (node (lf 63225610018867) (lf 1135030262339436640) (lf 63225610018867) (lf 63225610018867)) (node (lf 663625) (lf 9150449851752004452406) (lf 663625) (lf 663625)) (lf 15503777959)) (node (node (lf 10805764245) (lf 3178785) (lf 10805764245) (lf 10805764245)) (node (lf 135801968418983) (lf 6420178592157042720796) (lf 135801968418983) (lf 135801968418983)) (node (lf 62128917192783) (lf 9371954901322555981888) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262452797614))) (node (node (node (lf 9463472261) (lf 140204310421719) (lf 9463472261) (lf 9463472261)) (node (lf 10625756967207516225564) (lf 3195245) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697948) (lf 9298167906335885885470) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 189122443133000)) (node (node (lf 1171471) (lf 9445872513900345000124) (lf 1171471) (lf 1171471)) (node (lf 1342130966160048138) (lf 1008901984982138926) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 141300197744825) (lf 9298023799943902789678) (lf 141300197744825) (lf 141300197744825)) (lf 1013431976714698912)) (node (node (lf 3422740499) (lf 9482770506747171700960) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 7084333429808762830864) (lf 1482805) (lf 1482805)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (lf 15906726091)) (node (node (lf 10671579283) (lf 3227955) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 7379562406379015110684) (lf 12953526453) (lf 12953526453)) (node (lf 101553901350691461298487312) (lf 9150512912042392404040) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16175177937))) (node (node (node (lf 13356032135) (lf 8121131113) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 3342709) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216705591) (lf 8855274919476792344620) (lf 69823216705591) (lf 69823216705591)) (lf 1826971)) (node (node (lf 96217938927759) (lf 17114816703) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884109) (lf 1080966176089964602) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167980549) (lf 9371873826633658515502) (lf 5167980549) (lf 5167980549)) (lf 1876131)) (node (node (lf 1243008891726479364) (lf 3326211) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 134702322573461) (lf 7379562399781945344016) (lf 134702322573461) (lf 134702322573461)) (node (lf 1062970472298815628) (lf 8855364999165921312826) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 139104396091621)) (node (node (lf 86322065875085) (lf 3277119) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 9150666010240467468316) (lf 105015911276699) (lf 105015911276699)) (node (lf 132506252353741) (lf 8265069198701746569292) (lf 132506252353741) (lf 132506252353741)) (lf 16443662515))) (node (node (node (lf 13624270987) (lf 17114833147) (lf 13624270987) (lf 13624270987)) (node (lf 12282290311) (lf 3506559) (lf 12282290311) (lf 12282290311)) (node (lf 140200686117051) (lf 8855337969871575646252) (lf 140200686117051) (lf 140200686117051)) (lf 2072797)) (node (node (lf 18143082831885) (lf 70926889590897) (lf 18143082831885) (lf 18143082831885)) (node (lf 7583703087) (lf 1008916278633300040) (lf 7583703087) (lf 7583703087)) (node (lf 127007486189767) (lf 7527172400960118521908) (lf 127007486189767) (lf 127007486189767)) (lf 16443580645)) (node (node (lf 47832446984199) (lf 3178773) (lf 47832446984199) (lf 47832446984199)) (node (lf 65425170161715) (lf 9150503874056812068880) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448463) (lf 8265060184905422045248) (lf 14027448463) (lf 14027448463)) (lf 16175161551)) (node (node (lf 1302559) (lf 3293511) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 9371729702649489375262) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443400341) (lf 9372026966613175435342) (lf 16443400341) (lf 16443400341)) (lf 136905641320629))))) (node (node (node (node (node (lf 90117) (lf 16712114405) (lf 90117) (lf 90117)) (node (lf 86441664234464075638292494) (lf 3539279) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 68723570810909) (lf 7379535385880762466334) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155184259220) (lf 9150593984532266614870) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 42334217707533) (lf 9372081034555501134010) (lf 42334217707533) (lf 42334217707533)) (node (lf 466993) (lf 1008895936393117712) (lf 466993) (lf 466993)) (node (lf 140200686117023) (lf 8855355984270085161004) (lf 140200686117023) (lf 140200686117023)) (lf 6510338135)) (node (node (lf 44533509398543) (lf 70926889394241) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686383) (lf 1144024269602144328) (lf 16174686383) (lf 16174686383)) (node (lf 8486466157489772093634) (lf 8265069185507607035956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1892455)) (node (node (lf 10256777044239291965446) (lf 3326229) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407757334) (lf 9298086833846011674640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13893165199) (lf 7896134310629814681664) (lf 13893165199) (lf 13893165199)) (lf 17114734799))) (node (node (node (lf 1335435) (lf 113038991888536552793096246) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 3375457) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 9371864810638310735902) (lf 106115557138605) (lf 106115557138605)) (node (lf 135804116066455) (lf 1310752) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 112711552868493) (lf 141304224719069) (lf 112711552868493) (lf 112711552868493)) (node (lf 1908913) (lf 864785697394393132) (lf 1908913) (lf 1908913)) (node (lf 9371806279240076607646) (lf 7600896323561772761134) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8657838161)) (node (node (lf 114910844559501) (lf 141304358904033) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289920813158069854226) (lf 8264852992934283558928) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1044949476249747592) (lf 7896125297933001785398) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16712016101)) (node (node (lf 10805747849) (lf 3162407) (lf 10805747849) (lf 10805747849)) (node (lf 135801968320663) (lf 7084324429206577840156) (lf 135801968320663) (lf 135801968320663)) (node (lf 44535388905489) (lf 9372081002112122585152) (lf 44535388905489) (lf 44535388905489)) (lf 1974385))) (node (node (node (lf 1105927) (lf 9372063017957968363734) (lf 1105927) (lf 1105927)) (node (lf 88521357631633) (lf 3285391) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356244535) (lf 9372080983420424912926) (lf 35738356244535) (lf 35738356244535)) (lf 778333)) (node (node (lf 43433863667727) (lf 70927023792191) (lf 43433863667727) (lf 43433863667727)) (node (lf 7315234853) (lf 837769597188259894) (lf 7315234853) (lf 7315234853)) (node (lf 141300197728417) (lf 8265042160611307880494) (lf 141300197728417) (lf 141300197728417)) (lf 843877)) (node (node (lf 12013707411) (lf 9482761497348356702400) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 7379508356586416799760) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082829) (lf 8855301948771138011194) (lf 114912724082829) (lf 114912724082829)) (lf 68727060930637)) (node (node (lf 6862900449933387776138) (lf 3473717) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2039993) (lf 7896107269240841109532) (lf 2039993) (lf 2039993)) (node (lf 132505178595533) (lf 9150548940839411433544) (lf 132505178595533) (lf 132505178595533)) (lf 17248952497))) (node (node (node (lf 1187977) (lf 141303956300009) (lf 1187977) (lf 1187977)) (node (lf 8265006124671624773776) (lf 3277175) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823216672815) (lf 7600923344060025405484) (lf 69823216672815) (lf 69823216672815)) (lf 1663131)) (node (node (lf 113811198697611) (lf 2105473) (lf 113811198697611) (lf 113811198697611)) (node (lf 1062952877763625100) (lf 963877535526600768) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 178127595208708) (lf 9150666020136072118318) (lf 178127595208708) (lf 178127595208708)) (lf 1990891)) (node (node (lf 10537312403) (lf 3244301) (lf 10537312403) (lf 10537312403)) (node (lf 134702859460773) (lf 9150449830861283524624) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232104501263) (lf 9371954898024021098554) (lf 52232104501263) (lf 52232104501263)) (lf 139104127590605)) (node (node (lf 103914654638221) (lf 3547567) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004373065261210) (lf 8855211861385427648542) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8855446076609906966728) (lf 9150593979034708475980) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16309182643)))) (node (node (node (node (lf 155659) (lf 16443547829) (lf 155659) (lf 155659)) (node (lf 105014166282391) (lf 3260753) (lf 105014166282391) (lf 105014166282391)) (node (lf 95509714816837451367415836) (lf 7600923336363444011038) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986733143) (lf 9372062999808240975958) (lf 7986733143) (lf 7986733143))) (node (node (lf 81000834017453136398098442) (lf 70926889558125) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 89464347826477860477239304) (lf 878307490923020316) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 105015911243935) (lf 9298086849239174463532) (lf 105015911243935) (lf 105015911243935)) (lf 6375989279)) (node (node (lf 79724190736521) (lf 70926084087873) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460881) (lf 1144026466477916236) (lf 12953460881) (lf 12953460881)) (node (lf 8486466157489704943750) (lf 7379535399074901999670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1908967)) (node (node (lf 12282224791) (lf 3277079) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 9298167898639304491024) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535523156041) (lf 9298086860234290741312) (lf 44535523156041) (lf 44535523156041)) (lf 17114685615))) (node (node (node (lf 7158066364012550996100) (lf 136905775538391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53328528793617) (lf 3162467) (lf 53328528793617) (lf 53328528793617)) (node (lf 139101174472877) (lf 9150512888952648220702) (lf 139101174472877) (lf 139101174472877)) (node (lf 1108003719927611542) (lf 1622086) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 112711552966797) (lf 141304224522429) (lf 112711552966797) (lf 112711552966797)) (node (lf 8560118009300832780424) (lf 864786796906020910) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 70922862583841) (lf 9297996778346138517550) (lf 70922862583841) (lf 70922862583841)) (lf 106390194929471084095471648)) (node (node (lf 7674638247921714299016) (lf 141304224751841) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133602945179827) (lf 6420241635954756255760) (lf 133602945179827) (lf 133602945179827)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (lf 16712016073)) (node (node (lf 101165808402580) (lf 3195179) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076626847213796245654) (lf 9297933718055750565916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192777) (lf 8855355999663247949896) (lf 62128917192777) (lf 62128917192777)) (lf 13577380161132188991568))) (node (node (node (lf 9597689991) (lf 9372063017957162926262) (lf 9597689991) (lf 9597689991)) (node (lf 12953329823) (lf 3482023) (lf 12953329823) (lf 12953329823)) (node (lf 35738356211743) (lf 7600842279266732589100) (lf 35738356211743) (lf 35738356211743)) (lf 1810643)) (node (node (lf 81605370723245044590043146) (lf 17249067259) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 59927477723149) (lf 963870386754863158) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602264933595480224) (lf 8265060175009817395246) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 942183)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 9150404794865009737744) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306155323533) (lf 7896107285733515526202) (lf 130306155323533) (lf 130306155323533)) (lf 110016824881924623630630988)) (node (node (lf 33537319477269) (lf 3244349) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124083) (lf 8265060165114212745244) (lf 4094124083) (lf 4094124083)) (node (lf 114912858284177) (lf 9150593976835685220424) (lf 114912858284177) (lf 114912858284177)) (lf 1990771))) (node (node (node (lf 1006739467) (lf 1153058410315284712) (lf 1006739467) (lf 1006739467)) (node (lf 12148121765) (lf 3187075) (lf 12148121765) (lf 12148121765)) (node (lf 96114251527134608856891438) (lf 9150449846254446313516) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 8389402717)) (node (node (lf 6420178585566483398790) (lf 70927023841345) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819243183) (lf 1144021520621748288) (lf 12819243183) (lf 12819243183)) (node (lf 56630687948871) (lf 7084387492795500675124) (lf 56630687948871) (lf 56630687948871)) (lf 1990819)) (node (node (lf 1286293) (lf 3162383) (lf 1286293) (lf 1286293)) (node (lf 9002857885867424759972) (lf 7600959357463881646096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322848423038629232654) (lf 7896107289032050409536) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9298240007368016167116)) (node (node (lf 121508719730837) (lf 3260741) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 7379481342685233922078) (lf 35738222026805) (lf 35738222026805)) (node (lf 8855446076609906933904) (lf 8265105228598277226574) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 112434676557187077582389300)))) (node (node (node (node (lf 1204357) (lf 69827109511271) (lf 1204357) (lf 1204357)) (node (lf 105014032031895) (lf 3211609) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115557187741) (lf 9298023791147809767454) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986667543) (lf 9298276029010826690656) (lf 7986667543) (lf 7986667543))) (node (node (lf 95117487743115) (lf 68727329366109) (lf 95117487743115) (lf 95117487743115)) (node (lf 1368201) (lf 900809546275553310) (lf 1368201) (lf 1368201)) (node (lf 140200551833775) (lf 9298239971626505338924) (lf 140200551833775) (lf 140200551833775)) (lf 15101321375)) (node (node (lf 88520417992841) (lf 116061638510497148122693696) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466419) (lf 1008923975214694486) (lf 1466419) (lf 1466419)) (node (lf 5436416071) (lf 9371783759039157452854) (lf 5436416071) (lf 5436416071)) (lf 1892551)) (node (node (lf 118209782210711) (lf 3391773) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 9372026932528314974224) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750412361) (lf 8855446067257749012544) (lf 53331750412361) (lf 53331750412361)) (lf 15503843503))) (node (node (node (lf 106501) (lf 140204444672183) (lf 106501) (lf 106501)) (node (lf 53330676293649) (lf 3309923) (lf 53330676293649) (lf 53330676293649)) (node (lf 139100905906333) (lf 9371909846634584522782) (lf 139100905906333) (lf 139100905906333)) (node (lf 8120885321) (lf 2015350) (lf 8120885321) (lf 8120885321))) (node (node (lf 7527046286980976582794) (lf 139104127525053) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959808011) (lf 918829992434565166) (lf 3959808011) (lf 3959808011)) (node (lf 106115691421881) (lf 8265006131814288850990) (lf 106115691421881) (lf 106115691421881)) (lf 123709890896033)) (node (node (lf 1204243) (lf 141303956250817) (lf 1204243) (lf 1204243)) (node (lf 8929043885775664726162) (lf 8855211853688846254096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15772278987) (lf 9150593966940080570422) (lf 15772278987) (lf 15772278987)) (lf 876619)) (node (node (lf 2080612379) (lf 3326251) (lf 2080612379) (lf 2080612379)) (node (lf 12953526455) (lf 9371729701549977747484) (lf 12953526455) (lf 12953526455)) (node (lf 101553901350691461298487368) (lf 7896134315027861192776) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 111225898279994892218925104))) (node (node (node (lf 13355835527) (lf 8121147509) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454623) (lf 3228021) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 7084360466799689891884) (lf 69823350956063) (lf 69823350956063)) (lf 1827027)) (node (node (lf 113809185431691) (lf 17249067199) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915460010125) (lf 900822190994817082) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663171) (lf 8265069182209072152622) (lf 1663171) (lf 1663171)) (lf 1925349)) (node (node (lf 29139004465171) (lf 3285391) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460787) (lf 8264979093723850162192) (lf 134702859460787) (lf 134702859460787)) (node (lf 1062963875027697804) (lf 9298059835337991585850) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 110016824868412175078228012)) (node (node (lf 85837127663781805736280084) (lf 3162431) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001528627387) (lf 9150548916650155622428) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709085556937) (lf 9298239987019668127816) (lf 123709085556937) (lf 123709085556937)) (lf 16577896691))) (node (node (node (lf 10403029131) (lf 1153058410315186360) (lf 10403029131) (lf 10403029131)) (node (lf 10847144912193109417990) (lf 3359103) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 96114251522628260181950494) (lf 7600959372857044434988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16980386013)) (node (node (lf 7600842271574581174406) (lf 70927023743073) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11745419407) (lf 927851487487967304) (lf 11745419407) (lf 11745419407)) (node (lf 12027736550504451858438) (lf 9297996781644673400884) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 893029)) (node (node (lf 12147925125) (lf 3293455) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796951) (lf 9150485859658302554128) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912858267791) (lf 9298059838636526469184) (lf 114912858267791) (lf 114912858267791)) (lf 9298226494919463764140)) (node (node (lf 8117414157133615939724) (lf 3211591) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 8264925058224903012382) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990867) (lf 9298167932724164952142) (lf 1990867) (lf 1990867)) (lf 13724936103172250566708)))) (node (node (node (node (lf 1204359) (lf 69826975031351) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 3342681) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 7600977379558972555294) (lf 139100906021045) (lf 139100906021045)) (node (lf 135804116164759) (lf 1146892) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 95117487743109) (lf 139105067245805) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351817) (lf 1008913529518686238) (lf 1351817) (lf 1351817)) (node (lf 9371810785588751548590) (lf 9297978763947629002798) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 17114587343)) (node (node (lf 88520417976457) (lf 141304359002305) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439150206995) (lf 1144037461594194016) (lf 32439150206995) (lf 32439150206995)) (node (lf 128107132035271) (lf 9298023804341949300790) (lf 128107132035271) (lf 128107132035271)) (lf 8121098345)) (node (node (lf 10134659209) (lf 3211553) (lf 10134659209) (lf 10134659209)) (node (lf 135801968418967) (lf 7084261378811794538524) (lf 135801968418967) (lf 135801968418967)) (node (lf 53331750412305) (lf 9150666030031676768320) (lf 53331750412305) (lf 53331750412305)) (lf 1080992568866095278))) (node (node (node (lf 10000343173) (lf 140204310421687) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919820304) (lf 3244397) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9298023808194401632412) (lf 9371954882630858309662) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 189124053827670)) (node (node (lf 43431850270727) (lf 9445872513899808129212) (lf 43431850270727) (lf 43431850270727)) (node (lf 1342130966965354506) (lf 1008913530592428078) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 141300197744801) (lf 9371810776238875213870) (lf 141300197744801) (lf 141300197744801)) (lf 1153045214564941984)) (node (node (lf 3422773267) (lf 9482770506747171700928) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864371) (lf 8264925050528321617936) (lf 64325255864371) (lf 64325255864371)) (node (lf 7315529805) (lf 9372080996614564446262) (lf 7315529805) (lf 7315529805)) (lf 2056427)) (node (node (lf 10671579275) (lf 3277107) (lf 10671579275) (lf 10671579275)) (node (lf 1515701) (lf 9298023790048298139676) (lf 1515701) (lf 1515701)) (node (lf 101553901350691461298454544) (lf 9298086864632337252424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16175177905))) (node (node (node (lf 9731907719) (lf 8121131065) (lf 9731907719) (lf 9731907719)) (node (lf 123708011454621) (lf 3162487) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638576082975) (lf 9150422824656682041388) (lf 34638576082975) (lf 34638576082975)) (lf 1728715)) (node (node (lf 113810124972175) (lf 17114783967) (lf 113810124972175) (lf 113810124972175)) (node (lf 846773498580074636) (lf 1135009371618508858) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 178127595208776) (lf 8855446057362144362542) (lf 178127595208776) (lf 178127595208776)) (lf 1925351)) (node (node (lf 1243022086335799314) (lf 3350935) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 103916265447573) (lf 7527136352371890192400) (lf 103916265447573) (lf 103916265447573)) (node (lf 1695823) (lf 9150548933142830039098) (lf 1695823) (lf 1695823)) (lf 132507057823949)) (node (node (lf 103914386186389) (lf 3326271) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001528610995) (lf 9298239962830412316700) (lf 138001528610995) (lf 138001528610995)) (node (lf 132506252353737) (lf 9150512914241415659596) (lf 132506252353737) (lf 132506252353737)) (lf 16846348531))) (node (node (node (lf 1155085) (lf 16980599019) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 3178881) (lf 15503646887) (lf 15503646887)) (node (lf 106115691372719) (lf 9150485875051465343020) (lf 106115691372719) (lf 106115691372719)) (lf 1810589)) (node (node (lf 44531361898509) (lf 70926889590881) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583703057) (lf 1008916280780783688) (lf 7583703057) (lf 7583703057)) (node (lf 113812943986823) (lf 7600959377255090946100) (lf 113812943986823) (lf 113812943986823)) (lf 16443613413)) (node (node (lf 10256632915856606773254) (lf 3195157) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 7896134284241535614992) (lf 30239992635415) (lf 30239992635415)) (node (lf 13893198023) (lf 8855355995265201438784) (lf 13893198023) (lf 13893198023)) (lf 16175161519)) (node (node (lf 18144022421519) (lf 3342663) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311925) (lf 7084369466302363254814) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443482261) (lf 9298276019115222040654) (lf 16443482261) (lf 16443482261)) (lf 16980549875))))) (node (node (node (node (node (lf 155653) (lf 16712114357) (lf 155653) (lf 155653)) (node (lf 88521357615255) (lf 3178833) (lf 88521357615255) (lf 88521357615255)) (node (lf 95507501207548606221221916) (lf 8264979101420431556638) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16376365204) (lf 9298167937122211463254) (lf 16376365204) (lf 16376365204))) (node (node (lf 80999653353768227677749252) (lf 2072701) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 860209) (lf 1008913528579162128) (lf 860209) (lf 860209)) (node (lf 105015911309487) (lf 9371864818334892130348) (lf 105015911309487) (lf 105015911309487)) (lf 6510338127)) (node (node (lf 44532435656717) (lf 70926621089889) (lf 44532435656717) (lf 44532435656717)) (node (lf 12953460909) (lf 1008918477656555596) (lf 12953460909) (lf 12953460909)) (node (lf 7896134315035445444742) (lf 8855446060660679245876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7047274567)) (node (node (lf 84023517546408279781031942) (lf 3162391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 8265105194513416765456) (lf 105015777091763) (lf 105015777091763)) (node (lf 14966972559) (lf 8265069192104676802624) (lf 14966972559) (lf 14966972559)) (lf 17114734767))) (node (node (node (lf 1597579) (lf 113039213253971785714155574) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (node (lf 106115557138589) (lf 7896134291938117009438) (lf 106115557138589) (lf 106115557138589)) (node (lf 1108007568553951430) (lf 1458226) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 95118293049477) (lf 141304224719037) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515657) (lf 878307491996762156) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 8264979110216524578862) (lf 1581121) (lf 1581121)) (lf 6510223393)) (node (node (lf 114910844690577) (lf 141304358904001) (lf 114910844690577) (lf 114910844690577)) (node (lf 11289920815357093109778) (lf 8855148803294062952464) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 127556839325832) (lf 9150503894947532996662) (lf 127556839325832) (lf 127556839325832)) (lf 15638241481)) (node (node (lf 12416458901) (lf 3424553) (lf 12416458901) (lf 12416458901)) (node (lf 7010591510958326464662) (lf 7379472334386467536924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192781) (lf 7600977402648716738632) (lf 62128917192781) (lf 62128917192781)) (lf 70926084186193))) (node (node (node (lf 1543626759) (lf 9372063017957968363702) (lf 1543626759) (lf 1543626759)) (node (lf 106113677910173) (lf 3375473) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356244527) (lf 6862972516317008347180) (lf 35738356244527) (lf 35738356244527)) (lf 1007691)) (node (node (lf 81604190059559036492267526) (lf 14093889002893577273406) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4094009357) (lf 878307492667850806) (lf 4094009357) (lf 4094009357)) (node (lf 7121298999747529801888) (lf 9150485876150976970798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 876645)) (node (node (lf 14161191059) (lf 3162371) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299797) (lf 7527082309176361648144) (lf 64325524299797) (lf 64325524299797)) (node (lf 130305886871693) (lf 9298023806540972556346) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930605)) (node (node (lf 1286173) (lf 3359031) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 8265042150715703230492) (lf 1531963) (lf 1531963)) (node (lf 114912858316945) (lf 9298122893429356281928) (lf 114912858316945) (lf 114912858316945)) (lf 16174948529))) (node (node (node (lf 13490069641) (lf 141303956299961) (lf 13490069641) (lf 13490069641)) (node (lf 1351843) (lf 3309943) (lf 1351843) (lf 1351843)) (node (lf 69823216672799) (lf 7896071249239915102252) (lf 69823216672799) (lf 69823216672799)) (lf 2056347)) (node (node (lf 96217938911367) (lf 70927023841401) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 1008911880586788928) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (lf 1925315)) (node (node (lf 1220755) (lf 3260685) (lf 1220755) (lf 1220755)) (node (lf 134702859460757) (lf 9298023783451228373008) (lf 134702859460757) (lf 134702859460757)) (node (lf 12322848423588720623686) (lf 9298276008120105762874) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 139104127590573)) (node (node (lf 121506840682637) (lf 3178821) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126003273486450842) (lf 9150359766565317345310) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265082710607389065360) (lf 9371954907919625748556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007157)))) (node (node (node (node (lf 1161938600137375748) (lf 9298276040563618513076) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 105014166282383) (lf 3293521) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899516968988) (lf 8265006123018195828766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376054807) (lf 9150666047623862812768) (lf 6376054807) (lf 6376054807))) (node (node (lf 81000834017453136196747268) (lf 70926889558109) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1368229) (lf 900827138327379996) (lf 1368229) (lf 1368229)) (node (lf 140200551866543) (lf 9150548925446248644652) (lf 140200551866543) (lf 140200551866543)) (lf 15101321431)) (node (node (lf 88520417992845) (lf 116061638510497148659695712) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174817457) (lf 1008919577168183374) (lf 16174817457) (lf 16174817457)) (node (lf 1646665) (lf 8264979114614571089974) (lf 1646665) (lf 1646665)) (lf 16577798375)) (node (node (lf 14429708439) (lf 3293463) (lf 14429708439) (lf 14429708439)) (node (lf 135802505339063) (lf 9371954874934276915216) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412365) (lf 9371873836529263165504) (lf 53331750412365) (lf 53331750412365)) (lf 15772278959))) (node (node (node (lf 1089541) (lf 136905775538359) (lf 1089541) (lf 1089541)) (node (lf 35736342732817) (lf 3195235) (lf 35736342732817) (lf 35736342732817)) (node (lf 139101174472861) (lf 9298086841542593069086) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108007568553853078) (lf 1704016) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 6346382602072256233604) (lf 139104664527069) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959808045) (lf 878307492130979886) (lf 3959808045) (lf 3959808045)) (node (lf 70922862567457) (lf 9371783754641110941742) (lf 70922862567457) (lf 70922862567457)) (lf 141302345490641)) (node (node (lf 7674638256168252850316) (lf 141304224751809) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 7084324422609508073488) (lf 133603213631667) (lf 133603213631667)) (node (lf 5302231115) (lf 9150548930943806783542) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063176)) (node (node (lf 101165137297544) (lf 3244331) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651826838) (lf 9371720694350722990108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53331750363153) (lf 9150503904843137646664) (lf 53331750363153) (lf 53331750363153)) (lf 13577380161132188991536))) (node (node (node (lf 13355786375) (lf 9372058511608756486326) (lf 13355786375) (lf 13355786375)) (node (lf 15100813471) (lf 3506545) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956087) (lf 8264925065921484406828) (lf 69823350956087) (lf 69823350956087)) (lf 1810635)) (node (node (lf 81605370723245044590043142) (lf 17249067255) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915728511117) (lf 1008906383028650038) (lf 103915728511117) (lf 103915728511117)) (node (lf 9445602264933327044768) (lf 8855355985369596788782) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 942187)) (node (node (lf 12013756563) (lf 3227907) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 7084387473004291375120) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306960629901) (lf 8265042167208377647162) (lf 130306960629901) (lf 130306960629901)) (lf 110016824881924623630630956)) (node (node (lf 33537319477261) (lf 3277117) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341811) (lf 9150503880653881835548) (lf 4228341811) (lf 4228341811)) (node (lf 132506252353743) (lf 9298167929425630068808) (lf 132506252353743) (lf 132506252353743)) (lf 7986913395))) (node (node (node (lf 106507) (lf 9445854497302812360888) (lf 106507) (lf 106507)) (node (lf 15369347237) (lf 3219847) (lf 15369347237) (lf 15369347237)) (node (lf 96114251527134608856891422) (lf 9298023798844391161900) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6510321693)) (node (node (lf 7600770206283894702214) (lf 70927023808625) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702671) (lf 918844286085726280) (lf 11879702671) (lf 11879702671)) (node (lf 12027736550504854519879) (lf 7527109350565335220276) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 8929278100447367282850)) (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 9002857885867424759956) (lf 7896107262643771342864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448523) (lf 8265042170506912530496) (lf 14027448523) (lf 14027448523)) (lf 9298240007368016167084)) (node (node (lf 121508719730829) (lf 3293509) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 7527055295275178770462) (lf 35738222026797) (lf 35738222026797)) (node (lf 8855446076609772716176) (lf 9371909873022863589454) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13724936103172250681396)))) (node (node (node (node (lf 1335429) (lf 69827109511255) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 3227993) (lf 105014031999119) (lf 105014031999119)) (node (lf 139101174472891) (lf 7527172388865490616350) (lf 139101174472891) (lf 139101174472891)) (node (lf 65426780905495) (lf 9372063005305799114848) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 112709673787531) (lf 68727329366077) (lf 112709673787531) (lf 112709673787531)) (node (lf 1908903) (lf 900827138461597726) (lf 1908903) (lf 1908903)) (node (lf 140200551833759) (lf 9298276000423524368428) (lf 140200551833759) (lf 140200551833759)) (lf 14967038159)) (node (node (lf 97317584773263) (lf 116061638501487749844697152) (lf 97317584773263) (lf 97317584773263)) (node (lf 32439284441139) (lf 1080987066810892384) (lf 32439284441139) (lf 32439284441139)) (node (lf 7047028807) (lf 8265006136212335362102) (lf 7047028807) (lf 7047028807)) (lf 1892519)) (node (node (lf 118209782145159) (lf 3490077) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322675) (lf 9298275985030361579536) (lf 135802505322675) (lf 135802505322675)) (node (lf 62127843434569) (lf 9150593972437638709312) (lf 62127843434569) (lf 62127843434569)) (lf 17114456239))) (node (node (node (lf 172037) (lf 136905775440087) (lf 172037) (lf 172037)) (node (lf 10625612834976808796176) (lf 3342691) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084401006900703232156) (lf 8855446048566051340318) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8120967241) (lf 2097280) (lf 8120967241) (lf 8120967241))) (node (node (lf 7527046286980775231620) (lf 9445872513900345131228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342104577880981514) (lf 927837191689322542) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 106115691421857) (lf 8855301942174068244526) (lf 106115691421857) (lf 106115691421857)) (lf 141302345375905)) (node (node (lf 1543675923) (lf 141303956119745) (lf 1543675923) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 9297933711458680799248) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 13893197963) (lf 9298167919530025418806) (lf 13893197963) (lf 13893197963)) (lf 1941739)) (node (node (lf 10671595675) (lf 3162419) (lf 10671595675) (lf 10671595675)) (node (lf 1515703) (lf 6862999529118679597084) (lf 1515703) (lf 1515703)) (node (lf 101553310987325458780586000) (lf 8265069196502723313736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16175177961))) (node (node (node (lf 11208417415) (lf 8658034807) (lf 11208417415) (lf 11208417415)) (node (lf 10805813393) (lf 3277173) (lf 10805813393) (lf 10805813393)) (node (lf 34638576148527) (lf 7084369473998944649260) (lf 34638576148527) (lf 34638576148527)) (lf 1827019)) (node (node (lf 96216999387271) (lf 17114816759) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304812884133) (lf 900827140340645946) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (lf 1990885)) (node (node (lf 29139004465157) (lf 3293443) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 8855274904083629555728) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132620) (lf 9371864826031473524794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110016824881924623227781164)) (node (node (lf 85837127663781805736230924) (lf 3211583) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 8855446047466539712540) (lf 103916399648923) (lf 103916399648923)) (node (lf 132505178579145) (lf 9298276015816687157320) (lf 132505178579145) (lf 132505178579145)) (lf 16846332147))) (node (node (node (lf 13624254603) (lf 1153058410180968632) (lf 13624254603) (lf 13624254603)) (node (lf 12282355879) (lf 3383707) (lf 12282355879) (lf 12282355879)) (node (lf 106115691405495) (lf 7896107278036934131756) (lf 106115691405495) (lf 106115691405495)) (lf 15101304989)) (node (node (lf 7600842271574514024582) (lf 70927023743041) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819226767) (lf 963880282359513160) (lf 12819226767) (lf 12819226767)) (node (lf 12027736550504854511622) (lf 7379562419573154644020) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 958565)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 8265060158517142978576) (lf 65424767508531) (lf 65424767508531)) (node (lf 14966989007) (lf 9371846814931498893376) (lf 14966989007) (lf 14966989007)) (lf 9298240007367613317292)) (node (node (lf 8117414155484147122316) (lf 3227975) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 9150368773764572102686) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728659) (lf 9371954909019137376334) (lf 1728659) (lf 1728659)) (lf 139104933028083)))) (node (node (node (node (lf 1335431) (lf 113039213253971786519593046) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 3359067) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 8265060166213724373022) (lf 103916399599773) (lf 103916399599773)) (node (lf 135804653068487) (lf 1163278) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112709673787525) (lf 139105067245757) (lf 112709673787525) (lf 112709673787525)) (node (lf 1908901) (lf 810742501865848876) (lf 1908901) (lf 1908901)) (node (lf 9371810785588751548574) (lf 9371765740242601426990) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14966972575)) (node (node (lf 114908697043081) (lf 141304358969585) (lf 114908697043081) (lf 114908697043081)) (node (lf 63225878454323) (lf 7379400270195359711248) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912455614601) (lf 7527172402059630149686) (lf 114912455614601) (lf 114912455614601)) (lf 7584161865)) (node (node (lf 12416376981) (lf 3244321) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 9371657643955939688476) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843434513) (lf 9298239982621621616704) (lf 62127843434513) (lf 62127843434513)) (lf 1144046262452601006))) (node (node (node (lf 10000375941) (lf 135805995245751) (lf 10000375941) (lf 10000375941)) (node (lf 10625756967207516225552) (lf 3260781) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9298010295745849426076) (lf 9150666011339979096094) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 189124053745736)) (node (node (lf 25840603766799) (lf 9335178535360133824700) (lf 25840603766799) (lf 25840603766799)) (node (lf 1342130966965370890) (lf 900818892459933748) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 106115557171361) (lf 7527172397661583638574) (lf 106115557171361) (lf 106115557171361)) (lf 9445746397716005126304)) (node (node (lf 5570453523) (lf 9482770506747171569856) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834773) (lf 9150368766067990708240) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448781) (lf 7379562422871689527354) (lf 5436448781) (lf 5436448781)) (lf 1925323)) (node (node (lf 12550660251) (lf 3309875) (lf 12550660251) (lf 12550660251)) (node (lf 16711622837) (lf 9371810766343270563868) (lf 16711622837) (lf 16711622837)) (node (lf 101553901350691461164236816) (lf 9371873840927309676616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17248952553))) (node (node (node (lf 1122439) (lf 141303956300021) (lf 1122439) (lf 1122439)) (node (lf 12953329809) (lf 3211639) (lf 12953329809) (lf 12953329809)) (node (lf 69823216705583) (lf 9297996777246626889772) (lf 69823216705583) (lf 69823216705583)) (lf 2056403)) (node (node (lf 113811198713999) (lf 17114783935) (lf 113811198713999) (lf 113811198713999)) (node (lf 1062952877965025444) (lf 1144016570873266234) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 178125984563204) (lf 9150593962542034059310) (lf 178125984563204) (lf 178125984563204)) (lf 1990887)) (node (node (lf 1243022085866012676) (lf 3514795) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 134702859493557) (lf 7600923328666862616592) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523139655) (lf 9371909862027747311674) (lf 44535523139655) (lf 44535523139655)) (lf 132507057823917)) (node (node (lf 103914386186381) (lf 3350935) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 9372062967922403770396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709085524113) (lf 8265105227498765598796) (lf 123709085524113) (lf 123709085524113)) (lf 16577880275))) (node (node (node (lf 42332338626565) (lf 16980598971) (lf 42332338626565) (lf 42332338626565)) (node (lf 8486322024707295297670) (lf 3211649) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 9298059827641410191404) (lf 106115691372703) (lf 106115691372703)) (lf 16980353229)) (node (node (lf 18143082831881) (lf 70926889590849) (lf 18143082831881) (lf 18143082831881)) (node (lf 11879702701) (lf 1080973872671359048) (lf 11879702701) (lf 11879702701)) (node (lf 118210990497927) (lf 7896107282434980642868) (lf 118210990497927) (lf 118210990497927)) (lf 15906676901)) (node (node (lf 10256777031044682629126) (lf 3227925) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65424633258023) (lf 8265069165716397735952) (lf 65424633258023) (lf 65424633258023)) (node (lf 13893197967) (lf 9150503900445091135552) (lf 13893197967) (lf 13893197967)) (lf 17114734823)) (node (node (lf 34636831121431) (lf 3359055) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723839311901) (lf 7600878300367170224158) (lf 68723839311901) (lf 68723839311901)) (node (lf 16376365266) (lf 9372062995410194464846) (lf 16376365266) (lf 16376365266)) (lf 139104933028069))))) (node (node (node (node (node (lf 90119) (lf 16980549861) (lf 90119) (lf 90119)) (node (lf 88521357615247) (lf 3211601) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919687724) (lf 7379562407478526738462) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1761367) (lf 9371954913417183887446) (lf 1761367) (lf 1761367))) (node (node (lf 81000833945388945089052676) (lf 70926889607285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 860217) (lf 1080953530431176720) (lf 860217) (lf 860217)) (node (lf 105015911309471) (lf 8265069181109560524844) (lf 105015911309471) (lf 105015911309471)) (lf 6376054815)) (node (node (lf 82209907429036952849072140) (lf 70926621089857) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879686289) (lf 1080976071694614604) (lf 11879686289) (lf 11879686289)) (node (lf 8486430125394151096454) (lf 9150593965840568942644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986798663)) (node (node (lf 14429642899) (lf 3211543) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 8855446040869469945872) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191291231262545068174) (lf 8855365002464456196160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16174932143))) (node (node (node (lf 1335443) (lf 113039213249465437307715638) (lf 1335443) (lf 1335443)) (node (lf 35736342749213) (lf 3473761) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 8265069173412979130398) (lf 139101174472885) (lf 139101174472885)) (node (lf 999917328870719638) (lf 1540156) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 112710479093893) (lf 141304224653533) (lf 112710479093893) (lf 112710479093893)) (node (lf 1908921) (lf 900814494413422636) (lf 1908921) (lf 1908921)) (node (lf 35738356260897) (lf 8855274920576303972398) (lf 35738356260897) (lf 35738356260897)) (lf 8657838113)) (node (node (lf 6493974569610265067656) (lf 141304358772929) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11289920815357227327506) (lf 9150296708473952649232) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1044949476249747592) (lf 8265069186607118663734) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16712081641)) (node (node (lf 828750302433935496) (lf 3457321) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 8264916049926136627228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53331750395921) (lf 7896125307828606435400) (lf 53331750395921) (lf 53331750395921)) (lf 70926084186161))) (node (node (node (lf 4764852231) (lf 9372063017957968232630) (lf 4764852231) (lf 4764852231)) (node (lf 123705863954589) (lf 3441009) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356244511) (lf 7084333445201925619756) (lf 35738356244511) (lf 35738356244511)) (lf 104576584825608356753915930)) (node (node (lf 81605370651179753903570950) (lf 14093889002893308837950) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7315365933) (lf 900819991971561526) (lf 7315365933) (lf 7315365933)) (node (lf 9445602264933595545776) (lf 9298059828740921819182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 942181)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593222676) (lf 7527091316375616405520) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306960662733) (lf 9371810782835944980538) (lf 130306960662733) (lf 130306960662733)) (lf 62129722466349)) (node (node (lf 18143888236557) (lf 3178813) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399027) (lf 8855337961075482624028) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709085573321) (lf 9371909869724328706120) (lf 123709085573321) (lf 123709085573321)) (lf 141303419347153))) (node (node (node (lf 1646729) (lf 141303956283625) (lf 1646729) (lf 1646729)) (node (lf 1368227) (lf 3342711) (lf 1368227) (lf 1368227)) (node (lf 69823216607263) (lf 8265006130714777223212) (lf 69823216607263) (lf 69823216607263)) (lf 9224371956932425629850)) (node (node (lf 113811198697607) (lf 70927023841393) (lf 113811198697607) (lf 113811198697607)) (node (lf 4228243471) (lf 1135012670153392192) (lf 4228243471) (lf 4228243471)) (node (lf 47834058006599) (lf 9298276001523035996206) (lf 47834058006599) (lf 47834058006599)) (lf 1925283)) (node (node (lf 12147925139) (lf 3293453) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 9371810759746200797200) (lf 134702322458773) (lf 134702322458773)) (node (lf 100948774286038799349235726) (lf 7527172407557188288576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130307497500845)) (node (node (lf 103914386137229) (lf 3195205) (lf 103914386137229) (lf 103914386137229)) (node (lf 1126004372998078618) (lf 9297933719155262193694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8855378520966094717072) (lf 9150666036628746534988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727597867061)))) (node (node (node (node (lf 1106053) (lf 2023543) (lf 1106053) (lf 1106053)) (node (lf 122606352326799) (lf 3227987) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 8855301933377975222302) (lf 106115557187765) (lf 106115557187765)) (node (lf 7986667591) (lf 9298240000213807661152) (lf 7986667591) (lf 7986667591))) (node (node (lf 81000834017453136398098436) (lf 70926889558077) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450151) (lf 1008895937198424092) (lf 1450151) (lf 1450151)) (node (lf 140200551866527) (lf 8855446056262632734764) (lf 140200551866527) (lf 140200551866527)) (lf 15101321423)) (node (node (lf 97316511015053) (lf 116061638510497148659695680) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686353) (lf 1008919579315667022) (lf 16174686353) (lf 16174686353)) (node (lf 5436416071) (lf 8855274924974350483510) (lf 5436416071) (lf 5436416071)) (lf 15638257863)) (node (node (lf 14429642887) (lf 3326231) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669463) (lf 9150666003643397701648) (lf 135802102669463) (lf 135802102669463)) (node (lf 62127843434573) (lf 9150548936441364922432) (lf 62127843434573) (lf 62127843434573)) (lf 17114652879))) (node (node (node (lf 73733) (lf 140204444672231) (lf 73733) (lf 73733)) (node (lf 53328528777233) (lf 3228003) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100905971885) (lf 8265105202209998159902) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510272585) (lf 1933420) (lf 6510272585) (lf 6510272585))) (node (node (lf 7526974222789667537028) (lf 139104664527037) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154485259) (lf 900815593925050414) (lf 3154485259) (lf 3154485259)) (node (lf 96718788228421268288241696) (lf 7527136368864564609070) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123710025113761)) (node (node (lf 7674638256168252850312) (lf 141304224686305) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 6863008549520194945170) (lf 7527046280379342618640) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13893214411) (lf 9371909859828724056118) (lf 13893214411) (lf 13893214411)) (lf 1925227)) (node (node (lf 101165808402568) (lf 3260715) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653868811560468630) (lf 6862972507520915324956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62127843385361) (lf 9298077857433082495048) (lf 62127843385361) (lf 62127843385361)) (lf 13577380161132188794928))) (node (node (node (lf 10134610055) (lf 2039929) (lf 10134610055) (lf 10134610055)) (node (lf 106113677910161) (lf 3178869) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356146207) (lf 8855220876281263800364) (lf 35738356146207) (lf 35738356146207)) (lf 2056413)) (node (node (lf 81605370723245044522893318) (lf 141304358953151) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812916909) (lf 1116992774085738550) (lf 130304812916909) (lf 130304812916909)) (node (lf 9445602263833815416992) (lf 9150503890549486485550) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1594336947366314084)) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 103915996995749) (lf 7379535378184181071888) (lf 103915996995749) (lf 103915996995749)) (node (lf 1062970472298815690) (lf 8855337977568157040698) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 110016382146554406048989228)) (node (node (lf 33537050976269) (lf 3309885) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559987) (lf 9298077833243826683932) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709085573265) (lf 9371954905720602493000) (lf 123709085573265) (lf 123709085573265)) (lf 7852679219))) (node (node (node (lf 122891) (lf 1153058410315284664) (lf 122891) (lf 122891)) (node (lf 15369412773) (lf 3391869) (lf 15369412773) (lf 15369412773)) (node (lf 96114251527134608856825886) (lf 9371810775139363586092) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1843421)) (node (node (lf 7600842263877932630150) (lf 70927023808609) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 918844288233209928) (lf 105015105872015) (lf 105015105872015)) (node (lf 12027664488512367419398) (lf 8264979113515059462196) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1876069)) (node (node (lf 1482901) (lf 3244303) (lf 1482901) (lf 1482901)) (node (lf 9002857885867424645268) (lf 8265042144118633463824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858300559) (lf 8855337980866691924032) (lf 114912858300559) (lf 114912858300559)) (lf 8855504637150434525356)) (node (node (lf 6936696433977169445004) (lf 3342661) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 7600842271570151194654) (lf 35738222026781) (lf 35738222026781)) (node (lf 1522279351986053138) (lf 8855446074954330406990) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 13724918087124272316468)))) (node (node (node (node (lf 1597573) (lf 69827109511223) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 3277145) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 8265042151815214858270) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804116164807) (lf 9372081019704308629600) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 112711552835723) (lf 114852675792889672658419804) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450149) (lf 927848736225869854) (lf 1450149) (lf 1450149)) (node (lf 140200551768223) (lf 7527091332868290822190) (lf 140200551768223) (lf 140200551768223)) (lf 17114587351)) (node (node (lf 114909770817679) (lf 141304359002361) (lf 114909770817679) (lf 114909770817679)) (node (lf 30240126951443) (lf 1117015863829921888) (lf 30240126951443) (lf 30240126951443)) (node (lf 4899528713) (lf 8855301946572114755638) (lf 4899528713) (lf 4899528713)) (lf 16577781959)) (node (node (lf 7896026205551422750854) (lf 3522847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 9372062961325334003728) (lf 100617327796375) (lf 100617327796375)) (node (lf 44535523123217) (lf 9298167925027583557696) (lf 44535523123217) (lf 44535523123217)) (lf 1144046262452797646))) (node (node (node (lf 303109) (lf 136905775308983) (lf 303109) (lf 303109)) (node (lf 10625756950164884652048) (lf 3178861) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9298023808194401697964) (lf 9150593953745941037086) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1549304248956272712)) (node (node (lf 7527046286980976582788) (lf 9445872513900345131196) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1342130966965370924) (lf 927848737299611694) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 141300197744829) (lf 9150449847353957941294) (lf 141300197744829) (lf 141300197744829)) (lf 1153045214564942032)) (node (node (lf 3422724115) (lf 141303419248833) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 6862972500923845558288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8634004080183119200394) (lf 9371954895824997842998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603)) (node (node (lf 12550643867) (lf 3195187) (lf 12550643867) (lf 12550643867)) (node (lf 16711622839) (lf 7896044218846057807900) (lf 16711622839) (lf 16711622839)) (node (lf 101553901283135817486237712) (lf 8855365006862502707272) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17248952557))) (node (node (node (lf 13355901063) (lf 8658034805) (lf 13355901063) (lf 13355901063)) (node (lf 15100813469) (lf 3309941) (lf 15100813469) (lf 15100813469)) (node (lf 34638576148511) (lf 7084387488397454164012) (lf 34638576148511) (lf 34638576148511)) (lf 2056415)) (node (node (lf 113809185431687) (lf 140204578889919) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739076749) (lf 1008908582051905594) (lf 130303739076749) (lf 130303739076749)) (node (lf 6778626121) (lf 9298086850338686091310) (lf 6778626121) (lf 6778626121)) (lf 1876163)) (node (node (lf 10182836931262867980292) (lf 3318163) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573477) (lf 9150422809263519252496) (lf 134702322573477) (lf 134702322573477)) (node (lf 1062970472097464460) (lf 8265069188806141919290) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104127639757)) (node (node (lf 88521223397517) (lf 3244351) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001394393267) (lf 9298167905236374257692) (lf 138001394393267) (lf 138001394393267)) (node (lf 114912724066449) (lf 9372062992111659581512) (lf 114912724066449) (lf 114912724066449)) (lf 16443662547))) (node (node (node (lf 10403045515) (lf 8523833403) (lf 10403045515) (lf 10403045515)) (node (lf 11745419399) (lf 3473791) (lf 11745419399) (lf 11745419399)) (node (lf 106115691405487) (lf 8265042159511796252716) (lf 106115691405487) (lf 106115691405487)) (lf 1810637)) (node (node (lf 1187857) (lf 70927023611969) (lf 1187857) (lf 1187857)) (node (lf 855780697969049742) (lf 963880284506996808) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211393167559) (lf 9298023803242437673012) (lf 118211393167559) (lf 118211393167559)) (lf 15906709733)) (node (node (lf 47832447049751) (lf 3457297) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680279) (lf 8855355968876922372112) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609573945487) (lf 7600977398250670227520) (lf 122609573945487) (lf 122609573945487)) (lf 17114734827)) (node (node (lf 8117414157133615890572) (lf 3260743) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860077) (lf 9297942726354516951070) (lf 68723570860077) (lf 68723570860077)) (node (lf 16309215443) (lf 9150666037728258162766) (lf 16309215443) (lf 16309215443)) (lf 16712114419)))) (node (node (node (node (lf 1597575) (lf 113039213253971786519593014) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 3473755) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 9150503881753393463326) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609976533143) (lf 1212436) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 95118293082253) (lf 139105067180221) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 837764099630121004) (lf 1515697) (lf 1515697)) (node (lf 9371810785588751483038) (lf 7084387489496965791790) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17114587295)) (node (node (lf 97317584773261) (lf 141304358969569) (lf 97317584773261) (lf 97317584773261)) (node (lf 11289668611578937106450) (lf 6420178585559972954128) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 127557309112518) (lf 7896107283534492270646) (lf 127557309112518) (lf 127557309112518)) (lf 15638257865)) (node (node (lf 10805764233) (lf 3277089) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322663) (lf 6420241642551826022428) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395977) (lf 9298276011418640646208) (lf 53331750395977) (lf 53331750395977)) (lf 1144046262184165550))) (node (node (node (lf 11074117765) (lf 140204310323415) (lf 11074117765) (lf 11074117765)) (node (lf 10625756967207516209168) (lf 3309933) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9298023808193998979228) (lf 9298275992726942973982) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1549304248956272712)) (node (node (lf 43432789811215) (lf 9445872510601273245884) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417261) (lf 900827139937992756) (lf 1417261) (lf 1417261)) (node (lf 141300197728441) (lf 7600959373956556062766) (lf 141300197728441) (lf 141300197728441)) (lf 1153045214564843680)) (node (node (lf 10134659219) (lf 9482770506746634698944) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 9297942718657935556624) (lf 64325524299827) (lf 64325524299827)) (node (lf 59928820162573) (lf 7527136375461634375738) (lf 59928820162573) (lf 59928820162573)) (lf 1941613)) (node (node (lf 12550627475) (lf 3326259) (lf 12550627475) (lf 12550627475)) (node (lf 1581241) (lf 7527172387765978988572) (lf 1581241) (lf 1581241)) (node (lf 114912858317001) (lf 8265105225299742343240) (lf 114912858317001) (lf 114912858317001)) (lf 16175145169))) (node (node (node (lf 13490004103) (lf 136905775554793) (lf 13490004103) (lf 13490004103)) (node (lf 15100813457) (lf 3228023) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705567) (lf 7379562415175108132908) (lf 69823216705567) (lf 69823216705567)) (lf 1728667)) (node (node (lf 96217938911371) (lf 17114587327) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062946280693858444) (lf 900825489529700416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1459221259950292996) (lf 9298167915131978907694) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 1892547)) (node (node (lf 10182836931262867980292) (lf 3178765) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025301) (lf 8265006115321614434320) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232238784583) (lf 8855446063959214129210) (lf 52232238784583) (lf 52232238784583)) (lf 139104396091597)) (node (node (lf 88521223348365) (lf 3375425) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004373065261234) (lf 7084324430306089467934) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 132505178546321) (lf 9371909871923351961676) (lf 132505178546321) (lf 132505178546321)) (lf 16577880243))) (node (node (node (lf 24740957921293) (lf 17114816755) (lf 24740957921293) (lf 24740957921293)) (node (lf 860199) (lf 783715955024183312) (lf 860199) (lf 860199)) (node (lf 106115691307167) (lf 7600977387255553949740) (lf 106115691307167) (lf 106115691307167)) (lf 14832738461)) (node (node (lf 26940249612303) (lf 70926889525345) (lf 26940249612303) (lf 26940249612303)) (node (lf 12953460911) (lf 1135017070347386952) (lf 12953460911) (lf 12953460911)) (node (lf 118211393151111) (lf 9298059832039456702516) (lf 118211393151111) (lf 118211393151111)) (lf 16443547813)) (node (node (lf 10256777044239291965458) (lf 3277077) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 65424633258007) (lf 8855364976076177129488) (lf 65424633258007) (lf 65424633258007)) (node (lf 14966972615) (lf 9298077853035035983936) (lf 14966972615) (lf 14966972615)) (lf 16175128783)) (node (node (lf 34636831121423) (lf 3408207) (lf 34636831121423) (lf 34636831121423)) (node (lf 33538661785629) (lf 8264961087021922041886) (lf 33538661785629) (lf 33538661785629)) (node (lf 14765670548) (lf 9372081009808703979598) (lf 14765670548) (lf 14765670548)) (lf 16980582645))))))
set_option maxRecDepth 524288 in
private def p529628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e5158e469fcb08040bd4f299e521fca7f1c263014610fa7f0c2e7019d28b65168e478e62391a7b9c717000a00047ee8e1d03f63dcc0bd8a051fbf29ac4c24fdd89a2014c2c1850a9ee70014001800103f604040bd85b50b7a26242ad87a3129e03cc4b78f729fb7043470e4fd98ce21ada7ebc8911fab0b1c3a94fd38f42170c3cc4fd18d4e18fa7e7c6f509b53f363e6885310393f2e3788a371f931cc43a94fc78f9a3b5452e894b145a3e1276ac7cd1da93f16002800103013f0e0e281e101160b2c7134fc18af21f040794ea5800a3a92079c7110f3d03c6078801901e5259e51089669f7f0b247db4fbd800a00047ddc1fd02f93ee645484c3127d3ede398800305721d3c7dac9a91f6729ac51b4fb18a6214bc3d04faf800a00040be4fad8a261a8c2da4fab800a000c000817d1f533d0c0674fa79e86031a7d2c0030f2e1e7c39782e505713e8e3518fa18f4a16ca7cfc95714313e760d7838d078621127cdc377079a3e6678581809f2f06044138f95931a28845324f9380a601c42c183cd01de0bd47144f91927e38d27c7c9411c693e36038810d03be02ba7c5ce9f14593e2653589f09f0f290c5054f858de23c6a7c1c30d055505160a281410ccd3a0e1348e829f03262453089d69eff1ee47174f7d93ee262a7bdc9ab14da261a7bcca051eef29ac4b54f7590a61f3431e8a111426251c4a58a5b14a2207436187ee9ee70b940624f718c7a3dbe4f88f6d94d628427b5c8d31c513da6064896b128e28443204f678c1e18f27b2c9471ec7293c3f44f618d4a18e27afce271ebb0d4471246238c4638aa0e1c07303b2070a7a6cf4d05793d6e427863c8ba3174409745278e5217242934f5992de27d653089f49eaf07e40be4f558fbe38927a9c6f11e9d3d463e08e2c9e9f1d3c3a582bf110a10fa7a6c3cb1c4d3d2e44287e89e930f2c76d4eff84d2050c77f4f478fbe3c444264f45872a21327a1c96f1e8329844c44f3f8d4a190279eca6703023cee4ad898e9e7321347194edb800a3b6a79bc181130a251c79aca110c793cce30388429e63047c18480ac8af715ec7154f2f930a3cb65358a4e9e5726f478181809db71f3c76d416b82d6387a794c8951c4d3c9e3e687f09e4b22144458439096e38d2723c6f11c8d3c8e7128f2182860d441e783349e3f14e43a54ef58e223bd278ec5d11c593c6e39886ce9e33185c30e86669e2f000c15f82d905761cc47174f158f9a1bc4789c94b145a1b3a788c7030e2e13c47154f0f896a0d441e784349e1b00143e883269e170c9c4c38f0994da26da783c6131e0b214c31e432f828609a41a883cf065d3c0e4ab898c9e0338cc38888dd109a1b8c3d0417182e2387a77fc7df066d3bf615d8efb92be3be653589a89def3bdc4d84eb187963ac277bc0c912e7255c4b94ef591ba1e82779c139067a0572778c2bf05753bbe16280889ddb1d5c3764eeb826e0cf41e383249dd30b9c7734e4f826a393a773c06f019d3b961e383209dc704d430881809da71b1c1e38ed29dc3007400d837107020ccc3ef8e329dbf0e040c24edd870205fa76dc33f06493b664d58ed794da25b276ac85310453b4e09c8ea49da3144c2b084f09d9f0afc15c4ecd85ce010c06480c50ac2080402bce2b00ae388275fcebf1c413b2e35188550c6d3b2653689aa9d8f1f7c1994ec584020b9c062416187960c920adc161000a056a761c4bb1c453b0639a87b70ed93afe0278e1c9d7b057c005808c9d7721444114eb9868605724acc95b12b11af634886bc9d6b13c42d98eb513e13ade4a28eb594d628126fbcdf71d6a37c44838d849d6b24144858d889bef37dc6f789091b0d3ace1978e249d630b1415d4eaf904e3ab653189f7948627da250c4a11c513aae39a87b70f39015602a8e209d5301b40064ea79d4e16bc2d88db49d4f2df42d58b6a9d2704e47494ea586ee0c9a751c4f11d4326ac74fca6d13e53a7607d80c89d370d341ab82aa9d33214440e4e978d8a0afc16c82bb00da386a74ac4a9111e101a749c3771d230f341934e8f8a1a156c30384e71c56134402985049d1b00cc73085411d1727bc046896992b625a2744c7110af21ee43cd47c78df61f1c450876c9d0f00cc09a8e8583920562741c14300553a063e38e2e9cff1f7c3764e7d910a1d4a73dc50d0e2e13440198e611c5e39dc7188e798dea390a73bc7d30df61bb273ac9e509b539ce01684e09ce300d42704e6f800e002c0c24e6d867a055a0c1c47313ae253c4c4817f82fe00240c1482190421b2c4124e6b910a1fa43f686f1068a39a671788a91c4d399e3838561008e13c2732c05309a2160c38985069cc71c0c3838e2b0b06134402985069cc300cc2a086f309bd397e36186c90ea5397636386cd0ea5396e1b8837f1c4a09a43ec8e5986b2050c1994e57872605240cb4e558f9a214c30988209ca71bd4728c53d09b539363ef8269066e0e647264e4f8c2205f2726c7df066e0cd41c4834f0555392e08885e89c930cfc1a28e251c3e09a40a1803d0055391e3e786ce9c8b010c000871709a2390c28385090ae6188c70e80451c41390e28684e09c83014c2b980ee9c7f129c0ff846e9c7b013c08b820901d9023e1e283c71c4a0e6c0a483368117022c001808e819b07fc065c0cb000e033271dc5390a8217a471cc1111c3538de379853b0e95) (q (ReplayFast.packedGroup 6 0x41ae3cb8ef505d61f22830c53910b128b638b81031c6a38b471787a50d46134429c81e71fda38947238a2d0c3a38c47ec836520c141a66988e0f1c2220dc4728e0ca0cf1f4c40690658dda20dc56650619c5a14643e98e350d46418433e854f0a6214bc7d8879705d61f24390872915f21bb2830d06120c719dc2a750618fa614c42978fb10f2e0bac3e4872110be203282fc6ed003a142a826c94713693f9e4c78fe70fd13d163ef8f449c8f1c5c0818e351c5e38947238e271122413471887d31086417642f86f304e74164139854ea0b338b428c8e351c5e1e9435186710cfa3734707852905421f22826c8910de2402c19f88570f9e40f64df87eb1fcf256c52c4e47820638d47168e2f0f4a1a8c29c81e7145a391c7184fe380ce14a2723ce2d0a321c5c3e9884d10860d940f385391ee6388c25a8e47090a121c7d8854f0ce219f47f14e4786ca079c3ff8438945b1bc47238fe710ae222c3e78947146e293c53d87550fd6245415f8339094a10d2081ce2d020628b481e90211c6638a41c0861302ea14e428c904d1c621bec450905904d20d643ec8e59101a21a41d68275209d41667198e290702184c00280011c4a416471383c71e1a26dc4a589871f7a061482dce2303f208047f4cfe91c39416629c8e330c2638a41c08519209a38c445086fb05b23b0281ece2d020638cc3098a2d207a396c718905790a614e428c8fcf20ab279c828c94b142618f281ec613207a41447125053800a000479e5051828609a429c8519209a38c41ac87d9066a3964242904f8e261edc39a8798a09b3b547e7904b94b6412653589e4a08f29844dc503d8c2640f4713800500020f2c7958f0ca07b14e425b88a9207a38941348351079e3c8421c87d903c2079c7188e231c363b540828a6712d2268a81ec8a90a721f4480b8ed5104638c4427836512761d8421f8033205f079c70d50178fa2001452d8a5d128e252c4af89b7202e0c8c7868e1b06720f140f38438945b38cc7178a2d1c520e048178e272072389481e90431c6141164b88a4313b1410e717902106b2050c13487d9066a0f147198e290702184c016800500023fbc70e8201030a261c4a589ab2083000c81fc731058e0aea81ec6130f9a214c76a86f1112a40ee7b28a5aa0730e04815502f9c6638a41c08613005a000c8178e2504d2050c1a88fc5130e26344a589571356299476a8e310fb20cd41e28731206f0aec15e82c905ce386c7f78e1ca05f38cc7148ffb8c261f441c080050006000439883cd1e1a26dc4dc894b129e261c52e89ad030a209c23382bc945b38bc29c8a2d1c4e40bc71290311cb638c43e68fcb9ff622541638fcaa06340c47174fb39f66261251ec953147940c63099033206238c281aca370e9540ce0a18269000a000c00083590fb20cd41e28731058e0aec78ccf19135540c63098fc6a05f38bc5168e2706fe40aa816c94b130e3f12815c0030e620b1c1e58f0d2053407c15d50279e122972516d0210c2600140008a2d1c4a09a41978f2106e21f6471881811f2a3b52516c1e7096e184c001837f145a38c41b288a5087210fc1e282bf1e1a26ec39890258576408e4a989ae945b3b545168a6d14b9040e08190218066386a80fc9b914c226b280ec84f0fd13ff644a86f10f9e3ff2441c7db0e6e220a80cd0191c39406e3ef8ff0a033014c38b84d10c3a16042855017800a0c9c19183c50672268c21c8105202b07847114e7f84d239fa809c3cb057540461e282baa01f0b243a74f8589863e140fe8e22a01b290c4dd500b800a1f3c19f8322a0131cc47fcc2c905753fce7128fed872a0cba762c003000203ec76249a3934610e27c2c4a50986388c352823c9e531e8c35085bc9e33252c4c381809c8f1f3c00283c5064e26fc7c2895b1469268e21b81c5057e022a081c7171c5a14e428c810306e2400c71886f51f9e27944f389eb128e252c4a9896b1456281c5098a55134638bc00180010f6e1cd43cc879705ca156c2c18e1d1ff2033c7118177040218f431c8e29109e1a8425d894093470dc47948e471c49216e3ef8717072a3bfc42683d907b63c6242cc6f30a323f3c4f289eb128e254c52a8ff282071c5c2688e2d02ea14e40818e310fa6217480188430c3a1eb471786fb0a9a1edc45087350dda203449c893b04ce09a41af86b909760e923d6c7170fa621744218607000a00047f686f31c5a146429c8e7484e714e4298852f1f621e5c17287a3058e3eda081c519006e1c5c471802f0006000437a8fcf13ca279c4f589471296254c4b589851346281c5098a551fe638bc3db87350f321e5c172855b0b0609cc70e8ff50192033c71180f7020607e410081df1c5212ec13186a10c8216cc42d88590f5a0a2c5238a6913493fce4c28717005a3f9c712826902861f7c7f78e1d201208047148395065e0ccc4228e270672213c7f95009800a00040bd4f2984d2050c3ef8333108a0ce41a8884f1e51401e13481430fbe0d44199500586720f1419250038fa621744225001840205f27ffc8951ffb0cfc3f84ffb928e28ac7c24ff98d4a04042de85b50f46156c3cb4ff789a200140008ff50302387430380530a113fd6002800103f605ea7f9c8950fe53fc60a1826906a20cd41ea83d70ccd3fbe268807100a63a0a7f6c9471fd726140c04fe980e20434029858301d9) (ReplayFast.packedGroup 6 0x203443488670bf20eb438c88590d2e18a24abc7d1078e209c8138ea4904b396c30988a10df60d947fd8e250fb23f14406898d109e255c53288249ff70d9472d861311421f4401988271c36297416c81e7129610f44db83c51e193e5e46080050002233c8328e331c4a184c72d87d11f2d2c4e70481031c5e2c4c71988d31c5240dc3ec8ffb1c4940de7178e3311a638a481b8e272072410c71250379cb6184c016800306ca3fec712826902860cd47e283c5130e252c39889ab206d41963ec8359028609a472c84890669417e1b8837720ba389282bce291c4a389c1e383df15853bb642e87d306ca22944064e099c5a38c458989959c66184c82b495d92ba2652703c2691c492c4e46681028eaf3fbc71243f78a1a3f3a139c9ab14da2752081ce2d02ea040c71a827320f21bec7028e27158238cc30988551cb61d5c589868f0d1a1cd47038d2d1c16230c71487130f2e1e843b0875f090a323470483f71ab5381e38987f71a57134482f4b139c6a38cc42a86fb0d461cd47038e351c6621542688d2b162e2c4a695c4d11a562c4a703c7cb0fb2208c7128a5d129626dc700c3cb1e1934ae1338269159a0edc1d547579c6a38b43518fd90eae17c43144b138e261bb23abce351c66215437d84d11c0634ac5898e01076e1d5c3fa88730e1e1bb2560c6fb1c5a38d435184d10e2e1f4c5608845108618747ec8e07110a1d5c3af8eed1cee2c544768b1a9c0f1f4c37d907b0e6a39dc58b88e516352b063e987171c0a1bec7168e350d461344430885f1c0e187441b8fd920ba3894833907b0eae1d7c4008e7720ca2c545608b1b06ee23d418a8e2915ca2b5c23b8798a0cf38d439a8e7704ca099c58d88e711d62c54572830d0556068c26741d983b2386a703c85f0e2e38d426890671c0e1a3c837c50320de142a703c7171c0d419e7ec87171c6a381e2688e2d10be1a8c8334e058df638b471a86a302ea22bc1b2907d1c66184c42a8e5b1c0a381c7018e151c26203469985f1118623ac36e86e30c5238a46ca869508f61e82703d07d1c66184c71a8e5b1c0a0d944578e2d0d4605d470085f10c52192432a85510a32079c16c843d087e0f0443982950e56348423a83ac9c0b0d9445786710d6e1b0432a81e10aa20b64130843e9c0338d47038d2b1c0a239c1db8e010e4e21ca83ec365115e1bec7168e350d46134438b87d3101a218442f80331c36079c16c843f087a41f430e8fd920cf419c83fc7351ced41f638b84d102ea213442c8475074a1cd473f486f86e20e041bf832f9c520cbc712486b90d60a9c437507b96321cd43764eed907a20dc58b8eed1c2541e6081889fa0f238b2441c3d3113e220a83cce351c62215c83bc6a30a72418628c8fcf07d7279c4a58a130c8109ce081827306e20fac72d8e330e2e391c7e5505d84d239627e5ce351c5e389c44887170fa641744224e479cb638cc1b887d3108a401c71283771c52217c2fd90610a9d24560768e1c87db217c83043eb84e60dc40818e351c5a38bc3d286a3005a05d472383ed1c520e041bb8e331c4a1c5c3ef8fef1dfe21344228e1d0c3a0fac1008fd9186a06f411143ed820638c4717827306e214e41f68e3306fe1f34712832f1f96389a1f6ce351c5e38c4445885706e238b43d286a30a721c5c83b8e2707da38943ef8f451dfe211430e83db07d63f6445b8e0e87db222c37887cf067e1fac5278a5114a6251c4a5894f136a29f451d8edb122a0fb47e450779c6a38bc718888b10ae1bc471685391fda38943e790749c8f38d47178e311116215c71687a50d46391c5168e1307d6383a83ac5191f9e41ce3f4907193d6290c52a43eb8e4e1f2414f887484e7040c71a82731c520fac719861310aa230c8298824a0b3050c71243eb84e6040c016817507d6405e80b9020a063413451b50178e2e38bc7168e350d46134480b8e271122416430e8fd90cee38a471a8e27095238bc4488e2d0f4a153c33088bb2062383c6cb835f061a131a82cc7d30e2e1344426884310c2217c82c88590a9e0e9403a852f1d06140c837c04d0a51405e3e987171c5a38d435184d106ca405c30e8fd920c619f42a7853120ca21148348295054e1be473f83a4a0d3134483388070dd9419e71685191fc62be2832c7d30ffa4192831ce2d1c6a1a8c83190319c6a38b471787a520d214c47d8906706061be43e450178fa61c5c268884d1086218442f8859074a17ec401854f0a6239fa42cc4d1052609e4294850887d7040c7168e2f0a7238c442c8e351c5e38c44458e2d0f4a1a8c72383eb145b19c435b86550aa90fae71a8e3110ae384c7078d35076e28b2139c1031c6a09cc71983eb202e389a1f5c8550c2638b471787a50d46001444890311c4a1f444118a5b14ba251c4a58a7b136e245419183eb1e19405e29c8e351c5a1a8c71787a51c66184c7e38e3102ea14647908e25202e19f42a786550cb63f64314906b9c6a38cc42a8dbf1a5638047018729076e21ca790c2690fb23c8280bc8550c261f444118a5b202e251c25a8a111fa2388a7b6cf6d130909ce1399020a0c314c4297906a9c8f19f42aa8661116928b6393887484e738bc71690611c621f4c1398269072a3962139c103145a389c38b8e470c3a3f64139867d117641b6330854e84e738bc3798e2d0a3238d444887a50d4641a46e6872904e5))) (q (ReplayFast.packedGroup 6 0x1b2c36181e71e963cf21adce2f020605d429c893f0a9e19c433f835a927f1c0c26886550cb614bc29886290f7a41ba1adc4b71c66184c7188fc5203a2214813893f127a0d6c3de8870885738ac21585391c5a38c47178e351116040c36586c310ae1b243d29066885738c47178e2b020638b42158e27112a14e47c286c90d863f527f5c947136a3d227dbca6114a510ae2158e311c56040c3818ff50ce241e4338810306e2401c71283771c523fac25b8e2f0d961b0c0028e2d0a723fdc32a86b903c214648308fcf109e279449d89470f4626d44ab90051f6d25d64ad89749fef19c42a74ff59c5638c42158ff50cfa3fdc32d85fc9fef19f42a74ff582060dc48038e2506ee38a47f584b71c5a14e449e884f20c13ede21d849b057e0b947db4feb896e1c0c3508feb0f4624fc33e90749fd738b471786c90d8614e47f5888520513fae71686a51c46078435084b71c5e14e44ab893d0b730ce442785b89f5326ec16490248b731b2c36185191f9e12ee83887ee885738c471581030e063fac2158e27097619c48408fa8897738c471381030b7212ec33e906d117912ee71788950e0634d47d487a3127224fc41b84bb1fba38a470e8201049630e27d4ce2f112a1b2436185390e9628dc4a389b5201638943ef86c90d861d2c51d894f14a628dc4a389850e061b2c3f4884f1086181c7e245b99c6238bc713889502061c0c00180011c5a14e471185b90cfa22f4330887b0aaa3fdc3d187970f32156c2c182e51c3a3fd40fd8fa89ff7254c4b84ff7912a1b24361802d20d21d2c0808a371c3a251c7f789b5201638922dcce230e061b2436181751a6a0ed40d7806700c63fdc6e68b8b130a16bc4a39034885738ac0818feb0e0614e421586710b7241e43388e2f0e0638b47fd90818f4641d27fdc4c303c21b2c002853912ae0ce41a88ffb1c4941e649790758a9e14c6298852f0f2d40a63a58f859476253c4f48f969ee71b2c3648005000610fc21c82bf078a3d9681483268b7313447168e230d72187434785030a1a3dca215ce2f020600b471685391eca38a483e8f3d0b72130c2158e2320f626144a389991f0a03dc08281011283386c70e8071015916e629c8e2d1c5e38a483e8f3d110a1b2c361901d20f6388c83c80f70b721e8c4a085391c5a213c83a45b98e061b2436184d1000a00043a58a391296281c2de85b90a1a156c281907f8c0e060280ec6cb0d921b0c4c28947146e293c3a587a3203a250283ec1c503c2079c7118e1b03fa41ec0828989046e253c4ce4f3d8d9600b40028f3d0986388c83d8985130e251c4a58999136e3e1408281011c3638747f78e911c493cf636586c3000a24f4813884f06720d4479e8e24a0f70014000903983fa05ea7b2ce2f02061b2c36486c3000a14e425b8fed1c4a40e4442867d20ee3d9442789410f461d2c51b8947136a0c8c1938339078a3efe21a8e2f0d9214e4361874b146e251c4c28e2d1f26388c83c80a31f7d41e6002800104c640f60fc817a9f271b2c00286c90d861d2c51b8947136a0c9c4c290691fea03dc0828e1d1f26386a7b2cfed1c4a1b2c361903d06723d9283bc67d110a38bc3818e2d0a7207840f38e231c36155408285310a5e41a43d18796a0d31c0c36486c30e9628dc51c8947129626145038ff70a1a16f27b2cf6520d140f636586c3000a40f41914f2d9e5a26d2834c53920be3f227b2cfed1c4a001415f8435078a0c9c7b289b4a0cf417c3a55039896e38bc0818e2d127e1e8c81c867f03ce3efe70d85550e061b0c29c8fb105ca3efa81cc4b71fda389436580050a72409c81bc3391ff70c8c4da894713ca3e5a7f5ce2f0d921b0c00280011ff6389c44a9037146e419c4a386311fd540de44a85391fa93fee71686a51c4638bc29c81e1098640e47fd85391c5e38b43528e23098640e435086cb0d8640da7fdc33906a23fec71250678d961b0c82fca3b2087253c52987e8a0731a8436486c3000a00044278631128224f40c087a3110a263c3a5895b148140de813888520e9409e49f87a312ad3fee36586c3000a3cf619189b3936a251c52787ee92af1b243618003087e10e47a782bf078a290444fc2bb104b256c4d94103800a000408188c1104a38d444f8f3d113e255c08188251c1238b471a86a309a205d438b87d31d4b12241b8905d1c4a0ddc46ec8dd1c5112263e986fb1c6a3a947f18e27091238a425487351cee39fc1338acd15ca0ecc1d244898fa63a947f18e2720ca389439a8e77159a12241e58ad69fc71bec457836510193a964278ea520fd255e44f8103104a38d446080050002255c79ece330c26215472d8f3d1041255e44f8103104a1f4c489c8dd1c52417c71a8e2d1c5e1e9470486a3118214e47f18e27112212a44898a7d129628e47fd86ef12ad3f8e71a8e2d1c5e1e9470486a31ff61b4c37c80330a32386c8138fe31b91409e0f383650fa61c5c7168e350d461f24166830d20d210fa7fdc7d30e2e134433b854f0a6214bc3768d2b10822b327cbc5191f9d3a9658b88331599243671a8e3110ae38b435188c1121938263488fd8913f209444f4b1390ae41dc716498d905220ec699490d8a7238bc3d286f11116243453e894b1472255e398874a904b040c46081751c122c4c37d88a11f2e38a44668e330c26396c4128e2712ae38941ac87d920ba) (q (ReplayFast.packedGroup 6 0x251c4f88945007a387c01c8ec7205715c42944ec78e4a14347158ec70a45235e71988d71c5140a601e90278df61802812c1c502b1408609a8605808a0032300c6050c96180280ec5f10c013b1e2ad8ec703cf1b54368804700de13c40068707026a04dc7198e211c4a0e6c42440b5805a00d405a81e71c3d405e39287290edd1dd62f885fc8ee3134434d86970a0507de71382d91c3504b638f87290f3104a609682a1025107be0fb865103dd12c63ba86d30ee112be00980210159039625782830961037e07280df0055403e1b8837720b209a27fbc6111fee38aa027c04f00e200aa425c6db0dc6210a423c8470dba212a805c7c10f2d40162b985069fef134430386130a161c5e38b8e329feb1bcc2a0900e9fdf156c27780471d8f15e470e426986ee0e047128e3304d23b1a2fac2690bea1f8c1994fed833206742624feb8c9e192438888e097670f0449084c6973b1f644064b999fd62e645d9844f17392e66228845317313fae5de8bb108ce2e6a7e5c1bd090e0f8a7e2c29d05460b727dfc29b05420b727dec3b503593e16134814d036e0cd2576caef15da1bb27aec8f11c3223dc70648f1921223c47084ea58b8e1ada747c0b51c3538164da8a6b138d380647488e71b912c4e0fc821504163874711806b01f2031a560c6c5122701b415d48a9860a133a244ce8f1c390d460a6814f0ccd050e3a588850e9e0afc0f184c31e9e0ca421d41039c560d4426881030e06050c37d88a91c661cd44ab8e250912389c72d86c30a72244c700495784d21f6437649139c5a14644ab89b4915338b408181430912389c4548e350d461c0c26881750fa62b047048ea491531bec28c86cb0d921b0c29c88a1115238cc3098e5b1d82244c4698e29057e000c29c83c9132b0aec49fc9571351244e15f8003209e0b9415c902d135522a645086fb000a1f4c42e880d06720d6426d8e2513ca16e61e58947136a0c92244ce2d02861464081870309a216e471a8e050d46230470484891c66184c72d88551042213652d89470fbf284431b448986ca22bc0ba87d309120dc482e80331c4a386c1bb82d903ce38a421f8479087916e645786fb1d820b6481041439c5a38c40a18994896f03240f0c96d129626ac15c41439c62050c5898e348287233408187031c5a14e40f08371096e389c4268e2906ee389413481430fbe0ccc2dc8844909b38b429c90210a8a153442d85191f9e38947f589e4896f07841b881030d9638b445490071c4a0ddc71484b72042001429c82d903ce10fc21d85191f9e0ce41e289ef07da0c920f0ce2d03c2389c4268e29204200b400280010a7214647e789e5128e26144da900b1c4a3fbc7f28e1c909b38b481085390a8a153442d85191f9e38944f783ed2015078608186cb1c5a244c714902103c222a429c82d90a323f3c4f28947130a41ec71184c3109a3d7421f49139152040c3658e2d096e3fb47129021109b001429c82d903ce40dc21f43ed92b626fa1a8ce2b1c5a05d471783510a320fb44268e330c26396c4898e351c121a8c3d2906b0d2e18a4325865b0a9d244e081884d1c660fb44698e290c2638b428c86c30a7224fa426c3ed0fa6244c46683ec8f5b0afc3a743ed9c5a38bc08186c90d860014000853907da389c3d68e350f4a22443a58a37128e26144268e330c26396c0c0484d9c5a38bc3d68e350f4a146429c86a302061b2436183ed1c4e22443a58a391296284c38181750fa63e141b8884d108a3ebe3038f93909e18fa7c2c02d202e14e47168e2f1c6a1e9436486c31c4e22443a58a37128e26d436580051f960e547128e4787960c9a3d6c7ad1c660fb47138e2f1cb6184c81590331c491eb63d68e2e921b099c37647ad82061c0c80183710f590fb6081870307da0dc472d8e332006391a1f6ce2d02061b0c29c83ed1c66184c4868e3510aa1a8c28c84db1ee718dc7a5c9e71d8b29b4509490d82060fb471986131c5a146436181750a722434714893f927e3b144c28957928e39d249fc6770ab124364528365096e24fc7908e251ee619fc0f3855487db00b40ba890d202e19dc7f68e251c5a243471a86a306ca040c26883ed110a41dc4ab86b70caa153a4abc9571c690fb61f681e70ab1255e36580051c5e38b43d286c90a721b0c3a58a37128e26d419383c50d463e4c71184b51f7d0fb67f68e250fa60d943818f73096a1b042a783ed20c6210a486c7ad1c5d0d6e25b8e2886a338bc71581030a7238c41a8890d12ae389c44a86cb0d921b0c4668e3310a60d6a4abc8c11c62255c719861310a621bc82988209e7b1a8431d4957919a24320f0c1e120fa1a94711442ba09a27921a8ce311c5e38ac0818539085638cc429835112ae389a4c4c3c52081255e36586c3112a1b241add05f1fa90d467188e3310a6184c71781030d921b0c716853910de0d4471a86a30f4a222c3a58a391296284c31d43519c6238bc0818e2d0a720d6c71483510ce219fc33e8f3c86a338a40818e3310a6184c717870309a238b40ba853913121a8483e8f4b0caa196c29785310c521e8c49b8931125e142c4ab8d2d00b20d441d74f4b9c5238cc42986130aaa3b144c28947142218ea762cfbd20b63eba4c4c1031c66214c3098e2f0e0638b40ba85391f8a26244a7896f1e96386c2aa8ec50caa196c70e86291fb93d2e4c28947149e) (ReplayFast.packedGroup 6 0x27944a38a2b13e226a405286d5007e00e400a801300221e8c3908153022238cc3838e671c3a03bc0768303087a1bec40588031c5e14ec3c282f505e60aac39889530d9e0b1c3e88e271c4a12fc21b83d5066624f40a183870d26087221ec721007e1edc3804111807a3d3400880a501521b4436a803d0bfe17c44668842815319ec33b80b2811f00b43778ec7002e1b4400785071c56044404780a713ce252c50980a90daa00f401c843d0bce17ac33b86a10d6a17fc28885f1174e18e4710860f1c6621241c781b0887b1f04047422da00638ca053c51109c1023e3ae86fb1c5e202c37c822d022202a40528ec7002e1b4400785071c561bbc01e8e1f007e00e40168013002238d404785eb0bca1e8c29c80a709c627944f48947129e25144c28a3b0f8a178471081350eaa389c21f843d08ee38a45a18e23097a0aac8318e1d05e603ba2f0c6ef1016179429c84e313ce252c50986f90daa1b442f047558dde22441638754975310fc71345e18bca19dc2f58e350bfe144432e865f0be22ea43538e230f8a17844248e33179721547b345e18bc22f260c582628bc317841d984c7055610f41cb83e69753372c6e6885511fa38cc6b68849071e0e8c7c1408f9c6a1d7440586f9045a04440528ec7002e1b4400785071c561bbc01e803f0072004c350866f0bfe144473986530be2279c35d894b14262e9c710808f1c52082c0cb82610bc21f141758310974f3fdc31c408f8dde144473989e71296284c4f2894713a61a8436a86d30da200540098011001e38f470e825704c2093431c80b3087e065c30785d91c4e0dc4719879705ce12a404788c108d52dee3988fd6968704d402481fd02f609a61b882688ebb00f430045e1873a0e2c155422d807a2d0a088c0a51d8e005c368800f0a0e38ac01e8039013202740918111024208b42f0875d1687201c30049378f9e04dc1a189278fe23cb419247b994d625123aece230da61b4470f84b10eba1ee47138927097e06c2493c6d30da21e5c3cd8481099a0a4417b47b9896238bc0e587b91c6a22445ed8bab0e8e2f3a3dcc9270f2d1d767178e1f0eba10fc71381cb0a222e945e48745178d1d764058600845b3b1c04e85e30f7208b223cc8451c6508b60908e23007a387c01f8ec7014a02a404c809d045a072c71385e302a61c8401c870110161d7421f44778da61b4423b84790f411d761df81b0845b178c0a987c10f7238d4717822d0d4e2f5a16cc4791c5108b611688fb174e1d245e5422d97521d245e641538e42201c3ac8700815300f47a640a59d8e005c368800f0a0e38ac377803f005a0afc04d80a905b238bc3ae8e2d0bce1c8438088031d8e0b6401f809b0152003c01686ef002e1b442838e2b057e38bc3ae8e2d0bce1c8438088070bca00f481680a502a6420c84289370d6a2d0c6c18e2317a208b45bd5085813602a42f2803d1c6a19bc2ff85110ca636e435d88fd04c235a2841c5111b752d0e36a86d11246210c3078e3282a73b1c16c803f013602a4007802d0dde005c36885071c560afc717875d1c5a179c39087011016029436a85111c5e1cc401e8e1f005a13844f28947128a26a48418e1d20c642045a181531639420e717873112a5420603780c10571254e00a80130022003c07782f505ca38a415b83c5079a41ba3aec50f0a7613846d28b6913d216744a783fd94761cc43a742d98152026c15f80170da2003c2838e2b0dde00f470f802d00221bec16c875d1c62389c2f38e491c5a143c27089e513d6251c4a989a913a625fc52a83fd1b4a2dac2d48db687fb1bbc36986d10ac238743cb879b01da0bd446082e503f238a41e482b5056e11bc00586cd02be0ff43f8502da05a41a68138e2e9d4f3a9c6db50538b3216346d5502d8be217fc288866f0bca38b429d8da91b4a166c5b44ec78da200f401c8017001e14343928ec7013602a4829901d205a14a437d90690bd238bc3d187c11c6a181c15f86ef005a13844f4894f1476279c4a58a130c7a18e447d87310e9941f60fc8914a0f7210c7195079909238ca829c0390e4a40ac8295077867a0c92833c70709e140de39882b69d8f00f439286d10072005c0078ec70cee40dc2df9066a0eb17c42ff506f866a389281bc725007214a281ac6d30da21e62763c72500723b1c2944f4d90061802763c03d1d8e1802285c50b1c553b1e37d8e2f206e003c00b8039007a1b443928ec720d240d417286ef005a143427089e5128e26a43988f4d078a0af4037906e9e9b1bec71787311016201c0078017007200f436887251d8e41a481a82e50dde00b428684e113ca251c4d489450daa387c00a8013066a389409b8f4d0a1638ac831906f9c3a1e147255063808e01bc0064f4d807a17c483185ff1c9619ec70e843d00de3d32836c6a70c7141ae3e886cea0d319bc833c5ff0a4a17c4285500ba01638d281bcec70e4a1b4c3688039002e003c3cb903720c700f401c80110be217fc294867b0bbe02ca245c48b1c51418623b8e28a0bb0e1c1cb82aaa05740ac292505b8da61b443d050538e4a1b4401c8017001e40da81ac7250da200e400b800f1d8e40d481bc50b0a4940d676387250da60044368803d007217c42ff85290cf602cc2ef879aa06710f47134ec78e4a00e4763902d89ee1492763c725007e40a438088030dde00b428684e113ca)))) (q (q (ReplayFast.packedGroup 6 0x387471e8e2c90e31f9440788709b0738cc7138e4d1c49148e27285890a451c063f2873f0e01149627285248a3f1624272851e8a53162429445038a0638aa2f5c5eb1c591c363868e328e231c4471947178e2e38aa387c70f1c551c4e3898e2a97b738cc7158e451c591f4e71887d31c65079e0f38e3297af3d5471948dd91ba38ca311ce210c4638ca1d0ce211c520e8471943d59c4e0f5471243499c4e0d2471243879c420e1c71243959c6638a41ca8e24879f389c71283cf1c512f467af8e1e979f416470f4bcd9c52388472b8e248ed71dac71744b1896238ba3b7c76f1c5d17a62f48e2c974f387470d8e4b1c592dc670e8e3b1c59179e2f38e2c8b87170c71645c18b8238b22e2c5c51c5916fe2df8e2c8bb317647164097812e386a2a6ce1b0a9a38ba2a3ce2f0a8e38b2055c0ab1c351d9e3b38e2e8ec71d8c71745d78bae38b22aac07b0e7e16242aa455980f61cfc2c48558813b027470d45459c5e151470d45439c36150c716454f8e7e16242a7454b9c5e386c2a58e2c8bab175471645d38ba638b2171c73f00f60fa417142e180f61cfc1f482e08a4313942c4852096d738bc70e8e331d1238b219ac7d9002a004c1e283c9066a0d4c7134b698ae6256c7154b43912a3c9a4c2c0490a22393c4c1c4e1209226124adc5110c1e0e6a4a9c1352071253e2ad85711c561c1c30a84f487230e441c282aa92970b94075c0eb1c390e261c483990555178609b8343124a17840af494794d625e249cc3b106dd04463248110924b04dc3e78343064521260ae884392b6260a3adc323136a251c0c8c97902b9029619c834302a5023e004815c805b40a404780a50ae238ac49287071c6600fc3ad86ef0daa1b4401689391092210c0c888dc9273181c288839b89c21af47f74191811e02942b88e2b124a1c1c71985791c3a011c01f875b0ab600f470f802d032201bc17380cf12da252c4a49063204204dc0f3ce21073638920c8c55b0dde080471081910a2213844f28947128a27c40f34925811e02942b88e2b0af23874023855b0dde00b448dc5110ea9234e24a88e10cca087a422c9e509c5065e0cb8e209023138435e84ec9017064471047c1927238d23aec06f05791d6e40187230e011d56270874189e21af67c489e48bc341344bc44bf80de0ae21edce2507b638a2199c13502b206047ef897882a70ccc712410d808a04d4054c1fb02f902967168519011e02647178e2d0a763b1c368803d002e003c0528e2b0a1217c425e8da91e9a02a430085ff0d4a1a8c403880b0cf6388c71a8daf19f22efc2018e2709861e0c4a140a98a763d3425e85f11b5236c46d688ef1c6a18042ff86a5100e202c33d8e231b5e24f467c8bbf0986100c71340a5811e026401686ef1c5e38b429d84e313ce252c50389e5128e28ac4f8855b1d8e1b54368803d09ca043405280ed1b5216cc71a8153097a3d3405444bd8cde41d20a9c8cd1232247c7198daf1b5a1c1c3a084ed10221b3a086c08f013200b43778e2f1c5a14ec27189e71296281c2ad8ec70daa1b4401e803f01ee026c2db8c710f4a1d1471a8daf0cf2201c38086030e46194c32d85f10b0e02a406e80db11a6246c65e8c151c52113c6b340a5811e02647178e2d0a763b1c0528b690b6236aa052c08f013200b43778e2f1c5a14ec27189e5128e27c42ad8ec70daa1b4401f8011001e1c8438088030f061e1c0528e1d01d602a430384ed09de1c1c0248e331c42064c42240a99b6236b44218da7102a38ca052c0471cce13bc7998e32813319dc297854e811f3b1c368803f002e003c2838e2b011e38b428780991c6a043405286a1097a12fc75380a902a61f246dd830d120635a225fce2d1c6a12f471787a5002e1b4400785071c5600442b0859b1c3a2dc4077872105da1f2225ec4bd0b3216342cd8b690eb62dc225ec6a116d63a9c2d3875b1b49029604c8e350dde00b476380170da2003c2838e2b011e38b428784e113ce252c503803d014a38742b080ed20d110fe1c48e2481db14ec7d040a98e421bdc6db87a51c5d029676380170da2003c2838e2b011e38b42878099021a004405280a9087e03b434986b688ef1d6c3e4443f9c5a005c368800f0a0e38ac0088db516de15842ce85911c3a37246d480ef0e421d6c18187c88223194c301410d807a3b1c00b86d1001e141c715808f1c5a143c04c809d0222158470e810f0da6043421f8721204e1f2221fce351c5a388c3548797087a36a42c78dc8887b19bc35e4111887a38b204ccec7002e1b4400785071c56023c716850f007a044404e8099087b369429d90688133044404e80990dde00b476380170da2003c2838e2b011e38b428784e113ce252c5098a070da6158470e810d1c4610f48298797119a38cc3078638887b03dc3d187b71c5e14ec5df85bd046208a46b38c15124a03643d04143826a012430a8fba82231b443698111028638cc4668796828700f4300800f1d8e005c36885071c561bbc016808f1c5a143c27089e5128e27c47338e1d0e0e044451589d31352029437d86f9100e202c7178011001e03b40fc80ef05ca1bbc36a86d30da200fc01c801500260bb43cb82f505e6230471482ab0e62254c36782c70fa2389c71284bf086e0ccc1e2837108e50446377802d1d8e005c368800f0a0e38ac0478e2d0a1e13844f4894f1476) (q (ReplayFast.packedGroup 6 0xc4c1f483e487bf0c4c1f4844107bd398e7318e1c85df38a41778e1c9d373b847124e5b9c3e396c7184e419c5638747208e2c85bf01ec39f82de916b238c39f87e5116922de47183e90fca1cfc45b47398e7238ba39bc7371c5d1cd639a8e2e9d2f389c74b8e2e9cf738cc73d8e2a899f238c1f48225099d11f623e8e28885310a471344118822389a266c8e3044a11042664933926638d249ac9351c69109e2138e26881f103c7134483890638a2263c8e308820fa42634245848a388a125c24b1c45094e1298e22897338a425c8e348967389c2598e289243248471a4415882a389a262c22508820fa426244c991c6089422083e90991132e471844107d20894265442d885a389a130c2611c45096e12d8e22896b389c71184b51c51104e2098e2688ff11fc714492d925a38d2240c4811c51098e1318e228bdb17b471645e38bc638b22f2c5e51c59250e4a18e34919b38d44668e32915738d44558e26914f38bc4538e348f7b1ef471a491d923a38d2494c9291c69130e71a8e230986389a42ece351c66217471848a19c6a38bc4508e30914738d44518e3090c738d44318e32919f38a471a88cf1c651ede71a87b71c5d3a2671a8ec31c510d6e71a835b1c4d39a67348e349d0338d47408e2c9cd73d4471a4499893238a207ac0f51c391876715861d1c6523464688e3491b7236c719461f9c56187c71042179c42085c70e46219c42188471948df91be38a2357ce230d5e38b2107ce23041e38722bac5751c591ab671a86ad1c59154e03d85890e7e154a315c175101e139431548bf91c61f941f4873f117d22ee471873f07d222ea45ec73f07d21f9445e455780f61cfc2ab455180f616242a8425984b2388a06cc0d91c39035606a8e1c849f093c71142498492388a12ec25d1c45097e12f8e22824f02e403d8225024d04be1128589017204ba098c07b0b1208940984129844a01ec2c480b9025104ae05c858900f604aa2e7c5cf1c59046e711811b1c35044e71181131c39172e2e58e2c8147028c70d40938126386a2efc5df1c5904867118e2d0242386a71cce1d1c7238b208ece1b023a38b204ac0951c35034e0698e1c893b127471444a3894638a20f9c07b07d208940f943e387d211041f143e788820c4c1f343dd862611041f483dc83eb054403d83e903e907c61f48151044a07c21f0c44107d20c4c1f0457d8afa38722c2c5851c3913e627c8e2a81d303a470e457f8afe38aa2c3c0b909ca16242c340db81b6387206bc0d71c3903860708e1c81bb037470e40e781ce387227fc4ff1c5513de27b8e2a8ae338ac2b88e2c89f713ec71545839c56160c70e456f9c3a15bc71645739c5638b42b98e1c8b0338ac2c08e1c8aef38b42bb8e1c81df03bc70e4337866e3892198c3311c49127e24f8e289ccb38d47558e2e81e303c470e47ff8ffe38c22ffc1510bfd05b60b68e1e82cb059470f47fb8ff638c2403c8071c61200e4018e308bf7387c2fd8e3082e705cc70f46018fca054430045f99c3e17e4718460382a21f9430145fd8fca17f2404c8091c61211e4238e328a1314247154841908238ca41ec83d1c6520b64168e32906720cc719483b907638ca1c7ce33071e38821d4c80f02ea0c4c22083a8892b1254714443f887e38ca0cac1951c410e9e407844106260e9a1d5c80f02ea0c4c1d543af82ea11044078313075d0ca61948e2488eb11d4714432d865a38921c2ce29070a38921c6ce33071a38a21c5ce29071638821c9ce291c420e4c7124487890e38a21ccce33073238921cfce33073e38a2248c4911c5112162428e288927124c714447b88f638a249dc93b1c69395e7358e349c9b38ac7328e1c821738740858e1a841b38a4711820d1c390bd671482f51c3915e670e85791c5901460288e1c8097012c70e40539c3a014c71545058a0a38aa1d6c441101e05d41d641af82ea08940d743a582ea110418983a486d30c4c1f4815106d1069e112817502a2069a0d8c22502a206c20d5c175044a05440d541ad82ea05440d6436d86260fa43f2815106d90b6e03d83e905b5130671384c11c450bb61768e1c822b388c08a8e1c85d70bac71447c58f8a38b208fce23023e386a092ce23024a38b208cce2d02323872087ce1b021e3872091ce1b024638b2174ce2905d2387249ec93d1c6920364068e309c9738d47608e2e887710ec71344398872389a21bc4371c4d1db63b68e2e8ee71dcc71747698ed238ba3b0c7611c5d027e04f8e1a859b389c1668e1a85ab389c16a8e2e859f38bc1678e2685a338bc1688e1a85a7389c1698e1a85af386c16b8e2e83ef07dc71742dd8e7e0fa416e434f9c4a0d3c71343559c4a0d5470f43599c4a387c1ac8e3086a7389c71883531c4939167188e9b1c490cae1958e248697387c1a58e2486d70c4c3f283e906d505be0b78e1e900b2014718441b8836389a217c42f1c4d10c62188e26884b1094713436f87d205443f2836e8833106471343659c62389c1b28e1e86c3389c1b08e1e8847108c7134417882e389a0b3c1671c3d069670f81a51c4509061208e2284af095c71141df9c46387c0ef8e1a8333388470f81991c4538f67118fdb1c35090e1218e2284ab095471141e39c4e386c0f18e229c77389c80a8e1e8d6738b43598e228d6b38d471186b51c59045e7118e1d022e38b26d6ce231c42) (ReplayFast.packedGroup 6 0x3f2a2c4c8e3044a0fa445440b59c4e02d470d443d844a238c2c4843c8e7f1cfc1f48fc49f7f0fa439f8fbe9faf38841f484411fda387a23bc8e30b1211da06fc0df1c39013e7108e1d009e386a7e9ce2d1c3a40147154fc39fde38b25cece31173a38923bac7e50ee912be2578e1a81331cfc2c48098897b054425e4fc182a241d27ddc7e502a240725d9c3e908822eca7a6c1511e993a964718ea49cff402c71649a39346389a4abce2512ae38c271ace251cfe38ca0a2c1451c3d34ae6958e2a845b38c41168e3490df389c4378e1e9f73387c7138ff11c49216e7128e291c5638cc42d8e1e9f43387c7198e252036389a7cece271c3e38a47f98e329f1b387c7128e33200e389a790ce1f1c4e38947188f211c5103ce0798e329eff38ac717904f1c693dae7e98e2c9ecf38d47198e2d1f8238723abce1d1c3e386c3ab8e2a9ebf38ac7ee8e1c9eab386c7158fe91c4528b671990191c5501ee03d873f0b12238c51648839c5238bc71388831c653d4e7128e1f1c6241947144e0991c61624704435186a238927a8c8e30b123f624c6c98d1c653d167198e291e8a38927a7ce1f1c4e38c47f18e2e90b3162442c8e2a9ddb389c7188e331c3e3bb471a431388820fa418990569e23387c7e18e228207387c2c481028387387c0e18e1a8ba3089405c85d08a4f3c4471944e589ca149a780cf011c513bfe70f8e251dfe38ca7a3ce351c4e38bc7dc8e229d07387c7418e249e63388c7988e1a9e6708947198e2902ea3e72793ce231c3e386c7c68e1c9deb38a477a8e329e4b3d3c7134f239ea6389a78bce291e4a389a787ce251e8e38ca770ce231c3e38a47128f0f1c4d3b1e7138e1f1e4638a2197ce27065e387a761ce1b1e2e389a360c22511c61624360424d849a388a123c2471c4509461288e228417388c714820b1c4108567108e29042a3872104ce231c42082470e46b791c6162435b46bb91c6089435d46bf844a238c2c486be91c3238c407844111c1087611281750882087235cc2250b121ae2111c175088202e4111421b844a05d405c821a844308940ba844101720882358ce2d0d6238d2491c9231c69246648c8e34891f123c71442119c42084470e42139c52084c71042059c46081471042079c46081c70e48c99c66232471a48cb919638d246ac8d51c65236646c8e2880e701cc70d407980f2387203bc0771c3901d603a8e1a87af389c1eb8e2487b338a41ec8e2487a338a41e88e2687a738a41e98e26892f125c714448d891a38a2071c0e31c3903460688e1c8c3738cc30d8e208327064c710483f907e38ca41cc8391c6520c64188e328c33388430c8e2a831b0634710462589ca203c3124629901e05d4314462782ea1394313462d89ca05d4407862c8c2f38ac30b8e328937126c71448758fca238c43a486d91c6203c3f2886c90e7238c4078872923f247c71a492b925638d2498c9311c6920d641a8e32906f20dc719482f905e38ca435c7e5101e238c435482b905638ca414c8291c6539667128e1f1cb238c23eac7d51c611f5e3eb8e309003200471847f98ff238c23fbc7f71c61219671988651c690d7e70f835f1c610d76713835d1c610d36718834d1c4921a671888691c69218671988611c610d8e71883631c4d0d9e71883671c3d0d5e71283571c6101060208e1e807f00fc70d42f7888202e417b41d79c46075c70d41d983b2387a0edce1f03b6389a0f4ce1f03d2386a20ec41d1c4d079671181e51c3507b671381ed1c3507ae70f81eb1c4d077671381dd1c3505a60b48e1e8123024470d4917922e38d2497c92f1c69226671a88991c5d22e647187e507d222e244ece27113a38c244dce31113638ba456ce2f115a38c23fac7f51c6110862108e26914b389c71a88a51c6122c671888b11c4d22ce71388b31c5d10ce2198e26915f389c71788af1c61107e20f8e26816f02dc70d40b38166386a056c0ad1c3502c60588e1a8f8f38c471a8e2f0f8e38b20a7c14f1c4905360a68e248283050470f4187830e38820a5c14b1c41051e0a38e20827f388409f8e1e829338840a48e24886b10d4713421f844a02e4220821e843308940ba80b9088208620f7c15100f60fa411281ee8317062c71041a19c420684711419d9c3e0674710418f831e38820c4c1891c41058e0b18e1e835305d40a8822503510e5e71083971c490e76714839d1c410e8e71983a31c410bce1798e1c85e30bc471448679c6a219c718485f9c62217c71941a39c3e068c711419f9c46067c71040398072386a0cdce1f0336388201dc03b1c3d146e715851b1c59171e2e38e2c8bbb177471645db8bb638b273bce2f1c6239dc71947dd8fba38ca3edc7db1c651f863f08e248fc71f8c71247d99c621f6471247b58f6a38ba3afc75f1c5d1f2647185890e7e1f222e4c5c91c5917362e68e2c8f7f1efc71647fd8ffa38c23acc7591c5d1be637c8e308dff1bfc71846fb9c621bec71747658eca38ba37bc6f71c5d1bf637e8e2e815f02bc70d4ec19c3e40bc71340a18142386a2a4ce2d0a92386a724ce491c3500f670f803d1c35026e04d8e1a80e338740388e1a8f871f0c71a47bb8f7638ba755cf6b1c6915b62b68e2c9d4f3dfc71644fd89fa38aa280c5011c551c6638c8e2a8a3b38b428e8e2a80b30164715404d809a38aa283c5071c5513462688e2a87cb))) (q (q (ReplayFast.packedGroup 6 0x3e3c632869b1c5a13da03ec5c303a20a1c03e85c7119a3e3a03ec28718d60e0c03e8c5f0c6a1a0e25e8c66870707440b5816d17461a0c62f863518ce17042e783828d072e8c0e885bf0b960e0e6308b2d010202da143c07d10ba20c4143422b831a06641158bde850f170c0e882870b823e4433e8774850f170c27f85f104ff19e42fe407d8b8607446328fed18d601f462f862f1f0901f66328fed18d621741e185c318d207442e385bf0b96019c6338c6109fe2cb43418669122e0bec63790030d56288c5138a75149627144bb8a4900fa315413f87b31fe618040cc427f83a20a1c13f8289021202045d1824102d62f7c0d68465070501f66338c610cd207443418067165a400c3558a27149625dc17d837112b60a24084808100fa2e8c0b581ad0bc2079a801c22f036205ac5d1495b8cd21a0c4ad86aa9fe7019c0d6816b02da150405b4fed83a218cc3188fec946b28d43674fed98ce171c62f4f8598ce170449584fe92b7289c5258a490f61170e4ad8f85125207442e685c30b923c747f68ff182d605bc3434fed965a319c1e18c5f0c5e31947f485f11fda098c33d85fe9fdf0cf40a94fed98c22cb4120818d174606b40408039016d3fa6117822b17462f7c0b581ab03193e160e885c90b9a256c62f8c670e4e38963178c65078621cc43a88310ffe38946374e1d90ea1ffa4adc1d10b9a319c6358f851cd517ce40b8c548b4b012427a41d183a217cc2d28c5e8be717cc0e88c610b3e168c633825f165917ce0e88c610d4a319c70e8fc50c921a3c631858b0b22317c59680670e520c3c4ad8523025e28b20e8c5f318ca07440318aa51fd231ac318863318ce317c338825f0d721484294868f01e61c7c2854feb8cfa1552069c0d701a600aa7f4c1d11fd219f47f58c670be631943178fcb18bd3fae12f86c112553fa67f58fe90d0d3fae0e880f70a72071412a80a101162584536899b0d4a08fa7f4c3c30be631940e880631f96317c3178c6704be06c40b74fcb8e5624c22f9c1d100c63f2c63185f318ce164c2cc8c5f102a31a2497c187035a059a343cc6d125e2e8a2f9c6710d1a1ae412f41d1965a07447e5868683a32cb40e88c670b5a16c42f9493180ce14a20e8c67103a224c47f1c52f0aa124c65968aa518c6165c2ce8c5f18d2019c394852301e6216e389850a83a32cb40e8868798c6165c2ce85f398be24c463441d18ce23194596868f0a5e1ae47a8824d04ae2f7c5d181b30d0e17cc63485af18be14847f18199007a05dc30980ad18aa01c405e8201188e233442d848518de315c46383cb14f225740e84fe3965a19c4297868f1ea217cc63485af18be019c2a785290e4a18044508e4a9fbb1f5c71745f38d1e1dfc2f94fdb801e00640564fd9841a03aa2d2cc61126231a42d285a918ce2cb470e825e9793018c294493180ce2052497cbc918a5205639485288be7319435b8815125e24c44918c6d18d641ec2f987d30c061f9c0b78c529f97146462f84f70a43147c15485209f8b19bc35c4fbd97be08a45d14f8591de1e0c6374e33944228fa718c8a1127511de3908476929f317c6318aa5129e3192717c7d50ccd1ebe33c86030ffd0a0e14182870f611eae3158627118e1a641008bde850b1eac14287ae9c5b17c43124e299d7e01441d64e2591d231b2711c13f007a013a70ecc6918c213fc2c7867318c61a3c35c4e1b929200324c9ce6b0bd51e7e5518495091e31541bf83368f3b003474f89488a031e7c36d879c89ff31a46308c6d0e8612c2079c0f300a6015c026899318d613fc63286130c661c5c62f866f1c3613ec6318e2103f638743498bde89ff03cc0298057009a13fc280868d18c619bc2f886291c363874710c24d04be2f7c05f8b2c9c3b07ec0d786bb17be0ed41dd82210436314c4678f33037a08b45eb833f0869386e12b81a902d5264e079805300ae013400c800f078606bc126825f04ae2f7c59680ad174602fc07d808118c6170463040f380ae0134633899318ca18bc3188c5f18d61cac1e181ad02d605bc5d18c5301e621d43ff8c6d1793100c5d440f398ce264c6328057009a18c463583c3035a05ac30980f29327319c5e48c630d0a015c026850109fa317c2c9863518d60f0c2f881af035a05ac0b78ba318a619b470d86290c921dc434c8c6f17be06cc70e86ab144a29c44c981d3080631b42fe87fe9c3b23a443587ff18d9386e63384fd18be18d463583c3106231bc70d88e911e631b463487ff0e4e21d270dcc6700ae013431a8c6b078606b40b580f380a6003c6338bc900ae016402e8865035e2174431816f01e624a43db8c6d112a2ea2079c8cd0e2e2a8c7c880f30f2e19e436982710bfa0aac329865f06020bac1118262979313fc27d8b6998ca18bc62f495b8d721b04347868d18c631942c78c69102b248c4988c6f102a31aa2e8c30f0ba1253e2738502927328844f648e38d1a189219ace31066a3892469ce1d16d238b2407c95b1c590e2671983891c491f967118bc91c410fa64a78e2c872338a41c88e2482a30fa43f28151127100b60168e1a8737389482e8e2082231f940a88110844b0e6c71640b991c6089440780b911a538ae7c28e249c3f403c70f45f58bea3892425c84b1c65110647184411fd51dc63b88e2a9c4f405c7174b139c422c4c714417582ea05447de48a987d2) (ReplayFast.packedGroup 6 0x1aae52189ea8d13078c059468783ee1dca341c021015d19b62b884f909ee1bac79c869b119a1a8c3198acc8cd71f3c37a87ef149e29545358a43136a27ac1918669800a1382322c6fb0ed518d634786338cde1ada318c8cd108d05a633b855082c705a40b1802a8acf1fac52783cb14d626d4190456594ea29ca27fc0670361122674484a08707184402484ee84ab3ce483d8187876e041e395887481e7041c632818718ce03cc084807d18c60744318862f0d4e31ac62f81a10e5621cc43a8833100a1ffc343825504822cb45ef80bf1d7e36b40108196830f03cc084807d18c60744348866f0d76097c12b8e21070612242e98c5e820f03cc0848697020e3f040cc86bb0d4e319a083c0f3021219bc33d867918ce31b434388fb18d620c4435880481e7042455180f31232245c6338c6b0c62319433c85f1020e202c0c384ff0c0622943fd88091fde314a27fc10901e62464633891718d618c4632895b020f0424079891918ce245c635863118ca17c434b86790c5221044678c551f8205bc70f40f381e631ac08481d1020e319c49184ff0ba618cc62f422b809606ba083c0f318d6074435086350c62250c62f8c650baa177c7f883830cf63f02079c07d154a159462f862d01e6216c2b28c5f03a2042448f891d09fe0f0c03385d7165a319c08381b1035e08aa083c56518be0744084891f123a13fc39583c3106221c4636862d01e631a42eb8b2d05f6019c633866b00fa318c34286ab144628945138a7514e2292c4fe8a6f12ee041c1318687031a24bc3fc879f070206b462a83a906b1041e0e88b2d00fa318c0e2824117be02fc48a8567020e01a43228e8d112d18b603385c38e5614922b2c10900fa318c2b284e718ca1a5c71688308acb14343d941098cd2042462f85c318ce159431a8c6a8acb159408485c318ce01f40e883c30c5a17ac031878f036206bc0b5818d1f7918b60848c5f00fa318c4948683078615942e18c671fd23fc459680630361159608485c300fa07442b282490bd619a473545658212317c2e18c6718de18b4084856510f6170c03e81d10cda17ac7c78f910bc6048441a867d1cfe14c42ab87348cdb0744735456597be04242e18c6f03a219a42b2846708ca311c3c78e6b18aa3e3c1db8275075a202a2b2c6690212170c03e81d10f1e39ac2f58f910bc6048412a85650cfa2e8c0cc81cf05122292334c10918be170c6338c6f0c5b074447988ef18d231ac3df8e248acb170c6338255174619b40e88117021201f46318c6f0d121aac5118a7513fa29cc3c788c50c8a15943d585f38ca618b2295ca6b14561b3a144c5f10c0504262e18c6718de01f463181d115462a9408488f311d223bc6348c6d18d617542ef8729165a0e0c35383c3048221d44398bdf0fea1ff438880bf0dda1dec07841098b86319c0e88e6b1f1e17cc2eb8b2d00ce0f0c80181d10b8617cc2eb8b2d1cd63e4403e850118de318c084824117be02fc17a845f18ae21f421081b707c504260e885c30be6019c7358f8f18d2175c59682fb1f2219f43958c6700fa318c6378689174619b43558a23144e29d452589fd12ee292414287b10512042429285570a5615922f9c5c303a239ac03e8c6918ce318c637868918c217a433485f302421aac5138a4b1492201e2a082848e371b2c3f445f380fa074473585c30bd2019428083011f1e31bc38d8ba30be606d40db8bdf18ae117c17a83c3024e06c40ec471b8b8607447358f8f18ce31bc03e822917be0f0c0d7818b031a3154632881b0e221e5c3718f388be701f40e88e6b0b8617a4032850106023e3c3958533154617cc5ef83c3036205c40b4827105560bc40ff82f28be701f40e88e6b0b8617a40328501060231847c7872b1f2231a46318c6f0d12036409385f31452293453c82850e36087c32986570d021ffc3d788bd1d811c6e03e8c630d12122c462887718ad17ce2968a010a4a15922e1c07d18c631bc34481d10b861ad435688070ba6176c2ee8c6109fe31a459683830a5a24ac17d8c6b0a021c6c3d88a4514ea27f45398569017e2f7c0da821f092217cc46346338c66319425e8ff0900f201c62f487b98be01f46318c65129e139c38b4383965a0e0c63045c383a2170c63485db0f7e1e3c3d9868d10f631ac42a88570fa61c442f88479138b189c405487b8f1e1a3441f87ff0cde201435d82570d0d20fe1e18874900f14443d9c07d154a03cc38985068f1f317c03e8c630d0731944a784e70e25170e63788e718da23b463587ff00fa1e8c63788e718da19cc4768c6b10d61c443cb887b116a1cd2299c6d10da61e5a143c78f0f121bb203ec07d0b8631a41438c6b0a66319c47f88f3078631b463787ff10d621d4418872b16d114ce03e81d10b82173c347866f0d763184596825707072e8c04080b38166004405b428780fa170c63481d115462a9447c8fed11da241442a885718da31946378c670fa619e440386950be220fc43c85c10b9e1aec3768c61165a095c2998ba30cce020403980b280fb0a1c62f807d18d618cc1c186350d06319203ec28718be01f43d9892b18ce18bc63286950be21ebc314895b82d606347de81988f670a1c62f85c303a213fc7f885c10cee319c3178fc118c90a1e2e181d10b7e13fc03e828718d60f0c39588710ffd0a1e0e885c718ce01f42e1884f0c62)) (q (ReplayFast.packedGroup 6 0x26fe2ad89be9f7b01c40584f85859a0aaa76bce691c953b1607b80fb03c612ba16ac2cf05aa0aaa739c2e7056938b63988a2499db19c435c40b782ca0dc4286893105460aa414a80b70742079c0c5842b0332160c097810105ee07fc1738b1e937f16d4080858292e31a9429d8fcf13ce29b450385b502023d7a05bc9310e521cac1538295055225c437a816506e214340d78ced0f9e04e41d288cf1d1224ec7c7888504ae097c05b8323064e0ce419f83c51cd210d429d82bf1f9e27a45308a3b1f9102de3e786f5137626fc52189dd13d629647e78e530fe214e429d8e73016e0cfc0fb4ced92621c940b284f909ee13442ad850d072a33b471a4e258ab624d4070802a9c4307dc0564ced9ebe1cd402282010a7601bc1738fcf019e3ddc4f2497182ca0dc427c84f70ab633b45eb81e7072a095446089711ebd33ce3278cf18cba17f2676c6a310ae1bd40b283710ab614343e7866b067e019c3208529142e284c3948a4314da282c4f58a5101da3f3c72987e90a7207dc44284b099d719bc752492393ce248c2db45678f9e0cfc447856696d300f45b44c6f807a3a0a634c6771fc525c67038045040201bc17380cf12de25c45308a43129a276423983c5079231a48378bd118d700d48104c6982662f3c01a800c98cb06f40dd4c61876a0e9262fc201008a04e41e6806f05ce0c9c0678ed7136d31561b082d304e1314e1b082d3086907060198e51038218125dac2d105ae0aaa5d1c099015d2da676081f71d1d2a965048aa394c227a426d47fb86b63e3a302c06b0c0905e602282010fd905960b284f909ee1fec83c8bd702f21f4c09b8013002a19b453cc50d123d29be10a81968ff705e403087fa8cdb0d0c5eb80a489071f3c1a187ee82f3059401a850d14de1bd427089e714da284c4f28a6b128a120c09a866d09f213dc48f834317ae41e4427872b0c7a05e4006806f126215ca537c165090604d427c84f70ab61f4c42d9079109e1cac4308a6f0a3a06b2539c1f7096129be01a850d0a521a8c03286411422285c5098a6b148629b44d48a0b13d625ec07684dd09c205740ac85390a7a1b140e280b7015e0afc0fb806914a70fcc15d4a49868627f2513cec512f5289603782e7057920fe41f8a5693fb00d437a84bb09c1246653089e8890713e427b80671232120c0a4813302ca14344fe4a238d46130a4fec7d30686247e01a86f502ba1ece27086ab12fd120e0b284fb09ee13440cb87b30056247c070848312ef019c1e181b0923f13ec27b819700ce082c126824b123e256e3fd8846929f26dc4de8a6d144225b44c080cf0002057248fc66d123e1f4c4148571119a1e54351885719ba11246ca491f89f213dc48cd0790ff71cac81547b389ee13ec033819702ca13e470386eb1e7241e41e181b10412082c10282e7079a06ec3ca8aa8837722041f341658cda13e427d84f709a2156c28681651f1a15c448c8377027e065c0cc86a50ff61ecc42d893501c200ac37583cd1e7241e448f8ad7037a0f9a070c69d01c206ec10f49358d4a00f429e81051ca624ce2da892f9246279a3fdc4f709f619b40b28f8d12320ddc09f857103321a940cb869d00ce067427c86bf09561fec83c87d310ae3d7c6ca8101099a0c2c5c4491991ba2462496ca39124729b4503492194c22854320491d80c214a248cc4f7108e1cac4988570922f3b0405747b9801a07063dc89e482cb13e427d84f709a205947038bd71cb22f3c77f8f3920f2054c440872b077a21d446781c102e63a0a3f6ce5100d603ec4f38ed7018d16e677c89e4846316e452741658cda08c41bb84f702ca120e46e884682cb059427c84f709060f0c3f644838cda08c41bb88dc8463059427c84fb09ee04fc0cb8199033a1a7435384ad04621fb4247848311920f2c6a048c98d7e171a3f6c8471e721cac43a87d2846312b434e83c7099208c410f858284631a9c32881bd0d7635020b2c4f709f2216c3368919109e21941188377119e3ce437581648a6b0b941e282bf056d059609c833f0f9e13ec268850d00ce06bc7448165078a0c944db89bf14da27745098a590c821fbc3f686a10de222143db8f9082cb0cfc3e7849d093607e410682e5008a05b429a8165005514d62ad8069019e25bc53086f514a61fba118c91909ee13e442d87b309f604fc0cb8917119e3ce437186d50dd61f741e582130d3a066409f83e5067e13ec2688921123a05bc0b6816b00562ed429a82310cce19bc4644921925a24cc49a88c90d4a16fc3b5889502de33ca48bc4f709f604fc0cc81971232219427c885b067e1ecc1e38917094e2474490892d126624d47eb8f3911920a5c18286e30daa1a941b5876d0b7e33c4679874319d924760b78cea923313dc27c885b067e1ecc33684fb20f2211c3ee869b119e0ddc1e3813f032e066448b89190ae6087c32885fc92331a947e288c8922f06f41f048c982de33ba44bc6d51e7121ee0dd802a838307041f148778cde17f242dc7d310ba41e241fc15d103728844c047fb8e5614a23fac95100191ece46487db1e711eae0068327201a25423c7c0770ccd19b6033866d0ae213dc294872b0c6110ae37a8035124a10ac270466d8cda15c427c84f70f1e3ce483c872b09a21e7c43a8803050d1e7e15285288f1f15c4351878f0fa6215c699872b107d1e3e34786330ae1) (ReplayFast.packedGroup 6 0xafc777c06f1ce53896457880c90333f7437647f789a2025c39a84f90df6255c27b8f5f016e156c3fb853d006603ec0358819006614f437d850d00ce066429486a50e5216d45038a6d12c2022404382bf039a2546457876c903301ac3e88139008a0dfc302c605129225144a88a6d14d6290c4b6895f1376032404482ad064d1fde26880970e6a13e437d89570afe13dc7af80b70ab61fdc40c8b85970a14a442c82a507552e1614a82a70755206626884f709f613e47af857f0af6025c39a86fb10321bb403387350a520a8c3948d5b03321a9408086b9025e2a0a40cc13f007a1bac3ea87d7005601cc2fd86668fef1cd437d89570fa220641bf861318be2b2c37687f71a5a215475587b711421f0449d8d5b0d723a2240cc067033214a4352810105461cac394812f1ab61ae45a48b8510322e226adc8ad0a9a1912675c33908691e7e0ec81e90ccd11ee0cb80e1033110ae1bc8139008a080430980c71e86061204bc4f709f23d7c27d855b0a1a10ac3cf847b012d31ae21d8435110a30c619c87f088f71bd401a84e113ca29ac4a28bd3072611ea5e9c06f18d50fbe70383ee88f71bd401a84e113ca29ac4b58e07179a05240fc820b020201bc0638009123e0fbe19c8345079e3aca04bc79f08561bd42bd857f09ee13e47af80b709f613442ad850d012e0e4c02283ef0a7a00cc07d806b1ca21fb44f481fb14c2258c0448087057e07141628ee087df1e7c21584d109ee13ec05b84f91ebe15fc2bd809707261cd442990210c2633ac75587b70f32389423d8485186224ec6c78d5b03f639a41f781df17a5025e37a850d065e025c29e803301f601ac72889e914c2258c7774097979e381c37a87cd0e6a143463788531fe6184c81687ef0fd20ce4442888f02a61edc36a876d012e1daa816d05114a140a670383db0fc20cda3cfc0b70f9a13dc27c8f5f0ab614344298bf10c021e7a5f8c6f50a7a00cc07d806b1ca2279c4f489eb14da29845218a0712c629542da808701121fbc3f486a30d4a071415f833908062214511c4c317511e7e3cf842b0afe13dc27c8f5f016e13ec2688a2318de184c5f850218e560edc4384bf1840201cc11182e7203a2fc2511c0b710a60dc437a87cd0ab61434810803513fa138419c834513ca279c4f581f714d629b4521896b13a6284c52a87e9110a0b9c81381ff03c62ea45118640a04f032c08081e3175240cc25283c508d1408605b885300ce062c0cc8529020207fc151872b025e2c9a80ec27505ee0a7c1d6501b83c62ea23cfc0b70afe13dc27c8f5f10a61e7c300901a8f3f0e043cf4ff39c0e14340a4901b13fa019c19c8345014a14a475981f707ae1f8c71383d50a9a199a7f8c1c9010d19ae17380ca88571bd42bf84f709f23d7c05b850d085600cc72889e513d629ac521894514aa18143354e25892a12443cc466b8dea214c241901a8857389439a857f09ee13e47af80b70a1a3fc41b8842b10a619ac19c833f03ee3b047f9861319d60d6c7348ba899d7061c3518ceb1c053fce0fb8067033214a4352810105461cac39487251c4e04bc3b6854d1fe62e227f8c7cd1ebe14347f8837f10a6292480dc067033214a4352810105461cac0978fc517113fc67af850d08563fc43cfc8530c2634b4395879f10e13fc6033819910a614a408082a30e5604bc5a54e25816e1f3427b84f91ebe156c28683790856317c71280671d6f0ed42948295074d389605b84fb09ee1344286813f00ce06640cb88530a5238943958ace816f02dc2b84789914a130c4a1417983c606c4760416585723ed43a640b782ca1e241ca81e71c0e02dc27c84f709a2156c2868f5f154a1bcc0bc84d109f202dc3c48e07154a1bcc29d8165072a079c27b8f5f040201143e984fb0ab614347f8803509be2794535896b1dd12a9639a8e768f13160c55280b702ca13e427b855b00d603ec3c483a1008a04e4805850d0d463ada80cc2eb0f313ade29e8033001a3adc2da4ab3918241ea491ca6b13520b2439883cd05751e2655280fb016e059427c84f709a2156c286853d0f121cac42e88590a521a8c15080650b6a282453089e91cc21cd473b82e705ee29fa3c4c7d320f614f407d855b201e1e243ca8ab31cc21e944914ab38a7a39dc1738c6915652a965528582a02f19dc2a7500b8fa62174467907a954b2a9405b87d309f213dc46e8fcb20f52c1e3478f50941b28845064aa5816e059427c84f70ab615fc8078b071ea214e480786a30a1a402c3798aa501d940561e68e2ca017403c35184d10e6a402c1738e770a52216455c82a105ed40361738cda960f403429d8b071261403e3e9885d119a41ea583c0b70fa613e427b84d10e561ca4392907b119a0a1c3d28b06a01b02dc27c84f709a224c4805c7350fa61bec376826705461cac39482f720f6235437d8e7720160f34173876d15520f7c457500b9cee07dc1e682e707be2aa2803c8af096102de05b85709fe300f47f8500585a60b341c4460582721812772c7cf067e3b92801c1ff01f2032a7f2c0451fc93fce35b8e689fc301a47f04ff19c0e2f3c741806905ce1cc4067896d14da26ac51283c507922f448374fa9878a0c9c3988fa89f0b31547c24fef823e0aaa758c06d1d613fb613282aa9fd326b4823832691af0a3c14f83a49107235c4414fc9876a06ba7e0c8850e95))))) (q (q (q (ReplayFast.packedGroup 6 0x1492736c1371cd9423e3e8861506fe209a846c5f10c4d422e7038153066e0ce41e2840a91a700d44694bcd9d7e2f324acc959001928e65368a3889f313e4367508992fa29844e54e9f9d3e26da843c6f31cc215041658e3393da38cc3a94f8b8c1e41ac7c584ec928f251c4f850858d4e066248bc071007a245a841c6f31cc215044f68e330e953c9e01e8f26a0eb019c292506980921e741c1506584d60da282ec2a5054e149282cc03d0f3e02ba82bc2a105461492829c0351de54146307881d1d5a13b2827c3c706ee0c7a736c1cb1cd94126392870d0dd93ade0188eb6a073148404b502f91421f0204bc0970ae140b60fc849ca04f194c2fe502193de3fa64b48088979b08545e64a1994ca288450c863c94b729ac52d4fdd854e06b27ecc345123d3d0e71e8fd89e231a9431f4eb7867a073c0ab49d394d6274a72cc2a70a51159e42885669c5f12d424f4d23826e00c47424c69867a05825e9ce891f2126fe1e589ad208e0c924dac33902b925c642a86a31c1913ee7448f8e89f3298451744f7a08e275a215c6711fc508de4508644816f1a84320409789f213dc2868f5f012e10ac05b86f3006a13844f28a6b128a2f4a05bc0b7029225c4215809709ee13e47af84fb0a1a14ec379803509c227944f38a6b14da26a450389bf046e267c1c942378292065c4cf820a816f143427b84f9016e025c2158971046e3d7c3e883711369288e01586ed00e6288a5f8c6eb1fba01cc01549e9857e40ca4dac1370ab614ec379803509c227944f389e914d629b453089b5140e258c1938323137e3e8c1e28339067a22942618439038a078c07d8b8580d6021a5a3c84f10aa3aac744893c92c329b44b04a238e76199a505c7d106f226561e68fe91c5908de215809709ee13e47af80b70ab6143429d86f3006a13844f289e714d629b44d48a07137e3e8c11b820b1d563a24244849d05ca0f14398875c92e3180421547f789321e5424e442b812e15fc27b84f91ebe02dc27d850d12e210ac50584d1179e1cc4637806906b2381c3ec906f078a396429d86f314461fdc79082c71329288e379853b1c0e1f6472c8bcf072624fc4cf4a0b81f601ac29f855b1cc200cc4f389e914da298450389631f4626fc0448f11057e0b2c1b288a5144510ae21580b7012e13dc27c850d170a282a4d1c33913460d92505c53b1416279c5368a07033226fe35289be94171bcc26d442b92e2025c27b84f9016e13ec2868f5f0856184c72d853b0132348a215c13f032e06640fc86a500de04042ad853b0de610ac4df4971812e13dc27c8f5f016e156c28687cd10a625c2244ceab091127ae77c8a4e937319cc35b49a387960c824b8c6f10a7625c47e78bf103be27944f389eb14d629b452189a9140e29547d187e90fde221444a833909862ea421c82bf078a1cc403782ba933f1f647038731144a0f141e4835320dd263e111814d037a0cda4c0c1bd043d08de1bc823692d7381c3ec8e5883b3077c0ec821a819b040406647f7807a3a0c039853b04020b9c111901d01322fb2215ca05141229ac530896b13d2031c1d3c00109bd08de37983cd1c5a26b453089b913d23c3426f414b8202051e0fd80c6812f13dc27c8f5f016e13442ad850d0e6a025c37d89570fa21fdc0a380fb00d6052c1bf842b131d052e27b84f91ebe051c03580fb0fee02dc26880970e6a1bec4ab87d10af615fc27d855b0a1a08dc0a5837113020a4c15283a7131d260626884f709f613e42bf857b0e6a025c3fb81471ebe03ec035823702960dc405b86fb12ae1f442ad850d1302263e01881370a7a13744f289e713d229ac5368a61136a281c4b18323064e16d419c833d078a1a9445784b51345260626884f709f613e42bf857b0e6a025c3fb81471ebe03ec035823702961bec4ab8eb7016d052e01886fb0a1a065c0a58067115a14a429e872909ba1db44f482bf14c2258c044423789f21cd426880970df6255c286855b09ee3d7c3fb8147046e062c4c0423783f200c403580fb026e1cd41058e2f0d4a072429c8237133a267c5308a4312fa282c4b281570b76021419e87a3057e401a4c0c067016e134404b873509f21bec4ab837909ee3d7c0a380fb0a5214f4151812b18d22d1a0a3c4d1012e1cd427c86fb12ae1fdc09b80b70fa213dc7af850d028e01141bf86130302263c4c389dd14da286c4db8323064e0ce419e83c5115e07dc8198e4b03c6216642a8fd0828f019c0a3885907160dc43fb80b709a2025c39a84f90df6255c3e886fb12ae04dc28685290e5206c44c08323064e0ce419e83c5115e07dc0f19032930300d409b89bb137a290c51089eb130213740ae8539067a253e457864490b3051c26880970e6a13e437d8957016e13dc1da83a7052a21620a3c7f709a2025c39a84f90df6255c2bd857f09ee3d7c05b84fb0ab6253c7a18197028e052c3278d5b1fe61e0c3c381f707ca128a7a1c20b00ce14a415381b0929f1bec4ab81370fa20de47a1819703f201bc17383cd064e26dc4a78a6d06720cf44b689d5115e07dc8134e2f80d603ec0fc820b0392021c4af896114d629b44b58a07019616dc2da82e50f461aa41d7ceab0f310ea61d48291075d052e0138147029638bc3764ff38df622b42a687729e871bec4ab8027028e052c1e686ed064e1f544dd8667148622b42a689af0ee6) (q (ReplayFast.packedGroup 6 0xb2c7464a4393e240e42df85c90df61cd45214a4b812e156c45690991496011c286896b072a079c1c1820114c327ec4ba8ee894bf3e242778607128a41e409a81e694a322448458a3309520e4a525d0390b9216fc04b855b0a1a4264023870709e227cc4f189f11cc21bec39a894f14873a8c3b74a31810a28c40434a33881210341e2833920dd28c615f85390edd287e29e84dc93e340e450f871113e222b43ec80970a1a1bcc5188035044a181c30881e70c5a41e2518c9f10de640e450f80972132011c456850d0ab625ac1b8839503ce08043088383044a27ec00290c294530f1471683ce944308047274a1f8ab6143404b9099008e183c27789f31d921c1c4f888ad0fb21bcc29085750ada27742fc85fb1f720d643ec8bcf20de0f1437990410ea9277601a880e93b727744ed49d193ba27424d0c9dd13410036510800c93f328844fc46cf94861b3a3faca430fe92536530894c8bdf29842f74a1594c228524beca6112f9283e5308a5e940329b470d49e794da29424f1ca6d13cd272653689c892f729b44bd494594d625124cbc9e3132d27065148a008517292c145495594d225524d3ca7113811b3e51886ce934b28cc3674647943e191a2f7ca0f0bdd0a2e4d3828a92ab2694145400d92aa00324a6c94d001925164a2800c8c1b0afc0fb806d0d8a0ae2305c0570a111826304860d00ae181c3058a758e2e142628480970a15287653a8a1d0c8d3e1601e8f8497e31ba45f84fa99f520f3a7b2c2c91ec9206603c88189f171c1c7c5498f9c0e263a3adc1370eb5261601a8984a18f04d40ac50bda17a250a7abcf570429268e4d18358933f40544cf4fe19fc201c205cc69f01713c5e44a8f1696e314ec5b849a9809226a2343c6fb0d0d423e383908e91931a3c4644c55808231521f7c34307dd314e7608c529d8b040476250c18e222a92770ce3b1dc12dae39a8b6a9ecf23347b340b5806602d2189c3131c0d3f4e2688fd29feb1cc47fa4ea58d1e3a92478c90711e1393e0248e4e9ca714647294ed1808e3b42807cbd72181070e388900e828305040e143379c0e0cda759ce071d650cc6703833082a7381c0a94757807a1d5a272c4e5012d3a6e1bb8e9a866b0f3419a4ec79c0e3b1a284c4d10a11142e268850a8a0b13442824c6380fa318a138c26504e109f6133827c8a6f134c29b450789a2141a837ce0720dd140e2688502a18b1c4c7af50c39e760612860c711072a42d285fce0720de054c1e2837108d542be44088e0a0c714ec379803509bd27c645687350df640e42df85cb0b9215d42b686451ab6226c4f887111c6a13542ff8ea897973dc427849f18a1a025c2ad9099008e1c1c27889f114d6284481c85bf179608da817c53909b940ae35484ad047d271646e8f38936f0dc4023838309e20e84365899493571f447c887c106b6213c1bc8822935304e41bf8615030108de3db82368d0f22bc34348ad812e4264023855b0a1a22b44d48711119a2174807860709de27cc53689ab136e271429085c90f822294809c2c700de1cc480949c58f6e40ba4dbc0970a42171a4d4c8ad012e156c28687070a4216fc2e482370de61cc47c542378e6a08da456c8ad0e56019c81548ad812e148485788ad136e1bcc38887d32132011c2ad850d135204dc01a8755044a1b2c303861120f20e841b889949353025c290856d0aea172c2df90af115a26dc37987110fa6426428685f90bf627140198e61044a2794303861114d641e41d089a9202927163888ea911aa11e44e2907a9f7f0bac15549b7812e14842df85c9129d22b604b90990a1a22b437989b7026e00d427089e514d6251483149b7915a025c29085cb0b7e171c82e90570a1a26dc395902b11221cc41638fbf210e02cc0ef86a7095a133c63349b7915a025c29090af0fa6426428689b6a17b36746cb89051b3d26de388855b00de1cc41e582c7057642f44d58a6d13e627547e1860720f241ec1b883a111820b9c254846a915b426439a80970a4217242df86fb0ede01bc15f80470ab614341e588ad135e26dc09b9076915b1cd404b85210b9216fc37d876f0c8a22b444d856d0aea172c75185f91d53199c03990589d471cd404b85210b7e415c75482db053640aa4dbc6cd0d963a8c15d49af936e26ec5368a4313e626bc27886c9057542f609c90b7070627cc53689ab136e0aec85dc6cd064d42e63658326a03f01bc39883cb058e0aec80f831ea16f1c441b88377216b237423c50b38e521f22858c6950d3641ea4a7c735129d42be04b850d0ab64264023870709e221543078f70a15b1cac43950ab918223d47ae4c69826e31a23c7c6ed00561cec3c750a990fa22ea853c8dd0f31429646e82f50f3100a633e88ba804f1c4401380291549428e1648912a14301b4046509f9186207a3a8c7a50ea1427644d88ad0ccd426e18382daa13340e42bc4f57826a3d5a7b2c73100da0f347b250978dd600aa40cc023004a01dc40c49659486259284ac10501153aa6151829d05b6389a4a4c9f314da25247544f1b84ce1c5413e4ee380923b8a515ca6b14563c6a835cebf042a0bd40754a2f931606024f6c6f30e620f2c8358a33145e288453089ed135a424e82084de9dbf080476f509183f605fa589c0970ab60e845899093032e1cac8485093812e156c1d08b1320f2065c386909180be) (ReplayFast.packedGroup 6 0x3edc45b87f103ce3ffa88bc895222d1d76735850105ca430c3ae48b78a223d0448c8669136d162644a88d5119a22dc2c44989808e144437a84f313e627ec76489e31e76138400289b703ce262477f512d8a2209fc01e8bcf1c0e01c4027822b18dd09fe26a827f15fd21de3888735220a215c35384ad10ee38d437b8875201e13246b8487789aa21dc57d512b8a721792894c1210165449e44a87e8a24b0dc476a50dd8c1e4372890c8530dea088428887070c1e18f45089121142d448e5278a5522433e243558a4b949613ca29bc6a10c6d088638985030a0e17c402b85fd0c9218a210cc2210cb2086203ac0750a6d447e29c84e2a23b0d2c1aa82aa921f223c25687e913ce29f448789110f461a842f1511b8dee1ed439651198ec21d9c3964e5d8d56295448c8a3b112a39743f85117917e162288acbd7179e0d2c21fc43f02a5444e26d91118d7a13ca577c4d30a9e14ec577510f870207f40c2510d8cca088a4c9c6b5132516261638588a1c7143c2b090e2a2170bd42804589895a31f42c48d72a21338e4883cea70a96179a882c7350e221edc4668796a207015c4058504a2033f7c0bf50ff935a0ae287ec2bf0a721d4a87dc1fb0c7605f435086a7000a39ac27185390bc543e629d8f96a1ef28544b750f58e6a1edc7558796a1e7283c4eb50f180e22452877c2e521db07e407850eb85ea03c245fc8bf0c9e22da64ac4ad192a16246cf50e98dba1e5a873c2f521cb3aac73250e38a76369444a8dbb0cfa153c33088bca1c30b1c3a650dd8c0e184c02b8504a1b73dec0bf4fd58e623f52868cbcf10ea0edc1a58152a14f233473f50a58cae1974313508d858e05927ffc33902a53f863d083030f2d3c4e3d187a5119a14ca4eeca7113e505863e7833f02c1172638890a4820f22b404b850d0ab61bd408380330b9213844f788431e26381c7f08049029214844ee8ffe9fe304147f84fff83ce023e336808e9fc300cc0368a5f8dea13844f28f8909e21c1c5eb86cb0e06381c4f7895914be04cc09a884f03ce19b44fe4f138a1a22b437a8107006643442e4480f8e0e13b22e4c107006622b437a80970a1a17245e78521101e08945eb86111e1f079c0b7815294db01ac07c8a6c9d733aac27d4e9fa0de121c0a9414780d603e40a34b2180da0b1486182ba8b93041c01988ad0dea025c2868521044a184409f85c91d3d2c4e07c821f03fe2c822e4c55b0a1a22b404b810700661bd42908579008e1d54364806b09c227947bb8ef9044a1844303880f0b920b2480a82b916261b8c4ad4e9f8a1a22b437a8107006613844f28f77012e14841128611101e17242ad85790e6a011c035895b01922f2e07c819893e3015413e49af92b227bc270495b8e22256a318c8cd0f3111ee3e7833f2071095609c837f0645041e45686f5012e14342908107006a277427089ef10863ae43184107812e14842df85cb20ba22b4286855b007a09544d78579008e11ec318810713e627ec764897513e23b047c68f9d015e079c1008fe093e3430c82049af84aa025c29085c90b7e4174456850d0ab6436c39a8579008e01bc23d810713e63b244d78e2720e926de0238611015126be3888735057e430c15a895b85ca0b9c853410797ae1c4404b8579008e22b4286855b07063f0c0f38607020d18c65eb8711012e14842bc8047115a417437a850d0ab6089427086070c2227940f38f89020f3c3c83c8107119911ee383860f10a62f2a12ac03d012e14842e385c90b7e172c45686f50a1a156c3e78f130c6215e44d787111d3e00140018edb1d8227c405782bf0e6211ec4f98ec913ce3b0c15c9015078a0b9446e83a10f32128c371818d04a911ee00c80970a42156c2868579027e3f0c4db860708f6019c46e895a9db70f2c5348f2d1db53a7e2ad850d012e22b437a85210b9616fc01e86310f9e15e402389af1e26089427087550c0e279435586c91df229545348ec113e202bc15f8069057640544a2831b11ba0e843f7884f108d29a63e78ffe935f1cc47c54631812e14842e485bf115a1bd4286855b1d3e15e486d833f079626bc86e822509c2181c31849af8f9e41344d78a4f14d212c2318c6ab14aa279482687cf067e0f2c3f887ef0642223c42783710c613a7e45680970a421bd4286880f0c1e437474f8fc29e2722b43e780970a42171c2e486f50a1a156c3088383044a27cc4fb80031d923c244f38a6321b2437438885790aea3c4c76089f1057e3b0c39883cd0572237417287990dc6423412a50df86e2126a12ad07b04aa213c1ad87e9110a3e4286ec8ad1e92436e76081f713e14366308870706fe3b5286bc84f0fe543563d28e36a1a704dc0378958a1a313844f788431d7304dc75c5025826a4092864cbcf17ae071486481dea19f25bc4b689f51d9213c4866c6c91449432e7748ed9056943268458a33094e0e52861c3c5079242661ca8efea073223c3f54ea98ada3aa2789c8ad0f9e0f2c19f8139064a26ec76fd02320253a8e4e889ee935f011c03782bf135d386e36789ba94e31cc47894a6d83fe031a535c0470c2a3b7a0a0c3d9028129a644287f0949700042704a4386f23b924f8c5cb0b7e02ca456c9f1115a1f6484c80970a1a00cc81c85bf0b92290c4a783531cc21bcc4f282251df21844514814920dd290e525909913e201ac28681cf1486))) (q (ReplayFast.packedGroup 6 0x215c44587e8a2fb1444730517b9df2296c8048eb320de0dc45eb870722f3437476a5009878a01b480451779ff6031289fcc7517a208ac5e7913f17ae3e347ce906f03ce0f14024861100da00cc37a851109c227944f18f891df2284c27986c9220a289415e885705ca18dc3518b6aa2eb07f40bf51738f2e1e6c46082e508e545c61c9832ea2df2ea42528468a2a707f425584709e1f07f4255846c98eb31d4787822b17ae0d64288896b03ce18445e7906f078a012401982c522a62794270916d8d862b0475084f2a2d71bec42e916991422e728b3cfb70fe54516253821f03fe304c8a28be6a2cb1bc411582cb112a2f3c5eb815306721cc459089ad1df23edc4e38a3721163f543a681cd0a7214fc3d185e30d6a456642b87f29e1f2f3c63a8bd722b23c3a8adc71122b5458e33c88bca2c307cc5cd515fa276258a8aec201018945660248c75045618448ac515b8e6a38d28acc0330dea1444270915313c9455e44a854122ab1cc47ea8fb51641454e7c48ef909e61b245905151856a0b941738b6a9d1700cc29e8e8b1ca1453e381914d91ba1cd47538796a2871c4446e873505ea1e8263ad13f0456450c28890dd12d60e4c1628c74a297195c32c83e2a29338ac0f95147894e2e945dc9145860a131263ac80b033231d42538d6b060a3f5a8a1cbcf227e0d643ec906f078a08ac4b583710e0e012430a851109e627cc4fb8ec913c6298c730912b8e0e01b416282bb056a2b0436682e5226a209c753912a9dfb01b43988efd011945067568ed4a27f4344115513d9ee213ca89dc91909c544e64b489eea26f1bd401984e313de1aac4b48a550fde1fa4200840301191d0602385610a1e1d0489ac50f1ca144ce4f38a5ca25b1bd427190710fe1434686e90d0939f259c4e7512b91821402890c2e51cc9445e74085eaa207209451a50ed81ee438e29c85e6a1a3214c6604fff94563d8a13fc38103fa09fc76a4dd58f46140267cc0f70109330601986f50a222f0e82a84e096e32f3c36e870b0e2a44740a9475d91821626172850087f313d47ac80c684ff2994781817e84f73aac735850084572f3c13f896b06b21f641b8906f07f23c841da822b0eae440c100827b075a1c5c2818607106e05fc7a7898b204628a213dc27b00b2141a115c27f12d60fe41da8bcf06b23c843ec906f078a0dc42fc8511045606640d18611009216241cc875d05ce01bc100817f131627dc81184f30d920af23aec6110a222f0a2c4c6110c560eb457b827504f231bc66082e700e108ae13f851107f22f3c1ac8f210fb241bc1e2896b06e208ac0f38611009207f40bf898b1fbe27dc81186ab142213cc31e86390d861b2442786a10d4e1a9426d8a251e9e39ac5b8422b84fe14441fc8bcf06b23c843ec906f078a25ac1b885f921ba1c1c115804705ce01bc0ff84f313f63e244ba89db1422031423482330c7108ae01e8bcf1c0e08ac027880b15ed0fe65e7827f0fb20d6483783c512d60dc4703858909a21d5c3ae819907f20e5438b82010a06181c0bf898b204638b486043f98eba2f3c13f8359033206942c487d920de17ec2fc896b03be1c4c28185070c52016432a868d0d2e1a641d68475090a098c3d081210e6a146429d854f177e33e41fc8d668ebb162413f875d12d531f6139846c8ebb1c4c283804d1f92015a2c4c27f0a222f3c3ec835920de25ac1b885f90b12077c0d2819903461844024875d072a0e645e1820102fe262c7ef89f70d56284427983830c721b0c2b086a109b604848954bc38092077c01e80711c7a3c9c056853917861bcc88984db0d9227947ef8ef902fe14d48764bc38e222ed442f911a8ebb012430885110e0e18ac2798db319fa2f0c4f989fb1f120fe44f18f3b142235ac0c0863d04ba001442a899316da164426e458984fe14445e787d906b241bc1e2896b06e216240f383950c22012425381fd02fe262c7ef8f4113ee408c50889d709e618f431c846908da1b2447786a505ca23043ae8f668b1309fc2888bcf0fb20d6483783c512d60dc486e87070b12011c27989fb1e76276c8488393094e07fc17384688b1309fc86e85110bf225ac01e8bcf1c0e01c4115804f1d7e0e4c1c38af7094e064c57080f505fe1312115c0710c562bdc63783b5045509fe8908bd7179e1c442c4827f1f1a2f447ce837103ce41bc1e286690eae140c28382010c0e1dd400c817f0cee262c5b48989a04638b2334c7110dea144430880490cd218f431c884f10ae1a8446684c320f624f42f888ab0bf919a65088a171fbe1aac334818084ff16240ef91210e22445401e827f0a06141c3ba80190cee19e405781210a32262444a853b1b5d09fe2c49121222a2f5c2888989112a09fc7ff90e30242264c42b88bf1baa4344163873f18f93ffe44a85110dea00f45e78e071e4e0b1c02785390c2201247e791131cbe33c649c8a3e93131c4439a910510ae223c13f8e350dee21d46ea867919e222e22c4d1210e2244545eb86f5179e16247c68bd11f3a0dc40f381af20de07f4031805d078a3fdc283817f0a2201244c589f720461aac27984db0d9214e451289168b13448438891150b12140c2838623009a06ba43bcea70bc516268908711222a2f5c2888877112a44b48718589222e3ffc4c491318c0e1844897c1e71e713ffe5eb86f5179e1b24365875d135a) (q (ReplayFast.packedGroup 6 0x17c442551b390ae46c68bf86a714ae3e7c3204c6b8e621bc44f286ab1df229548bf835b04f60b9415e83c518d546be71c8940a35b03dc09081fb018946ae8b2813b232a0b2403687310de244d48c08919057228ec17291a99fea375646e8dd4a2cb04ec398806d0592460415c82e5232a00cc2a086f104f6222c8b2519582761bc411587cf232a1c1c1bc8a71234f29748bc519b83360aaa48bce39122d465611583cd02761cc4378919b0a76465444a82c71faa467451b5195a32a3b048cd850f027614ec11583cd0e621bc43e78fcf13ca278c48c8ef90a56281c5098a3b1c5a468446691a50e9e0adc3d18588a34b01c401e82bf015a03dc71e86a50b6a13ac31c51a38f4624ea8d0c88b21a92a8e5518a3aa33708ac1e6813b0e621bc48cd82c7233a467e5278a68a33b3be482682bb001605828cdd19504560f3409d87310de21f3c2889197008e01bc1738a25135a26c48238919142a13e44b98e931f9e14e40cc81ff018a033c07b84eb0bca46663508638a32f3b0401e87310de201c471c8917015a14e415f8fcf13ca246477c852b14760adc72f82e511163d9a8cac22b079a04ec8a7c73100da0b24487d18105750dae4458752827708ac3e7813b067e243c1b54a4381ee03c21b5d14f06d608ac09d833f0f9e4344487c7070dea4374429851122461fba1b5c22b02760f2c3e7890f232a0de452189bb13ee1aac37a850f226a2644733803d0e6a04fc2b387b706d6013c36f8ad50f2e232c1ef436b867e09945638abd07620daa8cac90f229f08ac09d850f220a223c50e514d89521c441e5879b0f2e0bb446a84cb07be34f250ec6f5067e1f3c3f88a4f14aa41343558f4909c1243e115813b1d4e243c52189bb1ff628742a585e701ee38e4090804700de0b9c84fc1ff01892876115813b121e290c7848a5d13761aac81183790796183c895490f84561f3c09d83cb0dea144450e854b0e221cd48828ea70f2e215c2f388c1121e048250ec06d058a00cc8a888878b72138209dc22b0f9e04ec0fb8ec10dea427c50e8707229a143c86e885322461fbc3f48339110a2ea41ad886b110e17c46e1514d943a1c1c09d86f503ee08ac3e7854b1d4e12c428890dd10a6221489187e8a1a31c448a6509f8456144450e870706f243744298a1994323b5250ec13b0a22287484f8561220a1a8c6da866f0bfa194c35b509f8a223b040fb803d00e22da405685391c7a3f3c35289e31426441462fc8570c81287676081f70a9602cc09087110e6a441475387970962178c46d88b30d75264638380491d261854471c9bb13ee13ca446c37718bd221e289885310d61a8c6e188e31b9504ee868813a83b7076c0f5866690ef0bcc155477190a2427a399c9fb12ea032209ec3a11d7e0854015819700ee1884333413b80da1bd409d87110e6a23748a18ef50f2e011c1728ea7226a158407d89e51eee032209dc6f500661dc4036822b0f9e0f343888735220a04ec008851110ae13844f286ab1df2274c52a87ef027a011c51289450d920c5c3a08ea722e6074e0ff8198827b00cc28884e113c6284c88290d9220a36b43538640827708ac3e7806d0dea441439a8711079a00cc3b8813f10ae144427089e513de278c3558ef913a625a45098a550fd21fbc442888d110e0ce486c8ea70f360b9415e82b50d921ccc15f84b10a7221dc02389450eaa04f409d83170ac628748b98991017e07fc0e9808690ef3afc43b50d98d46190243bd1050e6a1c441e68ea716d61e5c17288db056a0afc3b684b10dae1b642a3802b00ee03440dd85eb206610dc35d825a8ee308ac3b88049027201b401987f514c643623b8c22b009204e403687cf00661bd43fa800d12b226ec4f791351d26453c4d2872f0e223a9c46e879684571dc41158877179e1f641ac906f232715043798033201244ec4d6518b8596225437880330a8245963a9913b147521de8c58771045621dc38b85030a0e188c021805323261dc41ca91651f39464e164873100da1bc41738201057226c477c8973146e031407b80fb01f2264c445874d0ea6438e3d190e28ee321dc3b891918df61344389873512ad463e0448efb9df60ae28c4c393066d44ce42987cd20de0cdc19c83710fde44cc76a513f8fc223823b8d18f0f9a462443b822b179e01b442991370a7a134470387130e6a393475385030a0e1e5c02b8771227e18a437e87e38fc61bb289fc735058a01b475387970f3644fc8c890f511b21234175833705b61b543b7876d0a8e22e28c8c79b05ca0f241c08201056a09cc8b9518f845621dc38b850700a601ac02c804d0a06188c5eb86f5231213445e782c52186463c0a9833921861cd4882915b10ae223c37b87f3223a293c3dd8ef912b60ad28c7c2c500d6181c1b8839505ce080486d82b4a31b20945335189a312462e43b8220a31321dc38b8f8d1f3a0e6428185071082014c39a91878f423f8417b518593aa11ca89fd01d092531d60fd80f9018921de1158bcf18ea2f4489f87d920de21dc8c1d009230326b448c917c90ef08ac63a8bcf17a244fc3ec906f00da0f14019896b06e23c847a7884f0a2245ec38390dd2242279450884dd0c6e14e429e86a110ed448677c8a5b1046208436688c11186448415e517b9c0e079c41b861115ee430289fc22b227e2f3c63a8bd122f627948be517f8de2) (ReplayFast.packedGroup 6 0x12d405780ad0a720afc79287a31f4924ae037873103aa43fc51d82e505ce46a22ecc4d901ca46743798731045604e472685110092184473e892b0302262c35585d909be0dd48eac539122d24ae0388ec1007a1f4c1bb90b711ba0bd442f885d10c2140449587c9021e0c2405645d99d8200f438886f30456408c3558a3d06ea245c8d7836b057e3b0c2ec83cd11ba3e9287ecec1007a1bcc44288a521aa245c87e91ae9cfb01b401987b922f91366072919d0de61cc4115813906ca1f4486e837f23b601bc0228a0b1cfa1364288870723a91366760822b06fe437409c80e506ca1c4c283804d0302262c4c38fdf1e0628f43fa8f091422299478683c509b210e425a84b3035d13663798885114a2154410863d0c761364479874a86eb1bcc28c83749cfb011403786f30e6204e41648541006607543fa8a3b1cfa47628edc6f31c9a398c28891d594e227cc6e9519d81ca0d9411588af0e6a47548ed806f23ba18448ce8ec103ee1a1c5d4854b239e3df48de519d8c22011409c803303aa1fd44ac8a09131627ec8ce917921a1477638884d10a0e007486051db81ca0d9445791d50fa63d3c430822b027239348a1851100920f341bb91db007a3b040fb8071175202b403181af04b9476e0368033128a1fd44f289bb09c21b1c19351d58e6a0394457822b02720d943e890dd06fe4754037804523b227dc3fa80330d0e152c8cf8102a3b3011409c898b1376473c05483271c76475e1e28438a3ab08ac1bf90dd0fa2393473185111ba626444fb90e714c6215441151d3919e08b287fc2c903aa43fa8e8c7170a05473e022813922f202a425a49e9878a27a28e6c7172397014c2834db38a1e15846d951c994aa471e3558566a38b43e435e91bca38719f445a51c1a13e06628dfc7cf22fd427e03580f9213d46f602385130ac213ba8ddc0330fe945e609c9178a373150401984e2a36f07e40c251b590c61cb28d5c34106760a2a8d2c3b9098d467e2878e66a33b144429e80fb0ac2399c7d69104a32b00cc4ac89ef0acd04ee100813aa2f308041bb8184a2ef033c8b2d04508dd43ee10a80f49ba7012430884f29b4b00344de4ceb833a0aaa4cac6f51235159e37a80a686fb144c1c14221a096138209dcf0b0309047633b85fc81cb08ac3e7811d02760df401e87131c9a141c03780190086013402b81390ace1cc44ca88c51d82088446e853b21f214644f28919128a28ec08191a1015e3a3c5df8db106b60b346b3812f01c931ae8bb898a94ef0c9c19183c519d51dd61e28f168acf08ac08e87130a0e015c09c80430a06181c72686f50eea05848268a4f0ace44144f5c85708f5159e09c8161137a3c0c1bf8567030a080487a477586fa047438985070032140c5b4854d0ee9088608e822093c3015c02786e10a0d277e0828198916f0c543f748458a5621121bec06d0276047411587130a0e010c02b81390dea00cc29e837c8277047411588b7027626563898e4d0a0e404c02b89ad0272411c0b0495d824246b40fd896f1e8205f209dc11d044204ec760822b0f9e22dc08e8e4d0e26141c02b88c511ba04e402680430032140c303806f0e6204ec01e895d214e09ec37182e5132a0afc15c91b513623d044b991ad0152264a4cac03d015a3ccc090495d80de1bc442b917f149e295452b8fb71fbe1aac7cf91b521f60afc09080ac918b04e41bb8994916f04ec08e822b0dea22dc2a587130e6a393475385070f36179c02c805706020bdc86890f506fe159a45bc54b16d200643a4c7130a0d158e4f587ee827704ec036811d04561c4c283804300ae04e4378854100660df64ac89ef09c50756019894c82770474110803300da047411587cf0e2e140c2838623008604e43fa89bb1d26434208ec22b0f9e04ec378811d0e0e28ac4f2837d03a9145e17a80f48a2b18542d2437d8de2143c1bac53b09b50b0e755850083ab04ec398822b0f9e1bc408e8707146a209436789bb232a45940ea833f2026095416041d5a2ca08ac3e7813b0de204743838a7114ba1cc427c919521ba214c8bc8fcd06ea0df40ea42c19c7201c475f82151229075646086f114e227cc5158a4f146e1cc40ea804700de13cc27a91b50a2a145c2b182c105861fa41458889111629dc462436b9d8200f471c8917235e17ac29c82bf0f461d3a0eacec1007a1bc417a8917235e09ec29c82bf06d5047609d87310de208ac08e81d5112a0b1c3a48a370c8714ec7ea41d5823a46ac8ca813b0e6222da072c0e513be27842b2895d118e190c0ea492d925a1d2a45bc5130de208ac3e7853b21f227944f189190a56281c5098a3b11ba22dc2b08da50cee17f432d854e916f144c76086f105ea14043d191a50e9d047609d87310de208ac08e82c7233e1d261e5919c823b14443a491ab232a04ec378822b0f9e23743888c6b00de46d47db8dd322fe04740908123214e09ec45b86d30dc61b9c17883a1033a3154155886308f146d639886f1135a28ec15c82e504f6140444591978f461d326e9c9191f6e3f3c8bf85391cd6179a635c8dd05ea465c49583c509660e3424d492b91ba3b0401e82f51c7201c48d78ef50a0203bc36986e70f7e012c0288f848e9346ac01e8ec1057e46bc0379195027608ac3e788dd0e2214446358fcf0a721d243a380b3024246cc8538e6b0bc6374c337892b0bfa)))) (q (q (ReplayFast.packedGroup 6 0x238e3e881390092185447183269347083407847a78fa21e9a3fcc1390092369474947ab93461fe43d58511006e08ac63d90131aa316e47304c7b8e2200dc11583cb01ca1ce439a856121a23a9c3cb88d507be2b4c56a90c093471eac28880370456268c73089ed8e62279477c8eb0934708ac01b87ab0ff2268c1e58511220a450c39a84a9033245344f687bb0c9e194426583e51a7927b601b9143220a12a439a822b229a1a9c3dd8ea709961b046b649a38092184409c8511006601b41e582c51cfa25640ea916d228627bc4d68e5122a1252634886ba86bf0d7c40647f98f56144486e87070ff2011c27989f31d92278c019803704560f2c162889b958213823fcc22b01ca00dc01987ab0a22252438390dd0fa20f2c4f6889b0ff20de41b589a31376408c355912a8ff303943d5822b006e00cc28889490e0e27b444d835f06ce1cd437d82c51d7e085417a90e701ea03c442a8023004a426c63d87f910e61c2c376489b8e6a039437d803704560f2c38390dd0fa2144444d837906d6208c413884f10aa230445087b721d2203244dc73501ca1bec75f90dd0a2200dc115821505ea439c07a88550046009403b889b0f361e8437687b511be1f5c68086251b85226e42a86fb0dba1c2c680880d07961ffc44d83e51aa125263838139009225246e949ed8a8227b23d5c7ab045614148e6804501ca04e449591dc9bab151c3224d01878621ca3d5ce4d00d608ac3e88033006e0f2c38985070086015c09c837f0f5533fe77a82f11f7d33ee03581c51c7603e40434af1827229be022895891cb27cc426c9e309b91e9e413836b94c629744fb8f09109904f60048326806f03941158037027e04f439886f30f4e14142888883007a3b040cc85f90bf60dac037804714de0f3480a82e703fe26b44d88ec9123228544b989d506ea136c062853901ee179405985e70d420afc3d18e6b0c82059425588e508dd29be38887d307422374517822d1e72200c3538621031e1aec525caf915f628e6376873d144528be38883a121690dae11580e506ca04f43d380370a0a1444441813f007a1f4c39889ab13c624645098a3b21fa0dac320884f101a1b5c36c804e86d704f401b87a70a0a144411588831356246451d81990de61cc435086a506d526ae379837523aa136a441c73100da0b2473089e512323be451d82bb05723fd41e682e51ba91e9e09e86f3006e08ac3e890dd051614443838a71145627cc4f28a4a827b00dc072813d0f4e1414288888300661cd439c86870ac2152a441c0e50df622bc037822b0e6a1ce42b08ea721a2253c4ad876d079a14e415f84dd0b720ad2282c0570c4614123d3c13d01ca22bc37d803706ca43743d3803d1d8207dc0cc819d175209c40cd88830a221c1c02384f31f12284431c86a71dad220e02b85070db61c643878f830ed91e9e86e822b0fa204f403780e5115e0d9401988830a221c1c02384f313e627dc5008a630f4e0de418b8cff19f633f42b085f10c4a3a9c46f868d1a0238044d54883806e0a2e02b8748827b039445786fb006e0d94145803d1d8207dc0388199033a46bc5d48b69015a1464352830b0a7203dc4418eed099a04f2441d0dd1cc618e45088a171f123e1c35585bd09ba1e8c000876d09e61b6c8e5428b806e039445786fb045600cc14587d31dda47347a78511109e1cd48a183cd210a20d450b8640906b408c35584dd09c214e474b87728e732bcc57890c0827b1bec3e985f90bf63d3c776813f110617643108835033205b435d86a715f22bec73b8739027927e623589c3895606622eccebf074229ba145c03701ca08ac3e890dd1cc63934288828b0f4e17645318a6514ba38ec4fb8f9f1e1213cc0048327079a2164873428b9c9a144475f813f04560dc41bc90e7042a0bd442a8197033217c431286a711be1a3428084a11b961ed414545d98fa222bc1b287a714ca297478485d913f22136193800909e517663e883c5079a176421c47a78e6a208c413884f10aa23047a787b721d1176687384b510aa1a9c426882289b31a9c426437b9f3e18da1b9c43917520f1474b428b86b612cc439403781ca0d941158139233a1cc437984d90fa61764037804512563b048d485110c2228bc1bb837306f642dc427885d1f4a262c4dd8a17136e473c51c812120da10e45d483c5057e0aec4d68ef913ea253451b8dd3005e00dc3658705064a0d1c4e1828b0f4e3c9429c85370bc941b607287fe94731bcc29d91bd0f4a27cc51c8f249f4b213c3088ec1008a04e41b290230fea41b47ef8a111fa212d47d2506d8c223b041b291cf1f4b1ffc21c8ba9078a3b0a517d1a90c2208ac0728139233a13642ec8045145e144409c804512563b04037873106ca27dc8118a3d0706374c80a86cb23be261c7ef8f0913320c9c1e28fa5206610e415f84a506b612d484081fb0d4e08f27d2c13923be261c7848327078a3f7c50888dd06ca1bcc28880450c2226bc3888885114a41b415f91971f4941b6760843520da12d28f0c2e5093d477e308804523b704e40c051a98456039409c919d09b21764022892b1d821f4c38883650a06141c3038019003a013402c91a91316473c0548181034a42dc42f88030ffe47667c28ba8a35304e4022892b1d8200f403787d30e221bcc398836520461aac51e87f5202a0dd446e8f330242) (q (ReplayFast.packedGroup 6 0xd8a521c2f5148600dc0188edf02253dee0ac897d12c5348e01b81c90062044c73182f51ef6085439882c900da03c407b808512be258c4b38ef912fa0aec1e28d230a0a1f2c3ec86f113493fc63d28ff49ef70bd401b8e4d009218547bd80f11eae3e566d9898a9ef7393401b81130062072409a804901ee3b7e1648ebb80da25144af80849d33003c00889148227044c8a14c7b879e2f5c2824ae1806214f47f84a9597ae0cda3d5c3950b170f3c1b1cbd70661044e72680371cc60bd43d584b5041a1d8407b8e3d022e0454089858b1d7e03d4008860f06c629de1e7839309310d8e3e88037026e12d41b188c114ee215440e4a7794ca3e7c42a86a30c750d8e3e887350f42127c25086d10e2a1c2c1e2837107160aac16a832704e23c241b18a5d1d75162e0368031026a012430a8db3129a28044dd8a6312c627cc2d284f30b16021c04481c5057e29dc1e7849f086a2304601835294ef1f441bf8a768f570bd4731803715c23afc10a80f501e201a403880f70062072463d896312fa2a5430387ab17992a5601b81c918f6257c52d8a95079e0e4c28284a30f961f644608e98952b00dc0e48c7b12c625f454a4c7b806e00c439a8085010e0afc29c853d1d4e1e6c368876e95c3398c7268037009218545708f57131627dc6d98edf09e6143c8834ae1806e393473182f515c20f3c30a8049026a03c463d88c11dbe262c531818118060dc41a987d906613b7e02489f709e636cc2878e389b6700c4036853098f700dc02481350a02128c75383710302262c4fb8c7a95c318540248ae1135223044c5850113ee3a9c63dc50f09e5300e42887cd10392b868478f9513512a5601887ab826e0562298c13500921fd2282c14923110c860388e3d122903960e291d6806f039409e83210a6e14c401b81c30c0e06548de89f313c60dd20cac7ab032a00dc0908992845721f40144037806e14c4190822b202a3ed428240378a6e14c402380e5027a1444190803704560f2c38887d3202626b477c89f5208e28dc282885d0386474c517860706e204e485c84f28a6304f40ca85370a220c84379803704561eac1e587111e4e38f416385390e622a4c7d988cd13261d3c3d18531202d2a4e3798fb316f51d8610690ea8a6f04f438885030c0e39341458045045604e419080e50fa600dc80989ad1df23d0451b850510ba42dc0c04505806e0c8416387310de606543d5889116f61d3486a85390f4604842f34321827a03948ee85110642039409e8c7b23b90d7e2a580b286431cd409e910501ca477437d87ab032a077c38887d3007a00dc0388f271c7a450c2a580ad0952143c16887690ec2178c3cb84c717660d7a0cac0e5027a0c840e186070e222334116885d1b662b8401b822b0f560f2c3e9803d0a0a011c2888edf03fe14dc09f8193032a2a4c6018a95005601cc1ee453783fe129c10c88d70a6e301a76fca2f202604e47bd80a88a0b039409e83210386181c6d98ae1006e08ac1458139008a02a476f898a864300dc6d98891095a08ac1e586a70a0a13248368511064141b657081ff027a1c44115828b0a0e0ddc10c804d1f922fea282c6a7006e36cc44880e50de62b8411587ab027a1f4c46e806f20261cc416389ad13623be450a8973146e43545bd874d0a721e8c2f3850105ca3e942828a2f0a22410642786409f4b01148d64db381ca04f48ee8511027a03948ee8c7b15c304f438880e51b66233411683710386181c42e803715c20b1c8e6822b07961f4c2888fa5094e41048538f670e760bb41ef85371a79410639881c3119a2174379853b1f663f543a788850f461f042fd868d0d713ece3798a3714763be448c90929f4b233439886f305ea28bc7b385010272012429d87a303023ecc3a74db3806e2b8444884ad027a473411583cb0d4e14446d984c9064335cc69e83211ad93e6633988ba9b67224416386f311ba0bd439885010f461d3451b8a3b1df2246482084e095c304f48e680e5006e44148a184ad099214442f144c989920a7c26545e395be2b84860453787661312190c673215104f611587d1006e039486e8537078e0de409e813b0516144402387070f4e0dac27988c11186208c4f9884f1e12278c78683210672178c6a4c6f309c1178e37d88a113c21b74406413b8272011409d413d845614dc1bc8037078e43743e887ab007a398c2f188271182230c726851111c604fc37089e10de629c439889f30d9e13cc4dd813c93c31cd43db87968dc31b7c37045e384562974784832702722784288836a8a6f437411580371b663e641458511008e1c1c27989f31d92404c86e8db31f320a2c023870701ca14442798f89142227cc764803704561eac1e58d491d4e152c84085e310aa14da7cccf991b6739342888fa49a934374115803701ca14641e58fa51f320a2c8de8db30ac227cc7c48d4913c6284483650818df61cd43db90e511421db417282bf00de0ad2836c5190bf20dd4765862511421edc75590e50d1a41847c84f99806e08ac1e590dd0fa204e41bf80451f313e9601b822b0f560f2c0388e631c9a0bd44718ebf21f5238e1bf88e293c304fc3d5803d09a22782370c6e1009d3e0e49590d09bab42746ea86669e4b13d4757cead10393a5e75784f49b4b0de43e88e4d0272012430a8327137a3c247818a5d221e423c08b88c31325) (ReplayFast.packedGroup 6 0x3e5600a80371cc626440898f950fb21bcc72680350a2243748f484e1231e279452d91e69f2b1bcc3e6888b10a23ffa4c8ce631c9a005401b8035022626447348f810fb20d4c11b86fb173a14e4725884f03ee144486e91e900da13740a4918f13ca41bc1e291209f03393401b80350a22214c86e90550acd2b860368ae09b4b00b402749919c9a044c01b88c323d6369430789911d4e045c4a785eb0a8e1abc25e85110bfe371c71bc65d11c1369600a91eb0fb21bec1a988af0e6a393401b803502262644753894f0eda14e42a582bf03923e540368149011a41bc4af8963078a2ace77c89191582138a4c8c01523d61bec1a988af173a213c726850f002a1f6408988c3006e43748f48ecb231e284452d882086331b7489f4015806e469c4c891cd0fa600543798da50e220c6442e81c3119a11e41b88e3715660c7484a4e37838600dc71c8e6b097a17aa559c6070a1e405c4f18a131ec10c6600a8da502261bcc4c891cd006e0c6484a8377063b00d428889831dc50c666d280150e6226443888113079a01c437991a70fa6473401b83191c72386c25580350a221a9c4c284e11d7e27944f180ef13a6284c17286410c7211bc427860715650c6628790170a761e9435489e3140e03b42de80f7202e246451d89e3142614ec3798e370e9e221415f850f063213ac7b043199c3604dc01a8511130a138475f89e513de03bc4e9852b10860b940ac815d038a0ce418e831922dd3a167c089529c3707e40fe8ebf1229369600a8991239a044c3fcc3cd229d00564c891cd234e044c37d88af0ff201c40fb8735220a1a1c3b6854b0f76143c41a81e31c7a02b400a8017218120d645786fb0fa612ac2f184cd07820d761ae880c8ff3469c4c891cd006e04dc01a8113079a01b439a80271b4a3a1487d8e1b0ff220d475f82091b5a26ec07a850f0a7a408c35582e509be1b1415e4e1ba34e264487d8037006a04dc8e68113079a3694742806d0d8e1b3470d898b2302279489a8dad06ee3b8a8c0cef9128a0af4021804905ca082407a50fb804600948604e1b8d9a1b1c03690230d560af489a82e516d520d61e688af0df61f4c09b80350ff20c941938ebf04120ce41b8880d032e213c3038511106a285c31e4da58e6a22bc37d883512fd264601b81370226398c4c886f31ad31f441e687311c36475a4c8cd691c9a1f448d38113006e1bec1e690fb212a26442878da4a1f707dc0388379026e0f348eb89bd1e123c0c4ea81431d7e3b5c25588c308d646042364d6982260de43e88037026e3d9401b8113234e43ec45783790fa2398c09b83cd23ae3c2452e8d68a1f7072445786fb026e00d41e6806d23ae26ec4b2873515c23a9c87d894e906b00d42888834a3db0f348eb51a7806e469c8e681370686144448f51a7806e044c7318379124a3c248d351eb8c0200da8f4ce630702374c7be8ee2a3cf230c42a8820a2b31bc44459158a27f44fc3cb51e594b6284284acebf04120c826b4d0dd1046209c42788551182130c639c7b7127528d639882ba913f1cc4036889f146910a61648037039200c408990950a7e04144b08967133628fc3988efd1ef61d3c222845b047616642d58bc11ad210a463951e3877e13328efc7d30e22217446681c3101611e28ebc7d106f20c9a8eac6f1111624da8e9c5f10fba41ea84ac1c9059214fc84a44f789ee0c9a7cacf950285472e3e981e71e0133e64b38cf8a35319d435c519d87aa0cda8cbc06d059205928c7c37106f23c028c0c2e5227307e407a510785923dea780c14906a6054a089d1391e0244e40388d231c9a441c89c8113006e460417a827b01e2405c0fc918993ca3f7c7275181826a00d407b8e390a1e405c29d89e513de278c7ef8843140e393c17a8eab0a021e8c2de822902b145b619c875aa29b152c74084b0a27300dc8a691071c9a1d84164806d0a8200c407b8117011244e480b4efb9df60232895c5410de644aa8a6d1070a821bcc01b81c9225700c403682c9222f457c04651078226439a87ecdb312fe431a87dc76d0a720afc04650eb879e1412874c06d059225144af8088a1731ad408b9116a16b259404250939df20af27bdc06d231d0d8e0188f7b010d044e1b181131e0338f43b041139c9a00dc1b1820d02260bd407881170f4a405c48c8a3b1fe91eb6007801101e90d8e1b180710f5a348e75f82150a2d1eb608983630e6201c47268037026a012469182f511ba14043d1909301e203bc0fc800f006a1bcc3d68f5702f6181c1b88f008f5b262c4c38a3d12f6409405780ad0a721eb2849cef50dc623742808037009204d471c810f0f921c9c807884b216e181c0c0898b0d56405e2879062952b0e541e78a948bc300d42f04d239c9a012408983630e6201c401b8e630c2a405c7ab898b05ea348c077801b0de61b3c3e587cd0fa20d4c1e7906e9a47012430a8e631a4600da80bc363202e43aa842c3cf21030d4c836c7d920dd405e72686151cc6012401b81131a4738e4521c50f2222418a1b1c1131c9a00dc01881c91a460d8c10a8731059201b452180f701e20b948c082b8948701b410a83a1010a257c4b08ef913360ae415d82e5078a126425286a7047d0d8e69180370392044c72681350092290c0fc8049026a00c439882c900da36cc006897f131626c40ab817b05760ce41b883c5062a))) (q (q (ReplayFast.packedGroup 6 0x26c22f1ce4d21fa00da228c47108de0dc41e2833687730cf41e38404856704d419e904e84ab1f4412a41f181ee04144d140a3802a00dc05181cf03e1028e051910883e3028c00a82b303e2129c25490b883e3005415983c9014639347538735058a07c40368037006210341dc80f70bce14e4046895f1566258a1dcc06d006202144e7895f12c6259419e8ef9123227343ec814914662b04442911f0c890ace0518e4d1d4e005416281f100da00dc01890e705ea450c10a80f101ee045c04289630d4e144486e8a150c7107c601b8031026a01248b590ed1d7507be03682c51d6240ac15d41439ede18e2051c015006e050c05181cf03964252051c143002a3af41e48e4d081a00dc05184a709524254882823700620b140368e630a7202344af8ef914b60aec15a86cd08a2112430788268147050c00a8ebd0792393401b80350a1e028c84a82c50a7a01b40468e8b12be3be456040a39c9a143c00a8ebd0792103437d803703de07c411b87b71142392c05180ab163a2f042ce8bc683e313243548bb91a7a35b40db81f083df0b140f78105228e2e9458e82992135050e726840d006e012401a850f0286441411b91310a7223920a1d16f002a00dc1598143039638f40388e4d0a1e3af41e4840d12a61c443e980270bc643bc077891505da081c26383b307820ee423c826902a606ec68542b39c9a143c75e8015006e12a48f49104828700dc00a840d1c9a3af401a916f0286143c02483c905661ce4898895313e608dc4f1902e8e7300dc00a840d1c9a3af401a916f028601c428787390bc643bc48a824504a62c742cd8bc4a1df007400f90c092a7012401b81350702185489888c313f63cec4ed818521de11aa159ce4d0a1e00dc01a8049002a3af420682b3220a0e0430a8332856713242f183810565050e024813501ee38f425381fd046a26644ce8fdf12fa050c4a98157004e0ce4134516f9c9a00dc01a8015039e0b1429e916b80da3a8e3368ea2a1fb00c487e4ebd9c9a103400a803705ea3af475f821501ea03c4034807101ee00c40e782c5010a257c4b18ef9123244d43628ac11d6240ae1e287d90a093af68a18e6305ea439c7268015006e012430a850f09e627cc4fd89611e7626847ab80f101ee3af471e853d039e0b140454ebd839640aa751c95f0119397601a90c6948707e40bf499b8292054a206c015006e0d144cd840d1d7a045c72682c70ec20f244c98a431d463a5241fc6f10a820b2c72e84e2881b266c01b8015068a3af485c888f006a1bd42069095026a215c41f87f2881b266c75e80152172223c08b8037068a073c726876114860b1425489ef13a21032844d08902bd381670289ac9d7b266c01b8015068a00d437a8e4d0a1e13844f7896910863af484a914f826a0572898ce6320fb183c2794ebd806a14f40e782c51d793e564bc815e8eab143c3aa41f18cea07c278fc9190acd3c6e4f7884302b528d61e4806d14693c4e740876a9c0b25f40ad49cf879201b41628085139e10124cdc99b002a00dc0e58345006a056c8e3897e9337005401b81cb068a47343e6885302b6206c52b843d8dea1fba161c7a30f4a0b0a214c97f12f628f44cd8239046a1a8407b8f1e855f102c702832482270eec1b64015806e044c01a80151c9a10a4157843d0de647ac1a991cb1e26045c78d89e50cda01a474dc31d130a3a6c83e4f1ba29e10f2028c2f300a23c6a789c4291c9a00548f591cb1e2610f27c0c5111ba53cfe005815c9e3f17ac2f287a31e3d3c4e01b86f3022607f44c24a43806e00d42b349918a720afc059443d855e00542148bd70e221cd4753879723d60d4c45786fb004e054c419880c86bf215c66042b193ca27bc336884300da409471c81f706bd0abe00a842917ae393401b80350226143c21e91eb06a6472c09a804913221bcc80b853b0e62279448c8fdf13a619b451d806900da078c71e8f0f057e0abc15884af015a290c1348e990c0e07e40e1846908e623ac86a4f0f8e9e1d4c3d28f13110a21744064a43895e02b413491b71d3126461a98bd7115e1bec013880d22f6054a336c1350092251221ec429006e044c00a8e4d0a1e19b48e581fd087a20d63798984887b0d4c3888e07218245ac39a86a9106a2bec21e8fe08cdb005401b8e4d08521c442878bd7006a1bd427089e31232284c51d866d0e62468446691311ec119b601b801502263934214850f0dea00d427089ef12d22b844f18a130e222f5c703910503ee1aa42558f610c0e19b40f39079109e3cfa336c6f5006a13844f789a1108627947ef8135009207f48128953123e08f41b880f7095e19b2047ce07006a1bd43aa84e1009227bc0a481e71086023a214cf950852264408b8992932310a400a8991006e3e047874429802a26443798e631c9a00dc80b89e51df228ac3e587cd06a610a43078a430092052484a900920dd10a686e80151cc6264437980371c9a405c4f28a2b0f9a0d4c3e58fdf0226050c0a4906f078a054c75f842900e23be429d850f0e62381c5218007057a0b9407780f503262bdc6d3809d009d3c3e3ec835322de3afc0a4815320de0f1478780711c72062c48a516f8226393401b814313161aac4c8914f8de6393401b80a7806a029a787c0350a820b240e48efc8567230c0a1898b1e8214c44eb8f0f0566454a89fc381231d) (ReplayFast.packedGroup 6 0xd140e790891d2903b628780eca48b02b479887c91769490e286855b0029490653987e8a47f0cfc74a523d91161bc43f850978dd2425a908c379118648448eb4543a43a26c203ac5430ada1cf403a523b8f9e0d0c09b80350fe241dc52752398f962f5c428852b1ec543760f38bd721b924be01a922081db405c49780ec832b17742e78194a0530e4c81452378ac2143c29e80fb0b6a28145048f89123248d627886c3226948ce09c837f030948c64d98254a45f1bd43f45039867240e45e8522d8066137c73086f5232148ae0de8222a4531c4c2b88502a44f0b9c23852258df61bb2911c7310e961d3429c82bf058e078c74752218dea138290fc7070c2a13ca90ec0350019486e1b883771f1929ce442888b111e3a9c2a58a72a43304e40ea521785fe1332754c0370b82173c7544eb58b8e176c3cb492d8ac23ad42d986c9125924de1e68936a1970afc03781f705ce0f2486551f980ca47e2869c0350dea138486989eea0ef01bc4a24f6f840204d40378ee912de00d44a645158402381c1e6888d1dd21b344b68ec914490e2e23783711edd0db6873855b05ea3aac09b87d106da0e2c10a921706e21284251835b078a41da1c5c7070c2a26a47be85a486db439c2ad8eab0f6e0bd481a8707137627dc90c851500e21cd475587b705ea1e643858715206a08541c5906b0216043c5da82ab1dae392c01f827106da228290cc9bb12ca1cd408281c9006201b45185217826e0c8c193833d078a0d6c24f4b85839200c45c252158a7201c45b452138de614ec27152119e122754236520f8a761bcc08081ff0b6a28145048f771232137c0008003018d4836082853d0b691046208876ca41700d40ae5209854a04ba903c04522f1077603981dd1d1e00ac02191fea40b1f3c901c34324013c563838f14a40304dc19251ff857e07840fb49338dde143c29e8933226947f636886d520f547ee5e7911d20dd47e60978301061e14028fbc895080d28668378eb317ae0dc4429860f0e0e28628fac5f70c4a1f4a82ac03520aa137206fc6e701bd47ce53388209dbb07e476e820c9fdb099c7f651f18986098a77ec2c90a7e3bf28f7c33904aa0d622acc5590c9a154a315d1ef190517ce2f9862aa3df1a8c03d87a50f92323a8f4d06f04ea0eb4242407780f201dc40c86670aaa1cda8e8c6371e9613728e3c2e5057946263e78139231146de3e7888c828b0514511436185560b541b08270a24f1bc489351558a7e45528d3ca4f0fd546261bb8f6484631bd43e78139067e08c43f751858a4213428c0c4d50c4e13427b9cf731f9d45ee7b98e52963b01ac0188b1c9dcb0ddc772516f8dea22547d98fd4a2d71c1c024838109e63ab441050198f761cd438888dd2031451e303860f1d3944c615f82b48c47188c53a511f8d4217a2399d1bd0ac2011c399502b9f3e295a635c04504020b9c635902a9def01bc77b82b4a22f19bc35d4e918f9e3a42884c4a71c7943f64de881b02b543b637681e10e6943763889078a173198c2c3509b83721a74111506d8e06374c389504f8c3e3a7281bc6070c26184453a502b840201140be4f6f91823ce2779c2e7097d078639882e700de0784774484b8e221cac394884b0f2d3af646e88df0c51145e010801b0a2d25c63d287c912e13aee3788a691e5a0582467c37f0fa2208a25cce39122906ae0378164835306a415281aa871b0e34467886508f10e2e1c584b9094131ce755835b1cd231ca74fc7311e293a7638985089d371c1c73384ed0ab6348a295c7070a553a2e38b8f5e92b304e44ac4e6d89a2391614982950a49342e39a879699f339844f28ef90fa601b43988b2105760d941e28883179e41ba590ceb1164133c60358e9c978f1fd44c5497d802a011401b8135006a25f40be898b00d61fd25e2c3cd02752f06155839b0692054a48dc03512352ee632485fe974b1f3c27c4b1d826e2802559c96f13ea13d24e7c29f036126860e5815902b639b409983390726054a11fc8550d4e12b431d823f1342286a344c1f70d112736379803509c5269637985410596445a4d1c3530871264e00689a492fb181c86e91d090930ce41a2906c8bc704d4779840d928a25e21fec5f10c51057e00689b082af0d140af40a3819225344b74015806e00540518157039e072c03890951c7a39343b086f3046b00d409a80a71d3627bc19c884883df33c480b41578146005401b81ef00e2393416381571d7e348c1e486f3046a38e40778429135a2464053423583de055c84a801500e2348c25383c91d7e028c1638e4d006e405c4f289ef1df2268421480ef01ea03dc0fc823482af005405182c71c9a07bc01b815707920ff4206897d1326224425484090bc6272a4bec0370146393480b895393de210c72e442985ca40da206c037014639340ab81fd10690ff607b8e391c7a129c0fe9017046a26844f74157806e04d400a80a303de01c420682f507fa1d8407780f1003607e401a86f312a609ec44884ad0e6210a40ab49538146393401b9189202d0ff617a801501460b1c72681ef006e38e429d82c30de6405c48c83fc91cb1f647228153076a0aac37f82708e733b248c241579cda055c3ec83391d3d178e4be8e5c83df028c00a803703de15041e482cb00623bf20f7c01501460b2c01b8031081a0bd42f182150e6201b40f780f119f2)) (q (ReplayFast.packedGroup 6 0x14641fa4adf9d563dfa1fac3f5158f1434288857102790fd675386130f9a214c39a863d1422285c5098f891df2296c35589e720da14dc2b88d0b0f36230417286f509c239547ba87e9000621bc20083f5056914de024921e80ff0c4c39a819900fe184402485371d4e14445638a1114263e244f384f31f861b0c365910510ae1fa46608a72958f012430887110c7218f4350884f10ae429c466855b1f8615e43cc84fb13f60b9410089751e76033c005817c8a6f066403f80490c220c4c29b88d91057144c37a85211056394246cc5131e4e14e42908fcf105700dc4f2855b1f1213ba29bc07f0a2606643088313237a27cc7c489e3142214dc7e787d58b4e18e229bc07f033218448de89fb12ea158429b82010cd514de03f8513033218441898735034a068c29b873309ca2b1a399c06f12b61cca03fcdc700fd08c61cf827c80ff13443ea871106261cd40d281a3033201fc46e85370ab6025c2c18571008a2b1c3cc895b00de0bc446c86f722361bb48ad884f10c620ac3518a751ed2066407b80fb03be3f6c11881f691b314dc2c1806f008a15c42ad901909a21c4439a82ab0dfa0104376915b06c21f2c09c83cb067e0c944dd90231ff60ad467880c9057e1fd408188d8958f1edc3c387b510ae1a8c43a8dcb198a097c1268b73017a306229bc8dd0e221cd401b90d1102a1e5a03fc4d10faa1c4439a81a5034614dc04b8ac70f961bb482486fd0a523a9c3cd807f05e61fb617682aa80ff06940d185370faa134439a8ac70f96412438886ed012e0c4c3e785291d4e1e6c1728d0b1182441443a8bcf10ae1b340cc8045040201bc3f68e7b13ca278c77c8f7713a6284c7798b21018a1144320807f1c76242c5ec47ed9d4e0c4c42b81df0a96048453980b30bd21d941268c3e8a6f0c4c0cc85371c9a156c2b8804504021bd43f6803d03be432c1738ee712de2464270926b1f563a3c567c019206d2b1e38887350346025c5638797102a3a9a563c313012e441442b84d10faa1c4439a81a3033223045638bcf22b62f5c37a86f70a523a9c3cd82e5159e3be44e98adf1cf6278c3558a1314aa190481c87e9120642fa56fc1df0a961d5c0908689016601bc1e482bf22a12b3e4f28a4f1cf64902563c13906ee2b1c02983cd1e163f92563c097220a215c81b863d1422413474947d58e220c4c39a81a50346066400e82671c0e1f3c3ea8e9d1b8e2b7c1d28377158e025c8828dc110ae20c45674adf8e22237480c8fed0f6a342c04b857116022bf488d88630d4623d457c826115bd371e28685370a3215c23eac01d206e381c0248e310a2240647f687d51b8d38c609c8f9a9b8f1ed400e90370dd61c4439a88dd0b9211e4934884f10c61cac7c48b0115fa2844479863e8fab01247038139003a40dc133873506e20e940c0901913163fb44fb87b524d21722189c735034a068c0cc86fb0faa1c443e990ef206e0c4c1b88dc712ae1bb409c8267074a49cc80c80490a223fb40c087b5131617244fb92689b8f43bc81b87d30e2213442888acb006e44148c2852520ae3a9c868885f1a163d3c42084c709522b8a189c1990faa43bc81b87d30e22068c18990c109a214445658037230a1494753885f1a1641e446d9180959722b457b869523010c4e4b581990faa43bc81b87d30e221cd40d281a3062611e442f8fed20323f841bb88ad24ea1444563431392d623741bb8313159537063cb8fe10e523fb2189c7d311aa20c41898f4e8fab06940d181990c26396c6e081390fa249dc3ea801d04ce008c71883ab079a475c93a813b137a0fb401b8f0314ce3b748f389150f6e228408b8fcb04be09744a14dc18c262f3c1ac896b23221f6483785110be649e438a870b075a3d4c84284750a4a04f467e8dc71ad61dfc1fd8dc11b8a23d44505279a32217cc288896b0c261bec39a895715ee041c8c28e6d1d4e0eb47a98d0a8fab1bec39a927709a21c4c3ea86ed07520eac13a87d704f23a743148ebd0afe1e8293bc0490a2226a47be921e8fab396c30986fb0e6a134438986ed0fae1f5493b857f012e15c431485191a3d49de38987d10c2600dc93b927b0c521a5c4f090ad24f149ee5e290c4a4f3230c42a8d391a5a1a5c47052778c261cd487a8855215a34b43148ebd0d1a1e5c69986a31d4d38c68c887130332396c0d28267075638c493a8037215a43d293ac0970ae214645634e31959e215475587b71d1238c2939c6fb0e26134446e90c120323fb43da885f1a16025c3965271911e1fa423d87cd201d49be03882f50b0603ba936c7130a3200f487a87b7046e025c2c18fcf020216a42d381df1b9202bc33780190bfa17c474e48d98e6a1c4c07b80b303d2077c76081010ae23a9c87a8d0b11b24972935c5390a96146408184dca4d301141c191bd243e499e2ad90d0a4cb00d43fa526380a643c2930c3e515a5497e02f806501dd47b609b91ec94030124500525d8ede12c445c86faa4b704d490e5259808e032292bc55b019d133e1df84cea4ab0e544b552538ba6170400a52518bb6173400a524f884e1054837519d829a46722c5c339068a0d0c2c5524d8df6199c84e87370ed5423e2d28ead211d3abe75785a4a2172304461910a8b4b18540248707243e490c2d2524b8a1a0052924c06d140300c409a8a00a48f19c42aa4e2f841a38ba844c031026a) (ReplayFast.packedGroup 6 0x4124294432d878a01fc0cc8731058e0f74563861100923004196855b0af2144c27789f313f63b2479d82b70576002c0be846103010cb61e283dd03322b1c30880491802060c03f81a3006e1434697832d03f234a474c852512831cfc50c81df128134a650c8e3c865b0b1c694832c9a5f0b1c39882bb146a01a401e81df1c7a02b439f85249a5326b477c8f41138e05fc1b88e1f089225ac19c91f6865b01245eb82c70e621c4415b89ad1d923d044fa8fb713aa05fc2798d2906e2387c36186cb08f225ac19c884f0659300603f82c70e6206641008e2d00de0b9c1c88c0103c226c477c83711c3e156c4b989c7146e25ac19c80c50de2225474a80f70ea639ac35a8d2d8a7217a2563c18307ba2f5c03f82c7078a1c440cc8ac714ea43140218059040238b403782e703c226b44d88ec90ab628544b989d5006e031428680f707be0f8c0db81bd1a5241ec79c884f06e211a425280b704c534a646088cd095211ba1efc7110e7623548c343dd87ba19941ef4ac78c0e0f145638c010b0628643ab4c01858e1cc402282011c5a01bc173839103c226c477c837112e628dc4b580c50de222542c88752958f2f5c5e78e070c2e181c268914b078a1c442b880370a3613f450c803d00ea1d5c637839100e60dc470f83e312d60d5432787011445286601b850d058e1cc48c58cf88723080486d8e2c830701fc0d281990c2602640c18391158e2864389857118020e046628b4b12d60eb402c8c190a1533162dc87571452080486d45b99cc216e48044c19a29618a432e865f07c5300604c8a190ae200dc0cc807f03060e445638613079e1cc45a5896b1ea611d424384850a0209ec2ef85db1122098c84381de9697214c3e6863d2056449a50cc19900fe026456387070a6e27cc74f819900fe02640c1839114322b1c29b89fb1e7627cc7648049078a184c0d28e5b115a25ac0bf818103f2002c5808201022e38a419082c9085203c2580c3c5207e0f3a50ccac70a6e27ec79d89f31d921c1c02483c50c2604f42bc8a291d3e396c0c0800b207d0fa628885708723060c5e780990332184c03f83f51432143409e857100921c1c1f489f313ee0e4453191251d6528660c183f50f9a214c5e780990332184c03f863d142e284c35589e7072239847e78a1922fe048429c86b50ae239ac2f443f5979e1f641ac906e830702640cc861300fe04e43e8837f030600dc286927707ea2f6419391ef1696213c42a86b51cd62c0475c4bd9937626f43558f031cc205fc0c0812103f2010c02290f09697066404c8183006e14341bf81390c260ff40228f3687fb045c1e6876087eb0dfc3e881390c26214c31e8a111fbe296c826817f07ea395422f8326830749dc2b84099830601fc0cc813d013214ec28c813d0c26369c34a83fc8bef3e1c50b41838332184c03f850d03062154351863f07e2285a1fac1390fa20dfc0c083271042011446080c8830701fc0c18a6307e31aac1ba439193ce3c2419c91ef04aa1bc442987cd17a20cb644a87ea830705bc0cc818318321f3442986130a1a0cb41bf8e551e6a04e47ef904d07e20c9a196c199030630643e6885300fe1bc429080970e26184c5e783f503560dc476a86c9065a41bc7638485112a0b1c161905f0e990cb603f81ab0de2068c37186d5065a1e5c3d08fe10f461ef417282f5072224740378271057e059444a8e3b1e2d06ae5e786f1065e054c44a82c70dc61cc43cb87a10f460b940d582f487eb2f3c0cc81831832214c29080970e26184c7e5838107ea34a4696815309fa1b8c2fb87970f4218a43de86990d1a24746008d33212e08042cd80d116950fd60cc81a503462f620c1c521012e066403f81a50346060c75583f5160225ac5ecc3ad052a14a2580c1991cb6184c03f81390fa23704193813b137a014c7818edd1cf50fd60cc8e5b0c2647bc1b28359137a0f1c09c87d11e0604ec76e80531cf5060e0cc8e5b0a42184c0d281a3198a1f445ec88270d9205bc0cc81a3034a33145ec87d10272396c04b861300fe0fd41728b01075234bc27e8dc10276060c0fc8e7b9eca0c826e0c3c5078e2bf2580c2e5033204e403f82f5008a01bc0c0898b20462c0415e4cc5979e0d644b587d923d20fd25ecc1991cb6184c3e8816f033204e404b807f03460fd45ec8327137a3c0c0bf818103f2010c02283211eca0bd25ecc07f03320f141f8898b15fa408c1e38b0095fb38ec2618afc96030f1474480c9202638ec57ec8a508710fd604b85010f7a14a2064c3c501910fc61e2813902fe060422f804501930bd41e58e2e80ff0664189807f10a6184c57e80c91ee214da064cafd0332068c189807f07ea184c42981a50e263c1c5088a171fbe296c7bb86ab17b20fc4580855b01920b947bf8c1991823aac1c08e54819301146788ee70dea1384100926b0006032407b926c87e3284c4f38a1114b63be4389861310a61a8c4358c1907e2025c2bf8dcb1b861adc325862887e32dcc30987cd10a61cd401b8fe10f421e5c17282f10e520aac037891d0dfa0d844478cc51daa1b0c36487eb057a0fc415c4cc586e20dfc5e7911d1d6609c41e291309833284452d8b7310d6284c4f386130f9a214c4608e55103a21bc361927097b3184c02985831dba394c1904b738c260e048f34b01a1ea27841c088c110412bf60cc831300fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c46e83c500fe081c28c853b0de61cc41638a931f661d4c3a78e8910ba22148d14207828a156c00e83c500fe066439882c7040e28dc7c48ef9057601bc2c18ec70705081e03f801d112a1bc43214145803a035c1e2818300fe066439882c7028a081c3b0804500de0aec4d68ef91e8228dc1e886f1112a1d347ea858f058616a41728ef687a32374388825f038608b4303837123b60e5212fc73111224352103c14500fe007406b8183058e1cc401b88dd078a068c12f825d03563be451b86f30a7614a47ea8b7b0e56221449e41ab85762c840378e3c828b01fc06b81830e6200dc286801d11ba0f1438881450de2081c0908b21135a3edc0b78a69072a06aa103c8950de20b1c398876100de0aec4d68ef9142a28dc7ea874d0a721e8c2f486a118be1ad20a2c07f003a035c0c182c70e6200dc28688dd078a1c443e98a1903be04843b0806f057626b450a81451e7211e43038f5a828b11d4243848504c6176c280401d8306035c1e2807f034606647ce820700de00743088669028a1f4c28890b710be24a44d689f5237a3f0c2928036828b06641e2818301ae3e7400e866906e2237438881a5034605141e880370b8611e437186d50dd634bc62a8cfe87a3051403f8199003a184410391c50ab606641e2818301ae3e7400e866906e218441038045027212d41e98e3b11ba1c440908517131605f40fc84a104c60f443c68eb48a2f27dc288838287a315d4090803d06e212d40c18f9d1c76237438881a503460664250826305d60bc43c685c10d6602bc0598ea90046009416987dd055642dc39186ec828b06641e2818301ae3e74103806f008a01fc3988144803b035c103806f0332011403f873103063e741e2801d028b0b2415d9219135900760c1871101ae23740a2837107a23ce43e986e314ea016400e8019001e211c103806f00fe1cc41e285171a5e1c9c73d895b212627921e8c14506e2035c103806f0332011403f873103063e7409c84b507a20f4c71d88dd078a1c440d281a30c0e187430b898917b20aec15e82bf05920b9425081f9049205f4059898b1f621aac87c8e1d8a92199a5ecc0451f3a04e446e89ad12323d0450a817d03f2128417582f117b238744278e7b006e143431e4e7ba1f215c270ec71108f21b8c36a86eb18aa0aac69780970f0e1cb2697c0370e521e5a5ecc06f008a48624c4c14506e2035c103806f033201140c18f9d027212d471d88dd078a1c4403f87d3216e371c116884f125226b44d88f41142a25cc0be863f03f21a8435184a104c615c417288831f4924a61b28731096a38ec15d82bf0ffe2ea20a2c0d7040e01bc0cc804500fe1cc40c18f9d027212d41e883d31c760f140d281a3028a15fc2bd89290c0e185c0c086671316261c8118f0905760c7c19382bf06721f3c4588ba8925301fc06b81831f3a066409c8207008a068c0d28e3b096a01bc0a285711252025c39888dd078a1c4453a800f0032007402c85170a6a262483d872d0f961f4c3de8327206246824c4c85f10c61bc43e787a511160c9c81892228a6b1c8c8fe451781ae12d471d818311ba1c440d281a30a6a1b548fe8f39090a40d47988517055609b41378ba8925303ec29f803321d114d671d81a5034631547c28fef015905167ce813907a623741e28037028a29d4425801d00b214d437186d50f9633fc7d48c548a6b237401b884b1f3a1c4483d8f39090a140482d85170a6a1f3c43a8fa90f861eb662a82aa8a6b00dc28683651752220c7c245179c3a24a20a2c03709a21cc47ce813911ba1c44303861d0c2e13f40c0898b130e408c78482bb057a0c7c19382bf05920b9419c87cb0f9e2ea401e8ef520b622c4373873d0289081e06b84b503063e7446e83c50e2201fc0cc820d05ea12841b8866909a243140298e4d0b0628b430b883d106e03d43b085170f5a140482d802300f2045408b825f0e521e3c3e488ab1279035e1e2818300fe0664196921b01ae04e433482070f9e0c9c4de8f031fca431402985830c0e05fc0fc91890641081e0cc83c503060cb490d80d70cd21c4403f81a503461f4c6e38535131239342c18fcb0a520a541d28479110606ec1038f54931304e47f28989131514d60cc83c503060cb490d80d70cd2371c09c807f0ae22f6430390c51fca262c4c385351e1242ea5ecc13924360f145ec83270d9a14d44c5920702fe014c0fc8883064114d671d86ab2046398401e8121202a01c48d785351c8119a609c8611009206044c5898713ee3c2419386cb1f01035e03f9193033201fc1968e3b0306486c69783c50c220e4475c8e7b1d8e035c01b801917a23e345eb81a31c7a02b4802841f0cd21c943958b9c81af006402486110e620f142ad80d7070627cc4fd8ec91e7640240c080ad00163bc2763c50d0a2615e401b4eb9a30600f273dc19900fe0f140c1832d243634bc30883911cf63ae401b855b0af2144c57b83831d0627cc0388ec920113ae60cc807f065a060c90d8d2f078a18441c88e7b17ae068c28685210a4a16e43348107109601d42fc85fb11b63ee273dc5f10c4e1a6434a9193064134be6978e4d0eae370628685b89a5f2f5c90d83c50e220114514820105ce0e444d689b11d92181c48c8f41142a25cc4ea8fe51dd211a423980050ab6230401b907b0a1a213c32088f7038634a63788e42958f) (q (ReplayFast.packedGroup 6 0x35e019883e81931c4446687c30f3101fe0c1801d019242640cc80d7040201141fa807f179e2f5c8378bd1112a1bc40d5873100de430c16382e718020aec0f08165206e26c42ce89731d99035e00e80c907ea01fc5e7818317ae41bc5e8889502e605c437890990356068c0cc83c922aa01c43ab8e3d015a3b1c39f852301ad032600e818300fe066411887cf02c203243988583218a097430383cd1c623a4c8c48007137600f40ef80711c7a02b48118ef082c308c403f8199027206ac00e8183008a0ff446e816109360dc40d284b5093e07e41e9817a834b0cfc80f41618332007403f81ab04620ff439886f105ca12fc4dd8161059203ec29f82f31ef63be47a48a371c761d4c0b78f1682c312fc52a89bb00fe06ac1188199003a090481b83fd00de0b9416982eb0306237413080590c0e1f3c09c81a50346058462982ab0a6a13ec04b884a89f71c4401b87870e5a45fc43144bf80fe06ac1e8823087fb1f3c4624241833208c43e7807f118a066403f8183003a06ac022823102722374120837103020f4e4c583d18d5643e2179c2e50e6212fa120c0450de204e424d82e50e6201bc169849d03f209040be898b20463fec51e90130572031406782bf0b2216747e0843a85a71cc43788e89096a222c3d2908c84c3011409c8611237a27cc4fd8ec91e76481c0c0817d11ba0dc40fc849d202612d2118c19904c2012411880c9803a060c0cc82d311ba083417a80c909460dc433442d386ee09c61e6866884c3060c3e981ab003a01fc0d1819904c2010c0228a750b0639347e590b704ba0f3413888cd10821e9440a8d0e84e306641308045030600742c1825d079a06ac72681a5034620541794261803a060c118858304c2097646e820d05ea1d8412e849e84c3066411890c50c0e04e40c187d3035639347e590b70302262c355851900fe38c4363853b1cc2137c0818f268463066409c807f04620ddc1e94231830623740cc81390356007403f873100de08c471d84b506ca2bf421a8439057e221486a8a371df21bac15c837105ca126a118d013135a3be47a08a3707a106ae00e81830e2201fc0d281a3033206ac1fa813909f60ff4022823104c20b4c01b87970a66140428686e70e5e0b9403782710a3643fc01e81df02421bfc4d68f411fca060417582f10c0e40dc155900b0032315405783cb0a2d1bfe80a901305d60bc43d6427187ea04e4308866903020f341e5898b1c7612d41b290231d9e10d2130c23103320ff402284fb003a06ac1fa813903061f4c388807f034a068c1b88377216e08b479c849b10be181c398806f05ca0bac17882ab0dfe01041b38271057e0ae44d68f4113ea05f40fc849d04c212d412e83cb0f1a081c2b8478d806e17a42e1c50d0a2f14e4549423189f6060c0d587d3003a0fd438881a5034606643df87c51fda08c41b8837709360bc43c3877b055600dc37f86ed0a4a134224dc49b0496128a118c19907fa011400e81ab07ea04e428b823105a715c4308851103023df47e142318f8a1efc0cc83fd008a00740d583f50272060c388807f034a068c01b85df0baa24ac1e583cd007a077c05980af05a6006467f82ab0ef608c228bc19907fa011400e81ab07ea04e40c1807f0cd215c401b85df0baa1cc4037892b007a077c05980af057e006415d90371e310ff627d8199003a06ac1fa818300fe069408b8579006e0ff43b0850d05e617544418f2685e70ddc388850105e60e941168d131a1e23cc47a85c289f7060c0d587d3003a0fd438881a50346066446688dd06ee13ec1e685790cd200dc26890c500a6146c42088311586344428b8d0f120e24142e1cd0904c2343228bc7c50f0a1ddc13e86ed0dfe0aaa27dc01d03560fd40cc818311ba0ddc09c807f07a73f941cfc98b20464052191c511044906ae03f86f1003a060c38881a50346066439883230f461efc3e28e6b1fda222c43a83f707a623740d584b5073e126c23c82e505e21b548cb87ac873f12d41fb81390e620dc41cf82ab18a601b416491970e9a0b9451b8e2f008a1baa1fbcbd71dfe0e648fd4323803a060c03f832307ee0f4c5e88eff218613ec44a88cd1066215c45f8d6487a706641bb83d289f70c8c1fb8173067201fc378801d03061c440cc8bd717a23bfc8618355112a0dc41cc84fb1c5a0e444d686071f6e435c83d44fb830601fc0d281a3022e15e428089410fd90fde00e81830332387c1e98bcf17ae41ba1e9c07f03321f3c1e69189118a3a4c3348f271376393429c86ab07ed0c8e03f87310de200740c1819911ba426409c87cf035638ec25a83d301920114037851709f6170c19183151ec61bae7ef8ef902f60ae40fc91e086471f3c19191a68b87221444586b51f2113ee42788570d6a13ea191cef9209a0ae419182e521bd145e25a8e3b057e05bc21a43d3896a1f3c09c86f107a60afc21a843b0672221449343d3896a1f3c09c87310de20f4c4d689b11df2411c4b98a37064a0c9c19c83711e2e127424d875303f20934106824905ca14e4022806f24ae17a21e9c2bb056e01bc1728e2e8357060c00e90990f9e066409c807f0e620b1c19f83cb064a26ec8119013035605162bc876081af184444a8d531a9642948b1401d80fe06641e2801d028a035c2b885790c221cc4163806f057626b44fa82078a223f0a06bc01d0306) (ReplayFast.packedGroup 6 0x161c33182228c13192432685868bbb08041738bee8baf0e5c1d1839d04f21c541738a0b202a04dc4d889730b96156c2b0880b0a15172e066807e8b8f3e9c91941a783c6069c760439f8c0e0e7c9034569818a040403f4565852614a22a8c2e717d9145e39e865b0caa3a742bd862910821e82273c6171d1513960f191f0891f31e42d68b3287e70aa47ee43c385320b721a3c53b1bc10bee02b862285f3156c774428580b21c6428342838a32418a140cbd703ce052451483368493078c1314229806a0d0c3e7888b2259086e378889521c106ae1ad8942834700cc7bd417190823a2a0b6c2c9190505ae37d83531c49034602485a5013749244f940939826068c0b8809316ca026c6cb86930cde1aec0b7816d02d633dc5dd83f3037a06ac2e985c71afe362c04080af00e2030410f80d0835706f45dd869301262d946b980370b8217346bf8d9d01020bec38e80af00e20064070821b091e06346d18d91228e18243d888c70aca291204dc22f0135068e609824916ca06ac12681a31b2e166c2d885ad1b1636742728d7282e31a946cb86931f8903462458cb88127058c0498d73032a42f46cb80d11826018c1e181af0c5e06346c840d18452026e0b58bba812706540b190bd1b3a365c2eb85cb0e5635fc6c5852d0d0a145c1838093022e38e40688cb905f214042b489ff1382269c526809b182608a45dd83c302e21a9c67b8283050a23343d882e110e20a041a3409b8126172c6c585d71afe14b40ca8d970d0a058c6ce80d10ad2270452685011c72045c34f84e7100d024e0b185d70a2e0c1c0328195217a365c5748ae70356049c049809b013e2eec1148c13078606bc09f81890055145e6bf8d9d18da1d1c25841639e3a177c01b40d1832a365c5748ae7022e036406a80d1182608a40b18bba87e70ce40e28d4507e610e2284c5790029139e06d80150d4e365c35f85dc834b19d435d41778a1220cc68d8829105e220425f8d9109ce182c0bb8377034a304a273c50911b6139c0ff89811825139e28b8d8b0ac2011c44084bf0a1220bc4198d1b1052364446083c515d22b9c27380f7024201ac1738cb90f161bb429a81771e9a066229ad1650189145e28488331a361a6c3ca8cb908c2304c0de821f0492139e5b285091066346c440851709ce118405f8cb90f2a362a273c8810a12145c5b28829105e12fc6c888c1078a213c5748ae7182606f434f82230c1614d46c584e70182158465c846f0f161e144eb89d30dda246453d86ef12221a842f4853909b514d60838535049a365a29acd730c5e364228bc833097e364474585171826184410445179a3636440fc846102ee32e475f819700421e5448a4509910212fc6c888e10d361a7c6c58c130a122d9405f85168a13220425f88e10d361a7c3488d970d4e304c6c58d910a1236743c28cb90186145e30790c48a132204470869b1b161a446cb85990d3e304c25f8d91022e08040618cb90f2213ee307860a897f1a5c4708830890312045af8b6111fe2d92240c4811216240c5c84481970e24045c54169971a242c5c9413d8c9e19441f340d39d7e43c2050c05700ee019c294871f0a121a347e2407981a601dc7e2868d00ce1484284870f0a5101de290807900ca01dc29440798142461409f86a5007604040828ebf0dc201c40278c6f0a420044311850924c6064c10a8379159900ee09f86a5150a2a0c03c80a1007600ac069c52100ad01e6352803716de144c008403b8d4a041c2908b7d007612fc29e807902d22dd2050c91d0a4201de02b8623002204f435282a305521c9438f872b0a12187c30c80a1020a04c429e8b8916fa2dd442a8853097e19dc03b8915032613ea050c0570c46004409e871f0a121cac39482a9054604fc26886a5007a034c01d812f009e1d5c0388b0d162e2c542c78b0501422a3c0c6880b01ea2a645668227102e0de457284811635034e080804f161a167458a403b807a004409f84d10d4a2df454184bf009d004609f84d10d4a025c00882a30552146457c803b007a013c080812f16dd00ee082813116dd004604b84d10d4a00ec08280d30022145c28c8b6e81a704fc3528519020a2be45b7812901a500ee01d8097027e015c31184d10d4a00f428c8af90056013c0808b6f0aa214d40ce88728aa3154490488708a2f025c09f805709a21a94318803d0a2d18c609485828a2f145c0154551853e0a8c438403b812e156c09f80570c46134435285170c6200ac01e803b020a14f428c8b6f1b52372c49a81310a5e154442a830f0616228c4a146318d4a025c28b86310a32372a318c011012e04fc02b862309a21a9442a88530a3214d402780d3020a2dba29ac09702022dbc09480951b5214ec11b45178a322be225fc0570c461a94080855b05163a747e5851700ca12fa28bcb8910aa202c5a48817171a3aac0c681ff164513ee5a4896b06f2205c7558b8c897f04bc1518528893f1c4c305449b83fe07f402743e9815a175c747426180661bd427086ab14aa278c50989ef12d21f348a3885304c10f4e3f0906e85a70f141fa426184c21fa43f780f70802100c042426190a61f3431b9137224e1a8429c8ea70bd1097628680331cc239e48c842418066011c2b0850f0a7a33c44b7891913ea137c36184f0846314641f441a58d3e263a0b9c7110f6e18c20b0c7290f35))) (q (ReplayFast.packedGroup 6 0x197a338c2531ea21614078465f82220bb43dd81d7058a31dc0838c868b530f24254811105da1eec39a85a9060a0c2c258876f065a1b4481a879b10f2160c083925d0a1e19cc6a78b4f0b6235322d4c2ed0f760a8c1508169058a074418385a316c22d6c2c785a116ba197c5ac45a385460a842d48d7b0b22168c6c38d6f0cbf148c2c145a985460a842d785a90b3a359c6bb8523012d05a6168810f062104463dd8735022212a41e481690cbe0c0417f82fd0ce21ae41968d3f0b52350a35cc3c909520a8c150871d0d723d442948519229634f238ec59b0b6216b46c381071add1ae66c985af0b3a35b40838d848ce30f24254873512822d343d6914b1ea20cb232fc169022212a417382a305420a7c147865f176a0c1c18280fb1671197e0b4811105ce1eec338865f058a03ec595465f87920b9c32f8ca7166e16c42d4859d0e8e32845838ca28cbf0b9c1ee914b0652381c33286510cbe198c03981b7015a005c01e86032182464446188e10ac2161c66c467182d204441e484a905ce1eec1858c47193e0b148a583290ca21ae20b4c11109520b9c0b4830b02460c0418382c5188d05a608883c909520b9c037816905fe0bf4338854b058a03cc08482b50402230476489d508dd19c639a87bb079212a4258876f0df60cb462b82c501661a0492e88790a6615c408387dc865b12c443e83e30ca249720b4c111079212a4173806f0f761cd415182a1053e0a3c0b483111672327c15f8bb507ba0ad477c89c7065a32bc0408409110a223c322432d8f7632d455682a3053e1da43b38cb922b623e44398cb682d304441e482e70f7613241828169058a311419481b7173e073c19641698e6a152c3b780b30da2096c40b41118f760b3c08881690ce2152c091871d096119c60b481110e6a0b3c3dd880705ce20fc33884b10ede22cc81a869b0d721c76188842d01651ae608f830b0d5212ac35c46718e6a1eec17382cf100e05a441f88c70222153433880f7023e0c2c45186a9095632ec46d86b98d7232ca338c311098207fc3548101163e2cec2308cec82d3231c0888735059e1eec40382e706022474493816902021a2438e8671204d249e403854b01661804760491d86021eec48e854b119217a248ec3010e6a0b3c3dd880702d20404344853900fe1bd401a84e313c6284c42b86a30a321902463c1110e6a0b3c3dd880705460a7c46088c30e221e647f0830105fe231c43a891c9193152c3f648c78e6a0b3c3dd88070d1e1c7435f88c91251044639a82cf0f76201c17388c706020bfc08880fb02d2230446187111fc21eb434786b71ea222cc25847ad8f5a23cc47a8b5e8f5b2e1c47b8b6082d30bfc18087bb0e6a0a8c14f89410f5a12040b487950f22250c5c38b7f15122a1c484858d171e2ddc4368829124d250e151829f120e242c5418a8517122df443688290b1e1bb43b18b748f5b0c04151829f10ae21d43d68b8f0f2a38245c0858f16f125065b38b610f2a2d742cc858f16be38245ad4111918e0bfc39a82cf0f76201c08881070f2a24a63ee8570924f1d8c376491da15624746cd88f31b29247647788ed1b251f76151829f10ae21d42888d711bae23d46e841118e6a1eec167880705ce04443cb85330e221dbc46187dd0ba647aa088c735059e1eec40382a3053e21d439a82cf0f76201c42b811111b61cd43dd82cf118e0bfc4038927123a24a249ac7cf149124a60fc82fb044606f40da843508760ce444286f5006625f43f990711c85249e18082ff123a0bec1008b2718222f944948083183e174c4be491da0ae47aa088c8c705fe0c0439a82cf0f76201c151829f10da214448e892711c2044403f4929986e242c61e4927900e193c32e888110f210ec3018e3a923b03e42558b62918f1cd416787bb100e0b9c463883103fe247449385010f361b44388876d10a221e45fa869f11c1249e25580f903fe0b9c03787bb0e6a156c2b888a32006011c388896f1ff61e644ec88c108de0f345eb84510266075248ec2a3053e21d2463c735059e1eec40382e705460a7c07d883f11461c443cc869b10ae21d44634915922a32cc4828cb4922b24244838cda918f2cf4671830b196e242c4808cdd1372339a451c2a3053e230c4368851167a338c674830b0d3632dc470890110f2339a41fc2a3053e1e6c388871310da21442b08cd4906304942608310905f17b41858125039a07fc10f8b9a902f1fb43cd48078df625423eec2a3053e21b442887dc8fdb041c2f647dd9c323854674890b05fe36823e1cc0b184e242c61441698f860c0417f830302d22d9a3e1cce116820c3c1858ce5121632ea3d6c2a3053e21d442b8b97060233a23c6c4b1084202ca38ec6891ea2152a230c69f0d3a14020ebc4a903ae1324659831103cb0b9c08741d78792047c0f281d70e8e336c6af8461065206f461a41e5823e0a7c14b854b0bda02cc25885e9115a077c0f2834511720dbc43e8cee83af047c38e81d70e8f0f241ff832900e606f40db8fdb01d60b9c59d859d0b5e334c200c10719850ffe5a9859d0b5e355c0838d4c86531cd41f1887d110240d43b641d78792323c6988d5f07ba0ca4682840107fe383c5ea887d03ae0f8a38ec7a5058e323a37fc56124b11bae022915c8d0b21e445d864911c119364c7869d0d3e1e82318cbd70c5f2c0419b46238d3a) (q (ReplayFast.packedGroup 6 0x1a7c10c821f0cca238482b82fa888307fc079821917bd10be16480f91659109625581a5002e109462384330f8a0c44164842e88671aa40db8cb2884b01f40d2801706160c34212843308821e6c39782c900da2cac15c80f9090326b400a89190d8110ce2128017061a0794185807d129217a421984bf0aad10ce32a8556884b005c18681e5061601f40d284c901da25242f586a720ae313466d87130e8a1e6c66f86e3082a10b42d484af079a493a076c54903da02ca03ec1a5002e1e0c3ca80ed00fa0c44219848109820794252869b0ab623042bc857100de07fc0238ee922ee3fec1e283cd13b210943f088e117ad1096252847106e211441988425095d12060768795034a005c44882c70792314462288791176115632883e2886706943ca878300fa0c4425280ed0d36005c22a8433098222441658c51189e21e419488bf11761e9445686510cfa1a044174455859215e43d28c4e886703e41648b2a80fb03b43ca8783034a005c21782c90616005c627807d0f4a12ac092442f8246047c0f2c7a50d5206dc66d40ed81da0794076830b034a005c16482e700fa12ac08a40ed81da0b9c2bc441383fe03e410f8b2481db1e0c00b87a5052e3824076429785460a8417385830a76148c2878daa81db005c2978553002e1e940d287950f060c442ad82e700e2160c14b84c10d52323c1568d5f082602b4076803c852f224416380291925069600b830706120c1421781a5052e10cc16682e711220f2422a85790f4a2d846ce85a3005321e40144455888a17a42e185ea852f069421782fd060a0c24183801705460a5c65a8aad19662aac48a87a511fe32dc65c887908aa12042f4867d116a1ffa240c575050e238441444558e021ff2219c1a5085e0c141848307002e0b9c219848108aa15e43d28d9d1b26222c2d6848e88ab0c1c17e82e70ce2005c0d2842f060a0c2422285e9097e19dc22a44bf8cc21cf447087110f35115618481a5060e005c182842f088a155c2f44433860e0bf41738671002e06942178305061221e4470871108661e6c39e84450bd219f42ab44458f4a2d846c3859b1b2510ce2bc857d0a7e1e947f58d7a834b10bc17e83050612005c0d282e3059a22441948cb91b3a0b9c3d28578865321e47cc42e385fa0c141848307002e0a8c150829705c611141738cb516721e942e08432834b005c398842f05fa0c1418382bf1182069477982e71d9232c459c89d5017e11bc5f483c9059a03e412641a58d220bf418382a3054203c400a832900e203bc00780530a46494c05781a5048d0ca621782fd060a0c2400b84550a7e1e941948d7a88ab005c14b82e30e6210bc17e830506120c1c92984bf08aa32d459c8433995e1d0c0408cb908662ec225fc0150a1a10bc17e830506120afc00b8713218a1e6c37985411cc21cec6bd8919097e28ec6be88f90ea5115600b829705c61cc4348842f05fa0c141848307057e2304151829f08aa238443988550c1e19743128d8e88ab03c40fc87110f361b8c22a91170411115603680490e3a115490d82bb006204d40af471d80da1c741e283cd0e8e3b8c3b4ca01130d1d1e5e78bd120dd1c7663e82ba888b160c2bc857d0a2614fc92387a50a4636aa217c2bf002e12a439882cd00da10bc22282bb1df228dc4d6891905ce1b0400a8ff10af11b062868e608ce31a7c34d80f08a2f12a425588790866238434f8262885f12a42558305060e1c7443c8433085e19c4470442f89521c7420f86c1120e242c17e842f19ba32944198443193110be46d871109521c74217841f10f21b0448380170e620afc166806d057226b47a082fd0ce622d43e98747088e0f348e5906f07ea0cc4727801b0a2e0d423a3c7ff19511c7636089071202242c25582fd05460a7c66f8ce710e620cc64d844b049a2fda360c01709521cc415f82cd00da0ae477c8a371fe91afe16481e28d7312ac62c8c93088e240c5f18247191d19c634f869104c5197e43c843a810704240418b668b5f12ac25481e28b5332946538b3711fe08bc655842d175d05a63f685e88223152c3c6401785460a8414f828f0e6a1eec08882ed002e04642bc8b6b0a021e6c07886d108c2238444088790eda1dac16a830524a612a41e48d431a8223fc6a2401782220bb43dd873505460a8414f8169059e201c2d4830b09821aa40db801710ea2e2470685af0a52372a00bc1b70d521cd440388510e221e6c32f8105002e336c64782ad1abe10542078e0f0fce341200bc735100e214447c85af002e041c6e6401780e2105421683ff016602b41e68763002e456a32fcb8716622cec47c82ad171610545a945a98e6a05a416787bb100e04441768311022a1aa425581b703af0a8c14f885710ea36520dbc6c10c921afa0b4c11105da1eec25485a9036e05a416281d1060e1da4194848103ae364c6ce859b0b5a223c6c3848f915a35ba194cf511c12161428041d7890216c42d7859d1ada365c6c2888f115906de2d4811105da1eec2648305061619c40eb81b7058a1a8c59841b786520f243a381b70b5616645a7810716a10ca61e48b3316aa0b140db41d786160c141e4811105da1eec0eb859b0b6216b424782c5036e35640838d4e836f01c419481bd036e3f6c075448f9912041c24741d782220bb42d484c9061619c418287bb03ae0b1464785af0b3a) (ReplayFast.packedGroup 6 0x49403e8253135a38b477983c5059210642d786ab095e10ec21a8a55133e221419c87f284a7246420c417980521f142808179006d091619c920106a505e608c80170e620bf417f8539005201f4379803509c6279448c86ab1df228ec52a8e2d202a3bcc5bd83c50592069421a817903c5069619c915906a505e615089ce824b1f1418085c50a010466014807d002e046418583070246049425582c9088104663e281190fda04642ba802900fa005c0bc84a9112206940ff86bb09921944339821f18250696254802900fa15c4023855b002e1acc0d2806b05960b8c08482ff0e620b9c25b8c490102096c5cf41a5802e2244254873105ce0b1c1e48ef31df2271c20481c50d720c1417e8c9f215232e20bcc11902f20694102c1e302d90696014807d05ce005c39884c10ae2011c2ad806b059212dc0f0825703f2005c1648029034a0bf41718b9908a6020466841a58212114c6428081175905e608c8575005201f43e2801703fe1aec32886750ce6087c0b680f91626104c3a18b2882db0b34059411980521f1400b82a1053e14042f382ff05fa046405985af02120b1c0bc4119805201f400b87310a1a0b246a88ef2822b472c0f380c190ea11e203ec7c505da15e42804029822a19bc0608205005201f40d2801702321e9429f816d061e0b2463f8b2f0b36320208cc31905ce046208ac0c1040a00a4172807d034a005c17382c9048a0454078867104a614fc63f8b2f0b361adc64042538f8a0c64129831086331f142f44245802e0814164802905ce030403e81a50956252412286a90f8a04642f442459902319c29f830b061a17a2060c20500520b9403e81a5002e030425582450d5206dc33b855506320c341648c66848b00a4172807d0f8a0c6433b82448633195425f4245802e155c10240c1840a00a417281a5002e0914060864f0cc2220443c855506320b2444883c918b9091601482e702290306102802905ca01f40d280170652109418884c111220b2c6458b35018203c41228bab039e01fa212c205002e15643e24329840a00a417281a5002e19f445d85590631081601482e500fa069400b82e700e2043c07880ef0ce2003c75f8fdb016216bc0da867f043a078c2a982451122170c636402980fa069400b8425040a123c1948029023e15243d28e090cbe0b1c26084470622098c3be87770d3e23842f5843b175206f438083e711160d4a380ccd7167e166c66f45eb8cfa22d43e985eb150229fc59c8b3b0dda24243fe8b3c8bd70a8c15086a319a6165c2948cc28a93152418c8891058e17aa014c017034a01f42128205091e0ca4380831911220b2c0148c508e03005c0d2807d084a081424783290f4a3824164865f9896313c626830f0b362caa194c6b906521e9429f865e86531f1409285e906320ca444882cb18a11ae608f80b28cbf312466682c9061e02ca247c205084a069400b87310aa6123c29c867f0b5222442f5cc510b8721e445d45a9838a078c71d806d00623bea2a9c2c70d7d123e102842500fa06946258c49091e311c185830d04b62cac2c885e8891f005c25485af0a7e0c663e28830840b109400b82ed0e6201bc18c84a9040a07142d78e3b059200c415c89b112ce123a102c20502660c6425482ed00de005c39882ff0602069425782c9057226b42238553037e0f9c0a48bcf008a00c44a64553895210ec21a85530de220222a9c8850e6201bc16482b91df228dc2a08752888f220432f4205863212a400b873105da0bfc18081a5040a38b44cf8ef3078a0b242d780b3087621e48e142058632109400b89ad1232081416485af00fe005c18081a5085f10640594421a21a238220cc539139908164d88967063212a4176806f06060bfc180842500fa081420c869104c607142d78e3b0062021404680fb1a5910660d2842f1362259c254806f002e238420c8553084226b47db806f002e0a8414f8ba900fe0ce40d682fb008e111c8ac91ca888f111c4d84421936201bc00b82a1053e1084131867300fe06b445a82fb2396011c223c13724391066254801705420a7c20c85a9086a098c03f81ad0b862f8c2238c588b8712a43d289070d6622d48e58801079a316a2d4c4a90aa707142d78e3b0062123e2a0808c883312a420c442f8952220443c841988761ae44808c5d088e2f9a102c31909520c0c17f8425034a1a7c10288e1110221e421d82470d72242c4808c90840b1a7c0fc8ec913aa0c6425482a3053e0bb403780170e621e443c5830305fe0c04212807d034a235420c83cd22e60ddc10283e7153e31645508901120e317462d882910ea1ff4376441983f23be451b89b112e62f5c217822303ce0bec8e5833702a6011c378888b083610643a98bab0a7202cc04080c4885f19440de81b5087610d445a835286330bb403780170e620bfc18081a511820c6463180f3165a0ae405f8ec917be275434f822308de11c40dc83cd07022f5c22843198f221e2c176830305fe0c04212807d034a230400b82c70592078c0598fdb095e14e421786f3091e17ac131850d00fe07e434f803509be279477c89d3202a114418c8bd6891f1bcc2e980370a0e029c4f286011df2267a217ce090889109603e81a5002e12ac212830105fe0c0c176842f08820b1c24781b70889123e0ff84ab00fa069407689490bd6123c3538c0c891f)))) (q (q (ReplayFast.packedGroup 6 0x1e9471a8bd703ce1d8c4cd86a31be62404447840f1b0902761e28201008a14549158a971cee309c0e888ff1c6a1d8c616409591b6235438887a50e6a230400b85610b3216742ca84d105f608040dc83c524562a645918c171cee019409585450a9a027404a81d106a202fc01541d186ee04e43e784f708e506e617d820111b6005c0dc8b2316a60f345eb898f07320bda0dcc2fb09a2236c00b80bf1d3a079442081a710ae43048c883771599069e10087110e6a005c6b08dcb186e01941118219049e06e46ca83cd095238d437b8d8282db047c3d2873502ca042429c81a703a205b42b085990b2a13443898057228e21540f2904f162e238443f86ed1ee61bea0b6c20511c2199443c816d043e07bc47f85b112162e0c1278d8a83df37cc480824b1b0905b6115816d03dd08ae02b86a310aa07946f8416d840a238443c887f0f4a1cd446080470e0e05b430384f513ee298c60186fb0456241447f85ab1bf63f2c6dd422b961a2c3c6ab86ed08b61e4466942058d2e05b424f41ef808e309c2d885ab0cd63d6483341d184020e040e881ef0d3e1a5c3e18bfd184a0ecc30a83ad04f23a720f7c20111c2199443c8223185a23fc61341d1870208043d287350ac21664389879b03de2384332822303a107be1c082010d3e074680e8bfe834f047c0b28109002e2204470869f0d2e069c100838103a2158417385991d3a02fc5f941d1802e309c3e18bfd11fe0ecc26384151859069e24f856102db1a8c3078dea823f04240b6811e82f32f5c0f38149066d05b608485610d4605b417d805710aa0794706416d82ca042417386a319b61e2c2b0871309a2080461a869f044619943288663037a06e4470854f1abe2c5473b83cd10ae2f5c19b88331c19059608480170a02043c08f85610e26342c3cb86e305ee0a5413a82851f9625c423c411f8d4637ba087c0170f4a342c38887130e16230c2b08df5120a23fc4858dfd1bfe36341e0886d098e22ba084cf511c1200a6349868d002e14040148e9d017f016417b40298a02005c2b080290e22342c3cb87a50dc630a479c82f70402175a014c8c30c1e37b200bc2a10546005c01481090f4a05e40878165059a02fc25585af023e05b47ed81a703a207bc7a8868d1d3a158428985231b6d07be7ae81e50ac237bc47b8df883cb1c4c7e5850683a31294150829f0a5e2c1c03f82630d3a161c0f241a782f202fc255811f02ca0b342d78fdb02da129408782e7021200a418181a70ab614bc583807f04c61a742c38e9d031a01147b741a7894a0a8c150829f034e01fc13181d10ac2079674e81ad0319074666c88f719a5069e7a8868d1d3a15842898523197d02fe0bc8165059a043c1738109002e02fc1868303061e10cc59c81e302da3f6c0d38cb10ac2166c74e8cb30d1a3d420d3cb070d4632ca05fc7a5034e32d41808b610202078c0b680bf160e1a8c6c940bf8f4a2d846c38445017e3d443498c0e834f0bfc0f284c082cb043c03782e7002e1cc408487a511220b1c3798164821f042400b822b061a0c2408784a9058e0742087c22b02f201c408782ed002e1cc408482a305420a7c1478205034e03bc2c1825703c6491401e81ef21a9095e0bc810f05da01c40d380ef0b0a03ac102822b06120c34084802909561aa40db843303a236646cb82ad1186118c6a08d15037a21f410e83e703cd069e115830902f2043c150829f1fb6069c75f420584560c340bc8071021e0bb40848029002e0a8c150888b040a0054077852300a5081608785850b0622b4287829704ae3d440db8204852f23a44818d7484af373c4758d6c84570bb400b81090f4a00a428085850456095c26086a9036e079470888c308ba119c3888d5f186a1e6420a81bd0e76383c10e83e71116472a12bc22b060a0bb40148501002e04243d28891058e0f246498c4f18b242a433e8296845705e408782ed002e04243d28311059a12a444883c91a862d846ce822b0b4505e600b817902121e94124c6f31fea28ec48c91351ca2068e2868e4c82f3005c084853f01f61cc417382c903450496255807e82331cc41739106821300a400b807d023214e409281090ab615c42e0804702f2095c124806b0e620b9c16484b703c203e40fc84c10b52098a124c53905c63ba40fc81ff09820922171c0350de644ec4b7425782f200a403e81090ae2011c08c855b024a005c03f81ff04ae0b3476087311dd21bcc257896d1d9238b480a899f078a222c91c874684af00a403e8119024a04242e0807f03fe12ac2b880470ab61f1400b82570e2203e417182ff206a1e6437186e50dce0b2487642e38f5a2d9a12bc029021215c408c85bf05460a7c461887310aa14446eb4179805201f408c8179002d094e4fd897514da01fa0bcc5390e620b1c7798ef9146e1bcc5bd41098f8a00a400b850105fe0bf40bc84a9058e04220bcc0170de604643e280290a020bf417f807d002e094c08482c904ae106401a89e513de1aac77c8a551c5a40541e281d702f2078c0d2843483af01bc0998a6f029105e6014807d002e04643e2850105fe094c12b841913ca3be40bc85d3133e1a9c0eb42578232005c3e280290a020bfc17e825302120b240bc850d00fa01bc39882e50a723b040b78435078a24fc15e4253895601fc01487c5023205e42e988f1002e140439882fd05fe) (q (ReplayFast.packedGroup 6 0x223c0ee40bf8052025429d82e70da2230c04e87830f0e1464664409d8a0e140c01b828b0086181c10080ca812b00a400b8095013a1f24394803707e60a2a04ec0950e2602fc2838503006e0a2c02186070402032c28c809c82130ddc3e78bc4819704d44618381030a261c79d8f0914ce47b44108851232102fe01480950e6a1c4c268850d013a02fc0658e0712ae1bb442887e110d6230c6f48ddb0f0a2384667869f0186307a065c0bf0a1a027439a87131f9621541bc88c309a237a45848d250dda0ea443f860b0c3e238205fc50d013a1bec42880bf06f221ac69283a900ae1a8c8a38f72817f1bec42880290daa230c04a87b5017e0794436801b076e0ef40a940bf9bd21e141738cce813b005c01480950f6a1c4c04e88c1017e1b5437e86fb0196042430386a310ae3dca084c50b1e7201341c440cb85f60ddc09c8e9113761aac7e740bf802e02543898735013a23043d084d122b602fc0f786ec817f0bec1bb80950fa602fc74e81e510ae20f469240bf802e02543898735013a230405f87a0813b0bec10080170052025439a871309a202743d08b0b05ca016c065810922b5032e00b8029012a1c4c39a809d05f6080461187a10daa032c34986a31bc9032e1008c232456355417b83cd04ea263a04ec2fb04021ed438980170f0a236c06586d50dfa1bec04e88410a160134173838902130f340e8409d840202741bb898f0aa1032e17d87350e2613448ad8377019634ac37688411591032e41d809d85ce325a04ac0290f0e025c28c82e71979016e3e990c10dda1c843e4402980521a8c02d40918cae19842c340298c661a44347802880b7025400b809d05ce016c25480910196131c14882f719a6163c66540cb9b0a163c6bc409189520b9c00b8cdb1b260bdc14884c680b7005c04a809d0212016c0fb87a5068d016e04a809d0122006402d8de11bb21e942b0900703ca215c6f1405b8a76024404a8017013a042402d80b3200e032c2c785a10e6a36d40328e270a51032e00c8def0ac2079442b8e0c8123016c00b8095013a042474780cb0a761cd404840cb802e025404e810905ce378466587a5021e1e2c048c02d0edd016e00b8095013a04240f18101019604bc04f8091002e0a9401c80b11d1e016c08d80650b5e13340668d84821303ec065812b00b601940668dd91bde16846da40cd8ac21d22065cb8716fa163c5ba409d813a0f24066409d8196059404e87a5012a07dc34484b1016612ac080842d16bd03360658165013a1e9404a83ff019a07dc3c640cd80de0b9c39a855b012a0cb415f82b513623be44b989c7019a04243228e9504570d1403f410987ba452c43e83e30ca2198c45c85872321032e04e8107021216841158dcf0f2a032a115c01711ea23b44738d6d1b9637341e084cd098e093c20a8c1708be3532084c107012a04220b2c095002e03ec29e8b7502560194084c5191b51027604a8de10a7a0274461822b1c21027604a8de1002e40343ca8e1105ee0a4413a8d3108ca11340b28c351b261954331821f098e093c29d8688812b025458386a302120274115c7952019027608486a3012a2c1c708900d0212025458386a30a5e230c0b28d31002e02720b2c46508b230d46af869d2456161c17d41098d4602545838109118605943ca81070a32373a102c2a9054a21544398e1482cb04243d28017012a2c1c351811f05ce230c55d8ce10d36238443f8879050e337c37d86f7120223e46598cdd078221b208fc26705ce0bdc55c41098f4a1cd43518095160e14bc2ad80170e22042402385870d361a7434a8799023e05b40dc816503df099c17b41b9820e143c57d416d97ae44ba0b2c095160e1a8c3d287350e220424304852f0b0e195c34d869d2182059434a865902da0dc4232845708963ce46b18d990daa0f8420a841082db1e948608095160e1a8c39a8711021214bc2c3869b0d3a156c023811f0d2a05b4376907b1e721bdc1c7887482db025429781090b0e1a6c3518b0702da06e447388f91a6e20b470a41b99a6a385c41688ed1c2505b604a8b070d461e9439a87110212182429785870cae1a6c34e90c102ca1e6400b88b902da027469b416d91ea23b422f816d105a365420a8d6082db343420a8d1482cb30ec47a88ed11ce303461b8c390ec622e420a86ed180a20b422c8bfe823f080428a8a9b187623b44738c3718721d8c3768e35105a0ddc5ff41098e221e9439a86a3012a2c1c268857f012e0bec08485190402373c60b8e01245637346a68763079a38d2084c0970f2a1464065c2e71985027613a82f6812b0594084811f0f4a1cd40b6871111aa0b9c3cd8095013a1a8c6ab81b91066032c6938457184d06e65868b0f1cee37dc6f888f91be619f445c8763084e1bb471a8d0310760c5469340cb8e222c3439a8b0f1cee355c41488330dda349c3b38763088637cc6c2888f0782485c1278b7d1d8a0f3419b409d8d46032c0ff816d02120594460811f0f4a1cd438888db05ce1e6c04a809d05f623545868b0f1cee06e40f78d851bee112c4198d2683df07bc33e88b90829032e1e2810902ca047c0b6871105ce1e9439a879b012a23040658b0f161a0812065c5b11216459406542058212047c3d2873502da1c440b282e70f36025446088db013a39dc0dc8c65184d07be3e78df311f2143c52481988373) (ReplayFast.packedGroup 6 0x215404aca2d0c6600a402d85830052016c38b80e909a21a8c00b8015161a143404a8187154904ae074802900b6134435180171186160c7268a2d0a1a18cc5868095030e4302074c02900b6014c351885701d2230c2c181e5145a069a074c8570052016c35180e9145a04ac04b8fcb034f18cc6f8412b80523932074c85700b600a4435858301971a8c6f8811b1bf9016e28980cb10ae016c46187070f9a414202dc05b0196144c290871110ae1a8c0d38029002a372c57c812b1b921e9439a824310ea1c8c3768829105a373c3cc8d2101d2119460b4243876e0f046908d6d089a11246e78795198504ae42b8dcb0e4e1e0c3c388751b9e330c1db84631a41032e351851300b6069c00b80cb0256061c8608205961a22b457c41a7a30a2bea0c3c7a50f9237244568dee8257144c35187070c1e21542768f890fbd032e02d85130d4600a437c80cb10be1cac461860f002a2be457d8dcf1b7e1a6c8fa82868197144c35180cb10aa37c44568dca81971be428986a30fa61c3404a801515f22bec39687790dd902563e986a3230a22b43948b0d1bde41243d2873480b700a4026c6350a420052016c067002900a602680290a3e00b2026c05b009a00b401b80470ac2143c01a90d300de297a014c02d0a1e013401487290e4e016c016856110ae36e202dc04d005a1584014801705ce016c3e480cb0e5204ac3c2877b03de061c57980951b79061e287802c825715842878cbe80b71bec173804d005a011c2b080290e6a032c02d88c10f0a2ad455b90c112ae1c1c095405b805200b42b0804d05ce032c00b87a103de061c02d850f230a2bca0c3c04d005a011c2b088c30e0e2c444ab812b86f21f443078e9681971c443c0877d1186336204ac8c300b50136173802d005201343da87270f0e02443048095111622d442b8ce6812b00b4014804d0e521e1c3c18017012a230c2878cc8812b1e1c3bc877f01950136014802d0f0e1de43bf8017012a013445682e70197144c5578ab100b5013602681ff002e00a43e4802d0f0e1e8c173806f0195047e32c90b88197024430485610d46144c065811f0b763de437f411f81ee03ec3448b070801032e44788b9198e3a9466f404d812a005c01487c9009a00b43c1877f008e15843d186a310ae144c774896f1eee27d47db8a05237a3b442dd85b30c0e1b0c07b810101f614e40b6847b0d11027617383e7155102560168561008e00a446180950f9a1c1c428860f1e4902563c38783115a143c065404d805a188c10080290f0e041c28782e717d500b6014801709a200b423b804d05f6011404a855b0a2a02743e4915b236e430204ec029012a00b402682fb0e2e005c23b84d1052a0a9c39387791c6a0ddc1d2804d05f6011404a855b0a2a00b4583871709a200a400b86a31a66215c3bc805a812b025400b8029009a0bec38b809d0dc61f2c5eb87a1118a0bdc3da82430509027600b8029009a1c5c0168477013a140c69587290f921cd204ec06f05ce005c014804d05f61c5c016847709a2181c30e86a31ea2047c37687350ef61f246698729006e330c09a859718d5025600b8029009a0bec02282010e2e00b423b84d111821ddc71a837705ce0f3423981d113ae1f4c7a08d2b0c0e45e2026c2e7118600b40148713009a015c305861f0d4621547a8809519c238543c381e4812b1e143c181e519b901361738029005a08040268e090f0a02743518bf2809b0e0402282010e260b9c4618029002e00b423b84d1012a01342ad80970afe1de43c38515199233845fc8c9d0dda16b4354822324560ea45a086650ca206d465689570656093c1e48439116a1d7a04ac20111863d440c386130d1a30ca026c71305ce230c0148017009a1e8466c8ce10e6a164c3e48729199101361c088c3005a00a400b82f7203a0a5413b8d370f9207943af8d3911f634ea016c029005a1ca409582fb012a40dc0268528821326f47818fe4812b13440958017005a025429d810903de430442b82fb04021a8c04b850d1f96081461b8df11c06164430e8b892456069a121c56505ed08160c3820100521ca4615859117922c9a0c3c6930d6e194411141659bfa31042c88251172d04ae014802d02121e1417280970e520254461885502560594100804516e60e043098a6314ca3f2c7fd8f031bfa39bc2c880c482cb1c4c305861f0c6504ae35182050a51042600b80950a7600b439a8713012e13443d086a30212046c08f812b11c21a5c34f849f0402184c617412b8c9e197443f86ed0bfa1bea08dc6910d6e043e32788e0821300b438980950a761cd404b87a109a20bec46d86330d46005c39a87a1023e4304084885711b61cd491582e719ba32940c38829079a1932084c2e7040217742c68bf2813b1a7c210402d8052025429d802d013a230c3c187870a32032e1738cc8813b1c4c04e402d805a025429d84d10e2e0bec065850323ba456c30381088197146417d80450402025429e80cb05f601142ad82010052025429d90cb0a2a00b426886a3021e29d434a811b182e426c43d822282371adc39a86730ee5043e00c804d01623a3c2e882590486305a065c2fb001e00f409a86a3206e02fe31c8f6d02f900b604a853d005a025429d86fb23d602fc17d82010db200a404a853b0a7a0b9c37d875909a2156c2bf87870a322fac663909b0446))) (q (q (ReplayFast.packedGroup 6 0x4c060d06f08623a9c25840b98196016c46180290a960b9c06083c5079a0f240fb81150e8e04ac05c804507023a148a940b983fe230c00b8149066e0e1c1cb82f7099a32ec05c8be88257152c0908688822b00a437186d51d4e1dba06ac37907021f648c740c180523a9c39a805b01820de41c0814906e2152c06a84b10ede1b5419b899b065a106a06ac06f00523a9c39a805b01820de41c0837105ce032c461854b057e07dc15a8ef91d92271c4ea8e3f01aa1dac44284070672266c03f83450fb1035636a86fb13360ce474a40c18052032c02d88c305ce11ac4ec90230a9603043668a24819700a4255812101a9030603780291d4e1cd44eb89d9141e408c51282b50d920afc3b886fb0edd016e014805b05ce030407b8121095607fc08d812b022a059410c837717d22fec13a80ca82cb0454095805b023600a4060812103fe12ac07b82e70e221cd475383cd02ca350c0378535118223cc3cb85cf1a81059608a83cd00523a9c39a871100b6046c060812103fe12ac07b82e70a9601bc06583dd0a6a099c0fb894f118212c43b78a730dea1e5c43e86d72476156c1f3813f007a077208ac12b00b6046c01480c1024207fc25580f705ce152c00b806f018a25bc4b68ffb1d9227640b282f70e221cd47538295052209d408a8219181e061c77f81a7806a04d44a6418783fe01bc0628f77133212ac1e2853511e608f208acbd702f205241e28451056a230415f832d022905960ff8be9043205e40de821f1d4e1182095c0290182048400b91e28237011c02282fa819700a400b806f05ee0f3429a88c10e221cd475387988183016c17380290a96005c06581ff0d1203041df84c681b32f5c4cd40c1818200a42a5805b05ce032c0ff8689079203545558aad193e1cd475390c107ba0cb4539915b0eca32e2060c0290a96016c17380cb03fe1a2406a801703de0bdc7538295052209d426380c108ca345c56288ed218221d468c40c180b60b9c06581ff0052152c34483c900de036415f82b51df229ec00b82f70522131c13a82950e2207bc06a811b0f2a351c57583dd21822f5c06040d98052152c02d82e7019607fc344820105f63a9c39a804701661dbc19681df0a221bec8698178819700a475387350e22035402d854b01b2011c06588c10f2e156c2ba90cb0166232433a81070d76144412d8247180d032e06a80290a9604ac23780cb078a0f340bc412b80b6036402389d913a63fec53d82f9023700a475387350e22035402d854b002e1e6c2f385e903de03a48608e6d05ed03a63508a7310ae244206cc0291d4e1cd438880d500b6152c00b84d10ae20bec3cb879b0bd223040f786a10196430442b89d314e629ec48840cb88e20ddc5eb80cb0042114206ac0290a9612ac2548688819711bc1e683c917ae07dc2288013016102563088c3280b700a42a58ea70af22e9c3888d0b11aa1a4471c85e700ea019c02d85250e2215e47538d0b11aa152c5d38e390bce1cd403887251c4e1dac0fb867311722524877824d0971016e03882fb1d16185c931905903520932016c6fb0fa63892014c029002e1a8c02d855b002a032c3d290b3005a12ac0db91e31b2501ee38f8160805b00a4016807b00b6156c04a82a7035a01fa04ac529002900b6014805b0ab600b203dc0cb0f4a016c2ad8029002e01ec14d82a90f92025484a853f05920b7c3154095802e032c15487c90052016c2ad801500ca0a9425581b7099a111203dc0170052016c2ad80cb012a005403d81b701b225c429182fa80f7005c014805b0ab6032c04a87a5002a425429f82c900f61f2429182fb10aa03544b88e091bcd01ee29f87a50d460a7439482df190601ec64740d98052016c2ad80150e520a9c06587a50d46005c25581b7099a364a065c02900b6156c00a8fcb0e6a00a402d855b002a461435180cb01b21df4074816502362c5c0c38ebf228e380c34b88e110fe04ac91241878c26380c34b8e370c51059607480cb01b21e14014805b0ab60054394850d0d461484294805305f6497c81b807122f643ea074c0cb01b21e14014805b0ab60054394885710aa43ec92f852881b300a402d855b002a032c3948735230a036442b88550df643043e987111c6a099c23c85210a520bec15283a481b300a402d855b002a032c394851f00b6156c06a8029002a032c39491850a1a1a8c862860701b22c5c8608bc9171216447b940d9805228b431940d580b6156c3518029118638540db80d50d1a1adc7a8864b0cea37a4312862917ba059429681b30d1615ac101899714050356862860f1c15032e39a802900b6156c00a80cb0f2e1c44389870b118621542918e1900ca16745cb40cb81961a4431940cb81961cd402d855b0d4600a4706859d1712035406c8697218a183c70140d98d462c5c074812b11c1035600a8065162e1c443cd80d501b2061c5eb898d107220ec1e68377032e35840df81ba830f4614563412b8c9e19743308879110221fc7098d61111e0f343018fb881d31cd4014805b0ab600548c286fb2182238443f86ed0a421c4a065c7350052016c2ad8015230a1a8c42b88550df61c4486088db1c6a0f34065890711f218cc56b8ae516320f7420a40cb8d462c5456c813d0d6d02567e5801480b70254074812b0052016c029858303ca032a04ac02900b60252074c05b0052) (ReplayFast.packedGroup 6 0x31210fc6f10a7238cc7e7420f807a3b041f48036830f1efc29240e98e221f6c0c34093812603a403f41dd8e620b1c77940e983ba00a42bc803f01d20d148ac81758e620b9c03783c92126293a074c0290af205d4100803f03ba2244254805b023615c42ad8711002e1bcc28880e882eb00fc0ee805b005215e408d855b031103a608880351236279411286cb209a181c775816d21ba05e40f388c1176603a406c409383ba12a408380290ae215d42bc803f002e07fc35384cb0126072c11c81751339024e3538891012614446b686730d75077602d80290af215c42ad803f03ba07fc107888b03661bc408d89371dd225bc4b68f411d92393c140420f805215e42ad805b03ba07fc255803f036615c428886f30fa615e4173811b0ab61c444c28111006a246c8e589e5044a1b2c1e68137209a274c303838b064d077602d80290af2046c2b8855b007e077429c86f30406083c10089850365083e2b885110de6472c73a85791df24052101c5110de6222c42b8fcf13ca1aac7c48a550e3613c20eec1e3005204842bc82e700b6046c2b8855b007e02cc15f91ff04021cc403782b9135a24640888198837f079c06c41bd80261a0a0d9c11b1dd225b476481ad9c5a40541e28bd70e8d062616381e0830f235423c4183826e046c17d820106ee05ea0bac91902231bcc05340d5806a04d44c1817c819700a425585af225102e671682b7057e46ba02dc0b90956060c05c84a9019616bc252805b110a03541e283cd1345035605c8029007e129425584a90b5e032c06a805b11fa2214090811106a62ea415f816514c629948118f031c5a10a403885791c823b8c6d641118fa204dc19383ed14ce059202dc0b90952032c06a85af0956129401f80290222016c3e88137064e282c1f680710af2299c5b98dac80b700a401f80b9094a12ac25485af0196044439880d500ea04844618353030e0f5c0ba8ba9057e016c13186af10aa05944708a631886408c22782b680b700a401f80b9094a12ac25485af019604440ba824d019602e425483530fb2016c00d818902a60ed413c83ac80b702e42d780290956048425284a900ea032c0c383d507ae0d4c3ec80d5118600fc02d899b1a7606b4470405b82421f941da81ad075a088c13a807100b505d605c84a90b5e00a4255812100ea032c0c383530fb20354252803f083e02cc257815302ea00a4929885502ca463451441758fca0ed41d6829302e906b610786130721061e25483530fb212ac25288c3005210d48378439029205340a7889d1162199c357861304c6145c34c8d5c82231cc403a8121078a0f3419a87d906a610d48378439057e00840a6814f113a22c405786670de600d429c86af0ea6098c52081d7041d032e05c803f10a21f3444586f10222032c3f48443149e296c0b24111817212ac0c140cb807e00a444586f10e621f3442891d50fd2293c77c852b1c5a032a05cc0b905ce00fc05c8111030e06b422b86f111161f3442887e9149e3be471641ad807e230c08888510f9a061c1b8838106f206b40a486f1111611bc1e28eb306721fac4f38a7d12221a9c03f802902420444428803f11161f3437883390fd629543558a4f1df202e41e481e30e623bcc15f842e835b1bc4445904313ad061e01f81110de2222c3e68851207605de4288164822302e401f8855022205dc3ec88c3002e0dc41c080d5133605240608891098e0cdc0748da10d0a367a0bbc11110aa02e4461803f02ca298c533902313b6489c1008149133d059646181648223215405c88c306f204440b2c82116e60546303860f093d04461e6837914ba299c78489db23ae489c09b81ff00fd03a640081771b4503063ec834d070e266a05cc0b9079a00a401f80c110a21f3444586f101961c1c7ff40cb8ae61d5c00a850d125e41c48bf40c181720f1403880291c72230c1fa80cb070203042b992631c8207e4172847121e62dca065c7d9078a052483783c906a503061e280c100e200a41c085a50092185409a89fb1e7606140fc857909710306461801b00a63afc38385a5211e18544fb8a6318061f6419b906f076238a205cc071005238e401f80c113ae276448c90471e8227d481180b905ca15e42148015058e1cc415e800b0006475c69480cb00a6169475f40cb80e212e40fc87d9227e032c3098e6e81970d4c3ec818b133502e64eb89f501723902060c0291c72230c06582e501823afc1c0846d03f215e407840c18182032e03880291c72230c2bc8150818300a471c807105ca016a05cc5a51d7e016e2bc80ee807f00a42a5805b1186032c05c8e3900e2059406082bf1f7a00fc007803d06f247b409b8f09242227540fc894b08d503060608165017201c40148e390196016c461854b1d4e15e400a8ba70a1a1a8442a8111015e0714074815105ca03bc7208ebf0c2a45aa0a8c46b08de0e0470d8dac81d33a9c39a854b13aa274c4e48a7b081203a408ac8850c89044600a850d00e2003c74c80ef228e07e4172863708de276c50d403f818200a405c8e390a963ef408a8013007e00f439a8ea7065a1dbc19b906f02a21bea060c0290a9602e471c81f70166071448b805b01820de42f087350d0d030601480b91c72152c0fb8fbd002602cc08a80c11d4e0442060c0290181059601480b91c72152c1e283cd079207dc7de81150166)) (q (ReplayFast.packedGroup 6 0x4692065c33901b10256536819880b7078429c809501960554009803302360bec330865d0c9e195c014805b1d4e156c4ca924c83c3025406581550e6e004c019811b05f61f6c330865d0c9e195c01480170e22235402d8ea70f3207bc28881070ab613c44f989e309be1bbc37a86ed213a49345818aff0b8238020aac2fb0a22235439d8711002600cc035811b05f639844f28f891eee13c4279855b0c0e1e840b682e5213e085a065c013006601ac08d809505f600a438188d502aa07fc0f080cb02da144473089e5042f251409b819883c3025446a873b0e061b0c00980330fb600a400b805b1d4e1e640f082171e71078617d8607064505560f082fb11aa1cec381801300d6046c3ed802902aa016c753855b0f32033c4b789f5043a3ce43038206843b005c10bc3a305ed055617d88d50e761c0c08d86610c9e155c065816d0a2215043648703006601ac73089e51eee251406781370ab613ac01b87971bbe3ad43d181551bb9032e17d88d50e761c0c303851122fa279448c8f8914763f0c06541e185f6235439d86c90e06004c01482e51ed61e843cc81070f463a9c2e685110a8236c46d4815591d2420a04ac0ed05ce03b432b822302aa0254100801300d6046c330865d0c9e00a400b81e10ab615c4067896f12da48645008fa1222a12a4263807f03e607345cd41e18e76230436487030cc2193c02d87970a82155c3d18c1b03c230548418eb511d230720f0c50d09d225f204ac201002600a446a809503c1083e09a89ae82ab055438b84d101da080432b82230fb6198432780130052005c10788c10e7615c43d0805b0f2e07bc2a0855712fa1efc2ed86ed183a23a447788f71842307c60487fd078221d2107c15501da080432b8223002600a40f0c6610c9e23542b8805b0a82155c611415581da080432b822302a9075e4798c0e82ab235439d871102361f6c0098029002e055417b828d04ea3ce430381e10ab6016c16481d683c32acc77441d78cc2193c16f85410aae2f820aac01300521e843cc855b1d4e0b240f040958cba195c313809481db00a42bc801301da00a402dc71100b503b600a850d1cc2246451d87110e762354065c79701271e8c7fa405b9d4e2354685403f9d16215c303863c8027004c0d280ec8027024c06580291c72004c107805b007e0554069c21101a5069604980cb002a00a402d87110e7623543cb87bf034a41d417d41a58196016c04980291c72004c107803f02ab0ddc0aa40ed8126032c014820f0026016c01f80ed06ee38e40aac6f3029b00d400a850d00e208d4745926309c2181c0fc910113c903b600983e7019601c401480931b5a12ac71c80d3042e016c17d801500260f3400b86a720ba133488b8d408197083c0098137079a016c076803e80431c4439d890d07bd004e0aa820f00b600fc0148021078a032c53991cb026a004c076c11b00de150c716401382aa00a401083c5019629cc02d91cb041e024c01f8e3900e21bcc00982e5046a3902009c02900b6024c0aa80150a1a00fc379820f006a00841e280cb14e60d4c27089e51df23f7c71c91cb026a1cc407682bd00263a640038269207903b601a86f30e6213844f289ef1df2210c81280b88043016c5eb8155041e00fc3988093005205e4076801b00421bcc01a814d002a12e428681f909c227943558ff71fbe29540bf81a506e20cc20a6c11b006a04d4173806f03ae4874932894d13de26c44bf896f09c63bcc8128fa5132103b6107805b02f204d45eb8155012641bc19b833906a60dc40768a79002903b61078155026a00fc0d28f2f1fc9032e06582bf00b605541078093007e00a4379803501da006c0998013004205240a6815f235e12e40f181f9043a261451640ed807e1bcc06582bf00b62f5c0aa820f012600a403a824b1c720054076824d0d5629540d2906f02a60f541eb837103ce0c747458a2d0c2e199a126c50d1ce1092e01a8e2d02be26b409a891902220bea065c155041e00fc398809300b600a43798251049e09341738e2d1df23b2451b89d50ea6092c29c80ca849b00a401f8093041e1bcc71c8071002a143412684291c8203bc11a8ebe849f09445eb824f0485094601a801b026600840af8e39002a03bc286824d0851093e01a86f306e2079c09a815f1c7201c400a850d049a10a418e8e40849b00d4379888682bf046c037815f1c59092e5eb824b02a60cdc121840f083631b2125c37103ce0804234424382a6105c19b4155841e024c01f8029095222441e482c702aa077471c80710852390407780f11d7e07e441a4155858e0f2439889ad1df224644e38a37080e10240aa81cb02421bcc270874d0ea61434871420f8126016c01f8017006e083c254889107920b1c03f80670996090c12383dd18ae0b7439f82990a4a06bc17d4247917e0fd42fd90a884870b1c1e4803d0e2235145748c6d15ce0f7416e8bd7179e09ac136849b02a638d4609873b1151083e02d8093006e08e41e6803f041e01c40d68ec913aa26b47db8a1505ce1434388807f095607fc237846911820dc4353823d237e1f4a11ec4791f5e3ce211ccf8d00fe019c7e481e6841f024c01b850d007e1cc402d8029041e0afc11c85390de62a8c3a9874f11f223fc37980370a1a0fac26d42399d8200f448b80af02360b9c0378ef301ee04844d881ff12e6) (ReplayFast.packedGroup 6 0x48f419c8eb306e205da110c1831316295409a8a6304421bc4445802901da2f5c2848fe506e230c419842218052230c42883811042181c30a92288307004c355818284071b5483741838de200c412540ed81da08840099189044203b400980331116060c101850d1cc2279452d8295050a0bea101c22101da004c2a08229052e00a401b855b0ae2011c101424d8f361404381871111820de430787a684431cd4014824d0af200541108267000e000400483cd1d4e03b40c1827723ae0bec5b582850ace0b9444289e51df20ad415f876d0dee41d213bc0ed0dea00a41268579002a088400089bb0d56390a133c0010a1a03b413389bb0d564882110c24d0e6a03b4009828d137601b413b8221027246ea13bc13724c9088611080ec849b0f3412683ed14ce0a540148ea701da1c4413b857105f6342c17382011182074213bc24d137a004c03582df13761aac0768257800a159a10ec50d043903b60c1801301da04e41bb8257079a0c9c4dd89bd1e12408c4ea82cd04ee01ac16fc03303c10b360148ea70e6a004c3898571049e1e5c17288c108d612a403682ad856a0afc403425784ae03b2154d26514c5057e2b8828a81db0f34076815e850f1bcc8dc424d849a0a1a151c06b01f20734518424f8e2615c43cd415f802609dc035802902be26ec1f686ab2046299c127829d8e6a3a9c40382bf1ce5093e009824f052b0de40b241e1808e00320afc27700260934143829503c21cbc51282e7136225cc84f815f0331078614a8277049a0a1c009806b03c200cc3dc824e83c30a543888277049a0a1c0c181e1002604dc03f829d13ca093a14ec1ff002603e4255813700523ddc4e9909f14da0b942ad879b0f4200dc0b185d5118211b42a0831716890a5613b824d050e0de48eb813700fe230c00984ab03fe11b44eb89d912323fec536855b0d8200da143c735050d09de01482950a72004c0198579002a143413b829993ca137213bc029052e3a9c39a80ed100e0afc009806d079a060c77c8a5b056a0aec17286c904ee2daa14ac295052f0f341484295805203b41474291802601b416487310522120415d4291805215e2147cea7129d0a3614383cd04ce060c9018221851a0b94110428d805215e400a850d1d7e0f34753879b0a022dac381871311820de48a387a684431bd40098033005215e400a850d051a0de41108176851b00a42bc83cd1d4e1c443cb88c10dea004c019806d05f6060c42b91950ace279435589d314aa1fbc18b89f8850f099c1468137051e0bec09b8287000a01fc1738013213e3c7c4b7428f85ce0f341bc8278850f0b9c07683cd002601ac0148ea7100e0afc15a89b112e60a1a146c2e701da0f34009806b04ce00a475391d7051a201c15f81d5135a0ad2146c2fb002601ac8ca4287a13e0c4a13cc27900fd0a1637a885720e6159a140c50d0ab600da13cc013095607fc84f904508d1099e0c18e9284b7066412cc1371d6d093600491d70235087637a82668307004c01486c70f9e060c07688af043a2794126803309c614e47538644849b060c39a421d81da060c3e786cd002600a477c87351d4e201c15f824c82bf00c409b815e830708743e886cd0026060c17d917d13ca3be4009824d879a244a0c1c0130a821b2c36686c7049a1d4c3a788f911fe46e44f289e31f123f7c5098f810c821f442868dc703063932126c24d14750876164801280b7199402d416590aa0592076c3c7002600a403682c501da271c77c8a5b1d6228d48a886c90d9a09da10bc013058a28d47da854116f503b610b8013095203b4019821d0d9a3ac44d6891904b1087600984a901da00cc10b821d04f209dc53186ab04b61b3a13cc85506f2004c3648eb1231a059210ec0130066085c10e86c91d6226b448c904709c23a4c136c51105f5087600984a901da0b141e38033042e01b4014889f22a226b448c825b09f1085e00982c5078e48fc25480ed07ba1b0c3638ac1135a411c5078ed304da09dc10b82fb0fa6004c01982c5158226c44b386ef00da12a400b8409011a221426b821d101a03cc69e885f05b60a6c292427791860de442a881e84db004c16284a9002e05541b3826985b603ca133c03309c1096e362825989c209162888dc681db0b1407689c71df2413475886cd1dd507be45d868100260b2c00b83e305c20fd40e783c91741008e02d80130052008c0f78e07044602743e98353173a00cc2a086f309c627947ef8ef920120fd4198813506e220dc7f28ee31d1507be02d8023079a0ddc0098029002e0f9c12c8223048a099c56181ef074909660118257879a0ddc09c801300da0b243988f6505761b1c4d6824d923246e2125c54109c502763e98013002e12a410e82348047092c0f791cb00b6004c0148017049a1334011822304ae472a011c029002e008c04e85791b5907be3e9886106b902761e681ef0139093612591cb00b600a412683e7079a2b6c568890111d6240c56c8add15ae1e1404e925084af093c4f2806d12450946269873d0dd9093e8be82fa849b00a402d82230496472c17d87f90025092e3e9805b002600a400b84a9043a08d4122c7351d4e088c3b6826505b508d6165889105c231b2111c73521823a9c26984d51ba9087600b84c702aa21844064217839a0662076c1cf0771016e02d80ec83c309141b24155802e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd4428809d10d63682009c023022a02040f5801701da00b402d81bf1186004c014841d021e04940ca8b67010603e40aa4081802e03b4016805b037e230c009802902ca02745de812516ce03e40408155a4a6360204ec01701da00b402d81bf004600a404e810f821e15d44a4815482cb005c076802d00b606fc461802300520654092810f0aea05560ce803710aa1a9c8568d94824b1a9c6cc4017805a008c00b819d099a066208ac02d0046005c7eb802d0046066408a80ed005a016c0df88c3002607345de88550d4e36846cc886b0cea1f648a4411581da00b402d81bf0046004c04e810f0cae196434b81151d7e0f240cc81cd03e60f8c8a38bb6822b008c016810f0d3e196404e8013033207340ff9160821f03b4016805b037e008c5e788e1215e0f4a04ec0ed005a016c0df8649021d016e01180ed00262f4416280ed0046005c009802d17a20d540aa84a904d100b601180ed002600a408a8125005a0f24162805b06720d6474a89c71f123be42d2826700da454202dc013005a049416280290af20f2425480ed00462f3c00b816517ae445438884c700b602745b58ea705ca342c03688c122a209cc85f409d917e08d202dc017005a03b40118165222a131c5e78bd702a604940148579095205dc02d86ef042d016e01480ed004600b425481250af205945e78bd702a6005c88a84c702ee41bc02d809d215219440f741778e22381c75390ef2182342c81b884115c500b6009802d022a18441af402d804603b40b28bd70e8e0f1409282910052004c0768023024a05940bb89ad142a2f4408a802d109e184428881b59fa201fa0bbcbd70e8e3e345e890090af21c44753802d1066342a0b2c125022a16944fb8a6316e50496173802300fe004c03581150092080409288c30e2223040bb80291d4e342c2ad80cf1eee266400b80ed004644540b284c70952073410c80f903ae08ea0bbc01701da008c09288c3222a059426384a90402224403f82470432304a0b2c125118603b45eb81150092008c90d8747078a09e2092c01300d60454024802302ca08044b78a0f16e63fec4ec80ed00462f3c5eb812508a1045608a80ed0046004c0148571006e09744f28f77008a004c035802305ce059663a807e822b03b40118115222a134401480170ae6005428e851b07ee0f14148915b16d61bf443b41158702008c0768013005215c401b825d20960592011c023005204542bc40f39cba251c6e94023804603cc0bb80ed00260b141e481b5211246420dac1b5022a03cc0688012836b045401183c900260b1400a80f3026a05dc01880ed005201b48a889ad12322534024825c822b008c0bb80ed002e08a43ec9191022a07d42638155004e10fa08ac17704521bec07982010026008c0e784a901da00a48c881f500b6456c08a8a91036a2a2a0fac0f3026a004c0188284807f3a7438986070a0e143406a4023849603b401182230732004c03680f302ee00c401487351d4e1c44146884103ea0a5c01f41f58e2200c47af8509056207d2146c029002e1e643cb82f70af1092e076822302ee381c01490c1051e13542a385fe8447004c036802302ee03b411187d902d60edc125828c804705dc076801300da08a43ec8353115e46742fa8023053a0a36079813502ee03b4009802923221da4146429d81e608a40bb88af01da1f640b5919d06a617d401188c3109e1434309916b2321008e0bb86fb1772008a114c01300da03cc0188029045219b44f2829703ea142214bc0f3002636cc4c58a208453088c009806d01e600c401fc03f00520a5407982010452004c924896d1dd2156c4be42958ae64732114c7170086046c7e9403f8a1a1bd4497820f13c6046c509803e844703cc09a80290446298c53286ab1e0607d414642238702230c72a40f38c0203ca110c6f5044107d6286892e822b073c37d8e0722b6088c545864903e903ce07687d9022a299c11480ed01821f640a48013002e12a40e784c7058a03cc16d8357133641bc0f3914b118642bc5de8e2b03ea193c1f14115802601b407687d9029205dc018802912d220944e882950952073c162808d14661cd4753853902290a56009806d01da03043ec814900520d4c8e5906f078a092c14e850884971f64856816a83070b2c0c1417782ee28ec48c80130062092a146c509040201141c08a6b030a181c914424b80261bcc1254285809201ac5e38a6a84ef25144f2828682ef004c014806d0e620b2437985411fea2dec3a988ff11f205dc09a82770a120b9c02290fe84ef14341f58e6082ef03b40bb83530fb2004c0a482771b8241ba13bc0ed00260b2439881770fb200a42848ef3135a3be450789c7030608a68e5918f02c9060e0a481cf14a105de11481770f9a1f2c366888b0de2004c0768e07030605240f380d9014a099c80482430836103c4d68ef9059231b47db8a370e9a241c3f942678026005c25488bf02aa08d20c1c229078a05dc3e686cd002600c409a818302360a42114c1770f9a1b34009803101da00a40bc81350306010c08d90370a12215c286854120a9060e00982c900da00a44a68945135a279477986c10a1105de009818302ed0886839892e8307222c37886c113ca24642a08a3b0592397c515417790ae05dc0099009135a3edc44586f10fd105de076818314aa298c110814902f2) (q (ReplayFast.packedGroup 6 0x156c00b9147002600542868e07006a1bcc27089e3142618f442788530fb222941a98b9d20de055636b8154802f007c009809d0ab6005428681491cd23a040c5816f0c0e183c7af80170a3a1b4436d86dd0e321db4121838705a9062e427885302ef1f640b5416f8c7a415450b85390d5624bc14741659cd207dc8a641558b72369204ecebf228e142404c80131cd615e400f814900ce05543ec80c106a602c40d8906f072e062c26181170d6a1e2404e87e51d32219c176841d11c90556286814190a618f450b86ab125d02c63ec8f00813b019c00f80f1022e06c44bb80c1077e214c6c48cd5089e30aa04cc01f02920e4c1e7821505ea3acc0338499069200960d884b4803f02645e881bf22e2007c2ad809d029215c42bc80470e0e02c427a89f31d9200941b881531d661b541e283d5145201bc173913103dd009604c8bd1037e007c04e85710e0e156c2bc8047016213d44fb8a6313e63b248b88ed507ea0f14514806f05ce44c401240b18132007c04e857122e2004c0414099803e027405883930ae20264303860f17ae1c444e24099813a007c2b8851101620e4c4b58099024700cc37a8224816302640588013003e156c04e85710106011c288825309dd008e035802281c3011c4ca40b1803e02742bc40998132007c04e81491c0e152c058856f0aee388c0388e390dca1b5c26a90592052069444c8f12816302740cd809902921cd475380b1072640a40a080e10da21b5437b850513360d2c02a911d176a0bac091831105b21e6202ac05505e209f2070c09d1d4e1cd400f85750ada066c2a5876f0ed60b445b880e10cf2199a0a0c2130281038670384d50fc502c600f809d0ae2011c04c8ea70e6a152c2ad80b10ede074c86540b1813202742a58013046e3a9c39a801f0ae2156c36886d50dee03843cc8173119605940aa809d033602642a5803d0292266c19b834b223a0f8c5da812300e602c20b2c39713e1038604c86fd0dee1b5c36a809d0a96004c11b801f0ae23a9c083819b007a052470380e107360bdc19b8055005601cc67983e281c3004c2a5803d02460bf417f85ed01621ad4070851103fe129c60340998132079c0b780d8813302640b287cd0e0e1bcc28888530c1e448c89341558a22183c0aa41658132007c083809d12d60fd4288860f07260f147e189f31d9238b42844099803e02742b8401f813a00dc286809906e20e4c0f38165003e05dc15f81f50422085c73089e51df228d210bc099072605940fa83590fb2004c01b86fb11422034433819b0a4908461fa83c50fb200cc38380370a1a16e4307806d02d6213c14791210a720a620fac09906e2079c0b2801f00661c1c3078ed52096159a0f9c2e5056907be0098ed71c9622641f14177803e01b404c81e702ca1c1c1c98371006e143404e860f02ee0b243988fc707ea0f1448741778c1e1c1c0128ed514c61aac4fb817709e5009600981ee803f02640f381650e0e0e4c009839706e200dc286809d0292381c00f8e23008e009430784f313e627dc7648a631daa267c0f7c7350f8d009604c83931c0e02741cb801f1c460b9c0378165008e079c1b880370a1a0afc383860f09e627cc4fb8ec914c60ad476a82d2803f004c7358075007a00dc00f86df0dca009426a87970f362344465879f07d20bf417b84b91c72084470e905883d7152c3b7416581320456405849e813300dc286896b01320bec42981150c0e059431e41d78dc618bc39a41978f463a9c398821a82cb25ac04e86f505f6214c3e684d10a1a05247038a11142e284c77c86ab13ce390c7e787ef0fd200cc29c8339110a388c0a98eb30dc61b545398e6b0ed6225451441158c161b740b7899a80470b14011409992d61bd401b850d02920264383860f0f9a214c89187ef0672054c3748115008e44f208ac96b10a6183c7038cc11c45026601b905d12d61bd4286809d1c0e05e406c8f8d078a0ce408a86e50e6a026450c8e22822b1c44853801311ba403c6978874813301bc023872f0e6a22541638099057627cc4d68fb722b21fc404186cb09e5027608a80290a26052404e8393179a06644b586070d4a059401b855b0c72284450b8f890d5613bc0bbc0010acd059675f819900ee016c349868d032d05561b881e70e0e4504276409d8052004c04181150a26381c29080370ab616140aa896b03ce1c1c27689f313c6027471184d50c4a2bda04ec521006e45f42fd809c82ab00a429080370ab6004c04181150a261bd40aa8bd1037e1c1c276881113e600040198e9f242a444a0aac1150052004c0418e0707921bd429080370ab6144c0928e23226a00cc4f288111df21b243838b20824b135456a85fd0c9e115208ac0290ac2043c4fd8975022a0b9c2e541158052043c7c48a1113e6279c4f18513072645c44b586f501323f3c39a80cb01061edc08a87cd10a61fbc31b86a504550456289900f0e66213c2d3863681970e4c447885724e21fcc43580ca821f011c2b085131cce149c2778607010605b4076c01311b902767f1823681331cc403781491d923c540ee81e70c61020e303860f0e2223340b640818332016e7e28076805300a401b802d80f20662014c05705f6413c04c8fc50021008e17383c90569004e011802d138600b401180130331005e387860a8027005c076802d00b606fc46180230026) (ReplayFast.packedGroup 6 0x129413181a10d6622ec06583570de6129439882c711222dec3a68539120e02cc39f82dd05d6128446e887319ce30fc05e8b948197005c37880ca842722443e587d917ae0d1437888510fd507d677c81a502ea01f41c98017003e05240378b010c62212428287cb0fb21bc44288213023106960ba807d002e3aac73581f500de0b1c398821b0a0a069477c8b0084371b7437187cb0fb22f5c3cc86f10e0e440c17941a5938e05d403e8393002e007c0a4850502a60f1419c81a5110a225410d88051275086e2528e89039610120d2c3930292054c19c8505078a005c00f908b080e07140e781cb094a048410581a481b31f6406c8bd684273be403e8393029201bc3988b010c6214ac3e5850483eb01f475581750726007c0a4871302be15c473f850d00de00d4379888703ad05d603e801f043607d410982830fb227942828ef902e907d600f901703ea279210dc53b0de6005c00f88910f4a0864023850f0d4624b210cc03505f6015c28c9147042f215435191d08427015c17d914700fa3aac1c98017112a1bc43e688530fd2293c52b8ef91f3e084c1058e89093a05d60378b0080fb007c00b807d039e05d41a28f1b003e01f40188017039e05d437a8087125e14342b3815e810f01ac07d853d22be021a0bac01f002e01f40e7803100d605d407d853d010e258c48c82170a3248b210bc07d00d6007c0188017039e05d429e80fb010e257c0facf89021d05d600f801700fa073c018806b002639ac0ba87352322228432287c70a720afc0f5c08d12c624640bcc51109b905d603589a482db17b445685e8810700d4287919f13e6278c80b87350f6e2284817864480fb01f40418013003e05b439a87b723222284322810f0a2614e44f98035109905b60418017003e0184141407d80fa214c3e6801f002e0d14041843d14aa1aac28c892e81b30d145a1408381b201f4009801f0de605b40af8707008e029c2888083222105b600f86f3006a005c28684e100c301844f241518e0e011c27940d980fa004c00b801f0a9608dc1a287cd014b214c4fe808f8a1a07d203ec013002e007c7038bd703ce0bec06c8711119a0ce4116847902da213c432862106de09bc135825100fa44143db858700a101f644a86f102ea1fca030cef903b9014639a81ea802f005c63d801303ce2f5c0a4801f2396381c05282fb0e22233423c884f00a2441428889fd0ab61b2c0474051802e1c4463d8013119a05b430d862117ae079c23c817901b2103c20d83d507ae0bec0a880511f96144c00a853b0afa199c3378f910f0e19dc68e8db108c632f2028c01703ce014475f8c7b00262f5c38888cd08f2218c0b6861b0c4205e406c840f08360d3c0a48e071cd615e4284807d1f2239fc2998bc10d621b9439e80610f1d054600b871118f6004c466816d17ae079c23c884f0c0e05e406c840f08360f1417d8e2d135a27d450a810f1cd63cf47c841158112021c15f81c5086902c607c8b84802f054400b801f0162045451489ad123204440af818b8a1a00d46a44115829242040a886f110a602c439881150f9a007c0a48eb306721fbc527852b0233057c28689fc822b052400f908102a21bc408a81ef06e23f1c3838fbb0c1502c600f818b02a2005c0a480b10232085c84086f1022a07bc39880130f9a214c37882130986078c10c8e571156293c29582890c15086621d8439057e0ce42b18ef2842f054400f8a170d560a0a08cc151003e062c00b80310231045636e87030e26183c89940b18162054400b8a29135a27d408781148163062c0098151003e005c0a48e070162214c10b8339014a3acc36e8a2903de26b477c8a15146e084c2618218823314fc07d811884331cc4378863d0c7616ac2cf8f230d7e1d3a10bc15101621bc442987cd0fde0f4452a42138d4a18ea108c4b504161fda0c5c149210a007c42987cd02a21bc41c983ef0fde2954355803502220a0c0b5ce4302bd054600b801f0292062c01a81510dba1f2c3ec81ef02d60e4c1f789fd0a1a14640fac51102bd05ae36a86e3002639a40fa81f702d614e429e8f1282d71b543ec81f505ce0afc00986f500de138c10889e514aa298c77c8ef3056a1edc36483c502d507d60098ed682a3007c01a818b002e052470390eb00261cd40fa853902a21edc1098ed7100e1bbc3e684e313ca1aac77c8a5b14aa1fbc19c80a520de0dc41e290cd1045084e87580130292005c00f80350e6a07d429c81510f6e062c16781f704860b9c1b8839705ee0844531882111821e64732870310463b5436391910e820c8a108c6ab2046183427141f5a1d6004c00f8601046d07be30384fa82d71f643e586e30dba062c7e68ed511820dc43cc8eb305ca0ce430687ee82ab011c01a850f0ac2297a04ed19904c5026628685131c99005e00b8ebf003e146404c8853125e278c50991470c79026600b85190132004c0a48e070fb222941a9906f013a05ac0aa8b9c813b05243ec835320de026400b8519003e3afc4278803013a07bc29e914720a907be00981f71dad074e261901a813b005c28c801f006a02640098ebf0a7616e48a391d10d421a941048e3d09c902665e68607029242143e68393003e0fbc00b809910a21a8c31d8a1313ce10f204cc21506b60bd453b4017813a156c00a80170131069635a8262802f052400f8ebf013a))) (q (ReplayFast.packedGroup 6 0x260008009026e282c050413b93ca3e240a840a1801204dc00083cd23ae26ec35580a1021f418c80b81a2814300040c585088013002409c80010de60f346b480a1001204e41bc87d10002475c4dd86ab0c2604ec0878e630a1a052673089aa821f04e48eb89bd1e0626ec81186ab0de60de43e8813b00a6398c2c182c70a1a10a4730807101de38f471c910f018314ec1d340a18012144438383cd11c5002606083cd0d920004004828713ca41348eb800b00020a1c4f28ef91ff10026060870706f21c0c1e68dc703de000403f80a101a6043c0ff901514160b9c0378813135a26c47648009142a25cc4ea80c508d208cc31f40d38ae2127c02b84d10026388c71c81eb0dce034c0c9800303762b0a087c379079a000403f81ff202a0b9c39c40c1879a043c38981ef0181043e30780c180021f4437980c11b8e1cc46b48a2b09f2001400589e5135a0a1c26f9015057614e429d82c7122d030600083790de6144406089f309e600246b440c18de6278c7848f0d09c1028635280a11c9a00dc2ad920e800715c473f40018026228437d8e4b000246441e6800305f60de408789bb1e1a03046e382370a720afc26e89e51df20522001c01311421bec0009191079a043c4dd813906ee475c18f87d310ba0ce440640018026043c4dd800113ca3e24001801723be1c1c1e691d70012144483e4003800227947c4801300061f4c42e91050e2223340e190b123a6189a001c7071f01000600982370a72228437d8e4b057e056c00080030066152c0fb83c90a1e136c36186c5057626b44fa84f109e6156c307910482b7004c11b853902f1043e811801311421bec0878e4b23220afc0a4c73500261edc38983cd1dde160c882879b02920b9400582b482930de43e88713079a475c1f68a671dde014c2c191470f2e1e6c46082e5104e1b2415b410f93ee004c45086fb1c961edc39a82bf0a22043c0a48537002d043e009851113ee043c882855b07050526383860f13ee408c27684f30ab6001c1e681f30499043e00988a10df6005c3e9885d101a44147258711119a007c3db8735046e05cc456826b223224ec1d1838f05fa108c832919a8183030400988a10df6005c09b91d70fa621744068339064a005c3e882fb0d8e279405340c18026228437d8017026e41348eb87d310ba203419c832500261f4c42e86c711421bec40682fb018225fc06cc6ab014d030600b8137006a26d2052c03101ee045c0e4808480fb00c407880f7022e07241098158809f15e428482f511ba03c42ef850080731f4c42e801f8e22233423c401781b201f40ad80cb014a004c00f821b002e088c2ad80390e0e075c30784ed102227cc37989e3021e08da01cc07d02b600e471e8ebf00e20824075822301960294009801f03ce1e543c98601045900e61118107002e01f406580a5094e00e400f81b107760efc060834519e900e603e815b0196007c00b81491c0e00e402784d5033e17fc0e5867b1519088e06c807d02b6007c00a909520ba13fa06cc07d02b6032c00f80170292381c26882fb009e00e406c909503ae03040d841d7868a214c3e689fc81b301f42c140cb8a1a144428c81a0814b029406c919100fa2f34303815b0436032c27084dd0d861b140eb89f3142613b431c855b0b1a0b020ebc393014a1f644cd83390a0a0f1403e8215003e056c038821b1d7e005c764897b1342057471e800b238e03aa065c0a50fb201f400f815b00e2086c00b89ef1086268406540a580fa0e4c00f815b00e2005c052899b07760dbc14d81b1019738f483540a58f962f5c06580a481b301f410a8017003e1bcc0eb86ab14aa036403e821503ae27bc42189e51df21cc41c9801f0436005c282899b058e0f1419c8f3f0575075e03e815b0de63afc00f8283022207ac46982fa82b7056c00f8017039e086c29e851909ba27bc4b482c52141056e0eb806d02b5075e1628016837f1bd42b38e43034315cc00a415b803e005c0e7807d029206841c98bcd042a181c052899b0672056c4bc8ef9037d029600b801f0f961f645eb8345014906fe2bc82f503ae3bd413d80f101ee08fc08b41a1803e005c0e7807d04460ce40df81a1044b1bcc74688d324950686111801f002e0d140e7821b2322004c0d08236844701f42bc8223044a005c00f81cf1c0a28d2112c0132209088e03e8579044505d63e68174844701f400a850d0026007c00b81cf04363afc1308223046e06848c8422380fa0054286801f002e073c746421b806a007a109d0b512fd0556009815483d701c425c4155927a1f0418684c4821f14e426e84e30a1e1bcc2a540bd89ea490c27940838df645a203ec15500fa0e4c0a487d902a602f400b801f232207ac0878f891422084c0fa80828427201480741f58a26183c76541eb9d4e464439a86fb03ea152c0f541f59d4e1cd403786fb0062073c16281a103d720243b541a18a7207aa02ac71500a9055605e807d003e1bd40d086cb0f9a0bec08d806f02aa499c48d41a1803e005c1a281a1014a0684065c519003e005c1a280ca834b011c2b087070ea9068600f8017068a01f417d851113fa213c80741838eda1dbc4428539225905d628880cb90a627f205ec175029201f48148393002e007c0d28891058e07d44e38a37149e084c28281530306422c1e28339038a072c203820b0242) (q (ReplayFast.packedGroup 6 0x17bc8d58646871301b400b80d3079a0364763836b0012004c2bc8f67220a0b9416482b5135a0de648c822286d70d1c1bc87070c1e0dac1b340d9802e0024069836f079a481406c89ba870f0b9403682b486ef181c1b8826886530ca449240d3802e0f3400b82fb00ae451c1bc80d31e1a0e241c3882505f6005c06991d700160de47868057228e002442980131cd615c41bb89e514b63b5441086c91182162415e4389802e00241b788530a322f0a1c3c01705f60de40698f0d06de27bc270851906ef0dbc0b540d3802e00241a3836f05f6214c1bb8057228e1c4c1308379002626ec1f6902314ce3b5441086c911822894726858313c2428c84a805b01a50dde1a189b324090dbe00b86f500110d9e00483790c1e3b521b1c06f24c9078603581e086bf00cc2a0884486bb1cd43db83ae86af01bc4c942ef8e621bcc3a941478ab6051c03f42af826e221445781cf07960cf416282ae85d30bbc17482aa86a304d401881591086286c31e863b0b3e16b41b1434f838a073c1e78438869b17e4333434b8ac2011c8338f89140a3eb21a4c0ef04fa03d4098820c868f1f3c00443378d4a483219ac6a10d4a2f4a196c6f50f9a214c25d8e528657184c76a431781f61baa063c137006201ac0f0815b014626f44b782e5240a249406383c5062d0ca6796848286470e0c3088f70863f156c882431980260b940b9431783f20c4e1b884a28623210c52c87ee860f0c1c71c42a38e0e0e0430a80491046298c53289f71e061694050813514d5096e740896112f60a8c12d430f998a0f3a186c7d31e1d02e639880b8807f15c401f430b82363e0a184c11b12550c1e022895c80431f6c010423d81da08f2182c01324e103ce07989a0860714dc74d42fd81da3cca104c2c704110be681c835885e7184493442e38592227a170c7071e490b7e8d68e3885bb1bc476d42d9a1923b0216ac04707f102960528e38835b07740d64157806a055a043c033010d07460e8800885a701ac63a42cd99f63b02054c04501510ade7d28e38829701140a542b3a04a3b0213fc61304fd000e389800280a33a9c028425b84b6005a158c2f305e90a961b28afc853b00241ac42998e1634ba14bd18900110a4e023923683e303ec0f8429181da212a146c70711c5051e022814685130dfc85b42858e22429a140cee5001106e60dc84d0819b156c06641738e6a05ca13ed25f002909e621585c084eb21bc90d42738796430a137c26518a909ae0768f4484d303b479c422d81da08b2133c0ed08f1098e076907a803f03b400f4055873a0152130c057209d0976076884684a7134480791910696456c37b887484a300cc03585110c2249a44f989fb13c62bc41119254849b27bc4fd850f0ac248d2125c6f513d5044e125801702261f4c4028a2e8497073c018833904960bd48a182c500da2dac2c1853d1d45092e035811b026a073c01882431f2903b607688cc832300c40c882438066251211fc63d144e057211ac1cf21fa48120f4cbd7072a2f3c0a941cb832e247a079c1cb218d017e71c80710026041c11a80af038a08fc02f852501e61ca479381e912922e9a11fc07101de125c878423b895a37246b6830d099d08d60078e99092e03ba119c0710ae638e4720849724c506ce0c481b283a744544b5801706b2229477686f900ce06bc80281d284533a0445385470ed5088e019856684371af48be4109826a00241bb81091249084e08d900083cf04d490541bb826a1bd4288831d130a0dc448f82010b15068e17a85791c7203ba0cbc343072a162a099c13302722a520c9ce6b0ff5053603784b6819f07ec19f81390f9e046c03783cb064a26ec8118ffb147a404c0a580cf032e1cd44ad41498d961faa02ec40d04b100e6517819d10e9007e3688896803b004c0008009003a007c42780170c261bcc0658039006a2f0a01cc0cb00260004004801d003e21a443380170c2625ac1fa83ad1c5216e4149803d0eae01c429285f315ee3a0a00fc353114a005c5ce86ef0da2032c01c89e51f1216947af85f10c5219242ff83f50b721d5a00ec00906a6004c45280171c0e000442e8b9d0dae032c00f8bcf12d60fd42dc803d00e200ac00e805d1f91007e009800110ba00241a988a5173a1bbc065803913ca3f7c3ec8017119a070c00f8607097a0dc449e817f03fa130a01cce71029100260dd80cb00021bcc01c819300123a2c30381a305f60ddc2c1910113ca052473081711c7205320b8d063029100e6004819305f600e40dd81710026068c452885d000207e40fe84c3127624f43d1925104923d520ddc00903260bec0098001073e070a0d1c00903260bec00081e70c0e068c0dd920707e2262a0ddc00103460f1c163809903761e8c104c7310de614ec7d9874e8377068c0c985831c9a004c00487d310ba007c46682fb0a0209d41d282a51cb1068e004819303ce185c30e82fb0e2e004c42e87d3000208246e388cd003e39ac2b8800311ae14040dd81a30e761cf413a879f074a0bdc1e191ae84130acc0f7c9bd1036414a0f3c00903260bec38b801314ea216c02c8c60832700240098193038500e600980090071075e56a8ad31c4506ee01e81a3859233e20c9c3cd002600240c983770cd1067e2fc86268327202c01c418b9d9240520bcc97f04b1056e018806b12990286279828109e9) (ReplayFast.packedGroup 6 0x29c383860f008e054403289f30ab63b24170819b056a230417287990e16021a053c04100f600bc02a815f0a361474043c19d1769019605089f313ee3b2453182b50eba2072020c0170fa2010404380991d7e451c0328853014d045e42986a310d606dc03b8dca814f01b4017853d1ee644dc35086a50d463aac3db8f4680cb01ec020808713be3afc8a38099005e0bd410a8735014e01942ad880f1f1206645028336810f010408b885301f601b400b87d1005e00cc729853d0a320cb437a808f13de278c3558339010e06944b48a1314aa071402b80890fd2451c15f88851d960d6c5d44117808214f428c80fb005e005c04788af014e0d2c1498eab0f6e0cd2053c0170082146429e808f115e00bc38980a71d561edc11b835b21ea09e47c840a780ae451c28c853d0066085a047c03300da0b141e5808912be258c77c891915823942020c0170fa21cd40178ea70082085475f82f50af214248a3824f21ca03c4885850d0e0e215408b84d910390106020808f0c1e144409d8222811f010437a803310a63a9c00b87d1005e015c0af85710e26451c7218d0b21ea279435588c1011e296c52a88b71041010603d82450df63a9c0368735005e00cc0538365051e22bc4038539057e0b3c020860f02a227cc4f18ec912c2137c04482cd06e603e425a4041805e01540af851b0a3a0102053c03300f6091437d8735005e029c75580030c1e096c4f98150814f005c1e582c5006601ec122808f0c1e05444f989e31d92226a047c8551d4e01ec39a802f02be15c4389851b0a3a093c68582eb091a066468080f9024e2d5a03dc08f005e005c03d8519014e3afc03891471a4641ac2ad85831c7a203c352836d1f1221543ef40a780f6146400b80a70177214c49a40a7811e01ec28c80170fa21cd437d80a718d207dc3438ed70a7221543518219006a183c8e840a780f614644dd89bd0d5627dc7cf919f00ae451c01a84dd1d9614e411b407b811e00bc03d8579058101ee05d806f011e152c75380170fa21cd437d894f00a231a41e582bf13761aac81182bb056a1b1417280a7049d019600a80f100ca01ec291408f802e023c0a283430659051600b87d1055e05120bac6331b950516047806d0062005c09b802f0a7a146426e89e513de278c12189691426010c57091471d963aac3db8e89066a3e4c49d4119802e0d0c3e8802f137a295c90284830fe20f2c4278851110a06aa047c08f0177214c00b83430fa205d408c408f9d4e01b401880170fa21cd401786fb055e1db43b582bf0a72023c26e89ef12d2022404680f7017607240a240bb806201b400b87d1055e1cd475386fb0eda0afc3b58539011e13744f78969011a073c04489e5026e00bc83b80470162057c2b887130a3602ec25a85d321ea34046fb418b8de63e2a09ec65b0c4903ae03884a101d612cc25a810b036103fe35180fd836e08ea06fc6f311a503660188a1e81af0f2c93040d38332004467691a9182a359c1138bbe819326fc7584041833a0d8402082aa81173b248094081a23e18da02dc6f306bd00be00b801301a6036409f802f007a0f340458ebf1d8e01c41b580ed00b60204064918500ce00ac29186e7053103260f582851ece1b9406f408180b6036404585790b0a020202dc01701a600bc1e680d901163b1c1b5803d027e1b840388ebf00b6004c01b850903ae067409e8aef00561b640648aaf05da1e1c0cd91b51fd9032606c80d301163b1c00b802f079a0dac0768071027e00f475f850900b6075c09e8aef00561b9c0ce86e100260b943cc80c90f7a066c7f6409585ba47247fe408b81a61444069836f002e002402d873101b2011c04581ad135a2e9438287091df228dc4d88973142a0b9c037871101da00bc1e6803d027e0d1c00980950ab613ac2b08e7f1cd61b9437382e30936031407b80fd01fe035c19d834112aa291c31e86390f621f9c3508d2d0e95035e823891904ae0c9204ac0d9002e034c1e680950331016e00b802f079a036406980130f6e1cd4288836b01da44142ad805b1cd207dc0b2876d09621b5c36c85451c46161c04a868f1e8d016e009801701a60f3406c851106d644142ad83dd0332016c04ac04703fe433c774405b8026005c069802f079a0364288836b220a15e42c2805b03ad00be06c80d3002e004c0178047011602540c58511220a0c641e6855b09e21b2406b8a24831703640cc81c7005e034c02380170ab629b40c5896c85c703640cc41c7802e034c06c802f008e022c009910505ce06b406bc9b112e6470204ac01701a6036401780470116004c4f98ec9012a156c80a9104812b27ec4ba80d301b200bc023809481171c1c30783671d5a0282017c0d901a60dbc00b800900260f34763836b005e0cfc162808b226a035c4f281731df20e1a045c0130af22864882402f802e034c1e680d91d8e0dac0098389005e1edc39a91051cd205cc2ad858501ba022c26186a5020a00ec4998ced0ed5022e009801701a60f3406c8ec706d600bc882855b1cd21edc1c480ed12763e4442786a101162824906819881171a8406c80d31d8e2482017c38900da005c06983cd01b23b1c1b7834700121cc416482e30a7e428c4d689b11df228344b38a370e9e397c3d488891126066482387050e121a940828089011616d4002802f038e13ac2ae855f064a)))) (q (q (ReplayFast.packedGroup 6 0x5c01c87d10076011c383860f13ba028201dc02500ea00443798017007200f409f802f09a2015c0af857104c23a743898619228e143480989ad1232411c50a819910b23aac73580030a661b8c3738a230bf63d247214039805e00e401d8101041603dc0128011002e1bcc29d80350a320a0c0d2821913ca278c02b8ef91426451c809919909c900ee01c80170fa2004401786f30a7600d428c8283034a27944f1893900ae086477c8a071d56404c1ad803b0ab607940218885114a214c110404392763ca449e403b805e3aac2da85b70d421e8c19a8119114900e600b8137002200bc01a803913ca27bc4f18ef91086284c809806f128a010c023914702be143401d863902ba18f43538343109e3aac73588a506b624ea01dc025005e048410581e3096a027201cc03500221bcc088816a804b009401d809900220b240368039020a00b201cc199005e00ec17a8215004a0044018805b01da0e8425183c500ca00e40e48efc80cb00bc01d821505ea016c07683a109460f140188011004a073c77e405d8ab60b0a02dc03b005e01b40088731002e1f44012809905920bd4016805b03e21c1c2c1403b804a004401d804d81f601ac28c802c80770b240084025802200bc012821505ea15e428482c901e2143403680f7005b00cc2a090211cc10096012819901f200b417d806b002200cc2a0917d13de0b247f4402d804a004401687070c1e011c10d80a0805b0094008802f00ae057c2b891470a1a00cc2a08e6113ca3be4016827b10aa066435391d0804b00440178017026e00c4026802501da0e8417d811b03c226c4016803b002e013403581370062009408d805c809b005c09b8011005e085417a8579059201b403e4025802e01340af80250a1a02ea026c06b002e1f440188137002200bc383860f008e078458e8945055226c44f9897909ea09642ad802d04f6215440e882311820dc401dc03901f2072476f4039805e082c25a84a0805b004401782c905610096008801700ae057c8a3850d0a820a1c4f78969108602c412c9055109e215473586b50f110046012803b007a04fc01780110e6a01340168ebf05ea01c42e48173212e1ed401c402d80760194016804d00ca00ec00882fb00c700dc30485fd0ca6196c2c3404d80ca146401d80110e220bec01783a10e6a08b435181990a4206dc57d8af91ced00ee012806500220bec01783a101da1cd428c803b042a3afc17a80710b9205cc83587a30a4238f407f80ea8077019428c8011002e046c01d90d30fa500ee0378017026e0194008871105f600bc1d082690c0e00d403d402580220bec032802504820a4c17286a302e500960128065005e004480c82f5033205cc08281b70076066c098402580ca00bc00882fb074203b439a8025032e018c03b821505ea1724251817309421ed435188570966103c02688751a0d01de032801105f603b401780170236158407d80c680c700bc0088197002e0f2c11a40258062005c09b806500220bec289806d0e2200bc1d080ed0fa643ec1348a2f0c0e218403b807b042a0bd483584a100c6009203dc11b0f3a46f203bc011005e1f4c0328a2f1f96005c19e8113157a2afc8604065802200bc80c805500ca01dc03d81f7033a014437e86f7233501ee03d801105f601dc28880650a9600bc75390190e221cd402a8017143a066c442888f09621dac16b86d50dee0e34155407b80ee0194008802f2032015437d87d300a228bc0cd82d710c2217c1554077802e004439a802f1d4e172408d807704da434a03bc0650a9600440178ea70e220e8439a87d30c8a09a4517861b0f5d01960088735005e3a9c2e4811b12b601bc86882fb0742005c28880650f9e156c0198567132a048c4f286c90c0e3be412182b9057a007c18d82bf0305019603b801105f60194288802f0e220e843e9822d1e9e0a3c1348199109e14e430386a70066474203bc06500221cd40178ea70b92046c4ad90d10ab6005c16283cb17963bda032c0110e6a00bc75385c90236256c03790d10ab60bec1d08017026e00c40ad81e1014626b44de80f9008208441e292050559010616283cb05690046017807b027e010401e80111d7e0bd403886e10346348c835835d0b0638f435481b70372388c763807715f1004603d80650a32004404380fd022e066207ec07b008206740fb802f18e63b5c37b887081a7214c351886b02e9021e008806501a6183c04340d380ae451c043c017067e214c28c87d1005e1bd450e87ef110a223c52b8eab0f6e0cd41bd401180ca01ec02080170df600448cf8f891422148404381f703ea3b5a043c5190796183c01b811f01220f946a58695027a161a008c6fb00ca01ec020873504c2034c145808703ee1a1c0cc8ed71ea20042069c71300f600bc45690f5033206dc03b4087802e01041e580571d3a1864389826109a21bec032851900f600f409f8735005e0a2c066857b010e356c5f88a2315a6029c11b8adf0a72122c83080d2814f1a8c35b8204810f146403d87a30f6e1a8c07e819880cb010400b806510a6021c307851102a227cc7c48a110c6e029c0b286a70255029e78489e31e92159a043c0411d4e01ec39a802f00aa057c28d851d049e029c17580510dfa33aa032c0410a963a9c037807b002e1f4439a802f00aa1bec12282370d0e014442a83cb057e) (q (ReplayFast.packedGroup 6 0x4401d88af008e184c036805502ee0d4c4278351039212d41a74055807622bc02a804680bf45b4406405b80221b743eb86291ebd015600887d106fe00c400b8613026a032c06c853d0eb627944f79055067241344218855064e39741ad80e4808f00ec023805500b61f641e7835306620dc402b405b80220dfc02bc011002e38e4309803501be032c37984e1063a27949318fdf148501560238011002e037c0658e6113de25a442182c900da3a1c0528760808f00ec37d804703ee0142023c0110076005c06891910022005c06580310c260dfc3e8875b067205bc45786fb109e215440686e30fae08a42ff403f8022184c31e91e5119d00ee00880170c2600fc01d87d9008e0b1c04c805b0022005c04c8613006a015471e820d00ae3d5202dc1cf00da0044018813502b225fc4218965143602343ea8084808f004400b803f0196011c309803b0fb200d402a8e3d2322015e0088017019600d430987070be63e042908b6d13e63e244f18a110faa137202acf61144e03ca023c011039e254c06c403f80761f6401f8011002e00d406f80cb0de613844f289ef1f12210c2d28e5d01e6014c0e78043841a0c8201fc03b0022005c0658ea705ea15e428491910a02439438380d10a96017a01dc011067a07bc12a40258022184c31e86391d963d8435088a5168d005e0088025002e011403780110a3200d437a820e80731cc425a81e3086a10e415f88850ea22292012c0250022005c0228135006a00e41414025802201143098135008600441bf801100de005c02285190049005e00880450c26005c286803f0076080400086f301a900fe00880170a1a00a63098140804b00443098135006a49944bf8a1702ba18f419c884f10aa020a00bc011002e0e0409a8fe5003f262c00dc011008a04d41b140178022005c0228613026a00a401d87cd10a61bc401f8047079e006c1b88181130e3f7c79d89e71422299c3f7917f0fd218ec76a833906b6395c78b86a10e0e10dc04f80ab0ae2179200dc011005200ec01f86f1008e0f3c42987cd008a04d401a801f06720fbc198801b0dba1cc41ab87070049011e008885306fe0ca201fc6f110a61f341a28035003d00ee0088029002e01143098135006a1bcc01d80470fb20d4c1e790850662006c1b88181063a0ccc4c581c50d56138c29c81bd024207ec01f404780220114309813506fe010e0c08363131500ee014802f802200d402281350e6201bc83b82c724b625e44d88e5d14a60572014c011002e011430981350a9601bc01a926512fe262c72e815d021a06040e28339025604841b8837f068a06f43ec8152804b15c4283401f802204d4188815c802f00440358045026a005c1c08fe524ca262a00bc01100d600c40228613026a492483b8191130e25e45278339021a060472e837106fe07140e783cf096a0cc421c87cb0fb22214429922e8023007c017802500e2348c2ad906b1c7a03dc75f81a3002202643528017027e00f484b803b0bb228bc303884f0a7600a431f403b804a00bc00f8ebf00e2068c8358e3d0d4a0264691855b01ee00440218f89140a015200bc025005e007c75f8071034641ac71e86a50132348c2ad80f705ea085400880170076010c07683a10e22128c1e2804700ab14ec2da4047940a28248268a15240a1f4c11e4043803e00940178ebf00e2068c04c8d230b06451c181403b804a007c01780711d7e068c00889f313c60a0a014c5f70b69007e02b803b00520bec00f852100c5007e02b8029005e09b400b87cf0076067417d83a10022066400f81070086181c02382850dc618b451740438e22097413482910dc621d4142401f80760664014805704da004400b87cf05f600dc00f86070c36011c7e18f8914223d6c017804306b639ac01b857500520e84076802501d224ec7c788ab1d51007e01d80250336010c0ce80290e2200bc1d080ed00aa097400f826904de1b8c02d8e6b10c63efc3cc405b805200bc1d0825d109e00ec0cc805704da005c3e791b10021015e012803b007a04fc014871105f600bc1d087d3045a09140cc8269145e1a9c310861b10be17ec401819b031e1aec2928a4a808f215c0324043807600a438882fb005e0e8400880170a2202543e9822d04d222443038621008e00dc02186090122161c29d88bb0a5e36ba023c029002e0bec0088095005e1f4c517885f20e9010e01482fb0022005c01b80431f8500ee00b813700520bec08d8011006a044401cd07713c900a600880170e6200ec01485130ac2062a014c03b007200a201dc039002e1f44008803b008e1c1c30780a113e61bcc538403b807600e40cc802500ea067401e813f002e1f44008802f09a2015c1308e9d0e2618640af8571228e143428d805b10a621c40328eab1cd6000c1ad85330dc61b9c7c786b114450196353917f205618da02dc15f0a3a146c0088039004a1cc402b91470ae23a74130803b033200bc0378ec1033a015400b83650bf60634405805b1d5639ac001835b114a14cc37391d880b7143442a86a70d7642b431e8df1186e341c6998a1101860c548494043811627ca01dc0110de600ec29d85190086011c383860f2225010e01d8519002214ec3798017079600e401780570e62404c163820915263ecc4d887530f463aac506888503320cd40808079019a16d201dc0110de6) (ReplayFast.packedGroup 6 0x432c4b68ec9144a0f141e487470daa3b5a02ac0550b06015a02ac0290d92009400087cd000e015402bc0110e6a009400987b70e261e5c4608007006e00a43618001070200cc72a904b1c85015600882e7008a004c2ad8571111a33c407d8bcf12da053476482bf058a28945e88ed7078a080a015c011040200f400c805905ee0b4418082ff015a3b040ef81d9094e2fea014c011000e0094000827f00fd009600880250052015c01580550c2a16947c48a1113ee298c873857900220bd4429809906563c441b8820d09110156014802505ea2b7a015c0550055015e01480250e060bd41ae40558022001c01488a1004a16944f989fb1e123cec8f780cb00aa22b42908e811352015a02ac0110c2a001c72d85f31a3e371467e80551e420fd41fd84751ad501564d480108057018c012802900a600ac456804300aa01ee008805b80ce14a415381ae80ab22b40298071114238e4740914d0a36147411981eb01de0b5c23f82e910d224ea015c011004a001c01b8581034200a402a80630eae014c268803d00e2228437d8e5b0a32016c2fc86291ebe2bd468f871900560eac0b388691019018e00880291142009417a90e70f6e3aac11b8adf115a15e430a85110be60cd413c8dbe80af3d4c4b583f5090a121c23a80f1032a3e42014c011004a001c014850d00ae1f34428807b05ea1cd4031807d0c2a16947c48a110022012478888d880fb004417a8071000e014c3ab8713012e0794021837f0f4203d40db86a9092a34ca03dc011004a001c014805710a21f3417a806300f6169430a870713ee298c411886f0e6a300c460812d00220b1430a8fcb0a4617cc150829b05b6323203dc73505ea1c4c04b90c50f4200442f88ebc80c7004439a85790c263a9c885824f0e0e3aba02bc029004a22b4031807105ea1cd402b827d0a4214a4389816080c7015c01488ad004a1484008873505ea1bec0298713218a1e6c3d087bb11be3af41a4864b1031015e0088735004a0bd401488ad000e3a9c885824f211e00ea014c0250052004472686150a12214404c886b0be6370a014c011000e00dc01280290a1239342c285a50a1e27cc78480571e4225ac1fa85fb00fe11d435b86a9095a35b2014c0250022001c01b861301961424726853d0be6369c2fd8fe2804b009403180290a421c4c04b90f4805300440148007006e156c012806f0c2614644298079802201fc78890f70295018e014802500c6004442886a310d6019408081b700ce2e24097829f035d018e0148063004901de00887cd24610196003807e80c7001c01b88510a321a8c43580d30d1e372a014c029004a019429080110052018a032c01100de011400380370ab6019430a8707014227ec4ba8075829601fa032c01100c7001c72d8045232204e402a8f2b00af00443e88139000e396c8f78327078a0f2c76081f7115e40ca02ac613002100a6008802500de001c07d80290c2a1c1c2b082d5007f07ec03f4029807e1f34014850d004a001c389809721ea2144023c01101f601bc29e80330dea39440e089ef0d5604e44b48a5501120be415f82c51dc20cbc1e78115025207ec0db86a908fa2c8a01fc0110052143401280fb008a001c29e88ad007e185438380a10ac227ec4ba8cf105ca0d2c872403f8022001c72d850d23221f4400881390a7a03ec03780450066486404787f512c622bc1b282cd137602244f4832680530094014803f0e0e1bd43a0403f800e00dc2bf8011004a14f401487cd00de184c28c885301a63dcc89b87b71d5639a419a40298022001c01b855b004a03ec03780451cb614f401980291e4246441628fe9049900a6008803300de011409c87d10c090096008806f008a001c01280290a1a184c01f80470e0e02847c48a111e09011e008803f0f9a184c2868ea70e6a152c04b8713049e1bd442990f505ca29cc3f48a4f14ae3ddc7cf82b7010100fe008850d1d4e1cd42a580071cb61bec14788ad00a200ec15f81390fa20f2c193828d1376093c81181f28053001c01b855b0ae200a400888530a220c8a014c011000e00dc2b886150e0e15d42ad8ea70e6a152c03782371ab601fc0fd86bb05aa03dc0b44025802200fc0128007008a185438380a113e6278c10e8028807f00a400380250e0e00dc2ad803301c100a60088007008a009430a8707014227ec0378ea7005222b401d803315e100ee7a9896b07ea121428040298022001c01280450c2a1c1c05089fb00de00dc2b68575006625641fa85fb07b20f6c1a64025802201bc02280070066009437a87350e2615c47538d0b21ea1e6c01b849310a2390c43589ef0d56256452a8305065d00960088007006601bc72d85710c261c4c75391911a1643d457888c110aa47ca00bc0711e85001e00b80cb002200a40088007004a000401f80170132184c1c08071003a0f24163803b13ca418a01dcef9085200ea01fc011000e0094000838100ad001e0128001002e007401881cf000e0f2477e4007802200940008017003a0b2c0e780310702184c1998017000e089201dc0111f123f7c2d2817f00a6160c89c4025808e005c01f80990076043c7a58024807f011c01d88af00aa07dc01f83cf06a64214819814f03da17fa02fc7290a4500fe00887d106fe146437d8017006a00fc02f86e30fae3fcc2ff403f909e3f2c731803e80ab))) (q (q (ReplayFast.packedGroup 6 0x1f3c19289bb13ee01048a180cb0ab60e0c2c140418022001c00b833f079604e43e78325137627dc01d802d0a324134527824b00820c7c06740418022002c00b833f079604e43e78325209a293c37a824b143a1fbc3db8e89110a213c49d403b802214441794017800e009439a90fb21de00ec122804105ea450c00b85c880830044003803b048a009487790370e6a1bec1e5804100aa00dc028811f1596024406b90c080a30044003873521de40dc37d82450082015438884d11d3a430430e8ad300a205cc242822c80ab002c4568299126101463518245019a2be433780a68083001c037873500a23a9c868802d057e256c7e18ea1056900ee00390ef21f61cd4012803b05ea450c2e480cb002f068c0b98017115a1e8c07f403b802201140378011006a178a016c0070ae24342015c06705f900960038025005607a41ac802d0de2455a016c007005600940f4835506b20b14388900f203209ac16d802d0a323f2c29e8c710be20472016c0070e6a009475390d10b9200b42b8402b80560cfc3e7803b002204e439880c880770044003802b0f9e0cfc09c802500da0b141e583251376413481189c700820b940b9888f00aa102a01cc011009239f2015c02b13da0a1a019c571143100ae0038011079601b409c8025048a00ac01691430ab600cc834402d8022001c128402b800e0b1480c873521de1f4c38884d12182099416d8a9f154e025c8688ef503ca12141334025804a073c89540258022001c01881cf026a01b401286f502ae25e44bf866d128a1aac7298bda804b001c80c87d3004e00941ca811302a50096008806d006200942988178804b001c19e82c509a2430413282db153a0eec1b4400b81da001e0088007004a00ac02486150e0e02844f98e9f002200b400580070056012430a8707014227cc76480250012007451483f4805b0044003800b0056012430a8707014227ec79d89f3004a3a7c4d48f2080170044003802b0092185438380a100160e044fd8f3b22ea01fa005c011000e00ac02486150e0e02844f980251d3e0044003802b0092185438380a113f63cec4f98ec9004a396c0058011000e00ac02486150e0e02844f98f090075002e1fa8b0100160602015c011004a001c268802b070200e40298e4d0b0643142868607005a1d5c09c87d100120f3419386f1137626f482686ab20463c0c4e3805700b203040c040599d8201c401e8e4d07d23b0c0df405780e20b1c72488950852101c88480ee805b00e402b806d0056007401282c9218a181c726850d000e00cc2a0802d1d1a214c8e8822f00fd015e008803900560f24726850d218a0094003854122de0a5c60c83f4807300440158381004a001c022820105ce00e403f806f020203144b789191e8205ec002921280730044003803900560e040128571006e1434309851d00ae2f3c5e8807f1f920c3c7594057802200943e888c480ab073403f4039802200ac1c08025000e00e444a805700fd00e600880070c2600ac1c0802500120fd41e28390805700ac2c1805300aa010c01c807b1c99015601582f50b06009401c82c3049100e601590c50c0e3934286858305ea014c012827b10aa00e4164806d1cc200b44f180f714263f443b0403b82721f4472340399c7249ba015c011004a001c015803900aa00ec760886f079e2f4403f8f1700af004401286f10f9a184c4298fe7212100ee012800700721bc401d889500ae00dc286853b15463f5202bc011004a225403786f10f9a156c29d8fd5146e28ec7bb8fb7029608ac3f840558022001c02a80370a1a0dfc01c803b0c26214c03290911eda3c4202ac0110ab601bc003803b0c26015403f4039802200ec012800700723c844b583f50de614ec03f873100de0b1c2428b0113623be44b98a37029601743a740398022001c01d8039006e016c03240398022001c01d80250a76156c3e881391cb600ac309824500ae0c9c8f783c5079601bc02a8039054a28fc5068fa280ab00440fd810100a9015e0088613000e015a01dc011005600940038571006e1bcc28686130a3a00ec02c8063065e3f2403f40639696009202cc01110a61f34012800702720dfc75d80771d82016419c89871e12279c19387750fd100ee0038571006e0094031803b1e4225ac03f82c71cd60e1442a8891048e42b464a40638022001c72d8571006e184c28680250de601644c586ab09b6004401580070ae2184c72d806300b201bc760853901020afc03e40598022001c02c40818022001c01b86130a1a00944c58fdf20462844158827b10aa06d203ec011027215c401b803d07d202cc00c8163060e3a742fc82e51d7a1402031c0110fa204e4003861307960c9c02bc9bd1e060162015c02500d60b24015850d00ae03ec0164059a12201fa02bc0110056025c2868025059201ac0038541006639844f289ef12323be45788a3b05622c04177827b11160fd202ac011008a171a015c007006e15c4012802985920132012c011004a00043e6802910a60a8a014c011004a004c3db8735000e1c4c02a80290eae160c1e687970f36230417281d103f207f47aa40298022001c012838100aa004c3db87350e2600a404b879b0f2e234480e802b1d3a181c460850d000239548f28f0480530044012820100aa0b9c022800700521b2400087cd002600dc2ad888d1dce) (ReplayFast.packedGroup 6 0x1f3c0048519008d00ae003800f006e00243e985190a7a1bec2fd8fe315d9008e678921912dd002600b80070022008c009800f00560594020803700120ff411c4009800e005c009800903a501060088017000e008c00981650402003c022855b036500ae00380110046004c00780450056010488282e7035a26c44b982d300fd0106008850d040201142ad809714c20e0a015c011004608040078045006e156c2b8802b1dd20de44b7402b80120fd48c180008047001c00b8011001e3e7401587cf004604cc0228611005a07ec4db898b1fbe27dc508803b008214340038011002e002c099863d017e46cc42786a10325010600b80070022008c0078133005a26dc4c589f70c22081c01b402d801e01fa015c007002e0044007807f0fa61c4401181330c2214444db898b13ee3f0c01b800700560042011c00b002e001c38b8023001e3e742b8802d006e143402087cf00fe46cc001827b0da61b8c17582f104de0e340284041800e00440078571006e147438b87d305fa01fa011c007002e0044035800f1f3a04cc0229219061625bc0a3401f802e0d4c020400f800e004402581bb000e004409a800f17ae1c5c026801f0022001c011404d800e004400b87170096003c09a8395079e09ac0cb8607009a261c4bd81e6809b004400b800b008a02a40be84b52059012e00b80070022003c5eb83530082004c10088a510ba203437789850016005c003801106a60104009885d17ae229438b8263097a24f40d484c28083005c00387aa805f1a9408081fb0b7a031417282c28037001c42790d910b9003e0038017002200bc0378711003604d402280350de649944a2820f12fe262c4f2850d0a32144415984e3245215c429c86070a0e04340078019024202ba017c0110062006c09a8011008a01ac13b401b8022042400d802e8067005c427885718e500be0038011002e002c8779037115e04240378135008a499492d803512fe262c4d8815d02b206040be91cf067207141b8831503f22ea425082bf03e5009e00a850104fa017a011cfe506ee084a010c37d0021005e0038011002e00841e48023058e1bcc00980cb004e00bc29d87311f6645bc00483f5053a070c8a5830d033e160a017c011000e002c013801700420f2401182c70e22004c73585790a123d9c50c8797085201c401e8e390dca26b477c9047138e0a043ab911518de012c292873f10c60fa47de81df05b2494c4428154804f001c00880210196005c1e48023058e1bcc0098135006a13844f289ef12323be44218a3b085239740ae8f670806190a010c011002e080402280230042009c2b08188804f00440058021004e005c10080450046004c73581890ab600dc28090571c8a0bda010c0270046005c010853b005e01847cb402f800e004400b801300120fd414e81c3078a387c0204021801600440038027005e00f426880450046005c0098e6b0ae2000c01b853300420b9c37186e70e5e143416381dd00de26b44d88ef9208e25cc4e3828105be44540198895043e0b640b480af0d6a1ac43568073117a4512019c007179e00f42688711002e004c1fa81c32296185c27e85fb147100be003802700460b2c0268032804f00bc011c00700160044013801700261c444f080230b06012408385090a1e05cc07380e30ab60f2400086110706049441589f318de3c241404027800e002c008801700261c444f080230b06041c284850f000204d47ec4023800e002c00880170402004c38889e10ab60114774896f208e0a040378055079225b47648a250d9a1b2401190cb17ae3edc4fa8f411232000437a87b71f0208c493584e10962001444287e9109e009a02ac1a7002101063038390804b0c5c0084017800e002c0208273002e0b1c3988711004a00f402a8395201e07a4135896b109e0ce430386f1112a015c02c89ad139628ec15882bb05b2101c7ea874d00d201bc25285390f4602bc25080db0a010166008804913ea3edc0a480a080af1bc4398875700de016415d40558022005c09c8ebb000e010413980170fa6091402a805700b6217412f853b1f65016e00882890cd1015e0058055004a015c03882f50a1215e4280827d030d015e008804100aa04e400b9013135a3d044db807e80ab001c020824504e6005c02b805505ea160c161820880ab001c00887d302721c4400b8045202626b477c8f41146e097c02a4057800e002c0088041048a1f4c1398017058e1cc4012857100ae1bcc022901300de26b44d88ef9142a25cc51b805b109e21744488a930e9a14e43d1850105ca0b7c05b816c80b7001c0088017202626b47a0804502721c440134059a2ce26b202bc011000e00943e9871700a60a542b980430a3a0bf202ac85d004d014628d851d055501060038035002e1bcc3888041201e09ac4278607005e032c5e14041802e01040178016808300443799053019600d43d94027800e0044133826306e241fa00bc007002e009c80787350036445402082f50b9205cc3da88748083001c00b80270e2209ac303900f109e01042888f7100750106003806f003607a4388826b0c0e403c4278253005a146418f80788037001c0088135032e00d40e5914f0196006c4bf4027800e004400b8bd7072a25ac09a900f004e43bc8c8884f006a14440a99037067208fa00bc007002204e41e58017067e)) (q (ReplayFast.packedGroup 5 0x9c2001c011000a002c00480190002001c00b8e4d0b062784007827500060dd44f2904d0472004400280130019000e0008007002e393411c80190012002c0088001001a005c003800509ce000c39d8a2d0e7a076c7268f6705ca14342c189e104ea04e41e687cf11060c9c01e89bb204602e200cc0070e21004e09c8e90801f1804006c005002e000400e400980260016000800500120064038800f05ea3b1c00d800d0ab600844f989e3002e00040b8401b802e000400589170af214242ea8500801f002c000801900e23934029809705ea003c0d14019800e005c0088019000a04cc01c40198002002c0028e4d012e1434730891914760bd40498500801b002c00080268013005c008800700020024002813301961bcc08881cb130a0c744f187d3003e07e450982890036013a004c00b000200240388e4d012e003417a800f8a0209f440a400d802e00440008007000a393404b800900a6010c286871700e204cc71c81eb01de00d437981cb092213843e9822d13c6099c3538a132081002600380110002005c0058005026600c400480490c22003c05e82f505921b240368db3001a262c4d88ee31eae4044189400f80220024024809a801300440008017000e001472680970a1a04cc0e58883003d001600380110002001438882f5228602641ae855b0b061a8c30881430041001600380010af2450a000c007001e0064000802913ca3be40d64001800e005c00880090a32003c00c82750402004c0118045000207dc18f86f51dd225bc48c8f411f2e138429c8005016a2b3c0c240198022003c01280370a1a0064004806f008a14ec01489e513c63ddc503802f0059009600c802512de2464014c3750011006600b80070022003c004806f0266011439a80191dea0b94014802b12de27d401d803302062532019c00b002e003c01b802303ee3b0400480b323f201fa015c011001e0024022856880530044007803e8033001c00b80110e6a00240118519001e01bc09980450ab600944b789f5004225340818b690d0e0064019903700f100962ad8011001e002403780748047001c011806b0012003c01482e7035a3b640124029800e008c035800900020c64012896f1232394a011c007002e00440148023220a04cc18440238022005c003802902660c24003800b00121a8c01480230a1a1c4468587a30022001c00b8133001203ec03580450a7a075450485bc8053008c004806b0ab6025c01089fb12ea011a011c0090052005c0038011001e00dc2ad8f9d001201ac022873500561edc4ad80228057001c3888735005600cc02040478022002400780748083001c00b800f1f3a) (ReplayFast.packedGroup 2 0x17000e0044000800f000a2f5c3a38f8d00063b1c0048eb90b7201fc0388ec104723f2400a850902162e8a004c0110012001c000800d002e000c3088049001e44140b9857901c60374415803d1d823882002c017000a0044007800304ea)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z995 := (m.upC 19 0 [18, 51] (by decide))
  have Z999 := (m.upC 19 0 [17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h44 h55 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2985,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z741,Z3686,Z741,Z741⟩,⟨Z1518,Z5244,Z1518,Z1518⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5853,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩⟩,⟨⟨Z262,(R u109 Z3147 109),Z262,Z262⟩,⟨(R u20 Z999 20),Z3992,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1588,Z5385,Z1588,Z1588⟩,(R u109 Z2365 109)⟩,⟨⟨Z362,Z3279,Z362,Z362⟩,⟨(R u84 Z1214 84),Z4586,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1811,Z5550,Z1811,Z1811⟩,(R Z2574 u98 98)⟩,⟨⟨(R Z536 u12 12),Z3418,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1360,Z4880,Z1360,Z1360⟩,⟨Z2021,Z5724,Z2021,Z2021⟩,(R u119 Z2820 119)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z775,Z3756,Z775,Z775⟩,⟨Z1536,Z5283,Z1536,Z1536⟩,⟨Z2234,Z5876,Z2234,Z2234⟩⟩,⟨⟨Z288,Z3195,Z288,Z288⟩,⟨(R u84 Z1017 84),Z4268,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1604,Z5445,Z1604,Z1604⟩,Z2435⟩,⟨⟨Z394,Z3297,Z394,Z394⟩,⟨(R Z1257 u17 17),Z4775,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5612,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u76 Z597 76),Z3475,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1386,Z5076,Z1386,Z1386⟩,⟨Z2042,Z5751,Z2042,Z2042⟩,(R u119 Z2839 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3044,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z804 76),Z3817,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨⟨Z310,Z3211,Z310,Z310⟩,⟨(R u21 Z1080 21),Z4402,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1646,Z5467,Z1646,Z1646⟩,(R Z2487 u108 108)⟩,⟨⟨(R u65 Z437 65),Z3315,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1297,Z4812,Z1297,Z1297⟩,⟨(R u34 Z1943 34),Z5658,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2736⟩,⟨⟨(R u109 Z664 109),Z3564,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1438 84),Z5149,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2058,Z5775,Z2058,Z2058⟩,(R u119 Z2874 119)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3082,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u76 Z822 76),Z3854,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1570,Z5364,Z1570,Z1570⟩,(R u109 Z2325 109)⟩,⟨⟨Z341,Z3260,Z341,Z341⟩,⟨(R Z1126 u85 85),Z4516,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5502,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,(R u113 Z2514 113)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3373,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1331,Z4855,Z1331,Z1331⟩,⟨Z1984,Z5699,Z1984,Z1984⟩,Z2776⟩,⟨⟨Z709,Z3618,Z709,Z709⟩,⟨Z1496,Z5199,Z1496,Z1496⟩,⟨Z2076,Z5807,Z2076,Z2076⟩,(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u106 Z2991 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z755,Z3691,Z755,Z755⟩,⟨Z1524,Z5259,Z1524,Z1524⟩,⟨(R u44 Z2194 44),Z5860,(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z270,Z3163,Z270,Z270⟩,⟨(R u20 Z1005 20),Z4036,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1592,Z5393,Z1592,Z1592⟩,(R u45 Z2396 45)⟩,⟨⟨Z379,Z3283,Z379,Z379⟩,⟨(R u84 Z1221 84),Z4610,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,(R u49 Z2591 49)⟩,⟨⟨(R u76 Z543 76),Z3425,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1371,Z4895,Z1371,Z1371⟩,⟨Z2030,Z5729,Z2030,Z2030⟩,(R u119 Z2827 119)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3026,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z781,Z3763,Z781,Z781⟩,⟨Z1540,Z5288,Z1540,Z1540⟩,⟨(R Z2238 u108 108),Z5881,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z292,Z3199,Z292,Z292⟩,⟨(R u84 Z1021 84),Z4322,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1610,Z5451,Z1610,Z1610⟩,Z2455⟩,⟨⟨Z401,Z3301,Z401,Z401⟩,⟨Z1262,Z4782,Z1262,Z1262⟩,⟨(R (R Z1870 u98 98) u108 108),Z5629,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3517,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1390,Z5085,Z1390,Z1390⟩,⟨Z2046,Z5756,Z2046,Z2046⟩,Z2856⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3049,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z808 76),Z3829,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1558,Z5318,Z1558,Z1558⟩,(R u109 Z2313 109)⟩,⟨⟨Z323,Z3238,Z323,Z323⟩,⟨(R u21 Z1086 21),Z4434,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1655,Z5472,Z1655,Z1655⟩,(R u49 Z2495 49)⟩,⟨⟨(R u65 Z446 65),Z3319,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,Z4833,Z1315,Z1315⟩,⟨Z1965,Z5664,Z1965,Z1965⟩,Z2754⟩,⟨⟨Z682,Z3599,Z682,Z682⟩,⟨(R u21 Z1449 21),Z5155,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2062,Z5779,Z2062,Z2062⟩,Z2892⟩⟩,⟨⟨⟨Z194,Z3091,Z194,Z194⟩,⟨(R u113 (R u65 Z876 65) 113),Z3861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1574,Z5369,Z1574,Z1574⟩,(R u45 Z2331 45)⟩,⟨⟨Z346,Z3267,Z346,Z346⟩,⟨Z1163,Z4548,Z1163,Z1163⟩,⟨Z1771,Z5507,Z1771,Z1771⟩,(R u113 Z2518 113)⟩,⟨⟨(R u76 Z496 76),Z3380,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1335,Z4859,Z1335,Z1335⟩,⟨(R Z2001 u55 55),Z5709,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2780⟩,⟨⟨Z715,Z3635,Z715,Z715⟩,⟨Z1500,Z5211,Z1500,Z1500⟩,⟨Z2080,Z5815,Z2080,Z2080⟩,(R Z2967 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z761,Z3725,Z761,Z761⟩,⟨Z1528,Z5265,Z1528,Z1528⟩,⟨(R u44 Z2198 44),Z5865,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z275,Z3173,Z275,Z275⟩,⟨(R u84 Z1009 84),Z4212,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1596,Z5410,Z1596,Z1596⟩,(R u109 Z2411 109)⟩,⟨⟨Z383,Z3287,Z383,Z383⟩,⟨Z1232,Z4648,Z1232,Z1232⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5595,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R u76 Z548 76),Z3451,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1378,Z4899,Z1378,Z1378⟩,⟨Z2034,Z5741,Z2034,Z2034⟩,(R u119 Z2831 119)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3031,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z793,Z3771,Z793,Z793⟩,⟨Z1545,Z5300,Z1545,Z1545⟩,⟨(R u44 Z2248 44),Z5888,(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨Z296,Z3203,Z296,Z296⟩,⟨(R u21 Z1031 21),Z4332,(R u21 Z1031 21),(R u21 Z1031 21)⟩,⟨Z1630,Z5456,Z1630,Z1630⟩,Z2475⟩,⟨⟨Z405,Z3307,Z405,Z405⟩,⟨Z1283,Z4794,Z1283,Z1283⟩,⟨(R u109 Z1905 109),Z5643,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3524,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u84 Z1422 84),Z5091,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2050,Z5760,Z2050,Z2050⟩,(R Z2865 u55 55)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3053,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z812,Z3843,Z812,Z812⟩,⟨Z1562,Z5325,Z1562,Z1562⟩,(R u109 Z2317 109)⟩,⟨⟨Z329,(R u119 Z3245 119),Z329,Z329⟩,⟨Z1118,Z4470,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2506 113)⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨Z1320,Z4841,Z1320,Z1320⟩,⟨(R Z1972 u98 98),Z5669,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2758⟩,⟨⟨Z692,Z3604,Z692,Z692⟩,⟨Z1476,Z5166,Z1476,Z1476⟩,⟨Z2066,Z5783,Z2066,Z2066⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3102 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z934,Z3875,Z934,Z934⟩,⟨Z1578,Z5373,Z1578,Z1578⟩,(R u109 Z2357 109)⟩,⟨⟨Z350,Z3271,Z350,Z350⟩,⟨(R u119 Z1173 119),Z4558,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R Z1788 u33 33),Z5528,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u106 Z504 106),Z3386,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1341,Z4864,Z1341,Z1341⟩,⟨(R u119 Z2009 119),Z5714,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2784⟩,⟨⟨Z720,Z3642,Z720,Z720⟩,⟨Z1505,Z5216,Z1505,Z1505⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5829,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3009,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z771,Z3730,Z771,Z771⟩,⟨Z1532,Z5274,Z1532,Z1532⟩,⟨Z2230,Z5870,Z2230,Z2230⟩⟩,⟨⟨Z284,Z3186,Z284,Z284⟩,⟨(R u84 Z1013 84),Z4234,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1600,Z5438,Z1600,Z1600⟩,(R u109 Z2421 109)⟩,⟨⟨Z389,Z3293,Z389,Z389⟩,⟨Z1239,Z4702,Z1239,Z1239⟩,⟨(R u44 (R u34 Z1829 34) 44),Z5605,(R u44 (R u34 Z1829 34) 44),(R u44 (R u34 Z1829 34) 44)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u76 Z592 76),Z3469,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1382,Z5058,Z1382,Z1382⟩,⟨Z2038,Z5746,Z2038,Z2038⟩,(R u119 Z2835 119)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3037,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z800 u12 12),Z3811,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1549,Z5305,Z1549,Z1549⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨⟨Z300,Z3207,Z300,Z300⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4350,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1639,Z5462,Z1639,Z1639⟩,(R Z2483 u108 108)⟩,⟨⟨(R u1 Z420 1),Z3311,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1288,Z4802,Z1288,Z1288⟩,⟨Z1924,Z5651,Z1924,Z1924⟩,(R u113 Z2713 113)⟩,⟨⟨(R u109 Z657 109),Z3557,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1431 84),Z5138,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2054,Z5765,Z2054,Z2054⟩,(R u119 Z2869 119)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u44 Z3066 44),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z3849,Z818,Z818⟩,⟨Z1566,Z5359,Z1566,Z1566⟩,(R u109 Z2321 109)⟩,⟨⟨Z334,(R u119 Z3252 119),Z334,Z334⟩,⟨Z1122,Z4498,Z1122,Z1122⟩,⟨(R u34 Z1725 34),Z5487,(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u113 Z2510 113)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3327,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1324,Z4849,Z1324,Z1324⟩,⟨(R Z1976 u98 98),Z5683,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2771⟩,⟨⟨Z702,Z3610,Z702,Z702⟩,⟨Z1485,Z5187,Z1485,Z1485⟩,⟨Z2070,Z5791,Z2070,Z2070⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u109 Z3134 109),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z970 84),Z3885,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1583,Z5378,Z1583,Z1583⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z355,Z3275,Z355,Z355⟩,⟨(R u20 Z1189 20),Z4570,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1797,Z5542,Z1797,Z1797⟩,(R u113 Z2550 113)⟩,⟨⟨Z532,Z3412,Z532,Z532⟩,⟨Z1354,Z4873,Z1354,Z1354⟩,⟨(R u119 Z2013 119),Z5720,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 Z2816 119)⟩,⟨⟨Z724,Z3649,Z724,Z724⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨(R u106 Z2172 106),Z5834,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u106 Z2986 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z746,Z3688,Z746,Z746⟩,⟨Z1519,Z5248,Z1519,Z1519⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5854,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩⟩,⟨⟨Z263,Z3153,Z263,Z263⟩,⟨(R u20 Z1000 20),Z4030,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1589,Z5386,Z1589,Z1589⟩,(R u45 Z2383 45)⟩,⟨⟨Z363,Z3280,Z363,Z363⟩,⟨(R u84 Z1215 84),Z4588,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1812,Z5561,Z1812,Z1812⟩,Z2575⟩,⟨⟨(R Z537 u12 12),Z3420,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1366,Z4881,Z1366,Z1366⟩,⟨(R u119 Z2022 119),Z5726,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u119 Z2821 119)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3023,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,Z3758,Z776,Z776⟩,⟨Z1537,Z5284,Z1537,Z1537⟩,⟨Z2235,Z5877,Z2235,Z2235⟩⟩,⟨⟨Z289,Z3196,Z289,Z289⟩,⟨(R u84 Z1018 84),Z4270,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1605,Z5446,Z1605,Z1605⟩,(R u44 Z2452 44)⟩,⟨⟨Z395,Z3298,Z395,Z395⟩,⟨(R Z1259 u17 17),Z4779,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1867 u98 98),Z5619,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u76 Z602 76),Z3498,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1387,Z5077,Z1387,Z1387⟩,⟨Z2043,Z5752,Z2043,Z2043⟩,Z2840⟩⟩,⟨⟨⟨Z88,Z3046,Z88,Z88⟩,⟨Z805,Z3823,Z805,Z805⟩,⟨Z1554,Z5312,Z1554,Z1554⟩,(R u45 Z2297 45)⟩,⟨⟨Z320,Z3218,Z320,Z320⟩,⟨(R u21 Z1083 21),Z4422,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1648,Z5468,Z1648,Z1648⟩,(R u49 Z2490 49)⟩,⟨⟨(R u65 Z440 65),Z3316,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1298,Z4816,Z1298,Z1298⟩,⟨Z1954,Z5659,Z1954,Z1954⟩,Z2748⟩,⟨⟨Z665,Z3568,Z665,Z665⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5151,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2059,Z5776,Z2059,Z2059⟩,(R u119 Z2875 119)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3083,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z827,Z3855,Z827,Z827⟩,⟨Z1571,Z5365,Z1571,Z1571⟩,(R u109 Z2326 109)⟩,⟨⟨Z342,Z3264,Z342,Z342⟩,⟨(R Z1127 u85 85),Z4532,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z5503,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u76 Z486 76),Z3375,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1332,Z4856,Z1332,Z1332⟩,⟨Z1995,Z5701,Z1995,Z1995⟩,Z2777⟩,⟨⟨Z711,Z3620,Z711,Z711⟩,⟨(R Z1497 u85 85),Z5204,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2077,Z5808,Z2077,Z2077⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u106 Z2992 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z756,Z3692,Z756,Z756⟩,⟨Z1525,Z5260,Z1525,Z1525⟩,⟨(R u44 Z2195 44),Z5861,(R u44 Z2195 44),(R u44 Z2195 44)⟩⟩,⟨⟨Z271,Z3169,Z271,Z271⟩,⟨(R u20 Z1006 20),Z4148,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1593,Z5395,Z1593,Z1593⟩,(R u45 Z2397 45)⟩,⟨⟨Z380,Z3284,Z380,Z380⟩,⟨(R u84 Z1225 84),Z4618,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1817,Z5588,Z1817,Z1817⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R u76 Z544 76),Z3427,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1373,Z4896,Z1373,Z1373⟩,⟨Z2031,Z5730,Z2031,Z2031⟩,(R u119 Z2828 119)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3028,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z786,Z3765,Z786,Z786⟩,⟨Z1541,Z5289,Z1541,Z1541⟩,⟨(R Z2239 u108 108),Z5883,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z293,Z3200,Z293,Z293⟩,⟨(R u84 Z1022 84),Z4326,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1616,Z5452,Z1616,Z1616⟩,Z2459⟩,⟨⟨Z402,Z3302,Z402,Z402⟩,⟨Z1265,Z4784,Z1265,Z1265⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,(R u84 Z2674 84)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3519,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1391,Z5086,Z1391,Z1391⟩,⟨Z2047,Z5757,Z2047,Z2047⟩,(R Z2861 u55 55)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3050,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u76 Z809 76),Z3830,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1559,Z5319,Z1559,Z1559⟩,(R u109 Z2314 109)⟩,⟨⟨Z324,(R u119 Z3239 119),Z324,Z324⟩,⟨Z1096,Z4446,Z1096,Z1096⟩,⟨Z1656,Z5476,Z1656,Z1656⟩,(R u49 Z2496 49)⟩,⟨⟨(R u65 Z447 65),Z3320,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z4835,Z1317,Z1317⟩,⟨Z1966,Z5666,Z1966,Z1966⟩,Z2755⟩,⟨⟨Z683,Z3601,Z683,Z683⟩,⟨(R u21 Z1452 21),Z5160,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2063,Z5780,Z2063,Z2063⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3099 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z920 84),Z3866,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1575,Z5370,Z1575,Z1575⟩,(R u45 Z2332 45)⟩,⟨⟨Z347,Z3268,Z347,Z347⟩,⟨(R u119 Z1164 119),Z4552,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z1782,Z5521,Z1782,Z1782⟩,(R u113 Z2519 113)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3382,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1336,Z4860,Z1336,Z1336⟩,⟨(R Z2003 u55 55),Z5711,(R Z2003 u55 55),(R Z2003 u55 55)⟩,Z2781⟩,⟨⟨Z716,Z3637,Z716,Z716⟩,⟨Z1501,Z5212,Z1501,Z1501⟩,⟨Z2081,Z5823,Z2081,Z2081⟩,Z2968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3004,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z762,Z3726,Z762,Z762⟩,⟨Z1529,Z5266,Z1529,Z1529⟩,⟨(R u44 Z2199 44),Z5866,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z276,Z3175,Z276,Z276⟩,⟨(R u84 Z1010 84),Z4214,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1597,Z5413,Z1597,Z1597⟩,(R u109 Z2412 109)⟩,⟨⟨Z384,Z3288,Z384,Z384⟩,⟨Z1235,Z4674,Z1235,Z1235⟩,⟨(R u44 Z1823 44),Z5597,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨Z557,Z3452,Z557,Z557⟩,⟨Z1379,Z4900,Z1379,Z1379⟩,⟨Z2035,Z5743,Z2035,Z2035⟩,(R u119 Z2832 119)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3032,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z797,Z3773,Z797,Z797⟩,⟨Z1546,Z5302,Z1546,Z1546⟩,⟨(R u44 Z2250 44),Z5889,(R u44 Z2250 44),(R u44 Z2250 44)⟩⟩,⟨⟨Z297,Z3204,Z297,Z297⟩,⟨(R u21 Z1037 21),Z4334,(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨Z1633,Z5459,Z1633,Z1633⟩,Z2476⟩,⟨⟨Z406,Z3308,Z406,Z406⟩,⟨Z1285,Z4795,Z1285,Z1285⟩,⟨(R u109 Z1911 109),Z5644,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 (R u21 Z2700 21) 49)⟩,⟨⟨(R u45 Z622 45),Z3525,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u84 Z1425 84),Z5101,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2051,Z5762,Z2051,Z2051⟩,Z2866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u44 Z3055 44),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z813,Z3845,Z813,Z813⟩,⟨Z1563,Z5329,Z1563,Z1563⟩,(R u109 Z2318 109)⟩,⟨⟨Z330,(R u119 Z3246 119),Z330,Z330⟩,⟨Z1119,Z4474,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5483,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2507 113)⟩,⟨⟨Z465,Z3324,Z465,Z465⟩,⟨Z1321,Z4844,Z1321,Z1321⟩,⟨(R Z1973 u98 98),Z5670,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2759⟩,⟨⟨Z694,Z3606,Z694,Z694⟩,⟨Z1477,Z5180,Z1477,Z1477⟩,⟨Z2067,Z5784,Z2067,Z2067⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3103 u108 108),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z962 u17 17),Z3880,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1579,Z5374,Z1579,Z1579⟩,(R u109 Z2358 109)⟩,⟨⟨Z351,Z3272,Z351,Z351⟩,⟨(R u119 Z1174 119),Z4560,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R Z1789 u33 33),Z5530,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨(R u106 Z505 106),Z3388,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1344,Z4865,Z1344,Z1344⟩,⟨Z2010,Z5715,Z2010,Z2010⟩,Z2785⟩,⟨⟨Z721,Z3644,Z721,Z721⟩,⟨Z1506,Z5217,Z1506,Z1506⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5830,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R Z2972 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,Z3732,Z772,Z772⟩,⟨Z1533,Z5277,Z1533,Z1533⟩,⟨Z2231,Z5873,Z2231,Z2231⟩⟩,⟨⟨Z285,Z3189,Z285,Z285⟩,⟨(R u84 Z1014 84),Z4236,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1601,Z5441,Z1601,Z1601⟩,(R u109 Z2422 109)⟩,⟨⟨Z390,Z3294,Z390,Z390⟩,⟨Z1241,Z4706,Z1241,Z1241⟩,⟨Z1850,Z5606,Z1850,Z1850⟩,(R u20 Z2646 20)⟩,⟨⟨(R u76 Z593 76),Z3470,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1383,Z5062,Z1383,Z1383⟩,⟨Z2039,Z5747,Z2039,Z2039⟩,(R u119 Z2836 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3038,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z801,Z3813,Z801,Z801⟩,⟨Z1550,Z5306,Z1550,Z1550⟩,(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨⟨Z307,Z3208,Z307,Z307⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4352,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1642,Z5463,Z1642,Z1642⟩,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z423 1),Z3312,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1292,Z4808,Z1292,Z1292⟩,⟨(R u34 Z1936 34),Z5652,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R u109 Z659 109),Z3559,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5146,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2055,Z5766,Z2055,Z2055⟩,(R u119 Z2870 119)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u44 Z3068 44),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z819,Z3850,Z819,Z819⟩,⟨Z1567,Z5360,Z1567,Z1567⟩,(R u109 Z2322 109)⟩,⟨⟨Z335,(R u119 Z3254 119),Z335,Z335⟩,⟨(R Z1123 u85 85),Z4506,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z5499,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,(R u113 Z2511 113)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3328,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1326,Z4850,Z1326,Z1326⟩,⟨Z1977,Z5695,Z1977,Z1977⟩,Z2772⟩,⟨⟨Z703,Z3612,Z703,Z703⟩,⟨Z1486,Z5188,Z1486,Z1486⟩,⟨Z2073,Z5793,Z2073,Z2073⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨Z247,(R u109 Z3139 109),Z247,Z247⟩,⟨(R u84 Z971 84),Z3887,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1584,Z5379,Z1584,Z1584⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z357,Z3276,Z357,Z357⟩,⟨(R u20 Z1201 20),Z4572,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1798,Z5543,Z1798,Z1798⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z533 u12 12),Z3413,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1355,Z4877,Z1355,Z1355⟩,⟨(R u119 Z2015 119),Z5721,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u119 Z2817 119)⟩,⟨⟨Z729,Z3651,Z729,Z729⟩,⟨Z1513,Z5236,Z1513,Z1513⟩,⟨(R u106 Z2181 106),Z5835,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u106 Z2978 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u106 Z2988 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z751,Z3689,Z751,Z751⟩,⟨Z1521,Z5253,Z1521,Z1521⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z5855,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩⟩,⟨⟨Z268,Z3158,Z268,Z268⟩,⟨(R u20 Z1002 20),Z4032,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1590,Z5389,Z1590,Z1590⟩,(R u45 Z2384 45)⟩,⟨⟨Z368,Z3281,Z368,Z368⟩,⟨(R u84 Z1219 84),Z4602,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1813,Z5577,Z1813,Z1813⟩,(R u49 Z2578 49)⟩,⟨⟨Z538,Z3422,Z538,Z538⟩,⟨Z1368,Z4889,Z1368,Z1368⟩,⟨(R u119 Z2023 119),Z5727,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 Z2822 119)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3024,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z777,Z3759,Z777,Z777⟩,⟨Z1538,Z5286,Z1538,Z1538⟩,⟨(R Z2236 u108 108),Z5879,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z290,Z3197,Z290,Z290⟩,⟨(R u84 Z1019 84),Z4272,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,(R u44 Z2453 44)⟩,⟨⟨Z399,Z3299,Z399,Z399⟩,⟨(R Z1260 u17 17),Z4780,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5622,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u76 Z603 76),Z3510,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1388,Z5078,Z1388,Z1388⟩,⟨Z2044,Z5753,Z2044,Z2044⟩,Z2854⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3047,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z806,Z3826,Z806,Z806⟩,⟨Z1555,Z5315,Z1555,Z1555⟩,(R u45 Z2309 45)⟩,⟨⟨Z321,(R Z3235 u55 55),Z321,Z321⟩,⟨(R u21 Z1084 21),Z4428,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1653,Z5470,Z1653,Z1653⟩,(R u49 Z2491 49)⟩,⟨⟨(R u65 Z441 65),Z3317,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z4817,Z1307,Z1307⟩,⟨Z1960,Z5661,Z1960,Z1960⟩,Z2749⟩,⟨⟨Z671,Z3572,Z671,Z671⟩,⟨Z1447,Z5152,Z1447,Z1447⟩,⟨Z2060,Z5777,Z2060,Z2060⟩,(R u119 Z2876 119)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3085,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3856,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,Z5367,Z1572,Z1572⟩,(R u109 Z2327 109)⟩,⟨⟨Z343,Z3265,Z343,Z343⟩,⟨Z1129,Z4534,Z1129,Z1129⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,(R u113 Z2516 113)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3376,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1333,Z4857,Z1333,Z1333⟩,⟨(R Z1998 u55 55),Z5705,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2778⟩,⟨⟨Z712,Z3632,Z712,Z712⟩,⟨(R Z1498 u85 85),Z5205,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2078,Z5810,Z2078,Z2078⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2994,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z758,Z3694,Z758,Z758⟩,⟨Z1526,Z5263,Z1526,Z1526⟩,⟨(R u44 Z2196 44),Z5863,(R u44 Z2196 44),(R u44 Z2196 44)⟩⟩,⟨⟨Z272,Z3170,Z272,Z272⟩,⟨(R u84 Z1007 84),Z4152,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1594,Z5405,Z1594,Z1594⟩,(R u109 Z2409 109)⟩,⟨⟨Z381,Z3285,Z381,Z381⟩,⟨(R u84 Z1226 84),Z4630,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,(R u113 Z2603 113)⟩,⟨⟨(R u76 Z545 76),Z3428,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1374,Z4897,Z1374,Z1374⟩,⟨Z2032,Z5731,Z2032,Z2032⟩,(R u119 Z2829 119)⟩⟩,⟨⟨⟨Z35,Z3029,Z35,Z35⟩,⟨Z791,Z3767,Z791,Z791⟩,⟨Z1542,Z5290,Z1542,Z1542⟩,⟨(R Z2240 u108 108),Z5884,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z294,Z3201,Z294,Z294⟩,⟨(R u21 Z1025 21),Z4328,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1622,Z5453,Z1622,Z1622⟩,Z2469⟩,⟨⟨Z403,Z3303,Z403,Z403⟩,⟨Z1274,Z4788,Z1274,Z1274⟩,⟨(R u45 Z1873 45),Z5640,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2675⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3521,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1392,Z5087,Z1392,Z1392⟩,⟨Z2048,Z5758,Z2048,Z2048⟩,(R Z2862 u55 55)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3051,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z810 76),Z3831,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1560,Z5322,Z1560,Z1560⟩,(R u109 Z2315 109)⟩,⟨⟨Z325,(R u119 Z3242 119),Z325,Z325⟩,⟨Z1116,Z4450,Z1116,Z1116⟩,⟨Z1657,Z5477,Z1657,Z1657⟩,(R u49 Z2499 49)⟩,⟨⟨(R u65 Z449 65),Z3321,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1318,Z4838,Z1318,Z1318⟩,⟨Z1970,Z5667,Z1970,Z1970⟩,Z2756⟩,⟨⟨Z685,Z3602,Z685,Z685⟩,⟨(R u21 Z1458 21),Z5162,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2064,Z5781,Z2064,Z2064⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3100,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z922 84),Z3868,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1576,Z5371,Z1576,Z1576⟩,(R u45 Z2333 45)⟩,⟨⟨Z348,Z3269,Z348,Z348⟩,⟨(R u119 Z1165 119),Z4554,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R Z1786 u33 33),Z5523,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3384,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1337,Z4862,Z1337,Z1337⟩,⟨(R u119 Z2006 119),Z5712,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2782⟩,⟨⟨Z717,Z3639,Z717,Z717⟩,⟨Z1502,Z5213,Z1502,Z1502⟩,⟨Z2082,Z5827,Z2082,Z2082⟩,(R Z2969 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3005,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,Z3727,Z767,Z767⟩,⟨Z1530,Z5268,Z1530,Z1530⟩,⟨Z2209,Z5867,Z2209,Z2209⟩⟩,⟨⟨Z277,Z3176,Z277,Z277⟩,⟨(R u84 Z1011 84),Z4216,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1598,Z5415,Z1598,Z1598⟩,(R u109 Z2419 109)⟩,⟨⟨Z387,Z3290,Z387,Z387⟩,⟨Z1236,Z4694,Z1236,Z1236⟩,⟨(R u44 Z1826 44),Z5603,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨Z558,Z3456,Z558,Z558⟩,⟨Z1380,Z4901,Z1380,Z1380⟩,⟨Z2036,Z5744,Z2036,Z2036⟩,(R u119 Z2833 119)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3033,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z798 u12 12),Z3774,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1547,Z5303,Z1547,Z1547⟩,⟨(R u44 Z2259 44),Z5890,(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨Z298,Z3205,Z298,Z298⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4338,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1635,Z5460,Z1635,Z1635⟩,Z2481⟩,⟨⟨(R u1 Z408 1),Z3309,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1286,Z4797,Z1286,Z1286⟩,⟨(R u109 Z1912 109),Z5645,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨(R u109 Z648 109),Z3553,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5103,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2052,Z5763,Z2052,Z2052⟩,(R u119 Z2867 119)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u44 Z3058 44),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z814 76),Z3847,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1564,Z5341,Z1564,Z1564⟩,(R u109 Z2319 109)⟩,⟨⟨Z332,(R u119 Z3248 119),Z332,Z332⟩,⟨Z1120,Z4476,Z1120,Z1120⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5485,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2508 113)⟩,⟨⟨Z476,Z3325,Z476,Z476⟩,⟨Z1322,Z4845,Z1322,Z1322⟩,⟨Z1974,Z5679,Z1974,Z1974⟩,Z2760⟩,⟨⟨Z697,Z3608,Z697,Z697⟩,⟨Z1479,Z5183,Z1479,Z1479⟩,⟨Z2068,Z5786,Z2068,Z2068⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3104 u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z967 84),Z3881,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1580,Z5376,Z1580,Z1580⟩,(R u109 Z2359 109)⟩,⟨⟨Z352,Z3273,Z352,Z352⟩,⟨(R u119 Z1175 119),Z4566,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨(R Z1791 u33 33),Z5532,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z512,Z3390,Z512,Z512⟩,⟨Z1345,Z4871,Z1345,Z1345⟩,⟨(R u119 Z2011 119),Z5716,(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2786⟩,⟨⟨Z722,Z3645,Z722,Z722⟩,⟨Z1507,Z5219,Z1507,Z1507⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5831,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3020,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z3733,Z773,Z773⟩,⟨Z1534,Z5280,Z1534,Z1534⟩,⟨Z2232,Z5874,Z2232,Z2232⟩⟩,⟨⟨Z286,Z3191,Z286,Z286⟩,⟨(R u84 Z1015 84),Z4258,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1602,Z5442,Z1602,Z1602⟩,(R u109 Z2423 109)⟩,⟨⟨Z392,Z3295,Z392,Z392⟩,⟨Z1242,Z4758,Z1242,Z1242⟩,⟨Z1851,Z5608,Z1851,Z1851⟩,(R u20 Z2647 20)⟩,⟨⟨(R u76 Z594 76),Z3471,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1384,Z5072,Z1384,Z1384⟩,⟨Z2040,Z5748,Z2040,Z2040⟩,(R u119 Z2837 119)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3041,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z802 u12 12),Z3814,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1551,Z5307,Z1551,Z1551⟩,(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨⟨Z308,Z3209,Z308,Z308⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4382,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1644,Z5464,Z1644,Z1644⟩,Z2485⟩,⟨⟨(R u1 Z426 1),Z3313,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1294,Z4810,Z1294,Z1294⟩,⟨(R u34 Z1937 34),Z5653,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R u109 Z660 109),Z3560,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1435 84),Z5147,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2056,Z5767,Z2056,Z2056⟩,(R u119 Z2871 119)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3079,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u76 Z820 76),Z3852,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1568,Z5361,Z1568,Z1568⟩,(R u109 Z2323 109)⟩,⟨⟨Z336,(R u119 Z3255 119),Z336,Z336⟩,⟨(R Z1124 u85 85),Z4510,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z5500,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,(R u113 Z2512 113)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3337,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1327,Z4851,Z1327,Z1327⟩,⟨Z1978,Z5697,Z1978,Z1978⟩,Z2773⟩,⟨⟨Z705,Z3613,Z705,Z705⟩,⟨(R Z1494 u85 85),Z5191,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2074,Z5802,Z2074,Z2074⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨Z260,(R u109 Z3141 109),Z260,Z260⟩,⟨Z988,Z3888,Z988,Z988⟩,⟨Z1585,Z5380,Z1585,Z1585⟩,(R u109 Z2363 109)⟩,⟨⟨Z358,Z3277,Z358,Z358⟩,⟨(R u84 Z1209 84),Z4574,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1800,Z5545,Z1800,Z1800⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z534 u12 12),Z3415,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1356,Z4878,Z1356,Z1356⟩,⟨(R u119 Z2019 119),Z5722,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u119 Z2818 119)⟩,⟨⟨Z730,Z3680,Z730,Z730⟩,⟨Z1516,Z5239,Z1516,Z1516⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5836,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u106 Z2989 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z752,Z3690,Z752,Z752⟩,⟨Z1522,Z5258,Z1522,Z1522⟩,⟨Z2189,Z5856,Z2189,Z2189⟩⟩,⟨⟨Z269,Z3159,Z269,Z269⟩,⟨(R u20 Z1004 20),Z4034,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1591,Z5392,Z1591,Z1591⟩,(R u45 Z2395 45)⟩,⟨⟨Z377,Z3282,Z377,Z377⟩,⟨(R u84 Z1220 84),Z4606,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1814,Z5578,Z1814,Z1814⟩,(R u49 Z2589 49)⟩,⟨⟨(R u76 Z542 76),Z3424,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1370,Z4894,Z1370,Z1370⟩,⟨Z2025,Z5728,Z2025,Z2025⟩,(R u119 Z2823 119)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3025,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,Z3761,Z780,Z780⟩,⟨Z1539,Z5287,Z1539,Z1539⟩,⟨(R Z2237 u108 108),Z5880,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z291,Z3198,Z291,Z291⟩,⟨(R u84 Z1020 84),Z4274,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1609,Z5450,Z1609,Z1609⟩,(R u44 Z2454 44)⟩,⟨⟨Z400,Z3300,Z400,Z400⟩,⟨(R Z1261 u17 17),Z4781,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1869 u108 108),Z5627,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 Z612 76),Z3512,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1389,Z5083,Z1389,Z1389⟩,⟨Z2045,Z5755,Z2045,Z2045⟩,Z2855⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3048,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z807,Z3828,Z807,Z807⟩,⟨Z1556,Z5316,Z1556,Z1556⟩,(R u45 Z2312 45)⟩,⟨⟨Z322,(R Z3236 u55 55),Z322,Z322⟩,⟨(R u21 Z1085 21),Z4430,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1654,Z5471,Z1654,Z1654⟩,(R u49 Z2492 49)⟩,⟨⟨(R u65 Z443 65),Z3318,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1314,Z4829,Z1314,Z1314⟩,⟨Z1964,Z5662,Z1964,Z1964⟩,Z2750⟩,⟨⟨Z673,Z3598,Z673,Z673⟩,⟨Z1448,Z5153,Z1448,Z1448⟩,⟨Z2061,Z5778,Z2061,Z2061⟩,Z2880⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3089,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1573,Z5368,Z1573,Z1573⟩,(R u109 Z2328 109)⟩,⟨⟨Z345,Z3266,Z345,Z345⟩,⟨(R u21 Z1143 21),Z4546,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1770,Z5506,Z1770,Z1770⟩,(R u113 Z2517 113)⟩,⟨⟨(R u106 Z495 106),Z3378,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1334,Z4858,Z1334,Z1334⟩,⟨Z1999,Z5708,Z1999,Z1999⟩,Z2779⟩,⟨⟨Z714,Z3633,Z714,Z714⟩,⟨(R Z1499 u85 85),Z5206,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2079,Z5811,Z2079,Z2079⟩,Z2959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2999,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z759,Z3701,Z759,Z759⟩,⟨Z1527,Z5264,Z1527,Z1527⟩,⟨(R u44 Z2197 44),Z5864,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z273,Z3171,Z273,Z273⟩,⟨(R u84 Z1008 84),Z4170,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1595,Z5408,Z1595,Z1595⟩,(R u109 Z2410 109)⟩,⟨⟨Z382,Z3286,Z382,Z382⟩,⟨(R u84 Z1227 84),Z4632,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u34 Z1819 34),Z5594,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u76 Z547 76),Z3430,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1377,Z4898,Z1377,Z1377⟩,⟨Z2033,Z5740,Z2033,Z2033⟩,(R u119 Z2830 119)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3030,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z792,Z3769,Z792,Z792⟩,⟨Z1544,Z5298,Z1544,Z1544⟩,⟨(R u44 Z2247 44),Z5886,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z295,Z3202,Z295,Z295⟩,⟨(R u21 Z1026 21),Z4330,(R u21 Z1026 21),(R u21 Z1026 21)⟩,⟨Z1629,Z5455,Z1629,Z1629⟩,Z2470⟩,⟨⟨Z404,Z3304,Z404,Z404⟩,⟨Z1282,Z4790,Z1282,Z1282⟩,⟨(R u109 Z1899 109),Z5642,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2681⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3522,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1393,Z5090,Z1393,Z1393⟩,⟨Z2049,Z5759,Z2049,Z2049⟩,(R Z2864 u55 55)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3052,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z811,Z3842,Z811,Z811⟩,⟨Z1561,Z5323,Z1561,Z1561⟩,(R u109 Z2316 109)⟩,⟨⟨Z326,Z3244,Z326,Z326⟩,⟨Z1117,Z4458,Z1117,Z1117⟩,⟨Z1658,Z5478,Z1658,Z1658⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R u65 Z452 65),Z3322,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1319,Z4839,Z1319,Z1319⟩,⟨(R Z1971 u98 98),Z5668,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2757⟩,⟨⟨Z688,Z3603,Z688,Z688⟩,⟨Z1474,Z5163,Z1474,Z1474⟩,⟨Z2065,Z5782,Z2065,Z2065⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z3101 u108 108),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z924 84),Z3874,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1577,Z5372,Z1577,Z1577⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z349,Z3270,Z349,Z349⟩,⟨Z1172,Z4556,Z1172,Z1172⟩,⟨(R Z1787 u33 33),Z5527,(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2522⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3385,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1340,Z4863,Z1340,Z1340⟩,⟨Z2007,Z5713,Z2007,Z2007⟩,Z2783⟩,⟨⟨Z718,Z3641,Z718,Z718⟩,⟨Z1503,Z5214,Z1503,Z1503⟩,⟨(R (R Z2107 u33 33) u42 42),Z5828,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R Z2970 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3006,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,Z3729,Z768,Z768⟩,⟨Z1531,Z5272,Z1531,Z1531⟩,⟨Z2229,Z5868,Z2229,Z2229⟩⟩,⟨⟨Z283,Z3179,Z283,Z283⟩,⟨(R u84 Z1012 84),Z4224,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1599,Z5434,Z1599,Z1599⟩,(R u109 Z2420 109)⟩,⟨⟨Z388,Z3291,Z388,Z388⟩,⟨Z1238,Z4698,Z1238,Z1238⟩,⟨(R u44 Z1827 44),Z5604,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2615 113)⟩,⟨⟨Z564,Z3467,Z564,Z564⟩,⟨Z1381,Z4902,Z1381,Z1381⟩,⟨Z2037,Z5745,Z2037,Z2037⟩,(R u119 Z2834 119)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3035,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z799 u12 12),Z3810,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1548,Z5304,Z1548,Z1548⟩,(R u44 (R Z2263 u42 42) 44)⟩,⟨⟨Z299,Z3206,Z299,Z299⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4340,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1636,Z5461,Z1636,Z1636⟩,(R Z2482 u108 108)⟩,⟨⟨(R u1 Z414 1),Z3310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,Z4801,Z1287,Z1287⟩,⟨Z1920,Z5646,Z1920,Z1920⟩,(R u113 Z2712 113)⟩,⟨⟨(R u109 Z654 109),Z3555,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1429 84),Z5132,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2053,Z5764,Z2053,Z2053⟩,(R u119 Z2868 119)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u44 Z3064 44),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z816 76),Z3848,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1565,Z5352,Z1565,Z1565⟩,(R u109 Z2320 109)⟩,⟨⟨Z333,Z3250,Z333,Z333⟩,⟨Z1121,Z4494,Z1121,Z1121⟩,⟨(R u34 Z1724 34),Z5486,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u113 Z2509 113)⟩,⟨⟨(R Z480 u12 12),Z3326,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1323,Z4846,Z1323,Z1323⟩,⟨(R Z1975 u98 98),Z5682,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2768⟩,⟨⟨Z699,Z3609,Z699,Z699⟩,⟨Z1480,Z5185,Z1480,Z1480⟩,⟨Z2069,Z5787,Z2069,Z2069⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u45 Z3121 45),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z968 84),Z3884,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1581,Z5377,Z1581,Z1581⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z353,Z3274,Z353,Z353⟩,⟨(R Z1176 u85 85),Z4568,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,(R u113 Z2549 113)⟩,⟨⟨Z531,Z3395,Z531,Z531⟩,⟨Z1353,Z4872,Z1353,Z1353⟩,⟨Z2012,Z5717,Z2012,Z2012⟩,(R u119 Z2815 119)⟩,⟨⟨Z723,Z3647,Z723,Z723⟩,⟨Z1509,Z5220,Z1509,Z1509⟩,⟨(R u109 Z2121 109),Z5832,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u106 Z2975 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3021,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,Z3738,Z774,Z774⟩,⟨Z1535,Z5282,Z1535,Z1535⟩,⟨Z2233,Z5875,Z2233,Z2233⟩⟩,⟨⟨Z287,Z3193,Z287,Z287⟩,⟨(R u84 Z1016 84),Z4266,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1603,Z5443,Z1603,Z1603⟩,(R u109 Z2424 109)⟩,⟨⟨Z393,Z3296,Z393,Z393⟩,⟨(R Z1256 u17 17),Z4769,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5611,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u76 Z596 76),Z3472,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1385,Z5073,Z1385,Z1385⟩,⟨Z2041,Z5750,Z2041,Z2041⟩,(R u119 Z2838 119)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z803 u12 12),Z3816,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1552,Z5310,Z1552,Z1552⟩,(R u44 (R Z2267 u12 12) 44)⟩,⟨⟨Z309,Z3210,Z309,Z309⟩,⟨Z1076,Z4384,Z1076,Z1076⟩,⟨Z1645,Z5465,Z1645,Z1645⟩,(R Z2486 u108 108)⟩,⟨⟨(R u65 Z434 65),Z3314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1295,Z4811,Z1295,Z1295⟩,⟨Z1940,Z5654,Z1940,Z1940⟩,Z2734⟩,⟨⟨(R u109 Z663 109),Z3561,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5148,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2057,Z5774,Z2057,Z2057⟩,(R u119 Z2872 119)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3080,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u76 Z821 76),Z3853,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1569,Z5363,Z1569,Z1569⟩,(R u109 Z2324 109)⟩,⟨⟨Z340,(R u119 Z3257 119),Z340,Z340⟩,⟨(R Z1125 u85 85),Z4514,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5501,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u113 Z2513 113)⟩,⟨⟨(R Z484 u42 42),Z3372,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1330,Z4854,Z1330,Z1330⟩,⟨Z1982,Z5698,Z1982,Z1982⟩,Z2774⟩,⟨⟨Z708,Z3614,Z708,Z708⟩,⟨(R Z1495 u85 85),Z5197,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2075,Z5806,Z2075,Z2075⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z261,(R u109 Z3143 109),Z261,Z261⟩,⟨(R u20 Z995 20),Z3990,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1587,Z5382,Z1587,Z1587⟩,(R u109 Z2364 109)⟩,⟨⟨Z361,Z3278,Z361,Z361⟩,⟨(R u84 Z1213 84),Z4584,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1809,Z5549,Z1809,Z1809⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z535 u12 12),Z3417,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1357,Z4879,Z1357,Z1357⟩,⟨(R u119 Z2020 119),Z5723,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u119 Z2819 119)⟩,⟨⟨Z732,Z3682,Z732,Z732⟩,⟨Z1517,Z5242,Z1517,Z1517⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5837,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,(R u106 Z2984 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529628 ok529628)
