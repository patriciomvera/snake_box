import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s529665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904033) (lf 57349) (lf 57349)) (node (lf 123705863954577) (lf 837769590141796376) (lf 123705863954577) (lf 123705863954577)) (node (lf 12101460473106039078920) (lf 8265069188806141919290) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16242262244)) (node (node (lf 81000834017453136196747268) (lf 3326269) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819226791) (lf 8855211861385427648542) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434573) (lf 9150593979034708475980) (lf 62127843434573) (lf 62127843434573)) (lf 17114685647)) (node (node (lf 114909770817677) (lf 3309943) (lf 114909770817677) (lf 114909770817677)) (node (lf 1116998273120780468) (lf 7084387488397454164012) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14967054551) (lf 69827109511255)) (node (node (lf 10671595675) (lf 7600923328666862616592) (lf 10671595675) (lf 10671595675)) (node (lf 96111964126363120197550110) (lf 1135002771931168814) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101304989) (lf 141304224768189))) (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1080976068271767576) (lf 12282355879) (lf 12282355879)) (node (lf 5302231115) (lf 8265069192104676802624) (lf 5302231115) (lf 5302231115)) (lf 7584161865)) (node (node (lf 7527046286980976582794) (lf 3359055) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550856885) (lf 8855256897381701435422) (lf 12550856885) (lf 12550856885)) (node (lf 62127843385361) (lf 9298239990318203011150) (lf 62127843385361) (lf 62127843385361)) (lf 111225898279994892218925104)) (node (node (lf 3556974611) (lf 109955995164696) (lf 3556974611) (lf 3556974611)) (node (lf 68723570810909) (lf 8855355984270085161004) (lf 68723570810909) (lf 68723570810909)) (lf 48934106505241) (lf 140204310192311)) (node (node (lf 121508719763613) (lf 9371864802941729341456) (lf 121508719763613) (lf 121508719763613)) (node (lf 9371810785588751483038) (lf 9371810779537410097204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17114587351) (lf 9445872513899808129212))) (node (node (node (lf 11208351879) (lf 3244303) (lf 11208351879) (lf 11208351879)) (node (lf 1908913) (lf 1117015860944044056) (lf 1908913) (lf 1908913)) (node (lf 130306155323589) (lf 9150666030031676768320) (lf 130306155323589) (lf 130306155323589)) (lf 68727060930667)) (node (node (lf 87420906365067) (lf 3318163) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852171301) (lf 7896125284738862252062) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573265) (lf 9298239994716249522262) (lf 123709085573265) (lf 123709085573265)) (lf 16443662547)) (node (node (lf 10182981059645284696068) (lf 1008885487810838544) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 106115557138605) (lf 7527109347266800336942) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930391) (lf 136905775554777)) (node (node (lf 105014166282391) (lf 9150666003643397701648) (lf 105014166282391) (lf 105014166282391)) (node (lf 9445602264933595545776) (lf 8265042165009354391606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123710025179297) (lf 17114587327))) (node (node (node (lf 122891) (lf 3522847) (lf 122891) (lf 122891)) (node (lf 130304812916909) (lf 9297942725255005323292) (lf 130304812916909) (lf 130304812916909)) (node (lf 1504253957957607498) (lf 8855446071655795523656) (lf 1504253957957607498) (lf 1504253957957607498)) (lf 132507057627309)) (node (node (lf 7600842271574581174406) (lf 3342701) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12819292327) (lf 9150593953745941037086) (lf 12819292327) (lf 12819292327)) (node (lf 5839167571) (lf 1998964) (lf 5839167571) (lf 5839167571)) (lf 112434528969722038816768052)) (node (node (lf 84023517546408279781031942) (lf 6862963493724590800912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244527) (lf 7527172397661583638574) (lf 35738356244527) (lf 35738356244527)) (lf 2056415) (lf 9445854496202495295672)) (node (node (lf 18144022470681) (lf 864777994168942616) (lf 18144022470681) (lf 18144022470681)) (node (lf 112163609419908) (lf 8855446061760190873654) (lf 112163609419908) (lf 112163609419908)) (lf 9445746397715736690848) (lf 70926889525345)))) (node (node (node (node (lf 155655) (lf 141304224686305) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 1080966172666970136) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012101) (lf 9298167921729048674362) (lf 15638012101) (lf 15638012101)) (lf 7852564549)) (node (node (lf 112709673787531) (lf 3277119) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703057) (lf 7084333437505344225310) (lf 7583703057) (lf 7583703057)) (node (lf 44535523123217) (lf 9372026965513663807564) (lf 44535523123217) (lf 44535523123217)) (lf 139654084772046)) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105016045559963) (lf 7527136367765052981292) (lf 105016045559963) (lf 105016045559963)) (lf 14564384919) (lf 69826975031351)) (node (node (lf 12550660251) (lf 9150449830861283524624) (lf 12550660251) (lf 12550660251)) (node (lf 96114251522628260181950494) (lf 9150593962542034059310) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 6510338135) (lf 141304224719085))) (node (node (node (lf 9463472261) (lf 3293443) (lf 9463472261) (lf 9463472261)) (node (lf 860209) (lf 1008919572671741976) (lf 860209) (lf 860209)) (node (lf 1053955576194228362) (lf 963875879145603136) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 15638241481)) (node (node (lf 43431850270727) (lf 3211601) (lf 43431850270727) (lf 43431850270727)) (node (lf 12550856851) (lf 8265006123018195828766) (lf 12550856851) (lf 12550856851)) (node (lf 101553901283135817486237712) (lf 1117010363385823316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16175177905)) (node (node (lf 3557007385) (lf 783720897659125804) (lf 3557007385) (lf 3557007385)) (node (lf 95509714830349899919622172) (lf 1116987273641623596) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48933972287513) (lf 1144050661371592886)) (node (node (lf 990895282651873420) (lf 8855364976076177129488) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356260897) (lf 1080962874132299828) (lf 35738356260897) (lf 35738356260897)) (lf 17114587295) (lf 70927023792191))) (node (node (node (lf 1677860873) (lf 3178773) (lf 1677860873) (lf 1677860873)) (node (lf 8560118009300832780424) (lf 1144052852273938456) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 130306155323533) (lf 9372062987713613070400) (lf 130306155323533) (lf 130306155323533)) (lf 110016824881924623630630988)) (node (node (lf 96217938927759) (lf 3162467) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443220149) (lf 9371864810638310735902) (lf 16443220149) (lf 16443220149)) (node (lf 114912724066449) (lf 9372063005305799114848) (lf 114912724066449) (lf 114912724066449)) (lf 2056435)) (node (node (lf 30238650343447) (lf 5829873768000938803216) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996946589) (lf 9150422825756193669166) (lf 103915996946589) (lf 103915996946589)) (lf 136354476007638) (lf 136905775456473)) (node (node (lf 122608365609119) (lf 9372062961325334003728) (lf 122608365609119) (lf 122608365609119)) (node (lf 565315) (lf 8265060179407863906358) (lf 565315) (lf 565315)) (lf 141302345474265) (lf 70927023841393))) (node (node (node (lf 10403045515) (lf 3326241) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 8855301932278463594524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 9298239987019668127816) (lf 1712335) (lf 1712335)) (lf 9298240007368016167116)) (node (node (lf 44531361898509) (lf 3482023) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 9372062969021915398174) (lf 16577388711) (lf 16577388711)) (lf 133055269986450) (lf 136905641320629)) (node (node (lf 118208171532423) (lf 9371720687753653223440) (lf 118208171532423) (lf 118208171532423)) (node (lf 35738356211743) (lf 9298059828740921819182) (lf 35738356211743) (lf 35738356211743)) (lf 1728667) (lf 16980599019)) (node (node (lf 18143888220177) (lf 1080950779503951896) (lf 18143888220177) (lf 18143888220177)) (node (lf 14430101705) (lf 9298239977124063477814) (lf 14430101705) (lf 14430101705)) (lf 942181) (lf 70926621089857)))) (node (node (node (node (lf 9518817189505810874372) (lf 9482770506747171700928) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1008911880453079196) (lf 1080969471201902616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564270217) (lf 8265042170506912530496) (lf 14564270217) (lf 14564270217)) (lf 16443613413)) (node (node (lf 95118293082253) (lf 3178821) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 783713202218582046) (lf 16174686383) (lf 16174686383)) (node (lf 53331750395977) (lf 1080977167783460942) (lf 53331750395977) (lf 53331750395977)) (lf 139654084542638)) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 12819325083) (lf 8265006130714777223212) (lf 12819325083) (lf 12819325083)) (lf 16577716439) (lf 113038991888536552793096246)) (node (node (lf 4093911069) (lf 8265042144118633463824) (lf 4093911069) (lf 4093911069)) (node (lf 105015911309487) (lf 9298239972726016966702) (lf 105015911309487) (lf 105015911309487)) (lf 8523604047) (lf 141304224522429))) (node (node (node (lf 13221798021) (lf 3178765) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 136347495596056) (lf 1368201) (lf 1368201)) (node (lf 59928820162573) (lf 1144019866924777536) (lf 59928820162573) (lf 59928820162573)) (lf 1117024664621449416)) (node (node (lf 43432789794827) (lf 3359063) (lf 43432789794827) (lf 43432789794827)) (node (lf 102266796671122) (lf 9371810767442782191646) (lf 102266796671122) (lf 102266796671122)) (node (lf 114912858317001) (lf 1144037459110920276) (lf 114912858317001) (lf 114912858317001)) (lf 16174948529)) (node (node (lf 5704687641) (lf 1080977167783411779) (lf 5704687641) (lf 5704687641)) (node (lf 106115557187757) (lf 9298239971626505338924) (lf 106115557187757) (lf 106115557187757)) (lf 66526426767385) (lf 66528440393817)) (node (node (lf 34636831121431) (lf 1008885487811330064) (lf 34636831121431) (lf 34636831121431)) (node (lf 141300197744829) (lf 9371954894725486215220) (lf 141300197744829) (lf 141300197744829)) (lf 70925010280481) (lf 141304358985919))) (node (node (node (lf 13490004103) (lf 3293461) (lf 13490004103) (lf 13490004103)) (node (lf 1342130966965354506) (lf 9371657643955939688476) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 130306960629901) (lf 8855355999663247949896) (lf 130306960629901) (lf 130306960629901)) (lf 110016824868412175078228012)) (node (node (lf 113810124955787) (lf 3309923) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098981675520925860) (lf 9150512888952648220702) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123709085524113) (lf 1228822) (lf 123709085524113) (lf 123709085524113)) (lf 68727597867093)) (node (node (lf 47832446984211) (lf 7084261372214724771856) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084401006900703232156) (lf 7527136368864564609070) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 778333) (lf 136905641107641)) (node (node (lf 122608365592719) (lf 927827290380009496) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926090784102505085681668) (lf 8265069186607118663734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 141302345441489) (lf 70927023808609))) (node (node (node (lf 24740957921293) (lf 3244331) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693858444) (lf 8855364982673246896156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695947) (lf 9150512914241415659596) (lf 1695947) (lf 1695947)) (lf 9298226494919463764140)) (node (node (lf 88520417992845) (lf 3277173) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651826838) (lf 7600842279266732589100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852433477) (lf 136905641205941)) (node (node (lf 963870386419851410) (lf 8855220860888101011472) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638576148511) (lf 9150503890549486485550) (lf 34638576148511) (lf 34638576148511)) (lf 9224371956932425629850) (lf 16846250171)) (node (node (lf 87046200935750735069642768) (lf 94563637493784) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14362984648) (lf 7379562422871689527354) (lf 14362984648) (lf 14362984648)) (lf 843843) (lf 116061638510497148659695680)))) (node (node (node (node (lf 1138823) (lf 9482761497348356702400) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 1117002666804314136) (lf 11611185285) (lf 11611185285)) (node (lf 128107668906181) (lf 8265060184905422045248) (lf 128107668906181) (lf 128107668906181)) (lf 15369543845)) (node (node (lf 112711552966797) (lf 3293509) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460881) (lf 9371729702649489375262) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 8855446074954330406990) (lf 53331750395921) (lf 53331750395921)) (lf 62129722499121)) (node (node (lf 14161207443) (lf 3211649) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 9371810775139363586092) (lf 33539064504349) (lf 33539064504349)) (lf 1777753) (lf 140204444672215)) (node (node (lf 103914654638235) (lf 918813494458548240) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200551833759) (lf 819754093865517108) (lf 140200551833759) (lf 140200551833759)) (lf 15101321423) (lf 139104127525053))) (node (node (node (lf 2617434119) (lf 3293453) (lf 2617434119) (lf 2617434119)) (node (lf 1351817) (lf 1080981565829988376) (lf 1351817) (lf 1351817)) (node (lf 130305886871749) (lf 8855446067257749012544) (lf 130305886871749) (lf 130305886871749)) (lf 15906726091)) (node (node (lf 81605370723237347941498886) (lf 3227993) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 133053390700690) (lf 8855337962174994251806) (lf 133053390700690) (lf 133053390700690)) (node (lf 123709085573321) (lf 1135043453861691476) (lf 123709085573321) (lf 123709085573321)) (lf 1990771)) (node (node (lf 5704687621) (lf 711647907975200784) (lf 5704687621) (lf 5704687621)) (node (lf 139100906021045) (lf 8855256906177794457646) (lf 139100906021045) (lf 139100906021045)) (lf 103972048106303450790821912) (lf 113643491687329514818043960)) (node (node (lf 86441664234464075638292494) (lf 8855446040869469945872) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 141300197728433) (lf 7896071254737473241142) (lf 141300197728433) (lf 141300197728433)) (lf 106390194929471084095471648) (lf 17114816759))) (node (node (node (lf 900799099506311300) (lf 3227927) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315365933) (lf 8264916049926136627228) (lf 7315365933) (lf 7315365933)) (node (lf 8707854109071898132620) (lf 8265069196502723313736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057823949)) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639127) (lf 8265105202209998159902) (lf 12416639127) (lf 12416639127)) (node (lf 8855378520966094717072) (lf 1605700) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727329169461)) (node (node (lf 84023517438318590189256710) (lf 8855148803294062952464) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9298010295745849426076) (lf 8855301942174068244526) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1810635) (lf 9445854497302812360888)) (node (node (lf 8191210140627843104910) (lf 1080949679992307736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840344261) (lf 1080963973643927606) (lf 125907840344261) (lf 125907840344261)) (lf 9445746397716005191888) (lf 70927023611969))) (node (node (node (lf 80999653353768227677749252) (lf 3178813) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 9372062967922403770396) (lf 4228259887) (lf 4228259887)) (node (lf 1695887) (lf 1117004865827668044) (lf 1695887) (lf 1695887)) (lf 16175161519)) (node (node (lf 114909770817679) (lf 3211639) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711622839) (lf 7084360466799689891884) (lf 16711622839) (lf 16711622839)) (lf 103367511432038939215151126) (lf 1135041812513980596)) (node (node (lf 5972893719) (lf 7896026197850478526480) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 9371873826633658515502) (lf 69823216705567) (lf 69823216705567)) (lf 6510321693) (lf 70926889558077)) (node (node (lf 88521357631633) (lf 1008901980485435416) (lf 88521357631633) (lf 88521357631633)) (node (lf 14362984582) (lf 9298023806540972556346) (lf 14362984582) (lf 14362984582)) (lf 13060808272824844976194) (lf 141304359002337))))) (node (node (node (node (node (lf 90117) (lf 141304224751857) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 100061195714584) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098593320968) (lf 1080966172667183162) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1876069)) (node (node (lf 81000834017453136398098436) (lf 3162431) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745419407) (lf 9150359766565317345310) (lf 11745419407) (lf 11745419407)) (node (lf 44535523155985) (lf 9371954907919625748556) (lf 44535523155985) (lf 44535523155985)) (lf 17114685615)) (node (node (lf 114910844559501) (lf 3342711) (lf 114910844559501) (lf 114910844559501)) (node (lf 1531963) (lf 8855274919476792344620) (lf 1531963) (lf 1531963)) (lf 135804653084887) (lf 69827109511223)) (node (node (lf 12550643867) (lf 7896071233846752313360) (lf 12550643867) (lf 12550643867)) (node (lf 96114251527134608856891438) (lf 8265105211006091182126) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16980353229) (lf 139105067245805))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 11745419399) (lf 1117004865827602456) (lf 11745419399) (lf 11745419399)) (node (lf 13893214411) (lf 8855365002464456196160) (lf 13893214411) (lf 13893214411)) (lf 8121032777)) (node (node (lf 7527046286980775231620) (lf 3490127) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405011) (lf 8855274911780210950174) (lf 12282405011) (lf 12282405011)) (node (lf 62128917192721) (lf 9372062995410194464846) (lf 62128917192721) (lf 62128917192721)) (lf 16175177961)) (node (node (lf 3557007379) (lf 123151745310744) (lf 3557007379) (lf 3557007379)) (node (lf 95507501207548606221221916) (lf 9371864818334892130348) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 53332287332425) (lf 1144050661371822294)) (node (node (lf 121508719730829) (lf 927820693713305616) (lf 121508719730829) (lf 121508719730829)) (node (lf 9371810785588483047582) (lf 9150503893848021368884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 14967038111) (lf 9335178535360133824700))) (node (node (node (lf 1171591) (lf 3260687) (lf 1171591) (lf 1171591)) (node (lf 1515657) (lf 1144037459110920216) (lf 1515657) (lf 1515657)) (node (lf 114912724033677) (lf 9298239982621621616704) (lf 114912724033677) (lf 114912724033677)) (lf 68727060930661)) (node (node (lf 87420906365063) (lf 3440993) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685090997) (lf 8265060166213724373022) (lf 12685090997) (lf 12685090997)) (node (lf 132505178595473) (lf 9372026971011221946454) (lf 132505178595473) (lf 132505178595473)) (lf 2007283)) (node (node (lf 10182981059645553131524) (lf 1080943082922508304) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 139101174472885) (lf 7600896323561772761134) (lf 139101174472885) (lf 139101174472885)) (lf 136903762043081) (lf 136905775554745)) (node (node (lf 122606352326807) (lf 9298239956233342550032) (lf 122606352326807) (lf 122606352326807)) (node (lf 9445602264933595545760) (lf 7600977392753112088630) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141302345490641) (lf 9445881521099733975230))) (node (node (node (lf 9597722763) (lf 3178785) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 9371729701549977747484) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322848423588720623630) (lf 9150593976835685220424) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 139104127590605)) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292311) (lf 9150666011339979096094) (lf 12819292311) (lf 12819292311)) (node (lf 16309215443) (lf 2015350) (lf 16309215443) (lf 16309215443)) (lf 112434676543674628493180980)) (node (node (lf 100615985488019) (lf 7084324422609508073488) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244511) (lf 900815588623450158) (lf 35738356244511) (lf 35738356244511)) (lf 1826971) (lf 8523849851)) (node (node (lf 18144022437905) (lf 86867055984664) (lf 18144022437905) (lf 18144022437905)) (node (lf 1026932878649892996) (lf 9150593966940080570422) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9445746396616225063072) (lf 70926889525313)))) (node (node (node (node (lf 548871) (lf 141303956250849) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 105558753935384) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495625) (lf 9298239979323086733370) (lf 13490495625) (lf 13490495625)) (lf 15906709733)) (node (node (lf 95118293049483) (lf 3326271) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702701) (lf 7379481342685233922078) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 9372062994310682837068) (lf 62128917192783) (lf 62128917192783)) (lf 139654084772014)) (node (node (lf 7674638256168252850316) (lf 3506553) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528627387) (lf 7600923344060025405484) (lf 138001528627387) (lf 138001528627387)) (lf 135804250415255) (lf 113039213253971786519593046)) (node (node (lf 6862900449933387776138) (lf 9298023783451228373008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117051) (lf 9298167915131978907694) (lf 140200686117051) (lf 140200686117051)) (lf 6510338127) (lf 141304224719069))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826477860477239304) (lf 117653516222488) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 1679437) (lf 1080969471202066496) (lf 1679437) (lf 1679437)) (lf 16712081641)) (node (node (lf 25840603766799) (lf 3244369) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308986039) (lf 8855301933377975222302) (lf 16308986039) (lf 16308986039)) (node (lf 101553901350691461298487312) (lf 1144031961552699476) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248952553)) (node (node (lf 5704491033) (lf 864785690951942188) (lf 5704491033) (lf 5704491033)) (node (lf 95509714816837451367415836) (lf 8855446056262632734764) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526426865689) (lf 1144050111280234678)) (node (node (lf 990895282853224588) (lf 9150512881256066826256) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 70922862583869) (lf 1116991671688134708) (lf 70922862583869) (lf 70922862583869)) (lf 1843297) (lf 14093889002893577273406))) (node (node (node (lf 4899086345) (lf 3195157) (lf 4899086345) (lf 4899086345)) (node (lf 1342104577880981514) (lf 6420178592157042720796) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 130306960629957) (lf 9372081002112122585152) (lf 130306960629957) (lf 130306960629957)) (lf 110016824881924623630630956)) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 927828390294700062) (lf 16443154597) (lf 16443154597)) (node (lf 132506252353741) (lf 9372063014101892137072) (lf 132506252353741) (lf 132506252353741)) (lf 1990867)) (node (node (lf 47830836387863) (lf 7526974222785304559632) (lf 47830836387863) (lf 47830836387863)) (node (lf 139100905971885) (lf 9297996778346138517550) (lf 139100905971885) (lf 139100905971885)) (lf 136354006221000) (lf 136905775325369)) (node (node (lf 87421577519247) (lf 774704900767711256) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 8855355989767643299894) (lf 1613893) (lf 1613893)) (lf 123709890961569) (lf 70927023841377))) (node (node (node (lf 13624270987) (lf 3522857) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 9150449837458353291292) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448463) (lf 9372026963314640552008) (lf 14027448463) (lf 14027448463)) (lf 9298240007368016167084)) (node (node (lf 44532435656719) (lf 3178869) (lf 44532435656719) (lf 44532435656719)) (node (lf 16577388695) (lf 6862972516317008347180) (lf 16577388695) (lf 16577388695)) (lf 64327403610181) (lf 139104664576181)) (node (node (lf 118209782210711) (lf 6862972500923845558288) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356146207) (lf 9371846805035894243374) (lf 35738356146207) (lf 35738356146207)) (lf 2056395) (lf 16980598971)) (node (node (lf 53328528777241) (lf 1134993975837704216) (lf 53328528777241) (lf 53328528777241)) (node (lf 13893181575) (lf 9372026953419035902006) (lf 13893181575) (lf 13893181575)) (lf 827459) (lf 70926620958785)))) (node (node (node (node (lf 1106053) (lf 9482770506747171569856) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773776) (lf 1135012667535654936) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119311039013061) (lf 8855337980866691924032) (lf 119311039013061) (lf 119311039013061)) (lf 15906676933)) (node (node (lf 112710479126669) (lf 3195205) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 8264925058224903012382) (lf 12953460909) (lf 12953460909)) (node (lf 62127843418185) (lf 1117005965339295822) (lf 62127843418185) (lf 62127843418185)) (lf 139653681889454)) (node (node (lf 188435) (lf 3383707) (lf 188435) (lf 188435)) (node (lf 16845889723) (lf 8855301941074556616748) (lf 16845889723) (lf 16845889723)) (lf 14967038103) (lf 113039213253971785714155574)) (node (node (lf 33537319477261) (lf 8855337954478412857360) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911309471) (lf 9372026949020989390894) (lf 105015911309471) (lf 105015911309471)) (lf 6375989279) (lf 139104664527069))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 138546787287064) (lf 1908903) (lf 1908903)) (node (lf 59928551661581) (lf 8265105220901695832128) (lf 59928551661581) (lf 59928551661581)) (lf 1925227)) (node (node (lf 43433863667727) (lf 3490135) (lf 43433863667727) (lf 43433863667727)) (node (lf 133053390700724) (lf 7527172388865490616350) (lf 133053390700724) (lf 133053390700724)) (node (lf 123709085573325) (lf 1117024657037197396) (lf 123709085573325) (lf 123709085573325)) (lf 141303419347153)) (node (node (lf 3557007365) (lf 136347495596099) (lf 3557007365) (lf 3557007365)) (node (lf 139101174472891) (lf 7084360467899201519662) (lf 139101174472891) (lf 139101174472891)) (lf 103972048137830297584173128) (lf 70926621139033)) (node (node (lf 34636831121423) (lf 1116971880478834704) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197744801) (lf 9372026952319524274228) (lf 141300197744801) (lf 141300197744801)) (lf 70925010214945) (lf 17249067255))) (node (node (node (lf 9731907717) (lf 3326229) (lf 9731907717) (lf 9731907717)) (node (lf 1342130966965370890) (lf 6420241642551826022428) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016824881924623227781164)) (node (node (lf 96217938911367) (lf 3424615) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 9298086841542593069086) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1310752) (lf 132505178546321) (lf 132505178546321)) (lf 68727597867061)) (node (node (lf 30238650327047) (lf 7526983229984559317008) (lf 30238650327047) (lf 30238650327047)) (node (lf 9298023808194401697964) (lf 7600923345159537033262) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 761931) (lf 141303956185305)) (node (node (lf 7010483411371519295630) (lf 85767544340504) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926681079912863791333380) (lf 9371873831031705026614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709622460577) (lf 70927023808577))) (node (node (node (lf 42333143965709) (lf 3260715) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877965025420) (lf 1116978477548601372) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13893197967) (lf 9298086866831360507980) (lf 13893197967) (lf 13893197967)) (lf 9298240007367613317292)) (node (node (lf 97316511015053) (lf 3309941) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 8264925065921484406828) (lf 8120639513) (lf 8120639513)) (lf 102762974726248130400632900) (lf 1135043461982863588)) (node (node (lf 963870385950048390) (lf 9150368766067990708240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705591) (lf 8265069182209072152622) (lf 69823216705591) (lf 69823216705591)) (lf 6510321749) (lf 9372081034555501134010)) (node (node (lf 87046201075363972919820312) (lf 963864884028997656) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 117661570236550) (lf 7527136375461634375738) (lf 117661570236550) (lf 117661570236550)) (lf 942187) (lf 116061638510497148659564608)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 112155823800344) (lf 12148056197) (lf 12148056197)) (node (lf 128107668971721) (lf 8855355995265201438784) (lf 128107668971721) (lf 128107668971721)) (lf 9003074085041038983332)) (node (node (lf 6346382602072256233604) (lf 3342661) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174817457) (lf 7600878300367170224158) (lf 16174817457) (lf 16174817457)) (node (lf 62127843418129) (lf 9150593980134220103758) (lf 62127843418129) (lf 62127843418129)) (lf 13577380161132188991568)) (node (node (lf 1269907) (lf 3244417) (lf 1269907) (lf 1269907)) (node (lf 68723839311925) (lf 7600977387255553949740) (lf 68723839311925) (lf 68723839311925)) (lf 53332287348821) (lf 140204444672183)) (node (node (lf 103914386186381) (lf 8265060158517142978576) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084410014100092207262) (lf 837768492375031860) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17114603743) (lf 9445872513900345131228))) (node (node (node (lf 9597689991) (lf 3326221) (lf 9597689991) (lf 9597689991)) (node (lf 1908901) (lf 1117010363385823256) (lf 1908901) (lf 1908901)) (node (lf 112713566560397) (lf 9150593972437638709312) (lf 112713566560397) (lf 112713566560397)) (lf 2056427)) (node (node (lf 81605370723245044590043146) (lf 3277145) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1482805) (lf 9298059819944828796958) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1144050653250650196) (lf 132505178595529) (lf 132505178595529)) (lf 7986913395)) (node (node (lf 10182836931263069306884) (lf 918813493921251344) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 103916399599773) (lf 9297978763947629002798) (lf 103916399599773) (lf 103916399599773)) (lf 103972048137830297584074776) (lf 113643749955257345633878072)) (node (node (lf 88521357615255) (lf 9150593946049359642640) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728417) (lf 8265006136212335362102) (lf 141300197728417) (lf 141300197728417)) (lf 106390194929471083827036192) (lf 17114816703))) (node (node (node (lf 1138699) (lf 3277079) (lf 1138699) (lf 1138699)) (node (lf 7315234829) (lf 9297933718055750565916) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 8855365006862502707272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057823917)) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577405111) (lf 8855401012569777553438) (lf 16577405111) (lf 16577405111)) (node (lf 8855446076609906966672) (lf 1704016) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 112434676557187077582389332)) (node (node (lf 84023517546408279848181778) (lf 9150296708473952649232) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9298023808193998979228) (lf 9150449847353957941294) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056413) (lf 9445854497302812229816)) (node (node (lf 8191210140627843072142) (lf 1134992876326060056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 8265105215404137693238) (lf 112713432342661) (lf 112713432342661)) (lf 8302034753247350751392) (lf 70926889590897))) (node (node (node (lf 81000833945388945089052676) (lf 3195197) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243471) (lf 9372080982320913285148) (lf 4228243471) (lf 4228243471)) (node (lf 1712209) (lf 8265105227498765598796) (lf 1712209) (lf 1712209)) (lf 17114734799)) (node (node (lf 114910844559503) (lf 3228023) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953526453) (lf 9371756731943835041836) (lf 12953526453) (lf 12953526453)) (lf 14564384979) (lf 1135043461982748852)) (node (node (lf 48930482233367) (lf 7084387473004291375120) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216672815) (lf 963865983540953134) (lf 69823216672815) (lf 69823216672815)) (lf 8389369941) (lf 70926889492541)) (node (node (lf 106113677910173) (lf 1080959575597105176) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646665) (lf 8265042167208377647162) (lf 1646665) (lf 1646665)) (lf 1925349) (lf 141304358969585))))) (node (node (node (node (node (lf 155653) (lf 141304224751841) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 963870381587218456) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027399365) (lf 9371909862027747311674) (lf 14027399365) (lf 14027399365)) (lf 7852630117)) (node (node (lf 86321394720907) (lf 3211583) (lf 86321394720907) (lf 86321394720907)) (node (lf 12819226767) (lf 9297933719155262193694) (lf 12819226767) (lf 12819226767)) (node (lf 53331750412361) (lf 9150666036628746534988) (lf 53331750412361) (lf 53331750412361)) (lf 15772278959)) (node (node (lf 114910844690577) (lf 3375481) (lf 114910844690577) (lf 114910844690577)) (node (lf 4228358203) (lf 9297996777246626889772) (lf 4228358203) (lf 4228358203)) (lf 122610110881943) (lf 66528440279127)) (node (node (lf 10671579283) (lf 8265006115321614434320) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608856825886) (lf 8855401021365870575662) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 14832738461) (lf 139105067245757))) (node (node (node (lf 4630618117) (lf 3260675) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 113255335444504) (lf 12282290311) (lf 12282290311)) (node (lf 13758980235) (lf 9150512907644345892928) (lf 13758980235) (lf 13758980235)) (lf 16175145189)) (node (node (lf 7527046286980976582788) (lf 3539279) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308953269) (lf 7600923336363444011038) (lf 16308953269) (lf 16308953269)) (node (lf 101553901350691461298487368) (lf 1008923970718318676) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 17248952557)) (node (node (lf 5704491027) (lf 136347495456792) (lf 5704491027) (lf 5704491027)) (node (lf 95509714830349899919687724) (lf 9298086849239174463532) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 66526963769429) (lf 1144050661371822262)) (node (node (lf 846764701413228684) (lf 7896134284241535614992) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9371806279240076607646) (lf 7896134304032744914996) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114587343) (lf 9445872510601273245884))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 1908921) (lf 1135039055815114776) (lf 1908921) (lf 1908921)) (node (lf 130306960662733) (lf 9372026958916594040896) (lf 130306960662733) (lf 130306960662733)) (lf 68727060930637)) (node (node (lf 96216999387271) (lf 3473761) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443187381) (lf 8855355976573503766558) (lf 16443187381) (lf 16443187381)) (node (lf 123709085556937) (lf 9150666047623862812768) (lf 123709085556937) (lf 123709085556937)) (lf 16846348531)) (node (node (lf 10182981059645553180676) (lf 1116971880478343184) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 139101174472877) (lf 8264979110216524578862) (lf 139101174472877) (lf 139101174472877)) (lf 136904298930377) (lf 141303956299993)) (node (node (lf 105014166282383) (lf 9372026932528314974224) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933595480224) (lf 918834385179476022) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 123710025113761) (lf 2105473))) (node (node (node (lf 10403029131) (lf 3244321) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 819740899725983772) (lf 103915460010125) (lf 103915460010125)) (node (lf 1504253957890457614) (lf 9298167929425630068808) (lf 1504253957890457614) (lf 1504253957890457614)) (lf 130307497500845)) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 9298239963929923944478) (lf 16577454263) (lf 16577454263)) (node (lf 14430134419) (lf 2097280) (lf 14430134419) (lf 14430134419)) (lf 112434676557187076642734132)) (node (node (lf 118208171532435) (lf 7527046280379342618640) (lf 118208171532435) (lf 118208171532435)) (node (lf 69823350956091) (lf 8265042160611307880494) (lf 69823350956091) (lf 69823350956091)) (lf 1728715) (lf 8523833403)) (node (node (lf 53328528793625) (lf 963857187447488536) (lf 53328528793625) (lf 53328528793625)) (node (lf 125357748953220) (lf 9371954895824997842998) (lf 125357748953220) (lf 125357748953220)) (lf 843877) (lf 70926889394241)))) (node (node (node (node (lf 155659) (lf 141303956250817) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 963875879145439256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564335817) (lf 9372026955618059157562) (lf 14564335817) (lf 14564335817)) (lf 16443580645)) (node (node (lf 112710479093899) (lf 3350935) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953460911) (lf 7527055295275178770462) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412305) (lf 963883575726997582) (lf 53331750412305) (lf 53331750412305)) (lf 131957100495022)) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107355) (lf 864785692092792876) (lf 12685107355) (lf 12685107355)) (lf 16577650899) (lf 113039213253971786519593014)) (node (node (lf 1286173) (lf 9371810759746200797200) (lf 1286173) (lf 1286173)) (node (lf 140200686117047) (lf 9371954891426951331886) (lf 140200686117047) (lf 140200686117047)) (lf 8523620447) (lf 141304224719037))) (node (node (node (lf 11074117765) (lf 3326211) (lf 11074117765) (lf 11074117765)) (node (lf 1450151) (lf 123151745450008) (lf 1450151) (lf 1450151)) (node (lf 59928820162629) (lf 1116998268757901376) (lf 59928820162629) (lf 59928820162629)) (lf 16175145161)) (node (node (lf 43432789811215) (lf 3260753) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953235) (lf 9150449838557864919070) (lf 16308953235) (lf 16308953235)) (node (lf 101553901350691461298454544) (lf 1080987063388209236) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952529)) (node (node (lf 3556974597) (lf 864786790463569966) (lf 3556974597) (lf 3556974597)) (node (lf 95509714830349899516968988) (lf 9298167914032467279916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 53332287234073) (lf 2039929)) (node (node (lf 1302559) (lf 9298086833846011674640) (lf 1302559) (lf 1302559)) (node (lf 70922862583841) (lf 8855401024664405458996) (lf 70922862583841) (lf 70922862583841)) (lf 70925010280529) (lf 14093889002893308837950))) (node (node (node (lf 4899151881) (lf 3227925) (lf 4899151881) (lf 4899151881)) (node (lf 1342130966965370924) (lf 7084261378811794538524) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 121509793800333) (lf 918844280784126024) (lf 121509793800333) (lf 121509793800333)) (lf 110016382146554406048989228)) (node (node (lf 113811198713999) (lf 3228003) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859493557) (lf 8265069173412979130398) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556881) (lf 1146892) (lf 123709085556881) (lf 123709085556881)) (lf 2007157)) (node (node (lf 47830433718279) (lf 7600761199080276983824) (lf 47830433718279) (lf 47830433718279)) (node (lf 139100905971869) (lf 9371783754641110941742) (lf 139100905971869) (lf 139100905971869)) (lf 1117015867454570696) (lf 141303956283609)) (node (node (lf 105014031999119) (lf 864776894657298456) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (lf 123709890896033) (lf 70927023841345))) (node (node (node (lf 1155085) (lf 3162411) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 9371810766343270563868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966989007) (lf 927853679062138956) (lf 14966989007) (lf 14966989007)) (lf 8855504637150434525356)) (node (node (lf 44532435656717) (lf 3195253) (lf 44532435656717) (lf 44532435656717)) (node (lf 105015642742935) (lf 7084333445201925619756) (lf 105015642742935) (lf 105015642742935)) (lf 5973385285) (lf 139104933028069)) (node (node (lf 819742003734659206) (lf 7084333429808762830864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 8265060175009817395246) (lf 69823350956079) (lf 69823350956079)) (lf 1663131) (lf 17114816755)) (node (node (lf 53328528744465) (lf 864785690750451736) (lf 53328528744465) (lf 53328528744465)) (node (lf 14430052487) (lf 9372062982216054931510) (lf 14430052487) (lf 14430052487)) (lf 876647) (lf 70926084087873)))) (node (node (node (node (lf 1138821) (lf 9482770506746634698944) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 1144019866924613656) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (lf 15906676901)) (node (node (lf 112711552868493) (lf 3227973) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8855220868584682405918) (lf 11879686289) (lf 11879686289)) (node (lf 44535388905489) (lf 8265105228598277226574) (lf 44535388905489) (lf 44535388905489)) (lf 1974385)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261210) (lf 9150449846254446313516) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16577650839) (lf 140204444672243)) (node (node (lf 4093878285) (lf 9371846788543219826704) (lf 4093878285) (lf 4093878285)) (node (lf 105015911243935) (lf 9298276001523035996206) (lf 105015911243935) (lf 105015911243935)) (lf 8523603999) (lf 139104664527037))) (node (node (node (lf 1543577607) (lf 3244301) (lf 1543577607) (lf 1543577607)) (node (lf 1450149) (lf 139646433132568) (lf 1450149) (lf 1450149)) (node (lf 130306155323595) (lf 8855401031261475225664) (lf 130306155323595) (lf 130306155323595)) (lf 893035)) (node (node (lf 81604190059559036492267526) (lf 3178841) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 133053122248850) (lf 900806792530427934) (lf 133053122248850) (lf 133053122248850)) (node (lf 132505178595533) (lf 1135039055815114836) (lf 132505178595533) (lf 132505178595533)) (lf 141303419117745)) (node (node (lf 5704491013) (lf 1144050653250650179) (lf 5704491013) (lf 5704491013)) (node (lf 103916399665325) (lf 9297969756748374245422) (lf 103916399665325) (lf 103916399665325)) (lf 103971162662587912732344344) (lf 70926621122649)) (node (node (lf 34636696838159) (lf 8265105194513416765456) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557171361) (lf 9372062981116543303732) (lf 106115557171361) (lf 106115557171361)) (lf 106390194929471084095537232) (lf 141304358953151))) (node (node (node (lf 13490004101) (lf 3162391) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9298077857433082495048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057873101)) (node (node (lf 113810124955783) (lf 3539303) (lf 113810124955783) (lf 113810124955783)) (node (lf 65425170161687) (lf 1080950779504394270) (lf 65425170161687) (lf 65425170161687)) (node (lf 8855446076609906966728) (lf 1540156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 66528305913909)) (node (node (lf 47832447049751) (lf 7895918111459421437968) (lf 47832447049751) (lf 47832447049751)) (node (lf 9298023808194401697948) (lf 864786791604420654) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1827037) (lf 141303956054201)) (node (node (lf 8191075032088930599054) (lf 963856087935844376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 963870381587464246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141302345441441) (lf 70927023743073))) (node (node (node (lf 42334217707533) (lf 3309867) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 8265105201110486532124) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827023) (lf 1008918473160163404) (lf 1827023) (lf 1827023)) (lf 17114734827)) (node (node (lf 114908697059469) (lf 3342709) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 8855220876281263800364) (lf 12416639157) (lf 12416639157)) (lf 1761367) (lf 1135043461982863540)) (node (node (lf 963870386419851398) (lf 9297942718657935556624) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576082975) (lf 8855364992568851546158) (lf 34638576082975) (lf 34638576082975)) (lf 6510321741) (lf 2072701)) (node (node (lf 87046201075363972919787536) (lf 1080958476085461016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13826064518) (lf 8265006138411358617658) (lf 13826064518) (lf 13826064518)) (lf 876611) (lf 141304359002361)))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 963882476215304216) (lf 15369412773) (lf 15369412773)) (node (lf 119311039013001) (lf 9150503900445091135552) (lf 119311039013001) (lf 119311039013001)) (lf 1612353544764842022)) (node (node (lf 7526974222789667537028) (lf 3375433) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 819741999237611550) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 9298167932724164952142) (lf 62128917192777) (lf 62128917192777)) (lf 13577380161132188794928)) (node (node (lf 1728659) (lf 3277185) (lf 1728659) (lf 1728659)) (node (lf 35738221912093) (lf 918828887621337132) (lf 35738221912093) (lf 35738221912093)) (lf 48934106603545) (lf 136905775308983)) (node (node (lf 103914654638221) (lf 8855355968876922372112) (lf 103914654638221) (lf 103914654638221)) (node (lf 9371810785588751548590) (lf 9150449850652492824628) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15101321375) (lf 9445872513900345131196))) (node (node (node (lf 1122439) (lf 3162383) (lf 1122439) (lf 1122439)) (node (lf 1515697) (lf 1135024762163740696) (lf 1515697) (lf 1515697)) (node (lf 130305886871693) (lf 9298167925027583557696) (lf 130305886871693) (lf 130305886871693)) (lf 1925323)) (node (node (lf 81605370723245044590043142) (lf 3293529) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7852204085) (lf 9371846796239801221150) (lf 7852204085) (lf 7852204085)) (node (lf 114912858284177) (lf 8855446079352376918102) (lf 114912858284177) (lf 114912858284177)) (lf 16577896691)) (node (node (lf 10182981046451145162756) (lf 79170474541072) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 139100906021037) (lf 9371765740242601426990) (lf 139100906021037) (lf 139100906021037)) (lf 103972048137830297449857048) (lf 141303956300021)) (node (node (lf 105014166282395) (lf 9298167898639304491024) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197630113) (lf 9298023804341949300790) (lf 141300197630113) (lf 141300197630113)) (lf 106390194929469984315408416) (lf 17114783967))) (node (node (node (lf 1006739467) (lf 3293463) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 7084333436405832597532) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854109071898083468) (lf 1008916274136907848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104396091597)) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015777091735) (lf 9371909846634584522782) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906933904) (lf 1769560) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 112434676557187077582389300)) (node (node (lf 84023517546404981246148614) (lf 9371657637358869921808) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 9298023799943902789678) (lf 1564735) (lf 1564735)) (lf 1810587) (lf 9187586568371679461560)) (node (node (lf 8191210140077751713934) (lf 783713199668314136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840311429) (lf 8855401025763917086774) (lf 125907840311429) (lf 125907840311429)) (lf 9445746397716005191840) (lf 70926889590881))) (node (node (node (lf 81000834017446539126980612) (lf 3244349) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 7084324430306089467934) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 8855401037858544992332) (lf 44535523156041) (lf 44535523156041)) (lf 17114734767)) (node (node (lf 88520417976457) (lf 3252619) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711622837) (lf 7084369473998944649260) (lf 16711622837) (lf 16711622837)) (lf 135804250415315) (lf 2023543)) (node (node (lf 5972959257) (lf 8264979093723850162192) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672799) (lf 1080959575597416494) (lf 69823216672799) (lf 69823216672799)) (lf 15101305037) (lf 68727329366077)) (node (node (lf 123705863954589) (lf 1135002771930857496) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933703852101) (lf 8855337977568157040698) (lf 48933703852101) (lf 48933703852101)) (lf 1990885) (lf 141304358969569))))) (node (node (node (node (node (lf 90119) (lf 141304224751809) (lf 90119) (lf 90119)) (node (lf 123705863938193) (lf 1008906378532012056) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270277) (lf 8855446063959214129210) (lf 14564270277) (lf 14564270277)) (lf 7315693637)) (node (node (lf 95117487743115) (lf 3244351) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780697969049742) (lf 6715398556030482104350) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62127843434569) (lf 9298239989218691383372) (lf 62127843434569) (lf 62127843434569)) (lf 17114456239)) (node (node (lf 7674566190327676371080) (lf 3424633) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819341499) (lf 7379562415175108132908) (lf 12819341499) (lf 12819341499)) (lf 16577667287) (lf 66528440148023)) (node (node (lf 10671579275) (lf 8855301925681393827856) (lf 10671579275) (lf 10671579275)) (node (lf 96114251527134608588390430) (lf 8855446057362144362542) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16980353181) (lf 139105067180221))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 100067236438150) (lf 963883575726948376) (lf 100067236438150) (lf 100067236438150)) (node (lf 15772246155) (lf 9298086860234290741312) (lf 15772246155) (lf 15772246155)) (lf 16712016101)) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 12550840467) (lf 864777995511398430) (lf 12550840467) (lf 12550840467)) (node (lf 101553310987325458780586000) (lf 1080981565829988436) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16175177937)) (node (node (lf 1946361861) (lf 1080949679992627228) (lf 1946361861) (lf 1946361861)) (node (lf 95509714830349899919687708) (lf 9371873825534146887724) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 53332287332377) (lf 1117028513516011702)) (node (node (lf 990879889489084556) (lf 8265069165716397735952) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 1008905279020630068) (lf 1581121) (lf 1581121)) (lf 14966972575) (lf 2089087))) (node (node (node (lf 1368199) (lf 3457297) (lf 1368199) (lf 1368199)) (node (lf 1908873) (lf 1144046255204073496) (lf 1908873) (lf 1908873)) (node (lf 121510062301325) (lf 9298276011418640646208) (lf 121510062301325) (lf 121510062301325)) (lf 68727060930605)) (node (node (lf 113809185431687) (lf 3514795) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058213) (lf 9150503881753393463326) (lf 12685058213) (lf 12685058213)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (lf 2023667)) (node (node (lf 1237015) (lf 1134986279256260624) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 8855274920576303972398) (lf 139101174472861) (lf 139101174472861)) (lf 123159866687688) (lf 141303956299961)) (node (node (lf 122606352326799) (lf 9298275985030361579536) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933327044768) (lf 7896125297933001785398) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 123709890961617) (lf 70927023841401))) (node (node (node (lf 13624254603) (lf 3277089) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 8855274910680699322396) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448523) (lf 9371954905720602493000) (lf 14027448523) (lf 14027448523)) (lf 139104127393965)) (node (node (lf 18143082831885) (lf 3457393) (lf 18143082831885) (lf 18143082831885)) (node (lf 12282290327) (lf 9372026940224896368670) (lf 12282290327) (lf 12282290327)) (lf 16309182611) (lf 139104933028083)) (node (node (lf 118209782145171) (lf 9297933711458680799248) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356211759) (lf 8855337970971087274030) (lf 35738356211759) (lf 35738356211759)) (lf 2056403) (lf 17114833147)) (node (node (lf 35736342749201) (lf 1008893184392282136) (lf 35736342749201) (lf 35736342749201)) (node (lf 125358017388676) (lf 9150666024534118629430) (lf 125358017388676) (lf 125358017388676)) (lf 876645) (lf 70926621089889)))) (node (node (node (node (lf 548875) (lf 141303956119745) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 1008911876090232856) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638143177) (lf 7527172407557188288576) (lf 15638143177) (lf 15638143177)) (lf 15638241477)) (node (node (lf 112709673787525) (lf 3547567) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434513) (lf 1008919572671791182) (lf 62127843434513) (lf 62127843434513)) (lf 1144046262452601006)) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845873339) (lf 7896071249239915102252) (lf 16845873339) (lf 16845873339)) (lf 14430134423) (lf 113039213253971786519461942)) (node (node (lf 2214830093) (lf 7527172381168909221904) (lf 2214830093) (lf 2214830093)) (node (lf 140200686117039) (lf 9150666020136072118318) (lf 140200686117039) (lf 140200686117039)) (lf 6376054863) (lf 141304224653501))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 1515687) (lf 131948912214040) (lf 1515687) (lf 1515687)) (node (lf 44535388872717) (lf 1135012667535818816) (lf 44535388872717) (lf 44535388872717)) (lf 16712016073)) (node (node (lf 43433863553039) (lf 3490133) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308986003) (lf 9298023791147809767454) (lf 16308986003) (lf 16308986003)) (node (lf 101553901350691461164236816) (lf 1117015860944044116) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17248952497)) (node (node (lf 5704458245) (lf 1117002666804314179) (lf 5704458245) (lf 5704458245)) (node (lf 106115557187765) (lf 9371954890327439704108) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769369) (lf 70926621139061)) (node (node (lf 18144022421519) (lf 963849490866536464) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115691421857) (lf 8855446060660679245876) (lf 106115691421857) (lf 106115691421857)) (lf 53332287299617) (lf 17249067259))) (node (node (node (lf 9731907719) (lf 3277077) (lf 9731907719) (lf 9731907719)) (node (lf 1342130966160048138) (lf 8855148809891132719132) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 130305886822541) (lf 8265060189303468556360) (lf 130305886822541) (lf 130305886822541)) (lf 110016824881924623630434348)) (node (node (lf 96217938911371) (lf 3260771) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460773) (lf 8855364983772758523934) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353737) (lf 1163278) (lf 132506252353737) (lf 132506252353737)) (lf 66528306159669)) (node (node (lf 47832447000599) (lf 6420178585559972954128) (lf 47832447000599) (lf 47832447000599)) (node (lf 139100905906333) (lf 7379562416274619760686) (lf 139100905906333) (lf 139100905906333)) (lf 136354476007624) (lf 141303956283577)) (node (node (lf 122606218043535) (lf 918820090991050776) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115943860034904130) (lf 7896134305132256542774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 141302345474209) (lf 70927023808625))) (node (node (node (lf 15944059559941) (lf 3195179) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877965025444) (lf 8855355975473992138780) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448463) (lf 8855365009061525962828) (lf 14027448463) (lf 14027448463)) (lf 9298240007368015970476)) (node (node (lf 82209907429036952849055752) (lf 3228021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322647) (lf 7527055302971760164908) (lf 135802505322647) (lf 135802505322647)) (lf 7852466261) (lf 139104933028021)) (node (node (lf 963857191810515078) (lf 8264925050528321617936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 69823350956063) (lf 8855355985369596788782) (lf 69823350956063) (lf 69823350956063)) (lf 2056347) (lf 17114816699)) (node (node (lf 53330676293657) (lf 918828887084204056) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430101639) (lf 9372080996614564446262) (lf 14430101639) (lf 14430101639)) (lf 942183) (lf 116061638510497148659695712)))) (node (node (node (node (lf 1204357) (lf 9482770504547611443392) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 918844280247222296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912455598217) (lf 7600977398250670227520) (lf 114912455598217) (lf 114912455598217)) (lf 16443547845)) (node (node (lf 112710479093893) (lf 3260741) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 9297942726354516951070) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 9298122896727891165262) (lf 62128917192781) (lf 62128917192781)) (lf 70926084186193)) (node (node (lf 1237139) (lf 3178881) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (lf 9076798002144061571222) (lf 136905775538391)) (node (node (lf 88521223397517) (lf 7600977371862391160848) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015642808479) (lf 9372062977818008420398) (lf 105015642808479) (lf 105015642808479)) (lf 15101321431) (lf 139104664395965))) (node (node (node (lf 1543626759) (lf 3260685) (lf 1543626759) (lf 1543626759)) (node (lf 1515685) (lf 1008923970718318616) (lf 1515685) (lf 1515685)) (node (lf 114912724082829) (lf 9298122889031309770816) (lf 114912724082829) (lf 114912724082829)) (lf 1941739)) (node (node (lf 81605370651179753903570950) (lf 3211609) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 133053390684306) (lf 8265042151815214858270) (lf 133053390684306) (lf 133053390684306)) (node (lf 114912858316945) (lf 1144046255204073556) (lf 114912858316945) (lf 114912858316945)) (lf 9445818463007429755056)) (node (node (lf 5704687645) (lf 702640708586242064) (lf 5704687645) (lf 5704687645)) (node (lf 103916399665309) (lf 8264961095818015064110) (lf 103916399665309) (lf 103916399665309)) (lf 103972048137830297584173080) (lf 66528306077785)) (node (node (lf 52231030431767) (lf 8855401004873196158992) (lf 52231030431767) (lf 52231030431767)) (node (lf 106115557105825) (lf 9372080995515052818484) (lf 106115557105825) (lf 106115557105825)) (lf 106389051217826615441096736) (lf 17249067199))) (node (node (node (lf 13490069641) (lf 3211543) (lf 13490069641) (lf 13490069641)) (node (lf 4094009357) (lf 7527046286976412385308) (lf 4094009357) (lf 4094009357)) (node (lf 8707800064226900869260) (lf 9371864833728054919240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091621)) (node (node (lf 113811198828687) (lf 3178861) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819308727) (lf 1116979577060229150) (lf 12819308727) (lf 12819308727)) (node (lf 8265082710607389065360) (lf 1556542) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 68727329300565)) (node (node (lf 84022336846697872777953286) (lf 8264852992934283558928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9298023808194401632412) (lf 8265006131814288850990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1810643) (lf 9445854497302812360920)) (node (node (lf 8191210140627843104918) (lf 1008892084880637976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 1008906378532257846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141302345375905) (lf 70927023743041))) (node (node (node (lf 42334217805837) (lf 3326251) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 1080976068271833164) (lf 14966972559) (lf 14966972559)) (lf 16175161551)) (node (node (lf 97317584773263) (lf 3162487) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953526455) (lf 9297942734051098345516) (lf 12953526455) (lf 12953526455)) (lf 65426915254295) (lf 1117027414004498612)) (node (node (lf 2214797335) (lf 9371729694952907980816) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705583) (lf 9298086850338686091310) (lf 69823216705583) (lf 69823216705583)) (lf 8389402717) (lf 70926889558125)) (node (node (lf 87046201075363972785569808) (lf 864786790262095896) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14362935430) (lf 8855301948771138011194) (lf 14362935430) (lf 14362935430)) (lf 942147) (lf 141304359002353)))) (node (node (node (node (lf 80273610948740) (lf 3219847) (lf 80273610948740) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 1008918473160097816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8560262142083443753096) (lf 7896134310629814681664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121098345)) (node (node (lf 7527046280383705464964) (lf 3424585) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855301943827497320592) (lf 8264961087021922041886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750363153) (lf 9150666037728258162766) (lf 53331750363153) (lf 53331750363153)) (lf 13577380161131920359472)) (node (node (lf 1946361875) (lf 3342721) (lf 1946361875) (lf 1946361875)) (node (lf 68723570810925) (lf 8265060173910305767468) (lf 68723570810925) (lf 68723570810925)) (lf 53332287348761) (lf 135805995245751)) (node (node (lf 121506840682637) (lf 9150503874056812068880) (lf 121506840682637) (lf 121506840682637)) (node (lf 9371810785588751548574) (lf 9298023803242437673012) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14967038159) (lf 9445872513900345000124))) (node (node (node (lf 10134610055) (lf 3211535) (lf 10134610055) (lf 10134610055)) (node (lf 1450121) (lf 1080987063388209176) (lf 1450121) (lf 1450121)) (node (lf 121510062301381) (lf 9371954901322555981888) (lf 121510062301381) (lf 121510062301381)) (lf 1941613)) (node (node (lf 81605370723245044522893318) (lf 3342681) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7852236853) (lf 918821191039942686) (lf 7852236853) (lf 7852236853)) (node (lf 132506252353743) (lf 9150593984532266614870) (lf 132506252353743) (lf 132506252353743)) (lf 16846332147)) (node (node (lf 10182981059645553180690) (lf 963849490866044944) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 139100906021021) (lf 7084387489496965791790) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509769) (lf 136905775554793)) (node (node (lf 88521357582479) (lf 9371954874934276915216) (lf 88521357582479) (lf 88521357582479)) (node (lf 7121298999747529801888) (lf 9371810780636921724982) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 141302345490649) (lf 17114783935))) (node (node (node (lf 106507) (lf 3326231) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 8855220867485170778140) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1117002666804412488) (lf 1695823) (lf 1695823)) (lf 139104396091565)) (node (node (lf 7600842271574581174410) (lf 3309933) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802505339063) (lf 8855446048566051340318) (lf 135802505339063) (lf 135802505339063)) (node (lf 8855446076609772716176) (lf 1933420) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 112434676557187077582258228)) (node (node (lf 84023517546408279848181766) (lf 6420241635954756255760) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244535) (lf 9371810776238875213870) (lf 35738356244535) (lf 35738356244535)) (lf 1827019) (lf 9445854497302006923448)) (node (node (lf 1318945) (lf 819741997224149016) (lf 1318945) (lf 1318945)) (node (lf 125358017413317) (lf 9298122883533751631926) (lf 125358017413317) (lf 125358017413317)) (lf 9445746397716005126304) (lf 70926889590849))) (node (node (node (lf 81000834017453136398098442) (lf 3277117) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702671) (lf 7527046288075924013086) (lf 11879702671) (lf 11879702671)) (node (lf 53331750412365) (lf 8855446073854818779212) (lf 53331750412365) (lf 53331750412365)) (lf 16174932143)) (node (node (lf 97317584773261) (lf 3277175) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711688377) (lf 9297978762848117375020) (lf 16711688377) (lf 16711688377)) (lf 119311441748119) (lf 66528440377431)) (node (node (lf 2080612379) (lf 7527136352371890192400) (lf 2080612379) (lf 2080612379)) (node (lf 69823216607263) (lf 1116988373153251374) (lf 69823216607263) (lf 69823216607263)) (lf 16980386013) (lf 141304224768245)) (node (node (lf 106113677910161) (lf 963869282075574296) (lf 106113677910161) (lf 106113677910161)) (node (lf 12101532535098593321028) (lf 8265060181606887161914) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1990891) (lf 141304358969537))))))
set_option maxRecDepth 524288 in
private def p529665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f46664437999a10dc66d44538c7e0f2c23d84528893337c666844919b5113e66c844f19bd0f661ec8cd88887336466d84431999131e2638cda898b131466d42758c7e01b418b827484e701b431f831704e5358e6b18cd8805700ac66c43db87b6336230bcce10c2e336267eccfd19b11b0e361801706060c1415b82c919a9364e6c988549bcf0aec15f8de5856e378e3618ce09bc3044c0d8817702ad377e00983f49bbb004c1fc4d87822605dc6c34ddb85c20b5c12440d981b2333a175ccd105d6338a6ecc2db05d2092217ac2f505a1214e1e483d709220f52283c50719c520be41788529baf0aec15a4dd58606094a6e9c3990f8615bc0ec454d8a9a3372189c31319ad3746089813d02ba373e6c288489b9b00dc08981771b9706bc0ac4dc980c236fa252c42d0949362632c86b69afb3624671435b86b63352176c6351af907ce1d681b103e50b7617682dd0491371e486881a8e4b1c94671438b8716335a59ac48b08fe3142391c72319c51c9e3938ce294c311a420f49fd93fa2cd40948a609b8b18d41264dc382fa14d2356c6ad19c90e561ca8cd682e705cc6684dc185b20b9c124435986b233526dfc113006e0042339c6290c5a19b2309c02f0c260f8a1efc02f0c260f9a135ccd504d633320d5c3df19b1042e085823f020d06960d5855d034919be33985fb0cdd034e00b801d0135033e06980cf003d00fe01f8063003d298e2ff87228d5b1ab4344446b88d60fd2528c4f507f12936303843304b619320b8c5a90b4205c2525ca4d1496298c1b58a5094970db41b78a4a949b29b452e837f149936f617282b29b7708ec120826e9b73046c0c182b69b6315146d84db782e233426dacdb5190a1fac63f4db58fd21fb46404db38fa6332c3ec8cc48fa71fac3e98cc69b6312e42ec4ba797521fb45d3417182e2006c0ba40a3814633326d7c0330a0e11ac1fc4d87806e361a6d6c7cb0f9231826d5c5e700be094227fc4ff0d8213a268acd15199d05160a286689b53046c08e85709b4f1b0c3004da58a66368e4498da1921e22da1d8c3b119ad03c60788cce9b3f236c477c8fd11dd36766cb86e0904f209c421443b8876333242ccccd199e018c04d482390b207c4411886490ef20bc43b4d9b8b3635fa3adc6c10df11d5e3ab82450eb5036e06d8cce9b331b6c6cbc89711c623c26b3c57d0bb2157c22c472b9ace2152363c6c70e5506f60de8cd29b2b1a9431b868a9b2724344484d918006363e31a825904a1237641388dc9b1b235c3244873904e21ca6c5cccf0086144423b83f89b131af439e87249b0f06bc0ab40f180c603c4021847901b5361648688549b07010c23c83f89b0303c46674d7f8afa17626bec77b1af7096432843cf89d618241e7470b8d761cc43854d2f8d7634ba070c46f0d5a1a4206fc0df003203826bcc8df102b230441c478f8f1e0eec40a4d778c6a000c127864d1aeb21b448688d69ae7356c05b48bd8b5a129634b84a4905720ac45e485d90ba23044804d538a0e354a6b8c81519c9205e40b8ce49adf07d442a890d10c535b647188ac9ad7216447e88868d4f1a9c66f47418e823372437c86f121e215a6b4c90d1079359e48688b48f6f1edc66b4d638c26337a203c4070a120fda022c0451ac5359621d80670851130e261810c9ac710141fa4d618c0a35726afc6ad19b53576326864904aa1dd41ad472b85ca1caa6adc8411ab323f442c485f905e217a6abc72b19c5355607f82970135354e20383f69aa3183c30c82489a9f215448688ea9a9b1dd43bb8355076233926a5c42b0c91232e2618cda903f207c46585f89a930404221809c9a8f13d427b8cdd080e0fc26a2c82b10b9350e4188d41921a21b2422c82b108934fe3df86929a7b05e40a04d3b8b5a1ccc29d4d3985a60b5415a8d378d8e338a69ac295021134ce4378d31921e20fa697c7310e2134b60228cd09a5334a466846f38b5a1ccc29941458bfe1bca09fc90f10dd00160a28005027d0ece1d98cd28e8b1d146714d2b8c6e1a943354d29807e333a416c82f1059349e14e81089a4b34946938c9b0fd23082693c7e70fda3092692cc9f19321fac61143a38746335a347c6370d4a1a3a691c6f319c1348602f80109a3f334466b8cd3038208522eac5d519a50316147804f018a042268ec8150a8a204268dc0e90171113e2278ccc9a330b1416582489a2f0eac3bc83249a2b0fec22f84f500860fca689c02519fe10cc44d8081107720bc41d4d1184ba0202359c6b319bd343e36386009a1b1dd43284d0b880a33641e483fb004a33fc66f8d0919c218246774d098d7a18443004d0789da04f2389c3c9004213b41ea415f800e00340b0415b89ea13dc1f9840d19b900260ad800902bd1c3e38785ef0e2534163ba84ef0db61b7c30282bf1a07337c3c78cd4810703a421880829a0311e402183f499ff00941e484330c0e0f4a67ec40719b933ee2f285ed0ca117a62f485f30ca133e609e86d5027533de35d873109ee1c3a67ac3c90c1213ac21783ce99e71b1c15c82e90d8e0ae415b82db058e092207ac0f509b533c6019800119de0fd41fb846b0a2a333c01b8cd099df0fec202840d19b2337427583d499db010c23580dc99d700fc07c81bf01b5020e12e819500ff01fc0018082817b06cc05dc0bb000e02f2674c0f51999339e303842d0c91) (q (ReplayFast.packedGroup 6 0x1abc67246a98d52337a3dbc7b719c9119e2338cda8d4f1a9c66d450999a2142466e440b88163362208c41119b933be6778cda880b33642028cda881b33742068cda882b336420a8cda8827337466d841319b133b66678ced19b5056e0ad8cda84e301b431f82708f371f1431f86cd0f351e763e283170d9a18fc3ce46398c72337a31bc63719bd342e66d8d0b19c50d161a28cd486630cc466a43c78f8a077c1ae83c6901b2034672480f901e33921a1c34319a90cbe1978cd487831f141ae8317078107ee0fd8cd28407080c669438d871a335a3ffc7ff19c90cce1998cd4877f077c1ae8317077d0f0e3e281df06ba0c5c1e143c58f8a0d7418b81df07890d1e1a38cd48413082466943af99aa334c1d78cd68417082c6694807900e33921c7c38f19ad08461088cd2842b085466942138426334a10bc21719a5083e1078cd289bf137c66d44d589aa336a26bc4d719b5206640c8ce48f6733943d98ce28f2333943c88cd48d571aac67247fb8ff633922eacce50baa3372401c80319c90eee6728cd30776335239ecce519c61cf4670478999ca337c3c48ce08e9b339466e874d19c11e2e672878b19c11d4e672875319b91ed666b8ce50f6a338a3a2cce50e8a3372352cce50d4a337a1d9cce50766335a1d8cce507623352681cd0319c91ace67286b319b5357e6af8ce48ba3339466e85d119b50e6e1cd8cd681c7038c667450399c6140c66e45118a22338a3dec7bd19c5144e2898cd08a0b33742828cd08387334c0e18cd0839f33440e78cce8f831f0466b41d199ae074466745c599a6171466d45c199ba170466941c799a6071c66745018a023372236c46d19b5170e67285c319b516fe67285bf19b9115e1e5806d08f618fc22b47a58f8a1b3418b863f0f491e863e2863f062e1e823d1c63f062e1b343d1445b879601b431f845a88ab0f2c036847b08a908161028cd2840f081c66940c98192333a061c0c3199d07fe0ff8cd2821b077c23d80a70219043e036847b03be043a085c1df00da11ec053810a820f029c23d806d03be041a084c0a708f601b40844d27814e01b423d8d268983130466d40c580da11ec06240fd99a603f466644bd897a336a04ac095199903060608cce810f021c66644d389a6336a080ccd319b604046664ce9999e33a466d40898112333268ecce51a3a33721cfc39f19ad0e961d28cd6862b0c5c1ae8314835301b418b81a881af035c66740d581aa333a065c0cb199d031e0638cce81a3034466740cd819a333a234c46919b511e623c8cce88ef11dc66740dd81ba333a1d0c3a119ad1a3e672868f19bd037e06f8cce8e531ca467147218e42338a38fc71f19c51c6e38d8ce287330e6466b42db85b6338a16bc2d719ad0b7e67182df19ad0b8e66b82e319a10e4e1c98cd685c30b8466b42e985d2338a1cbc39719ad0e461c88cd682cf059c668481190223392682cd0519c934066808cce838b335c66981c5199d11ce2398cce850b335c1428cce88df333c2378cda80830104667403b8076333a021c043199d0bc61ae86fd028e0bc2136c06d062e09b21decce5077a334a35acce50d6a336a1dbccd5076e334a13fc27f199d03de66980f7199d09f613e8cd68d631ac466d40ff99a603fc666410599a6041466d40fb99b603ec66740f3999a03cc66743b999ca0ee466a4103999a040c66d48139026339237cc6f919c11bee37d8ce08deb1bd46704d2b99ca34ac66f435786ae33521aac35519a90d4e1a98cd48cd719ac66f46718ce2337a32fc65f19bd199e3338cde8cc3198466f4d35814e11ec0368d3481230244666425f99aa097c666426799aa099c66f426199be098466a426399be098c666426599aa09946664269999a09a466f426b84d6337a137c63f062e09ba375c6eb19c10b1e1638cd4859333541648ce09a3334646704339867233521a5c34b19a90d361a68cd485a30c5c36682d0866f0cdc66a4349869233521a0c34119a90cd619a8cd48393335c0e48cd2837b06f466b43b599a60ed466a4d8199a6360466641f983f2334a0ceccd5199a067466945cd99b6173466945d799ca334c2eb8cda8ba7334c66d85d319b903e66698ccf01f2336a675ccd319a2333c6758cda8a93152466e416d82da33420b7c16f19a105d60ba8cd08ebb146436686fd0eb933ce6718cf319a9186e366863f0796186a20fc519079611ec20f45478a8e337226ec4dd19b5153e2a78cdc8a97152c66e43e387c633621f0c3e119b10f961f28cd899e3338c6788cda8d7b338435e8ce28f7f338c3df8cd69a1f343c671450b99a2338c2858cdc8a2b334428a8ce285df334466b82ef19c51d06670874119c5141e2838cdc861b0c3466a42c38586335216cc2d919a10b9667182e519ad0c1e66a830719ad19a63348cde8cdf19bc66f466d8cda337a26dc4db19b503d66678ccd01ea336a26cc4d919b5195632a8cde896b12d466d44b38966336a25bc4b719b512c62588cda899b133466d44cb8996336a226ccd9089a3332225ccd90896337a21fccd9087e336a21dc43b19b110e666c843919bd110666c8cdb0882337a32cc65919bd1146666845119bd111666f844519b510d666d843519bd026604c8ccc8ccb199466f46638cc6337a264c4c919b51166036863f08f6116222ec3cb00da18fc23d845c811f023c666443d99be) (ReplayFast.packedGroup 6 0x22cc2cd85df0b02190e0958a548af72c542bf85df0ac2166c2ce88b314fa1b543cf81e115f20d3452a44f38a8a2c544f683fb0a7e2c4c27986970f9e336458c857f0b36177a279cb151626187c1798b0f161a138449587290e76242c46388af11661fe43d98b1719b21c1437f857b0c82191432184f30bf204bc46883d31133230444c48b3962a2c3c4598b188e532c5458786d10daa2c5c57c87f916321c0439482a50e45336658a8b0d162e1b44308866b0bfe348a66bcb15161e2c344048801162e2c6436888b38e021af4391459594fa16640f082ef14aa2c4c2c085db0b291d8e1fd842b079a358c0d5459590162c541798a7d10022c642ca8809162e1d8c33f86a50f560e8448a8911118e244c459890519ae2c1c311873b0da61df419b8af899af165429f8b0d161e13840a5870109f10bbe2cc89ed14fa078452a85810bb6078c34a87b71632335c2498b070a7e151458782ef1629335e3db8a5512c62c24049842308b2042c03f84550c6e033441b8d630cd60e8447187751a060c0c43f832885df052c38082ef1b6d334624e8b0707d233f4667c51f161d33362178b0908aa15f42c282108f8b10bc6b146fd9a5a14240b946c38d863382366cdd919c50c5e6ed8cd685eb0c5c36682f483bf370466840a78f8a077c37e80a71ba5298e6718dbd19ad05c60b88cd094c3298c67144ff99c2337427f8cd0828b33840a28cde8ce719cc66f43df99b2337c1ef8ccc8c273364666861319bd18fe31f83171b750b7666b82dd19a111ee3e2847b1b11146666d8cdd199e36bc67140cf819e333a01fccd1199e00fc666446b99b611ac66740d381a633321e5c519079629826bfc7c51b611ab63568cda9afb369c6704ce599c235f46724d6799be365467240e199ca336c0708cce99a7360c66740f1999a03c46694d659b16338a036c51900da18fc23d87c51acd35863e2851908f6366a6aec5190f8a11ec6bf475b8eb63382363cce30d8e335a203ccd119ba101c66c44c383be029c2614cd599b23594666478f99ca335466f878f19a535566698d551999352666d8cd319b235246664d5399ba338c6a98cd89aa3354466c4d3f99ae34fc6714d479a8e33626a6cd5d19a91f0e6b08cd48bc7335c6a68cd4808b334466d804519b1178628c81df0f8a11ec2f141fd83fa334a100c20119a507066698cd7038233420e6ccd119ae0734667416382c633420dfccd319a206fc66745df8f8a11ec0ef85de8bb314643e2847b0bb117763e281df0a3217721aec1df0a321f1423d85e083af1f1437e835d0f85051e0ef814706ba075a2edc51903be11ec2ed41dd828e0d7405381dc83ab077c0a380a703a9076e0ef814706ba029c0ed45cf99ca173c66945cb99ba172c66945c999ba172467245c799ba171c66d420d841a334a400c80119c91fe63fc8ce4839733440e58cce8377334c0dd8cd08f6333943d88cd68f5f1ebc67247b98f72338a3ddc7bb19ad01960328ccc80d701ac667406980d2333a033c06719990c3e1878cd486230c4466b430999ae0c2466a430b99ae0c2c66a416b82d6334227eccdd09fa338a38cc71919c515062a08cdc8a7f14fc66e450f8a1e33420b4c16919a1145e37e8519028e145a27dc4fb19b914362868ce2873b0e7466b47618a321b343e287608eb31f1437e86cd0eb11d7e3e286fd0a321d7a3fec7fd19c920164028ce49017202c672471d8e3a338a3abc5190d9a1bf43e287568e2f1c5c67147158e2a338a2a2c54519b9150e2a18cdc8d7f1afc67046c18d823382377c6ef19c11ba63748ce08eab33943aa8cdc8e9733743a58ce28e8f338c3a38ce4859b33541668ce0858b0b14670474f99c21d3c672474399c61d0c670475199c21d4466e42cf99c20b3c66a42cb85963382016c02d199900c60188cd8850f0d740538286832f334c0cb8ccc833333540cc8cd286770cec66a41a199aa0684669419f99a6067c66641a399aa068c666419b99aa066c666408b81163332046c08d199902160428ccc8feb1fd46724809901233923fbc7f719c91e0666a878119c91e7e3e286cd062e1e7a3c2ccd50f0a33823bfcce50efe33823c1cce10f06337a3c9ccdf0f263382373c6e719c10cfe19f8cd48f1b3354672878d19c11e5e670879719a91e6666a879919bd0d3e1a78cd48f2b335466f879519c11e1e66a878719bd0cf619e8cd4814b029466640a18142333204dc09b1999027e04f8ccc82cb059466841198232334208ac11519a1045e08b8cd086a30d4466a46f78dee33820ecc1df014e0d740ec41d383be051c053835d03a5069e03681df034d0696036831703be0692173c2e719a10a0e1418cce85030a0466b474999ba1d24671473f99c21cfc671402980523332204c40919b112e625c8cda89a3134466d441d99ba107466d440f881e337220dccdd0836336a20cccdd08323362267c4cf19b5105e66d841719b1342666f8ce11a12338a362c6c519c51a8e3518cde8cbb197466f46b78f8a11ec31f86b6897712ec66d44bf897e336a1eec3dd19b11bb63768ce08de31bc467046578cae337a306c60d19c11846670861119bd196e32d8cde8c17182c66f46158c2a337a30cc61919b1183e3078cd8813b027466643e787ce3362049c0931999111e66d84471999025e04b8ccc805f33640178ccc80c7333c0318ccc8d5f))) (q (q (ReplayFast.packedGroup 6 0x22cc4f642ef90160bbc58a44a996162c1c242890b162111ee312847a83d327b42648169818e0fd206bc5ab01ae258c0f68217042a169c0c08423093e128c5838b1302d21614063845308aa196432a8097011a007c58684f10c02139c093c6bf0ae1035e25b80d7093a049c58640d7896e039422f85ab08562c4c2db80d7160e12a433d88a91632133448781e919fa236430386350c9916de063859f0b4e2c3c0f0ca7d0296045c0b741278b56108c06a869503c215542b185a70b4a084458c80930faa116409341e18d2a16ac22f80e5084624ac0f08cd10b6e024c32145b78856115422b802500ba160c31b807d0cd620d430185b68d372c1c58884c9098e258c0f684f3103916de47e8595912a0f4a2b9cb0d0b2a2c442b9813115f204ac52a8b070a8e013434d85b70e9a16f427888c31212227c20045b7962216142db8b130faa1f8458c8b170dde0d343b3879e8b6f2c442b984b51616162c2db88c31212227c20084f10dd21bc43778b170f96360c58c469b9622121424f8b0b12c6167c06b4595961a04c457c812b14aa031c2a081fd161e29f40a5817582de0a8c0ba44f389e615ee587852b8a3a2c32279cb13161a149c294852b09de04ac0988b11160e2c5452a8af9040e1bbc4b18705098a123c1f48b0a84531a6c114869c85df14ac58641e98cba1a943e58b1683ab2c442458b1308be2c1c21580d5018e08440c6807f106220d448688fd10da22540f481d5163229f403580e304ee0bbc14283791b890bbe58c8b070c5a10ac588892b0872197420f8025162e0f4c1e887cb0dae1d3440941e9960e122c589845f018e07a4035867d01c507a606a81d483c303546c080d7160e2c445858423019607566668169961a149c67e412783521e3a06bcb11090a2c2c23c8b11093a2c4c14e8485161614b41fd80e501aa031c495867b0cfe0fdc28484fb006e035c08480930112023c52a8211003e06b40888061016e210447e8821024e004206bcaed16322c2c211842b01ae29f4108837f0b0a0e840c183130ae1035e07e805d006e03940d681f9016e295441e890d1062049c03e40d581ae258c06a8057160e075458881e50922121453e8b091616032c2d3816883ab031c06b896301aa015c1fa80d712c6035402b80530b32165466b816981ae258c08580d500ae014c06380930112295400f81e102d229f206bc0c703d2078c0f680eb01da295453e8b1100c616042ce817d0bbe13cc5838495094212245848b131616025c40080d7003e2c645768177039a058c1bd8afc81ab03540ea8b1103ca07ac53e8a5501962c2c23f848b16122c4c2bd809283ab03540ea829d021e0bbc5848595161611f4583817d09e516560ea85990196033453e8aed03c229542c085df0b2a20041bf8b1885df018c063808f012605f400f8a5509e607845838a7d01962c2c68a8b0f02ee05920eacb1303aa15f40be84f3160e121c5858599019603342ef8a7d15da0bbc0f0837514aa2c040498183034d07565898b090e0a1204249857f16162c1c2cc889c81ab031c085810d053a0a3c5898aed01aa2c4466d859d03aa2c2438284930afe2c1c44ec5db09e507562ce810b0afa023c04485db003e13cc0b4c18503aa05941fb40d583d6125c52a80931611031e06a8b1102d2031c5838051113a07b40f281eb12c629f452a80c3020e0434049829d1612125c589489d9a5a031c583889d14fa052c1f68b0e913b031c583816901aa2c441f58b0b091a2272063c16901aa2c4424f8491090a12744b18b0916162c4c02780c71a4e024c468489d92c607e4468416999b205a440ec40d160d1bfe40e80108b130e541cb82b88aa7357c26e4169809a0fec66c816901aa2c442c48ce3162a153431183ef08062c2c44e889f1226242445088c30b6e154c23045898b16162437f4ce399b205a406a8b1119c616dc6c4c5731619338e0268cd901aa2c444618909113e100c20086211626337c6718b170f962c64586813109e22be437486f11b0719d43004ce3961a04c42788ce18dde2be266fc74d19bb13c45864cd981aa2c44266c527161905a606a8b1103ca29f4266817b0a3e05a458744cd81aa2c440f28a7d03d629540c081ed12c613342c281a70125133606a8b1103da258c00984cd161612f466b470596262c2458b86450cdd133606a8b1103ca29f40f58a55030207b44b180c308be103469681d50b460fc206ac01301aa1c1426884cd19ad1c1666c80d5009e1c14085810d053a0a3c5898aed19b6167446885810126176c58484f309262c1a66dca7d036607840598a55161616042cc85df05dd336606a8cd9161e34a4061814b14f90356382896303d2078c52a8a7d0b02167466d80eb0bb603542798b0b09122c1a66dc70512c607a452a81e314fa060466c8b0f0032004c66d809f01ce010a66dc59d098a12cc5838b0b1a2a07546964cd98e0a05dc00986d50a7e335c46887051a5205a453e81e312c61334085809299af2c1c5868b09079a0f82382c90b0e0a010a485c20711a32954459c12b16191ca629f83e48e0b258c394870514fa02b45858d2d07de052c58748af8a522c32394c6d50ba51c1600c801303fa08044b180e901351bfe58783ef16151b56696817913d91b462598b108af70a7408744c3853a130a279c53f0a8a2c344f68b1509e6335c2bd8b170da2) (ReplayFast.packedGroup 6 0x1246af81e109b607a40808b0916262c445858b190b2215d42dc88c511d2239c114843305de104a0f4c1e1162207ac52a81e903020a220f5c1e1162207ac4f641e983c22c440f4828994fa07944f641e98092025c6af81e109b61a44584881716162c642c880c903d2231c48a828903b2168c1ca86d507f10e5604b8cdf08250a260248b0b0b220e543d58765160107a621088a308c107860248b0b1632164404b81e90bae170c1e684c5099e134458487051626258c0778421100a0a2458a86910c3e1a7c47289131142244423180ad14fa06040ec839703c21eb21e6c09703d21e3c2e841e9812e07a458984cb099e2c2458384b5097212c42a08b15161a100439783cd0c2d12e604b85d30962142c0bb89ec81df258c0778b08896b025c0f48b13099e1e3a258c04907e107a658c87c9162e1f3c58a81e90dde2c3457c813113d907a6024869516321f2458b857f0d121da4055c79b0c6d012e2fd86888093025c0258b1300922c340558b190faa2c4425984c109722c244b18b070802335c1e68617005e13bc23780e70ba502ae25d804900962c4c04b85a50ece12d40f48b110fce12c458a82f90e36075c3ac846f0d0e0e64317862715da29f420080ab096e258a25dc04900962c4c04b8b170e0a1f8436844b5896a13220f4c57f03d112d63b385a5161a01242c381e9162212c43cf833f069a0ac46d482b3002e108c2fe84f107cd12c6024804b16261f9c58a86ed0dce12a6340860088032c245868b07079a06aa0f4cb0d0092025c25984b916122c1c1e6876303561e6c30b40ef94aa01cc050c0a1002a0292024c9ed03d22c5425480970ba2153c04b89ed03d22c5425485d11622012c589861f096212f42098b0912c60a240f6804908022314474884711ce03bc21986a08953025c2978531162212e458341e98096025c0f482ef162212cc402870485df13344f641e9812e1d340f48b0719ba104a0f4c0970ba22c444f6804b1626013417784b712c607b40f484018b7a15442dd41e98c4207a2177cb130c42025c2e88b1116121c142ba87f516321634177404b812e232c25a84bb097e258c5848b071622012c2ba84a90a561acc3fd880316322c5c2c689ed03da14b42dc82170e9a230c3be8909033a227c21984008a57025c25f84bb096a232c237867f0cf62c4458c87cb162e258c57680ab14fa2c1c5848b0d19ae27b41e6802f03da04c410b8af90302161c0d4834c8a4313d42a344e783da27b2254c097097e2c4458a86d71abd0bbe2da81e99186242444f840283c31c0c57e41d5884611520bac58308b1052e33d8812824f1b0409340d7805e00fa06ac0130032026a04bc9ed018e03540ba80d7162207542be81e103d2167c2cc8423161e1154229857b0a8a2c3409584f114aa18440fe8197012e023453e801f029604642b887830d7d07a606b8b1109ce2c2c0f080d7162207540ba89ed01aa258c2478b1303d215ec17741e98a7e13b458641e193da035458381e1161612a4244896283c327b4063859f07ed0756584880102ea2c2421780d7162227b406a80c70b3e07845878b0d025629540fe8a7d029605bc00b801d013d035e4f681d512c607a44f68521161e147c0ea896302ea035406b8b0b0952122c58982ef8c5a190a0bac9ed02ea0bbc5888521199d0bbe4f680d502ea15cc1778b090906196458542ef8a562c3c2cf85971616357424782ef162507a658481e11001075624c848d1612035c585417583aa00bc4f680d502ea2c3c2cf8b0b0a422c4429f8b0719ae12240f445218b3e2c2c4f680d508fe12340f48b0882eb27b427a852102ea2c4406b8b0903c212644b14175961a27b406a84f5018e04ac52a81fd14fa04c40a5817515f11486585852109ce258c2448cfd160d139e4f680d509cd148667e854683ab27b406a889d161207542db8b1083ab27b406a84e703aa2c3c29089ed01aa031c4b180e9161a04ac52a81fd14fa036c0a5869c83ab22745848521161627b406a81d50b2e258c244848f160e2c4c394853e913b1484400c9ed01aa2c2c23f8b11090615ce27389628a4327b406a80c70b3e2c3c2908b090862358c0f08963093201cc5888a5503fa0f9c53e8017029605ba290c59f13da035440089ed161e2c1c29085730a9520062cf8b0f161a147467e47299aba0bba0f0c9ed01aa031c2cf8b0f099207e40f046598b3e2c3c29589ec8b3f22744b1859f16121254394459f8e5219642cf889d12c6127c2508b11162635744058b150a6227b2394c3e9160d19662cf889d115e258c4008b110a7e17542e58541160e27b458684a1092a031c5898b09084613244598097032e02340ce801f09ca15c4394845309e2196432e86bf8d7e348a394c44f0e521dec30b87a5162d22ce44e88af10022c442e589630a7e2c1c24a8b09084613240fe84a1162627b406380e9199a116432c83e5002a19fc06c4801913a258c24c8800913b2274457c0d513d922761f48b0709ce2c4424888019612035c4f646eb8dd618023c7cb07115e27b236bc7d10cf62c6234ec01d02dd190e06385b7162215f429f85d50a8a2c5432183f90846114c35446438d6e19741fc8b170cf61f1c58c45b781ae2c2c24681e992c607564f681e90952015c1fd8b0b01ca139c588848b16260a74586812b14aa024c0fc810903a9139e10384c994aa)) (q (ReplayFast.packedGroup 6 0xee63528d031a5619bc30a842b04920ee440c85ab096a175234dc1ad04c61aec37086db05760afc3ba869b1a5617f430a82b704920c341dc81d9033a0d6a34dc2d30f521d6434d82770d0e19fc1c387e319951a6e3ac87a905a609ec34d83870fc62e3a350c18f00f51a7e30483c907d2334c1f5845f07f6009c27883d51122243441e869d006e06d42c5469d822e05ca34dc67b0cfe1a9439787a9172e0be43ac465987762062321c24f1aea192a311c61705461bda2cac8fd004e1652310c8910c3f243441e858a8b8718dc68445bd85761be22ddc28f050d16de6ae83e68b6b05e451f459f8b3235722bbc6bd0e7a15da2c8c7950cdd0996132825f0d99163e39a86da8b1b00dc0da81568a5f358c28dc6371a1d0296297851b014a117c23c82e505a600dc0da811302f2055c42d88e31086162e030827b017d0f7e22783de8af7250406589e68aef1ecc39145758236051a2b9cd5b0175154622f84a701d611e2298c063013d14be17580a48a5b340c695452b81ca03a40ce80d28a5318d427345258afa176a291c5af079210b41e78893121e22a425380eb19a5079e10a85af02f6279c50781e71281147630483c90a3909a61e482688a3b009c27883d48a3733f4052845f05d60b9423c84bd879200dc0da806104f602fc42088fd104209a60138dbe84c7098c13482488797071410a421b806e06d425e41219a062062052c3e9072a029402a83e902421af43a187410796355a090c12109de086a090c3e91a6e355c052801709a61cb409083eb07f633f43a285450a3605ca10dcd37014a005c15c82b504360bf41688337066a0fa426983eb07f605cc0898179099a00bc1ed89f113a601dc50d44d39a6e375a052c3e907f6132426983c9004e0294278860907aa2244486881b1b92334a28dc027079213c430483d5112e238c4788113099a1b940a78ca50fc219ec65344b18e8a0e52052c4d30992044c1f4845f0d7a12c4393872d0c5e1d040bc80a508d113e6135866e814b13b401383c907f6107c2d680570a7a22d445d88b7121a238c487886d115a225c42584a507a20f540a0813d085610bc2f3818d014a027412a826b00b60c6618c825089a70fa426986bd0c2e12a46ab44d399fa13bc26483e909a60aec15f8d371bae355c159811b060e16941f48cd30d0e06d40ee827b1521134e69b83e91aae1c9c67e8409080a134c3d944c9822e1322279cda11095139e030827b04a513861e484f1004e18246ce83d489a713bc3b082fd095219ec6b186971751134647e8894899f16141f344cd879213c4013860902820f54265c463109d13261f583e902e5131e0008140879718bc3d984a907961d8430b40d18b4e03440c381d8898300446e38890897b053402e80e9112634c405b44bb9a8222420a6c3c9085e053225cc3b3073d12d607584a68243048425a874507d212c41f584ef097612e408b44bb82e612e60bc8a02896b0fa41ca44b18d7a1cf439343ff91822142179c8250021078e181839e824334dc2588cfd07fe11a417983e91aae1c9c39687410242078a0a6c02507a504862d98609079213c40138a0310a6224444b890d11c6206c47884b5057e04846eb8129022e29940a68d21033912d637287e10cf62f620f1c1e317ad12c61ff846905e616b45eb851d140d0ffe1f482ef1a6e0ffa231c8e3112d11860ce80a0880709ac33843ff8b3211a41f487270c5e15146bf8d5d0b021c9c1ff876109de0bf45328a0302522e621ffc3ff09da185c25443ff87fe2f12200c01d01390f36308866885e711a417983e9079a16b45ed85991aba2f1c5ea84ef07ff1af46ab8681095234242168616879b0fa41e687410d7a1c9a1e6ccfd07d20e662788bd4872b34dc39342f38f660fa4177cd371aad0a263df86c683d70ecc1d141e98c2e1bda0b4c2f90c5e1d82063c72d0a9d013602680ef012e2c340638169162207a42d081eb162a14943f387dd0a162c4c58b89ed09a61d9c4b181d703da347a0f5c1e902d22c440638b0d0a86149c4f641e982d22c440638b0d012e2c3c28d840c83c713c43a04169818e2c3407780491616025c2cd84c5099e1344589870512c61d9c0b4853f0826174c2a28b0f13da2c542c784e103c60bcc30f8a7d03d213e44588913120a13c439c41e9809a03bc0eb870707322bf20b4c0c7012e131426787050afe03bc2cd804d0bba13cc4f640c793da031c0f48b07161a14a4284404d81de01343fc87f516222c540b4852f13d905a6077804d0fea2c543fb8b130c3e27b4179816911862424483873b161a025c3fc804903d6135427884128453161c3d1834c83d703bc02687f513da1fe404b869b07f6153a0b4c049161603bc02687f91622162c04b8d890b6901364f6809703d6174458880491616162c58b85770b6a230c484889f02d22c541148623009a100a114c097103907ae0b48b15012e27b4298852f160e2c4426284cf0e0905a607780970ff61ff438281eb162e2c3407787fb1626012458586210ffa2c442bb858b012e148c3a685b51186242444f84f107fd03be02480ef02d227b20f4c04907e5078648688c90bf103be0f08b111632025c0f487d50f961f445898b17162a131c26986a71612258c07784e713da13342c3809708262c34219819d0f4a04c467041e987f6078404b81e903d71a6c4f641e9812e) (ReplayFast.packedGroup 6 0x1c9248ac62d0d6d1c0e31b8702922718bc3af49118f4e1f5c6d9490b81ce01e2483ca3f175e04c465649058ef6194a2cac42d0c0e165446d48f78ed61e82474c6170d7a1d0469148e78b061e82472c7a90e1923663bd86970c9d228e16488a28f271e0c3c9857091a3045c45948cd822606b40e2817702b120de471883680ff03b403f48cb8b5e370a464c617005e0f9a463c2b505720aec181832a918b378c69148bd9b020272459cd2905c607340b648b185a6375a457c11702d922b60c6809c914718443ca86f8905b20b400848a1822e34a40b7489f85ca0c4415c489d874e085a083c1070bf1225e42688fd10f9072e0df83c70399045608a8571023213a208acd29039604540b746298c521802052c0a508d1225634f84e0910700bc00f486d8c2e35f242ac1ad073d214e303842d0792214601383d2908f045c17186fc8f631ec43b9484389de05e429c483d805e0ee46d4801e9073243447b48338226063c0bb8cf8903b16bc0bd853a8d3b1d3469142cd8ea20b3437d4549921a220a28fc3af07410fae1d88d7087d31ccc2d68cc484d30ecc40b410791fa2332068c7890799029605283eb07d2117c1fd8cd308ea11c4083854901a21a7401b84f702f2044c6f182690c2e35f43428061107210c4074802304b6147c03e8831106624344878855115205740ac88bd035a0b4c40e81ea9073185c6be863b1bc60ee46d484e9104920760da870505aa09ec5434269879213b4303802707aa2244486881b04d11d0e0cc85708d3b0344083847108ea0fa466983eb1bc6045c40e80610d3a0b8c3b48875118220e42748825086203a40118742904b185c01783b90fed207608b80d10a92041c1f48cd307d60fec1e484ed0c0e009c1ea8891121a21b434e876905c5200634a868a8fef007c30080650991154602e807a8a471cb439987b70766204a28fc0230862063c2a8807b1152243c41944c98c7615c21dcc02f0c2e11341f340d18a92041c1f48cd3014a0fec35d86050e6213bc068803709ee05e40898539116a22dc486890f10aa23b40ae81591b9a1b8436d82d305aa06b415f8777060e0ebc0a5c7b7073d03461fd83e9014a152408384ef0e621aec2388cd309921afc0a5840b01a203a42188c79136611646938d350b0632cc5948647197103461f483eb0a920fec0528107022e132417186bb0e621afc0a5802f003e03440328cd305ce13bc238847504f60ee46548b7f14621a1c33f82870a3e32ec145828d195e1ea459485cf102209643c0857081a303440b7414b89de11c422f83c9085a148c1e784e1112631e415f890f08a615f44548583117a0eec0a588188feb09ec5bf47ad87361a1c1cf47ab8b5e05f429e45518b5e15420f5c7b703d51e8e6a088ea8ec715fc2ec454999fa041c21683fb0c0e0f241f48549004e0f4c448890d10da206c669876304d20b8c3c7c1170ed3378c31a84e706061d9618282c9056d1d8e67e8107085a0fec30383c907d2009c1e98891121a206c669826909911c160ee811b03120ae2368c0eb035e35ca2a4c10719fa181c21683c9081e11c41f48cd3014a0fac1fd8705004e0f4c44a88fd106a1524074805d0e85152621686070792009c1e98891121a20f4436881b0da209a416c81170c6a018413d84e7049e0c1412a854902dd02f607580bc8a93117c0d680bb01ca03ac0ce80a108a615f42a482170eb20eea3a1c25b00f91cee18182b88e0b33f41f48cd307d60fec38286d08e7303ac394c1af016d1c161f483eb014a334c23a810719fa1a7423881b505aa13c438281dd15391c16278842d0aba114c5e241078c6e041c36b47038f2a0f32373c7b70d151b5e3088d7c8dab1e54335421b8f2611441e6410787d2334c05283eb08be086c67e8731020e0f7c36a82e30d7e1b9a36ac02300ba03a4277873107f61a7401b811309ee05e429c88b5116e24344878855107a212c6e68159017205040d68277057e0c1c1d7839a820f029410d8cfd0e62358c205863708e211d41f48cd307d61b5430086c90d961b5c35f82ad054a041c373c4f702f228ea083c4ef020e05bc07481bb0ae22eac4d982bf1a6a07e40ff879906b5041e074810702fa251236bc69d05aa13dc0bc8a048dab0f7c10dc3e919a60fac1fd821b0da30f2430484f1004e0f54448890d103609a4171869c84d30184134469f85760afc18382b087731b2c274421b814a1aec1f48cd308be0fec34f821b0e6213ac35f86d1077213dc65446d189d61824217802501d201740a68893112a225c48788fd11c622a441a88f1094e01ec03e86e10db616b42d7818d04aa0aec190877507760d6a35fc62f05f21d721dcc4eb014a1cc4169860907921aec1f583e908be0fec08b802709c20f5415d82bf1122225c135890d11c620f444188f10db61dd413d83b9035a05ba1dcc0bb01d606741ad8359074e0c0c1c0421b8c120fa466983eb08be0fec1dc821b01d2053408b8891121a20f40b781ad0c4309ec05d43b98c120f241f48cd308be0fec1dc8037036a009c278862107a91a6e1108287096b08f417843b9881e104434f8609079211d41f48cd3014a0fac1fd811705b20b9c01384f107aa22444498897121a243c4718883115223c40b782630d76117c34d872d0e5e1a941dc82bf0dc61dd469585fd0c2a092416882b7031207642ea83bd1031)))) (q (q (ReplayFast.packedGroup 6 0x39fe21581aa9cfb00bc22683e09cf7063c011817d09de04f203fc18f04b610c403f4e798f2a38aa73bc7410a9539d635e82eb1cbd39ce30b81aa9ce31e3430b8e2a9cdf16042ed4e5d805e3972736c05f04b6190a701c02f1c0539ae00983e49cd31d042a74e279ac6389a733c42b086200bc1f14e65835a038a0b2c06301ae059406d4e6384b63762712c7311c4939861698e5f822e0b2415a4e5d88860f8272dc02f07c9367e6cf86489a87350c0404afd82262bf272cc42f0d41395e27684f10d3939561838dd29ca7017c12d881b106201f2728c42b04b6039407c8dd908b209dc21280e29c9f1d542a74e4d860e0d5a6ecc05f1bb138f60118e3d00f5392e6bc807c9c93185c1f24e47802600540714e45822e035a721c307057138ce18382e51c65390609d82bb0ded38fe1838de58592379271ec13d109a20d271dc25b0c6a10c434b864d149a180c1f24e3980be206c41880789c6f004c00a80da9c6b13b429a4e339a6e0ae2718c2e51c5f0c1c69b82b28f8b1f14716c42b085e0f8a715c2c91bc61be22dec5bd027538a618382c90565389e22081aa9c4b1c2c2778901105614da6e9c1171ba5388e0318d8101b5388600b83e48aa704042a94e1d8c0e38741764df5806e37d270fc5970bb5387630388d711b635042688d9107a537be6f781609c3715fc3d043c3878608f41e24e198c6e1a943444e179a5a0fd269fc3b30421242e2cd85dc832701740c9890a93db34fc14089ec9c2b00dc4164e13885e0f42667c25b1bfa333a708c04307e9383e3aa82489c1b160c3cd4ded80ba039c6f64e0b85f60f02704c81b106136fe6df885a86171e041854e078bf60f92702c1bd0315380e22183e29c0304046fa817b035e21046ac81588f631e8c370430b86161ec26ffc89107ad37f61e48025104137ee6ac81609bf30a140714df78f6e1a422c7c6050b1d216667488589beb03940808df3835e02d26f8cd41049d163e3bb858e9bdf13d42a54b0b8eee2c2a6f6c1b3016937ae25d83d491cb1cbc4724de98b2e145a69ac6951a69376e30886371af9376603e8d439a86093a6e9c2e3057135fe39886bb056e0ae415d82d30dc235fc6974dcb9ad220c23d2c6950d4a1cbc3bc87a907561e943874dc98d92075a484c72f121121de43b8902903f1a4c5d48286820f1aec3028635103e041c47c88711a5e370c16982b09b8f10ac1f04dc38606017c31a8dc184b609426dfc827016936f6344868d0f4e09dc1c44dbb83620eb41c34db38f121bea6d8c7350dc936be07280b49b4f168c0a34da1836a02d26cec7bf0c6e0a143494d9b8ac2158c18a4d9580be18d40408d4304a1362e6bf86da9b1320ec44d4d838c1200941eb889b08c620ec47886e10db60c7c19080809aff223c47c4d7b8c120f5c6cb86e29aeb220447a4d73907623d26adc83b117d352602e830504ae09ec03c8d43049534d621584d89a67358c22083e29a630f54690cda30a71347e3db8d5f0d21345602383f49133226446f4cf98d4e135267ac2eb1aad33c608080a083b71df436d41d383b6158c0e9442980ce10a2673c42b07ad18c63a9863099c718d40f04ce18c6a35ea66fc6370d1917a623188f109a2236c3be85e90dc533762b781dc8aa7175c2a94cdb8a0e0fc266cc2850d21335e3cf8aae99a3024410f4ccf90e2093a1f9cd2d0a120fca666c42d07fa0f3a665c5fb0d2532a631b86a50f6e1a225edc893110d2f6603180da8f4b1fc4449891a8f3b1e942ad879c8d1f0a143db868e97af10ec66a85fb07c52ebe12c864297571abc13f868c91631aec38888b10db92ea634982910d112cd622786128d4303b43504b198a160bac6db472980ba039c3944b1381ce07640d98952961f05ec6e54b0d8efa1b8a585c69719cd2c263d987450e452c1e089818d033a2bf60bb813c95f317b4273490f8b1634cc125490d8f7e24ac2a186c692131de436e48fd84ee02e447dcd33049d1b1636287b90e45207e31a881e91db17fc15c48e38cda19a412a877506550ef66f186f91ae20ef468c48d38ef6234c46348d58c2e005c1f348d391a60eac17148d386520cb418182bb056d233e30b83e691830eec1aa888d860614a4183488b911a222a440c88d110121a644688688023230400845f991c617e2179c8e305e5208647e8820917323f445c484d91fa2132449c8fd11f51bfe48786fe911f243c476487b921e224a435c90f10f5212e487884a9037243440d422b911e08aa430c88f10c120a648488288c3b235430e482991a618722fcc8cf0bf108ae435822a802320a400848219042004240dc81b0021179e12a826b00be179c12746239a5a0fde1fb80a507f10ab6156862293a7274c40c48cd919a0732419c023106512c616984b0814f16a405341458c2205122f1c77d0bc5002e0058cf08807184420148a39bc6228a295c0eb0a552a760178d4881c31ecc0704a4d8c6a29323e9c7e90fa52a1e2428b34879f0f241e747138e2600ba1eac3c907a90f461e483d087a70f241e943d787920f5a532c3fd19e924ae69b892a913f046c44f44079a5a101a28cc0370a3129560248b0a92570b944954a3b82260582502c2b7056a0c0c169838294071dbc0eb49f184b22362428c42d0c0e2142068c6a501a1100e3ca840281a318dc06849ed84fa09224e9cc43187a1f9c623492b8f7e) (q (ReplayFast.packedGroup 6 0x325c3778ba48543045c37e42298e5a1d341fb801b1a5a08a416a839884531aec44a41ef871a104467e838b014a15142a1862f0e5a0fec17c88ed0e9a1aec1fb8cd31bba006c0238d2d05e21edc0f782290d5e09241c88ccb0d2617fc1508393056e0aec27042a1842208541d08109054233421c8c39704220854062819d057e1382114cca90f6e347434486910bfe18ec1cb8391042208a415b41ef83de0434357828f0d2123b617c87590b2b0f241fb801b008e34b41788ddb1c7e181c216859505d90e3667e838b014a15142a1862f0e821d141c6871b11da26921c6c9b7071a13c465349b789161fb460f49a58b661a2431b8697170a2eb2476c5430e8a1d0467e838b071a1c6c2788c290fb232aa1c6cd371aae1efc33e84f118522dec1b38bd4871702942a1862f05fe33f4208838d1dca1d141fb8cd30036011c1c5829b04921adc30a851a87171d143a089b707161ef438d871511da122c2788c8c91db06d43828ada871b269466982ff0eb20fdc00d80471a5a0e3414d838f8d6e376a1c6c9b707160b541788bcf09162f721c5c38f071a0e2c476868c936f16cc34486910c6618dc13b828d0d2e181c143806119860ebc3e58bae934b1ffc4068cd307ee1a44023828d050e0ecc08681ee930706fc45041ef83de12340f68a2683df16cc4d2893f091607bc4db880d13052eb634b87770d6e329c51c8cc119861e743ec8c35068604c45d64b858eee33043ce83b7186a1f64661871b0f7e1ee45ee879b06ce161c5c2828f042d36fe6b18600969320ac43a48cf80c6220a39dc51507ed0b7677080ff01fa220c043806303c600bc76b84ad05ba233c1f386030bfa358c30b83f71bae145435d87310dc223ac6a0873b0a51233e46786190c1e077a467c3e3014a1024767827b03be0b9c10f828705960b1c15087310d7e0c145a442dd895a03fc07e802f1dae078c1f083e707f6180c30b86190c1e0b740528ecf0d3e1aec39886e10a7220ac47944ad805e0f84017888300b6018c0728113157e00dc04281011dae0fec6fc88ab119e09dc6df85ad0a6a22d46c28159014a02cc256869519bf1a5c66f4dbf8f6e029466583e6919f00bc76b888300c60404042805b01ca044c55f83fb1bf2210401b80b5035a233c0ae8d85116a36fc29a48cf8202220c03180e5006e016c0178ed7010a044c55f8df9108202e422f80b5035a21c41698dd50b5a14d445b888f1dd6233a776c633049d3bae0178ed703c61a7c6d883de9bab0ecc65487b70c6a37541cf4df9806e044c6ac88b902b214d40d68dbf8b5616b469f4da78f2215c255fc037036a09ec6df81589107220c0f1c02f0036078c75f8117023633f405283f91dae05e455f81b11b4e278a55fc02f0036044400e81e31d7e0fec1f38617022e046c2028cfd014a0fe476b8179157e0f7c45e82591dd237e255fcee1036a3b7c6c288b50a7214d4398851103ba2afc23f8aca917b067445e4ee9831a064445e4ee7830a169c0ee4ee5814a3b3a771c51307ed3b8627a83f69dbf06d401b817902b13b7656f8ac509222ae25ebce7d166a00bc5848d570eee1ee43de879b0ae22f5c23984670cf606d40ee869715c90d2619d8349056537e6182877d057e0cac43c887d1a8221346c8814299ab09ec4f648fb8c6a09ec03088fb0b1527b6030824e8f8318f466a47b58f7e1f0428b41e383c623221f4c73d0d2e1adc2d685d90b690c5e00e801b1bf10b7e34b86b707d1078e01787b5005e0f9c1f080a500360fdc08b84e507be101420584090c320b7c28b87c119960a142fd8ba90b461cc41fd84f51dae210c45a88b7062e350444780611dba078a16fc5fd0bf61efc4f68ba900961adc16f4edd8c0a1df415f86e49db733a406d47b599fa0f8216fc2df0f6a1d1c3924ed9833a2a720f1c63517521a4c34482770d6e094c1d881e29daf13bc4674ed5889a10ec2b84ed39b6a306a768c6370d113b3e28a8d2d07f1346e02e8d1a9d9b03a46a44e059a0200dc089802702f238140ac885b079201741794ecb8492077c16182b49d9305f40c8813d000a044415d82e30569118613584609d8f175c10a489f9a6e227a762c81b10c538e612b8e389d8713041eb4ec185920d526e5c05d004600dc0c780e71b961ca2702c4f507e106660cc8e049b97372c03d4d7980fa35e43264e4989de392275fc02f07c113ee27d85709b9f044c09d8dcf02b13af616982b89d7717ac40d4eb9802221d275bc0611d693826704807a9d6b02e441088409a7b044c2778d3c9d670aec18383509b8b09dc6e24d07804e044c0bc8d069ccf10b430b8e669d63185c7014eaf8c2e396a756c387070a0b4c39d4eab89da0f5a754c7750c9d1a76276869c9d4f18443c486f89d4b044c09d8d2302f21d32751c11705693a260bc8e889d4320bc47a4897912e050a74fc2110192085a74ec14302263a72740c30500be3a02359c6b30cd13a760a1811111653a6e34a86971bed010612482830082089a6a5c4dd09ae1a546a54e9988560954050485d90ba058274bc2d51cc136266c483d69d2b159c0eb4e9390721c3a748c78d1c553a3e6c983d49ad735ac6f04e8d835a06c469480da9d17142c2a64e59804e3962744c5d5042d3a1e30287770b5a1cd432885331056237a742c7a90e661c3a6d8c6050eee36c2741cd29037e388a740c63504a1) (ReplayFast.packedGroup 6 0x17c361825083ef1cf42d58d8101ca044c39680c90396134c418805f004607da269c2771b0a350441c828505aa00240ae870f06f2001c3d38e1904b6092a1f4c1ad038a0b5400441f780f610ac21880d081af022c6c08023043607bc3178057083e039403f83ed014a0fec02d80150182035c2d585ad03ee185c0e583e9109e20dc03d842b07cd072e0c6819503950fa630b8d810046044c0bc8e71032a378c43683e70b7a18cc3c58e510f1107de08981790e5a13bc42188b7109634f409e82bf031a072e1dd821081af005400e805b0046022c03f811303de05e410d872d07f614ec45b884b01ae13bc69e813d057e06340e587570d7e0eec6eb821109c637a20e5c01d0e3a134a06bc1ef0c5e015c20f861707ce18bc0f78057083e185c03f817907f61cb429d88bb106e008c072842b00fa096c12b8e78811701fc08981ef02f218bc10d83ed014a1cb41fd85af103a22d445d88b7117e36146b68837109621a46e6808b01ca015c20f80d70046063c0878e7b03e20a3c30b81ad1c8e038c1f3805b08561a8206bc62f00ae107c07285af02f20fb41fd8063005e220c215844d089e12bc34b80d709de387c51640d78e7a007c27285170b46165c4f381b1062d022e03f81ef0e5a0fec40e88b51b0a37342d7811302f218bc10d83ed014a07345ec8063035a168c06e81590002022c0178883089a113c2ed8165145a033c51f84ef09ca0a4428b83e8811722dc42588bb08c60fec20f84ed07a2341c02a842b115901fe0f7821b07da029439683fb011616bc0be853b1176118c41b80d703ee073403f8bd9039e16bc0e5835d0ab107360be85af031e03b44a089370b2e39ba0e5c5af17b2018c0e781cd01ba0d741d68291141e0bfc0e5407f82fa16bc03f8e190d4a1ff42acca3f02cb25042478a2880ff01fc429816483ef035c0f7808b02fa16bc052821b01d6250428985db06ba1ff4402880b1c3215f44a389430c8a24ea06bc1ef011605f42d780a5043618bc02b841f1dca144c06b810b021a08f4147829d0eba244c1dc85db147e27e413d8e9b1951035e08b81ef0c5e015c772841f01ca022c0be83fb0e5a16bc29d88bf10d222d441c88b301ae063c0fb81f106d20dbc38742dd821200bc16e8089003d14561dd8212884b096c36b416780c23752045c21b0a2a07bc317821b07da029439683fb0ab216dc0b3841f09da009c121805500ae144c2878913022e007c44a86f101161dc43bf842508aa02323bfc77f08fe12644d147718722323c24189b081171cb42d5880510160e44215842f085a022c33746f1912a009c276872d0de216ac1c8842b085a0342378c1171bc6083c0b581bb1d460ae43788d7d084e1dc42b84895822e378c01384ed0e5a156c2ae85cf112a085c10783bb02d60c5415c48958b0a067c21783910eff26642468c6c8dd3008c0ca80e900f5059e2db816703de156437482fd12260b2408b821b07da1dfc169816d057206ec436877106291dfe10d83ed014a1cb408b886d0efe23fc439863704b21da47408e828eff1c3c3d38e190c7a144c28783050e9f09644128023032a1b5e2188d9482cf16dc2ac81ef04361b5c4898de30c2e1be43c68805100e1dfc751816702d6084415b8db906291b5e17c8de31d4516de2ac81ef0c5e086c1f680a50eae1d7435f823d045e0bf408b816d037e0ad42ff82870d1a1fec349455984360fb422ec1c108b9109e00f84270c01149e2e7821088bb0b8c45744578c2e16da1e7c55f0aca145a1ccc45d0ab2115a1cbc6970d6e2c842d6806d0d2e1adc59543938aaa157c22943918a66368c1e841db8c0a076a1c6c6031ac613ac370438b89d636941e7431d89d6369453242299cde07f210dc0a5045216ac0f7862f0e5a0fec18e8057083e0fdc6698d2d043620143fe880b1c321a4434482770c6601840bc853b147a28e445a86471be1086e0bc821b053a349c35b83de8437086c34b8a388437358c31b86010d121a3438a859b018a1d5c10d85d8863b07bc317838b045207bc317831d07ee34b41cc8391091e0e321c8c39703dd0e361fb8d2d003237746698483015a03a4075838d07260e4451c844f1aaa1ada1ccc31d07ee34b411481ef10160e641c68a388733123c1cbc179127d0e4e0fe817913c90e4604e81fd15810c761c88a26845308a405281ef0726289c2938c8c859f015c20f4229872607bc24582291472149c653422983de0e4c246847f04520e5c2d6880d10060a7431781ef07ee334c0238d2d1a4e05e450e8a3d141a02540498a2b13e627542778399063a0924167835a87330bf43a786d913fd0e5e49f8527135d0e4e51b839183de0e361fb81791a590e2e20f8229807a0fda0f7c62f0a8615140f78a37194a33f420880a5192a0e34669838b17060a4433c84f10e9a08a465284f10dad0e2e65280b3015e2b644da829d021a07e41c5438d99a6325465e848118f6123c4da8a3707ee0e340628b830d1a09ec74d8636871b3294049838b825629d2114c6970d6e32f20f7c38b014a150c31783fb19fa10441c681ef0e5a334c11482a10ea21aec1fb801b09e213845ea82d50d3d08a61148759136e0a841c8848d08fe0fdc6ee801b008e0e4c5dc8bdd12f22f1c3f28d27053a11ec04a8bdf04921bbc10f439385aa378c6ed8e3f05720c0c70e4391991a289c60f87e50262))) (q (q (ReplayFast.packedGroup 6 0x101c2df85d10baa17240d881770226042c01b83a304f602f46d48841003e35641f7815705aa12c2085c1cb1a0103362ea83a9077a340c3fc81cb0b7e17442e483d1086203b41d483a70046069c1ed810b07d2032c0668a4b069e096c6ca836314fd0fa6218894b13420cfc1a7836504b62582085c0ed0366042c4a98b130302252a1edc0ed1a02042c4cb41a781da11642b68423034e3404085894c87a3063c2ea436b86d60d8c12543cf84aa23ec13543bd8baa17442d5808b01ae03ac0d9808d006e0ef4394810b1ad2218c1e5818f12910f2e0c6817703e10ef6045808d039612f42e885d5011609ec05e88411ab200bc20383cb079e0ef43d943cf9ad2229c2ea85d101d60e9c2d588110d2a371c25543cb8baa1d141dec2d51b0d0e8e00c806700ca13ec1fb431b8a0e334a141ca611a1e08a62fe87228437358c3344205861e1dca0b3c4d102ce33f20f7c4f11861072e29f8cd3040a14fc0e585d50366174407585450a7e035c052841103de25544ae870112b5081629f85d50f66334c67e862305aa081444d8166840b217c6c341ef821a0a3c14e869083cf358c69541cb9a6e2c220b3c3fb0a39054e16481279bc61bd206bc08b03a6023628486228117340429f8cd280ff022c05881ef00fe05e4052872d07f60234215840b019f13b40138d2107a102360bc808d09da08a2046c05502f23b5c114408b8162022c03f81ef02f2029410d862f083e054c0b3808d019e185c39e83e7005e035c0f382170b46060428b855703523a4206bc0210e7a044c1dd88070766065416a8de30b7a21246c2858d07d238da067c08d03de029403f80b102f213bc114408d83de086c052807f011602c4317841f02a6059c0bc83ed07f60f6c1ec80d7011a13bc49e848d144902360bc872d0e7a023409381cb03ce0f2c2d183e905aa145c42f84e512061c3c3d380cf0d21072e3ff8807077a0a0c34841278e7a044c0bc8037024e0e9c1dd83b3036a09ec16a81591ab2221c1828380824f1cf41e781e7042e168c0c084cf0a2e049c0ee84e50b1237da046c73d079e05e4401880d03ce085c0d685a3031a06042678517024e159c3ad82bb039600dc6e78023011a20f20e5c1c507d2216c42b887310963a943528e2b060a364206bc1790e5a14ec0b28a2d116a28fc2778d85101a1fec39e81e701ae0fa20b3c1790c5e16b4514894102ca120c51f8a1f07b228b427781670ebe08f40fb8dda82cf25042418a1f0e2e1c6430086550d6e0a6c14889f9039602bc1e5415383de01fc317841f0162022c08981790436029439683fb0b56165c29d88b5116e361442581530046059c1028d5d0bb2155c2bf85170e2e08a427786170b7a06547154229927a28942418a1a840b044c0bc880b101e08340d68159006e0fa439e84ef127a28bc2478a2482cf165c0898179031a160409e813b0bb213bc15d88050c2e1cf43ad851682a707bc03f817907f61cb42d5853b116a361410d85970c5e107c058808b02260fb4052802f02a6233c01b8159035a059c10685810bb21ff406b4167901e0bfc3b0845682a718bc0f7841f005e01fc0bc83fb0e5a16ac29d88b51a82361410d85970162022c08983ed014a0f646ae87fd101e035c7118063035a0fa411480dd02b2026c13b80071a1e095477640d79a823614089803702ba056416981ad036a0e8c13b81668163022c03f811303de05e4317821b07da029439683fb01ca015c20f80d7006e054c13b828f021212b4049842b089e08142d585970402357429d88b5117636146a08d6d02ba056476f84a705a602c46ea4205806e044c0bc81f7040a056416ec85b104e099e03080b4840b06b40da8d3e83ef16b435b8697147d054e01b811302f21cb40a985ad0a7622d46c2815d02b20b4c0d681b503ee27e40598a2883ef165c10585d90746155c3da415382a607dc3fe880b0d2107de0bc81f7036a09ec4ee41f7876608440fb8d271bed07de0bc80930959054e01b811302f21cb40d685a302b2361445a88430e7a145c2b484e503ba0b7414e8df681af07bc03f8057043618bc20f808b02f20fb405283fb1b0203dc01180d70d8222d445b8d851a82212c0a980e3038a08040ff83e90e32072c2d681f71a7a0aec15f8266839727e4507836d1485054e1fd862f03de086c05283ed00fe022c02b841f01ae1b0445b884b116a3604011811302f203240e585ad09c604f409d84ef0636248c4f389d7040a156417c8a0702a6017c40d431b80ae165c10582070bb2134c4e6857f0636276a271c0c91b02015c0bc818d032a138c2cb820b0bb2134c2bf84ef0eae282c51987190f9a28d2271ce9f05fe138a269c62f083e185c2cb85d90f2e38aa0e5c8b7109622d4011811302f21cb42db818d032a072c1dd87fd100a134c0bc84ef1a7a0aec50589e3146a0d541b783068d8305e4396884303ee14ea2dbc023022605e439688b5116e212c09e84ef09a7134c39e455983de086c03f81790b5a244c4f38a0f0e3a281c1b4828489c73a7c27185ad1226279c4eb871d0e3206545038a4306fa0eba271c1cb101a275c4e8848b13b1099e07181ad07d2002438b871d0e8e34e411382b31aa2005c1248dc304ce087a0fbcd810b5a05e439686170e7a07dc07185a3038a0fa428b82d510b6217c36084e510e6240c300801f0e1e18cc3d38e1904b6) (ReplayFast.packedGroup 6 0x1cbc17980271d5d04be0f983df1d5e129c26986970c6a1cbc3bb86491432317c49788d7025e206a0f9c3c9004e20b444d88511bb61cbc2788c5e83e3018408981a707f633f41e48027105a226c20688531bb6182427883d480230f240138010832f13940cb85d303a602f41d681f10d7a1d040d785ab02ee09ec0fa885b1b0a35644398863110e07cc0c88283070e1e9c39282db05b90a0e16486bd05a60acc44685c283eb37346c384f505a61c9a0f8c1970ba606bc05e85ab03e21e9c3df83ad0506039c089802302ee063c0fa886510d2213448f883315fa04ec36c87f28507065c2e981f10f7e074c3dc81af0b8e02f417784ab050611243cd817713d512ae1d683c319ad0a0e17787bf03a61ee40d7827b05061a9c33e879b152d0a0e13d82ef03a60eb40d782830f362abc54b8267051a08bc143428384f6069c31b826b0cda358c1e4826b0226009c278806105e61bfc427883f160e37d405041f1832e02f40f8828305df1dd43bb87790d4e112427c41f1832e174c2d584ab01ce06bc0bb818f03e2218c6c28d8705a60bba25fc18f03e112ae0cb85d30b5613d4252c0e7035e05dc0c788231b990a0e0cb85d3017a0a0c2a081af1a6e24ac39283ad03a60b6c13d817705bb277413389e08507065c2e981af0b8e02f4141874b05ba18dc31d879b0d8e0eb40e9827b155e099c54b42dd832e0a0c3a585d3017a129416e8692894b065c141874b0ba602f425f868b05bb13940d783ad03a6099c0bb89e084cf0a341e34197817a0b740cb853f0a8a099c53080a5081e2ea435b868884cf02f416e84ab0eee065c29f85450d8a0fec34b85ab0ab233f42528267095e03ac05785cb0f3613c45c0867d1969099e1fd82668ab30b740cb842d19f912ae16e81970a8a14fc35e872309561efa27fc42d119112ae29f83fb19fa0fdc00d8853112210ee6a08768832f02f416e8697034e16ac28383ed032e10c402e80e90956229c6b480b7036a13920cbccdb09ca141c27f8e5b0bfa00bc1f0843b0b32354c00d84e9017a39f42ef8047007a006430785fb05ba3abc3bb84d30d2e152c3a58d5101fe065c2b787b917ae15643ce819d04ca026a2acc773061e096413d80610c6a190a0cbc7770f3615c40cb8d550aa329dc65a812b148914ee34b887b09a222a446d84ab01ca027404f819d04aa241227fc2dd0a0e0fb426983f70032004c66d8471085a02f434b85ab09fe12ac07280eb0b96114c04e809f033a09542a5874109c613c415f85e889ff22ac26884e31ced129605e85ab04ce129227dc25500c209ac13d8305121d0c261e4805d01d237f4217802511563ad4255827710010b7616e84e483330c240cc44e58f7e24ac2a086c685bb044c0d382dd08be336c67e85c307f60f24013860909e20f5425ec8910797018440d42dd9a6e18dc30084bd1ac502f604581a70ba2175416e80bd0b56023407587b702ee06bc6b38ca904ee09f422f80bb00c235a4256886309ea07c41fb818d031e06440098019007a09ac27d42dd85ba022a08cc11909fd0b762e882dd085a33f42e882dd061710b425342dd8ba20b741e583ed061635a40d385d5011a12d6030873887970c2c6b480bd0ba217542d58cfd07f6069c0758853014a21ec45484af00c23a6c13b8df301190c2e2e8889106160fec4298cfc8617229c44885d10baa03ac16e80bd0f6e16ac1f684ab0d2a12d41d8830b09c61d343c68810861722442ea85d101d620c41f985ab114e0b741f684ab017a018425a83b109ca134c34a88d710c616fc2e4802f1cb603ac3db85fb0bfa12c4185827d0c6a194412a808d07ee0e8c0d7803d079613ee086809a89cb1a542e882dd07da069c2ea80eb017a1edc3ba86470c8220443a684e31cb623f425844e3804e13c41ed44b581d620c41f984d30f6e018434a88d71122069c31a825919c223f425a44d38c0a181c75744b58eea1df47578de3004e0f6c34e84b18bf61a2a256c6d11b990fb622f83f085bb02f43db85d10baa16ac27a853f07da129c04580eb07d220c445382dd07e7063c011855085bb069c075802f07ca12b422f83f3199637340d7827705b912b62fd80eb09561a54345840704ee37340d7857287d336141f444a7885610c475f43ed8a8217442ea85ab011613d41f6886501d6009c04681771b9a06bc42d81f108c606441ed84f103950fb66ac83e99b9a02321eecda90c020f7400f43db8c0e10b41eb43d199fa3aba133c8ab09a2214a05ec0bd0ba217541e8808b011a03ac0d981a705aa361c42d882704f6099a1e8c5070aed081635e8d2283971e340a940bd839602f468040d78c761ebc3c086c904090336198866a817b16ac2ea85d1017a033406b43bd904e219a0d3c0370119035e07581b3011a05dc01b81f50c3e218a066c0bd039617442ea845f1a0203ac0d980d707ea385c01e81771272278414c810c817b072c2e885d5017a117c68080eb0366035c66d83f51c2e00f4023817705aa24e44ef84b5021902f62ea83a9039617441de8d030c0a033405e81a7085a13c401383d7112235a468080eb036618820d3c1cb1d7d066e032819b0146007c01983ce817b03342ea83a9077a340c0e585bf0ba217240d3802f0179069e22984f10ada108c68081b303b22b2a05ec0cd0baa0ea41de87f90f0220240e5843b017a042e02583e4817b)) (q (ReplayFast.packedGroup 6 0xfdc23885170e421a4a3a8c50d19a514560ce85148e9b13bc739473b9a5a1cea3a4c1b502b11d1e1fe88528e531d3400a854e8dd3017437447278e9a231238ec74d02a51b660ce818d02ee2c1c36c813a8e33067410b47178b6a06fa389c0a1013a095438988990c991c061fd85350a6605e43988ee48da70fec7728cd3063613d469e86d310851bd600a874d07622062378c02f03c6010c00f4655804637622b1c72119a5149612d8b2083cb149400a415583ca1c6c5de87150ede1b4461b862302aa195455741e58ede075c2cd85a9187a079410a876f0da2075c2d285a90b3630f40f28aaf184e158c621867d16ba02cc66941e5955e079450945638ede075c2d28c270b3630f424585a90ac61554080821103521f8419b8a13173e04c461746d18b42075c38c46c78d8e26144c387e113151b1e36387ed0fca270a363c9b90fc626f2362c9bf0fda27122edc5db00291b0624e848b131e02944cb431f804a18241ea846311e221ec45b889b10761aec77087310d821b6c37080e5063e0c8403c46c18e621aec27585331b06076c2d5842b0d4e136a34ec03d0b8119562d487048ca709dc31a89ec8c830fec2158e1d088518be6a88d0e8ad318ec3dc881e897733fc25d8dc28acf366c28b85670ad20c5230fc3031b1e0c1a2f4c63504b2338424b864a8bbf1e9c3db82d519ed175627b82d51d09174e24c85348ba3018c142847901b9172e1e4802705e517260198d2d022617241e480271d6d172667e8b348b8f010c5ec45c18a0e0fda2dfc76d0f060e522dec04301b90146028805701b916de68c86f68b131e541ca457789e21e7c5c045738cda19bc3cf86108ab3044c008454585e6213a2a0c4131ce514fe30481968a771314680434386860ccc15b414f85760afc717408b9796053c63e4015802a022a28fc7a70f52336225fc3fb1a01129e02f802302261bfa252c57d08b1119e0e2851e88531a5c12d8428886f008c08982bf032a225c68b4429886218143bb8652872b184469143119a6e1c8c6ab87490d990a0e6a88e5a840f0afc68b41d5886e119c31e84288247048c41041bd882639720ccc4131d61065e2098e0283170c146e9412f8f4e1ea42858cf4802b005404640c585d60e5205ec6090db5005600a82830b5602f425285d3085e0f24011805d025e044c0d38de30c1213c476140bd802a0f24141802300ba044c0d385ab017a3b1425f40bd802a0a0c011812f0d72065c05e85d3085e03146f1872f0c1213c43708d9707ad031600a82830ba610bc074819709ea017409785ff0226069c05e818b0332129c06241998ba610bc2e5854507e2075450d893b026e081c4e740c58ba6172c1fb803d085e03a44a28a231a4e03140ea868c83170f2401181291c1100560978cfd0bfa06ac1f28013002e00542be8283004601740978113032e069c05e85ab1bc61b2c364872f07ee0fd427a85970a82117c2348471094a03a42b8853b037a0664188818b0ef21e7c10389c68a771ea413d81d7126a3ad2253c72f1bc50a0e09785fd050633f472d4283825e044c0cb81a7017a0a0c25384f9804e0f2403082f2894f009c1e486b90bfa17fc08988f11bc61cbc30484f10db61dd43bc806104d6206c33883bd9122339a141c12f1bc6181c013812f0d72065c05e872f09e21ddc36d88eb11e2361423183db0ba6103418484f51b9907d60c481dc825f065c0d380bd0b5604bc2a2854105060ef41f683f707e2004c00c801b008e11c429f81f50f520b5425385cb096a181c34b842d08a614ec271875105e22f2c33d8bcc896b18dc30086270c221d6427882fd05f2375c5cc41f5817a065c097854107ee006c0fa86370c02189c27c861083eb02f40cb812f0a8a0a0c1de854107ee004c00d853f004e0f241f68113034e018431a86ff104220fc46d84b5161607d229fc3d107ca189c27cc75909cb0bf417c82b4877b04bc2a0854506110a0e09785410a8a0a0c184c46907e10a0e02e812f0a8215140d385ab07da0a0c39c83bd097d0a0e14185c10b9604bc2a2854107da03a402e8113034e02f42d588351082236c05b81b507ee0fc40098019003611c42748e3b0c6e07c43e283090dd21eec0cc8570825f16ac097805d0046139441a886509f212fc2e980e900fa10c421781f0897f06bc0bb80e7097d13e6097802300ba044c0d3825b03e20f2440d88491122376c30484f107ae10bc03b8afd0ba513960978283804601740898197034e02f42d588211bfa17ac2fa81f104b60a0c2e984691a8e1292141c05d01d210c434b8d7883e318dc6df412f8226065c0f882830792009c097819705aa06d40d3806105e6216c6f744ab84f60e1a253c1b501d605dc1d68d6f1bc10b763088600825f0fec097428399fa0b5405e87a90b562cd475784d30d761cbc3bb82830fde1fcc34b83ad0ba50a0e089891712363614477858d0db604c436e41f18226065c0d380bd00c207c414183df1d5e00bc1f084d30c6a1aec39787770856110c34b864911b623bc36d86dd027204c44928820850707c42a584f500c2044c0cb81a7017a0f24013801105e6237c479885b1b9a174c0fa86bb0e5e182427886e114620afc094819d14e507d66ed86071cce1a5c31a82ed03e70b240ce83af1a9904be0f8854b09ea01840898197034e02f409785d302ee37344908a1910b6) (ReplayFast.packedGroup 6 0x18dc23c868c81b3036460d848308f2308a06cc4a10936123c038cc0f014a305a025c6a90c6e01c41d5830500960364147828d0516025c12b81e50ae6060c5f9849b17ed15ce18283ab048208fc227857304c600540a8841f07fa366c5f84573891a128c24f8c2309d302946094263987212842478c11014a30820f2c305075618dc3a1897b0d8a366c0c181519aba005206cc04b00e20eac13d8241047e08f411680d904c60a5414980e912d90366025807104f61aa40a880d904ae03a44af40d9860a09ec0f28b4712d6128c24d848f01b22d042cf8b4283cb09ec31b87fb030615bc2ae844f1bb61de42bb4151809601c418283ab04f61aa414c8aed167e095c6cd87fb0aba0792025c071075609ec025829902060a3c14a825715d9012e0388305075609ec0308151051a0a2c025844904ae0134077824b036a1e9c09f88850709012e31b86a9060a0eac337866d03062c0412b80a10b0e15cc3b384690095060e337876b062a15742b9415180e20c141d5827b00c21aa431b8241047e08f41168151053e25b412a82630496350443c818316a201cc19487750ef20f320c1c6a916b2090411e86670cca2d7428d87e10fb62d5c5ad875f00290546038830504f61aa41e1829302a2095c57587fb0306065452941518c6e11240508209103901c6354826100e213a40a884490206176c337415189d201c431b82610d5209ec34681510cde19b43cc84b10b4a07942edc29f068e02820f2c0ff053216cc1d685da82a318dc354827b04c21b54274868d02a201c422881e501ca03fc14c88330b660eb45af87bd0bb7176c5ab41e5853e0edc0d985b301d6253c4b7880503c913a60a880710c6e098435486d504f6090411e828f051a1c6400a87350ec2200427480eb08c2113c6b084eb1975200636a8735089213bc23083ad18591c6614786a910020a34147863704c21aa436a871909d1054603886370d521e9c3458ba9051e0a340a886c510121c660758718901311244084151802a1664403835d08d101c631b82610d521b5413d8151051e0a3403880e909d21e9c5d486c5002a16642ec8d5d0f3219ba362c6c50faa1f5c4c246c593721f644c344e9851a0a3c3548637048208f43a188090d8e1b143438867137226a43f5847f138226743ac871509d1219e120823d0fd21fb44dd89a70eb21c5424086010cc6266a404c28f048208f400a87350ec220244e086871ac226ac240899e8e8726344c386871302122c240898512fe15a66b0801480e311a403844e98cc6180203ac91100ea31043ea8c3a80eb1f443e78c3880e318dc35486890c6e098435486d510ca182401283c902a20a34147827b00c2090411e822d00e215a43de80750ec21c543688015034e137426d83fb085610d422283d3112235a440d8ded0222085c274874280eb054431b82610d521b5414780750e6a005420684dc80eb01c43de86370d5209844328151051a1b544338074818b142c0624867835a1cec0ee818903020d441ab82bb0eea219c434c40d19b5219e3048025079213bc70286e51b2e33ba03ac28f051a1cec0da895b155a2a0c4348075002a2b1c2628e0490cb11046b1866c80e30544146828f0c6e098435486d5048208f43ac86bb0e5e2194038886703ae16a42cd821490d32b843f68ae290cf1b543b787670cd619bc1a98d6308560aec01284f11af61f8c659407190ca262458a8c41184a01c40568a6b155a07f42d48c3b03ae1f843b38c4690cb039c1d6898882a318dc35481510ec5218e2d481d68ec711a434641518c6e098435486d504f60184120823d01d21a3422f88330d1616943dc88630ec61c6c38a86d10ec200540d38d1b108221945c18b370c02358c6fe81510e75219631b86a90b660edc43287ed0fca2e4430086631ac610bc5b7486596b212740528b4e90c71cd400a883d05320edc2d9896e907b20f45ab87e716b120f63f587e9170d1d8e4b98b8f05322d6c3f687e317122e543b180149067090411e87a90eb21cbc4b98b8f172e0a642d28b5b03ae1f8c3b38b94904704141db829e903f1e7c6ed481d90221a322cfc59f00291b5630886d49023029426f480f954a2b343f68ace901b06d46db480b836a1cea362c80b051e0a3414886c51319202e5c68977053a0a645c987ed16bd2026120823d0ec21cd44e4828f172d0cfe337833f0141201e00a84611aba1122402c5a90b4e1a42401c1d70e75200622487ff89be029426d40d9860a1ff43fd80650312060c06a80d904f625bc24784a116e602945b247fd92fa123c2508c01014a2fea3fdc637062a1dac3b784b10cd51fe601b8da08f8b065452d47bb8c761a2a3daca6f18ee04ac51047af8ece1e842aa81d68f171c142d385a90d251e2669b82278c3e0ae202dc05b008e089a3c0c0190026027c0fc80a28eff06d413d8a8e80b70b9c02d82e08ee3176400a405b844a0fdc27a803705a606d402d877110b628ea3b8c27b00c218d42318873104e33542c580b504aa096412d80e5091203ac0ce8853005e026a02dc77105d200dc11283f709ea06d4169811302c2361445a885b104e21cc00e805b04f6162c3b480b508be122468a8cfd0e62210a3b8c1b5044a0fdc27a803705a61dc468a845f0b1621040898dfa8ee313d416983fb0eb7044c4298d9302c11596218842d1105157e31e85650abe))))) (q (q (q (ReplayFast.packedGroup 6 0x8244af848309b50d0e02583ab0cce10c4153c6b1104508b6024806f00960a3c148827f0c6a018411683ab06860a9c0c6866704b6008c1278875102a01e4040852b09650a9e1a18017045a0eac13f8061009618d43418291051a0a3c024806f01a6096c127887110ea350409f84d1108a235c44282af054e0d8c1818117036a1fe46de852b05aa342c26c436387560d5c1b186030c0e0f9a1b1c7750c6a018412d824f1a82235c32186510d2e0d8a157c76f0d890a9e21586350c360abc153860106b6180c686461b88560d5c1a887750b0619443cd86030dd50d0e11683ab009618d413f828d051e01bc1a185290ed23354181825b0cce02841ab87671c190d0e11681ed009621c4268834304b6199c0258049051e0a3403780a1052213a42b482168ac733740eb44e98856110c303802707a60f5c1fd84ed002a13721a1c22d04fe0a44146828f03da0d0c43a881500c20124025820d031a199c0118079010203a4259c42b06c710cc20284d8868708b41d58291051a07b403785a90686075c3b7876706ae07f41b187ed0fc62cb21a1c5a9045a0eac13f804b051a01bc3dc834303ba1cea1a1c55d031206041ab83510f360b22116c27f00c2012c31a828d051e01bc3d3822d14aa01344b1824f015a04fc53e88850b5207741c3818505aa34dc756422d85220a3414781ed009201bc025825904b6067405080d5045a085c26283f4845b15a40f241ed809201bc02583ad045a0a3c146829104fe0d0c252825903da0d740f241ed83660eb40378073047a12cc554895103da2782259c5a903a607642b78802894b06cc02681d314f90d0e12d80e712c508b61d6806f00960d0c57683c30d620a7c12d822c878716cc1ae8b5686870124037804b05320d0c1e185550ab615740eb825b12be039c239c0df028e1cea1e1c34300960a6c0ba8299009201bc11e84db09ba0d9c22d84130b62096c579434380960a6c0ba83c3053201240378073047a1374206804b053605d414c804900de0f0c039823d0b622bcc5c386470d1a2e2c2ff834701a60d0a11ec90b002901ce22381a301410126037804b0cf61a1c0398049053e08f41db817508d108f6039868700de012c3bd8259060a2bdc57587670f42157418a404980e61a1c33d806f009608b412d829900962bd40248697075a0412116c10301fe05d634b85b306ba2e1a06cc4310a4901ce13d847880df012c14a8297052608b4037817500e6097c13d877b060a08f42378697130e310c06c833b8ece239a11ec1e509b6190426e417580de08b41458293052e0a540258241047a08d45ac8b57107a1a5c3f08b5b16ba1d9c0ba833b09b6160c3d0834b069e2ccc52e813716a90cee23684a903ae1c520bac6ed0c361d843cd84130b06137a039c06f045a0a4c14b8295009609ec0ba86c700e611bc34b8c39093e13a2039c175052a0a2c039827b009618d4037822d05260a5c12a8d0103ca0fec26d842b06ce0cec21f868d0c0e33fc2fd84d111b619443bb8e2a86cf18f4346433b84f634040258295052e0a4c116806f03ca1d0c26d4175852a0a2c13d804b00de08b4149829702ea1a34680863d03ca136c2c1874283cb1a5c4c38c23091a30e20bac46f08e610c434b8175183501ce025823504e901be116828b05260a5c025806f00e6097c3bd811f16ba310c13d869708dd047e3b38e1a80e70a2c1498297052a012c11a827508f209ec5ac896d0d2e12cc039406f809618d4116828b05260a5412a87a703ca018466a827b10e204fc4968b5312da221405680a9070a2a24182825f01ce07f452e89f700de047c41041e585160a540f280630b790796116828b05260a5c025833b08621a5c0f28c1a8677012c31a853b067501ce5a8864500e62d741a78a5c867734041fd822d05160a4c14b82550096334c202868d0c0e10cc67f863b1836134436888db183a1f6c328422d85160a5c14a825500960eb41d5825f0c6a017c116827b06c20d9c128887109a2224c19d801508f2037c68081bf07f6175467f868d0c7a101421884a50d2e158c5e5433b875608b41b083ad05260a5c14a833b069e085a19dc75f0676085a3afc75f180e1f8c604475f8fca1fb460547198b52169406f455f87560eb43b3834f03ae16a4109422d87560eb414982950ebe1d9c1a7822d0e32075a116c3ab0ebe0cf411687e90fda0a2c2af8b89168a1c6c1af8b368abf1ef41d5875f06960cf43b3804b051600542bf879b0d7a39d415b82b30036157c6d4475f845a1fa43f187ed07560eb41458241047a2e2c5ca80150ebe1c6c59d836906be2a5c5a581fd066a27f2116c04b075618d412a825f00be093c6a088d705160a5c14a8971045a20245c888010fca075c2cd8b86901309543ba834f0c9e01cc52f480180960eac31a825504be017c1278d4111ae293414b828b17221ddc47489fb02f239d2116c3ab05160a5c025823d045a1dbc3b687670f722d1c5c8835f0eee2ce416482b705e2045a3fdc25b03390d8e1d68b0316620d8c3f28a8103fa2caa3a1c45b08091c662d4859b04251b163b383568d53018c6764667875a0eac0ce45e1996e04c452345db88920cfa2bbc6370daa1cbc3ed84a10aee02946324577868e0284331851a8ae7090411e87350ec230ea1aec0150bc215541ae41e5802a05446b084770d21012e025827f0d52) (q (ReplayFast.packedGroup 6 0x1d04571412399fa0e4c346806f0042114c2b5811f83ae040e02585c081f702340da827b0c7a1a0c31b8a95170e16a40ee84850aba2d9c2298cfc80df02b4010869101de01bc27a8ed10d1217fc14382330442345403f87250f520b7c5f580f785aa0232077c6971da102b60a88569012f165c037c0210d220fdc025c047050d01261fb83f509ea01fa010c02100920eb407f80ef04be199c06a80fb00de0e9c10b81510b2e0fda024c02101de097c04b827b00de012402580ad05360a4414e83c316be25b40ce87a901f6035407b8b53091a0fdc5ab859702a103de2cf864116ad02b634b80f716b20a3c4c380eb033a03ec056859f042d02b634b89871846079405681510b3a2aaa07bc28d02ea0eda077c021012e018413d804b0c6a01bc34b83ab0ef60964182864319aa18143038d41077221e446b832911b20644215811e81a706240a382ea812f008403180f304fe11e42de40218096034c12d827f00de10c434b80490c6a008407680ef1a82235c46c864f076e025c14b84790d21025e21880970fca1f345978b2300da0052077c05f0c6a3a04128824f076e0d841bb8097052e311206fc607149a236c26884bf0299008602f804b04b601bc2188697004200947258a4c8043008402580d304b609fc037804901be03bc34884b1014a0f92010c05f009618d412d806f0862008403e883110763504470825108521b0a077c29b052e0a7404b836d12d1037e025863504b601bc218865481a701bc074804b0862008c054c63504f6398a037c4690d6201240258691051a0a2c03783ab04b203ba037c0df0152012c35880490d2218d4145828d020601bc06986070886096c0778cd5075a03dc43840d381be1ac4024869105160a34081806f0096034c077825b08860f2427480271122226c2318d4111e214a4181823d0ed207b4278819d06a20414091423d80c2044470a811683db0124037804b01be040c3588691051a0a2c06980ef04b613a44488d41015213143b481230b6215ca091c40d0151034e02486b101be02a426287d3075a012c348863505160a34081806f01ee21c42948cd50606096c22184e90cce118c069835706a223c43b48775057613c437240f7898a18d4348827708561344274825b0966085a054c04900de1ac43488061009618d4145828d04ee037c081842b09ba03dc221825b004603bc66a8dd9075a0eac43888751a8212cc40a88d7010202a432687e30ca102a607785eb0c0a0b241ad87750c9e1f5c5938afb0152048a07bc0df0afa0054025863505160a34215804900de181c01384ed07ae224426884631a82236c478852919aa0bb4181825b020a0d4433380f70339041615d8db1059103de07b801482071ac414784b70d21037e024806f0096037c14c8295020604141d6825b0949047e025877b075618d413d8259060a33546a0887906520634323829305162cfc47b8b5c81bf11a406f40fb84be028206fc04900de1ac40258691047e1364146828b002a037c05086670b0203bc12c819d01ef06cc2ee817d0b3a278206fc04900de012c31a83fb04b6335443884d119fe1012057ce7505d61d84392406f8d6209fc23786908093012408f827701be15542ad855d03ae03dc03785cd04f603ec239406f81be03dc2c080af03da01bc025843104b6295c58e812b13dd03de05781ed023e0124037804b01ee1a5c2188525053a096c58d8965091a2c7a07bc23f04f603ea06fc0af03da047c13b804900de012c13d825b047a03dc06f8719054e10c458d8965091a1dc458f42a78d6208fc101829e847f1ac426d423d809607b412d811f04f602bc024806f075a08f411f85b30d6203ec26d423f963e2c4421882990536136a057c1ed023e09dc024806f009602bc1d6823f0b660d74153845906ce0a6c12d8b10854f012c0f6823f015e0d742d9806f0b0a096c0c78a58847f02bc0f6811f04ee012402586b104f6096c02f8d0106ce0fec11f843f031e344a11fc04b03da116c08f827b045b101468040af83da047c13b806f009608b4057855b0ad61dbc3b38459054e096c3bd8305160908b608f827b01ed02be0f6811f04ee0124037804b045a08fc14f83b70ef609745928967015e037c0fd87c4847f07b408f827700961ac433a839904f6340438c83d903ae343a116c1ed023e09dc037804b0b061e6c3d083b7054e0a7c1cc867510d907b608f8277009201bc025827b00c603cc06f80dd0e32004c69480d5013e199c0c08585028e06741b181fb0ef6186c58b411f809201bc02581ed045a0d0c08f833b01fe035422386970ad2191412c83b7055e0a7c10986750b52075c11f835b0d8a1ddc16446c596ee25d42468b8a847f160c3cd86bd047e25b44b786010fd61bb44b9423f8d7a090411f864116e61804244861716ca107c2e046418b5a1702223c447054e1dec12c86408677012c037804903da08b41a1811f0d8a0a9c3bd825d06762bda362c04b00de01240f6822d0686047c34b856904b619165788af515e60a74246895e823f191c08f86970862191208fc6b1020a136c153811f0ef6097457b464781fe0282322caef16de096c14e80a0868708b40f6806f009618d41b1834308561614259877b0c832bdc30dc7670f4112ce0c6819d00be008c6a1436384b21fea1a1c22d03da01240378af115de0d0c57682990536) (ReplayFast.packedGroup 6 0x224055808500ce007400c827b009e1a5c2168b8707ea0a1c1fb8049081233f41108cc505be1cd435e87250f7a1434412404f810a00640378021011202ac02780a104f619bc2c887990f0e061424084930c6e2dcc62c866d050e015c3398d630442107c5e8808d05aa17020c2c0190c6e0fdc02486890b42331407dc73507450216027802100de022405580a3002600bc04285650b2213c46568481191d0216010806f011202ac017827b18fe2db434b80ef0d06100c2788c74809f00840378089015606740758095021a02440428029009e027a055c0e9012a0424027c04f00ae0fd204ac9b9134e12044cd408981120c1407d408981560254044869700de09ac230866f01420eb40758347130903ee055809501121a5c03787fd01f609ac19f40fb80c209ec31b806f030609541258d4110f202ec10383cc81771dac18a855d103d02ae04a80890d2e02ac0528b348157022405280bb092603ec6338687015503ee01087d70f9e1f246088c6318ca0bfc1e383c103fe0ccc55b837917f502ee052809501121a5c31b845f00de313c1fe8475034e02340da8ac309f607d477381d303fe19b45ff8781183217f41af85c1096a36d204ac0890d2e01bc01080e9012a266c08482310486015c627805307fa023434e82d505e22f22029cd6300a5025607480890d2e00840378493085e358c02980a51321014e084805300ae0f8a044c0890f5207b46634089804206143438cc7050e088407d8be080df01bc2cf8095017602240f6c6870309022605d809500de167c6638089030b09ec5c34089817601bc2cf80950f5203ec5f08021011103ee1be837315be301c2d381f50e7502ee04a806f0b3e008434b80bb0f5203ec3438287046208845f282d5030a113c0528c6707fa02320c2c0e9021226fa07dc0bb0d2e01bc2cf809504f61ea45c685a503ae1db43b384a91716184430587e30fb62d5c5c482ff0eb1033619980cc81771a5c31b809500de167c01080a5017603ec091c6371a1e14bc30a83fd0d3a141c18840fb98ce36b41338c6481771a5c22f80a50d0e02ec29783fd015502ee34b80210d3a170405584a104f625bc08485c8815709ec5b2409580de117c2d680950b4a029404681b501761a5c3f0849d01f6075c2e1827b015503ee0da856f0ece077455d40bb8b5a01bc21180950b4a02340da86810d0e008407d80bb03ae156c2b7876708b2114c0ee8ae50eee0f4205dc08d036a1a742e0801b0176016c0fa81dd0aba114c69b82b905b618ba07dc5ad00de117c21180950b4a023405286870246075c2e0818503ba157413d8b67093e03ec2e44185836a1a1c05d4123836a1694343856f03ba02ee13d8a94812b09ec0378095014a12743f684a30faa16b42d98995182a07fc55e81b5011902ae24e84a30d2e02ec42084d103d902562d680950f762e4c3d487cb0fa22e445c7868b0b0602ac3a040958b5a01bc0108685012a1ea409185a7011a1a7428381f51dce34dc6878311043a0ada091c0950fa21f2c3ec87a90b5a008458c81b515562b94571874b07820ccc551837301122a82056c3c10339025603785ad0b66008423a80a5011a31ac0da849f15ce27140fa81ff181a31141af8beb01130884143406f80de02b404a86970c6e048c13d868d011206141128c0105161c6c11f8bd106e22b32145cc9b0fb63274133c6631a1d08fe31b8d0918021c5438d860117a21994331835f193a30843bc82ff04ce07fc4d3852b0571089634b84a3093a202c05d884109a2170c0f6c51d0a5d061605680950d2e18dc091806f0d1a02243de81851a121a5c6878d3705d6198c75181ed193a1f8c3bc832f184107b62d985ad0fc2128c3f681ed163106160da81f5159a1f84687866315a502263de87b90d2e0084245848f090e1cec0da818503ea255c55b8057021210f4228808f011236a4025801e830b1cec0da87bd004206144ab8d370e0a0ba414341858e761ef4010804b009217040ba87350b8505d60da86370042318c570805703ba074c0ff818518760eac687860b19e5048e04a86970c6e01bc056842b0042048c0ba848b091e121c0468d2d1c2e3b8439980491dc626ec0eb80570eda0424300844f071618420f6c9ad03fe309a0bac08d1a5a16b43998049193505362d08622824706d416a8123029a16a42d0880f15360bdc178822507ed05360da81d70ade1d9c0ee8ad30fc22b32091c2d5036a1a5c31b848b0d1a05340eb856f03ba048a0a6c2d5036a16a4091c69b153d047e69b82eb022e0ae207dc45908aa14ba04ac0ad012a32642d6806f0042023413d81b516ea047c5674095815a02542d680fb0e7634b43998049198903ee03780ad04f602542d68b870d0600840da8adf0b5207742b7855d0ada06240c3818503ae03ec2298d0f1a6e0f7415c82db05d21864307803d049103ee68487351a6e0ae438d8cc4812b01bc0568021011a03ec3468095023f16a40ee856f023d025609180ad00de03ec346808d036a008456f8485091a2ae44ac840f0822042404a814d15ca198c3008d3705aa1a6c550414d8eea1f943ee866b15562b8c30a82ff0092011c1244123815a01bc07d868d0042048c68a8286824702340da80ad19fa0e4c0918adf03ba15742b68452824733f41c980ad00de03ec04681b50246156c2ae858303ae077457287770fba))) (q (q (ReplayFast.packedGroup 6 0x6040c380870146196c28d407184f606d43bf847f152501be2d4856280330084015804b009e022c03887a9010a19ec33f806f00320232037c06f085e06aa037c61307fa09ec5b54019811600ac0258021009e02143d4807100320fdc01b806e803319fc33d845f00260064019803d1a5a38b40da84fb04f6027c0518a99098607e2045c085004200ac025804f0a35021e39d80130b82044c2d68ee109da05e429a872b02b10216010802b0096013c3088d6304f6021404380130b820fd427883fd0cfe2d8a043c0850e7606d402580210056013c6b1842f0c22196c04383f519b6006401e84f10b5a0ff404f8ab518ba04341004087810a1cec0da80210056012c0278d63085e09ec308865708be11d433d867f02462a2c5b48ee703ba1de40cd4085804200ac025804f1ac609ec3d480710cf619fc5b5849107fa00545c6407187ea0fc470b803300df13d40da8084809f10c421686b7005e102431283e2809700ac010804b009e1adc11982450c5a18946ef83f507e2385c1f1803309ea06d403780150a0e0b54178875b178612145e4406f87fa05e450b404f8042012c03883f507e2385c01984f5036a0214027806f0f4e048a042c1130f520b540b0885f12061c3c3978dda80e300ac02586370d460fec03780711afa180439786c9010a1d5c3ac808d19fa0be427882d5178902163d48c8b18e219f40eb8b710b5202cc563407187f601bc308872f005617f43d4804b0d4601c4024875900361392038cc8b0cfa09ec5b8406f804200ac02586a3009e1e9c28d85fd0c2a18446b1806f09ea141c2d68735071501be1fc806f1aad013e28d80210056012c31b804f0e7606d456486930d4617f430a80710b3a168c64183f9045216b4023803d0e960922038c1b515920a1c1108704809f1cec35180210cfa1ef428d85fd0c2a013c39083f900df00f4366404f836a1c1413d8a8c8097012c015867b009e1ea43978c8b0c561d5c3ac808d05f20b545e6404f805619fc33b867b014a008402786b70c4a343a027c12304f62d82025c02b0cee00ac010838f0c4a35f2015c06f010a013c2d985ad00e2012c543802b010e124424f8c6f133a11d404681b5158a07fc0ee8ed3183615bc3a087d903ae3222043c04b00de00ac0388c511cce18dc38183cd01760c145fe402b80de01c40438085009e012c628849f133a008463b84f107c200ac75f4087810a013c0258071093212444c9804b00e20214027806f150e316c2d685b308ea02340da8edd03fe0774609854f0a8e15bc3ec86d118d5012e0388085009e16b42d9806f0096069c052808b010e02ac3ce80d9093210c423f827b033a29c44988c91024a04d475b40d980de02140278071015616b467e84f118ed02ae052804b00e2021402785ad0b6601bc04b8c6f091a02344ce81b5158a07e43da408b87f616b42d987e50fba1dec3bb8097183632141da85430e8233f404685950116288204bc43109fd021e650847f190d012e0388085009e16b42d9806f0042021c0528c6f04f612340468b6f133a06d456281ff00963b4a043c0a5010a013c23f849900e226a40108057021201c4042804f0b5a16cc037808704d602340da8acf03fe1e04692854307ed021e0388085009e16b42d980210756308c1e081ff05ee2b3c0da82a080e30214027806f092e1f8424e848b00e231540528c7280e301bc042804f092e1fb424e848b00e21a5c0378085009e125c3ea87e70fda127424580870f0e1c0c31b84a30b660d141da866d0c161b040ff80970eb202ac62b8ab30da21c6c40640ab80de021402784970fce12742458697012e18dc01080a50d1a012e0258048812f314c0528c70810f01c401083c105fe0bec5118c7902622e8a042c06f002a025c2ec857f010a021c34b866f0c6e0f3410d826b0cd20ff427580e9085e182c62682cf133100ae0158108810f021400a80970bb215fc2c0855b06ba01bc13d8087015603643ef87cd01f604ac07480a108c203bc12a86350eee0fec66a83b910e210b430384d11aee0f4a095c27b0ab600844b889c1138a0a1c368822307f103ee1ae8015014a03bc07489710d0e2712077c4611d7e10b41fe8c5081b3321c4e18483092a32840528c68815708042a8827b01560084143822101b22b544f4812b149d03663e687df036a0da46db8beb0da22f9a043c02100de0d7400a80970bb216042bf8085010e29a4615812b1421021e13d80870157297c5be812b13f5021e10582870442021c19880a101b219ba043c2030416021c0558ac506e22f2a055c0ab086210bc31b821a815702842308341085a078c15840879806299c0958a08810b005404b85d90aba156c01083ab010e09ec1828315168e02145fb40978b36166404b40878d2e18dc00a806f004209ec0438287045e0f0404485d90b3616647684089860a0eac2ad855d0afe0c541e6877917f1021e18286970c6e005466f85990bb2156c2ae857f062a0f343bc8b4a809f01bc010808904f6013c1d58087012a0f04117828716e612045b640959842120460c4087875609ec0108b8718720216143822f0781013e13d802100de0224055804f04d61a5c64c8c7f170e120c2168287012a00bc0f18223010e007a027c02100de022405580850032013c63f869701de19bc2c8876707ee01243cc85a101f63202027c02100de) (ReplayFast.packedGroup 6 0x16cc1d680151872015403882fd00ea30ec61f87db02e2274c3b381d7018901c600a83010e961ea461f806d9d4605c46e44055846e0914121802103bd014617d83c505ee012e08b8ea3056217fc2fe80cc807716cc1d6802b002a008434b8c39078e0bec00a89068057006401085ad1a02012c34b8071122a00ac1ae817b147d00ae01080191a02012c48a8019009600ac12d843100e2008402886971a0216b406f80870116021466982190b6a01b42cb8c850e6a115a015c0191b02018c038804b0d2e00ac22f8d0100aa00ec316809b01b603540ce817904b227d204dc0191a0200ec3168d8100e2012c34b85ad038e028c05081510b6900ee00c8d8100c600ec02586970056117c68085ad00421adc20f85c7005e028c04d405580323604031803b00961a5c015845f1a0216b40108055075618fc13786b7083e08dc0218cd30b8e220c1e085a3089a176461c40558032360401d8071004200ac22f804b0d2e34042d6819d00aa18b42da80ab1a0218b40bc8943041a120c0e38151144102ae6c082030b8d01566c080630d2e34042d686b7083e334c2e3802f0b4622f40a88716807701c401080190056117c02586971a0216b411c82470076015402b86b70116018c71181c7014602740a8817903ed028e0fe866703f630e2045c25b04e20216218839680e3008400c804b00a201c41ae808505be1cea038c021003200ac22f804b00a21a5c6808e830862096c04386b70e761ccc03882df0ad23212043c4310d2e16b411d862d04e22c840368b2a810b0064680862d048a012c34b85ad00420eb41ae83c7187101460288d0080970064680804b00a301fc027c4f519a5012e31b80190b5a022c027804b010e01446948ee1197e16840eb876d010a0b72028c4f7197e168474a85168097013c025808b0cfa0064015845f1a0218b41fd85ad0a5e107c02180511dc2018c18e85c28117013c31b802b08be01c434980191a02012c31683fb0b5a334c27a808b0146170c05589bb09060e2c29740ab80ae032420f8ae11ac60df4300871f17c5028e00c8cd309ea3594680804b0c5a16b42ec81510b0215fc05186110409028e1fd852f083e0e2c217805500ae018c04e408b8146170a038c02b08be16b400c87a919920d7466985970bb205442ab85811916145c53c808b084205fc2c9846503722184452404b8c6e00ac22f86890c6e00ac02780710ad2166c02585d90afe086c2758cb3090231e2038c04f003201c42d08cd280e316b4038808589de32ba038c6110b86075c3b3876d1a45013e39a87330b85012e2ec81510afe0512015c02b00e2013c00c804308f20124042402b80e202ac00c804300421af46b2804b1dc217642bf802b01660e5405dc07f1a0102ce02186970d6e11e40248c9e80e302ac00c872d0e661af46b2804b06ba17640a885810afe348c1ca86030c2e1a5c31a83fd01be10b40318d810e25012e00c80ab0b5a008468083fb0095013e0558019008616b401087a908f234040248d6507f6013c3e787c70166012e02580710b8502ce35e85d90afe328401586b70729013e64d81510b8631c434b804f193d02ae39a801900863b8405580a500fe13bc64940ab80323402051c4ef197502162d68c9b010e328a038c6970d6e31840528c9880971af42d680a50c5a326431486970c6d00ae35e860d0e7e348a00cc02b00e20064025802108f619dc6874071809634dc010802b003211ec03883f10c0218b435b863680e3018413d80210056012c39d801908f613d428385110b5a054430086370cf21adc5b9862d16ca044c0bc8489157d012e13d87a9003200ac0258d2d011a188c28985ad0e6605440388b8d199219fc02440718cfa19ec0248b888097018413d802b0042006423d81b5009615a433a867d0cf601bc5498a8f0b5a12342428d7d0ff22a2c0b3884080970b540da827b0f5200ac010801908f601c402580a508ea19dc33f8b6b171a2a6459e8601093e16cc0ee81f512ee15bc2ae8181169a35f415281ff060a0d543cd865c80e306d43d4801502a2028c27b859715b9012e13d87a900560084025869316f22e3431b84850d6e18b45b5404b85aa1ea400c802b00420a1c34d823304462f9435b80490cba2fb43ee8bee803300ac0258019014a01c433e8085002a023405587a905aa1a6c5f2847f17a502ae0428021020601c2042c0210056012c02780190c5a02140598ee1007a02aa059c085004200ac00c804b009e170c39a873b036a16b405283fb00fe02cc5708c9b197e120c28889bb03ea05d2059c0a3036a00ac3168ad10906256c02b80ab883e14ba051c59d0bb215740ee408b99462ba4241820113910216010802b003201c433e8277014a18b4025804f0f521ccc04281b5006e175416a84f711fe240403f88271a8a328c0af8483016902160528d2d0092328c24189c900ae042420f83de80e30084015804b009e006431b80a50d2602142d68071010e022c0eb85a10b52188c0da84f715b1022e399876d0c0218446b1875709d61fd2043c59b0bb2156c0eb4071810a008401580190096013c31b80a50d261cec3de81b500e217642ae81dd04f62a4427785c280e316b431b86930b8601c439a863704f62e240b487150f150216010802b0032012c0278637014a1a4c1fd8015011a069c67e81b5085e01c42d481dd00de)) (q (ReplayFast.packedGroup 6 0x23dc2b0856f1bce077408b40ad802a15542ae858703b2040410b40a78ece218a037c00f0f5200ac6258aaf00de058c3b440a38ef61ea45df87af1779026e00c8015001e1ea4015802105a60b540448117023201c46f1877b07820ae415a83030576075404d8191064e10ec43c409f8dde0554625406d8e5a1ccc036409b8ef6040410b82150302067c0e188f70ae21dbc625408b802a06b40d98101042901c66f182c505b23a8a036c00f0f520064206806d011a069c18482d509ea12ac0898dfb110d01b600a81b50a121532007c0190056003c35d803b9a020fec206840509da14746cb858e801f003c031801919d21ea401d82d508de171c6768d01035a09dc206838717b6175201dcde30606045c3b2400f80c60064674802b0076221c44484d11ab221cc676827703aa11bc6e28d0104aa096431a825300e6000c0078071008601b2038c60519dd01b60318edb035a378c74b806d02b6057a036c2c91bc6073c08b8ea3056e05ac18781148077018c00c8ce901561ea41c1838505a60b540d68d29115d00ae0158255011500ae04d809f0076018c00c8ce900da00ac3d484490d4e11bc07a85ab002a1ccc051809d031a01c405380ab84ee33b2053c383070a0b547468cea80e31a9c31b8449110a15244358917065201c43ba83cc814734041fd8063002600bc71b80dd1dc213b40d682770a660e1444588be8117026c00c803b19d21124298808b002e00b431b86a7030619b415c82b705ea184204dc019007633a4224826b0a62005c050808b01361a9c2ed409b8032026a04fc019007633a42248303060a09ac298808b0142005c04dc2b7069a1a9c337403b80da00ac3d48019089209ec01d8303060a09ac0458095013600dc16a8d6b1b75026e0d987a90042045c15c82d905ce0a1c1e38b5f014e2a2204ac44902021182045c0190bfe17f4353866c81130b546f18e60810f13d4311403b80321a9c31b802b00760b5408b82d30892021c337866d0bfa0ae475181830671021e03080190d4e18dc015803b05aa0b4c13d806d08920954135824b1a8221e404386690eea0c9415d8ea3057e378a043c5fd0c223a8c15d8d1680770064036802b0f5209ec1c1888910e6112401d85f309cd01b600c83ad020201b201dc06100321a9c31b88871112224c43984e7049617b412a88e50c2219b2015c0870056021400c803b020206cc1d680e504f611240108061016a210441f8827027e222404482870c6e1a9c2978233045e0f24045808f804e044c410408b9a6e047c08b83031d5a092c3d3812f04aa060c057408983662a240e9811f031207643538804810f00ac00c803b020206cc13d8021078e0bec17b822f050e01d40e9817713b9021601b873a80eb34dc751403b805609ec405803a80e300542d582ef0e6a1fca01dc0190d4e18dc036844908d21a2426c84db0f4e10342d5803b0b861cd42a482ef122e1fca01dcd3700760074756406d803211241d683ab08c100ee1c283051a6e09ac7568017013d00ae00c8ce9089218dc353846f1da203d42cd801507be00ac403826b00e61772015c019089203d400a8021075600ac2ee83c5011100ae00a806319d233ac0bc84ed1416080c1048e3701390066015801900760c6a02bc4f1086d0156056820e80a3290c0988cb0807700ec015801900ae0064021802b002a008416a805100aa1a5c66984791a021404024891500d9014616a807105e208cc11080750032334c27a87a900560144680407580560064669850100421adc23c868d0d2218ec0eb4071807600ac00a80190042091402a86970d6e010c669808d08f2340428082d5009233f4216806d05ee3b4c1cc8d8103ca199c10b406d8f522fac5f08be703ae1f743b38be880af14244c140558f5200ac00c8cd3011a340427a82d500a30fec67e8ddb0e5e1c3c47f84630a3900ee0158015003200842d9803b00e2091435b805105f60f1417f82f70636015439786110f2a0b3202ac7a900ae01b4664405180320144010803b00e2091435b85b3075a00ac00a805480e300ec2d983ad0056005400c8021078e0144680891500ab010c18d8cd300921ea42808c3b187e075c39785be80a316cc0158015075a00ec00c84770cf619fc61f83c30f520dec1bb837f17762fd40698aa8807700ac00a85b300a2008402a83c7010a0bfc02b8243078a00ec00c863700e201d4087826b0daa1cbc18d407582ee0592038c02b002a16cc0288085003201d4038408582ee28fa03ac1b101ca05dc2bd407180a216cc015801500e205dc4a04071805600542d98051004201541e382ff00ae0f1401d80ed04d615da02bc1771481015602881b10b660eb401580150032008455480550196098c4c2405583622aa461c8d01012a3084247898500ae043c04780c30192030400f88050ae9014601580150b660eb40108051078e01545dd82eb0f5230fc08b8c39003234a401d807118761f6c39789d30f06075c2d085a902dd01c601580150b660eb401083c705d61ea461f81170c6e0064694807102de073c0eb876f0eda2fd415b830505921d64313860080e300ac00c807480ab0eb401585b3004201441e380191a5200ec169811700aa01c40b980758a863402038c0150f5230fc61c8c3b0fb61c1c39789d318661e0c28281d680ab045c285817280a300ec01080510056) (ReplayFast.packedGroup 6 0x17c12d863504a23404055887081971a9c38140c59ac611042778413035502ce27681790a7902b621980251d5502ae1fd84d119fd028621983d6813f18f4300409d84ba1dec1398b1680e70084705406f8c6a39b201dce0510d100ae08984ed105a226c1ea4011916e0c6c669873509ea210a007c0ad001e00ac00c8073060601bc1778e75022600ec04280610a5221d4008808b880a3ac201dc01919d2018c0558019001e02cc056809d1a020fec0158607004e01cc181806f0eea0bbc164808b07aa22446a08d8519d239d408986350076094c00b8e37000e34e40d680db02f2055a045c4ed018900ee01386070c6a0f54448889b1a8220bc583803a80e7003c69b80ad005618d40598019023e01cc00d801d0136181c013809f0116340476d83fb035a0f5406d889108c605e45288d8511e2002408282d30565022e04d83c9010a022a04fc01900e6026c27680da8137110c0f1408b804e044c13d8061047a00442e58821113621d4427884107ae33545838df51d3101ce007811f022634dc056801900420adc15c82bb05920b4c0398d01013a0fec2668179083610746794073803202b41648055022602cc007802b10d205e40828d4f0b1901be0078d37015a00ac00c809b04aa01cc22181e3013a01bc042827b00c214a44388875027e23bc422888501960ad415c82bb05920cbc19b80551b62022c6d780a080e7026c12a800f015a02cc01580190792009c039801b0222005c00e81170236036442c8edb033a35940a340738056181c04d8255001e34dc056801903aa008404f8ce91a0201cc066846311e2036c2768105056e0c341878cd31aca14342b840ef858e092206dc00f01a700640598868819b0fec67480271a6e14741ea83d3059213b421582b508361074298802d0d99027e01383c901b2044c39d409b815a00ac31a80b3001e006404f86070136036c066827b0a52350409f88d7110a1944069842b00dd033600c802b0166027c31a80cc81b7026c69b80db0191026e01383c90c6a006c088801d01b233a468080dd07f6026c6e240db804e0f2431a82eb02260364066cce900c634041fd80cd0137009c30388711a82134446b83d507a6192c276842b0d2a026a06cc08500c23ae4294409f801e34dc056802b0032110c0f1809d04f614a4438813f1ab2221406983a7075a199c037810101920b4c17581130b1a05e404f40d39a6e032c15a82b901920cbc19c8b1681970b4c17581b50701032615a83350571027601784431a6e33a40318d010a62027420b841504ca0d22056c0b3001e00ac00c83ab0ef60c1412c80c90196030c67480ac819b371467640cb84b20c1431a88711a82134443c88d7064a0ca40998137031a064408080cb0c0e0f54325865107f634d2065c44303c62a746f380650629032612c86350c761ee434486930d2a09dc1268d4110f2235c192864b057e181c43640c58e82049a061c63504b23352060c017080102ce00c8468815f1a5426f40a3802a151a04dc01509b502260bc8027022613b4747815880df00641d6866719e100ee294824d04aa2162007c00f075600ec33383a701361dd403783031d8101be007801900560e9c1d683ab0cce00ec044809b0fbe1dd408082c906b60954051806f11fe21cc29480ad9b8a1aa2051c101013f005410b409b803200ac00783a7075a0eac333803b0136028c08081d5013e0c3c16487a9015a17140eb8a49176e04a453d40ad801e00641d681010cce2272051c00f0756199c00c83ad0202075401d809f01120e9c015833d0142085c00c80150a761ccc03788771119027e1d582c91bc60eb41d387a900320d4415b83550036045c08d811d0f0a1e5c2b8846d0b8a056c109855f0b46301204dc63503aa040418186c31bc60b241a882b706aa095400e811b023a1e143cb8ed9013a15c41e48607004e10ac2e286510426238411e81c68077003c3d4802b00321cbc35d87770c0a015401d86db06be23ac41c806f013e1c3a01dc02b00321ddc30286bb0e5e015436d88eb1a8214a401d405589e213bc0de400f801e09ec04d82d5011a00ac00780550136028c1b886050eee1aec39784ef0db623ac6a08528814700ac3d4800f00aa1cbc35d809b05a60b5405181170c0a1ddc1c2830305620aec36e888f12321fcc07b85b10032040402a872f0f5200ac3bb86bb0c0a0aec36e888f12321fc434a88f108c623ac6a0800f060a067431a8cd504aa11a427480a08147045c3028777110e222447788730dba0aec15882bf1119026e00780550e5e1ea400c809b036a0e1c44388930e1e175404fc4f508d210341f8409b8056015430287770d761cbc3d4801900da23e4481888f11161b6c36e82bb022e281427784f10bfa065a036c72f00de023202ac00f005601b402a8de30f52008416982d501123a8c08b80710ef60f0415c809f18921ebc623405580aa01b400787a9005601bc47f890310e6222c25581b50f1d01be3d4870f0baa021a02ac015001e0064010806f013606b40d981b5020201c402a409b813600640cc800f0f5200ac25581a7111221cc03087690222172a037cde3013600640cc83c9001e1ea4015808b0956069c444887300de223416482b700c2009c08882f280df003c04d802b0032022c3d484ab111221cc036877b014601bc3d78ab118921bbc5d080ad0f42)))) (q (q (q (ReplayFast.packedGroup 6 0x103468040ab8f1a1c7200cc05d003101d6224866c80af17fc11386368033095c00c4021860a14a43d181da803309ec182824a80230afc2788142801f02ac6808011004201d4007801904ae0c146ed8057080902ae03a8ddb004200dc007805d002206541d5811300ea008c00c8779057e029c0628143109a21f412b832c814f0f2427885450285012e1fb84f507ea0fec044840c807700dc0da858b094e20fa008c0751146012c007805f004201d40118019002214bc00c8115004206d4053800f0792129c41f858b08be00ea053c033010a11aa008c3fb080a10341e486090a3a00ac43d80850021012e01081130032012c47f890108c6351407d807387f601b628e840480970b543d4801919ee103408c4021804202ac39d872f0d76045c03a800f0046006431b86a700960aec039877506960ce4432860909e235ec370842b11d619b441c85fd1d7a01b2039c04b0576006403a86a70c6e0084055873b0e5e1aec08b800f0046014430484f10dc223ac478883908c601b41eb82d3085619bc33485fd0191012e00c80750d4e18dc010873b0156045c00780230096014430484f100e610ac21a844507ae22446a0883900da0b4c75182b10bfa1b243658303061a19ac02f857104aa11b412582770d1901ce00c80750096014435386370e7602ac08b800f0cde19a412a85fd00be3a8c15b82d3060601b447f846310e6147412583fb04f63402028c6a70c6e110410d404b803201d43538637004202ac39d872f0d761dd4028834500962194169860909e2362c0364051804201d43c380190d4e1cec3d480ab001e01440c6818f00e6075c053859b042101ce39780b300e62e840948a1480e70054039812917661fb45d84073802a291c3f68a4280a3008403a80190d4e18dc39d87a9015601cc02880d914da0d3c0f7886481b3008403a878701b21cea028c02100ea1e1c055873b0f52006402880d9829a075a028c72f00a202ce277875719750146353801500a21fb42f04073803201d435380ab0e761cbc3d4807301662ed45d987570fda00545d840b3804201d43c380190d4e1cec05581d70b3602cc0628ba6816713c45d3407381561cec3978b9d0eae0232010c0ab0e761cbc00783ab0ef20afc0ca8073004202cc5cf40218f52045c01083c105b20bfc1588bb502e2280a059c3ab0f5202cc5d04073801e0654055877907561cec39787a900e603646238c4901671d9c05940d985fa0b4411d875881670eac3d4879f0aaa161c0eb8a6c815701d445180711bc6045c0078021075606541e08257009a09b41658ea3056e0bac6cd87a9140629b46dc81a90ab60c5203ac00f00ea378c05988e1110202ac06c80af84ba02ba055c0b311b6134446b8d411b0a01d40078019022602ac68080fb01ea0416319825b19a903ee68081b5006e0b54086816081eb003c43680ad002a39a2055c0b311b6134400783fb19fe02aa059c00f0032017c31a825b0156181c2198a4d05da19443f087db01b2044c0598d0104f600dc66740b387f633fc43d88b70166103206cc075059202ac6f1800f022e036415b83fb097502ae007825b00ea006401080ab01b2104c20a841701ea0b2403983ab04e6013207ac071022e185c6f18ea3056e0bac0ef89130062087c37d82730679036600c80da815f045c0ca88d28157003c12d863500be01d401180190042044c07a8d0104f6335401b81b511f621c422f8d5910423454184828707ea13d4494801b02c209c41658d38813b10ac219854080eb041418180af0d7617dc35c85f30eee181400780230156045c17580751bae02746e180c9066e0ce419788711a82096c57f8a5b162e23bc46b8369031e192c54287e90dca06fc09280d8813b003c01083ab0f3a01cc04e40ab820a0c0c05786bb0bee17cc0078023022603ec00c80851a0202ac2024105815e1aec2fb85f3001e008c00c811f022603ec01980850a323b8468084050e6a05e41fd81038866033a07dc00f04b6017c30280191042206c438889119aa031e6778d00815f1ddc302800f003202bc1fd80c701a6101207ac0190809034e2788d990a39031e3bb86050e6a03d4209889109a20f2421988db04b633ec67140af801e031c05780d3023223fc4398dc281a7031c00780191b8621c44778105024502be057872d0e6a03ea057c0c7001e00646e1887111de041400a83030eee181401181030db604dc6e188751a82017c31a825b1b2a205446b80790856192c07280ae818f034c4788105011a034c478810511fe216c3bb86050226046400c85191a6e0054680812f05a60acc15d80c70db904be0da812b802a14840b0411980321ea439782d50e1e043627a830881a7003c23180a1021a044c08c80d31a020b5439787a9003200dc0da84691a8e2174387412388d221a208cc10d0226003c0118019020a05e447588f31b0a20e41ff85d51a7a34dc15d82b305a6163408ac4691c210436007846301421ddc3028019022e047c397810d0dba23ac41c806d05a60ae42fe86c9011a13bc3ab81ab197210fc3cd4005831e0012086c11f022e0aec15882d300da23e444781050119042600a80c68143181401184f101410416277858e82071ddc30286e30dba13bc39680fb8e5e005474540f789ea057207ac3fb19fe104a06dc4691c2d03362348044815b181c05640ab801e) (ReplayFast.packedGroup 6 0x358c046873109c20fec06d4065801e112406886bb04f618dc6af866900ca1dd412a8061060a092c43888ef0dbe1b8c398853e80cb18dc03a404180821cea029c07d00f609540c6835080830104046404f81ce0fca022c78d024d0106027804100a6003c065806500ce223443884d101b611a402283fb00e7009c30383d480cf0194029800f0196013c08b8de50d761cc4302808700ce008c6af80db07f6101405580d308660aec3ba8391019e0ac42d5817d0d7e1962033c1171bca1cc403280c900ce22ec231807301b5032635d811705620aec059c0db01570fec270840480cf0104029827b022e003c0658de5010e1cc403282e701b6188c1fd86bf0e0205ac29c85ab16fe05f42dd851480cb014c00780cb009e010408b80ab016603240328de5010e18d4169800f0d761cc43028077077606740338d0511d6350441c84e70e1e188c1bc836502d62a9a033c35706aa095415d87b119a9019602780c90c6a02cc029800f01ae032c0208117116a22ec45b8d4108c6223c66a87690e8e34b43118ee304aa1aec3988605005e143c68286e1003e0aec033806506b2068c2b840c9809e014c0648040816702ac029800f009e035c0658041022e0c3444682ab10e2134445c87471a5a188c771850f02d602cc064c023015102ce770802f003e019c41285710e62068c03b83bb0a4d02ae029800f009e035c0658041022e036439880ab0576375c15885fd0d960c34446808710e2350426888b911ae333403b8d2d1dc60eec059812d015200bc76a83e6815310c407480a8816718d430285390a6e127424887c30ff61932055c04f01b2181439886bb00a6003c06b80cb0082045c37088eb11e635a44158d2d0c463b8c770850f00ee02ac22f847102da003c1dd81ad037615c42e781a1042e039431040ab80a6003c06580d90e6223cc415804f008223ac6968ee100ee045c6a0888d0c46143c77188f108c6333406b816d0376003c1dd863519aa095412d819d0f82369c1ab4053809e045c1718e3f0d3e1aec27787310c0a1b8447980871056014c0668d2d08ba01de0be85af0a6d00160be800480a7045c71f84ef0e621aec027860505c61a7c37088f108c60f24013874719de036a027c041022e023407c804f004e13b402986b91bc6021c03b82e30d3e13841fd83fd01b501de2fe85ff001e340c059826b00ee10ac21786b280ef17f46f180b304f60954007860900c20f5c055889111e223fc6a08cd504961a942f6830300ed02ce007852c80a7023402784ed004e03e402081171caa003c31b80530856021c35280b30a5a1b5430186bb07ae22442318d41107223c437082bb1bae0adc169830315f21c42059ce55001e045c020808d009e009c276863700a610ac04386a501f20984064827b05a60b9c14380ab11fe1c3c3d3868a8157118c43985e707ad014e31b8e55001e340c046804f09da03e402081170d4a0344334866f0c160984064827b05ce0b64143875d16fd013e0298d0300a207c404680530196358c027844f0872112c2968023008203a421586cb0d92378c35c808d01f2018408b82550cc201f441888351a8220e44778d2d1dc63b842b8830d00ee17942f686e119aa0b8c34f40779bc61ae42ff80f90e1634bc3d382d30d160ac413b82bb0bce1b82029c08d01f2010408b800f05c60c1c71f8e55056213bc3ab85ff015602c4029834d06962ca463c83df00ee29ca058c5ad09de003c22780e9195e26cc1ae85690402082c1cf405389de358c10d8671052e09ac02980e9136502ae2208d6300d710140d5406985a61c32027cd0301e9010604680ab11a2003c0278d29022e02c472281150862096c7708d0100fe02943118ee3081610242878123016617942f7804105720adc16982e705760b1c765827f0d5e1a443d382c90e621b8474988ea8083391469481170bfe17f43648bab00820ac40ef8031003e01ac03485710f22133c1aa83bb021e0732020c2c705860a9402040b38c6a02cc35c8de30e62181449981070bf20aec47886e08247017c01183031b86365443a818d031e20541dd81bf00fa03941064115897e045208cc53309ea228208ac0b11c8a017c07c88d1001e340c01180ab009e03d421581150f56356c350411591a2003c68180b103ce09543528d291dc2391402f80f90156013c1dd81bf021b3404007807f15ae206461685ab06d62d2429940b181562344007804f1a520ff408a86bb0e621824069851d0eea21ec45b87ab077606fc0868ee10d4a14cc2d58215103202c4680410d91a2003c02781150e620ff4055851d10f622dc3d583bb0d76138415d860901a61dd4086835306aa09540c6819d00be344a086c04f07fa009c05588d1001e34a40864115822e378c16482b711a2003c3c6804f07fa009c0558d2902a638ac3968611021b10b425d8ee1072216ac2d781bf1b021452055c8d1001e02ac065c4ed019502ae468800f015613c420340f58c6e1a9410d404f822e22cc680804f0809032e2778e7081670adc16484ef0c0a35fa027cd290166013c770800f01ea34041fd802709da181c1ea887b116e14e439687310395013e059800f01ea34041fd80f9009e003c68180cb00a103e639687311bc61622065c4ed0a72033c45d842b08c6147406540f582fa0eec07c81bf1d8d01b645d846300d903666f18e5e8167)) (q (ReplayFast.packedGroup 6 0x8c2768e1282db13bc73d84f30f5503d627a82d301e905ae12a852c82d318dc35286e682cf192c34a868b0f6e1a5c3b14165804600dc02e811302c73aec32885f51035057e0c68195060e0d52026c113006e01320aac0e900ba00dc0aa415b80ba03a40bc84ef0226008c15f81951a7a036471e882f092222fc29b415781d21fe20aac1b505aa058442d882704f602d20a9c1ad074905462838d370512029c0078744829f20bc47a86e0829b104c69940c589e203120a3c113032a00420a2c14519d1012e234804a80570f240154145806e38020a1c0d11d9101563028054826700dc256402d836200b2008c027002104c62ef80e6825f05dc744412d857e3aca094c1951dd1049e01b8b0e824b00dc39c412384b6365208fc63513e1010621980408233017c6e041178ca60a1208ac78d0de902763b48dda810f10640434097812e0272088c4ed0e99043e22f83f4821b13b476b410789da392207ccd3714c503d60738d5681e7039c67240ed81ce1c92053c0e70e45021600282bb0a5e021423c8d9c810b01740428113032a008c05385c281cf1ecc00787be81b7008c276802510920502012c3c9004a206a06cc53909e60502069c071099903460c88afc819b05e471a40c7835a06c471140bb810a1d22059c60907ad0236177855280e30b940a7406b822238ca032c00f0f1a1c74007800500ca13dc0e5806b017608b2035c00f1bb601940e5872d000a13dc30384bf019605e40138d3080cb003c3c6873d02a50136011805d10410106215843100d500fe1e484bf10a100ce23486ac806300cc2e0402d835a06d46c0820e80530e9c1084021822635141ff84c702b900363d98724800b00846808005022e00fc01480631c8a0234006824101e609fc018400d8082023401080051c8a12fc39d80b31bb609640388065001a3a0c1d48117007e00b41df826f009902ce15f87310d761382018c41f19d900360108478800b02cc0208195006200146f18257001a1b5c181818a801b376c002c0310082065404680b3000a2994217889b107620bc008800d00eb095c04040058082095c0468041057e13bc0108075000a06fc6948117032a05b416982eb114213d405980311d3a050c00686bb0e6213bc15f8195060a0334195877d0f4a031a066c87910fa35044778dab0dc1031e25f83050e6213bc15f819506460cac1d38775021901d604684ef006201040ca80b30042213c417884d106e22fc47a887d018e358c02f808100f203b424a8499037e0464398851a806301d402f8030818f010415f808d0efa181419586e506061cc408f407584ae0102028c3c90c12031a018c021022e22cc02081950042014415d82bf00ea033c30b80cd046a00c4139821e819f12fc68940cd80ea014415d8041057e378c75181171bce0c0c0078195011a02cc0108e8104ea365443a842b0866205403c8d0101ca029420a841703be1ad426d85d702fa06944e5407580a20aec02082bf1bc6003c75340518e76008423780211a020fec0078041011a02cc694830500a2376c0108d0107f601040ca8d13080901460ca873109de1aec18f807500a21df40ed8d75065501466af863700a2358c6828d7511c5032641b8081092a01e2059c0210046009c72240978856025a055c6111b65019601088d080af0fec1fe8b348043008402b8dda8043019427780650156008c6968041057e0084059884f106e032412b819281930084696845c8167001422e40ab8156015c1ef40af911e1b7c3ba877901e902ae05586bb0e7502ae39d80ab0e7600841718117015e0ff437e40af80820afc2708731011902ae02082bf00ca1cc405940658042211a02bc065022e0084171804100ae1dec12c80ab10f223ac0648dd3056a02bc4638303057606340c88325038204041d3820c81931dec35c8de31a6e0afc302872f0db902ae6a0805700ca00841718041022e018430f87891bce374c35c8de30e5e02ca02bc0210f6e01941718117011a036c23486ad07f6101403080270c0e13b46f5805680cb008406480cd011a02ac3a38de31122374c6a08064819b032421680270e7634b404683fd09da3b8439985ad072103260108041022e033439d8d2d011a188c771850f01921ccc3bd879d09de1d5c65c40838106396a066c0210082045c69686231dc6143c05580c99bc6185c6e9809f06061d3a055cd2d0e76023477080210f6e0b8c020877d0c0a1aec27787310db623ac4798d41105601dc0e083b3073e0196030861e804301040108023032a3b3403280cc80eb10ac220825d0efa18140408d730dc50196020806500420654011805d0c1213c403a873b1a5a023406d846907f60c7a03ac05d01d210bc6c4807a80cb010401081950046003c6ed80a91abe097400783051a92365407280e70856175c3ff4021811a00846ed8065008202ac03a8746815700846f1802f0772185c08b8d2d0c463b8c213850f0fed008639d80410d76023439884ef00421cec04687310d76010415f8065001e18dc35280ab11e2118c1ef83fd0a3902ae27786e1071a3414304844f0cd1021e355860f0c61019e00a8e4e80cb01940464055857e1aec02a8b0c80cb0194033808b01b613b4303802700820fec1ea807591223504061406780ca1cec02086bb00aa1cc401040658e76003c020844901a20afc35d805500ca) (ReplayFast.packedGroup 6 0x44c01b802100560b540da858d10b636142318873104e22d4027873109de14e429b84850b15013e0028ddb0e8e21b431980c300c209ec04e824f0ff20954295402b800a008401b84f702f2044c01583fb00fe013c35d873109de14e445a88bb116e361441c8463111e37340ae81590a3a0b4c0d6806d060e0ebc1cd839f0f4e1c2c2f286db012219f434187750eee02c410d406d800a13bc15f815b0106113c057404f800a13dc010802b00fe376c0278de300da0b240f44073800a13dc0bc85390a6a1bcc46585ab0f1a148a027c0050042376c01580a509ee01fc1fd803702f2044c0278de300da185c017863504b201cc16982e102ba216c6c2887311ba22d408b8e9b0816102403b810d1a4610ac7544077800a185c6f184f70de61edc34886af0b6d01ce0028ddb09ee0084015807f009e00dc12c806100da00bc30b8de307f605e408980730606187c4388d411ab222e443c88d71b9a05640d6886d00ee043469186f708561dd415d832b19c204d42f5882080ef001427b85350de616ac3db81eb0cf209a2039c0051bb613dc010802b00fe013c12c863500da185c6f180a50572006c0f1811d0856348c3ba807310b621cc46e81171d36193a039c005004200ac1fd803709ee05e40898dcd02b202240d688bb1a760242027c005004200dc089802300ba02f4218825d0c2e1ba4418883b11c223143ba816280570014010803709ee05e408980730d761cc4277802b00da18140418307009e0254169815d10ae361444788b50dc21b6c03b82bb033a178a04ac005060e13bc01b81790226025415d86e111d623cc6c2882b1b9a056429b83af035a16b40a54095856617f472d404f800a01843028113004610c4074814f1c7a0aec0c685e3009e35cc36d4083800a181427781790efa076c47888f311ba20ac2f485368057001403987310d76008401b84f702f2044c0308083060e00ac011809505a6057442d885f05e6240c0bd402b800a015c59a80270c1200aa04ac00500c213bc39886bb006e05e40898023017a025415d8141029e3aec42440959ac638841584083800a0afc0ad805709c22cd2039c005004200dc27b81790226376c733807302ba216c2318873106e1d1c30b8de310da027c31d80610c3e020c1648e3f009e0ee404a4083800a00dc08984f702f201cc0ae885b1bb6008423187470c2e20dc0414095803636a423a83f4809f008c074804f075e014a039cddb00da01cc75740918f6e12e2044c00504b221cc46e8117023e07ac1fb81c90a2d01ce0028ddb00da378c16980211cce00dc02e8e29000a05e40be8173002e041a036c005004200dc08983c9004e12f43a34021800a00dc27b802107f601b403981b51bb61014303808880db001401083fb09ee1cc4036884280e7001401083fb006e13dc0bc8113012202540ae885b08c610142768072812b02441698de31c520084088840481230014030802107f600dc202800509ee05e408984ed004e172c42788bb028214e415d872d0e6602aa010c00509ee05e408980db0042003c16a858d1b0a22d4048873109de14dc13d84691abe16ac030814509b9024600280db00420b540bc81130b1a216c02a8857109621cc23181b5006e3ac427680270c0e0f5c2158091111a3794025c01b00950246002800f01a204042eb817480ab001401b811309f22cd2010c00501b600dc27b81790226025406086bb0e6218142778021060e0154169815d10ae361444788b50dc2163c36d853705760ec468285e30b560d4c048809902eb11a426b40558182025406d802100aa026c70185fd1c85015600280950182181427787310d7605e4013814f02ea1a7a010c00509de181439886bb09ee05e415f8055029e23ac4798003004e3504010809b1c060b4c2fe82268183001404a80db006e13dc0bc81131d6213b4013860702fe378c16483071c7e0acc00d82d302ba374442d818d08c60f5c21580c1020206bc025417f812a036c7588111800a009c27683c9006e05e4089863500c20f2c12c8559109221d468383190281025600280db006e13dc0bc811308922cd40308111004e172c427885b1a0e05046e6815d031a0aec04a810105a60afc0608de30569036e002803709ee05e4089802300ba036c00782d50b1a216c42b885f10e620dc425888f120605fc0c18dd1028206040c6818f032a0aec35d87310776223468283548307008c08880cb085606546884181800a008c01b81131ba205040c6818f032a0aec3c688c082ff001416a84f71bb6129c0bdc5f11a5d036e00280bd00ba008c01b84f702f2044c06d817b0d761cc430284ef02e2053c18382bb02fe0b4c0ae8dd110ae063444785e30db505fe15d869f0566005c2fe83e482f700140bc817b020e044400b842b1c7e05f600280230226065412e8081106220d46a0884d0276187c6f3417b82e638fc0bac01b08d20fd20b9c0050c2e008c27b81790226065412e813d1ba2212442782d31a8220dc6f1861f01020ae4215801707c5053e0028113029e05020b8c0050046044c0ca81db1d4204f206dce27017b001402e803702f2044c05e82d50b1a172c42d40bd800a13b41e4805d004600dc27b81790226129c1e580db10ae212447582bb1b9a057468382d3031a065418383af05660d5435c8de30eea1cc405e402986560c940c6802882df))) (q (q (ReplayFast.packedGroup 6 0x1304271407d80a60c2c009407b9b9a361c38487ee80f3004c02980690c0a1aec00b82bf0efa0c2c67088db11de013a034c00500a600840098037002e01a41fd83d100e7001408983c9004e13044294069800a014c31a8021002600dc00b81131d5e134c73383c9004e15642e5882111be216c420806900e607cc0928dcd09ea0fb2039c6950d2e0452034c00500423abc013801300a6044c01b83c9079622441ed855911be21d473384d30c6a096467082ed0c9a045c6f187750f6e1a542588e5680a70014010803700c2376c02983fb07be015e00281130792009c260851c80a700146ed86bb00c2008400980370226015459a884f11e20f24013860909e20f2c4108891108214741eb849508fa02e4092827702d21cbc37086db057e1b6413583af025900860098017002a008c074802100a610c4302805d0c6a096c03e883b00ae2384328864d0eea1ddc34a87b707d5015e002883b11c220c43be825d02c9014e002802100ba004c01b8017004a33f400280370026017401080251ac6014c73583f480a70014039803700ba004c074802100ae00946b186bb0046117c6e583af00d220c4475807d00f609540c6852d025a1cbc02985eb0dba1dd47264053800a00dc02e801301d2008402b845f1b960ebc0118069106200946b18637094e20fc18380b70c02014c0d682a50f5901a6002845f006e017400980e90042015c35d8023022620e46b483cb1a3602dc2f88277035a05a4397830707421eb43d3806880e7001401b805d002600840128d631cfd015e00286bb0046044c15f819504ae38e403c85eb0bea20c441a8d4111de093c13b890902d1009600280230226182421784f1004a37fa010c005002603a402e80371bb600142188023002e044c31a825b1ca601f42f583c91076185c47086510c9a1dd434b872680270084028801300c2005c00a830908d213d402b8635037a001402b8605006e044c2ac85cb11be216c6e6808d0202352a02bc44919f1014600b840c809b031435384d5085602cc2204013800a01740108037002e0c2423484f507ea004c00d80510c6a096c02b8073112623bc02685f101021edc6af810a810318143bb872f07ca17f445840738c0a21c446d81171a3e1ddc703816680af00140118113079213040504051800a008c00a8113018a05343538609004a0ef426a404f82121b72010c017081a11a41fa801b1c7e001400b840d061213d423480210332013c3038027079200dc00a81130c6a01841e5825910421bfc46b887110ae045c6e68d1f02021dec6a5404f802e00842248015081a1a9c23484d48043005c6ed8097081a11a41fa801b1c7e001402e8023032a0974040883110763504470811702ca1dec68f4017800a044c0bc84f70042005c398804f05aa014403184bf108622d46c28d41107201b40ae80091a5e33dc13b80070bda0de41294051800a005c398804f05aa008427b817900a212fc12d88430c6a017c45a8d851a82002408c8375049d014600284f70042005c398804f001e12fc42188b5107204c423c8e18809f001400b84ef0e621aec01084f7009e018c02880570c0a12fc42188bb116e118c447804309c6076c37086db0ba2220c18382bb0126178a02bc00500a200840278063002e1cc427b8057108622ec231851d0111014601084bf000a005c398802109ee210c45d84630a3a08b2027c005002e13bc39886bb004213dc0bc8113009e014431a817108620c1c14284bf04b63a1c0b687b708cd0146002804f0046005c27787310d76008427b817902260144039884301b205b445b82bb075e212c447813d031a057c09687751a06197c36d85ad0bca389423c851e80e7008425f4051800a017c01184ef02f2044c15f819504ae34f406c80c9109d013e0028023002e1cc401084f7045a001425f80511b46210a00bc005009e005c6ed8073004212fc0bc84f705aa018c032830504b201dc4488853005e378c0218d0119a6007c03f81e90ace0a8c50040779a8237140364073800a013c00b8ddb05aa008404c822c809f005c6ed802100ca008c0ca804f060a1092027c005002e376c010806504ba065401182d509ee05e40278dd109da08b2027c021000e033c11640178042005c027809080db00146c28009008611e4732404f812a008404e84bf009e13b401f8da300e5005e0028021009e027427b83071bc60b2471f806d0566005c03b82d70c2e02ac065810712261bda055c005009e38fc0108095013a017c12d84bf09ee020c0c781c508f20c5a04ec04f114502560278ddb012a378c18382c91c7e0acc04d82d3013300140108ce909ee05e4276802708de12fc30383d51122171c6c281ad001102560028ddb009e008427b806d045a01de0028179097e040a036c72d0e66072a027c005004213dc0278de31bb6096425f806d00ee02461dc802f00c60a140218479003e038c3e0886d023a046c0e884c880ef001401084bf09ee13b40138077038a03c2036c00502f2044c0118431032a017c036817d0102020c30b8017106a041c426807f1c81022622786f0810700140118179022604f4427882f106e22fc04085d300f101de46584f3028501b6002819502de132c683404f8042378c6ed822d000a0084276802708de12fc30383d5113620bc683814300860654015c1c51c45008600284f702f2) (ReplayFast.packedGroup 6 0x7408e80ed09ea1444396801710ae361442588b51a7a14dc01180271106026c76a85ad01ad005e0028001002600dc0938159075e215200ac001000e0b24008800f0e7a0112008c001000e38c2000c02d000200ac182801704b2004401e877d0c0a0afc01d8063005e005442d885711ba21ac670832b085604a200ac007000a004c016803b002e18d401e82bf0c0a1df4000800f007e1d1469b800d05a62c2427a811300620054015830504b237840b08d81035a00a443c887f1a8223741268ce10c9617a41bf849b137d00fe016803b007a0afc2778007002200bc01580631a6e0004182800f008611e4024801f001a0a8c1548b9a807b00b401d8007002234dc30b809f0002003c079873d00561d446b28043055a209201dc001060a005c0ca8023084900b60158011045900ae0108005000e005c000811302f234dc015885b10e6030a015c005000e000400cc58d01ea02ea00bc0070a5e004600380170636001c0028017097e0004182801104b2181c0078113004e05e427683d51122226c2688d41105e236c6e28d0702820384190842d19c1005e01081110023004c000800f1c3211e40098005000206d40078e1908be00dc2c5884100c200141e4808e801700140bc8113097e1332001c157000900060038011005601c4302877d12560964396800b002e0004001802c8017001c0098289125634dc44f802b001600640178011121a1d1428184fd07c2396c3ce8ed50bf60c4c3b9402d800e0014009828909ea24ac39682e50c0a01c4089817909de1b944758d851a82056408b861f02a500ae00380190016185c495828909ea022c03f8e5a8033001c0088607004e00ac03880188057001c00280270022181c49582890e5a1d0427a817909da044425f8d30804b001c00280ed014e0b4c07b4021800e0542008c00702a2001c0058ddb0a5e001c002811302f201c401380d31a7a0fec25f8055109d002e0038023001600940084017800a13bc00b8d3c8023001c005819512561d040088021109d004600281790046044c09d82bb002100862318837015a185c0208020804b01c430280198efa0b9400380051a6e054407684ef1a7a1cb400bcea10dc9004600382e50d7a03e415a8303024610ac21988d4801700140038023032a044c02f80170a5e0f2430480111092213c40d846302a229940054017800e184435e889f0512343c288850d0c7202143c986f88027039c003c005000e0b5400780250032004c00b8015081a33f40528027007e334c448889b09ea3614417802b007601942788b07005a00240bb8d810776085a01dc0050026005c00a8025000e00642068cfd014a334c0158063007e22446a084f500860b5418282591b8a01dc06e81771b0100ae01f889b107610b41cc802100ca13c406f8c6d091631d2003c005004a00641fd8013002e010c2068cfd014a00fc303842d050a334c448887b09a23a6c27a8d851a8222a446d803b00c600ac2e880e302ee0394466806d095e001c16985b30c6a187c3db864d073a09641d8403b850a3a6c06f4025800a00946ed82d5001e00641fd8013002e0054021840d19fa029428e88911136152441d882f0c6e01243528ed10d1a1e9c13b803b018e003c1c48387060a0e9c090403b800a017c0a38e591a061962012c0051bb600641fd8013002e0054021840d19fa0294278851d112220e414286370d1e334c02486930e5e13d43d3870f195e28c40a485b3038a2b5a010c05f0046065403a40199a02004e0308005006e005c00983fb00a233f403980571bb5004e0028021009a1aec01d8019002606d416a8037002e0054012827b007a216c41380bf0ff212242468bc10d362d9201ec005002606d416a800f006e005c00a81130b1a361c0b0803d033a0eec27a87550ea6084409783ed07ee0fc42d381f501fa03fc1e7804701de0d42012c4d3057e1df40128857111e013a026c013001e005c394403d800a06d401b8dee8077008401180190152004a012c005036a00dc089812a8043001400981b5001e00dc00b8015022603ec2348d5f10b6137413d88271b5d00660028013036a0b5401b81130032015459a885b0792009c0b0882109ea21041f6858a803300140098ddb04f6003c01b811300420554074802509ea1fe46b183ed107e00ec09f85f5003205ac66a4021800a008c0098ddb002e005408980fb08d2216c231804c802701840028037002e01a400983fb00ae33f2009c005006e004c02980690042020431a807d00f2181402d801700b2019c01e80871cb617ec03d87b7076202243aa8d5101460fbc5d440898f6e00542a5881709ea1a541f48d8c80f70014029860500261cbc34b85b30c92235c46e8d85123a01ea043c0050026014c02c8067007a00dc0348021010201e402d8017002a1dd43bb87b7010e0ec472d8d71102618643578e0e80cf00141fb810f09ea04ca02cc005004200dc009805300d20204017807d00f2016c00b819d075e016404680890122019c1414091875e097c13e80ff0d5e0a7a044c00500a6004c01086350c0a1aec01b81130e5e1a5c044864911ae236c72d88ef0c1e1b7409c8137025a0f2c493825f0d6d02360178059075e00543ba87770f6e35c440986af0eaa0a0a02dc28100b5016601e80fd00b1022630286bb0e5e1a5c6cf86da8103001408983c9004e)) (q (ReplayFast.packedGroup 4 0x1d446b2804301ae0014031802f1106007c08d8ed4800b005400380030002003c0098011000a002c6808cd309ea08b403f8d37001a0b4c23c8e190c6a12fc277817900be096c041818f0776282c51a836f06da0024437824e8017004c00a8007000a000c0078011097e147444d882f1a0e21ec45b88911b0a34dc00582bd0582009c30483c902f2044c66984791a021b4c27a8e191086033431a872d0e6e1b3c2bc800d004a07841698039006a0024414861d035a06dc0d888c3045603c42dc82790d3201ba007c00f0023001c001831b000e000c6808cd309ea0044116807f1255004600280030002001c68083fb02f201ac069800105920042001c00702a2001c0008005002a13bc69b8179022600dc00b81b50032216c6c28873104e22d4001827b00360074297863500c2162c66a80b50912123412a80e501d614d40ce80d51dc10076009800f080a380c2fd80328037001c00080050006044c0bc8d37002e006442b884b10b621cc23181b5002a00dc01386090a3a34f41fd83fd05760154446804b056d000e0028013000e044c0bc8d37002e006442d882710e6003c01b801b000600cc082852e8007017413d8002803300140038018803700141e484a710ad005e0038005000200542778d3702f2044c71982e5113e0c1c14480710036) (ReplayFast.packedGroup 0 0x21000e000400780030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529665 : (runProg 6 (evenMask 217) (s529665,get4 s529665 0) p529665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h25 h35 h55 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u89 := (R Z5879 u25 25)
  have u99 := (R Z5883 u35 35)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have good : Claims4 f s529665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3298,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z812,(R Z4979 u76 76),Z812,Z812⟩,⟨(R Z1840 u35 35),Z5682,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨⟨Z272,Z3604,Z272,Z272⟩,⟨(R u119 Z1173 119),Z5204,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨Z2033,Z5808,Z2033,Z2033⟩,(R u119 Z2827 119)⟩,⟨⟨Z394,Z3856,Z394,Z394⟩,⟨(R Z1443 u76 76),Z5352,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u99 Z2220 99),Z3005⟩,⟨⟨(R u109 Z648 109),Z4851,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1574,(R Z5492 u106 106),Z1574,Z1574⟩,(R u109 Z2359 109),Z3188⟩⟩,⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨(R u84 Z967 84),(R Z5025 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u45 Z1873 45),Z5727,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u20 Z2647 20)⟩,⟨⟨Z297,Z3680,Z297,Z297⟩,⟨(R u89 Z1262 89),Z5243,(R u89 Z1262 89),(R u89 Z1262 89)⟩,⟨Z2049,Z5833,Z2049,Z2049⟩,Z2866⟩,⟨⟨(R u10 Z462 10),(R Z4083 u76 76),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1519,Z5386,Z1519,Z1519⟩,Z2251,Z3044⟩,⟨⟨Z713,Z4875,Z713,Z713⟩,⟨Z1603,Z5541,Z1603,Z1603⟩,(R u109 Z2420 109),Z3208⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1018 84),(R Z5048 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1962,Z5747,Z1962,Z1962⟩,Z2736⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨(R u10 Z1308 10),Z5279,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2065,Z5858,Z2065,Z2065⟩,(R u113 Z2927 113)⟩,⟨⟨(R u10 Z483 10),(R Z4746 u76 76),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1537,Z5445,Z1537,Z1537⟩,Z2274,Z3081⟩,⟨⟨Z756,Z4898,Z756,Z756⟩,⟨Z1654,Z5612,Z1654,Z1654⟩,Z2468,(R u119 Z3257 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3467,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1117,Z5100,Z1117,Z1117⟩,⟨(R (R Z1998 u35 35) u55 55),Z5779,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,Z2776⟩,⟨⟨Z351,Z3817,Z351,Z351⟩,⟨(R u89 Z1378 89),Z5304,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R u45 Z2084 45),Z5888,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2970⟩,⟨⟨Z538,Z4787,Z538,Z538⟩,⟨Z1555,Z5464,Z1555,Z1555⟩,(R u109 Z2320 109),Z3104⟩,⟨⟨Z778,(R Z4926 u76 76),Z778,Z778⟩,⟨(R (R Z1760 u97 97) u106 106),Z5643,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2486,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,(R Z4998 u76 76),Z819,Z819⟩,⟨(R u99 Z1847 99),Z5700,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u49 Z2530 49)⟩,⟨⟨Z277,Z3610,Z277,Z277⟩,⟨(R u20 Z1201 20),Z5211,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2037,Z5813,Z2037,Z2037⟩,(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨Z1476,Z5364,Z1476,Z1476⟩,(R u99 Z2224 99),Z3018⟩,⟨⟨(R u109 Z660 109),Z4856,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1579,Z5500,Z1579,Z1579⟩,(R u45 Z2383 45),Z3195⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1002 20),(R Z5031 u76 76),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1920 u97 97),(R Z5732 u106 106),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u84 Z2670 84)⟩,⟨⟨Z307,Z3690,Z307,Z307⟩,⟨(R u89 Z1273 89),Z5263,(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨Z2053,(R Z5840 u106 106),Z2053,Z2053⟩,(R u119 Z2870 119)⟩,⟨⟨(R u10 Z471 10),Z4255,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1524,(R Z5400 u106 106),Z1524,Z1524⟩,Z2257,(R Z3050 u115 115)⟩,⟨⟨(R Z722 u74 74),Z4879,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1609,(R Z5568 u106 106),Z1609,Z1609⟩,(R u109 Z2424 109),Z3218⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3412,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1022 84),(R Z5056 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1966,Z5751,Z1966,Z1966⟩,Z2755⟩,⟨⟨Z334,Z3765,Z334,Z334⟩,⟨(R u89 Z1321 89),Z5284,(R u89 Z1321 89),(R u89 Z1321 89)⟩,⟨Z2069,Z5867,Z2069,Z2069⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z518,Z4751,Z518,Z518⟩,⟨Z1543,Z5451,Z1543,Z1543⟩,(R (R Z2291 u76 76) u106 106),Z3086⟩,⟨⟨Z760,Z4902,Z760,Z760⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2473,Z3266⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3475,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1121,Z5144,Z1121,Z1121⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5784,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,Z2781⟩,⟨⟨Z357,Z3830,Z357,Z357⟩,⟨(R u89 Z1382 89),Z5311,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R (R Z2133 u97 97) u106 106),Z2976⟩,⟨⟨Z556,Z4798,Z556,Z556⟩,⟨Z1559,Z5471,Z1559,Z1559⟩,(R u109 Z2324 109),(R u109 Z3139 109)⟩,⟨⟨Z788,(R Z4933 u76 76),Z788,Z788⟩,⟨(R u99 Z1796 99),Z5648,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u49 Z2492 49),Z3282⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3312,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z826 u76 76),(R Z5008 u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨(R u99 Z1853 99),Z5712,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u113 Z2553 113)⟩,⟨⟨Z287,Z3632,Z287,Z287⟩,⟨(R u84 Z1215 84),(R Z5215 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2041,(R Z5819 u106 106),Z2041,Z2041⟩,(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨(R u89 Z1485 89),Z5368,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u99 Z2232 99),Z3023⟩,⟨⟨(R u10 Z683 10),Z4863,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1590,Z5504,Z1590,Z1590⟩,(R u45 Z2396 45),Z3200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R (R Z5039 u76 76) u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1940,(R Z5737 u106 106),Z1940,Z1940⟩,(R Z2675 u115 115)⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨(R u89 (R Z1282 u81 81) 89),Z5267,(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,⟨Z2057,(R Z5846 u106 106),Z2057,Z2057⟩,(R u119 Z2876 119)⟩,⟨⟨(R u10 Z475 10),Z4635,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1528,Z5413,Z1528,Z1528⟩,Z2262,Z3055⟩,⟨⟨Z730,(R Z4884 u106 106),Z730,Z730⟩,⟨Z1636,Z5580,Z1636,Z1636⟩,Z2454,Z3241⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3418,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5072,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1970,Z5757,Z1970,Z1970⟩,Z2759⟩,⟨⟨Z341,Z3773,Z341,Z341⟩,⟨(R Z1340 u74 74),Z5289,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2074,Z5876,Z2074,Z2074⟩,Z2958⟩,⟨⟨Z528,Z4773,Z528,Z528⟩,⟨Z1547,Z5455,Z1547,Z1547⟩,(R u45 Z2297 45),Z3094⟩,⟨⟨Z770,(R Z4913 u76 76),Z770,Z770⟩,⟨Z1734,Z5627,Z1734,Z1734⟩,Z2478,Z3270⟩⟩,⟨⟨⟨Z261,Z3521,Z261,Z261⟩,⟨(R Z1125 u85 85),Z5168,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5793,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,Z2785⟩,⟨⟨Z381,Z3847,Z381,Z381⟩,⟨Z1392,Z5319,Z1392,Z1392⟩,(R u10 Z2156 10),Z2987⟩,⟨⟨(R Z561 u76 76),Z4809,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1565,Z5478,Z1565,Z1565⟩,(R u109 Z2328 109),(R u109 Z3151 109)⟩,⟨⟨Z799,(R (R Z4945 u76 76) u106 106),Z799,Z799⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5653,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,(R u49 Z2497 49),Z3286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3316,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z921 84),(R Z5018 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1858,Z5720,Z1858,Z1858⟩,(R u113 Z2558 113)⟩,⟨⟨Z293,Z3639,Z293,Z293⟩,⟨(R u84 Z1225 84),Z5221,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2045,Z5828,Z2045,Z2045⟩,Z2856⟩,⟨⟨(R u65 Z447 65),Z3888,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,Z5372,Z1506,Z1506⟩,Z2242,Z3031⟩,⟨⟨Z700,(R Z4869 u106 106),Z700,Z700⟩,⟨Z1598,(R Z5514 u106 106),Z1598,Z1598⟩,(R u109 Z2410 109),Z3204⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3378,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1014 84),(R Z5043 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1956,Z5743,Z1956,Z1956⟩,(R u113 Z2713 113)⟩,⟨⟨Z323,Z3727,Z323,Z323⟩,⟨(R u89 (R Z1287 u81 81) 89),Z5273,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨Z2061,(R Z5850 u106 106),Z2061,Z2061⟩,Z2893⟩,⟨⟨(R u10 Z479 10),(R Z4734 u76 76),(R u10 Z479 10),(R u10 Z479 10)⟩,⟨Z1533,Z5439,Z1533,Z1533⟩,Z2266,Z3076⟩,⟨⟨Z746,Z4894,Z746,Z746⟩,⟨Z1647,Z5602,Z1647,Z1647⟩,Z2459,(R u119 Z3248 119)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3425,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u21 Z1085 21),Z5083,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1974,Z5763,Z1974,Z1974⟩,Z2772⟩,⟨⟨Z347,Z3811,Z347,Z347⟩,⟨(R u89 Z1370 89),Z5298,(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2079,Z5882,Z2079,Z2079⟩,Z2965⟩,⟨⟨Z534,Z4780,Z534,Z534⟩,⟨Z1551,Z5460,Z1551,Z1551⟩,(R u109 Z2315 109),Z3100⟩,⟨⟨Z774,(R Z4917 u76 76),Z774,Z774⟩,⟨Z1750,(R Z5634 u106 106),Z1750,Z1750⟩,Z2482,Z3274⟩⟩,⟨⟨⟨Z268,Z3598,Z268,Z268⟩,⟨(R u21 Z1131 21),Z5191,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R Z5799 u106 106),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,(R u119 Z2817 119)⟩,⟨⟨Z388,Z3852,Z388,Z388⟩,⟨(R u84 Z1429 84),Z5329,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2212,(R Z2997 u106 106)⟩,⟨⟨(R u10 Z569 10),Z4832,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1569,Z5487,Z1569,Z1569⟩,(R u45 Z2333 45),Z3171⟩,⟨⟨Z805,(R Z4961 u76 76),Z805,Z805⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u115 115),Z5661,(R (R u99 (R Z1817 u97 97) 99) u115 115),(R (R u99 (R Z1817 u97 97) 99) u115 115)⟩,(R u49 (R Z2505 u17 17) 49),Z3293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3301,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z813,(R (R Z4984 u76 76) u106 106),Z813,Z813⟩,⟨(R Z1843 u35 35),(R Z5689 u106 106),(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2522⟩,⟨⟨Z273,Z3606,Z273,Z273⟩,⟨(R u119 Z1174 119),Z5205,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z2034,Z5810,Z2034,Z2034⟩,(R u119 Z2828 119)⟩,⟨⟨Z395,Z3857,Z395,Z395⟩,⟨Z1447,Z5359,Z1447,Z1447⟩,Z2221,Z3006⟩,⟨⟨(R u109 Z654 109),Z4853,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1575,Z5494,Z1575,Z1575⟩,(R u109 Z2363 109),Z3189⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3322,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u84 Z968 84),(R Z5026 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z1899 109),Z5728,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u20 Z2648 20)⟩,⟨⟨Z298,Z3686,Z298,Z298⟩,⟨(R u89 Z1264 89),Z5254,(R u89 Z1264 89),(R u89 Z1264 89)⟩,⟨Z2050,Z5836,Z2050,Z2050⟩,(R u119 Z2867 119)⟩,⟨⟨(R u10 Z465 10),(R Z4103 u76 76),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1521,Z5389,Z1521,Z1521⟩,Z2253,(R Z3046 u115 115)⟩,⟨⟨Z717,(R Z4876 u106 106),Z717,Z717⟩,⟨Z1604,Z5556,Z1604,Z1604⟩,(R u109 Z2421 109),Z3209⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3386,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1019 84),(R Z5050 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,Z2745⟩,⟨⟨Z331,Z3760,Z331,Z331⟩,⟨(R u89 Z1315 89),Z5280,(R u89 Z1315 89),(R u89 Z1315 89)⟩,⟨Z2066,Z5859,Z2066,Z2066⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u10 Z484 10),(R Z4747 u76 76),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1539,Z5446,Z1539,Z1539⟩,Z2276,Z3082⟩,⟨⟨Z757,Z4899,Z757,Z757⟩,⟨Z1655,Z5617,Z1655,Z1655⟩,Z2469,Z3260⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3469,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1118,Z5101,Z1118,Z1118⟩,⟨(R Z2001 u55 55),Z5780,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2777⟩,⟨⟨Z352,Z3823,Z352,Z352⟩,⟨(R u89 Z1379 89),Z5307,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨(R u109 Z2121 109),Z5889,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2971⟩,⟨⟨Z550,Z4788,Z550,Z550⟩,⟨Z1556,(R Z5466 u106 106),Z1556,Z1556⟩,(R u109 Z2321 109),(R u45 Z3108 45)⟩,⟨⟨Z782,(R (R Z4930 u76 76) u106 106),Z782,Z782⟩,⟨(R Z1761 u97 97),Z5644,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2487,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z823,(R (R Z5005 u76 76) u106 106),Z823,Z823⟩,⟨(R u99 Z1848 99),Z5703,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2549 113)⟩,⟨⟨Z281,Z3612,Z281,Z281⟩,⟨(R u84 Z1209 84),Z5212,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2038,Z5815,Z2038,Z2038⟩,(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z403,Z3863,Z403,Z403⟩,⟨Z1477,Z5365,Z1477,Z1477⟩,Z2225,Z3020⟩,⟨⟨Z665,Z4857,Z665,Z665⟩,⟨Z1583,Z5501,Z1583,Z1583⟩,(R u45 Z2384 45),Z3196⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1006 20),(R (R Z5036 u76 76) u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1924,(R Z5734 u106 106),Z1924,Z1924⟩,(R u84 Z2672 84)⟩,⟨⟨Z308,Z3691,Z308,Z308⟩,⟨(R u89 Z1274 89),Z5264,(R u89 Z1274 89),(R u89 Z1274 89)⟩,⟨Z2054,(R Z5842 u106 106),Z2054,Z2054⟩,(R u119 Z2871 119)⟩,⟨⟨(R u10 Z472 10),Z4271,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1525,Z5408,Z1525,Z1525⟩,Z2258,(R Z3051 u115 115)⟩,⟨⟨(R Z723 u74 74),Z4880,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1610,(R Z5569 u106 106),Z1610,Z1610⟩,Z2435,(R Z3235 u55 55)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3413,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z5058,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1967,Z5752,Z1967,Z1967⟩,Z2756⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,⟨(R u89 Z1323 89),(R Z5285 u106 106),(R u89 Z1323 89),(R u89 Z1323 89)⟩,⟨Z2070,Z5870,Z2070,Z2070⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z519,Z4759,Z519,Z519⟩,⟨Z1544,Z5452,Z1544,Z1544⟩,(R (R Z2292 u76 76) u106 106),Z3088⟩,⟨⟨Z761,(R Z4905 u76 76),Z761,Z761⟩,⟨Z1712,Z5621,Z1712,Z1712⟩,Z2474,Z3267⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3515,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z5145,Z1122,Z1122⟩,⟨(R u99 Z2010 99),Z5785,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2782⟩,⟨⟨Z362,Z3842,Z362,Z362⟩,⟨(R u89 Z1383 89),Z5315,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2150,Z2979⟩,⟨⟨Z557,Z4801,Z557,Z557⟩,⟨Z1561,Z5472,Z1561,Z1561⟩,(R u109 Z2325 109),(R u109 Z3141 109)⟩,⟨⟨Z790,(R Z4935 u76 76),Z790,Z790⟩,⟨(R u99 Z1798 99),Z5649,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u49 Z2493 49),Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3313,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z827,(R Z5010 u76 76),Z827,Z827⟩,⟨Z1855,Z5713,Z1855,Z1855⟩,(R u113 Z2554 113)⟩,⟨⟨Z288,Z3633,Z288,Z288⟩,⟨(R u84 Z1219 84),Z5217,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2042,(R Z5820 u106 106),Z2042,Z2042⟩,(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3881,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u89 Z1486 89),Z5369,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u99 Z2233 99),Z3024⟩,⟨⟨Z685,Z4864,Z685,Z685⟩,⟨Z1591,Z5505,Z1591,Z1591⟩,(R u45 Z2397 45),Z3201⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨(R u84 Z1011 84),(R (R Z5040 u76 76) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,Z2681⟩,⟨⟨Z320,Z3722,Z320,Z320⟩,⟨(R u89 (R Z1283 u81 81) 89),Z5268,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,⟨Z2058,(R Z5847 u106 106),Z2058,Z2058⟩,Z2880⟩,⟨⟨(R u10 Z476 10),(R Z4663 u106 106),(R u10 Z476 10),(R u10 Z476 10)⟩,⟨Z1530,Z5420,Z1530,Z1530⟩,Z2263,Z3058⟩,⟨⟨Z732,(R Z4886 u106 106),Z732,Z732⟩,⟨Z1642,Z5583,Z1642,Z1642⟩,Z2455,(R u119 Z3242 119)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3420,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z5073,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1971,Z5758,Z1971,Z1971⟩,Z2760⟩,⟨⟨Z343,Z3787,Z343,Z343⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨Z2075,Z5877,Z2075,Z2075⟩,Z2959⟩,⟨⟨Z529,Z4775,Z529,Z529⟩,⟨Z1548,Z5456,Z1548,Z1548⟩,(R u45 Z2299 45),Z3095⟩,⟨⟨Z771,(R (R Z4914 u76 76) u106 106),Z771,Z771⟩,⟨Z1735,Z5631,Z1735,Z1735⟩,Z2479,Z3271⟩⟩,⟨⟨⟨Z262,Z3522,Z262,Z262⟩,⟨(R Z1126 u85 85),(R Z5175 u106 106),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u99 Z2016 99),Z5794,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2786⟩,⟨⟨Z382,Z3848,Z382,Z382⟩,⟨(R u20 Z1414 20),Z5322,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2157,(R Z2993 u106 106)⟩,⟨⟨(R Z562 u76 76),Z4810,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1566,Z5483,Z1566,Z1566⟩,(R u45 Z2330 45),Z3153⟩,⟨⟨Z800,(R Z4946 u76 76),Z800,Z800⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5654,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u49 Z2499 49),Z3287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),(R (R Z5022 u76 76) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1861,Z5721,Z1861,Z1861⟩,Z2574⟩,⟨⟨Z294,Z3641,Z294,Z294⟩,⟨(R u84 Z1226 84),Z5239,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2046,Z5829,Z2046,Z2046⟩,(R Z2861 u55 55)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3889,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1513,Z5382,Z1513,Z1513⟩,Z2243,Z3032⟩,⟨⟨Z705,Z4871,Z705,Z705⟩,⟨Z1600,(R Z5525 u106 106),Z1600,Z1600⟩,(R u109 Z2411 109),Z3205⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3380,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1015 84),(R Z5044 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1957,Z5744,Z1957,Z1957⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨Z324,Z3729,Z324,Z324⟩,⟨Z1288,Z5275,Z1288,Z1288⟩,⟨Z2062,(R Z5851 u106 106),Z2062,Z2062⟩,(R u49 Z2895 49)⟩,⟨⟨(R u10 Z480 10),(R Z4742 u76 76),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1534,Z5441,Z1534,Z1534⟩,Z2267,Z3078⟩,⟨⟨Z751,Z4895,Z751,Z751⟩,⟨Z1648,Z5603,Z1648,Z1648⟩,Z2460,(R u119 Z3252 119)⟩⟩,⟨⟨⟨Z194,Z3427,Z194,Z194⟩,⟨(R u21 Z1086 21),Z5086,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1975,Z5764,Z1975,Z1975⟩,Z2773⟩,⟨⟨Z348,Z3813,Z348,Z348⟩,⟨(R u89 Z1371 89),Z5299,(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨Z2080,Z5884,Z2080,Z2080⟩,Z2967⟩,⟨⟨Z535,Z4781,Z535,Z535⟩,⟨Z1552,Z5461,Z1552,Z1552⟩,(R u109 Z2316 109),Z3101⟩,⟨⟨Z775,(R Z4919 u76 76),Z775,Z775⟩,⟨Z1751,Z5638,Z1751,Z1751⟩,Z2483,Z3275⟩⟩,⟨⟨⟨Z269,Z3599,Z269,Z269⟩,⟨(R u21 Z1143 21),Z5192,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,(R u119 Z2821 119)⟩,⟨⟨Z389,Z3853,Z389,Z389⟩,⟨(R u84 Z1431 84),Z5339,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u99 Z2217 99),(R Z2998 u106 106)⟩,⟨⟨Z572,Z4838,Z572,Z572⟩,⟨Z1571,(R Z5488 u106 106),Z1571,Z1571⟩,(R u45 Z2335 45),Z3173⟩,⟨⟨Z806,(R Z4962 u76 76),Z806,Z806⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,(R u113 Z2507 113),Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3302,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z817,(R Z4985 u76 76),Z817,Z817⟩,⟨(R u99 Z1845 99),Z5697,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z275,Z3608,Z275,Z275⟩,⟨(R u119 Z1175 119),Z5206,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z2035,Z5811,Z2035,Z2035⟩,(R u119 Z2829 119)⟩,⟨⟨Z399,Z3858,Z399,Z399⟩,⟨(R u21 Z1449 21),Z5361,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2222,Z3007⟩,⟨⟨(R u109 Z657 109),Z4854,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1577,Z5495,Z1577,Z1577⟩,(R u109 Z2364 109),Z3191⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z970 84),(R (R Z5029 u76 76) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u109 Z1906 109),Z5729,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2667 84)⟩,⟨⟨Z299,Z3688,Z299,Z299⟩,⟨(R u89 Z1265 89),Z5260,(R u89 Z1265 89),(R u89 Z1265 89)⟩,⟨Z2051,(R Z5838 u106 106),Z2051,Z2051⟩,(R u119 Z2868 119)⟩,⟨⟨(R u10 Z466 10),(R Z4111 u76 76),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1522,Z5395,Z1522,Z1522⟩,Z2254,(R Z3047 u115 115)⟩,⟨⟨(R Z718 u74 74),Z4877,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1605,Z5560,Z1605,Z1605⟩,(R u109 Z2422 109),Z3210⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3388,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1020 84),(R Z5052 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1964,Z5749,Z1964,Z1964⟩,Z2748⟩,⟨⟨Z332,Z3761,Z332,Z332⟩,⟨(R u89 Z1318 89),Z5281,(R u89 Z1318 89),(R u89 Z1318 89)⟩,⟨Z2067,Z5863,Z2067,Z2067⟩,(R u113 Z2930 113)⟩,⟨⟨(R u10 Z485 10),(R Z4748 u76 76),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1541,Z5449,Z1541,Z1541⟩,Z2285,Z3084⟩,⟨⟨Z758,Z4900,Z758,Z758⟩,⟨Z1656,(R Z5618 u106 106),Z1656,Z1656⟩,Z2470,Z3264⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3471,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1119,(R Z5120 u106 106),Z1119,Z1119⟩,⟨(R (R Z2003 u35 35) u55 55),Z5781,(R (R Z2003 u35 35) u55 55),(R (R Z2003 u35 35) u55 55)⟩,Z2779⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨(R u89 Z1380 89),Z5308,(R u89 Z1380 89),(R u89 Z1380 89)⟩,⟨(R u109 Z2122 109),Z5890,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2972⟩,⟨⟨Z551,Z4790,Z551,Z551⟩,⟨Z1557,Z5468,Z1557,Z1557⟩,(R u109 Z2322 109),(R u45 Z3121 45)⟩,⟨⟨Z784,(R Z4931 u76 76),Z784,Z784⟩,⟨(R (R Z1762 u97 97) u106 106),Z5646,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u49 Z2490 49),Z3280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3308,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u76 76),(R Z5006 u76 76),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨(R u99 Z1849 99),Z5704,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2550 113)⟩,⟨⟨Z282,Z3613,Z282,Z282⟩,⟨(R u84 Z1213 84),Z5213,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2039,(R Z5817 u106 106),Z2039,Z2039⟩,(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨(R u89 Z1479 89),(R Z5366 u106 106),(R u89 Z1479 89),(R u89 Z1479 89)⟩,(R u99 Z2229 99),Z3021⟩,⟨⟨Z671,Z4858,Z671,Z671⟩,⟨Z1586,Z5502,Z1586,Z1586⟩,(R u45 Z2385 45),Z3197⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R Z5037 u76 76) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1936,(R Z5735 u106 106),Z1936,Z1936⟩,(R u84 Z2673 84)⟩,⟨⟨Z309,Z3692,Z309,Z309⟩,⟨(R u89 Z1277 89),Z5265,(R u89 Z1277 89),(R u89 Z1277 89)⟩,⟨Z2055,(R Z5843 u106 106),Z2055,Z2055⟩,(R u119 Z2874 119)⟩,⟨⟨(R u10 Z473 10),Z4327,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1526,Z5410,Z1526,Z1526⟩,Z2260,Z3052⟩,⟨⟨Z724,Z4881,Z724,Z724⟩,⟨Z1616,Z5573,Z1616,Z1616⟩,Z2452,(R Z3236 u55 55)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3415,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z5062,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1968,(R Z5754 u106 106),Z1968,Z1968⟩,Z2757⟩,⟨⟨Z336,Z3769,Z336,Z336⟩,⟨Z1327,Z5287,Z1327,Z1327⟩,⟨Z2071,Z5873,Z2071,Z2071⟩,Z2946⟩,⟨⟨Z521,Z4760,Z521,Z521⟩,⟨Z1545,Z5453,Z1545,Z1545⟩,(R Z2293 u76 76),Z3090⟩,⟨⟨Z767,(R Z4910 u76 76),Z767,Z767⟩,⟨Z1723,Z5624,Z1723,Z1723⟩,Z2476,Z3268⟩⟩,⟨⟨⟨Z247,Z3517,Z247,Z247⟩,⟨(R Z1123 u85 85),Z5147,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u119 Z2011 119),(R Z5789 u106 106),(R u119 Z2011 119),(R u119 Z2011 119)⟩,Z2783⟩,⟨⟨Z368,Z3843,Z368,Z368⟩,⟨Z1384,Z5316,Z1384,Z1384⟩,(R u10 Z2151 10),Z2983⟩,⟨⟨(R Z559 u76 76),Z4802,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1562,Z5476,Z1562,Z1562⟩,(R u109 Z2326 109),(R u109 Z3143 109)⟩,⟨⟨Z795,(R Z4941 u76 76),Z795,Z795⟩,⟨(R u99 Z1800 99),Z5651,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u49 Z2495 49),Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3314,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z828 u76 76),(R Z5011 u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,(R u113 Z2555 113)⟩,⟨⟨Z289,Z3635,Z289,Z289⟩,⟨(R u84 Z1220 84),Z5218,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2043,Z5823,Z2043,Z2043⟩,Z2840⟩,⟨⟨(R u65 Z443 65),Z3885,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1497 u85 85),Z5370,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u99 Z2235 99),Z3026⟩,⟨⟨(R u10 Z688 10),Z4867,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1593,Z5506,Z1593,Z1593⟩,(R u45 Z2398 45),Z3202⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1012 84),(R (R Z5041 u76 76) u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1953,Z5739,Z1953,Z1953⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z321,Z3725,Z321,Z321⟩,⟨(R u89 (R Z1285 u81 81) 89),(R Z5270 u106 106),(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,⟨Z2059,(R Z5848 u106 106),Z2059,Z2059⟩,Z2886⟩,⟨⟨(R u10 Z477 10),Z4727,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨Z1531,Z5429,Z1531,Z1531⟩,Z2264,Z3064⟩,⟨⟨Z741,Z4889,Z741,Z741⟩,⟨Z1644,Z5585,Z1644,Z1644⟩,Z2456,Z3244⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3422,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,Z5077,Z1076,Z1076⟩,⟨Z1972,Z5759,Z1972,Z1972⟩,Z2763⟩,⟨⟨Z344,Z3792,Z344,Z344⟩,⟨Z1360,(R Z5294 u106 106),Z1360,Z1360⟩,⟨Z2077,Z5880,Z2077,Z2077⟩,Z2962⟩,⟨⟨Z531,Z4778,Z531,Z531⟩,⟨Z1549,(R Z5457 u106 106),Z1549,Z1549⟩,(R u109 Z2313 109),Z3097⟩,⟨⟨Z772,(R Z4915 u76 76),Z772,Z772⟩,⟨Z1736,(R Z5632 u106 106),Z1736,Z1736⟩,Z2480,Z3272⟩⟩,⟨⟨⟨Z263,Z3524,Z263,Z263⟩,⟨(R Z1127 u85 85),Z5178,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z5797 u106 106),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,(R u119 Z2815 119)⟩,⟨⟨Z383,Z3849,Z383,Z383⟩,⟨(R u84 Z1422 84),Z5323,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2189,(R Z2995 u106 106)⟩,⟨⟨(R Z563 u76 76),Z4811,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1567,Z5484,Z1567,Z1567⟩,(R u45 Z2331 45),Z3158⟩,⟨⟨Z802,(R Z4948 u76 76),Z802,Z802⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u115 115),Z5658,(R (R u99 (R Z1814 u97 97) 99) u115 115),(R (R u99 (R Z1814 u97 97) 99) u115 115)⟩,(R u49 Z2500 49),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z924 84),(R Z5023 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1862,Z5722,Z1862,Z1862⟩,(R (R Z2600 u35 35) u55 55)⟩,⟨⟨Z295,Z3652,Z295,Z295⟩,⟨(R u84 Z1227 84),(R Z5240 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,Z5830,Z2047,Z2047⟩,(R Z2864 u55 55)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3890,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1514,(R Z5383 u106 106),Z1514,Z1514⟩,Z2246,Z3035⟩,⟨⟨Z711,Z4872,Z711,Z711⟩,⟨Z1601,Z5539,Z1601,Z1601⟩,(R u109 Z2412 109),Z3206⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3382,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1016 84),(R Z5045 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨Z325,Z3730,Z325,Z325⟩,⟨(R u10 Z1304 10),Z5276,(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2063,Z5853,Z2063,Z2063⟩,(R u113 Z2921 113)⟩,⟨⟨(R u10 Z481 10),(R (R Z4744 u76 76) u106 106),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1535,Z5442,Z1535,Z1535⟩,Z2268,Z3079⟩,⟨⟨Z753,Z4896,Z753,Z753⟩,⟨Z1652,Z5606,Z1652,Z1652⟩,Z2461,(R u119 Z3254 119)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3428,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,Z5091,Z1096,Z1096⟩,⟨Z1976,(R Z5769 u106 106),Z1976,Z1976⟩,Z2774⟩,⟨⟨Z349,Z3814,Z349,Z349⟩,⟨Z1373,Z5302,Z1373,Z1373⟩,⟨Z2081,Z5885,Z2081,Z2081⟩,Z2968⟩,⟨⟨Z536,Z4783,Z536,Z536⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,(R u109 Z2317 109),Z3102⟩,⟨⟨Z776,(R Z4922 u76 76),Z776,Z776⟩,⟨Z1757,Z5639,Z1757,Z1757⟩,Z2484,Z3276⟩⟩,⟨⟨⟨Z270,Z3601,Z270,Z270⟩,⟨(R u119 Z1164 119),Z5197,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z2031,Z5803,Z2031,Z2031⟩,(R u119 Z2822 119)⟩,⟨⟨Z390,Z3854,Z390,Z390⟩,⟨(R u84 Z1435 84),Z5341,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2218,Z2999⟩,⟨⟨(R u10 Z578 10),Z4844,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1572,(R Z5490 u106 106),Z1572,Z1572⟩,(R u109 Z2357 109),Z3176⟩,⟨⟨Z807,(R Z4964 u76 76),Z807,Z807⟩,⟨Z1829,Z5668,Z1829,Z1829⟩,(R u113 Z2508 113),Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3303,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z818,(R Z4986 u76 76),Z818,Z818⟩,⟨(R u99 Z1846 99),Z5698,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u49 Z2528 49)⟩,⟨⟨Z276,Z3609,Z276,Z276⟩,⟨(R Z1176 u85 85),Z5209,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z2036,Z5812,Z2036,Z2036⟩,(R u119 Z2833 119)⟩,⟨⟨Z401,Z3860,Z401,Z401⟩,⟨(R u89 Z1474 89),Z5363,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R u99 Z2223 99),Z3009⟩,⟨⟨(R u109 Z659 109),Z4855,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1578,Z5499,Z1578,Z1578⟩,(R u109 Z2365 109),Z3193⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3324,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R Z988 u81 81) u115 115),(R Z5030 u76 76),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u109 Z1917 109),Z5730,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u84 Z2669 84)⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R u89 Z1267 89),(R Z5261 u106 106),(R u89 Z1267 89),(R u89 Z1267 89)⟩,⟨Z2052,(R Z5839 u106 106),Z2052,Z2052⟩,(R u119 Z2869 119)⟩,⟨⟨(R u10 Z470 10),Z4175,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨Z1523,Z5396,Z1523,Z1523⟩,Z2255,(R Z3049 u115 115)⟩,⟨⟨(R Z719 u74 74),Z4878,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1606,(R Z5567 u106 106),Z1606,Z1606⟩,(R u109 Z2423 109),Z3211⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3395,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1021 84),(R Z5053 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1965,Z5750,Z1965,Z1965⟩,Z2749⟩,⟨⟨Z333,Z3763,Z333,Z333⟩,⟨(R u89 Z1319 89),Z5282,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨Z2068,Z5865,Z2068,Z2068⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z512,(R Z4749 u76 76),Z512,Z512⟩,⟨Z1542,Z5450,Z1542,Z1542⟩,(R (R Z2290 u76 76) u106 106),Z3085⟩,⟨⟨Z759,Z4901,Z759,Z759⟩,⟨Z1657,Z5619,Z1657,Z1657⟩,Z2472,Z3265⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3472,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1120,Z5134,Z1120,Z1120⟩,⟨(R u119 Z2006 119),Z5782,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2780⟩,⟨⟨Z355,Z3829,Z355,Z355⟩,⟨(R u89 Z1381 89),Z5309,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R u109 Z2128 109),Z2973⟩,⟨⟨Z554,Z4797,Z554,Z554⟩,⟨Z1558,Z5469,Z1558,Z1558⟩,(R u109 Z2323 109),(R u109 Z3134 109)⟩,⟨⟨Z785,(R Z4932 u76 76),Z785,Z785⟩,⟨(R (R Z1763 u97 97) u106 106),Z5647,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u49 Z2491 49),Z3281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3309,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z825 u76 76),(R Z5007 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u99 Z1852 99),Z5708,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u113 Z2551 113)⟩,⟨⟨Z286,Z3620,Z286,Z286⟩,⟨(R u84 Z1214 84),Z5214,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2040,(R Z5818 u106 106),Z2040,Z2040⟩,(R u119 Z2837 119)⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,⟨(R u89 Z1480 89),Z5367,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u99 Z2230 99),Z3022⟩,⟨⟨(R u10 Z682 10),Z4859,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1588,Z5503,Z1588,Z1588⟩,(R u45 Z2393 45),Z3199⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1009 84),(R (R Z5038 u76 76) u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1937,(R Z5736 u106 106),Z1937,Z1937⟩,(R u84 Z2674 84)⟩,⟨⟨Z310,Z3713,Z310,Z310⟩,⟨(R u89 Z1280 89),Z5266,(R u89 Z1280 89),(R u89 Z1280 89)⟩,⟨Z2056,(R Z5844 u106 106),Z2056,Z2056⟩,(R u119 Z2875 119)⟩,⟨⟨(R u10 Z474 10),Z4579,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨Z1527,Z5411,Z1527,Z1527⟩,Z2261,Z3053⟩,⟨⟨Z729,(R Z4883 u106 106),Z729,Z729⟩,⟨Z1635,Z5577,Z1635,Z1635⟩,Z2453,(R u119 Z3239 119)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3417,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5069,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1969,Z5756,Z1969,Z1969⟩,Z2758⟩,⟨⟨Z340,Z3771,Z340,Z340⟩,⟨Z1332,Z5288,Z1332,Z1332⟩,⟨Z2073,Z5874,Z2073,Z2073⟩,Z2950⟩,⟨⟨Z522,Z4769,Z522,Z522⟩,⟨Z1546,Z5454,Z1546,Z1546⟩,(R (R Z2294 u76 76) u106 106),Z3091⟩,⟨⟨Z768,(R Z4912 u76 76),Z768,Z768⟩,⟨Z1733,Z5626,Z1733,Z1733⟩,Z2477,Z3269⟩⟩,⟨⟨⟨Z258,Z3519,Z258,Z258⟩,⟨(R Z1124 u85 85),Z5161,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u119 Z2013 119),Z5792,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z2784⟩,⟨⟨Z379,Z3845,Z379,Z379⟩,⟨Z1386,Z5318,Z1386,Z1386⟩,(R u10 Z2152 10),Z2985⟩,⟨⟨(R Z560 u76 76),Z4808,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1563,Z5477,Z1563,Z1563⟩,(R u109 Z2327 109),(R u109 Z3147 109)⟩,⟨⟨Z796,(R Z4943 u76 76),Z796,Z796⟩,⟨(R u99 Z1809 99),Z5652,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u49 Z2496 49),Z3285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3315,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u76 76),(R Z5012 u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1857,Z5717,Z1857,Z1857⟩,(R u113 Z2556 113)⟩,⟨⟨Z291,Z3637,Z291,Z291⟩,⟨(R u84 Z1221 84),Z5220,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2044,Z5826,Z2044,Z2044⟩,Z2854⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3887,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1500,Z5371,Z1500,Z1500⟩,Z2238,Z3028⟩,⟨⟨Z699,Z4868,Z699,Z699⟩,⟨Z1596,Z5507,Z1596,Z1596⟩,(R u109 Z2409 109),Z3203⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3376,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1013 84),(R Z5042 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z322,Z3726,Z322,Z322⟩,⟨(R u89 (R Z1286 u81 81) 89),Z5272,(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,⟨Z2060,(R Z5849 u106 106),Z2060,Z2060⟩,Z2892⟩,⟨⟨(R u10 Z478 10),(R Z4733 u76 76),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1532,Z5438,Z1532,Z1532⟩,Z2265,Z3066⟩,⟨⟨Z743,Z4890,Z743,Z743⟩,⟨Z1646,Z5586,Z1646,Z1646⟩,Z2457,(R u119 Z3246 119)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3424,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u21 Z1084 21),Z5079,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1973,Z5760,Z1973,Z1973⟩,Z2771⟩,⟨⟨Z346,Z3810,Z346,Z346⟩,⟨(R u89 Z1368 89),(R Z5295 u106 106),(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨Z2078,Z5881,Z2078,Z2078⟩,Z2963⟩,⟨⟨Z533,Z4779,Z533,Z533⟩,⟨Z1550,Z5459,Z1550,Z1550⟩,(R u109 Z2314 109),Z3099⟩,⟨⟨Z773,(R Z4916 u76 76),Z773,Z773⟩,⟨Z1737,(R Z5633 u106 106),Z1737,Z1737⟩,Z2481,Z3273⟩⟩,⟨⟨⟨Z267,Z3525,Z267,Z267⟩,⟨Z1129,Z5188,Z1129,Z1129⟩,⟨(R u99 Z2021 99),(R Z5798 u106 106),(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R u119 Z2816 119)⟩,⟨⟨Z387,Z3850,Z387,Z387⟩,⟨(R u84 Z1425 84),Z5325,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2199,(R Z2996 u106 106)⟩,⟨⟨(R u10 Z566 10),Z4812,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1568,Z5486,Z1568,Z1568⟩,(R u45 Z2332 45),Z3169⟩,⟨⟨Z803,(R Z4955 u76 76),Z803,Z803⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u115 115),Z5659,(R (R u99 (R Z1815 u97 97) 99) u115 115),(R (R u99 (R Z1815 u97 97) 99) u115 115)⟩,(R u49 Z2502 49),Z3292⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3320,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),(R Z5024 u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1870,Z5726,Z1870,Z1870⟩,(R u20 Z2646 20)⟩,⟨⟨Z296,Z3654,Z296,Z296⟩,⟨Z1232,Z5242,Z1232,Z1232⟩,⟨Z2048,Z5832,Z2048,Z2048⟩,(R Z2865 u55 55)⟩,⟨⟨(R u10 Z460 10),Z3892,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1518,Z5385,Z1518,Z1518⟩,Z2249,Z3041⟩,⟨⟨Z712,Z4873,Z712,Z712⟩,⟨Z1602,Z5540,Z1602,Z1602⟩,(R u109 Z2419 109),Z3207⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1017 84),(R Z5047 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1961,Z5746,Z1961,Z1961⟩,Z2734⟩,⟨⟨Z326,Z3732,Z326,Z326⟩,⟨(R u10 Z1307 10),(R Z5278 u106 106),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2064,Z5854,Z2064,Z2064⟩,(R u113 Z2924 113)⟩,⟨⟨(R u10 Z482 10),(R Z4745 u76 76),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1536,Z5443,Z1536,Z1536⟩,Z2273,Z3080⟩,⟨⟨Z755,Z4897,Z755,Z755⟩,⟨Z1653,Z5607,Z1653,Z1653⟩,Z2467,(R u119 Z3255 119)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3430,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1116,Z5098,Z1116,Z1116⟩,⟨Z1977,(R Z5771 u106 106),Z1977,Z1977⟩,Z2775⟩,⟨⟨Z350,Z3816,Z350,Z350⟩,⟨Z1374,Z5303,Z1374,Z1374⟩,⟨Z2082,Z5886,Z2082,Z2082⟩,Z2969⟩,⟨⟨Z537,Z4784,Z537,Z537⟩,⟨Z1554,Z5463,Z1554,Z1554⟩,(R u109 Z2319 109),Z3103⟩,⟨⟨Z777,(R Z4924 u76 76),Z777,Z777⟩,⟨(R (R Z1759 u97 97) u106 106),Z5641,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2485,Z3277⟩⟩,⟨⟨⟨Z271,Z3602,Z271,Z271⟩,⟨(R u119 Z1165 119),Z5199,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,(R u119 Z2823 119)⟩,⟨⟨Z393,Z3855,Z393,Z393⟩,⟨(R u84 Z1438 84),Z5350,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2219,Z3002⟩,⟨⟨(R u45 Z622 45),Z4850,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1573,(R Z5491 u106 106),Z1573,Z1573⟩,(R u109 Z2358 109),Z3185⟩,⟨⟨Z811,(R Z4973 u76 76),Z811,Z811⟩,⟨(R Z1839 u35 35),Z5675,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u113 Z2515 113),Z3297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529665 ok529665)
