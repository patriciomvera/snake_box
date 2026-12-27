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
private def s529095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445854497302812360920) (lf 57349) (lf 57349)) (node (lf 18144022437905) (lf 123151745310744) (lf 18144022437905) (lf 18144022437905)) (node (lf 140200551833759) (lf 7600923344060025405484) (lf 140200551833759) (lf 140200551833759)) (lf 1826971)) (node (node (lf 81000834017446539126980612) (lf 70927023841345) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315267629) (lf 8265006115321614434320) (lf 7315267629) (lf 7315267629)) (node (lf 117661570236550) (lf 8855256909476329340980) (lf 117661570236550) (lf 117661570236550)) (lf 942181)) (node (node (lf 114908697059465) (lf 3260687) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 100061195714584) (lf 1499191) (lf 1499191)) (node (lf 6375989263) (lf 9150512907644345892928) (lf 6375989263) (lf 6375989263)) (lf 132507057823949)) (node (node (lf 31338296188951) (lf 3211609) (lf 31338296188951) (lf 31338296188951)) (node (lf 95509714816837451367415836) (lf 918820091528314908) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16309182611) (lf 1144031961552699476) (lf 16309182611) (lf 16309182611)) (lf 112434676557187076642734132))) (node (node (node (lf 1204363) (lf 2072701) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 1008918473160097859) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96718788228421268288176160) (lf 9298276000423524368428) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16980353181)) (node (node (lf 112710479093893) (lf 116061638510497148659695680) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062952877965025420) (lf 9298086833846011674640) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399305) (lf 7896071254737473241142) (lf 14027399305) (lf 14027399305)) (lf 7315693637)) (node (node (lf 188435) (lf 3522841) (lf 188435) (lf 188435)) (node (lf 9076653869361651826838) (lf 927853678659469336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62128917192783) (lf 918844280784126024) (lf 62128917192783) (lf 62128917192783)) (lf 1648379043114500142)) (node (node (lf 4093911069) (lf 3309923) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472861) (lf 7600842271570151194654) (lf 139101174472861) (lf 139101174472861)) (node (lf 135804250415255) (lf 9372026976508780085344) (lf 135804250415255) (lf 135804250415255)) (lf 66528440148023))) (node (node (node (lf 9597689991) (lf 141304224522429) (lf 9597689991) (lf 9597689991)) (node (lf 1008911880453079184) (lf 6420169578360718196752) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545776) (lf 8855301942174068244526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17114587295)) (node (node (lf 81605370723245044590043142) (lf 141303956250849) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4362477613) (lf 9372062961325334003728) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 1135007169977679926) (lf 1679437) (lf 1679437)) (lf 1892519)) (node (node (lf 10182981059645553180676) (lf 3326251) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4094124059) (lf 136347495596056) (lf 4094124059) (lf 4094124059)) (node (lf 101553901350691461298487312) (lf 7896134317226884448332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 141303419117745)) (node (node (lf 990895282853224588) (lf 3482023) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738356211743) (lf 9150449838557864919070) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769429) (lf 1998964) (lf 66526963769429) (lf 66526963769429)) (lf 140204310421719))) (node (node (node (lf 900799099506311300) (lf 141304358985975) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450149) (lf 7527055287578597376016) (lf 1450149) (lf 1450149)) (node (lf 112713432342661) (lf 9371873826633658515502) (lf 112713432342661) (lf 112713432342661)) (lf 123710025113761)) (node (node (lf 7600770206283894702214) (lf 3260675) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550856851) (lf 900814488306286616) (lf 12550856851) (lf 12550856851)) (node (lf 130306155323533) (lf 9298023806540972556346) (lf 130306155323533) (lf 130306155323533)) (lf 68727060930637)) (node (node (lf 84023517546408279781031942) (lf 3547567) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33539064504349) (lf 7379472334386467536924) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506252353741) (lf 1080977167783460942) (lf 132506252353741) (lf 132506252353741)) (lf 1990867)) (node (node (lf 87421577519247) (lf 3449251) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691405487) (lf 9372062969021915398174) (lf 106115691405487) (lf 106115691405487)) (lf 136903762043081) (lf 113643491687329514818043960)))) (node (node (node (node (lf 90119) (lf 9445854497302006923448) (lf 90119) (lf 90119)) (node (lf 53328528793617) (lf 1008892084880957468) (lf 53328528793617) (lf 53328528793617)) (node (lf 9371810785588751548574) (lf 8855301941074556616748) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1663131)) (node (node (lf 86321394720907) (lf 70927023743073) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723149) (lf 7527172381168909221904) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 927840484922605620) (lf 1646665) (lf 1646665)) (lf 942147)) (node (node (lf 88520417976457) (lf 3178773) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639127) (lf 864793387331960856) (lf 12416639127) (lf 12416639127)) (node (lf 122609573945487) (lf 1080969471202066496) (lf 122609573945487) (lf 122609573945487)) (lf 9298240007368016167084)) (node (node (lf 2080612379) (lf 3342681) (lf 2080612379) (lf 2080612379)) (node (lf 106115557187741) (lf 1080949679992766492) (lf 106115557187741) (lf 106115557187741)) (node (lf 5973385285) (lf 1117024657037197396) (lf 5973385285) (lf 5973385285)) (lf 1135043461982863588))) (node (node (node (lf 106501) (lf 68727329366077) (lf 106501) (lf 106501)) (node (lf 123705863954589) (lf 1080981565829988419) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421873) (lf 7896026214343152943150) (lf 106115691421873) (lf 106115691421873)) (lf 8523620447)) (node (node (lf 7527046286980976582794) (lf 141304359002353) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 385063) (lf 1080943082922999824) (lf 385063) (lf 385063)) (node (lf 128107132035269) (lf 900819986669961270) (lf 128107132035269) (lf 128107132035269)) (lf 16443580645)) (node (node (lf 1269907) (lf 3211553) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 1080976068271767576) (lf 4362543157) (lf 4362543157)) (node (lf 62127843418185) (lf 9150503904843137646664) (lf 62127843418185) (lf 62127843418185)) (lf 8657969261)) (node (node (lf 88521223397517) (lf 3244397) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905906333) (lf 8855220868584682405918) (lf 139100905906333) (lf 139100905906333)) (node (lf 14967038103) (lf 9372063014101892137072) (lf 14967038103) (lf 14967038103)) (lf 69826975031351))) (node (node (node (lf 11208351879) (lf 139104127525053) (lf 11208351879) (lf 11208351879)) (node (lf 12148056197) (lf 8855139796094808195088) (lf 12148056197) (lf 12148056197)) (node (lf 9445602263833815416992) (lf 7527172397661583638574) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 53332287299617)) (node (node (lf 87420906365063) (lf 9482770506747171700960) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460911) (lf 918820090991050776) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162573) (lf 9298122883533751631926) (lf 59928820162573) (lf 59928820162573)) (lf 16175145191)) (node (node (lf 47830836387863) (lf 3244349) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528627387) (lf 1080981565829988376) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709085573325) (lf 1080976068271833164) (lf 123709085573325) (lf 123709085573325)) (lf 1153054011597390000)) (node (node (lf 34636831121423) (lf 3277173) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823350956063) (lf 8265042151815214858270) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769417) (lf 9372063017957968363702))) (node (node (node (lf 122891) (lf 140204578889919) (lf 122891) (lf 122891)) (node (lf 1450121) (lf 8264925050528321617936) (lf 1450121) (lf 1450121)) (node (lf 112163609419908) (lf 1135002771931168814) (lf 112163609419908) (lf 112163609419908)) (lf 141302345474209)) (node (node (lf 7600842271574514024582) (lf 3326211) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 133053390684306) (lf 963864884028997656) (lf 133053390684306) (lf 133053390684306)) (node (lf 130306960629901) (lf 9372026955618059157562) (lf 130306960629901) (lf 130306960629901)) (lf 13429788193594314358860)) (node (node (lf 100615985488007) (lf 3260741) (lf 100615985488007) (lf 100615985488007)) (node (lf 35738221977645) (lf 783712102706954268) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709085524113) (lf 8855401038958056620110) (lf 123709085524113) (lf 123709085524113)) (lf 68727597867061)) (node (node (lf 122608365592719) (lf 3416479) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691372703) (lf 7600842279266732589100) (lf 106115691372703) (lf 106115691372703)) (lf 136354006221000) (lf 136905775554793)))) (node (node (node (node (lf 548875) (lf 16980599027) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 1008893184392585246) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 8855355984270085161004) (lf 1581121) (lf 1581121)) (lf 6510321741)) (node (node (lf 112710479093899) (lf 70926889590849) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 8265060158517142978576) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532535098593320968) (lf 8855401024664405458996) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1990885)) (node (node (lf 114909770817673) (lf 3293461) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819292311) (lf 1008911876090232856) (lf 12819292311) (lf 12819292311)) (node (lf 1712209) (lf 9371909865326282195008) (lf 1712209) (lf 1712209)) (lf 9298240007367613317292)) (node (node (lf 12550643867) (lf 3375457) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021045) (lf 9150666010240467468316) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (lf 1135041812513980596))) (node (node (node (lf 13221568645) (lf 141304224768189) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893777) (lf 918813493921251344) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744817) (lf 8855274920576303972398) (lf 141300197744817) (lf 141300197744817)) (lf 15101321423)) (node (node (lf 25840603766799) (lf 141304358969537) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243471) (lf 8855401004873196158992) (lf 4228243471) (lf 4228243471)) (node (lf 8560262142083443753096) (lf 8855355989767643299894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443547845)) (node (node (lf 3557007385) (lf 3326241) (lf 3557007385) (lf 3557007385)) (node (lf 12416639157) (lf 113255335444504) (lf 12416639157) (lf 12416639157)) (node (lf 62127843418129) (lf 1117002666804412488) (lf 62127843418129) (lf 62127843418129)) (lf 8657969201)) (node (node (lf 121506840682637) (lf 3162479) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401632412) (lf 819741999237611550) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332287348821) (lf 1228822) (lf 53332287348821) (lf 53332287348821)) (lf 113038991888536552793096246))) (node (node (node (lf 1677860873) (lf 9445872513899808129212) (lf 1677860873) (lf 1677860873)) (node (lf 15503581351) (lf 6862963493724590800912) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 8855355985369596788782) (lf 46734412161093) (lf 46734412161093)) (lf 106389051217826615441096736)) (node (node (lf 113811198713999) (lf 9482770504547611443392) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 1008892084880637976) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 9371954895824997842998) (lf 114912724082829) (lf 114912724082829)) (lf 16175145161)) (node (node (lf 30238650327047) (lf 3244351) (lf 30238650327047) (lf 30238650327047)) (node (lf 16845889723) (lf 1117024657037197336) (lf 16845889723) (lf 16845889723)) (node (lf 132505178595529) (lf 8855446073854818779212) (lf 132505178595529) (lf 132505178595529)) (lf 7986913395)) (node (node (lf 88521357615247) (lf 3211639) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 8855364983772758523934) (lf 69823216672799) (lf 69823216672799)) (lf 103972048137830297584173128) (lf 9372058511608756486326))) (node (node (node (lf 13624270987) (lf 9445881521099733975230) (lf 13624270987) (lf 13624270987)) (node (lf 1908873) (lf 9371729694952907980816) (lf 1908873) (lf 1908873)) (node (lf 14430101705) (lf 9371909855430677545006) (lf 14430101705) (lf 14430101705)) (lf 141302345375905)) (node (node (lf 44532435656719) (lf 3195149) (lf 44532435656719) (lf 44532435656719)) (node (lf 12685090997) (lf 95663149137944) (lf 12685090997) (lf 12685090997)) (node (lf 8707854109071898132620) (lf 9371846814931498893376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13429788191944442740780)) (node (node (lf 963857191810515078) (lf 3178833) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723839311917) (lf 9371729701549977747484) (lf 68723839311917) (lf 68723839311917)) (node (lf 8265082710607389065360) (lf 9150593980134220103758) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 68727329300565)) (node (node (lf 8191210140627843104910) (lf 3178881) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 6715425585324827770924) (lf 140200686117023) (lf 140200686117023)) (lf 104576584825608356753915930) (lf 141303956299961)))) (node (node (node (node (lf 1138821) (lf 17114816747) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 927837185984978990) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567481) (lf 8855401020266358947884) (lf 70922862567481) (lf 70922862567481)) (lf 16980386013)) (node (node (lf 112709673787525) (lf 70926621089889) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884109) (lf 927820693713305616) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012101) (lf 9372062981116543303732) (lf 15638012101) (lf 15638012101)) (lf 133056612319460)) (node (node (lf 7674638256168252850316) (lf 3227927) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388695) (lf 1008916274136809496) (lf 16577388695) (lf 16577388695)) (node (lf 44535523155985) (lf 9372026958916594040896) (lf 44535523155985) (lf 44535523155985)) (lf 8523669551)) (node (node (lf 6862900449933387776138) (lf 3162467) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138605) (lf 7527046288075924013086) (lf 106115557138605) (lf 106115557138605)) (node (lf 14564384979) (lf 9372026971011221946454) (lf 14564384979) (lf 14564384979)) (lf 66528440377431))) (node (node (node (lf 882795696314450053) (lf 141304224719069) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 864779649745649808) (lf 1008885487810838544) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197728433) (lf 7527136368864564609070) (lf 141300197728433) (lf 141300197728433)) (lf 17114587351)) (node (node (lf 81604190059559036492267526) (lf 141304224751841) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96768768655502) (lf 9371954874934276915216) (lf 96768768655502) (lf 96768768655502)) (node (lf 15772278987) (lf 963870381587464246) (lf 15772278987) (lf 15772278987)) (lf 843815)) (node (node (lf 10182981046451145162756) (lf 3195179) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 16711622837) (lf 1135020364117164056) (lf 16711622837) (lf 16711622837)) (node (lf 62128917192721) (lf 9298239987019668127816) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856721)) (node (node (lf 990879889489084556) (lf 3285391) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356244535) (lf 7527136360068471586846) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348761) (lf 1605700) (lf 53332287348761) (lf 53332287348761)) (lf 136905775538359))) (node (node (node (lf 13490004103) (lf 70927023792191) (lf 13490004103) (lf 13490004103)) (node (lf 1368229) (lf 8264916043329066860560) (lf 1368229) (lf 1368229)) (node (lf 97926681079912863791333380) (lf 8265069182209072152622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 106390194929469984315408416)) (node (node (lf 96217938911367) (lf 3195139) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686353) (lf 86867055984664) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323589) (lf 9372080996614564446262) (lf 130306155323589) (lf 130306155323589)) (lf 15906726091)) (node (node (lf 84023517438318590189256710) (lf 3375425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738222026797) (lf 6420178592157042720796) (lf 35738222026797) (lf 35738222026797)) (node (lf 132505178595473) (lf 9298276018015710412876) (lf 132505178595473) (lf 132505178595473)) (lf 2007283)) (node (node (lf 122606352326807) (lf 3309943) (lf 122606352326807) (lf 122606352326807)) (node (lf 96114251527134608856891422) (lf 8855446048566051340318) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 103972048137830297584074776) (lf 70926621139033))) (node (node (node (lf 42334217707533) (lf 2105473) (lf 42334217707533) (lf 42334217707533)) (node (lf 163830319906826) (lf 7379562399781945344016) (lf 163830319906826) (lf 163830319906826)) (node (lf 14430052487) (lf 9372026949020989390894) (lf 14430052487) (lf 14430052487)) (lf 9445746397716005126304)) (node (node (lf 88520417992845) (lf 3326221) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443154597) (lf 1144009971319816216) (lf 16443154597) (lf 16443154597)) (node (lf 5436465227) (lf 927847081992372288) (lf 5436465227) (lf 5436465227)) (lf 139104127639757)) (node (node (lf 7896026205551422750854) (lf 3293521) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723570745373) (lf 8855301932278463594524) (lf 68723570745373) (lf 68723570745373)) (node (lf 8855446076609772716176) (lf 9372081009808703979598) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 112434676557187077582389300)) (node (node (lf 18144022470681) (lf 3309953) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911243935) (lf 8855256905078282829868) (lf 105015911243935) (lf 105015911243935)) (lf 2056413) (lf 136905641238745))))) (node (node (node (node (node (lf 90117) (lf 9445854497302812360888) (lf 90117) (lf 90117)) (node (lf 35736342749209) (lf 131948912074776) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551768223) (lf 864785692092792876) (lf 140200551768223) (lf 140200551768223)) (lf 1728715)) (node (node (lf 81000834017453136398098442) (lf 70927023808625) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4094009357) (lf 8855301925681393827856) (lf 4094009357) (lf 4094009357)) (node (lf 126457663258758) (lf 9298023803242437673012) (lf 126457663258758) (lf 126457663258758)) (lf 827459)) (node (node (lf 97317584773263) (lf 3293455) (lf 97317584773263) (lf 97317584773263)) (node (lf 65424767508503) (lf 963870381587218456) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027448523) (lf 9298086860234290741312) (lf 14027448523) (lf 14027448523)) (lf 139104396091597)) (node (node (lf 48930482233367) (lf 3227993) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714830349899516968988) (lf 8855355975473992138780) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 133055269986450) (lf 1080987063388209236) (lf 133055269986450) (lf 133055269986450)) (lf 136905641320629))) (node (node (node (lf 80273610948740) (lf 70926889558125) (lf 80273610948740) (lf 80273610948740)) (node (lf 87046201075363972919787536) (lf 1080976068271767619) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96718788228421268019740704) (lf 9372062976718496792620) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1135030266232406172)) (node (node (lf 6346382602072256233604) (lf 116061638510497148122693696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 9371873810140984098832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638143177) (lf 8265006136212335362102) (lf 15638143177) (lf 15638143177)) (lf 7852564549)) (node (node (lf 10403111059) (lf 3490077) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 112155823800344) (lf 3825655861) (lf 3825655861)) (node (lf 53331750412305) (lf 7896125307828606435400) (lf 53331750412305) (lf 53331750412305)) (lf 1648386740366983214)) (node (node (lf 33537319477261) (lf 3342691) (lf 33537319477261) (lf 33537319477261)) (node (lf 103915996946589) (lf 783713202218582046) (lf 103915996946589) (lf 103915996946589)) (node (lf 16577650899) (lf 9372063005305799114848) (lf 16577650899) (lf 16577650899)) (lf 69826975260759))) (node (node (node (lf 10134560903) (lf 139104664527069) (lf 10134560903) (lf 10134560903)) (node (lf 1008911880453062800) (lf 7526974222785304559632) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595545760) (lf 9150449847353957941294) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9371954918370892693662)) (node (node (lf 81605370723245044522893318) (lf 141303956250817) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477585) (lf 711654505045000216) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (lf 8121098345)) (node (node (lf 1237015) (lf 3440941) (lf 1237015) (lf 1237015)) (node (lf 8254890043) (lf 138546787287064) (lf 8254890043) (lf 8254890043)) (node (lf 101553901350691461298454544) (lf 8855365009061525962828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153054011597586640)) (node (node (lf 1302559) (lf 3178869) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 9298023791147809767454) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332287332377) (lf 2015350) (lf 53332287332377) (lf 53332287332377)) (lf 140204310323415))) (node (node (node (lf 1138699) (lf 141304358985919) (lf 1138699) (lf 1138699)) (node (lf 1515685) (lf 7600842263873569800208) (lf 1515685) (lf 1515685)) (node (lf 125907571875973) (lf 963865983540953134) (lf 125907571875973) (lf 125907571875973)) (lf 123709890961617)) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102266796671122) (lf 918828887084204056) (lf 102266796671122) (lf 102266796671122)) (node (lf 130306960629957) (lf 9371810782835944980538) (lf 130306960629957) (lf 130306960629957)) (lf 62129722466349)) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (node (lf 68723570860085) (lf 7600833263271384809500) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709085556881) (lf 1117005965339295822) (lf 123709085556881) (lf 123709085556881)) (lf 2007157)) (node (node (lf 105014032031887) (lf 3187075) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691405471) (lf 6862972516317008347180) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930377) (lf 113643749955258445145505848)))) (node (node (node (node (lf 155655) (lf 9445854496202495295672) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 1080949679992627228) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588751483038) (lf 9150449846254446313516) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2056347)) (node (node (lf 95117487743115) (lf 70927023611969) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 8855337954478412857360) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852101) (lf 7896134304032744914996) (lf 48933703852101) (lf 48933703852101)) (lf 1594336947097862210)) (node (node (lf 97317584773261) (lf 3195157) (lf 97317584773261) (lf 97317584773261)) (node (lf 16577405111) (lf 900825483422728216) (lf 16577405111) (lf 16577405111)) (node (lf 13893197967) (lf 1144019866924777536) (lf 13893197967) (lf 13893197967)) (lf 8855504637150434525356)) (node (node (lf 3959676955) (lf 3359067) (lf 3959676955) (lf 3959676955)) (node (lf 139101174472891) (lf 1116978477548601372) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852466261) (lf 1135039055815114836) (lf 7852466261) (lf 7852466261)) (lf 9298276040563618513076))) (node (node (node (lf 4630618117) (lf 114852675792889672658419804) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910161) (lf 1144046255204073539) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691421857) (lf 8264961095818015064110) (lf 106115691421857) (lf 106115691421857)) (lf 6376054863)) (node (node (lf 7527046286980775231620) (lf 141304359002337) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243471) (lf 1116971880478834704) (lf 4228243471) (lf 4228243471)) (node (lf 114912455598217) (lf 9371846809433940754486) (lf 114912455598217) (lf 114912455598217)) (lf 15638241477)) (node (node (lf 1728659) (lf 3244321) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 1117004865827602456) (lf 4362543129) (lf 4362543129)) (node (lf 44535388905489) (lf 927851480038883400) (lf 44535388905489) (lf 44535388905489)) (lf 7584194641)) (node (node (lf 103914654638235) (lf 3260781) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084401006900703232156) (lf 9150368773764572102686) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16577650839) (lf 9372081028500401651824) (lf 16577650839) (lf 16577650839)) (lf 113039213253971786519593046))) (node (node (node (lf 1171591) (lf 9445872513900345131228) (lf 1171591) (lf 1171591)) (node (lf 1026919682631049348) (lf 6420178585559972954128) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 565315) (lf 7600959373956556062766) (lf 565315) (lf 565315)) (lf 70925010280481)) (node (node (lf 113809185431687) (lf 9482770506747171700928) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702673) (lf 927827290380009496) (lf 11879702673) (lf 11879702673)) (node (lf 59928551661581) (lf 9371909859828724056118) (lf 59928551661581) (lf 59928551661581)) (lf 16175145189)) (node (node (lf 30238247673863) (lf 3326269) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685107355) (lf 1144031961552699416) (lf 12685107355) (lf 12685107355)) (node (lf 132505178595533) (lf 1117004865827668044) (lf 132505178595533) (lf 132505178595533)) (lf 1153054011328954544)) (node (node (lf 34636696838159) (lf 3309941) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148511) (lf 8855337962174994251806) (lf 34638576148511) (lf 34638576148511)) (lf 53332287234073) (lf 9372063017957968232630))) (node (node (node (lf 9597722763) (lf 140204310257855) (lf 9597722763) (lf 9597722763)) (node (lf 1908913) (lf 8855220860888101011472) (lf 1908913) (lf 1908913)) (node (lf 1026932878649892996) (lf 1144009971320127534) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 141302345441489)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 133053390700690) (lf 1008900880973791256) (lf 133053390700690) (lf 133053390700690)) (node (lf 8707854109071898132676) (lf 7600959383852160712768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13429788193594314358828)) (node (node (lf 118208171532423) (lf 3293509) (lf 118208171532423) (lf 118208171532423)) (node (lf 35738221977629) (lf 8264925057125391384604) (lf 35738221977629) (lf 35738221977629)) (node (lf 132505178546321) (lf 9298122896727891165262) (lf 132505178546321) (lf 132505178546321)) (lf 66528306045013)) (node (node (lf 7010483411371519295630) (lf 3441021) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200686117047) (lf 8264925065921484406828) (lf 140200686117047) (lf 140200686117047)) (lf 1117015867454570696) (lf 136905775554777)))) (node (node (node (node (lf 548883) (lf 16980599019) (lf 548883) (lf 548883)) (node (lf 53328528777233) (lf 1080950779504255006) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356260897) (lf 9150503889449974857772) (lf 35738356260897) (lf 35738356260897)) (lf 8389402717)) (node (node (lf 112711552835723) (lf 70926889525345) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460010125) (lf 8855355968876922372112) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485861384) (lf 8855446060660679245876) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1925351)) (node (node (lf 114910844690577) (lf 3326229) (lf 114910844690577) (lf 114910844690577)) (node (lf 16577454263) (lf 1144019866924613656) (lf 16577454263) (lf 16577454263)) (node (lf 44535523156041) (lf 8855446067257749012544) (lf 44535523156041) (lf 44535523156041)) (lf 8523751503)) (node (node (lf 10671579283) (lf 3440993) (lf 10671579283) (lf 10671579283)) (node (lf 103916399599773) (lf 9372026939125384740892) (lf 103916399599773) (lf 103916399599773)) (node (lf 65426915254295) (lf 9371954913417183887446) (lf 65426915254295) (lf 65426915254295)) (lf 1135043461982748852))) (node (node (node (lf 11074117765) (lf 139105067245805) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 927820693310210064) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744801) (lf 9150422825756193669166) (lf 141300197744801) (lf 141300197744801)) (lf 17114603743)) (node (node (lf 43432789811215) (lf 141304358904033) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155279) (lf 9371909838938003128336) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214411) (lf 9371864823832450269238) (lf 13893214411) (lf 13893214411)) (lf 15369543845)) (node (node (lf 5704491033) (lf 3424553) (lf 5704491033) (lf 5704491033)) (node (lf 12953526455) (lf 963883575726948376) (lf 12953526455) (lf 12953526455)) (node (lf 62128917192777) (lf 1135017065582329928) (lf 62128917192777) (lf 62128917192777)) (lf 70926084186193)) (node (node (lf 121508719763613) (lf 3211631) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298010295745849426076) (lf 7896026205547059920926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 48934106603545) (lf 1310752) (lf 48934106603545) (lf 48934106603545)) (lf 113039213253971785714155574))) (node (node (node (lf 4899086345) (lf 9445872510601273245884) (lf 4899086345) (lf 4899086345)) (node (lf 1035927981531652230) (lf 7084324422609508073488) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 55530505183301) (lf 9371864819434403758126) (lf 55530505183301) (lf 55530505183301)) (lf 106390194929471084095537184)) (node (node (lf 96217938911371) (lf 9482761497348356702400) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 1080949679992307736) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871749) (lf 9150666024534118629430) (lf 130305886871749) (lf 130305886871749)) (lf 16712016073)) (node (node (lf 47832447049751) (lf 3277119) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 1135039055815114776) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 114912858284177) (lf 9150666036628746534988) (lf 114912858284177) (lf 114912858284177)) (lf 16577896691)) (node (node (lf 105014166282395) (lf 3228023) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 8265105202209998159902) (lf 69823216607263) (lf 69823216607263)) (lf 103971162662587912732344344) (lf 2039929))) (node (node (node (lf 1155085) (lf 1153061709118423230) (lf 1155085) (lf 1155085)) (node (lf 8560118009300832780424) (lf 7084369458605781860368) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 15503843529) (lf 8855446057362144362542) (lf 15503843529) (lf 15503843529)) (lf 9445746397716005191888)) (node (node (lf 44532435656717) (lf 3244301) (lf 44532435656717) (lf 44532435656717)) (node (lf 16443187381) (lf 1008901980485435416) (lf 16443187381) (lf 16443187381)) (node (lf 8707854107422429315212) (lf 8855355995265201438784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091627)) (node (node (lf 963870386419851410) (lf 3211601) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723839311901) (lf 819740899725983772) (lf 68723839311901) (lf 68723839311901)) (node (lf 8855378520966094717072) (lf 9150666037728258162766) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727329300533)) (node (node (lf 8191210140627843072142) (lf 3211649) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911309487) (lf 7084360466799689891884) (lf 105015911309487) (lf 105015911309487)) (lf 1827037) (lf 141303956283625)))) (node (node (node (node (lf 1204357) (lf 17114816699) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 1144009971319988270) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 70922862567457) (lf 8855446056262632734764) (lf 70922862567457) (lf 70922862567457)) (lf 15101304989)) (node (node (lf 112710479126669) (lf 70926620958785) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580074636) (lf 7896134284241535614992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490495625) (lf 8264979114614571089974) (lf 13490495625) (lf 13490495625)) (lf 1876069)) (node (node (lf 7674638256168252850312) (lf 3277079) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642742935) (lf 1080973869248479256) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750412361) (lf 9298276011418640646208) (lf 53331750412361) (lf 53331750412361)) (lf 8523472943)) (node (node (lf 1286173) (lf 3195235) (lf 1286173) (lf 1286173)) (node (lf 106115557138589) (lf 7084333437505344225310) (lf 106115557138589) (lf 106115557138589)) (node (lf 14967054551) (lf 9372081014206750490710) (lf 14967054551) (lf 14967054551)) (lf 66528440377399))) (node (node (node (lf 1105927) (lf 141304224719037) (lf 1105927) (lf 1105927)) (node (lf 1008894837821505680) (lf 1080943082922508304) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197728417) (lf 7600923345159537033262) (lf 141300197728417) (lf 141300197728417)) (lf 14967038111)) (node (node (lf 81605370651179753903570950) (lf 141304224751809) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 104465417232526) (lf 9150666003643397701648) (lf 104465417232526) (lf 104465417232526)) (node (lf 13893197963) (lf 1008906378532257846) (lf 13893197963) (lf 13893197963)) (lf 16577798375)) (node (node (lf 10182981059645553180690) (lf 3244331) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16711688377) (lf 117653516222488) (lf 16711688377) (lf 16711688377)) (node (lf 101553901350691461298487368) (lf 9372026963314640552008) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 141303419347153)) (node (node (lf 990895282853224602) (lf 3309935) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738356244527) (lf 864777995511398430) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426882121) (lf 1704016) (lf 66526426882121) (lf 66526426882121)) (lf 140204444672215))) (node (node (node (lf 9731907717) (lf 8658083903) (lf 9731907717) (lf 9731907717)) (node (lf 1450151) (lf 6862972500923845558288) (lf 1450151) (lf 1450151)) (node (lf 97926681115941660810297348) (lf 8855364992568851546158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 123710025179345)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (node (lf 8855301943827497320592) (lf 1008893184392282136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912724033677) (lf 7379562422871689527354) (lf 114912724033677) (lf 114912724033677)) (lf 137454793089226)) (node (node (lf 84023517546408279848181778) (lf 3408193) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35738222026781) (lf 7084261378811794538524) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709085556937) (lf 9372062994310682837068) (lf 123709085556937) (lf 123709085556937)) (lf 16846348531)) (node (node (lf 105014166282383) (lf 3342711) (lf 105014166282383) (lf 105014166282383)) (node (lf 96114251527134608856825886) (lf 9150666011339979096094) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 103972048137830297449857048) (lf 70926621139001))) (node (node (node (lf 42334217805837) (lf 70927023841401) (lf 42334217805837) (lf 42334217805837)) (node (lf 163831125213194) (lf 7527136352371890192400) (lf 163831125213194) (lf 163831125213194)) (node (lf 15503909071) (lf 9372062977818008420398) (lf 15503909071) (lf 15503909071)) (lf 9445746397715736690848)) (node (node (lf 97316511015053) (lf 3162383) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859493557) (lf 98961684070424) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376005711) (lf 7896134310629814681664) (lf 6376005711) (lf 6376005711)) (lf 139104127639725)) (node (node (lf 2214797335) (lf 3342673) (lf 2214797335) (lf 2214797335)) (node (lf 95507501207548606221221916) (lf 9371810766343270563868) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 5839167571) (lf 1008923970718318676) (lf 5839167571) (lf 5839167571)) (lf 112434676557187077582258228)) (node (node (lf 18144022470673) (lf 3342721) (lf 18144022470673) (lf 18144022470673)) (node (lf 140200551866543) (lf 7084387488397454164012) (lf 140200551866543) (lf 140200551866543)) (lf 1810587) (lf 136905641107641))))) (node (node (node (node (node (lf 155653) (lf 9445854497302812229816) (lf 155653) (lf 155653)) (node (lf 53328528793625) (lf 774704902311346204) (lf 53328528793625) (lf 53328528793625)) (node (lf 7084410014100092207262) (lf 7896071249239915102252) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2056403)) (node (node (lf 81000834017453136196747268) (lf 70927023808609) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7315365933) (lf 9298023783451228373008) (lf 7315365933) (lf 7315365933)) (node (lf 126458200129670) (lf 9371810779537410097204) (lf 126458200129670) (lf 126458200129670)) (lf 942183)) (node (node (lf 114909770817679) (lf 3326223) (lf 114909770817679) (lf 114909770817679)) (node (lf 65425170161687) (lf 1008906378532012056) (lf 65425170161687) (lf 65425170161687)) (node (lf 14966989007) (lf 9371873836529263165504) (lf 14966989007) (lf 14966989007)) (lf 132507057627309)) (node (node (lf 5972959257) (lf 3277145) (lf 5972959257) (lf 5972959257)) (node (lf 106115557187765) (lf 9371864809538799108124) (lf 106115557187765) (lf 106115557187765)) (node (lf 5704933445) (lf 1117015860944044116) (lf 5704933445) (lf 5704933445)) (lf 139104933028021))) (node (node (node (lf 1089541) (lf 70926889558077) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972785569808) (lf 1080977167783411779) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96718788228420168508112928) (lf 9371756733043346669614) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 6510338135)) (node (node (lf 7526974222789667537028) (lf 116061638510494949099438144) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 963849490866536464) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 8855301946572114755638) (lf 14564270217) (lf 14564270217)) (lf 6778560549)) (node (node (lf 1237139) (lf 3359007) (lf 1237139) (lf 1237139)) (node (lf 3825655833) (lf 963882476215304216) (lf 3825655833) (lf 3825655833)) (node (lf 62127843434513) (lf 8265060189303468556360) (lf 62127843434513) (lf 62127843434513)) (lf 1648386739695894574)) (node (node (lf 4093878285) (lf 3178861) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971885) (lf 7895990176750040891422) (lf 139100905971885) (lf 139100905971885)) (node (lf 14430134423) (lf 9372081019704308629600) (lf 14430134423) (lf 14430134423)) (lf 69826975260727))) (node (node (node (lf 1122439) (lf 139104664527037) (lf 1122439) (lf 1122439)) (node (lf 3020201989) (lf 7600761199080276983824) (lf 3020201989) (lf 3020201989)) (node (lf 9445602264933595480224) (lf 9298023799943902789678) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1843297)) (node (node (lf 87420906365067) (lf 141303956119745) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 774704900767711256) (lf 7583703057) (lf 7583703057)) (node (lf 44535388872717) (lf 8855401025763917086774) (lf 44535388872717) (lf 44535388872717)) (lf 7584161865)) (node (node (lf 17044108140551) (lf 3211577) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819341499) (lf 139646433132568) (lf 12819341499) (lf 12819341499)) (node (lf 101553901350691461164236816) (lf 963882476215369804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1153054011597586608)) (node (node (lf 18144022421519) (lf 3195253) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356146207) (lf 9371810767442782191646) (lf 35738356146207) (lf 35738356146207)) (node (lf 48933972287513) (lf 2097280) (lf 48933972287513) (lf 48933972287513)) (lf 140204310192311))) (node (node (node (lf 1006739467) (lf 141304358953183) (lf 1006739467) (lf 1006739467)) (node (lf 1908901) (lf 783705505637187600) (lf 1908901) (lf 1908901)) (node (lf 125907840311429) (lf 1080959575597416494) (lf 125907840311429) (lf 125907840311429)) (lf 141302345474265)) (node (node (lf 7600842271574581174410) (lf 3293443) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133053390700724) (lf 927836086473162776) (lf 133053390700724) (lf 133053390700724)) (node (lf 121509793800333) (lf 8855355991966666555450) (lf 121509793800333) (lf 121509793800333)) (lf 68726792429645)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064438813) (lf 8855211860285916020764) (lf 33539064438813) (lf 33539064438813)) (node (lf 132505178579089) (lf 1144027563506171982) (lf 132505178579089) (lf 132505178579089)) (lf 66528306159669)) (node (node (lf 105014031999119) (lf 3219847) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117051) (lf 7084333445201925619756) (lf 140200686117051) (lf 140200686117051)) (lf 123159866687688) (lf 113643749955257345633878072)))) (node (node (node (node (lf 548871) (lf 8523849851) (lf 548871) (lf 548871)) (node (lf 18143888220177) (lf 783713201077731358) (lf 18143888220177) (lf 18143888220177)) (node (lf 9371810785588483047582) (lf 9298023798844391161900) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9224371956932425629850)) (node (node (lf 112709673787531) (lf 70926889590897) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511117) (lf 7600977371862391160848) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532535098593321028) (lf 963869282075836468) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1892581)) (node (node (lf 114909770817677) (lf 3227925) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015777091735) (lf 918839882200645656) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966972559) (lf 8265105220901695832128) (lf 14966972559) (lf 14966972559)) (lf 9298240007368015970476)) (node (node (lf 10671595675) (lf 3539291) (lf 10671595675) (lf 10671595675)) (node (lf 103916399665325) (lf 8855401011470265925660) (lf 103916399665325) (lf 103916399665325)) (node (lf 6241820741) (lf 1144046255204073556) (lf 6241820741) (lf 6241820741)) (lf 1135043461982863540))) (node (node (node (lf 565253) (lf 141304224768245) (lf 565253) (lf 565253)) (node (lf 123705863954577) (lf 702640708586242064) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197744829) (lf 9371765740242601426990) (lf 141300197744829) (lf 141300197744829)) (lf 8523604055)) (node (node (lf 7527046286980976582788) (lf 141304358969585) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 516143) (lf 1143993478645710864) (lf 516143) (lf 516143)) (node (lf 128107668906181) (lf 918834385179476022) (lf 128107668906181) (lf 128107668906181)) (lf 16443613413)) (node (node (lf 1946361875) (lf 3277089) (lf 1946361875) (lf 1946361875)) (node (lf 8120639513) (lf 1135019264605519896) (lf 8120639513) (lf 8120639513)) (node (lf 62128917192781) (lf 8855365006862502707272) (lf 62128917192781) (lf 62128917192781)) (lf 8657969257)) (node (node (lf 103914386186381) (lf 3309933) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 9297942726354516951070) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076798002144061571222) (lf 1146892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 113039213253971786519593014))) (node (node (node (lf 1237127) (lf 9445872513900345131196) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 7526983229984559317008) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 8855337970971087274030) (lf 680003) (lf 680003)) (lf 70925010214945)) (node (node (lf 96217938927759) (lf 9482770506747171569856) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 85767544340504) (lf 16174686383) (lf 16174686383)) (node (lf 59929625468941) (lf 8855446061760190873654) (lf 59929625468941) (lf 59929625468941)) (lf 15638241481)) (node (node (lf 47830433718279) (lf 3162431) (lf 47830433718279) (lf 47830433718279)) (node (lf 16845873339) (lf 1080987063388209176) (lf 16845873339) (lf 16845873339)) (node (lf 114912858316945) (lf 8265105227498765598796) (lf 114912858316945) (lf 114912858316945)) (lf 9445818463007429755056)) (node (node (lf 86441664369572614550798350) (lf 3342709) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576082975) (lf 8855355976573503766558) (lf 34638576082975) (lf 34638576082975)) (lf 66526963769369) (lf 9150697582724241866934))) (node (node (node (lf 10403029131) (lf 1153061709118619870) (lf 10403029131) (lf 10403029131)) (node (lf 1515657) (lf 9150368766067990708240) (lf 1515657) (lf 1515657)) (node (lf 125357748953220) (lf 8265105211006091182126) (lf 125357748953220) (lf 125357748953220)) (lf 123709622460577)) (node (node (lf 18143082831885) (lf 3514795) (lf 18143082831885) (lf 18143082831885)) (node (lf 1482805) (lf 1080958476085461016) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 8265042170506912530496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13429734148748914294828)) (node (node (lf 118209782210711) (lf 3342661) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723839311925) (lf 8855220867485170778140) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506252353681) (lf 9371909873022863589454) (lf 132506252353681) (lf 132506252353681)) (lf 66528306044981)) (node (node (lf 8191075032088930599054) (lf 3539325) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691307167) (lf 9297942734051098345516) (lf 106115691307167) (lf 106115691307167)) (lf 136354476007624) (lf 136905775554745)))) (node (node (node (node (lf 9518817189505810874372) (lf 16980598971) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 35736342700049) (lf 864785690951942188) (lf 35736342700049) (lf 35736342700049)) (node (lf 70922862583869) (lf 8855364991469339918380) (lf 70922862583869) (lf 70922862583869)) (lf 8389369941)) (node (node (lf 86321394720901) (lf 70926889525313) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884133) (lf 9150503874056812068880) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 9298239976024551850036) (lf 14027399365) (lf 14027399365)) (lf 1990887)) (node (node (lf 7674566190327676371080) (lf 3162391) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282290327) (lf 109956800512024) (lf 12282290327) (lf 12282290327)) (node (lf 53331750412365) (lf 9371954901322555981888) (lf 53331750412365) (lf 53331750412365)) (lf 8523751471)) (node (node (lf 10671579275) (lf 3473761) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021037) (lf 9372062967922403770396) (lf 139100906021037) (lf 139100906021037)) (node (lf 12618104422856315822162) (lf 9150666042126304673878) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2023543))) (node (node (node (lf 13221601413) (lf 139105067180221) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 79170474541072) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557171361) (lf 9371783754641110941742) (lf 106115557171361) (lf 106115557171361)) (lf 15101321375)) (node (node (lf 43433863553039) (lf 141304358772929) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 8855446040869469945872) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 7896134305132256542774) (lf 15772262603) (lf 15772262603)) (lf 1892455)) (node (node (lf 5704687641) (lf 3522857) (lf 5704687641) (lf 5704687641)) (node (lf 16711622839) (lf 1008919572671741976) (lf 16711622839) (lf 16711622839)) (node (lf 53331750363153) (lf 8855401035659521736776) (lf 53331750363153) (lf 53331750363153)) (lf 111225898279994892218925104)) (node (node (lf 121508719730829) (lf 3244399) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 8855256897381701435422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287348809) (lf 1540156) (lf 53332287348809) (lf 53332287348809)) (lf 113039213249465437307715638))) (node (node (node (lf 4899151881) (lf 2089087) (lf 4899151881) (lf 4899151881)) (node (lf 466993) (lf 7527046280379342618640) (lf 466993) (lf 466993)) (node (lf 97926681115943860034904130) (lf 927837186387722286) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 106390194929471084095471648)) (node (node (lf 113810124955787) (lf 3162371) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460881) (lf 1134992876326060056) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 9372026953419035902006) (lf 112713566560397) (lf 112713566560397)) (lf 9150666052579048063176)) (node (node (lf 47832446984199) (lf 3326271) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548349) (lf 1144046255204073496) (lf 1548349) (lf 1548349)) (node (lf 132506252353743) (lf 9298239989218691383372) (lf 132506252353743) (lf 132506252353743)) (lf 16846332147)) (node (node (lf 88521357582479) (lf 3252619) (lf 88521357582479) (lf 88521357582479)) (node (lf 96111964126363120197550110) (lf 8855401012569777553438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 103972048137830297584173080) (lf 70926621139061))) (node (node (node (lf 24740957921293) (lf 1153061708849987774) (lf 24740957921293) (lf 24740957921293)) (node (lf 1342104577880981514) (lf 819734302656217104) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 13893181575) (lf 9371954891426951331886) (lf 13893181575) (lf 13893181575)) (lf 8302034753247350751392)) (node (node (lf 82209907429036952849055752) (lf 3260685) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 1080959575597105176) (lf 12685058213) (lf 12685058213)) (node (lf 8707854109071898083468) (lf 9298077853035035983936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057873101)) (node (node (lf 963870385950048390) (lf 3244369) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538661785629) (lf 7896026204447548293148) (lf 33538661785629) (lf 33538661785629)) (node (lf 8855446076609906966672) (lf 9372026966613175435342) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 68727329169461)) (node (node (lf 8191210140077751713934) (lf 3244417) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 7084369473998944649260) (lf 105015911309471) (lf 105015911309471)) (lf 1810643) (lf 141303956283609)))) (node (node (node (node (lf 1138823) (lf 16846250171) (lf 1138823) (lf 1138823)) (node (lf 87046200935750735069642768) (lf 1008911876090257472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 96716463925156082222497824) (lf 9298239971626505338924) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16980353229)) (node (node (lf 112711552868493) (lf 70926084087873) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877965025444) (lf 8265069165716397735952) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14564335817) (lf 7379562420672666271798) (lf 14564335817) (lf 14564335817)) (lf 7047258181)) (node (node (lf 7674638256168252833928) (lf 3293463) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322663) (lf 1135017065582231576) (lf 135802505322663) (lf 135802505322663)) (node (lf 62127843434569) (lf 9372062987713613070400) (lf 62127843434569) (lf 62127843434569)) (lf 1648386740367179854)) (node (node (lf 1946378253) (lf 3228003) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472885) (lf 7379481342685233922078) (lf 139101174472885) (lf 139101174472885)) (node (lf 16577667287) (lf 9150666047623862812768) (lf 16577667287) (lf 16577667287)) (lf 69827109511255))) (node (node (node (lf 1543577607) (lf 141304224653533) (lf 1543577607) (lf 1543577607)) (node (lf 1008911880453079196) (lf 1143993478645219344) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 864786791604420654) (lf 141300197630113) (lf 141300197630113)) (lf 17114587343)) (node (node (lf 81605370723237347941498886) (lf 141304224686305) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855780697969049742) (lf 9298239956233342550032) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15772246155) (lf 1080963973643927606) (lf 15772246155) (lf 15772246155)) (lf 1908967)) (node (node (lf 10182981059645284696068) (lf 3260715) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1531963) (lf 123151745450008) (lf 1531963) (lf 1531963)) (node (lf 101553310987325458780586000) (lf 9372062992111659581512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303419347121)) (node (node (lf 8117414157133615939724) (lf 3342703) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356244511) (lf 8265006123018195828766) (lf 35738356244511) (lf 35738356244511)) (node (lf 48934106505241) (lf 1769560) (lf 48934106505241) (lf 48934106505241)) (lf 140204444672183))) (node (node (node (lf 13490004101) (lf 8523833463) (lf 13490004101) (lf 13490004101)) (node (lf 1515687) (lf 7084333429808762830864) (lf 1515687) (lf 1515687)) (node (lf 97926681115943859833552900) (lf 9150512897748741242926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141302345490649)) (node (node (lf 113811198828687) (lf 3227907) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550856885) (lf 1080950779503951896) (lf 12550856885) (lf 12550856885)) (node (lf 130306960662733) (lf 8265006138411358617658) (lf 130306960662733) (lf 130306960662733)) (lf 1941613)) (node (node (lf 84023517546404981246148614) (lf 3506497) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723839311931) (lf 9371657643955939688476) (lf 68723839311931) (lf 68723839311931)) (node (lf 132505178579145) (lf 963883575726997582) (lf 132505178579145) (lf 132505178579145)) (lf 2023667)) (node (node (lf 122606352326799) (lf 3375481) (lf 122606352326799) (lf 122606352326799)) (node (lf 96114251527134608588390430) (lf 9298239963929923944478) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622509769) (lf 70926621122649))) (node (node (node (lf 80999653353768227677749252) (lf 70927023841393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 163831125229578) (lf 864770298930003984) (lf 163831125229578) (lf 163831125229578)) (node (lf 14430101639) (lf 9372080992216517935150) (lf 14430101639) (lf 14430101639)) (lf 9445746396616225063072)) (node (node (lf 114908697059469) (lf 3211535) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 864791188308672536) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465167) (lf 8265069192104676802624) (lf 5436465167) (lf 5436465167)) (lf 130307900154029)) (node (node (lf 3825410071) (lf 3359063) (lf 3825410071) (lf 3825410071)) (node (lf 95509714830349899919687724) (lf 900805693018800156) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16309215443) (lf 1080981565829988436) (lf 16309215443) (lf 16309215443)) (lf 112434528969722038816768052)) (node (node (lf 35736342749213) (lf 927820693310562320) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015642808479) (lf 7379562415175108132908) (lf 105015642808479) (lf 105015642808479)) (lf 1827019) (lf 141303956185305))))) (node (node (node (node (node (lf 548869) (lf 9187586568371679461560) (lf 548869) (lf 548869)) (node (lf 35736342749201) (lf 783712101566103580) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588751548590) (lf 8265006130714777223212) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 2056395)) (node (node (lf 81000834017453136398098436) (lf 70927023808577) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 9371810759746200797200) (lf 7315234829) (lf 7315234829)) (node (lf 126458200178822) (lf 8855355988668131672116) (lf 126458200178822) (lf 126458200178822)) (lf 843843)) (node (node (lf 114910844559503) (lf 3457297) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819308727) (lf 1080963973643681816) (lf 12819308727) (lf 12819308727)) (node (lf 14027448463) (lf 1008911876090396736) (lf 14027448463) (lf 14027448463)) (lf 9298240007368016167116)) (node (node (lf 84628054252200188107210760) (lf 3293529) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187757) (lf 8855364982673246896156) (lf 106115557187757) (lf 106115557187757)) (node (lf 64327403610181) (lf 1135030259721961556) (lf 64327403610181) (lf 64327403610181)) (lf 136905641205941))) (node (node (node (lf 73733) (lf 70926889492541) (lf 73733) (lf 73733)) (node (lf 88521357631633) (lf 1008923970718318659) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691421881) (lf 819750795330633774) (lf 106115691421881) (lf 106115691421881)) (lf 6510338127)) (node (node (lf 7527046280383705464964) (lf 141304359002361) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401455) (lf 1008885487811330064) (lf 401455) (lf 401455)) (node (lf 119311039013061) (lf 9298023804341949300790) (lf 119311039013061) (lf 119311039013061)) (lf 15906709733)) (node (node (lf 14161207443) (lf 3178785) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 1008918473160097816) (lf 8120639543) (lf 8120639543)) (node (lf 53331750395977) (lf 8855355999663247949896) (lf 53331750395977) (lf 53331750395977)) (lf 1974385)) (node (node (lf 85837127663781805736280076) (lf 3195245) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 8264925058224903012382) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577716439) (lf 9298276037806919712880) (lf 16577716439) (lf 16577716439)) (lf 65428660084791))) (node (node (node (lf 10134610055) (lf 139104664395965) (lf 10134610055) (lf 10134610055)) (node (lf 12148121765) (lf 8264843985735028801552) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933327044768) (lf 9371810776238875213870) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 70925010280529)) (node (node (lf 113809185431691) (lf 141303419248833) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702701) (lf 864776894657298456) (lf 11879702701) (lf 11879702701)) (node (lf 59929625501773) (lf 9150548930943806783542) (lf 59929625501773) (lf 59929625501773)) (lf 8121032777)) (node (node (lf 30238650343447) (lf 3178813) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559963) (lf 1008923970718318616) (lf 105016045559963) (lf 105016045559963)) (node (lf 114912858317001) (lf 1008918473160163404) (lf 114912858317001) (lf 114912858317001)) (lf 1085497268139327664)) (node (node (lf 34636831121431) (lf 3228021) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823350956079) (lf 7527172388865490616350) (lf 69823350956079) (lf 69823350956079)) (lf 66526426865689) (lf 9372063017957968363734))) (node (node (node (lf 106507) (lf 141304358953151) (lf 106507) (lf 106507)) (node (lf 1515697) (lf 7895990169053459496976) (lf 1515697) (lf 1515697)) (node (lf 125358017413317) (lf 1116988373153251374) (lf 125358017413317) (lf 125358017413317)) (lf 123709890961569)) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 133053122248850) (lf 94563637493784) (lf 133053122248850) (lf 133053122248850)) (node (lf 130305886822541) (lf 8855364999165921312826) (lf 130305886822541) (lf 130305886822541)) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 3227973) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570860077) (lf 7084333436405832597532) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506252353737) (lf 8265105228598277226574) (lf 132506252353737) (lf 132506252353737)) (lf 68727597867093)) (node (node (lf 122606218043535) (lf 3391869) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691372719) (lf 7527055302971760164908) (lf 106115691372719) (lf 106115691372719)) (lf 136354476007638) (lf 141303956300021)))) (node (node (node (node (lf 155659) (lf 17114833147) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 918821190502998046) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 9371810775139363586092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6510321749)) (node (node (lf 95118293049483) (lf 70926889590881) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812916909) (lf 918813494458548240) (lf 130304812916909) (lf 130304812916909)) (node (lf 12101460473106039078920) (lf 1080962874132299828) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1925349)) (node (node (lf 114910844559501) (lf 3277077) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819292327) (lf 105558753935384) (lf 12819292327) (lf 12819292327)) (node (lf 999913480378728590) (lf 8855401031261475225664) (lf 999913480378728590) (lf 999913480378728590)) (lf 9298226494919463764140)) (node (node (lf 10537361555) (lf 3318163) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 9371909845535072895004) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852433477) (lf 1144050653250650196) (lf 7852433477) (lf 7852433477)) (lf 1117027414004498612))) (node (node (node (lf 9463472261) (lf 141304224768237) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 774698303697911824) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 7084387489496965791790) (lf 106115691323553) (lf 106115691323553)) (lf 15101321431)) (node (node (lf 1171471) (lf 141304358969569) (lf 1171471) (lf 1171471)) (node (lf 385039) (lf 8265105194513416765456) (lf 385039) (lf 385039)) (node (lf 119310502109321) (lf 7896125297933001785398) (lf 119310502109321) (lf 119310502109321)) (lf 15906676933)) (node (node (lf 3556974611) (lf 3293473) (lf 3556974611) (lf 3556974611)) (node (lf 94300641436780481776877592) (lf 1144026463994478616) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 53331750395921) (lf 1080973869248577608) (lf 53331750395921) (lf 53331750395921)) (lf 8657969233)) (node (node (lf 103914654638221) (lf 3342701) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808194401697948) (lf 9371729702649489375262) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1777753) (lf 1163278) (lf 1777753) (lf 1777753)) (lf 113039213253971786519461942))) (node (node (node (lf 1368199) (lf 9445872513900345000124) (lf 1368199) (lf 1368199)) (node (lf 11745419399) (lf 6420241635954756255760) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (lf 106390194929471084095537232)) (node (node (lf 113810124972175) (lf 9482770506746634698944) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 963856087935844376) (lf 12953460909) (lf 12953460909)) (node (lf 130306155323595) (lf 9298167919530025418806) (lf 130306155323595) (lf 130306155323595)) (lf 16712081641)) (node (node (lf 47832447000599) (lf 3211583) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325083) (lf 1144037459110920216) (lf 12819325083) (lf 12819325083)) (node (lf 123709085573321) (lf 8855401037858544992332) (lf 123709085573321) (lf 123709085573321)) (lf 1990771)) (node (node (lf 88521357615255) (lf 3162487) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 927828390294700062) (lf 69823216672815) (lf 69823216672815)) (lf 66526426767385) (lf 9372063017957162926262))) (node (node (node (lf 10403045515) (lf 1153061709118619838) (lf 10403045515) (lf 10403045515)) (node (lf 1908921) (lf 9297942718657935556624) (lf 1908921) (lf 1908921)) (node (lf 125358017388676) (lf 8855401021365870575662) (lf 125358017388676) (lf 125358017388676)) (lf 141302345441441)) (node (node (lf 44531361898509) (lf 3178765) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852236853) (lf 927837185984806936) (lf 7852236853) (lf 7852236853)) (node (lf 8707800064226900869260) (lf 8855337980866691924032) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13429788193594314162220)) (node (node (lf 819742003734659206) (lf 3424585) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738221912093) (lf 9297942725255005323292) (lf 35738221912093) (lf 35738221912093)) (node (lf 8855446076609906966728) (lf 8855446074954330406990) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 66528305913909)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117039) (lf 9371729710346070769708) (lf 140200686117039) (lf 140200686117039)) (lf 778333) (lf 141303956299993)))) (node (node (node (node (lf 1106053) (lf 17114816755) (lf 1106053) (lf 1106053)) (node (lf 53328528744465) (lf 918829986596020270) (lf 53328528744465) (lf 53328528744465)) (node (lf 70922862583841) (lf 1116987273641623596) (lf 70922862583841) (lf 70922862583841)) (lf 15101305037)) (node (node (lf 95117487743109) (lf 70926889394241) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 9371864802941729341456) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (lf 1990891)) (node (node (lf 7674638247921714299016) (lf 3211543) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16577388711) (lf 963880277192015896) (lf 16577388711) (lf 16577388711)) (node (lf 62127843434573) (lf 9298239982621621616704) (lf 62127843434573) (lf 62127843434573)) (lf 7583948847)) (node (node (lf 12550660251) (lf 3539297) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021021) (lf 7084324430306089467934) (lf 139100906021021) (lf 139100906021021)) (node (lf 103367511432038939215151126) (lf 9298239994716249522262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827109511283))) (node (node (node (lf 13221798021) (lf 141304224719085) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454609) (lf 963849490866044944) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 7379562416274619760686) (lf 106115557105825) (lf 106115557105825)) (lf 14967038159)) (node (node (lf 43433863667727) (lf 141304224751857) (lf 43433863667727) (lf 43433863667727)) (node (lf 104465417232550) (lf 9298167898639304491024) (lf 104465417232550) (lf 104465417232550)) (node (lf 13758980235) (lf 8855364996966898057270) (lf 13758980235) (lf 13758980235)) (lf 974951)) (node (node (lf 10182836931263069306884) (lf 3162411) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12953526453) (lf 1080977167783411736) (lf 12953526453) (lf 12953526453)) (node (lf 62127843385361) (lf 8855446071655795523656) (lf 62127843385361) (lf 62127843385361)) (lf 141303419347177)) (node (node (lf 846764701413228684) (lf 3260783) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 7379562407478526738462) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 1556542) (lf 66526963769431) (lf 66526963769431)) (lf 136905775538391))) (node (node (node (lf 9731907719) (lf 8658083959) (lf 9731907719) (lf 9731907719)) (node (lf 89464347826477860477239304) (lf 7600833256674315042832) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 97926090784102505085681668) (lf 7896134300734210031662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 106390194929471083827036192)) (node (node (lf 113811198697611) (lf 3187075) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174817457) (lf 783713199668314136) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871693) (lf 9372062982216054931510) (lf 130305886871693) (lf 130305886871693)) (lf 16846266603)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738222026805) (lf 1135043453861691416) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709085573265) (lf 9372026965513663807564) (lf 123709085573265) (lf 123709085573265)) (lf 16443662547)) (node (node (lf 105014166282391) (lf 3277175) (lf 105014166282391) (lf 105014166282391)) (node (lf 96114251527134608856891438) (lf 9371909846634584522782) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 103972048106303450790821912) (lf 66528440393817))) (node (node (node (lf 42333143965709) (lf 1148555360443547838) (lf 42333143965709) (lf 42333143965709)) (node (lf 163831125229612) (lf 7896026197850478526480) (lf 163831125229612) (lf 163831125229612)) (node (lf 15503909065) (lf 9298239972726016966702) (lf 15503909065) (lf 15503909065)) (lf 9445746397716005191840)) (node (node (lf 79724190736521) (lf 3293453) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220149) (lf 1135002771930857496) (lf 16443220149) (lf 16443220149)) (node (lf 1695823) (lf 9371864829330008408128) (lf 1695823) (lf 1695823)) (lf 132507057873069)) (node (node (lf 963870386419851398) (lf 3260753) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 68723570810909) (lf 8855256896282189807644) (lf 68723570810909) (lf 68723570810909)) (node (lf 8855446076609906933904) (lf 9372062995410194464846) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 112434676557187077582389332)) (node (node (lf 1318945) (lf 3277185) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 7896026213243641315372) (lf 140200551866551) (lf 140200551866551)) (lf 1810635) (lf 141303956283577)))) (node (node (node (node (lf 1204359) (lf 9372081034555501134010) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919820312) (lf 1080973869248479299) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96718788228421268288241696) (lf 9372026947921477763116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 14832738461)) (node (node (lf 95118293049477) (lf 116061638510497148659695712) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 8855364976076177129488) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15638077641) (lf 864791189650931766) (lf 15638077641) (lf 15638077641)) (lf 7852630117)) (node (node (lf 1204243) (lf 3326231) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1144024264971190296) (lf 135802505322647) (lf 135802505322647)) (node (lf 44535523123217) (lf 9372081002112122585152) (lf 44535523123217) (lf 44535523123217)) (lf 1648386740367179822)) (node (node (lf 2214830093) (lf 3260771) (lf 2214830093) (lf 2214830093)) (node (lf 139101174472877) (lf 7527055295275178770462) (lf 139101174472877) (lf 139101174472877)) (node (lf 14564384919) (lf 9298240000213807661152) (lf 14564384919) (lf 14564384919)) (lf 69827109511223))) (node (node (node (lf 1543626759) (lf 141304224653501) (lf 1543626759) (lf 1543626759)) (node (lf 8265006124671624773776) (lf 6346382602065745772560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7121298999747529801888) (lf 8265006131814288850990) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 14966972575)) (node (node (lf 81605370723245044590043146) (lf 141304224555201) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 104465350049934) (lf 9372026932528314974224) (lf 104465350049934) (lf 104465350049934)) (node (lf 1053955576194228362) (lf 1116992771199762486) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 2023655)) (node (node (lf 10182981059645553131524) (lf 3309867) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4228358203) (lf 131948912214040) (lf 4228358203) (lf 4228358203)) (node (lf 101553901283135817486237712) (lf 927853679062138956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507057660081)) (node (node (lf 990895282651873420) (lf 3457393) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 69823350956091) (lf 8855301933377975222302) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287332425) (lf 1933420) (lf 53332287332425) (lf 53332287332425)) (lf 136905775308983))) (node (node (node (lf 13490069641) (lf 8523800639) (lf 13490069641) (lf 13490069641)) (node (lf 1908903) (lf 7379481334988652527632) (lf 1908903) (lf 1908903)) (node (lf 125907840344261) (lf 9298086850338686091310) (lf 125907840344261) (lf 125907840344261)) (lf 123710025179297)) (node (node (lf 6420178585566483398790) (lf 3252619) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282405011) (lf 864785690750451736) (lf 12282405011) (lf 12282405011)) (node (lf 121510062301325) (lf 8855301948771138011194) (lf 121510062301325) (lf 121510062301325)) (lf 68727060930661)) (node (node (lf 84023517546408279848181766) (lf 3522881) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33539064504365) (lf 7084324429206577840156) (lf 33539064504365) (lf 33539064504365)) (node (lf 114912724066449) (lf 1008919572671791182) (lf 114912724066449) (lf 114912724066449)) (lf 2056435)) (node (node (lf 122608365609119) (lf 3424633) (lf 122608365609119) (lf 122608365609119)) (node (lf 96114251522628260181950494) (lf 9372026940224896368670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930391) (lf 70926621122617))) (node (node (node (lf 81000833945388945089052676) (lf 70927023841377) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 7896071233846752313360) (lf 1417261) (lf 1417261)) (node (lf 126458200178888) (lf 819754093865517108) (lf 126458200178888) (lf 126458200178888)) (lf 843877)) (node (node (lf 88520417992841) (lf 3244303) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098981675520925860) (lf 918834384642424856) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5302214671) (lf 8855365002464456196160) (lf 5302214671) (lf 5302214671)) (lf 139104396091621)) (node (node (lf 5972893719) (lf 3178841) (lf 5972893719) (lf 5972893719)) (node (lf 95509714830349899919622172) (lf 9371846795140289593372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14430134419) (lf 1117010363385823316) (lf 14430134419) (lf 14430134419)) (lf 112434676543674628493180980)) (node (node (lf 53328528793629) (lf 85766403489816) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551833775) (lf 7527136367765052981292) (lf 140200551833775) (lf 140200551833775)) (lf 2056415) (lf 141303956054201))))))
set_option maxRecDepth 524288 in
private def p529095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x574786cea312113c2e00d8f0a86ef0ddc3754f0b86020b9a784c03f024205ec783c1c502b13c1635b8e989d0f130c7434f038e021d32753cea71b850ed61da8db4861b0c6c18682729e031ca43744eff93c623523e4c7c91b850f961f28db69dfb148428a8d269df7070c07047c78f8e370a77cc729104e1baa760c5511d811f363e68dc29def1adc3454ef5830a174a1fcc3f91b6d05d60ba8db087c30f846db4ef386120c541394ef18d6e1cac15787209ddf1adc39243b3876636d2434cdc310d236da73bc121007e0052357c0350d5e11aa388c069055e39da386c0350d5e11ba14ccdb5053236b2233cdbb0e96131436881c188ce36e208cc11904d204520dbc1c10bf606da210c7110d1e1c3220fc01b0042028a12ac41f04aa108206cc0d901a6008a023c04700d6008a3e7c6930d2e1f1a3e5c7cb0d2a1f3a776c50709053bae2c88593090e1afe35f8dc296cf1a842658b5d850e1bb20b9c6410c7205ca5adc4b30c7a18325accb5b16b22dc41e28b5c96b30f1c1e48b5896b72dec5b383d316b53ba60cb83f506a53b9e18982e49dcb0994135829c9dc704a40c882e89dc31b442a8874687ef0fdc1734edd8bc63b72445c1731b61221e4438da911163672443c89b110e36825c8cb93110e2e4276fc1c301ca36bc76f8a6b016e2a7a76fc0b30162316a76ec54f0ce53b6e0e181731b6205240a38cb8924b27bc492417382e6007c0bb40ab815636b2752c03f1d493b6616784489b0f22546c343e387c636da704ce091b5d38be71787069daf04a4095860c8f131e243c8833910113b563ac86989da72594768c9e5130110b62168db69d9f26a4766c9d5138d3b2e47589049d931f443be48e391c6240226ac4d51b593b1e6d68daf00d6028a002c0050002060c0e38156928323ac4a04ec5999a1ef46ce4ec38c663a821fbc3f705d13b0616987469d7f24e475ec9e51365248e30e878891db23b44914ebb89ee376a75cc5b11b153aae42b8da0900b1d5c3c84801900209bc4024e79869220d475540e181c236ba3e8c969137227223a4ce7912291d0e3a4826b0e851d763ae87d083a7074c6d94eb7939e3ad64f189629d672404758c9b912a53abe142827a9d5b238c4d5493d91c624f2755c75b0dae207a754cdaf00961afc2d3850d090d39ae1568e6a9d4f1d4c3f387c89d4b07140ab4ea393c6245207cc0f91b5d3a8630b86729d3f0a143784e9d8b0e1a8c22a4e9b8ea21f5c3d54e1f9c3e2452719c7511c653a66395871c9d2f0014000815907a20572073c00304f10396072801d01cd3a5604188f7935a233e4c788f6907f20fc21d88ce9d27000c748c2790dda3a3e49b89e313493a3600280030002056473480c29d1739a405d4e898c8e3a1e399853a91cf239c4c34e858a2e2cd272fc6bf0b3a397a741c8cf1b8923464688dc49c8b39146db4e81937225da73fc91913aa25423f5c7eb1b7939f649c89e5122d39ee72c868d1ce5236e4f188fa91af1f5c3a885d712fe260446b88db139e27143d5867f0ef939e64f1897e9ce31abc6df4497892e167c242404d809a39c22acc559023539de05e8e758e46240e481898f137539ce27b84fd1b7639c624a84829cdf1a7c736c6ed0dd209fc41083b49cd7000c13e47d186261f4272ac4f709fa39646dd868d1ca939a647f8e6793aa246248fc8eb123d39963e88dc29cc7094c1394e6182160b4c0514e5f892e121272ec6ab0d6609ca72dc9d313aa26d272cc4fd1b76136c24a846a9caf15646dd4e55892a11fa729c827114139463a8869f1337236c4cd868a9c9f239c48e4e4d91de392e4f189369c9324fc05e8e4791ce240a722c67f10aa219c38e872f1b89390e0bf813c9c83007c71fc3011c7b0c141738e3b8eba370a71cc2d1022d38de49c8e3593ca23f2719c7d70f6138c60268db09c4b38946d84e2f8d2e1e22716c9e5127138ae1a48835076138a607c81db048105060a080050275389e090817b027510ce2198db28fdf1fbc6e14e25808e36ba711c13f001e0212710c19f044923a647588e89c3f278c4774e1d85b2045a70dc28304f510362068db69c331e246e04e1780ce005270acdb11b6e36cc0eb82408cdf19bc6d94e1380520202708c0ef0179139e2738dac9c1f0bcc17c82729c1b09fc14c827b00ce36b2705c017094e13642354e09891213dc2c8804b0901381e0158de9099638164b6808511f323ac47c4e038056060c0908589033e04e2700c28901091cee39d8dbe9bff1d7434c4dfd90b610541ee4dfb8ea61ab434c4df98b1204e26fbc44b004a162422d4df58e4e1c7a6f9c009001e05826f8c5910b26120424e8dbc91bf0f7c4a888df1232056e0ad800b02bd37be01a819f1b591ebe3d786850f6537b6410858b0eee1dec34f82ef1bd736fc41f8db49bd300ac22584cb0d4211626f3c4971b79379634086f08edf04e43b781369bc70c4409281789bc30ab419f828304ed377e3ae82eb062e1d7417582e906160bd41394ddd8e56371a07ec0fd0ae9376e15687249bb3122424a849d1b7236f42c3845a9baf012c28380e29bab112c2c484549ba7104c0e483da9ba3011c08281d501c1373e19e8319024a0baa6e6c2ad067e09da043c289034a020e0418003010d372e07580fd021a36bc6d982b10183072405fc0bf001203026e4c0fd1b59371e35084c30dd1) (ReplayFast.packedGroup 6 0x37146df88371b811fd66e28dbd0fea370241ccdc5107237023fecdc50ffa36f2433cdb71b8a219c6e147ef9b8a1fbc6de44339b8a10cc6db442d9b8a10b46da486b9bd6371239dcdc50e7636ea335cdc51b7a19ac6dd4405880a36da074c0e91b5d169e2d38dc290cb37144328dc28b5316a46d841d99b6607646d841e79b62079c6d746619b6e21ac6e141e99b6e07a46d7465f9b6619846dd465d9b7a197c6d941dd9b6607746d7459b8b3636f232dcdc50cba36f2277cdbd0cb636ea227c44f00e6144436e84ee90a721e43b183550dba214a428c8790dba0d5442844f3889e01cc36e84f289db113c039851109d908c61188db2846708cc6d940cd819a36ba064c0c91b5d08ae1158db2823707dc28880af02350476039851103ee047208cc1f700e614440578118822b02bc288807303ee045208bc0af0a2201cc08b4e1d815e01cc2888e1c8aaf155c6dd41099b6604246d640ff9b6603fc6d741119b7604446d945538aa636ea04ec09d1b5915b62b68dba818b03146d7408b811636b22b5c56b1b7504366d98dbb021a36b26e4cdaf1b9236ea046c08d1b59031e0638dae820336ec0808dae881310246db440f881e36da0dec07306aa07dc0de435386aa0edc1a941bf80e60d540df41bb86aa07dc0dd46db8dba1b6a06ec0dd1b5d143e05785110a1d036e06d8dae819f033c6d740cb819636ba06ac0d51b5d03460688dae8a07140c6dd45079b76141c6d745058a0a36ea286c50d1b5d14266dd85091b5d038e0718dae8817102c6db40e581ca36ba6e5cdbb1b9636b23e5c7cb1b851f163e28dc28f731ee46e147bd8f7a370a200c4011b6d0c2e1858dc282d305a46d84307860e36da188cdb7062236c21fac3f51b6d0c5e18b8dc2863b370c18e8db687fb0ff46db43f387e636da1ffc3ff1b6d059e0b38db087cf0f9c6db48cb919637126f6cded1b8903de6d780f71b5938a66d98daf1b6e38a46d641db9b6e36cc0ed8dae8a17142c6d74049809236ba020c0411b5d012e0258dae86430edc3ca814306410a6e0398355053500e62278073007110f66e2843d1b6510c66e284311b6d1d066e287411b751cf66e2873d1b7d10be6d9842f1b6d10de6da84371b65040e6d981031b5d10a66da84291b6d1cfe6df873f1b75042e6d9810b1b59044e6d981131b75041e6dd81071b5d03ee6d680fb1b5d10e66e284391b69043e6d6810f1b750ace6db82b31b5d23364668dc48f171e2c6e047918f2237023c9c7931b811e363c68dc087630ec46da43af875e36d21d6c3ad1b691c263848dbe8e1f1c3c6df46fb8df636fa37bc6f71b7d1c163828dbe9c7302bc28880731c710a366da828d1b590a566da82951b7d0a3e6df828f1b690a466df82911b590a4e6da82931b590a5e6d682971b7d0a6614c8dbe853b1b741aa829c85eb0bd46da42f79b6a0bdc6e04e0f9c1e37021c8c3911b690e961d28db4874f0e9c6da439b873636d217fc3550ec60bfa1c7c38f1b690e8e1d18db487330e646da438d871a36d20efcdb703be36ca0e9c1d31b6d10d66d984351b6903e66d980f91b59089e1138db2835f36d46d681af1b6519c66e28db30ce236ea336cdb31b7619b46de41059b6636bc0828dba9ba336cc6d88daf1ba236ea2f3c5e71b7905be0b78db082e305c46d8417782ee36c2403c5af0ec61e544034ddf9b86377c6da44b18b5e113c28884b08bcb17946de45778aee36ea2f6c5ed1b7917a62f48dbc88d711ac6dc446988d236e2236c46d1b711aee35d8dc28ea737043a98dc28b4336c46e185a11b7916ae6d885ab1b850c7e6d88db7063e370a3f5cdc10fd6370a2cec59d1b790d2e1a58db485e30bc46da4309861236c2189cdc3062636da1a2cdb5068a36da6f1cdb71bc636c2383c7071b7d10862108dbe8e171c2c6df45758aea36ea07ecdaf1b5a03f46dd45738ae636ea37ac6f51b7d1bf637e8dbe8df31be46df454b8a9636ea2a4c5491b7515362a68dba8a8f151c6dd45638ac636ea2b0c5611b7515962b28dba89cb36e42728dac89c736e42718dbe89ab13546dc44d39b72134c6df44d99b7236ec26c8dbe8127024c6d647018e0236fa274cdad09d236fa26ecdbf09ba36ea267cdbb099e36fa2afc55f1b7513c603986dd0a2213c227ac44f00e61b7428884f4813302646d644d79b7e135c6d644d19b5a13446dd44eb8dba113c28884ea89c336fc6d684e11b75139e6dc84e71b7d117e22f8db889b736e46dd84db1b5915762ae8dba8ab7156c6dd42a38dba01cc1aa82a2854301cc36e8355054121d643c8795076e21d2738ce711b7100c60188db888c311846dc4def9bde36e2358cdc10d6236e2705cdb91b7a36ec7058dbe9b9f370c6e78db09bcf379c6dc47598eb2006c19e833f05d20bdc6da4f3590be376a75aceb512293cce00b86bd09093cc624e85789e5f04840ab8f0d02713cb617682ef1e570ba4794c7591b813c9e09081c702f6055a792c24d056d3c8e00b86bd09053c86090817b1d493c7e35b885f0e3d0c3e187830704e5037e06f8dae863336c418c8dc29e3b0c2c18b82729e37112c22e852708b516762ce8dc29e3304f4475c8eb12253c5e17682e69e2b0cf413e4f13880221c430581f082f305e46d848c991923712788cdbd0e4e1ca42bc866b1b890dde1bb813c8bd717ac6de435186a236da787c1210272)) (q (ReplayFast.packedGroup 6 0x3b92186cdb7061a36c2753c8790a223c0a6d7c6dd1d81036606c8dae808f36c46d780471b593a866dd8eed1b5d107e20f8dac9cf71b747704e7990f23b72739cec51b8539be76a8dc09bff37fc6e14dc59b823a9c6e247899d52370a2d7c79510f237042d787889b6b36dc6df8db51cf2370a736c8790b5e14447614e618b5e21e42888ea09247248c6e04805900a37023aecdc30eba36da24bcdb11b7a125c6dc455983ee02bc2ac4e559b7239546d64e459c8a370a6d9cdb91cf636b241fcdc51b6a36fc41f8db29cbf36cc7308dac9cbb39cc6dc4e599b5a39646dc4e2b9b7a370c72f8db89c1b39746dc48c19cda36d2438ce6f1b6901366d88dbb009a36e233ec5af03ee21e4288867c845308a46d9422d845a36ca0ebcdb31b6e075c6d841e59b6236dc0f28dae82c7058c6d841d59b6636c40ea8dae8cf321e428881f70cf119ce2d788790a2219ca33bc87903ee16bc33b467b83ee16bc43c85110cf507be43c8795076e21c20a1c1f702860edc0f746758b5e07dc288867483eb050c1db80af03e907b60fb8143015e07b20f9c1f702860edc05781f28cd337143348db28ccf36f43338db28ccb36f43328dc48cc736f43318dba847308e46d948b391663712455c8ab1b8921be43c83b70f2a21ba43bc3b70f2a21da439c879076e21ca436c8790f2a21b20f0cdb103c236ba0f1cdb703c636ba0e7cdb3039e36c20e8cdb303a236ba431cdc510c636da430cdc310c23712405cdbf1b6e38ac6da406d80da36b2038c0711b5d01be0378dae869b0d346da434f869e36da1a3cdb7068e36d21a4cdb7069236d2201c4031b6d0fee1fd8db681a7034c6d740d781ae36ba0b6c16d1b611f0e3e18dc28f831f046e147bb8f76370a2efc5df1b7917762ee8dbc8b4b16946d8416b82d636c22d6c7950b5e050c2d645998b3236f22d1c5a31b85101e2038db68ec716bc3b188791015200e43c87950ec6200a404c8790f2a16bc40448af915e371245cc8b91b8922f64608dc48f7f1efc6e148018b5e1d8c3ca887910011ede3db8dc28bc7178c6de45e18bc236f23aac7551b811d5e3ab8dc08f0b1e146e047838f0637023ffcdc50ffe36f23f8cdc30fe2371217dcdb505f63702179c2f31b811fde6e087f71b891fb66e187ed1b811fee6e087fb1b790bf66e082fd1b690be617c8dc0806700cc6d64037806e36e215bc3b7056d1d2e43c85110e950af605783b705790ae605782b885770edc05782ba835336cc0d48dac835736d40d58db287270e4c6da41b39b6a06cc6d941b19b6606c46d641b59b6a06d46d641ad9b6a06b46d6408f811e36b2048c0911b5902260448dac914f229c6e248a9917a3712427c8a91b8920c66da88311b8920be6e2882f1b7d212643c876306aa213a416cdc5105a3702419cdc1106636fa421cdbf108637021cbc3971b6920ee6da8dc510763702423cdc1108e36d2422cdb5109236fa1d4c3a91b6920d66da8dbf108a37023c7cdb5106a36fa1cac3951b6902b60568dac815302a46d640a3814636b2053c0a71b5905960b28db0824f049c6d84123824636c2092c1251b610eae1d58db483e31e3c6e041eb83ee02bc1db81f0837307dc0a180af076e07aa039c07303ee06e20dbc07306aa07dc0db4315862a36c218dcdb7063636c23f9cdc50fe637023fccdbd0ff237023f4cdc10fd2370a017c02f1b59010e0218db0893f127c6dd4499893236e22a7c54f1b7515a62b48dba895f36f42578db88947128c6de44ad9b7a12b46dc45678ace36ea255cdbb095636e26fdcdbf1b8237ec6e1475b8eb6370a379c6f31b7d1c0e3818dbe8e8b21e436e87448e8721e436e85110e851d3643c85110dba1d322a8c5511b7515562aa8dba8e7336fc39c8dba88cb11946dc47878f0e370237fc6ff1b7d1aa63548dc08d5b37043568dbe8d4f1a9c6df446388c636e2359c6b31b711aae3558db8814b02946d6446f88de36e204dc09b1b59137e6dd84df1b59025604a8dac814302846d6409f813e36b204bc0971b5900d66dc80351b5901ae6d7806b1b59167e6d8859f1b79126e24d8db8894b12946de44a1894236ea6eccdd91b7512566dc84951b7512766de849d1b750afe1db80af057d0ad66db82b51b5d12a66dc84a91b75129e6de8dbb094e36e26ebcdaf1bae36ea6f8cdf11b751d1e36e85110e8d0a7e03986dd053d212e43c86dd0ec6212a426c87906aa1d8c36e884c8db31b646df46d78dae36fa6f5cdb51c1a36fa224c87906aa07dc22443e987d236da1cfc39f1b690e1e1c38db4888f21e40fb83b7088d230e4618dc4918b23146e2439d873a36d21c2c3851b690fc61f88db6888321e41db8355088108be1178db287d70fac6db44279b6a109c6db48b5916a3712458c8b11b890e2e1c58db4887f07dc1db8355087d110e43c81f7076e0d54221444590f20edc1aa81f708890e861d08db4846b08d46d9442b9b6a36cc2158db6846f08dc6d94389871236d21f6c3ed1b6d231e4638dc4917f22fc6e248bb917637121f7c3ef1b6d08f611e8db2848309046d9423f847e36ca121c2431b6508ee11d8db28af315e46dd456f8ade36ea2b8c5711b75234e4698dc4908337144208db4907b36fc41e8dc4915b22b46e2466f9b8a19bc6de48b7916e371221dcdc51b6610ec6da47379b8a1cdc6df47e79b8a370c3f38dc0906f) (q (ReplayFast.packedGroup 6 0x203430a87670fca277c4f089eb105613d43588f1c82d730042b6848282d3058c529805900be016c318816b016e3cea0b1c057041a080410b80f101e62d7c5cb8c0700d6186c31a81850cf216545fe852b0a6e147c5ff8c091802028445980dd0046303c5f2817b03ca058c1e78bf480b301640b48c07040a083c5cb8b5f019e300428a852117fe302476c809a82d3016408a82d9023a05a45ff816b1802144c5fe81850b2905ae08a8631019e03445cb8be503f22d7c30d86791c5e22cc1e98c0e82d301ac02b8099013606140118b5f0b2a07e45fe8b97019e30047048c0502f6059208acc0901b6185c0c2859517fa14746008631019e034433c8b9717ca125c0fc83cd16be2fec04d819100e5036e6048bff1e06145c294861918022ff4318811480b3046408d82d9059630245f28059180e3cf431a80db17fe3c0c294861917fa045633a859481b718d430b86750b2a2ff428e80c9980202de259850e80b3083c2968b5f01362ffa02bc0db180e02dc02b8bfd00b205a410b8205041e294c5cb8b5f0192045408d809b05b22ffc2968c0882d338c402b8bfd02d22e5c0a48479180905a602b8bfd016e036c60384751802148c7a64057816e036c60385350a4e146c2998a5317fe300460480570196387404d8f36816f02dc76e816917ea0c940b58c051e7e158c06d8c071e92061c0288f4d94a6089c79b4f498c4a24844b089971e913b7679f8edd1e9712745fe4f4191b20052788c3f907fa0baa76ec055091202dc79f856301b6301c7888edd181617ac3638f410c7616742488c0f12de27844c98657111e3034407886c9e23189c3128f109dbb3cfc2b180db180e3b747a4c6511e8f183c6014edd809e015405b8f3f01b6301c4c989e112de124424786c518123d1c7a48c0d10fe303c76e8c05029e2fd419a840106421ef276ec04b009e02dc2b1847d18023cdc1138edd14a53d2660181350b1e1e145f94f478fea3d162c78c02816f158c06d8017172e09040828e310292051c0e58c0517ea11f423c8c01016e2f941ff8c0f1e7615947a1c71318113d0636388850922195c4b789e113253cfe06d8c071e27170c601456381b6301c1028b970ac6060c2dc816b1809158e06d8c07040a2e5c1078b5f031a085c52985630c3e01cc04d456381b6301c10b8a53002e158c60085531e753c0e6048bff181a1b84210456381b6301c1028b97041e2d7c0c6821714a6032427b849d0ade38c42b681ed0c7611fa06dc01701b63c0c2b485631e753c0e78180db00ae3c4c08c811b05b20b2c6048be51e7a18d479b861b013619d45ff85950a522ff279ecb97039207e405b8b5f1802186c3188679092d3c0e06d8f03180a38940648149172d036e7898a53041a08045af8b970c3618d479e80f10cea036c2ca8c010a3e2ff279ecf1314a608345af8201172e06347818c05003a005c79e80a701da012a79ec6350ab615245fe8c011c1207b47184f039e2605ec00b8f030bba3cec79b8f131c4a05ac5cb820114a6158c08c809a9e772ff46018bff08a211a2789cf391e26012a79cc2331e6f2d7c798c13318053c762ee846c9e27294c78e8f13172e02cc6008e3108fa05246024f258b8a300a78ecf030cd93c4e00e8017045208b452980ef01453c46602847d18013c0e718817f15bd3bce2e58ade9ddb15246034ee9855e2f92770c2cb057115b636086bf09ee13f47748edd14a615ac2b68c071dc23034427880f10de21b43208639172e301424080b71c622f940a983ff17e93ba627e86c10d7e303c42b871b0e820ae45f24ee780420baa772c45118053b8630988210a021b0436486930d1a3b74529856505b215ac387874517fa22b460585c90d8e193c4c989e112de124402a8ade9dbb02d40598be5172e0b3415e84029db30b6408e4ec1809612122acc2d90ab11f8e4c7896a8c5b1d4c3e3459595be178c605832d0bba3014601857b1d823024361872f0e563b644558c0f0c5a1e743f189dd13de25f42ca4ed99816300c60687670d5a1c2476ac6971c313b063688ec10e960b64529820d04022d7c5cb861b0c6a19e2760cc0b180a300c45488b3181a303c3b3879d0ea61f1c3468e189c5f2e5c318820103f2125c5298b5f1812186c45488b3117a19d46068c0f181620341968e2f18061d9c30a8ec10bba2ff2760c4890d8e3b043f2882b13be27844f54ec5891213042288ec39ce20702717cb971c5e3012760c2d90e8e09c4365811d012a026c23584c317fd125e3188adf172e07e45af861b0cea0804529872b1d822ff42948bff013612cc08c84ed01a239c45f28715181e125c018846c9d832b7c5cb820114a618c402f85dd0bc6125c6028c0b181e38be0a4879d1b870c7c4454dc18b7230126dfc4c517fe13b430b861f047936f62628e70892f1c9c0fc820516be301c30d88ab0aae1cac33a8421013612cc08a84ed019639c4384869302f6125a6ddce310b3e05d26dbc85f055a1d6461a4db185a60b3c46947598eb2370243ccdbd1e6236ea3cacf1d1b850ede1db8f24861f0c3c6db41f79de636c2057c87903ee1e540578f129b733c446dd43f787ee36da3e7cdc31dce36da0b9c1731b6114463e78dc288cf21e428884669b5b37047178dbe8e1b36e46df870d1b590d561aa8ee89d5321e40fb83551db11abe6dc8dad0d5e36fa36ec6dd06aa) (ReplayFast.packedGroup 6 0x213c4da8c0d13aa1b9448c899d0d161e6c5fa87710922141c4b7803f13c2264c32c82170412057a3b8cc0714a605b456f821704811d5e442888f181e3034407886d0b391d5602c8555180e15445fe8c0b0b9217aa294c9e512510f3e25984ec879b118412480388197032c063802285c31d5c2b14163806a011a08ac017003a028a06dc6951c31016656f805700b2045406d8c0702c6185c17083cf10f618c42598c0509da13ac1e685e3180604cc2c78b5f0d5a08a40d480a101222e5c0118149024e18344198754879f036c6038dbf18020b8406d8c0702c6045456f805914a6149460483cf079a3b621e7c5dd0b12300a170cadf00b22ff41708c010ee2147c52942e181b6301c56f8059022a2ff4245865d0cde058c30b805710f612cc24284ed0d7a1afc397850f10ae302407c806b181e1d2c43a82cd02d7076c06f416397fe3d2408a8bff098a036c6038adf00b2015c43d8529180a300c0998b5f04522e5c0a481710036008405340db95be058c52983cf15be3a9c60285b902c6294c08a805901b630043b885211db2302208acadf022a05ac6038ea71b8105ae56f8059022a3cfc0b58bff0a323cc4600416b85c2301443d862f18023984292816b18110f3e5ff85291e91058e297852317fe036c6004115822a00d456f8059079e301443d8c011d4e301c2ee8bfd1e76147c0b14ea790f6300456f80590a2a148c0b18bfe879f2b7c2c88ea7079e301c06d8bff0a5214bc52943cf98062b7c02c859100ae04cc5af8229172e04d40a483cf17e53a9e6008ea71b7e294c28f8de717f936fe56f80591b7d3a9e6f385e4822b2b7c02c8f4d17fe04547538c06822b2b7c02c8dbf022a301479e8adf00b2015c52980ef180604cc5af8229172e03840a48edc822b3d345ff8f3d18022b7c02c81150c5e294c28f852517fa302479c85dc9e9b3cf47a4cadf00b2300428a8c070a323cfe6df8a529e7b2b7c02c805710f6301479e8bff099239c42948a530a5e01dc6038b5f045211bc5cb801b029205c279ec87b15be016479e8adf180a2ff42de80c90bd13cf643d8c05180616cc6f34f399cc205aa79bc63d0a1d14a656f805900ae21ec60289eb044e14a2798c87b180a0b8456f4f259ce211b243dcf3114a621ec5ff852b1e4921ee792887b0c6e3cc452985350a6e301c6048e61117a302c2e78ade9e4b11c45fe487b8c6e3cc479b8a531e4a301c2ee866f0cce177c5fe8adf180614dc295805718122ffc25989eb10f602840d48091035e008c2bf860d1e7213ac2c787010e061d563aa8e189e73139c78e88270d62214c606487b8c6e3cc479b8f25180e199c52985dd17fa14ac5ff84b30a6e30242ef8c0b180619bc27887010e06303443d8767181e38643aa886d0f813c967988a530a5e3c92798cf311e6f016456f4f3188e22ff46df8c070a4e3c965ff80db15bd3b865fe8f2515bd3b7601081709db3015c7538c070c2e1774337865d0bc6300c6058ed9090e1a3434a86bf0faa1d0c3818e189db312cc23984eb0e021c0c37a8c0d0d321d9c43d87550ea621b46074ea781b63004291816394a6045656f81630ee2017c2448c0101d636fc603852118120b64601813316be026c1138117022938be4c789ac9b7f08cc4f5cb5f1e622b7a0b5c8bd02d6302a3b8cc0117fa146c79c8c068b2b1b2c753416395be04142af805709061b047708ee881b719140b18a53042e090c120863f031a12cc29a853917fa302423980db0c3e015c27584ed0e021bd405080910046300c2c786990b02158e3aa860c8a670bb409f41638a9a12cc27b864502c6015c31b863f180a14a65cb8149024a05c20b1c50f02c5144e5fe8c070abe1574529821703f23d2a24bc96708b103266018497180e183c09a8bf302662d7c5fe85e500aa032428987f50cb2163c4c989e112de123a289cc070c3e144c60488891126303c6068785074e203c4244513980e183c2b2854b14a60904600863b0c4e19444c989e112de123c2c787eb0f0a303443f8c0f10ea076c20180b517c90326603851b0a6a300452986370191125e601813517e604cc5af80570bbe08a46028b9702920f3e0b882df02ed07e60fc83cd980a0b862d98c0283f3302460185c30b8a171c2c58133026a301c5fe8c0b16be2fcc119878514a63c0c2ad852508e230020b5c5c7180505a61708022822b301c2908c0917fa130402c823d0336020c47788f313c627544d8896702d204545fe86d10e8e303c5fe86d10982301c50a84d30e0612c40158c0d08b2115c43f87710fea23320b4cbfd0a42302436884f70982015c50a885502d201c407482a50e8e134c01584590cfe1c7a0b4c0590229058e02c80f901922ff46038c010966033c08acdbf01b7300c2e18de68193130460380eb00b2015c2e5851b0a66300425980c901f2033c068823d1b7e2f940cd808311de278c03389b1126e38ac35b82ad0e3a09ec42a833d08150326603851b019101660b18a5300b2017c5fe80db180e0814293851b172e2ffc60080cf0c7e02da06dc16314a6016402f8bfd02d2302406d81150a3a300431880b682d3058c529805900be2ff402b81691802144c5ff861702d6382460281f90c5e19e20fcc05702c6294c02c805f17fa05a4600851317fe185c0c2816b1c12301460180f700b622cc45e88a9181e302c606832d0d8e)))) (q (q (ReplayFast.packedGroup 6 0x1f9c3e982af078a30ac73983ef07f6328c64d8895199e20d43c286fb06b20d5c5f843c58b6232f4613889d07de327a0bbc471078a05dc2a785510a0e14146618cc5111222744498ccb19423324407887307de124a0bbc3c508e211cc0bb84910c8e330c31886730bf232e42c585138ea621cc732449188e611c424887eb0ea61f32248cde708e2163c65c43c588e611c41e2848f9c761f321e2c4710fde1f9c247863d10ce22bc45888ad1986328466283c5092a161c65c43c58a5a14e46578a770966143c06880cf18520f145d9448f88e611c4246ce3b1cc905de0bb8471091a123c2cb872f092233141668493855e30a2247c47102ee11cc2478cc30c8e1592247c48f0c62143c2fb84b9096619cc6578867117222f47328cc9198a1a44370870682ef11d423884930af6144c0f281768af712342cb872f0922331416b82d91606328410a8a76892711c4246850b08e611d42bd8de70b2e1cbc2488cc50566040c169849314ee2fdc0358079195e01d4276861f16e9165e3f788670f9515ee2bd8493018e01ac53b875d10ce191c39784911986331473682d3195e01e45fb457b856612442b2c8670eb9144e0c18b028927076c06f81030922219c219840c89231cbc3a58cc4891f1f343e58cc70ea61f74433448d8da61b443e58cc50e5e219a196ce650f8e016619a86d30ec5015e36b887280a3015402980591806015c0288c07065a18e42468c0b0b82226444785a11812303456f856b101e294c0f782171c2912361968051180e015c60185e10b862b7a196c051180e015c6018059180a16c424e41f983aa09020c3c58f0fd5014602b8c0300a6014460080590c66156c2b3856918123c0c529880f030e1774253866d0bc6301456f8c0b0c5615ec100832d0d862e5c0fc859712fa27bc4ee858f0fc107e602a805303de1e842008bf4830f015c02c855b0ace3c0c30c80530c66015433b81f915bd015e56f80570aca2ff460185c50b3d032640c886c80ab014c02a88ab114e301c60580c90b9a2b7a064c05300aa229c605884f18121b0c56f832d0192264c4f089df0fca300c02c88ab00a2061c2b7858f094d061e0298055114e2b7c45580590a2612242f640c980a2300402980551156301c31380591e8e193a02acadf00b2061c3358c0700a230043138c0d0c26193c4c989e112de0324605848d0d8e0154248448d80b23d2a0c3c0c91816016456f85cf0b9a2ff4603855b0ace3c0a064c05300b222b44578f03091e30346018053115a30240288c010d8a22bc60386130c4e01642df87f50c9e264c4f0896f0b1e1232029c051180201646078053180e124c5fe8adf00ae172c241868d0e2617b40c380c9181115960288480819315945298217019115b64f189990d15124e02c80511802303c3898c090926014c603856b14a62b7c10b82410bde217c2b68c0b0b9a12722f7c1d702fe12722b6cadf1e261fba249c05900a230046078713181215ac529871b17ca0b343688053180e21fc442885b10ae1d146068c0b0de61bfc3aa8adf0482015c0ed856d090e1edc34c448f8a262b7a0afc19106a5014e0288c01181e016402985671e85014e02c80531dc219aa029cc0f00b2014c604856702be215c02c866d091e16840bd8ade891f0144162c6bf08fd057e02c80531812159c7704053981e01443898c0080a301640298c0900a2300c0af8c0f1112301c2a4854f17fe2ff43948ec482bf123c0288053181218f440782c502be301c44c8c0b10da1ef2247c05100a6302402c8c0d1e06224c77642c5858a27aa0afc61902bd0b16407863d18060144310815f180e0b144248397074e0b8c76b82e5003612cc348858f08dd0b16028805318122264605880f0c7a300c43687bb0fd616c4602418797fe300c5fe84510381057e601805100b215242a78bff17fa114476281c110961ac2054c0a9003202b207ac9a30d15014656f815f1816061c02c866b0bda016456f815f1816061c3358c0700a6302436185470aa6129c5ff8a53058a085c028848f132a270448389bf01ea132c39a418780b217342e78c070a9e2ff20afc05300b2057c0c38c070a9222e478141879e262b7a0afc0590fea057c5fe8f45094d057e02c866b180e2b7c0298c0900aa057c2a68a53042e061c247c6590bde195a0c3c6c50925057e60486c500b219ac6038bff1e0618444538c0f0c521b92029c0591cae152c2a8855514a62ffc5fe8c0700a618440af81870e7622b445b8c0f181a18a456f82170b96195412187f5132620a44f081af12de132c247418782be01642a58bff0aaa301c3088e5714a615445fe80531de61d5c31e8c0714a6016456f821704820c945fa87710f76301431281870ca224844b089968ee321d40ed84031dd10c9620088750f79061e0a78325030d1d5e02c85510aaa057c72b854b180e294c56f8217181e216c12081db17fa1b3c5ff8c031d8a1d141668c07181e21fc6068a5317ca02c45cb8bfd17fe300c79d8adf08a200d410b813504862fcc0c68621037e0e9a3aac21715bd1b963278493932627844b7849082bf01642a88bfd18161b1c2aa8c070b92152c5ff86111cae294c02987550c6e1d5c2ce815f0c52193c4c989e112de3b94249415f8d6e016439d85910aa22ff43638555180e17242a58bff0c22395c52980530e4e13dc50a8c0f0e3a) (ReplayFast.packedGroup 6 0x11c423980ad1c761f1c42a8313025e1a1475d4249901e21ca097c0250912379c22586a30b1e116c4b489b9121e02b418c8121027e066c470817b13920c2c25184a50efe208409782dd04920bfc3ca8039051a10dc1d8412f804a12246f3844b0d46163c22d8969137227243bf896f015a0c0418c812111c205ec4b189e3129a11c42398e3b0f8e2154189801b05d20cf464685e7029219bc44883d8815b11cc238848f015a017400c801b025e11cc23a84710c221d4c31487ed0fd6399431e86c50b12125401a846308c200dc34c84b91032143c439851303ca05e2289c72f0c8e1b4c238817f0df61f8459385130e962bac16c807914711bee31e86d308e611d433d8e790c36076c37d80df07de08e237dc10301a2398a362c01b004a3c5c42a87d308ea11c40ba84f7091204840bf813d121627944c085db0c8e141c49084948c2318442c586c48c2311c42398e3b1cca02b400d84670fa604bc23a84891bce1fbc2f1861102e91b1671d80ad00360bac173824906720bfc1c7838d08e2119c23a848902ea04840bf88e1006a15462308ae7159a01ec59144679c763c5a056c12f08e611c4244888508ce02b42a886c5091e1f4c2f18e3b1cca18f430882ed05de0b9440d88730689184642a802d0896163c351845b12d226e44e4896313c626c409084f712de23843c08685029e18446bd46c58fde123a2a8c467005a122422580ad0b1e1a8c22d89691372243c4b289e51302258c4f188d5110a0484097847308e205fc09c819b1c7639943e687d30da6176c2eb864502aa005403485070962191c324805f1162090a056c467005a2214090847308e213dc24487530c5239943e688550fa61b4c3f5817f0b121b142a785470aa6154428389210272066c5918a35167a2cfc03b8729112602b46fd86fb1685241e14c84208d8b1624016844b091212c4323805f0bb625fc4c2898113c626e44f2893712ee25a44858e8708ae04f409c84c1098a066c05680a504fe0a64031865586c209ea233c885025e11cc23884951bce119c3a986290d62399431e846f0e5e191c73087e10d321d0c37a446788e611c423387d3091d119e6f3849508e611c423382ed05de38ec78b8e650f9a0b94094812b0c7a206c1a28873138d119e24c8de7092a11cc23886550e9e1f3423389930fe1119e23884730caa1d3c73287cd0932379c24a84750ec6119c45788ad0d8a17bc01181290256241a362c4711bce22142c5817f12be04ba32acde70b16126424a8885024204bc239847508e212244ee86c51c7a38ec17580231cca1f3440d84bb0c7a0ce43b185ef0a1e22c432a806b01960e3c01489c104711b166f3888502fe126424a812108e611c427b86c50eb9257e59d815315b1244e4b0895e8d8b162c43386c5122620944108823027a04ec014819b09ce0a6405681770841277671d847108e639943e68de709321254094812b1326119c4e3c8af115a241a442c125110927060c28649027a176c4dfced11215268e03482ab04f925be225858f005a1a8c764845a920f162c483872b12de2cfa483ce71120e2656271846e93271d8c13383390b161cbc3a58c8e92fb27544b3496f9afa16e46c149218896242448789e3137226c44b4845b0cfe0abc39249139226255c4e6890913c626c44338e450fba1df2488c61f08dd241e5ad846e91c3112c2c7802d0d4604f422d88898b9e243a442c47508e205d243fc001027917be31f84bb0bdd21ee4d3884f93ca25ca3f2c42b03b608f23f0cd91029e2d323cdce3701851dc6075823e8eaf0cf43aac2af04f91cd600a8eff12c51bce72589628c27112c26286128dcb27144f289f28d8f0b5c3a546c58fba2154323872f113e27c44fa89e313aa26c44e38e450ef11b0e32585fb032e19dc66e46598e4e1c8232bc2a5067a09fc13b464f886619240c181c515b506560ca8022825f04bc32787ef08e211cc31484750b16196432b81248cb305d432bc17f1601195601182eb00de0d4a327c47108e6123a315c4c30e5632c2314c7530fce1f32313c98f1221189647080148bdf143c06a446790c21d6c732435789761434037860c830f01ac011412f9c7604ba0bbc2d90e9504be2f78de708ce0d5c0bb847308e239943e687d30fd604bc0c3461380561162097c64d0d46112c2c7802d16023c6c4b1896913c626e44d888d51392184c177812f1e2e04c40928b73029a385c0d7461390aa13dc3be87810d0a1846449871c830f061c65d45ef88ce0d5c0bb8647197616cc58244679c76119a2e7c9b912d117360d780a88af715ec3a185130e1d15ee38384c30e66208c6aa451385a61d2a249c2990e1d119e318835702ee11cc23a84710f9a1b4c2f18e790cf639842fc85f70c361f3423387630b160ce45b98b01026231fa233c4930b66162457f86b10a2611bc397850f003200d458381db08ce159616c82cd01bd124e58085131db605fc0eb8bb0878b0084052435782ee11cc238854f0a8e15442838505093a0d5c24a849d09260f143518587089638ec73287cd10ce229c158802d195a33046ec86e112c610844f1827f00d224dc13c4493893a125424f87dd0b0e0f1465d8cbf0b7222743b1833b15f90f162c38cbc86af1d4c73287cd0fa61f9c1ab8873101e20641e284918d5a1c1a1abc7e70fa60d5c1e2c7291ce616c465e43579bf6)) (q (ReplayFast.packedGroup 6 0x160a5d8c3510ebe0baa5cbc6d3066a201a5bac26706412dce0d783b496bf067c03f412f824a05d2056c6d3100e09b4258400589ee02b40028507025e125257fce350185213e41d843b11a51b1613c8e8f0dd504be18c851306250016002875308e611c442786b11bfe12e45af812f0fce1f1c43086da825f2d7c395847108e600140568313025e213c3588de709ee12243a186470d8a36843188ac915fe132401a4b5f88e6001442786b11bce1d4c056847116be0c4c156812f0d620c6439786c502fe2be45aa8979859a0eda427c84f0d42130c395847108e600140568313025e112c27b8489005a11644b189e313620ab4391449793aa00b424b484f815a0c4c002875308e611c424486ad055a213c2628b5f025e1d4c27b872f0d8a25e43e386470fd5213e00287530d5a213c5afc7e716bb20dc70c484f89ee02b418c80050ea611c423983130a2601ac28686ad0d8a1f1c42787ea8acb15943a54b5b85da1e42580cebf0e452bfe3958647055a25e2097c75310aa216c0974afd8e46258c57dc9e313612bae03580f903520292573c6d10e8e2b7e13484b095933984237484f8c8e1cbc00284730da612c4134805d00be1d2c42780a501461bf46fd484f909e294e0bf8b4c92f31c8c2a9853a840f216c39786470e4626ec4d989b7131e27944dc89791272254c29d854304ee0f7c1eb84c101d6081c13f84150b99271e166874a93571d4c3f388670f8d248616682b8909f186c73c483f8c6239822a9c9bb0277263c4bc412f8fce1f1a065c8350841001605684f7091204bc00285470aa6141c24a844b0d46161c18c8313062e00fc0e582b1019600ac032884f08b5032e0e5803f0b0e0c0406580a9033600b40bf8f2e81970ac449082c7057901663ee8776800b04bc056847500b2271c00283130196066c09d858b024205fc0148139121e26e44d5883f0d3e13243958b5c907f032c0cd89c7025e01640028475015a126c189813b08e60c5c41f817f024200a42c581391212278c49b850d0a1638ec2388e711bfe1b5c6f081ab036624163068ed70b0520fe0cd84f7007e072c03280ef0176241447d88fd12ae278c4f289bd11de24e441f84c9005201fa09dc19b060200d40d7858b024205fc177813b1212278c48a855100d6008c16f8afa8aa300fc0e58156819702b418b8313000a271c02c8499093604bc239848915be2b9c28580cb0e56162c0bf8551020639ec59f45518e5613242a884f1167e185c3a382d7048515465648b29146236bc03a8ae2819704bc4e380ad06262b7c0658de112762754486858b024205fc0148a5281970164738848908e604bc24d8499138e00140568313062e2b7c573850d061611d44e0858b02fe1544185831713822bac08180cb0f2a0b7c1254aeb95d60b7416f8ddf004610dc06a823895d70c2c18b89c104961e5421b83b504862114339886a95cf13dc01f81cb00ca03bc05d890511fa255c4f289bd12f624e441f84c90e5614fa41fc0ef09ee39c46ff84b90a1e0ac437d82bf1bc218c431f863d1496387441f4adf800a271c02c8499025e02b427b80350e1a2b7c03580f90e56162c0bf80a31b5e2cfa56fc313060200fc0e5812102fe2b760ab8acd923626e448089ea94a70bbc09e49eb80d227aa50ac06313d70aac061470d89ce1c32002c9c7025e02b43248183000a03cc18981c70b1604840cf802902720874294c529121527764348db492ef00fc0328e8b1d49001609789c70306192402c8499093602b4180847308ea11c427b8489006a0c4c18b830b038e162c09089eb0bb625fc4c2898113c626e44f2891512ee242c7528005027a04e4286806b05de066c01189dd025227046d781430e562b724f5c58b038e38ec0c184f70fa61f1c31e89eb00d6008c56c8129028527ae0e38f2101e20ac473480be93bf01ac05349dd8156028c26080eb0a79271e18c80ac93830a3c14a82729327185c33a432d855a019c78a4059865a1b4c02c812f0b0e02b423984710912264c18c817f167a2d042db8b3a9327161c71d83190f8e04840bf88ab11c22d043b48b4292d30904324818312bf2b6c588820714710cb60568313063204bc2588269065924862c3817f15e1213e06188db12c50cb62c382ad02fe0edc5784059825e02b4239847100b238ec189832d0d8a1b3425882690fba161c397874b1b111b1631e8dff103221ca097c0ad091212746f3812f0d8a1fba41ec0ef12ca213c29f46c58d8a0c4a3f0c8231e011846351844b0c211bee158872f10b61c8a247c44b091d1b16351844b09ee0ab4397885b0e4626d44ea89670c2300b42c7845a825f379c351849d015a11cc23a847109ee12240978e3b06320c4c3e388550c7a144c28582ad0c22184c033896313c626c449b87231bc209e4393872f0e5621ac13f8421079e185c2f34611855a2154351844b00d600b42c7802308b604a4095896313c626c449b87230e4e1cbc39588610c1a13a441e842104fe373414c4513889600fc0e580690556030c47f89d511ba123e0168e7688c7076c120412f803600946f386a308961274056830108e611c427b84890b1e38ec18c831308b61f1c4b1863d13c626c44a6812f05da0bbc174833d1036215443982ad07be1c8c1eb81c70e4e1cac208866f10d6234a097c0250912379c22586a30b1e116c4b189e31362) (q (ReplayFast.packedGroup 6 0x3043378171038618fc05f850f0a6214e42598d46923b217c35b8ef71b6a376a48cc125122b0c446dd4901824a1ab473784b90ac7143c31f8170830f00e400286b709ee00fc0c385930ac61d443eb891510be0c140e582b10f5a275c4ec89b9131e240448e8df30185245601c8187000a164c2b189190fae00fc23a847109ee1224090817f0dee25fc4f1891502ba0c045ff870c923300143eb84710b0e02b46bf4563800a061c2c98039007e11cc23884f70d5a39bc25c8069055e143c318863f0c7a3b842b18499024205fc70b8e731cd226d44d989d513ca246449c815d04fa0c0419e84090d8e10ca2b1c0390d5a11cc73784b90a1e18f43188005030e13dc6678bf4830f00e400284730912379c0c386a3089600b42c78cbe830f13dc3568e6f0972143c318863d0a260abc034844b007e00b473b8bf511b2071457f4039800a1adc239847508e2143401c812506aa217c0c38de71ce2158c3eb858b110a2e5c6c7887710321d7c34c4db793aa274c3d6456389ee158c0118ddb055a00d43ac89879366019c4f2893904f9061e002847108ea00e427b8489030e18444b189e313620d54311c6b71e69081e3d6830102e9061e225800508e211d401c835510be049435b84f70912061c01685891bb60ab44da89b313aa27944b3893908ae1304262804700ba1d64258812f04ee1b44180827f040e20dc210435583ca378a0c3c6ad08e639bc36b8f2900720494286850b000a11d42388187108638d43c887f505ee21b40b881750bde079406e83551b6e008a0c3c6ad1cde1b5c0928ee503c205c201cc0050d6e11d424480391bce39c42c986230fae261c74d8e3310ae217c1808ae9030e138c2c5812102fe1bdc4c089e5121611bc012801b17e204f270bc17f0c922d1a0c3c50d0a163b5c090858b02fe1bdc5f8898113ca242c09e80250052061a4c3c7d70b2627644c789870ded2ba636b875f06a220bc567c863103d1bde2c5817f0bad188e00280391bce39c424c849b0a1a142c239847508e2158c73786d706963ca42c98e71159e188c42184e30b5e1e4476e866905ee05fc5a382830a5a2ba437b8b488c473ca42c98ed70b06008c306803702fe188c42f88771695188e0e8834f05d639e4187434b806a32b476b802280731434285800508e611d423884f70912112c1a58eff060a3c6c3568e6f0dae00b425284a30c46131477980388c471ab473786d71c2e210c2748e350bc6188c0d8817b1dd1385e03586ad1cde1b5c7728e171dae078c0d4834f03312dd64f189ce869700141a5859308e23c521a5c34b0896143428580050d6e11cc23a8471091212947768b748edf04840cf817b0edd2dd601584c509ee1ab473786d71de60f3c01c885f055a21dc6298cb3076e09345ba4ef380ce3ca435688431c6a1e443fa82f71d56069414189bb119e021201cced71dca3bcc03782f90072008a1a5c50d0a160014239847508e213dc2448f0306963c6e2c98f158b123c4e0bf8b3a86971294251834a9e07112c77fc6b71ddb1d443518611180f15b44b1434b80d61adc3568e6f0dae3bb407c8eff10be0ab46ed89b71372254c60380f900d63b5c772802303a206a43ac819907ae0d2c20884150cde08fa77fcf290d5a076c06f82b50566383c77988430f213bce7948ed71dca0d3c1744eed8d5a39bc36b806b0d6e05ec7748e351dae385c011885f055a071c6ed87591d930f7c758ceb1136d38d64218ec89c2f1ab473786d71e5201ac76b8ee50046078c1a780331c2e0bac0cc830f012a027c1598e349dd31fd42f1864d10ae21b45a74ee59e522412770c85f03962f5a76ec17f16493b6e07c816a92ef07140c189769d1719240c185d88ac739c4286850b0042006403785631d153b6621581ab068e0eba567c6490306327c5a385630c3637bc5674ed58fea3862768c667036608fa5f9c72717e525364f1894c9d931ab476a4ebd80d6078c0d6834703313aae35b872f1d4f215c38e4e178cf2385a5fac2af17ea39cc75e88d89d4b206c43b4e8f8856102a745c2e10b061a6473dc6d706ad39e608182b301bd39a66e08e689ce71adc392872110ae1c9c734c83708663a0a731c2af04f138f639787d90c8e367271ac4310e7a0b6a70bc72f0c9a215c2b28da110da1b5c40b86989c2b1d5c1d848d1886623426e0c72f0c8e3aaa667c589030a03c4667805f1469333e07881850c9212c413586d10236333c3188a389b7f10cc1204db5936a26764ea899c9b5f185c1e74ccf81e2192428785f7097212cc33a8ab50e561cbc41b8490998f18fc287860903d533062c486a1005a32fe22d896313c623545fa4cbb85c201b401148f193ca23c2656c0350d62139423745db8c9206142ed4ca38c3e13c264fc649030619d45a34c9b9c96270a647cf2913460cf4646c33f05ee0ba263fc1f50252065c1754c2b83ae222a060c0f1018130a619e82ea984f03c4607c1c50175158e3568994824f1c9c13f87088247048c09385630d31303641a878a98171ab47374c07908613a40d886670c4530161708698980720d43844c0185da0eaa5ffc02900ca03bc2c587d7091204bc01f81210b2605fc2eb897f1302278c4f2891511f6242c7848159017a04f40e182a505de0d14215840497fb0c440974bf580d2123a5f9c4330cde234a5f8c2ed05de0d141714bb38ec2) (ReplayFast.packedGroup 6 0x9d24f0c0bd13ab38dc13c49c590be27124e9c69705d5271618287b4936f209c4db8e1693731ac400d846e936f26dc20a8310936f0dfc1c1833d05da0ba24d0c6b108dd263e21d83af12af0cf44d1834492ab255c4aa494b92ae252a498c957126100564c78014925f263c497468b93721a2a312c9b90c49267e4dc89b691bb275446e498393aa260a486c9d5121926364ea89d292cb27947a0496193ca27124a2c9e512c9242e4f2890a91ab278c46a48e592c2239212bc9e104ad24d64f489e68d17267c345493393421a2a2f8c98d0be10cbe4a2832e84af24cc12b48e5926a095a00ac8e50029237646e801491ab235400a4f5b84fe0a6403382789eb338c44f74f578d7e27be2428005090d262e4f7898b0be130160388c048d871804361497781da25da78dcf1b0fd53c4e78981e48f671adc3d9476f80521dba4afc95f0481285650a806a815f19040574db98e5636e26d6c6ad1b593bc627e8ef09e871ab47a14f559e5225aa770c6b71dc124de42b89368df713f437d47e18d3e1f82192c64106490f3602e83cc9dfb146c77e4e9d88963a7272ac0351ca936ce01a8db29cb300d472c4df79bee00d222dc44b08b5115e225845688b3112c22c445d8896117222ac44b08a93d4e034875491b304a446c4e0b9ce2382a7a8c2f71e9f3ca40f84f4d85d20b9c19e830107ad3d2e40d81ee9e933ca417987fb03e123ee26186a111f53d1e326841b04493d162f984f09e8720d42494f3f8da6202279ec0ed00f9324e5a68c93026a360a24bc4c30d42125c4d44f3b868a0b9279cc41104813cd642c87ac9e63209c39986ee92d70bdc4b54f2f9066210c3064f1b8fa61fd442c87ae9e2b04945ae4f138242070c0ed817b02b130160378c0491eb26e447a4eff834603cc0414ef58c923bd277bc069055e39cc13c8ef3850a06ba776c6b1006a11ba774c1251e5201a46478755062230a2770c7291d4d39de0e2815a8f671f6442b87b28a8f219c2a34e73814a02a4031827f1cc539a6394871c9c5f10cc7144e1785ce0bac176833d070136263588cc19e5238625ffc7e71c312fd607c80a496bb389418881e502dd273e092816e8b2f0c4c2cb43559c4a0d524d8c7f5134f3ca44cec6ad16b926660cd80a492d71ab441a879091d323a400a496793ca269a49cc1251c4a05c249bc85510b60c4c3e548d986260d3c17546e3933a1a2a36dc90f02791b360e8823e8d771a846f484cb12d638bc37445ef83aa111c0f2455382de0edc18f454f82f604da2a3c31f0f95123e2fb867288eb2bec4d244738d9a1aec34c4471848619240c280f31471081e2a98f04830f1cbc3238d90825f21544664039906e1fd4464400589ee122423880050072125424e812f0fae061c09286a30ea2112c48e831117e225ba0c3c5870b263c4a097c039092a112c002849d0a0a141c2a3854f08e611d423884f70912061c09786a10b1200b422d896313c626c449b89990d6e01a41578ef71e6a09e4392872106221e8c3d286e3195d04be22586b70d5a39bc15786d70b1200b4097830106220c5442f8f3510ee0afc4da8c7118ea27542db89d312ce1eb4340845a830f00e424a844b093a141c2a7800509ee12242c98cc10d6e01a4157848f11b227944d989171e6a1c94784885517e900e6002847308ea11c401c89cf030e1b6c49c8e73193e081c239893908e211d40028039139e1b6c7398c9f030e049427b83111bc62ffc2f78ccf806a008a64fc6b11cdd24e60c380390e56001457389390fae161c0568d889273122427b80390db61a84261844b030e273c00286b708ea11c42c48ccf08aa258c4f189b11d32217c442c1d71bc51b6e0c389cf024a00e400286b708e611d423884f70912142c1aa885f1e0a26d44ea89d312ce2bfc36d87510fae1eb418088848db7217c78289b313ca24e43588e6f1e521b6c40e82e905ee0a146e649cf80720014239847109ee12244e78e170b2639a473b87d70dee327c4bf4edd860239e60e184089cef1ac47378e738972143c2ff86da9cd31cac2618ae71a9e38d625984eb0be6143a70bc9cf0072001427b84891bce112c26186a1005a11644b18c9f93c626c4778483d898620f46f449cf80721cac00286b709ee12240c38593193e1d4434f87d70b161bdc4bf898113c627944d889cf138a3a6475587211c661ddc42a885f054a0c044148345085a101a64fc50d030e00142c98e1708e611c43588e6f193e217c71a881910ed327e0c380390a16143400285931c2e11cc3588e6f093211c436d817f0b261cac2fc8351103238d442b8c9f03b610cc5a4840b05661d1a71ac17f1695385e01c872b08e22b9c2c48d7c830f00e400284f70912379c251844b0d422bfc4b181871be7278c3a889991ded2bfe35084c31203112c47dc02d08b1061e261872b0d6e258c4b2896713c627944ea89b112e626a474c8eab0a76377442a87f50c8a208446488cd05ae1d1a01cc00508e611d42388039030e23ec4808aff040f217c3eb8751024a1adc27b8ddb136a27544e982069b6b1d4465fc44b17fb1a8c48e4aff88e211d40c38bfc920304943568e6f09720abc28786310c7e18f46f1817910be0c5415f8c7118ea16c463548fb830e049401c800508e611d423884f70912379c22589010d46246442f82b1005a163c22d896313c626c447d86fb0e46))))) (q (q (q (ReplayFast.packedGroup 6 0x423e00b801901d142360928162a117007c830508985fa092a843c34505d541861a2831320c142163f587c8a10704dc17681f0a1030d14174507f854a215c816507d868a3cae17b8f2aa0f71a7c3745079854a0a1c0339077802a41d649f82789d2b1a842658e950dd941ce09c9071921a23ca837c69b08d941b6143906b80ce411a834c31f0b4230aa833c01700320382832c5890ba5418e2d0888aa0c338ec175505f862641761a28e3b05c9416e1a28311080936f66de84c1098a11aa82cc7d50ea21eaa82bcdd100323e5a822c2f71e521e425adcb5b026d3cee1a282f705c9387e26c81c0860f3a6c2c589d911ce1752105d01d2032012c35b88570d1a0c1c394820b03b641540148067050e411c15280e901ca006407581050992020446789ad16ce11b2105c3070e52406402584810b221af434a868d203a215c35b8f3b1ede04840bd834504160bdc17482e500420c0470f904507fa10040718dc90e862d52822c2e9004205ec39480e9208a0acc3a28b549c3f05ec0148067033e0a1c82382a501d2038c0e180eb02b6387c03e50478e3e3f0e75f82788417208c3ea87510d3e1eac4eb89d916ea1a2c72789f1001a227c450820b02b13cee42b86b70c9606145d88e9b0f660bdc1808f3a97631f644ec8b7511ce27c42ea889f0b1620842d74307a032012c24085910d7a1b0434a868d203a215c35b90470856076c82a8029068a3f0c2cd8bb120a6102418086b70faa1d441838e5b0f612ec61a281db085621b482282f505e22ec41ff80ff81ca040c07f4bb183b62ec420280210566038407fc0ff04e5411617482e500420ffc07443078faa215c35b840908160c1c15288030e3e3474397889d0cda368a7e1c3451fb2076c21590450fb23a6c2c589d911ce189c7e14fd9824a3f627e1c12102fe175409c86450c8e066c7e1505580d603e4070504f906a0bb417d813f03360ec411c80ff1381411e2c886bd0d2a1a341a290471ede04840bd904f20a720d4828c2f70f21413e42b86b70faa1d443d589d913a2189c8258f6108964136351899aa0971a543468029033e04dc09c82ed0b1e0ba4824c01b08d9411e1a290430ea2411641a82f70f260b941838808a0871adc32587d9030a3e844ec88e70baa162c820c8350b5d40fe27080a8a07b00fc7f844438886099c222503b8982029281cc6a109861cac6ee83790dd935e645f8d78a06f10cc11e503583b60392819c6330ced3fe60e18ff903b540c6168829aa05f1cf43844f3d80ca068c79e4fa18fb23e82481c069055e1c8448180c2a05b1ca438f502b90423c0441d5029807e23a2813c6bf1bf5409671885ab0901408e3499018a043131422b4deb875e0ed419e8dea9fd70a947f5501f90ce371280ec6bf2031406e2138335081140660258482a02f3ab44eb4fe980ca03b47f44ecf8fc23b3c02c5015866e1102809c591138940460618eb307b520be42a8857105e207a7decfbd1235403e4188acea01b1c84805c99b136540261578a1912422892803c1d30331401626d846aa00704347f88183038a400647f8fff9cce05627fec8570e3d2b3e1a48ace9ff7258c22e4ff9830605627fbc44b005623727facdc900d638940f280e09fe71c9c2bb40598d3e0162763cdc91d8d3fc6075810d038a02e27f7c59102c1016641180589fdb1c9c4654feb81d603927f4c1c901713ec607580ed1f613cd63ea8f349fcf19c42bb4fe5822619c43a085769fc71f8c22e4fcd8d6e217c1568e9b1f9a09e27f0c62f0b593e663938f989fbf1ab442f82ad04fa24ec4c687b30f5e20dc3e9878a9fbb02047edce4d04f13f6618882ea9faf23e44ed4fd5886608fa7e9c6b710be37847e68e9a9fa31f5c3a882e905d60bb4180877d1f4638ca7e7c8db11dd3f364a089da9f97253c1ef4fc984fe09e27e3c1c501da02e27e2c4c108d13f0e082823e9f831a7c41187290dd53efe19e8067050e09ea7dec8e301713eee72d86229f73071c20b83dc9f6f3db44e24fb58d5a1f9c7d9c8370f253ec63368576899f1fbc33785ec897f133c25f4faf898202127d6c1cb01713eae01584c51c0a184a300c5ff0c020d4a7d4c067010a393413d4fa785621c8a7d2cb750f613e8e4b089d08eff1a8c22e87d10efd3e8642b87aa84eb019419f8283055601f472682749f3f19ac7cec73b0aed3e6e4a080f49f3313042b94f979ce213642354f9588b63e4e76985d69f2327443d54f8f8d7e120a73bc1831ced1f8e3f189ac9f1b04340544f8b90521dda2a3c99f13ed07ce2d08546837307cc30081b89f13130422e4f87889615dc2b8872709823e0c3744f859d3e3e0e37189a89ee30abc13f80691ee13e0630588729eff26a43764f7d8b9e27244be89a9105237943bf4f7b89fa122c6954f798d7e3de236ac7370da93de62ce847e9eef13842b94f759d46056a7b9c2af133601a447e80b89ee31b8c49d82789edf38c42cf84809edb266c4e84e9d8986122c74e4f6b931a25427b4c06b01c13d9e15281c301c927d6450898d13e9214e39d866b0add213642985f910993d9616582bc9ec716442c98e31090139f673e815a9ec3139c3574b5f81e62d7a7afc1d511150fd617483f505cd303e03280ed181d3d7607681eb039229327a0c94706f53c1e0c18f0693d320a43bf49e78242066c0d789e582f604e24f1c9eb1c6e) (ReplayFast.packedGroup 6 0x3f92093cf83009604c40ea905509023dbc2c890190d7a1a54349868d0142407442f86b7024e1cac3d9c2ad20d9049e01487b310d6019c09390512135049e5c881271f992e4642f8b911d351ece3978fdf2081147e3a58267101104c67c190190d821a34050901d10be1adc0258481208604c408282ad06623f9433882b70ae215dc07184db0e4e018c143904686630c142c8885f0e5210d44da898d0f66416478d8f508263410c7c1804b0902164480c86950d1a407435b80a10e5604c4198851f0fea20ec70c50538982132401a846a8a3f1d445c889c486631cac182885f02fe147c1988e9b0f5e20ec829451f81d603e401484c9214904c6395901d01420c1402584810b22406435e86c10d2a1a3442f87431762166c43a81311aea34ec28f8abea0873e0c02584810b22406436086950d261a3480e86b701423d8482181051f2e136400c857301c61cfc15b504380ce0ab40148305208621ac84d8751138a275c4cf893d086a049c13c509ba176426c3118525086942ee156909b0c4610d439385170e1242de13f8fdca137217c4da898d0f5e414e3e982f70f25410e39790531fbf217c82c8b9193ae267c21ac2ad1e3d0cc618289d713b2267c727815b038603941528f1e82631cbc050830510be040c3a58cd51aea34ec190851b086a0cc419a8da11a32325c5aa823302622e425d8c72f02fe191c5d887b29f07012c240859120321a5434680a1203a217c35b8f8320863f7c0b28029033e426c1568067050e09e47d7d047127e1c9c4678faf0ae50596035816302ca038284dc029099203cc8524fdf8d1a1a542c88f831ede061435e885f1ec23e1c43590970c920c1c09282f705d20b9c033833d06023f7a821c0a1203a1adc80c868d0d2a012c24085911f06410c84680eb0052067c1568067050e426a852c2ad213f0a1c7ee43078fae0c1a84cc1850c961f64394830717621ecc828c301209f049417b82e6a087012c24080a1203a1adc80c868d0d2a16447c185a91ede1af43498f611f0e21ac84b9043209e059406280230062427a827c6491ec2067c80c868d009603a4847806f08d60ab4271867500e62daa821cf610596047402d8f249f0f3dbc2c89043024a1d4441a82f70f260b9c19a88089f07217c0e3817b060a056c72789d9138a1ebc3a887d305ee07c26e3c1db0a67012c82a429389b611a2105c34508150286050853300d6082c216901d2032012c24086b70d1a1a5436086bd1f06038407181e507fa100c15983f91da2112c01686a11b8e3e1c856904f0526414400d82eaa0a30b94178806104e5413e1d883ad13ce24242b6875105ed3e1e350844b104220ec3a8856d1f0e270c33587d71bd9371e39587471b8e232c74190ad0bbe122c6974feb8d2a1a4c8074f83a0321a3480e86b70a660284105842d1b921cac768844b005a1a842618dc7215a11744b1897d0ada26a43a886ed05ee0d1413f83ac9b8f1a8422588211076371c3a88f829da300d42364deb89c22b3e39d8420814314cc14c820b10d601ac21690190096120434686930d2a1c3c56784e909ae37ac07080e303d2078c1fc860d076215fc05080d89bd7026c8524533a13214cc26586a120a2076c014820b2032019c14390b7215a11744b1896d1c9623e413c8feb010114ce10590511f3a406434a90a32132131409090190d26082c4358695159e012c24090ad0d7a1b04346901d00ce41440ed8029085a14cc0cd8ed101d6429413f808111de23cc725890d12fa09ec22e833d1bd61a8c8274ed1a132131482881db041610b40708ed1047e01c4276866f1a43122c6904533898a0484025806710d6076c216853301ca03a4075807100de41cc0bf85990cde166c11e81b30c1914ce262806703b600a4152853301c201c476884ed0e1e09fc85ccfdb01093b462f985f50b5a3b42299c2a50242019c01480eb1fba01fc13f88f3068a0eb44868532a16f1a84410883b0de2163c7f14e958e5603cc74a5051a13242dc6f2c4cb0d42067c2258029203a406435b868d0d2a019c143808511de233c2b689ad1bca1d444109050a16f019c105886b033e426401490190d2a42b485a88f3121a428c4f2c12113c942d60cf802921621cec859c4c516bd42c6349868d0e0e1c2426090af84fe0212856c6950d1a16242c78ed4a157393403e5099a1324064854c69521470d147ec5099a132428c0ed802920321a34143846d211e419c15280eb020a13247ee50a789820a1c07581051fba13c415284b701d13e7633881051f39428e105886b2132076c21690190d821af47928031006e423c83382a5056603ac13990a302fe19bc3ff85eca14739c409080292146066c0e084c11fba09fc852c3450761428e0338e71005207042608fdd00fe09fc47788f31c96243413e8137067a0bb41d650a1921e09fc47a807c9fbb019c7ee5073805241cc03f509982f6067c09080292032012c346869509021644033909903864284143846d0036006478880e301d601f447788f31d4624340ad813705da3c2a850c6930d2a1a34105886b08da425c00d801900623c44071909f823a0a3c16c8708a133019c346819f00524264143846d213b419c84780eb054a426e7ed807ca1331a34105886b08da00c48339097211e0acc08e50978d261a3439d84d90e0d42560d7909381f208e2848c6b108d9)) (q (ReplayFast.packedGroup 6 0x3a8c72588d5121a09e413d803b2032120435e86c1054a0cf42c8902d05da0bcc17c813702f6076c07f502d85d20b94010830101d2070c0ed8fc582f6056a294c72f0a522de27dbc121026e3df670c817f0fe90fd61fa90f701423d840d2802906f21ab487c43f5a1ee02847b081a50052019c1fa90f103ca076c09080f302f601f483881369d3f049417343f5a1ee02847b081a500520de435683f503b643ba1fac3791e520bb4236801b07ea433a4a5ce0f0f2114a63a586c920310e0609081a5005203cc209817b038e086c294813686f340b405082ef06f20e04016858f1296436474f844b0d3e407402586b70ea237c482a8fb703b5252e34f84cb05123df422e4381a05a3a7c0828379070201ac01a8f1b09b61aac2b98571014e0b4c3a28670870302841bc88290d3e3a7c142902d020a430c37589af1296269457d82ef034a0e0405089ad119e40b474f810506f2076c8338fc500213ac60bf90dc9d3f0284816837910521a7c74f8dc721b21cac82b8eb10dd5415e1bc9013850a0282758d0fd13493a7e1bc869f014220a48168029034a13241448e9f067e3ea21c0c38107060eec78f901c9d3f13240ed8011119e26b474f4011851206940148087010a03ac0078009002241e40724379a05a02841778379020a3e744128e05005a1a8c2c78eb121b2138409085710cda1f740bf8781027a3d0647589cc9d6340b41bc8e0501423e740d2858f005a04141778eb1082a3d02758c1a503b60a0c07282a500ce09e449d890d219538167ce810501423d8482b84d91f2e06942b890670cda08bc11481db02fe10545634379a1f638142c786a3005a40b405082ef1d62436409090ff027e0de46e6893b131a404a1bcc19b205a03e42c7802d01420bbc13f837901521304879877e9d6313147588de0a1ff242487ecb752027407402584810d6e1d4480950fba1ee02847b081a5005239c470290f99bc2019c49f88cf21ae021287bc0a105063d8287ac23d019a090a879c7512039381681681db0a6643cc2c786a3005a028426281a5050611740338e04a1e740b40ed90f181423d8414181a5005239c4877d09d08d9432e09f8121219543b630d81ba9eef37247bb50eb867e019c13d50e98e761c1a7a0cde1067e0a0c7258f40a19704fc08f8b5ca13b019c84e502da05a389405081a105de407480c84811ede1adc3a885910b161f5c0c281411212242c3138b751302272c7d085d50efa37b4324869f0d46425a859c68d08d940b60bd812101420684177901d0d6e1d44816844b005a1a8c07a502d81420bbc02590190d2a1a340bd8121034242c478d8029205a04dc075846d1212006c00c90671c96038c6f08f10a1630bbc768909982f60684079902d824200a409b890f11ea0a0c7efc06700f90106017804100c13e6642d902c9d631bcc22e4bb1853240fa4fac7d30bd521d6182905090df0bdc79482ad086a3ac47a6459b855a311c68c82cd056d12fe03390b286631b6403884be824f21d42ff886e8143049c050901d2032012c24086b70d1a16442cd89f5066243a433881050ae2130484c433193ea166c80c868d203a1adc050885f00961204865833121b127d62cd804b0902164480c868d203a1adc050812713ea21ac7ce849317624112249c6930d1a1304262849293eb406434690d10b360284093901d2032012c24089f5020a164435b8fdf1f322ec24fac5910d1a1adc3978fdf21a1166e02584810b224064346901d0d6e049c05090b10b3627d48748dc91bca217c5d884c10ae219143358185060d43a62c884c321332ec46f2c83b20892ec62c790ea93eb42c46f281268b3742c402584810b22406434a901d0d6e028442f872913ea105c17b90cb00d6166c6e48dd721ce0a9478f90e5137a0cf44aa82e506020f722cdc0a1203a217c35b90192162012c24085910e521af434a868d0e862ec47b7859b02f621d45aa4bb190be42641828bb0a163012c240859120321a4c346901d0d6e049c05090e910d642b485882990e1e130487650b190d642b4349868d005a067c877873b055a019c38490b104fe3f6a877c591098a43b682290eb90be00b4351875108ba258c5ba8e9b138a3dba874c04b0902164480c86bd0d2a1a3480e80a110be3e1c0e3817b060a056c1568e6712a23ee275aceb508b539fe73f8f26a1cb43941ed50e78386071c71280e0a1cb3ac438f50e38e52216c37684750e3d0bee17d878aa1c318cc43950b3805a42ca86fc67f0dd943763378242a1b721643ec87aea1b338940ea9054a1af13040e050d5806a139423450d3833e00a40c2858b0271434641a9044a19f00c4833908f05960472866c85b21971ca43d950c98d9e1d2a827c7530632413a863c86110ca183277dc9f9044a087c0758efa93f324ac497890d13f243165ad8821114503d607a88eb026d430e39387291fcd430635881c093eb217c39484170faa208c4fa9058a02f416480b87e0a17f20ec3589044a1730ab40338287217139367268084a17b1fd42f550bb91f226f2836c61b0ce9410e3f785eaa08309fc4ef500580ce376c47489bc9f0720ec5ffc75317fd1b360d586cc852700d41494f5180ce0a1c3624f1b806a40125c8ce711c3d04c64cf891a824f028480e901900961adc42f86c11f0604c40ea9055024e3744082801901ca3e5c3d982b70e52) (q (ReplayFast.packedGroup 6 0x384142833f1b9a0ab40e18e2d1f95086e2a9801100d6086c1bc803907ea012c07081c306b90fd626186b120a50d7601c872b01420a14156835c8437154c00880a101f20fd4209821b0d1a40622a9c011140a154c01c84c307e9154e0088553140b3724035803906f2028480c804b1bae1a5407082b303b6078c1fc83fd05d60b9400d82f9053a372476389df0c3e06ea494c6b11e35154e01c801100d60de4050872b07ea1a842a986ed134a26a44d68ea31c962434497804b2032120434685910f26038c07082a51e26002413c4793805a048407580f902f6279409b80950b120bb47948b388aa7404c01c454f8d623b421fac3790d623b44008c03906f2153c2a98010820310fc02a409987ba0f6c1808c288023040401c80a1051200a41bc81e50132427449f88cf0022130426586b108d504061bc8039020200a42a790b8820300e41bc810107ea153e26084cb21810fd6033812107ea028401c828900520de47d48085067a407402588ef11e63ca46f88ea31c96243413c82a501ca40b40ed82ed0a9d0406033812100720fd4050828900520de40758105020e01f40db82a111de28145b18b6111aa382401d90190d821af408043f587ea00e42648553814200a407f435da03a217c78f8305136626f44b389550dde0f741ae83de8a6703ac079903487eb00e426480a1051200a41bc80671f52021419e88f3119e3ca47ec890d135a3cc480c872b0d1a1bbc41083631f6d00e601c8379014224ac1fa819b034a06840358dc909c23e742b980a50e4e005c83380e30386076c152841510b61d6487243f5925600e41bc80a107ea3894299806b1b9213847fa90d901c2439c2b98571055a104c0f087270e7e1cec876885b0aa61d4c6e790e48aa7217c2098445024e2dea299c02907ea3894495803906f2028414180670a3a079404c893f119e01f404280eb098203940708573054a0acc01087270e76411c42b85528133019c141809904f50fd6495803901420fd4156833f0a3a372427085730e4e1cfc39d841510b643940e181c701ca4154294c049056d147615680290506019c6f080ff127e1304467807d01d615cc393873b10b6411a1fac3f503b614cc01c83f5020a076c07282a51c0a00b47ce892b01420a0c0338279127e38b446789b3010a407426088571bea15ca1fac0390142147420d873b1eee019c05082830a3a106c01c8379203a406402586c10d7a0fd42948df1020114760bd812100720de4356851d00d63d846e484e1005a15cc2b887270e7619141bc901d2032012c42b869501c227e40e1821e8a3b02841bc86ad024205ec014828300ce3ca43c9833d036e00e480e901900961b0435e83f51be2040429488570a391e4e13d893b1c9624344a38b5b10420dfa294cf9f106e380c83890b48a3b012c28e85291bae008417583e908022dea294c3ed08062dea28ec0e101ca008417583ff07ce2dea080cf2900ce00a40758101020e01f470788ef1d46392c13d8279067a0a9481643f580720de43568e1e81330cf47948fd8812b06840bd8f46807314a47128b1d00d6025401c90d901c60fd4050841320323dbc360848b030a0adc1648b0a812b2c7429490d900720de435680fb024a011c04c8097012a147441b90230e1d1476050841303421472294c039163a0ab403583f5005a0de435680a11e5214a4209841501f220dc4948a730f262422539c0a1082a104c208812106f2237c0cd836b1d6204f2494c5891da9237e41b8f290d5a24a23c9c0a1067e04847518e4b009609f4070901d090200240e183051fdd14a6025803901420cfc58e8529034203e449582ad00d60de407180e1038633ac3c982f301420cfc495901d20321b0442f8305056e0c8487282c9193a14dc5394793906e1ab47da879310be0c143fa817f1ec6237a294c3790d5a0fd401c8b1d043601ac86e803901420cfc1bc83f51e5224ac156802d0d5a33ac41b8529125133ae42d872f21c924ae35a90188a5324244a6852907a9086e090806b005a0de407580f902f6071c10d892b121a012c4f28137203a3ca42c482ed1df62ce63fa81f0963b00e41fa802d014213140d280fe925304847be8b5a8a530c1480e451d888614a207fcde100ce0a0c72640399e2a0fd405080ff0072104428e819b0342076c849451d87ea03fc6e3803907ea03fc03583791e52048401686ad014205ec20d883720f22d6c4848ea31c96012c58e851d2032120436086bd0b223c4c004892904f91476050841b00d603a428e82a506e209da58ec0a1083601ac1bc835906ba147480c84810d821af42c88f13001209e4494c2a501c603ec07b8e0e8a3b0de441b817b00d603a407082b5059603dc7078737163a2ce428e8b5280730fd407f80a11b8e068402590cf05da04841fa802d02f604dc485892901fe01ac1bc8f2921de00e40e1821f043603ac29a852301c60fb4675403980d6038407480eb01f603dc15a82251c1e1914324864d0e6e1fcc46983ef007143be09083f5005a05ec1bc86ad106e3bec80e50cf87ea03fc03583790142371c0d08f290d5a05ec83c864d219e242c4948225043e03ac86ec1c300960382867c17b024200b44f2858903e21fac0258efaa0f33ca482bc6ad106e1e4277dc72f0c9a215c77d40ff86f23ca4090802d0896028426281a50506019c04288ef11e6) (ReplayFast.packedGroup 6 0x44157844d005a112c01f812111aa2374484892711fe24ec7f887570ae202a4322819b035e279c0bd81c50b1e04dc10f883505da10441d644cd9c7623620cec011024200fc226844b005a06740e9c06503a628620cec19d0efe0404266419d8022140427f89911ef206743bf4ed58f52055a5b1c2f707591dfe080899116c619b421580111ef21adc032844d007e04841578ff711e624ec4da875704f209fc76e877f0982214c76a856e8eff00b403f819b07620eac410883505da163c3a8877e9dbb1adc00880eb1f623e7c76ac7271ff92d8e0088065089a00fc0908b631f8e30067fb88fe96c70abc008499180221134032802d089600fc090899111aa10ac4848e02932316240bf8065005a112c01f8121055e3fdc46a893b12121d5c13c8039027a09fc0cd8c00889b0404149810116c61334008844d09822642226c011089a06945b1828900ca00a40428eb191de3a367258a189c9b1ac42368e43803641f271cc7eb0bd5382600a89328ca30194014803f033e03b43288c0e84ab00fc12a8c0e9beb215c80b4d2b82b20b162c88f630589264623480171cba262e34681c090bb06ac80346519f9e01fa226cb630202113414984cd80220abc034803f024200a41438279127624fc71688dd1c8e26cc3438fc7017a34ac390444d80222d8c080850109fe38247bc819d0525095647f8e671e11067635b8011055e01a4080803f024200a41438279127624fc71688dd1c8e233c4d98683089a3f1c2158df50cda130426685710ade03ac393807d0e3e067442e8857131625644c882550ca22872704c101052605fc00882af00d22d8c080803f024200a41438279127624fc48688dd1c8e1a0c7e38df50982382400b801f1c0a11ac09e869105da4202704c011007e01a41578b63050e09e449f8e471f8e10ac0148121127623743448687131a399c0bf81011dd638240ac815d03860c041a284049c13004472e8eeb0d7e1b047d08fe5057137d600882af00d20a1c13c8e4b134a00a410d86ed1a5703ac8614b6382022e4250cc065055e0a0c13c41018022040450c8b0b855e0a146fa4a1996c600b4080801116160abc50c4b61891616246954a19802201a450c801716c123de04088f70dd92d8e00882af16c538162c59090993b00d42344b638022040464e827f1bea2d8a6fcd0df0e4137d639584fd00d209e47258e2d134a26cc390867f0d8a1bb441483f49b9f16643064ceb824204dc7868158993b2d8c080872b002213f403482af050a09e460a8be91c5a0b344d982b9009e2ce25b1cb0b006a040400884fd007e0abc5b18003193a309c05e81af01d633ac13f80030e56004427e82791c5a26cc3908b390cfe007481d8e9299d7004427e803f16c6000c58582af193a309c05e80eb035e00d408a90b30905327600181010e56004427e803f024223fc47e8e471cce38b44dd87570e421c8c35a86b710aa11fc7bc859102fe3c1c746815d08563b725b1c01116160abc01a810100d22d86395801109fa00fc090880b01e206bc0088121007e13f4395880b01d6286400e8115014a09fc26082791276392c46e89a50d061bb250cc72b002213f401f8121167226d446e9009143209442414b3980223bc47c74b0b8202004401480ef0992086a46fc68311a9202e05e83791c8e1a1c4dd872084370abc84f41d3802a24fa080c01100d2004408081d3005a112c01f812111ba235449d89b512120044157802d09fa048413c875506ca0d7c01c813f1ef2163c75588de83bf00fc090806906f1074e080802d0896004427e803f02422c2c10d82990aa603c421581af101602a426b84e9022a0044240823903be074c3068599163b16247bd421b802203bc10d4b0b820200b4225801109fa00fc09080eb0aa701a42a9421b82020044032802d089613f401f81210aa504060808f61034a00a4008803f1ec203bc03284fd04363d84077806514e70a0c03e410180223d840778065005213f401f8121020227f42a9c2af06f302f446e88fe820300447b08119085604040cd80290aa60de2502c01908d90de61bc883512570bdc1da45539ec203bc13f8e39055e00c46de8fdc86f300440778065005213f401f82af017a23fc723890d13760a741ae8f79068a0ec4755886a86bb04842c58e42853b0bb41a283aa8203004401f80111ec200a407781e10201086e47788db055e02f20f0c06504fe01f41578fda820300447b080ef00ca00a473884fd055e02f447e88f100fe13046de80170062120c70e86930e1502861768f188023028400881a50342436407c806b06ba028400881a50342371a01cc02d024205fc6fc4011802201ac01c80a10436389486c8a051b92038c07081e1020213042b98571059a43b405480a500660a72080c21b002201ac7128a051b92038c01c837912521a8486c8553125604040504a058022086c86c85531c4a01ac53980e3054a28148464a738022086c86c80fb211a00e439590191ede1af424581850e8e2c6a502c0390e5640747b78f631e3e122c2c489b513063bd22a9c011043600e41bc80a11fea1cac1fa8285211a112c35086ed1ede26a4245897d11f5086e008806b0aa6086c6e4835c88eb11d47cc4101854a104c1428a0521c6096c12c825d053a0402502c2a5050a0adc87182c9058e01521aec03901424074025885f060a)))) (q (q (ReplayFast.packedGroup 6 0x1ac075803f00c600d4429808902423e7c7da88ff1b6602f27dac03f0242399c4c181590ba6070c3228647206d3e7e01f81cb05563ef40ac4ccf95be333a5fac19b03422fd27c3c1930c7e07d27bec005057d38de71b80b89ee70ac405f4f318b22164c7ab4f2397b22f342938bca9df70aac77d49d5855601a44ea89ea9df701a413c4edd8fce1ccc3a686470ce6294a56fcadf0e19384618987c89be337240704d2b892a040256fcadf1803125464e4adf806a2b7c6f3846895bf049401089a1006a05fc4298c00934300d44d08adf0d5611aa600c72b167d2d860bf8b3695bf1b444d04a65886608dc3238d6e93431d1c16982d9014d214e2c589a08ae7139426a860c8ae31afc28ec04b13dd0d363688adf0e950afe35f85ab1c62121a13ac2bf04b60aea131c0651c21043e0088101056204441a690251c623dbc241868d0d261b0413182750a3a3d84270810f0b1215cc62a873f0579147613a8263069a409435b8101034a147213ac263069a3dbc0888011020209d45b08f6084eb00a40d280ef04e9098e1a68e3109061b047b781010222004415882631722162415f8c5484c70d340088101022240947b782c51c62120c3468693024a1b0434a84810b520ac41318f6109160afc625426380520afc42f82b118c215c443b830104c515c642f86b705620afc3118c61136a049c4c6886b1d36426a1a6c0110202072c01f8111056215c40088101039600fc08882b110a63de41a68e471376188a429c011007e04840bf8d2a8ae3246c471834d80d2030a088c01102020ac427e8fb7022219fc35a86b7090611fc8128f790076164409081cb069a3f1c034829920063bea088cfb7005a004427e8101056204442b890251c623dbc42f84830b121a3434986c110a6299427085730e761cfc09382bd18d52996080885f1ef9214e080802d002203ac08781a504e915c60888fb7005a112c00884fd02020ac4090803f03960d347bc830510a63e7c6fe89511cce3c84336857103a61382429c10102220d347bc885f0022072c27e8a6509c2043442981b90826110c0938bc494cb03ac0088101039600fc0908fb70562019460080b8869b004408081cb007e04847db802d09fa0ac40bf82c50b1206747e38159021a3cc448b8e67082a216c485895107b600e41b0813c82233edc0088101056237c48128e311ede049442f8481090616242d486950d82044415f8a6518d63ac443b816d04c70d3417541119c62120c35e86c10d2a1a342408101204a217c0928f6f1f6e00b400884fd056203ac79181270fb23e1c08881131f6a0af4131880918f537c600880691f6e00b422584fd02020ac4090803f03963b7427082991f9e3de47e585911be211fc00b801d0d26029c7a180eb0d461d447b94fcf802200fc090802d02fe0b142c4900302b202a448b890b13cd3b760088101039600fc09080691f6e00b422584fd05623f1c7bc8965136623f476e80b89f970c140b0862512353f1e008803f024200b40bf82c502b2246c22580650c493ede00884fd17213ed613981f705e20b9a7d8cead121d3ebe85d8ee08adf1644445442f90aa1c72080c101002240947188f6f09061a547bb8b1d085e00b42c4856f0d423e74484896313e2117426084cb18ce043486185710c8a19c441388570fb2227a633c18518cd3e767258f8f80d20abc142827898cf068409c8141023e0bb418882e68adf04047b7842f0b122c747bb8e3109061af436086950d261a3424085a9204a3d8c35b80111f1e0abc270810f0ae215cc39f873b10ae15bc0eb8c6705723ac65d180b318a9319e15782b914c915be32281850cee0c1c30c85ae821f138400882af0b123d8c075810d021e06840c28eb10e761c1c2b782b9106e22e43eb8c669f1f0404217802d163a3ddc81286b700223dec07580ed1e62215c7bec1a50022019415782831f5e28627bdc1a51e33019414190ab14313ac63ec864b083617541128931131110be58e8f77020238c424186bd0d1a004478d802900ca069470f82891d6201f40428f3d01d613042b885730ce21d142178f189d632c740808e3109061a347588f1a963b04047b78011163a3ddc0088b0b00223ddc0808e3109061a347b0802900ca03bc0d28eb121ae01fa758cf771d6200427bbc1011c6242a42414f4785321732798c73b1fcd3c8e349868d10d61cec15787070e12130485b84e09e33430c08081d70022019481286b7055e0a1c82388571e1b19c412044ff80ca0abc226c28704f1040600880690202113427f802d08960044280c03f024214021bbc6a111b209fc2c4817f0d4200b40908909134a0ddc01c4efb805a112c01f89918242235446cc589005a24244b1803908ba066c3bfc4c101511406157828520ed06760d08f091e1a00e2080c10100d20042080c011033a0abc22684ff0d4200b42258101007e048446a88dd0c4a0054484896311fe24ec48d8ff10eae14047bc86b712661d3c3a882f705ca0c04790842b035e19b412145018d4200b4008858913ce117416284c11e1215cc2b880a91ce60b4c3388f230e8913fe0ce844d0202004427f806909c20044157802d089600fc09088d511ba242449388ff12763fc42b985710e761914280866d034205ec0e2841b043d1406016812102fe162401c813d06c21d5227fc01100d2067414c810109c2) (q (ReplayFast.packedGroup 6 0xbf62e88ed308ad0b0e0348e4904f90b0615884fd1741086634f8f8a84070a143754187a0da08a2056c0050da605dc056805f0962061c244821909fa15c4101872f1e7e215c133874b1b3218cc43685f90ce5080e0bb86d300be13f402589ef0d821a4c3468571030e22e446288af117a080c6888d991696366c39587170e1231c4066818517ae08cc7de8b8f19960dcc19a89c0840722f446288b900be1b4c389871b10be365c6878b4918de0acc0668bd51f7a080c6628233066a2e5c1f98b8d04e60dcc17e83ae843319145998325117222bc45e8d6d1ad21c5439582c11ce203ac4f786930e0e1c2426084e704fe14f44b88e4b01ce3f72056c18702ee1b4c1a684b104d209b402289ef1eae1a3434980ad101222e446288af117a108c54d8b331ad633ec6b6832b042a0b0c10c86151ab9108e27e84310c2e183c6878d9915622d2410a885f03b6038482a807109d90d361a684230d62126c0c381770da613f42b884251e7e22e446288af117a1784307c5250e262aca2f0c04b13de1a543c886c10ae2343c6cb8d990e36217c8228c6f05660dc41398247183110c6383872b156214646a7442584ce1fdc3a5872f10ae2ac46cc85191cda353a211c34d030e19140bb86d30fa6122427e8571100e200419c88b9117a108c2c585d088471d4435b897f130a2dd43d587131922365c51487730d150d3654d834d030e05dc3698325117222f46b58d690a621cac6a084e71aba03bc3ba857119160ce4403434d9666061c0bb86d3064a22e446288af117a1f9c6b58cfb1ada35a442f880d06560854161872b0846256c49a8d5d0c2a20aa192c72f1ad21d2c13382cd1012315c157857084332034619885f1056108c48989ec830f08640028177030e2ccc2e18d5c8433061c0bb852104322d242e18d7c843313f42b88177030e145436983250962191c456834d1186148c10c82d9000a192427e87470e36217c02580f903b627bc014823d0c86109459285c31a89109634a84d309c63f7414181ab1fd624121a6cb4b0b863602192c1870a42148c0bb86470c92011402f8f57156213f445688c308c6217c5594219946e170c5524187968e05dc36987d3000a359c10c8d910a4a145c5578d4d00be12c422f832513de3d5c0c384fd0e561c4c38b86930e1a364c63688b1114e0b2c06687091f6a2f4c11e827f1f7a066c0418fd70f5d0c961608b4684332d1c0bb8219058305fc71842198432126c0028d6702ee1b4c4f78f570d1a1a54360851f09fa2d1c0bb86d3118622b445b8d9310be1c6c63682cd0e8e1c347da81db17a63ef46618b97129508660028d67168e05dc36984b1008a017c7ab8aaf09fa0d3446188ad1a1a364c10a885f08c505de36985e10bc605dc6bd8de7000a359c10c84fd009615c4160874b10ae0b641668d93155e038c093853300d50b062c787f48433359c51387d31b2208642b886b70e261cbc3fa86a30ea2266c7c8421989fa359a0bbc431000a178c2f086d30fa612246f384a514ce05dc160864d14fe3f6c3fa87ff0a421d4427e804b13de1a34360821905b209cc08e874700660a5c480824a8433343c10c8b4885830b041928c2b1f9e099c27e874b1ad10b061608f5f0d6e1f4c182846303b638a4075823d00561314033819b00fe23bc4798b7512fa184c34086a30f56215c3fa42c1994232d45818cb909f6148c29085150656183c53b8cc5195e0b643a387050e961c0c5fb865319920b044cb837112261092615c325100613f46ae8b3319f6225c09a8d6b0f0a322a192cc2b0fe905de5338de7086200142f185e10da61f4c244833502ee0c943fa490185da25ba192c6a30ea20c0435b87b113ae173c30983251fb614544804fdb9666086467d4325864a30ae27e8c2a864b012c86c8e2913de1b04190417786021f4c3268fcf10ae1ebc4eb88f51fb6148c27e851500960c946cc817715650c96192823d20aa066c015806700fd3f6e6b48d6d0e960c9416c824094cf379c21880050bc21b4c3f587ef0ae23f3c7ed874b05b20abc1668a669fb7163c6be4fcf8a42227467d4431800a178436984a508621fbc7e785709857163c6ae4431886219347e786c710ae1cbc5a48d99024e30ac1f58cc49f9f1b1c27e872f1ad110c619d87f5116222ec4618fcf09fa35a46b6853910be2a6c218811b08653f3e02589ef0d1a1a4c3608fcf1aba35a46b68d6b0e56217c3ba87090862322c12382729f9f148c2908ab11afa365c6cc82d50eea217c1398c91085a091c41487089f97075449c4fbd8602070c0a3888a94ff29fc2918217166529fe3268a9b146e148410c8ab1118629fa7dbc6211095299e62b852314cd1ace3a886b29f6b04740798a37155e086453f4c2b8602076c615814717a930ce39587471ad11ace42f87aa861b01ac66742bf8b563d5a084cccf00d604242c88f31110a164401a82ab13de1a346d9827508d60014577410982160424667808b00d62b7c01a88531f3e0c3415f846f0d361a3434886b113de3c5c2d587510fae1df44e18e4b1852268a15fc2bf0d661aac0fb42bf88d6001424c82bf055607dc18a824b057a0be417a82dd0fae2e5c19f8c32861b3e7c0858109006a214c56f846908de122434d86b10d661aac1868005057e2fc43a887d70efa175c47389ca9f3f00d42348ccf00d60abc244810d199e) (ReplayFast.packedGroup 6 0x3ac02f84b1018a05b415282cb022e3e7c04d84c109ce089432285d9130a3a0427e853c844b00fc090817f044a08ac0ac891b11c601a405c422b8386072c81b42258c8e1d343998b4c82db05fc27e82af15dd03160bb808f00be02b43698477096205940bf8479000a122407c810300520314321897f13023a8c725890b078203a40ed822d045608f43dd83c70c8e05b41ae82ed05de08921e3caf316220f1c5a743c189121b4c0bb80ad000a11e4047816500be12c406286431302242c4bf80f90052040c090817f019a12f43238615027204dc2c585e114022b6c568823107820cd4582815100ce23522f0c05f0c5e08dc11986730bc22b1c30c836d15a9185606680f900be05fc0cd81a50c2a18bc11b86730bc218642c58801161e2d0c3dd88811689185687a833b0c29178636984b10d6218bc3398847208912f64c0890b12fe00a43e984bd033606940f3843b115e22e432986b10fce1fdc17b85e08ca705fc2c5835d05da2c3c56c8b45075e0f241a244bd9302242c014812102fe12f409c858b0fed190e0bf87d30dee05b42ec44bd805204840bf87d312fe26044858139026e162c17686b10bc21f9a1e0c177015a0014047817f02ca18540cd80290da612c409087d30912191c79f87630bb22b6c58887bf0d6225fc4c08b051c96242c1e0813705da12f230ad0f50c2a191c79f8adb15a21efc3dd81a5160a2d3c1e8842a8c2b079c4618ad115961484569422581d2070c11e815b0f6e1efc3f88e3f04a60b94706801b04e63efc14a824a82db03ac07c82250c8e05fc3e987e702da03a40ed860f847a180e182891f13b6190a0b6c1030fee1f9c358864501f200a407581210fa60a9406681e7026e0bb42f088ef0c0612f40338941137a05b2301c2a500ce1ac4014807f02da13244d988371c5a378482245e19c962dd425e83050c8512f615282b500ce09cc13c803704fe092a112c6470c8a00a40bf87d31212243c4758afb1d4623d44c486f70fce08f407481e7044908f60e181db060a056a112c2a500ce05b63f3807f0a2a14b435b8720818b059407c8029015a05dc369805f096203ac0478479000a12240318019018a05b43228647044a1ac40f3823d121e23d403f84c108dd079e0cd81a503cd08f635880f9005204840bf90bf034a3ca42378b5b1072429c41b4225824205fc3e9858b0dee2604485835d02720bbc0cd81e7887608f20b6c0190042018c0148165011e04840bb817f015a1f4c24485d91302242c0b6858b06ba04e4177819b03ce20045cb843b1e2e08f42be8fe083cf00843df846682db05dc369805f09621ac423786d302ee017c25886b1011e05fc24487d30bb2261447a802901d613040408287050643420b2c08f024205dc0bf86d3015a11e400287d309121924745897f130a26044c48ea31d0223d448589311e120594075805f096205b4014819f023a434c10e82cb0d62070c84780e908de018c2608b5e82db1b4c02f84b101d6192423c848900d6333c26084e70e5615120b2c08f02ee1f4c2448e8b12fe3a8c7848649024205fc36980ad08f200142f78f6900d6070c31d80e302b200040b28035199e139427386750b522cf406c8b4d0b1615fc16685ad1db905964c0890b130a173c24484b10b12115c01c805d09822662047c177015a11e400287d30912023c32481850bb226142e78225097a17bc0b28f6903ce19240b6867b0bc117be0c28649033e03cc51c8a2d0c5e41b20b6c6491ed201ac0f381e501c619ec20b82cd16220cec2f74165830a1924301816d1476280c30780f311f605920b6c8c3117a22b44af8b11169e05b40f283c31609183e3248a3b169a2cdc07985190c5e19d42748b288c0719242d4862f0cea22bc30b8603164214c451946038a4a1c4c51e45e1969a16a651c8525166912f61128177011e061400280f109fa28ca112c177011e06143248005015a1b4c02f84b11efa16a411281190236099c4038cad0cea13f459a4225824a05dc369805f1efa12c4075808f030a12243e986490bb22624498897f16ea2d740b1819f044a08741e083c90f5d0bf621d823e81230a1c30a408f815a16ac0bb86d3015a11e400287d309121784301860f09621624016826d00ba017c23b85a90b4a3cfc09280230d1612f404782fd0ca612dc27680908ca7194c28a852f15310bf617e8d5f0a322a9a047c7d30c8a22e445e82fd09821314261808f084112f6345802d0b121f4c25e864505fa174426084c5098625fc05482991c9609fc6e644bd824a3ca411d816d039e3a7c17587871cde12f440e860c8d170494794802d0b121f4c2fc85fb0cd21a2c121823b087605b41a982ea8d17187c0d884c505fa194e54785231a7d183e301860f0bc21e0c17b8125015a11e4329830102de0bac0e7868b193e20741a9468b88ee02b2329c0050fa6190c4eb893d133e188c6f084fd21b1190e42f87ae8c2b13247d4460f8c0617840bb80ad0c1e3cfc79486b10f2220ec45c88bb105a3a7c0b3816d047a0ba477183528c1f0cd47948e9e8c0717840bb86d3015a11e4002858b100e2e5c133825d024a05bc0ea82ab057a13f462a45e1815a11e4227c1d7089d12f601184bd0d3113d648886690479113e18889ce88631ac4564442583ae36fa211c5fd0c0616b21a6c4f50bee113a195c2c701c50c962f985fd09d5))) (q (ReplayFast.packedGroup 6 0x185625e860f90be3c12301c01b1e4917861088119078e19ac337864501e2072415880c111b6249c111817b1ede0494718859f198e05c21d4c8e3125908461e382110cd504661e3866b0232084627b84fd0021046633784130cd60844410886b0d3e04641d485e10986163c016845d12fa17d64d48ddc8bc30f1c64e43a98cde104c108886b078e196c3358665075213ac2c78609096600440e481eb179d0ea626081190cde104c108886b0d3e20841e3866b0c8a13541d4801101e20efe39586e910f615021d4c65b0cd6143c34f866b0e561ba425e89a50d6e217c57d871c823319bc209821110d622ac1e3865b0cd619942f084c901e6104c20880290bea180c08c83bf019e03445ac83a9050e3ea41de8b98877f13245218a97072e0ea41df828714a1046607981c9023229347ae818d1485180e079801102322a322fac0f309e2182425980730022046452245e1833e19ba2d4cddd10f614421eac27f13a9084633783c70cd619141ea8207097a1adc3a8885f0afa1a7c3958e99136a26ec4d9897d131a2434766813b12ce14b4760868d0d2a169410887ad06020c14092908d1e2e163c3be42118d3e1da43b38211098600b422e4211a11a414c71382110a8116963958ddd20a61ba22bec4bd0ea214f665f8f608a3f1c1c387872704fe0ab4835420781e612f43a8885f040e14544da89bb1366263409d88cf1c5a14b4760868d0d26147c3938541098213146de870f004a37bc13f8fde8a3f0ab428f452d8d6e16444e2859e8a3f1a34349870900ce3f2228ac6230979081e39584c9040e150225ec59d0ae10f56337866b0c8a03c415880c111b625c41ea84bd0e5613242a044bd82320ac40e480f1021e331c13a8a4a87ab19ac33782b101823b2c4de88db12e203c432283d50e56144439185411e3e215482987ef0b3a12f21eac65b0cd6043c05b83d48a231cac237c4c30a810f56335866f0562030476589bd11fe399c209865b021e0a64287842109721c9c45e88b30e1e1c8c34686910786217c3e38f210b410f1e335866f0c8a12241ea80f109fa0ac406088db12e2150c29e8de70e4e1cac26084c5078e104c4358906878f0f5433584fd000a178c23788b511560f1a237c66b07aa13f400285e30bba11bc42f86bf0a2237fc25ec68d0d221f1a1eac5dd07aa15c223bce710e0d11be6bb8d651a0a1d9c6bc43d58ea21adc6f3844b0d46301c1e043c799f234043b38d0287831224308423d805a116a06dc68d01b508ae17b81779e521e320b2c59f1eb1048e16880fb0992108205ac0b5169a145459b40b58a5a3a12056c08f015a059430a858b10a61ac401a8cc1115220dc2648a311642149459440ad8c8a122426080ad0b1200b422b8ed30ba502b604780b5015a162c59d8b410fae16aa056c0b508c2117c30b808f02ee11e431784770b4a08ac26a81231c3220b405641238d2e048c65d422b845608ee41b8cc0845713c425a8c9e82ef023c5998a370a4a05da05ac45f011e02d45998a37167614942c58177969222a466040b58242118422f86170c8a023c24484790c5e19d423b80b50b1628d45988b410ba614944bf8981167e3a8c48588c7116622a41158b4516861da409e800100523a5c7fc9054816b185c31780b5084616b42be857f1c3220ec454883709e20a140118093145e2b942928aec816b168c3a98e19106e20b405684f1096a1a62056c4d50ae601b41a5408f815a03140bb808f02fe00143e98489016a130424d816d8b1200b47c98456816b05fc05a81658b12185205ac05d02fe214c30a40ad818a0594047817702fe001405686d309620f0405a816d04761ac43f3846f006a08f44b482430c7606342d685f5037e379211ec0250fce048421d88bb086606941828f2916b624247518551047a419a11dc16d02ee001404780c502fe162c30a416d82ee02b4002808f02ca031436984b1078202d40bf84790912118422f83c702da162c51a8523166105b60bf87d30fce05b411d89690c1e118a11dc7e70fa610ec2198603047a4154070823b00de24440df416d8fce04840bf803f02da104421d843303960aac18281591cce254419f83d482db1f9c2118969048618ec0c689110b5a0b840fa857f1e2205b21e3c17f0fa617642d48b3d12fe2d342c58ea3118622b43f38969045608f205ac47702fe1b4c3238b35147216a428c8b4d164e117c28f8a390a322c9c3db87bb0d321bd43a682d7059a2bcc1e380b508c50f060bb808f0da612c40628165024205fc05680050fa61224322862f0bb225fc4c08ea312160f0401484bd0bc2398433985f50c3216b43db86150b161ac45ad81a52089185651a8b310a322c8a2f0c12102fe22f446282390386056401f823d0fce162c51a8b3f0a4a2cc225ec62f024205fc0cd861b027204dc339858b05da22e435887e7100a16b21e0c177011e05fc24487d30c8a17644bf8ea3015a18bc36984b1018a05940908479006a0f04186803f02b2070c25e82390c3619cc457822a897b231419d876308610f063698177096200d4047817f09121f4c32285d912fe392c75180ad0c5e03140b2812108f2001473088af118a08ac82a806b0386061c071815901460a940048fc88457392c7518121007e05740ac83010386072c2048225867a3d4a062c165011e05dc0bf86d3015a11e400287d30912) (q (ReplayFast.packedGroup 6 0x421cec39d07160ba23b9cbb717762efc3b98bb8901b206c439480585da0bbc82e47f183420dfa3dbc469038200c470647ab893a1e0e28380108ee736e4762476f8d5a183479786d70e0d1d9e24480108ec3019c38dc0290242259238bc61709e11c560ed8e8e8e271ab470c468b9c1a3b42020c0f900810a4e25382928cdf129c494466b815608cc05346658ea23cd232dc6a30eed194e016844b00d218921d4c02d08961d3c34886970242272479487d50d46163c3bb8821104a01a414c88d50e1e258c7c44197832e07d210ec3a9038a05ec076821c8c8713246de462d80ca03bc264873311ed0056225802d002911be399846e891b0c04246421d833e087230ac2c9088d17862618eec8b2f1fac316451184fe01a414c82ab067e278a25fc34710b9124e03488d488cb1d4c34c43738b3a1d721b6c4c302310956244822195fe379a07ac02d0b1e03d20f1c69f0d42153a08cc4c109923272005c2210016046432d866b0cde379c08081e304aa0db42878ec10d1a42c412a82211bce0464080866b0cb60db4287835486db19bc332865b023208840f181a11bce0404304850b096606ec1b6898b02c90db60bd836c84ab19bc332865b023208840f181a11bce04042cf817b04aa182428581bb06db07b40e28ac284ab167c335800b0442078c1778de70cde095423490990069095608c82211bce0404335865b0a1e16740f1866f0cca002c2cf817b0d6e11f40d082ef053a130484c90b11ec200d4035869b1052008c7c28129037627fa0f1c66b0cb604641108de7020219bc0f186930d1e1a5c25c81650a1e04840bd8ec11e3a0704012801b006a37bc1a282e909820bb409b8067121e23d45af41e38cca19ac32d8119001608846f381010cde0db41b981e30d1a11ec12a850f03820d541d1c68d1da205ec09084c10d1a00a4033846d16be006c4798583121a18341a3904a84ab04641108de70202078c346851083c719ac32d81190442379c08081e31d8227bc2878017096611a20f1c66f0cca19ac32d8119044205940bd837306da379c08084f70b22078c28584b304aa32720f1c5991bce040423e850f0c1a0d5c0f183471dae0ba420086991d7a06641d18e7109920a1c57144019dae1a64232802286e70db4332866b0cb6046400582211bce0404337869502ca04840bd876106e61304259850f1dae18347608ebd0bbe03cc0cf806709e200a48398b5f10d623cc486876f026e1dd45ab43738d22379c0e0436d82321d7c807429d8ea216742cb41f383e60582110c00b0d460464335866f0b1e00b411084c30e5603d44b1896d12fa23ac4d4836d0dda10b413f837302420a721b9ce3102960afa14ec17b13ca04f40cd829c844300b4005858f0d46112c08c866b0cde051407884fd044224244b1845d055e0db4435849303bf077c0b2436d85de068409f89e5023e24520f9c4fd01e2236c0f9422191b6051427e80f103e70abc05f814b038a1fbc0f94145828a05844844145805a163c3518145085a21ac0b088ef12c612fc22e829909260594090817b13ce0a7409e4161897a052e351844b1be5051617781a1219503d635084c308b9002e00587f5023219ac33280f50d62379c0e08101096613c411d40f58cd619bc00587f5134e1fd410881a305123a52005c7f5023219ac28a800b02ca167c06d8821107620dc6ee89a51f3a0d52005c5150fea0464335866f0cca058401f84bd0442040427b850b134e0004005844b0d42130c39584eb0bc2185407a8b29029605143158bcd08020fa446540f58d6e231c459817b165e2cac586822b0f2e0dcc1b680f48c2b178439584c30c8a2cb42d48d55042a231c67a45e18e56130c3228821115222fc2d48b29042a33ca110c51502c200ec3fa8489000a17741108487106e036a28acde70a9d05864d887f5023219ac337864504421224080816108f617a20b0c10109ee048426186a10e561fd4016817b1e5214540b082ed05ee068409b890f1d5a169614286ec82c31adc350844b0f1a20846ee85a9134a2bec7518f0502c21e942b645158b3a26aa110c66b0fea145406d88211bba08844d445158cd6130c39586450a2a15f61e3853a8a2b046433584f709fa2c7402585dd13dd0f1e4ba822192fa2bfa0b0c0f1009627bc2c881610402057208cc11904421ac46f2811904420f1c3374511896607021e3c6b11bce153c0e081a10052130407f422182321fd4335866f044213dc27e8011009612f42ee885f13de036c41d88a9106e22ac45f84130e563462110c66b078e130c11084890cde1914395851102321fd432d866b0cde1d4c25e859d0d7e3de43e381c90a1e331c45984b31799144626186a1005a145422e885f1e0a26d44dd89b31cce04ec4b385111bba03c441090ad02ca3b040e3817b060a16440ad451592c6251457d89730a2203c430a43c7823226c2110c1190fea08844d343818ea63862110c66b0c8a130c57f894512e61cac29d4211907608aa103c3870e11046608c82110bc2145208cc2070c8a19bc33583c7023208442f089bb125e26d44c684bd0afa1d440d082ef0a5a36d47b080f3070208840e18938840f1914337866b078e08442f0869f097a1d4435b885f1d3226d44d98e67131a259c2968ec10d1a16944108207123a0034225908d060a3c9a2bec86b040e15f231dc0f31c41) (ReplayFast.packedGroup 6 0x77c4dd89b30276064c2a18e8701e20abc32e82010d6e0854436880f102e1c4c1bfc751209908563978d75138e3182100cde71eae3df401d806903d7048400a41df831a13f4005872f032606f615787228327178c2ee89370015063624e81eb032220bc2aa87ab0cc613bc3368101032606340de821503be080414c842101521c2c3c781ad0db2373a10ac1bd089606340c981eb032220bc3d5866d0d1a1ab41068215053202a4034819b005a163c0b2812113ca0876312890e842b1eac346820d0d22064c0f5810109ee19b432290a3043a303a106c03b007e167c24242018202077c14c870b0d26121400b81e1803a029a0efc44b01da00ac0ef870b033e07820efc4f70d260abc0ef41bd831a07ac4178ec2831b07ac0c8818d105e15543d5866d00161ca410080ed193a083467781bd19e508360f5882f00161ca433687ab040203b464e8555042a08341bf8451167d0dfe0f5882f0aaa2ca2106c1eb0aaa002c394866d0402085458d420180161ca40f58191105e1554331866d15162a4c5548451218211a441180351bde2af4524884b0c1601ca0c9c1eb0322063441785550cda002c20d81930e52209c68b8cef19e6213442381bd88a234220c9c66d0f56002c20d81eb0322063441785550cc613bc1578193037a0c4c1008773038a418a100c41b099a07b42d087cb0fd6209471d8fd907f20d444248c4483f71e6c7a941bd832619b4005841b03d606440c6882f10ae33dc6788ec51a15064e33687ab032603b4386844b03d620bc2aa866309de002c0de86b710da1814303860b101e1dbc21086a30ea23dc20dec1bd0f5619b4005841b03d606440c6882f0aaa07ec0e2877283f706f40f585a11b8506f63d5866d055e002c20d81eb032206344178403186e30e47628c3c832719b4005841b03d606440c6882f0aaa2a0c53d8a790e523b1453e41918ad2155c080418d801607ac2aa882f031a198c0c886950d2e1a441bf8e6e83231eac33681eb03220f8c1f484ef05d63f640c981ec831b1eac157800b0e5207ac0c883e907e20fb42aa87ab09de19b45358c7910ae2bd41068b6d031a07b42d087cb0fd61e3442683a0832307ac41785550f5619b40058191054a0fbc1f381bd03f61a7c4118729040201a47a886c504fe02a41d0839b1b56325442b88048403208c4268bdd157a08045a941fb83220b243d581fb05710dfe34887070e162044424839e83f706f40c882c903d60f9c1f7882f0aaa19b4005825f04ba0944224838703f61a44383839f0e1507ee0058191059219b412e844904a2097c0de81eb07ce0fbc41785550f560dfc3e488570faa2b045f080ed03f60a645ca83a108410e1e3d5866d00161a5c1bf87c910ae1f542078be086ff002c2ef88031cc906f60c882c903d620bc2aa87ab0cda002c0de86ad057209742248835019612441cc86970f2106f60f5819105920f9c1f781bc863f0cdc22441bd80161ca40f585550f5619b415c825102ca07145ef88570ea642120c8c1eb0aaa1eac336800b055e06443948a6b1752080457a41918f560abc0de81eb0aaa19b4005819106fe0fac1c388570fd60c7c0e28ba911062eaa1c3cbaf038a0c421bfc6ad0f5601a415781eb105e155433184ef06fe09e413f84210e1620cc34b86d91dae0baa1bfc7ab0cda24fc7238387038a0dfa1c3c7ab00d20abc0f5849d06fe040401f84f701850dfe2cf888a83471ad40b2419183d620bc2aa87ab0cc619b4005833d1ea6392c4a38191070e032a0c8c6ad0322124421086971d520cdc3fd878a83230cf420888210ace068c1bf8283015206440dd41a38336068c0544567882209fc3f8440f838a05920dec7ab055e07ac41785550f56198c336800b0ace07140de8615081e03b43c684210e1a0a642c7882518d11e36411872918ed1856305884907420e7c05480ed033e29020dec00b03d6155441781bd10461ca45358c770f1a21341cf41bd8f5619b4005866303d615542b381c5105e06f4210840f01da080414c882515ed103e0f58555001629ac537888d10fa29b453885df07d6222a0dec1eb105e1eac331866d0016103c1cf8615037a03b40d18a40905f156c2a48100881f1eac336800b0cc607ac2aa8567038a1e345278a61081e21241d08a4100f602a2207c80f102a29c42078857063d1e363d5866d0cc603b405481bb0741159e52580ed17521ca427085670c2a02a41d08849101e205436b8811175e103c41783128c2b0a644248ea9101e2054199840e8acf2eb42108825053115562b38555020107ae3d584ef0cda002c15881c90c2a229c439860b101e07ac3c6887b175a208c4558a4b01da1c342c78ba2915715a42ab810e8f1b07ac0e48417056209d45cd4615801613bc3c68615114e21cc40780db02c9229e3d584ef0cda002c45381eb031a216c20b88ab0f5613bc336800b114e07ac0c6885b056221ec6358b7102662be230ac00b10b619b420b87ab056213bc3f587fb024e229c0f5818d1156111c30a82d515f22dc41068a7091572c4c685813316f51e363d5866d03920ac4277800b0372229c09388730ea6203c3f584171c321e3435686a90e5222ac5df8b9b059a1d12455c337088e18540bd82d715e9229e0e4885b082e0ac45e28baf10f71854164825d057921760bd8b28908f129c860482b85123be240ec55b0a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc1cc8542879f15045c2839981d602a40d08298863f002c0c6872f06e6215c106810b01b600141bf86310cf2185c0f884f700de3aac4d986190a9e112c35b845308a214ac4cd8aad0e9e03ec38987f90e9507c669d8d8d1d8a355a06dc00b06e6215c106810b00de01ac0c6872f002217742f183990d5a0f3c1bf804b094627bc34a80db03e2186441a8679083618d47b4856501f60c7c68c43cf8732042c00885e300160dcc106806f031a1cbc32283a9104220d402590d901f2215c035905501c6070c0ed82a5060a10546fe88a312aa27ea1d4cf290e250e661b9806f021606340058399024e0dfc6e34399801606343a1810b0022178c2ee837310ae1adc106806f0e5e28ac6d48d990f32012c28a89ef0d42036c37188210be90dfe319886d0bf219e2106c10b031a002c10685910bba004427b84bd0d6e215c82c89d7133e3aaa106c06f00160634397864506e60dfc386869f104608344fb8ead1e02379c08c437f86e6002c037818d0e5e19141bf858f0d461d443ea88570732208441288230532052c4e189f10efa22941768411082e0e7e1a283ac87331d443ea820d0dca1dda1bfc00b031a1cbc0858373073e1a8c22587510faa215c037806b0cba03e41bf84f7000a3b041cc868d0d26163c016861108ba14ac2608abf10da203c07a8706873f052c4b1439980963b0435e8565123a076a1bfc06f021603e4035800b031a1cbc00890d90bc60dfc0c982cd070f012c071437f90ae0e1c6d4812703b50dce08584bc8437163c6b041938da21d2a037c18d043601bc0c984c109923b0a0c9c06f0216086c008863103260a94005818d097a012c1cc86b108da0dfc00c8031006e0dcc7608f330d820ea41cf80de8753042c08182730ff617a21b9c21b00de0e648608617031a042c008850b09e216442cc847b06e50e66005810b097a1adc10d8011073216442cc847b1bea0dca1ccc10b097a002c10d80110c62064c0c6837f07320e7e15681da8733086c037810b1d821a3435e8695097a002c025818d0e5e11b42f4801b0032200c2b2833506723c5c7858c80870f36545a8814917b50dfe42b8679033e17e430d861710da2e12037c18d0216086c0088daf098a18c4005872f097a142c42b806f0bbe16641bf8d571aa621b43ea85f90c16203c3b78d55104e08aa1bfc10b04360044037847b0b321644005818d098a1d0c1b9c00b021612f442b86b70096086c008863109ee064c152818d0e5e19141568eab136a26ec4c6813b20b2150435680eb01e6199c0ed80df1cf63012037c10b04360044285804b097a06346d784c50c6213dc0c9800b0e5e1914760868d0d261af475589bb13662bec09d896713e21504079866706e61d0c3a582d3055a1c3c0ed88210aca083403788331dc90dce42b84c50e5e355c436880f16ce15ec248421b83260a94085800b031a1cbc32284890bba178c03382ad000a14cc25e804b1bce121c01584c50a8a25c44ba8973029625f447880db1bd202041418834841b215c3ea889e8327019c0c9827905060a1c13f827d0216002c0c6872f097a1adc42b871f136a26ec4d98afb12fa263409d89f1041a18c4002821b1ce2434442b86b7067a1cbc32287510faa41643d6889f114a164418083b91042104476083b10d261af430d87090e9619e415981db0809086e00284f7021612f435b800b031a1cbc322844b098a15040798667079e0dfc085804b0d5a20d438786930d2e12142ef8e18841b042c025818d002212242ee85e31bce184c24386a30d2a077e41a87128327042c005818d0e5e25044de81df09ee004425e81930d6e1c7a0efc10b0016063475584bc8217042c1068e7103be435c085820d0e1a063407782af09fa002c39786450a8225c457d88db1d56098c01d8e2a841b01a4157818d09fa083407784c9050e086c00089e0841b077c0c68b0b00d20abc085800b0e5e153c0f188230d8a09fc10680eb01e206bc054811509821354374812d134a2bec59c420d801606340ef81e30216153c41184fd0c8a04641df412d8c62143a085c18d0216130c00587430d42077c3978645055e01a4585812d041a0d6413a8f770c62143c2fb84b30cf206bc2158cf306e603ac054827f1d210dce27e872f0b5222043884359898613f46288e3518b5083608581df031a2c2c15786a1089613f4005872f007600fc10682bf0d2a1ad4770900d1366428c09287511c5a323a096c6a100560a1c316410b831a077c27e800b0e5e191408786310a1e17dc33c82af00d2042c07784c50a8225c457d88db0df63aac05e803f20d1042e157806906e609e413f8f530016077c0c6810f0c62143c2fb8679097612cc25c8607089613f4397866b004a0d640d78f430152163c075810b0e162e2459f868d025a08342a9410b86e63d4c19e800b031a077c08786310a1e181c2fb84b909660abc034827904fe12ec33c866b06b206bc05482370762042c7a1858f004a112c1c3874b0dfe2da457886c91e661a64096820d02ca167431283a886b309fc157839906b20d9c1c3839f0d5a39bc36486bf0d8e215c4368c46873f163c4248c6886e70abc005818d09fa1cbc4a089bd0df61c8c3908eab10aa1ad41b943998e16108442486ac870f0b343a5825f0571080635f875c83bf379c22580050946178c2ee8489031a13f4005872f0c8a) (ReplayFast.packedGroup 6 0x11420a8c1091bce001404484fd0b1605440788a98831313f401a8de7000a1cac2608adf1342008c5b08e3082a304246f3858b006a00143958d6108a209841338e5f035e0bbc17f8c88821312242258497089612246ee810909fa00b447d896312da251447589810296046e2448f7d0ae212f42c8835d0ed21bda084c72b16ce042422882cd05ae2b9c6ee88291042130c225800501121224395811b11f6258c4a28e4b12e614fc1c3869f0e561bb413f80f1035e255c1d8411b803a01ac06d8ef10d6e39444d94109800a1cac10d40e780161fd46b7884f042e2cda046c821001635bc04680c50c9a225c2158cfe818b002c3fa81cc811b2084005837106ce209c67f8ce70fea0f94464408b8d3e20a41014089811a13f41c980eb09121cac0028069055e316c16582b9049a083c044853f12e22bec46d8ef1017e02f40a88f7c8113023427e800507261cac1578c5b05960ae4126820f009e09444f78591018a35cc193805f0236045c13a84c10986131c56f8de7006a008c532808b011233fc60a8b8705020a1420e895d11da069c0c4810917a205fc0eb40cd83963dca046c18b098203ac244872b01ce03e404689b5137625f409d85450c920882046c08d055a039c07c818b07261cac78f8f7d0f1212f40e384850c922f640668c72811b062c073809d01f2026c1c9872b011a0a140d08b64811b062c07381f312e22bec4ba897d04aa012c00280f90c9225cc4b3898307261224395808d1dd6060c74583c70f1212145a643c78fae1f641e390be811b012c002818b013a026c04684c107261cac0f28f7d01d21adc152907f0e3e10b442a824711960ec406283f30f52083a123c82120f620ea0f9c0e701f2062c260839301d6122439585450c8a19243268de708961a8447d896312fa07cc4d487f51bba1bb44108285039b10b446940e78316130402f80eb09121cac12380e7050e04740ed84530a7e151427b804b08be0734074445f80be04741a68de70c8e10cc0ed845f08c201c427a84f088a7019c143897311e2384a1c9c2d908a10c3627b830c870326b44678e12861b012c07440e783160d3422f84c101d61cac14390a5055a039c7498e4b128219fc34f89a5137a43343778f1f0fce20841c0424783160d3426080eb09121cac0818de70c9215144b988f1050e067c041418b8e56091c264818b05a20b6422942478e5603ec07c8451048e0c34261885d1e290c36025830c848f01ac12384c3065300d456f804b0045091e07d845101f21cac02582470f120afc06d81c70c922f346a881430bf619d2123c72b01f6114451180f90912121c15280cd1e3e2f344da81c712fa23ec846418b81d61324143818b039b0a940148fdc83171324228872b00be04741438c11000a350c27d8c510946076c5e682a705420a7c215824719e6321c194841d12b224940e6818b031233941c98b8289471cac243c2ad18a111ce0bf8b2888a70a1c608420f8e56083c16882d917f2114c14380fa88a713f40028cb6841f017c3958451000a32dc27e8453023a11cc315809b064a2ddc2428ccd041e2c1a242c993001511ce035804b1bce00d43248023199a2b7c30b809b07c619f45bb86330c5e18d43c48cd5198a2ed43ce81fd19a6231465244538e56040c07c8451099232c41a68cbd1bce2c1c2e385b3018a334a228c6d10e8d112627e83ce881f01fc0ea81e687e3162422b43ed923605621f5c3eb15022a0c4498a8487d70fac44e889715790fae55a8895156d0fa655c889d157d0f8e33a800a879f0ac473a80be873307240e3804686ff011406d43739c760ba21b7c7d30fba19c4468431f88e612c214bc1cb1cfa268a148cde90de63efa11cc33d1d5e0d12106c593060a436a0c6c52f0ba50446225802d0c49042e0258f6881b716747ab409f89ee0442037c6b710be0ac4392404180d2398a005c00b031a042c037806b041a036c318831f0cce0dfc020804b052e0a44285809f15d6008c0958ed70ede1b5c1e7874a813f0834037831f021603e41bf80411e8e0a5c005818d06e6036c27b8eab136638b413f806b009637340ed80df1e52195c00d809f05d60f9c11c429787320106085837f00960a5c37e83cf00810a5e1f1818d01b618c41bf806f09ae002c1b984f71d562bec4f8831f0cce083442b872f0c8a0a5c410883510661be44368c1f07d211ec77288a303520dbc5c943e9841a0dfc60542978216012c106837f0d5a036c00287090d261a5c24285df0e250106106837f0d5a042c037800b01b6001418f804101f213dc1b9806b031a09fc14c829705223aac4d98e2d1b9a076c06f82b51e9209ca1f1c10b031a0dfc037804b063e002c1b9885700d61bd41e7874b0aca096c13382cd03aa076c0938305055a0c8461643cf841a0dfc35686bd1cdd0e66106806f063e042c07c80a90352036c31886670a160b84035866b00360dfc1cc8f2f0b32160a1ccc31f00de042c07c80a9045201ac335801706fe08340c6800b08421c4c3fc856486ff01bc085831f01f2199c106800b01b600142a784f706e6063439783f503c63b844d9850b12ce13ac6ee86ed104e09fc2e6431f841a002c06d80050c620dcc42b818d0e5e0dfc33c8617063e1d0c1fa8d56863f002c06d8631031a19e430b861b06e60dfc00284f710ae01bc39786451d5626ec09d83cf063e)) (q (ReplayFast.packedGroup 6 0x142c06989630112009400d845901ea035405484eb0bf241f442f82ad10ee29c429a8c7481ab006c0e181ad036a0b8483e843510be0ab43ac88751d91022605189df036a13aa000c05d01be269406a805500ba037c1b68089050e078c4d28afb000102264d2808901ab12f4069c6a108963a8c57d81c300aa004427b86b71e0a188c2b681db03ca1e8c3d28fc4811326b446789a515f6015400884f7097a034c31181e303b6019c014808881a7269457d80550003004427b84bd0d6e3c143118000811303cc040400183b626b446789a51d4602240008009001a2d7c2b687510a9d02260f2812103b605ec0e18ed51e25017602a801109ee1cac031801901aa01ac264828700ba41bc37684bd00e30a1c26489a5135a2bec72588cf1dc23c14311827b10aa0cf4205842d1dfe10ca02ec06b050e132402a801101aa018c27b800b0e5600ac5b389a5135a2bec72588cf04f2020404282ad097a03cc0cd8ee11fa901563958089000a01746f3807109fa012c069897d1352039c02e8de701a625f44d48ddd10421a84261872b0dda258c57d807109fa12f435b8055054a062c78f907f050a0312069c05d04a901c602e8de70896122424b805d1bce01c435084c30e561692038c05d1bce034c0388ddc81a701746f3844b0912125a038c05d1bce130c350800501121cac376807108a20b5c0c580d30096039e0718b6700d5034e02e8de7000a0224244872b107a02b407881cc815b002c046c1af048501c602e800b00aa0014044872b153e35bc04680e710b6223c6ba8d73024e1faa02ec00509121cac084805d09fa03bc07880ad144a01c435084c301a60d640a88ddd0dda208413f8275050a01a421581af07621d5c37988fa82a312244d489ad12fa04ec1c3845481a70abc02e4071815a042402e80f101de13f4002808909121cac01a807101a6042402e80ef006a02b407884fd00aa0014044872b1a860624297801d1ade0abc77b8c5b128209d415c89bd0d82093477889ef203e18bc21840d38212017407780ad01e213f400280890e56034c1578c5b058e305477980a881a7042402e80ef006a02b407884fd000a0224244872b00e313046b083711ade14ec4b88afb1c9601c4049c069055e09e47c7827f035e028a038c10900ba03c40778055003a00840498c8f1f1e3bc42158f570b4e398403840ad8212017407880ef09fa01540028ae70e86114416b818b0d620b4c0568071055e25045f489bd050a3bc47c140ad88a20b4c084805d01de2b9c01a818b01e213f40028e5f035e0abc1428be880e3018c7c781af1076385202ec109000a0224025805d08a2062c16980e300d601c42648533050e0ab45f38be90e2e148c5f5405d82120014395805d0a460dc46b0405d80960014044872b015a35bc06984c91a86017438b84b701c1034e0258055000a0224085806b00ba130c0a840ad8e5602b406981851699034e08480ad0a321cac6a880d314a60752069c04b000a0224395810b01c203940798071050e13c460d861f058e0a7c11f82a104b20adc21540ad821214640258055000a0224395805d02160384072802100e20a1c38b8c11058e0a7c1508259056e41f202ec04b02120154002808909121cac31a8187015a1a84069806b01c60a940d38617090a13ac0ed84b515fe258c4be8afb13523c7c376875304fe028c02e831e834f02a4052827f1bee1f8c37640d38d421cac1a68de9170625f403a8f7e815b18d4025810900aa0014044872b015a038c00c806b00e210c407985330cd20ab42788c50815b034c0a880f303aa3bac23986351cc205fc05641518d6218d40c38cad006a029426a86730cea07440ea82e11dd6023c70c882d0695042600280890e5605440d384fd0096042455a81e901c2038c0f984c90986086a0f9cab5000a012c0f480e10c6a2a4c24281d502fe28ea0f4c06b00e2132438b8a928213012c002808908a2062c16980e501c601ac2648109050e076c0f48a55090a29620d3c15100aa001404484890e562a7c2a189fd153a2b9c3a18451031604ec45988bd11521ac41698a6315462a8452b87190dce24cc3a78e1882a30014044872b02a213f40f94151800a0224395804b034e01ac071818b02a1069e324800501121cac0a8818b021240d20a8ca9f04062aa2084c08908a2062c1698287055a293a02ac00501121224395869f0212379c0a884c90502012c0d3874308a20b5c0c582d301ca038c03182870dda01544d289ad1c9604ec13d8279077614cc0ed86490a89069e0848de701121cac0d3858b1551069e0a8828702a2069c2918281009613240848de70d3e001439586ed134a26a457d8983041e0c9c2c88eeb0ae210d41aa43278912174c2e8817f0fae3df20d3c1091bce00143958327034d0e1e29d83718b8216c40478d72864f0a040a88005011211440c582d3050e2fa452b82ad0a650a060a8800501121cac27e80ef03e72a7c0c581cd855e298a0a8c1091bce00140a8806b09fa0abc0e6818b0b1631520e6c15100d613f40848de7000a07320a8c72b011204240a880050216012c071818b03e6086c1078de71a922aa42918d830c6a121486c822182fe2cfa10dc03509822b7c06c420f8212162c6f342038a4617042d8808f157507ce00281510112012c071818b0212379c0e6c72b034f162c6b0418b859a) (q (ReplayFast.packedGroup 6 0x7d45e640b7856202b4000805503ca217c0c38c4f091602da0f2c743056202b4000805503c6072c0f2847d03d207ce31f81f50c12143a0f4cba5173a16ec2da8bab117a2e9a0f2c1e303960ac405680551eae18dc2878609096607d41b68b9e83c738c415f40b7856202b427b80010e5602dc35a86b7034e3d640f287231376391c0f141a7856216442d581a7007e05fc09081cb2001079642a80011eb205fc09081e311fe399c246855083c7072c01f80ad018f13dc4f540b7856202b427b872b0e4226ec72380b710be1afc0d380c6816f0ac439580ad0e86000402a80b70b22078c0c38c4f0b7616d463d88bd18e9078e35f80c7818e3d6205bc2b10e5602b427b87211376391c4da8e67000202dc35f81a71eae3d6401d817f024207360e58158834f13dc23e86370b56143c01f84b30976098c66740b785621cac05684f70e4226d44c6800100aa3a6c1fa818718e2314c31b80b6830f18f443b86070a1d02b600080550e56040400882b109fa02b442f818704ea316c6308743116622b462c85c918b9061e02a801109fa0404158872b1a5a312c16682bd04be1d1a073c48b15fd02b60008055058a004427e8101204a00fc0bf81210396001e56681588003015400380011ef1022671d8319024a255c1754001800e022406d801f20c2001c000859d0d7e069c287863d0b2e036c71884fd0016015407389a5015a13043f081870bd502b60e68001000e036c71881cb034e143c31f801d015a002c02a872b13423c8a0e6c001000e036c71881cb0562069c287863f007613f4264806501de004c0148a0f02420de20d3c001000e036c718801d06fe02b400580550e5617f430484b3034e072c0fa8f23134213240778e1d1499069e04480072116036a02ec72b0992017207ac63d0c7e102a009c4b31e8a143a003c0f50d6e02b4044800109fa002c02a872b00d20abc77889bb1366391c71684ff0a9e3944009800d000e030c40581c301d603c40c5c42b025f06bc11f40f580021cac35b80c7001601542cf85e4818f13f401f81cb120502b6044800109fa02b471882bf02ca1a5485180e700de258c4d980f51c5a3ba2056c6a10896031c35b80ad01ea1d4460340ad8002031c0c5808909fa002c0568afb1dc23c1421687f5107604ba056c00109861a8404484fd0e5625c44d2902b015a03c42a0864d021102b600084fd0112031c0c58971034e073407580ef01590736090803f005a112c2a941a7885a10ac078864d08dd062e000808909fa1cac15881cb00de217c18289bd079e255407580ef01e20f7420880ac818f002c02a859d0316039c4b180c68317036c00f808920c1061e3e987ef0d6e01bc42f83050ea236dc4da41618fea03de00585ec81cf000415884fd00aa1cac57d88db1e3e1bec06084ce818f03d471c408980aa2c2c000407180aa0db2000c04b00aa004427b872b000203ac1b68089050e019c03880c716ce1bb48378025097a3ebc04040c780ce0a1c1c040718112019c1438055002200041b680d1019e13dc39584bd00e21bb4377869b0d3e208404bc7f51981022604482ad00aa004400080c706da033c07584f700161cac0f180fb01ee03e407380970896153c0b081870136062c50981ff1415062e22580550e8e097c0c4c26f0d15061e225872b1342288a0b0c0eb144228441df809b1052282421681fd1439039e02a801109ee1cac326854112e22bec77084bc812f039c000805503c60224156801101a2033c06984f7134a2bec2b68e9910aa025c216820a812f000402a8011018e0db404482ad030e034c27b89a515f63a6414281890316058425e850d0a161fd441c882d0f2e3b5c2758c13012e008a0c5c055031506260c4818b853a153a0c4c9a502c212f43fa8797184202746ac418780aa034c00884f7134a2bec74c8855135a24bc4d4890d01f203ec0058821030e10b4414854f0fea23243a386cb0d9205940d0879281cf000407d805503c60224156801106da034c27b872b0dda1ba413f8285104210b40c3885510ce3c144da80e70dc5061e00588cd1d061ff43a340e7885a0a7417b839e81130154008800106da034406780eb01a613dc39580e700ba26d44dd89b303c603e409d89670a821bb4374864d050a208404486e3097a1d44084c7f5045502265068a1703fe026c503400180aa034c00884f70e56000415280d706da01740f180e7136a26cc48689670dda1ba413f8285097a02242a780351ca2028c0098007211a06bc0cd817b13ce1dd409b408980aa004428584bd0e5613dc02e81e301ce26cc4b386e910421bb4142827f137a25544da80d30896022472886e300361d3c83e82f710be05dc7a687f50822105c05640e780aa004427b872b0e42034e35b84bc80bb0a1c03382791c9625044d289bd1bf1000602a80110e56017406f836d0002034c07384b3097a04240f1906f050e13c401b861f02a2076c6f780f3149228fc169829e82a31adc42f87b282130154008805d01be18fc395836d0002034c07386ed0dd209fc14382851042153c01a87e1014606bc0d6810902864232084c0350a9e4354008863f03ca10b4011810910c60d241d682df080d042600884b30ae615fc2c083a31d81039e860869f0dda09fc14380d5806a277a069c72b0d422d9c376827f050a1a8402a80110c7e0174005872b097a) (ReplayFast.packedGroup 6 0x13c430f89230fee1fcc139843d0485022e006811901ce42340008055001a046407380351c0a1cac0bf80a30336022c2a740a3831e0034000804b023201ac073803502fe333c272818901f2015439580a30dba06ec51d85351635063e00680010232039c02a818e83770b4c3a3418f82fe00d47028b3c81170bbc0458fb1028106260bf864903422b44011818f0375039e00080ad09ee01541b6872b0916039c74e894512e614ec32480c912fa26a46ee882908761a84376827f104214fc075896d11d600b40c483b5047e0bb41ae81d481cf000424586a100aa0db406480ad09ee1cac2c480e7128a25f44b989a90a7637743768649104209fc0c48b7d207210ec4954189831201541b6800109161cac05684f701ce25144b9853b0c921a844be89a91de61bb20c4c0010e56039c4be89a916cd05a630781e2823301541b680ad09ee000439586450232122c2be411980aa00341b680c90002046430b86690c36070423486b11bde162c5c04119801a046406488a9117a22cc02a804b06da02b4285850d000205a40c487d70b16079438b806b006a42340118f31025616b46bf41e58b161f5c6a54189819222f44548d8882d3012c056850b0a1a1afc0f18e3b0f9205a43588e1882d300040bf805506da162c0b4803509e22c8a0b4c46908da1c5c347806b080205a440f4119801a02b4285800100aa1cac07a86170e2e13ac01a811903c638141104119801a02b428680f50a161c5c30b84eb00aa012c000872b02323cc401a806b1c0a008c09585ad1af90466006908c81eb01541b680010e56349c24580f50002015439581190b1635220a4c0550e56185c334861b023232740cf8b82819302b4286800100aa1cac3a180c91cc219cc30c80f5104634e46aa848b023103d600080550e560fd4693848b2181032600086470e8602b428680550e5634dc245814901ea06240f280c91b81079600087430c8e1cac52981e283131ac40c4846481eb0004323872b0e86015469b848b015a208c07a8d9f0c3a04646a841899b8238f4436881710021ac434c41498c8e11ec10d412f85ee1f3a07ac7dd104636746cf8801109621342b886bf0f761d6c40a88130f7e368434c885b0d561d8c213901b01ba101a006c0ad00020154395800d0e86191c0098d37017e143c31b821a817f00043238743015a015439586070bee12cc6a883f51046212c6cf40138c62123c096400d801a00fc05684f70002015439581490026191409684b3017e122c0978203099215044b888db055e098a05fc0ad025a12cc02a80f5015a18c409685f707c612ec259864509ee000439586a1098620f429d897512e625f44b38df70dda09fc3354013829200340f280ad0002015400980bf0312143c31b863f041607fc261848b041d07fe000805503fe1d1c3658f3308d507fe16c8968831300040c4848b025e132407781ff0e8e0b641578a6083ff03bc13886cf1c3a2a542e48a90831301540c480f5825e13240778a8905b203d408b418980aa130c10740bf801a02b40008055059a1d1c36586c90d9e02fc31b850f0972108c34c836d0ea607042c58d20817f000402a8f3308d6130c2458d291a4616dc6924013829200340f280ad00aa12cc009850f0c7e0c940ff820b017e0b343a382710311082e327800081eb09c43a340bf815a18fc31e80f5081a0c0419e803f015a13dc0008201123639dc10581af0ee202fa105c0551615080649e8f5283ff079400080ad0966143c31e8637001a164c1004149801a02b402a872b00e207fc28786370c7e082c69a8bcb02922c6a105c0ad00e207fc287872b000204b431b820b043736442de8b4c8417000439585bf0b6a35f20ffc1ff0019080e0778c9c83ff000439580ad096611ca05fc2af058500360f280ad00aa1cac00681ff017e03c40eb820b0406143c259836d18a202c45e6420b83c61adc05684f70002015439586471dc226ec4d9813b03d214ec50f8e5107e902fe0f180ad09ee000402a872b017e191c42b8ee10fb226ec57d813b13e2150444f882307e902fe056800100aa1cac105850f09660db4693848b017e3272105ce31015a18dc31f8de283ff003471881e5015a01540ff820b0436143c31b89ef0d7a1d1c16c82af14bd086e0ff80ad00aa12cc1b6820f855e3122105c1e5001a07fc3a180ad00aa03c40eb82030a1e12cc1b68c4901622f1a101c1e501e203ac0568631084907fe3a180ad0002122c0ff80eb01de03c409781d7086604b412041ff8002122c3a18e31015a02fc097812d0a1e18dc4f786bd03fe1d1c324818505b228e20ffce31110904be05684b30976268205fc1e3015a13dc000872b099202fc4d989731e0a150442a864903ae10cc188840c817f38b427f400d9242078c35b872b015a13dc1528721137604ec4d981e5000201540068a1f1ca20fd429d853f1d12191432480eb084900360f186b70e5602b427b82a50e4226cc0f281e9015a13dc35b872b054a1c844dd8e47017e070c4d98e2d0276000402a80691f1e017415c80bd08520b2c0068e5107ea15043228649025d07a6000848b1c5a02b407580ef01e200d40eb8f8f1dee06bc21584b3025a08fa0f2c275016f0ac405680550e5602dc62680cd10be078c0e581f31751033615884f70e4631e44dd863d030e391c28781e3019a182425981cb0a56)))) (q (q (ReplayFast.packedGroup 6 0x216c135826702ce033c07582db04ea074468c88991126347468f88450f1e20d44018e3b01ba03640ee8217162503760758bc50412090206cc0dd066215dc2ba8ed709c203641e682e883a309d442d873f04d6099c20b889d112e221c6748dab077a0ee4422878f106a2f7c66a880303ba03740e887b90f7e0cc44824167841e0a3c39f821b0c82088420b816702c5088639f820f051e086c31e8641024e0ab4074822318820b2c2ba8e3b05d2136411082f684471cfc107828f0436190431e80e9024e0ab444c8893044638ec17582e90f7a0c641d38c4317820b2c0e3823e81d30ab400f8021048e058c5cd81c901d1091e010801f059609d407042239786346c67083cb0f7a329a10dc127055a015c4398189028e203c111821b04ea31044498c448447227444b858f1b15086e10d82218b1e342210dc8991126346c3dd8570841f1cfc42d8415067e080c16582c704ea083c6718cdf17f6224c1418ce109c203f4407850910e5083e20a885b0c02203468c805311260a0c68f820b89c220540af80a884070cfc20a82ad10b6311c61781ff8c0220320fec00b0cfa17cc33d41e9867e1054135826909ce07f40f4800b03ce12c4245860119b507f629185390a6a33fc0028cee83d3344c29b852519da001467e41e79cc2002a0f2ce6d001506ee24e8f7883131364738870a82cf0b24165824082c7044c21b82da829320fc00541478d5a300a08ccd1d059231ea073c26b04ce200c3ea80e681eb09ac13387dd0ec6039e6d48da318f622741648d1c81af072c0f140cf819e0b2c16482cd07d22a1a067cc7514e20b6416a8c79113a311a064c26b04ce1d8c3ee8ac1059631ea05fc421072e02a205bc5490ab6043a056c81b21c1028e31e8872813b049c0f1409b89c202362bc80050ae9022e01f8fac810f1c6c47e40718f821a6202ac23905d50036339800a80030004056800d009e1b044f786370136015412980710a1e02dc211831c80e3003402786c100aa094c04d80ad13de18dc12d825f0e8e0004043848b011a142c07a871700d600d4011857f0b5a0c5a02ac09b0116003412d825f0e8e0004043848b011a052403880ad0d82013c4f7863700aa1cac126809d0a1603d406b80dd056a1c5c01a80230afe16b40518e0502fe2b62051c0a302521834863875b0f92335446283c91949028e1e881471dae21845aa409d87c6143c2598cb104062a4c1168bcd028e2ca204dc08d0c8a021c03880ad09ee1cac0f186b701360a9439089bb136604ec2a0809d04ea07a204ec0ad011a003412d825f0e8e0004043848b0a1603d438b908c81370234000808709160034360804f13de096c12f8747015a094c0b3831b016e142c07a871702c50236046872b0002003412d825f0e8e021c6c185c51699023600080870b9616fc395800d04b6097c3a38b3e811702b400686c1009e27bc31b80010192143c00980be810f01c4056800d04b6097c3a3800100aa1cac69384b3010e1c5c69b8d2f0b862c6a043c00d04b6097c3a380550e56349c04580ad0d82013c4f786370966143c00080872119022e056800d0d82013c4f786370966143c073861709d5021e0bf8b1a80bb191c69b400d815a000400680c90232021c02e808b01ba0234216809d0875023605680dd0002015407380351c0a026c04e80ad019e023204ec649030a0ab4579409b83b619240c28b3c8117000402a800d0232039c02e80351c0a01ac043804b06da032405684f70e56022c07580d101f219240c28541199e25c44ba897312f6026c04e8afb121a259c498824701460ed41d882ed028206241568344831f168c2b84189974e07f461f40a38002061432480ad09ee10442168223038e2bcc0f183d31e09022e000800d0232017403580870096032406f808b0c92028c2168439056d028e045818512bd022e0d782fc80bb021c08c800d00ba03240cd819f087602b4000808b019e11c2045c0c90107067c0f3405d8052021c006811901ce0154025836d019202b428580010106022c324843b0312028c11f81b309e205a40c781390242017415290b920b5017605684f700b9063e02a836d015a13dc48788f5031e037c152805c831f018c0c740a38002003408c80870106022c32480c908760624014805500960db40e181d51e6204840dd80a3027106ee484890f1d4623d40ac8009031f0a1c042408b810601541b680c9015a142c000808b01e610ec0c48ad10002020c056850b00aa0db404580f301ce06cc27881691a8d06260bf81f882d3162c860408b9522328c523408380aa0db405684f70e5603ac045854112e623c41438082811703ac02a836d0e560a1c04188f311f224344d7808b0dda1a7c17b408b805202b427b80010e56020c47788f91c9625ec4d78fbf0a7e1bb42df85cb0d3e04e4794811f05d1021e006805506da02b427b80010e56022c0148289034a0624075808711de23cc47c8afb121a25ec4d785410a7e1bbc2df816906c63ea20c4c08b034a046400081890c9203cc0db8a468313022c0d282890052003408c80e700aa0db4051818905de1ac4236801b1e5a0cf47d44189834a0a24014805506da06240b4890f11ea019c0424169815a13dc09f90cb024205a20c4c029136a26ec48688cf1c45028e006811901ce0324056850b000201542c58e050d623ca401b80310382) (ReplayFast.packedGroup 6 0x3940598a5c819f02dc04d8073024e014c394880d10e6182c40782ad01ba033c069882301ce0b5c5b140e7a09e050c0e38ba881a7034c62240dd80a61ca4101882701a70b5c63b40cf886e0ec45f28287035d02de04d807300a600042088417082a044c06780bf10e602dc40c880f03360ab40148287219a42e40738bec817f105c20881270bfe1904319863d0c7208fc07282b1017e226c44b80d714962eb45d58ba51f6e1fac2d88eb0817f03945348ba70166316204dc07305960b240698417082a02fc0698415082e014c03982cb05920b3404d819b036600a406e88731032203c3948287219a42e460e80e78d6a132c4118c9e81bb0b3416580010bfa18cc31e85750aee13cc24a40d380a601cc16582c9059a026c39482871811026e39480cf1506034c06e81af0136345c41180e7101a2d8a073c6410c662efc1048d128137026c4078d1310e608243208bbe81bb209c68b880f0c422142069c0cf18122de408a80d3101a02dc1b28cde81a71904319863d177e08fc0e48f68819f105c20a8075017f02dc3208633047d02de4068873101e0ec2039c85b00a61ca403980b705960b2416382cd1aae2afc60f8d1900f201d405440b780e6216c02980010e5202fc06780b7015201d406982b118f20b5c62340d380d6375a067c85b00a61ca416980c9855a31e205bc0b700a61ca4000885b017e0ab45f7807914e102fe08382d9056231e205bc07310b60ab46294075882e10540d74073855a216c02980010e52099c12d807318f215842ae854b18ea02dc03a8f791ede0c841828c2c80eb16fc635407390b6014c000872905960b241668abf1a32105c039881d0a9235d403a80b317bd01d61148b9316aa04cc6c6407390b60b240298729059a346420a84c100ea0b2439482cd1a32368444b82cb00e501d642d80530e520b341648d191b42225c6d58887098213dc39189b312ce1f843c28c971b1a04d45aa40738e5236ac00085770912127424a80f50d4240ac3f18dd480a7096c42d82ad00a61cbc0398075019e02fc16582c9059a09d42cd841703ba2f7c1de850d0e5e0ab43c4810b130e3c7a05fc85b055a014c0398075019e1cbc135826704b631e436387030b3631f444b889118ea31ec00586310c6a202405f407580e60324029872f055a216c135825b01a62fbc63c8c530d8e0b64101859b00ea29c2069c0730192014c397885b04b60b2c16482cd157e166c6ab8c1f082e105403c8f46819f09ac39780d3042a079c0678005016e14d406e40d381a6079c067852301bb36841668c7481a7034c16582cd157e14646ab40d398f2314c16c851914e102de62782cd1a7501ce06480530e5e0ab442d812700e602dc02b88730c0e203c38786ad1ce2034c27b850f0e4615c425e89b50b22191c24587dd0b0e260c2e840d380e602dc439880f01921084029826b00ae1c3c738860b024e09a405f810f0962078c0fa84bc819309ac134826704b6270416782c7040502de0938053055a1904319863d016e02fe064805280e7049c02980730c8218f405f80c9859a0b6407280d7058102fe039863d0c82014c0f28127055a02de074872f18e62ea462d864d1dbe13f4081407380a60794397880d00ae21cc2fc8607101e01cc05b82cb05920b1c1f587091ce213b40f483b1035e193420b8d12816f014c39782ad186231cc63b833f0c9a225c21b8c4080e721cc40b8057024e1c0435f869880a71cfc039800b00a60a3c05b863310e6026c2fc84210cee207413a8162816f01cc05b8053051e01cc005873f055a216c1358267019603243b187dd01d6308c6ad811900eb01e420b8f4680a701cc39f885b082a0cfc03a82cb05920b1c13a881d0842014c14180a90136338c056c81502bd026e319824880a7014c0568bfa80eb0cfc03982ad10b6080c16782d50886197c11a903f05062f8c4068bee80e71cfc156885b017e0b2416782d500e6033c63a8bef18f2224c63e8075067e0a0c1058c3480eb0b2421b83a104262dc2039c0bf059e0b2439f82ad013610dc03980dd17d501ce05f809b086e049c16a82cf05921cfc1568e3b01ba29a406984dd09c201d40398b6a81bb049c71d864b01ba108426e84e101ce01ce1cd8ee300e5039e0cf8b6d11262dba06ec1271c760e7406cc01f01b5026e05f82d5059e0b2439f82ad067e07fc5f18283013502fe42d80bf01b2105419f8d1503fe337206cc0bf0e7e0ab442d828f01b209d406e8d151b4222546d2883501ea039c25e40dd855a1cfc05f828f01b209d4283873f017e0a3c06984d901ba015c4398147101e163c6838d871b050376156873f017e0a3c06c82750596190431c82470482105c5de90e7038e00740b840d9987e105c0b140d3851e1cfc156885b084203743c788730c8218f42ba81070596044c0e48ba6817f1cfc156820f01b20cf405f8127101a190431e80d30aea041c16581130392105c5cd40d3851e1cfc156885b09821364270802b00ce09f449d8e2d12fa253c069841702c603a613a878881a738ec15680e91e9a0bdc351858f08b902fe06c833d041e0a3c39f82ad10b6033c07582db04ea02fc033827d127625044be89bd01ba130426c802b02ce116422e84890b7e15dc0698eba82cf19fc351871f106a22744498d1e81bb033c075873f011902fe27080be81b3083c147873f055a)) (q (ReplayFast.packedGroup 6 0x70c06440498026141c02440fd8026141a07ac01309c2105c20a8f4681930f6c19f8e3b0532026400d80a68093004402487270da202940e182ad10b601ac0098dc909c2014c06482991e8e029c20b801b005e03d419e8dde81eb12241ed90e512a219fc4be8df709390326244885b0026372420a833f00ae0f6c33f895112a612744be893d1bee41046e640a580d6004c6e480531be214a40724057867e4392024c01309c203f46e480491e8e105402b40498026138407e800b10b601ac0298417014a1114101833f056e01246f881e30f121b0c0a140a58016372427082990b1201cc054842101360e846854057801601ac6e48dd102fe1624587822f046a419c052401380ae004c06484bc81cf3cbc38940dd9eaa0f0425784ad1c1a09cc4e080cd806e0bd412540c9819a015c00980e700020324182885900ae002c029872f024e334466a874b03261b3c6558cd70a4e223c659870319b1032606e885900a60c8412f824d0e5e1d2c09380c881bb09bc06e833510b2033402b801300a61cbc3a5812719aa0c14073c59f1f950376137885900ae002c02980dd0e5e1d2c09388871a310376137833310b2015c029872f0e96049c66a8da9060a1e842cf8d98819f1ab43a98c0c819b0334326841700ae002c009805310b61d2c13784471a2a049c25e40cd8c9a015c00580cd0e5e05ec5a640cd80ae002c326841700a6033422380dc819b033402980cf00ae193420b800b01bb1cbc68940cf866e111419981251d3e0b8c34b869101e90336326841700ae002c02987331a26111c19b800b192502760c18b4c80af0004009805709ee191c029885b0e5e034c04e80cd0d7e15c43c480cf10e617e433981170fba044a067c01300ae1cbc02984f701a60274066878910b6191c0738da90ce6079c3ee86191b59033642d87d9024e36a204ec01300ae012c02984f701a60044323808f0b223cc42b881271e7e039c19a81fd1ebd015e00080570266216c32380530e5e049c04e80cd1b4636a400281490e9634f412f826f09161eda04ec057024e1cbc42d80dd0c8e004c02980cf0e9602740738d751086143433940cf8e5e004c35e86cf0da614740738d7503e218dc0f3409d80ae049c06e86ad0c8e004c02985af0e961a5434b80e70a3a033c383405790b60374009804b00a6078c3a985710f12015c798867303ce186404e80010e26023c3dd872f0e9607c2099c0dd00261f4c3ec87530f12015c339861900021c4a02bc0130f12037435f885b0c8e014c00082ad02261d2c12f82b700ae31d2089c00101ce015e02b8dfa81bb216c3ee8013009603740f18f3102260014047858b1ac5044e00987890ae21afc3ee864700a6044c08b87bb2192039a08bc72f0002014c6d18d9d0f82015c3a586cb0d31044e3978001002600443ee8053029219cc2fc887303e21d2c367858b1b1d03763ee864700a6200406680050e5e049c69e8da91b46122c3a5814904be09bc3db40cd8c8e35c40668d76813b1d4c35487e91c31004e04e80530e96097c06e801309663cdc08981e30396014c42d82b103e60af45d7411390b2027402980130b2a0aac000874b01a6061c13a86f50d7a1b3c73787d518f5004e04e80530326004a066c6330ce617e40f7401380a60274066801310b203743a582b1030e097c36782bd18f6313c3ec8527020d037604e805301a5004e029809d01a6044c009846b002e036c0d38f56802713dc0f1803f0396014c04e80cd01ba131428880130a4e122c005837f01b6005c00e80a701561564118822700ea2ef2009c1e3007e13dc0e58053013a033406e84c50a22045c00980db003a04cc05380ab0c9a08c41138075176d004e0f1803f09ee072c029809d019a0374288864702663d5c31b801317923e1c0ca81f48267007402280a70156156411982271791045e0f1801701b604843238f310b1205fc2e9874902b1044e029809d0d961d2a083c00b18e9037626484c30e9a00d424c86cb08d5033604e8053019a034e0008193021d033604e805300021d2c42d82b104be1a9c35e82bd18a618f409380570d321d6c439409d81ba034c083872f022e3bf4089809d0a4e14d46a18a930002216c0668d571eca18f4093805704a237ea04ec11701ba1cbc04e8d2682270374397809d01a6041c08b8d270a6a2a4c0298d490b1e11a40898c9c813b045c39780d3020e149c297885b089234ec0e5809c823313242f041178e5e13f41588275000a316a069c72f01a5044e018811681a7014c00580d30ce6186c15582bb16da31940998af481a718cc31880d2820f1cbc083405f9ce2016e08b805b00be11aa083c05305620aec63940f58716081a06ec0dd029212cc029885b0e5e0ac4287863d0c7e039c63c8bdf0c8e0af40e5825102c9037602980dd01a61cbc27e82b1024e35bc62d8647057a093c06d40e99c760c6409282ea81cf216c3978da081bb0794069c85b0e5e13f46ba40cf8c5e079a05fc069023e40a409240b7892a004204dd033001501ce26f81b50151014e029872900e6026c13f82d105a60b1c05b8415017e0a3443982ad219a019c40c880f0d6a09e43c68c9f1c9626945b340b781360b1c16782d300a61ca41568c40813701cc02980010e52026c05b80cf0c8218f406982b1020e0392069c0d305aa0b5c76f8ba881a731045cd8c3b05b2) (q (ReplayFast.packedGroup 6 0x37a44be89a90e522d9a099c011091204cc308894502e3260409ac4bd0ae21f742c886f682671b5c81340d7805a0044244858902fe15c4085845b0b22070c7ba8962815f125449440ad89b62b7a04cc2e7071a0baa044c7c91cca1f4c2c885d880eb0c6406b405980360f1202bc00b0bc9012602b80590092022403a82b11f322bec04c84f7002626ec7238dcb000a24a405687eb022602bc4f540ad8d42044c0f181cb07aa236204cc075009202241588f99136a399c02b811300b2004c02981e30376072c0bf812102ae056479882c5009e0114720849f1c1d022600980490e52015c02981e3013212f203ac05900921ca402b801300a6078c03a80890133141c80e8495093e1d140bf8589167d022602b805900ea078c02487290026014c04484f70132013c15e81330e8a127c162817f015904ce0e582b110b62ea463c86411f0207d2056c099003e015c0f181cb022601640908159123624f46474099811213dc02b81e30396044c02c80750d6a19fc6d98f3109061224049c17f005a04842c48eb502b1022602b81e303960ac408980490e52216c39189bb1c8e27aa03ac01300161fac24e859d0bd50166024807500b226cc4b382851f810166024809900921ca442d801300b2141c27b8fa680eb0124049807504fe3f04156847480eb024c024808900ea02661568f9880eb13dc02488230e52216c02b801313662bec4b389f10fc2130403a88a10fba06ea044c0930112216c02b8049002639a44dd89b31c8e259c6e587e10982277c05380a90226008450a8399035d024e04480490e52216c02b801303c6016427b85070226072c1ea83cf01d63e9c02489bb1366391c4b38a150fc2130405340598d0a012402b80130376162c02c8093139209fc7568fc081270124411872910b63b3c3ee80590982258403a89f311410226024869f0e52216c02b8013002e009401a844b0b1e0ab404486b50d0a036c02c89c313922bec2e787231bb213dc2414089855a012401280350b1e024c260844b00361a7c411872910b6015c0098f99136a26cc4de8afb121a1b8c716896712aa27c471d8fc104fe01d445088a301321d940448dc90152066c0d78205028102260e5808880eb004c20b80751f19024e34f8fe30fc1015e024801300ae104420b841500ea04343948093026600d405686a10b1e1f543a8882301eb03d43bb4133855a10d475f8132815b00d435082ad086a26cc716896704ee0bdc13f877f1181024e35b805700920eec1dc80ad136a263433287590d6e015c1dc8049077602b44da898d0cca26cc716833d0026105c086841500a63ca417b82e905ca00841db80931bad04ce4d1827704fe3b1a064c58f0b160a4a02bc04900ae04cc15880c88267015c42c8049026a3ca41588729026602b40e58afb024a27c4729886e826b1f4c3ec8f290269059e79482f306123a7a0b1c5910bcd04d602b804900261274057813390b20ac405689bd12aa0f7404c8305024902be00581cb0b3e17aa02bc0130092015c3a880ae8193208c3ea88590e5204cc05640af8a0e0044244849d092a162430887d100b1015e02b806b0026372442c80af060a141c0858dd70022070c152849d07ba3dac10640af9e520cf40928c8c80af01ac0098dc90092015c4a9899f1bae0a94056c6b71f31015e03580131b9204d442c83d707b60c0418281c31c4a273a024c04904fe015a024c16702c602bc03580131b9203240248859055a37344a08e2d137a253c31184f7015904d61528dd6815b0f5c1ed830521ce374202bc013015e372427089df0036012406481350152059c0b1885900a6049c15680570e4e108405682eb076e30d202bc2ad00921adc00b8167015e01ac00980c910b2015c0e185071be1059e00980af1b92138414c89df003602a40b180c900922164029813502ce0e241c782e7024e0ab41db8c4682cf2164174839b024e338a0b1c013015e3724064804909c20cf419f829901aa277c09a801b0eb20ba43ea87510d46163c176815f8efa03d60a589c2815f032402488590026138415580f5067a0cfc14c8135028602bc01f83051cfe3ee2057c1c910b2014c09282eb06120c5415e8447188e02bc5cd414389c204347a3413590b21a5c3488f290e161c3c3ea8727104210d4099c547114103d615580c90092216400984e101ea0c04182812702660a6409a86970d221c2c3938f531d7e10d209ac12505d63a7c1c28275188d04ce024812701ea0c1418082ab0192216402981331e523a7c17984410576311a099c04901920aac07a8301060a1adc100885912a6275c1ed9059038615ba08bc5911eb103d6064804910b20aac1eb80e98402254a064c013082e043407a4049822e01240898013019204340e4841701d60aac0298069017223f471682bb03922e6c0dc822501d1045e0248013019204340e482ab00a6111c19b833304ba0af406b81b902f62b5a089c03f03c5035e71d8e9e8193012406b80f50092004c270885b0562045c034811309ee078c01f80c91d66030a08bc2b1002e078c7ab80db007e0324090859102fe3ffc4a841138026012415880a510b603d427081e3021e1274064895112a6243449e80fd9ce6066c01c40c99c7603240108098814b138424a86ae8093004c2708dc900d6216c15680f50092035413f82991b9a03f471680a5129e) (ReplayFast.packedGroup 6 0x66c74d85bd0281085e107908d00ce07fc78a801310d600a40a881950d6e217c10b843b03aa086c10e82211bb6148421a4221855a217c35b89b5136626344868e2d042a09e419e827f075a0ec417682f703363a6c2dc8140843b17442c8893884370ab442f86b700ce25fc4c28afb1c9623d46ed8435042a09e42928517067a09fc03f819b0761085e42f86b700ce00a42ed897f130a2bec47a8ddb086a145c5af420f832a122c781820e842b0ab413e421388762dca107cf15002620ec0ca904500021ab20a8cf15002605440e8c58903a1054678a801302a2163c0fcc59f1bce015a0cbc00b01d603cc21d81f8832b04945ae819709ee00440ca8494841719c411f41d18b1642fa0cac1251c4a065c27b81950416083c00981d10022122401685890d42116c4a289810bae1f4c3eb8210841f004424485910a3a125434a802d0b121a8422d8963129a1a84225885f0d6e0044244856d055a052c3d382f705d20cf414883df00d6070c6f8420b832a004c0e8819709ee0044244812510d61cec0ff820d0416164428e804909421a3434986950d821c2404c83091381082e00981dd00ce1cec43582ad0415083609284a9095613642108477051e0a5434b81f70131082e2c4816d0bae13044bf84211c963f220ffc7d30fae07be79481de83a306140e84195832e13dc0ca41dd90d60a646f541d1887604140ea8f0c824f26142e78126832f04940cb8b5c83731f5c2c587510d6e3e8442b89d713a20c1c4cf89610e3a224c3bd419780260ab431189b5136625f471680e90f55065624e801082e31d4431189b31c5a0ab400986b71ca22474435873b1eb61a8c26c842082a320ec08440e98a0e00442448495005a18442c4845b08ae1a84260873b1eb6032a043ce331ca22742029c2ab067e03a46e940519d6e1172024c6bd1eb1004e024801300a2014c20a808709ee141c42d82b100ca00fc0e5833f202104fe177858f027d03d670782e4810f021c008804900a606940288013092a12746f080390c4e24fa043c0870896014401f804900a6048401481d2810f0544043801309b2211c07a849502d103d60288013010e054426c884702fe012402980a3834a048401481391d1a2422043c051007e01240328053034a105409081510052004c41282ef010e077409f890d12920a0c1c140878896163c10e813e80a705c402880490026014c07a8087032a216c15683b7032e13dc0518a1b0a0e00fc0e589eb0ec223f20cbc04900ce01440a88029002604c4087419581ea38ec0a8896a81eb054407a8f5482e305447aa80f51c760124033805102a200a4009813102e205cc0e582ab03723e5c087809f04ea006c282819505d6065c50641b9802605cc02881cb02e20124225876111fa27ac27b81b882e7141c80e41718d7e00ec0898ea08263122424a849d08961a8c30881b5128a044c0b840f580a2054400980f513ae173c4cf81070912049e3088494820f027c31140f58ea207fa028c15100a2078c00980f50e72041c39386b70faa04940248067055a10d44da89b3131a38b4359827d0b220cf417586951eb1041e09387d510b2014c1848803055a0edc63d40f583c6049c35b80510faa1d4442c805301ea04c418087ad13ae267c15683b7086a31f463d8893020d04c607a81e30d6e04c40288751024a054402480290026019c15681730d2e1a4438381d1098206fe351858f0313052c7fd417381320bac210833d09b209f422586a31f3503d60f18127026201443ea875110b204940a8801300a6208407a817303121a5c1ce82ad037e0edc173839105d506fe3ea8c4718f231ec44e81079002041a0b9c6b710b2012413f8395074a019c15682e304f20c046db893a81eb1d44351858f01e904c602881e30faa012420a882505de06940988173037e320a0b9c859024a014c220830906760b8c64c81731e9506fe20a8859037e3212098c049034a0144412841503c61f5442c813103de346c68e81bf901e06fa0f7c33905fe099440141bf882a216442485f30c4207bc5bd405182a23d540b38f29024a01240298415034a1104141805105360be474f82e90632180442c8f4b16f63b8c0df85f906a5082600884f70c45081e1448125034a26da0a8c0490052004c3948067050e43340a882ad0d6a1a1c0f18279024224ec72588dd134a00ec0898b67092a3a82102c4c10996211a101c4cb02d9080634a816483ff21643ea83050d6e1eb20fac19f0281069e34f80290b1e069a0f9c6870e3d07c62a6855f002107a67d1877c83bb39c426c858b094e07020e8c01309b2012442d851e810f182c04341a789961172099c7530fda0bea098c0532029021e0f181330262021c0d341b99f8e06ea043c6870cfe072c024806502260ac40dc84f7010d06e6024802b03960194089801303763f1c24481b582421624474896d08b5069e09886870266072c02480650226004c24a82b1032a13dc0d3419580ca021a098c1330396012403281130026065424a885b056204c427b80c31d9626f46ed4131802606ec162810f024205fc7cc813102b1069e0dd82c5005204840bf862507d9065635f8133039617fc0fa80490026014c158819509ee0aec86681bb0dae37ec2c58ba2832b0ac422581cb009201940898087810e030a099c0130a0e00440098495002212240248133030f))))) (q (q (q (ReplayFast.packedGroup 6 0x27a202dc49d1edd014e15880130086049419f8f5304ea250471689bd129e078c42f8623086a014c27e87270ce238c402d816f10be010c19f8013024a070c0e781d907b6104403f8ea506a62054741407f90be30d4175875f10ed016e19f8f53128226f431184fd10be014c716894f127e233c13a806905620c041ef83d70166016c52d810d00520694539405b90be180475282dd14e23094086836906d600a403e40438086078a026c4d9159d010e0218001009a054403f896315f6016c037849d0131016e026805a80ff013402d807f009a021c2258611091202640b8408782a20ac442f808700fe1d4402681a3094e026439289b5131a129c42f81a3001604940b2859f0d2a0bac18089f50f59026627b8f6e810f010c03f869f0ea201340d1815112ae24ec4a086e3137a112c718859f1bce01bc27b848080ff013409282f720fa004c3fa8051907605da026c04302a2014400981d100fe013419e8957055624ec4a08e2d12fa26344de894f010e3ca435b90510131037642a8e82818300b4350845a8133004c42f806f1e3e0f7c27b8727039219c442787d30f5e1eb47b18681091208f424a4087931a1d443eb869f0d6e1b8c22584950d6601bc27b8f62809b01fc028801303a2010c0a881251e561f5c34f8099022e021c35b86b313ae173c4cf81a700de13dc0264087824a014400981d11e56010c34f87d700fe021c3a8812505d60b8c34882ed0efa270c060814b1e350306244896f0929021e02881250026074479580430d3e026408b807f06021adc34f8fd1010e1a4422584951e3502663eb87510d2a1ad417582e910be0c0417681e90f5901fe000804280a3010c0928311068a41f45f890a30ea2162c3eb869f0efa1a5434889c31396045c5ba862711ce014403f8e31089e02060c286490ba901fe2c584951e36017c21581d700f7102442a86b71d35017e0c281f480a3049483e858b0fae1d44021869f00fd010e092804303fe017c016858900f61a543a78f29022e1a8c028807f86222fc40af40519e521a4434b81ff002621ac028829900fe130426290e880ff3ca4351818880a3004c43586a30e1e1adc35984c100a101ee021805f0b1200b40a88125214601ec03f84c10102112c0ff885f0182037413f809900820c0449d898d0f5d037635b801310d61c240a3869b0ea23db435940c180261c9c39d8435091626d44be8456810301fc260807b2146004c435804300be16240168151022e1a3442f82b101021c24393873b091613f457e84568103010c08b868d0b22012403f84c100f6428c0098151024a09fc1478299052a0264020813b03ee250425089bd020d01fe03d90a3002621ac021805f0b1200b40a886b710be01fc08b868d0e1e147c14c407f802621ac03486b710be0ac403f87270e7610d4823848b136a09fc4be870f0d36116a03fc421092209fc7e6407ba146010c02f858902a21a4c36b82af04ea045c03d88770c72318a03dc04302a2428c13a885f055e017c2c48c6a80bf054402f886b00f6136406e873b041a11dc2108f970d2e09fc00b90a31df639744a089bd0c4501ee021805f03a221ac0ff815100d20204851807f00f613f435b885f05621a4c31189b5137626cc4c6890d1306391c71680c100821d547ac843b04fe0cf42c882210446174203fc86b1ce201a426084e701de00a409d86fd09fa0ac431189bb1366391c4678e2d018201fc3aa843b03360cf41d8413b805203bc09d827f05563f7209dc1d110d601a438484fd10be0ac439384490e4607244dd843b027608842a040818086017c0e8886b1ce207fc0a880690d2a1a5c794807b09ce134c040870909fa1cdc0b18d630a1e18dc7ac416382a203bc0e88125100e230c456826d06120bc470e82e314fa2ab453a83c306890206014815101de1304034827f010223bc725804080f721ac73884770e1e13f435b82af0e4e09fc7e1872080bf010c0ff8151024a004c188834520fa428c171858b10021a5c0b1819500be0e9c1d28c171a961c3403d8b8a832b191c2c5801309ce03bc6c28aab03fa079411682370811017e2c58e7108ee1c3c169829900be03bc555416389b239c4030c4950381010e030804302ca037634a90a3002621ac84b4061824a03743a8844b0d4605940308695093a428c04f891c81bb20d483e86ad00260892030c04302ca1a3434a90a3002621ac10b82248087068c021885f00b5010e021801300b70804851404382a20494100804309a638c42cf8de70ac6043a021d0a310d639c4034812509fa0ac46ed89b5137626cc4be8e471c5a03040208755087609fc19e83ad0762108417582f505e206bc39b873d062a07dc02d80dd008600c40304151832a3c5400981510016000435b885f10d6083c1128217211a00a40cb8067044e26ec46781630d2e147c2608b5f081d058e78a819500020544009886b041e089410b908d00ce089c4d98e2d042a0cf44da898d0ea2217c35b800b024a0bac18087ad0f6a1f4c0b1422790be1adc0008ddb1bce027a112cf2905ee1fd43c54217889600043a886a3029624744b183c1013d083e346816482a30654000820f211a054478a8013032a21ac03382170912004435b84f710be0ab431189b5137626cc4c6890d125e38b410a8279067a09fc111841108760614324863a84470eb41d882ed05ee) (ReplayFast.packedGroup 6 0x78c0bf81210d7e24244878ea30b9e069c0a8805f0c2201320d3c1130399065e0f1817f0b12048401685711eae044c0e58197027a24247518157060238ec63f8ad8832f072c09082ed032d001e433817909ee001c0d1c00b0b3a410a003c1e30396048401681130b1205fc09e82ed000e3d5c0cbce4115b9001e0f1817f039604840898591000d05e60f181210d7e00b423f84831ef21f043e2801f0b1205fc78b813c82eb00940168029003211aa0b7c3131009059e01688dc823f047c830416380d22782084c069055e07ea07fc013107603fc08441518096000475040ff81fe0134092c001008d03fe009804d01fe08443e9800f0b261a8402f81d102fe00b47ca40ff802620ec3f3822a81d300a403288dc80c313042648060809b013400989a6816f00ec06d404d809a275c00987d30fea1f9c42f800f060a164c3d74097906e1ab45ff404d802620dc356804d012d02ce0908e4f0c4e21fc0ae404d801e0134471899f127a173c00982ad0c46027c24480b7007e072c4d1804109fa01a405c833f092a077403c81d1016502de4cf804d0c46027c2448435055a003c2c98f29127a173c0098837016e0cfc0ef808f01d102de39382ad127a173c0098e6b042a09dc033827f1bd6108428b83f109cd0136794804c816700ac22b405b8e4a1c8442a8fec80a700a40758105033e01f2024c6b71dc2396c7d040478a0e02da021c83b0ce2213c21d8727085e2332019c4d10002135a00cc4db0002139a007c05b00a6006400790d9030a00440928047006600bc0f1908d00be02cc2c4804310be03fc133816700920bbc46b40ff8826061403580ff087e09ac07d82c90962375a07fc85f067e2c2458986011d49003e0f1805300b60064846805f0166004c2c4806b02a23894021812509ee141c19f80010c4626d44d9800f12fa38b40c2861108ae37340ea80f9106e130413f816f01be25e4210400f936a26cc4868e2d042a3734007813d06ea04e202fc48909161e0a00cc0430506019c02f8019034a05440598013055a03fc6e6893f1282233c4de807d0a3214c4311831902c504b6141808480bf010c141805b00860bbc2c58053025a017c0ea8e25024a06940b78319127216440a88fd3219504b602d858b0032010c0d2815100a6242448788eb1c9623d44c48067010a01f4079852b0a5e075410e87d71c763734096404980a638940928591009207dc0ba401982f2019c00c41798506010a03ac44b0d4637643c1401980a604945ae8043034a014c00c82ed05de05e40ca86b100ea098401b82a10495065670381898a0e1d9a03ac17900320bb402182ef1e523a7c0928f2d067a01d400981a500b6054402990eb05463ea449f89410982132c46789bd00fa08240758005095212ac0fb87410aea19c40c281b7158905e600c82ed00860bbc794801320ad013600987e7133900660298507008606940298011091205e40098043034a016c0298e2500320cfc6e6893b1c9624344a3805f06f6075408286711e7100662c585891e521ab441b84d9009a1e4442982f900320a6c818832a82f3381c24a417191ea0596042852b00f905460298029005a423208cc4c10231016e00580530b3e0d54009805b000a42f4029805b09ee07e4225859f06aa078c3a88bfc80b707e4029859f06aa004c0b286c10d7a1a4c34681e30022016c24484a500023c0c00587f5106e03247078db1205d04b60218fd9067a386a08bc06b1be103263568fb281673c54029c12500a60c446dd805301923ca47ec833d1ea624ec48681170622049417382ed016638c40a840b381660324057805301923ca47ec833d1ea624ec4868117008600b46338170810f1adc39087250e4e215c04340b380a603247948fd9067a3d4c4a089bd127624344be82af022e0c4409282e705da02cc02184fd03c638c435b8eab02a21c8439288370e4e21540bb870d005a115c63384c103ae10cc24881791d06232c34986d90b2204b4047848282ef12242458f60822f045c05980430b121c3401481a502ee05a426c80ef1e3105de0218283034a00a40348e8d11de01f407784948193045c2c58117019200a4718804305de014c0a8890f11ea05dc1418f3c82ef014c0b8ce31089d054602f844e81930324059870c827738b44b0877b00820d9c7a940c981921d440f140c983c6010c17781170fae032208bc05312310326351858f02bd02ce0218f9d0002010c4b189c301921d3c7948e3b01660bbc414869f0ef21f4c3eb800b094e17b2064c9470002014c021828502760324414805300020abc7ec833d1ea625044de894700860a1409d80c902a220844b18311022e00b40b8845b08ba1224370810109ee058a0b8c589215a059208bc13b00a63f6419e8f53128226f40218285055e0004188814702c61c9c08b88551dde219a0b1c7230e42215435a86b71b89054633f86a10dbe1c840a3c4f71a5504ee0298fd9067a3d4c4a089bd00860a1415789a5128e1ca477c82070cfe1a6c3508e590e41045e4a388ef0002014c1888043024a3f64173833d05da032441088290d62045c7418671092a3b440148f3c822f104421981a106f50326188812505ce0bb47ec833d0086385c1be819b034a0684208810d03ae082a059c6a11e5238ec0d3807e8133021403e84c101d615e2043c671011901fe17787510192)) (q (ReplayFast.packedGroup 6 0x74c1578687208d01ce0f18121000e004c0b780150052044c42a835d12122bec15781f30925017600a80070e521a7c411805d006501c657d88d50d0e39a202ec2af1ea100ce0038729000200540b9804709121aea013c5d7137e04f200ec16f11c100560038013003a000400a80270dea1c0c38280190d7e00cc08080d30da209a416682d9096212f406d811b055e01cc08a8c5f01e237ec41281ae8067001c009801d0002005401387010dea00cc330850f00e215c2013c007002a00740f280130e5e00cc00c8661004e001428784bd00be0172013c01d000e004c013809d09fa012c04d409d83c6001c00e801503ca1cbc00c88551ade191c25e80b7055e01a406c81eb1375009e0038015003a079439780eb004e01ce003801d0e5e2154089806d89fa1c42013c1e301f212f4326809c803b00540038013004e00742af854d0201009e2a5855d02010076003801301fa009c157801c804f001c009801509be00cc33088691dad007600a84e1004e06ec03980070026137c41780330cc221a400e806d1ead007600981010e520072039c007002a0064260874f0ea6161c767406d800e004c00a84e10e52137c41780330cc221a43dd85a30c1a01b4039882710a2367c6c585c11b4d007600e84790b061834039882710a2367c75c8d9680e7004c1a384bf035a192c0cc840318e5009e003801301fa13dc0038013002a0064270882f0982215408981e300e601a401340738e5226ec0de40278d42215472382af0e52004c39180c31366070c0e289671e02209c0c54015800e0054039811300d2003c05e8f53127e2154157802701b207ac05240d98e5e13f439140bd817a003c0398007002601a4089833d1c760c4c17282eb024205fc1768adf022200b42c486da804f02f40078073000e004c03482af004e26d44d9890d1c5a3d4c13c833d06ca38ec18982eb00722b7a05ec073000e004c03482af017a3d4c19e8e3b0626036417540bd8016044c0038855127e250472389bd023602f439180eb0e4e1cbc43c411b89ee13f40dd40b583422792054c17f20c901c63e1807080e70054003801303c603f425e804b02ee3cc4039809b09ee00140bf8f61000e191c009802d0b12174c4bf898515f6173c722845a813701ac07184031ed101ce0bb864701f203ec0fe8183163207f4323872f000a064c05a8d50804f00540038013004e03f425e8177002a009c03580070026078c07e84bd0ae2012c08f864702fe16443dd8ccf005a16242e989851302173c4858611027a0bb40674027802a0a6400380130cc2044c1578069004e13dc27e81bb03c6050c0a3864b0306047c0e2811b11fe3fc40548073035a026c0f68ada8237112c0b34027800e004c00a829900d20abc089885502821c9c397872d0e62108406581431042046c392867f0d0a1a1c35c81e3023e071406188ff11fa399c76688dd1c5a009c02082450516250c12b81810fbe055c1918778823701a415781131376391c08d80c28283005403482af0226215439189bb1c8e030c05e80eb1e8e046e0e2800e802b000460080070026000407e811303c61ca442a801501d60644086811b037613dc388411b838a004c3258183055e2bcc2018ada802b0054350844b000e004c00080fd0226078c054811b014e007403180db005a264208dc19b000e004c07e811303c61984434801701b63d5c7988121007223642d1890f1d46173c7838df7036206a4244860d0a06040200ac0070026000407e827f002903f603585071b92375c201810a802b0abc35081e3000e004c394800110aa00544138ef9134a26a47568afb1c9625f448689f70e4613dc08081bb091237dc07e810d0c96106c45140158226001c009811f008201a400a893e821f1304393808c818f006464e400790ce001c3f781e3097a167400585eb093a379c27e8512800f078c35f886510ce21540bf80070ae23d5c15881130396031c71d810f060218a463f858b15b1043e0bf81cb056204842a8891b122e399c471890b12a20f741ef810f027a04dc1ad81d0821f000c01680291caa030a063c01f039604841768e410aa2399c4a883df067a0dca003c1e302fe0484430886510ce1f043e280c70096001c2448005021e00b42c4811b00021a8422d82ad12c625b472588eb027a04e4176819b0282019c226414180d6372407180d71c7e0b9432b841e82371624016848903c605fc090804d0c2223844b6894505de23ac4c0886b02362d0a087c1e302fe1afc0238001009a39c42c58025021e1a6436c89951dad043e156804b03c60484175846700460cf4031806b04fa00a449d890d027900960f18121004a006c01a8467027a0ab403389091c9630a413e4007818e1f143e081e302fe048435f886700220544003804d1ce23d842c58175021e04f44848e4b0c060cb4175410f85da180c17340c78f8a1f042c881e302fe048443381130396069c48d8917127a238c48581790346031c08982b103c605fc09086bf0906043c00b80011c0a072409e8141000600a40cd8ff1003239ca0e4c01f1e2d068e24a819789fa27aa0bcc86703c604840bf81a7122e242c48d85cf0396044c00381790912024c30886a10099001e0f181210d7e00b4432886709ee00140d1858902fe065c2c887bb036e04f4003858902a2017c02682ef1a6221ac3b48d32836f) (q (ReplayFast.packedGroup 6 0xbbc03f80b11386272c001802d1c9602cc0568f1b06021a4402a40ab801e0274024803f0b2605fc09089290b1200b435081af1e520bdc1a2907d05ca006c010830102ba3c3c48d819b0b9e24f422e84c1015606d613f8040835f0274024892902e7003c0168589089600fc0bf812100d2124c14281eb121224fc01c8655027902760078049007e164c0bf812109c23d8403480bd005a0444487891b007204f4784815d03360bb40a1810d06020bbc02c8f2905cd0126007803f0b2605fc090802900ca012400983050aa2246c48b891f127a23d4485896113b602740d78f0f027a05cc0cd819f034a0bb43a887d70876255c6f683ae835f00a405e81d1098206b60d28e0082e7003c014803f02423c3c09e819b033e0694176883b131d027600783050b2601343b080878d0e38ca024c00f035a0364014803f0b2605fc090810101a6021c3a887d70d3e162c024809d085a02c41768173030e04e44848e4b09fd05ce007817f024220c44208ded13863a8c0ae85030a0a0c0476b8bf08163003c09081730279027600780290242069410c8f410271021e0d68087068a02c4721809c8163003c06c80d3005200fc2c9817f02423ca417b82e50602057478789771236066c215899f075e3b8441d4087801e036435880d3035a00a42c9817f024206941448087026e070423682ed1e52130400d82e9067a044a043c00f00ca00fc484890f010e3a8c47a8159016201f20d6c0d91721028e051800e81b3003c032803f02fe048406c83050aa2044448d40d9801e16242258065005200fc2c9817f02421d8424980d9122e24244e182ed1e12057401c8301033606941a2842b05ca0ebc3a78f2910421f5c32d4169806a05a20c5c58b012d04ce0338029106a0014099810501ca419c15a818b138242220d4c0290b1240820c2c73d119505d62c590d3137e176a091c19f030a02f423590730062048c08e410581d604140f88175030a067c21090a10271021e0328909121e2bec47a808500fa130407580ed010d037606e872480e3164418080708347070c0ed82af00d2010401f8e36833307ac49941918d6e1d44007803f0896048401680691c11062e15a82b304e5061e0cd81a5068a0eba0c1c30f05c5055e03280ef02fe162c090802905de06941ae802720e623ac29389890ba9022e077808a828305040ab87ac8303167435f8e3b0112013c00987ee82f339c424c86d482eb395c2b5810082e723ac4e6877c82d3129c7cb41678e4e3a9c39d413f8242069409f41578fa617a20a8c44b036905160008144829302d4633407f8d3e01fa0a3cff11b91014e0298dc8827f00b409f412385b2048a0a0c52d0b3904d60d28bf482630004861412f8d6e3e8208dc03f1e0d046681e8dc8822b00fc6134113850e3ea207ec02916bd03c635b89c480c3132c03040c590760312074c6b710be376c4da86e30896003c4c689c50b260c143d687d30b22379c2f440e78606003a06dc0ef0a65034e27e81468197046410240bd8b1205a204ec5891c09026e71d87ce8113001c3ae4071800e3992036c0071b89017600387c8809f001c3e3404582921522019c12b17650056007812100520054089809b1ce206940148f1901de125470f40158242069401482ed000e0a0c03380150d7e12f4023817f0c8e04dc48788eb11ea2624042807d0a5604d43a98313011100560908029000e1afc25e857102fe162402f8591003a009c3a987d31c21001e00380130cc2005435f81e300ba1d4c04e8029024205fc02281a500661ab4027828305da04dc4848e4b008213347378571031e1b643dd80e68067005402281a503c600a404e800710aa1ca441382890066044c032806d10561bbc34d86a100c101b60008121002626944d48071121a00e40a3404f802a01140d281e3013a05fc090802900ba1d4c35f800700261ab4027893b121a00e45ad8c9f07ee1be44dc404f802a01141418067000e004c02e875304f60c4c19e82e4808b078c02e8015000e004c03680bd0226019406986ad106a04cc17b80cf0f761fa47ab8017008a013c4e0824b04e61cfc21480cb075a13643ab81eb127d036601485890056242409e40d3802a02f4032811300da078c04e817f024200a402e8753000e004c42a872901a612540a3810100e224244d280db01b20bb409e813702d2066c0cf882f0a9a10ac12140db8eae0abc58040d98d620194090802901b61c7433f868712ca23f406c40db8d62048401489b5137603a4723868301b3303c21580d903362d6c030902a81b30ebc1d5882104fe1baa069c015017a0194014809d00ba1d4c00380130b12132c350845d12c6392c11c812e817b01b400a800702e6011c24481870ae21eec02e875303bd01b602e8753000220d403685710f761c4a036c007002a2154089806c816f20d426586a12055027600380130b3a1afc02e87530fd60c4c3e640738fba162c5a0406d8e5e03bc036402b889600ac46a405d80ba15c42c88007097a1f740f18015002600a40b781210b1605fc1ae802711d612244c481730c8e175202ec05d03c60054003801302260194039872f005205bc090809d06ba24244878e4b14320444098906100363e5a04ec113000e004c00a80db003e382c830809b8896074a039c01500ca044c003801303c62154014812100e6036c00f90610506) (ReplayFast.packedGroup 6 0x59c39288570189002626c88468007000c000800f0006021c00487d70ea200bc2c981770dee25fc5ba80f08007000c0c48080810f003c00487d70006164c01480230002003c2c9800300121f5c3a8802f0052008c009812100c621ac04386f702ea10ec10d4087801e164c244809f1f7603c2017c0870002003c0438003005e01ac00487d70b2605dc37b89850b9e18440294087805e000c040805f024a01d2040c00f00121f5c00185930dee26142e78611008d01d6244805f1ec100be0178001001e00bc01480090b161f5c3a8859302fe048403180750dee009c0ba897f13020bb42158b75121604e40c3812f10d501d6007859300121f5c017806302fe00a42c587510242122435b809f00ea0c0471989d713b227444cf862701662584755813905da37b4216818680eb003c017800302fe122404f86b70012164c3eb8063068a00ec014858b01920bb41ae81b9121223ac2168b7513123a6c040885503b61022031c00f00ce00a42c5817f02420bbc0d2828306ba009c0b8890e8077003c0bf805f098a05b2017c00f005200243eb80030b26008e023800f00be01d476986f68013008c0268001001e0024011804d060a000c03180468013008c026800301fe00a40d28009067e0242004c00f0046013400180ff0512069401483050b2605fc0048f0f0b12011a004c003001206540234023805e00040118f54805f008c017803b1e520d1417b907d05ca02b41808063801e000c6e4859302fe1624016850700be1a8422d896302163a8c0e1815a8077003c01780230006164c01d8047001e05fc02f820280771f4c3ec8210805f008c001802f053237242708e4313bd00be0078023106a000c090802900ce012c02385070b123ca41a282f720fa0b94010810501c20ff407140238076000401d8003004600bc035805389ce0ca2017c00f1e52000c2c9817f005206941418067005e014c031808f002202f458b8ae108f61bf464f4063801e1ab40bf81212106267470c88eb10ae1cbc3ec8647104227ec44f4053801e00a40bf81210272243c47588f5131202140c6807c805f003c03380290d5a0484244809f02ca23bc4798afb121a3aac41b8b5a8047003c01d8f290006164c2c4802d00be014c035806301f2076c025810b013a037c002802307e632a2011c00f000600ec02f80530b263ca42c4802d00c603e40ed806b0096037c15982b5054a042c28680050a1613dc356817f0242021c1ff809300463cb4174802f004e383c3e987d90d7a1b52049cf29025604a40498f2f0dae207a04ec00f0602000c0ed80f900d63ca42c9817f0242012c08580df09ee142c002850d054a021c1a883fb01260b9c17680270f3e2c7a049ced7036213a402c4087801e1adc794859302fe048417582e5025604a41768f2f027a009c48487d30fb22bec02d40639dea26fc0a44053801e06940d48889007100ee0018f290076011c00780030b1200b4283805f0d42116c4b688eb0072052402581a50093076c82a403b8006011c0078f290006164c01d804b0f06141c24f84a1009201ac6e48117013a038c15a82b307fa03d2024c00f02fe019c0d28283007224244878ea31c9623d40ad827900a63d9a01dc00f0602000c02f8f290b2600ec024806300ce13840438093000a02766e4810b07f2375a049c0030f05021e0078dc9005a05fc17582e500360bb409a8ceb0a0e01ee0e1810a80773ca401d87830a0e127c250807b00d6372408b80e3056a0acc1fc80f480f7003c28380090076069414180391212243c72588f504f209ec02982a5067a3b9c0714003801e164c0bf8121007e000c03d83050396154448d8ea311c625fc04387d70b16175c2ea851b13d5021e000804c80f7003c01f859302fe0484043848901261d443eb858b0bae25fc4c08ea316ea3c240ae81590602070c04e8345085601ea04ec58b05de04ea049c0030002003c2c98003010e023c0f78003013a024c386405b8866016a04ec0ef0139021e0018001001e02ac3eb8751000600fc2c9817f024201a4060834501b200a4058830102ba246c48f862513b6021a06cc00f02ee3d8401686a302a102c600780690b161f5c3a8803f02fe048401480d901920bb409e80b111be2422064ce7120920b8a060c00f05de055c0bb896f1ec102ae0018001001e00fc2c9817f02421ab4055815d1236245c48f80550ec2276c34386890f621f4c3ec823a8157000c1808f2901263d840778f3b013b00a47bd4093801e01a4001803f09160122001c00f007e164c0018489015602740e5804d092a1a8404940ab801e000c24485930fae049c37b409d801e000c244803f0b2605fc090809d0156057448d85cf092a162406040ab813a0c047948f3b000605cc24a409d801e01a40018489007e1254024c00f0b2605fc0908589005a04444878985027a175c17687d30fb20322001c00f0b2605fc0908003060a154448f89db00921d440784049801e0124001830502fe04842a8891b1cce254448b890b127a072c00989290b1200b401c813d03360bb404e8957107606d41d9409d801e0c141b5836110be0f6202ac00f007e04843298f608007003c01f859302fe048405580030602057448f89db0d6e38ca001c0ab013a01240018055015a3c6c348908680ab0274055869f0321000e007858b0d3e1f5c3a8859302fe)))) (q (q (ReplayFast.packedGroup 6 0xc0048029001605bc34f88290626008e001800f1c761afc0c0805d0b160d743e980159e821e02005c003001200a40d28313002a000c00787530512069435f818100ba01b40bf8729104e002a00ac00306261d4c04d82e7067a044c26084cb1371002e007802902420bb43c3813700c2243c75686ee80130024001800f1c760c4c01486bf0302022402e817f0b1616443e980a300c6008a004c0030d5a1d4c26683130d7e02246ff806d0b4e168c36c80151e5e1e42003c00700070024005800300021272004c00900560132004c0090057002c24480031e06379a004c07f0012002c002804b00560124001849d0d5a215c3978f55001e002c001849d0c9a05ec6f3802d000a002409081a108363ca44fc8095043e03ac03d402b80fe1ab47aa800f0016000c24e872f10ae1adc6f384c500ce00b40028489001204840d2828300de3ca47d5904711de23cc47c88f10d4a1a7415282a9054e2bec725802b12fa24344fd80db1d5609ec01e845700b6068c27c84fb067a0d0c1a0858d0b0a0c342f8802111ca3cb407384190fb605f4197400b8012002c017c0010f05002e0058009002213dc02687510a7a003c005804d0ea20c14004801109ee1adc090802910be01e431180e9136a263448680f10f5a05343b5876d0279002e02180010066010c004801109ee1adc0018f610896015c3a886a300160bb41778299005e21ac0a28212805f402c755400b801e00cc7b080570b1e00b400480030016048403e87d5005e04f40a5890880fb163c351875102bd015e35690d100120044286850b009600cc7b0802d008613dc00189b10d5a0024001800b1d56215c39789b515f624344f88f2900b603e402b8081010a3ca403e4085801638a2040c3e71c5101f61f083ef01260baa02dc00f024205ec0d0841b0c9a431202bc06b1db500ce02180010086002400886b70006019c285850d00b61d440408085085a21ac57480871ce2281403e83010066070426080fd00ae03dc47785910fa63e92019ce7108da070400d84e3097e00cc306407d801e39c41a2802900220484046819f02f601f4479890d026e41245f8407d833e03cc033802901fa01f4260864304fe006c4e9870e811b0d1400581db080a03442314087805213140df4085801e020402d87510012004427b806700861adc09087d51d56215c4da898d20b21eb42c88155060214747fb868d0d2a41248434081801e016c00480110a1a142c02580290086000c0058121034a0bbc0408ae9010a243409f81371ce205ec23681c100ae03dc219801b006e00c427185990ffe1ff4231860d05fe040c1a78182810b0a0c0d28067005223cc49d806f00fa09e426280eb01e60a947388a0502d5020600787510012004427b86b702421f547558857136a263448690590f5a053c09b405b80b601fe41b80030fea0ea202dc04300b6002400884f700ce00a475589bb119e03f4037883508560d14040406f80ce00a40d2812c80b7130426290c0808700243c1402f801e05ec717400980d2003c004803f000601bc244802f1bce010c02d804c80df01bc000807e80df003c0378009010a0aac3a881cb007e000c005808d11fe26d40a380c31e3e13dc7f940858012004c001816080df01fc0048003010a021c3a8800f00fe00240e5803f0562023447f89b51fd201ba046c00f0012217c35b8305000626340a040878026021a042c00f00fe00241828ea31e420212043c7f5019623bc10880290359021600782b1039600fc57d88db00df01bc78f80b909ee03ac098407f801e002401f807f1ec207ac4dd810680ff003c004803f024200a403cc04d0ea21adc42f809f200a1a0c0744043801e0484225802d0e6a2bfa004c0090002010a02dc00f0242112c01687350c21010e007805b0ea201a403c803f0d6e010c386405b801e01a403c8009007e000c090870d089600b40f588dd137623fc00780690d6e13f41578eab022a1fd441b805a80f3003c00480ef00ca00a401f80030016048435b84fd00020abc131880b02c63b2c393872f050626f4435842d01b900be001849c8013003c35b80090ea200fc001802f00d2010c149402f801e000c24e802f020213dc35b80090ea200fc005802900ca0abc0218b91050e01e427f8163085a24fc4a080eb01da391c46789bd01861c840e18727047e066c04c40338b3200ca03cc00f00ca1adc3a8803f0faa3b8442b89b5137626cc4c68e4712ce41643d687e11f82054c03c80ba805f003c08084f70d6e00243a8803f000600bc03f8069008605a203fcf8f193601fa021c00f08961a8c0cc402f801600a403281a5055e2864141893f1282233c4de865901310026034800f0006127408084f7005e0024337802d089600fc090808505ee41f4794834505ca0c0405f8965137a245c7908042810b003c00180090cde00bc016844b0a0100be0078003001219bc016844b007e048403488dd11fe26d4005849d001e01a427086b7013e0abc0b38119011900260078003093a00240658065007e040427b8651005e0d142158043137626cc46789671c9a00a405b808185ee061c85783ac80871adc77087f5008500be0078003019600a409081a50512021447788f915f6237c4d78ee10de21bb43fa882117e500260078003093a00fc032800903d626ec22580290242027c35b82af03a6) (q (ReplayFast.packedGroup 5 0x24001802109ee00440bf811f00be00743568589093e12840994021801e002c0bf85890a0e2cc200fc0091761006600482f70045002e00181810006003c71d817f02421afc00c800b123624f44718021003e00ac00781cb007e065a015c003001e00d415581cb0d7e00fc26d806913d601040a38e5d04fe078200fc0030012003c010812102fe38ec35f80190016245c485891b11c624f42e780270b1600b4351845d0c220d744f384c10912122c176895705d2007c02c848309ee372a010c00f000604840bf8e3b0d7e006400589171216246c75688e3004e162c01f802900420d7409c90d305da00ac24a800f0012004c21d819b00ca072c01f82b10172030c075807709ee027c098887080570194155802a8017003c001800a8043003c2258761122d0066001800f00121afc013817f024241841898345011205bc00f80210b2200cc48b890b06ba00a40168019199d00ce0078009000e00fc08d8159085639e2013c00900060bdc01180130fce0142011c0090006417a005c55100e2069a004c02700660bbc011800900d6002c00c83288017003c0bf812100be2382004c0230066002c0048001092a031a004c00f0012072c01f8023067e029427e81088017003c001817f05de0484004802d0d4623841ae8489121e06dc02a85bb1052002a019c003030200240268001004602bc004804d0002008c001800f0012013435080130fce1d4c35f806d009e0c042c880331b92141c06b40338006003c2c4802d00120134350817f0242004c0d3819d12363a8c08686710b9e0ddc087845c8057022c0074023801e000c0048de112762434011802905de0d740c0402380060604001800f00520694004804d0002004c3f38e3b02fe1afc036804f067e42e4180859109960a5c02340158006168c2d3860c8013000c0c080150002008c023800f0046005400080090d42162402f802d08b625b447580b50096141c02440238006003c0038e3b062600540008009007e00ac2c5816f0d3e20a401184db15be034c175833d1ea604241428069055e24ec0e286c51d9a1c9c1b78780804700b4011402b802a000400480af02e60052013c0030301005600180150301006e001800f024205fc0b7802d003a0d74244805f00aa243a00ac003001e006c004812102fe00540358075003a014a00dc0030626133400480150006003c03a806b02fe04843568e3b0d7e15c40c78789009637fc02e85910dae1b643e9834b0c1a00b42c484e9004e175c176898105ce242c00d813500710056004870d001e01a401f817f024200b42c481eb022224fc4878f5300820d7c09e400b801e162c00a835c8013) (ReplayFast.packedGroup 4 0x5c0bf811f0052019c2b88591003e39c4006819f0c9203cc2f78011031621ac09c907311d613044c481230912174a008c72f03fa2d3416c874b04e20472006c00f0016001c0048003023e00a403385710b22005c0bf842b001a062c43580150022122404788cd0c8a174c4c0890b027a0bb40b780ce802b002c0048003000e21ac0ed842b0ae22774285802101a21c5420683470f7e005433488cc8043000c0058009000e003c285886b03b610ac2b885910096063c4ee80230cd200541ab834703563b6406f83b108120bb4152827f060202cc83a400d8006003c00580090856007c73885710b221e2400b817f13ba191c39780210022023c0158193005a079c006884500e636b2016c007110e344a015c00b03b60acc08180e48043001c001800b0012076c21585710a160014010802301a21c541a3801503661f92011c003001600242b886cd047e06cc00a4021808a070200fc009001e000c00585710b2200a400b817f023e017c2c4801d007606a435687d312da02847a74017801e002c004802100d601d46e4829903ba050c270801f01aa029c325819b002e00e479888eb131202a2010c00b008e0024005800f0006047c2b885910d7e05fc02f8589003a00840e181db1c0624244758ea31312056c2e983010c9601b2010c00f0016))) (q (ReplayFast.packedGroup 3 0x25b44a28ea311d6260401c86bf0ae2012c2c886f701521f4c322805d0602056c0e181c701064152009c00b000612f4005800f004e003400180090022001c009817f0b161afc017857110d638ec7928037006200943df8179002b1e5421c81848027002c00184bd004e002c007805f0b0e05fc58a401180260036001800b097a002c0068125001e002c0048003001a00bc244817f023e007400c400d8016000c25e800b001a01ac029800f000605fc00b800d0022005400d8096802b00240058649053201d439781fd169a2c64368819304d203ec25884e701a900460058009001a10ac0ed9094801b003c00180090016) (q (ReplayFast.packedGroup 1 0x21ac35f8571093612642c8808f00ba0c2c18b89c1002a0024066400d800a12540094005804e000c007800b002200340bf8013091200143088e3b12c6) (ReplayFast.packedGroup 0 0xb000612f40098005001a00040058003001200440038e3b1ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529095 : (runProg 6 (evenMask 217) (s529095,get4 s529095 0) p529095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h25 h35 h55 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u89 := (R Z5879 u25 25)
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3099,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,(R Z4103 u76 76),Z782,Z782⟩,⟨Z1598,Z5365,Z1598,Z1598⟩,(R u109 Z2321 109)⟩,⟨⟨Z270,Z3268,Z270,Z270⟩,⟨(R u21 Z1080 21),Z4854,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5517,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u49 Z2492 49)⟩,⟨⟨Z386,Z3386,Z386,Z386⟩,⟨Z1341,(R (R Z4984 u76 76) u106 106),Z1341,Z1341⟩,⟨(R u55 Z1997 55),Z5729,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2772⟩,⟨⟨Z571,Z3726,Z571,Z571⟩,⟨Z1525,(R Z5158 u106 106),Z1525,Z1525⟩,⟨(R u109 Z2128 109),(R Z5842 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3158,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z801,Z4603,Z801,Z801⟩,⟨Z1630,Z5415,Z1630,Z1630⟩,(R u109 Z2365 109)⟩,⟨⟨Z291,Z3286,Z291,Z291⟩,⟨(R Z1126 u85 85),Z4881,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u99 Z1851 99),Z5602,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3439,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1392,(R Z5021 u76 76),Z1392,Z1392⟩,⟨Z2038,(R Z5754 u106 106),Z2038,Z2038⟩,(R u55 (R Z2810 u53 53) 55)⟩,⟨⟨(R u10 Z683 10),Z3773,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1542,Z5214,Z1542,Z1542⟩,⟨Z2225,Z5865,Z2225,Z2225⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3200,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z828 u76 76),Z4753,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1654,Z5460,Z1654,Z1654⟩,(R u109 Z2424 109)⟩,⟨⟨Z325,Z3307,Z325,Z325⟩,⟨(R u20 Z1193 20),Z4902,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1924,(R Z5636 u106 106),Z1924,Z1924⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u10 Z485 10),Z3525,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u21 Z1455 21),(R (R Z5039 u76 76) u106 106),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2054,Z5790,Z2054,Z2054⟩,Z2886⟩,⟨⟨(R Z723 u74 74),Z3830,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1559,Z5265,Z1559,Z1559⟩,⟨Z2254,Z5888,Z2254,Z2254⟩,Z3037⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3238,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1012 84),Z4804,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1751,Z5487,Z1751,Z1751⟩,Z2470⟩,⟨⟨Z348,Z3323,Z348,Z348⟩,⟨(R u89 Z1273 89),(R Z4942 u76 76),(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,Z2748⟩,⟨⟨Z538,Z3620,Z538,Z538⟩,⟨Z1506,Z5078,Z1506,Z1506⟩,⟨Z2070,(R Z5819 u106 106),Z2070,Z2070⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z761,Z3861,Z761,Z761⟩,⟨Z1581,Z5311,Z1581,Z1581⟩,Z2276,Z3076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3103,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z786,Z4171,Z786,Z786⟩,⟨Z1602,Z5369,Z1602,Z1602⟩,(R u109 Z2326 109)⟩,⟨⟨Z275,Z3272,Z275,Z275⟩,⟨Z1096,Z4859,Z1096,Z1096⟩,⟨Z1818,(R Z5559 u106 106),Z1818,Z1818⟩,(R u49 Z2502 49)⟩,⟨⟨Z390,Z3412,Z390,Z390⟩,⟨(R u89 Z1370 89),(R Z4991 u76 76),(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2012,(R Z5734 u106 106),Z2012,Z2012⟩,Z2782⟩,⟨⟨(R u45 Z622 45),Z3732,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1529,(R Z5174 u106 106),Z1529,Z1529⟩,⟨(R u10 Z2151 10),(R Z5847 u106 106),(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3176,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z807,Z4679,Z807,Z807⟩,⟨Z1634,Z5437,Z1634,Z1634⟩,(R u45 Z2385 45)⟩,⟨⟨Z297,Z3292,Z297,Z297⟩,⟨(R u55 (R u21 Z1142 21) 55),(R Z4885 u106 106),(R u55 (R u21 Z1142 21) 55),(R u55 (R u21 Z1142 21) 55)⟩,⟨Z1856,(R Z5610 u106 106),Z1856,Z1856⟩,(R u113 Z2550 113)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3470,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u20 Z1405 20),(R Z5025 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2042,Z5758,Z2042,Z2042⟩,(R u55 Z2842 55)⟩,⟨⟨Z699,Z3813,Z699,Z699⟩,⟨Z1546,Z5218,Z1546,Z1546⟩,⟨(R u99 Z2233 99),Z5870,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z923 84),Z4764,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1658,Z5464,Z1658,Z1658⟩,Z2453⟩,⟨⟨Z331,Z3311,Z331,Z331⟩,⟨(R u84 Z1213 84),(R Z4912 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1940,Z5641,Z1940,Z1940⟩,(R u84 Z2661 84)⟩,⟨⟨Z519,Z3601,Z519,Z519⟩,⟨Z1477,(R Z5043 u76 76),Z1477,Z1477⟩,⟨Z2058,(R Z5798 u106 106),Z2058,Z2058⟩,(R Z2890 u119 119)⟩,⟨⟨Z732,Z3847,Z732,Z732⟩,⟨Z1563,Z5272,Z1563,Z1563⟩,Z2259,Z3047⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3250,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1017 84),Z4808,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z5492 u106 106),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2477⟩,⟨⟨Z352,Z3327,Z352,Z352⟩,⟨(R u89 (R Z1286 u81 81) 89),(R Z4946 u76 76),(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,⟨Z1970,Z5704,Z1970,Z1970⟩,(R Z2755 u53 53)⟩,⟨⟨Z555,Z3637,Z555,Z555⟩,⟨Z1511,(R Z5095 u106 106),Z1511,Z1511⟩,⟨Z2074,Z5824,Z2074,Z2074⟩,Z2959⟩,⟨⟨Z770,Z3875,Z770,Z770⟩,⟨Z1585,Z5319,Z1585,Z1585⟩,(R (R Z2292 u76 76) u106 106),Z3080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3137 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z791,Z4235,Z791,Z791⟩,⟨Z1606,Z5386,Z1606,Z1606⟩,(R u45 Z2331 45)⟩,⟨⟨Z282,Z3277,Z282,Z282⟩,⟨Z1118,Z4871,Z1118,Z1118⟩,⟨(R Z1843 u35 35),Z5573,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2508 113)⟩,⟨⟨Z397,Z3418,Z397,Z397⟩,⟨(R u89 Z1379 89),(R Z5007 u76 76),(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,Z2786⟩,⟨⟨(R u109 Z654 109),Z3758,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1533,Z5187,Z1533,Z1533⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3188,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z817,(R Z4742 u76 76),Z817,Z817⟩,⟨Z1641,Z5450,Z1641,Z1641⟩,(R u109 Z2410 109)⟩,⟨⟨Z308,Z3297,Z308,Z308⟩,⟨(R u55 Z1149 55),Z4890,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1870,Z5621,Z1870,Z1870⟩,(R u113 Z2556 113)⟩,⟨⟨(R u10 Z471 10),Z3475,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u84 Z1422 84),(R (R Z5029 u76 76) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2046,(R Z5771 u106 106),Z2046,Z2046⟩,(R u55 Z2849 55)⟩,⟨⟨Z712,Z3818,Z712,Z712⟩,⟨Z1550,(R Z5240 u106 106),Z1550,Z1550⟩,⟨Z2243,Z5876,Z2243,Z2243⟩,Z3023⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3208,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z969 84),Z4787,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1723,Z5477,Z1723,Z1723⟩,Z2457⟩,⟨⟨Z336,Z3315,Z336,Z336⟩,⟨(R u84 Z1220 84),(R Z4916 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1954,Z5646,Z1954,Z1954⟩,(R u84 Z2673 84)⟩,⟨⟨Z529,Z3609,Z529,Z529⟩,⟨(R u89 Z1486 89),(R Z5051 u76 76),(R u89 Z1486 89),(R u89 Z1486 89)⟩,⟨Z2062,Z5807,Z2062,Z2062⟩,(R u49 Z2895 49)⟩,⟨⟨Z752,Z3852,Z752,Z752⟩,⟨Z1572,Z5288,Z1572,Z1572⟩,Z2263,Z3051⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3260,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1021 84),Z4812,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1796 99),Z5498,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2481⟩,⟨⟨Z362,Z3373,Z362,Z362⟩,⟨(R u89 Z1315 89),(R (R Z4959 u76 76) u106 106),(R u89 Z1315 89),(R u89 Z1315 89)⟩,⟨Z1974,Z5716,Z1974,Z1974⟩,(R Z2759 u53 53)⟩,⟨⟨(R Z560 u76 76),Z3689,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1515,Z5101,Z1515,Z1515⟩,⟨Z2078,Z5829,Z2078,Z2078⟩,Z2963⟩,⟨⟨Z774,Z3887,Z774,Z774⟩,⟨Z1589,Z5327,Z1589,Z1589⟩,(R u45 Z2312 45),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3145 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z796,Z4339,Z796,Z796⟩,⟨Z1619,Z5404,Z1619,Z1619⟩,(R u109 Z2358 109)⟩,⟨⟨Z286,Z3281,Z286,Z286⟩,⟨Z1122,(R Z4876 u106 106),Z1122,Z1122⟩,⟨(R u99 Z1847 99),Z5585,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z403,Z3425,Z403,Z403⟩,⟨(R u89 Z1383 89),(R Z5016 u76 76),(R u89 Z1383 89),(R u89 Z1383 89)⟩,⟨Z2034,Z5749,Z2034,Z2034⟩,(R u55 Z2805 55)⟩,⟨⟨Z665,Z3765,Z665,Z665⟩,⟨Z1537,Z5199,Z1537,Z1537⟩,⟨(R u99 Z2217 99),Z5859,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3002⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3196,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z824 u76 76),(R Z4746 u76 76),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1647,Z5455,Z1647,Z1647⟩,(R u109 Z2420 109)⟩,⟨⟨Z321,Z3302,Z321,Z321⟩,⟨(R (R Z1178 u85 85) u119 119),Z4897,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R u109 Z1911 109),(R Z5632 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨(R u10 Z481 10),Z3519,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u84 Z1435 84),(R Z5034 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2050,Z5784,Z2050,Z2050⟩,Z2878⟩,⟨⟨(R Z719 u74 74),Z3823,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1554,Z5259,Z1554,Z1554⟩,⟨Z2249,Z5882,Z2249,Z2249⟩,Z3029⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3218,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1007 84),Z4794,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1735,Z5483,Z1735,Z1735⟩,Z2461⟩,⟨⟨Z343,Z3319,Z343,Z343⟩,⟨(R u84 Z1227 84),(R (R Z4930 u76 76) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1962,Z5652,Z1962,Z1962⟩,(R u113 Z2713 113)⟩,⟨⟨Z534,Z3614,Z534,Z534⟩,⟨Z1502,Z5058,Z1502,Z1502⟩,⟨Z2066,Z5814,Z2066,Z2066⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z757,Z3856,Z757,Z757⟩,⟨Z1576,Z5303,Z1576,Z1576⟩,Z2267,Z3058⟩⟩,⟨⟨⟨Z263,Z3264,Z263,Z263⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z4849,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨(R u99 Z1800 99),Z5505,(R u99 Z1800 99),(R u99 Z1800 99)⟩,Z2485⟩,⟨⟨Z381,Z3380,Z381,Z381⟩,⟨(R u89 Z1323 89),(R Z4965 u76 76),(R u89 Z1323 89),(R u89 Z1323 89)⟩,⟨(R u55 Z1980 55),(R Z5725 u106 106),(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z2768⟩,⟨⟨Z564,Z3694,Z564,Z564⟩,⟨Z1520,Z5144,Z1520,Z1520⟩,⟨Z2082,Z5837,Z2082,Z2082⟩,Z2968⟩,⟨⟨Z778,Z3891,Z778,Z778⟩,⟨Z1593,Z5348,Z1593,Z1593⟩,(R u109 Z2316 109),Z3092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3100,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,(R Z4107 u76 76),Z783,Z783⟩,⟨Z1599,(R Z5366 u106 106),Z1599,Z1599⟩,(R u109 Z2322 109)⟩,⟨⟨Z271,Z3269,Z271,Z271⟩,⟨(R u21 Z1084 21),Z4855,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5540,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u49 Z2493 49)⟩,⟨⟨Z387,Z3388,Z387,Z387⟩,⟨Z1351,(R Z4985 u76 76),Z1351,Z1351⟩,⟨(R u99 Z2004 99),Z5730,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2774⟩,⟨⟨Z572,Z3727,Z572,Z572⟩,⟨Z1526,Z5161,Z1526,Z1526⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5843 u106 106),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2976⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3169,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z802,Z4607,Z802,Z802⟩,⟨Z1631,Z5416,Z1631,Z1631⟩,(R Z2381 u106 106)⟩,⟨⟨Z294,Z3288,Z294,Z294⟩,⟨(R Z1127 u85 85),Z4882,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u99 Z1852 99),Z5603,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z443 65),Z3456,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u20 Z1396 20),(R (R Z5022 u76 76) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2039,Z5755,Z2039,Z2039⟩,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨Z685,Z3774,Z685,Z685⟩,⟨Z1543,(R Z5215 u106 106),Z1543,Z1543⟩,⟨(R u99 Z2229 99),Z5867,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3201,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z829 u76 76),Z4759,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1655,Z5461,Z1655,Z1655⟩,Z2433⟩,⟨⟨Z326,Z3308,Z326,Z326⟩,⟨(R u20 Z1199 20),(R Z4904 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1936,Z5638,Z1936,Z1936⟩,(R u20 Z2646 20)⟩,⟨⟨Z512,Z3530,Z512,Z512⟩,⟨(R u21 Z1456 21),(R (R Z5040 u76 76) u106 106),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2055,Z5792,Z2055,Z2055⟩,(R Z2887 u119 119)⟩,⟨⟨Z724,Z3842,Z724,Z724⟩,⟨Z1560,Z5266,Z1560,Z1560⟩,⟨Z2255,Z5889,Z2255,Z2255⟩,Z3042⟩⟩,⟨⟨⟨Z194,Z3241,Z194,Z194⟩,⟨(R u84 Z1013 84),Z4805,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1754,(R Z5488 u106 106),Z1754,Z1754⟩,Z2472⟩,⟨⟨Z349,Z3324,Z349,Z349⟩,⟨(R u89 (R Z1282 u81 81) 89),(R Z4943 u76 76),(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,⟨Z1967,Z5662,Z1967,Z1967⟩,Z2750⟩,⟨⟨Z550,Z3632,Z550,Z550⟩,⟨Z1507,Z5080,Z1507,Z1507⟩,⟨Z2071,(R Z5820 u106 106),Z2071,Z2071⟩,Z2946⟩,⟨⟨Z764,Z3866,Z764,Z764⟩,⟨Z1582,Z5315,Z1582,Z1582⟩,Z2285,Z3077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3104,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,Z4175,Z787,Z787⟩,⟨Z1603,Z5370,Z1603,Z1603⟩,(R u109 Z2327 109)⟩,⟨⟨Z276,Z3274,Z276,Z276⟩,⟨Z1102,Z4864,Z1102,Z1102⟩,⟨Z1829,Z5560,Z1829,Z1829⟩,(R (R u49 (R Z2505 u17 17) 49) u53 53)⟩,⟨⟨Z393,Z3413,Z393,Z393⟩,⟨(R u89 Z1371 89),(R Z5002 u76 76),(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨(R u99 Z2016 99),(R Z5737 u106 106),(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2783⟩,⟨⟨(R u45 Z634 45),Z3733,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1530,(R Z5175 u106 106),Z1530,Z1530⟩,⟨(R u10 Z2152 10),(R Z5848 u106 106),(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3179,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z4719,Z811,Z811⟩,⟨Z1635,Z5438,Z1635,Z1635⟩,(R u45 Z2393 45)⟩,⟨⟨Z298,Z3293,Z298,Z298⟩,⟨(R u21 Z1143 21),(R Z4886 u106 106),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1857,Z5616,Z1857,Z1857⟩,(R u113 Z2551 113)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3471,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u20 Z1411 20),(R Z5026 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2043,(R Z5761 u106 106),Z2043,Z2043⟩,(R u55 Z2843 55)⟩,⟨⟨Z700,Z3814,Z700,Z700⟩,⟨Z1547,Z5219,Z1547,Z1547⟩,⟨(R u99 Z2235 99),Z5871,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3020⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3205,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z934 u81 81),Z4769,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5465,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2454⟩,⟨⟨Z333,Z3312,Z333,Z333⟩,⟨(R u84 Z1214 84),(R Z4913 u76 76),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1943,Z5642,Z1943,Z1943⟩,(R u84 Z2667 84)⟩,⟨⟨Z520,Z3604,Z520,Z520⟩,⟨(R u89 Z1479 89),(R Z5046 u76 76),(R u89 Z1479 89),(R u89 Z1479 89)⟩,⟨Z2059,(R Z5799 u106 106),Z2059,Z2059⟩,(R Z2891 u119 119)⟩,⟨⟨Z741,Z3848,Z741,Z741⟩,⟨Z1565,Z5273,Z1565,Z1565⟩,Z2260,Z3048⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3256,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1018 84),Z4809,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1761 u97 97),(R Z5493 u106 106),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2478⟩,⟨⟨Z353,Z3328,Z353,Z353⟩,⟨(R u89 (R Z1287 u81 81) 89),(R Z4947 u76 76),(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨Z1971,Z5709,Z1971,Z1971⟩,(R Z2756 u53 53)⟩,⟨⟨Z556,Z3639,Z556,Z556⟩,⟨Z1512,Z5097,Z1512,Z1512⟩,⟨Z2075,Z5826,Z2075,Z2075⟩,Z2960⟩,⟨⟨Z771,Z3876,Z771,Z771⟩,⟨Z1586,Z5322,Z1586,Z1586⟩,(R Z2293 u76 76),Z3081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3139 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z4239,Z792,Z792⟩,⟨Z1609,Z5387,Z1609,Z1609⟩,(R u45 Z2332 45)⟩,⟨⟨Z283,Z3278,Z283,Z283⟩,⟨Z1119,Z4872,Z1119,Z1119⟩,⟨Z1844,Z5577,Z1844,Z1844⟩,(R u113 Z2511 113)⟩,⟨⟨Z399,Z3420,Z399,Z399⟩,⟨(R u89 Z1380 89),(R Z5011 u76 76),(R u89 Z1380 89),(R u89 Z1380 89)⟩,⟨Z2031,Z5743,Z2031,Z2031⟩,(R u55 Z2795 55)⟩,⟨⟨(R u109 Z657 109),Z3760,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1534,Z5189,Z1534,Z1534⟩,⟨Z2199,Z5856,Z2199,Z2199⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3189,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z818,(R Z4743 u76 76),Z818,Z818⟩,⟨Z1642,Z5451,Z1642,Z1642⟩,(R u109 Z2411 109)⟩,⟨⟨Z309,Z3298,Z309,Z309⟩,⟨Z1163,Z4893,Z1163,Z1163⟩,⟨(R u109 Z1899 109),Z5624,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u10 Z472 10),Z3510,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u84 Z1425 84),(R Z5030 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2047,(R Z5772 u106 106),Z2047,Z2047⟩,Z2854⟩,⟨⟨Z713,Z3820,Z713,Z713⟩,⟨Z1551,Z5241,Z1551,Z1551⟩,⟨Z2246,Z5877,Z2246,Z2246⟩,Z3024⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3210,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z988 u81 81),Z4788,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1724,Z5480,Z1724,Z1724⟩,Z2458⟩,⟨⟨Z340,Z3316,Z340,Z340⟩,⟨(R u84 Z1221 84),(R Z4917 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1956,Z5647,Z1956,Z1956⟩,(R u84 Z2674 84)⟩,⟨⟨Z531,Z3610,Z531,Z531⟩,⟨(R Z1497 u85 85),(R Z5052 u76 76),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2063,Z5811,Z2063,Z2063⟩,(R u113 Z2921 113)⟩,⟨⟨Z753,Z3853,Z753,Z753⟩,⟨Z1573,Z5298,Z1573,Z1573⟩,Z2264,Z3052⟩⟩,⟨⟨⟨Z247,(R Z3261 u119 119),Z247,Z247⟩,⟨(R u84 Z1022 84),Z4827,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1797 99),Z5499,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2482⟩,⟨⟨Z368,Z3375,Z368,Z368⟩,⟨(R u89 Z1318 89),(R Z4961 u76 76),(R u89 Z1318 89),(R u89 Z1318 89)⟩,⟨Z1975,Z5721,Z1975,Z1975⟩,Z2762⟩,⟨⟨(R Z561 u76 76),Z3690,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1516,(R Z5120 u106 106),Z1516,Z1516⟩,⟨Z2079,Z5832,Z2079,Z2079⟩,Z2964⟩,⟨⟨Z775,Z3888,Z775,Z775⟩,⟨Z1590,Z5329,Z1590,Z1590⟩,(R u109 Z2313 109),Z3089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3147 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,Z4367,Z798,Z798⟩,⟨Z1622,Z5408,Z1622,Z1622⟩,(R u109 Z2359 109)⟩,⟨⟨Z288,Z3283,Z288,Z288⟩,⟨(R Z1123 u85 85),Z4877,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u99 Z1848 99),Z5593,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2522⟩,⟨⟨Z404,Z3427,Z404,Z404⟩,⟨Z1384,(R Z5017 u76 76),Z1384,Z1384⟩,⟨Z2035,Z5750,Z2035,Z2035⟩,(R u55 Z2807 55)⟩,⟨⟨Z671,Z3767,Z671,Z671⟩,⟨Z1538,Z5211,Z1538,Z1538⟩,⟨(R u99 Z2220 99),Z5862,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3003⟩⟩,⟨⟨⟨Z88,Z3197,Z88,Z88⟩,⟨(R Z825 u76 76),(R Z4747 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1648,Z5456,Z1648,Z1648⟩,(R u109 Z2421 109)⟩,⟨⟨Z322,Z3303,Z322,Z322⟩,⟨(R (R Z1179 u85 85) u119 119),Z4898,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R u109 Z1912 109),(R Z5633 u106 106),(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u10 Z482 10),Z3521,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u84 Z1438 84),(R (R Z5036 u76 76) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2051,Z5785,Z2051,Z2051⟩,Z2880⟩,⟨⟨(R Z720 u74 74),Z3824,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1555,(R Z5261 u106 106),Z1555,Z1555⟩,⟨Z2250,Z5884,Z2250,Z2250⟩,Z3031⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u55 Z3220 55),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z4801,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1736,Z5484,Z1736,Z1736⟩,Z2466⟩,⟨⟨Z344,Z3320,Z344,Z344⟩,⟨Z1232,(R Z4932 u76 76),Z1232,Z1232⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨Z535,Z3615,Z535,Z535⟩,⟨Z1503,Z5062,Z1503,Z1503⟩,⟨Z2067,Z5815,Z2067,Z2067⟩,(R u113 Z2930 113)⟩,⟨⟨Z758,Z3857,Z758,Z758⟩,⟨Z1577,Z5307,Z1577,Z1577⟩,Z2268,Z3059⟩⟩,⟨⟨⟨Z267,Z3265,Z267,Z267⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),Z4850,(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨(R u99 Z1808 99),Z5507,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2486⟩,⟨⟨Z382,Z3382,Z382,Z382⟩,⟨Z1327,(R (R Z4972 u76 76) u106 106),Z1327,Z1327⟩,⟨(R u55 Z1985 55),Z5726,(R u55 Z1985 55),(R u55 Z1985 55)⟩,Z2769⟩,⟨⟨(R u10 Z566 10),Z3696,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1521,Z5147,Z1521,Z1521⟩,⟨(R u45 Z2084 45),(R Z5838 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2969⟩,⟨⟨Z779,Z3892,Z779,Z779⟩,⟨Z1594,Z5352,Z1594,Z1594⟩,(R u109 Z2317 109),Z3094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3101,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,Z4127,Z784,Z784⟩,⟨Z1600,Z5367,Z1600,Z1600⟩,(R u109 Z2323 109)⟩,⟨⟨Z272,Z3270,Z272,Z272⟩,⟨(R u21 Z1085 21),Z4857,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5541,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u49 Z2496 49)⟩,⟨⟨Z388,Z3390,Z388,Z388⟩,⟨Z1360,(R Z4986 u76 76),Z1360,Z1360⟩,⟨(R u99 Z2008 99),Z5731,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2776⟩,⟨⟨(R u10 Z578 10),Z3729,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1527,Z5164,Z1527,Z1527⟩,⟨(R u10 Z2145 10),(R Z5844 u106 106),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z2985⟩⟩,⟨⟨⟨Z35,Z3171,Z35,Z35⟩,⟨Z803,Z4635,Z803,Z803⟩,⟨Z1632,Z5430,Z1632,Z1632⟩,(R u45 Z2383 45)⟩,⟨⟨Z295,Z3289,Z295,Z295⟩,⟨Z1129,(R Z4883 u106 106),Z1129,Z1129⟩,⟨(R u99 Z1853 99),Z5604,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3460,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u20 Z1402 20),(R Z5023 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2040,Z5756,Z2040,Z2040⟩,(R u55 (R Z2813 u53 53) 55)⟩,⟨⟨(R u10 Z688 10),Z3810,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1544,Z5216,Z1544,Z1544⟩,⟨(R u99 Z2230 99),Z5868,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3012⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3202,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u20 Z895 20),Z4760,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1656,Z5462,Z1656,Z1656⟩,Z2435⟩,⟨⟨Z328,Z3309,Z328,Z328⟩,⟨(R u20 Z1201 20),(R Z4905 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1937,Z5639,Z1937,Z1937⟩,(R u20 Z2647 20)⟩,⟨⟨Z517,Z3582,Z517,Z517⟩,⟨(R u89 Z1474 89),(R (R Z5041 u76 76) u106 106),(R u89 Z1474 89),(R u89 Z1474 89)⟩,⟨Z2056,(R Z5796 u106 106),Z2056,Z2056⟩,(R Z2888 u119 119)⟩,⟨⟨Z729,Z3843,Z729,Z729⟩,⟨Z1561,Z5267,Z1561,Z1561⟩,⟨Z2257,Z5890,Z2257,Z2257⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3243,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1015 84),(R Z4806 u106 106),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1757,(R Z5490 u106 106),Z1757,Z1757⟩,Z2473⟩,⟨⟨Z350,Z3325,Z350,Z350⟩,⟨(R u89 (R Z1283 u81 81) 89),(R Z4944 u76 76),(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,⟨Z1968,Z5676,Z1968,Z1968⟩,Z2751⟩,⟨⟨Z551,Z3633,Z551,Z551⟩,⟨Z1508,Z5084,Z1508,Z1508⟩,⟨Z2072,(R Z5822 u106 106),Z2072,Z2072⟩,Z2950⟩,⟨⟨Z767,Z3868,Z767,Z767⟩,⟨Z1583,Z5316,Z1583,Z1583⟩,(R (R Z2290 u76 76) u106 106),Z3078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u45 Z3108 45),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z788,Z4195,Z788,Z788⟩,⟨Z1604,Z5371,Z1604,Z1604⟩,(R u109 Z2328 109)⟩,⟨⟨Z277,Z3275,Z277,Z277⟩,⟨Z1116,Z4868,Z1116,Z1116⟩,⟨(R Z1839 u35 35),(R Z5566 u106 106),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u113 Z2506 113)⟩,⟨⟨Z394,Z3415,Z394,Z394⟩,⟨Z1373,(R Z5003 u76 76),Z1373,Z1373⟩,⟨(R u99 Z2021 99),Z5738,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2784⟩,⟨⟨(R u109 Z648 109),Z3741,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1531,Z5179,Z1531,Z1531⟩,⟨(R u10 Z2154 10),(R Z5849 u106 106),(R u10 Z2154 10),(R u10 Z2154 10)⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3185,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z812,(R Z4733 u76 76),Z812,Z812⟩,⟨Z1636,Z5442,Z1636,Z1636⟩,(R u45 Z2394 45)⟩,⟨⟨Z299,Z3295,Z299,Z299⟩,⟨(R u55 (R u21 Z1144 21) 55),(R Z4888 u106 106),(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨Z1858,(R Z5618 u106 106),Z1858,Z1858⟩,(R u113 Z2553 113)⟩,⟨⟨(R u10 Z460 10),Z3472,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u20 Z1414 20),(R Z5027 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2044,Z5764,Z2044,Z2044⟩,(R u55 Z2845 55)⟩,⟨⟨Z705,Z3816,Z705,Z705⟩,⟨Z1548,Z5220,Z1548,Z1548⟩,⟨Z2238,Z5873,Z2238,Z2238⟩,Z3021⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3206,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z967 84),Z4775,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5469,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2455⟩,⟨⟨Z334,Z3313,Z334,Z334⟩,⟨(R u84 Z1215 84),(R (R Z4914 u76 76) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1944,Z5643,Z1944,Z1944⟩,(R u84 Z2670 84)⟩,⟨⟨Z521,Z3606,Z521,Z521⟩,⟨(R u89 Z1480 89),(R Z5047 u76 76),(R u89 Z1480 89),(R u89 Z1480 89)⟩,⟨Z2060,Z5802,Z2060,Z2060⟩,Z2892⟩,⟨⟨Z748,Z3849,Z748,Z748⟩,⟨Z1567,Z5281,Z1567,Z1567⟩,Z2261,Z3049⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3258 u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1019 84),Z4810,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5494,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2479⟩,⟨⟨Z355,Z3337,Z355,Z355⟩,⟨Z1288,(R Z4948 u76 76),Z1288,Z1288⟩,⟨Z1972,Z5712,Z1972,Z1972⟩,(R Z2757 u53 53)⟩,⟨⟨Z557,Z3641,Z557,Z557⟩,⟨Z1513,Z5098,Z1513,Z1513⟩,⟨Z2076,Z5827,Z2076,Z2076⟩,Z2961⟩,⟨⟨Z772,Z3879,Z772,Z772⟩,⟨Z1587,Z5325,Z1587,Z1587⟩,(R (R Z2294 u76 76) u106 106),Z3082⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u109 Z3141 109),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z794,Z4271,Z794,Z794⟩,⟨Z1610,Z5393,Z1610,Z1610⟩,(R u45 Z2335 45)⟩,⟨⟨Z284,Z3279,Z284,Z284⟩,⟨Z1120,Z4873,Z1120,Z1120⟩,⟨(R u99 Z1845 99),Z5582,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u113 Z2512 113)⟩,⟨⟨Z401,Z3422,Z401,Z401⟩,⟨(R u89 Z1381 89),(R (R Z5014 u76 76) u106 106),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2032,Z5746,Z2032,Z2032⟩,(R u55 Z2796 55)⟩,⟨⟨(R u109 Z659 109),Z3761,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R Z2210 u35 35),Z5857,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3193,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z819,(R (R Z4744 u76 76) u106 106),Z819,Z819⟩,⟨Z1644,Z5453,Z1644,Z1644⟩,(R u109 Z2412 109)⟩,⟨⟨Z310,Z3300,Z310,Z310⟩,⟨Z1172,Z4894,Z1172,Z1172⟩,⟨(R u109 Z1905 109),Z5626,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2575⟩,⟨⟨(R u10 Z475 10),Z3515,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u84 Z1429 84),(R Z5031 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2048,Z5775,Z2048,Z2048⟩,Z2866⟩,⟨⟨Z717,Z3821,Z717,Z717⟩,⟨Z1552,Z5243,Z1552,Z1552⟩,⟨Z2247,Z5880,Z2247,Z2247⟩,Z3025⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3211,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1000 20),Z4790,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1733,(R Z5481 u106 106),Z1733,Z1733⟩,Z2459⟩,⟨⟨Z341,Z3317,Z341,Z341⟩,⟨(R u84 Z1225 84),(R Z4919 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1957,Z5649,Z1957,Z1957⟩,Z2675⟩,⟨⟨Z532,Z3612,Z532,Z532⟩,⟨Z1500,(R Z5053 u76 76),Z1500,Z1500⟩,⟨Z2064,Z5812,Z2064,Z2064⟩,(R u113 Z2924 113)⟩,⟨⟨Z755,Z3854,Z755,Z755⟩,⟨Z1574,Z5299,Z1574,Z1574⟩,Z2265,Z3053⟩⟩,⟨⟨⟨Z261,(R Z3262 u119 119),Z261,Z261⟩,⟨(R u21 (R Z1044 u17 17) 21),(R Z4831 u106 106),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u99 Z1798 99),Z5502,(R u99 Z1798 99),(R u99 Z1798 99)⟩,Z2483⟩,⟨⟨Z379,Z3376,Z379,Z379⟩,⟨(R u89 Z1319 89),(R Z4962 u76 76),(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,Z2763⟩,⟨⟨(R Z562 u76 76),Z3691,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1517,Z5121,Z1517,Z1517⟩,⟨Z2080,Z5834,Z2080,Z2080⟩,Z2965⟩,⟨⟨Z776,Z3889,Z776,Z776⟩,⟨Z1591,Z5341,Z1591,Z1591⟩,(R u109 Z2314 109),Z3090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3151 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z799,Z4535,Z799,Z799⟩,⟨Z1627,Z5413,Z1627,Z1627⟩,(R u109 Z2363 109)⟩,⟨⟨Z289,Z3284,Z289,Z289⟩,⟨(R Z1124 u85 85),Z4878,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u99 Z1849 99),Z5598,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u49 Z2525 49)⟩,⟨⟨Z405,Z3428,Z405,Z405⟩,⟨Z1385,(R Z5019 u76 76),Z1385,Z1385⟩,⟨Z2036,Z5751,Z2036,Z2036⟩,(R u55 (R Z2808 u53 53) 55)⟩,⟨⟨(R u10 Z676 10),Z3769,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1539,Z5212,Z1539,Z1539⟩,⟨(R u99 Z2223 99),Z5863,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3005⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3198,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z826 u76 76),(R Z4750 u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1652,(R Z5457 u106 106),Z1652,Z1652⟩,(R u109 Z2422 109)⟩,⟨⟨Z323,Z3304,Z323,Z323⟩,⟨(R Z1180 u119 119),Z4899,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u109 Z1917 109),(R Z5634 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u10 Z483 10),Z3522,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1447,(R (R Z5037 u76 76) u106 106),Z1447,Z1447⟩,⟨Z2052,Z5787,Z2052,Z2052⟩,Z2881⟩,⟨⟨Z721,Z3825,Z721,Z721⟩,⟨Z1556,Z5263,Z1556,Z1556⟩,⟨Z2251,Z5885,Z2251,Z2251⟩,Z3032⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u55 Z3222 55),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1009 84),Z4802,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1737,Z5485,Z1737,Z1737⟩,Z2467⟩,⟨⟨Z346,Z3321,Z346,Z346⟩,⟨(R u89 Z1262 89),(R Z4933 u76 76),(R u89 Z1262 89),(R u89 Z1262 89)⟩,⟨Z1964,Z5658,Z1964,Z1964⟩,Z2734⟩,⟨⟨Z536,Z3618,Z536,Z536⟩,⟨Z1504,Z5072,Z1504,Z1504⟩,⟨Z2068,(R Z5817 u106 106),Z2068,Z2068⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z759,Z3858,Z759,Z759⟩,⟨Z1578,Z5308,Z1578,Z1578⟩,Z2273,Z3064⟩⟩,⟨⟨⟨Z268,Z3266,Z268,Z268⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),(R Z4852 u106 106),(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R u99 Z1809 99),Z5508,(R u99 Z1809 99),(R u99 Z1809 99)⟩,Z2487⟩,⟨⟨Z383,Z3384,Z383,Z383⟩,⟨Z1332,(R Z4980 u76 76),Z1332,Z1332⟩,⟨(R u55 Z1987 55),Z5727,(R u55 Z1987 55),(R u55 Z1987 55)⟩,Z2770⟩,⟨⟨(R u10 Z568 10),Z3716,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1522,(R Z5150 u106 106),Z1522,Z1522⟩,⟨(R u109 Z2121 109),(R Z5839 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2970⟩,⟨⟨Z780,Z4019,Z780,Z780⟩,⟨Z1596,Z5363,Z1596,Z1596⟩,(R u109 Z2319 109),Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3102,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z785,Z4131,Z785,Z785⟩,⟨Z1601,Z5368,Z1601,Z1601⟩,(R u109 Z2325 109)⟩,⟨⟨Z273,Z3271,Z273,Z273⟩,⟨(R u21 Z1086 21),Z4858,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5555,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u49 Z2497 49)⟩,⟨⟨Z389,Z3395,Z389,Z389⟩,⟨(R u89 Z1368 89),(R Z4987 u76 76),(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨(R u99 Z2010 99),(R Z5733 u106 106),(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2781⟩,⟨⟨Z590,Z3730,Z590,Z590⟩,⟨Z1528,Z5168,Z1528,Z1528⟩,⟨Z2150,(R Z5845 u106 106),Z2150,Z2150⟩,Z2987⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3173,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z805,Z4675,Z805,Z805⟩,⟨Z1633,(R Z5436 u106 106),Z1633,Z1633⟩,(R u45 Z2384 45)⟩,⟨⟨Z296,Z3291,Z296,Z296⟩,⟨(R u55 (R u21 Z1133 21) 55),(R Z4884 u106 106),(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨Z1855,Z5606,Z1855,Z1855⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z447 65),Z3469,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1403 20),(R Z5024 u76 76),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2041,Z5757,Z2041,Z2041⟩,Z2840⟩,⟨⟨Z695,Z3811,Z695,Z695⟩,⟨Z1545,Z5217,Z1545,Z1545⟩,⟨(R u99 Z2232 99),Z5869,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3203,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z920 84),Z4763,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1657,Z5463,Z1657,Z1657⟩,Z2452⟩,⟨⟨Z330,Z3310,Z330,Z330⟩,⟨(R u84 Z1209 84),(R Z4910 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1938,Z5640,Z1938,Z1938⟩,(R u20 Z2648 20)⟩,⟨⟨Z518,Z3598,Z518,Z518⟩,⟨Z1476,(R Z5042 u76 76),Z1476,Z1476⟩,⟨Z2057,(R Z5797 u106 106),Z2057,Z2057⟩,(R Z2889 u119 119)⟩,⟨⟨Z730,Z3845,Z730,Z730⟩,⟨Z1562,Z5268,Z1562,Z1562⟩,Z2258,Z3046⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3244,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1016 84),Z4807,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5491 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2474⟩,⟨⟨Z351,Z3326,Z351,Z351⟩,⟨(R u89 (R Z1285 u81 81) 89),(R (R Z4945 u76 76) u106 106),(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,⟨Z1969,Z5683,Z1969,Z1969⟩,Z2752⟩,⟨⟨Z554,Z3635,Z554,Z554⟩,⟨Z1509,Z5091,Z1509,Z1509⟩,⟨Z2073,Z5823,Z2073,Z2073⟩,Z2958⟩,⟨⟨Z768,Z3874,Z768,Z768⟩,⟨Z1584,Z5318,Z1584,Z1584⟩,(R (R Z2291 u76 76) u106 106),Z3079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3134 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z790,Z4219,Z790,Z790⟩,⟨Z1605,Z5372,Z1605,Z1605⟩,(R u45 Z2330 45)⟩,⟨⟨Z281,Z3276,Z281,Z281⟩,⟨Z1117,(R Z4869 u106 106),Z1117,Z1117⟩,⟨(R Z1840 u35 35),(R Z5568 u106 106),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u113 Z2507 113)⟩,⟨⟨Z395,Z3417,Z395,Z395⟩,⟨(R u89 Z1378 89),(R (R Z5005 u76 76) u106 106),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R Z2027 u119 119),Z5739,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2785⟩,⟨⟨(R u109 Z651 109),Z3756,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1532,Z5182,Z1532,Z1532⟩,⟨(R u10 Z2156 10),(R Z5851 u106 106),(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R Z2996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3186,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z813,(R Z4735 u76 76),Z813,Z813⟩,⟨Z1640,Z5443,Z1640,Z1640⟩,(R u109 Z2409 109)⟩,⟨⟨Z300,Z3296,Z300,Z300⟩,⟨(R u55 (R u21 Z1145 21) 55),Z4889,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨Z1859,Z5619,Z1859,Z1859⟩,(R u113 Z2554 113)⟩,⟨⟨(R u10 Z462 10),Z3473,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1417,(R Z5028 u76 76),Z1417,Z1417⟩,⟨Z2045,(R Z5770 u106 106),Z2045,Z2045⟩,(R u55 Z2848 55)⟩,⟨⟨Z711,Z3817,Z711,Z711⟩,⟨Z1549,Z5221,Z1549,Z1549⟩,⟨Z2242,Z5874,Z2242,Z2242⟩,Z3022⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3207,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z968 84),Z4784,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,Z2456⟩,⟨⟨Z335,Z3314,Z335,Z335⟩,⟨(R u84 Z1219 84),(R Z4915 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1953,Z5645,Z1953,Z1953⟩,(R u84 Z2672 84)⟩,⟨⟨Z522,Z3608,Z522,Z522⟩,⟨(R u89 Z1485 89),(R Z5050 u76 76),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨Z2061,Z5803,Z2061,Z2061⟩,Z2893⟩,⟨⟨Z751,Z3850,Z751,Z751⟩,⟨Z1571,(R Z5285 u106 106),Z1571,Z1571⟩,Z2262,Z3050⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3259 u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1020 84),Z4811,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1763 u97 97) u106 106),Z5495,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2480⟩,⟨⟨Z357,Z3372,Z357,Z357⟩,⟨(R u10 Z1307 10),(R Z4958 u76 76),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z1973,Z5713,Z1973,Z1973⟩,(R Z2758 u53 53)⟩,⟨⟨(R Z559 u76 76),Z3654,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1514,Z5100,Z1514,Z1514⟩,⟨Z2077,Z5828,Z2077,Z2077⟩,Z2962⟩,⟨⟨Z773,Z3881,Z773,Z773⟩,⟨Z1588,Z5326,Z1588,Z1588⟩,(R u45 Z2297 45),Z3084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3143 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,Z4335,Z795,Z795⟩,⟨Z1616,(R Z5400 u106 106),Z1616,Z1616⟩,(R u109 Z2357 109)⟩,⟨⟨Z285,Z3280,Z285,Z285⟩,⟨Z1121,Z4875,Z1121,Z1121⟩,⟨(R u99 Z1846 99),Z5583,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z402,Z3424,Z402,Z402⟩,⟨(R u89 Z1382 89),(R Z5015 u76 76),(R u89 Z1382 89),(R u89 Z1382 89)⟩,⟨Z2033,Z5748,Z2033,Z2033⟩,(R u55 Z2797 55)⟩,⟨⟨(R u109 Z660 109),Z3764,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,Z5197,Z1536,Z1536⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,Z3000⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3195,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z823,(R Z4745 u76 76),Z823,Z823⟩,⟨Z1646,Z5454,Z1646,Z1646⟩,(R u109 Z2419 109)⟩,⟨⟨Z320,Z3301,Z320,Z320⟩,⟨(R (R Z1177 u85 85) u119 119),Z4896,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R u109 Z1906 109),Z5628,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u10 Z480 10),Z3517,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u84 Z1431 84),(R Z5032 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2049,Z5779,Z2049,Z2049⟩,Z2877⟩,⟨⟨(R Z718 u74 74),Z3822,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨Z2248,Z5881,Z2248,Z2248⟩,Z3028⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u55 Z3216 55),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u20 Z1006 20),Z4791,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1734,Z5482,Z1734,Z1734⟩,Z2460⟩,⟨⟨Z342,Z3318,Z342,Z342⟩,⟨(R u84 Z1226 84),(R Z4922 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1960,Z5651,Z1960,Z1960⟩,(R u113 Z2712 113)⟩,⟨⟨Z533,Z3613,Z533,Z533⟩,⟨Z1501,(R Z5054 u76 76),Z1501,Z1501⟩,⟨Z2065,Z5813,Z2065,Z2065⟩,(R u113 Z2927 113)⟩,⟨⟨Z756,Z3855,Z756,Z756⟩,⟨Z1575,Z5302,Z1575,Z1575⟩,Z2266,Z3055⟩⟩,⟨⟨⟨Z262,(R Z3263 u119 119),Z262,Z262⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z4832,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨(R u99 Z1799 99),Z5504,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2484⟩,⟨⟨Z380,Z3378,Z380,Z380⟩,⟨(R u89 Z1321 89),(R Z4964 u76 76),(R u89 Z1321 89),(R u89 Z1321 89)⟩,⟨Z1977,Z5724,Z1977,Z1977⟩,Z2764⟩,⟨⟨(R Z563 u76 76),Z3692,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1519,Z5123,Z1519,Z1519⟩,⟨Z2081,Z5836,Z2081,Z2081⟩,Z2967⟩,⟨⟨Z777,Z3890,Z777,Z777⟩,⟨Z1592,Z5346,Z1592,Z1592⟩,(R u109 Z2315 109),Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3153,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,Z4575,Z800,Z800⟩,⟨Z1629,Z5414,Z1629,Z1629⟩,(R u109 Z2364 109)⟩,⟨⟨Z290,Z3285,Z290,Z290⟩,⟨(R Z1125 u85 85),Z4879,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u99 Z1850 99),(R Z5601 u106 106),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z406,Z3430,Z406,Z406⟩,⟨Z1386,(R Z5020 u76 76),Z1386,Z1386⟩,⟨Z2037,Z5752,Z2037,Z2037⟩,(R u55 (R Z2809 u53 53) 55)⟩,⟨⟨(R u10 Z682 10),Z3771,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1541,Z5213,Z1541,Z1541⟩,⟨(R u99 Z2224 99),Z5864,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3006⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3199,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z827,Z4752,Z827,Z827⟩,⟨Z1653,Z5459,Z1653,Z1653⟩,(R u109 Z2423 109)⟩,⟨⟨Z324,Z3306,Z324,Z324⟩,⟨(R (R Z1181 u85 85) u119 119),Z4900,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R Z1920 u97 97),(R Z5635 u106 106),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R u10 Z484 10),Z3524,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u21 Z1449 21),(R (R Z5038 u76 76) u106 106),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2053,(R Z5789 u106 106),Z2053,Z2053⟩,Z2882⟩,⟨⟨(R Z722 u74 74),Z3829,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1557,Z5264,Z1557,Z1557⟩,⟨Z2253,Z5886,Z2253,Z2253⟩,Z3035⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u55 Z3229 55),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1011 84),Z4803,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1750,Z5486,Z1750,Z1750⟩,Z2468⟩,⟨⟨Z347,Z3322,Z347,Z347⟩,⟨(R u89 Z1264 89),(R Z4941 u76 76),(R u89 Z1264 89),(R u89 Z1264 89)⟩,⟨Z1965,Z5659,Z1965,Z1965⟩,Z2745⟩,⟨⟨Z537,Z3619,Z537,Z537⟩,⟨Z1505,Z5077,Z1505,Z1505⟩,⟨Z2069,(R Z5818 u106 106),Z2069,Z2069⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z760,Z3860,Z760,Z760⟩,⟨Z1579,Z5309,Z1579,Z1579⟩,Z2274,Z3065⟩⟩,⟨⟨⟨Z269,Z3267,Z269,Z269⟩,⟨Z1076,Z4853,Z1076,Z1076⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z5514 u106 106),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u49 Z2490 49)⟩,⟨⟨Z384,Z3385,Z384,Z384⟩,⟨(R Z1340 u74 74),(R Z4982 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u55 Z1993 55),Z5728,(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z2771⟩,⟨⟨(R u10 Z569 10),Z3725,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1524,Z5156,Z1524,Z1524⟩,⟨(R u109 Z2122 109),(R Z5840 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2971⟩,⟨⟨Z781,(R Z4051 u76 76),Z781,Z781⟩,⟨Z1597,Z5364,Z1597,Z1597⟩,(R u109 Z2320 109),Z3097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529095 ok529095)
