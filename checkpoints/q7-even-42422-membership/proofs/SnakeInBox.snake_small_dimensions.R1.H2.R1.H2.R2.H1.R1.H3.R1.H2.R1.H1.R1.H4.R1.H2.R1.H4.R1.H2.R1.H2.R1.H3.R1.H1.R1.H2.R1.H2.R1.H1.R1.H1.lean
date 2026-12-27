import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s529675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326271) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 7379562407478526738462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211803272) (lf 1117024662808625264) (lf 972891882211803272) (lf 972891882211803272)) (lf 13503584176538450182190)) (node (node (lf 918820095555354756) (lf 107212987154456) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 133053122248850) (lf 1008919577906380846) (lf 133053122248850) (lf 133053122248850)) (lf 8855446076609772716176) (lf 139104664461493)) (node (node (lf 10182981059645553180690) (lf 9297942718657935556624) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 95509714830349899919687724) (lf 1080963973643927606) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 15101305037) (lf 9372081034555501134010)) (node (node (lf 8191210140627843072142) (lf 1080976068271767576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551768223) (lf 9372026958916594040896) (lf 140200551768223) (lf 140200551768223)) (lf 16443580645) (lf 141304359002337))) (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 12685025453) (lf 8855355976573503766558) (lf 12685025453) (lf 12685025453)) (node (lf 1712333) (lf 9371954913417183887446) (lf 1712333) (lf 1712333)) (lf 9372026984762366017710)) (node (node (lf 96217938911371) (lf 113262785314862) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 9372062977818008420398) (lf 135802102669463) (lf 135802102669463)) (lf 135804653084887) (lf 113039213249465437307715638)) (node (node (lf 118209782210711) (lf 900799095949033488) (lf 118209782210711) (lf 118209782210711)) (node (lf 139101174472877) (lf 8265042167208377647162) (lf 139101174472877) (lf 139101174472877)) (lf 9371954918370892693662) (lf 70927023792191)) (node (node (lf 87046200935750735069642768) (lf 1080987063388209176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744801) (lf 1008916274136907848) (lf 141300197744801) (lf 141300197744801)) (lf 16577781927) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 9371954882630858309662) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 1704016) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17248952497)) (node (node (lf 10805715087) (lf 113263121031240) (lf 10805715087) (lf 10805715087)) (node (lf 1116998273120780468) (lf 8265060178308352278580) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 66526963769417) (lf 9150697582724241866934)) (node (node (lf 6862900449933387776138) (lf 9371954874934276915216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148511) (lf 927851487286591552) (lf 34638576148511) (lf 34638576148511)) (lf 141302345441441) (lf 140204310257855)) (node (node (lf 8265006124671624773776) (lf 927847086824095772) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 46734412161093) (lf 963883583645859916) (lf 46734412161093) (lf 46734412161093)) (lf 1925291) (lf 3326223))) (node (node (node (lf 1663115) (lf 3162487) (lf 1663115) (lf 1663115)) (node (lf 12953460911) (lf 9371783754641110941742) (lf 12953460911) (lf 12953460911)) (lf 123709085573325) (lf 2007157)) (node (node (lf 10403111059) (lf 136352529055828) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 7896071254737473241142) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1827037) (lf 141303956283625)) (node (node (lf 52231030431767) (lf 1144009971319816216) (lf 52231030431767) (lf 52231030431767)) (node (lf 106115691405487) (lf 1135020368680943680) (lf 106115691405487) (lf 106115691405487)) (lf 942115) (lf 70927023611969)) (node (node (lf 1515685) (lf 7084333437505344225310) (lf 1515685) (lf 1515685)) (node (lf 179227241136200) (lf 9298276018015710412876) (lf 179227241136200) (lf 179227241136200)) (lf 16980418733) (lf 3326241)))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 129205167055019) (lf 8265006123018195828766) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262142083443753096) (lf 1144050658619408504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192058031)) (node (node (lf 918828892453732484) (lf 878307490923020316) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7852236853) (lf 963865983540953134) (lf 7852236853) (lf 7852236853)) (lf 64327403610181) (lf 1117027414004498612)) (node (node (lf 1237015) (lf 7084387473004291375120) (lf 1237015) (lf 1237015)) (node (lf 95509714830349899516968988) (lf 9372062982216054931510) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16980353181) (lf 141304224768189)) (node (node (lf 53328528793629) (lf 117661569302552) (lf 53328528793629) (lf 53328528793629)) (node (lf 9371810785588483047582) (lf 8265060189303468556360) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1876133) (lf 141304224751809))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 1548461) (lf 1008919576832639006) (lf 1548461) (lf 1548461)) (node (lf 131405666967755) (lf 9298240000213807661152) (lf 131405666967755) (lf 131405666967755)) (lf 9372022478413690945710)) (node (node (lf 113810124955783) (lf 900827140743299136) (lf 113810124955783) (lf 113810124955783)) (node (lf 12282290327) (lf 9297978767246163886132) (lf 12282290327) (lf 12282290327)) (lf 135804653068439) (lf 140204444672215)) (node (node (lf 963870385950048390) (lf 113259362025488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7084401006900703232156) (lf 8855355991966666555450) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70925010280481) (lf 141304358985975)) (node (node (lf 87046201075363972785569808) (lf 1144050653250650136) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197728433) (lf 1144024264971288648) (lf 141300197728433) (lf 141300197728433)) (lf 15638257865) (lf 3260675))) (node (node (node (lf 747680011046158471) (lf 3244399) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 105015105872015) (lf 9372062969021915398174) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 2015350) (lf 62128917192781) (lf 62128917192781)) (lf 7986913395)) (node (node (lf 114908697059465) (lf 1144024269602144328) (lf 114908697059465) (lf 114908697059465)) (node (lf 105016045559979) (lf 1080977172347093044) (lf 105016045559979) (lf 105016045559979)) (lf 103972048137830297449857048) (lf 70926621139061)) (node (node (lf 12684861595) (lf 783713199668314136) (lf 12684861595) (lf 12684861595)) (node (lf 69823216705567) (lf 9150485886046581620800) (lf 69823216705567) (lf 69823216705567)) (lf 9445746397716005191840) (lf 9445881521099733975230)) (node (node (lf 12148121765) (lf 927851484870672412) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565911115726917) (lf 1135020369486250060) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16846250155) (lf 3277077))) (node (node (node (lf 11476885643) (lf 3277175) (lf 11476885643) (lf 11476885643)) (node (lf 12953460881) (lf 864786791604420654) (lf 12953460881) (lf 12953460881)) (lf 132506252353743) (lf 66528306045013)) (node (node (lf 1728659) (lf 963849490866044944) (lf 1728659) (lf 1728659)) (node (lf 68723839311931) (lf 9298023804341949300790) (lf 68723839311931) (lf 68723839311931)) (lf 1810587) (lf 141303956185305)) (node (node (lf 105014166282391) (lf 864793387331960856) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117047) (lf 1080969471202066496) (lf 140200686117047) (lf 140200686117047)) (lf 1990885) (lf 70926889525313)) (node (node (lf 1908913) (lf 8264925058224903012382) (lf 1908913) (lf 1908913)) (node (lf 179227241136134) (lf 131955220676692) (lf 179227241136134) (lf 179227241136134)) (lf 1135039063198040236) (lf 3260715)))) (node (node (node (node (lf 9518673074317735018500) (lf 3293509) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1053944578930204810) (lf 9371810767442782191646) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8634004080183119200394) (lf 1080987063388209236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485263)) (node (node (lf 81604190059559036492267526) (lf 900827138461597726) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16443220149) (lf 8855446057362144362542) (lf 16443220149) (lf 16443220149)) (lf 7852433477) (lf 69827109511255)) (node (node (lf 47832447049751) (lf 8855274904083629555728) (lf 47832447049751) (lf 47832447049751)) (node (lf 139101174472891) (lf 7896071256936496496698) (lf 139101174472891) (lf 139101174472891)) (lf 15101321423) (lf 141304224719037)) (node (node (lf 53328528793617) (lf 139651802185752) (lf 53328528793617) (lf 53328528793617)) (node (lf 70922862583869) (lf 9371864833728054919240) (lf 70922862583869) (lf 70922862583869)) (lf 1892455) (lf 141303419248833))) (node (node (node (lf 1351813) (lf 3342681) (lf 1351813) (lf 1351813)) (node (lf 61026049810447) (lf 1080950779504394270) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (lf 17248952559)) (node (node (lf 7600770206283894702214) (lf 963877535526600768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 864790090139303988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108007568621101206) (lf 136905775308983)) (node (node (lf 5972893719) (lf 1117005966950203408) (lf 5972893719) (lf 5972893719)) (node (lf 35738356244535) (lf 1008908577555513402) (lf 35738356244535) (lf 35738356244535)) (lf 141302345490649) (lf 141304358953183)) (node (node (lf 123705863954577) (lf 7084333436405832597532) (lf 123705863954577) (lf 123705863954577)) (node (lf 9445602264933595545760) (lf 8855446071655795523656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175145161) (lf 3326211))) (node (node (node (lf 13490069641) (lf 3342703) (lf 13490069641) (lf 13490069641)) (node (lf 7010555477762724118670) (lf 963883581498376236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53331750363153) (lf 16846332147)) (node (node (lf 14026940553) (lf 1117004870861127756) (lf 14026940553) (lf 14026940553)) (node (lf 103916399583387) (lf 1144013269855010868) (lf 103916399583387) (lf 103916399583387)) (lf 136904298930377) (lf 141303956300021)) (node (node (lf 14832607389) (lf 113260301107224) (lf 14832607389) (lf 14832607389)) (node (lf 69823216607263) (lf 9150503900445091135552) (lf 69823216607263) (lf 69823216607263)) (lf 843877) (lf 2105473)) (node (node (lf 11745419399) (lf 963883580424634396) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565911115702276) (lf 1144026463994544204) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16980467885) (lf 3227927))) (node (node (node (lf 11611021445) (lf 3219847) (lf 11611021445) (lf 11611021445)) (node (lf 12550856885) (lf 9298023799943902789678) (lf 12550856885) (lf 12550856885)) (lf 132506252353737) (lf 112434676557187077582389332)) (node (node (lf 3557007379) (lf 6420178585559972954128) (lf 3557007379) (lf 3557007379)) (node (lf 35738221977629) (lf 9371846809433940754486) (lf 35738221977629) (lf 35738221977629)) (lf 1826971) (lf 9445854497302006923448)) (node (node (lf 105014032031895) (lf 1008911876090232856) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911309487) (lf 8265105220901695832128) (lf 105015911309487) (lf 105015911309487)) (lf 1892547) (lf 70926620958785)) (node (node (lf 8560118009300832780424) (lf 9371729702649489375262) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 5973352521) (lf 1008923978100375638) (lf 5973352521) (lf 5973352521)) (lf 1135039062795190444) (lf 3195197)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 8265042151815214858270) (lf 11611234469) (lf 11611234469)) (node (lf 13758980293) (lf 1135039055815114836) (lf 13758980293) (lf 13758980293)) (lf 140203773452463)) (node (node (lf 9961448981879765196806) (lf 1008913529518686238) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65425170161687) (lf 9150666020136072118318) (lf 65425170161687) (lf 65425170161687)) (lf 65426915254295) (lf 113039213253971786519593014)) (node (node (lf 84023517546404981246148614) (lf 9298023783451228373008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (lf 17114587351) (lf 16980353213)) (node (node (lf 35736342700049) (lf 136347495596056) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421857) (lf 1117005970708299848) (lf 106115691421857) (lf 106115691421857)) (lf 16040927463) (lf 9482770506746634698944))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 9298122870339612098590) (lf 105015240155279) (lf 105015240155279)) (node (lf 999913480378728590) (lf 1392682) (lf 999913480378728590) (lf 999913480378728590)) (lf 141303419363505)) (node (node (lf 7600842271574514024582) (lf 1135014321366990912) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622839) (lf 9371810779537410097204) (lf 16711622839) (lf 16711622839)) (lf 66526426882073) (lf 135805189939383)) (node (node (lf 12550643867) (lf 1143993478645710864) (lf 12550643867) (lf 12550643867)) (node (lf 69823350956087) (lf 9371954898024021098554) (lf 69823350956087) (lf 69823350956087)) (lf 123709890961569) (lf 140204578889967)) (node (node (lf 123708011454621) (lf 810733700471226396) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 9150666034429723279432) (lf 1614019) (lf 1614019)) (lf 7449960491) (lf 3211535))) (node (node (node (lf 9814001136677396004875) (lf 3228021) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 8781505959783715618958) (lf 7527109347266800336942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12396644407632368042000) (lf 16577880275)) (node (node (lf 114910844690577) (lf 131955221356656) (lf 114910844690577) (lf 114910844690577)) (node (lf 16845889723) (lf 9372026952319524274228) (lf 16845889723) (lf 16845889723)) (lf 1117015867454570696) (lf 141303956299993)) (node (node (lf 34636831121431) (lf 1134993975837704216) (lf 34636831121431) (lf 34636831121431)) (node (lf 96114251527134608856825886) (lf 963883582840553536) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 876647) (lf 70927023808609)) (node (node (lf 1515687) (lf 1116978477548601372) (lf 1515687) (lf 1515687)) (node (lf 918844288368394372) (lf 9150593979034708475980) (lf 918844288368394372) (lf 918844288368394372)) (lf 16980517069) (lf 3178785))) (node (node (node (lf 13758734481) (lf 3211649) (lf 13758734481) (lf 13758734481)) (node (lf 12550856851) (lf 8265042160611307880494) (lf 12550856851) (lf 12550856851)) (lf 8265082710607389065360) (lf 112434676543674628493180980)) (node (node (lf 5704491033) (lf 927837190413991952) (lf 5704491033) (lf 5704491033)) (node (lf 33538661785629) (lf 963883582169464886) (lf 33538661785629) (lf 33538661785629)) (lf 2056395) (lf 16980598971)) (node (node (lf 7010483411371519295630) (lf 109956800512024) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866527) (lf 9298167925027583557696) (lf 140200551866527) (lf 140200551866527)) (lf 1089999768121016514) (lf 116061638510497148659564608)) (node (node (lf 32438613270539) (lf 927841589400092702) (lf 32438613270539) (lf 32438613270539)) (node (lf 119310502109321) (lf 1080987069696573536) (lf 119310502109321) (lf 119310502109321)) (lf 110621361578709332567834670) (lf 3162431))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 90068884532266470469812234) (lf 7527136360068471586846) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1044949476249731208) (lf 1135039061318140016) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192090831)) (node (node (lf 918828891648376964) (lf 107215269134360) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 133053390684306) (lf 1080977171944439854) (lf 133053390684306) (lf 133053390684306)) (lf 16309215443) (lf 1135043461982863588)) (node (node (lf 10182981059645284696068) (lf 9371729694952907980816) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 95509714830349899919687708) (lf 1116992771199762486) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 16980386013) (lf 2072701)) (node (node (lf 8191210140077751713934) (lf 1117004865827602456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084410014100092207262) (lf 9298276011418640646208) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15638241477) (lf 141304358969537))) (node (node (node (lf 1597579) (lf 3211601) (lf 1597579) (lf 1597579)) (node (lf 1450157) (lf 9150503881753393463326) (lf 1450157) (lf 1450157)) (node (lf 14832738501) (lf 9372026971011221946454) (lf 14832738501) (lf 14832738501)) (lf 8855513644349823500462)) (node (node (lf 113810124955787) (lf 1008913530592428078) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292327) (lf 9372080992216517935150) (lf 12819292327) (lf 12819292327)) (lf 122610110881943) (lf 140204444672243)) (node (node (lf 819742003734659206) (lf 7896107262643771342864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 139101174472861) (lf 8855337977568157040698) (lf 139101174472861) (lf 139101174472861)) (lf 1843297) (lf 70927023726655)) (node (node (lf 87046201075363972919820312) (lf 1117015860944044056) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557171361) (lf 1080973869248577608) (lf 106115557171361) (lf 106115557171361)) (lf 1108016365787996326) (lf 3219847))) (node (node (node (lf 10134610055) (lf 3309923) (lf 10134610055) (lf 10134610055)) (node (lf 105015105904783) (lf 9150666011339979096094) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1769560) (lf 1712209) (lf 1712209)) (lf 16174948529)) (node (node (lf 11879456911) (lf 109964249694280) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (lf 103972048137830297584173128) (lf 9372063017957162926262)) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 69823216705591) (lf 900825484228100160) (lf 69823216705591) (lf 69823216705591)) (lf 141302345375905) (lf 140203773386943)) (node (node (lf 1008911880453079184) (lf 8855301932278463594524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 1008919579919646796) (lf 55530505183301) (lf 55530505183301)) (lf 16846282987) (lf 3178773))) (node (node (node (lf 10403045515) (lf 3211639) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 7379562416274619760686) (lf 11879702673) (lf 11879702673)) (lf 123709085573321) (lf 68727597867109)) (node (node (lf 1237139) (lf 1144046259834699888) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (lf 1810643) (lf 141303956283609)) (node (node (lf 88521357615255) (lf 819754091852234776) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691405471) (lf 1144027567935701056) (lf 106115691405471) (lf 106115691405471)) (lf 13060808272824844976162) (lf 70926889590897)) (node (node (lf 1908901) (lf 7379481342685233922078) (lf 1908901) (lf 1908901)) (node (lf 179226167279622) (lf 9372062994310682837068) (lf 179226167279622) (lf 179226167279622)) (lf 15369609389) (lf 3162411)))) (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (node (lf 837765199746654346) (lf 8855301933377975222302) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893214411) (lf 1144052857642664060) (lf 13893214411) (lf 13893214411)) (lf 140203907735759)) (node (node (lf 1171471) (lf 107212853379100) (lf 1171471) (lf 1171471)) (node (lf 12685090997) (lf 1116988373153251374) (lf 12685090997) (lf 12685090997)) (lf 5973385285) (lf 1135041812513980596)) (node (node (lf 30238650343447) (lf 7379535378184181071888) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115557187765) (lf 7379562422871689527354) (lf 106115557187765) (lf 106115557187765)) (lf 1135030266232406172) (lf 16980599029)) (node (node (lf 18144022437905) (lf 123159127523352) (lf 18144022437905) (lf 18144022437905)) (node (lf 9371806279240076607646) (lf 8855355999663247949896) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16443547845) (lf 141304224555201))) (node (node (node (lf 565253) (lf 3211609) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 1080977170870698014) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 9372026976508780085344) (lf 114912858300559) (lf 114912858300559)) (lf 1974385)) (node (node (lf 113811198697607) (lf 918841539252813888) (lf 113811198697607) (lf 113811198697607)) (node (lf 16577388711) (lf 9371765743541136310324) (lf 16577388711) (lf 16577388711)) (lf 1108007568621101266) (lf 140204444672183)) (node (node (lf 963870386419851398) (lf 963883579619328016) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9298023808194401697964) (lf 963883582437900346) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 70925010214945) (lf 141304358985967)) (node (node (lf 106113677910173) (lf 1144052852273938456) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197728417) (lf 8265105225299742343240) (lf 141300197728417) (lf 141300197728417)) (lf 16712016101) (lf 3285391))) (node (node (node (lf 9731907719) (lf 3260783) (lf 9731907719) (lf 9731907719)) (node (lf 131404458746023) (lf 927851485944414252) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395921) (lf 2097280) (lf 53331750395921) (lf 53331750395921)) (lf 8255365235)) (node (node (lf 114909770817679) (lf 112163272949836) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685107371) (lf 1117005969366122548) (lf 12685107371) (lf 12685107371)) (lf 123709622509769) (lf 66528440393817)) (node (node (lf 12684894365) (lf 864777994168942616) (lf 12684894365) (lf 12684894365)) (node (lf 34638307647519) (lf 9298059838636526469184) (lf 34638307647519) (lf 34638307647519)) (lf 9445746397716005126304) (lf 9445881521099197104318)) (node (node (lf 15369412773) (lf 7896107269240841109532) (lf 15369412773) (lf 15369412773)) (node (lf 11953868503918762827780) (lf 1008918473160163404) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15772246187) (lf 3293461))) (node (node (node (lf 13624500363) (lf 3309943) (lf 13624500363) (lf 13624500363)) (node (lf 16174817457) (lf 8265006131814288850990) (lf 16174817457) (lf 16174817457)) (lf 123709085573265) (lf 66528305913909)) (node (node (lf 1946361875) (lf 1008885487810838544) (lf 1946361875) (lf 1946361875)) (node (lf 33539064504365) (lf 9371810780636921724982) (lf 33539064504365) (lf 33539064504365)) (lf 1827027) (lf 141303956054201)) (node (node (lf 105014166282383) (lf 113262583087128) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691307167) (lf 1116998268757901376) (lf 106115691307167) (lf 106115691307167)) (lf 1876163) (lf 70926889394241)) (node (node (lf 1515657) (lf 8855220868584682405918) (lf 1515657) (lf 1515657)) (node (lf 1646665) (lf 136353267253332) (lf 1646665) (lf 1646665)) (lf 1080992568731861164) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422538) (lf 7527172388865490616350) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1679437) (lf 1117015860944044116) (lf 1679437) (lf 1679437)) (lf 140203773485231)) (node (node (lf 9961376916589078724614) (lf 918841536971112478) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16443154597) (lf 9150593962542034059310) (lf 16443154597) (lf 16443154597)) (lf 1761367) (lf 69827109511223)) (node (node (lf 84022336846697872777953286) (lf 927847086018789392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399665325) (lf 8265006138411358617658) (lf 103916399665325) (lf 103916399665325)) (lf 17114603743) (lf 17249050813)) (node (node (lf 18143888220177) (lf 117653516222488) (lf 18143888220177) (lf 18143888220177)) (node (lf 70922862583841) (lf 113263120121928) (lf 70922862583841) (lf 70922862583841)) (lf 7986864231) (lf 9482770506747171700960))) (node (node (node (lf 1613957) (lf 3473755) (lf 1613957) (lf 1613957)) (node (lf 61027123585039) (lf 1116979577060229150) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717199) (lf 1163278) (lf 131405532717199) (lf 131405532717199)) (lf 16175194321)) (node (node (lf 7600842263877932630150) (lf 1008913531800387648) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543159) (lf 7896071253637961613364) (lf 4362543159) (lf 4362543159)) (lf 1108007568553951382) (lf 140204310421719)) (node (node (lf 5972959257) (lf 1135020365459718160) (lf 5972959257) (lf 5972959257)) (node (lf 35738356244511) (lf 1080966172667183162) (lf 35738356244511) (lf 35738356244511)) (lf 123710025179297) (lf 141304358953151)) (node (node (lf 123708011454623) (lf 9371729701549977747484) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595480224) (lf 9150593976835685220424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16712016073) (lf 3350935))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 8855446056262632734764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62127843385361) (lf 16443662547)) (node (node (lf 11879587985) (lf 13826023508) (lf 11879587985) (lf 11879587985)) (node (lf 138001394393259) (lf 9150548929844295155764) (lf 138001394393259) (lf 138001394393259)) (lf 123159866687688) (lf 136905775554793)) (node (node (lf 990895282853224602) (lf 86867055984664) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96111964126363120197550110) (lf 9298077853035035983936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 876645) (lf 70927023841393)) (node (node (lf 15503581351) (lf 1008919576698421276) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 8855401037858544992332) (lf 125907840344261) (lf 125907840344261)) (lf 16980517093) (lf 3277079))) (node (node (node (lf 13758505093) (lf 3359103) (lf 13758505093) (lf 13758505093)) (node (lf 12282405011) (lf 9371810776238875213870) (lf 12282405011) (lf 12282405011)) (lf 123709085524113) (lf 112434676557187077582389300)) (node (node (lf 5704491027) (lf 927828394320838672) (lf 5704491027) (lf 5704491027)) (node (lf 35738221912093) (lf 918834385179476022) (lf 35738221912093) (lf 35738221912093)) (lf 1728715) (lf 9445854496202495295672)) (node (node (lf 105014032031887) (lf 1135012667535654936) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866551) (lf 9150548936441364922432) (lf 140200551866551) (lf 140200551866551)) (lf 1990891) (lf 70926084087873)) (node (node (lf 1400875) (lf 7379508364282998194206) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 1080981572138434646) (lf 48933703852101) (lf 48933703852101)) (lf 1957999) (lf 3244349)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (node (lf 12684992683) (lf 8855337962174994251806) (lf 12684992683) (lf 12684992683)) (node (lf 1679563) (lf 1144046255204073556) (lf 1679563) (lf 1679563)) (lf 131407143362735)) (node (node (lf 9961448981879698046982) (lf 1144021518340046878) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819308727) (lf 9298239972726016966702) (lf 12819308727) (lf 12819308727)) (lf 7986667543) (lf 113039213253971786519461942)) (node (node (lf 84023517546408279848181766) (lf 9371810759746200797200) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115557138605) (lf 9371810782835944980538) (lf 106115557138605) (lf 106115557138605)) (lf 17114587343) (lf 9445872513900345000124)) (node (node (lf 53328528744465) (lf 139646433132568) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197744829) (lf 1135020369217814600) (lf 141300197744829) (lf 141300197744829)) (lf 16577798375) (lf 9482770504547611443392))) (node (node (node (lf 122887) (lf 3162467) (lf 122887) (lf 122887)) (node (lf 131404458762415) (lf 9371909846634584522782) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416656526) (lf 1540156) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17248952553)) (node (node (lf 1187857) (lf 1144021520621748288) (lf 1187857) (lf 1187857)) (node (lf 12953526453) (lf 927851486481285172) (lf 12953526453) (lf 12953526453)) (lf 66526963769429) (lf 9372063017957968363734)) (node (node (lf 10671579283) (lf 8855446040869469945872) (lf 10671579283) (lf 10671579283)) (node (lf 35738356146207) (lf 9372026955618059157562) (lf 35738356146207) (lf 35738356146207)) (lf 123709890896033) (lf 140204578889919)) (node (node (lf 864779649745649808) (lf 9150395794262824747036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1663171) (lf 9372026963314640552008) (lf 1663171) (lf 1663171)) (lf 1958123) (lf 3244303))) (node (node (node (lf 1171595) (lf 3277173) (lf 1171595) (lf 1171595)) (node (lf 8781505959233624260750) (lf 927843789497122862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12396716473473078755344) (lf 2023667)) (node (node (lf 7674638256168252850312) (lf 136353267867768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610987) (lf 9372062981116543303732) (lf 138001528610987) (lf 138001528610987)) (lf 136354476007624) (lf 141303956299961)) (node (node (lf 34636831121423) (lf 113261374980120) (lf 34636831121423) (lf 34636831121423)) (node (lf 96114251527134608588390430) (lf 1008919579114340416) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 942183) (lf 70927023808577)) (node (node (lf 1368201) (lf 1144000075715477532) (lf 1368201) (lf 1368201)) (node (lf 8412634141899923931268) (lf 9371954907919625748556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980517037) (lf 3211553))) (node (node (node (lf 11611119749) (lf 3244417) (lf 11611119749) (lf 11611119749)) (node (lf 16308986039) (lf 9298059828740921819182) (lf 16308986039) (lf 16308986039)) (lf 8855378520966094717072) (lf 112434676557187076642734132)) (node (node (lf 5704687641) (lf 8264925050528321617936) (lf 5704687641) (lf 5704687641)) (node (lf 68723570810925) (lf 1008919578443251766) (lf 68723570810925) (lf 68723570810925)) (lf 1663131) (lf 17114816755)) (node (node (lf 8191075032088930599054) (lf 963880277192015896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015642808479) (lf 9371954901322555981888) (lf 105015642808479) (lf 105015642808479)) (lf 1876069) (lf 116061638510497148122693696)) (node (node (lf 32438747488267) (lf 8855256897381701435422) (lf 32438747488267) (lf 32438747488267)) (node (lf 128107668971721) (lf 1117015866715603040) (lf 128107668971721) (lf 128107668971721)) (lf 13503521126143666995246) (lf 3211583))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 927847086958313502) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044953874296242312) (lf 1144046260572897392) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140203907735783)) (node (node (lf 918828892453732490) (lf 13826023448) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 133053390700690) (lf 1117005968963469358) (lf 133053390700690) (lf 133053390700690)) (lf 16309182611) (lf 9298276040563618513076)) (node (node (lf 10182981059645553131524) (lf 6715425569931664982032) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 95509714830349899919622172) (lf 8855446061760190873654) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15101304989) (lf 70926889558077)) (node (node (lf 1318945) (lf 1144026463994478616) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751548574) (lf 9372062987713613070400) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 2007269) (lf 141304358904033))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 113260301549598) (lf 12684992677) (lf 12684992677)) (node (lf 1679557) (lf 9372081014206750490710) (lf 1679557) (lf 1679557)) (lf 9372026984762365821102)) (node (node (lf 113811198697611) (lf 878307492667850806) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819292311) (lf 8264961099116549947444) (lf 12819292311) (lf 12819292311)) (lf 135804250415255) (lf 136905775538359)) (node (node (lf 963857191810515078) (lf 9371846788543219826704) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100905971885) (lf 9371846811632964010042) (lf 139100905971885) (lf 139100905971885)) (lf 70925010280529) (lf 69826975227967)) (node (node (lf 87046201075363972919820304) (lf 1144037459110920216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197728441) (lf 1117002666804412488) (lf 141300197728441) (lf 141300197728441)) (lf 16175145191) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746027) (lf 9298239963929923944478) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750395977) (lf 1949806) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464106941382832)) (node (node (lf 14026940559) (lf 963880284506996808) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399019) (lf 9150503893848021368884) (lf 34638710399019) (lf 34638710399019)) (lf 103971162662587912732344344) (lf 9372058511608756486326)) (node (node (lf 4093911069) (lf 9372026932528314974224) (lf 4093911069) (lf 4093911069)) (node (lf 34638576082975) (lf 8265042170506912530496) (lf 34638576082975) (lf 34638576082975)) (lf 9445746397716005191888) (lf 9445881521099734106334)) (node (node (lf 1008911880453062800) (lf 9298023790048298139676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55531042054213) (lf 1080977173957705804) (lf 55531042054213) (lf 55531042054213)) (lf 16040943819) (lf 3195157))) (node (node (node (lf 11476787339) (lf 3228023) (lf 11476787339) (lf 11476787339)) (node (lf 16174686383) (lf 7527136368864564609070) (lf 16174686383) (lf 16174686383)) (lf 132505178595529) (lf 68727597867093)) (node (node (lf 14161207443) (lf 900799095143333904) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 8855301946572114755638) (lf 35738222026805) (lf 35738222026805)) (lf 1810635) (lf 136905641238745)) (node (node (lf 88521357615247) (lf 1116991671687872536) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691372719) (lf 963875879145603136) (lf 106115691372719) (lf 106115691372719)) (lf 1892581) (lf 70926889590881)) (node (node (lf 1515697) (lf 927837191353516062) (lf 1515697) (lf 1515697)) (node (lf 179227241021446) (lf 117661569302612) (lf 179227241021446) (lf 179227241021446)) (lf 16980222125) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 1053944579064430763) (lf 9150449838557864919070) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15772278987) (lf 1080981565829988436) (lf 15772278987) (lf 15772278987)) (lf 140203907735727)) (node (node (lf 17043571204107) (lf 878307491057238046) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443187381) (lf 1135002771931168814) (lf 16443187381) (lf 16443187381)) (lf 7852466261) (lf 1135043461982748852)) (node (node (lf 47830836387863) (lf 927843787483856912) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115557187757) (lf 7527136375461634375738) (lf 106115557187757) (lf 106115557187757)) (lf 8523620447) (lf 16980598973)) (node (node (lf 35736342749209) (lf 131955220676632) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 9150503904843137646664) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 141303956250849))) (node (node (node (lf 1122437) (lf 3277145) (lf 1122437) (lf 1122437)) (node (lf 34637770743823) (lf 1135020366399242270) (lf 34637770743823) (lf 34637770743823)) (node (lf 131406606508239) (lf 9372063005305799114848) (lf 131406606508239) (lf 131406606508239)) (lf 70926084202577)) (node (node (lf 113811198828687) (lf 113262785462336) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 837768492375031860) (lf 16577388695) (lf 16577388695)) (lf 999917878962176150) (lf 136905775440087)) (node (node (lf 7896026205551422750854) (lf 1008919575893114896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9298023808194401632412) (lf 1008919578711687226) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 106390194929471084095537184) (lf 141304358985919)) (node (node (lf 123705863954589) (lf 7084261378811794538524) (lf 123705863954589) (lf 123705863954589)) (node (lf 7121298999747529801888) (lf 9298122893429356281928) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15638241481) (lf 3293443))) (node (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 900814489111822380) (lf 131403384938639) (lf 131403384938639)) (lf 62127843418129) (lf 7986896979)) (node (node (lf 114910844559503) (lf 1008918479804039244) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107355) (lf 1008905279020630068) (lf 12685107355) (lf 12685107355)) (lf 136904298930391) (lf 70926621139033)) (node (node (lf 14832378013) (lf 900806791724777496) (lf 14832378013) (lf 14832378013)) (node (lf 69823216672815) (lf 9371846814931498893376) (lf 69823216672815) (lf 69823216672815)) (lf 9445746397715736690848) (lf 9445881518900173848766)) (node (node (lf 1026919682631049348) (lf 8855355975473992138780) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 1080976068271833164) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16175161517) (lf 3326229))) (node (node (node (lf 10537279627) (lf 3342711) (lf 10537279627) (lf 10537279627)) (node (lf 16174686353) (lf 8855301942174068244526) (lf 16174686353) (lf 16174686353)) (lf 123709085556937) (lf 68727329300565)) (node (node (lf 3556974611) (lf 927827294809194512) (lf 3556974611) (lf 3556974611)) (node (lf 33539064504349) (lf 900819986669961270) (lf 33539064504349) (lf 33539064504349)) (lf 1827019) (lf 9445854497302812360888)) (node (node (lf 122606352326799) (lf 105558753935384) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200686117039) (lf 1135012667535818816) (lf 140200686117039) (lf 140200686117039)) (lf 1925351) (lf 70926621089889)) (node (node (lf 1908921) (lf 9150368773764572102686) (lf 1908921) (lf 1908921)) (node (lf 5436416069) (lf 138552290541652) (lf 5436416069) (lf 5436416069)) (lf 1135039063197843628) (lf 3326251)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 927851485004890142) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1144037459110920276) (lf 44535388921925) (lf 44535388921925)) (lf 131407411798191)) (node (node (lf 9961448974183116652550) (lf 113262785183774) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098981675520925860) (lf 9298167915131978907694) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 7986683991) (lf 66528440148023)) (node (node (lf 84023517438318590189256710) (lf 8265006115321614434320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399665309) (lf 8855301948771138011194) (lf 103916399665309) (lf 103916399665309)) (lf 15101321375) (lf 16980549853)) (node (node (lf 35736342732817) (lf 123151745450008) (lf 35736342732817) (lf 35736342732817)) (node (lf 70922862567457) (lf 1008919579651211336) (lf 70922862567457) (lf 70922862567457)) (lf 909415) (lf 9482770506747171700928))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 1134993975838146590) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491791) (lf 1228822) (lf 131406606491791) (lf 131406606491791)) (lf 16175194289)) (node (node (lf 7600842271574581174410) (lf 1080971125838446656) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639157) (lf 9150449850652492824628) (lf 12416639157) (lf 12416639157)) (lf 1777753) (lf 140204310421687)) (node (node (lf 10671595675) (lf 1144027564714475536) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211759) (lf 1116994970223018042) (lf 35738356211759) (lf 35738356211759)) (lf 123709890961617) (lf 141304358887647)) (node (node (lf 106113677893777) (lf 6715425576528734748700) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933327044768) (lf 9298167929425630068808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9150666052579048063176) (lf 3457291))) (node (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 9150395804158429397038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 62128917192721) (lf 2007283)) (node (node (lf 14027071633) (lf 117661570195542) (lf 14027071633) (lf 14027071633)) (node (lf 12819325099) (lf 8855446060660679245876) (lf 12819325099) (lf 12819325099)) (lf 136354476007638) (lf 136905775554777)) (node (node (lf 1302559) (lf 1008893184392282136) (lf 1302559) (lf 1302559)) (node (lf 96114251527134608856891438) (lf 9371864829330008408128) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 942181) (lf 70927023841377)) (node (node (lf 1035927981531652230) (lf 1080977170736480284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713432342661) (lf 9371909871923351961676) (lf 112713432342661) (lf 112713432342661)) (lf 16175112397) (lf 3293463))) (node (node (node (lf 11611119761) (lf 3383707) (lf 11611119761) (lf 11611119761)) (node (lf 16308953269) (lf 927851486078631982) (lf 16308953269) (lf 16308953269)) (lf 132506252353681) (lf 112434676557187077582258228)) (node (node (lf 1946361861) (lf 8264916043329066860560) (lf 1946361861) (lf 1946361861)) (node (lf 68723839311917) (lf 8265060179407863906358) (lf 68723839311917) (lf 68723839311917)) (lf 2056403) (lf 17114833147)) (node (node (lf 105014031999119) (lf 1144019866924613656) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911243935) (lf 8855446067257749012544) (lf 105015911243935) (lf 105015911243935)) (lf 1925315) (lf 116061638510497148659695712)) (node (node (lf 32438747504683) (lf 810734799982854174) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013061) (lf 1135024767666978902) (lf 119311039013061) (lf 119311039013061)) (lf 69826572574767) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 12684992683) (lf 9371846796239801221150) (lf 12684992683) (lf 12684992683)) (node (lf 14027432133) (lf 1144050653250650196) (lf 14027432133) (lf 14027432133)) (lf 140203773255855)) (node (node (lf 113810124972175) (lf 878307492130979886) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639127) (lf 9372026949020989390894) (lf 12416639127) (lf 12416639127)) (lf 135804250415315) (lf 113038991888536552793096246)) (node (node (lf 84023517546408279781031942) (lf 7527172381168909221904) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557138589) (lf 927851486883938362) (lf 106115557138589) (lf 106115557138589)) (lf 14966972575) (lf 2089087)) (node (node (lf 53330676293657) (lf 1117010363385823256) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389089) (lf 1144027568472571976) (lf 106115691389089) (lf 106115691389089)) (lf 16577847527) (lf 9482761497348356702400))) (node (node (node (lf 188423) (lf 3195235) (lf 188423) (lf 188423)) (node (lf 131403519221903) (lf 8855446048566051340318) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 1556542) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175145169)) (node (node (lf 44532435656719) (lf 918844288233209928) (lf 44532435656719) (lf 44532435656719)) (node (lf 16711622837) (lf 900818887158333492) (lf 16711622837) (lf 16711622837)) (lf 53332287332377) (lf 9372063017957968363702)) (node (node (lf 10671579275) (lf 9150593946049359642640) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956079) (lf 9372062984415078187066) (lf 69823350956079) (lf 69823350956079)) (lf 141302345441489) (lf 140204310388959)) (node (node (lf 1008894837821505680) (lf 837755298235498524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1728707) (lf 9372062992111659581512) (lf 1728707) (lf 1728707)) (lf 2056427) (lf 3260687))) (node (node (node (lf 1269899) (lf 3309941) (lf 1269899) (lf 1269899)) (node (lf 7583834161) (lf 8855274920576303972398) (lf 7583834161) (lf 7583834161)) (lf 12396716473473078722576) (lf 2056435)) (node (node (lf 1204243) (lf 139651802751102) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 7084387493895012302902) (lf 12550758555) (lf 12550758555)) (lf 1007709) (lf 136905775456473)) (node (node (lf 34636696870935) (lf 95663149137944) (lf 34636696870935) (lf 34636696870935)) (node (lf 96114251522628260181950494) (lf 1080977173152399424) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 843811) (lf 70927023743073)) (node (node (lf 1908903) (lf 8855446047466539712540) (lf 1908903) (lf 1908903)) (node (lf 1026930679425286276) (lf 9150666036628746534988) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16174915757) (lf 3244321))) (node (node (node (lf 13758734493) (lf 3277185) (lf 13758734493) (lf 13758734493)) (node (lf 102266796671122) (lf 9371846805035894243374) (lf 102266796671122) (lf 102266796671122)) (lf 8855446076609906966672) (lf 139104933028083)) (node (node (lf 10182836931263069306884) (lf 8855220860888101011472) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 68723570745373) (lf 1080977172481310774) (lf 68723570745373) (lf 68723570745373)) (lf 2056347) (lf 17114816747)) (node (node (lf 8191210140627843104918) (lf 1008916274136809496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 9150666030031676768320) (lf 140200551833775) (lf 140200551833775)) (lf 7852564549) (lf 116061638510494949099438144)) (node (node (lf 90067113590792198824411146) (lf 837756397747126302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 1135030265225117792) (lf 119311039013001) (lf 119311039013001)) (lf 13503584177088541573166) (lf 3244351))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 864777995511398430) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045320) (lf 1135043459364651128) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132507192058063)) (node (node (lf 918828892453683332) (lf 13086916632) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 1482805) (lf 1144027566727741486) (lf 1482805) (lf 1482805)) (lf 1089988771729391762) (lf 1135043461982863540)) (node (node (lf 10182981059645553180676) (lf 7896017190651223769104) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 95509714816837451367415836) (lf 9372026953419035902006) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16980353229) (lf 17249050875)) (node (node (lf 18144022470673) (lf 13825114136) (lf 18144022470673) (lf 18144022470673)) (node (lf 9371810785588751483038) (lf 9372081002112122585152) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1876165) (lf 141304358772929))) (node (node (node (lf 873778601320824964) (lf 3293521) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1417381) (lf 963883580558852126) (lf 1417381) (lf 1417381)) (node (lf 1810637) (lf 9150666047623862812768) (lf 1810637) (lf 1810637)) (lf 9372026984762097385646)) (node (node (lf 96217938911367) (lf 878307492936286266) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454263) (lf 9150404814656219037748) (lf 16577454263) (lf 16577454263)) (lf 135804116164759) (lf 140204444672231)) (node (node (lf 963870386419851410) (lf 927853683088654352) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 139100905971869) (lf 8265060181606887161914) (lf 139100905971869) (lf 139100905971869)) (lf 53332287299617) (lf 115457138711704186097745982)) (node (node (lf 87046201075363972919787536) (lf 1144046255204073496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557105825) (lf 1135017065582329928) (lf 106115557105825) (lf 106115557105825)) (lf 16712016103) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3211631) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 9372026940224896368670) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 1998964) (lf 62127843418185) (lf 62127843418185)) (lf 1990771)) (node (node (lf 88520417992841) (lf 1008916280780783688) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819341499) (lf 963883582035247156) (lf 12819341499) (lf 12819341499)) (lf 103972048106303450790821912) (lf 2039929)) (node (node (lf 10805813403) (lf 9372062961325334003728) (lf 10805813403) (lf 10805813403)) (node (lf 69823216705583) (lf 8855337980866691924032) (lf 69823216705583) (lf 69823216705583)) (lf 8302034753247350751392) (lf 9445881521099734106302)) (node (node (lf 352291) (lf 9371810766343270563868) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 1117005970976735308) (lf 55531042086981) (lf 55531042086981)) (lf 16040943787) (lf 3227925))) (node (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 12953460909) (lf 927847088032055342) (lf 12953460909) (lf 12953460909)) (lf 114912858284177) (lf 68727597867061)) (node (node (lf 1269907) (lf 113259361533968) (lf 1269907) (lf 1269907)) (node (lf 35738222026781) (lf 9150449851752004452406) (lf 35738222026781) (lf 35738222026781)) (lf 2056413) (lf 136905641107641)) (node (node (lf 88521357582479) (lf 100061195714584) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691372703) (lf 1008911876090396736) (lf 106115691372703) (lf 106115691372703)) (lf 1925349) (lf 70926889525345)) (node (node (lf 1450121) (lf 783713202218582046) (lf 1450121) (lf 1450121)) (node (lf 1468229559387750406) (lf 123159127523412) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 1135039063198040268) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3260741) (lf 286739) (lf 286739)) (node (lf 1053937981860438154) (lf 9298023791147809767454) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893197963) (lf 1144031961552699476) (lf 13893197963) (lf 13893197963)) (lf 132507191861423)) (node (node (lf 25840603766799) (lf 900806791724818462) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058213) (lf 1144009971320127534) (lf 12685058213) (lf 12685058213)) (lf 6241820741) (lf 2023543)) (node (node (lf 47832447000599) (lf 8264979093723850162192) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115557187741) (lf 864793388674187322) (lf 106115557187741) (lf 106115557187741)) (lf 15101321431) (lf 17249050869)) (node (node (lf 35736342749201) (lf 138552290541592) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356260897) (lf 9298077857433082495048) (lf 35738356260897) (lf 35738356260897)) (lf 15369543845) (lf 141303956250817))) (node (node (node (lf 13221568645) (lf 3293529) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585067) (lf 963857187447930910) (lf 61027123585067) (lf 61027123585067)) (node (lf 122609573945487) (lf 9372063014101892137072) (lf 122609573945487) (lf 122609573945487)) (lf 16175194345)) (node (node (lf 6420178585566483398790) (lf 107215269298240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802505322647) (lf 8264979113515059462196) (lf 135802505322647) (lf 135802505322647)) (lf 1108004270019068054) (lf 136905775440055)) (node (node (lf 2214797335) (lf 1080977169931173904) (lf 2214797335) (lf 2214797335)) (node (lf 1564735) (lf 1080977172749746234) (lf 1564735) (lf 1564735)) (lf 123710025179345) (lf 141304358953199)) (node (node (lf 106113677910161) (lf 7379409283991684235292) (lf 106113677910161) (lf 106113677910161)) (node (lf 9445602264933595545776) (lf 9371909869724328706120) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712081641) (lf 3318163))) (node (node (node (lf 13490004101) (lf 3309935) (lf 13490004101) (lf 13490004101)) (node (lf 131404458745999) (lf 8265042159511796252716) (lf 131404458745999) (lf 131404458745999)) (lf 62128917192777) (lf 16577896691)) (node (node (lf 10805715081) (lf 1080976073842098252) (lf 10805715081) (lf 10805715081)) (node (lf 16845873339) (lf 1080962874132299828) (lf 16845873339) (lf 16845873339)) (lf 136903762043081) (lf 70926621122649)) (node (node (lf 121508719763613) (lf 918821190502694936) (lf 121508719763613) (lf 121508719763613)) (node (lf 69823216672799) (lf 927853686309879872) (lf 69823216672799) (lf 69823216672799)) (lf 9445746396616225063072) (lf 9408965512754617893054)) (node (node (lf 12282355879) (lf 9150503880653881835548) (lf 12282355879) (lf 12282355879)) (node (lf 11953940565910847266820) (lf 1117004865827668044) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16980467917) (lf 3162391))) (node (node (node (lf 10537279621) (lf 3187075) (lf 10537279621) (lf 10537279621)) (node (lf 8855301943827497320592) (lf 9150449847353957941294) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123709085556881) (lf 68727329169461)) (node (node (lf 5704458259) (lf 7895909104260166680592) (lf 5704458259) (lf 5704458259)) (node (lf 68723570860077) (lf 8265042165009354391606) (lf 68723570860077) (lf 68723570860077)) (lf 2056415) (lf 9187586568371679461560)) (node (node (lf 87421577519247) (lf 963875879145439256) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200686117023) (lf 1144019866924777536) (lf 140200686117023) (lf 140200686117023)) (lf 1990887) (lf 70926621089857)) (node (node (lf 1908873) (lf 9297942726354516951070) (lf 1908873) (lf 1908873)) (node (lf 5973286981) (lf 139651802185812) (lf 5973286981) (lf 5973286981)) (lf 1135035764260307116) (lf 3178813)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 900806792530427934) (lf 11879686315) (lf 11879686315)) (node (lf 14027432139) (lf 1117024657037197396) (lf 14027432139) (lf 14027432139)) (lf 140203773452495)) (node (node (lf 9961448981879765196810) (lf 107212987596830) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1499191) (lf 9371954891426951331886) (lf 1499191) (lf 1499191)) (lf 5973401623) (lf 113039213253971786519593046)) (node (node (lf 84023517546408279848181778) (lf 8855301925681393827856) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 139100906021045) (lf 9150449853951027707962) (lf 139100906021045) (lf 139100906021045)) (lf 14967038159) (lf 16980549821)) (node (node (lf 53328528777233) (lf 131948912214040) (lf 53328528777233) (lf 53328528777233)) (node (lf 96718788228421268019740704) (lf 1080977173689270344) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 974951) (lf 9482770506747171569856))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 131403519221931) (lf 1144001175227105310) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071978771065200842) (lf 1310752) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 141303419363537)) (node (node (lf 7600842271574581174406) (lf 1116999922857476160) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12953526455) (lf 9298023803242437673012) (lf 12953526455) (lf 12953526455)) (lf 48934106603545) (lf 140204310323415)) (node (node (lf 10537361547) (lf 1116971880478834704) (lf 10537361547) (lf 10537361547)) (node (lf 35738356211743) (lf 8855446063959214129210) (lf 35738356211743) (lf 35738356211743)) (lf 141302345474265) (lf 141304358887615)) (node (node (lf 123705863938193) (lf 927840489754230812) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602263833815416992) (lf 9371954905720602493000) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1925227) (lf 3162383))) (node (node (node (lf 2885804043) (lf 3195253) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 7084387489496965791790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12396716473473078755400) (lf 16846348531)) (node (node (lf 14027202705) (lf 123159128334432) (lf 14027202705) (lf 14027202705)) (node (lf 12819325083) (lf 9371954894725486215220) (lf 12819325083) (lf 12819325083)) (lf 136354006221000) (lf 136905775554745)) (node (node (lf 18144022421519) (lf 1116979577059786776) (lf 18144022421519) (lf 18144022421519)) (node (lf 96114251527134608856891422) (lf 113262583251008) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 827427) (lf 70927023808625)) (node (node (lf 1450151) (lf 1080949679992766492) (lf 1450151) (lf 1450151)) (node (lf 1026932878649893058) (lf 8855446073854818779212) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16175112365) (lf 3326231))) (node (node (node (lf 13758603409) (lf 3178881) (lf 13758603409) (lf 13758603409)) (node (lf 12550840467) (lf 900815588623450158) (lf 12550840467) (lf 12550840467)) (lf 8855446076609906966728) (lf 112434528969722038816768052)) (node (node (lf 3557007385) (lf 6862972500923845558288) (lf 3557007385) (lf 3557007385)) (node (lf 68723839311901) (lf 9150503894947532996662) (lf 68723839311901) (lf 68723839311901)) (lf 1728667) (lf 16980599027)) (node (node (lf 122606218043535) (lf 113263120023576) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866543) (lf 9150593972437638709312) (lf 140200551866543) (lf 140200551866543)) (lf 1990851) (lf 116061638510497148659695680)) (node (node (lf 25841543503883) (lf 9150395795362336374814) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107668906181) (lf 1144031966921736278) (lf 128107668906181) (lf 128107668906181)) (lf 13503584177088541573222) (lf 3326269)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 1417387) (lf 8265060166213724373022) (lf 1417387) (lf 1417387)) (node (lf 14832771277) (lf 8855446079352376918102) (lf 14832771277) (lf 14832771277)) (lf 9372026984762366017742)) (node (node (lf 113811198713999) (lf 900827139535339566) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 9298276001523035996206) (lf 16577405111) (lf 16577405111)) (lf 119311441748119) (lf 113039213253971785714155574)) (node (node (lf 118209782145171) (lf 927851484065366032) (lf 118209782145171) (lf 118209782145171)) (node (lf 139101174472885) (lf 900822185693216826) (lf 139101174472885) (lf 139101174472885)) (lf 17114587295) (lf 70927023792239)) (node (node (lf 87045020344130017658339344) (lf 1144031961552699416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 963880277192114248) (lf 106115691323553) (lf 106115691323553)) (lf 16040911015) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 9298167906335885885470) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065200782) (lf 1605700) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 17248952529)) (node (node (lf 9731956873) (lf 113263120023587) (lf 9731956873) (lf 9731956873)) (node (lf 16711688377) (lf 8265042163909842763828) (lf 16711688377) (lf 16711688377)) (lf 66526426865689) (lf 9372063017957968232630)) (node (node (lf 12550660251) (lf 9298167898639304491024) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 7527172407557188288576) (lf 69823350956063) (lf 69823350956063)) (lf 123709622460577) (lf 140204310388927)) (node (node (lf 1008911880453079196) (lf 7379562406379015110684) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 9372081006510169096264) (lf 1613893) (lf 1613893)) (lf 1925323) (lf 3293455))) (node (node (node (lf 1400971) (lf 3342709) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 9297996778346138517550) (lf 11879702701) (lf 11879702701)) (lf 114912858317001) (lf 1990867)) (node (node (lf 188435) (lf 131954482479188) (lf 188435) (lf 188435)) (node (lf 16845856939) (lf 864791189650931766) (lf 16845856939) (lf 16845856939)) (lf 104576584825608356753915930) (lf 136905775325369)) (node (node (lf 34636696838159) (lf 1135002771930857496) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115691405495) (lf 1117005970171428928) (lf 106115691405495) (lf 106115691405495)) (lf 942187) (lf 70927023743041)) (node (node (lf 1450149) (lf 9372062967922403770396) (lf 1450149) (lf 1450149)) (node (lf 1026932878448541828) (lf 9372026965513663807564) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16980418765) (lf 3293473))) (node (node (node (lf 774704907479498884) (lf 3309953) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 133053390700724) (lf 963883581632593966) (lf 133053390700724) (lf 133053390700724)) (lf 8855446076609906933904) (lf 139104933028021)) (node (node (lf 10182981046451145162756) (lf 9150368766067990708240) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 95507501207548606221221916) (lf 963870381587464246) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9224371956932425629850) (lf 17114816699)) (node (node (lf 8191210140627843104910) (lf 1008918473160097816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 9298239982621621616704) (lf 140200551833759) (lf 140200551833759)) (lf 1908965) (lf 116061638501487749844697152)) (node (node (lf 90068884532267570048622626) (lf 8855274911780210950174) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1044953874766045380) (lf 1144037464479875168) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 13503584177088541540398) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p529675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4461e8579105e0f0c07c89ce8787144c4c181ad036e288c1e1837d0c322bdc3a2810b0d6e221e0938c34905f118c30b8cf918811d6e3ad8bdd0ee22f5a3adc76f0ee62f6225cc4b9185e1d8461344b98ee21d6c61543c788c615121e1c155016a30cc498808f15090b9e1e383c30afa311c38b8c3b0e1e312c2e885e50bb61c541df857b097219f433f82e7132e221c4bc875f0ee615e42d9899b132a1a9c2688afe85cf0f1c6258395186e0e4461e838d05ce237c172882f037e01d40e148df959e1dcc566482f905e2ccc60883790ec2306a417c75f0ee630541bc8b3085cf0f1c1e18c4b072a30dc1c88c3d11be0b9c4de875f127220bc1788c431372134450b49bd959e28c417881ad13ad20be17385230af624e417889b9112e28dc4fe857906e61a9c4178c49145e049c24c8c34937306b44de837913b524e64fa8aad06f22b42173c2e705ca26e40d689f491bf148c1e383c31896237c1728abd159e16cc268875f14662b4246fc523078e0f0c6258391187a0efc2bd88df1746230c58f875f0af2343c2d38a3306e613344ec48df8af616cc268893911be15e435689d905721abc37846ad8b661ab457fc6f103d6101249cc4d10b66148c6258395186e1d7c5198ad105e2276c0db8939089a31042318bee9467310c41789d90d5633224ecc155024e30d4086810b15fd20be36385550aa2124c35484c3189220bc67086968973312c1ca8c37072230f468c84b9182e2e943af8773183a304c28989d914662c0459a8373160630340858c3496030e5461b8c170ee6304c1738d1b036e24dc2268b01188127661bc81ad166a0b9c4ec4c0d82d2049c26585451603118c5f544b9872a30dc1c88c3d0ee21dbc3ad8c111746306c25c8c43099630345808c3502d204ae1528127824e00740954b01821e0434580837f146112e636684b90ede1d6c6248c0d11be306c35b8c709a37275c3b789d89a33265c3b7899899d300e4674497f842a0bfa121c2431865187e4c0877312fd08ee61e861f0c4a166411d4d1783a6168a11dc61f0b3e08ec0f84d1589ae11b426a4d13877a127c32984869a23099c1db436386c630f2687cbd107862ea2686c269076d342e38786e30d071a0c2f34d0981ce03a427f4d078caa15e2682c80b19ef21c4415439b873630f239bc7371889216643388588f831ecc3e047bd99ee19da169c7ab0f790b4616982d109fd340e30f8c449a031edc42a47ed8f661fb267fc513194d33f61b9828299f71f94438884699f318b462240b1816230ca67bc80f109a216a664c2b90de1196e32d8cc899eb2184679c86f101133c63de8cef909a1ffa3f4c7ab0fd10b261648c3899db08bc1024ceb8c9e1b4435e4ce982ae044a10dc21b1875339e43787ce818303046194ca78a02151264ec6490d961a5a389c649194d08762ca862d193902de2e08713043a17a205ac0b5003602da672c1590229091e1238c3899c708ac11686230b8e30e2670c83510d51e663cc8c4a8f371e6c6254cc19982206264dcc9b07c9337e437881499bb326c22c47d18fa2219c3fe4cdb991e1f4a36ac6d518851ede43787b699b3017c0134cd7898e335640a886f10511cde39b8c3c99a716541f24cd18b6211942034ccf8f7633364338818999720d442746378c6e3102362c65b0faa1b12664c2a70d89331e3dd8cc590ce1f42661c1190faf1ecc3eb458f8d8a31222c1c5830b1e07c2660c867109131e602f821b18f132fe16a883c997b0ee41ef483d80be171c10947a38f4620f42b147d58b220f923d7c7af0fa932ee2e0811a8fc721bc3f14cb98fd602543dfc7af0f7d32de02b821f843e30e210cc219187132d609881029967154c2a887250466180262ec13101be3172658c13101be125c08c4caf852e0a641408cad8cb63122655c299023932a63f288710f71329e365869c994b0fc41f24c9f993e30d2651c5250d9a130a36cc21118711a0e2b986828aaf21c43f24107818205ac0e141018aae154c11682c504090016083800502010e861d08c36887f1b64624443b887613b421f4ca18b7618c42f44c9f808630ca3d8c7b30f6132761f284571937205443788209933326464d8bfb0ede2d6a64dc76d0ee62d7a64ccc0117f21dc45ae4c9784da09a4541877314cd32366468c44992b037c0824c938d4232464348c8f909a206a107c20f18710e261c48c3c991b16ec318862499171a0c6234047808e30d22a0c541186d3226644845308aa2e52644c92d089e247a643c871102d0b2e1658c3a990b006c00984250105320e146829303e132061c88705060131fe1098c3898fb167421886330c4531ee2c2863f0e1e17a208dc0650486046a63cc2c9041531de32d857898eb1c8c1c8835a98e7108431f847c98e3193c2c2857898df122c07f4c6d805231ae24583ce8f4f08ac31585f882370b54109411786ba1ff43d387d1022e002408d469f838e16e42b1469b8d36156c34f4c698e2630ea633c59718cb00ec1f24c6387d60fd46218597007612541f34c6187d60f8262fc2a501c604b262dc65b050a0aac62d4c5d892e045262dc65b050a0a0c14f828f03e13166062847c98af08ac119820f00ca30ca62ac5b9045e1802629c0430196059c0584c5185860ab40718284989f08bc16281fe989b02ec06280d5186630dc119809982b6025e04b80070131) (q (ReplayFast.packedGroup 6 0x30d2155c2ab18910dee1bd8c3c86e30dc461e437d86fa30f208fc11f18690d961b28c3c8f2b1e5462540bf817e30ca083cc371866041c61e416b987a30dc0b58c32849f30f4622824f186510c66228c3308623102022c045186500fe01f8c3285630cbc3478109056119063208c4a873f30dc1cf8c3c874f30ec1d38c36847b311411e8c328c87190c62040d381a630da06ccc3701b23102066cc41019a30ca061c0c318650ea662583a91875035e06b8c40847330f411c8c32846b30e411a8c328f2f1e5c62546858d0a311a345c68b188d1a363468c468d0f1a1c6234b0198963284622432d865a30ea195c32b1875081e1038c38844b089461d4221844230ea10bc21718710a3e1478c3a852330ec1488c4695ff320c6234317862e30ea192c32518750c9e1938c3a863b0c7461d429585c6198414a4315862a30ea18dc31b18750c4e1898c3a874730dc1d18c3a873b30dc1ce8c3c8183030461b414b9876052c61b453b988214ec61b4543989630dc2a18c408a7f30dc620853f1885032e61b8c330196310257bcc37186a30cc6298c4089ab13546214123824630d2092c12518691bbe25a86610d1e1bba203cc4918b630ea201c4b50886101a1dfc3bf0886100a202c4b5077e10121ffc4b508860efc1ff4409896a0efc221840889a7134c621447f88fe310226dc4db1885135e26b8c4287b30f6461f43dd87ba30fa2cdc59b18911676622859d189116862d08c488b3f167c622464f988e193c624473f989230f439f8c44894b30d462484a518850abe61a8c3d055e312236acc470daa3122166c2cd18750a2e1458c3a853b0a7461a42cb859630e2153cc49054e30f2163cc3b058e30f257acc3d18be30d2311c623188911f623e8c4095a330cc62c8c4088f711ec620446188c2310222fc45f188111be2378c408847108c61f4419883230fa20fc41f1881105e20b8c40884310846204425884a30fa1e9c3d3187d107661f841d188111b62368c408e9b1d442f9868f065e1d322d1c5f30d1e168a21dc08b0be6110c21d40498212022c0244401896a110c1df84008413082461c42d598720b5461e411b987230f408d8c32859330ec1648c3c8b93172461c4243987a090c61c421b843630e2122cc3d188a091461c45c79872171c62245c18b8230e2032cc3300ca30e22c3c587187d00be0178c3e87ab0f5461f4033806630fa2c5cc470b1630fa1dcc3b9187d2b3e6198c49188231f46224ac39892314461a46558caa005c16182c505060a4461d4ac187da165c55ec03d12712ab63928c54946f0adc0e14a33807a0fbc62e87cf879e33cc3e74a3187de12544ca4a2f89020fac49c4a238506287e32a8c4693fb037c0ac812f022527d60e7825293b7037c0978ce893b3164c39285f88547071c627429b85460a6c0f849d7838e0054009820303fe015c4e7c22b015f02bc61942ad986a0ab462449cd853e0aac0f847cd88421f341e249bd90de1f0a15ac2b505291f3600b80150902021429f8153064e0c6414147b38f661f323d5c28705011b061e7880f0f56216c4dc89390ab6165c33b8c490d8e1b024dcc03d0251266e5f18c2d088a2ef24cac3cf11de0b9a1bfc37f0e9213f40bf4985892604b60968c3493030f3c47783e08f271e4c6254939879e241e1f288ef99be202226cc4d918850b6616c8c3c91d3037c07f811919ce1f0a46fc03901be04bc0ab811491a3037c01e849b119f04bc67248cd99d63122465c39302b2068a35ec6bd189122f648388ef01ee23a217bc2f70cf11aee35d8c48905f1b04624476f8b2e0f9234fc5930d3d1d6e2ca8c648e77071c01d805700211b0e09984c486eb0dd461e4129825230d235fc71f0c010d861b08c3c8d5b1b24338461f853a0aa40f845f198921cec61e45ed81be00e400845e581be312461a82ad0d8117462d685b10bd512fe2ca862b0bfd0f6e019858707b512f6019858707bd12de17b8229845230ea1ebc3d7187d08462d485b10c4101a6034813904210f162f885670bd9029e00b802100fd028605380a1004d010e021805b004d0f0e152827c86f315b42b986ba86e71afc2b786c285cf0f841f18595007631142188c32824f147c28c812685cb139c270874b0b3a1d22109c2bf0f060eba09bc1370272084a095c57d188e1c5c61d870f189617442f285db05ce04ac3ad867d0cfe0b945e6877317950b96625861f077e15ec1e28c4b0eb60e4461e83c30ebe1dcc5ed8b89119a2b042bc82e5164e0de41b98a1f15ea042c61a8127099e1ab21e1c75b072230f45eb8ac3171612f43b082e518862f7c59484cf06f20dcc5e98a21024e043461a412b8af60efc2be8c470bb617942e8870f0e2e0b9c6258c3b072230f41ca83c313022f341e28b8b096e2f344c08bdd097e310c2658c3717a6260407c89cd035a2884086812b186912de467867d09a215e462186ad096e2f4a1e1c3bf0afa311c38a870b0bca1744387871705ce312c61d8391187a1d7c1e1867d0cfe1dbc417898517a20f145c884d118861ab425b8bd4905f15c428986a70e8a185c289882f19fa0a02417c021082234223b7c57b105e0f143b784d10916310a417c8cb0af11dbe45e8578878f13441e343c38afa311c3878c4b0ede15ec38585e50ba21c5c1738c3b179e0f145c6865518961dbc4688983179e1d7c5f18395186e) (ReplayFast.packedGroup 6 0xcbc045818282f70614084808b02f506060c28109065e022c0c04539988614e461b4537988614dc6254535988614d462041bb837630da3c2c78518951e063c08c4a8e8f1d442f9832f0d1e1d1a3a7c5f3065e1a3c3a7474b8ea217cc197874a8e8b1d442f9868f0e8905be61a816f186505c661e8171186905ce61e81731865058e61b81631869059661b816518651cb6625872d18791ca6624872918951cae625872b18891ce66228739189101ae0358c3880cf019c619406380c630ca167c2cf18750b7e16f8c3885bb0b7461c42d785ae30f216dcc3905b630f2306c60d1889186630c8c4487030e0461e437786ee30f2052c0a51865129e62484a7186904860908c348d6f1adc624449d9886127462446b38d663122354c6a9189112ce3478109096513362668c428997132c621449f9886127c61a44ab896a1a3c25544ad821212d425644b1896a042434784b08de712d433087510de51bb63a8868f0cc21bb2378c7510d1e12d4378478d8f1a312a358c6b118911a9e3538c488d471a8c62444d189a2310a267c4cf188519463288c468ca7194c623467f8cfe311a375cc4b0dd6310a36fcc430dbe312236dcc490db6312a146c28d188d1b5e62486d7188d1b9e62386e718850a4e1498c46806b00d461f4253865e07cc2f9825284a30cbc04581f304a119163a885f30886191212cc5f301160cbc12c42558be607cc045825484af17cc19781f30116095a0a3c147186d053e61d814f186d05360a68c3682a3054461d4149829230ea384cc3b0e12312a383c70718951c6e3a8866105c61c6a385c70b188d1c5638a8c468cfb19f46234319863230ea388cc3b18961c4462347198e3230ea38bcc3b0e2e311a386c70d18752f4e6428c3e97a3311c6258c7b188103960728c3481c3038461a40e381c630d2194c32918751a263448c4682ff0614045832f02fd05e60c2810901160cbc0bc42a9855230d2120cc390482311211fcc39047e30ca126cc45049a30ca125cc3d0496311236ecc430dba3122370cc4b0dc2311a372cc430dca311a369cc470da63122020c0411869118e2318c4088e711cc62043f998860fe461f43fd98860ff462043fb98860fec62043f798860fdc61f447188e231025e5cc4118c630fa59acc4718e2312232cc6591891195e32b8c488c0b1814622462f8c5e3112232c465188111a62348c408c7b18f462046818d02311a2c0c581188d16362c68c468b0b161462343df87be30fa02fc05f1871016e02d8c328b33166462246098c12311231ccc450c72312a31ac635188908de62282371871091e622824718651cde39b8c4a885331142148c408c07180c6224633988a18cc620425b865e022c0f985f304b52cce62b8c38849330f41248c3287eb310c62083f5187d185630a8c448c27184c62246118c2231122e2c5c51889170e2e18c448b7716ec62245cb8b9630e21dbc75105c606141db436786ce30f2190c32118750c361868c3a876b1d440c2832f07691e3e3c78c4a863f0c7c61d430b861630ea1b7c36f18790ebe3a8832f05c60eba0d5c1ab186d06ce0d98c3686d30da461e47878f0e312a3c1c78318950c461888c3a875b061419782e307590ec63a88185065e0b8c1d843b38ea20cbc171818507650c8e1918c3a837306e461b4399987630dc1cc8c3c874b312c1d28c3a861f0c3c61d436b86d630f23c8c79118951e2e3c58c4a8f131e24625436d86da30f20dfc1bf186d070e0e18c368383070461b41c5838a30da0dec1bd186d12062408c4088ef11dc620447988f231023cec79d18951cbe6258c450e5e31222a0cc4b0a82310a1d5cc4b186e0eac61d463b8c76312a368cc4b18921b44623470f98961c3c62346e39896310c3718c468dd3312c3748c428e6730f46258733189110fe625843f188518c6625863118890e8662583a118790e6e625839b18752cc66348c4a965331046398c4a8c7f312c31f8c408c6f312c31b8c448a7b312c621853d18810e0e1c18c3c817302e461944a198921284621473198961cc4624473598961cd4622473d988a1cf462444a39886128c61a4177986a05dc61944a9986a12a46244743988a1d0c61e4741987a1d046244533988614cc61b416d986e05b4619442d988a10b46204531989614c4621452f988614bc62044af82121a3c25a84ae836b06d461b41b7836e30da0d7c1af186d036e0c284430116036a235c46b1881033e0678c36818f30dc0638c3288cf119c620447588ea310206acc3701aa3102062cc33018a3102068c0d11881032662080c918650e161c28c3c87170e2c61e42e185c60cbc0f982e082a70b8c0c281528c2f185c622460b8c163112303c607188910ce6228433186510d662284351865187630e8c44815b02b4619460f8c1e311230dc61b188910e60458443087111062f9808b088110f604585f3088610f2054c0a9186510de2f98443086d027604e8c328147028c619409f813e30ca055c0ab186510ae619842b188110be620842f186502ce0598c32870f0e1c61e4b1f991a312a310c621188918963128c448c5318a462246278c4e311205ac0b51865082e1058c38841b083461c4b03989a31021b9c37318911ae635c8c488d4b1a9462446ab8d56312235ac6b518910a8662482a118691abe3578c48853f0a7c624435f86be30f2152cc3d054a))) (q (q (ReplayFast.packedGroup 6 0x13c02884d509261adc1f084b9102a21bc3f7830919db050c040481d8b2a0fac6c381c70b7235d440e8849108e219c43888190fca0f9401b8007007a2bd41628cec984b287c2c28c8b099e16cc36a84d1184a11946d4c64503ce0efa612c71f0bce10342de85c11b5210bc3a28c250936038c64f8af51b3a049416282e1045e02b45304c25984630943b38c209b5318b41df843700a2146c5ef8c2b089625124e7c9cf0c0126f64de88149b4f059c1da81749b4b07ac0f68404890f367427f83bd01ca121a6d1c3bd090d368638e86009b3f0abc1b94d9d993e05bc07081249b3707bc1dc804f1b2e100a6ccc511086e13942a24d978b5a166c2bc4d95881a0de428d84369b2710dc27c874a9b23079c6094d8f852e1a7260fc62d0a4a307a6c6c1670249362e38786e30f25362638787929b0f17042c28d85843e17aa665c2291a5120762c2859507d6124c1f08c33103a332c6ba4d838c3e0a026c0c0e3054a0b541424d7f8066009a6b5c58b18751a7e39285930d3e35ac62a4d7d90ce219434c423580ca170411a8217041d2bd60ba8af48e5b16f432e82d90e0e1cb43804d7b891a04c4263486190de2182677ccef1095349e50f8d26946f030451b4d79843608326bbc6e31915090e12185c100ca083a3fcc86f0ff135d62c9862d1ae71c7c2fb4d718dfe1d3a6b7c021015d35b668586009aab170410f8d549ad7212441fc867107d35a63878c628993149c09984c89acf060c073813f050935960b488869ac70b2c36c4d61846e31ea6afc0bd0131357616182849ab702f40ab80929ab31c5c6314d578e6e18826aac5850e2a109c2f74d538b0a30ea6a8c6510af1353e38b85e89a9b1c542138c62998f331c08e4bdb848a2f6a2f6c1c700ae17b26a5c5410f3935261438289058e09f232fc65f090d351e16c865d05093516115822d00be083a6a1c0e30251350615c86ec9a7f1c3c6454d3d8b762cd269dc2870d1534ae327871d0e4634aa69cc5c70af1211643788449a6f086c1074d3584361b62699c2650c8934c62888c16904f20d44134d2f8c9e1b44696c72f0d7534ae36886ba9a531c5c1e24d2789fe34242434d258072057c0894d2180ae3482691c05500be3486116809a9a3f109425e4d1d8f7202524aac8eb013a255268dc05b0105345e043807f082602ec22c4d1596622c02689c0bb0296029a688c221044a07c2687c0331819343628085469a1708bc2e0821f1665341e2e08b3299ff15f467f45ff846618b439185fd8bfa15642ff4cff805612441e74cfd838e00e40af8057045a026c3dd88670f4a17b601585ec99f30374015801098f7017c107821718f533de111822703e133ce316852b08b933ae0ba812c99d332b43d54875887e21d2672c2290789264e4c9811112a5338e680867699c333dc3e24cd980ae08b410247bd892200ac2be87bd079d2036433880c99a3109410f808699931244015857d02060f3c40787c8997f0e640b581be997b32a404d4cbb85860b24653c5b904620812650c21f041d32363398777190f215c4388878990b09ac3224c838b0a17042bc4c7d8a9a118a63dc21903e131e631585fa98ef09143104c738c9e1b4441747cb906a1f2a3d4c7a90021203e426880e98e3052c0424c69845217ba632c0210101318e2c285e690eb32b4417487390ea21ca62fc43f0e660dca62dc497007a0f8a62cc5b30de5315e2dd85bd0e95314e36384da98a304bc29f44eb89d612c241dc86f1076158a624c13905c1311e2ce8c438b76340a308c5650ace340a044c6170c2215e2042c085002a0222620c167025930f624984d28ca700f41f446518ca6194261cc033008530de009801b00fd30d62b78c8a946f05ac0574401822204b21ffc40d086d07be1ff81ef0801194632884fe9463327c02282b0945f1e8400846278022321c3d046258c4e15b431249f58e6a05fc39b4811906a20424e6c64f0d75265601e83e48f9b0fac20983c107b51d4615788868d1f102c21b46558caa311a330ca37186d17ce5188c40865f28bc62042e3939a31220f9c5f3065e07cc4fa429b853630f215ac2e30cc20ad230fc61f18690dfe62087cd188506164ca8c4081171d440c2868f01160dfa1e1cc3d078630d2034c069187104de09b8c38824f049c61a4c458ea20b8c0c28d0c84230844622437986f23122627cc471886344c61a4c3f9882345462142e58ea20cbc17246838d06311a25ec4bd187d312e3a8818505c634421edc3db187d30ce6258c471a16310a050c0a11865010e61a804318650b9e1738c40989b17cc3478d1684270b8c1978212878f1d441e3423b8476311261dcd07188d233663b8c48896b311c4668c4a816f312c61d80b71871110e3a884b5088633fa60bc4b50ea2110c653465b9892196c61e42d198720b4461d4c13896a3342608ccbd187d303666c8c388b07160c61f4bdd99c631125edcc3d187232fc622483d987220f46224bd5987630e463c8c3c8d8b1b146244749987230f465d8c328a9f12d40c287510886153a0d6c1ad186d06c60d88c3682d330dc61e8169186905d661a8c3d02ea30ca0b3cc37186a059c619454b8ea2110c0c2854a8a8b12d43a884430a8915263a88185096a15222a6c185096a1d44221854c82fb1d44347832f0e9104260c28109065e05f22a3c4b5030a110c2a341838212) (ReplayFast.packedGroup 6 0x10d40b9881b0b0a16ec3278391075e22dc45a88b3099622c434448b58eb21db445d860b116922c6011859d105e1aec138861d18fe0b14453485383ce3662419c64f0daa322a38ac73f049e18820b9c5850b7607bc36a859d0c9e1cfc12786bb042212741df8c8b0e161c546a884ff02e636c240dc1eb03da0efa3dac1db03ba0efa326c59d004a34f2325c3b9187116b61c681c28aab1c8434c44df8ad616b4021848f809e0efa02cca1f00b2308a20ac70b0e2a13fa0b0c03d01be189c1f2405980b205761dc8d1e80b3161450f80e9086210d421983eb03de22c402c80e3189e0574387870b0e2a1c840be84ff02c23614344416182de0e4464f80e300b60a346ce8123099609c40a081470a560ec45bd415d993e038c0f78a1f0d16322c14684cf0b661b8c26883bf072204940f3804f02ce369c021852b1165016601585850b2e00f406f849b05320f9440a8817103621bc438884d0fde20243d087d310d2234408e811902c205746c485550ac2192c3268ac1079a004424780f901f6105426f883310a61ed402c82c51b6a322c381870f07220c0a6dac6c70dc61c8434d4d898d421a7438e87210d8e18c42a08d88916322c4622c0e3147522c6074824f00b616142dd8597086210d41f5803d09360f9440d884d0fa6366c6d883bf03da16641088c3b0e6e007c1de80af096603046228395116136c60268051015d366e06f815502d604bc08a4d918b8e36426ccc1e9077d354601180631aa136461238c7e9b0b133c2434cb18b3e0752361c5270d85206601e8cb087bf327c0ba824f015d03a6074843b08be20641ef4ced854a3572655c15f1955329e0e38ca69033287c1f580e90eb620644338849102e21c43f287a10876119422f803b0b2a161467683a0903b038c30f881c99db071c2dc8057046217b46538cf90c020b0c14282ad0e4a0a9264ac7331b3d309602a8cb701050e862e08d84820f0e840834203838e080a40ec281050a0a1c16183068cbf287c64544bd877a197a074c0e9084a03a425e44b18da2322a139c0c1010103a6279870f0b0a207450f859507d607bc231845f08ce11942178c63078a15b42db85c1042a122c015827309260f8440b88710fca03a436886850f260a44151873281d3165424983e11032219c4248c630b8212ac2588aad01d228ee64f82a502ea048a139c70f0b0a287c51d86d118e61a141568273192a316a51dc595092a0f8440a881910de219c3e18849155a2bd409880df192a03fc00b802119d913ce50f881d1b6213cc22f8a3b0979307e40d884d0fa6205443787c3007a04c406f8cb1184a03f251dc3eb0b2a28ec24983e11032219c424881710e21f9440a886f1052287c40e8db109e610ac217846508be122c01589810aa6307c38587151a12325415684a7050a13fc16e8d870e46315264ac81b109a1f4c40a886f0f8600f409880df1962040c612c2970f55307e24585850926287c1f586830d16318c1e286c70b661ac414885c1042a131c20282a3026604c4026816b181f038c0914a3b943e20746d884f308be12f42c2881d143e36c4279842b085e1194233845f0b2a0fac245802b147616cc202804f18420f9449c8815102e206c2a9886f10e221343e187e50fa6307c3458c0f0521307e50f870b0e2a19fc684848705020a5c6584c0f8b0a287c3458c63078a0a1c2e082150546016c0408af50286325251dc585143e1a0c612870b0e2a34246d184ff1476361c24b874b181d13ce0f783b9183e145c21b84f3081a103c2568d9b01c6327c0134c1f9b22366460f84971b670ab46d74d918b6236443224db1903a16541f586cd0e3e12541f088191036219c426884910d21a5c2aa855f1aea117c6d684bd877212f26d7c0e3193e04a26d6c48b005617ca6d5c2a718bd2bd664f8af49a87004c057481d903a34fe3718a1f0b0a34fa40eca1f103a308e14885850e2e1a2a40ec81d084a20741efc58b077200cc1ef47b18f620042610c037007a0ab46a1481d9842207422f840b086e144428b851d0a36308c36a84d4984718b438f8c23093636a60718c9f02492076610881c984b1c7439182a706e5308623288bd8b6236a240ecc250e2a1c2c2c287030056287c40e846308ce10bc21583fb07fa22f436a8689050e0a341498c210b721d2411a874b03e20b8c2d086bc984334242ca83eb09aa124c252849d07c200f406f84ff102a205c40c806310de21c443387ef0f42212461086010e46361e15382d7050930861158d870b820b7463f4a3b855a327c0b7812c917b3094385881d08561c542178d0908ce118c50f871f0e8a36ac267867f1b46121c14184ff093604e409f88bd184206f40c88a3a9b5716146d585b70b7236126d5c585143e1a2438f8c250e1620742158715085e119c23187030b2a0fac26a849307c2205440b881910de21c443387ef0f422124300822b1b56327c24f84ff00c605bc0574dab850e00ac01e80df1b0e342c3a44d87838e00440fd81f7060e0c040a18145071a071241fc83f0ac52076612870b0b0a1c0c50f859507d618b440e86d50d12361c26585111b2a10dc1dd840f1b2e0efc026804f004e038c139803d06e60f9438e874b10321d2443385b9109217da6c3c6d50c5a16546c384370a2e13526c3c585143e1b54344828707d60eec206840f0bd6365c59a8215077e)) (q (ReplayFast.packedGroup 6 0x34ae21283da8e2b167438a49b9855a26e2691c0651a3f0b2c10d85e58b821b622aec57d09220f3c4048cdf07ca165c656855d0ab6164440987b10bca037406f86c7055a33a43de4d178b2e0f82689c49302ce221a62cc15f0d8b129415688868d830a0c16182048cb31cbc310418589fe1964243400b804a15f41f5800b03de12240158dad030a0f3c24984971012337c07186c5055a1b02362ccad0b3a07bc218803b004a12246d2857d07d606141e78493092e20241568cdf0d8a20bc62c872e8d8316543ad83e5193e26e2108c72f087e1aea005c3eb004a15f40158491079e202466f800b042200ec3ad893907c61f542ad855d09261b0465680e3055a20bc3d586c70f791b0624985bb0afa00ac24883cf1026037c3d88cad00aa32dc02b8ca91ac508461f580250afa00ac24883cf1012337c0058211094a327c65680e3055a1eac36089b90fa908461f580250afa00ac24883cf10261ecc4048cdf001600f449c83e30faa156c2ca8493086216ec6568ca90452343c1088019009e365c1df42118862016c1f580250afa00ac24883cf1016208c005807f1a2e02fc04f80c10a560efc39782109a1f037c0a1814b195704bc07f4ca98afa00ac24883cf101e216c14487bd0cf21b1c3828d2c911715646364871845621961188ca09023348465481fc8d5b014406d44df8b3a1cfc22f84cf0cb506262ce86570e721aea005c0250afa0fac2cb802b092224e401d803d188a21c4219843508620fac012802b0b2e15f42488939006e002401d803d1302124c0718a2f09be19241e7881100161eb42db880f10b608a40c4804f077e16c42f487030d5a2cc20c4c22901c6016c1f580250afa00ac24883cf1016208c40987b3008615dc1de8865084e32ac03f8d17111602740608189112d32ae0a18149020a13fc14382cf050528be2be802b09220f3c40987b3051204140a28d8c90e300942be859707d600ac24883cf127200f4071803b101221144c08493006e2ab465080ad024921be01d849b1955219e39b879290cb174468d80bf077d215e0e385b90f4521362f585e7042a1c0c18345e599be0f941f1855d092617943cf48358b163042401c15f115d200640188008fef200c3fb47e190061f82008c83500211f7e41a87de8ac721342b147a9909a1ea2425c84d10951e9643387a48f8f219c3e3484390ce2192420c871145d20e64388856901721c440547f190e21fc23e2c8710f891e7e437879e906f20e441b45639082158a3d6c8430ac500463d680108f4b1e94008479f8f3e0042650c05f0b823282519c02b14652dfe5bf879c99f336d436a4cd99b3605d243ac29710e93346691805a8117147c0454ca5897e18c2341c5850d0530ce2c28c3298d316146344c23943e308a63ec51118f931de3928d2a98db071c66c4c5d817a344a5eec59d1a792cce0198cd08787038c1e14acf8b762b3a151c5b905452ab62c98aac878f14441e348af807a317240ec23317b92056636803283ff071c0ff4205838e0812100c1c7040107f60e381fc8203015c08047e58076329222fccad08bd1e862e38c768e77015c65345f381ce361a2f6c3b91ad5119e1dc8d0e88cb08bc59943d987720f621ebc3b907ad0f6e1dc83da87bb0ee41ee44118776104222fc59d054e347a120c0df023908de165812b80be34d2076c28305020b0c14b835481d3090411b81f080b3287c14686e70d11009607485bb0b0a00942f6845f08ce119421684291ab231a42f58c631a9a088c38580590b3a23341dc801900460ef46d2808109fe051c2458395076e22ba02cc15d07d6016401d859707ca205c43887a1102a21bc41487ef004a03a42f6845f1ab21b3424a85bb08ca318c38185850bd608541d08c690056122c2f9873b098e04ac07580ed061117b601280f183de0572012c58501d216ec50f8059004a167432686d5119a30e400c802307760ef421c845f08ce11941fd83fd010602046318d4d0446089c38582e309fe04e4142402582ba287c611858501d216ec02c803b07d6165c1f28815102e21bc43887ef0f4200ac012845f08ca10b421483fb07fa35642f58c630742353410a8223044e1c0c385873b0bda342430f881d05020a1407980f101d619fc1618d190601009602c83eb0076165c1f2815d0056205c43887e50f42205443788090fb2287c611858501d2206c42980250826102c1e683cb0872144428b851b19f218c46c54cf98b7633e45ed821f00be1c841d78391041e22ec30d857899f300ac02b873b0bda040407780f3054a359405e8ced8a560e540d440258b0a03a42dd8a1f00b2361421c85170a3a146c67685b10c0e0efc61d804d009e01440128023010604942f6821e99db214c3da85bb007617ac1d08215196e071c2f68cf91b120efc108822b04a233b40fe4d89809a04926c2c58501d216ec50f805900760eec20785790b52181c1df85eb074201340278cb7038e33e40134d69893604626acc6311ab131a638b8c689ab316ec6b44b7f96fe2de43b68b829aa30e441aa4d2f894a20ba63bc59d0e7e31da68fc73f0d7930e628b851b0d752b061228bd4916f16ec6ac48b58e3a1d7c25c48b180be1b620b9c6d50c9e1a2202cc0e900b2167432784311a7a0ee40f78c2302e61cbc69786310996362a0b9c0e9086201642ce8d3d0772214c0f786d50866) (ReplayFast.packedGroup 6 0x15f4390802b07da14ac1e787bd1012202c1438ce710c221e446885551ca21df464f80e3052e124c3158281025a15bc32e817702fa340a762c1751a4634ac7618c229bd716fc0338dea9d8715f4760c6490d3d3afe24883ef17511d361f68b9c8e8f1d3427787468f9f00ac1f7848b0f9e20623e8c7d113f93ae675c83589d7b05540ac8c9f01613aee2528dec9d7333bc2fc4eb78a261d2a011c02317b93ad61f7813319913ace2cb82991c323ac666d88189d5f15040e245c38b3a170c39c88cd0baa340a756ccf909b5031e06380529d57327c0718167055a048a754c3b90b0e379a753c8c51a053a9664f81671c893a8e31887949d43170c38487009d3f00cc21183d89d3b0b2c6c84e9b894a08426c8c0651b21363e0928d8f02453a6636a84d69d2f16bc3224e958c9e0ab462f4e938e521cc427f4e918346067c29180bb08f121fe3ee87df0f8e21fc57a87030ef53a3e0d481a3017605542b14e858e4a16545568d071d093a362c583d69bff287c6ff4d3b8e22162c69d4e7b892a39ea745c21b0b8217ba0c0c0cb03013a2616682848963193c2584e878b0e3922742c21b0b8202dc2328ca4919f037c4674e8390320d3c4574d078e4618b462a85fd0436341a4ecc22f0b7227626ffc2911bfd398e43087c29c170a5c62fc0e305220a0210ec03d01be22bc08a81130926126c14b8c5e831f00cc1ee417580b608a40ba816b1cc505d610e8b3104523a046958d850486016c1cd8175031e382a740c421149718fc1e2418f8b2a00ac0e383ed1682292c48f8161031e07dc0fc8a1514ea0dd458e4175843a34ac1cd80c507da2d047408175142a06344bb4e81825e25da655c0df195539fe2b785651cfb122c2488d769cf70fc41f04e79858e31da6ecc5430196376273bc143037d39d61ba82849ce7052c738c0c1037539be071864a9467122c5194e6d858e0a9c72e4e6b850e1a22511c2c70522288a734c6d5105d399e00887eb0401399600e8282843b08740b5805b0452398e0a580c10ac601fa730c2af094a35922b1c013002a02c210ec563043a397e1638cad18ed326e24584c486f71294443421d8ac6379401e8d2b00b608a410e8c9b1a36004c00b80b101660dec1ba8e5d995a0a1264dc59501760314316852b07da326c22e421d882608742104e5b854e36fe1638cad04fd090e10d82428ac7158c6df8e598182366272bc493024936fe2b1824f1b7e395664f817500b602e26dfc5630b2e00f424d8e5519b21f4c6478e5707ce34ac1f68dbe9cab165c2b1824f058e126c097803d01be02d472a871d1cae1f4c43481191ca20a5c1488a1f04fd395e01e8c8f07ce34ac1f680c49cab04bc01e80df0c4a0e2c319829702321f4c64783e71ca70fb46954e518d92192434b45638ac6308a727c5851a770a4450f868a95eb34ec07e45638b2e1c7c36486490ac621a434b849309362bd22b1c7490b72071c32485970ac615f46954e4d81be00f43d44e4b87da1ef2724c41d07ad391e2dc85f919f6080263bc0e318ed391602d80c10161390e31585e89b3305ac6cc4e418842021271fc0391c0938f6701811c87630ec40f283b2915322a45ee4e3b831e062c4b54e398b7618c46814e2f882a38bc27f4e3787d238d664886969927324c1f4499587da2652719c5130a9138c6381879c9c5f107c631421d87da14ac10e436f86de1892716c8c117b933ae64f82af19d538ae01d83f107c538a624983e89c4f124c26c4e2582aa0472711c03b07d1388621084769c3f0fb46334e1d813633c667883589aa31c8c6a84e1b893a128427f4e19807a125c1f34e178e3a1c7c38387009c2b15f41f78489127138062be8e009c270fc462d4e1188261c0c2f74e0f845608cc164820c9c1b031402d8e0b993e05d40584e09892604a2703c73f073618dc29e843f0f35148625085209c0b02ec06a81570121380e24984d69a3b00ec42b82311a39363e2498d8e8aab1b242aa4e0189120fbc1e74dff85960a0a6fec231040121b62c98725045e3274436820098ef0a9414247138d9619241418285050e0a5c33b8de10e25231632e817c90db1fb443646af855a1ac435786ab092e23145d78c7717b937ee1158c7e9bf3340c311871d04560d726fbc63f016d37d60ac839306b537ce0ac839306ad37c62c286d11bdf1c3c3464de78b3a379a6f6c43f0a7a13626f5c417082137a60ac83910e0a26b44e2810909fa1c6a6f3c5bb119937962ce873f0b76093c31444f189de13c41704de382ce048a6f0c83910c5377e42b881707d137763fb885e9bb714f46ecc63f08fd375e23286d905860d52682cd05098d37561f48ccf0125374e156858e9ba321142fd487d909621f264ac4a51929060629f847882f3060427881789b9f0184208483f90e2085410f8cb7038e16e441f4dcd8afe18bc2da49078b2a0fb448383c89b97094c10f4dc98532056408e4dc7999e1d6a6e2c63b0b69370e38d8a0e9b8303146dfc6331b7b108423d4dbb8b761674318872f1a0536e616a86d8907f20fc3f382009b6f215c4314db58b76354a6d8c3ed118136b602d80b09b4f08ac0aa80b49b3732441f344778c7e14f423b4d99849e02d26c6c5c7116112ce27784f50965361e31b853d08fd36161278d6b8e6e2c7a6b1c71d0d8e1a5a69ec26304b134d631c823d0c4534b631482651a05)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac58e80c101620b0c732477f943e16140978c890a561dfc3e187c519be1f6c0d481a3017605540588ecb806e3b261f68cd28eff14ac316812f01be00ac6558af509161c0c34486c70daa1dfc43b88451ae9322650f85850e1e1a2a58ec16b018202d41f68b1d06c22d024e1c62d1912270a763c0e3143e1a3414085a70c3d3b1664581310dc53abe11a85c100ca083c2f4823f0c7607c2755c7250532125434d4dbd81c60a02644c1750c8a07b41d789c0920f04c475744778a823222179c47702ea0a2417980cb1bb21c14695802b0afa1244752842101be11e429f86cf026219ec08187b310bd0bce23b8175051236f4695802b0afa1244483873507da0f3c4048813101e337c3fc87b30fee216c02d80c11d4a037c01e8103020a050c7488dbb0e0a320433c82150ac201fc753801305e6091c0594e918b2e21e41f342f3828600f402d821505e60bf40fb807f0cf2158c2ad815507ce043c1a949079a5612442be802b1b7a11dc0ba82891d560304752821f01be3a440828143120d3aae248857d005611dc0ba82891d4a037c74881051d560a8c3f38eb5901a3932755c14308ee3a9406084910afa0854483c085082600f44834e91892215f401587c9101e39361f683ce9c030aec14a4dbd88ee05ac695802b0afa12440608e451b3200dc2ca8d8787da24e2658c10501be32c2697c5c118fd17e6282815288ef11dc2fc8dc090f703146de477b8afa0c0c3f9880d10b2380433c867b0c8e1924363859d055a34ba2fcc4771a5612442be81751b0e0e3c1448595018a342c210847908f6148c315863f0e461c143bd887710f6211442c85f90abe19e223bcd2b092215f401581751b0e0e3c0a2828907da0f3c404881319be1ecc3fb81050012334c39a82ff0606085423b473585860b146c844779a5600ac2488175028a0a242be83ed079e204c3d981051012337c0048cd308ee1c0c3828dbb0c622c042cb83c50ad218441f3841b084e1cac39a8493090d26de1c789b7138223b413482bb0759361e23b8175028a0a24695802b0afa124465887c9101e0f3c1f68e0c9963041406e8a3a88ef05d40a2828901be04bc695802b0afa124466480fd07da1f243e2880f0fb60f442098477071e056474844779a561244015857d02ea0a2406f812f028a03f43e4880f07a2104c3e387f319920fb475a84770e921c141ca81c706120c0c0fc8e4c98d717041618c7e9883071c2dc883a90eb09340228cb08fbf00ac1f78c6a8f3300b401f80528d5f0fbc70c44a7892621d20c0c4971af505d63578799195a05d42ce85bb0c66340c0c082910e2e161432682810d561a120c0c79902ea1abc319859d0b76340c39c873d1bd632b40c080e3055a0a1414082cd062e0c4c1e2841f09fe129c25e41819a5612442be81750d5e18cc0158c4107a2104c062847a82eb308c0ba86af0f3232b46958181193e038c156828505020b3c18b831306163a046f18c9f1c121c8c1c987df094a12a43a58ebe8fbf12445b241819a5612442be86af005631041e884130fbe38040c047df9a561244015857d0d5e31041e8841302ea056451987df08ed310640987b31a1e03145cfc2291c811f7e0ba83930e4634ac01586af092204bc2be8d23045e16e42ca83d10826180402d80c50452213c23c8083010a1f7c29181431d1d1abe3cc8d2b02ea0fb46838b9f052232b438b85850c9a1a1414086af0da92e7e69583ed0afa00ac24883cf1012361c0ba87991a0e3a740e38b9f0926170c7538c9f01c60ab46204ea781be00f43cf45c380aa052c0608229014e021403f841b084e00642b1816d02ca170c73dc4bd09fd2e7e3cc8d871d5605d469587991a0e0fb42be802b09220f3c4048d871d3a071c06f803d0f3e01540a580c10452021403f841b084e00642b1815502ca28cc2e18e1b173d361e6118d2b02ea1e6468383ed0afa00ac24883cf101620ac4048ce71b7608a429583931b0e124c6d98e0b8afa00ac24883cf10261f843d9880919ce037c01e8159025e343c4fe8cc9034e0a5c05d80a719d1361e3618d87094a2e7a6c3c03d119d341e1f6859513720a4474a803d19a633344248d071be126e6015857d092224e44c08037007a124c07189b89ac7071c39088d10fa6331472687fd1be607ec6fa4d138532382a3d7c22f14e62e0413282528f331ebc5988e4f0f5e3b1469587991bb2344c0628d869a27124401583ef0d96125470081331a091e663248d2b092215f476287af0c622cc42cb802b07da0f3c40488611a2639ec1d5854110f21e646b1879c9cf734ac2cb8ec50f5e18c4248857d00560fb41e7880919ce2cc40ba88d11cf6124c1148d15078a15a4308841b084e1cac39a84869cf712442be802b1b070fb44c04d13892215f401583ed079e202466f8e7a8f5f1ebc61148798936327c07181671cad1ebe76285971a5600ac0ba857d09221ebc4358869101e0f441e7841307da18cc065847a90d7192439085551ca20a5c14c8d128f5f1b2432481750e423b142dd85971a560e4c43c86330f5e155472882970532124c64f80e3025a05dc4358281050a0b3c185817d16c521ae2b78ea68f5f3b1431986491a5612442be85bb005605d4434886b10c6203c3d7883907a2234433b86710826038c14387030bce11ec2b4857f0b1203240668d8290f30e4c36486490922) (ReplayFast.packedGroup 6 0x8ac11882c904150bf601580df026231ba17ac59d04210bc60168afe85d31abc47787de83ff287c57f82810cc207c42c681cc8353162c72441758b16063a08bc35b06b20a5c6ae40718532126c7564069807a0a646b4403f807e370401f82f302ea16540348143028a016c06284211bb211ec04280810c56087c00985630b7202cc0aa816b04560e4439186551d7101a62ca803f05e605d40348c9f00b603142108e0d1d4a02c475e847b08f2342c1c7816f0c56190c31f85f90e4601c4042864f1586087c2dc8eb880e31c941c783b30e8e271a034c03f05e605d403885c1018a10846aa821f010a11e468d806902a606b42b1407d82b204bc06f87d90fba339c3e388d1115e03f432786d51cd501c62ca803f02ea16e4038822f058a0314210847b0c56190c31f83910e463ae40aa8159016a3914022825280e3165401f8071019634ac21084790a4614fc098849709161abc1f78cd5098901c601f817500e20e5431f887a80e300fc179817500b634ac0628421005611ec23c863d0c7e148c038864f0be60a9c2fc80810026005c2b18e75016501c6315805b025e037c2c2871f143e21fc0d18e8f02aa020c05880b50b9a007c6268c3a807f05d408b803f028a3a9201fc11702ea01c401f838f1d4900fe08b8ea5007e34ac1f6817500e21cd41798585035235643878b0100fa27220d4c3b10a5626fc5858b45033f04e42fc411782ea00fc1798585007a34ac01583ed033e087408b8145035236ec6ac870f1d22104c50f881703fe202c1e541a982ea067c01f821d022e0514060805b1a560fb4038873505e606a4327864d115207e4059823d075e0adc15d8280843b091c650419f807e34ac1f6807105e605d41c6838f072236ec318870f1d661b8c6a5411782ea0bcc01f80711a5600ac08b83ed007a1cd42c2819f043a3a440d48a1f102e3564387880b04ef104c0ff83ca843b0bcc01f8d2b07da38b20fcc01f17b906a601e80df0532126c7488721103e1f5c400811d1b4e0d520cfc03f1a560fb4015803d02ea01c42dd82f30b0a04bc0cf8dbb11821c3c14c849b11d239fc61d419f876222a414c8d62822f00f406f80bb01820e3c0978159033e1f643ee8ce70f8e23444fe80fd0c9a0a1c6574071807e093c72a803f1bca165c1278d8502ea00f424d8d2b07da0f9c40f87d70fc2336405a80bb018201be0a2812f19d900fe179858502ea34ac0d4805b007e327c7528db100de02c40b78a1f01c6010c018802d00e208d46aa821f1906054c08b870f1d5e0a34763407185e6287c01f805b00de06a47528ebd02ea0e3c2ca8d0b1a5616142dc82c5132a1c3c0ff83ed172501be6958db102ea00fc752814503520bcc05d80c3017e287c071804300e600c4038806f022e1c3c1e2863b0c3e0a0414389b6822f05d41c7814503f100fe0d48d2b00560bcc2c28175143e00fc1c7839101821c3c0ff87db02ea0e441c7838d01be0bcc08b814305e2241c08141ff891635da08bc70f143e1614174403f9a5606a4685805b05e616140ba803f0286051406081ff0b82087c36c807f05860b7c018802d0ac605540b6874d0e1e045c1468eae83ff05d401f81450182050c0d48d0b00b634ac2dc82c5043a004c765807f102e08540ff421d835205d416285b9007e05140608d2b0b2a342c02d82f3016205544ca870f07da11dc5cd881705fa07fe2ab81fe822f1c3c2c28df10d1a1c9414c86e30262125408b403f9a5606a402d802b05e616140ba86e1131e170411a8ca1043e08fc36c82c304ee004c01f8ecb1a360fb440b8cdf0826202c10e83cb01f625da13bcd2b0352263c02d85c1043e1b6416e82df05e635542c286e1005602c43bf816d0e9a1c3c17a85ef051a0a4c13b841b1d5e13fc01683bd18191d36391874b0e99263e69581a90dc2016c4c78155016202d4022825307da09845a0498f835205d416285b905e634ac50f85951a1600ac2c2898f132b1c8c3168eb88eff0bcc695805b02ea1dfc2e08d55043e1b6416e815307da27223bfc12f1a56037c02d802b05e616e43bf82870fb603f2370c0bb018204bc0ac819f0dc21f624c7c70f05d21f6e3e186e199be11de2ca899486d7001c76442f58e1e037c50f85851be21a3436386e302623aac7318af485d3037c7628af4843b037c50f87c30fde03f418181310e061a2c64586e515fd07e61d889c2835331143a4817503520e340fc8143028a05ac73841f99a5616e41798a1f005607e40b580c11c8a02d400e8ecb045616546668c1f109217ec316847683f306a469585b905e6287c06f802b0b0a05d409783950e1e2bd43e18cdf19ce1f8c76582e9043a05d41ca805b017207e411582f503fd0ba60ba839505d207e210ec155043907e6179870f025e263a0d4cd2b02ea07e40a281a883f30bcc50f816b163a030405a8e450586007414283ed06ca2d020d4cc89050e34ac02d80df00560bcc0ba812f01fa1f0c3e287c719be1f6c3f98ecb03f20c0c38181a883f3322414380df1a5600ac09780fd0f8a1f6c02d82f303f206a60d481550346067c05d845101660dac5a041a980b602c405c80bb018602fc12481a915fe148c293852b0c761b843ce836d1b1507e606f8d2b005604bc07e87c70fe61f0c0e381750e060c240fc8ea6991334ac2dc805b05e605d464481450efd322602d82f3143e)) (q (ReplayFast.packedGroup 6 0x27d427d843914a12ac65068a070cca283a356c0db04c609b4312466b8a7a150433580bd071e0574005885315621ab44894ab98b0e2c02335c5410a7a19ac558815c95670a2417f4ab19036214c1d6466b899615041c784d10a6214dc33582118b3a32b4108466b95622b7c39a866f0cd62dcc58b849b04f61be46ce848705c210cc1238b1e8cd72acc3488b6f163619ac1388ab895672d94588866b04e22aca56fc37315d62b9c3488ae095630a5c5588372958f1e1c3c0861714a12ac614c8dae8cdf19bc5b58b6d15be2c3c3338271156119be3378b8316322ba43358271156d19be3378665156a2c5c1388ae694a32d5c5af866516c12746311822b07d6274414b829901c604a464f80bd18ce333c04b49d187d619246fc87fd101a333442189870b2e319c350849b1cdd261e1f58cfe90e7159461a483785221a1e50f8686900f2634224898a8f1f1c3c32f4483890612ac3274789891600ac68283ca8b9f122c4c3419d8d16173c2bc410b821616cc0ce478381e2042a275c1eb080512be1528c0e86bf13ac257426b80ae16e465c820484bb07bc1dc419d80a2100a0cdc4ff1a12368a085c4cf09a2042c46a8bf08217133c1f588d50216066c0ce835f00a22d64495825d04d6112c5f9876b178217645fa435f8b660ace1df815c84d709743188bf284bb1b1c3b986e3087e165c32483e1191e21a434e825d0d2d067608588d5099e26240ce8b5882172354267819b02161e0c3c4878f0c222fcc2248455178224ac03c8b0082172354267810b04d609a45f984551255042e2d982bf05661bb42cb819b11aa133c36383eb100e00ec6338be5191e21a408583af0e4233e471b86471a25042e4c4852b06be042c51381ab01f227421afc52b07320afc37686c715f21a6c1af836906ca1d54595862517ea19fc2ed8ac705d62942403c2b30a56066c46a84cf0d8e0fac72c88058e421374286c1671b5113762cb803d05320f9c1cbcc910d350ace26786d51aba066c754425d8a1a0ce4159825d09ba0e5a393c6a30af114b60a581c482170a5c0aa810b110d1376402880710e620dc39384dd0a593576005849117c9066e6a588d5033535563248d5483371344267819b17e129fe2c3857891ab002c0ae419b8b66133c53f859507d60f846668849103e1f5c46a898900b605741df804d009e0144013892b016602c406e819b08aa08ac0aa816702d62fcc2fe803d023a0ce4322878f16b129fe21d815d10e21ed453f825904aa18ea6aac7250d2d352e429815c9a3b0a1c0814ce38a2e10e265dc5971925234602b8cb903f9129e01e89fd11a2129c4674273828605141394cb590de336c6334cb38b3a20ba644c1c91c0131c627d8438944308cc04b4a1b947a28842228a1a98df1c742c74c4d887e20ba60fc5690aca3a6a606c0c501612f5639b839b16623a8a41dc597107520d62468834963b16543ad8cc10c012bd63ad8cc10bf9270e0b0825b007d26de1dc81db83b60774202425b84b6075c12b499582c226546838d2a932b00fc01d859502c208cc4ca8d5f1a56052c01583ed1c3e27244bb8ccd01f221246598938932b1eec3df8ccd109e387c2c38e84931f0b2c6bc474d909612fa389cdff059615f4389447980aa015c68f428b8f6e1f640d0420b83e2187c145828082c3082c695802b007e00ec2ca816110e2038c152898f0c76015c2dc8995012a026c05d874d07da108423c847b0a7e18ac0a2818b0bf6212442387c70aae329c10082c305d60a140028491143d1d3602b802b00761d6c2ae8817143e155c3a68c76932b00fc31d805702c234ac015898f054a038c438803b0b2a1eec3dc87bf199a155c42783e5132a0fb4710463b843e18ea4cac5950b72329c30082c30e3e39724c7c03b0b2a0fbc70a875b143e205c6c08c770aae015c3a6c2c3194d1afe01583ef091624e2105c20b007e1b84695802b007616540b082290b1639e407182c71cbe288c2b986470e9a15f42ae812b07da16e442b8ddb108e1afa105c03f1a56058405d820a91df15cc2b682af094a39a2105c6e1005600ec114868d0416003406e8a230afa12442ae83ed11dd241e1f683ef0a7e070a477c03b0b2a39e407182a51cbe15cc2b486471a9234747078df7012a1b24671474d87de1d32458c493110d21fe1528d648eff04cc0a280ff000a037414382a5050117e610f88b08a8708a463841a38a86070a0b0c77f02c200fc43f868d0346015402b8cb70bf123a631583a08d1b071c10f868c8347108401f8871005600e406f879f0f4a1f0c3ec87bb0fce381423d84790c7e148c474853f028a04bc0ab8395034523a601580df0262122c17e810302860bb40428ca7043d21fe01f82290b1608a43468161084200fc438877f005600e406f879f0f4a1f0c3ec87bb0fce381465d8479010a148c0a1814b1a1e04bc0ab849101fa068c38b8287071a0caa2f9ccad0be521ee2ca85fa8fb71b5426c477f82c23a1a3a6c48b17251b86115823117a9058601f803901be34ac015887102c2085410f8cb7038e16e47334161807e1b840b08d2a8dc3015402b85f88d1b071c31dc05f0bf317046dc458b80aa162a0b0c02b0b2a0fb445f81608417082c02a85e5812a1e943dd420b8416162e02b82c90bc9082e10580950f761e940e38d1e877b037c2468cb486530a1c16383288417) (ReplayFast.packedGroup 6 0xc299806709a2057c2dd859d022632b42dd859d030a002c1dc8a7e830b057c2dd81850af2161c2488a2519fa060c09f821f1b1906161dc849111a5044e01285850c9e322c59a88d3112a1c5c07c81b3035a0e444e040ff800614cc2dd859d0076019c08984cb01fe00942c2864f110a15e2089c15f01be00ec0898493022a1f4c6478e530cc5044e0af80df0b3a00ec07f86d50b0a193c659829702261f4c1698d211a720eec1dc84391b6103fe0af85bb0b3a3aa4656857d092203fc3dd87fd1a42087c11b8d8d1a8a0e44161835306b20a5c63740ff80563ad2037c093012e32dc6a240038076019c29180bd02ae04bc0378393034e1f6467389fd11be0a5c2498cad1966000c36a406f8b76167401d873f02ae02f40378d5b012e015c0ca406f825e055c05e80670a461eec3db8cc510b21f6441088df13b601bc0d081a709260a5c0a1838d0b1e0dcc11485690c8e193c2688185065234ac381857d092219e2033c5230a8214f403381a50b7618c407f843f192a1c543d08bd5025e00e40ab80bd00ae05141458d5a81ff06941cd803b0a7a150405e80670a462f6c29b805719be20840ae802b07da157407f453798ce387c298c3eb1a550e6e0d286310b76019c39b85310a8214dc1278d850b2e19b431084330ade1cb46848a3b01be04bc01e849b0ca6205c40f87f10fae046466c829707120e2c140838d07361e2c1618287028a25fc580470181ca313a349c59701be04bc01e849b07ce26744cf881f0d26330a336c5650ace1882331c49307c20f8c2cb803d0949129e1f68cdd1c3d116e2c38c10834b06940ae424387da2af20d2c02b1a7e12442be80670a7a150425387b7034a02f4438863b012e0bcc0ab843f192906960d287c308b61d220d2c02b092215f40d2824308b6129e4048e4c88b7337c179843f08ee3252179c57d0c92164c62041a58512051465841858bd217bc315841308b503fe22e84590c56104c619406780ce34fa075cd0b0e4a2ab42fe85c1043e390a033c53d0a82019c07f80eb030a06941f6857d092200ac1e788130fee0bcc1e48b011a2a1c0c39a814505120c0a1e4c21504521cd40a28ab285e715f4248802b079e20246738cdf0aca15a42b5857f0b12129c64f8c1f0b2e038c1f083e50086124c004802d145e2d0c1d4820b0c3e09340ea41a580ce34aa0ccc30d0bd1061629e853100ce03ac179843709f2102c1ed859509220fb44dc87250e9e2ea207ac57d092200ac72640eb81fe019c29e85410a4602f40ad80eb0466357c3db87d9034a05140c240eb8a46150429e80ff02b602f401d800303321edc3ec81a501d603d40a2866b079217962e382368793071c02b85e48333056c05e80971a4206561158ca08007056c05e81a70fb21f743db87c7012606540068003028a0a2407e40ff8a820e3c59880fe832b02f40ad866b012d03fe29185410a7a019c331838d0c621c042cb838f04520f142098d2b07da0f2440488131016337c3d9882307ca19b40048001092206640ca80fe879315f424883c88e0310fc39787948cdb18c469583c507da104c22c466b845608b42e3898e8cc7019c33185410a7a14c4179838f0b2a10dc206840b1a5608a41f6857d005612441e285ef13021e343c28493174a2ea434882108cc715041c7853d030b10ec4ca40678a7a15041f58067030a08cc6e38d5e859f33343ad42118aca15a435d4185899614f429884d100ce08440c286630a820dcc14b859507d60b3a332c4190909198e3c287870f02294400584371b2a102c242c5870bcd06162a083eb0996019c1088595030a0b3e2428db2830b14dc2a0853107d6132c0338211059e061427d84d1052e0cdc1b987811b5e195e084812f12a625643328956830b0e3c2ca8185007a0f9466688490cae0ce462a8d228caf165424241859b3a0612242c03d07ca207c3eb89fc859f019c26582110a7a1344298854109f21ca432b843706f20dcc35d85650cc612141c78709059e1c02331c7910f160adc38082cf075a099c2f444858e0e2942108c06709a214c429e854104221e1c3c0874f09f21bfc37e843714a20e3c24286490cc61a7c334866d180d198e3248bed17d6198c34f848584360f5603286d88423019c39282111cde002c2488bee84231c9432480a187d6121a033c4cb07d614c429e85410a6e1214033866b0422028439589d10866367425e84ff059e197475040a187aa27d40718c9f024a38e458f85710b52123c05049f58b2e0fac01e849b07ce205c405898687ab0fac1ea872b81be1caa1eac3eb13a20ee464f81250b7618c42c38b1f166202841ea85e693a30374071872b8b2e00f424d83e719b63722337c04f077e0f52335c485099608442a0853d07d619aa033c48509960fac298853d0a8214dc39780670cd7056c05e803b18ce207c3e080971a4208ac66885c71a6d019e397872b0e3a0fac32484871b3a038c25e84ff0866019c2e2841b0821121e2cb803d09360a646cd86a0890b13442658541071e19ac3c3878113ea1cd4242815502b2221c14b866e890b13442a0838f0cd61e1c3c089f50e6a121c265872b0e5e1e1438e85310a7a14dc5588adf090a0b8456385c713a1121e58c8b0f0cca2c5a242c109086613fc243848509792b7e6ce813f09362c424fac66b0f021e1c2a0838f09a214c429e815b1562))) (q (q (ReplayFast.packedGroup 6 0x14fc0ad8067030a14bc178807b002a05fc114835787260df200ac18500f60054080853f02b6019c1c9800301c60d5c0a082cd06fb05141d889ac86af13f40018101048a038c2978067027e0d5c26684a502421c840be8285143e12443648c1c86af005400181010a7e00ec033815b0726038c0948297055a1c841ab87ff05a6348404d85c71bf50bc600180e3020214bc29f82f1099611cc092817f026a017404042f1820214fc0ad80670726000c12280e3030a14bc178817f06fa009c03083cd0a82124451a8a0707620c821e6c7010b7618cc20a8c6285e3038c02e80270ae215d42bb82f106fb224c44b83c111210bc602e80e3026a04fc040828508ea11ac156808b1a0509161fa8e868407287c25286d506f906de1fa81a8831b0fd47244185820214d429f800300ce16ec0ae84210c6617ac1e285650ad216140c6847903090636248870300560e540a2871b05121dec37c8d8d058a31da0c2c0e3007639e41c9815b0cd6058c08b87ff05a6026a0b1c71d0e4212946e941018006019c0b1815d0b760614288843907761394205840f0a9606340aa81010922161407181b7099a080c09182450bd6181c61d42458b0a16ec1118a1f18760aa401386890b320bc2101c15d0006019c0c28511087213942a5818d02aa0eec20581010922161420785bb0026011c02081a5187601642cc8cf6836f221c26b82b90dca04940098047008233dc0d2c087036e020a080c3ed0076069408081b1894a07e4326812482030fb401585971c3e24e440b85570aa616ec6348585143e30ec30d8607194217ac02b8101042a31dc1618202834b00ac2be89390b2e1b120c6c067030a1444001843909ca152c205815d07da00ec0b1818d034a124450b41a582c6000c0ae83ed0076019c0c285110872102c272854b077616ec63481a5048906360b481b1035a0632122ca17036605a41c88b42834b0fb42dd8c69005606940d681b9129a223c50080ef17ba0e4470f8bdb102e015c42041a5834a03e44d781b302d20e444df41a5834a253405d8169031b069c042418580ce05741f685bb02c606140c68a150a2a152c282850113922e4c0a2849118d106360c2800302ba0fb40b1897702b6055405e891f031a2d0413480db009612ba0c2c16302ba0fb44bb818500ae328412283cd036e272407c8b92879b015c02a8067123e023450a81b316820e4468f418582ba0fb40b189770a6622fc015803b079a21043d888171026387c67f8184879b03bc5c9416391aa058c0ae437d855a32ca0b1c00309a2132c0b1880919be387c194c2ad065106866568ca882c7019c00183eb09a206843c2852310a6206c1e685bb0f6a132c67f87010b0a1e1c209841b08ae18ac0b18c430c460df4128821f1b1a17a416e841482c7166443983bf082a058c0708d888f0f206c42983eb00761e1c2b885910b320f941df881f009a013c3e080e3024a009c0aa8cd102d11e1e2dd8c690b0a21fc1c883af115a30ea1e6c5bb005600ec410882519be203470f83e50b3a39842a883cd079e104c2488c691aa60e441d788ac8f0b019c05e854b0a0a1e140288d4b01b51e16473892901f223b20d0c4d10996000c28a85330a2602f40d0892b11e624c449a815b0d221e121bec37d0702221a3c2c73f1b3d1e061528d468e5b0e7c13746ad99be14f21adc13f0305000e1ad84d101be000c2cb849b0ca6207c3eb886f0d5a34aa384c6270a7b165c24d865286b7037c001803b0a7a057c14c870900561cb41ad8cc51c790d6e001829902be019c390803b0ffa0d5c1c885e5038e015c3d487d31c790d5e1ad8357045608b4161883c8e5b0fac001853d0e53037c65a47158b0a15e2384c0df1a560fac65a46ad800600ec5ed802b0936037c0e380570d5914f606f800300762f6c0e380570a7a135c249815d00561ab63d488410fa6205c46f8e1f0a7d18a62488ba48a7b015c0e380df000600ec1f5815d0056210440b81378b2e126c1f3401180560042001c113000614fc0bc8067072614f432786d502ae14d42ce8523025e04dc3568ce7198a1f643fe88cb028a1c241ad871d0d7a0a7c31447098522193465746ad91be276c2498297196504de1c9822b0cd608b41d881450b8e26b409b81528a7b000c29f853d0e7e05e439c81570a6a019c2a0870708421ab2383c3930762370a356c73f0c6619ac01d85bb045217ac2c3822901be00ac2488479046e071c3d488410f921ee46878e3f0109150638187050c661084672453d800614fc0338541099a1674656845f0d7a0a7c2dd853c8c5325241cd894a8a7b18cc29e86208a8316ec00183530dbe14fc2ce80670d5a150431446ad80060d4c36f853f0b3a019c23486210a83044c29ec157072605e41cd812f12950e6e13083b486a7167465686ba865332b4659428b8daa27320d3c215043e32dc114822d058a20420d2c8e5036225320d0c0510d59000e00181138e7e167422f84cd0cb503fe0e380570f3d000e001853301be03fc26584cd02260fb47544113892600ec0af859d0cc6207c3e087d71a42047465682971942359c35e861d142903fe01d80ff02be000c29985390b76019c0898ea9030a068440487b70ff2348411b821f1b1a1c141c88d4505860b7416f835303061c6c0878a38834303d475441858b76167459a83bb07da10e4716411381fe) (ReplayFast.packedGroup 6 0xf5c017858282df018c0b840e58dea1d2a070cceb055e038407283730be213fa0a0c7030e0a03b610d83c480c714fc00180670a46164c38f80630d9219241268c9f01c628ec1c980ed1ca2050434c40ed90d22184425887718aa1de43828d2280c7000c033853f05361ffc031853d199a21240b7858501d905be2c9871f053237d462a8df30456019463540ed800614fc297859300ce1c7c0c7803f05361f4c031803d093614f4666884901da1fd4235846108d210ac3a485b90c0208ac0b7805b015d05be50f85350a5e14fc033801d003e288c1ca816f05860b5c16c8d27099a1a0c3448703050e0514181416f943e0a1414b80df025e0462076c0a3015a33640848c55027e34ba031c29b0ffe1f240c7803f08c23a3450f846b08d210ac00180670e3e14d4297853f193e038c3808a3b0e8e0e4c0768063015e05540b7811709fe08bc2e482df18fd018e03181ba81db0e4c50f822b022e03b4143828d05220e6c0a28b55169a246c1e0818b00090a6e0c7803f08c211a400180670e3e164c647884b0a7a038c2c28a3b18aa0e820ddc58509fe10542de85e6831f118c238846d09a2132c297853f03760a6c6ce8701031d0a6e24d812f131106ee00180670e3e164c36486490376093624d8e350a7906ee268800300ce1c7c62287471811063e6f584150d0505c62528db28227129428641018af2365c1df83d280f70b7c16e8e1a80b313f409a8706806f193c2c286888007057402c84d1099601ec61f8003018a14d400583eb02e2016c0898101049a00dc059824f0e56038c14e8128806f00dc64f813709361cac40f824f0fae336405a411380b608f405a80b30026020468d813502a60882080c05900f611c41fd83fd0852000c06285350a5e002c26884cb02e2019c0898c9f188a038c6ce84bd025213fc156861f0cba04042c682930d11044e02d812f022606ec0c78393072a346412784910166007451141bb876a093c1b7418f92de25b4441849b09222f72089c0b5049e0e6c1c98159129501ee02c84d109960fac0b8800300ce01ec2a585150a2636a4349835280f7140c28285011036214c0898395028a0edc444807b1389044e02d85bb0452021c2e8848e80b305c400180670a4600fc21885110a96140c28285011d3e0fb402c811303120e4c07a84911012204c5d38cdf0fee1c1433183c91c16021464f80e3055a02740964059800600fc218806702e214442a58e9f07da140428280590d920404324857d0b2e124401587bd13020a1c144849b058e0f0a02cc5bb0b0a353463480590c6a0e541db8145137d062636a864f030b16146454171831e134426580030a6614e429f806707be05c40ae8853004a3a9401e80c11b32287c1f5858518461a2464583910e6a0ebc14387030e1606143f78cdf026e32cc5ee8271114d0616060805b06020c0c10a8143010a01fc0dd841b00320594693417187be063c26884cb07d6000c06085390a7e016c033829b0b3a137c0c48cad184232cc35d82ad11aa037c0b8815d092200ac67f8813043a071c3d885c30e0a1c6c1c8818516d90f7e0c7853f070f206c0ae424d83c207b40f581e5195a0b8c659418f831e0e1c36f824d03c207b40f28003079a14fc0ae83ed19fe202465682e319be198c6594387849a0a6e1ef815c849b063c120c58500b1063e001803f08660304299805b031e090412686d50c9e07e474c8585015e322c24e816508290936120818f0006030429c853f00b6019c0ae821d07da071c089824d029608a403f8c370052005405784911012059c5268a7703ee3a9a126c0c100b60e4439a824d0366350c0c2424d8e0a2d2c58586f90e3509060018597031e030429f805b00ce05741f6824d07be0a6c3908879143e0f8440f87d7070e02bc0aa8167007a0a641204387807e007c64f8a3101120a64578429b800600fc0c7815d07be09342dd8433079a0304299853900b605ac0578013003e011424f8147037219442bc80890b32181c1c3838919ee09bc14d82710399127e03f808119ee177437285990b690f7e29f800307da165c060805b02020f7c24d865308eb205c4058cfe849b14fc0ae83ed00ce16142bf86c90dda18a20c7c003007e14fc033824f0c3a185430d818f0e42040450f817507da232438a418f800600fc30d8615047a09341e6853f08ea063c1f68dcd03e233dc0188589039a23341498491118511d636a86dd08ea07c20c7c583031d11d629f815d0b120fb424888c311990f36060879885e30a24640419f87da26e20c2c1b9075e099c03f417180b6004c00c802d006602cc1df86131b2d040603385970e421924080803d09360a6464941018c92019c39080030b2e327c07181010aaa39440a0c2971c1104060018e6f0afa192403386c910d2218c407883901ea12442a08670802b03d40194003820214fc03381410726000c00a8047030a08a4111821f028a0ec411682c504a226c40cf8a56828306140018015003a1e04080853500ce16ec21086330452050416b8c770ad2287c38d85e6828304040018015003a1e0421485350a5e0bc427f407b8e0a21cc6da4015820214d42978003030a10a403d8cb7002901ee071878106fa13fc02e817105ae0f3403d81408853105c21485c51b9d0f36071805d05ae009c2bb8c7686fb038c178c49f0979005608084210202)) (q (ReplayFast.packedGroup 6 0x21c4033839500c605cc073816f0702298c532889d0f9a29a20b9c47308d60582073c0670006018c070816f0a6a039c2b785730ad215dc0c38c3a81cf016429f806301ce0d8c1b3852f050a31dc09d817a81cf039c130806306c2000c02c817304aa08462e085f8830f15a42f385eb0dee1c6c190417382e6039c130806306ca0db4001816f01c214fc03381dd03b2074c1db82a1030e15a42f383210bd5061e03380e704c214fc0ec83b703a607740b9806306ca0db4001816f01c2084435e871f0d92251c52481870452277c19183c485430164297800300ce15cc2df82110d7a1c7c36484411811084603384cd0dda163a0b9c0e704c2018c001816f01c2016429f80670b0a05cc12a81d9076e1c5c6948c63063615cc34541738b0a000c031816f01c20e8209ac7b70421039e0018059194208c4073806301c214fc033813502e60da4150871f0daa0abc0ab89eb0eae27b2150c9f102ae0a920b9c58500b2015c00182310b72018c0b780e10a6a14bc1c5871d02e6080410a83c50bd61c2c2b985bf1a120a120b9c05900061fb44288172842300ec04a419380ae08c401d809a82e708c42dc81538b2a180209ac00300c605bc07080590a6a14fc03382c30e761f8c3f78135061a34a209ac585026a318c1e2857318960aec3738684826b0b0c3818135010a04e40a94135871a08541a940e78006016443280e681fb0b2416d871a81cf000c031816f01c214d403380e701fa0f140ae822909221c1454640fd89fa1c6c19183210109039e02c853f00ce000c29a806301c2039c0ab816f01fa0f1409a818b04521c144af41358006018c070806711fa24043b1875311fe240c2668369110d03f6001806302de14d429f806701fa04d20b7c46d08c205820a0c323010904d629f8535010a054c19140e78842039c07e808506461c6c37a86f90b7a1bdc4f8838b1c2e0a9a07ec2290e36312c37a86f9056e0e2a073c9ef078a1c1411440e188e211a40b0406380b214d4297853f0006019c119815b01c2039c3a584f509f213f437e86f502fe03f4031815d0922279a07ec17f02b60e4c1198a0f13c21c1412d80fc81c3016429f815b00ce0e4c00182330a5e03840a080e70e8e1d2c32784a509f213f437a817f10e620bc22082a113ca0e6c50240e780b214bc29f8067000601f40bf81350e460e4c07380590a5e14fc033800300fa05fc09a87230466018c54789b301f225820a0c06700061c8c29f839300b208cc29786d50dce1d1c03e817f026a039c1da839b04d225844d981931205039e4ba8b6f01f2271a070c0590a7e000c297806702f201f43a3874b0c9e1bd436a818480fb056c3918393046628444f88063873609840ec825880b305bc033800301c20de402c80630daa0f4c29a852f0a7e01f424e81730e9604bc03380030e460e4c4d48975134e1d8c1d88717135501f6073816f01c20de402c814100c61b5432783d30a6a14bc29f800300ce148c0b9874b04221a24148812f0056051403e88ca82e713e427e81ba81cf14fc070816f02b2019c00187230726018c02c86d50c9e0f2429784f509ee368c3a5810904920dcc0738a1081fb0b4409540e180c6016436a83790a6a14bc07e84a519d623bc07080210856104207ec53f07be0de41e480630a6a03f410a848f010903f629f83df028a0de402c8141005604bc06f8067072a018c36a83d302e60a1c07e87c70fe60c24381868282e701642c2806302e5123e2f9815287bf0de402c83d3199505061fa8e8c80b3018c02c8141054d0f662be818c879311cc235803e82830de4062814086f311b4230803e8283019c29780030a7e05bc0a0810909fa1d2c09d8723072601641e9806306f202b41e48d0b14e50f2615b83b107920ed21bcc0670a5e000c29f816f0282042427e874b026a1c8c1c9805907a6018c01f84cb09a20de410883d9056e0ed413385ea87b325d448d8193138d0f4e2388469007d050602c816f00c614bc29f800300ce050401f846b08d21c8c1c9815907a6282c50886ab0e96283437a8763141d0f4e15b83b101ce0ed412483c984ce32b41e283c1863e0c44141436f9402281c501888d0f99050603380030e4614fc1c9816f02b2016429784d108e6118c05a80e71562039450840e7856e0e6a02cc16f00c614bc29f800300ce05040ac8059007e132c26883730e9613f437a865680b30dbc231846100ce050429f816f02b2018c29a852f195a01640738109129a253c44087cd12a5039e0738e8880b3056438283b1028a37a402c815286df31440b7418f8dfe1d2a0a0c16f0a7e04bc122857d031e05bc03180df092200ac11c8cc907d6050211cc287051236fa0a0c03f08d61184234816f01be000c03185950a6a14fc03381030f861ecc3e3884510be1fcc0a0855f0c8e15843008ea70be61d240fd81f7047208a41ca870506a70514182423986fe346a0a0c5951882050433c418f82de14fc033818f0996133401f846908c204bc11c829b89220f6a11cc9990eae265a0c7c0630e3a05bc29f800306e6134401f846908c2063c056865b0aca0f5c097849112ba17d44cb418f8e3a018c1b984d1007e10ac29a852f0472063c1c54249803a35ba0c7c5f305b234240c742398e3a018c1b984d1007e118436f816f0a7e092411c8171025e12444c98966831f351c73d417187b2) (ReplayFast.packedGroup 6 0x6b21e4c72307222e0431685c100fa14ec5b18461078a018c37c8210876f1bfc75b439d8e4608d411982170b8201ac130820d152e1bfc540851b0e950d2e28f851d0c4901ae10b85c1046a0e440358a09069604f409f86d886970e4411a85c1042e01ac504834b06e101ae0f481e703ca077c03580e90e462dec5ad820f8a361d2c27c844080d7056c535820f06a2023c0358b5b16f6245428d843901b10d2e1c8872316f61d1c28f874b03061bfc37d8ac31625051e1c88ca1028e0ec4535826f045a030a0a3cca1058a034c1ce814707162a4459b8d0b06960bec09f8a3c873b034c0f281df0842120404283c508fa00940a682890e360a5437c8aae828f034c6508147071718b465082c506f616ec17d84fd09d2017409f813900c630dc21280af045a23ec2298a8106ff002c53c437b921e11342298b2d164e2c841bac00b08490bee2dd82e10df21bfc33685e8828f0b145298b05166e09c456a82fb05f230a44ee86f9028e0b821b8c5c703ae07940f381e91ac10dbe310822d0b8d0dae270817c86d3147421c84fb03050d9e27084e508710d962468e8c86c708c413543618dc60d4e00184da865730e421b43098dc6197a183c6e3106d0b6e0198d1a85b3057c51042d19a1a000a167c00309a90abe2288b6100162d2a150c00b0b0d093628c817d0d51086610c8915122e1d9c48c421984321dcc3b58942843324ec3b4893e834b25043b98944832b151c001417b889e2474005892682eb086430f407b80f61b620b9c59d0c6219620a4c5b10c4504de01e813680cf337c1f1406180561ea202cc003073a070a01bc0570b7237f2001c06700060164316806100b605cc01b85930e3e0524279817502f603040c48849108e33342ab81951d96150c0d28215043e0a8c0b580af04560dac72341a580c20164001817300ce05242798175006e06244248ccd1d9606540bd80c10b26016c0d28085002e06b41f6853d1cae0f820cac05902921444347800283131c7c3168d750bfa16e40ca417b8006019c02c82af0293000c03380370e3e018402c803f02ba05ec0a4862d10a60b24602417b80c200fc26884cb0006019c01b871f02e614cc752817b09362fda0bdc7450df61c2c0c241498a261d14273854a806f01840a4803f006e016400181730c9e1b54033862d02ba061440d88530e2e0b245f9898d02f60edc1ca8b5c82f700fc42982c90c5a3a9423b810d021e207c515880102d6342c63a414980c205cc033800309e61b5426b8037800601842ca805902e61b5402d80670c5a124c265850f094a062401b803f02ea194c01e87030a060a1c3408437102e33342a583bb08161c5c2ab87f11092030406f802b02f6071c2dc88410bee05240fd872303ee05ac4eb8273060d05ee32783a11906166c0bd417380c2016400180670a46093424984cb0a1e00fc0b984a50b2a10dc329840b102e0f6c40580f482e718b42c9871f1ca221a4430884b10ee35d42fe81730b6e16e46858705037509360ae82a100ce000c03080590c5a148c12684910afa1924364871f00b60b3c381870504520b4442a88770cee1df4143838d07260b1c19542d185e6347a167c6490d9205cc6438670849b019c001806105421924364871f0b26093428642a18006019c02c862d054205740058853059212445f442c98b621912157c511086e13942a542a180c2000c02c803f0a2210dc20583db00b2000c100c595033d061e0268051016505ee11a864482e71c7c364877482df1c5c0c241498006019c02c862d10f50186030815c81fb144421e406180b20fb4030408d89221c6c54640638bd60f1438d858480c3018c02c800300ce18b429180fd08ba115c05d80bd0826018402b8cb7011a02140d6814b037228041c8863a80c3000c02c806300ce148c07e862d08ba02f429980610a72115c20980bb029202140a581a5003205bc0bd8585092205cc21e8b9282f708442e08ca100b2000c03383a10bde099437c86450e36169461d416f80b2000c0318871087605ba0b9c4f909221c1438d8ba680c321c4030805f087a05be4e18a748293000c4388215043e16e410082cf0fcd03f6001882119be1d6a073c62d180a34cc54340e181be0042031c4d109960fac02c800300ce1d6c666884910e217fc2ca862d0bfa17ec38e871f0aa616dc2af85b906e620fc02f820f06e21b6202cc00300ce14fc29a805900c603840b7817301ce05241f584d108c61d6c40f87c1030e159c07e83950dc205ec0ddc2c9025503f65ae891312d62d7c0c587630b0a064c5b080fd0421061e0c38395122625ac0c581930741061e37083a102f700ec02b81931c7602520a4c00300c605bc07080590a5e05ec0c3817b0006018c0b0817302de038402c85350a5e15a4114808502921104207837f0105061e0b082290bd616fc220417b8a7e016403383950006018c0b980e702de14d42978871030e06ec153817b06de055c1bd417b872a17cc0bd84a506e61b543828cad18ee0dd416c871b14e1095665e873a8377061c001853f00ce0e54031817301ce05bc38f8b55169a22ec3e68b6e830f01640ae800300c605bc07085350a5e019c0c385930e8a13d427c84fd0dea06ec1e2857d0c9220fa0c3c1870006016429f8067072a018c0b980e702de09540ab836e84ab061c03184a50ea1061e00180590a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb448782fb081e0fb4212442780d618d402e823d0272088407e8269074e06540a0852b0b7611ac0f481e703ca109c226845305f61bb45d98bd906ea2fea17dc5bb0b3a0bec31085e9078a15a42b58101176629e452786ab03ea0dec185830f157e029c3d5442784d207a40f28a9114a6309c0fa86ed166e1674185830f0c422b5405386a30d561eaa0cac1410a5616ec23586c90b3a188c0ca838b1522294c0fa8b3706220c2c614866715a90e2e2dd846b0d921d8c22982fb0bd20a845da42fb80b60c8c042807f0bbe00646f34195927623d447d876303ea24fc188890e81fb18d402e823d01f90506001854f09c2153209cc05d047a18d407e814100d6017411e86350762099c134819505f6109c1628425071604e4227890b00162432213c2c50272244217dc26904ce050403582c500ba08f431a842708aa11442128139165e002c591413980b60bec09f8139186e02ba213c05d047a05041d88269032a099c31a8146832b06cc04684350169050603582c500ba08f431a85bb0282099c13483c50bd6083c2b285870cda188c37a800b00c60fb42818b23121611545904141847a18d407ec223018609ba02ec6350b7601ac0a08391058a03f402e826304c2097c0ca8371041e2c342268b1486e301ac162839103d2079c212837105a2000c046840907e613c4585437188aa11445ae800b168d0b465ba8453168a002c5ad4195858a0e442dd84731212127c278820f011b305c001405d83d2079c0f281d719ee03f40a0806b0c6a0654162822d00ba297447b8455089a0e2c52c807d14b5017611685bb09e20bec10784fd09d213ec02e8139084a01fc00c808d17ba1c840be8439150d0236382808c832b03f40358141058a0e44116863504d2295c27882fb09d2065207ec0d7028203f4130825f084216ec31a8411078a17ac2c280850a12018c37a861108c6002c2368002841f0f1437c82e109d2018a07ec63503d2079c0f281d701fa33dc13740fd828218d41d882670b7610842f580850aca06e407e41418c6a0884221820f0842035c0a083c4841f110c2dd82210c6a11ac035822d041e0b441e285eb0e3219b428d819502830504137419581a609a4295839303290b462dd863500d608b4110846b0886083c257842705a202ec069826906e214ac1c98a730e7a06560ca8a6a85a309bc1d3815b0a5602f447888fb06960b42221c4af0b76088431a846b00d608b40f481e504c6098425e80030d9e1bcc266848f017a150c212844309123072266c46b0d9e1084246854307262daa25ec263044218d42dd84bd0842132e231847c897b098413185bb044218d423584bd091d12be2dd82210c6a1c74390859d0c4234b41318261095e127c23184bd817a14b2231c42108c512be2dd82210c6a11ac001851107a6153463e846d0821127e24f875d0ebe245224fc93b0ec2245a247c26104c618d4239848f034a187449787731259123e13181e903ca000c36786f30792187449844739236187448944718886000a237c8b508de2df43ae8b7688df1d643ab8b7488db07a40f286cf0de60fbc5a48bbd0ebe2ee2230c4a50651104620e85870bd50e76130826303850dc60f481e50e421bb436488ff15322a84134851b14de05f43b486f5153d083e0f481e50c46167437686c91509083606c83a704dd03f6231862280d701ac1b8407d9a62000a035c23503d208cc39180fd041a02ec107846100d6039c03e8261150d01f611a847f07d62bd45ff877316c501ae230820f01fa1c8c11a82330822147403e846d073a11a403583a717021db45bd446d841e08d4208851d00fa083405d80fd0b5911ae2c28d4e873b083c11a84110a3a01f410680bb01fa0e741d381c2873b104427784e1041e1c8c11a8233073a1c6c3828aa304c22e1a1cec41101fa0e7427084ef0b82085c2308063041e08d428b87230466009423586d50a4a10741f78b4d04c229f2235c1e903ca1bc4269441188c21042035c461041e03f43918235046601ac1308a970eda2a72035c39108c2083c07e872300d61db45c04469970a0984550446389020a842f544618b8207a40f381e503ae099463d4411841e083405d80fd0e4608d411982170b82104418c84178876110420b848108af002c1fa44118b0a17ac2058440863307a40f286cf0de630bc6168aa10ee609845c2420f846a083c18c874b0dfe084218cc31904ca09843a380fd0a32147c64c86ab082210f65028a290ee628aa208c235076f057c44343198b8207a40f381e503ae31ea106c0fd0e4608d411982170b82069418c820d0dfe1d2c28d8a81192e23e218cc2330e460694131826104ca086437a874b0a3e146c48983930722070418c88f3066624320d2c3b704c6098413281a512350ede54b890304da09a454e877314e503f639182350466085c2e08003076e03f41e485850822240c13685eb153a18b42374411842e17041318265128a17ac31683de879307a40f286f30d9e251c1318aa0876f000c10b85c103d20794289874b076e139c37a820d0a8a09942f483c50b0a118424686f30d9e2faa07ec0bb0006085c11a81e903ce3284108826104ca0f24207841b084a108420480fd1329103e1e2831901090f7e001841d08c211b41f78b9c87a7000c2a18c1708410f263918391170218b41e4851504221084042813f02fe) (q (ReplayFast.packedGroup 6 0x83601d8a2908aa113c0fac06f199e1dba0c1c15f0306147c28c849b144d060e0af817d09fa1bd40c18a2d0ece28a2047c04903ae1c7404686ff02fa147c28c808f02be0a6400e8a29087a27e43b382b7075e0c44516408f8586104c0e88a2902b6221c14b84250a6e129c40f80bb011e20040de806b06a9074601d82c30ee6113c443876f052e207c4008355027b08ac095c22d194101260eb808d17f214ac024813d02561bfc0be8127131a007414e8271159203dc4ea806b02960ebc5ae413d82be126c5158bf30a3e12cc0be412b807614ac38e801d025628ac28f817d0df61bd4601876b0eca2d7460081af042624bc228866b0ede038c08b8801103d04ae597801d068a0ccc1a08a8316ba2bf430982b7039e0ebc128812a809302345fc852503ae00742ce881d1506184c02484a50b3a236446682ad0652038c2c4857f0dbe04a40e8804103e1012e65682ad01c60a12024c1d70b3a207454186130e7a23640468bf9003a057c5158183027e04f409d8049004e00c401688cd195a0a142bf82e280930744024804b009a24bc2288b9683af02340eb81e9180a1c8462341e9803a310c2ce85990e422ffc3b687670ee630246058b63057e1bb41d78716811b000c0468471034b143c0d281d78e4618b460241a5988e1c8424a8bf68337147421c4197827e0424156419197b21d745f141519d2a0ab40a3c6f30d79039e295814114d50396719800281b3107c0a88084814b146c21c406b87260e440a5405d95b2306c07d89a6803b07a40eb806b00ba1c8c117801d0c5a03640a380e50322098c130826504b625143d788e3072605b4523833706662c1c59d827901ce144405280ab1856009c228866f1775039e117872301cd064602e872300d608bc00e80d9028e039431681e903ae2a7464285d90f5e2a8c3b58a970a2214540c8414781b2017400e862d00d608bc39181e903ae065c54e8c8504da04e40a387ae832f036402e801d0c5a1c8c03581d704c609843d7819587260e442a140e583d21a3c07340d980ba0074072874b09f210dc035805d01b203943a586f5032a0f14132801d03d2321409c8c570bde161c0f383bf1329065602e806b03d2079c0f281d71a22099c12f813881cb036402e801d00d608bc28f851b03220394131825f04b6158c68d419180ba0074316806b045e1c8c0f4819481b3017400e862d00d608bc39181e901b2147c28d8191032b3214132826d027202d44ca83eb15e9064606c851b0a3e0074238805d0e8e18b4035822f01ca09845158b5d19320cdc3558afc81cb18b454140d9803a11c402e862d031e1d2c37a80d901ca098c130825f04320dc4196814b0a560e4c5ba40e580ba0074316806b045e29745488a9b058a14ac3b583a714d9036602e874b0dea1bec62b818f003a11c43a3806b045e07a42ee8c8504ca175409c832d01b20e4c0a540d994d6227453885790eca1a9c537401d80ba01ac321801d0006036411081910a261d2c07284e7078a15241bc825b0419064600e805d0e460f7c06c8221003a000c321806b00ba08bc39181e903ca34a41e486f30d9e02ec23481478726150a06cc01d0c860174391806b07220b1406c826304c2097c12d8379078a02140728b1b01fb1be462440e58a26039206cc06b003a017409c826704d20ec40dc8e40803b190c035805d045e1c8c00e826104ce09a406c81a5152e2a743b38aa301fa0b140ca8a6081fb09841d38323032e26ca06cc01d01b2017413482670c860bec3a38cad0646029c1e040d9803a09a413382610c8601ac02e822f058a051c07e8a5d0ece10840428a5f08fa120428480cd8dea1c6c012401d80ba1c8c035801d019a0e441628b7b01fa2c4a066c01d0842033200dc01b02490336110864300d601741178723078a0644386874b0a3e146c23e80cd04c603640ad89e8803b190c035805d045e00740cd818f0a3e146c210847d019a098c06c815b072627820cdc01d03ea0884321806b00ba08bc39181a5017602e20c8c1a5017608843218d2908fa120418c845681731084207401d83ea0884321806b00ba08bc391801d034a02ec137825b0172066c05d8a110322070a0cdc0ad084211f205cc05d00d6096c391864303d207941c987730ed612e459d8c3106660cc438c870d0e2e291c58386ed02da02b40b286a50d6237ac0cd401d83ea0884321805d084e147c00e8393073a083200ec06b00ba190c0fa8221084e146c28f8747045e007405c8a6d04c611f46568283083a08f414840b980d6017432181f50442109c28f851b003a1d1c117876d0ece110c656828505061aac156832714de2834131815903810076117801d0042113410689e102b602e2226c021003a098c12d80b08887283c5c18b1906821aac57444278e961bd417dc421078908f62488b6883eb190c02e872300d60e44162813904c6097c12d81f516362c543b38b1908422b4437a842f0e9507d61c8872309e2063c5c08767170e065621086f91892021209cc2c5072208bc3918a7314ae03f6278818e80bb01ac0f481e703ca075c2dd863500ba08f407e80cd08622b3c3128623016a15941a5817d0dfe1bd42f485e71a22099c1bc8391058a2c545898767163103f6035863500ba08f409c822101fa09a41d38195028214ac2dd846b03d2079c0f28427127623d447d893d03ea) (ReplayFast.packedGroup 6 0x1bb40748b911426093435583b681d3006c037806d089211542c3817b0afe01441df40db971a0a845e340cd803a036c1d782bf03222f845c680cd178d036e5a98b3f16aa03345a7408780de01b43b9876d089214ac00d808701b60d9c5a740db803a0ebc15f82bb13062f3c07d8ac4810f1c640a7850a80df006c00180870a8a140c0378ce480eb16ec242406f8006021c2a2850309d2139c00d801d072201bc06d822d058a0b8452e80751629036e00185c118c612143828489183101be00180870a8a140c00d806f043e0f12043c0030a2614440d2406f8c5a16ec001801b003a08b4037825103b2167c1d780770a8a144c2888c4280ef0b141c884e709d2140c1708c630e0a2c62037c2c50c5a16ec001806f0a22151427384e90a060b84631870514bd01be31685bb00061894311851305ca1512036c01d00de01dc116806d07222d6c1d781d904a22a0203ac25103b20eba036c229003601bc5e1801b00de01b40428bf90c5a111c2dd8b950bd601442e883bf0b0d01b600e801b00de052c05e892d01b601d4036808680ef01dc067c05f1a3d021e00e81eb005a020c04380cf00d60ed45ad4077872201bc00d805f00ee18b40f483a1043e328410885850b12161c2bf83c50dfe1c6c2848087005a0a240748491159a0aec5b34077803601bc0cd8391003a2f5c5ba83af076606d415d89dd100e03dc56a406f803601dc0c1806f03370e8410f82110b0a0f1404286f90a121c6a037c183058a01ba0c1c077003608a42a183c5010a0e4c05e8323122901be03b806f0c5a006c1bd81830452103a0c1c057045a16ec00d820f042a07f43f187ef014a0bc463140a589e21be463882e080ef01bc31685bb003602ec03b808d8b0e0e842f5822d042a08a401d82c511a101de037862d001601dc223808d176e1874650822d14f1023600e875f0eae1d4c5a28bb3176a0afc1da83af035e0c4450c8349164101de005801b07da2e22037c01d00de08cc548825700ed01be00d801d00de1874615807704a207640e78b05069e0ce40c18a3d16ea13b427d817f075e06bc2a1407780360e842c3800b07da2ec2037c12b1521006e00d840b014a01dc037808d003601f461587210b3a066c0ce4135826a20820cec36f1521066e03b801b00fa01bc205872103062c1400e81cf04a20844156819982be28f428e835a83070d3c0cd8a3c80ef01bc046801b00fa01dc39081830c3a109400583ed176d060e03b808d003601f4037812b02171c844518a970a3605f437d86f501122a542c2857f0ed21d8c5358a93057e1bb203bc08d0b7601bc00d807d0816167421c851b0a3a145c03b809682030ee400583ed118d025e6568dd2811f0c440cc407782be22645208753036228fa037c01b08160294046801b0816007403b822b045a171c31085910b3a1c8421c851d0a2e01bc523815f0676221c5c082b7075e263a037c7210076007422a844f07ca207c3e0806f02be074411e4077811a006c03b875d0eda1d9c227808f012e0dd453e861b0b76113c3b984550ece1d7401d852b081600744648bbf124a2d342ef81af0af2287437b815f04be338c11e40978b0a009453e88c9177e2ef430d867f0cfa0672047c08d00ee113c3b6875d0a4a006c04b808f004a1b545de409782aa3162047c44f08aa025c3dd880d021501de0468077153a1c842ce85bb0c4101de00d840b033601dc3ac87550ec21c84046801b0c2a149400e86c502be282c5228a430dbe0ebc188831f064227fc1a189fb039e1a94128828300421b6203bc08d003614ac03e840b003a10e428e8517148e057c44381cf04a2007403b81bd0386198403cc3af029501de00e807900ee36340df82b7075e0b2a046c43b0037075c38e801b0c5a08cc57a804987d6394a00dc1d7011a01242dd801b0b3a2074311808f02022cb413086ab03062bec1a08a2884c3235c5fd876317fa06c62ef88cc830716742dd88d7166a2cb435186ab0af22bec2f185df06622ff45ad8705057e0e6c0d7892d18ba0a12080c59d0b761c74292876d08aa1dcc2278101012e1eec169880d0ffe042c326864f022d042e67f8ea8820305540af84a5110e1aac35a88db173224c40288100811f02340eb8049003616742dd873d0e72023c0c18155021614943b687670362129444386ab1932097c603410b803602340eb80490b76167439e808f11ae042a12fc5070e360c420c1c2c3011a075c024801b0b3a207438e825f11ae060a12fc4550ee6083667880968307023402485bb003616740eb873d011e042e59a88cd195a0ab42ef8dbd02162ff43b4870506162d6a085c52b0a4a1d9c22a877304be1b12047c15f06b622545148767119a177c516401b8092075c046808f0306006c0be84fd0dea042c0bf820d0ece11543b9825f926606bc5b0420d97fa1da45ad81ab1316274c07c8be6821716ec106801b02fa1bd437d85bb0e3a00ec2cb825f09260fa464788691ca21614130876d0ece11542278c071266042c5cd426191ae2cb42bc83450c322a0212fc03b0e3a007411e8b2d068a221c54081cf04a2084200dc5bb0e3a007428f85190076083411e8b2d068a0ccc4438a8116b6073c12882b7075e086c36c80e3003508f62cb85bb0eda113c443876f052e323c43486990c8e19242c280e305520494141801f008215e4109c59915fd))) (q (q (ReplayFast.packedGroup 6 0x147c09240878046000c2958393003a0ed4156872116f6038c31685bb1166006c64f8087024a05dc0be86ff0df62c4c141873505221bb42d585a70af1021e01180030a560e4c3908b7b0c5a006c267824d024200fc37f8a090c3a042c1a28b1280eb0e4c01180030a56007403783b516ea006c64f829701c601d43908b7b010e04a409184cf049a00fc5a286f5013a114c10c408780061c845bd8b7516ee1d8c34a86c916fe2dc438584a302f901d607184a5025101be00e806f004614ac1c9800316ea18b403a8087057a11bc5bb8b7b0ec6049c5bf86f502fa1182043c00305821b7c3908b7b00fb36f409388c480eb07840f681eb003a187a037c2bb07660adc0718dbd04fa15cc2b4808e809f16a40a4402387e2013c36780230e42165c32484950d2e32441f04023803a008c027806f07e201d40f78ea880eb1674367852500fa006c01f8bb300ea16ec04386f30b5615e435186a5176e188457780ad069e2862043c2b9057e2bbc5a28339066a2edc30e8a7880eb1b3c5d985af0c16183c3798bb714f20ae41a68aee80df1b3c1f885250c5a01bc5d98e97176101be31686cf0a4a021c1648c26809f14941f8802300fa0074027806f17ba18b4322807480fb09744634075976200945fc406f87e2149400d87210b2e125436683e109ba337c41484c301c6122c325404f80460fc4292801b0b02013c36985af0b661c8424a8bb1007e231c5db8bab0c5a146c2418088809f0fc4292804f0d9a2fec0128bb2809f16041f885250c9e166c027803f118e16d42bc8603081a0caa027c64f0a4a097401285b117f2365c31685ba8047006c027806f02820fc400d8511004a151427384e30a0601f432780db030a01d401140db8c9e16043698c8a80fb1c840be849509562eba03ac6c70dae1254255880480470fc403e85110a8a139421b85030a0a138c0a086f103f2030401285110b0a16ec01185e70bde183c05781670366125c25688a9175a12dc4e5404f87e2013c0438075007d021e2d980e880eb14442a28503028201d42448ba70e0a03041e9407580fa0f6a027c6cf07e201bc03e85110a8a13942818437009e12345d2404f83de01d4027845a80eb07bc609807480df03c401f401b80de021c06d801b0006050436783f101ee03c45cc40f787e21bcc0f582bd080625dc55d80f70512052c4e4401b81b6021c037801b0a4a1b3c1f88bfb172a03a627586f28037057407483eb003a006c06d8645010e00ec2be80f50056124440489390aba337c2c8855b0b2e11e433181a081d3007400d80db0c8a16ec043806f01d21674695812b07da23045ca88cd0eaa174c5cd412b807634ac1f6802b173a15743068057194103a6043803b0e42165c3648649187a38da06dc0db07da006c2d88d2a81b701bc00d85b10b5e07b4043801d17321b3c0018b950eca1dc45cd8b41075e0c8c18f89c9157603dc4bb4087827a01bc00d801d010e1914164899503ba07b41c883af04b2299a043c585027a01bc00d85bb010e036c30688a11875036e00d806f027a021c06d8bdd077223741f688c104ba000c36a88d70eb2236a06dc06f0e42237461d40878b3a18243028721150d01be00d843b0c5e006c21d860f0c16181c037808701b60094650822d01d20fc4252828a81d3227c5ee40db803610ec3078ca101d2056c0aa8087003601bc21d860f0c5608b402b86c501b60d9c29286cf07e204ac0a7813508b9053e05d854300fa0dfc212412b8e0a1c6c53d8a9f078e2a52074c087003601bc21d860f0c16181c01d80e9194234843dd8ccd1c56124c04b40e9810e006c037843b0c16181c052c4a5012d021e00d806f0876180c305803b0e42165c04386c90c9238dc249849500060234052851d0872102c0748be3185a111422581f481d300ec00d806f0e42021c32485970d9238dc21d860b09260234052851d0872102c37682b901d2002c07185871822004c09440e98076006c39080870c92165c3648e37092a000c61e40a58d92292437682b9110d023601d86490b2e1c843648e37092a000c2498155110e0a5c2aa8869191e1dbc1f58d4109b1021e21d860f0c06182c30380250bda0fb40958a7c80df006c21d860f0c16181c01d815f06d201bc390859709360a644f8889b192608b43238649190501be1b4815f003610ec3078ea900160fb409589e280db19146f3401b803602340368e8d07da023400d806d010e2e2c5cb80e90b76161445b8c63074202941628b2280db006c043806d011a0a6c5e6406d80de01b400d808d010e14942228b9701b6053c26d84d3094a09343908bba829f057c1b48a1a81d30234043806f00da111421d8b96811b0fac04685b70b761c8c066c23316390236043801b019a02340748bc4811b006c04380cd011a03a600580250b0e0d9c2f580db0e3608a206dc4ef09f210e2046c06f00da112c043801b125e0234028801b01b608a42e883be81b7021c00e839116ba206c1d740cd878a318c242800b04521c14601408780de01b400d862d08921d9c22785bb010e12145c7800b1791021e00d806f00da11243ae876d0ece1dcc2278087019a18b42dd870d01b62cfc4558b5116aa2d3c28d861702fa0a8439340db803601bc03684490eba1db43b38773089e021c066870d0c5a22dc2dd84550a560c841d185eb0afe161c0bd81af01b6) (ReplayFast.packedGroup 6 0x7401f83eb00ba18ac2d8806f02aa01d4108821f194208fc1618085010601ac018802d00ee0d640f885530ffa203440a8cff048101d60338d0b0e46016c00d80c5084200742dc80750452150c0418393002e00b403b82c3080d01de2ca8eb880eb1c8c1c8859500d901be02d801b018a108400e8c0d0ac602d40228dcb1a3501b62dc82c51d71017600d842115a20314036854307220172036c01b08422b44001803f00ce1c8c062801d072601b40cd83b30272076c129406d8006031421082290916036404283c501ca0c8c5b7406780360314210859d043a16ec319843118862b44289800302ba019c1e9822901b21522033c01b08422b44001801d072201742a483b300ed0176001805b018a2bdc098848b12da06cc0dc85630101008e16182c50421006e036806700fa006c03780c100ea008c02e8003003a0a7c1d781c50286037c144815d00f300ac07a849110261ecc082406d80ce006c03780c100460174001801d029607141d182ab00da00640198031005a341c0f8857f1bcd01b6037801b0182052c02d822900fd019e00d806f01820174011800300ce052c0e28cad00da0c2c18680a7050101b6142827f0636029a033c07d003601bc060802300ea00f4001801d07221c1403c83af038a050c0a6828900da021c38d86f904220b141818add162625a448487ef021e1144033408795d22de448c897308a2043c3c18b4a80db01f4037801b0182008c001801d00f20ebc0e28289029a1c141c8805d195a021c55b8b7f11720a540f181cb00d901e603e87050722006c03780c100ba008c001801d03da1b7c03c81c5029a32b40438b7f16f2246432282af1d51021e1c8871b0df21bd410886bd058a16743918b1a80f3008c02e86df00f201bc15d81ab00fa1c1400d806f0182008c0018289011e2a944da8aa912c6241404380f90896141c579408f80fa0a243828391003601bc060805b00ea01746578cad04fe005c05382c30102085418087f3101a03d4212407980fa006c03780c1004601740018079038606f4330838d07460aec0a18705051232b413f82c306061fcc406808981ea0572043c705154e2a9455487590e361bd4555407d8036008c037805d010e01f42ce86d5000616ec0fc808902ca135436a864f093a06146a983bb0829022602e80870b3a008c36a864f003601bc060805b000601e405880af0cc2187435e408780ea1c8c3168d0b02ba17f4660847680fb000c39e816d086a148203ac02300360174037811280bb01bc00d805d00ea01f401e849b053214f440f87d701be04740aa807980de008c001801b003a03040e180790379017603e806f00360a5c518805d007a126c29e82b1103e073c3eb805b018202bc06f8e2480bb165c03780230036021c052805d07d600943318c9110d50176011808709460a5c15480a5011e01740be86fb01520fb41dc8587011102a6249859700de008c001801b0cc6323c434886b1d5901760548297010e124c3908023000601745dd8663176e1db41cb405d8152008c04384a30552047c052808f00de01f400d8a310e42000c00e83ed0772017413882751b22036c162828f0b76161c2bc8599041600bc063405d8006017456b89a501f6305202ec44f00b9036e59d844f167102a6011808709460aa4052808f003601bc0b3807d0e42181c30586030c1e02a406d83ed077217b4364862f0b0e1bb42bc8a49154209ec1a28b3c81b729f450e8b9111920d142ea8b2504f615e2054c297010e124c15480a50046128c047860f0c16006c037816700fa165c390801d015229f43318a1d068a0cec6478b25169a21a413d83af10d633e40b740a988260fb40b8408f8e42008c001801d0c5a1d1c21b83bb0b7e102c04780a90c8a16bc2bf85a518761b244cd40a998562f7c2228bba811f16fc27284f9003a009400582c9011e1c6c332408f8b2e01f4037802300360074611808f19ea21aa052c06f00363a92047cc23130e0fe41fb858303e2344401a828f0399021e00d806f0a1901f603780230036165c03e853d191e21a4435824080fb0a7401182410b2e01bc00d886b10d2323c29e807581c6327c6f1406f814a023c15b82bf00ea01bc00d807d195a167435e860b007e206c754407d814a023c15b82bf003a0ecc15d852b0046000c03e86c90e2e1a1a03ec721010e01f4616408f814a006c0478387007d029600d801d0046000c1c9852b076a023c01f805b00de16c403a80a50e422dec30680a8814b01bc00d808f007e01d40118003072614ac02d85b10b3a3aa41df81870c1a02940978970815300fc0c382b2811f14ac0118003072601d4037801b086a182c3078b7b01ce1c841a6834706a22b8c5898197141101d6037852b0726008c001801b003a1c8c1648645007e07b41da8b7b0a36364a037c52b0046000c03780a90c5a008c001852b00de01d4097898a80eb008c001852b00de02a400d808f00e902a609789a0811f056405d812f12a901d6037852b0046000c03a812f11d501d601180030a5601bc00e8075076a0afc04383b3003608a41c54087825e268a03ac06f02b214ac1c980230006006c5ba88b3141218b45ad8435015202740518109122a04ec1688d7e80df008c001852b0726007403783b500ea2b8c156872116f6038c5ba801b193e021c5bb87630d922dfc385817d0a32)) (q (ReplayFast.packedGroup 6 0x5c010805d0032018c042807f00ea1c8400e87471a1601b431583c501fa0a140f98a6080db00642dc8d0b0042164c00b801300fe01d4014805b0036031402e8721003a27640368849108e21440aa8ccd0aae200405782051aa207cc0038299130a0fa200cc07f0052006c062805d00421c84210821d043e328411f819b05b6346c315863d0032021c36486490e0a0a242be8c8c810f287c2d18c8280ff00a4691801b0052031421082291a36005c042807500ba0084390801d00c601fc05c830f062a18cc14087471a1607cc539407f8e42006c1418327063a0f1458d87470c6501d600d8029018a0174010842105860844162822905b6346c0318085002e195414186c90c9215f42488287064e19dc1e2885505e618ca014c05d00421c8400d8421027a00a41618211058a08a4031806f00ea00e414c87d11be901d60ad8721003a038c142829d055209441da8a7301162782037c42101aa150a031c721003615cc2b48a1f0bd617bc364862b0c661c0c4ec887d0eed00a609e805d00421c8400d842100520a5c14c80630e8e01bc11480750ae615a42f582370c561cec67d89d880eb038c1428dbd05960c2c12d8a7280df0084031874700520a6414b813d00ba1c8400e806f143e36f414683af117629cc12b825903a6320a037c02100ba04f401482970532018c03785930e42006c21080750e421ffc43483591ca201de0aa88b080eb1fa4425873b11d217f2037c7210af615a42c2857f1b7a1b243248705050e19cc42a87f9011a0d62031c02100520a6402e87210036108400e85bb0c6601bc1088ca100c60e8411b82dd00ee10b430e85850afe03540bf808d07662842037c01b0c6616ec01080290532038c14b842100de0f142f58569050a36f4107831680df015c00d86330b7600840148299052e04f402e8421042a08a40fe87e30fde01bc2f3870306020a1c6de8289143d01be2b485851b7a0a1c6404029827a01740108721003610841aa87ff0fd201bc03a85bb0c6600a403bc19b046d01d602e80210e4204f41aa87ff0fd200743a3873b1942170412c81d9039e2bac1d7823680df006c05d805d00421c8409e83550ffe0b4c04c80d4805300a42af8c6c80c716ec010801b0842084410f823705be0e84031836b0c21017600d839301aa01da014c057003618cc2dd87fd0ffe210c3f48c6d03fa156410a85550b0a17aa010c05d0036008406a815b072602ec09e84210052084410f85c1046e0b7c16e82c300ea18cc03184e102fe01ba03ac723041901be2e0801b0c660f14031850906ad00a6014805d0076006c01080d502b60e4c05d813d084200740e3805701221eec3dc82d30aae1ffc037825704a216742dd86331d5207740ec807500fb00ac06f87a480eb32b402580e30586045c0fe871d02c60854107815080df056c4f0817900960b0c09f873b02fe18cc1a5402980ba006c01080d502b604f400e83b507660aec15b81d9005209440358179025e2522014c2290842084465083111a7a18cc1e2402180ba04f400d8421003a00840ad815f0a8600a41d782bb056e01ae6568dbc805301ac00d842100ba04f4010815b0a86055401482c500ee04e444e8a570b7618cc5ee820f0a82379c2f08a7080d7006c210805d027a00840ad854302aa057c0148077003a095c128859d0c6607740ec81cf075e01ac1a78ae5114a1d5c5ee8ae7195a1bcc0b1406b80ba04f4010815502b6057c014801b0842150c162805700de08540fe87e310ee007412881d9075e073c0ee82570b3a01dc035861d11762f7465681470d8901be00e801b0842017409e802102b6150c0aa815f0052095c31985bb041e012a014c01b0842150c09e801d00be087c650819b010618ac31980330e46096457a81d9075e241a010c01b005218cc2dd859d00ee0174210803b00421c74681842d034e021420884630a0a002c001854907de06e40d68a00804301dc00d84210042017401d801b005218cc21087ff05a63484043406b803618cc2dd859d00ee0174210801d0c4611ec23e800300ce16145ee83a1136e0942033c0030a4615043678778805301dc02e801b08420074391823300ce01bc1198029002e006401d806b034e003402b8085042232842e08143058609641ac85a1039e1ff459a87c7092233a4082406f80360174391807708423094035402186b20b0c1088cad00ea008408b406b846600ec2ca8e1d01360b0c3e0821110a23152033c42100660f6c61283eb0076371c04d405d80361084062805b00ce1c8c685807700ba0b6c10a8229043e0a8c03e855700de1fec0aa807480bb006c062807700ce342c02d842100ba01ac03e821f1942020c055801700fe021e0cd80ce80ff17040aa85950e4618ac2fe884910a233344008dd7052e048c088865280fb01ac0aa806700361654685872300b6031421085b918aa21244238851199a155c400807d058a0a8c6a88205042a0a5c003808307d2004c00b8493080101f60aa806700b6006c0628421003a08a42a1808302b2004c00b80af03e6048a035c0670036165406280771a161c8c02d842100d63154677807480ef006c210819480eb0d641628cad0452045c00b808280d7006c2178d0b0e4603142108211043e3284161818f010a02b40358a1106b20c3c3ff874d033501760338d0b0e46016c00d80c50842) (ReplayFast.packedGroup 6 0x164c00c802b0afa124401d80e71272000c1f6863f08423a0419787031606340433c407f80e600a40718a1f050a081c1048077803216143878bd101d62124666853680bb35c402e4073994200a600382c50e761fb44288aad00510176142865d0e9d00a600382c50e761fac3df87e7199a0ab401d8595032601dc1f440078052001c72f801900960ab4035830b062e32b4071805d059a01cc00184a5087e1e743cb882f0c7e15942b68d070bde0df420c84231d2501ce0038e5f0032012c156806b062e32b4071805d00fe0fbc1f8807280ff001c74a80290b2a012c156806b062a32b4071805d05960b0c4dc8e6f084a021401d80bb06c501ce20e8a4a8053001c72f801900960ab40358317195a038c02e8e950f56167439780970d7a12943638ab907de1ef42ad89b8804f01fc34c400781c6009c07b815d0056122c0038647143e125401482a51a92010e1f787bc8053287c2b4857301ee08a400c8b310afa34542f785931aaa104c05c4007804e0574245802b01ee001c0718e79003200a4021841300e6028c31882291a2a11ac2bd864907a2202440787e310c2216c33b82870f560a0c14b82c30596222c34e40a381ee164c3928713014603b410a805d006e0a5c3f388430d3503b62c98019166217a4235857b0c9236dc6aa40a3803218ac31f89d907e6212440683ca80e712540134043805239e4013815d091600ac00380e300e612540214073805239e400c8b31004e057424580f7000e038c3188d590bce0f14076857f0442017411682a9053a09443778a8a8087006459884790b261c941198713008618ac31f89d91c8e0fcc4248215101a17bc2bd83ce808716e41e28c63042a21b2014ce79004e057424580070b7616f42e0823104b61254014874f0a322a22014c027000e170473c85bb04b61c94118815d09162a3a013c15d000e11e401480e3004e03c401d802b07da1572017c03b0afa124432480e310ae1a7c17985b90462377c42382a51a92215430086910ced00a607180270afa124401586490b2e001c00c86c9054a0b1c6a48e7904fa392c33b85730ad2215442d8845101e0f442098029064a17ac31586330e3e17f41798e0e80533a2c2f38c410c65009e38b8a230b0a00640144007988a006405180071662348c01380291d8639ba014ca1f05221b8c34240278af63b042c240078146311400c8c9f01c6001c5988ab90442089401483f907ee187c01381288053001c05180270051001e0518003005e311400c800701c60fb4598863101f215ac2bf8229078a010c337807317462e8422a892081f308a468a40e9966218c43c940a39cde00bc0038c9f01c60fcc05186490d9633fc404880b10c220ac26481670b2e363a051cc4500321c44727402f988a0064017848b01f100be622801901d212440138597193e038c01483f907ee04a424885871a4619246228019000e0a5c154829d1a2234543928e850d3e21243348d7c804f001c62280190b2e128c2498003004e161c154829d014600fc26d83d707ba1ba4205802f1a2210dc68a40a38b0e006459883f907ee028c6888ab8804f311400c80070b2e2cc425184930006327c0718123004e1e0c1fc83f70b0e028c43a863115721e741d28d1081473a146608c60806b16ec3188484804f0ee4001803f09b6027405680a30dd21bac013802f006a0f6c205843710ea07c41d48639044209ba07cc48d1a7503de36386cb143e05ba078cb3104523a02003c0070862022c1f58c45003203c41fe83fb07ea03a401585971d3a071c64f80e30c9233fc248857d1012260441d84930b6e04a4154829d1a2234542b285690b1234d410540f1800e022c6228019092a03e409980f701e103e61d580cb02ce068a078c0e3143e0a4414180f1188a00643888431131204844a880f912d60c3474040f986760cfc4ad89910c32184c2e785ec81ef0fac24686cb098e20a466f8d1681e3287c62f400781c628ec2c980e300321c9469185b9045e2ab44248847199a210c2ab800701d2192400c869f166218fc114857d083a0f12074c711060d001e24a8c9d07d2287c14880070d81039e01d8e1481cb000c24040db808e092c0ea40d9842e05d2067c4210bd5031e01d83f118ce1f541f18493018e025c00c873e818f124c24a859d0e5e025a05cccf507a102c61448491020902ae17f8305050e1c0c34240a985fa26f470c40a78afa124408287c30f661e7c42f85610cf1029631985bb083a121204ccaad01150246437808a811f000c629408d89260462045c431007d021e1f5875a80ff378433b40678c9e019c64540758b820f52036c3bb0b8a15e2033c48b0da9018e06f848b0f62204c1e7405d85020c4c1424031802e3192014c00309a5008670183e8803b124424682448037287c146829d1b79006600c82150039006600c807f0042006c15187ed10a22ab200dc07f00ea00a402d801b018a01740108721084218cc218803f15a20fac29180030d9a00c4040814300c6019c11580b3193e126c26e406786aa0d6414c8ebd15ed018e31985bb08421fec3fc87f110ee0c14033870318c500c601f83eb00b6004c01985630166125424581550456130c1ac88011061007600c807f003600a4062805d0042108468d8063002e00c400e85bb0c66083c2f5828505060ad42c2401d803600a406284211a36)))) (q (q (q (ReplayFast.packedGroup 6 0xfac01f842f005612442be83d1082600a400c80070512333442488390f8a165400180e3016200240078ebb0c92026433c86770f461c0c36385b70c7e0cbc2f38793078a03242bf80d900b9000600080470922010a000c0030036327c07180290082009c0b3811310f2048c14b8e6f0b2a0fa400080090e4a0f841f680cb037a050c08287c3108a218455686a100ca157c4e740278052021c013807e8113104c1e583ed084101fe012807e804f011c0438029003216540058027033e3aea013c087001615f402080290b2a006c64f80e30e4a192434f802701121b1c33b885510c2382434b4089801615f40158007028a0064001801b193e038c04487c9101e0f4407a81230826027431f84808113000c04940278c9215f40158007028a000c00d8297053a009c3638089012704140048e2909b102262be80190f921ecc407885f01ea19e438182350c7e0eb43ce40278c92009a043c007028a01042ca801b007e0fac0218047005633fc40987b3020a00241f2407784e20ad40e48074808f006c737404380520064387802900321b8c50f8184808300a400c8007050e0a24371802f8b0a37ba014cc450037001c0718029054a00bc50f8c771b020a0416182870086006c118873b0fce1fac66687c70f7e01040238145000a00ec0c9818b04d501060208029005e287c6c08c770586006c39d87e7199a01dc04381a880ef00a40178a1f1b0231dc161801b0e761fb442887eb0f7e1f9c66685b900ae012a020c029005e287c6c08c770586006c39d87e7199a0102036c3eb07e634aa020c5950fc9006e021802f00520a940718a1f0502006c02080c719be20a403b806d012d01de1f88bdd04ba230a036c3f1092a328a020c5bb0b0a18cc02084211ab2179c33f845f02ba1b341f788e1174a24dc61d80510b321012020c6330b76161405d84211ab201b42f385230cfe117c0ae84950d9a01cc2618cd500ed006e0178029054a038c50f8281052631dc16b801b0f02000c38080b9005e080c01482a501c6287c140828718ee0b0c0038041017a0222020c02f000600a415280cf0b76038c50f82810526161400d81690246007c0208c3b0b3207c41cf80d3038502260a285bb0b0a057429b83ed0112205c66f83950a561fc441082ff0606116410a8e10808700bc01482a501c6287c14082931b02015c0e38c7705ae006c3c080070086000c380815d0056028c01d82030172387c0448817103e21043f080f301de034467680d1005200bc50f8d8100ae010c051803b01c61e0400d8c7705ae0a94140829300061c0405c815d0406387c40f87c10126033c01581c7102e210407783ed0b761614091801f008230ec2cc81f1077e034c47240d1805200bc50f8d8100ae010c051803b01c61e0400d8c7705ae0a94140829300061c0405c815d0406387c40f87c10126033c2dd8585017602f40e18123073e007c02082131875024e0aa8169017a024a067c59f01b502e62dd8429084218cc717806d0e8610b4068823a814700bc0ae8029143e360402b8c77058616e439d87e70fd61fb466687bf10a2012e438803b0eb6165476480950bf6108405d862b00e5011e7308d650b2e124c71140438916057201ac557107219d401a803705de1cea017c02f02b900d63818705006900be2be802f0ab600ec35f8029005e191c6c0805718ee0b0c32484910056001c1448e61094a05146d58705072a0c0c3bd87ef0fc6329a017c57d0922001c1448029054a012c0518047078636f416182d50ae615a401d8597005e18cc0218003017219e433b87030e0a1b1c43340b9800600ac42d885f101e1fdc1e88413065e21340a280d48147012c2be8491005600ec2cb8d86809715f42488007051200a4656804b1b020b0c02b80a307de398425281451b561c141ca86791bba0c0a051c03b00561572023c007005218ec05c8597005e18cc0238589052a0aec05140b9800e089c644829501470af40518155005218ec02b8421000e0a242cb802f0c6602e43de86c90d961cdc001879a817300ec1f583ef00e6000c05d84d909263752051c029054a221c249808507d60fbc1a9408588ea01da039c3eb07de0392036c481004a11f2014c029003201b40398085143e025e0ae808980560fb470f8817101616ec318870f0b0a09dc631408580da01cc29b88171016022203fc01906c101de2cb803b07cd01ce03680290032001c2108d590512192400e80730b0e01dc021c6cb008501de003802900da00642108d59051200740398587005616242bf85690af618dc07180030b2e00ec19780d501a2035c0a2838f0c3e0a1414082c3052a1dec37582bb1c6101ce00c84211ab2192409e85bb0c6e179c02383a10e06085465b82c503fa1f9c42c86750cf21b2c1ec406d805200640038cad055a01ac2ce872f096a1af404b86db09520a540e581c900da36ec3188439008f16ec0674029803200a40398cad055a165402385c1084218fc10f8bd1074210442b2802b01ce1294626404780521704039803b0032038c650821f00fe119c03b80471a7901fe2ca8cad00560fb4764819f102e1c3c2c2880b04ee17ba03bc21f00fd01ce014800701c601cc15485c11942087c03b8d3d0512021403fcbd308cd01ce03980e300520064003807f0512170410f80850b0e119c21285eb008e190412c40858c92) (ReplayFast.packedGroup 6 0x1c324859700020a6424d803d19fe037c1f586531976207c39287d7012103662cb829909361a744348c8f0a79035e26084bb079501c6001807081a7026c3bf40b1805602c2054c3ef015101ce1f6807281a3000c6c5407f801a01fa067c48b06c903362dd81728197322418d40c9891620d2063c05f166502f6006865a8177003435e40b9801a1aea05bc42b1bd502ce0068372814f1c14053408987720222057c4c719c2040a051c1c70e9101360298cc8809300f4000400d801a00643a0873f0092109420d80a3009a10dc45e8160809b003402480a300321cfc20d8741086e003400c873f02c2028c02685b9009211c431684250e3a16540f78bf90bee14ac4248e61199a11da051c42100910266240800b08f901260008049001a006402680570e7e16e4438803b0d1a1c7406f815d0022213c0a9404d99420ddc10840498002028c062800d00321cfc2ca87490b72016c024871d007a057402683eb07de01cc001862b0bee212466687c707d2124c06f802b0132026c0b580b3028609cc0e0801306da02ba059c02b000602c43ed409b828a32aa026c00d00321cfc051815d007a03142ca87490b721c7402683e519be333441488490bee18ac24085230006125c04ac1311935013600680190e7e028c0ae80c50b2a016c005809b012a346c00f804d008a020400183fb15a233dc2e685d70dbe02cc167405982d60162059c6b70d6615e2040c0c500b60064005809b0102050c05440a3801a006439f85950e9216e438e862d0bee21246668001007a11dc29883e4812b016c05983811b59012604a800d00321cfc05187410e3a165405b862d0bee2124427880d104e02e405d80c1009233ca05cc05b04520b6c68d80f501360ffc63440b7812a003400c8229018a346c052c0171cd9026e0098563070202ca04ac00d00321cfc43880a30e3a0254316806f0136054a051c5b70b7206ea04dc00d003208a42c5873f10e200ec42787bf0146026a04ac00d003208a42c5873f10e200ec38e85fd109e1efc04d80950176150c051c1570001026600184910fb502262c385c1119900363998007000200f439785950e661c7404480a3001a12442be8d86801b1cbc000803d0b2a003400483e919a6000c21f8098801b161c1dc871d0e661cbc000803d0146165440b8ccd0f8a212462a800d0b820a241de88cd000610fc35b84d4814716540158587084a342c69583eb19a633344248c55194a0e8204bc01d0842165404e8587031a025c004409d807a0272044c63f000200f4044872f0b2a03140ae8421003a00ac04ec57d05d2000c1974097902e1f141de40898e5e1ccc04480010012336c40140898e5e00ec39887330e3a022424984a501be057c04b87d3013a0472044c001087e000c399872f04661c740af809d01120d7416180a309b1025e119884b097e025a051c3eb019a16e4108409d8e5e1ccc38e8233014618ac2fe8849199a0272051c2970e661cc46568d670e5e08cc0af80030e3a027440f8ccd0f82212416c85fd0176105c51484551651027621f80030b2a1d6c329809987d6389a04bc2330006323c42582d30eb617f416c83eb0176114c20b847e81273ac400440898e5e1ccc119815f0e3a037c01e87fd0ffe3314666884b05a6200c08e875b0bfa0b6424983eb08a637b2043c0df0afa0fbc3e7813114660a5c664815f047101fe001843f0f2501ae248857d00a619ec363845e80bb15f40aa8057038e00ec248802b00c21e7c3e488090fbe000c00081570732014c73b810480a70a9c11c404780ae071c01d81930f7600ac3d2404381ba39b2014c0570462095200dceb10a7a0002003c0070fa600643878585001e000414c865f10321b8a007c70f0b0a12c2003c0190e1e16140038308801b170400c80b7043618ac23285fc800f323c00380010013165424b8652800f00643878007191e316c000400787de0fc40524001800e006c00780011cde122c1f78029003200340ef81e5001232b4156806b052a010c2b2856d0e1e190411185e880870064368802d0b2a1af4639871d09260f844c08ccd0aa621246b6402d8b3a1cbc35e400980320fbc2458597001212541f08981199a15ec424870f044608d45568b00801b006c0008e6f07de00a400c848b00b6003c64f80070086059c06080af045600342cb8009092a011c1f08817101602246ac400d805a006c02180c1193e016c0b380af1cde0034005800107de00a400c848b01c60ab4096849300a6187430d84b51d7e2bb41a78a1680a732b411580190b2a16e412989b907c216843688ccd0d7a21246d0402d8036010c0608c9f00b6059c057822b1cde0034005802d00020fbc01480190916003c123823f0b2a011c156806b13721b4457f85810b363712023c595092a1c9468b8981199a154c42486008087006c737800d001600041f7848b026625e2016c01b193e00b405f8052801b006c0008e6f0052122c003803f1d4a3694099838f075a25b2004c2890d9619243de400180860004007801b1cde12442be8009022621e475285971b0610c2004c043003639bc0038001001e00a400c82890006051402083ed00f20024006855c808310c4013c0c51651003e00d802b1cdd000602380430002205c40580030036001c07a800f0286051406a81670379003e0218001102e202c07a801b19fe)) (q (ReplayFast.packedGroup 6 0xac24580a902060be413982ed13ad0056346802102ba000402b80390262037c015848b01c201843f587c90e7600dc1758102801b0034002c001003e0fac00e80050006009400c80070c9214f406c8487102e1b1c38e872510161fc407485bb0c62010467f805b002a008c14484250b0e09cc42640258002007c1f580250a7a205c4058cff02b90096000801f003a009401e849b0a7a207c3eb815d19b2009c12785bb016a013c06240278002126c01e801d0a7a207c3eb8cd9199a212401085970b0a007c01285b9004e1e0c6ba878e804f00842dc801d000a000c21080c5004e2b4405a871f0f4d007e0008005003e00d4324808f01b100d6000801f0a7a323c434800500e1007e01a85971a5600ac00f857d092200fe1218000805f052c65f401f8002007429e88170f8a1614695802b000a000c06f8a1f003e014437180771a3a00ba00fc001003a14f424d803d103e1f5c66c8ccd109234ac01a83ed000a000c0c4801f025e14ac4be401f8b76093c2c2803f000603041e6805500b20924009801f008a30ec2cc860719ee1cb40ff405580b628da01ac001003a165c0028003011614f46668849018a00d2028c001025e041a01ac021084216e40398480803b00d400083eb0e520072024c00102be00e471e40358002007406f80510fa621ba00ec0010042015c346801d0072037c0ae802b0f62207c29b401d8002001401a804900aa126c2cb8001003a091421080510c6600ac04e87d311be035202ac001000a0fac24d808507e901260008593006a192401c80050042071c2dc8057048a00042be805e806b000400281b7005600e406f80210d1a015c38440058062000400286cb093235ec356882880630fac1f78d2a800b000409880df000a00c4034401b845234ac21282db1a5202fc2d88402800b00040028a1f058e0a4413f8297003500c666d853c800b05740008005143e00c424c848b00560fbc01980c100020fbc015848b0932165c1af86af03de248c40b8cdf101620a41e5844b012900ce3618ce101a500160008031093204c401a841d0a7a06a4019805b102e337c1f5827301921f14414807b000900d601a800100620fbc319824f0862022c3128d6b0b2e10840404035800200c41f780a30b26012404480550842031401a8025015209cc0a2816b0ac500d600083ef093204c41af897a8063000424c813101be00c401a82990142349201ac0010072126409880df00c60fac03686490d9612342638829105a20ac6738861101e20e446f8119022a33fc14b8155006a0b1c1cc8383070a1c7464e85510b2619c430686130e0610942424035891a0a240108425006901b6048815c80c7000404980310072008402b80010042071c0368d2b005615f403140a18fa6323c71540939a560246000802100ae071c018803907e60222018c031000e0242018c00100620fac24c86cb1af620a44168cdf101e33fc5e540918002008402b868d00620fac01c815d0113000424c813101be122c01580610f9220b4081807b898e0a1c36386cd005d00c60008031053204c406f8d250fa60146000803901be008469581c700ae0182018c0010072126409880df00421084695868d00ae033c01580610f921f4c17e810311be04640a1828700de035414b82890062287c140404f807e02d4028804f077d01de248870f1cf900ee01d86270eb5012e01d80211a5616e402b802b0f62210440f88510f72012a03ac02b02b901962dd86311aad017e07087ac80430084003863a804318ec108806500420064000805f043a18c403b80750afa12440158cff07a20fcc2238445000606645fc40779012337c29b405f8b8208dc144806500020a6406f805f043e1924010872500ee15f424880f51012204c40787f90f66216c6eb82f7016101de0328649014234aa03ac587084a0e82032c07500ca000431d8019087e036a03ac091004201b424680010262316c24b8cd680cb01941448d2280cb000411a80650122003401085c101be046c691801901ca16540cf8089018e01d40498003087e01ec14f86b900ee2b4c56589bb01c60eb406540e395b6006455a87970f360cf42ed85d914aa027c16d40cb835627dc086896480f7006421f803d001a2c2406e80b3102e207c24987f10fae047419f834900f501d601085c1023600640728091052e037440b8cdf199a1fc4414884900ea0fc40c04075852e348c01085c1023600640728595033e031c656806501220034001843f0166038c03d82c3068601d413f80cb170901ee2c385c105fe0c0c10a87030bde108c20c807a81c700641c68339066a039a06ec5950012194c21f84930165024606e80e30032024407240e7994a1e6a072c2470199038e06e8748818f050c06340dd80021b1c06dc0910b3a003401085c1195a3aa422f80bb07da00640af8e39001630e4108823704e20d6c14489f281230084100815c8043008431d40738c5635cc31f4021803218fc010841d0b0e0e82010c0190042202466f807307de000424b8009026e0b9c6dd40738042000c003800100e6204c3d980190c7e1704210821f01b6132a039c01901e1008604880070afa006431f802b0fbe124467f83d107d6104c0398001003218fc21f800700fe2cc41448703092215f401e80db0f861ecc66f885f0cf2156c01040db892200ac04d80d48123) (ReplayFast.packedGroup 5 0x1ecc4188094803b001400884311bc9005e0038b9e8023001c00280010072037c01180110032057c21f8017195a179417a802d1a42124c14b8cc6802f000400280230022006421f80df003a005c3dd401182ba000406f80390056004401380ff004a202407a4027800200140038011092215f4015802300722b040dd85950ada172c49c83eb02c2110425080bc804b001c0028001002200ac01180df0072017407f804710aa01ac2a08e068023001c1488010804700140008015010e057200ec00102be00e46908020802b001c6114011800e001472d4007800a001c00a8ea88017384c0004007800a00340008015002200642ce8e390046002c04583ed019a02b404f800701be0a24664801d00f204bc001802680470004008815f004200e469087bb038e015c03e8000802b057401180150512004400c802b0afa124401280298b2a00fa012c001018a18fc04b4023800200f4000801102be00840118028803b000409880df07de332200bc001000a00646628ccd0eb603741f582970091005600380108027001400080bb01720a5c0464011800a004c00a8011049e3794567843308be3aa401286c700a6392c2ad819e8023000400280df0026005401e868d0042015c22f8ea90d8e1b5421f801100a615f4248870510ba19ea009c15d000a004c2ca89b9000a000400984910afa00ac00a801d00a6037c2ca82a7007a000c1f68421018a026431f8705002e19ec36380b309260fa440b881f0f8a1f5c058809b19b2009e0a181bc802f00140008021002a00f415385950026014c00e805b07da108400180c5013218ac31f8017092200ac06f85b90d1a215442e88450fc63a9c3e585fb0162026c0fb827302d6275a00bc005000200ac06f8cad0b720b0c142801704e602c405387c303f6374200ec68d00ea0072009c001000a003406f80150b2a32b415380210b7200f4346858502ba1b5401580b30926007402d83e9102e207c66687f110821f5c4248cd9004a106c05b80270bf608ac0fd81f707120e34055814504e6004c02a4027801a18ac31680d0804b001415386d50166127425085850be61054419401d8002037c010805700960fac01d4015800a007400a8ea9003f001400080df02620fbc026401d800a000465682a701be04c400a845f1d521934363802b09160fbc1408497050e02ba00ac001026200842dc8015006200f424b80090b2a205c40f8cdf1016155c3e287d71052336400f801d082610943c4802b01ae025200ec005006232b4010815d0002125c02d802b0916007401980c0803f000400488170f8a155c2ca805b004216e421080c502ba0076000813101be))) (q (q (ReplayFast.packedGroup 3 0x44002800f1bca007400580030b3a093c03280170a56040409785bb00860fb40268b34801f05740008005000e002c0018017025e003c01e804300560fb4764804d102e193c2c287170daa1a143e280671a39005e0088007005d003e0088007000a016c062822908420294041400b800a000400380110262005c007859d049e0fc40328525092e002c66f8829098a0254246801a801f057400080050262005c0118025003e003a012c0070022149c11480310c5a05044d0897d0b620b240f380c30812109416d40238022001c1cc816b1ce5005e0008011000e00c4062822901e201bc210801705b614a40a182fd092e) (ReplayFast.packedGroup 2 0x142ce40098002001c0058005001e00242ca803d00220fac66980211662333411785b900fe212463c4011802234aa004c0010016003c003800d007a125c2ca8009103e33343eb8849115e206474188cf06820cdc62a83ab05962c6a008c0150afa12440158029001e001c078400f8032002e0ae80070002)) (q (ReplayFast.packedGroup 1 0x3a2000c001000a003c21f40038006000600280091d5200140058015000204c406f83ef19fe32b4404880b19ce20ac01e849700261b1c6bd400b8012) (ReplayFast.packedGroup 0 0x1000e000c006800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529675 : (runProg 6 (evenMask 217) (s529675,get4 s529675 0) p529675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h6 h10 h25 h35 h39 h54 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u89 := (R Z5879 u25 25)
  have u118 := (R Z5886 u54 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3612,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,Z5258,Z1046,Z1046⟩,⟨(R Z1866 u99 99),(R Z5832 u39 39),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u70 Z295 70),(R Z4056 u76 76),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u89 (R Z1285 u81 81) 89),(R Z5483 u39 39),(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,Z2082,Z2990⟩,⟨⟨(R u10 Z482 10),Z4811,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1522,(R Z5634 u106 106),Z1522,Z1522⟩,(R u109 Z2357 109),Z3153⟩,⟨⟨Z775,(R Z5025 u76 76),Z775,Z775⟩,⟨Z1599,Z5749,Z1599,Z1599⟩,(R u113 Z2550 113),Z3293⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1117 118),Z5281,(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨(R u118 (R u70 Z1966 70) 118),Z5856,(R u118 (R u70 Z1966 70) 118),(R u118 (R u70 Z1966 70) 118)⟩,Z2835⟩,⟨⟨Z340,(R Z4340 u39 39),Z340,Z340⟩,⟨Z1377,Z5507,Z1377,Z1377⟩,Z2221,Z3025⟩,⟨⟨Z557,(R Z4861 u106 106),Z557,Z557⟩,⟨Z1541,Z5667,Z1541,Z1541⟩,Z2433,Z3218⟩,⟨⟨Z799,(R Z5047 u76 76),Z799,Z799⟩,⟨Z1642,(R Z5769 u106 106),Z1642,Z1642⟩,(R u113 Z2616 113),Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,Z5306,Z1168,Z1168⟩,⟨(R Z2029 u99 99),Z5884,(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u118 Z2881 118)⟩,⟨⟨(R u70 Z381 70),(R Z4560 u39 39),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1443 u76 76),Z5554,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2259,Z3049⟩,⟨⟨Z665,Z4897,Z665,Z665⟩,⟨Z1565,(R Z5709 u39 39),Z1565,Z1565⟩,Z2480,Z3256⟩,⟨⟨Z827,(R Z5140 u39 39),Z827,Z827⟩,⟨Z1723,(R Z5790 u39 39),Z1723,Z1723⟩,(R u118 (R u113 Z2714 113) 118),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3850,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u84 Z1213 84),Z5453,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2058,Z2946⟩,⟨⟨(R u65 Z443 65),(R Z4664 u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1497,Z5602,Z1497,Z1497⟩,(R u109 Z2313 109),Z3089⟩,⟨⟨Z743,(R Z4965 u76 76),Z743,Z743⟩,⟨Z1581,(R Z5730 u39 39),Z1581,Z1581⟩,(R u49 Z2503 49),Z3274⟩,⟨⟨(R u84 Z1013 84),Z5211,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5814,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,(R u118 Z2778 118),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1064,Z5263,Z1064,Z1064⟩,⟨Z1870,(R Z5836 u39 39),Z1870,Z1870⟩,Z2820⟩,⟨⟨(R u70 Z299 70),Z4148,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R u10 Z1307 10),(R Z5488 u106 106),(R u10 Z1307 10),(R u10 Z1307 10)⟩,Z2150,(R Z2996 u106 106)⟩,⟨⟨Z512,Z4838,Z512,Z512⟩,⟨Z1526,Z5651,Z1526,Z1526⟩,(R u109 Z2365 109),Z3188⟩,⟨⟨Z781,(R (R Z5030 u39 39) u76 76),Z781,Z781⟩,⟨Z1604,Z5756,Z1604,Z1604⟩,(R u118 (R u113 Z2555 113) 118),Z3303⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R u118 (R u70 Z1122 70) 118),(R Z5287 u39 39),(R u118 (R u70 Z1122 70) 118),(R u118 (R u70 Z1122 70) 118)⟩,⟨Z2006,Z5864,Z2006,Z2006⟩,Z2839⟩,⟨⟨Z344,Z4516,Z344,Z344⟩,⟨(R u89 Z1381 89),Z5519,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2234,Z3031⟩,⟨⟨(R Z562 u76 76),(R (R Z4876 u39 39) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1547,Z5676,Z1547,Z1547⟩,Z2454,Z3238⟩,⟨⟨Z803,(R Z5055 u76 76),Z803,Z803⟩,⟨Z1647,(R Z5773 u106 106),Z1647,Z1647⟩,(R u84 Z2664 84),Z3323⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3821,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1172,Z5311,Z1172,Z1172⟩,⟨Z2044,Z5889,Z2044,Z2044⟩,(R u49 Z2895 49)⟩,⟨⟨Z386,Z4588,Z386,Z386⟩,⟨Z1475,(R Z5562 u39 39),Z1475,Z1475⟩,Z2268,Z3053⟩,⟨⟨(R u70 Z705 70),(R Z4922 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1569,Z5714,Z1569,Z1569⟩,Z2484,Z3260⟩,⟨⟨(R u84 Z920 84),(R Z5149 u39 39),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1733 u33 33),(R Z5794 u39 39),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2725 113),Z3417⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3855,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1225 84),(R Z5457 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2064,Z2960⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z4745 u76 76),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,(R u109 Z2317 109),Z3095⟩,⟨⟨Z756,(R Z4991 u76 76),Z756,Z756⟩,⟨Z1586,(R Z5734 u106 106),Z1586,Z1586⟩,(R u113 Z2508 113),Z3279⟩,⟨⟨(R u84 Z1018 84),Z5217,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R Z5819 u39 39) u106 106),(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,(R u118 Z2782 118),Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3639,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1074 u81 81),Z5267,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1920,(R Z5843 u106 106),Z1920,Z1920⟩,Z2827⟩,⟨⟨Z321,Z4216,Z321,Z321⟩,⟨(R u89 Z1321 89),Z5499,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R u10 Z2156 10),Z3005⟩,⟨⟨Z531,Z4845,Z531,Z531⟩,⟨Z1530,Z5657,Z1530,Z1530⟩,(R u109 Z2410 109),Z3197⟩,⟨⟨Z786,(R (R Z5035 u39 39) u76 76),Z786,Z786⟩,⟨Z1610,Z5760,Z1610,Z1610⟩,Z2575,Z3310⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3732,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1145,(R Z5294 u106 106),Z1145,Z1145⟩,⟨Z2013,Z5871,Z2013,Z2013⟩,(R u118 Z2868 118)⟩,⟨⟨Z348,Z4532,Z348,Z348⟩,⟨Z1392,(R Z5535 u106 106),Z1392,Z1392⟩,(R Z2240 u99 99),Z3035⟩,⟨⟨(R u10 Z569 10),(R Z4880 u39 39),(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1554,(R Z5688 u106 106),Z1554,Z1554⟩,Z2467,Z3243⟩,⟨⟨Z812,Z5091,Z812,Z812⟩,⟨Z1655,Z5779,Z1655,Z1655⟩,(R u84 Z2673 84),Z3327⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3825,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1176,(R Z5391 u39 39),Z1176,Z1176⟩,Z2048,(R u113 Z2924 113)⟩,⟨⟨(R u70 Z392 70),Z4612,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1481,(R Z5571 u106 106),Z1481,Z1481⟩,Z2285,Z3079⟩,⟨⟨(R u70 Z717 70),(R (R Z4929 u39 39) u76 76),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1573,Z5722,Z1573,Z1573⟩,(R u49 Z2490 49),Z3264⟩,⟨⟨(R u84 Z968 84),(R Z5166 u39 39),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1737 u33 33),(R Z5801 u106 106),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u118 Z2769 118),Z3425⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3868,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u89 Z1262 89),Z5462,(R u89 Z1262 89),(R u89 Z1262 89)⟩,Z2073,Z2967⟩,⟨⟨(R u10 Z465 10),Z4769,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1512,Z5616,Z1512,Z1512⟩,(R u109 Z2321 109),Z3103⟩,⟨⟨Z762,(R Z5007 u76 76),Z762,Z762⟩,⟨Z1590,Z5738,Z1590,Z1590⟩,(R u113 Z2513 113),Z3283⟩,⟨⟨(R u84 Z1022 84),Z5221,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u35 Z1823 35),(R Z5823 u39 39),(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u118 Z2786 118),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1109 118),Z5272,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u118 Z1956 118),(R Z5848 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2831⟩,⟨⟨(R Z325 u39 39),Z4236,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1360,Z5503,Z1360,Z1360⟩,Z2199,Z3021⟩,⟨⟨Z536,Z4857,Z536,Z536⟩,⟨Z1536,Z5661,Z1536,Z1536⟩,(R u109 Z2420 109),(R u118 Z3204 118)⟩,⟨⟨Z794,(R (R Z5039 u76 76) u106 106),Z794,Z794⟩,⟨Z1635,(R Z5765 u39 39),Z1635,Z1635⟩,(R u113 Z2602 113),Z3314⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1163,Z5301,Z1163,Z1163⟩,⟨(R Z2025 u99 99),Z5878,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2875⟩,⟨⟨Z352,Z4548,Z352,Z352⟩,⟨(R u84 Z1429 84),Z5541,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2252,Z3045⟩,⟨⟨(R u109 Z654 109),(R Z4888 u106 106),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1560,Z5701,Z1560,Z1560⟩,Z2474,Z3248⟩,⟨⟨Z819,(R Z5108 u106 106),Z819,Z819⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5783,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2694 49),Z3384⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3845,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1180,Z5445,Z1180,Z1180⟩,(R Z2052 u39 39),(R u113 Z2933 113)⟩,⟨⟨Z399,(R Z4636 u39 39),Z399,Z399⟩,⟨(R u89 Z1486 89),Z5583,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R Z2293 u76 76),Z3084⟩,⟨⟨Z730,(R Z4935 u76 76),Z730,Z730⟩,⟨Z1577,(R Z5726 u39 39),Z1577,Z1577⟩,(R u49 Z2495 49),Z3270⟩,⟨⟨(R u84 Z1009 84),(R Z5175 u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1760 u106 106),Z5808,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u118 Z2774 118),Z3469⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3888,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u89 Z1273 89),Z5468,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z2078,Z2971⟩,⟨⟨(R u10 Z472 10),(R Z4805 u39 39),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1517,(R Z5626 u39 39),Z1517,Z1517⟩,(R u109 Z2325 109),(R u109 Z3141 109)⟩,⟨⟨Z771,(R (R Z5014 u76 76) u106 106),Z771,Z771⟩,⟨Z1595,Z5745,Z1595,Z1595⟩,(R u113 (R Z2521 u81 81) 113),Z3287⟩,⟨⟨Z1031,(R Z5239 u39 39),Z1031,Z1031⟩,⟨Z1859,(R Z5828 u39 39),Z1859,Z1859⟩,Z2809,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1048,Z5259,Z1048,Z1048⟩,⟨(R Z1867 u99 99),(R Z5833 u39 39),(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2816⟩,⟨⟨(R u70 Z296 70),(R Z4080 u76 76),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u89 (R Z1286 u81 81) 89),(R Z5484 u39 39),(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,(R u109 Z2121 109),(R Z2993 u106 106)⟩,⟨⟨(R u10 Z483 10),Z4812,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1523,(R Z5635 u106 106),Z1523,Z1523⟩,(R u109 Z2358 109),Z3158⟩,⟨⟨Z776,(R Z5026 u76 76),Z776,Z776⟩,⟨Z1600,Z5750,Z1600,Z1600⟩,(R u113 Z2551 113),Z3297⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 (R u70 Z1118 70) 118),Z5282,(R u118 (R u70 Z1118 70) 118),(R u118 (R u70 Z1118 70) 118)⟩,⟨(R u118 Z1967 118),Z5859,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z2836⟩,⟨⟨Z341,Z4352,Z341,Z341⟩,⟨(R u89 Z1378 89),Z5508,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2222,Z3026⟩,⟨⟨(R Z559 u76 76),Z4862,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1542,Z5668,Z1542,Z1542⟩,Z2435,Z3220⟩,⟨⟨Z800,(R Z5048 u76 76),Z800,Z800⟩,⟨Z1644,(R Z5770 u106 106),Z1644,Z1644⟩,(R Z2626 u99 99),Z3320⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1169,Z5307,Z1169,Z1169⟩,⟨Z2030,Z5885,Z2030,Z2030⟩,(R u118 Z2882 118)⟩,⟨⟨(R u70 Z382 70),(R Z4564 u106 106),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1447,Z5555,Z1447,Z1447⟩,Z2263,Z3050⟩,⟨⟨Z671,Z4899,Z671,Z671⟩,⟨Z1566,(R Z5710 u106 106),Z1566,Z1566⟩,Z2481,Z3257⟩,⟨⟨(R Z828 u76 76),Z5144,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1724,(R Z5791 u39 39),Z1724,Z1724⟩,(R u113 Z2718 113),Z3412⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3852,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1214 84),Z5454,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z2061,Z2957⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4720,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,(R u109 Z2314 109),Z3090⟩,⟨⟨Z751,(R Z4966 u76 76),Z751,Z751⟩,⟨Z1582,(R Z5731 u39 39),Z1582,Z1582⟩,(R u49 (R Z2505 u33 33) 49),Z3275⟩,⟨⟨(R u84 Z1015 84),Z5212,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5815,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,(R u118 Z2779 118),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1070 u81 81),Z5264,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u109 Z1899 109),(R Z5837 u39 39),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2821⟩,⟨⟨Z300,(R Z4164 u106 106),Z300,Z300⟩,⟨(R u89 Z1315 89),(R Z5491 u106 106),(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R u10 Z2151 10),(R Z2997 u106 106)⟩,⟨⟨Z518,Z4839,Z518,Z518⟩,⟨Z1527,Z5653,Z1527,Z1527⟩,(R Z2381 u106 106),(R u118 Z3189 118)⟩,⟨⟨Z782,(R (R Z5031 u39 39) u76 76),Z782,Z782⟩,⟨Z1605,Z5757,Z1605,Z1605⟩,(R u113 Z2556 113),Z3306⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3726,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1129,(R Z5288 u39 39),Z1129,Z1129⟩,⟨Z2007,Z5865,Z2007,Z2007⟩,Z2840⟩,⟨⟨Z345,Z4520,Z345,Z345⟩,⟨(R u89 Z1382 89),Z5520,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z2236 u99 99),Z3032⟩,⟨⟨(R Z563 u76 76),(R Z4877 u39 39),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1548,(R Z5681 u39 39),Z1548,Z1548⟩,Z2455,Z3239⟩,⟨⟨Z806,(R Z5056 u76 76),Z806,Z806⟩,⟨Z1648,Z5774,Z1648,Z1648⟩,(R u84 Z2669 84),Z3324⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3822,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1173,(R Z5374 u39 39),Z1173,Z1173⟩,⟨Z2045,Z5890,Z2045,Z2045⟩,(R u49 Z2904 49)⟩,⟨⟨Z388,(R Z4596 u106 106),Z388,Z388⟩,⟨(R u89 Z1478 89),(R Z5563 u39 39),(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2273,Z3055⟩,⟨⟨(R u70 Z711 70),(R Z4926 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1570,Z5715,Z1570,Z1570⟩,Z2485,Z3261⟩,⟨⟨(R u84 Z924 84),Z5151,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1734 u33 33),(R Z5797 u106 106),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2726 113),Z3418⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3856,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1226 84),Z5459,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2065,Z2962⟩,⟨⟨(R u10 Z460 10),(R Z4746 u76 76),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1505,Z5607,Z1505,Z1505⟩,(R u109 Z2318 109),Z3097⟩,⟨⟨Z758,(R (R Z5004 u39 39) u76 76),Z758,Z758⟩,⟨Z1587,(R Z5735 u106 106),Z1587,Z1587⟩,(R u113 Z2509 113),Z3280⟩,⟨⟨(R u84 Z1019 84),Z5218,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1818,(R (R Z5820 u39 39) u106 106),Z1818,Z1818⟩,(R u118 Z2783 118),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1075 u81 81),Z5268,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1924,(R Z5844 u106 106),Z1924,Z1924⟩,Z2828⟩,⟨⟨(R Z322 u39 39),Z4220,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u89 Z1323 89),Z5500,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z2189,Z3006⟩,⟨⟨Z533,(R Z4851 u39 39),Z533,Z533⟩,⟨Z1531,Z5658,Z1531,Z1531⟩,(R u109 Z2411 109),(R u118 Z3199 118)⟩,⟨⟨Z788,(R (R Z5036 u76 76) u106 106),Z788,Z788⟩,⟨Z1616,(R (R Z5761 u39 39) u106 106),Z1616,Z1616⟩,(R u49 Z2586 49),Z3311⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3738,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1149,(R Z5295 u106 106),Z1149,Z1149⟩,⟨Z2019,Z5874,Z2019,Z2019⟩,(R u118 Z2869 118)⟩,⟨⟨Z349,Z4536,Z349,Z349⟩,⟨(R u20 Z1399 20),Z5536,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R Z2241 u99 99),Z3037⟩,⟨⟨(R u10 Z578 10),(R Z4881 u39 39),(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1556,(R Z5689 u106 106),Z1556,Z1556⟩,Z2468,Z3244⟩,⟨⟨Z813,Z5101,Z813,Z813⟩,⟨Z1656,Z5780,Z1656,Z1656⟩,(R u84 Z2674 84),Z3328⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3830,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1177,Z5408,Z1177,Z1177⟩,Z2049,(R u113 Z2927 113)⟩,⟨⟨(R u70 Z393 70),(R (R Z4624 u39 39) u106 106),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1482,Z5574,Z1482,Z1482⟩,(R (R Z2290 u76 76) u106 106),Z3080⟩,⟨⟨(R Z720 u74 74),(R (R Z4930 u76 76) u106 106),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1574,Z5723,Z1574,Z1574⟩,(R u49 Z2491 49),Z3266⟩,⟨⟨(R u84 Z969 84),(R Z5167 u39 39),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1750,Z5803,Z1750,Z1750⟩,(R u118 Z2771 118),Z3427⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3880,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u89 Z1264 89),Z5463,(R u89 Z1264 89),(R u89 Z1264 89)⟩,Z2074,Z2968⟩,⟨⟨(R u10 Z466 10),(R Z4776 u39 39),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1514,(R Z5618 u106 106),Z1514,Z1514⟩,(R u109 Z2322 109),Z3104⟩,⟨⟨Z764,(R Z5010 u76 76),Z764,Z764⟩,⟨Z1592,Z5740,Z1592,Z1592⟩,(R u113 Z2515 113),Z3284⟩,⟨⟨Z1023,Z5225,Z1023,Z1023⟩,⟨Z1829,(R Z5824 u39 39),Z1829,Z1829⟩,Z2787,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1110 70),Z5273,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u118 (R u70 Z1960 70) 118),(R Z5849 u106 106),(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,Z2832⟩,⟨⟨(R Z326 u39 39),Z4252,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u89 Z1368 89),Z5504,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u35 Z2209 35),Z3022⟩,⟨⟨Z537,Z4858,Z537,Z537⟩,⟨Z1537,Z5662,Z1537,Z1537⟩,(R u109 Z2422 109),Z3207⟩,⟨⟨Z795,(R (R Z5041 u76 76) u106 106),Z795,Z795⟩,⟨Z1636,(R Z5766 u39 39),Z1636,Z1636⟩,(R u113 Z2603 113),Z3315⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3765,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1164,Z5302,Z1164,Z1164⟩,⟨(R Z2026 u99 99),Z5880,(R Z2026 u99 99),(R Z2026 u99 99)⟩,(R u118 Z2877 118)⟩,⟨⟨Z353,Z4552,Z353,Z353⟩,⟨(R u84 Z1431 84),(R Z5543 u39 39),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2254,Z3046⟩,⟨⟨(R u109 Z657 109),Z4894,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1561,Z5704,Z1561,Z1561⟩,Z2476,Z3250⟩,⟨⟨(R Z824 u76 76),Z5112,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u118 (R u113 Z2708 113) 118),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3847,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1181,(R Z5446 u39 39),Z1181,Z1181⟩,(R Z2054 u39 39),(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z404,(R Z4640 u39 39),Z404,Z404⟩,⟨Z1488,Z5585,Z1488,Z1488⟩,(R (R Z2294 u76 76) u106 106),Z3085⟩,⟨⟨Z732,(R (R Z4958 u39 39) u76 76),Z732,Z732⟩,⟨Z1578,(R Z5727 u39 39),Z1578,Z1578⟩,(R u49 Z2496 49),Z3271⟩,⟨⟨(R u84 Z1010 84),(R Z5177 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1761,Z5810,Z1761,Z1761⟩,(R u118 Z2775 118),Z3470⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3889,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u89 Z1274 89),Z5471,(R u89 Z1274 89),(R u89 Z1274 89)⟩,Z2079,Z2972⟩,⟨⟨(R u10 Z475 10),Z4808,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1518,(R Z5627 u39 39),Z1518,Z1518⟩,(R u109 Z2326 109),(R u109 Z3143 109)⟩,⟨⟨Z772,(R Z5015 u76 76),Z772,Z772⟩,⟨Z1596,Z5746,Z1596,Z1596⟩,Z2522,Z3288⟩,⟨⟨Z1037,Z5243,Z1037,Z1037⟩,⟨Z1861,(R Z5829 u39 39),Z1861,Z1861⟩,(R Z2810 u39 39),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1049,(R Z5260 u39 39),Z1049,Z1049⟩,⟨(R Z1868 u99 99),(R Z5834 u39 39),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2818⟩,⟨⟨(R u70 Z297 70),(R (R Z4092 u39 39) u76 76),(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u89 (R Z1287 u81 81) 89),(R Z5485 u39 39),(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,(R u109 Z2128 109),Z2994⟩,⟨⟨(R u10 Z484 10),Z4813,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1524,Z5643,Z1524,Z1524⟩,(R u109 Z2359 109),Z3171⟩,⟨⟨Z777,(R Z5028 u76 76),Z777,Z777⟩,⟨Z1602,Z5751,Z1602,Z1602⟩,(R u118 (R u113 Z2553 113) 118),Z3298⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u118 Z1120 118),(R (R Z5285 u39 39) u106 106),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u118 (R u70 Z1969 70) 118),Z5862,(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,Z2837⟩,⟨⟨Z342,Z4428,Z342,Z342⟩,⟨(R u89 Z1379 89),Z5516,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2225,Z3029⟩,⟨⟨(R Z560 u76 76),Z4867,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1544,Z5671,Z1544,Z1544⟩,Z2452,Z3229⟩,⟨⟨Z801,(R Z5050 u76 76),Z801,Z801⟩,⟨Z1645,(R Z5771 u106 106),Z1645,Z1645⟩,(R u84 Z2661 84),Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,Z5308,Z1170,Z1170⟩,⟨Z2041,Z5887,Z2041,Z2041⟩,Z2891⟩,⟨⟨(R u70 Z383 70),Z4568,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1449,Z5556,Z1449,Z1449⟩,Z2264,Z3051⟩,⟨⟨(R u10 Z683 10),Z4900,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1567,Z5712,Z1567,Z1567⟩,Z2482,Z3258⟩,⟨⟨(R Z829 u76 76),Z5146,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1726,(R Z5792 u39 39),Z1726,Z1726⟩,(R u113 Z2719 113),Z3413⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3853,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1215 84),Z5455,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2062,Z2958⟩,⟨⟨(R u65 Z447 65),(R Z4741 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,Z5604,Z1501,Z1501⟩,(R u109 Z2315 109),Z3092⟩,⟨⟨Z752,(R Z4976 u76 76),Z752,Z752⟩,⟨Z1584,(R Z5732 u106 106),Z1584,Z1584⟩,(R u113 Z2506 113),Z3276⟩,⟨⟨(R u84 Z1016 84),(R Z5214 u39 39),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R Z5817 u39 39) u106 106),(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,(R u118 Z2780 118),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1071 u81 81),Z5265,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u109 Z1911 109),(R Z5839 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2822⟩,⟨⟨Z302,Z4212,Z302,Z302⟩,⟨(R u89 Z1318 89),(R Z5492 u106 106),(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u10 Z2152 10),(R Z2998 u106 106)⟩,⟨⟨Z519,(R Z4841 u39 39),Z519,Z519⟩,⟨Z1528,Z5654,Z1528,Z1528⟩,(R u45 Z2385 45),(R u118 Z3193 118)⟩,⟨⟨Z783,(R (R Z5032 u39 39) u76 76),Z783,Z783⟩,⟨Z1606,Z5758,Z1606,Z1606⟩,(R u113 Z2557 113),Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3729,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1143,(R Z5290 u39 39),Z1143,Z1143⟩,⟨Z2011,Z5867,Z2011,Z2011⟩,Z2848⟩,⟨⟨Z346,(R Z4524 u39 39),Z346,Z346⟩,⟨(R u89 Z1383 89),(R Z5525 u106 106),(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2237 u99 99),Z3033⟩,⟨⟨Z564,(R Z4878 u39 39),Z564,Z564⟩,⟨Z1550,(R Z5682 u39 39),Z1550,Z1550⟩,Z2458,Z3241⟩,⟨⟨Z807,Z5062,Z807,Z807⟩,⟨Z1653,Z5777,Z1653,Z1653⟩,(R u84 Z2670 84),Z3325⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3823,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1174,(R Z5375 u106 106),Z1174,Z1174⟩,Z2046,(R u49 Z2907 49)⟩,⟨⟨Z389,Z4604,Z389,Z389⟩,⟨(R u89 Z1479 89),(R Z5567 u106 106),(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2274,Z3058⟩,⟨⟨(R u70 Z712 70),(R Z4927 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1571,Z5716,Z1571,Z1571⟩,Z2486,Z3262⟩,⟨⟨(R Z934 u81 81),Z5161,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),(R Z5798 u106 106),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u118 Z2764 118),Z3420⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3857,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z1227 84),Z5460,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2067,Z2963⟩,⟨⟨(R u10 Z462 10),(R Z4760 u39 39),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1506,(R Z5610 u106 106),Z1506,Z1506⟩,(R u109 Z2319 109),Z3100⟩,⟨⟨Z759,(R (R Z5005 u76 76) u106 106),Z759,Z759⟩,⟨Z1588,(R Z5736 u106 106),Z1588,Z1588⟩,(R u113 Z2511 113),Z3281⟩,⟨⟨(R u84 Z1020 84),Z5219,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u35 Z1819 35),(R (R Z5821 u39 39) u106 106),(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u118 Z2784 118),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5269 u39 39),Z1076,Z1076⟩,⟨Z1925,(R Z5846 u106 106),Z1925,Z1925⟩,Z2829⟩,⟨⟨(R Z323 u39 39),(R Z4224 u39 39),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1340 u74 74),Z5501,(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u35 Z2197 35),Z3009⟩,⟨⟨Z534,Z4854,Z534,Z534⟩,⟨Z1532,Z5659,Z1532,Z1532⟩,(R u109 Z2412 109),(R u118 Z3201 118)⟩,⟨⟨Z791,(R (R Z5037 u76 76) u106 106),Z791,Z791⟩,⟨Z1622,(R Z5763 u39 39),Z1622,Z1622⟩,(R u49 (R u35 Z2587 35) 49),Z3312⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,(R Z5296 u106 106),Z1158,Z1158⟩,⟨Z2023,Z5876,Z2023,Z2023⟩,(R u118 Z2870 118)⟩,⟨⟨Z350,Z4540,Z350,Z350⟩,⟨(R u84 Z1422 84),Z5539,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2242,Z3038⟩,⟨⟨(R u109 Z648 109),(R Z4882 u39 39),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1558,(R Z5690 u106 106),Z1558,Z1558⟩,Z2472,Z3245⟩,⟨⟨Z817,Z5102,Z817,Z817⟩,⟨Z1657,Z5781,Z1657,Z1657⟩,Z2675,Z3366⟩⟩,⟨⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z1178,Z5428,Z1178,Z1178⟩,Z2050,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u70 Z394 70),(R Z4628 u39 39),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u89 Z1484 89),Z5577,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R (R Z2291 u76 76) u106 106),Z3081⟩,⟨⟨Z724,(R Z4932 u76 76),Z724,Z724⟩,⟨Z1575,Z5724,Z1575,Z1575⟩,(R u49 Z2492 49),Z3267⟩,⟨⟨(R Z988 u81 81),(R Z5168 u39 39),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1751,Z5806,Z1751,Z1751⟩,(R u118 Z2772 118),Z3428⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3881,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u89 Z1265 89),(R Z5465 u39 39),(R u89 Z1265 89),(R u89 Z1265 89)⟩,Z2076,Z2969⟩,⟨⟨(R u10 Z470 10),Z4794,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨Z1515,Z5620,Z1515,Z1515⟩,(R u109 Z2323 109),(R u109 Z3134 109)⟩,⟨⟨Z767,(R Z5011 u76 76),Z767,Z767⟩,⟨Z1593,Z5743,Z1593,Z1593⟩,(R u113 Z2516 113),Z3285⟩,⟨⟨Z1025,(R Z5228 u106 106),Z1025,Z1025⟩,⟨Z1855,(R Z5826 u39 39),Z1855,Z1855⟩,Z2796,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u118 Z1111 118),Z5276,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R u70 Z1963 70),(R Z5851 u106 106),(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z2833⟩,⟨⟨Z335,Z4328,Z335,Z335⟩,⟨(R u89 Z1370 89),Z5505,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2218,Z3023⟩,⟨⟨Z538,Z4859,Z538,Z538⟩,⟨Z1538,(R Z5664 u39 39),Z1538,Z1538⟩,(R u109 Z2423 109),Z3211⟩,⟨⟨Z796,(R Z5044 u76 76),Z796,Z796⟩,⟨Z1638,(R Z5767 u39 39),Z1638,Z1638⟩,(R u113 Z2612 113),Z3316⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3767,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1165,Z5303,Z1165,Z1165⟩,⟨Z2027,Z5881,Z2027,Z2027⟩,(R u118 Z2878 118)⟩,⟨⟨Z362,Z4556,Z362,Z362⟩,⟨(R u84 Z1435 84),(R Z5544 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2255,Z3047⟩,⟨⟨(R u109 Z659 109),Z4895,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1562,Z5706,Z1562,Z1562⟩,Z2478,Z3254⟩,⟨⟨(R Z825 u76 76),(R Z5131 u106 106),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5787,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u118 (R u113 Z2712 113) 118),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3848,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u20 Z1200 20),Z5450,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R Z2055 u39 39),(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z406,(R Z4648 u39 39),Z406,Z406⟩,⟨(R u89 Z1490 89),Z5587,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u45 Z2300 45),Z3086⟩,⟨⟨Z736,(R (R Z4959 u76 76) u106 106),Z736,Z736⟩,⟨Z1579,(R Z5728 u39 39),Z1579,Z1579⟩,(R u49 Z2498 49),Z3272⟩,⟨⟨(R u84 Z1011 84),Z5183,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1762 u106 106),Z5811,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u118 Z2776 118),Z3471⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3890,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u89 (R Z1282 u81 81) 89),Z5472,(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,Z2080,Z2973⟩,⟨⟨(R u10 Z480 10),Z4809,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1520,(R Z5628 u39 39),Z1520,Z1520⟩,(R u109 Z2327 109),(R u109 Z3145 109)⟩,⟨⟨Z773,(R Z5016 u76 76),Z773,Z773⟩,⟨Z1597,Z5747,Z1597,Z1597⟩,(R u49 Z2530 49),Z3289⟩,⟨⟨Z1044,(R Z5251 u106 106),Z1044,Z1044⟩,⟨Z1862,(R Z5830 u39 39),Z1862,Z1862⟩,(R Z2811 u39 39),Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1051,(R Z5261 u106 106),Z1051,Z1051⟩,⟨(R Z1869 u99 99),(R Z5835 u39 39),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2819⟩,⟨⟨(R u70 Z298 70),(R (R Z4096 u76 76) u106 106),(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1288,(R Z5487 u39 39),Z1288,Z1288⟩,(R Z2133 u106 106),(R Z2995 u106 106)⟩,⟨⟨(R u10 Z485 10),Z4820,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1525,Z5649,Z1525,Z1525⟩,(R u109 Z2363 109),(R u118 Z3186 118)⟩,⟨⟨Z779,(R (R (R Z5029 u39 39) u76 76) u106 106),Z779,Z779⟩,⟨Z1603,Z5752,Z1603,Z1603⟩,(R u118 (R u113 Z2554 113) 118),Z3300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3694,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u118 (R u70 Z1121 70) 118),(R Z5286 u39 39),(R u118 (R u70 Z1121 70) 118),(R u118 (R u70 Z1121 70) 118)⟩,⟨(R u118 (R u70 Z1970 70) 118),Z5863,(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,Z2838⟩,⟨⟨Z343,Z4472,Z343,Z343⟩,⟨(R u89 Z1380 89),Z5518,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2231,Z3030⟩,⟨⟨(R Z561 u76 76),(R Z4868 u39 39),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1545,Z5675,Z1545,Z1545⟩,Z2453,Z3235⟩,⟨⟨Z802,(R Z5053 u76 76),Z802,Z802⟩,⟨Z1646,(R Z5772 u106 106),Z1646,Z1646⟩,(R u84 Z2663 84),Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3820,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5309,Z1171,Z1171⟩,⟨Z2042,Z5888,Z2042,Z2042⟩,Z2893⟩,⟨⟨Z384,Z4572,Z384,Z384⟩,⟨(R u89 Z1474 89),(R Z5560 u39 39),(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2266,Z3052⟩,⟨⟨(R u70 Z699 70),Z4902,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1568,Z5713,Z1568,Z1568⟩,Z2483,Z3259⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5147,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R Z5793 u39 39),Z1729,Z1729⟩,(R u113 Z2720 113),Z3415⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1219 84),(R Z5456 u39 39),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2063,Z2959⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R (R Z4743 u39 39) u76 76),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1503,Z5605,Z1503,Z1503⟩,(R u109 Z2316 109),Z3094⟩,⟨⟨Z755,(R (R Z4984 u76 76) u106 106),Z755,Z755⟩,⟨Z1585,(R Z5733 u106 106),Z1585,Z1585⟩,(R u113 Z2507 113),Z3278⟩,⟨⟨(R u84 Z1017 84),(R Z5215 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z5818 u39 39) u106 106),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u118 Z2781 118),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u81 81),Z5266,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u109 Z1912 109),(R Z5842 u106 106),(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2823⟩,⟨⟨Z308,Z4213,Z308,Z308⟩,⟨(R u89 Z1319 89),(R Z5493 u106 106),(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R u10 Z2154 10),Z2999⟩,⟨⟨Z522,Z4844,Z522,Z522⟩,⟨Z1529,(R Z5656 u106 106),Z1529,Z1529⟩,(R u109 Z2409 109),(R u118 Z3195 118)⟩,⟨⟨Z785,(R (R Z5034 u39 39) u76 76),Z785,Z785⟩,⟨Z1609,Z5759,Z1609,Z1609⟩,(R u113 Z2558 113),Z3308⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3730,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R Z5292 u106 106),Z1144,Z1144⟩,⟨Z2012,Z5870,Z2012,Z2012⟩,(R u118 Z2867 118)⟩,⟨⟨Z347,(R Z4528 u106 106),Z347,Z347⟩,⟨Z1386,Z5527,Z1386,Z1386⟩,(R Z2239 u99 99),Z3034⟩,⟨⟨(R u10 Z566 10),(R Z4879 u39 39),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1553,(R Z5683 u39 39),Z1553,Z1553⟩,Z2466,Z3242⟩,⟨⟨Z811,Z5063,Z811,Z811⟩,⟨Z1654,Z5778,Z1654,Z1654⟩,(R u84 Z2672 84),Z3326⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3824,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1175,Z5377,Z1175,Z1175⟩,Z2047,(R u113 Z2921 113)⟩,⟨⟨(R u70 Z390 70),Z4608,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u89 Z1480 89),(R Z5568 u106 106),(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2276,Z3064⟩,⟨⟨Z713,(R Z4928 u76 76),Z713,Z713⟩,⟨Z1572,(R Z5717 u39 39),Z1572,Z1572⟩,Z2487,Z3263⟩,⟨⟨(R u84 Z967 84),Z5162,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1736 u33 33),(R Z5799 u106 106),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u118 Z2768 118),Z3422⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3866,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1232,Z5461,Z1232,Z1232⟩,Z2071,Z2965⟩,⟨⟨(R u10 Z463 10),Z4762,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1509,Z5612,Z1509,Z1509⟩,(R u109 Z2320 109),Z3102⟩,⟨⟨Z761,(R Z5006 u76 76),Z761,Z761⟩,⟨Z1589,(R Z5737 u106 106),Z1589,Z1589⟩,(R u113 Z2512 113),Z3282⟩,⟨⟨(R u84 Z1021 84),Z5220,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u35 Z1820 35),(R (R Z5822 u39 39) u106 106),(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u118 Z2785 118),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1105 70),(R Z5270 u106 106),(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨(R u70 Z1954 70),(R Z5847 u106 106),(R u70 Z1954 70),(R u70 Z1954 70)⟩,Z2830⟩,⟨⟨(R Z324 u39 39),(R Z4228 u106 106),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,(R u35 Z2198 35),Z3020⟩,⟨⟨Z535,Z4855,Z535,Z535⟩,⟨Z1533,Z5660,Z1533,Z1533⟩,(R u109 Z2419 109),(R u118 Z3202 118)⟩,⟨⟨Z792,(R (R Z5038 u76 76) u106 106),Z792,Z792⟩,⟨Z1631,(R Z5764 u39 39),Z1631,Z1631⟩,(R u49 (R u35 Z2589 35) 49),Z3313⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1159,(R Z5297 u106 106),Z1159,Z1159⟩,⟨(R Z2024 u99 99),Z5877,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2874⟩,⟨⟨Z351,Z4544,Z351,Z351⟩,⟨(R u84 Z1425 84),Z5540,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2246,Z3042⟩,⟨⟨(R u109 Z653 109),(R Z4886 u106 106),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1559,Z5698,Z1559,Z1559⟩,Z2473,Z3246⟩,⟨⟨Z818,(R Z5107 u39 39),Z818,Z818⟩,⟨Z1658,Z5782,Z1658,Z1658⟩,Z2681,Z3382⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3843,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1179,Z5443,Z1179,Z1179⟩,(R Z2051 u39 39),(R u113 Z2930 113)⟩,⟨⟨(R u70 Z395 70),(R Z4632 u39 39),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u89 Z1485 89),Z5580,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R (R Z2292 u76 76) u106 106),Z3082⟩,⟨⟨Z729,(R Z4934 u76 76),Z729,Z729⟩,⟨Z1576,(R (R Z5725 u39 39) u106 106),Z1576,Z1576⟩,(R u49 Z2494 49),Z3269⟩,⟨⟨(R u84 Z1008 84),(R Z5174 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1759 u106 106),Z5807,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u118 Z2773 118),Z3430⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3887,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u89 Z1267 89),(R Z5466 u106 106),(R u89 Z1267 89),(R u89 Z1267 89)⟩,Z2077,Z2970⟩,⟨⟨(R u10 Z471 10),Z4801,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1516,Z5622,Z1516,Z1516⟩,(R u109 Z2324 109),(R u109 Z3137 109)⟩,⟨⟨Z768,(R (R Z5013 u39 39) u76 76),Z768,Z768⟩,⟨Z1594,Z5744,Z1594,Z1594⟩,(R u113 Z2518 113),Z3286⟩,⟨⟨Z1026,Z5232,Z1026,Z1026⟩,⟨Z1858,(R Z5827 u39 39),Z1858,Z1858⟩,(R Z2808 u39 39),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 (R u70 Z1112 70) 118),Z5280,(R u118 (R u70 Z1112 70) 118),(R u118 (R u70 Z1112 70) 118)⟩,⟨(R u118 Z1964 118),Z5853,(R u118 Z1964 118),(R u118 Z1964 118)⟩,Z2834⟩,⟨⟨Z336,Z4332,Z336,Z336⟩,⟨(R u89 Z1371 89),Z5506,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2219,Z3024⟩,⟨⟨Z554,(R Z4860 u39 39),Z554,Z554⟩,⟨Z1539,(R Z5665 u106 106),Z1539,Z1539⟩,(R u109 Z2424 109),Z3216⟩,⟨⟨Z798,(R Z5046 u76 76),Z798,Z798⟩,⟨Z1640,(R Z5768 u106 106),Z1640,Z1640⟩,(R u113 Z2614 113),Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5305,Z1167,Z1167⟩,⟨(R Z2028 u99 99),Z5882,(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R u118 Z2880 118)⟩,⟨⟨(R u70 Z380 70),(R Z4557 u39 39),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u84 Z1438 84),Z5546,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2258,Z3048⟩,⟨⟨(R u109 Z660 109),Z4896,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1563,Z5708,Z1563,Z1563⟩,Z2479,Z3255⟩,⟨⟨(R Z826 u76 76),Z5138,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,(R u118 (R u113 Z2713 113) 118),Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3849,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u84 Z1209 84),Z5452,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2057,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4660 u106 106),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u89 Z1491 89),(R Z5601 u106 106),(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u45 Z2312 45),Z3088⟩,⟨⟨Z741,(R Z4964 u76 76),Z741,Z741⟩,⟨Z1580,(R Z5729 u39 39),Z1580,Z1580⟩,(R u49 Z2499 49),Z3273⟩,⟨⟨(R u84 Z1012 84),Z5191,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1763 u106 106),Z5813,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u118 Z2777 118),Z3473⟩⟩,⟨⟨⟨(R u70 Z294 70),Z3891,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u89 (R Z1283 u81 81) 89),(R Z5482 u39 39),(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,Z2081,Z2985⟩,⟨⟨(R u10 Z481 10),Z4810,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1521,(R Z5632 u106 106),Z1521,Z1521⟩,(R u109 Z2328 109),(R u109 Z3147 109)⟩,⟨⟨Z774,(R Z5024 u76 76),Z774,Z774⟩,⟨Z1598,Z5748,Z1598,Z1598⟩,(R u118 (R u113 Z2549 113) 118),Z3290⟩,⟨⟨Z1045,Z5254,Z1045,Z1045⟩,⟨(R Z1865 u99 99),(R Z5831 u39 39),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R Z2812 u39 39),Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529675 ok529675)
