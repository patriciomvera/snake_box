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
private def s529675 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9445872513900345000124) (lf 90119) (lf 90119)) (node (lf 466993) (lf 900827140743299136) (lf 466993) (lf 466993)) (node (lf 106115691323553) (lf 927837191353516062) (lf 106115691323553) (lf 106115691323553)) (node (lf 942181) (lf 8265105225299742343240) (lf 942181) (lf 942181))) (node (node (lf 25840603766799) (lf 141304224555201) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 9371648630159615164432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893197963) (lf 7527136367765052981292) (lf 13893197963) (lf 13893197963)) (node (lf 16175161549) (lf 9371954913417183887446) (lf 16175161549) (lf 16175161549))) (node (node (lf 1243039678521868306) (lf 3178813) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 12416639157) (lf 9298167898639304491024) (lf 12416639157) (lf 12416639157)) (node (lf 1089988771729391762) (lf 7896071253637961613364) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16175145169)) (node (node (lf 122606352326807) (lf 3539313) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697964) (lf 6641602571436743295004) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2056395) (lf 1008908577555513402) (lf 2056395) (lf 2056395)) (lf 140204310421687))) (node (node (node (lf 13221568645) (lf 140204578889919) (lf 13221568645) (lf 13221568645)) (node (lf 1908873) (lf 1008916280780783688) (lf 1908873) (lf 1908873)) (node (lf 1663171) (lf 864777995511398430) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1117004865827668044) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3260675) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460909) (lf 8264925050528321617936) (lf 12953460909) (lf 12953460909)) (node (lf 131406606491791) (lf 1117005968829251628) (lf 131406606491791) (lf 131406606491791)) (node (lf 1135039063197843628) (lf 1556542) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 118209782145171) (lf 3522881) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399583387) (lf 1008893184392282136) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116164759) (lf 9371909858729212428340) (lf 135804116164759) (lf 135804116164759)) (lf 2007157)) (node (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216705591) (lf 7379508363183486566428) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523620447) (lf 9150503900445091135552) (lf 8523620447) (lf 8523620447)) (lf 113643749955258445145505848))) (node (node (node (lf 4899151881) (lf 70927023841345) (lf 4899151881) (lf 4899151881)) (node (lf 1053944579064430763) (lf 136353267253283) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8412634141899923931268) (lf 963883580558852126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 136353267253332) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435957263) (lf 3293455) (lf 5435957263) (lf 5435957263)) (node (lf 133053390684306) (lf 864770298930003984) (lf 133053390684306) (lf 133053390684306)) (node (lf 62127843385361) (lf 8265006131814288850990) (lf 62127843385361) (lf 62127843385361)) (lf 132507192058031)) (node (node (lf 10671595675) (lf 3244369) (lf 10671595675) (lf 10671595675)) (node (lf 35738221977629) (lf 963882476215304216) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526963769369) (lf 963883582169464886) (lf 66526963769369) (lf 66526963769369)) (lf 139104933028083)) (node (node (lf 87046201075363972919787536) (lf 113262785069072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691372719) (lf 864776895999770652) (lf 106115691372719) (lf 106115691372719)) (node (lf 70925010280529) (lf 8265105220901695832128) (lf 70925010280529) (lf 70925010280529)) (lf 9445854497302812360920))) (node (node (node (lf 13624500363) (lf 70926084087873) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585039) (lf 702640708586242064) (lf 61027123585039) (lf 61027123585039)) (node (lf 119311039013061) (lf 9150666011339979096094) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241481) (lf 1144050658619408504) (lf 15638241481) (lf 15638241481))) (node (node (lf 936845490254913672) (lf 3522841) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 105015777091735) (lf 113259362025488) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556937) (lf 1116988373153251374) (lf 123709085556937) (lf 123709085556937)) (lf 9372022478413690945710)) (node (node (lf 120957017759898) (lf 3539297) (lf 120957017759898) (lf 120957017759898)) (node (lf 103916399665325) (lf 1080981565829988376) (lf 103916399665325) (lf 103916399665325)) (node (lf 136354476007624) (lf 7896071256936496496698) (lf 136354476007624) (lf 136354476007624)) (lf 113039213253971786519593046)) (node (node (lf 1008911880453079184) (lf 113260301148190) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371806279240076607646) (lf 1144027565519781916) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123709890961569) (lf 918844280784126024) (lf 123709890961569) (lf 123709890961569)) (lf 9372081034555501134010)))) (node (node (node (node (lf 1161947396767301638) (lf 70927023726655) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 1515687) (lf 107215269298240) (lf 1515687) (lf 1515687)) (node (lf 106115557105825) (lf 9371729702649489375262) (lf 106115557105825) (lf 106115557105825)) (node (lf 843811) (lf 9371954905720602493000) (lf 843811) (lf 843811))) (node (node (lf 9961448974183116652550) (lf 141303419248833) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 7895918111459421437968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432139) (lf 8265006130714777223212) (lf 14027432139) (lf 14027432139)) (node (lf 16980517093) (lf 9150666047623862812768) (lf 16980517093) (lf 16980517093))) (node (node (lf 1237015) (lf 3309885) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9372062961325334003728) (lf 16711622837) (lf 16711622837)) (node (lf 7852433477) (lf 927851486481285172) (lf 7852433477) (lf 7852433477)) (lf 9445818464106941382832)) (node (node (lf 105014032031887) (lf 3277173) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 9150359765465805717532) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 9372026955618059157562) (lf 1810525) (lf 1810525)) (lf 135805189939383))) (node (node (node (lf 73735) (lf 140204310257855) (lf 73735) (lf 73735)) (node (lf 25841543503883) (lf 113263388491811) (lf 25841543503883) (lf 25841543503883)) (node (lf 55530505183301) (lf 9150449838557864919070) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 9150548943038434689100) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3326211) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174817457) (lf 9371729694952907980816) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297806) (lf 8855446056262632734764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574827) (lf 1949806) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782145159) (lf 3227973) (lf 118209782145159) (lf 118209782145159)) (node (lf 16845889723) (lf 864785690750451736) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571222) (lf 864791189650931766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727597867093)) (node (node (lf 53330676293663) (lf 3539325) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638307647519) (lf 7896017197248293535772) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101321431) (lf 963883582840553536) (lf 15101321431) (lf 15101321431)) (lf 136905775554777))) (node (node (node (lf 13490004101) (lf 70927023743073) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 139651802751102) (lf 1417261) (lf 1417261)) (node (lf 179227241136200) (lf 963857187447930910) (lf 179227241136200) (lf 179227241136200)) (node (lf 16577798375) (lf 1080981572138434646) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417992841) (lf 3195157) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852171301) (lf 9150449830861283524624) (lf 7852171301) (lf 7852171301)) (node (lf 12396716465226405969936) (lf 9371810776238875213870) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 140203773485263)) (node (node (lf 10671579283) (lf 3178841) (lf 10671579283) (lf 10671579283)) (node (lf 68723570810925) (lf 1144026463994478616) (lf 68723570810925) (lf 68723570810925)) (node (lf 103972048137830297584173080) (lf 1080963973643927606) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 139104933028021)) (node (node (lf 123705863954589) (lf 13826023448) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911309471) (lf 9298023790048298139676) (lf 105015911309471) (lf 105015911309471)) (node (lf 106390194929471084095537232) (lf 9371909865326282195008) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 9445854497302006923448))) (node (node (node (lf 5167751179) (lf 116061638510494949099438144) (lf 5167751179) (lf 5167751179)) (node (lf 105015240155279) (lf 1008885487810838544) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502109321) (lf 6862972516317008347180) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063176) (lf 1117010363385823316) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1237139) (lf 3244321) (lf 1237139) (lf 1237139)) (node (lf 16577454263) (lf 1117005966950203408) (lf 16577454263) (lf 16577454263)) (node (lf 132506252353737) (lf 9150593962542034059310) (lf 132506252353737) (lf 132506252353737)) (lf 13577380161132323209264)) (node (node (lf 1302559) (lf 3260771) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 1144037459110920216) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827037) (lf 9298023806540972556346) (lf 1827037) (lf 1827037)) (lf 113039213253971785714155574)) (node (node (lf 10773348927599370608674) (lf 1144001175226703902) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356228129) (lf 8265105201110486532124) (lf 35738356228129) (lf 35738356228129)) (node (lf 141302345441489) (lf 9298077857433082495048) (lf 141302345441489) (lf 141302345441489)) (lf 17249050875)))) (node (node (node (node (lf 1597573) (lf 141304358985967) (lf 1597573) (lf 1597573)) (node (lf 1515685) (lf 1116999922857476160) (lf 1515685) (lf 1515685)) (node (lf 141300197630113) (lf 927841589400092702) (lf 141300197630113) (lf 141300197630113)) (node (lf 13060808272824844976162) (lf 963883583645859916) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 96216999387275) (lf 9482770506746634698944) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477613) (lf 7084324422609508073488) (lf 4362477613) (lf 4362477613)) (node (lf 14832738501) (lf 9371810775139363586092) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 9372081019704308629600) (lf 16980517037) (lf 16980517037))) (node (node (lf 47832447000599) (lf 3244351) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638710399019) (lf 113260166873112) (lf 34638710399019) (lf 34638710399019)) (node (lf 65426915254295) (lf 9150503893848021368884) (lf 65426915254295) (lf 65426915254295)) (lf 16846332147)) (node (node (lf 8191075032088930599054) (lf 3211639) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956091) (lf 7084333436405832597532) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037)) (lf 9150697582724241866934))) (node (node (node (lf 319495) (lf 9445881521099733975230) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1117004870861127756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1459212463857270853) (lf 927851485004890142) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16443580645) (lf 9371954907919625748556) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600770206283894702214) (lf 3244301) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282405011) (lf 8264961079325340647440) (lf 12282405011) (lf 12282405011)) (node (lf 53331750395977) (lf 9372062976718496792620) (lf 53331750395977) (lf 53331750395977)) (lf 110621361578709332567834670)) (node (node (lf 963870385950048390) (lf 3211591) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16845856939) (lf 1116991671687872536) (lf 16845856939) (lf 16845856939)) (node (lf 1777753) (lf 9298023804341949300790) (lf 1777753) (lf 1777753)) (lf 68727329300565)) (node (node (lf 35736342700049) (lf 3211649) (lf 35736342700049) (lf 35736342700049)) (node (lf 96114251527134608856891438) (lf 9297969746852769595420) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 14967038159) (lf 1135020368680943680) (lf 14967038159) (lf 14967038159)) (lf 136905775325369))) (node (node (node (lf 122891) (lf 70926889590881) (lf 122891) (lf 122891)) (node (lf 12684992683) (lf 139646433132579) (lf 12684992683) (lf 12684992683)) (node (lf 179227241136134) (lf 1144001175227105310) (lf 179227241136134) (lf 179227241136134)) (node (lf 1108016365787996326) (lf 1080987069696573536) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 114910844559503) (lf 3326229) (lf 114910844559503) (lf 114910844559503)) (node (lf 16443220149) (lf 927851484065366032) (lf 16443220149) (lf 16443220149)) (node (lf 123709085573325) (lf 9371864819434403758126) (lf 123709085573325) (lf 123709085573325)) (lf 140203773452463)) (node (node (lf 1286173) (lf 3293529) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919687708) (lf 136353267253272) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 123709622509769) (lf 9150548930943806783542) (lf 123709622509769) (lf 123709622509769)) (lf 1117027414004498612)) (node (node (lf 106113677893777) (lf 878307490923020316) (lf 106113677893777) (lf 106113677893777)) (node (lf 105015642808479) (lf 8855355975473992138780) (lf 105015642808479) (lf 105015642808479)) (node (lf 106390194929469984315408416) (lf 9371954901322555981888) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 16980599027))) (node (node (node (lf 5167751197) (lf 141304358969569) (lf 5167751197) (lf 5167751197)) (node (lf 96218744414351) (lf 7084252365015470014480) (lf 96218744414351) (lf 96218744414351)) (node (lf 972891882211803272) (lf 7084360466799689891884) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2056427) (lf 1135030259721961556) (lf 2056427) (lf 2056427))) (node (node (lf 1946361875) (lf 3309861) (lf 1946361875) (lf 1946361875)) (node (lf 105015642742935) (lf 1116971880478834704) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 9298239972726016966702) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16175194345)) (node (node (lf 34636696838159) (lf 3211631) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557073053) (lf 1144052852273938456) (lf 106115557073053) (lf 106115557073053)) (node (lf 1810587) (lf 8855337977568157040698) (lf 1810587) (lf 1810587)) (lf 136905775538359)) (node (node (lf 1026919682631049348) (lf 878307492130979886) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 96716463925156082222497824) (lf 9150666010240467468316) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9445746397716005191888) (lf 1080977173689270344) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 17249050869)))) (node (node (node (node (lf 1204363) (lf 141304358953151) (lf 1204363) (lf 1204363)) (node (lf 1450121) (lf 113263120023587) (lf 1450121) (lf 1450121)) (node (lf 9445602264933595480224) (lf 8264979101420431556638) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876163) (lf 1135020369486250060) (lf 1876163) (lf 1876163))) (node (node (lf 113809185431687) (lf 3195139) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702701) (lf 7084333429808762830864) (lf 11879702701) (lf 11879702701)) (node (lf 131406606508239) (lf 9371846803936382615596) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980222125) (lf 1228822) (lf 16980222125) (lf 16980222125))) (node (node (lf 84023517546408279848181778) (lf 3350935) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 138001528627387) (lf 918821190502694936) (lf 138001528627387) (lf 138001528627387)) (node (lf 119311441748119) (lf 1144013269855010868) (lf 119311441748119) (lf 119311441748119)) (lf 16577880275)) (node (node (lf 8191210140077751713934) (lf 3309943) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356146207) (lf 9297942725255005323292) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832738461) (lf 9371846814931498893376) (lf 14832738461) (lf 14832738461)) (lf 70926621139061))) (node (node (node (lf 11208351879) (lf 2105473) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 117661569302563) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125907840344261) (lf 9371846796239801221150) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876133) (lf 9372062994310682837068) (lf 1876133) (lf 1876133))) (node (node (lf 7600842271574514024582) (lf 3162383) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16308986039) (lf 8264979093723850162192) (lf 16308986039) (lf 16308986039)) (node (lf 53331750395921) (lf 7379562416274619760686) (lf 53331750395921) (lf 53331750395921)) (lf 13503584176538450182190)) (node (node (lf 5972893719) (lf 3342663) (lf 5972893719) (lf 5972893719)) (node (lf 35738222026781) (lf 1080969471201902616) (lf 35738222026781) (lf 35738222026781)) (node (lf 48934106505241) (lf 9371846809433940754486) (lf 48934106505241) (lf 48934106505241)) (lf 112434676557187077582258228)) (node (node (lf 87045020344130017658339344) (lf 3342721) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96114251522628260181950494) (lf 8855274910680699322396) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14966972575) (lf 1080969471202066496) (lf 14966972575) (lf 14966972575)) (lf 136905641238745))) (node (node (node (lf 10403045515) (lf 70926889394241) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1117010363385823267) (lf 1433647) (lf 1433647)) (node (lf 5973352521) (lf 9371909846634584522782) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 1117024662808625264) (lf 16175145191) (lf 16175145191))) (node (node (lf 936836693155233928) (lf 3277079) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65425170161687) (lf 918813494458548240) (lf 65425170161687) (lf 65425170161687)) (node (lf 132505178595529) (lf 1117005968963469358) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762366017710)) (node (node (lf 499741) (lf 3440993) (lf 499741) (lf 499741)) (node (lf 106115557187765) (lf 131948912214040) (lf 106115557187765) (lf 106115557187765)) (node (lf 123159866687688) (lf 9372062982216054931510) (lf 123159866687688) (lf 123159866687688)) (lf 69827109511255)) (node (node (lf 864779649745649808) (lf 837756396002107422) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9371810785588751548590) (lf 963883580424634396) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345490641) (lf 9298276011418640646208) (lf 141302345490641) (lf 141302345490641)) (lf 17114816747))) (node (node (node (lf 1207006484530167818) (lf 141304224751857) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 131403384971407) (lf 7895909104260166680592) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443753096) (lf 8264979109117012951084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 1144046255204073556) (lf 16040943819) (lf 16040943819))) (node (node (lf 3557007385) (lf 3244331) (lf 3557007385) (lf 3557007385)) (node (lf 4362543159) (lf 9150548910053085855760) (lf 4362543159) (lf 4362543159)) (node (lf 8855446076609772716176) (lf 9372080992216517935150) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363561)) (node (node (lf 88521357615255) (lf 3309935) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 7379409283991684235292) (lf 139100905971885) (lf 139100905971885)) (node (lf 1826971) (lf 963883582437900346) (lf 1826971) (lf 1826971)) (lf 136905775440087)) (node (node (lf 12282290311) (lf 1080971124630487086) (lf 12282290311) (lf 12282290311)) (node (lf 106115691421881) (lf 6862963501421172195358) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746397715736690848) (lf 1008916274136907848) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249050813))))) (node (node (node (node (node (lf 155655) (lf 2089087) (lf 155655) (lf 155655)) (node (lf 860209) (lf 918841539252813888) (lf 860209) (lf 860209)) (node (lf 141300197744801) (lf 8264925058224903012382) (lf 141300197744801) (lf 141300197744801)) (node (lf 827427) (lf 9371909869724328706120) (lf 827427) (lf 827427))) (node (node (lf 25840603750411) (lf 141303956250849) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651750) (lf 6420178585559972954128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8634004080183119200394) (lf 927847087897837612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980467917) (lf 9298239994716249522262) (lf 16980467917) (lf 16980467917))) (node (node (lf 1243039680132481042) (lf 3195197) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 12953526455) (lf 9371954874934276915216) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610181) (lf 9150449850652492824628) (lf 64327403610181) (lf 64327403610181)) (lf 17248952529)) (node (node (lf 105014166282383) (lf 3178869) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 6715389547731715719196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1663131) (lf 1080966172667183162) (lf 1663131) (lf 1663131)) (lf 140204310323415))) (node (node (node (lf 13221798021) (lf 140204578824383) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009300832780424) (lf 1117002671837872200) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1728707) (lf 7896071241543333707806) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1135019264605585484) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 8855220860888101011472) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065200842) (lf 1116987273641623596) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1135035764260307116) (lf 1605700) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 100615985488007) (lf 3547567) (lf 100615985488007) (lf 100615985488007)) (node (lf 138001394393259) (lf 1080950779503951896) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804653068439) (lf 9371954894725486215220) (lf 135804653068439) (lf 135804653068439)) (lf 66528306159701)) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576082975) (lf 7527082315773431414812) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338079) (lf 9298077853035035983936) (lf 6510338079) (lf 6510338079)) (lf 113643749955257345633878072))) (node (node (node (lf 9731907719) (lf 70927023808625) (lf 9731907719) (lf 9731907719)) (node (lf 1053937981860438154) (lf 136353267867768) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026930679425286276) (lf 1008919576832639006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909415) (lf 138552290541652) (lf 909415) (lf 909415))) (node (node (lf 44532435656719) (lf 3326223) (lf 44532435656719) (lf 44532435656719)) (node (lf 133053390700690) (lf 7896071233846752313360) (lf 133053390700690) (lf 133053390700690)) (node (lf 62128917192721) (lf 8855301942174068244526) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735759)) (node (node (lf 10537361555) (lf 3293521) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 1008918473160097816) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526426767385) (lf 1008919578443251766) (lf 66526426767385) (lf 66526426767385)) (lf 136905641320629)) (node (node (lf 87046201075363972785569808) (lf 1008913528579162128) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691372703) (lf 7896071240443822080028) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 8855401031261475225664) (lf 53332287299617) (lf 53332287299617)) (lf 9445854497302812360888))) (node (node (node (lf 1946296331) (lf 116061638510497148659695680) (lf 1946296331) (lf 1946296331)) (node (lf 105015240155307) (lf 783705503086870544) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107132035269) (lf 9298239963929923944478) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712081641) (lf 1144052857642664060) (lf 16712081641) (lf 16712081641))) (node (node (lf 1204243) (lf 3359007) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 963883579619328016) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178579145) (lf 1144009971320127534) (lf 132505178579145) (lf 132505178579145)) (lf 1974385)) (node (node (lf 990895282853224602) (lf 3162467) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103916399665309) (lf 1117010363385823256) (lf 103916399665309) (lf 103916399665309)) (node (lf 778333) (lf 8265006138411358617658) (lf 778333) (lf 778333)) (lf 113039213253971786519593014)) (node (node (lf 1008911880453062800) (lf 113262785183774) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1581121) (lf 1080949679992766492) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 8265060189303468556360) (lf 141302345474257) (lf 141302345474257)) (lf 2072701)))) (node (node (node (node (lf 1106053) (lf 69826975227967) (lf 1106053) (lf 1106053)) (node (lf 1368201) (lf 963877535526600768) (lf 1368201) (lf 1368201)) (node (lf 141300197728433) (lf 7084360459103108497438) (lf 141300197728433) (lf 141300197728433)) (node (lf 942187) (lf 9150666034429723279432) (lf 942187) (lf 942187))) (node (node (lf 9961448981879765196810) (lf 9482770506747171700960) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8781505959233624260750) (lf 9297870661063897497616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980293) (lf 8855301941074556616748) (lf 13758980293) (lf 13758980293)) (node (lf 16175112397) (lf 9298240000213807661152) (lf 16175112397) (lf 16175112397))) (node (node (lf 30238247673875) (lf 3326269) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711688377) (lf 783712100156669976) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 900818887158333492) (lf 1761367) (lf 1761367)) (lf 1990771)) (node (node (lf 105014031999119) (lf 3309941) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244535) (lf 9297933718055750565916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 9372062984415078187066) (lf 6510321749) (lf 6510321749)) (lf 9372063017957968363734))) (node (node (node (lf 1543626759) (lf 140203773386943) (lf 1543626759) (lf 1543626759)) (node (lf 32438613270539) (lf 112163272949836) (lf 32438613270539) (lf 32438613270539)) (node (lf 55531042054213) (lf 9298023791147809767454) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 9371909871923351961676) (lf 7852564549) (lf 7852564549))) (node (node (lf 113811198697607) (lf 3350935) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686353) (lf 927840488948924432) (lf 16174686353) (lf 16174686353)) (node (lf 1071978771065200782) (lf 9371954890327439704108) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 69826572574823) (lf 1998964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 819742003734659206) (lf 3260741) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 113261374980120) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004270019068054) (lf 7896071254737473241142) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 68727597867061)) (node (node (lf 18143888220177) (lf 3359103) (lf 18143888220177) (lf 18143888220177)) (node (lf 69823216672815) (lf 8264952078723155656732) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 1008919579114340416) (lf 15101321423) (lf 15101321423)) (lf 136905775554745))) (node (node (node (lf 13490069641) (lf 70927023743041) (lf 13490069641) (lf 13490069641)) (node (lf 4094009387) (lf 123158389325908) (lf 4094009387) (lf 4094009387)) (node (lf 179226167279622) (lf 1008893184392724510) (lf 179226167279622) (lf 179226167279622)) (node (lf 16577847527) (lf 1117010369157464150) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059465) (lf 3227925) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685090997) (lf 9298023783451228373008) (lf 12685090997) (lf 12685090997)) (node (lf 12396716473473078755344) (lf 8265042160611307880494) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140203773485231)) (node (node (lf 10671579275) (lf 3211609) (lf 10671579275) (lf 10671579275)) (node (lf 68723570810909) (lf 13825114136) (lf 68723570810909) (lf 68723570810909)) (node (lf 103972048106303450790821912) (lf 1116992771199762486) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1135043461982863588)) (node (node (lf 106113677910161) (lf 13086916632) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866551) (lf 9371810766343270563868) (lf 140200551866551) (lf 140200551866551)) (node (lf 106389051217826615441096736) (lf 8855446067257749012544) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 9445854496202495295672))) (node (node (node (lf 3020136465) (lf 141304359002361) (lf 3020136465) (lf 3020136465)) (node (lf 131404458762415) (lf 6346382602065745772560) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668971721) (lf 7084333445201925619756) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 1144031961552699476) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3277089) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 1135020365459718160) (lf 12282290327) (lf 12282290327)) (node (lf 123709085524113) (lf 9298167915131978907694) (lf 123709085524113) (lf 123709085524113)) (lf 13577380161132323012656)) (node (node (lf 18144022421519) (lf 3309923) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138605) (lf 1135039055815114776) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810643) (lf 9371810782835944980538) (lf 1810643) (lf 1810643)) (lf 113039213249465437307715638)) (node (node (lf 12148121765) (lf 1144021518340046878) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 9150548916650155622428) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 9371864833728054919240) (lf 123709622460577) (lf 123709622460577)) (lf 141304224768189)))) (node (node (node (node (lf 1138823) (lf 141304358985919) (lf 1138823) (lf 1138823)) (node (lf 1351817) (lf 1144019866924613667) (lf 1351817) (lf 1351817)) (node (lf 7121298999747529801888) (lf 7896026205547059920926) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892581) (lf 1008919579919646796) (lf 1892581) (lf 1892581))) (node (node (lf 113809185431691) (lf 9482770504547611443392) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477585) (lf 927836090902347792) (lf 4362477585) (lf 4362477585)) (node (lf 990906280989769924) (lf 8265042159511796252716) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16174915757) (lf 9372063014101892137072) (lf 16174915757) (lf 16174915757))) (node (node (lf 47832447049751) (lf 3277119) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819341499) (lf 963856087935844376) (lf 12819341499) (lf 12819341499)) (node (lf 7986667543) (lf 963883582035247156) (lf 7986667543) (lf 7986667543)) (lf 16443662547)) (node (node (lf 8191210140627843104918) (lf 3228023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211759) (lf 8264925057125391384604) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980386013) (lf 8855337980866691924032) (lf 16980386013) (lf 16980386013)) (lf 9372063017957162926262))) (node (node (node (lf 9597689991) (lf 9445881521099197104318) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 1144026468625399884) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1459221259950293061) (lf 900806792530427934) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 15638241477) (lf 9150666036628746534988) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842263877932630150) (lf 3260685) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308953269) (lf 7379535378184181071888) (lf 16308953269) (lf 16308953269)) (node (lf 62127843418185) (lf 7084387489496965791790) (lf 62127843418185) (lf 62127843418185)) (lf 13503521126143666995246)) (node (node (lf 963870386419851398) (lf 3227975) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150619963546) (lf 1080966172666970136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 9371810780636921724982) (lf 53332287348821) (lf 53332287348821)) (lf 68727329169461)) (node (node (lf 53328528744465) (lf 3244417) (lf 53328528744465) (lf 53328528744465)) (node (lf 96114251527134608856891422) (lf 9371756723147742019612) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 17114587351) (lf 1144027567935701056) (lf 17114587351) (lf 17114587351)) (lf 141303956283625))) (node (node (node (lf 221195) (lf 70926889590849) (lf 221195) (lf 221195)) (node (lf 12685025453) (lf 139651063988308) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 8265105202209998159902) (lf 1646665) (lf 1646665)) (node (lf 8121098345) (lf 1117015866715603040) (lf 8121098345) (lf 8121098345))) (node (node (lf 114909770817673) (lf 3162391) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443154597) (lf 8265042144118633463824) (lf 16443154597) (lf 16443154597)) (node (lf 132505178595533) (lf 963883581632593966) (lf 132505178595533) (lf 132505178595533)) (lf 131407143362735)) (node (node (lf 270365) (lf 3342681) (lf 270365) (lf 270365)) (node (lf 95509714830349899919622172) (lf 139651802185752) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904298930391) (lf 8855446061760190873654) (lf 136904298930391) (lf 136904298930391)) (lf 1135041812513980596)) (node (node (lf 123705863938193) (lf 113260166930460) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833775) (lf 9150503880653881835548) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025179345) (lf 9150666030031676768320) (lf 123710025179345) (lf 123710025179345)) (lf 16980599019))) (node (node (node (lf 1206988891270283274) (lf 141304358969537) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 131403384971431) (lf 7379400270195359711248) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 7379508371979579588652) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925323) (lf 1144037459110920276) (lf 1925323) (lf 1925323))) (node (node (lf 3556974611) (lf 3522857) (lf 3556974611) (lf 3556974611)) (node (lf 135802505322647) (lf 1143993478645710864) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855378520966094717072) (lf 9372026949020989390894) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17248952559)) (node (node (lf 86440483642843358226989070) (lf 3244399) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139101174472877) (lf 6346391615862070296604) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827027) (lf 9371846811632964010042) (lf 1827027) (lf 1827027)) (lf 140204444672231)) (node (node (lf 12282355879) (lf 900827139535339566) (lf 12282355879) (lf 12282355879)) (node (lf 96718788228421268288241696) (lf 9298239962830412316700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8302034753247350751392) (lf 1117005970708299848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141304224719069)))) (node (node (node (node (lf 1597579) (lf 141304358887647) (lf 1597579) (lf 1597579)) (node (lf 1908913) (lf 113263121031240) (lf 1908913) (lf 1908913)) (node (lf 9445602264933327044768) (lf 8855274911780210950174) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1925351) (lf 963882476215369804) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460911) (lf 7527055287578597376016) (lf 12953460911) (lf 12953460911)) (node (lf 122609573945487) (lf 963883581498376236) (lf 122609573945487) (lf 122609573945487)) (node (lf 1135039063198040268) (lf 1310752) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 84023517546404981246148614) (lf 3375425) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685107371) (lf 113260301107224) (lf 12685107371) (lf 12685107371)) (node (lf 135804653084887) (lf 8265105214304626065460) (lf 135804653084887) (lf 135804653084887)) (lf 2023667)) (node (node (lf 1318945) (lf 3342711) (lf 1318945) (lf 1318945)) (node (lf 69823350956079) (lf 9371729701549977747484) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353181) (lf 927853686309879872) (lf 16980353181) (lf 16980353181)) (lf 66528440393817))) (node (node (node (lf 11208417415) (lf 70927023841401) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 123159127523363) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713432342661) (lf 8265060166213724373022) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 117661569302612) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 102266796671122) (lf 7379562399781945344016) (lf 102266796671122) (lf 102266796671122)) (node (lf 62127843418129) (lf 7527136368864564609070) (lf 62127843418129) (lf 62127843418129)) (lf 132507192090831)) (node (node (lf 48930482233367) (lf 3424585) (lf 48930482233367) (lf 48930482233367)) (node (lf 68723839311931) (lf 1144019866924613656) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426882073) (lf 8265060179407863906358) (lf 66526426882073) (lf 66526426882073)) (lf 112434528969722038816768052)) (node (node (lf 87046200935750735069642768) (lf 13826023459) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691405495) (lf 9371783744745506291740) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587295) (lf 1116998268757901376) (lf 17114587295) (lf 17114587295)) (lf 136905641107641))) (node (node (node (lf 11476787339) (lf 70926621089889) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 1080987068958376032) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436416009) (lf 8855446048566051340318) (lf 5436416009) (lf 5436416009)) (node (lf 16712016103) (lf 1135039061318140016) (lf 16712016103) (lf 16712016103))) (node (node (lf 936845489248256136) (lf 3293463) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819308727) (lf 7896125277042280857616) (lf 12819308727) (lf 12819308727)) (node (lf 114912858284177) (lf 1144027566727741486) (lf 114912858284177) (lf 114912858284177)) (lf 8855513644349823500462)) (node (node (lf 103914654638235) (lf 3473761) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557187757) (lf 136347495596056) (lf 106115557187757) (lf 106115557187757)) (node (lf 136354476007638) (lf 9372080996614564446262) (lf 136354476007638) (lf 136354476007638)) (lf 69827109511223)) (node (node (lf 1008894837821505680) (lf 864777994168983582) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371810785588751548574) (lf 1008919576698421276) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025113761) (lf 9372062987713613070400) (lf 123710025113761) (lf 123710025113761)) (lf 17114816699))) (node (node (node (lf 1207006484530167824) (lf 141304224751841) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 131404458746023) (lf 8264843985735028801552) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893214411) (lf 8855274919476792344620) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 1144050653250650196) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704491033) (lf 3260715) (lf 5704491033) (lf 5704491033)) (node (lf 3825655833) (lf 9298122862643030704144) (lf 3825655833) (lf 3825655833)) (node (lf 5839167571) (lf 837768492375031860) (lf 5839167571) (lf 5839167571)) (lf 141303419363537)) (node (node (lf 88521357615247) (lf 3342703) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971869) (lf 8855148809891132719132) (lf 139100905971869) (lf 139100905971869)) (node (lf 1728715) (lf 1008919578711687226) (lf 1728715) (lf 1728715)) (lf 136905775440055)) (node (node (lf 15503646887) (lf 1144014369366392867) (lf 15503646887) (lf 15503646887)) (node (lf 106115691421857) (lf 7084324430306089467934) (lf 106115691421857) (lf 106115691421857)) (node (lf 9445746396616225063072) (lf 1080973869248577608) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 16980549853))))) (node (node (node (node (node (lf 155659) (lf 70927023792239) (lf 155659) (lf 155659)) (node (lf 89464347826477860477239304) (lf 113262583087139) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115557171361) (lf 8855220868584682405918) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 8855446071655795523656) (lf 876647) (lf 876647))) (node (node (lf 81604190059559036492267526) (lf 141303956250817) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 7379409277394614468624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 864785692092792876) (lf 1679437) (lf 1679437)) (node (lf 16980467885) (lf 9372026971011221946454) (lf 16980467885) (lf 16980467885))) (node (node (lf 1243039680132513810) (lf 3244349) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 16711622839) (lf 9298239956233342550032) (lf 16711622839) (lf 16711622839)) (node (lf 5973385285) (lf 9298023803242437673012) (lf 5973385285) (lf 5973385285)) (lf 17248952497)) (node (node (lf 122606352326799) (lf 3195253) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401632412) (lf 7084324429206577840156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2056347) (lf 1116994970223018042) (lf 2056347) (lf 2056347)) (lf 140204310323383))) (node (node (node (lf 107763146489989) (lf 140204310388959) (lf 107763146489989) (lf 107763146489989)) (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1144026463994544204) (lf 1990851) (lf 1990851))) (node (node (lf 113811198697611) (lf 3293443) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686381) (lf 9150368766067990708240) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 8265105209906579554348) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1135039062795190444) (lf 1704016) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 118208171532423) (lf 3178821) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819325099) (lf 1116979577059786776) (lf 12819325099) (lf 12819325099)) (node (lf 1108007568621101266) (lf 9372026952319524274228) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727329415253)) (node (node (lf 35736342749201) (lf 3219847) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216705583) (lf 927840489754230812) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604055) (lf 9371864829330008408128) (lf 8523604055) (lf 8523604055)) (lf 141303956300021))) (node (node (node (lf 13490004103) (lf 70927023808609) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578930204810) (lf 138552290541603) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1026932878448541828) (lf 1080977170870698014) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974951) (lf 139651802185812) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 3457297) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078755400) (lf 9150449847353957941294) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 140203907735727)) (node (node (lf 10537361547) (lf 3342673) (lf 10537361547) (lf 10537361547)) (node (lf 35738221912093) (lf 1080976068271767576) (lf 35738221912093) (lf 35738221912093)) (node (lf 103972048137830297584173128) (lf 1080977172481310774) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 139104664576181)) (node (node (lf 88521357631633) (lf 1143993478645309456) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200686117047) (lf 8265006121918684200988) (lf 140200686117047) (lf 140200686117047)) (node (lf 70925010280481) (lf 9150548936441364922432) (lf 70925010280481) (lf 70925010280481)) (lf 9445854497302812229816))) (node (node (node (lf 3020038155) (lf 116061638510497148659564608) (lf 3020038155) (lf 3020038155)) (node (lf 97318524510351) (lf 113259361533968) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 9372026940224896368670) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 1008923970718318676) (lf 16175145161) (lf 16175145161))) (node (node (lf 188435) (lf 3178785) (lf 188435) (lf 188435)) (node (lf 12819292327) (lf 1008919575893114896) (lf 12819292327) (lf 12819292327)) (node (lf 114912724066449) (lf 8265105211006091182126) (lf 114912724066449) (lf 114912724066449)) (lf 70926084202577)) (node (node (lf 120958896808090) (lf 3195235) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100906021045) (lf 1144031961552699416) (lf 139100906021045) (lf 139100906021045)) (node (lf 1007709) (lf 8855301948771138011194) (lf 1007709) (lf 1007709)) (lf 113039213253971786519461942)) (node (node (lf 303139) (lf 107212987596830) (lf 303139) (lf 303139)) (node (lf 35738356260897) (lf 1116978477548601372) (lf 35738356260897) (lf 35738356260897)) (node (lf 123709890896033) (lf 8855355999663247949896) (lf 123709890896033) (lf 123709890896033)) (lf 70926889558077)))) (node (node (node (node (lf 1138821) (lf 115457138711704186097745982) (lf 1138821) (lf 1138821)) (node (lf 1908903) (lf 1008913531800387648) (lf 1908903) (lf 1908903)) (node (lf 141300197728417) (lf 810734799982854174) (lf 141300197728417) (lf 141300197728417)) (node (lf 876579) (lf 9372026963314640552008) (lf 876579) (lf 876579))) (node (node (lf 9961448981879765196806) (lf 9482770506747171700928) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362477615) (lf 6420241635954756255760) (lf 4362477615) (lf 4362477615)) (node (lf 14027432133) (lf 9150449846254446313516) (lf 14027432133) (lf 14027432133)) (node (lf 16175112365) (lf 9372026976508780085344) (lf 16175112365) (lf 16175112365))) (node (node (lf 30238650343447) (lf 3162431) (lf 30238650343447) (lf 30238650343447)) (node (lf 1116998273120780468) (lf 810733698323546136) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986683991) (lf 8265060178308352278580) (lf 7986683991) (lf 7986683991)) (lf 7986913395)) (node (node (lf 122606218043535) (lf 3342709) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356244527) (lf 9371720694350722990108) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 7527172407557188288576) (lf 6510321741) (lf 6510321741)) (lf 9372063017957968363702))) (node (node (node (lf 122887) (lf 9445881521099734106334) (lf 122887) (lf 122887)) (node (lf 32438747488267) (lf 1008918479804039244) (lf 32438747488267) (lf 32438747488267)) (node (lf 55531042086981) (lf 9371810767442782191646) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 8855446073854818779212) (lf 7852564517) (lf 7852564517))) (node (node (lf 113811198828687) (lf 3178765) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855301943827497320592) (lf 7896017190651223769104) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1071978770998050958) (lf 9372026947921477763116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826572574767) (lf 2015350) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963857191810515078) (lf 3342661) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 138001528610987) (lf 1080959575597105176) (lf 138001528610987) (lf 138001528610987)) (node (lf 1108007568621101206) (lf 8265006136212335362102) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 66528306045013)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216672799) (lf 8855247889082935050268) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114603743) (lf 1080977173152399424) (lf 17114603743) (lf 17114603743)) (lf 141303956299993))) (node (node (node (lf 900799099506311300) (lf 70927023611969) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 131954482479188) (lf 11879686315) (lf 11879686315)) (node (lf 179227241021446) (lf 1080950779504394270) (lf 179227241021446) (lf 179227241021446)) (node (lf 16040911015) (lf 1135024767666978902) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773263) (lf 3277077) (lf 97317584773263) (lf 97317584773263)) (node (lf 16443187381) (lf 9371810759746200797200) (lf 16443187381) (lf 16443187381)) (node (lf 12396716473473078722576) (lf 9371846805035894243374) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 131407411798191)) (node (node (lf 12550660251) (lf 3227993) (lf 12550660251) (lf 12550660251)) (node (lf 95507501207548606221221916) (lf 117661569302552) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 103972048137830297584074776) (lf 8265105215404137693238) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9298276040563618513076)) (node (node (lf 123705863954577) (lf 139646432731160) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015911243935) (lf 927851484870672412) (lf 105015911243935) (lf 105015911243935)) (node (lf 106390194929471084095537184) (lf 9150593972437638709312) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8523849851))) (node (node (node (lf 5167620113) (lf 141304359002337) (lf 5167620113) (lf 5167620113)) (node (lf 131403519221903) (lf 6420169578360718196752) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311039013001) (lf 8264925065921484406828) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 1080987063388209236) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269907) (lf 3293473) (lf 1269907) (lf 1269907)) (node (lf 16577388711) (lf 1144027564714475536) (lf 16577388711) (lf 16577388711)) (node (lf 132505178546321) (lf 9371954891426951331886) (lf 132505178546321) (lf 132505178546321)) (lf 111225898279995991730552880)) (node (node (lf 34636831121431) (lf 3342691) (lf 34636831121431) (lf 34636831121431)) (node (lf 106115557138589) (lf 1144046255204073496) (lf 106115557138589) (lf 106115557138589)) (node (lf 1810635) (lf 900822185693216826) (lf 1810635) (lf 1810635)) (lf 140204444672243)) (node (node (lf 11611185285) (lf 864785690750451747) (lf 11611185285) (lf 11611185285)) (node (lf 70922862583841) (lf 8855446047466539712540) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345441441) (lf 113263120121928) (lf 141302345441441) (lf 141302345441441)) (lf 16980599029)))) (node (node (node (node (lf 1204359) (lf 141304358953199) (lf 1204359) (lf 1204359)) (node (lf 1908901) (lf 1144021520621748288) (lf 1908901) (lf 1908901)) (node (lf 9445602264933595545776) (lf 8855256897381701435422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925349) (lf 1080977173957705804) (lf 1925349) (lf 1925349))) (node (node (lf 87420906365063) (lf 9482761497348356702400) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583834161) (lf 8264916043329066860560) (lf 7583834161) (lf 7583834161)) (node (lf 131405666967755) (lf 8855337969871575646252) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980418765) (lf 9372081028500401651824) (lf 16980418765) (lf 16980418765))) (node (node (lf 84022336846697872777953286) (lf 3309887) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559979) (lf 864777994168942616) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151126) (lf 1008905279020630068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007283)) (node (node (lf 8191210140627843104910) (lf 3252619) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356211743) (lf 8855220867485170778140) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 9150485886046581620800) (lf 15101304989) (lf 15101304989)) (lf 9372058511608756486326))) (node (node (node (lf 10134560903) (lf 9445881518900173848766) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 13825114147) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1459221260487163973) (lf 8265042151815214858270) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 2007269) (lf 9372026965513663807564) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581174410) (lf 3293453) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12550840467) (lf 927843787483856912) (lf 12550840467) (lf 12550840467)) (node (lf 44535388905489) (lf 8855274920576303972398) (lf 44535388905489) (lf 44535388905489)) (lf 13503584177088541573166)) (node (node (lf 7896026205551422750854) (lf 3260743) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 113262583087128) (lf 1548349) (lf 1548349)) (node (lf 48934106603545) (lf 927851486615502902) (lf 48934106603545) (lf 48934106603545)) (lf 112434676557187077582389332)) (node (node (lf 53330676293657) (lf 3277185) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608856825886) (lf 7084387479601361141788) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967038111) (lf 963875879145603136) (lf 14967038111) (lf 14967038111)) (lf 141303956283609))) (node (node (node (lf 352267) (lf 70926889525345) (lf 352267) (lf 352267)) (node (lf 12684992677) (lf 1008923970718318627) (lf 12684992677) (lf 12684992677)) (node (lf 5436416069) (lf 8855401012569777553438) (lf 5436416069) (lf 5436416069)) (node (lf 7584161865) (lf 1135030265225117792) (lf 7584161865) (lf 7584161865))) (node (node (lf 114910844690577) (lf 3211543) (lf 114910844690577) (lf 114910844690577)) (node (lf 1098981675520925860) (lf 9371846788543219826704) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 114912858316945) (lf 1008919577906380846) (lf 114912858316945) (lf 114912858316945)) (lf 140203773255855)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (node (lf 95509714816837451367415836) (lf 117653516222488) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136903762043081) (lf 9150666024534118629430) (lf 136903762043081) (lf 136903762043081)) (lf 1135043461982748852)) (node (node (lf 123708011454621) (lf 113262785167388) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551833759) (lf 9371864809538799108124) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345490649) (lf 9298239982621621616704) (lf 141302345490649) (lf 141302345490649)) (lf 16980598971))) (node (node (node (lf 1207006483456327690) (lf 141304358904033) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 105015105904783) (lf 927827294809194512) (lf 105015105904783) (lf 105015105904783)) (node (lf 1044953874296242312) (lf 7084369473998944649260) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1925291) (lf 1117024657037197396) (lf 1925291) (lf 1925291))) (node (node (lf 5704458259) (lf 3162411) (lf 5704458259) (lf 5704458259)) (node (lf 135801968320663) (lf 8265105194513416765456) (lf 135801968320663) (lf 135801968320663)) (node (lf 8855446076609906966672) (lf 9298276001523035996206) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175194321)) (node (node (lf 86441664369572614550798350) (lf 3260783) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139101174472861) (lf 6420178592157042720796) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827019) (lf 8265060181606887161914) (lf 1827019) (lf 1827019)) (lf 140204444672215)) (node (node (lf 11745419399) (lf 113262785314862) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288176160) (lf 9372026939125384740892) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9445746397716005191840) (lf 1135020369217814600) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304224719037)))) (node (node (node (node (lf 1597587) (lf 141304358887615) (lf 1597587) (lf 1597587)) (node (lf 1515657) (lf 109964249694280) (lf 1515657) (lf 1515657)) (node (lf 9445602263833815416992) (lf 9150422816960100646942) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1990887) (lf 1008918473160163404) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 3227907) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 927837190413991952) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967695) (lf 1008919577772163116) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063198040236) (lf 1392682) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 84023517546408279848181766) (lf 3440961) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107355) (lf 86867055984664) (lf 12685107355) (lf 12685107355)) (node (lf 122610110881943) (lf 8855401024664405458996) (lf 122610110881943) (lf 122610110881943)) (lf 2056435)) (node (node (lf 18144022470681) (lf 3375481) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823350956063) (lf 6715425576528734748700) (lf 69823350956063) (lf 69823350956063)) (node (lf 1135030266232406172) (lf 8265060184905422045248) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 70926621139033))) (node (node (node (lf 747680011046158471) (lf 70927023841393) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 129205167055019) (lf 123159128334432) (lf 129205167055019) (lf 129205167055019)) (node (lf 1026932878649893058) (lf 8855355976573503766558) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 123159127523412) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973577) (lf 3244303) (lf 1140973577) (lf 1140973577)) (node (lf 133053390700724) (lf 7527136352371890192400) (lf 133053390700724) (lf 133053390700724)) (node (lf 62128917192777) (lf 927847088032055342) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735783)) (node (node (lf 5972959257) (lf 3178833) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 113263120023576) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287332377) (lf 8855355989767643299894) (lf 53332287332377) (lf 53332287332377)) (lf 112434676543674628493180980)) (node (node (lf 87046201075363972919820312) (lf 878307490117713936) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691405487) (lf 7379562406379015110684) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918370892693662) (lf 1135012667535818816) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303956185305))) (node (node (node (lf 13624270987) (lf 70926621089857) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585067) (lf 1144037463741677664) (lf 61027123585067) (lf 61027123585067)) (node (lf 48933703852101) (lf 9298167906335885885470) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 1144046260572897392) (lf 15638257865) (lf 15638257865))) (node (node (lf 936845490254913678) (lf 3326231) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639127) (lf 8265060158517142978576) (lf 12416639127) (lf 12416639127)) (node (lf 132506252353743) (lf 963865983540953134) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762365821102)) (node (node (lf 121508719763613) (lf 3490145) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 139646433132568) (lf 106115557187741) (lf 106115557187741)) (node (lf 136354006221000) (lf 7379562422871689527354) (lf 136354006221000) (lf 136354006221000)) (lf 66528440148023)) (node (node (lf 1008911880453079196) (lf 878307491057238046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751483038) (lf 1117005967755509788) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709890961617) (lf 9372081002112122585152) (lf 123709890961617) (lf 123709890961617)) (lf 16846315707))) (node (node (node (lf 1171471) (lf 141304224751809) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8855139796094808195088) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 9371783753541599313964) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 8855446079352376918102) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704687641) (lf 3309867) (lf 5704687641) (lf 5704687641)) (node (lf 4362543129) (lf 8855446040869469945872) (lf 4362543129) (lf 4362543129)) (node (lf 16309215443) (lf 927847088434708532) (lf 16309215443) (lf 16309215443)) (lf 141303419363505)) (node (node (lf 88521357582479) (lf 3457393) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905906333) (lf 9371657643955939688476) (lf 139100905906333) (lf 139100905906333)) (node (lf 2056403) (lf 1080977172749746234) (lf 2056403) (lf 2056403)) (lf 136905775308983)) (node (node (lf 15503515783) (lf 878307492936286266) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744829) (lf 9371720695450234617886) (lf 141300197744829) (lf 141300197744829)) (node (lf 843877) (lf 1117002666804412488) (lf 843877) (lf 843877)) (lf 16980549821))))) (node (node (node (node (node (lf 286739) (lf 70927023792191) (lf 286739) (lf 286739)) (node (lf 1450151) (lf 113262785462336) (lf 1450151) (lf 1450151)) (node (lf 141300197728441) (lf 9150368773764572102686) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 9150593976835685220424) (lf 942183) (lf 942183))) (node (node (lf 9961376916589078724614) (lf 141303956119745) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959783715651726) (lf 927828394320838672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448837) (lf 7896071249239915102252) (lf 5436448837) (lf 5436448837)) (node (lf 15772262573) (lf 9372081014206750490710) (lf 15772262573) (lf 15772262573))) (node (node (lf 1243039680132513816) (lf 3277117) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 12953526453) (lf 9372026932528314974224) (lf 12953526453) (lf 12953526453)) (node (lf 7852466261) (lf 9371810779537410097204) (lf 7852466261) (lf 7852466261)) (lf 16174948529)) (node (node (lf 87421577519247) (lf 3228021) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808193998979228) (lf 7379472334386467536924) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9224371956932425629850) (lf 9371954898024021098554) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310192311))) (node (node (node (lf 1105927) (lf 140204310388927) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 1144024269602144328) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 8855301933377975222302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1089999768121016514) (lf 8855401037858544992332) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460881) (lf 9297942718657935556624) (lf 12953460881) (lf 12953460881)) (node (lf 1071971074416656526) (lf 9150548925446248644652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1957999) (lf 1769560) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 3195205) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325083) (lf 1134993975837704216) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962176150) (lf 9372062981116543303732) (lf 999917878962176150) (lf 999917878962176150)) (lf 68727597867109)) (node (node (lf 53328528793617) (lf 3441021) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705567) (lf 810733700471226396) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523603999) (lf 113262583251008) (lf 8523603999) (lf 8523603999)) (lf 136905775554793))) (node (node (node (lf 9731907717) (lf 70927023808577) (lf 9731907717) (lf 9731907717)) (node (lf 1053944579064422538) (lf 139651802185763) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6912925769) (lf 1135020366399242270) (lf 6912925769) (lf 6912925769)) (node (lf 16040927463) (lf 1008923978100375638) (lf 16040927463) (lf 16040927463))) (node (node (lf 82209907429036952849072136) (lf 3178773) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852236853) (lf 8855301925681393827856) (lf 7852236853) (lf 7852236853)) (node (lf 12396644407632368042000) (lf 9298023799943902789678) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 132507191861423)) (node (node (lf 12550643867) (lf 3359063) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311917) (lf 1117004865827602456) (lf 68723839311917) (lf 68723839311917)) (node (lf 103971162662587912732344344) (lf 963870381587464246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 139104933028069)) (node (node (lf 106113677910173) (lf 107212987154456) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200686117039) (lf 8855301932278463594524) (lf 140200686117039) (lf 140200686117039)) (node (lf 70925010214945) (lf 9298122889031309770816) (lf 70925010214945) (lf 70925010214945)) (lf 9187586568371679461560))) (node (node (node (lf 5167521803) (lf 116061638510497148122693696) (lf 5167521803) (lf 5167521803)) (node (lf 131403519221931) (lf 963849490866044944) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906181) (lf 9372062969021915398174) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016073) (lf 1080981565829988436) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 12819292311) (lf 1080977169931173904) (lf 12819292311) (lf 12819292311)) (node (lf 123709085556881) (lf 8855446057362144362542) (lf 123709085556881) (lf 123709085556881)) (lf 13577380161132323209296)) (node (node (lf 120958896832669) (lf 3228003) (lf 120958896832669) (lf 120958896832669)) (node (lf 139100906021037) (lf 1117015860944044056) (lf 139100906021037) (lf 139100906021037)) (node (lf 778267) (lf 9150449853951027707962) (lf 778267) (lf 778267)) (lf 113038991888536552793096246)) (node (node (lf 352291) (lf 1008913529518686238) (lf 352291) (lf 352291)) (node (lf 70922862583869) (lf 1144000075715477532) (lf 70922862583869) (lf 70922862583869)) (node (lf 141302345474209) (lf 9150503904843137646664) (lf 141302345474209) (lf 141302345474209)) (lf 14020102025499227619420)))) (node (node (node (node (lf 1204357) (lf 141304358985975) (lf 1204357) (lf 1204357)) (node (lf 1450149) (lf 1080971125838446656) (lf 1450149) (lf 1450149)) (node (lf 141300197695649) (lf 9150395795362336374814) (lf 141300197695649) (lf 141300197695649)) (node (lf 942115) (lf 9372062992111659581512) (lf 942115) (lf 942115))) (node (node (lf 9961448981879698046982) (lf 9482770506747171569856) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3288719377) (lf 6862963493724590800912) (lf 3288719377) (lf 3288719377)) (node (lf 14832771277) (lf 9298023798844391161900) (lf 14832771277) (lf 14832771277)) (node (lf 16980517069) (lf 9372063005305799114848) (lf 16980517069) (lf 16980517069))) (node (node (lf 47830836387863) (lf 3211583) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 864776894657298456) (lf 1531963) (lf 1531963)) (node (lf 5973401623) (lf 8855355988668131672116) (lf 5973401623) (lf 5973401623)) (lf 16577896691)) (node (node (lf 7010483411371519295630) (lf 3162487) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738356244511) (lf 6862972507520915324956) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 927851487286591552) (lf 8389369941) (lf 8389369941)) (lf 9372063017957968232630))) (node (node (node (lf 188423) (lf 9445881521099734106302) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1080976073842098252) (lf 58827831894059) (lf 58827831894059)) (node (lf 11953940565911115726917) (lf 7527172388865490616350) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1908965) (lf 9150593979034708475980) (lf 1908965) (lf 1908965))) (node (node (lf 6420178585566483398790) (lf 3195149) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550856885) (lf 819734302656217104) (lf 12550856885) (lf 12550856885)) (node (lf 1712209) (lf 9298276000423524368428) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 2097280) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 963870386419851410) (lf 3162439) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12550758555) (lf 1144009971319816216) (lf 12550758555) (lf 12550758555)) (node (lf 1108007568553951382) (lf 9150449851752004452406) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528305913909)) (node (node (lf 53328528777233) (lf 3178881) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216607263) (lf 9150395794262824747036) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101321375) (lf 1117005970171428928) (lf 15101321375) (lf 15101321375)) (lf 136905775456473))) (node (node (node (lf 1138699) (lf 70926889590897) (lf 1138699) (lf 1138699)) (node (lf 11611234469) (lf 138551552344148) (lf 11611234469) (lf 11611234469)) (node (lf 1468229559387750406) (lf 1116979577060229150) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16577781927) (lf 1144031966921736278) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817679) (lf 3293461) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685058213) (lf 7527172381168909221904) (lf 12685058213) (lf 12685058213)) (node (lf 114912858317001) (lf 8855355985369596788782) (lf 114912858317001) (lf 114912858317001)) (lf 140203773452495)) (node (node (lf 6862900449933387776138) (lf 3277145) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714830349899919687724) (lf 123159127523352) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 103972048137830297449857048) (lf 8855401025763917086774) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1135043461982863540)) (node (node (lf 123708011454623) (lf 711654505380560924) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866527) (lf 9371846795140289593372) (lf 140200551866527) (lf 140200551866527)) (node (lf 106390194929471083827036192) (lf 9298167925027583557696) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 17114833147))) (node (node (node (lf 5167751185) (lf 141304358969585) (lf 5167751185) (lf 5167751185)) (node (lf 105015105904807) (lf 6641530507245635469328) (lf 105015105904807) (lf 105015105904807)) (node (lf 1044953874766045380) (lf 9371729710346070769708) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1958123) (lf 1117015860944044116) (lf 1958123) (lf 1958123))) (node (node (lf 1728659) (lf 3326241) (lf 1728659) (lf 1728659)) (node (lf 16577388695) (lf 963849490866536464) (lf 16577388695) (lf 16577388695)) (node (lf 8855446076609906966728) (lf 9150666020136072118318) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13577380161131920359472)) (node (node (lf 34636831121423) (lf 3162479) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472885) (lf 1144050653250650136) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056413) (lf 8265042167208377647162) (lf 2056413) (lf 2056413)) (lf 136905775538391)) (node (node (lf 12148056197) (lf 878307491996762156) (lf 12148056197) (lf 12148056197)) (node (lf 70922862567457) (lf 9371954881531346681884) (lf 70922862567457) (lf 70922862567457)) (node (lf 141302345375905) (lf 1008919579651211336) (lf 141302345375905) (lf 141302345375905)) (lf 16980598973)))) (node (node (node (node (lf 1597575) (lf 141304358953183) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 918844288233209928) (lf 1515697) (lf 1515697)) (node (lf 9445602264933595545760) (lf 837756397747126302) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 1117005970976735308) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387271) (lf 3162371) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583703057) (lf 8855211853688846254096) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 9298059827641410191404) (lf 114912858300559) (lf 114912858300559)) (node (lf 15369609389) (lf 1163278) (lf 15369609389) (lf 15369609389))) (node (node (lf 84023517438318590189256710) (lf 3326271) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559963) (lf 900806791724777496) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415315) (lf 1080962874132299828) (lf 135804250415315) (lf 135804250415315)) (lf 16846348531)) (node (node (lf 8191210140627843072142) (lf 3277175) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956087) (lf 9150368772665060474908) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353229) (lf 9298059838636526469184) (lf 16980353229) (lf 16980353229)) (lf 2039929))) (node (node (node (lf 10134610055) (lf 9408965512754617893054) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 13826023508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1459221260487196741) (lf 8855337962174994251806) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 1876165) (lf 9298276018015710412876) (lf 1876165) (lf 1876165))) (node (node (lf 7600842271574581174406) (lf 3326221) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550856851) (lf 7896044212248988041232) (lf 12550856851) (lf 12550856851)) (node (lf 62128917192781) (lf 9371783754641110941742) (lf 62128917192781) (lf 62128917192781)) (lf 13503584177088541540398)) (node (node (lf 2214797335) (lf 3293511) (lf 2214797335) (lf 2214797335)) (node (lf 35738222026805) (lf 963875879145439256) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332287348761) (lf 8265042165009354391606) (lf 53332287348761) (lf 53332287348761)) (lf 112434676557187077582389300)) (node (node (lf 53330676293649) (lf 3309953) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608588390430) (lf 837755298235498524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587343) (lf 1008911876090396736) (lf 17114587343) (lf 17114587343)) (lf 141303956283577))) (node (node (node (lf 2885804043) (lf 70926889525313) (lf 2885804043) (lf 2885804043)) (node (lf 846773498580123812) (lf 1008923977362178134) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5973286981) (lf 9150548917749667250206) (lf 5973286981) (lf 5973286981)) (node (lf 8121032777) (lf 1144037464479875168) (lf 8121032777) (lf 8121032777))) (node (node (lf 792721505079378056) (lf 3227927) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1499191) (lf 927853683088654352) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 1080977171944439854) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762366017742)) (node (node (lf 4093911069) (lf 3375457) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899516968988) (lf 123151745450008) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136904298930377) (lf 9372026953419035902006) (lf 136904298930377) (lf 136904298930377)) (lf 2023543)) (node (node (lf 123708011454609) (lf 1144000075715076124) (lf 123708011454609) (lf 123708011454609)) (node (lf 7084410014100092207262) (lf 113260167331868) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025179297) (lf 9372026958916594040896) (lf 123710025179297) (lf 123710025179297)) (lf 17114816755))) (node (node (node (lf 1207006484530069514) (lf 141304358772929) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 131404458746027) (lf 702640712344371216) (lf 131404458746027) (lf 131404458746027)) (node (lf 1044953874766045320) (lf 7084387488397454164012) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16846282987) (lf 1135039055815114836) (lf 16846282987) (lf 16846282987))) (node (node (lf 5704491027) (lf 3195179) (lf 5704491027) (lf 5704491027)) (node (lf 9076653869361651826838) (lf 8855401004873196158992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906933904) (lf 9372062977818008420398) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175194289)) (node (node (lf 86441664369572614550765582) (lf 3285391) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103915996946589) (lf 7084261378811794538524) (lf 103915996946589) (lf 103915996946589)) (node (lf 2056415) (lf 8855355991966666555450) (lf 2056415) (lf 2056415)) (lf 140204444672183)) (node (node (lf 15503581351) (lf 1008913530592428078) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268019740704) (lf 9372062967922403770396) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9445746397716005126304) (lf 1144027568472571976) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249050845)))) (node (node (node (node (lf 873778601320824964) (lf 140204578889967) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1908921) (lf 963880284506996808) (lf 1908921) (lf 1908921)) (node (lf 1614019) (lf 927847086958313502) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1080976068271833164) (lf 1892547) (lf 1892547))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686383) (lf 7895990169053459496976) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 1080977171810222124) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080992568731861164) (lf 1540156) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 84023517546408279781031942) (lf 3506497) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16845873339) (lf 963857187447488536) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415255) (lf 9150548929844295155764) (lf 135804250415255) (lf 135804250415255)) (lf 1990867)) (node (node (lf 18144022437905) (lf 3424633) (lf 18144022437905) (lf 18144022437905)) (node (lf 34638576148511) (lf 7084360458003596869660) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338135) (lf 8855355995265201438784) (lf 6510338135) (lf 6510338135)) (lf 70926621122649))) (node (node (node (lf 1677860873) (lf 70927023841377) (lf 1677860873) (lf 1677860873)) (node (lf 837765199746654346) (lf 131955221356656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 918844288368394372) (lf 9150503881753393463326) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 131955220676692) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3260687) (lf 2214731791) (lf 2214731791)) (node (lf 133053122248850) (lf 927847086018789392) (lf 133053122248850) (lf 133053122248850)) (node (lf 53331750363153) (lf 7896071250339426730030) (lf 53331750363153) (lf 53331750363153)) (lf 132507192058063)) (node (node (lf 84628054252200188107210760) (lf 3211601) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738221977645) (lf 109956800512024) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526426865689) (lf 9150503894947532996662) (lf 66526426865689) (lf 66526426865689)) (lf 112434676557187076642734132)) (node (node (lf 87046201075363972919820304) (lf 113259361624080) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405471) (lf 927847086824095772) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1144019866924777536) (lf 1843297) (lf 1843297)) (lf 141303956054201))) (node (node (node (lf 11476885643) (lf 70926620958785) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810447) (lf 1144046259834699888) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485861384) (lf 9371954882630858309662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016101) (lf 1135043459364651128) (lf 16712016101) (lf 16712016101))) (node (node (lf 7674638256168252850312) (lf 3424537) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577405111) (lf 8855355968876922372112) (lf 16577405111) (lf 16577405111)) (node (lf 123709085573265) (lf 1080959575597416494) (lf 123709085573265) (lf 123709085573265)) (lf 9372026984762097385646)) (node (node (lf 103364831715482) (lf 3514795) (lf 103364831715482) (lf 103364831715482)) (node (lf 139101174472891) (lf 1008923970718318616) (lf 139101174472891) (lf 139101174472891)) (node (lf 1117015867454570696) (lf 864793388674187322) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 69826975031351)) (node (node (lf 8265006124671624773776) (lf 900827138461597726) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588483047582) (lf 1135020366265024540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474265) (lf 927853686846750792) (lf 141302345474265) (lf 141302345474265)) (lf 16846250171))) (node (node (node (lf 25839664226315) (lf 141304224686305) (lf 25839664226315) (lf 25839664226315)) (node (lf 131404458745999) (lf 9297861653864642740240) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772278987) (lf 7379562415175108132908) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 9298167937122211463254) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243022086335823890) (lf 3326251) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 8120639513) (lf 9150593946049359642640) (lf 8120639513) (lf 8120639513)) (node (lf 16309182611) (lf 864790090139303988) (lf 16309182611) (lf 16309182611)) (lf 17248952553)) (node (node (lf 105014166282391) (lf 3482023) (lf 105014166282391) (lf 105014166282391)) (node (lf 7084401006900703232156) (lf 6420241642551826022428) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1728667) (lf 1144027567533047866) (lf 1728667) (lf 1728667)) (lf 140204310421719)) (node (node (lf 1035927981531652230) (lf 113262180384803) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115691389089) (lf 7084333437505344225310) (lf 106115691389089) (lf 106115691389089)) (node (lf 876645) (lf 1144024264971288648) (lf 876645) (lf 876645)) (lf 16980353213))))))
set_option maxRecDepth 524288 in
private def p529675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2edc4f28c51182e189c1e5877312a23ab4624812f0a223a625dbc1c9176e0f3c5f34c0d981a33ec1e78d1886730ce419b8ba703923032685c5bf085a10a47578d47066e342c68b86670aae212c3ca8d189a8f16fc21684291d5e0f9c75084250c52351c6fd8a1d1ada212c3138fb90cb61e541e5855316b5351e31486670aae351c52686271a962d6c182877b0f91352e33387791a931f2410e84749a8f155c33385bf1d5e0fbc74d884b0f2a34641a08be703a62bcc25d8ea509ae39123cacea712a22d6c3bb879496b705a40978e99021e04346a349518f2e18042fe850b0eea151475689511efe1d8229dceaf07de3a6c1f38ea116b614ec73a8dfd1096218473d8e6f0b5a3f446278d491b0a0f2c6a58fcf021a3a626a4c3ef1d3639d44308e6f06723f2c0e98af10976352475248e3935a238a7e8c3cf0392361419c8be49f9f05fc09785510be2352626b8e408a770fbc74d83e71d42217c42e88471cda37ec73c853b1d4e15447338d491d3205fc7e6c2e7025f04bc00a81329a9304440878d4907aa313229dc79d0a7621744238ead1cce293473c87831db53f2e5f1885d17c92d6e5ac885d16b507f630f81fd003d3e360158f8c9f9309241a6427584ea3a5a5a1cb4510c22d0a7e3c83f107a38127e2c169031605fc74b8e9b00a202fc0434fc383ee19427e0c6030bfe015411b4fbf8846146438985009f7b0a8420e4e7190ae39c21dfc3bf1d413eee2e9851d0ab13ee671284291bfd3ede3f887b50f5b1eb434d4fb581da03bc2c3474b8e961d4c18487c89f671c543134fb1924e3ebe4d2894a87fb0ff4750481d903a3aa24c3c995130d230e45588c28df31be475448d79f3e1cea451c8a3117d0c8619183210b0d227e46b81bb113e23a27d6c6d71d513eae45c898291ff22ac47f4fa98b5a3e1a7d3c3cb05813e9647b89a512e11f1638987528f831f0410f87c49f471b94754431986321fbc7cb40b181623a5a7d0c7351f3f24ac4bb89888f2b0c143e4471b8e361e527cec98f1f37268c4924f99917e25dc48948fb914623ea7cbc7170ce21f82788c66d1e210c5618a8e9c87070e0c1c081511f2b092403d4f9384ba08e27c8c70f0f4a1e327c7c1711d413e360b581149f1709840474f899346234a7c3c5910be13e16386879b0ec13cb63868f2c8ff319d43fc82510d3902de3498681048502d605a8013016d22d64aa88b49f0705b408b48918ff21034448427984f23a727c0c25904b61b6c33d8e9c9ebf3d7c04348a7914e254246dc8db1eff25544cc4f7d91223aba449c8931d5d3d567aa89329e833d047504f7b934624ba7bcc1c111a6268c4724f779e2e131a7bac3b311ae26544884f739e1223623d4c7a91d4d22e64d188b89ee317f439d4f6f925e268c4a4481d903a3a824b5c9370c22229c4b54f6d8c8611327b5c66509b211da7b4c8bd1ecf26544994f6581121ad4460c8c11ec725544bc4f618df63a923cac2e90f293d7e45e8f5d932a235a46ec8ab11b93d6e3ca8eac8c7b18cc31e82229eb3265c3b54f5793263d564ca89729e87192c7a14f53883e111244dc89b12ca18427a8c63f08993d3e45388da9e9b19d408e4f4b915a23d64d188f49e93004c33a832504893d1e47e80891e8b229c4604f43904e1b827a0c5ff0bfa200c40c86af0dca3aba127c24f1d393cfe09c81029e033c0474e4f3d8bfe17f440582610d713afe09c80e51d7d3cee09c80e50a1e046a79cc6010bfa14343b54f3785ae0b6415f8f358e363ab2799c2d9023d3cc615180da9e5f269445d4f2d8f361d9a795c45908993c060098f00806f00dc74c4f298b821e742a24f27848a3a723d6c6210e9515d64d288f68807100c74d44ab8f5a3ab2253c4a70aea12aa792c66f0de61a7201bc0371d2d3c8e0828f21800a01e2454c8ab11513c7e49789a311593c7630180e500113c6e22684c51e2f3c5c4974f198556036a78bc9a312793c5678a8f171ca621746d54f1790b621846d74f159cb2394442f8dac9e270aac1538cd710c232f2788c24b046d3c167828ea89e1f24bc2264f0d8ed63c2e4cb8f0992ee24d2783c2431d390f7e1ef8ea09e0b19bc37986dc9e071d2c755403b80763a62780c675048517b62f68e9a9dff0a7477f4efd9dfa13042618dee9dff010c04b80da9dfb2b9425e8ad09df71efc2f6840f11253be6448855711193bde47b8ef5934a24c218dc31b1d3d3bce06080889de30b3416982229ddf1e643b04eed87ce1f941a74eeb848e3a72774c0170016118424684409dcf24b403c88b7915622da772c64b093a1bd436d4ee38c6a1c0c3f8869c823b016c13a811c9dc317bc20681e29dbf1c6c3134edd90120f9c1db4edb8e1e18d43134ed98a0a040276bc50508693b560008005023d0476192824682330464001811c8ed3079c33686108ecb1d9430387689da71f8c2838739058e3b463fc8e9e9d9f1914766c02d08993b2e22984611d4e1914016850d089d3b26080872f01fd3b1e22984489d8b0b9c07481349d8718ac2818487085d3b060f3866d04ba0c4412582329d7b1c6c16182ed1d793afe28781169d7b1c6c16182c105be0b3c1114ebb84b20984121805b1d2d00a6014845b08993ae6336825d0d713ade190805f04893ad601b80cf02fa02c2759c30f05de03a41614eb184ba0c44119408d82de022e04580010119) (ReplayFast.packedGroup 6 0x4ac74c412d825a3a62099c1331d311f1e29887210eae1f1a758cead1d7a3a7a23bc531095e11da239c425095e11ca23ac531084a11d2237c531095e109423744798a62109425784788ab3156475344f789ee3a922b0c5611d4d15762ae8ea688831104751443f887e3a8a221c4431d4519263248eac8c973aa43258eac8c9f193c756464d8c9a3aa2387ceab0e1e3ab2413cead1d42209c754451f9d323ab428f8ea685e73a6475082f31d591ea675587a91d590c7618e8e9e85970b2c74f42dd85ba3a6218dc31b1d390ba675682e91d410c4e74f83131d4139167508ec51d311b6e36d8ea89c7f3a6c7578efb1d4d13d627a8ea489e713cc75244d389a63a92268c4d11d49135626a8ea4899f133c75244e789ce3a92248c4911d45122e2458ea2891b3a8c2468ea4891f123c752448989123a92272c4e51d4910e621c8ea289c7138c75244e189c23a9241ac8390d4e1d5c1c488348ca31a9c3ab8650894f01f435384af094d00f6084807d007911c629884af084a11c211ec23d1d3938ce74f8eb71d39094674f82511d390c9674e83251d41047674e8ea1023a3a5a18ace9f062a3a8233ec67d1d3909d675082751d3909de7508ea904ee3a7233dce9d0cf63aa233ac6751d39016e74b805b1d3918de31b8ea280430084751443b88763a8a31dceab0c763a8a20fc41f1d4538c67518ea71dd23a92715ce971d5a3a947728ea89c4b3ab47598e989c3b202c75c4dfb805e115c75f88d3886a3e6c4694df988ae14346864243801a19ec1214d8589f2114c6254d8181ca045460b81009aef0b141638d7585821c5638a8eaa9adb07ec111864905ed352e072816d026e04526a4c1f30505351e07281371f1934fe322851308a134ee320880b0d6134660f38eb085cb0b9416d8222815f02bc74b42ef9d320bbc75642ed85be0bb411148d19346231a180c30105a9090e1338242915722ac4684d17858a0afa68ac02f0261343e71c8e8f0962383a686c435187e272a685cc03180a216c6034135826a3a62628c435187e1122445c88b1d5d312e21a8c49889a30fe7bd8924987715a42b684ac8abf157c753432986523a82619c00d04b2097c7834c179f12231a606c02b01ca04dc605c16b022d2f8e12c82771f1e022a5e9c0e5005e144c5e8c1371f052ede7c88eac870f0e1c74f42f187da05b40de42e185e20b841114b759d363a5c750819507da05bc58a8c0b01f22dda3c6c78d1d592ab65568a7901f2299a5aecefd1be11e2e3c58eac8f231e447564b5b8c8a11323b4c6410ed12d663218ecc96af079c016805700112d2609e85468daf3aa436b8eae879b0f34750413182623a625a2c8050d710ef61de8ea096870b74175822290433ab44108ea0967f03940158008946303947568e9905de1e42517c6610cca1a7a352c6430dc61ada350c05704be19b47b2443d9d4a1c24243866507eb10f475142458cba199436c40dd81ba086406c416780be051c122415f82ce15c40af43f38d4a1854350420187e608041fa4a2d814e028400f479385ce0aea3c7c61b0c421e2a37dc78f0c3a1e4a36bc6fb0dad28ae251857b0a49272e224844b0c8600b4754849d1d2d04be2dd85b3025d1e5623d85b70b0d1a162b785691066192c418453b8a761a145cd839916f91a161cd839d16e914ee5e58b91075e2dda123c145028e091a215c2e905790f2e0a28164868303b40a382c0867318ac75587fd1d3e1fc475786850d321a4419c83410a761d043a483cb1c3e218470e43cb9d5e2d0c212862908563abc29d83e71d421e5442588611c62378c5168d0d0c4e0cdc6ba83cf079630ec69d810d1d3204bc2aa8d4a8f2b14ec1f38ea11c5a343c6f2853d109a0cdc7538e351aee15541e783cb1c4e30f4097810f1d310d0631484250c563aac34886990d0a1fc43fe83391d5e3a7c1f38ea107de0d045a28e1f085637943ca8e1f168a38cc29f8ea70aa23a6c7138b4501f62f440e48c3d021e3f3474c4795945e1d042ab86271d4e352c29a8e26868310943158eab0ff61fb434c86850fe21ff419c8eaf1d3e0f9c750884b06821d043a4879513962d24712842b1bd6155c7538d4b0a6a38aa4e5c61f0b5a1dcc41686cf0b5a272c7d382be939700642418fb48f2b18a44e5842b0f2a155c2828ea6939728ac3134795942e189a1a0c62b1d561fc4757885d0c521fb434c86850ffa0ce474f8e210856379c38a8eaf10ba28c45a38e21109638e41f78e9b07ce3a843138795068203ec5e943418b5a2d1c0e481d3187e0d041e986d11a7e20b4086878312a304bc74c479589ae1b3c7d18ea48a7714ec719885f1c5914ee42e88611c5d10b62168e93109a3a22216c85f108e3a321a0c169016a3a5c574808119b10ce621684290c563aac3fe8e9f0fe23abc34286990d221fec21286290a761d043a4833916b2272c59f884b10c2189c3338b5d16ae1dcc2ab8d48867310b42148eaf07de3a6c1f38ea107c60ce44f2833712a207841a084871d4a1e546fd84db1c7d1e56757884b10c239cc6fc8d810796199c5ad85550f29279668b88611a2925464a88d831cda0f3c4268e7892a3212c4308e73079e36021a0cc4d10c2312a19cc42d08523abc1f78e9b07ce3a84685833913ca212c606895106823a9c5db85571865279668b8c4d068207245f14951867216fc3148c0d0682)) (q (ReplayFast.packedGroup 6 0x3ac74c40e781ce3a62074c0e91d310dfe1bf8e9e8ea31d447554195833601f41c48194831f066c084807d0712063a0b0c19b02c1057e19a819b02bd0bae1758e9884e73a741398ea884e33a741388e9685eb3ab417a8e9884fb3aa413e8e9684f73a8413d8ea88f5f3a9c3d78eac8f673abc3d98eaa8f733a9c3dc8eaa8f4f3aac3d38eac806b00d474c44d789ae3a92275c4eb1d4911a675384691d4511b6753846d1d4911ae753846b1d49119e75384671d4513a62748ea488cb3a942328ea29d973a947658ea29db73aac76d8eac8e331c6475647178e2e3ab235ec6bd1d511bc63788ea889b3136475244dd89ba3a92380c7011d491d1e3a38eaa8c6318c475546358c6a3aaa319c6331d4511162228ea28c8f191c75446c18d823aa237ecea90dfa3aba37bc6f71d51099e75482671d3909e675482791d2d207640e8eae892b3aa424a8ea48d771aec75446f59d521bd4752428b871201f411286a705153aee75d8e9c84df3a741378ea088c73a8c2318ea488c33a9c75284611d451b363668ea88d971b2c75446c98d923aa233cc6791d5119de33b8ea88cdf19bc754467f8cfe3a7220ec839066a066c20e43c387863a821b8c3711d3d0dce1b98e9e86b70d6c74f441b9072066c1c4841a910b22147574887910e3aba1b7c36f1d3d0d661ac8e9e882b20e41c483350829071e0e38e9a839f073c74d43c5878a3a821fcce9f07f23a8243bc8771d5d21ce4398eae86bf0d7c74f441383360e2419a8412882f20e40cd8389066a105a20cc83907120cd40cd841886eb0dd474f41d583aa3a6a1fdce9f1d360fec75041d783ae3a6a203ceaf080e3a7a1aec35d1d3d103e757840f1d3522264448eae91032204757487d90fa3aba1e3c3c71d4107760ee8e9a83c3078474d41df83be3a6a0f1c1e31d35076e0ed8e9a89f313e475244ef89de3a92278c4f11d49225644a8eae902b3abc75488151d591fde3fb8eae8df31be4757486f90de3aba2f6ceaf0bda3a9a43cc8791d5d10367578e9b081a3a7a37fc6ff1d5d1e967578ead0f4a3aaa3f8ceaf0fe23aaa3daceaf1d4e1ed475547f39d5e1fcc75547bd9d5e1ef475348199d423abc40c8eac89573abc2558ea68de73abc3798ea888073abc2018ea087fb3abc1fe8e9e9da33b4475747039d5e1c0c752482b9d5e3d8475445e99d5e3a9c2f48ea487af0f5c75040b981723a5a28dcead0a363a9a40bceaf102e3ab240dceaf10363aa2412cea9104a3ab228ecea70a3a3a620c0ce9b03023a620c6ce99031a3a5a291ce990a463ab2414cea910563a822edcea110523ab22ecce9b0bb63a922ebcea70bae3a6a0c2ce9b030a3a5a24ccea909323a922eaceaf0bb23a922e9ceaf0baa3a9a295cea70ba63a92249c1090eae14c42954425884a12bc24941d183a23a6a0e9c1d31d35026e04d8e96812b025474b4097812e3a5a0e5c1cb1d35035e03e819b01ad037e0cd84af00fa037a070c4af0336038206ec19b095e01f406e40d980fa12bc0cd80d881b701f425780da9dd301f42578f1889bf137c7524ee5895e3bfa064ce9b01923a5a069cea501a63a6a26dc4db1d4913b62768ea48127024c74b40cb9d4a032c74b4ee19d5e3be475343db87b63a821f0c3e11d410cce19a8389044a0cca0b2c33502c9058e19a819b02c51b3e3678ea88d871b0c75446bf8d7e3aa224fcea9093e3a5a250cea909423a5a36ac6d51d5102b60568e968d8f1b1c75446d38da63aa2252c07d095e1292256c6a700fa12b2254c07d0d4e12bc25440a981523a5a251c6a7095e128a04ec09d1d2d026604c8e968147028c74b409f813e3a5a055c0ab1d2d125e74b84971d49126e752849b1d2d02ce0598e9687bb0f747504ed39e0a3aba36cc6d91d511b7636e8ea88dc31b8475446df8dbe3aa205ac0b51d2d08fe11f8e9c8483090474e46fb8df63ab23c3c7871d591e263c48eac8ee31dc475647778eee3ab23c0c7811d590b8e75682e31d311e163c28eac8ef71dec75643d587aa3a8216fc2df1d59048e0918e98825304a474c43bb87763a8216dc2db1d410b9e75082e71d310f261e48ea087a30f4475043d387a63a82090c1211d310f061e08ea0911b22347574ecd9da63aba0c1cea11d36060c74b427f9d423aa413f8e96893b3aa474b849d1d4900e601c8e96806700cc74b42f787121d5c08482f684af089419a8256804b109401244119d5e104474d47058e0a3aba200ce9b08023a82204ce9f08123a6a136cea904da3a5a066ce9b019a3a5a135cea104d63aa2131cea104c63a72383c7071d49035674d80d51d49034675280d11d2d102e757840b1d3d09a675082691d2d099674e82651d2d223e4478eae8e9b1d3475547538ea63aaa3aac7551d551d3e3a78eaa9d8b3abc7928ea8870b0e1474f438187023a7a75ec07d095e3cc211dc23b1d3909361268e9c84ab095474f425384a63a7a3a2c7451d550b3e1678e9e85a33a7c1688eaa9d6f3bc4755436586ca3a7a1bcc3791d3d0dee1bd8e9e86db0db474f42d5866a1c8416a436386c63a7a1bbc3771d3d0dae1b58e9e86c30d8474f44059d36101474f43ff9d360ffc75041c5838a3a6a2f2cea50bca3a6a2f7ceaf1d3617bc75245eb9d363a942f58ea6819f3a6c74b80cf1d493ad674d8e991d2e3ad4752455b8ab63a9a759ce9f1d5e3a947708e9a8257) (q (ReplayFast.packedGroup 6 0x1e864cf87a1006e04e44d38c87001627bc2f5855118fe115431b8946934f267c3d08037021e2fec0e4899c933f074c4cecb8512cb03ec64249478aa2110a3d0ca9101821e823d1c47b09491e8664185eb001627bc26884d718fe115c21f472389a23222355c3250481145641f8c9089f7114c2a8855709f632145948c8d0a2a1e8c3918c8f0e521aac2d685f70b2a03ec5c24723991a164c2fb85770b5a16bc3558bfb0e5e20040ce8c7106f62e1228ac557191a114c27d85511916145442189a71922164c2d685f68a2b321428a86ab10da269a355cc8d190e32443ac864b0b4b1c3c3c54515991a321c394872f191e31c44368c910eb21bec32582b30f1513ee63f8b290aae323417f8551190e321427d89ed133e322c32986e5134e21b43f88c910e461cb42d287590d521aac30887a112ca26744d289ad1262251c28a8d0d805e11324d3cc8d190a323c39486350d3a1884781499f8cca1e8c38482ab152206ac0cf8b8517f616542d785f68f4732346438c8510fe21d46478c910e521d64387878b0c263c0a32bcbfb0b5606743908b851916165443f8875110617cc6478c91191a1f3417f8d0d190a1ca42c786570aa231fa32bc6570f461f9c4cf89a1134d35262298485084e18dc1fa4d0d97f6343464347218b562ca45fd819d170a16542f9819f0dc61c8440e8c911a9212cc63f85510aae321c6868c8c9a9320745488c8108f6037403d84250cde027c45986370d3a0f744bb87e31da20c3c48383528e4316ac5948bfb033e2a4406e809f18d61ab43908c909a1b043c3ac8c3b85e625425f1c487190210942c8859903b92dd624386368e431b8c0d18c8910da137c1f986a788f6128a1c4cdf91d49090e74e82431d510cd66c28ea4821304241c48d6c85db0bb475642258d4e0e241128d4885cb0b947504301866a1c841804b4396863a6241ccd0d1d4901f6353807d18751e4e7548be31d391e3e75087931d31059e0b38e9c848f091c74e442b9d5a10ac750412f825e3a62122c2451d51066e0cd807d07122dd2257c78f1d5910f641c86a7095e10f2753ceab1d4e3efc74c4eaf9d4a3a9c7dd8e988d0b20e41c486848f5b1eb47554e9f9d323f147504e979072066c19a8fbc85c33a841708e98945b3abc7558fb71d4d28ae5168e969397272c75247578d4e1d5c7e143cb866a0f2a298c5310d4e12bc3ab8a2a8daf1b5c752438387063a7a798cfb31d553b7e76f8eac976f3aac5db8eae816f02dc74e47f99d5e3a7c3fc8e9c8e971d5c41c8eab0a621d2a18ccea11d3e0c647564f259f2e3ab278cc8390a6212bc7d44f058a6220e42578f868f8b1f14755471b9d5a1c6c75043219d3a0c8474f4eff8a623daa74dcf411d5922467578e9f11223a6a751cf531d4518f631e8ea29dfb3a847568f431d513bee7c08ea89df33a747508f4d1d2d3bc67508f491d3917ee298819b107212bc2fd41c983923a6a0e6c1cd1d3505fe74d8ea102fe3a620c5ce991d42062c74b417d9d363a640be8e968bef20e4257819b0bed17c62988839095e17c22fac839033614c42fa45f9833614c441c84af0bf120c641c8757071220c20c9c19b02120e240c945f38a62066c25785f2833304241c4807d033106460cd810900fa06420cbc19b02120e2403e81968bc73a942f18eae8bcf3abc2f38e9a8bc33a9c2f08e9a8bbf3a9c2ef8eae8bbb3a9c2ee8ea483b3076474d487590ea3aba436c86d1d5d20be41c86a707121d5c41748378d4e0e243ab8836906720e43538389106520b641c86a70eae20b21e7c3cf1d41061e74c81871d2d062675081891d2d05e674d81791d3105ee74d817b1d2d204e75788131d41203e756880f1d5d204675788111d51207e754881f1d59208e75488231d4101860308e9c80bf017c74e405d80ba3a5a02cc0591d2d0c7e18f8e9e86630cc474e432f865e3a72193c3271d410cb674e832d1d410cae750832b1d390c5e75083171d3d0c8e74f83231d391b163628ea88da31b4475440a7814e3a5a050c0a11d2d02960528e968123024474b45219d5a148474c4127824e3a623c1c7831d59145e75385171d591dfe3bf8eac8eeb1dd4756452f8eae042429745538aa63a9a2a8c5511d4d146675385191d3104960928e988a4b14c43ab85248a531d5c29881090a51149e08485310a4d14b629881090eae14b21ecc3d91d411f2e298872110721f2a3e1c8390eae1c843e147c990721d5c29887c890e321c4757487b90f63aba441c8831d5d1de63bc8eac8efb1df475647738ee63ab23e0c5310e421d5c41c87c08edf1dbc756476d8eda3ab22abc5571d4d15562aa8ea68e231c4475547138e263aaa3a4c7491d551d0e3a18eaa8f7f3abc3df8ea68f633a9c3d88eac859b0b3475547b79d561edc75747ab9d5a1eac75547bb9d561eec75342d385a63aaa011c0231d450a0e1c482250d4e0a0a140c38900fa0894140470990721a9c257870885131a9c03e838905110a16353822500fa0a12143c6a70712089403e828682b73a7c0ad8e9a82bb3a7c0ae8e9a90d721ac757487f90fe3aba3f5ce9f0fd63aba3f4c7e91d5d200641c8721066a20023f6c7ed1d551fee3fd8eaa8e831d04755436986d23a7a3face9f1d5e1fd475547ff8ffe3a7a1bec37d1d3d1ff674f87fd1d551fbe3f78e9e86cf0d9c74f4ee39d563abc7718ea481d7) (ReplayFast.packedGroup 6 0xa5e26884d71902352463f40c792da1842020cb2900823234063803d0bd2158401e8b290082323406385e9191211bc645865309b62a4414b81b30852256c4bf897d0ddd031e01e85410a86322426b8c7e808311bc01e8041018e3224268887b07e5031e4cf8b28808300f43da804118fe3a7423040a99342237a020c03d0bd23224594846f1916010405484d508f62a440d981e10b72031c214c5d10ac6173a063c2970caa256c4bf88c512fa031c25686ec8153322c32a84ab0f6a1c3401e85e919121e5c4f68c8107e616343f1886b192216842e4895912b626844bf893b12fa117c21384290c8a1cd44c189a312c6184435480a88a2b24c417d447191c2248c4b0446f807a13642698c7f190227bc6a48c84879b142c2ac42fb805e11420cec8af02872694473412588f6109206cc43b03de009204cc0990126007a04ac713028500fe30e8f02807b00f46438095190500f65948c83007a32240ce8c81024a12e4548403d990a2ca401f850b007a03ec5c281c917f603f408780d918e10496594803f007a025464381f9038a049204ac5b1012a2a4417d846f079a320425d84b900da322c6448b850c6e16542f8887f0de61a8c23f84a2879b11c423782fb0b6211ec21c84a3190a14541e68f051d8a141c3f8451588de11c464285b108f6128c21c82fb13de04cc35d8627165213f429f85250ede3232238c2fb08b231fa237c2fb08ba31fc21ec46f044211c217dc5b1012a10f417d8c891522154463f84b5190211ec0fc81c90982322c594803d0aa6323464285ed13de03045f1868b0d1e110c647800d10761ca40578c911e061b1c388882d0efd0bee04a8a9109720bea04ac095087b00fc59442fb9902067459440958b622ca417d8c89079a025464084b118fe012c77f8555191a3ba46448b29012a32042588c7f00960f343328473055602740ee8637087a1bcc25185830ada11fc0b28ed10d4510f664089ef087a21143618c9089f705f4057847d803204b21e6cc89191612dc64084c31522025459442fb83a607e2101c47d084907e65c28965165106762df8095152206cc0f1859903c216e40a0847b007a27bc25f84c318fe322c099819d087610e425284a3030602b405186bb0d8631ac00f862719220e9427f8c770fba161a0cec5990849050e38885868267128c35f409589aa11ec2df8095007a16c42dc8c87024b2fec087812381d204b204ac4a50129036609682b1026502a637382030dd5029e01b803905ed025601f809518fe121405d803d13de320c23d809d012607745f181510b3210e421d807b003e22bc0a189a5127e128c264866f0dc61a7405387cf0d9e1e5427f8626814f1b8c0a18c89192221240b28890812b322425e8c83191611ec3478c8f09461b0c28a86f2807f031454880dd007e32240d18094807f0374641803f0b56027404f8bfb18d606745c285950bee195c43a83af192102565fd809d190500fe645803f0b22320c2d5809d013e17dc5fd8c6b0e4206741d18b8518ee051c0b0403f991632041f984b30b26320c63f85ab0be613ea01ec7a1191200fc0538c7f008a00f40d981a315222fec06c8094807b00fc01e8037015200f401f80371906029c63f80450f42049423d8123094a16e40ee4125807a00fc01b80a718fe01143d08c89190212dc7748c8a824702ec0a884a7004e121423d84a51dca3ba403d85b70cde22b436c89a30c7e3c3a054c0c1152100f601f87a1191200f463a8111021a321c5fd85b5133a071454884b9190632043d180a8807b029c63f80450f4207e409181e1007a0264641412383f2029c63f8c83008a00f405440a7807e1e8464484bf097a2a446418c8b00863ba404c407f8f9e20c201fce9900fe048c63a82fb024a321c6c286df0f423224053813f007e2a440e2899c814f167c470892312c23a8203fce991ada36140538c7f08da3a6436f802713da00f40fc81f518ea31ac088810b133a0714548807f1bf2112a147c9a511320022053cd850f42114c2ac8ea50082114c74c8d850dbe1e846448015001632144ce89a70b1605040e28a911d56172c4ad897f118a25f4053828f09561dd4648883f1092323c3478c8a851f16d40cc8a9108a63224297857d0af613f47548c91051e31ac1e683d105850a3e1478c8309a612b4645865510921bb2053c0a7018e0a3c6354ea99d5220dc0cc8831093a20ac27b4eab8b6a00542d08c9119061dd4054852f033213f4754c3d5079e0b0a752c4531b0a1e842b04df99bf20022750c5cb0b16321274ec50919093a6636f87a117f6078402180cf1d32043463a81f900793a663d086df03c2361474c855909b6320a74cc6df0f420784067805119122fec2d18d85004e27b4285851f0252191463a82fb190a162c2e589591342237c09f80f5008200242278df99dea22626c2c7a11912267e29e8c848dbf1e8464481a317f606b45c28141133e16640b046dd8dbe186c36e499f8f4232240d98a910016320c26d89a69037206c0ca881c8f43002c6c287a109d6139c4d347a1933e361406e87a0933f36144cf8c87006e02540878bfa9b0b1e84548819f17f602fc6b6c0a91905267e3d081370016267c2a889a70f4200dc0928bfb033e2a4406e84e6934f31fc64289ef1902109c21f499f8b521e8409d812517f6067c0ce8a91170a16542f984df1905)))) (q (q (ReplayFast.packedGroup 6 0x135c38a8805105a07f42aa87491fea140416085870a26051c0a68aad1d02076c0d38c5883fb400c3f68a2d093620b440284970ff63ed4236846b0c6a1c543a882cd05a607f43368ef900b639141f38223082a009401c8a15003d07f631a87150ea2201480187ed145a125c3fd849b1f6a11b423584db09ae1f8c32184530ab6142c224892f126224cc4d189a5132a240444c89730d7209640fe80370a32161c02c8187015d07f616982cd058a1c54017852f01ca108c1148ef900b639143918fcd03fa088a114c1e7001208b41148355069e05440aa83e303c528b680187ed0c6a1f8c38a864308a61b9451687a90ea23e4c2a885ab1fd2128c21084811fd611cc0228049003e03a4158802f0df611344018833200f24cc77c89950cda25cc3574f938f521b943218f93094616c42ad4f938c6a1c543d48751058a114c210847f0d3e3b6c124855b0a161e0c224842d125e268c480815906ad28b63218453145a079c3368fb7126e25cc4b88995134a24cc47b844d004e0004017881306223e4a801c7150c6a3c0c2aa86670f52155c80184d9200b1c2410c8472a007201434d847f0ce219d4801849b105a401428980e9006e204c7f8812d06220ccc12e80ad196d40167428e8710aa3a02801c6e508e6128c02585b71c6a3a3425c8b06a00305040b24fff9196265448248d191a224ba7fec0a3003d3fee0178df90b693fe610e821f08e91e1e387812d02561e1c3c482f305c60894391880907ce105450a4ff78432086c23a45019fe2161c21180eb0a013fd621185009fe70bcc37d4ff1806e061c073812c9fdf10f420f80491fd611da7f6c5ab094615b42f84feb8cc219243134fe988fe12bc2db84a29fcf128c2c088329fcb086477f4fe385ae1d9a7f0c6e50b8239f27efc17d02593f763f887b511153d8e3f8888a945b19d436f87ed0fe21b9440284871c6a16dc41649378c6a190c229850b089228b449b8f631f6d3f6e5a182be9fb31f8c39a4fd781d20b9c7eac32505853f4e31d8f3092cf05a41ed4769901619043b489671d713f4645d808e9f9f26544c987629f9b19d475d824f0049391602d867504ca0934783481383163912194c6710e3a0ca43f488130fc13f2e28381390a95263e4d1898e9d9303940a981371d912fee38a8bfa9f8b19d47e1c25104813efe2e1813b0a993ef63da8f029f7709d433a8fb980b63c1a486c9a3121922fe4bb88bf01113ede32086e51f6720143574faf8fb620da7d5c17d001e3e8c09a4fa987f60f727d3c019015d3e8e0be800d00460b840668269015d3e6e15180e092cf25cc4ca89669f2f1fc436f4f9182b6161a7c7c05100e93e3649f88af934a22ba7c3c3d70daa0f6a2a7c5c3027a153a2e4c81d0b913e0e2c985f09f030b441604f7f82fe25427b5c31b1e4d0236061808c9ecb0c3c1614f6181863d4e0b58086925718d44954f4d8ffa1b7a7a4c6351e613d0e04a86269e831ff434e4f2f927e131a787c1e700ae2cfa77ac2c5058e3b8618982ba9d5b1c7c2804eab86521c741614ea982a601d2752c0e902613a861fe8ed11dc13a7612c824904813a6618287c29b0b1fc47814d6d8cde3b6a373c6e70e113246162875298ff1c3c401880918fd323e33d8626991b268c4b746c98e1e1e2c3648eda99170a7c3844c878b563c12642c979128725544a14c838e1e1e94640c8150f1531fe3d2878a98ef1ff41f94c7585320a22638c16f017e022a5fdc5871f6a14025f1c05704b6023a5c2c63d0c4d2ca645d8088964301444d641438286232218cc82106312a46534809d164127be7688ec493db094c12a8222935b030404349ab8fc60fca4d3c3050f95268633a8eba933f18ac4cf46b784c21b9440486b58d6a181435b499f8a1210d24cec0e3001125fe02d801e92fb1b942e384cc92db060c0f04965805605c43ca4963831604d24b0cf351a2d195e25586569243248c490495b9f561cea4accfaf119124ee02b825b0471235e284862b11ae10d2495c491088924a64ca892891c31e7c39d48df8b321112467c5090c56040c21a88c58dd62332450c4c71142249a435c747090e21ac49348a1934a24fa435c9a5127e131241dc04b01b51f7618783150f4319b412f82388f2b1d1c02880c1124e3cbc043476f91ea24923a3c48708651d0615487088e4718d433a86268e431b8c359471384ee1b62388c70f0f4a1e42377c955119d1bb645080088dd725dc49546e785560a7c05746df8c6a1a6a32bcf350f21194e0a685868ba326b44d545cf8956206437d45c988060f7a2dac50f005e112a2cfc63b0ea1163633786711065162e3cb85608ae704dc2f5456382fa0782238c471027d14fe2b9852c8a67268c4b1861088df0164058445f8082320a1eac64b052f19bc7d641f98c2618547d64041807a27bc2378c8b008232140fc8c9110920a5c64441f98ac601042378c8b007a16dc3e781f908be322442d8533191a0c143bb882d10621f0c24e86d507aa199c32f8c6b17f614fc04084d51521158e020846f191600f464783f310aa1c8a0fcc1f90f9e16dc642804113de166c22f8c890a6620041b4837b05763ed415e800f08f6185c28484448a6701042378c8b10b632343e785b7190a27bc3a387410a8620b43ba87a90a66321a2a1c6cf0d92189a29fcc81190a27bc63f842707e9117e642803d13de) (ReplayFast.packedGroup 6 0x3c741a98fd71e7a38924cec0ef094e133c26c86350c8600b42298b591262269444c88f7126626544b987150a6219d436f87fd02b224bc4d1869f049e093412487f10fc62404235846d167e26743d482ed0ea2111475b801d0c9e3d2259fc0e9168611124cec80516b224bc4d188ad02b20144039893512ee265c46c8933132a25cc49889a51132240401686430a263c7459f80e51896183430786b90d5e1d84040885d022e03f41ab453183ce19b402b825f1e1e1e844ce86b9061e0b0c177880b05cd14b640c8ff2846f079c11b44db82b2111615f82c3058a0c3c1aa42b18e2a3c0a0fec4231d5903be11681fd0e2a18d43f880ef0562133c23d849109461d4c78185790b5616c42dc82d10cce1e940b2815908ee14345f4804b0b86076a158c22d0fe218d438a838908a6190c158850b089224c44d288f70b6203bc20f822d0fe218d40fe85310a4a14b426d84d90f8a00dc36f83f3088a0b4c16886751d82095c006818b053202ba158c22d0fe218d438a82b107131e9478142b181de107c31a81fd05623bfc02484448563114c32181fd0a1a1124499899512e608b43f886df0cea079c1c440ef845a1fc431a81fd0e2a190c229843d09ae133c26c849b0dbe0fcc30d866b0cea092428282b10a16112449889a511ee03bc3d2874d11160b4468c881881df190c2858449126626544b986df0cea14942968e1d01de194e01b82e7031604aa158c7f10c6a1c5432987a50e221d3417782b11fda16d2329c1e70c8614342248933132a25cc1c4ce1d200601545fb422d88a6190c116850b08921c540fe83890ca6125c24d84d9099e3f847f74f1183ce3c427f7c41f0c6a24c44d288f70e2a11140078fef0ffa1fb43fd81591fca0bbc29082c30b0e2ab4760832e9fcb24d44bb88d9125e268c463802f0272039479d8fe501fd3fbe31a87150f5a1b7c1f9877d0cd619d412482c303ce015418782369fc3114c321822d0a161124499899512e624c44d288f7125e268c4a4871503fa0e24329849709361364267850518a217fc7f087ed0ff63ed47f682ef0a420b0c2c3832f155a202475c4fed926a25dc46c892f1346231c017813901ca3cec0818fe585ae345a7f0c5050c6a142c38a84530f5a1d4c36f83f30f2e199c3be82d10cea09242a584751a3204f409c8045030620b6074812a845b1c540fe83890ca6125c24d84d9099e114c416822c9d4b0bbc07480371ffa04d2116c63b083e1c54222800b001e3fd475286df0fda1fec2c3822d155a143c09c880910662d92752c67503ce01541148bf781ca3fea416c63503fa3fdc38a83890ca6125c24d84d9099e190c2298505105a199c23a82131d4a113449a897711b23f843a98bf705a13f8638a87ed0ff61d247da8501057e0b5c79d4bf78dbe0fcc12b8674905b18d438a87ad145a1fb43fd8fb51fea161c1168aad0a1e20cc7354653887a107c32985b1094615ec23f84810a4e3fbc0748037003d194e3298fed1fc2143c3a5c2ef201d194e3328fe50e110e260fe87150c86114c3ce88050a1a11244998935132a25dc4b989970eca1d8416b86010c163edc35c84cf09b6126c24b82590c6a0e2423186530a4a15f42bf856b01de20b43a582bf0ffa1d240ac816517ed403e074900d806e04c2329c41f0c6a1c54222874b0016003c00687ed0ff602bc7fa865305850e262828388a0170ba42e75003806e204a0fec1fd17db1ed438a896f8c6a36120fec71503fa1b9e16886350ffa1d4a0fec71503fa119c234863b08c21b94373847b094616c42dc85b712de1ea45168f030ea21bec16982ed0d1e1a64722824b195925be20f90030e121a0410386511fa51b9e0fe84610c7611a4233841f0c86114c222800b00461b9c5f6870912de3914285851f03ce01542248bf1805e03946fc48a9915200225f6c1fd0c761c5437387a90ea20b1478187e3083e11140ac802300161184372846908ce190c22987fb12de142c2d885510892128c497858308fe268c0b2869f12022fc45f6824910be0d5a4b7c63b0e2a1ea43a882cd1e061f8c372841f0c8628b47f4896f1fa61abc327866d126f391411146e783fa107c31d8445001a002c2308467126e1c2437382070b721944251847f1fa524de40281fd02b21184372900b0b6224dc251866d0b02160c2b68ef9105e05945fa500b83fa107c31d84450046003c005846108d2119c38a8453201640347db866b1fa61b7c328874903f60afa806c64312e625c44ca89a5126623dc226802f102604c47608e451685402e40286e50e2a190c78187510fc61fb4166896f1f6e19b477c8e4507ce20bc804c4151bad25be4b9896f132a268c49989af089a00bc40983e70ab616fc4335005889a3a96013802f04530bbc75241fd845207f4267847b094616ac2d885b90b6e400c3d4855aa0071b944028e850a263f360748f93806e04b20fec22903f928b6401880905d21bea114c4d90cca40120fed0030ff61fb431a87e30e2a28b426b84db0936125c235846d03fa1ea43a882c5059a0b4c114866d1df23914419822305da193c3c642299f6a190c229855b0a16147c28b8449005e03942c3892f126224cc02c89a3134a2654480889912e608a435c8809155b0ba419382c2845309641148675069f0cbc775422d85de00dc0c3813483fb400c3f68a2d092e1fec24d8fb509b6)) (q (ReplayFast.packedGroup 6 0x23dc0ac83e70d3609243f1898492bb3dec226844b0c12142c51888968d9303bc4bb864b024a00b438a8453087a25743d4844b1e76142c25284210d9125a6039896900e925de2298125005a19142268f09132e24c447880510e2a03bc4ae8499092a133c26c84d71f2e3ccc31a866f0d361a7c3f187fb0fda09247da8159088a0b5c4c283e712ee0b9c3cb8513125e183c3b3498586a60d5c18782c5058125de16b864507ce3c3c1738513125e25d6307876a92bb24c445781250182257431d812500a203bc373866f02b23f4c03980750d7e25a6124895f890a1a7a4aec0c1126222bc02884870dce056403a49558c763a8a48cc1711d7d245e48c89169217246448548ef923223ba004c955001123b64aa88ec8c2325dc30846ed92ee1bb24a6c97712e922764ca889c924f26544a648cb932a232a491c9951325240e4d2898491e7269449348f1934a240a464c9a51191225e4d18896840b248c10248a592be2572308c9690c210816479820483cb23c40f24009914a002244ec89d0011225e44b80089fbb092412880550bfe08d27d1c00b1f453eae0058faa9df73f7444a4be997d21ea2517ca2f0315195e16b86568f271e4c13c44fb806e13ea352c6a50de53a6e74d88268f5b18d43d64b5d96ba13da373c7150dcd28b64028a2c98ff202c63f493b83ce24ea6b6c64b1ad91e3e074878e9c5719bc7154d198cda346206cc04901b1251e20f89469c3b190470e4ebf805e3afa0f4c2611df507960f281e89d871174761423383ce08ca11cc1e7047108d60f382348463079c1184f2b805a3caa7a1cf351e851c4e33d8712a03f015c2984aad81da2ab27e9c41f1fa5237e20f88de9257107c4954ebb84ba3aea21fc41f087d0fd620f83f48887107c2214441883e1102241c421090538c631b8e309907192c016881519062edc285851f05ae112c0b880e51272237408f501d85a21c543a84f438c960ba47a1501b85820afc18782d7076140663ed8830a02f09cc1338222a02b1c5416690138f761d42808c2e712a13fbe2e383ef03853fb6289811a9f2f1bcc3378f969fc3017c7754fdd9baa373c42d8dd89ec70f9c1d848998cde10f42678ff71132095c10984749e9b147c3c847138c96209c3894f43904e1e3279dc5b10b6e1e2a799c66f1e993c7633387c89e1f200c425842c9d5b0fbc1ab4189817e01ca092c0ef024a192c387849d1ada107c21e86e70312205464186f30aa23f720c4c0ef093a04943258d6d083e267421e87a9093e12840c489350c6a19bc38783e7082a28447878a0d0aa23ab43a84f0f908a216c50a86c3141d3ab600d864b0f221e2c15786d51dd60c444fe499d843226725fbc01902552f5631d8b738e1e28ce3d48f029267209c36c4245904e09fc36c41898c6a19bc21e87a90c961c3c413827f0f16091428b84731e061fb43fd89330b0e062459f4935843a087c23948f78c9600746b6481387c607821a7c8070ec504ce0248472824b1c54373863501de19bc38a8645093a128424f845302b2049420f8fd30a861974099864d0da6204c49a80e9006e0d3c519850d08ee112410c8213009224c400f897f1256269402780a303ce092c188825702ca23dc1188b73075e2e32519c0e914663a9c5abc7ed0ff6161a1a7c03701d2107c02c8187003e02bc21d80230d3e0a8c12b834e946711a420f8fd30cba056431a87150ea63c0c36f869d1d6e15543da84910542201c1f38ff102ca2f2a49ac45301de127c25086450cde1c5431a8125083e150c24e8fd302661b4c409864d0cba00bc28982d9089a24d44bb88d9132e3cec6a58be916ae11a43a8860f1d6e24bc02a8e449027056431a87151df2204c0f38055090a1b7c34f87ed0ff63ed449782e703160afc1ef82d30542095a497c02f01ca37e4226412588a603bc24e843d0c8a05642438813125e00dc07486350e2a128424f8ea717ee1fc43f687fb100e20c4092858714662f5402c8341003e0b4c024802497ef00dc07480ef093a10f438a87531e060b342aa86670f6a11cc1f3812d0432012402580a302fa105400f80c5137924be322802f0a260b64226892f126a268c4bb892511b2265c3a38d4b0c022d5a409cef900aa092c03c88ad134624bc2268449004e00bc285881297d31e5c3da88070ec92d5e3b587671006201c3cb86f30bda3d8a5a4c0e90ca52cfe022804b015d28be0728169030604dc08b47578cf61d5a4cec21b08e524ce00d80591e8522ce4bb88b29133086c10a8257145d1d5e13c8eea89b719340ff44638b862d2219cc02f1e7503be22980ef094e2d6426784d9126224d44d28977113223dc46c8339083e18ec230846308ca136c0288715126603a417782c3057e0c3c29886750e461a7c327875692671c540168ebf01ca05c45ab86750e460c9434f864f08561d5e1268eb689b718ec20f8b59126a25dc46c8933132a25cc49889a511ee226449789a31202014438a86430eae03a44ce86750e461b7c34f86510fc61ff412481fb09b526760748e1d133a14c23abc715005a3cec07282d705b22d5c19286750e460b0c3ab80191dd526761738f648f4305c4799453183ce1e8219cc71508a603bc5ac8933132a25cc49889a511ee226449789a3124a240425384d9099e00b432186350a6219d436f869f00a21f8c3fe824902b2267428284350672) (q (ReplayFast.packedGroup 6 0x2fc8915151805a1164225514f862a42da8a6c67b04ee3bf28a5c50b08a14526285855ea28f00b42285145860e10528a1c4551d9d450618a8277048144fe047913d9f320ed27b1c8091ec544ee28b851b0b0d44e601b805b04ea44de0c580b8a26b00bc287844ea267225c45651318c56115c2818c4aa23718ac88d512f88b216d2896c25904c20c54120512b924a10da894c50b0261449e41383fd105617a425588928b7b146c2de51258a161572891c16f01092ca6016889904be2ca2890cf09089d3f8e2858fe2a1e702ec05f90f2869f1e641a750cd8f32201c1f690cd0ec5447e49c88c30111447615380e0a237140c22b843484cb099405c51198fc61d4a88bc31b0581445612f8234a20f1904405825d1f0a441c11a511380ee44467a58234a21f0b9c161510d8c82202c76091071f09442e3cd870d05820b0c16282d70e7642d479649b38dc61bcc3cc87e5100e0f9c4d98764a2131c74418510791fe266a882c6e1209e0a02850c16b017e021263fc8f5131e1d9c3b2860b1006202c40390a10471287e177877d0ef61ddc2878a1f1c0631fc6b6510385ae0aea1dccfad0db6200c12c83b89eaf3d5c70e51019186266a87fc7030ff143f60b683ed076d43ee0b683ed076543e631a87a521ef1fc43aa50df8c96437a87ac4ab0bd2157a83dc62b0a06115c21a89250dd63dec4c4844f0c0e190c837879f20f543ce2f584f6a1e312ac2f68560a1df19d403090ed8912120a875c16d07ce1f945bb8bc90326161440050e982da2ddc5c8818f0135439e2428078a1cb05040b14fb984f23ee2871c4ab0bda157a870c0bb0109410e3f29042a1bf19bc76f50dd8c6e110a86dc2311a32096412d8e2aa1b315643be8560a1af121c7738746a19f192c413866f04fe1b8279cc45712623c244798997086a10c479c84851016433a86ad0af00b641ac75a50d38aee15e419950d185d61c5431a87230ea2196c5a186510487093412150cf900e3e5a866c99b122e0eca865d0b50e6943267858f2ca18f05f409550c5916e24b2861c17f05ce42e4860c013025542fe3158437125a1bac45b89890e761cd41a4834b00f142f63b3876105ae200c402880b080605fc19283da989300b422a8c49217711543a350b9864a42de33d82771dd542d648189909f3f18ac21b8f9f0e7942ce44c893108a142c6485898ca15f00dc4bf50ad916e254a855c8ad1172268a854c0510622092c12d80731e9608c2853c24900e5429601684550f29428e1a98909916a242203fc073049201fa850c2591da501fe37a807512d212140fc906309de0fcc2d6807ea13f0c94775509d8bd2426e38184f6a1333aec793830f0761031e47f80c6a12f02ec24284f2a12b18dc2468440a12702ec03950918c56140c22b84351f633ec42a5508f8cf60472846c4511ed2021a845c8af00e542261778f5aa10f12142785085817602224dac94d136914b628f852c832f17ac278418f832e15e40c750838f7a19a2840c62f0de219a2217c64308aa3124217507f85be0afa83ec03702fa02c283dc7e50e6941e616c816d023d41de3ea8593100141d67b48b58a0e709fc36e5071900230aa837c66f0c961bcc40a8faca0db22644c84f498cde3d22835c455143541a633786f3103a3eb2833c25902d202d2832cf0b089d26ce43189231365418e38185e909dd418613f80b4a0bf15dc2be852ea0bb20ac2f484f6a0b709fc82cc81d1da5415e40187970ec1415614e82888daf205436b50538aee15f429350518dfa09b436d504f8dc20a7c7d642458c960912641c45301de258401780e9005a0004013862b0a1210d449688b7124a3dec5a48c83093a121c754817d025604b4177850b20913aa60628ea89907258401780e9005a000c013862b0a1210d44928f7b0c8611242858c83209e34561778d14a09f18ac3868769209b016c825c31b04a2320633a8f2692c318ac2848435124a3dec226844b0c7e181c32186450a163cd4640895d00aa19ec028902092bb18ac2848435124a3dec22686451e6a1824303863f125a22a44ae80e301ca1e5c177896111ad40860278055204141263228448a08f190c5ac844d089200bc822c50b02fa2542821c3e7130941060b8903f8a3e40f617789509347014405f89a2a07710040f043c985820f2415f4f5380a202fc7a94f5985820c3c11c496b8c8600bc289896b089a3be478482d910163d62499c64b126540e640a86d885c30b8409550378b0e1c64280503584ea3baa605c901069904ee09d8c0a9267096412d8932a067190c5ac844d006e3452818c81509561e2a817c137020132063158509086a1bac4c482c711ae1cf43cb87e5190140b6302893aa05724e4461808ea053012c06f5027829a064a812c64b104e3d0c2aa871a92d7079c321866d12d61132811c64b0e2e207c3c5502184f23f7e18d8eea990718ac2848435125a22ac163810502aa3f7a518c331058528264058976934b188416149a382de021a3d0c02d0a261e824cac81d1115264e3f1873c92ef0b643b5489983ce19b444d41258d3e1a6c12487e306a903be0778977024a1b2620f8d6c824b03bc36484cf09b23ccc077812512ee1b2426784d9132614147fc8ff70c6a35b43378f970d3e2264389841507ce28224c9c64b00a200b438a84530f523d0c641895d120218d4373866f0d3e) (ReplayFast.packedGroup 6 0x3d5c3b551d19f0a3c2c8da51cf8e1a202c32189a10f3225cc49180e923061d828e6c63b07e90c5e38a8316a3971fd48e3c63b22f5470e4c7876a9e973d2c03c51bba37646f28dac50d236946ee048863702a6031422183f50042121424891bb04a2391433a80e11c66058453a51bb80aa387475488b712f53b8612886750d452de631b8b788be716542f945678ace46f20cbc0cf032d360601780e502da04dc0a98d8102020b5c4668f35230a470a2b3c0910c8600bc77091bb0a16143c2b391c721c52de633a8b78a38f039440491c92099159e8dd850f0a163b8401786430ace02428e2c31d0585159e09b816d01ca054c06291c50956471c16b86570df6186c40185672393079c02a8eb9115225ea8e3c13702da352c7c488e50abe16fc0dd51c593420fb44bc88ed037146ee7708091237646f21c4c70f0711470e18d82c2a38302cc00584428643161c190867d1dd546fe3d48560a37b18dc8b851bb805e190c17d89391ece23744b98bd1222f190c31b89a11da2103488b8eb92353094433a87f91d761a9288bc8031ed612ac2f6888e97a303945e84f6b86720eb475f49a190121b9475c86b504a22682770c0911016190c31b8ee09e5f46148254ee185b2144c01782fb1e1a24e4784870b0e1a23744cb87fd05a20ce45f4874c96f3016c12886a31e4e124424583208bc7092475d456780b609447b5438784ba19b469d4319a2de23f437188b521ce13ca18bc2d1222d07b63b5898f118d069616b817781d20b4415f41738e060fca048c09103063b8418c83fd20b640d40f38055213611543218c311b1e24bc100891b11c605cc2b3817681233b8418c83fd206a3b448dd818b0122468c8cb8269008e0384012870303da07bc1f983870702123c18b816081233b8481a83191da246ec7d1818b006e01541fe8f2f01221c0c0a980b100b2427427b84570bc605845398b79034a2ef2797c0c51e5d0246770903506323b448dd818b00aa416c33683fd01763cbc38180911dc240d418c8ed12376062c311c3fd2311024605d803700aa054c12c80910c4612148d4462380aa054c03a9113115a092447a869d07e608e4311848f061e007c1c280e702c13cbe22a8487232630c46c788af03523cba8ddc15301ca04dc8c288cd205e03fc28482c50e2a18d43a9502f81ca40ba8dbc4871d5146ce7a580729f47185c8d84f9384b24622770cee1227201540c5831920b63b4431b866d0c8646cc86e800f001a468c8cb8eb504b202ec7d186ff1f26142c8db84852226092434e861b0cd21ecc3de91b98a0e11646f651b78dfe0fcc34d82490c3608d433488f90f7a3d9c8dac45908913e4e0c58f92a36744e482d866d00aa062c0a990dd0042468c8cb825904d202ec0708703091a46a61f9824923513e8e007818b006e03247d1812aa3630c4c8874ee186323b8482d51af817603148304ee19dc2039418c903503ce015401788a9127246bc84dc5ef019e426a8d7c643005e113417d84590a16144c80551ad8f7e15828ccc15103b9444e02a9112a31b466403a4ee1805e04dc0a980e5206a18dc8c691850886144c46688d9001e03fc08d82c505ae3b828d5d197234602ec12c91a9a22201ca8d3c61b0c261c0c246869aa34b18ec22151a38016003405c4dfb8a0a37ea8c7c31305d2463a8d0c0ff233f0b143a84d7586260b446ba519d8f521e428ccc1012323232c458504780aa45ba777c055112e22b40394319a322060c1fd8eef219e0c648cc803705e6466c82391970162006402e805912c6148c290858702ba077c2f28f0508b22dd46ef50478176033c37285c108b2133449e8f7b208d466e179851f1efd466681a80552322060c1fd8eef219e19b40f3864301ca00bc004897905d20c4c1ed83d71006096435c5197801600340584bd58ffa2f528c8ceef232246561898f35221d464e5ba8ea8a32340d4777918ca31f3cd4161518d826e03940a99185119a03fc162918b85d245de1898f35057940d61288fba9ddf19148bb827f0cde40d477783fb030614548c4c31305ce0f5a8c1c50b0259145602a81e701ca00bc289828f0a293bbe8bb827f0c8a460c01b818b017202d4027800d01763bbc28590029ddf054c8c488ad131e0c4c173910f07c21c2c38a88031ddd4626337807300ea09242428b750dea1b6c309869e96eb2dd48c3c485090e11028c1d1770cde40d40178513230628bc8c288d8a30719148bb827f0626144c09b802f01ca19bc81a80b50176460c401918511b2265c08d918105ae0b4438a82bca30b079c02a9174a30704dc01780e50dba0f741f086f507c60b5c2e3811b1f1223940a981c2a3031e643868760a2ff3ad40069094a2ef45dc373517d8c6a45ee16891798e2a1d4a642cc851f6d324664880fea2ef191440287990e1a45dc4cb87610a16144c80151779df2079c02a8b4922eb039401786eca2e7115446b5171891a0fd28b7c66d0d6245b67d28234a21f03a4887516b8dc61a72830c18320c145a6892811e882f105c10b8418a2cf28046b651658cde1bcc7d6515996ae45642c3516388a245867858760a2bf25a437188689e1b3c34228515d830602d2686c4551a19456e1518256a2b3123c36f418980a2055c0c4503580b60c5481a5121a24223628abca1b1ad9258e01b82f312c545564948436a2a71efc111512380a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc83180bb0366202427986e310cd302e7608311049623d460551ab80fe239c0aa82c702be464e0628eaca10f02cc01080e09daf0c4402a824b121301cc484834c9d5b0f945d28bbf14ea0a9c183841291cf08ac03f8155058e44e4473862b0a12360446688cb0dd6241421b911b086a121422a824b20c61f947564d81820a038c32948e78456062c6c0827f2346239c84a4d818456062c89c807f02aa19b4473824b212a287e02a91aa91cf08ac0c59192845701fc0aa82c701ca04dc50f862b0a12233c07f8455119a232437588e7086e121411583e502da4762115ca1f0a1218ac03f82c701ca04dc0aa80ff119a1bac21b848511962414467845523e6418c77c87e507de079c1ab8351045645d250fc07f058e04dc072807f02aa1dbc1f2816d01fe232447381b9037a02ec06285bf091a13c23b7c0e51df2461446680fe8acf19d41878eea89b7079c3368532807309f401c84da8a43115c76b44ef88ae44d20cbc50f1f950246284911b086e17ac843407f943e01fc79a81970c9619bc37a8fad01220b443fe863511ee0afc3bb874c812301fc0cb8a1f0dea192c3378fad103e20948768f35012203a417782c3057e0c741b2836107e6123c2c3852103f902462b385090c5601fc0cb8a1f0dea192c3378fad103e2094876904d0122482c88d8437090a13cc27780cf0bba3ed46c041978dce0244826825d0cda287c03f8f350ace18ac2848197006e03a417782c3057e0c3c18f836506c20d643b790c7006e44a4903476f8e060fcc02a848504721dbc21b520790120fb4903851f0a4620cc41a52078a1236d20cbc5670a1218ac8268a1f241610dc24292072236065a903c5670a1218ac50f904d241610dc242809102da37ec9039062a417079c492920980aa47b2903c0911012481601780e5209a47ae32191c8943f01fc2b3809108aa26848f582d11e6a1ff431a88f70e9a0afc50f87a8a3db03940178896a3d701fc8f691eb0122159c03f89a10cde11543158509086a24948ef81e701ca00bc8108896a3db47b437349a188aa190c68a82d123b600bc7b68f6712e6268487c4d158c5614246258c51004e00bc28580e91a29480e3cb855ea403032c0688b42a0bb236c08f504585b20692434c25d1992375c14f828280ff21a4768917d10d24804337904d0ace02443158509208a426c82b905d20c602ec242815300aa01fc862d0c5086d415e28484570f36143488d813d1f61411638685670a1218ac90088690de63b443228455086a24944c7904523da10342f68fdb1efa415c44a51ed8ace14243158455086a24b445b904d236b01548db50458a1218ac22a8435124a3dec8da486990d21b9a7edc513006e03a40be91829e9f3f0421b4869a40219142b380910c5614244348999132e1bac21b8435090a115437a80cf09e526663868807069e460416b82d9208921a63cc870d0122201c900866f0c8a159c1f688690dea26641a7918105ae0b64285803701d204d40c68f4f057e0b0c18f8359106236ca7a7c61d23d9266690086f50e1a159c284862b0cde02444cb899913221bac7a78903086e2f4c39d8735090a03a416287e30d3613cc30b862f0c72032c0688fda90d30fb43cc870d0a1218ac40384550b8e10d446b892511e60b147c4898f13622f4c1a7918110d200dc07482d70a161b8c15f81350c3a1c740c688311f594806048904d0ace480437350ed8ce6017487652018c5647fe3868768906b142422b8dfe905f20d42bb882e91a7115c28288d3067147f60b4816d006e02c28fdc51f21e947e62d68832a3ef006c6b651f58cf63c1a8f9c457027a233a8f8cf73067147be5f48560a38f201c3ce87648acf159c8e349b7819201322b3c567136e46e28f5c03701d205f4177812aa373107c31b90de936f159c8ef89b7012219148f589b702fa03a401b8567083e024431b917f237204b4095851d21ba47c432391ef0f7a42028f8c0210046468c1368b42a3df19bc32386f10c4e47b68848faca3d71c348c282d90a26265c1a787671e5a1dac20687970bda200c768888ea3d31bcc44651e78cde18dc76886f313de1a6c3fc8249090a015403c51e5890a0fd28f1d18511b22f4a8f0c6770fd61f828efc31b0ead47460a9813d0a0e0402618c51f20611d5e02d8756936f18dc8b88637136e1ff48bd49b7818a054c31b85670cde107c0488c3121be408407489b71da21bcc4f7869b04a612448c9818702c2437401080e114e9464e31b8f2f0885457e3239080936f1c3406281530c6e0fb42e38799100e464c0b481bf11d623b445989b722bd464e32280371e5e464c456898f1fc704b47f1812a9e5f00848cb91a3053a038269ac05b04f202e2618c637083e437c5e9844311b200347974b798f5215722b3c56723a205f45bc917f207e05f4048845918620bbc79a80e905860afc69a8359072a363a8eec6630e11476e38782ef02ed205e40788170b0d47660de81b90b7e02ec27851d196f218dc8e88bd522e2475e09e84591679475610b80e0a3a318dc8e89170a3a705a48cb51d196f2159c01b91b9239f147c11451bba30611425bcc567237645fc5bc91c6a353202c3218e1d134246a28e3c7fd238d2de62b391bb02fa00dc5bc8f5781d2460a5bcc0910ace00dc8dd817d239e3b44386880b0c8603a48e8812d0256146428e82d716f2) (ReplayFast.packedGroup 6 0x239c04b81430496016c12486751e4e0c3c78382711c8a0564032863506a224047bd8fd30f6e110c31f82cd05a6008411186491fb60bea0a1c0e502b203141f2813702da06e40a180fe812f01fc125805b049219d4783827111ce3aec7228065058a0d2419f838d012e41f43dbc6751fa61c5431a8c0b21f21fc440582d90eaa1a743db886f05ee356a605c67502b218d437287510ea6110c1fa865b0ff61a3c010802304462e941858bc6812f01fc032824b11ce092433a8ebb00b63c1c1a4833f071a3f4c1628e450c6a032404b8c0b0192019438a8443001e008c15f8109060a1d42605c07f0496019438a82c5083e03a44bf82bf00464344177438d9c8a05640af80c5071a29fc53884170fe10e3620f80e1012e0874010897f082643a4074422b8a16480a048c355071a0d5a032c22b00ca10bc315807f21361f9406782c702b2302c337906101221bbc1f3892d12160d5a605c1590a121f9406782c71dba0f9c605805b0cea481c75a824901ca0d5c791cfff02093b760ac818311ce02d412c82750cda015411a88f911963602217d09b019e01fc8bf848d212a056427891970bd6073c0e4818302720f9c587406580fe0b1c032862b0a1210bc3378455086a24b445b88ab1db93b9e3228fdb089d3b7624381590dde3c8a217c0650a1218ac03f82c7090e056421b892d11560414001842e9c7f24a4392c45508690196773822b00fe18dc032872504f234d4072802f237219143868fdb05b226cc36e84431006468c3b5816920b934d601b817d1a691c9603f80650cde1bbc773920d02b218dc11581e700aa110c1fa848500f222b447a91ed046205f412c91a28ddf09241258fb880cb01fc0ac86371dce08ac0328e3f0dde141c22183f50016003c0108023090a1244245872502fa465c321812d025602ec285851f05ae01ec386880b238622b2392ce450cea016c03f81591dce08ac16380e50e4a03fc46388cd11963dec64688b3120a01ec321802f01760bec7b680b30162142c28984c104b206140bd81fd1e6a1ad42c3904310061fa41988f248e4b141c02d807f02b208ac1638edd207a1f9439287290bda43c42b0864510160b643de87bf0ec6088c4cb8271116602cc05d807aa07b016c1aa8357061e0f9c77585ed04e215843de91529dbb01fc0ac822b1202241c7bd890d116601ec32180bb05f602cc28585130222043c12c8edd21c51bbe71f806500fe056420f8ee704560b1c377817d01d242bc8cb80bb22aa231c4668f7b116601cc321800108a2142c7ed903ca2ab03a401b812b05ae0bbc40580e9006e0414002812d025601cc28582ef115a191438691c29317241448388cb1166041400280728ddf3b9c03f815900ca08ac16380e5020a231c46586ef1ef63234482898b22aa1f9432182fb0a16144c28790e2a2ab01fc163835506ae0e341c883e307ce483c39e86430c161ae271fc06500fe056431b8ee717833b0402a88fd116a103e8f2807880cb01fc31b8ee70492092c02d86751e4e3c1c032850708860fd40118491081d2e960b38164881f01fc115840f07c60f9c2f6832f02ca026e0ee809b03c5103e03f8159058e0cbc0b28bbf174a0ad618382d480cb01fc125805b049219d478382711e4e39140ac8637083e08ac163832f1c7e1f8c3f283470d3a1a8c37f849102ca0ad420790af00ca03944638104881f00840118223081e2f0271fcee700fe092c0ac82490cea3aec11582c7240e38fc0be9211118e1bbc646898b0c86484c35c85ff22a9484e4058397073a0bbc608521181d200dc0828003025a04ac28582d705de1914386880b1e1938fe03f8ee7058e08ac124824b0cea016c0ac920707ce0f8c78382711d76391431b841f01ca041446386ef1ef632344c580650042008c907873d0c16181c385870d0c4e19240178f6d0d661ae411184590dc6200c71f520f845601fc16385fd0bfe180439c8797005e3db435986b908b21b8c40185ed11250196072824900fe092c33a805b1e4e0cbc78381590c6e107c16384410922059415a897f005e3b9453a806513a6225a15ac2b51749481e02d8f27061e05641a88901120a2434465810501c6039401b817d23b304ac16b82ef2357202c84c506388aa312a773d0630a1218ac03f848702b2239c77c843700aa3b9a831c22b030618dc77c905704fe468c221505780fe239c0ac86370cda3e5650f84429b0304140728d809d5b008c8cb91a322b609d2473c24904963eea115c07f11ce3ab4906866f2356481c284862b07ca08ac0aa82c71e9a1f94837905720c6427424280bb086e3b5c496805b04f222dc7ca8f069e9b18ac1a889051252261c88d873d0e7e1c2c38687970c960bbc7a651558c161cf2756d1ab240e1424315807f11ce0f94115803702aa0b1c605805b0cea3914074920f1d5a45543f187e50e061a6c2428437125a22dc4558f22a2ab0f940aa835723b2241424291549d5b01fc115803711ce481c163815507ca302c02d8e4501d2483c33a91ab04923ab43f187e50e061a72907c15f07ca055416386190c72007c012821d05aa104c5cf4ead91ce01fc0aa9207058e0f94605805b0cea0924793830f02be14243158351120a24a421b806f1d59483618783110ead481e8d591bca3e71c0c34d51d987ca05541ab8905120e23c446588b3136204140838005027a)) (q (ReplayFast.packedGroup 6 0x1154377848700aa01e486b88ad11ea3f02364c38d00fe025c2c5920d0cde019431a86ef00aa3b9c0be86c90c8a261405d80b5232e09645ba8f4b0461261602a86351dae01cc16288ad11661c540748fdb120e261415f87e305ae1d343cb8c7e9dcf01540628edd9dae01cc16288b30e2a03a4483911913093ab64798ddf890a050c2184d5b802e35b2500c02f01ca0b642898ee7100e24e446e8917023e419c1d8438d812e0e3422a802f01ca162c337806500fe056437784870792016c13c8a0100f602ec05980b5002e05a46b68bfb8c8a0b642899121023d280604b838d00fe056433786ef090e0f247228455005e162c0328635115a22c47bd8929217610c42fe8505089e4054289906f21be0f9c20a8a008793079c1e4438d812e19bc032863500fe0564377838d081e016c13c91c0881f079c02a91ed115a103a1c6c07f012e19bc3778159083e00bc072858b00ca18d405d834304f20e346b682d90a26110c8d1816917f6047c1f388d91f2e22cc64bc48500f5162e04b80650c6a01fc13f858b006e44e40c580b9016a468c02780bb02b2239c03988ad116223d4494844321763f04639c30f0e2a443a433c15911ce01ea3aac155026e3fba2c5c097005e039403f815911ce46bc77c834383ce3bba0a1c5051f79025e433809700ca18d403f848702b22f0402d8e45028600dc0748d5b0b160f941f3817d01921fc405c82711bbe0d0c3aa82d3004a43523aac71505821d5411d87b508ba31ca1a1c715058a0d0c160875504761ed422e8c969bbf1fc433a87150c6a092434e86ff1db9356e01b807f02b202c40be815f018a29d22c5c14301d200dc03f809710ce121c0ac8bc11c8a162c5aec15902be038410e8047082627444bf414380fe025c433815900ca1c5431a814307ce1fc45ae88c71ef634363218d0c9717182c69d4b5d81ca3cdc6484143828601fc04b8867090e05645e0858b8cea056424384551bbe2f346c7859903a207545d2869316b9050e03f809710ce121c0ac8bc11c8a01940af83e502860b145c584170b152f06760805504963d2a433cb491df2219c04b4b8b8e2a26c631a892b8fe21d4a433c1e700fe121c0ac88e707930154084c07923da22b204bc0650c6a01fc20f83c91782016c33a8e45021200dc38a8fd301d242bc0108023012e0f941f3817d0fe202e449587b6812f107c5e0810901d242bc01180210cea01947e98715006e391402d83c90c6a01fc04b87e30f6e0b34433817d017224ae1388eb70cb63c0a433c15902be0314070841314e1162e3728d5b178d025e20f8bc1021203a48578023004219d40328fd30e2a00dc722805b0792025c03f81590c6a261448388f1116626c42c587f10f6e0b34433817d017202c413880bb1d6e01ec32c84850d35219e0ac815f08262f223dbc0e90e2a1d5415f865b1685162e40486e510ce218c2df85c10b1504265e08e450cea016c1e4809700fe056403286350f6e1c547e9892b0fc63ab416682d30886002c010810917160f9c797823b016602ec7ca88cd1e4b22cc7924f9581ca03fc79bcf0302721ed2797ce450cea016c783869d04e21bfc1114b8b9c8a019438a86751fa60b34169863508860424005838d00b601fc0ac8b8b0476468c0598bfb838a072c5df4109801e008408482c297170b4c16686751c8a016c31a803d1e0e1a7420a82710dfe110c010822292572f0433a806500fe056404b83c90f6e3f4c38a838d1c8a016c31a8bfb07ce1fc475682cd05a62e2c49584430016008408482c3088a08ec48380b3116602ec792d1e500f52e2e33a81591e4e1a8c5c5832f092205925fdc67500ca01fc0ac8fd30e2a0394722805b083e18d41ab8901120a241c48688cb116603fc22183f50272002c007802100461214248848b202a01ec08480bb058602c4059830f06620cbc0b4818504b2161c5fd83b51016145a3dbc3c900fe019431a82c51d5a1f8c3f883e70f6d3ab603291788f6f2f0433a806500fe3f4c38a82c51c8a016c1e4809702b218d43db824f1256110c79b82c1130a0afc0058021061e08ec48080b9021224340b482df10160eca495c07f02b2019431a800f01da1104495869902ca2f7a3dbc2c51c8a19d402d8f0704e21eda1c6c0e51c8a016c03f815900ca18d406283e5026e05b479281b904b20e3447487150fc6232c6484bc18792025c03f815900ca18d45e043c980fe019431a83c900b63eec72282751e4a060c75684429e4b110c00590868793025c03f815900aa0f2482b818b03060394062813700e6464407f4c0b81d20afa1e4c66d012e01fc0ac80650c6a0f240c18f948793019438a82c50886003c1e48f2e812f01fc0ac80650c6a092412588e70cea3ee46058037012e01fc125805b049219d4783827111ce39140ac80650c6a3ffc3f1869d0d4612445d28d5b0dfe40f40be8f25016140f603f815923253ffe6058037012e01fc125805b049219d4793830f11ce05641a88901121a3ffc0be80e923b13ffe03f824b00b6092433a8f0711ce3aec032838c981701fc12582490cea239c0ac80650c6a302c7dcc34707ce1fc43518491174a2f7a605c07f11ce092c02d82490cea3c1c1388e4502b2019431a8c0b0fc61a743518491174a356c37f87150886008476e4f258e2a032476eceb70ea5356e03f8709043e10545df4c0b80fe) (q (ReplayFast.packedGroup 6 0x80c2478bdf13a60c940b28a45155b3cd45564bdf891e12140128b8b00a23cfc2f5867502b200ac072889d051e22c4498807500f2114405d90f30492144c84e868f174a2f6c5ef87e510a21ea45ee4a458bd60094004867502b20144242848f1eea24a444e860313a628ec21b8ba50a121a4c34c86970e2a050c0e88a4510b228127bac675004a0144458897300ea01e405d90f3049242743718241100a3d2e12c86b497170564028802b01ca057c7a989d318e5002602881e700123b621a1c24b06852e1e0128051040600ac0728b8707f63d2c2f58f75062a19d41288f27225a00643218b8b117a023c0448169017607827bac02500a2079c12f866d113a30cc4b990f30dc63d9632186b29e9700940288ee71e7f039422b8a191ff52e1e0128051005603940a980bf1ea61e1c45e8b87113a00643048b8a9e6f0f4c1614f218f52157a777c02b1ea622f47ae8c0c9dcf080c8de4edd85ae3f5276cc05104be19b412582349daf19d46f6c315192309447934c81849245ba63fc5051bd9305e09c80e5119a236408d82d705760b0c16289d50e292f4e07280ff182e045a3eec2d70585080e01287dd17a6080c63f4009801223f263fc02b01ca0144060848702b226fc899807484072f4c3ee8025017600ac0728051090e056403a88ad1172225c04481e713a628a412c8675064a16641018eea986731cc0444bd398661f74012802b01ca01440608487137e227445891b700ee0fec1248bd298e7227445e4b87970e015c18a8c80986702ec3ee802500560394028848701ba0fec5e9824904a201dc0f3913297a71f74243802500a200ac0728b8700322f4c456898300ea05448c783131aea0e141bf862b0a121c344c94bd39172225c04481e70cea44b23eec0250056039402880c10fba05645e989bf113a22c445e807500e602245ba8249049619d46194bd382b218dc012802b18e62d745e94c73804a3af4010844297a703040288985115a22e4044825904be19d478349858182014431b807500e612145ba824b004219d4774869e8fbb00940608051005603944c289bf113a22f447c80890fba096412f8fc4930b00940608051005603945008643170e00645c588bd130a02225c5cf6705f6144c8c74b878baa022445e889d03ce412a5aec00d08852806060824904a23af412f866d00422dd488949d581ca141c79f437f858a0c4c1bf498584b2097c18a86750481249e32180c100a2022445e88bb1e8a3d9c44e88af12f22d64306807509661aca411c25f22591e1e028824904a201cc12f866d2221175612c825f062a08fa2e2c03704fe44da2c5c0e502723b622a3c50b0c9640c2279c4ef187e1482217c3b7076a0b5c7b241b985b2144c8f74097805e0b647f6407f817603148ae402580fe056404b80250dea19bc03281b900b6391413c8f070db6093c30e864d0c8e10bc01b80b3019648040748eb7057d10be03f809703723be4012866f0dea09e436d861d0eae1b743ed88031c56191418790ed09e6033c2178a0109ed13ce16c83e502da3dd45e941b9812e01fc2a381b907ca0f9c84d41b980fe00942a3920d012e1bd433786ef0372015403286350b1602ec279848500f222cc483834d06a61c5416291188b17015431a8edc8a8f025c01286f500fe19bc37781b9006e0154876806520b609fc867818b0dba468c05c80b5104620a484a801900b202ec067915900e63a9c458813d0b8a141422b850d124e151a0dcc0e5005e0f2484b8342804b01fc0ac81b9006e025c87680650c6a01fc2c5805b227219d475a83e50f0e1c0c3f88ee30dbe09241278485091a123c012909d09ee02c48fe813d0b7e17540c381bd012a23a447588cb11663c84648402580b63ad40af80cb004a03a44ea90ae8f0f01fc04b81b90b16016c75a815f22720f947228419177d162e0dc80370c86025c032807f0cda092c02a858b03160e3447e88b500e601e405d8485016a02c4279825904d20064371870322de20143c3438d80aa092c63982368373025c07286430372033c217838d0d2617ac09c850509de2344080469389e21a4c27b438d80ca025c1c68ef90372426c21780cf0cea016c32190ed1d763c9c18789850e1e0cbc1988a0109e2123c5ae81390f5244ec2af4a018bca28025aec70f01ca18d42478a0109ee1a3c64888c71ef613bc5194a018bd617642778fb51fc92616404807f07ce033c32182d90a2628047b184571222244c2f58923129a13dc3b586e3171506e603f8065012e0e3477c8e450cea016c31a83e5026e05b40af86c9037a06e42df80bb09e213dc3818693101210647938bcb16ee16ec81346c982da04dc07288e511d23e244658bd31d7e03fc38787a9233d0e36321809700fe0e342c5c25d049601547608bc111fa121445a8073017613cc3718703101245ba1c6c097071a033c0c180b504b219b40f380e500fe239c02a8235081f23e4017889c871b04dc072809700ca18d403f88e702be1c540179185081e0f241a188cd090a02ec8178c9109e6109c3488b86812f01fc0ac838d006e162c04b807f0d92016c72282791a6a02cc1f280e916b91b261c6803700fe025c2c5920d0cde019436483e507ce05f48378f970dde0154322848500f222b447a898f046e08c4305825907360e4c3b580b90032460a364c07f012e162c906866f0d92) (ReplayFast.packedGroup 6 0x15d42ab85550cce1e5c4be887901de320c74284691a9e25ac43386e509561c343b088030d5a1aa47508ce511ce09d402a82349a9f107c3cb8a9f09561b944048d4e953f1c3454f486790f2320c2348e8501de199c2aa855712fa190c22984491ece25cc7848997126222bc3cb896b0dca12dc26184ab0e1a1d8440188671d4121e62ab855510f2391a742c6670e1212ac321845308923c244cb87970f6a1c343b0880b0dc615542ab897d1ece25cc641846912d71e5c4b584ab0e1a1d9c3b082d710063a144428fe5030625b404f83de9fcb03840628a6715ea06d45614e8596c239f407080c515ed39f616b81831efe043462a496b883e1c2473e8b610b8e25ac8c08d4f8d5e3a1433587730eda334e31b862692d7060c62a8805233604341748d4e90f3199c2aa855712fa21e457180c509863924384888510de12ac4b6880b1c9d21e62aa8b4d0cce25f4321845308923c244cb87970176012c070847310f21b943da84ab0e1a1d9c3b082d710163dfc0c1810d188121e631b8e3b0c8611247bd893d1c921324384886f090a1ed425588791c9e3a8c3868e4d10163eac398896a92fb20ec7f242698c86114c22489391186155410c8269005a3f945948ebd053a097c13086750d5509a6321845308923c244cb8f7b127a15543cb826901760334153829d12fa1ed4255870d0ece1d8416b880310160f7c04e8e490d5a334a134c99d0c86114c2248f6712e63c244cb85570aaa09a40628fef0dca392473e84b91c4e3914245866d09461abc0c2880920753fbe3cb87b509561044386896d153f202c3b042698aaa1e5c5718af701de1b9472284ab1c3a1c3413487610d5a2a7a7f6c64308a611247b389731ef624f437287090e820aac7f28e450cda1abc404896d018a25f27f2c4a701822b8a7e2c63f0c82323a7e1c3fb07b5229e45388fc9f7b09241184fb9a2a200b488f4f958c8a3c327bac64b0f210ad60f582b497f700bc5fd4f3f8b06129262dc261011530de62d8c3d096230da779c8cb117930c630b861318613b9e12d80570469291633786f7148931fe40e83fd1da247a2299c6450a6525562838954987f190c5ac8f550d712e2e5ac8a199eaa1ad2145c28b040e0a1a493c025028a2864016826100a22ca445d85751e6a249c17780e905860c3c298831a924f00b41308b2913423d144bc88bd1eba039488b8153124d2866012802d028a098450c8b2980a23bca50cc8bd1e8a3d9c4bc91430c6e46a2500c31b1f8526160ac80bf02be29da4adc317063618ac8854693809e015c82544f1917223940dd431984462d0c16582be85c330fc5ac429188ae141462542038c42186c179851f233905163218203004a256c0bf8a0114320b840608291233617ac27881e103b616642018165100a051c0a283190cea1a4c7934291930a0a42170ca1902b22804101895b02fe00945c382e1049203a41738ef102552866500820312b605fc0128051052200b41fd8a2916b22864498828f01c625846ba4a2988aa115c2f581e09403080c4ad817f004a01440168643017628040ac8b8701d20b9c7bf812b0a163bc42288249211624c2500c95b07f602ec101817f004a00b43218f75140219d4128912c92b70a440128153017e28a453a8ad102be11544ad4a29804a0a4405f8153040603744ad815f170e3f5c38a850917ad256e101895b01d235d24adc025017e0a440a9878700a2080c3158509005a190c8d880e905ce465431086170e163bd4594912d21fe02243cc895a930b115c63f42e182b20094028802d0c86080c53a807302be22b40bf8f7b13090a460128637052203048b8429185c20a440ac80250c86080c5c38a7502be05fc33a8637004a280412c824702ca12441fa4a0180a200b404488bd1ece261617384510bab142c4a842e185220564012802d0c86080c05d8b8705c224c445d84511d3e142c80842e18cea02ec0ac802500a222bc4c28073064a4254124800d1e4d0a4631b917105c20094016820301822e2c568845b0baa0fec0bf81d914ca2afc0a882fd027e1e1c0548a93123a0a441f845d58182014431b81530f0e29d450085d52329280631b83150cea38cc7938161001a237a2eac25f0cda02247a291b112f2188451442e1804a01440168643040602ec7738a01212a38c4007800d0baa022445e8f6708a20b840bf918285c3008431b80d704360b8431091b0940302ec0128051005a190c1018a0101ba0fec0bf8f75062a19d4793912d0026006479f4f93917a3d9c2284f75817601440f3825f1866038c173918902560a740fa82849dcf02ec0128051005a190c1018b8b212a002c007800d00423b9c0bf85d51e7f022445e8f672375175612f82510ba93b9e05d813d02a6035c3c3829d0baa2caa5c5c02500a200b4321820323ae3cac1fd817f1272230c7c9808886330564012805104be092c18c8ed8970f014412591b31db10b86010848d05c2035c1558a4585461a7a4c2c0c100a2429c4c24a358bde0782170c0d3001e008c0bf80d505c128a63208fb70d663b448b549bb864a0b142154203804a3b9c5c3815900a2080c5c586431e7e17ac52284f101762f7c50c89bb1452352451a4bdf80a200ac072889d112e0a3c49788b1117a231c4988075010e1144213810f02012916773802500a23cfc3218b8717160394015800902b2)))) (q (q (ReplayFast.packedGroup 6 0x16d475241d18216024c0d1866708ee012464185ab0b7e1e5c2299151094a3dec23d894912aa15120d1c0930cce068c0d6c04b08ed068e049843d083e042c049866708ee086410e8ae3035a384425d8e4911061c240d141ad969a2b8c049866708ee087420f810b08a610e409e81ad047e1f24782870f0b5e31041008d410ef6189c6b6868103a108fe71d879710f6221c43888830f4a39346d48e4f0c8a163c3e682fd0526112449c8f091186265c11f86dd07ba0e5c1c88d410ece35e438582af0ea50f7612c83f720c209dc48d802d00ae174404785a7101908fe3e6880b0fce15941fb41ad8a0e38ea0d1c7c90f9635b2085c09302160f74049866708ee012c08585c10b8603bc0d184c3097208fc23d85071cce21bc44281ad03c236d42dc84a512da02b41cd8cdc8acb24844d443dd969a14f471d4269809611e211fcb410a7a386a0dac5871f6a3fd20d6cb650a7a39aa0d1ca670a7a2bba085ce650126391c28380ee8127024c2ab85550216068c06180dd15e9068e2aa85570126068c57a810b16be012c88e8dc10342314c04e8e4683470314085c2690126155c2aa86670f2e114c72380ef190611a40d181b5021612ac3d881ac821737045af8a550c8a1c3422489391e12265c3b0876710060b5c100839718a63dfc0c1802f021608fc02b88a8836b199c2aa8557012609a472380ef190611a40d18e65061606b443e840d1cfe1ccc33786370d3a0ad468d41ad8aaa024c2ab826914ae2d7c33387c30cde18dc32586270eda1dc44b58d4d0402314a0d1ce4714ae2d7c35f86bb0d8e1b0c6728e810de6068c18587c30c6e189c3b88d4d04020eac62981cb0306030457a41a38d8e33943618e811b820e6c35d88411cfe068c57a82ab0b9a07741ee869106d23ba43778ca4834702ec060896c812715542298093034609a40da8565009636a457181ad0b4212e472488591c221a3c72645658cce11cc0da82690346024c2aa84531b5206b472485a10aca03047748ae28acb36a451c841f0f2e21642b2866f0c6e393435e86910d1e189c64d8e111d461db4034800d0c8a0be449785c48b4306b43798e48835b1e5c43087b50956191438684491e12265c3b381ad0ec106d60d180930aaa2d340da8da88acb393c4268da883a31b9472441a3812615542298269034607443da887310fa221436e81f904b20a6c2b282791c7639343998d131d8a0dac0f582568acb00b41ddcecf12720cf64618b2883a3024c2aa81d105520a9c72484c315c50746333830b03461f0c3228269012615543cb845303a200b47678e3b1e12265c19e8415100e2fa48b1870b20890cf65a685c7067a080462081c701f62f6219ec5c707f60c2c3e187971a821d941dd83c5078220fc6bc86dd1c9a1d243488d13067a326a0e8c1a30b8e09a404985550f2e114c17c83fb20c207440ac8bd885f3201c0db829582fa3f320dbc645005e0b6422781a99e161d920d1c5550f52353c13491b881271554333845301de09a40d1809303520c2c0db84ab10f225f20dbc30b0f2e19143e1870d0892100c44289391e12230c4cb87670ec20b5c16c83ad075625440be81810116129426184b908f6389a0d4c1a304d203bc2aa879708a606a425586450e1a112478489970ece1d840db84c30aca06b62d0839705f20a540d683f6836f12ac322870d0f2e1d84401876705ae06dc1cb8f7f005e08fc379805516c239f410080c1211908fe13b8866836f1bcc6e141a9812603bc2aa866708a606a432287c308920c247848997230221341638d00835303bc43c81a3190611a413485570aaa08fc0d48169036e0772344c76d0c4d08fe0d1855703c606de0498c83083e09a407785570aaa199c31b86890eda150a049c1a304d2320c2ab8453012602ec0db81e102d203044b6817d01ca2fec8dc41b7834603bc6e3840c8127068c641846904d203bc2ab85550cce114c0db887901260c2c356409381262b0c35481e2812706a40b481dd01b6027c04986a9166e36d465f80fd1a020ddc1b1803d1ac2089c11f46a990c2216435486c316c2399c74180fd06f63472354c859109a39ac3548b6501fa0dec69041a98352218442685cd18b21b0c62a45cd81b602720d4c1a9166d06de3cb84ab081a191438684491e12265c3b38761036e159659b820103522b0a100c2d702d204344a841b78b420e5c10081ad9236247c2e888a5101a15942e641a99b6a308c0e280fb1785068e641846901de15543cb84530b8e12ac322870d08923c244cb87670ec206dc0d68a0b223a06a40d181b5151106de2e381b3036e130c59b888516c106b664184690aaa06b4533911d03532cdc0d48a79163d06b664184690aaa068c0da81ad223a2a266118a7981ba02720d6c1ad036a068c2e38a89158629e4442814115ee12dc56d849102c5282e2e380c514ce2bbc0da8ac310fa0ff457d83a1156e06b4399835d06b22ea2344c64b0cde171c3f286a90b36200438b8f5b2372320c2398fad0dc2012c34481e107a20f9c50586269b8f09a4333830b0f8646e42aa8d4f9906142471d497d882a40924b5c66f08a63eb436c80ad04b200b45948f69089521e61348667042e2674356c7c323711aa6743884d1b8d09a635686a90aae15543338fed04d1219e19283d88d5b1aa438282688d53190c22984491ece25cc78489971262) (ReplayFast.packedGroup 6 0x174c2f485ed070621dc43688370b021f6c3ec84a309260f94280870d0a461da439687311cbd148e3868e431c821c9c3b4850184a211e602d8f26870701742a885e90bda177c1c1443b8a1236fa1c1c80b07063fc47e680c502c2054c540809d17c10e0e405870d0267114c27f405d8aa2114c2e985e90bda177c23c805d0706163c09984fd0a02127c7f881fd0b0e0c7c38e91e0826710ec29180e9006e04b48b28ed30c3e19740998a2a8a471914229802f0a26113c49888f303a110ee229843b09fb039427e443b88a6140420f8037025a19bc37986371da63b44515843b0d35140607180e909fb19140178513089e3dcc83c43b9809211cc21d43838aa2163c2f684530705017623c855108a6174c2f485ed0bbe21d443b886d102a01741c1c02d1d9e24e446189a280bb2054408880309fa114c38684ff1fe200dc074813103fa161c210849f00ba19e4241801f090a012421d847303a2198432e892d0772189c45b830f056603141c144ff8c8a00bc28982d920ca1daa27ec16902da3f3223cc5570aa217b41f2852310ee21b42f9920d08f205a40b6895105ae13f223cc5570bda0f94291887710da17cc90685010aa2204440a88751006174c2f485df0b7e170c34084ff066614a433d84788a0335a46af87291acd13fe0c9849f0b0e140427f81fc8d033fc40a685131ac117ce291886d10ee17b41f285570ba617a40b785c31036160c25284928b8730a461087291855037e06f829d05561b72291c5e90bda148c06183e50be6320c4ce85c320522afa2f9c5ed0a4617a422986810be60924354c6371d891a060b780c307ca16fc43f866f0d02055c47281be8be717a42f685230de617ca340cf7b11723b3c045864b04b21b622f9c02d215617ca291c5ed07ca17a49068523111222042e285c30d02055c163834c8d03241c45985f38cde18dc34d8157018a325a2e1c9350b85171633786ee8b87267420945238aa217b41f285570ba6177c291858f8c963cd481845238a46163c90684fd0b8637146b3851305721f547f885010666127c13c8ed28b87170c3ac8dbf1ad61cbc1578d068b8736d46b0872f055e34022c7c6fb1a6634bc3ac8d2a8a470b5c29186fa8a5321dc43686cf0925148e16c900e89fb13f46dd8dbd1a52357c39582af19fd13f627e8dd91ad234c439782af1a0913f639987291a06359c1578d2e8927369c6d787291b6111e622986db04b20ee41f283b5122224547b3892311da11e424980c302aa06fa249c70d04f219143b1876b0a263fc41998d5f0e5235a223cc2d705b203a4767900c87731b6c12c845307720b5c16c80e9026200dc0618ecf1ed2022a1dcc6db04b2114c1dc8911122624a47b388fb03a23b3c13c863720423ef44f741d188a6267a01fc613007d068e16881198e2a1d3a085c2a307e5028627e85250e1d024e22987970cce024c08581a3014204e40e881ad0a52087402484930b7e16a42a6894912963e2446485230b1e046424285c308f1148e3e585a70a7d124e04980a10272068c24985c1169d124e04980a10272042c0d184930a45170e2828fb10861163e09c858f0b4f14145a5458f809204e44aa8b4a8a53024c333847683b3237c0b2411981ca04e444381d902d2045c01581190a471e942838b4a88f316a4072813902a2165408080ff0be2141c162887b0c761e943e28528823305a40c182d9023109960a88159081a07720e8c0a101ca024c09c866703a2068c3cb84530b863efc4a4894f1296254c7c488b3119223bc60682650176012c23c815301c247440dd829d0c7605a48d180b91d46013c2428ea884cb024c132810a8143024c08580a1035a099609e85c302a603145348a610b5217ca0d6c0930cce06b211ec97b0d710286049823f0cce042c0e881a30f2e114c11e877d0a4611dc21e8049009609948a88f7b129202842df85450a0e14fc3d2426582fa2fdc05840a18eea1df407480a1025508f6049843d0b4e18ec2c78093047e199c0e881a308a6171407482d105a608f4305826508ee3b3c0248931003e3a8c457804f0ba312142e6c159018201d2132c0e902fa04ac0ac85cd12fe016c1328049168517361888055049608dc50f88fd1d4622d4873423d8b4e17140d18093047e163c31d874305a203a433381d10b9a0b5c09582c3030205f40bc85d11fa61f7c1998c8f047a202c41b826119b517463cb84530c7e3b3c016893922c6230c1d58b288b9b03a431d8093047e199c0e8879708a6173430d863f0ece11dc4cb820b00923c244598651003e3a8c767804f090a1bbc0ac80788b9b3f4c2e68997129a19bc70e87228b9b19143b345c58b4e024c08585c51e3a1c5431d87530fea21ec43e87f31816049c0ee834102c9171618287151815169e04986670f8e168610e84768b1f199c04981d10af705fc2b2c2e7105914fe31d8f051d45124e29f849287ef0a6405943dd80ae19b47a382388527202c576423f887a107a0e8c04508ed02860b480a1005a454449c88c3164102860be818b0b86007c05080c515622a841d58b028347042c04986670f2e114c0778c8308ee107c10e804500921f1c3be81a303a216d47b78fca83a303a47fe812a8347107c2d884a50af6120429380e9003d042e04986670f2e114c08585bf034603bc6418477083e087402487c703a2141c2a289491ef6)) (q (ReplayFast.packedGroup 6 0x394399817100a200b401485bf117a23a40e089ad0bd507060b8813707da02fc0e0474380e6062406085ea8e673d743d046798c8a144c22745df809e015c8a741158bbe1c3c3d481150bd605ac32580290b7e02fc33c878b1eea209c16b83ed026e3de46a345df822a17ac0b580290b7e177c401882707da02fc3974731a2463e6487e472f81ca04dc0a981c111d223bc46589b91d9240bc07f873310c91c6e1f6841720e119e608a85eb0b7e142c2f6c0bf02d604dc0a9889f1819177e08a85eb0052177c2a9864b1e6a3d0c3c682df0cde1bd42f686d88bbf19bc08a85df0f6217ac32580290e3619e4370471b822a177c3d885eb0c9600a426e86d90cf30ca42f6c16b07da063c2f48137162917a614d841a8bbf192c79a878a8ba73cd47ba45a58f521692278cbf31cee03ec5b540df8096037a08ac1150653209c3258f430aa61c6a0ddc1e700ae225a08ac02d02e206ec2eb811523720ca4278452d895e46e2278c66f0c963b6c2108455094a455a08ac115037600b4014855702e219bc32584f11e6a114c337864b0a5a320c20f8cd28a5b05c4337852d0c4e18a43ca86368a5b107c2848a3689e303bc31a870f1e063b6c51b89e30ffa03ec0e781c907ce2efa08ac1bb0bae19bc325802d022a13c407786350e1e2724313411582e2039401681150a16045c46c88a3164104560b880e50c9600b427887a90c6a1c3c7ba82d7022a23644518be3191e108420f84a520d513c60b88329a37218ac2848e3f117a2c82122c051010d06ee0168f53026e05ac06185bf11722394018c153037500a62df85ed0bd200a4018866f0de60ca4255852d048a1c4c63f8137005605ac061805702aa13c47b0432980620ca401685e90bda00a42e985df05ce030c379866f103a16fc0a9861f00a225a44568f7b1172450c5948e9f04b20f7c82c86790949177e2898eee865300c4379866f005220742e985ed0bbe09fc82d86450e4e1b6424f861d06523ed432980e5026e00bc28982fb126224e447888dd023628bc16b83df07c20afc1f183fd11020c3c16281551f923b12395c0eb1d4d1c9e30986150db11c960a98f8e8ddf142c224844b0c8a00bc28f42058c6e3a8a018c5e9040a00a42f685bf00621bbc06184a7005a05142298b5912723dec461893d099a1b8c31b87f904be2ca2377c0310bd2081401485d30dde154422990350c86079c02a892f20051bbe1f5814480631bbc2f68155005217a40af8b49018a129c01846ef8bda04dc1028bed0bd21bbc31b802f0bda04dc072815517da0b1c2f482050052174c39284531eda24c446480fe8e4b051435384408ddf05541638021004603140af8b0d14c2475416a420597da142431580290bd217b42ef86ef040a030c39383fd1da21c9418a82510cea0e1471981608e4b22e412f87248e4f081428486e88e4b022c356816b095614b2374c0dd1309081610288c70dd23be2102c5090c56081481a86e90ddf249439246e99ef61ab42558d0d0a591ab6315870d0c82136a102c2c702aa3602032c4a308f60fd2014c02917d901763fa81a2805317a42f685bf005218ac2848455086a23cc49f80c5090e131a014c065040a00a402e85e90bda19bc31b80c502a61ab490682c70dde0d3479289068d5b17b402e81530bd2031431b80650de6081401485bf0ff2479c4f781e700aa22b4459825504a647b44758037037e03a40b4812d0256154c4a382eb05ba00848af82228c5b0d6c34e40658bd2174c02e820500ca128c2c0847b0c5a0b2233cc889110217ca32ac0c5177a4474539462d8c86142422a8d15101620dc6ff44af8c56142439243eb89460fa623d82c98c6e0fd2102c5bf0bda17a401482048467228c475420582de030c01689a3117223940a981be83cb079c02b8c32805317b41f28ed1005100c606e8a74805317b402e85d30bd2177c2df8233095e031403283e907d60f941f1866f0de6187c34d86791d8a1fe424286450492079c02a815323c63aa445688b1116e22cc45a8f7b11ea232c4a288eb0052132c26386550dd2260434081bb03ca00c4228850b1f9a3fc404e816114ed00c60018031020a0b2410241e581fa03d444e8031040a18b40f2468187320e3c11846798956205444644af82de030c06e84af032a05042c184a502a629d2257ca87150a129422a86790de617ca119c05d095e16fc2f685e90ba601941f280c5094611fc23d86430c3e1a6c35185010dc60924128839b072219b43598fa50465187e314863708aa121c45090ba8a031a6c35186e30492094412e9046895f17b41f285e90707129c493405d8bd217b4229805d0706098483a808c8927184c30b878a870715442f485d30aae01741c184af092617b437d82d70c86114c28045f3891614a2249c87510ee21b42498c8309463fa423d85298c6e1a6a257c5ed08a6154402e83830c8612bc280c5010e9512be2ef85ed0ba6114c2a8805d070612bc29485830aae0b5c1ca86fb10da403c2c7c193026e2c745938729164914a61f286430a5200bc2268f6712e6163c1cb8eb92099163e32185008a533fc481b45238e32161a280c02f089a24e446e8d4a895f01742a883830bd2155c2e985ed0b02203c38b84a3095e1bec3c586130a4614041f287eb063e1f82291c88911020c0c3f0831f08260a8434e45018fd2124a1c1c05d0aae) (q (ReplayFast.packedGroup 6 0x2414494852c87e30f9c3f2816d02ae105c1f8859508b7058c2c281410e350fc63f28bc920ee2ed21f4c34307bf02a48ef837780aa079c19480290b7e46148f688eb124a14b42f58153026e0bc21b8c0e5058e05647918eec868700a43d4870f0c961e2c2d68827027e46e47ba82d7068617ac0fe80a916f203bc4ce8371008a012c373841502b20f9c1bb81c908de05921bbc9d11ad90dc6387899d08e619843a882d1055e10541f3920d13fa437a1a1c0a9005e07f401485f7093a00942758343032605343ab81e700aa45d446c8d4a868704dc1a1413f805215c42f085930b2a064c0b6813f03450b6e38786350ea10a362128487142e379c26286351086150c6f54201806e05a423e91fc83fb02a401482010bd6177424e80250aa2155c27584e103fa070c3cc837703632d8c57c8e2900de067c0d881ab194e315c6e28beb21ca0dc2100c21f043a02a401483e907be114c2a8855708e60a340fe8fdb0f320be45b1818305b6315c1008d5087bf0fa4054802907e20a3422d850b237219143cc870d0a320f7c8b18027005e03a416e812a87bf200c403827f05b60ffc1ef45198c8a146222dc55d0f2e1ec418583050c8a3f6c386845b0a33060c0be82d9100e00bc786445b8c8a3f3401791631006201c13f83de87e3121c0548455004a127c1f485e1084a378428481c287d3087410b80a9005216fc06280e107d200942d585f70b220fc422a8487159d0fc6062861f07e90fa610b821d01c2031410f80a9005215442ab847303fa0a343cc8af906ef144c01b80e905ba04c21a1c0b504fe17a41f6816d16290c8631a8f02851b18ec80a41fd8422087c10e82171e6a0bb47ba41c38c6a40520e0c7e51b2e35743ea8800822b3cd43c58f5b0f5e0bb207ac4551a2903ce16b912881530a3400980a90bd600b401485bf02a607f485c80a90bd6054c01485bf005a0a3400981fd06420fbc05f811500a207040e181bf02d2005c1a1824b01e603d4173898b12a20d5c2a987e30fca00fc7a441c191d622cc0e0807283fb02fc02881fd11ca23ac45c88b3224601cc12c825b049247d2146c0a90bba14ac2f5802d005216fc02880bf02a60a340b781fd11ca23ac45c88b3224601cc12c825b049219ec783824100be0c6c0b08195027d0a3605485eb02a602fc0288115005216fc190828d11d622cc039824904961aaa190c321015217ac0a980bf022a00a433786f5062646c43c7861706ee0dac1bc869b09ce29f453f885714e10c8633782fd03ce02a42f58153017e014408a802d0dea0c84456889701c635d4173832923621c3477a86170d3e1a74242848d0fc614247cf43219f4625a217ec67b22810a360a983ef037e05a42b241fd87da05bc0df41d381d214640fe413f87da055420b8b7681ef125424140f18e2a147c3d487de815300b42df84c70151037e28f8d5b11ee04b2054c0df022a00b401483e900a203043e685e101ee161407889bf15a229943ca845b015103c607b85850b0215f408a802907d21f342eb85e10182014406f802d039a075c07881d301d240fc322813f051e225c6198931115a0964228850b23062544005801305ce1d0c12d8320827f03a40f38a0521860cc41c789fe81ef00a408a83e90f9a175c0608051005a04fc0e681d701e203dc0e9c08713c231ca07bc051005a03a481f864501ee142c228893112720a3c46181e7140a2ca41cc90c281ef40fc0748951025a0b9c01a8ee510623ba436e40f183a603c458880f7169503c60e980f501e22f5a09fc11500520fa43e685e10182014406f802d137e2b44532845b0e8a1e54054c1c903aa05945438abf05fa04fc054891d051a30cc07a8ae0851b0e6414683f08e8b04542f080290f2a07540ad8147157e2ad41f3833706762aac57588010e8a443a3e6c0c101ba054c53a859502c215e42fb43e981be16ac1f484a48f8b1c341a740df822a00b4229855101be16ac64184a508f6014406086371d46002c007812d026205a404388bd1ece3b3c17740df8aae114c016802901be1f143e687d88fbf0bbc7ba47d98b7e014406089bf14ca2b84574879501ea07541478abf127e217426645d385de174a3e6c02d0b7e131c02580bb08a600b42df8ebd01b63ba414e866f0c6e1b6c34f863f090a3ddc22647c58052030c2fb859501ba1e565328ae101f629d206fc5570aa204542d785d70b5a030c06f8ae3150e2ba4576816f0eb2209c7f9479385ce3aaa263c455090e0304263893d12823dec494844d0bfa42ea2f6c4850409070612590b8822b1e4c2df87950bda17ac24381c1022a1c543158509086e24947bd874e8f2b144c08a4793805a04540e087930c2e110c00680e5022a00b43a787c51272079c46e87a121711e4e01485510aae144c3e28a590f321c523bdc4530cf108ce0a68198806308cc018474380a22dd42e641c1822a00b40e0877b11621e4c3a187c503ce1e548a7403182d604dc05f80308f8b01440728df90e9d1d0e02881590e851e560e08115005a006400680611dba014407280290b7e1914289874f0bda24c478485eb0bae23cc1478997094a180c3078767147242ec3cc855123491e4e3bd88bd038201440728115005a16fc12485130e9e17b449885eb051e03040f383250f2619ec12046ab84ee19ec355477b822a3d9c3a7c6450e67144c17d41c1822a) (ReplayFast.packedGroup 6 0x5bc01483ed01520984295822f03560bc441788330e1e147c2c085850f9e065401f8791095a0b8c60085e9183d0bc6073852b0bd600a405481b1032a050440483ed05e2039c29585eb005202a40d881950282202413080f319c62e6c1a1c0fb165d06ae01480a9101217ac1f680e704c214ac3d487bb105e06c40ca814105e2106c2f482a7165e2e6c0d58aa885e32cec6df80fb179508be07385eb015214ac014818f036220bc419870f0f9e080e3d48320836305bc40483ed04c230b460480f38bd20a6c104828881cf06c401480a901ce175c1a180f30f52163c2ee852b0bd6080c28b822f106604dc01480a910120fb45b78b3b16da213c20b87fd16e1080e10181b101ce175c1a180f30f521c3c2c785dd0a5617ac05480290b7e08bc41984930ea20b4409b81550d920bc2117c5810b0a07f2101c5eb01ce06c40b68029015220241f680f306861ea438785730a5615f42bf8ff51066064c11786fb08b630b2073c0f306861ea42eb85dd0a5614b428f89630406039c00c8497090514b607983430f521c3c29685ea8bc311848e6452d82a604dc07286351df2461446691a0868703cc1a1852d05d115ce27584df004914b60d885d70bd602a4014816d07da20242b9852c8baf138426880248ae716fc05d872e8a5b00a429580a90bd606c429681930b0a20cc0a4814110120fb41a1858f01e615cc6d28acd00da2f2a2b9c303082e15cc20d45c396762b340d58bca8b1f13a426e80248a5b0d0c0d880f30a5617ac05480290a5a009426f84dd10120fb40b6858f184e30b43bb883318521f3c4278c2a8b1f0c0c20b845b083608bc2b9c2a11e6a0fcc2b3c36f06be0b02296c029015220242f583ed036205b41a1852b0aae13ac26b80b508b6170c0758c2c88b70c0c2f44343836203cc29585eb015200a41a1816d08b600942a885570df620cc2c287cf0b1d116e29684d709a200a41a185eb036205b407985dd0a563cd422d856703262c5c58c89c71a922c722b3c0ed2389116e0b687e5082e055422d90ea8a5b15cc0d844398fb620ca1a1c1b10bd604dc1a1862b036203cc07285090a36233c22984388a370b1416391768873009426884dd0362039405480290206231c455898d0872183c8f6851580aa3be221cc64309b6053c39e4343836217ac2309095001e054c77a876e845f00547d34201887e0fd4010863c836303cc21c40eb8f9e20ca073c96305e6039c07586fb1042161a0c5c18b1875053e3f187e5027f09441f940f38bd602a401485bf0c82201409f87990e1a06c401b80e90ca60fb40a7918101e61d8a0a7c997131e25344d78eb910ca1f94826413f815200a42f5814f122604fc3a78f6712e60804320880505b243f475c90fb04b2016c2b34201827e00bc3a7818792620a3c77c413f829e244c466813f004a13448e6871509be137424b80a9005220142ee852b0bd600dc074872b0ca620bc1f68201045e02bc0b48187085e161c12e867d06530cc4775422f80b207f2100c3ed0e2a0964217901b058a0b3416885e902aa36946cc8acd084e067c083414f827e009426884dd092e02a401488050c82177429585eb1e1225343a780e90e5607f43298059030e3ae4197831702be053a0fec6350b0e2d5c338869a827f135c27484e10aae154429585eb027e07f47f8872b068507f62898137169904fe0548029100a19043cc870d027e06c628991610e9d04fe2ab80a9005220145a4882f1cc102a601480a9027e19140fe85eb0bba127401285510aae13ac23084e109d20ca428a87990e1a18ac0d88513006e2d2407483ed040204c416b834f219a265c4cd830f122e1d5c1db81e7045e184228ac3290e2a145448086e70c6a1eb42e283ef02ae1d443f182c506ad145638a8f7b121a1d3c01b8b4901d20fb4100813105ae0ecc187920d1f0111f613c805b01650d0e8768b570f590ca6401880720e507f60fe83290bc2175c054813f0e9e00a4072802f126224e447888dd051e19ec3ab827900b63c1c8ef908f06620cbc187824907ce0564403809710620d340b280fd17cd0ca609f80a903fa144c017864500520314228893911de1d5428a91de851f079c02a828d81ca0a3a0fec13f03fa02a401480e90ca60a34062815306520fb440385f70ade16544188bcb06862a02146c0a901d2194c01b813f0c8a00a40be8fcd025615442a98025051a26644cb86eb095e18dc221800d0042008c28c9081168609b423e451982fa00dc32386d3168611f606680ae851b02a40be8fcd0aa200942a9803701d204ac2f08029027e194c4038715051a107c31d859f203a0fd47818543055e1714906869918f90a360548551004a127c2a980290b7e11543778f1705190ca628e8328827f02a409f84398a3e1d2a1efc51f05290dde3138feb08e610e21a1c2a708350ca62d78fcc85b7012c070413f8686154c1bb82db05a204fc054920d065104fe09f80a90b8a0d0c2a9837705b60b14014832907ce05648c28907069904fe05483430aa200942a98377093e146c3ab83df027e0fc6198832f22750f7e05483430aa200942a983770eae1c3c24f832b065a44ec2c9832086ef0ca405483770eae0c3c1ef83430aa2009424f802907e20cc419785e1227511be02d8fde87d3060c7d44343868602a4014832907d21f941f3920d07e217ac163815906a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c6418ad6869318ac21a86eb131223cc4a5892d116e1c34286879b06910fae323862f191d0d2e21a892d116e00a403c80730dea0d2a1e3c24f16850d2e24280bb06690d261e387350e7602ec1a4834b00e50f1e3cd870d0a06151485f85bf090a1bd427a43c3805a11542438b29117a24a47b384330bfa11321dec0d308da01321c1c3f11e4d0bce32586f320710a1622b883884eb107c31e8ede845b192c33b881f22090686017867883171f9439a870d1e85042e01483ff03c1039e02b866d222902ce00c83251dd619fc33e8fb48153397404ac6650e1100c6336828f12e21aba014c029012a02cc1424029812a02cc01285ab015200a401886e50b7e121c32184a308aa0bcc78d856d10d6039c49e802f0bee17fc646919b10121aba073c4870dca21ac26285ff190902ce0738259012a02a401480310b7e114c2a880b30cda0974085807f0dca190c266893d1ef632342268fb7005e062a085c0e7015202cc12e805503ce15442298095006200a42d58c830946190c23484670ada11ec2fb86371d4624bc7d540b381ce096404a8031015200a405985ab045a320c25184670b0215b423d867f078614a4400846e8167025402d80e704b200c4054802903420f0c05940e19f363c1a059c04508a61b942df864308e602cc00580270bda3c6a059c0b9016616bc0e685f701c2164c2c8810a808b011402580b28343114c054802900621b942df84670cba1994179886b147e24f433a85ff0c5632347db8eda81cf06841de838304ea039c2334275815200a42ab8551145a114c04a803107861b9432186b501e6335c4b982751ece20bc8024383877a068404a8031015200a42d5822d1906128c23385810ada11ec33f83c3070614a21e1ce450e110efe02d818304ea02ba1dec3bd01cf02a401480310dca16fc22a82f310d624f42ff8c8d01cd0ef604a82848707200482641a1812a02a401480310dca16fc3368055034208d432186b312f2250c179832d08a60a161428024865b131403784cc85e7121c22a84c4850b16ac01883eb015108be017828c83571ff419041a191fe25ec073c0a9005200c43728f64812b068401880a900521b942df80510182025424284cb1f1a173204ac09501ce0b220d0c0e700620e0c05441918b5612a204ac03108aa02520a4c69f07e6200431a40f38dca39746458cda81cf114c04ac031015200a437285bf16b23dec49e80c1099900c605485eb01ce03cc0a480950062114c26b8b59005a24e44618051017e021c53281a1157d00c605480f308b606ac073852b0bd6064411780e7005a185c0c880f30bd616fc8d880311ea508be0a280bf045e1a7c0a98786845f19cc25641918bd6039c05f85eb00520fbc05480f30292025422d89bd157a2aec6a48ac0829313ac26f8144812b00a405480f30356116c2ee80950c3a188430b8625078a3cc204ac0e70bd603cc04a83bf078614ac161910f0292064204ac22f012a0a6c07983bd07820f1c054845b0356039c2ee85eb00520cb41428675078a02fc20e83f904a21a7c309862f05e61e3440287991611107620e83e1860e0af21e2c6170d361a7c3e8880106e50cb61178095053603cc1e083c70152116c0d585eb0052083410481f7083a0cb41e286170d360dcc34f43c5805202542f5820903ee083411780f307820f1c05480e705e61e344028799017e2c22196c0e70a5602a401486210ce60bcc3c688050f3212b473042f38052154c3e18f5a845f025414d80f304b202a422d81ab01ce17ac0148635045e0a14104841d0ffa31dc36f836b0c421d4a117c635015203cc22d81ab01ce17ac33a8051017e1b7c34f87fd04920624456814f91720c5204ac0a901ce025412f814f01e606ac2f58029045e0cb41e283e1100a1ea4179816b180a210c60343e1981205ac173432d8c6a039c02b80a904be19b4079845b0356177429583e110060cb411a824907e61a7c3f686210ce63ed4161432d81ce02a447f897b048d0c56016808885e3015c12f802d011d091e12f866d0c861ae2117c0a901e6116c0d580e70bd600a4187901f11ea2404117835b18ed08be31a822f0dbe0fcc3108e97060e1eec3a6422f861e0f8c3f1815704960d4a04ac14f015203cc22d83e30356039c2f58095061e0c5433a86350dbe1a7c3f181570492428c0c44095829e025405480f308b606ac33a86de812b19d407985dd0a5617ac01482471dd609040308373012a3a5c31a83072025053e05480f308b606ac07385dd0bd600a4178825f029e0cac33a822e86570c541968800845f09041b988011d2e1f3c117424786563f820a7c25f07e6053c33a8251017e055c53f824702c50bc607385dd0bd600a4241816b05e2124c2c2880106ea02fc0a98a6c85e3039c2f5848302d60bc4249c0bf015203cc0d5802915462a9c427883d154a2aa42a983c512a10bc605480f308b6039c2ee85eb05e20dcc0b180bf02ae29b222dc4e109a20512178c0e70bd600a405485dd01e6120c0b582f1151a2a6c22d880106ea01c4536445b8f9e1f5455483e1100a0bca178c0e7017e17aa117c30307c106ae27484dd028903ce07385dd0a5617ac054802904c205bc0d582f110661f6c2c287cf032a08bc079845b090702fc541445b89be3002117c19502de0fb41308c2b17fe1f94145825102c20e120d5c0e70bd6) (ReplayFast.packedGroup 6 0xa9c662886110ae33a467a8f83005106c610d8217100e1f0c3cc8aa519de33dc15385b7198a20c442b87cf19e9052e10d82170db6192c3e1879919b1017e33a814b04ce017c500416781aa1024156405f899e093433a814b04ce09040d887db1e0e017c00d80191e021bdc72284e704860b842db86cf09aa20c476f8d6d0d2a059c3f2817103322a2a170c26704821f6c78380190db6192c41885bb0b6604b410b820705c1090e273824d0cea052c133824103621f6c7838061003239140288f0104861bdc39584250c6e46e441885bb0b6e16cc3228159174a110c4e98bd908a624bc8c1472b8d0a17b436d44e7849a19d40a58267048206c43ed8f0700be0f9c03086f71c8a0fcc34f81490c2618dc2b4859b0b261b6c64184a509f20a9c06a815702de06545bb44cf849a19d40a58267048206c43ed86f71c8a02ec05f80c1055a1024267869f0292184c2f287df0db5133e12686750296099c72280bf0dee02ec15684090182085c107848f02b22e94267869d0c6a1f9416a82c71761133e0a58e450182123c05f824d04ce1bdc05d82ad081219d412081b10fb63c1c5d2801b0d2a437c41885d90b76076a170c51305ee0b640b88c128363093433a814b04ce3c1c02f80610482090c37b8e450db21b74393863f0c961a7c34e880709ce133c06082e109a206c2364cc870051139e0a5867504ce2802267c7d50b2e200407784cf084a110a267c0ef09aa126424689c515aa161c22b872b02b22f7a170c24d0cea052c13382410dee1c9c34e87d50d3e165c36c864b100e1b74783805f00c2391405d8081017e03041568499099e12342048587100205645d28b7d179e066422b872a8363093433a814b04ce1bdc393869d0d3e165c36c864b100e3c1c02f87430e361cbc0b287fc8297391410d82611012139c3a280bb05c21f640a580f303620a6c66d41b19c8a13dc2298b8b1cae21846d9414b8e8a1f6417084e71012391413087bb0b7206c43f586c90fce052c2048dd710b637423f5c2e11c8a1eec2dc81b10e8a02ec27388128fd318d47a046c985c239143dd85b903621d1405d84e70d9210240f046c98f7615dc2b482e11012391413086c910021f9467c829b1bb91b263dd84e70d9215a42bb8675049a1d143ec814905c239142d8880904c203bc3f487a90b82123422b8d99053633323f4c21b042e1f242ac47bb8e8a1f643dd414b8e8a1f6417084e710123914130814b053633b442d8cf282970f9c3a287d905c2139c404814b10b6375a3f3cddb053633da38dc21b042e1f0c3cc871a8fbf13e4237869e8fb3391406087068f770b843a280bb09ce20247228261049a19d43dd87750fa3129c256848909f21f3664184608f7718d434f87ad88f612b23bac21b042e1e7c3e5871b9d263a3c67b88610536376a170ce450e361dd414f87450176139c12686751c8a1eb441987cf0d3a0fcc06086290c6e121427b845305c210ca3d6c775053e0a6c41784e70b6616ec78a87770f5a1ebe60f8c4310c231123d6ce450f2b05c44a84775905e1d1405d84e71c8a09841268675048203043ed8707106616ec2db84f509ee12347fb904118011d1627388091c8a098412686750e861d1412087db106616dc66a8f1315391d1613088090e860a7414d829f083a1f3c41985bb0b6e2afc1f683e703be0da4543838f15691d0e3a1829d05360a7c1ff8acc8e8733b455482ab054e33cc4308cc889cf20247228261049a19d401487430e8a1dbc31a877515520aac34f8cf30dca139a3bac24d0cea0a7414f8b070d3e1b943a5476f8436085c3e5879f16120a7467b47438052093433a821b042e16b441987430ade1f3c12085f1053e1a741f9863509a2141c3e5879f1c811d16404824d0cea391405f80c10bca1c1c3a5876f07e61d140a4829b0faa09023b7c029049a391410d821701821d2c63b87558f961e7c71c806f19611d2e014848d09a2138422b8df68e8b20241f38dd70dca117c6d984d100de36923a1c7db23f11cbe637806b17351b264048e4504c2093433a814b0536090467687db19aa16dc41946ab8b7616e436e4167842e083c6b68f3505de0b5415f414b849a19d472283e70d9230940b3814b029a3c9a0b3c3e71c8a19d412686c9184a1aac37b81668d93086c10c8217041e1b2480b88091ba236ac38dc5b71066160425646c982de330478383af010201846d58dd1158a16dc25280d482cf0f9c72281670d56099c15681c502b22f12355c3e71012374441785bb106606643ed87d71c4a358a0b3c3e7082e055c6448bc50496391433a816f02ce30940ca856902c519fe33783330faa1f6c393869c8cf3051c0b2428d851a22ea330c5810aee129436e46118db2096c33d45f78b7212942c181988bdb15a42b684a48bd717c401445dd8a0e47322c8cc95097e2a5a2bfc25f07b9155e12f909e8aa70b1c4ea44a98b6e20dc2c084a88aa311fc2408eea8a5b1ed4295c0290ac113ae79d84a28927031424944e98f6a0ac20d1c7b50345137e0b88c5a89af016c783811d04b234ea262c02f09923c5c7b6449382a601ea04bc0e5005e1d3c4988939051e237404b8ef8890701d40be826488df320c31b445b8b6620c43ba441d883a2b1456388551595107620e886110b22c1220ecafd10ae2c021ffcb0310c22c1a1fcc2610116230435a43f1897a)) (q (ReplayFast.packedGroup 6 0x30b40d381e0836b02b487684f709ea3ed451580d9058105ee01e805f05162024383821b042e0fb44308859085a362474a838f07161ffc3f787fd18ca355c3e18185015a05ec3b8877d21da06d205cc1f904a61c1c02f803d04da16ec05c83ed0486059a05cc05f007a1c1c0fc825304da16dc2dd882f04ba02e42738cc3053a13d479a82c1091a125416844e780be00f438381f904a609b42dd85b7017220bc12e885b10aa139c79a82c305821ddc177837b198a30a414e816d03bd02e612e80150032148c0b38bff02de02e2291c019002a0a7414580b089cf30ac6ec8d69073e1ddc698426d905e163441982e10fd21f5c3e783f3090a09b443088590a1239da136c26d092b14246dc426d8c56216c42a8dd90eee0b0c28480e9044f482c21b41f9807a017c0a5829907ce12520a5c31107ce09744048cc91966051e8698438807b017c10d8219042e081c33786f7029609b401e80d1093a38ac36e86db016a184c35588310fb61f3c34e869b13da0a842eb83e7062235946b188551ad100f602f86f7029609b40a38253007a0a9c20482270292171c33787e909ce270c0fc8afe89cf051c01e80c50811089e0a485c7018a2bf454a8aa1109e089c580835f157100f6337814704a61bdc3f4814b04da017c15680bb019a171c1f6803d0292372c5068cc1044e358c0fc8dcd109e3bec1b48153178907e613686f70cde086c10b87c30c961b6436d876d0c3e150a0a4c0290bf615a42fc4147829609b437b805f07ce05240a3824b007a0a8c34c84e7083a07e46e58dd5097e1f946d680ef1b25139e014815b1e32128436e41f9883a130c2608d911b9e36ac3f280ee828f052402f8311029609b437b841705420a9c29181f904962a3c33f814d028e076a0fcc2a70542052402f814b04da1bdc27384c304960c443378c9f18f6164464180ef0cfe18dc248858503f1139e0a5826d0292105c153852305421bdc02f824b195213042734523839e056c25080b489cf017c188814b04da1bdc337824b192631e464e867f190603bc2c285710c6e07e6400869c8293017c18883e7029609b437b866f09ce0a8415383f30d3e07e430986370e4e1b6c3e78c83029211542c98d711566130c6b744e78dee086c10c824b007a0a8c2918ac7157a12dc2598ac509ce2aea291c21b0432148c6cf84b9096a372c2738d928a47086c10c84c3098212ec6ce8d8d09cf11dc014415b9e0a00a20a5c14b07ce017c12d815b054e0a74151824b18d5056e02f814b07ce056c270c29b05321256125845e83f30fcc3ea83330ae205220adc05f02960c441f3825b00ae1bdc337815b055a2a64124823111ea24040fc8cbb00da0d4c3f187e50dbd07e637b8cc313e2086c10b86990d2e331c86f8855109e330466287c90051056e02f814b0622096c37b82a1049631a433f814702b22dfa0a5c66f04a61bdc3f4805f04b6052c14e829b02b603040fc8803100e192c827822d005216ac2f88f050ffe0fca116c22d1092212c562422d95fa213456341f985360a7437b81f9045a1d0c36a8ae710c22b92116c29d0436085c014879f0f961dbc36a8ae883f32b3436a8abe83633c64014415b82960a6c14e866f04a61bdc3f4805f04b60b840d88c830daa125424c86d3005a07e411680290fbe123c2738743017e13840208a151bae374403588551796056c6ee44e18a46218442c8a5f195a3a5403587ef0d2a13845fa452394ba32ac746806b10ae2fbc748815b82b61fbc34a85870e32189a273c66f099e139c4208397109a212c6a98e8b14b61dc434a862689cf19bc02084e7141a372c41e8dcf0d2a437a273c83f1092283c5638dd5017e01ac3f78695178e1386313815b0a45133e78784cf1ba621246e644cf908a210c6e5422d8436085c3cf87cb08ae3654707884b1c1507e6403871b0c8a44c401441b18cde1bdc12982e10fd2017c12d81b11f5a07e4325869f100e1c6c01484e1106906c633782530dee1fa4170862b02960a6c14e805f04b6015c0f3821b042e081c0d8822d104a133c3e5876d08b600a401684f709ea114c2428489091e10cc49288b9112e448c07181e31fea3e42267c1b100be052c33782530dee1fa4170862b053a139c3cf84ce89cf06c433786f704a60b840a5829d0fd2017c27385071fee115c6fe44e78c56133e01484f709ea114c2428433124a133c26ac51f0ba5133e02b81e723d90b8624686370d3d090e14d829d03c106c60a5829b053a19bc12986f70fd2086c10b87c30e1a1e640d88daf048620c42dd85ad03c1090e3f487db0f9e1a741f983810c6e121416285091f3e215c73a41b1817e0fb4564414b8cde094c37b87e900be096c0a5816702de090c0d886dd0db6184c325869d0f321f3c60382678b7620c20d8c3ed017e05bc02f825b00ae1bdc33781e7036231c4016864b117a228c36c891310063cd421780e31139090e1f6816f04b6015c10d82170f86192c01686d92246200c3b68777117644fc18782c3051e03a20a5c66f04a61bdc3f4805f04b6086c10b80c1029606c432586d90b6e099c121876d0f9600a417089f70c3e189a170c66f0dee1b642e3840905c2218442c89f919e2189c34a8637090e333a170c9f11986150c25e846f1971099e3cf802904ce0a9c20485c71541099e1338cc110b6330a133c85f10ba339a121caa519de) (q (ReplayFast.packedGroup 6 0x395442b87e506b236aa0fcc5c70b8221542618861056e40fa0d6c1710466278c62188551dbe1a54623404383ea06d41038043044e07e441885850f9e06b40ca829d10aa130c43082b795d6072c6d8429d9caa215c6d581c7169e2f6c07d8e3c835b0a740fc88310f9e1f5c3378803005a191415b850b08a23c244cb91810c6a0db442d8855098612f472f8aeb035a37d21b6ca3d1af6189c1d186d119a90ade01681f910621f5c3378803007a0a8451e8d7b074633543688627098e18da0fcc66f100600f42dd85b3005a0a741508d7b07460e3c4a88cd51b5607cc1408303082a094479380e903f10a86322866f10b612f44a88b5b05ae3c244cb87630e161c3431a80e905d604b41608017006a189c3238eb6853b00b462184c3097a0a661228f6916b5089e0b882270b7616cc2898c40844f05c441885850f9e066462388551885010e0fa81b51006081c3ed88310b7616cc021817105b200f462187af18222154181841506be311a021c485007a020c72389510182010c5724083805a0c3c43084bd12a22d6c16b8931127222bc48b83b10766096c04185cd063507d60da8207007a39440fa8299044e1f6c41885bb0b6604bc72480c115ce010e06d8043056e460a14cc1710a26311472485bb20be20c2113c645005a171c1138c450b7620c43e78e5b10b236b40e5826d81822b9a113cd7d007a0e8c1c7839f19ae36b46a2830303e6105414080e9062e1c341a79101165107d61038e510b8206d401e864b03d2335c36582270a3e192c51f8edf05de174c07486390c5e1ec409881f5006a088a121cf3505de03a41614227836a20940b88c45033215c42c18425237106d610381b5044e397440383d4844f00f414b864b0c8e201c72b885b10aa21847308e631b660c2c3e184150ff9081e014815b036206be2d481af036b20243728e5c835f0f540b3c8070a1a393a0a6c5b90949052e0a6819305dd051e71788491c7103ce3e4879d1bb503ae2e38149198103462db84a481730f9c1f687cf06fa20c42dd81de8157349402fce7901fa2db201ec21b040e017c01e880904ba02e437280d1029603ac0a3829d05360a7c1458b0710d2297c1f6818518ca0e541c78d571b120adc07985ab014a02ac746801f097e0ee470640f384ba20240794147807a202402f825d017203440a580eb0dca086c1038cf30e821a3c4348cf910b233b42d585af028d052e0688167007a02e4372805f04ba20240a58c6f19e63344155806f1551052e0688167007a02e43728809053a0a7c5838e3500de32b2075c21b0d4e03ca068c03d017203ac41985810946017c01e80d101d620cc3e7816707e60a7c05c821b0e82052c2c686a30c6e0864239892682cf00f402f821b0432085c10389ed05420a640a540eb81a200f405c86e500be09742dd85b7028e03ac14e8299193e2b9c0378e14828f00f405c86e500be0974404821b02cd034601e80b90dca017c12e8809043603442dd85b7028e059e3a0829f0556052c05a892708a62e2a0a3c0d10b6e16ec05c81b1007a20bc372805f04ba03ac14d8c451b5a3c541ca87771a8903ae3728cd681a302e40d8803d08721634419856f0b021f3c06880eb05321a74212863681d700f405c86e500be097465a8ce719e20c442e388590812330a068c03d10661f3c3eb85810ade163405c81b1105e017c12e821b0e820a7c34580d1084a107c31387730946336442f8cd481a333044f88cc70c4e21443b98cc4817300f402f8707017200a40688253028e16b441980eb0ade0fcc2fa85d70516059a0a3c0b9007a20243a580d104a602e4014870700be00f412e88090436085c63b87550edd034602f83e709c20342075c5ad01d5034602f8311017200f412e880902960a8420b85d9049631a421c8c6e81731c1c02f803d04ba202405c829b054203443a18ced18de33cc42a8cf904960a6c2048375035e2e6a068c0b9054e0a8414d870700be00f412e81470812089c06881b518d9089e21c85bb0b6e02d405f816f1505034605c8147081200f441782a705420a6c383805f04ba3cd40da8aa101a2123c0358243172506d64178f35036a0fcc247822704870db41a08160844f054c5ca8855173106d64178f3510121fbc1b7856710660af400a801901d216ec16b80af005e1cc20a3c0b905420a6c02f803d04ba0c440a3824b18d105ee3e7880101dd02e601e880900be02e40bd83e7062237440a38d6282f702e4383805f007a0974404825301a21214246817b051606d46e88e8d07da215c74887fd0eea1c6c3158509044e0f7a0dac03d00be097438380b904a605ec14580d1091a121440482430936163432187e91d7218ac4b989290369090e01e87070172094c068848d0486163441987e90f9e14246db8e711cd9090e01e805f04ba1c1c05c825302f60a2c14e85bb0b66148c0f083ed184a47f40b681f9802604b20bdccc107da059a068c2530e0e017c01e825d10120fcc0bd87ef106616ec2db84f501a20a7406a816f180506d62848436817302e4187805f007a0974404866d00aa08e447f897b0c863ae20d3c8551bb905ee3a180bb04a61c1c63b84f509f21dd43e640b983f2094c383805f007a0974404821b042e02e43a180bb055a0a2c0bd8dd7142a216c42a8ddb1bba1ffc3f787fd0f863cd40d381b5030a06cc59d41a78176) (ReplayFast.packedGroup 6 0x48e28f81ac8103010c06f84a70d8600b4403864501021e6438691630a1614340148123028e16e4252847b02f638e474784b109720a620bdc02d0086037c40380810e1a19143cc9163094e1b0c2858123028e16e4252847b0f860c140bd8c8301d218dc751800b026105ee0168043100e020438686450f32458c28680290799051e3cc8c670f860c144a84123805a1c3432288070f32458c28680290a1605a44a882d7069e265c7848b5b08a63a642af4081894e1b1c35d86c30d7e1b8c0778635028e048c7e98455228633347bd8081127a121c26441478b7212942108f30824718d407784a70d8e1b0c6048c3904b611548e68b5d016d037e02184a70d8e1b0c35f802d02e217dc06f88070c8a144c16c8c0913d63c3412d870b0e1a1c8a06fc5f702e2129c06f91b90c56429206fc0ef1ada107c22a89de817300a467640438086051c05c91cd08aa051c02180b9239a048c2438de48173010c091817b01be02e40a38de5097e2b7c01e8e1f0a12073c21f417b81be02e40218147024617042588df102f607a42b085590a3e116c4038e0c83d305c42fb8c36828f114c0a3866b0cde20240aec261187d051e0918043007a051c70a8c830c6e03040418ade828f00f402180df0172048c0a384b902ba320c0778637094e17b434f817b100209441b9808304b608b40f4417b8aee1604252415d81be02e425c8123007a053e41d8ae6828f14a464184871c29048e06f80b900861b9425b8855097a19bc09185291bd2320c70c41238086037c05c84b71092216c42a8861097a048c0a386e50cde1fbc0a78d8d140636846d28d9b0b6e1b3c418846f0d11053e02180df017212dc424885b10aa218425e8123028e1fbc3728f330cde130c2e38373080a1a7c317863707e2072c0a787c302ba37ac617845b0eee1e520aec04301be02e425b84c30c6e0fc4317804b08e5053e6f3846f1c2d051e01e814f082a0c2c0a38e371bce05ec70b414f9b4636346d2817b1b35048e06f80b910c2216c25b85c70086048c0a785ed1b35053e01e841506160c1c5a38e2101fa3442091c7ff02ba167206fc0430052048c2f8859301be1b9433786df0a521a6c22e85030182121c3178de104d22b6206fc0df0052048c2f885930086053c09f41cf8042036a0a7c029024617c42c985950ade05240a781cf0bda09b20f4caa30daa2c1a0e7c1cd09e2096c0e7803d050207cc0f48c4d164603ec5bd41e99082214c0b8839512a2355c22d8d54829f00f402181490052048c2f885950b26037c0a78bc71b7203ec59c414f84b6053c0e7cb9519be03ec596414f850e0a040f9814f06b60fca0a7c1cf029e07a461e839f1a7907a624381af8cde14a20a7cd83177203ec59940df8052048c2f885930ae215bc021803d07ce053c0d7825b06220ccc65a80df1ac906be01486750dbe14a43f285031ced053e01481230be2164c02186e50cde1b7c29487e5090e140c7114123805216b42d581ae81bf0a041048414817300f402180b901822b9406d804b1c2639442598dee8173010c01e80c101722b7406d804b1bc61154068c637010502e606080d10dca19bc01e80430966121c20f86370a521a7c0418ad301de17b405c8373078a20042a186270da6198205ccac5045a0ffc05c91b881a3010c01e8e2d090e030431b8afd0107036c023804b0881010e021847b01a2048c04180df00861b242428e8d100e192c0f4825901820144265814f127907a63088ce68247020c06f8043024607a436a88070d921e8c2dc85b118be3a040b880c116063b947ab41e98246201c06f803d00861b24041847b01a203043938b0301b600b426380470096110a0dac80713ee33b42db88310fae1f3c2a18ceb0c6a18bc42b884f198233a418587c28247037c337808300861b2423d864b094a16dc2dc85b1024606b679a9088829b0d7c316412382e2279c62f883d04663172041c04308f6034406f804308f6121401e812304b2096c33d86d90c7e192c40384a50b7216c40418c6502e20e644a88dd7060610545004083900e00b401e84c3097a113449c88c3048a05c404182a0824700b409184bd0776037c09184bd10b621242e08043035a053407787a91c1d06b60b49040829b12f4261808b117a24a40fc412381be048c67988070c9619bc36c4123808611ec0a68123108a20fc426880701be010c36685c1007a40fc0b88c2718c631843d8841506be0dbc1b98c1b074230540f9877105020b0400c8f268247010c23d84a50b7216c4632817101822c1c772812281bf129c021c04304c21adc4bc8f45005a2ca2021c1b5040e07d433780430c9607a436d80df035a35ec14e8777044e350c1cf8c42853b28f4729884f1caa08ce34a8ede844f35ec3bb8d43071636ac18585e90396030457241ad8c9619bc40185c110b6130c43084bd035a022c45e88a31252244c0fc88f70e1e10ba0fcc99f237106b60b481710a3e25443bb8781148637cc574804b06ed037e10381b503ea010c325866f104a207c0d6822702d207e42e0885b10aa037c28f89510eee3c541198e5e83f3010c10381b503ea19bc3258825035a28f40fc42338b2e20041af4227861e081c0da81f50086192c0f48803046628f411342338986218489e808a844f081c0fa866f0086192c0da8825035a07e676d8edf1e6a0bbc34a8c0b03f2)))) (q (q (ReplayFast.packedGroup 6 0x1bac45980db008601240be8033005200f420a85c503ba07840a8909281b71b9c0e8846908ce18f411189ed00460b3c0f840a18086012414a4081809200cc021864501021d3c78489971332070a040c2dd0066070c3228049008626644cb8f090e9e01be0748037218d012607580db06060c2c0508049008601bc79a864b0f1a1b0c0128935237101be07580db06060c2c01e8419060e171c019802900de1e643fe811880df201c040806f1d1d036e01e85c707da00cc014804301b503ae021803d006600a41f685c70836036e06d8025018a0b6c56240db8b8e00cc01483ed0142012402184a10d861b1c6e880eb100e0eac1d283af1a5a358c0a58c24814301242e383ed006600a4021803d101202543848025043e106c6e885b71fcd012601980290b8e01240508137169d028601980290b8e012402180a102da02ec09b8a90814301242e380330052031409b8a68810304dc5b34049806600a42e383ed007a012420d80811a5a0bbc4038dd101d2372c02180370142373442787991df61fb441885b30b7604b2050c0330052171c1f6803d08360bbc4038dd101d21b943378a0d008600dc050812d031a20c43ed87d71ac60b0490682d10f86197c32d8626814300cc01485c707da201c6e886e50086155422d8127004a1f6c61286d5036a0e8c6b1408187da00cc01485c7007a012420d8dcb008600dc16b80e90102201c6e880a1026204ac2aa845b004a36443e7809d09821072050c029100e37446e58dcd109e1d743cc8efb1b821fb428e8830810303a4036c51f0261012601e80490066171c1f680291b961b9403680810612133c6e68dd1109e04bc77d87cf10621352040c029061a1ec44038dd100df302c097910880db084410f821d007a2d0a024c30708320c0c023c0e918160aec310861702990116012827900b60112019c459008e1e7c01988070c8a1c3428687611e161122019c03d0066011c024845900da10f48dc406d8c961e7c2e0808100860094703806d0cde01bc3e5865f0c4e1db43b88e090db234dc05683ad186901be182830b1a6e36441cb83931c121b54665406d8f3e381c33186c30d8e1f2c7048ccb060a0eac69b40498f3e11642e086e50092381c8ee8e0480931b943cf85c100de025474440478b8211640198081007a011c0248d6d0dca1c240364081847e2882036ce0501de3942024c4590b82010c40386450a1a1e7422481b712623dec7848f6711e225244cb89730a8a15348e387610c161c2c7db81a501fa03ec1f3920d0b8a0d32023c03308b217040218631008e1e9c3318667100e143470280251442382470086e50b6e02842a1404788b21704023879d1ca603bc70340478c6211642e0870f0c92011c0128a210cd2189c35d847f09d5011e38785c1047e03bc3328e511fd61b9433740338086012c0368025087a18ec01984770cce1974023879d0e1e01242f885931e0501262d685a90f1500ce021803d009601b4012843d0292082c01980c9009214fc2d681850b5202d405881670032016c387812d0506143c32580930f1501b60a48459008616ac07785f10ade15ac2c980db0e1e037c190808100d9037e38786310f4e3c0a06dc807106214342928e0281031e5c3d5850d0a4a0be2036c4590d9203bc31a85ab0be215b425187c91ada00448c38a1680971164025806f00da0092037c667039d01b6364806d0a06121c6f0406d8d920b22025c79f08b2011c36485ab0be215b42c984a30096141c6fe404b887a012c0248204809710f477f81ae808f009421e804708ee199432e8e590dca19bc14b81b10b5a3e0c2944047829203245748b51008e385c25d806f00da39646508bdd0d2216540ea8e5f0be236bc42085ad1cc1011e0ad8e410b5214d47254043807a010c0168081008e037c38480db00521e7c22c81e91be611dc02580c115d107a622c87c112c246e206dc0df008e020406d85c10f3e11647298def039f16843e540db808e00b40bd80c103d2073c01e804301be1c2433780470102107c31b846901b62bb457286bd0d8a171c3138a9d04b607d4575868f0d222b5c54982411e0e01c40068a7511be2e941b441f590a221643f28ae9157e1db420287c283d300f402180df0e1219bc0408803100e192c3708259078646e20e7c03d0086037c3848047039e011c01688070c8a1e6438683cd22c5037e06f84590052010c3318221010200f406080db15ca2ba4258885115ae1a3c57540df8102010c3328663043e011c01e8df30f3e00a46f7885110be37d46c7841506ea0dbc5e68d0901f22cf2023c0470102010c01e80df0e120254493820d043e0f9c20a82891979037e31a80470102010c33780df03d21b144fa8f3083d3010c040804701be07a46b6841f1492115450d823f00521ea451e8845148507a6040880714923cc206fc64b0d821af44038cda808f0204021803d04c218d406f80db008e012c0f4864b0d7a201c6fb8455088507a606f825b04b200f402180db009609840f48625003602da0f4c6350cf63cc206fc25b0086030431a82610cf602044e08d6d100e2bb435e8f308103010c25386f10086129c36386c30d7e037c04081e901de1c3c8fb80b704b607d422c851f0b4907d64f98d6c816f18d439180b70022107c8c38455142d07a604084a7039f00b48dc817b88aa25820a3c5791e7d) (ReplayFast.packedGroup 6 0x8bc40f88bb1f1500760198063093a202401786430326007437184d300620b240318033093a007433886e31012016c02086b504b20ca2020c05b0e2e018c019849d003a06d426e86e30326190c01788090b0215f42bb8973191a3d9c4d7845109de142c0208b57040501061f387e52406218a00ec71700c6064c0208033093a190c01788090b0215f42b78577007a19c400e81fd0a5244c401484f9019e02741f6816d039e10640ab401d8ce200cc24e8643005e202438b8577091a1344052843902ae06dc02d8f271dd61a5c12c81e90d7217fc0e882c3003a13cc31387730f06157a0f4c643005e25cc7b384ef08a2142c0e882c3003a189c3b9855e83a30f9c01e82df0f0a1ddc20a86271df6283c42a8a0c836f3b040d3cfa51d71055e0db80e52391029640487170fc20c7c1f380a51bae069c6e840a5807a1054181830b0df6414c2b0404180661274321802f101215bc01e87d50f9e1f4c0e887ed0fde44c41f3802902ae13e434c8ebb0082105418183e080830104664824b014a3c9a0abc033007a033c04f809d0832058c0ab853a83a300cc8de41938066018c24e857d0ade15dc64184610a4e143c0e840638aee00cc01e802500c615cc06784ed09ca0fb40b68193022a20240e7841908361fbc09f820904ba0a0c1858d0a839f30b46128c270f9e21546154063804a15f42b78577006600f4031846108ca149c28781cf03a3074409c815902ca2c4a0e8c643101200cc338848d0c6e1fbc28041cf8e2e192c33b881f20461b847ad830504fa09d20dbc05b036b19c41918c90835f20241f38f6320ce0eca08ac64b036d018e01284530ade00cc0d78509133e24947bd802f036a073c227850b022a192c40481d115e629448f6805500c641340b28be683a300a43b9855a822b0094229899f124a3dec0178033039e113c28581b508da11ac01485090ce21c5c2bb803d036e202408a84390f9e074427181e90c4e14043f28a4e83d31b8c4cf8925191a18e434682ed1d760af43c886b1058a1e5c30588d683a313d40e886270c721a5c17682c30032482c79341d19496293442a8a4e822b045452986390c4d073e31f8643036f1bd440f8296836b04e43cf850f212106be2c0857d0aee2d5c31a81af0e2e28ca0d7c57d0aee141409c85270a1e2d520d4c2bf06c20b0a0b3c64b0e2e059a0d2c2ef01010636014855882cf207c3c6415ba24a11420a6c70d0c8a0d3a090c7cf04cd046638a82cd05ba302a07dc50b0ab503ae47f897b1c3902ae28981b68153201c01986210c2e1c5434f86a30f321b8c37a87e3070e26d443140a782d21752050c0e51139020679a8c0a80df006421740498a1e3162021c4af0a1224b445581048067028431a806f00661ea43878751014e01bc01980a10f521c3c0d5815907ce010c040802f10121b943218031009200a401e82cd082a02a432786491d6e1c240648dd7178e0784342900081531c3c391842109d6281a053c06f0142020402480330086029c8dc84870c6a1ea438790df0356108421185c502b20f243ab832f16ae0c82050c0a1010201bc02191b901521d5c8ef830f0b8a14241b840a980de02848dc862b2176249404081e72411029e0148825030a12842de40a180de00cc0218081005e20243728643014200a401e8f35006205ec02d904b083e18dc1f387e5058e056431386490e12029c17d8f6d0a16114c2af87b10ee64022053c9311ece23c44b983570bc61ad2050c0310ce90206019804300de01241ef406f8092010c040806f010219144038049006600a4021803d005e144c16c874f126224e47848f6711e623744cb897313322fa43b587150c02182c0728fb7023e05a401c828f217609e402d841f0ac2167c59f83eb1d6d02063228081100e012402182d70142144c3a782f712623c247b381fb11e6265c4b989990ed618043058fb7217619bc7e940a185ae191402480330086028417580a9014e114c07786ef1e162662053c0330142147416b82eb015203ac05388310fae02ac22a841f0c6e150a055c50b0c8a0124019802900861bbc7848997133247ba053c0fb05ae02842858807006600a40538e0d0dde382442d81a8814f03ec01980a10a3a0b5c1758121015203ac02480810086029c4038029007a115420f80ab055e0acc3ab811906220b3c33786370c4e191c18c8021136d02ae01480ab1a46052e5b480fd1ce502ae25e80aa8233362425e8d8681f700cc050851d05ae0bac05480eb008601240be8081100e1afc36186bb0d8e03ec08c8455083e3f4c3cc86f10c6e1f0c3138c6719ee0ae41d18d8a8233333461c8deb144e0e8c3458d730572189a07dc2d70142142c17580a90066147407586c70d86010c024817d01021914403803d01f633343778c3907460e647848d731b32265c15c841513322fa40d540fb890a115410040eb900e00cc014803d0dca20bc25184210ce611ec07580fb0e12198c31786591e621e6468740fb9d1a38d42588e0c81d719cc2b68581007a03bc641809501f620042f940a9900e010c01e802501d61b9441780a881f7191404080490066010c01e86e701b63e744cc40eb8092010c69a8033004a1554285817d010200a401e80eb0e161c34373863507ce10542e2875108be0784169915a81d701240218d3500aa00943228081100e00cc01e876b132e)) (q (ReplayFast.packedGroup 6 0x5940918bcb0b6e2efa020c6350ad21fec020403f82b218d486f804913a215a40b24011807a04640748207062e10540ac83e70cea1c54019803f05820b0c16982d701e620bc3ab802d04161c8c7e989d102be00440e7846b0f7242020e7c6450a1a141422b8f39089d00460088017006600f45a183bd0f3a1f2422b81ce841700fc10380f3105e03a401e8119062e10540ac83e70cea1b3c34286d11dd60f2c5df40f381d21c5401f82c105a60b0c403803d0232081c18b841502b20f9c33a8033142a2f2c391815f041a2d0c10580350dea03cc069802908da0ef427b800d0da63baa106c7010cb6375c6ed879d10b600a46e8420b85d6194201fc807007a04640748207062e10540ac83e70cea18d438a8033065e0cc41058a1517961c8c0af81650ad215ac2b6848f0ff645646d286a3007e36fc37a8701047635243e48cc91b32155413084ed09f5082e1038331065e00f408c80e9062e10540ac83e7006620bc4188569093205945df42078dce046438a80e9007a0f9c0ac84150496117c12b82d318160b0417790d3100e40645e5834102ca15bc19942059c3a07c2101c7a103e1080601491be83fb00bc28982d900a21e8446c88dd0dda266c4ba41fb8a123e844cf41f9900e1e6416c85130ec907de16c86450f42236c3e241f582a6041a08dc50b023507c624e802483d300a40ee81e302d243820e8c0bf01ae2b220e7c41f07ce00f45118a111ff210520e0d0b50e7506d64198d98833718dc2468507033311841fa419383ee0a220b3c033091a14a437a88090a0100762c2801c82af016c75a41158c96323a020c809003a20cc020917b0e1e00741f3811506220ccc6b54041803a20cc40480410e1e00cc0ab83e7022a377450a86750e46059c0c9858f1ba221446ed87a90ef2143c6e44193833205c461641679bba375c34d88550e9637420abc3170032412a020c04123b501ae66d85510959018e33a847880831c3c00e8033022a0104024c66f1ada1bd4210842322b101061f3870f003a00f44048833142a38946b583330e460bbc040864f0c923adc01a83210ef208a200ec71700c601ac2be85770b020104024801d16ae18d408a856f1c4a048e40483e702b205945e584391769045601e8415010a1eac3a640a5806e193c17a827103fd0126019804880d7018c00e91da80c7010400e8033009201ac0314085807a4512035c05504ba19b4177824301020c3c18f82c50472092c47a89011dd9012624e81148083007438b8041083e012432586770c4e18cc31d881f0c960bbc04081ad02ce0c243e5851e80c70cc412140499012098402486e30d6a25c42ba8243061e407c19840498aee1604256880900661c5c338848d0a521f543e78e251afd0106028802d003a16042be856f0aee00cc0208049090a021413084ad00c61b8c0fe806b22622d64014893909ea230c84240858092121400e8041005a16042be856f0aee00cc325881f0dea07f48988122809300740208671005a1c5c2c0857d0ade15dc01980850c96207c08a86f50092320c226893111e610cc314862b0c4e2d5c0fe8a27144a13447e340858066202413080630dc601ac61f8b590bfe24c4479843280d715dc2c084ad005a114c22b802909ee090c05d830f0afe0cc2031c2611012014401686b5171625e422b8f45011e05a481f404988ae048a020c01d0c86207c33b863f0bfa1c5c2b78033007a045437a8c830db201247ad82e305ea0a0402083e71c4a10540318457088e00a46e48dc310923702031c1c122cd0126285851f08ae141441c404186461fbc3f0401d8aee00cc00e8199008218fc0248803101219dc03182590149018e00e80410c1205c4028802d00c50126304863f02e200b438b80330c8619dc40f89eb0c4e012412c817100a2018a024c6f50e4d010600e81710aee0664028802d0b0201ac00e81710aee0664028802d103e0214020850b08a224c449c88dd06620394117811f13d20e844ec4041803a01442bb819902e20124042881f0cee192c0168717006600f48118f5b060a1bd436c8259011e22f41988f670fc213bc3f7802907ce010420a8c251092309a042c81f0cee192c0168717007a055c14081f31eb6142c7c98be2809300740b8857703321c5c01e841f00920214325867719a5055e01980a58dea1b62042c25b0b0215dc25682871801012600e81710aee0664028802d0b020124035c4ad04c22784031c28d011d012603183230cfa107c00e81710aee066438b864b103e323c319863b014a0904793808504b209cc0098019001a2ff402481570586207c0b880490052317c035877d10be319a0abc03308c2207c325802d0e2e00f48118f5b060a0b5c13a873101a60132024c57d0aee149c02440a58c961c5c20f8c8f0c7618cc33e80630646207c3f0801d02e215dc0cc857d06f20df41b980a502ae149c287879f134e315a0abc03308c200a486c40a5903e192c2bb801d03321c5c7ad90530052066c0ee4085864619f438b8f2700320b0c38b81710646207c33e87e104823c9c00c80a504b201ac1c88847109a307460c83050f9600a2035c7170cfa0c8c40f87e10ace05c401689db00a20b04117837b11762ddc0358084814b2fe41c8856708bd018e20f8717008220243258637191d010600e81710aee0664028802d0ade05640b289cf16fa) (q (ReplayFast.packedGroup 6 0x11c0ac845301b2190c079846d08d600bc40483e7007a231c46688cb1ef624343759185120a0684227899f0cea016c79a87a90c6a044c18780631dd6093c13882ed1d6e0af2089c0f90492426475d8113076903e61a68353058a1f8c3a640f38b16234489a40d981b2201c01986f500de00942298011012e1d3c27e84ff027224c406786010052118447984f5090a10ca06cc06f008e48342e2801101ca00cc715827903ce015420790da80df011c01e806f0e2a036401f80c7010b105404288f720fd0366008817100560144072880904c2190c04788bd118622744bd860d0d7100fe0378635002205c4023815907ce00cc063801d21be00fc4ee814113a1031e00880e5100e19140fe40a980de18d438a80110066107c24685e101521774229891911b23c248c28ecb16b20452054c011006601bc24685e10272011c0ac80e50202231c7c4891880df00440b8802b00a2011c0ac83e701ca00cc3f282c700c2107c31b819b020a231c465898f121a24140fc835706a23cd486f824904960c3c40482610cea01bc79340618c56142408288c71156225c4c6860f0e79011e030904b00320c5c33a8251006641340238a0103e600f414486f505c218ac12c801102e200ac00d800d009e004c18d82d701ca023c0fb8dfb117a3cd47ae83eb1a960ef47584047808e0186373805503ce0044072803300c200bc11791ed1262249405480b903e220248f540b988a6267c8dc84610c8644d2054c01103ce015411788bb005e05c45f14061802207e48c28996808f0044072831b2096413400c8317058607dc79a4011806600f4074801101b2201c3cc80f3008e20bc05c8701018e02a433a831b20960944719812105860aec03082090c2e1c7438f87c31ab2362c1c5839f1bb6319c1b7841b03023b8424785868153004406c80f3008e00cc05c8701018e1b8c32087990e1a201c07480550cda09741c3916f12e625c412489230aea1d8c11c830f07160b0c15d80a90596123426987c30a123902063c82f0f32201c01e82eb05ba04843e1825d044a33da05cc0d9008e20bc32080f300221e643868807007a03e406382d705d61d8c4cb894d02420974112838719f233dc42a80b8824300f433a904d05122802063c0f901e603a406386750636094416186170d39031e07c80d9008e190407980110e1a03a401980550cda097406386210c2e1a6c0b384850c561424356912a818f079c0d482c307e60c3c24682390c56031a07cc0d9008e20bc07980110f321c3440380e9006600f43f180f902420b8431086750ace09740978225057e0d94161412f8f3233246798cf710c202e63e080b882431904403824904a20d9c1bc80550cda097415d823505ae3f3c47c40f98c821c3431585090e6a260c4c4898f0d5a1bac3b186750636094421b82d7090a0b0c30b869e808f03cc00880d90f321c3407480330cde1bd402382c501f21f8c1bc836505c218ac2848f9f0e7612144c1869f131e185c3ee814c81f3011c16280330dea19bc079801101b21e6438680e900be18ac284873b130626244c786eb029a10dc16b848507e61a6c30b81a8808f00cc37a866f01e6036400880e9008e017c315850901f21214244848f086e249447a898f029a0b5c60582bb0c3a185c38e871f061e0c6c18e869d00aa161c12484990462096436d40f98066011c02f86f50cde03cc06c801101d20fcc34d813f0492185c02a8c0b05820b5c187814d132e1bac47d899f0462114c12d81f080bf1bd4337848d0a51011e01986f50cde03cc00880d90f321c343f1805f06e6011c17082d70c561424865814c80bf03cc3f780330dea0364403801100be05440a980f9106204842d681dc81f31e640a5812f1a0e03e459d412f805204bc07c8d2510c2348a097c02916da21845b4405f81e600cc37a866f01b2201c008812f00be06645e5837d08760b820ccc0f30fde00cc00880d9106212642d981a703f618dc246819883f714246d3405f81e61fbc3f1801101b21e64386880701d200cc02f8831024216cc0d3812d1c6218ac0fd84531d5d069e00880d90f32141c3e0850d1cd1017e3cc805f0297141c3e08e7a80bf1bd4014814b10c2017a097c0330dea004406c8799100e04bc0d38d271a4a1f0443080291a45069e07987ef00661bd406c8011106216b40d3819b13c9069e28489e4825f03cc3f7803301b2201c6838831093233f2079c01101b21e641f387e5058e05640d3812f01e63412097c80701d200f420a82dd06160aec693812f203103ce1f3880701e6341a0d3c15900221f941f380d90f32201c04281231bb2376c079c7cf01e5048e18482d5042a1f0a079c3e7100e20042b4859b10622f2a06cc01101d2007479a824305de0c3c6058d1701e646e428480d907ce1f940ac8f4c81b3004400e82431e6a0bbc60580e91a2e03cc8dc85090c5600cc37a866f061e0d8c1b0836506b20c6c1f9869d00aa121430c8437124a1bac47a88b91312036412d802d1276448c30588e103d1036601b81f11c560364515812a81e70c3c404864301e60c6c02a866d04ba069c11c40f390120c3c1f387e502b202141a8890111ea3b0419780f302ca15a42cd88331bb903ce3f283e710122f2c5e488330ad22002008c0e9006600f438a8119040e0c5c1f38159082a004400e82431c4a0cbc01f88090082) (ReplayFast.packedGroup 6 0x98475c897312f225c44948f450aea02340738531081a0924187838107e60b0c16782cb0dfe1c141758b430106036c01a802100990436768863700721a4c3108093029a1a8c2948ee104921b8c12f916e812718dc01480390d26121404980fb818212140168ed10c6e1a4c37986a90ff2092403b88ad11720c54043825904b605a431140938182129c493845316b224c47b388af12e61c9403a91a902fe099201cc10d169200440498029007219044058ed1209a04440ae8055235225e445a80fb0c4214042428ea9090503ee5a48039021a413404980111da204440b38055235225c42ba8177061e25cc491870d1016190401480e905860b5c3b1876b0f2e03ea0b3c71505a21ed43a641118c5247fc31a403981262d24008811101262d24008803701d2059c76886a904a609540d1846908ce2d0c01c81308347059c04980390319059e04991df1692004408684af125a22dc76886f302ce0fcc242802902ba01548da848282cf0924243815d00aa01da055ced10de6222a049c10d08b2024a051c539020d024e8268055022a2d240088ed10146043404986411016059c206817d0156061475c819984ba19b4405864112e625c449188cb0aea05dc11a830f04920e041c282c505a205447c28537020d06162a2850b1f9902ae40586410155059e40586410a9e02ae4a48c8d1d71024e0b3904d00aa04545a480111da2028c086814d090a024c2a790ad1d51024e5a480111da2059c35482490de614348268055022a18dc051810d081a05f404980ab22f5024e0088093189e22546dd85bf0d02229c2a240ab806e14340748025094202ac09a81a90e3e14920b3c0a3021a00dc074845d02ce1c343cd899f124a23cc4c7894b0a9e05f43228fe282ef19b412e823882cf2d2400887f522f9028e5a480110146049e282812681472d2400880a30221057601480bb018a10342b140a38a1200e4322803701d2063423484670262142431b904d0e1a2d24008810d05ae0bac16e89ed13de202c8d4876912e61cb47e74039821a2d2400886450a3a142c01480390c6e0bac16e80a3004a15841fa84430f7a11ec01089ed094627ba051c63700223b44234846702ba27b435440399692004408686451da214742858029006e03a409580a3012611a4233863702ba00e437986a9112a101c4f6415da3523d54763414d8cde1bcc29440a3883e00a40128561013a02b405187bd0f7e007c0108023059211ec25180390446102c37e82530559052e00180fe824f141c8e541158f2e1e6c38a81aa821b043424e81f108a62d24008811508da11ac23081110c8a477c0f3803701d21c344cf85090c56249462885330a1619ac09882eb05ba27b44f786130c2e18e48288318822b04340f88b4900221434093813d02420452093c40d019e05f451a411581d21c5416882c1022a2d24008849d169a049c58d814b166a0d7420681531621052e1cc839d16562d4c36886cb0b4e3f4a090c4530a0e1e6c2a589491ef6412208ac71502ed043607486530c8203a4008880b209a19b412e8e1d12e625c47b389230aea043408881138e1a38744b8857504ba00443b48ed10e063f74315848d07e504463fa81a2821b14347c284510e2a0b440008f5881fb18ac41c40f984923c02020c051008103ce01d827b03fd036612683c68083092c02040c78c9619ec8a680110dad02ae16b82ef0c8a432422440a9805a11647678f510896142c03481ad0022209a037cb591dee039a034c50b0a1a192c40a81ac808f00b422c91b91d9e1914286870d0f3624e478491631186265c12283ad1e59010612d8311046100fe16b876a807b00b484640339f3a10da00ec71d14610046019803f08a646f4020803300de12743218809007e114c008802f08ae00a400e82d90e9e144c7868f090e1a265c0dc401d807e115c0378041008e00cc24e88090c86126c22983e70022039400e8833007a0214034803f08a60802034c1590fca0b1c3158509025e233446586eb120a10dc0348356810b00a40ac80e5045e45d449888cd05f604bc2858f20807b011c0ac83e7002200f450989d7082a106418181c713f6273408689e8807f00440178047007a02a44b087150156031c06c8085007d0366055805100222024321815d0c1a24ba055c041002200bc019849d0c8611347848997008e056405480f30052202424d89610c6a320c1f3803d202a06e420a801d036902a6008802f0082011c0198637091a02a424e8643089a24c446483f501de154c230404180220394019806f004a114c06c802f0c86010431b848d08c204e42879135127223745e881171d46033c8e9404181b2190c404806f004a114c023815907ce004407280f3022604bc38a86350242010404b80fd01f21e5c05587a881fb00cc0378011008e0564089802508a6036432180f301ca04bc38a8041012e40bc0678101024200bc498890f089e04440d740f982b223cc4788435086203e43018069045d025e162863501fa1d4404b87a880830044072804702b2044c097863500de009422980d90c8603cc014880907ce00cc01e80ff026e4054067841503c607840a0818502ca15bc2b58041106614bc08a412f858e14240824121807a011c188806f061e018c1278033004a11ac236867500b63bac13881c3044504562898dc8822701bc01280330022))))) (q (q (q (ReplayFast.packedGroup 6 0x14347dc41278226202c3208261024e1b8c35a89731ece00b42868450824f044c08ac80b0c820984008802d0a1a11444988f091ece23cc4cb89731f0a1ae479e866b0fe2148424686de8227202c320826101d200a44a8850b0a3a044c0168faf08a2336c49c8f67118625cc06886b50dc61f42053c0330622407c47f897b1c3a029a089c80b196e0436161871d106d029e0198311203e23f47a288f91ece0bbc016864305e2029c2284033821a00cc8ca801104860bbc040835906ca3cd407481a9063a044c014851f0956225444787910e06184c30d89a10d46074c2458491102d044e01991950022090c177808106ca3cd407481a90226115c22c8110822700cc8ca82430636043412e866d0c8603a4177830f00aa08e447c8f670892142c8194111891a05ca086c033232a004412182ef01020d9479a80e90352476c68b864b102a06b43c6851f0f2e1aa422b88d70c0e345207dc259011103ae0b483af0752460c78640e7817e1c92068c0bb00a20222049d2030ec5020e38689311e12240c4cb873b0ece0b14881407783821d8a026cf7b015100e609e81f4806700e4074804d022a01dc28280830e161c54286803305ce3bd4046c45711ad00ce30b862100223b440198485090e47ca019c1150c42185c38a803304a2096c12480110c561a4c21b80eb124a26244cb88f50d5a3b9c11886f30c0a0c3c068403380223b4431589ef0d46190454f84850065020e02680770a0a045401c80e923620044041808d090a024c07386f301f627bc3f486290e1a10dc49286eb11ea263c4c4873b058a345c16082d7061e0c6c816876681f746c400880e90072013403b850501060234242809301ce1bcc08a825304a206a412d82d705d60a0407589970eca200c36c8ed30c7e1d9c3008c49050903ae37588fb1fba10da073c1150c82202c4ad80eb01f609240d480e705ae23e4491876481f719040088ed10d3a1fa4314870d20da2a7a075c0110dc61c0c1c3845d12e60376494843081271434026408d810646c402680770a0a00e407480930a1a0232049c08323620044768804d00ee141408a803901d21bcc7cb869b07e604fc31782530352096c17582dd05021f1c670408d80223b443498641101609844ad808d0dc61c0c1c3916f08ba25cc12489290d4618a421a408d8cda0fcc36f8249220d020e8d8804d00ee141401c866f0ce219d412f828b0a1a020c41b85b319b9020e02680390cea46c4337828b1016097c03b850519c501de01c863701063b4403b848d0e0643fc02f852907e619b43108249236203ac7734077809a020c76886370072024c8d88077029a3b843208e1d12e63d9c79540779da218dc20f8693090a030403b866f0cea1a1c1308e1d12f225c47a288b50aea023403a8531081a0544187838480ef030434986270c7e03741248077115a3dec79540dd824e3b4434989ef0d3a202c13086e30e0a0fe435a819302de25e4500840d128606642654093809a020c0938ed10c6e045401c86930c421c5404980dd13de1a7437f80fb094e390207dc0390182049c07487c7110a21bc10e82dd05963ba415d8ac115e62abc1cb831281bb00e40608485009a1a4c124825100ee22b47bd88f501ce02a2068c7150e16188430e81151f0a3cb440182d70db20aec12c82c51fba1cea049ced10c6e053477085290d461904336825f0dc609248b686b28107013408a80390d2603a400882e7062635d477a91b10576141c3e0862101060344049837b06f2328c710807117c903462e08507002203047378af1029206c40e681d707b5024e28386370a521a8c15280d101822bc2041c637091a020c02f8ee10c8203ea041c48d0e1a18dc3f1873907ea260c7bd8eca809b00e434980e90c8a020c38680930c6e01340cd848d08c21104006904b01ba00443cc82e706263bd48d882bb0c4203ec3f183790e720b844c186f5191a19b412f8b4481f7123431b805f0a521a8c12f88050dc6320206ec093009a18dc230848d0882003482580e901063b44381814d0a52188408991b0812700e43498645005a024c76880e9010603ec38180dd0c2e18bc31c81112362185431585090e1a00a462589a3021a1034448831b04a2412c12088951006004c12c8797011e458c0b49182822303a4041862b0a1200a445e88bb125222bc21b848507e60cd41248253035202ec0398b4302a6034a086c25b005a448c5f18089081a05a405d8a2881f700b422a895c81bb024c76880e9010618ac284864500721a4c38190ff01b619bc4f7869b0492121421b892d116e01dc03c80bb017e054475940db805a18ac284870d01d222643b486ad0cda097c859897105ce3bd44c186b90eb21cea049c0e9010618ac284870d0c8a00e4008879905ce0c4c77a91b1057645cc39d86210c2e260c4c48c8d0dd610dc242809306f21a7c37186f5100a1ad4356912c81273b8434d84db0de9020e3fe8d750c6a00440b3404d8c8a013401c808301b6202c04940db9da203ec0a64093807203040418ed1100618dc01482e7062646c41fe862107b63df40bf86f30126054c3c386a28107200c014803900220b9c189808302fe3f0a026c029007203a4026801105ce35d43868799005a458c2858f7f0107171c061815301ba2b9453d81470bda0582026c039021a024c8d88ed10c6e1a4c074814d1dc2) (ReplayFast.packedGroup 6 0x42c41a8407d805a2572023c0510c56142401982c701d200743c9802d0c8a011c06d829112ba3f5c33a84530c2e051403e809305aa093c045870309a62004351409380520c242b040478a1200cc163801d0cde1bd404582d5008e092412580690c2e3f5a045c63903d601a634e869f0fc612147cf40478066056402882c7003a0c1c184804700e6062405d817f1452042c3cd88d6808f18ac284801d006622c409389870f32062a020c6b50d66200c31f8641176d00760198011003a01440ac804100d20304854867b011622b47bd80470123114c76791b881171bcc31b8968808f0074019815900d20304854867b008204540288011005a022c322870d0de618dc0238969005222b47bd898f1172114418a82450a160ebc1d4809280d3010408a801d002200cc045870d0cde017c0cd806908c23b2c3cd81131261022e020801d237101ae03c8073090a02ec27c406980a20564163848d002220ac03486290d3e1a6c12487e3027e13e405d8073131622b41aa8357012222e41c7808a80d3014424680111056017c17087e304921cf409f898909f222cc8494041806604540ac8051002218ac2848075024e00b40208485086e039c49285ef1ef601a44b0845323f619143868451045642fa034c1150a1218ac019801d00a2056403a8041090a10dc4928f7b0022049c03c824b00d2115c07e806b018d010608a803302b2028c49688ab025e000c4928f7b0c56142403a801d00220104034845700d603f483d4041822a00cc0ac80a3125a22ac0978003124a23d402086eb131218ac2848075003a004416386f300a202f42298c83018e1914386834b0e7a09244d540bd805200cc0ac81150a12028c49688ab025e000c49288f5008222e4008801d0c5601d409386f300a203a48fd84f90c8a1c3405d80d1048a01cc12c80f901d5028e008801d0066056408a82c70a1218ac03a81270de619bc028899f08a600b488d802909f202ec4b480730c2e18bc31c8c310492191438683f30fc602f405188bd05aa268c60580d501a62d0a093c5090c5600cc16388ad11623dec49488cb130e267c09784530006446c01491fb0c8a1c34228822b0e7501d602880c1090e431403a411580a200cc0ac81270282121c0608075115a3dec38a801d0022045405480f08283049c38a803302b2014400e8011105619bc3f886350dbe3b8c0a18485049201e445889290862115c3da8320824f049c31d803302b2014400e80110cde1bcc8dc87f10dbe191402f869d090a3cac1248f1f00f104fe00885bf0bde0f940b780bf031206740df412d8bde04a627c80ef09e9049e31d871500221ed46c2411588aa450c49888f30cde1bcc3f886351bbe1b7a089c9031d9902f60148f67130e11441158736814f191c37c86332105028e01491ac811b0044296406b8c8a00b4227403b8f36023200ec03b003a190c79a80a7002219d4381806b01462d6468a89310fe218d475686de81470044229845723f501ae01d80110e06029c33a803302b2014400e82ef01020b143218243065e3cd4712802d04c218dc170848d024a1a6c48089050fee1fc47bd88b91196059415a819b08a22d6463880a303d100ee00e8643005a029c1308033094e19d4028815901820f0c594841f0c6e22f445d8edf1ece22bc3278f511e5617344b48029096202f466a401d803a0b5c4058261006600ec1f2816f076e244c4518c70807700cc0ac880b0022049c01d806b0226078c54080c10bdd044e035803b024e0074175880b002200cc08981650b0605e40f085ef03220304149411384c200442f3859b1efa02f40a38aa8817b0a7c144406b8076049c019815900d602f40b285690ade20da05ec5790b0a20da035c01103c617bc06084a914e900ee093803302b20074175880b014e09840088411051200ec014806b10e6044c5368b93172e2c2c05e80c108520bfc238411380220984053880b003a0bac2088289007601ac4398029038e0454094855a80d700cc0ac8b9b19b601f40b28579065e01aa01dc01d05d60044208828900660564405826100762e6c0ea811280770074175801108220a24093826110ee21cc09f80c10075045601980e9025a16cc08a413f95422a942a08a62824f00cc0ac801d05d6029c07480bb20aa04fc0e58126827f00741759055017600cc0ac80a704c203a4093880b030207145cd8b91106e3ebc3e78b8f06762e62093c0510c8209840168089117a22ec7b388af08a201cc07c9182822b20dc2b7858502c9044e676813f165d0076074801d00a21904130802d026204ac28581692056114201dc02d10161904130850d022a11443718a18803b007401981590226029c00880e900760a2463a905505360a7c09381410292179c2cd8f7c829305945d2832f13490506405801117c2129c2f781e2824f05641f280bf02be29c200ec03302b2044c07480a7003a20dc2b485790b7616b42db85b302ca04d401d828920aa0a6c53a80bf03bd044e4058261006603a40898127030204340a0834319c504367d7810c8283044c019812702f2202c1308011173607240e381c5155205042cd8f7d028f0304381414182ca00ca09fc53d19c5049e405826102aa049c2bc8585028220dc5cd412782aa06542b485bb02c62e6a089c0a701d2044c18782c30c424304775411384c2044c09380510182)) (q (ReplayFast.packedGroup 6 0xb1c04e40918066005c20f8643005200dc074817d07be3f6c0958ec70ca60bac16e85610022202c0db87bd12fe00840118936808f190c00b8037006603a400e8047012205f41ef8fdb0256202c22882d700061124229802502b20234082870d03d9024600e809101260236077808c81270244023801d0c86005c01b8093239e0276019801702be107c1f28155005200dc074880b036e25fc01180a905ba04c4095851d013a04342e18307176502a61f2815505aa2eac5cf8b0d0366104c1538a6e8127024400e80110c86320c04980f523f5024e0488c830c56011c00e8643002e00dc074880b0e1a1da404980a90f2e1cec4c1898f22521d82054cc830c5600cc0aa80110052005c01b80e9015223343758437095e04ac242809d0e0613e2054c0290151024e386862b00660554014801705ae0b7403b8797012602a608280032296157a049c62b0022233445586eb131a12bc39e87e31c8a1c0c209889480ef1c3403b4091806600741f28155008e190c00b802508a60124026899f125a22ac0828003089901be157830103d6018a026c017004a00cc0aa846108d2057c0628a75223a2efa024c01d00221fc400e80110f6a1c541904047803a004401982c5058e1ed431a90f6804f16dc7d7401d9692005e01980e9003a0b9c0238715221e3f5c15f830f058a013400b825f203e23e447e8f6711963d14013806f02aa041c01682f1033e0f72013c01d008e1c547eb910f061e005c80f88f911963d9c02682e701d20afc162803302b2031c083802716b2190c29c8450806b190435986b90dc620140964017809a011c00e82e701d21c5415f82d31fae015c8878327061e18d43c98033005a005c01a80a908b224e47bd88c312920244049850d0092118c3f88ec50b9209ac12b409388b235b411f8a1c809311642868f28806b19bc16280570c6a1bd401a80bb0dea19bc02b863502b2092c05f807d1f2e04a434d85e50bb21d240b280490f3a2f9203ec485091a01e422b80dd1161005e337804d008e007417380e90e2a0afc1628fd700ae443c193830f0c6a00cc01480170dea00d405d80bf025205fc247816503b500d6125815912d2262c45688b1024a23d449484851e9e123200bc04d00661ba402380f10c8a00a4016801d05ce01f433780e90e2a0afc1698fd700ae18d408c803302fe3dfc095850b002e00d42288f311262191c4578223080207842e88a44812305a40bf80c3010d01f632680f280df466c7bf86450a16451a026c04d0052007402387151fae015c0198159049601f403980790176030424281290bc21bd4213806e80fb007402387151fae00cc1258159009a0b9c07482bf058a443c1878635115a22cc47a898f120e3b641c68445069a03c4302860b0fc63c0c3cb87b507de21047bf850b0ec1013600e80470e2a3f5c02b80330a0a0564125807d0bba12142468079018222b45c3804c80fb007402387151fae00cc125815900ae443c18782e701d20244456890100e6111406087e300be024c03e40919ef623d476c8090818f00e42bd408b8fc61f940a64047818e022c337804700fa18dc01982c701d200743c982e702b2092c068878f18160c9c38f80d501ae2e7406d80e70a0e2e9a073c0291756039c0758587105214745d9875f175103ae5d0866f0c6e122c5d18441001a12c407b40e788d211840608ebd14dd036e31b856909222e8c06d80290b3a2eac1fa869108c212dc5d640db8a1a14945d440d785ce00cc074815f03b205fc005812a81ab056431b8b8102ca12442cd86a281a3031c019824b02b2022c023807d0c6e03a400e879305ce035416a820f042607bc0f580d102fe035c46f81d9064e443c30e80db02461f944008799195d036e83484031f0d035e0bf803305aa07ac10a82e71706035c5c481230f8e100c01481dc81af1e643ad881d17190356063803304960564023807d0c6e00741738217043a0844183830904ae03440bf856512a2002c28580d5064e07645c481dd0f3600a206ac08b008e01f4322870d005a0074173910f0c3a3e1c1ed906910061e648b140d182b202fc0af80d714d5031e045866f008e01f400e82e700660c9413b878f0482093c12682b505aa0f641eb821d061220740bf879907de0742045c0470c6e0074019808b064a19d40ac80bd091a0fd400e808b064a19d40198159017a011c03e86450e1a1184765879b0a1a3c240908997027a42f205ec051005a129c060814508a62d644988939115e230c0398e9d0111028e12c82408117097c02b804700fa1914016801d05ce00cc76c88f901163d9c8a5408b805a23f47a2808b0111024e322802d203e15fc47c8f6708a2142c045c0bf1efd01f6016801d05ce03a479a824323723f5c1878643203e15fc336825f11f223f447f8f671e8a25ec5ac845105e21acc229850b02d2130484a800b0269011e31580470c0e00b4148801d008e1c2c7eb8057221e0c3c386850900660b1c8cd851f02aa402c3f283ef06a23d3448088f50a61011e315850900660b1c00e82e700fa022c023878f18160c3c19286210c2e191406d86f5007600a4049873d0e761f8c3f287971329024e4c4898d0dd6242c21b848502b20492045c07d0c561424016864520c501f6315850900660b1c00e8f3504863f5c187805700fa115c8cd851f02aa402c3f283ef0e7a) (q (ReplayFast.packedGroup 6 0xb5c177850b0c823cb200fc0070a0e00cc163801701d2107c01f8249049617147dd90af0c6e19d40088023003e1e6c386803b101619047c2899713222534481873b1d9a17fc34e86e309ad00fe0038033058e141c00b803f007205f401b80e902b204ac16b82ef1f9a142c02682dd083e00046c08105000a0114857802305aa00843cd80110cea39140248b430dfe011a026c70d0f362404482898f130e3dc4796404980b60c3c9068eeb1016190454f825900ee265c2ff894d116634ec03c84bb00e5011e31b8159024a12445d3867919f50116386879b0a0e0b1c188910d008e26cc02240479202241447a89871f821cea022d10d0cde18dc22c83110a0e0b1c0ac8125090a01e43228047116100fe20f80070a0e00040198159002e231c46688ab11ea22cc4a98637007e015403c8073018a12d425c817d030a1e6c79a90df1a3201b201fc03302b2001c28388ab131a232c48288c7131e107c163801701d242bc77c8023003e1e6c386873b0bfa00ec54f8f2d1f0a48341cb834c80771434003401f80660bbc040804d05a900060198159000e00ec00f800500aa000401f850700660b1c00b81051df219d400888cb120a22ac4c68033058e001c3818637091a049434d830f04861e6c3868ecc807f000420f803b003e015438a863b1fae004401f86270fe2469a01fc03b003e015433a40018076007c02a86750066056401d801f000a000402780070a0a011400b803f00aa04740088049118e3dec02c802508a610c438187f1090a1b7a02cc49d08ae3db2024c033002e001c01f8505006e03a40808105027a0b146bb817d1d6a033c0d2849d01de009c057880b08ae08ec64c4045800e005c492892d1ef622ac0808105027a0b140be8eb5034a3f3424e8641229500fe09788c5223500ee0198007002e0924125805b1f7619d400887031dc60b841638507223624b4455803902fa3ad406785ef03b61f7c2cc8ba4803f005c0748653003e0b1401982c70e2a00444d8401f8066001c00b803b05de0204026803f093a190c02282d5003e115c68a404580763cd400887a512dd00fe01d8011006605640038017006e00940248703008a01f401f4049809a00cc1778081000e012400f82d4809b0bbc040803302b2001c00b803701d20c1c095817d027a0f940af8b0e803f107c008870305de02041218017006e00cc07481ef03d642bc00f82e100b219c419940499ff20b54109821508e900fe008906f0c86005c01282ef0102001c01987f105a60fcc36f861b0cea1c4468c82570a163fdc024403b8c8a00440198159000e005c01f849d0a1a202c0db87030cea013409e83e500763d9c465814b08a100ee0ac88b1120a01e41ab84850fc61b7c294870d0075013633a8703002e016c003850d093a00cc0ac803701d205f406785ef015e096402688b112e601e403586b9090a114c07785ff0fbe272c3cd85070476020a026c50d1ece248c4e58f8508ae12340944049802e0094229803302b2001c47c88fd1ece232c02388b5089e01e40398003090a02ec07f8955027a05f48cb403f8066005c01b800700220114381803f004a114c0ac850d00fa011c45888e911f201cc68c80bb00b6055c8fe84f5027a0f942df81bc808f3d9c465844f00060412022c5070a0a1c5431a87f1083e12348d381110ea6255439182d3001a095c8ad83f6807f005c0128453002200cc0ac8007241a00fc3f88f9700be141403e403f82b21e6c283870d06921234415866f00be18dc76690b10249001e00b8033000e012400e80110b8a056401f849d03e2118422985090c56267c837892d0c8a22ac0978003000a0d2a01fc03302b2005c00385c5003a0044014803f008a1bcc023807900e612ec25c8e50808f012400b8033058e0074003920d0b8a056401f804501220f7c38686451a6a22b445988f5131e241c118808d07360d32022c037009e015469a804504f211f433d80e0807f00cc0ac8017000e171400e920d00920b1c01f841f009a022c02383e5018a0d344c5890711663524249408b800e012400b80330b8a056401f801d0022013422980a7241a0b1c048808b120e22cc03c84b500e5022e00b803701d205f4095841f0066056400385c5003a48340088049058e00a41a6835507c61f8c0f086a90192033404c80d90046095a026c0070092005c01985c502b200fc00e920d058e013404883df1fb6412449888af11e201e41aa8485011502461f280c5121101360038049002e00cc2e28159007e074c20f84a1093e00740088029006e03a40278055003e1d5c198832f0042161c02383e502be195423383b90fee1672023c41f002e00dc074804f003e008c010800700aa19ec13c875702fa04ac05782eb05ba0ae428c80cd170900fe315817b08aa000486b4007802e00dc0748643008e3c244cb8049003a001c026817d07be3f6c095880b0e1a00fa003c03302b20124023893111e612bc00b899f08a6009424d85090c5610dc242801d002200cc1638f6712e6240c4648643005203a40978003000e47ec38682050e7a1cec44d87e30f2e19ac38183350d36222c1f980cb0c5e0364086408d802e00dc074817d1fb600fc095406d8066443c7eb830f1e21011e023806d0a120122036c01701d20244329804d8066005c321803701d20f94026808d05de01b2046c033011a) (ReplayFast.packedGroup 6 0x1a64147892f009e3c1a010c02f004600444138643089a3d9c4b98029002e200c025858900ce033c0c180651906008427c8a850dc61abc01b805315a6168c2e5895711c605d2033c56d0ad615c401780230022209c321844d1ece25cc00b85db1042200c02880370d5e1ae4371825f0cea34548ac404b805e008c00888270c8611347b389730052005c2ed88030096320c0328051006e3cd417486b904b2097c19280b305850196067818309ea02d43718f4a809700bc0118011104e190c22689390052005c2ed81450042019406784f90dc6012a032c8c3005e01442568089090219cc12c85568097008c00888271ece25cc32188030d5e19b401b80511df100de3068bf0804300bc0118011104e190c2268f6712e624c44798017100602ec27c86e30d5e17fc306843300ce08ba00bc0230022176c4138021094615b423d85eb002e031401b848708aa320c6f185c1233634344988f6711e625cc74d8746806f008c00888270042129c00b80c5030602ec2ed84a309021b9432188030096025401b919b015e0efc2e082590cda015435c916f12f2250c196404b802e031405d80230022209c01084a70dca190c401845308b243748cd800b005e012a00bc0210046004441384a70dca190c401801700ca171c8cd802f00623be204ac02f0c860292032c09508aa025422980230022209c30f80210bb6019204ac0230022209c3728643099a24f47bd844d005e000200bc0230022209c37285c108b2133449e8f7b002d01fe3c087850c4d012e01883be8043008c0088827028a008404a866504320a7c15584770052012c03f80b515ca171c0c1404b8046004441381450042025410c866508ee00a415482ab054a0a7c22986e5100600b40608b8b15ca1a845498abf0cea44b41a38345067e217c1208aeb14ea2aac574859b06561d22010c0230022209c04e8637028a114c37288030042086410d84770052029c728802d0182171c57386a123360a8c33a895f098900860118011104e051437280210182053a010c09d0046004441381450dca176c05385c11ca217c402585930a7e037c0108476814f008c00888270dca05142298643100600a472885c7233600bc052d0071ed902760118011104e051422986e51006121c4ce843d012a00a472885c72336131468680c11ece01fc4b98f4a81331e0c3bf86268127039409c850502063cd44dd408180521424790407d8c6e19d476f40239032008c003406d81ca007409c893111924682011c001005e2054321807d00461424315906280472054000802f0c86008c00e84511eda00a4255806c804718dc20f880310322054000864312623d9c46489731d72008c33a82c713aa3b7c01484ab0f06156a03ec70300020394017807d102a190c40c8803240a056404985090c5613cc0978029118e23347bd8f890dd6114421b899f0172142c242808109f2195c6a580ce8127200c40c881500fa00049028159058e039431b819b091a041446388cd1ef61bac05c83f4812323244ea408f81ca023609b815301fd01f640a881900fa0004045c01d1ee6246203ec08b00fa147a045c4ab0052206440a855f000e00b4130864308a62d6468a8939067a1182040c7730f06115c229855c80fb206440a807b84c205c4017807b1272230c028808e80f712ac014864316b20bec036c4532291017e8f8801c80b30394315845711a604e46fd82d7119e05c428d404d805212ac445404981ca00bc00887e50bbe1bd43378713126601141478fd0808f142431580410e7e1e5c7a140458c5605a402b81e7005a14243768897119a24942908029000205ac1fd804123320412020c2e90a3500fe02b81e7005a31cc178403b9006209c32182f104be19b4461823c8073038c8c7403380a22272003c00711b200443f88635004e000416c82b106721ed2013c7f10c6a0e22012c51312ed001e00887f10c6a001c27440238cea00443fc82510dc63aec35a40079e12001c00fc001003b190c28782fa800f00443f880071e12005e2da8000800f115c22c805e800b02ec067815300e5000e32588150f19000601980170496015401c8003000a00040ac8007003a004400f825d1782346433688fd11fe22d44bd8073097638741778040803f0c44008824b00aa46e47cb850d090a191403c88ad116623d44c78907046208dc1a683930c160e6c3b54017800a1c547eb8011002e1ecc4b74017800a000c20f801701d242bc010801f1c8a00fc31d81190e2a3f5c00880230fe23cbc1248039000200cc0ac80071d6e03640528271058600ec405845908ee0c3c82480251262009c4788d39199a0e4c1a6403f8e2a1c8c1f5864d1d6d00e6002871501d20b1415f82e70022000c31d892a803f000c00b841f01d242bc0118021000a1c5415f82e7002218ec3f88e450f6e1c8a001c0050e2a00040198159000e005c01b80e90a0a121c22e8431124a24b448688b700060b146bb81a5057e0b5c173801f00f201ec249804f00aa02ec0be80b1015e03bc13c823b1016009c64c401f8492092c2e2833f00b619d48d54003800e1414000845d090e10c449688ab000a00cc0ac8017006e03a46c081050072000c0be812b05ae073c1774005800200cc0ac8007002e00dc07482c70a0e007c7618487124a24b44c788b7115604bc01c800502fa01e40958fcd0b8a)))) (q (q (ReplayFast.packedGroup 6 0x208c76b8019231e0c5c38686410f3220140068ef1064a00043158509002a0fec1de80130ec601dc4c882c512063f641c04013801e02c476b8019062e14248c7870d011e09bc12883250026000433a82d7012a3bd415d861700d20b2c1678701044500560158153205e3bcc04e40138cea09341318240801f02c419280010cea0564072803500c2041407f806b027204dc38a802705a6019400782411dd609340098019001a0b0c1de82e4801f00a438a832504de098c75b80d3001e0b0c1e083d103c1003e00a800f0779019623587b90a55009e19280270e2a18d40ac867505821d4c15e801901da1fec3f890b71dd6059440283d3176501860588159064a19d416282c71aee020431a8715003203b415e90b71dd60f041e987530ff61fc40b2880517760cdc5e54035800202c40ac8675023a014419288c7119a32347c488b300c20b141638d7701021c5400c82bd216e3bac79382d704b209246a3807300f202ec24291ed0c1a00d2030c8c7000202c433a811d00a20184035806523d901ae284819a80cb02c419280270c1201940004027804e00c40404065918e3dec3994061918e3dec0588675023a00040158061003a1bd469f871280c3014446391ed0c0622ac4c688cd11661bac0728159005600a40548437086a121422980610c6a0194035869e80cb231c8f686090c1a323437186f50e063ecc032406182b2018403687e30e060fcc035c24900d502a63078603091a1784054873c816319d400880070e0602c4246863703360b8429490ff04921f8c1638159000200bc0728105118e232c7c4890506ae04941c5838f0672047c230850b0a2643d2058c011016224947bd80b508ae0004287801d0342272c83740b5800202c449288b9005202d412c8007131e02e405f892d115602ca05fc001005e0044381904d2246224205cc803000a1c3401240b5800e02c449688ab000202cc04740b18162001c3158521133e114c00080110e0612ac003804d1da20b1c3f185090c5600bc05988c711563dec4c6873d0c0e056a059c0e502b204ba058c0070e1a191400082d90a2600bc4cf80e508a60bec7ca89391016237410140af8c8a0b642898767132e3c243a740a9891a1f8c3f287030a51029e60b8000804b191401240a5858e0dfa04ec05121410266015813a812f1904504409585b23b72026c0050099024e33782f2811f19d45004085856a0daa040cf35085501fe0028bb680fb00143c64071800a1e2a033c0050df500c60008159058a00c48dc806704fe239c02985151c56121c084406780a200b4072815900da47dc03381e72171019e028802d01ca056444b88c70b161ea47a1403182b20b14018805100ce005a036c7e500c1019e07280050c8601942c5812f00521ea42b08453190624bc5208a3b108a291a032c643000a231c4558f7b23da263400e8b5905f6180c30784530a160ba404086fb0f2e1cec3d44017805a03940ac82c50c6e002433a8065118e3dec5ac84531e6a0ba419280bd002e0b0a032c0e502b203fc09c806508c20c9405e4065805205141fa85590b621eb2025c6431ece00745ac82fb0052114c1e6403b883e01f2018c2c511ce014c28a80238046107c0728159045e45d401791ed12622334456810500f235247b6402380a603940ac8023118e162c09780290f5200bc321822f0ab624c48a5402380a647b200fd18f002f003c84a4005800a0002005c54b12b2040a002c00b00aa008c008882703ce200c0028017048d0016005805503ce001400bc22f12e100160118011104e005c002803108c200a400f800b00aa19b40f3864310061abc24686e3008247b427c88c7011e033a018c0230022209c005802f0061007e0118011104e002c000802f003e00c600e8021851e24c200fc005002e12342f0400b804600444138017000a0084387863b083e19d404c807f0e461dcc0058259091a1784401801f0dc614a43fe815900da0002005c48d0bc218ec75186750016003c0068ded1dd605641e7806d0269007e35a89731ece007a010c005002e008c00888271006008481a8637091a19d4128869f1bda44b4371800d1716114c84a40218046001420f80170022176c41386370cea02640108031028a11843cf80011dbe143c3b98e4a806312b477c4021800a107c33a863700fe005c2468023002220842b690ef100214a426c9095001e3cd47ea4005804600442ed88270042114c0a2804b000a00b40288001095a0394020848108fe00c46f687e502b20182018c0230022012c002800101ca00b4413803b00120112002c04b0c56008c00888270042114c22b8029002e190c401805300ca01042848001010a00bc8f69035241622b44638031086e3604371848500e2001419a406580221452029c1e71df1012e0118011104e0084229814508ae005c0258497155a18d43d48029004600442ed8b730abe145c5ab404b8042115c0118011104e114c0a285db095a11fc21087a9005218d404c855e8043008c00888270042012c5ac893100022324016802300220a3c049404b8042008c0088827000200bc0c3801c804300040118011104e190c0178021089a24c449c88c31ea60a3c01180111df100de3878096804300bc0118011104e190c401844d12623d9c47989730042121421985ff0c0618a431586b90e1e1ea412c8f030d06) (q (ReplayFast.packedGroup 6 0x4425581710052039401580510032000c41582d71126013400b840d06ea23640c78153139e1bb200cc0010036009c009801100f5005600d8001000a001c00c850900260044013802900961c0c00a88908033001c00d802700260044255805c8027000400d80190182004c072802b001646e412f81e48033006c00380270026118400f40138002006401580510016079c00980070036000400c802701ca00ac02281bb007e260c0238049224d006600382d10031009e00d8001004a0164013808b2371009e003801b00020094287813901ca0ba41898041004e024446a40278002001c002802b0132045c1fd8966804b001c3734019800e006c8c5400f800237e400e40078036001c00c91b8801344bc0004007803600140008019001200443259165004e320c0f88455012602b404f800701ca0b1c4678025008604dc014800e804f00040048171001600ac5f188bd03ce015c0508000804b000409c80e508ae233a00cc0010012002c76088fd116a23e44658f67004a03940ac80b3058e006420f81051a9200bc7b64025800e0022011c01b000201f403882d70235003e0a881da8013000400d815901ca002c0f380550012003c8dc812f23da231a007c01b0012192c38788f705d201fc01882be8013006c000800b049601540f380e5001e010401780090045003e000801b05d2002c02a81e7005e08bc321893108a20074285800e800b001400dc001001600bc010874e803301540ac824b00f1005e0008171005645a2009c00101ca18ac2438509112e44aa007c7a900cd003628785ce8017002c00780170cea006413b800d0e263bf4387864b23ee03bc05b400d802e19d408e8017003209dc00580130cea00941208eeb001a006c4568f7b00021c542898fc5228d009600b83248033005c33a811d001e005c33a80510182129c0a2845316b224c449c88af1186003419280a30629005e00580068027002c31a400d80a2003c060824904a20564039400b8002004c00780e5001a1e6c28885070272005c00c904d058e11640054019818201440158024802f0004009800d0a221e6c0078675023a0c9406080510056005c76b808f0032096445f80a6802f014406081390a0e0394163815913aa002c8c688ab0962254c2a4400d8002004c0078675002e047419280c100a2009c31b802d02b200340398249048202f413b400d805622b47bd88b90ef6110c00680fb1dd500b600b8675023a0c940138637000200ac028800f0182004c76b808f001a096404488bd1ece1dec221402780261c34007862b0a12121c03a843702a2054c0ac86eb07f609444c48385014a264a00bc001005e000407280130e1a005c027805120960b1c0ac8027241a171405780350e9d009e00b804f20960564028801300021c34013816d1fb6202c16c8f94804f004c3868001101604cc027904b058e009c0c681370a162f4a013c01300020b6438680271daa236c04b40279fb6004a012c17105b23d7c08f40178026000416c80e50e1a003c2898645015e005c3a7904d126224e478482c702b2232447888dd132e041408f8025012e1ca41d385c506a9005e06081710079004e0078013007600b4060805100b6000401380e502f612ac8dc8017094e012c5208c3280b700ec016800f00b6012c59488bd1eba2464000405b804e00ec007804100b6000400b80e502720192013c0111e6a0c9404082e90062009c161405b84ee024a025c01104b20984049403b80760b1c826403b8002391402d8013000a003c33a80e5023a3cd4826801100c2190c07a803b02b2018c02f80290956012c16f878900de347c5d7834100d6104c034406b8022223c3fb816480d3071c607810f1661012e00884ab005e00146ac804b00ce24c449c850b11e2237408f839d074e01aa031c00f0cea0474008806100260b5c02589311ef63d9c478894912e6018c22c819680c70b5c826800f0cea047400880610c8603d40ac8f3500b6004c00280290956019c034806b061e0e8403182bd010a376a035c6370cea0d341a882490fc61a8c248848b070501a600883e3072e0e4c036404b8c86007417d84ab0a16019a009c01300b6012c825406588ba233a025c2c70026012c008806100021e5c032806912622324478801300b619d4793830f009600440ac800101ca01ac3cb80051d9204144ea872900520d441f1888f01361fdc5d240658026012c00880610c8605640358259000200bc3cb80050492019407280110f2e24c47b388c911e225cc08289d50e5200a41ab835507c60e44036c6a5112501ae163879700260004025801100c219d402d8eeb061e3c1c12480e502b201a401ac931119223c401a810480d3190c0178065803a3db417d84532249018613c80928097004c77c40358e520d52009c0010f2e00d40078013237100d63cb800f0182004c00b84df009622f200bcf35064a0ba404082c3002e009e00c8ed680273cd401684870c5611542198965124a0ba47bd8f5100f9003e0588675023a003c1288ed705fa208c00c800d231e004c31b909505c243fc22986e3100a2e2a009c00f01623b5c00c8317231e004c3cd80010a22141c12882fd0c820c9431580830039004e058800f1dae003400c808f064a00a401380130e060ff476890ff1efa185c79b402788c24252009c0b10cea0474007825105fa) (ReplayFast.packedGroup 3 0x18d43fe8a32801b006c0018007000a0004004800f0c86002c336802f00a600e402a9185051e24bc466893112e211542288bd50a1601040098015001a1b943598259002f02341f4401580360ba2009c0070625003e0038001003600240058039230a2334009813702a6003a009c0070006002401483fb019e25b2007c0ff0202010400d8001000600da004c0010016003c01780210011003e007801b00061274867400f800e006c001800b00aa014c01c8001005e003a001c0010036000c00981710022009c072802b00a2030400c8087117a3d9c01986091e6a151c8a34003800a006c0038001004e00542308f350026))) (q (ReplayFast.packedGroup 2 0xe00380030002006c004800d0c8600bc0058ed104ba19b4147804d12e21c82006c001000600240038005005e143c321801d12723d9c46e89731d7e0ce47b58bd1073e0e5475c840d063635aa004c0110007006c0018007000a0004006827f0012002c01c9185119a003c0208013002d003e003801b0e1e) (q (ReplayFast.packedGroup 1 0x400d80090955002e01480018036000c8dc801b00160094000813901ca115c4cf8f35124a23cc7c4894b005e143c01187971f95002e001801b0c95) (ReplayFast.packedGroup 0 0x4003800b000a002400180aa8003)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u89 := (R Z5879 u25 25)
  have u118 := (R Z5886 u54 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529675 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3207,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1000 20),Z4516,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1640,(R Z5214 u39 39),Z1640,Z1640⟩,⟨(R u49 Z2492 49),Z5774,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z308,Z3306,Z308,Z308⟩,⟨Z1176,Z4767,Z1176,Z1176⟩,⟨(R u109 Z1912 109),Z5364,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u118 Z2763 118),Z5856,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3598,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u84 Z1422 84),Z4896,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2133 u106 106),Z5536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u118 Z2878 118)⟩,⟨⟨Z757,Z3832,Z757,Z757⟩,⟨Z1548,Z5074,Z1548,Z1548⟩,⟨(R u109 Z2325 109),(R Z5688 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3250,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),Z4572,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5799 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3323,Z340,Z340⟩,⟨(R u84 Z1219 84),Z4808,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2023,(R Z5394 u39 39),Z2023,Z2023⟩,⟨(R u118 Z2784 118),Z5881,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z554,Z3619,Z554,Z554⟩,⟨Z1481,(R Z4932 u76 76),Z1481,Z1481⟩,⟨Z2231,Z5576,Z2231,Z2231⟩,Z2946⟩,⟨⟨Z783,Z3861,Z783,Z783⟩,⟨Z1566,Z5105,Z1566,Z1566⟩,⟨(R u45 Z2385 45),Z5722,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3077⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3268,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1071 u81 81),(R Z4637 u39 39),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1761,(R Z5286 u39 39),Z1761,Z1761⟩,⟨(R u49 Z2586 49),(R (R Z5820 u39 39) u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u6 Z357 6),Z3388,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u89 (R Z1286 u81 81) 89),(R Z4852 u106 106),(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,⟨Z2049,Z5459,Z2049,Z2049⟩,Z2820⟩,⟨⟨(R u109 Z648 109),Z3691,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1512,(R Z5023 u76 76),Z1512,Z1512⟩,⟨Z2261,(R Z5626 u39 39),Z2261,Z2261⟩,Z2973⟩,⟨⟨Z802,(R Z4020 u39 39),Z802,Z802⟩,⟨Z1584,(R Z5141 u106 106),Z1584,Z1584⟩,⟨Z2452,Z5738,Z2452,Z2452⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3284,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,(R Z4733 u76 76),Z1149,Z1149⟩,⟨Z1855,Z5307,Z1855,Z1855⟩,⟨(R u84 Z2670 84),(R Z5836 u39 39),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z405 u70 70),Z3439,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1373,(R (R Z4876 u39 39) u106 106),Z1373,Z1373⟩,⟨Z2067,(R Z5491 u106 106),Z2067,Z2067⟩,Z2839⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3764,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1531,(R Z5043 u76 76),Z1531,Z1531⟩,⟨(R (R Z2294 u76 76) u106 106),Z5657,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3020⟩,⟨⟨(R Z828 u76 76),(R Z4221 u39 39),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1605,(R Z5171 u39 39),Z1605,Z1605⟩,⟨Z2474,(R Z5754 u106 106),Z2474,Z2474⟩,Z3153⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3220,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u84 Z1009 84),(R Z4528 u106 106),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1646,Z5221,Z1646,Z1646⟩,⟨(R u49 Z2498 49),Z5782,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3310,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1180,Z4778,Z1180,Z1180⟩,⟨(R u118 Z1953 118),Z5368,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2771 118),Z5863,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z512,Z3603,Z512,Z512⟩,⟨(R u84 Z1435 84),Z4902,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u10 Z2156 10),(R Z5543 u39 39),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z2891⟩,⟨⟨Z764,Z3847,Z764,Z764⟩,⟨Z1553,Z5085,Z1553,Z1553⟩,⟨Z2329,Z5704,Z2329,Z2329⟩,Z3045⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3256,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1026,(R Z4589 u39 39),Z1026,Z1026⟩,⟨Z1724,Z5265,Z1724,Z1724⟩,⟨Z2522,Z5804,Z2522,Z2522⟩⟩,⟨⟨Z344,Z3327,Z344,Z344⟩,⟨(R u84 Z1226 84),Z4812,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2027,Z5408,Z2027,Z2027⟩,⟨Z2789,Z5887,Z2789,Z2789⟩⟩,⟨⟨Z558,Z3635,Z558,Z558⟩,⟨(R u89 Z1486 89),(R Z4941 u76 76),(R u89 Z1486 89),(R u89 Z1486 89)⟩,⟨Z2238,(R Z5601 u106 106),Z2238,Z2238⟩,Z2958⟩,⟨⟨Z787,Z3879,Z787,Z787⟩,⟨Z1570,Z5109,Z1570,Z1570⟩,⟨(R u109 Z2409 109),(R Z5726 u39 39),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3081⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3272,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1076,(R Z4648 u39 39),Z1076,Z1076⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),(R Z5292 u106 106),(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u113 Z2603 113),(R Z5824 u39 39),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z384,Z3413,Z384,Z384⟩,⟨(R u10 Z1308 10),Z4856,(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨(R Z2053 u39 39),Z5463,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2827⟩,⟨⟨(R u109 Z657 109),Z3725,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z5028 u76 76),Z1518,Z1518⟩,⟨Z2265,(R Z5634 u106 106),Z2265,Z2265⟩,Z2985⟩,⟨⟨Z807,(R (R Z4092 u39 39) u76 76),Z807,Z807⟩,⟨Z1591,Z5146,Z1591,Z1591⟩,⟨Z2456,Z5742,Z2456,Z2456⟩,Z3103⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3289,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1163,(R Z4746 u76 76),Z1163,Z1163⟩,⟨Z1859,Z5315,Z1859,Z1859⟩,⟨Z2675,(R Z5840 u106 106),Z2675,Z2675⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3471,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1380 89),(R Z4880 u39 39),(R u89 Z1380 89),(R u89 Z1380 89)⟩,⟨Z2073,Z5500,Z2073,Z2073⟩,(R Z2862 u54 54)⟩,⟨⟨Z724,Z3771,Z724,Z724⟩,⟨Z1536,(R Z5050 u76 76),Z1536,Z1536⟩,⟨(R u109 Z2313 109),Z5661,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3024⟩,⟨⟨(R Z908 u2 2),Z4249,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1612,Z5178,Z1612,Z1612⟩,⟨Z2478,Z5759,Z2478,Z2478⟩,(R u118 Z3186 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),Z4544,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1652,(R Z5239 u39 39),Z1652,Z1652⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z5790 u39 39),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z329,Z3314,Z329,Z329⟩,⟨(R u20 Z1193 20),Z4788,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u118 Z1967 118),Z5372,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2775 118),Z5868,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z522,Z3609,Z522,Z522⟩,⟨Z1449,(R (R Z4913 u39 39) u76 76),Z1449,Z1449⟩,⟨Z2199,Z5556,Z2199,Z2199⟩,(R u113 Z2924 113)⟩,⟨⟨Z772,Z3852,Z772,Z772⟩,⟨Z1557,Z5091,Z1557,Z1557⟩,⟨(R u109 Z2357 109),Z5712,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3049⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3260,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1044,Z4612,Z1044,Z1044⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5269 u39 39),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2550 113),Z5810,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z348,Z3375,Z348,Z348⟩,⟨(R u89 Z1264 89),Z4833,(R u89 Z1264 89),(R u89 Z1264 89)⟩,⟨Z2041,Z5416,Z2041,Z2041⟩,Z2809⟩,⟨⟨(R Z562 u76 76),Z3644,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u89 Z1491 89),(R Z4976 u76 76),(R u89 Z1491 89),(R u89 Z1491 89)⟩,⟨Z2242,Z5606,Z2242,Z2242⟩,Z2963⟩,⟨⟨Z794,Z3888,Z794,Z794⟩,⟨Z1575,Z5113,Z1575,Z1575⟩,⟨(R u109 Z2419 109),(R Z5730 u39 39),(R u109 Z2419 109),(R u109 Z2419 109)⟩,Z3088⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3276,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u118 Z1111 118),(R Z4669 u106 106),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),(R Z5297 u106 106),(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R Z2626 u99 99),(R Z5828 u39 39),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z389,Z3420,Z389,Z389⟩,⟨(R u89 Z1321 89),(R Z4860 u39 39),(R u89 Z1321 89),(R u89 Z1321 89)⟩,⟨Z2058,Z5480,Z2058,Z2058⟩,Z2831⟩,⟨⟨Z671,Z3730,Z671,Z671⟩,⟨Z1523,(R (R Z5033 u39 39) u76 76),Z1523,Z1523⟩,⟨Z2273,Z5640,Z2273,Z2273⟩,(R Z2996 u106 106)⟩,⟨⟨Z817,Z4148,Z817,Z817⟩,⟨Z1596,Z5161,Z1596,Z1596⟩,⟨Z2461,Z5746,Z2461,Z2461⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3296,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1167,Z4757,Z1167,Z1167⟩,⟨(R Z1866 u99 99),Z5329,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z5845 u106 106),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u10 Z460 10),Z3495,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1384,(R Z4886 u106 106),Z1384,Z1384⟩,⟨Z2078,Z5504,Z2078,Z2078⟩,(R u118 Z2867 118)⟩,⟨⟨Z741,Z3820,Z741,Z741⟩,⟨Z1540,(R Z5056 u76 76),Z1540,Z1540⟩,⟨(R u109 Z2317 109),Z5668,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3029⟩,⟨⟨(R Z934 u81 81),Z4328,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1627,Z5187,Z1627,Z1627⟩,⟨Z2482,(R Z5764 u39 39),Z2482,Z2482⟩,(R u118 Z3195 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3244,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R Z4557 u39 39),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1656,Z5253,Z1656,Z1656⟩,⟨(R u113 Z2509 113),(R Z5794 u39 39),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z333,Z3319,Z333,Z333⟩,⟨(R u84 Z1209 84),Z4802,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2011,Z5381,Z2011,Z2011⟩,⟨(R u118 Z2780 118),Z5876,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z535,Z3613,Z535,Z535⟩,⟨Z1477,(R Z4928 u76 76),Z1477,Z1477⟩,⟨Z2219,(R Z5571 u106 106),Z2219,Z2219⟩,(R u113 Z2933 113)⟩,⟨⟨Z776,Z3856,Z776,Z776⟩,⟨Z1561,Z5100,Z1561,Z1561⟩,⟨(R u109 Z2364 109),Z5716,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3053⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3264,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1049,(R Z4625 u39 39),Z1049,Z1049⟩,⟨Z1750,Z5276,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2555 113) 118),Z5815,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z352,Z3382,Z352,Z352⟩,⟨(R u89 Z1274 89),Z4844,(R u89 Z1274 89),(R u89 Z1274 89)⟩,⟨Z2045,Z5454,Z2045,Z2045⟩,(R Z2813 u39 39)⟩,⟨⟨(R u10 Z569 10),Z3651,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1503,(R Z5008 u76 76),Z1503,Z1503⟩,⟨Z2251,Z5616,Z2251,Z2251⟩,Z2969⟩,⟨⟨Z798,Z3892,Z798,Z798⟩,⟨Z1579,Z5134,Z1579,Z1579⟩,⟨(R u109 Z2423 109),(R Z5734 u106 106),(R u109 Z2423 109),(R u109 Z2423 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3280,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1129,Z4681,Z1129,Z1129⟩,⟨(R u35 Z1823 35),Z5302,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u84 Z2661 84),(R Z5832 u39 39),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z401 u70 70),Z3427,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1360,(R Z4869 u106 106),Z1360,Z1360⟩,⟨Z2062,(R Z5485 u39 39),Z2062,Z2062⟩,Z2835⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z3760,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1527,(R (R Z5038 u76 76) u106 106),Z1527,Z1527⟩,⟨(R (R Z2290 u76 76) u106 106),Z5651,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3005⟩,⟨⟨(R Z824 u76 76),Z4205,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1601,(R Z5166 u39 39),Z1601,Z1601⟩,⟨Z2469,Z5750,Z2469,Z2469⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),Z3301,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨Z1171,Z4762,Z1171,Z1171⟩,⟨Z1870,Z5358,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R Z5849 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u10 Z471 10),Z3521,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u20 Z1399 20),Z4891,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2082,Z5508,Z2082,Z2082⟩,Z2871⟩,⟨⟨Z751,Z3824,Z751,Z751⟩,⟨Z1544,Z5063,Z1544,Z1544⟩,⟨(R u109 Z2321 109),(R Z5681 u39 39),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3033⟩,⟨⟨(R u84 Z970 84),Z4356,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1633,Z5196,Z1633,Z1633⟩,⟨Z2486,(R Z5769 u106 106),Z2486,Z2486⟩,(R u118 Z3199 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1002 20),Z4520,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1642,Z5217,Z1642,Z1642⟩,⟨(R u49 Z2494 49),Z5778,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z314,Z3307,Z314,Z314⟩,⟨Z1177,Z4769,Z1177,Z1177⟩,⟨Z1920,(R Z5365 u39 39),Z1920,Z1920⟩,⟨(R u118 Z2768 118),Z5858,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3599,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R u84 Z1425 84),Z4897,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2150,Z5539,Z2150,Z2150⟩,(R u118 Z2880 118)⟩,⟨⟨Z758,Z3842,Z758,Z758⟩,⟨Z1549,Z5075,Z1549,Z1549⟩,⟨(R u109 Z2326 109),(R Z5689 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),Z4580,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5800 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3324,Z341,Z341⟩,⟨(R u84 Z1220 84),Z4809,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2024 u99 99),(R Z5400 u106 106),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2785 118),Z5882,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z555,Z3620,Z555,Z555⟩,⟨Z1482,(R Z4933 u76 76),Z1482,Z1482⟩,⟨Z2234,Z5580,Z2234,Z2234⟩,Z2949⟩,⟨⟨Z784,Z3866,Z784,Z784⟩,⟨Z1567,Z5106,Z1567,Z1567⟩,⟨(R u45 Z2386 45),Z5723,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3078⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3269,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1072 u81 81),(R Z4640 u39 39),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z1762 u106 106),(R Z5287 u39 39),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R (R Z5821 u39 39) u106 106),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z362,Z3390,Z362,Z362⟩,⟨(R u89 (R Z1287 u81 81) 89),Z4853,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨Z2050,Z5460,Z2050,Z2050⟩,Z2821⟩,⟨⟨(R u109 Z651 109),Z3694,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1513,(R Z5024 u76 76),Z1513,Z1513⟩,⟨Z2262,(R Z5627 u39 39),Z2262,Z2262⟩,Z2976⟩,⟨⟨Z803,Z4032,Z803,Z803⟩,⟨Z1585,Z5142,Z1585,Z1585⟩,⟨Z2453,Z5739,Z2453,Z2453⟩,Z3100⟩⟩,⟨⟨⟨(R u6 Z249 6),Z3286,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1157,(R Z4736 u76 76),Z1157,Z1157⟩,⟨Z1856,Z5308,Z1856,Z1856⟩,⟨(R u84 Z2672 84),(R Z5837 u39 39),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z406,Z3460,Z406,Z406⟩,⟨Z1377,(R Z4877 u39 39),Z1377,Z1377⟩,⟨Z2068,(R Z5493 u106 106),Z2068,Z2068⟩,Z2840⟩,⟨⟨(R Z720 u74 74),Z3765,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1532,(R Z5044 u76 76),Z1532,Z1532⟩,⟨(R u45 Z2297 45),Z5658,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3021⟩,⟨⟨(R Z829 u76 76),(R Z4224 u39 39),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1606,(R Z5174 u106 106),Z1606,Z1606⟩,⟨Z2475,Z5756,Z2475,Z2475⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3229,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z4532,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1647,Z5224,Z1647,Z1647⟩,⟨(R u49 Z2499 49),Z5783,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3311,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1181,Z4782,Z1181,Z1181⟩,⟨(R u118 Z1956 118),Z5369,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2772 118),Z5864,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z515,Z3604,Z515,Z515⟩,⟨(R u84 Z1438 84),(R Z4906 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2189,(R Z5544 u106 106),Z2189,Z2189⟩,Z2893⟩,⟨⟨Z767,Z3848,Z767,Z767⟩,⟨Z1554,Z5086,Z1554,Z1554⟩,⟨(R u45 Z2330 45),Z5706,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3046⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3257,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,(R Z4596 u106 106),Z1031,Z1031⟩,⟨Z1726,Z5266,Z1726,Z1726⟩,⟨(R u49 Z2530 49),Z5806,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z345,Z3328,Z345,Z345⟩,⟨(R u84 Z1227 84),(R Z4818 u39 39),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2028 u99 99),Z5411,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2792,Z5888,Z2792,Z2792⟩⟩,⟨⟨(R Z559 u76 76),Z3637,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1487,(R (R Z4958 u39 39) u76 76),Z1487,Z1487⟩,⟨(R Z2239 u99 99),Z5602,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2959⟩,⟨⟨Z788,Z3880,Z788,Z788⟩,⟨Z1571,Z5110,Z1571,Z1571⟩,⟨(R u109 Z2410 109),(R Z5727 u39 39),(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3082⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3273,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u6 Z1084 6),(R Z4656 u106 106),(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),(R Z5293 u106 106),(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u113 Z2612 113),(R Z5825 u39 39),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z386,Z3415,Z386,Z386⟩,⟨(R u89 Z1315 89),Z4857,(R u89 Z1315 89),(R u89 Z1315 89)⟩,⟨(R Z2054 u39 39),Z5468,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z2828⟩,⟨⟨(R u109 Z659 109),Z3726,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R (R (R Z5029 u39 39) u76 76) u106 106),Z1519,Z1519⟩,⟨Z2266,(R Z5635 u106 106),Z2266,Z2266⟩,(R Z2993 u106 106)⟩,⟨⟨Z811,(R (R Z4096 u76 76) u106 106),Z811,Z811⟩,⟨Z1592,Z5147,Z1592,Z1592⟩,⟨Z2457,Z5743,Z2457,Z2457⟩,Z3104⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3291,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1164,Z4752,Z1164,Z1164⟩,⟨Z1861,Z5316,Z1861,Z1861⟩,⟨Z2681,(R Z5842 u106 106),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z3472,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1381 89),(R Z4881 u39 39),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2074,Z5501,Z2074,Z2074⟩,(R Z2864 u54 54)⟩,⟨⟨Z729,Z3773,Z729,Z729⟩,⟨Z1537,(R Z5052 u76 76),Z1537,Z1537⟩,⟨(R u109 Z2314 109),Z5662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3025⟩,⟨⟨(R u84 Z920 84),Z4252,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1614,Z5180,Z1614,Z1614⟩,⟨Z2479,Z5760,Z2479,Z2479⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3241,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1014 84),Z4549,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1653,Z5241,Z1653,Z1653⟩,⟨(R u113 Z2506 113),(R Z5791 u39 39),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z330,Z3315,Z330,Z330⟩,⟨(R u20 Z1199 20),(R Z4791 u39 39),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z1972 u70 70),Z5377,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u118 Z2776 118),Z5870,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z531,Z3610,Z531,Z531⟩,⟨(R u89 Z1474 89),(R Z4915 u76 76),(R u89 Z1474 89),(R u89 Z1474 89)⟩,⟨(R u35 Z2209 35),(R Z5560 u39 39),(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u113 Z2927 113)⟩,⟨⟨Z773,Z3853,Z773,Z773⟩,⟨Z1558,Z5097,Z1558,Z1558⟩,⟨(R u109 Z2358 109),Z5713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3050⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3261,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1045,Z4620,Z1045,Z1045⟩,⟨(R (R Z1735 u2 2) u33 33),(R Z5270 u106 106),(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,⟨(R u113 Z2551 113),Z5811,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z349,Z3376,Z349,Z349⟩,⟨(R u89 Z1265 89),Z4839,(R u89 Z1265 89),(R u89 Z1265 89)⟩,⟨Z2042,Z5443,Z2042,Z2042⟩,(R Z2810 u39 39)⟩,⟨⟨(R Z563 u76 76),Z3645,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1497,(R Z4998 u76 76),Z1497,Z1497⟩,⟨Z2243,Z5607,Z2243,Z2243⟩,Z2965⟩,⟨⟨Z795,Z3889,Z795,Z795⟩,⟨Z1576,Z5114,Z1576,Z1576⟩,⟨(R u109 Z2420 109),(R Z5731 u39 39),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3089⟩⟩,⟨⟨⟨(R u6 (R u1 Z199 1) 6),Z3277,(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,⟨(R u118 Z1117 118),(R Z4672 u106 106),(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨Z1818,Z5298,Z1818,Z1818⟩,⟨(R u20 Z2646 20),(R Z5829 u39 39),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z397,Z3422,Z397,Z397⟩,⟨(R u89 Z1323 89),Z4863,(R u89 Z1323 89),(R u89 Z1323 89)⟩,⟨Z2059,(R Z5482 u39 39),Z2059,Z2059⟩,Z2832⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z3732,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1524,(R (R Z5035 u39 39) u76 76),Z1524,Z1524⟩,⟨Z2274,Z5643,Z2274,Z2274⟩,(R Z2997 u106 106)⟩,⟨⟨Z818,(R Z4157 u39 39),Z818,Z818⟩,⟨Z1597,Z5162,Z1597,Z1597⟩,⟨Z2466,Z5747,Z2466,Z2466⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z3297,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨Z1168,Z4758,Z1168,Z1168⟩,⟨(R Z1867 u99 99),Z5330,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z5846 u106 106),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u10 Z462 10),Z3515,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1386,(R Z4888 u106 106),Z1386,Z1386⟩,⟨Z2079,Z5505,Z2079,Z2079⟩,(R u118 Z2868 118)⟩,⟨⟨Z745,Z3821,Z745,Z745⟩,⟨Z1541,Z5057,Z1541,Z1541⟩,⟨(R u109 Z2318 109),Z5671,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3030⟩,⟨⟨(R u84 Z967 84),Z4332,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1629,Z5188,Z1629,Z1629⟩,⟨Z2483,(R Z5765 u39 39),Z2483,Z2483⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3245,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1018 84),(R Z4560 u39 39),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1657,Z5254,Z1657,Z1657⟩,⟨(R u113 Z2511 113),(R Z5796 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3320,Z334,Z334⟩,⟨(R u84 Z1213 84),Z4804,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2012,(R Z5391 u39 39),Z2012,Z2012⟩,⟨(R u118 Z2781 118),Z5877,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z536,Z3614,Z536,Z536⟩,⟨(R u89 Z1478 89),(R (R Z4929 u39 39) u76 76),(R u89 Z1478 89),(R u89 Z1478 89)⟩,⟨Z2221,Z5572,Z2221,Z2221⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z777,Z3857,Z777,Z777⟩,⟨Z1562,Z5101,Z1562,Z1562⟩,⟨(R u109 Z2365 109),(R Z5717 u39 39),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3055⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3265,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,(R Z4629 u39 39),Z1051,Z1051⟩,⟨Z1751,Z5280,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z5817 u39 39) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3384,Z353,Z353⟩,⟨(R u89 (R Z1282 u81 81) 89),Z4849,(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,⟨Z2046,Z5455,Z2046,Z2046⟩,Z2816⟩,⟨⟨Z572,Z3654,Z572,Z572⟩,⟨Z1504,(R Z5011 u76 76),Z1504,Z1504⟩,⟨Z2252,Z5620,Z2252,Z2252⟩,Z2970⟩,⟨⟨Z799,(R Z3942 u39 39),Z799,Z799⟩,⟨Z1580,Z5137,Z1580,Z1580⟩,⟨(R u109 Z2424 109),(R Z5735 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3281,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,Z4696,Z1143,Z1143⟩,⟨(R u35 Z1825 35),Z5303,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u84 Z2663 84),(R Z5833 u39 39),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z402 u70 70),Z3428,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u89 Z1368 89),Z4870,(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨Z2063,(R Z5487 u39 39),Z2063,Z2063⟩,Z2836⟩,⟨⟨Z700,Z3761,Z700,Z700⟩,⟨Z1528,(R (R Z5039 u76 76) u106 106),Z1528,Z1528⟩,⟨(R (R Z2291 u76 76) u106 106),Z5652,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3006⟩,⟨⟨(R Z825 u76 76),Z4209,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1602,(R Z5167 u39 39),Z1602,Z1602⟩,⟨Z2470,Z5751,Z2470,Z2470⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u6 (R Z273 u2 2) 6),Z3302,(R u6 (R Z273 u2 2) 6),(R u6 (R Z273 u2 2) 6)⟩,⟨Z1173,Z4763,Z1173,Z1173⟩,⟨(R u109 Z1899 109),Z5359,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u113 Z2720 113),(R Z5851 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u10 Z472 10),Z3522,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u20 Z1402 20),Z4892,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u45 Z2084 45),(R Z5525 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2874⟩,⟨⟨Z752,Z3825,Z752,Z752⟩,⟨Z1545,Z5069,Z1545,Z1545⟩,⟨(R u109 Z2322 109),(R Z5682 u39 39),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3034⟩,⟨⟨(R u84 Z971 84),Z4465,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1635,Z5197,Z1635,Z1635⟩,⟨Z2487,(R Z5770 u106 106),Z2487,Z2487⟩,(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3216,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1006 20),(R Z4521 u39 39),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1644,Z5218,Z1644,Z1644⟩,⟨(R u49 Z2495 49),Z5779,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z321,Z3308,Z321,Z321⟩,⟨Z1178,Z4774,Z1178,Z1178⟩,⟨Z1924,(R Z5366 u106 106),Z1924,Z1924⟩,⟨(R u118 Z2769 118),Z5859,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3601,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u84 Z1429 84),Z4899,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u10 Z2151 10),Z5540,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R u118 Z2881 118)⟩,⟨⟨Z759,Z3843,Z759,Z759⟩,⟨Z1550,Z5077,Z1550,Z1550⟩,⟨(R u109 Z2327 109),(R Z5690 u106 106),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3043⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3254,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1023,Z4584,Z1023,Z1023⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R Z5801 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z342,Z3325,Z342,Z342⟩,⟨(R u84 Z1221 84),Z4810,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2025 u99 99),Z5403,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2786 118),Z5884,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,⟨(R u89 Z1484 89),(R Z4934 u76 76),(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R Z2236 u99 99),Z5583,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2952⟩,⟨⟨Z785,Z3868,Z785,Z785⟩,⟨Z1568,(R Z5107 u39 39),Z1568,Z1568⟩,⟨(R u45 Z2394 45),Z5724,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3079⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3270,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1074 u81 81),(R Z4641 u39 39),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1763 u106 106),(R Z5288 u39 39),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z5822 u39 39) u106 106),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u6 Z368 6),Z3395,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1288,Z4854,Z1288,Z1288⟩,⟨(R Z2051 u39 39),Z5461,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2822⟩,⟨⟨(R u109 Z653 109),Z3696,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1514,(R Z5025 u76 76),Z1514,Z1514⟩,⟨Z2263,(R Z5628 u39 39),Z2263,Z2263⟩,Z2979⟩,⟨⟨Z805,Z4045,Z805,Z805⟩,⟨Z1586,Z5143,Z1586,Z1586⟩,⟨Z2454,Z5740,Z2454,Z2454⟩,Z3101⟩⟩,⟨⟨⟨(R u6 Z250 6),Z3287,(R u6 Z250 6),(R u6 Z250 6)⟩,⟨Z1158,(R (R Z4743 u39 39) u76 76),Z1158,Z1158⟩,⟨Z1857,Z5309,Z1857,Z1857⟩,⟨(R u84 Z2673 84),(R Z5838 u106 106),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3469,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u89 Z1378 89),(R Z4878 u39 39),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2069,Z5494,Z2069,Z2069⟩,Z2848⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3767,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1533,(R Z5046 u76 76),Z1533,Z1533⟩,⟨(R u45 Z2300 45),Z5659,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3022⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4228 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1609,(R Z5175 u106 106),Z1609,Z1609⟩,⟨Z2476,Z5757,Z2476,Z2476⟩,Z3171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3235,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1011 84),Z4536,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1648,(R Z5228 u106 106),Z1648,Z1648⟩,⟨(R u49 Z2501 49),Z5785,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3312,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1187 20),Z4784,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u118 Z1962 118),Z5370,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2773 118),Z5865,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z518,Z3606,Z518,Z518⟩,⟨(R Z1443 u76 76),(R Z4907 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u35 Z2197 35),Z5554,(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R u49 Z2895 49)⟩,⟨⟨Z768,Z3849,Z768,Z768⟩,⟨Z1555,Z5087,Z1555,Z1555⟩,⟨(R u45 Z2331 45),Z5708,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3258,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1037,Z4604,Z1037,Z1037⟩,⟨Z1729,Z5267,Z1729,Z1729⟩,⟨(R u49 Z2531 49),Z5807,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z346,Z3372,Z346,Z346⟩,⟨Z1232,Z4820,Z1232,Z1232⟩,⟨(R Z2029 u99 99),Z5414,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2796,Z5889,Z2796,Z2796⟩⟩,⟨⟨(R Z560 u76 76),Z3641,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1488,(R Z4962 u76 76),Z1488,Z1488⟩,⟨(R Z2240 u99 99),Z5603,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z2960⟩,⟨⟨Z790,Z3881,Z790,Z790⟩,⟨Z1572,Z5111,Z1572,Z1572⟩,⟨(R u109 Z2411 109),(R Z5728 u39 39),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3084⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3274,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u118 Z1106 118),(R Z4660 u106 106),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),(R Z5294 u106 106),(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u113 Z2614 113),(R Z5826 u39 39),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z387,Z3417,Z387,Z387⟩,⟨(R u89 Z1318 89),Z4858,(R u89 Z1318 89),(R u89 Z1318 89)⟩,⟨(R Z2055 u39 39),Z5472,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2829⟩,⟨⟨(R u109 Z660 109),Z3727,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,(R (R Z5030 u39 39) u76 76),Z1521,Z1521⟩,⟨Z2267,Z5638,Z2267,Z2267⟩,Z2994⟩,⟨⟨Z812,(R Z4117 u76 76),Z812,Z812⟩,⟨Z1593,(R Z5149 u39 39),Z1593,Z1593⟩,⟨Z2458,Z5744,Z2458,Z2458⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3293,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1165,Z4753,Z1165,Z1165⟩,⟨Z1862,Z5322,Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R Z5843 u106 106),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3473,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1382 89),(R Z4882 u39 39),(R u89 Z1382 89),(R u89 Z1382 89)⟩,⟨Z2075,Z5502,Z2075,Z2075⟩,Z2865⟩,⟨⟨Z730,Z3774,Z730,Z730⟩,⟨Z1538,(R Z5053 u76 76),Z1538,Z1538⟩,⟨(R u109 Z2315 109),(R Z5665 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3026⟩,⟨⟨(R u84 Z921 84),Z4269,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1616,Z5183,Z1616,Z1616⟩,⟨Z2480,(R (R Z5761 u39 39) u106 106),Z2480,Z2480⟩,(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1015 84),Z4552,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1654,Z5243,Z1654,Z1654⟩,⟨(R u113 Z2507 113),(R Z5792 u39 39),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z331,Z3316,Z331,Z331⟩,⟨(R u20 Z1200 20),Z4794,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2006,Z5378,Z2006,Z2006⟩,⟨(R u118 Z2777 118),Z5871,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z533,Z3611,Z533,Z533⟩,⟨Z1475,(R Z4926 u76 76),Z1475,Z1475⟩,⟨Z2212,(R Z5567 u106 106),Z2212,Z2212⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z774,Z3854,Z774,Z774⟩,⟨Z1559,Z5098,Z1559,Z1559⟩,⟨(R u109 Z2359 109),Z5714,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3262,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R (R Z4621 u39 39) u106 106),Z1046,Z1046⟩,⟨(R (R Z1736 u2 2) u33 33),Z5272,(R (R Z1736 u2 2) u33 33),(R (R Z1736 u2 2) u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z5813,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z350,Z3378,Z350,Z350⟩,⟨(R u89 Z1267 89),(R Z4841 u39 39),(R u89 Z1267 89),(R u89 Z1267 89)⟩,⟨Z2043,Z5450,Z2043,Z2043⟩,(R Z2811 u39 39)⟩,⟨⟨Z564,Z3647,Z564,Z564⟩,⟨Z1500,(R (R Z5004 u39 39) u76 76),Z1500,Z1500⟩,⟨Z2246,(R Z5609 u39 39),Z2246,Z2246⟩,Z2967⟩,⟨⟨Z796,Z3890,Z796,Z796⟩,⟨Z1577,Z5127,Z1577,Z1577⟩,⟨(R u109 Z2421 109),(R Z5732 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3090⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3278,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u118 Z1120 118),Z4673,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u35 Z1819 35),Z5299,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u20 Z2647 20),(R Z5830 u39 39),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z399,Z3424,Z399,Z399⟩,⟨(R Z1340 u74 74),Z4867,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2060,(R Z5483 u39 39),Z2060,Z2060⟩,Z2833⟩,⟨⟨(R u10 Z683 10),Z3756,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1525,(R (R Z5036 u76 76) u106 106),Z1525,Z1525⟩,⟨Z2276,Z5647,Z2276,Z2276⟩,(R Z2998 u106 106)⟩,⟨⟨Z819,(R Z4160 u39 39),Z819,Z819⟩,⟨Z1598,Z5164,Z1598,Z1598⟩,⟨Z2467,Z5748,Z2467,Z2467⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u6 (R Z269 u2 2) 6),Z3298,(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,⟨Z1169,(R Z4760 u39 39),Z1169,Z1169⟩,⟨(R Z1868 u99 99),Z5341,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z5847 u106 106),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u10 Z463 10),Z3517,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1387,Z4889,Z1387,Z1387⟩,⟨Z2080,Z5506,Z2080,Z2080⟩,(R u118 Z2869 118)⟩,⟨⟨Z748,Z3822,Z748,Z748⟩,⟨Z1542,Z5058,Z1542,Z1542⟩,⟨(R u109 Z2319 109),Z5675,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3031⟩,⟨⟨(R u84 Z968 84),(R Z4340 u39 39),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1630,Z5189,Z1630,Z1630⟩,⟨Z2484,(R Z5766 u39 39),Z2484,Z2484⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R Z4564 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1658,Z5255,Z1658,Z1658⟩,⟨(R u113 Z2512 113),(R Z5797 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,Z3321,Z335,Z335⟩,⟨(R u84 Z1214 84),(R Z4805 u39 39),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2013,(R Z5392 u39 39),Z2013,Z2013⟩,⟨(R u118 Z2782 118),Z5878,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z537,Z3616,Z537,Z537⟩,⟨(R u89 Z1479 89),(R (R Z4930 u76 76) u106 106),(R u89 Z1479 89),(R u89 Z1479 89)⟩,⟨Z2222,Z5573,Z2222,Z2222⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z778,Z3858,Z778,Z778⟩,⟨Z1563,Z5102,Z1563,Z1563⟩,⟨(R Z2381 u106 106),Z5720,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3058⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3266,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1064,(R Z4632 u39 39),Z1064,Z1064⟩,⟨(R Z1759 u106 106),Z5281,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),(R (R Z5818 u39 39) u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u6 Z354 6),Z3385,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u89 (R Z1283 u81 81) 89),Z4850,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,⟨Z2047,(R Z5456 u39 39),Z2047,Z2047⟩,Z2818⟩,⟨⟨(R u10 Z578 10),Z3689,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1505,(R (R Z5013 u39 39) u76 76),Z1505,Z1505⟩,⟨Z2255,Z5621,Z2255,Z2255⟩,Z2971⟩,⟨⟨Z800,Z4008,Z800,Z800⟩,⟨Z1581,Z5138,Z1581,Z1581⟩,⟨Z2433,(R Z5736 u106 106),Z2433,Z2433⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3282,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,Z4708,Z1144,Z1144⟩,⟨Z1829,Z5305,Z1829,Z1829⟩,⟨(R u84 Z2664 84),(R Z5834 u39 39),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z403 u70 70),Z3430,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u89 Z1370 89),Z4871,(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2064,(R Z5488 u106 106),Z2064,Z2064⟩,Z2837⟩,⟨⟨Z713,Z3762,Z713,Z713⟩,⟨Z1529,(R (R Z5041 u76 76) u106 106),Z1529,Z1529⟩,⟨(R (R Z2292 u76 76) u106 106),Z5653,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3009⟩,⟨⟨(R Z826 u76 76),Z4212,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1603,(R Z5169 u39 39),Z1603,Z1603⟩,⟨Z2472,Z5752,Z2472,Z2472⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z300,Z3303,Z300,Z300⟩,⟨Z1174,Z4764,Z1174,Z1174⟩,⟨(R u109 Z1906 109),Z5362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2725 113),Z5853,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u10 Z475 10),Z3524,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u20 Z1411 20),Z4894,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u109 Z2121 109),(R Z5534 u39 39),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2875⟩,⟨⟨Z755,Z3829,Z755,Z755⟩,⟨Z1546,Z5072,Z1546,Z1546⟩,⟨(R u109 Z2323 109),(R Z5683 u39 39),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3035⟩,⟨⟨(R u84 Z972 84),Z4472,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1636,Z5207,Z1636,Z1636⟩,⟨(R u49 Z2490 49),(R Z5771 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3218,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),(R Z4524 u39 39),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1645,Z5219,Z1645,Z1645⟩,⟨(R u49 Z2496 49),Z5780,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3309,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1179,(R Z4776 u39 39),Z1179,Z1179⟩,⟨(R u6 Z1937 6),Z5367,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u118 Z2770 118),Z5862,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3602,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u84 Z1431 84),Z4900,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u10 Z2152 10),Z5541,(R u10 Z2152 10),(R u10 Z2152 10)⟩,(R u118 Z2882 118)⟩,⟨⟨Z761,Z3845,Z761,Z761⟩,⟨Z1552,Z5078,Z1552,Z1552⟩,⟨(R u109 Z2328 109),Z5701,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3044⟩⟩,⟨⟨⟨Z88,Z3255,Z88,Z88⟩,⟨Z1025,Z4588,Z1025,Z1025⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5803,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z343,Z3326,Z343,Z343⟩,⟨(R u84 Z1225 84),Z4811,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2026 u99 99),Z5405,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2787,Z5885,Z2787,Z2787⟩⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,⟨(R u89 Z1485 89),(R Z4935 u76 76),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R Z2237 u99 99),Z5585,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2957⟩,⟨⟨Z786,Z3876,Z786,Z786⟩,⟨Z1569,(R Z5108 u106 106),Z1569,Z1569⟩,⟨(R u45 Z2398 45),(R (R Z5725 u39 39) u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3271,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1075 u81 81),(R Z4645 u39 39),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u35 Z1773 35),(R Z5290 u39 39),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2602 113),(R Z5823 u39 39),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z378,Z3412,Z378,Z378⟩,⟨(R u10 Z1307 10),Z4855,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R Z2052 u39 39),Z5462,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2823⟩,⟨⟨(R u109 Z654 109),Z3716,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1515,(R Z5026 u76 76),Z1515,Z1515⟩,⟨Z2264,(R Z5632 u106 106),Z2264,Z2264⟩,Z2983⟩,⟨⟨Z806,(R Z4056 u76 76),Z806,Z806⟩,⟨Z1588,Z5144,Z1588,Z1588⟩,⟨Z2455,Z5741,Z2455,Z2455⟩,Z3102⟩⟩,⟨⟨⟨(R u6 Z251 6),Z3288,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨Z1159,(R Z4745 u76 76),Z1159,Z1159⟩,⟨Z1858,Z5311,Z1858,Z1858⟩,⟨(R u84 Z2674 84),(R Z5839 u106 106),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z443 65),Z3470,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1379 89),(R Z4879 u39 39),(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2071,Z5499,Z2071,Z2071⟩,(R Z2861 u54 54)⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3769,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1535,(R Z5048 u76 76),Z1535,Z1535⟩,⟨(R u45 Z2305 45),Z5660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3023⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,(R Z5177 u106 106),Z1610,Z1610⟩,⟨Z2477,Z5758,Z2477,Z2477⟩,(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3238,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1012 84),Z4540,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1651,Z5232,Z1651,Z1651⟩,⟨(R u49 Z2503 49),Z5787,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3313,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u20 Z1188 20),Z4787,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u118 Z1964 118),Z5371,(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨(R u118 Z2774 118),Z5867,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z519,Z3608,Z519,Z519⟩,⟨Z1447,(R Z4910 u76 76),Z1447,Z1447⟩,⟨(R u35 Z2198 35),Z5555,(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u113 Z2921 113)⟩,⟨⟨Z771,Z3850,Z771,Z771⟩,⟨Z1556,Z5090,Z1556,Z1556⟩,⟨(R u45 Z2335 45),(R Z5709 u39 39),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3048⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3259,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1038,Z4608,Z1038,Z1038⟩,⟨(R Z1733 u33 33),Z5268,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z5808,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z347,Z3373,Z347,Z347⟩,⟨(R u89 Z1262 89),(R Z4831 u106 106),(R u89 Z1262 89),(R u89 Z1262 89)⟩,⟨Z2030,Z5415,Z2030,Z2030⟩,⟨(R Z2808 u39 39),Z5890,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),Z3642,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u89 Z1490 89),(R Z4965 u76 76),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R Z2241 u99 99),Z5605,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z2962⟩,⟨⟨Z792,Z3887,Z792,Z792⟩,⟨Z1573,Z5112,Z1573,Z1573⟩,⟨(R u109 Z2412 109),(R Z5729 u39 39),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3086⟩⟩,⟨⟨⟨Z194,Z3275,Z194,Z194⟩,⟨(R u118 Z1109 118),(R Z4668 u106 106),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5295 u106 106),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2616 113),(R Z5827 u39 39),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z388,Z3418,Z388,Z388⟩,⟨(R u89 Z1319 89),Z4859,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨Z2057,Z5477,Z2057,Z2057⟩,Z2830⟩,⟨⟨Z665,Z3729,Z665,Z665⟩,⟨Z1522,(R (R Z5031 u39 39) u76 76),Z1522,Z1522⟩,⟨Z2268,Z5639,Z2268,Z2268⟩,(R Z2995 u106 106)⟩,⟨⟨Z813,Z4121,Z813,Z813⟩,⟨Z1595,Z5156,Z1595,Z1595⟩,⟨Z2460,Z5745,Z2460,Z2460⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3295,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1166,Z4754,Z1166,Z1166⟩,⟨(R Z1865 u99 99),Z5326,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z5844 u106 106),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3475,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1383 89),(R Z4883 u106 106),(R u89 Z1383 89),(R u89 Z1383 89)⟩,⟨Z2077,Z5503,Z2077,Z2077⟩,(R Z2866 u54 54)⟩,⟨⟨Z732,Z3818,Z732,Z732⟩,⟨Z1539,(R Z5055 u76 76),Z1539,Z1539⟩,⟨(R u109 Z2316 109),Z5667,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3028⟩,⟨⟨(R u84 Z923 84),Z4272,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1622,Z5186,Z1622,Z1622⟩,⟨Z2481,(R Z5763 u39 39),Z2481,Z2481⟩,(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3243,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1016 84),Z4556,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1655,(R Z5251 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2508 113),(R Z5793 u39 39),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z332,Z3317,Z332,Z332⟩,⟨(R u20 Z1201 20),Z4795,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2007,Z5380,Z2007,Z2007⟩,⟨(R u118 Z2779 118),Z5874,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z534,Z3612,Z534,Z534⟩,⟨Z1476,(R Z4927 u76 76),Z1476,Z1476⟩,⟨Z2218,(R Z5568 u106 106),Z2218,Z2218⟩,(R u113 Z2930 113)⟩,⟨⟨Z775,Z3855,Z775,Z775⟩,⟨Z1560,Z5099,Z1560,Z1560⟩,⟨(R u109 Z2363 109),Z5715,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3263,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1048,(R (R Z4624 u39 39) u106 106),Z1048,Z1048⟩,⟨(R (R Z1737 u2 2) u33 33),Z5273,(R (R Z1737 u2 2) u33 33),(R (R Z1737 u2 2) u33 33)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z5814,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z351,Z3380,Z351,Z351⟩,⟨(R u89 Z1273 89),Z4843,(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨Z2044,Z5453,Z2044,Z2044⟩,(R Z2812 u39 39)⟩,⟨⟨(R u10 Z566 10),Z3649,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1501,(R Z5006 u76 76),Z1501,Z1501⟩,⟨Z2249,Z5612,Z2249,Z2249⟩,Z2968⟩,⟨⟨Z797,Z3891,Z797,Z797⟩,⟨Z1578,(R Z5131 u106 106),Z1578,Z1578⟩,⟨(R u109 Z2422 109),(R Z5733 u106 106),(R u109 Z2422 109),(R u109 Z2422 109)⟩,Z3091⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3279,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1123 u70 70),Z4676,(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨(R u35 Z1820 35),Z5300,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u20 Z2648 20),(R Z5831 u39 39),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R Z400 u70 70),Z3425,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1341,(R Z4868 u39 39),Z1341,Z1341⟩,⟨Z2061,(R Z5484 u39 39),Z2061,Z2061⟩,Z2834⟩,⟨⟨(R u6 Z685 6),Z3758,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1526,(R (R Z5037 u76 76) u106 106),Z1526,Z1526⟩,⟨Z2285,Z5649,Z2285,Z2285⟩,Z2999⟩,⟨⟨Z823,Z4185,Z823,Z823⟩,⟨Z1600,(R (R Z5165 u39 39) u106 106),Z1600,Z1600⟩,⟨Z2468,Z5749,Z2468,Z2468⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),Z3300,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨Z1170,(R Z4761 u106 106),Z1170,Z1170⟩,⟨(R Z1869 u99 99),Z5352,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2718 113),(R Z5848 u106 106),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u10 Z466 10),Z3519,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1392,Z4890,Z1392,Z1392⟩,⟨Z2081,Z5507,Z2081,Z2081⟩,(R u118 Z2870 118)⟩,⟨⟨Z749,Z3823,Z749,Z749⟩,⟨Z1543,Z5062,Z1543,Z1543⟩,⟨(R u109 Z2320 109),Z5676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3032⟩,⟨⟨(R u84 Z969 84),Z4352,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1631,Z5191,Z1631,Z1631⟩,⟨Z2485,(R Z5767 u39 39),Z2485,Z2485⟩,(R u118 Z3198 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3248,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z1020 84),Z4568,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u39 39),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5798 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z336,Z3322,Z336,Z336⟩,⟨(R u84 Z1215 84),Z4807,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2019,(R Z5393 u39 39),Z2019,Z2019⟩,⟨(R u118 Z2783 118),Z5880,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z538,Z3618,Z538,Z538⟩,⟨(R u89 Z1480 89),(R Z4931 u76 76),(R u89 Z1480 89),(R u89 Z1480 89)⟩,⟨Z2225,Z5574,Z2225,Z2225⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z782,Z3860,Z782,Z782⟩,⟨Z1565,Z5104,Z1565,Z1565⟩,⟨(R u45 Z2383 45),Z5721,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3064⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3267,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1070 u81 81),(R Z4636 u39 39),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z1760 u106 106),Z5282,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,(R (R Z5819 u39 39) u106 106),Z2575,Z2575⟩⟩,⟨⟨(R u6 Z355 6),Z3386,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨(R u89 (R Z1285 u81 81) 89),(R Z4851 u39 39),(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,⟨Z2048,Z5458,Z2048,Z2048⟩,Z2819⟩,⟨⟨Z590,Z3690,Z590,Z590⟩,⟨Z1511,(R (R Z5014 u76 76) u106 106),Z1511,Z1511⟩,⟨Z2258,Z5622,Z2258,Z2258⟩,Z2972⟩,⟨⟨Z801,(R Z4017 u39 39),Z801,Z801⟩,⟨Z1582,(R Z5140 u39 39),Z1582,Z1582⟩,⟨Z2435,(R Z5737 u106 106),Z2435,Z2435⟩,Z3097⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3283,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1145,Z4720,Z1145,Z1145⟩,⟨Z1844,Z5306,Z1844,Z1844⟩,⟨(R u84 Z2669 84),(R Z5835 u39 39),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z404,Z3434,Z404,Z404⟩,⟨(R u89 Z1371 89),Z4872,(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨Z2065,(R Z5490 u106 106),Z2065,Z2065⟩,Z2838⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3763,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1530,(R Z5042 u76 76),Z1530,Z1530⟩,⟨(R Z2293 u76 76),(R Z5656 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3018⟩,⟨⟨Z827,Z4216,Z827,Z827⟩,⟨Z1604,(R Z5170 u39 39),Z1604,Z1604⟩,⟨Z2473,(R Z5753 u39 39),Z2473,Z2473⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z303,Z3304,Z303,Z303⟩,⟨Z1175,Z4766,Z1175,Z1175⟩,⟨(R u109 Z1911 109),Z5363,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u113 Z2726 113),Z5855,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3525,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u20 Z1414 20),Z4895,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u109 Z2128 109),(R Z5535 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u118 Z2877 118)⟩,⟨⟨Z756,Z3830,Z756,Z756⟩,⟨Z1547,Z5073,Z1547,Z1547⟩,⟨(R u109 Z2324 109),(R Z5686 u39 39),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3037⟩,⟨⟨(R Z988 u81 81),(R Z4481 u39 39),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1638,Z5211,Z1638,Z1638⟩,⟨(R u49 Z2491 49),(R Z5773 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u118 Z3204 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529675 ok529675)
