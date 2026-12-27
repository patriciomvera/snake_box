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
private def s529675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686305) (lf 57349) (lf 57349)) (node (lf 1008911880453079196) (lf 1080981565829988376) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9445602264933327044768) (lf 1876133)) (node (node (lf 42333143965709) (lf 3309885) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611185293) (lf 900806792530427934) (lf 11611185293) (lf 11611185293)) (lf 909393) (lf 140203907735727)) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282290327) (lf 8855446060660679245876) (lf 12282290327) (lf 12282290327)) (lf 1108007568621101266) (lf 113039213253971786519593014)) (node (node (lf 88521223397517) (lf 7084333429808762830864) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472861) (lf 9371909869724328706120) (lf 139101174472861) (lf 139101174472861)) (lf 17114603743) (lf 17249050813))) (node (node (node (lf 1204363) (lf 3260675) (lf 1204363) (lf 1204363)) (node (lf 401417) (lf 7379472334386467536924) (lf 401417) (lf 401417)) (lf 1026932878649893058) (lf 7584161865)) (node (node (lf 112711552966797) (lf 3162439) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015105904783) (lf 7379562415175108132908) (lf 105015105904783) (lf 105015105904783)) (lf 6510223377) (lf 17248952559)) (node (node (lf 3557007385) (lf 107215269134360) (lf 3557007385) (lf 3557007385)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (lf 66526963769369) (lf 135805189939383)) (node (node (lf 88521357615247) (lf 9371810759746200797200) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 1144046255204073556) (lf 69823350956087) (lf 69823350956087)) (lf 106390194929469984315408416) (lf 141304358887647))) (node (node (node (lf 122887) (lf 3375377) (lf 122887) (lf 122887)) (node (lf 8560118009300832780424) (lf 7896026204447548293148) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 128107132035269) (lf 1925291)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460909) (lf 9372062976718496792620) (lf 12953460909) (lf 12953460909)) (lf 132505178579089) (lf 16846348531)) (node (node (lf 84023517438318590189256710) (lf 900827140743299136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738222026805) (lf 8265042170506912530496) (lf 35738222026805) (lf 35738222026805)) (lf 761931) (lf 136905775554745)) (node (node (lf 1318945) (lf 9150593946049359642640) (lf 1318945) (lf 1318945)) (node (lf 140200686117039) (lf 1146892) (lf 140200686117039) (lf 140200686117039)) (lf 8302034753247350751392) (lf 70927023841377))) (node (node (node (lf 1006739467) (lf 3178785) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064430763) (lf 8855401011470265925660) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1679437) (lf 1135039063198040236)) (node (node (lf 82209907429036952849072136) (lf 3375473) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1482805) (lf 9372062977818008420398) (lf 1482805) (lf 1482805)) (lf 5973385285) (lf 139104933028021)) (node (node (lf 7896026205551422750854) (lf 702640708586242064) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899516968988) (lf 9371909865326282195008) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 6510321749) (lf 17114833147)) (node (node (lf 87046201075363972919820312) (lf 864785690750451736) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 70922862583841) (lf 1925349) (lf 70926084087873)))) (node (node (node (node (lf 90119) (lf 141303956119745) (lf 90119) (lf 90119)) (node (lf 352291) (lf 1117015860944044056) (lf 352291) (lf 352291)) (lf 1728707) (lf 1892455)) (node (node (lf 81000833945388945089052676) (lf 3244351) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 8855401012569777553438) (lf 34637770743823) (lf 34637770743823)) (lf 778255) (lf 9372026984762366017710)) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 864791189650931766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108007568621101206) (lf 113039213249465437307715638)) (node (node (lf 121508719730829) (lf 7896017190651223769104) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 9150548943038434689100) (lf 139100905906333) (lf 139100905906333)) (lf 17114587295) (lf 9445872513900345000124))) (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 1368201) (lf 8264925057125391384604) (lf 1368201) (lf 1368201)) (lf 1026932878448541828) (lf 16712016101)) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131404458745999) (lf 8265006130714777223212) (lf 131404458745999) (lf 131404458745999)) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 10182836931263069306884) (lf 837755296490479644) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 105016045559963) (lf 7896071256936496496698) (lf 105016045559963) (lf 105016045559963)) (lf 103972048106303450790821912) (lf 9150697582724241866934)) (node (node (lf 105014166282383) (lf 8265060158517142978576) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 9298167937122211463254) (lf 34638576148511) (lf 34638576148511)) (lf 141302345490641) (lf 140204578824383))) (node (node (node (lf 11208351879) (lf 3195157) (lf 11208351879) (lf 11208351879)) (node (lf 58827026571307) (lf 7896071240443822080028) (lf 58827026571307) (lf 58827026571307)) (lf 128107668971721) (lf 16175161549)) (node (node (lf 96217938911367) (lf 3162467) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174817457) (lf 8265006131814288850990) (lf 16174817457) (lf 16174817457)) (lf 132506252353681) (lf 2007157)) (node (node (lf 84023517546408279781031942) (lf 1144021520621748288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738221977645) (lf 8265060184905422045248) (lf 35738221977645) (lf 35738221977645)) (lf 1810635) (lf 141303956283609)) (node (node (lf 53328528793625) (lf 9298239956233342550032) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015642808479) (lf 1392682) (lf 105015642808479) (lf 105015642808479)) (lf 9445746396616225063072) (lf 70927023808577))) (node (node (node (lf 10403029131) (lf 3293473) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 7084324430306089467934) (lf 1417261) (lf 1417261)) (lf 13758980293) (lf 1135039062795190444)) (node (node (lf 114908697059469) (lf 3195253) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220149) (lf 9297978767246163886132) (lf 16443220149) (lf 16443220149)) (lf 7986683991) (lf 1135043461982863540)) (node (node (lf 5972959257) (lf 6346382602065745772560) (lf 5972959257) (lf 5972959257)) (node (lf 139101174472891) (lf 9371954901322555981888) (lf 139101174472891) (lf 139101174472891)) (lf 16980386013) (lf 2072701)) (node (node (lf 88521357631633) (lf 1008911876090232856) (lf 88521357631633) (lf 88521357631633)) (lf 141300197744829) (lf 1990887) (lf 116061638510494949099438144)))) (node (node (node (node (lf 9518673074317735018500) (lf 9482770506746634698944) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15369412773) (lf 1144052852273938456) (lf 15369412773) (lf 15369412773)) (lf 46734412128261) (lf 16040927463)) (node (node (lf 81000834017453136398098436) (lf 3350935) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155307) (lf 9372062969021915398174) (lf 105015240155307) (lf 105015240155307)) (lf 5436448841) (lf 1144045712696983726)) (node (node (lf 679955) (lf 3178881) (lf 679955) (lf 679955)) (node (lf 8120639513) (lf 9150449851752004452406) (lf 8120639513) (lf 8120639513)) (lf 48934106603545) (lf 140204444672215)) (node (node (lf 8117414157133615939724) (lf 8855274904083629555728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808194401632412) (lf 1080981565829988436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287299617) (lf 70927023726655))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 6715425576528734748700) (lf 1351817) (lf 1351817)) (lf 1468229559387750406) (lf 16712016073)) (node (node (lf 1140973579) (lf 3359063) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959783715618958) (lf 9371810775139363586092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 62127843385361) (lf 16174948529)) (node (node (lf 10182981059645553131524) (lf 900827138461597726) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 103916399583387) (lf 9298023806540972556346) (lf 103916399583387) (lf 103916399583387)) (lf 136904298930391) (lf 70926621139061)) (node (node (lf 105014031999119) (lf 1116971880478834704) (lf 105014031999119) (lf 105014031999119)) (node (lf 96111964126363120197550110) (lf 9372062999808240975958) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709890961569) (lf 9445881521099734106334))) (node (node (node (lf 4899151881) (lf 3162391) (lf 4899151881) (lf 4899151881)) (node (lf 58827831894059) (lf 9371810766343270563868) (lf 58827831894059) (lf 58827831894059)) (lf 1044949476249731208) (lf 16980517069)) (node (node (lf 783713206245908618) (lf 3342691) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282405011) (lf 9371810776238875213870) (lf 12282405011) (lf 12282405011)) (lf 1080987069898653840) (lf 68727329169461)) (node (node (lf 118208171532423) (lf 1117002671837872200) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723570810925) (lf 1008911876090396736) (lf 68723570810925) (lf 68723570810925)) (lf 1827019) (lf 141303956054201)) (node (node (lf 35736342732825) (lf 85767544340504) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084410014100092207262) (lf 1704016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 827427) (lf 70926889590897))) (node (node (node (lf 11476787339) (lf 3244331) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 9150368773764572102686) (lf 103915460059277) (lf 103915460059277)) (lf 14832771277) (lf 7584210991)) (node (node (lf 114910844559503) (lf 3342709) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170161687) (lf 7896071253637961613364) (lf 65425170161687) (lf 65425170161687)) (lf 103367511432038939215151126) (lf 2023543)) (node (node (lf 12550643867) (lf 8855139796094808195088) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 9298276011418640646208) (lf 103916399599773) (lf 103916399599773)) (lf 16980353181) (lf 14020102025499227619420)) (node (node (lf 123705863954577) (lf 1144024264971190296) (lf 123705863954577) (lf 123705863954577)) (lf 141300197728441) (lf 1990851) (lf 141304358969585)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (lf 11953940565910847266820) (lf 16577781927)) (node (node (lf 112709673787525) (lf 3195205) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458762415) (lf 9371729710346070769708) (lf 131404458762415) (lf 131404458762415)) (lf 6510223433) (lf 13577312605488242360368)) (node (node (lf 1269907) (lf 3309953) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 8265105215404137693238) (lf 12953526453) (lf 12953526453)) (lf 48933972287513) (lf 136905775308983)) (node (node (lf 18144022421519) (lf 8265006115321614434320) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356244527) (lf 1135030259721961556) (lf 35738356244527) (lf 35738356244527)) (lf 106389051217826615441096736) (lf 141304358985967))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (node (lf 1908913) (lf 7896017197248293535772) (lf 1908913) (lf 1908913)) (lf 5973352521) (lf 13355992209000575352874)) (node (node (lf 3154370575) (lf 3277145) (lf 3154370575) (lf 3154370575)) (node (lf 11879702701) (lf 9298122878036193493036) (lf 11879702701) (lf 11879702701)) (lf 132505178579145) (lf 16577896691)) (node (node (lf 47830836387863) (lf 878307491996762156) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550758555) (lf 9372026955618059157562) (lf 12550758555) (lf 12550758555)) (lf 136354476007638) (lf 113643491687329514818043960)) (node (node (lf 8191210140627843104918) (lf 9150548910053085855760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608588390430) (lf 9372063005305799114848) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622460577) (lf 9445881518900173848766))) (node (node (node (lf 13490004101) (lf 3293463) (lf 13490004101) (lf 13490004101)) (node (lf 90068884532266470469812234) (lf 963856087936303132) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 630859) (lf 16980418733)) (node (node (lf 18143082831885) (lf 3244399) (lf 18143082831885) (lf 18143082831885)) (node (lf 133053390700724) (lf 8265105211006091182126) (lf 133053390700724) (lf 133053390700724)) (lf 16309215443) (lf 112434528969722038816768052)) (node (node (lf 963857191810515078) (lf 138551552344148) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 95509714830349899919687724) (lf 1144019866924777536) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1728667) (lf 9187586568371679461560)) (node (node (lf 53328528744465) (lf 86867055984664) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371806279240076607646) (lf 2015350) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 942187) (lf 70926889394241))) (node (node (node (lf 1155085) (lf 3178813) (lf 1155085) (lf 1155085)) (node (lf 12685025453) (lf 8855301933377975222302) (lf 12685025453) (lf 12685025453)) (lf 13758931085) (lf 140203907735787)) (node (node (lf 114910844559501) (lf 3252619) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802102669463) (lf 1008905279020630068) (lf 135802102669463) (lf 135802102669463)) (lf 122610110881943) (lf 66528440148023)) (node (node (lf 2214830093) (lf 7895918111459421437968) (lf 2214830093) (lf 2214830093)) (node (lf 106115557138589) (lf 1008916274136907848) (lf 106115557138589) (lf 106115557138589)) (lf 6510338079) (lf 17249050869)) (node (node (lf 123708011454621) (lf 123151745450008) (lf 123708011454621) (lf 123708011454621)) (lf 7121298999747529801888) (lf 1908965) (lf 141304358772929))))) (node (node (node (node (node (lf 90117) (lf 141304224555201) (lf 90117) (lf 90117)) (node (lf 8265006124671624773776) (lf 1117010363385823256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602263833815416992) (lf 16443547845)) (node (node (lf 42334217707533) (lf 3326269) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992653) (lf 1116979577060229150) (lf 12684992653) (lf 12684992653)) (lf 663567) (lf 140203773485231)) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16577388711) (lf 9371954894725486215220) (lf 16577388711) (lf 16577388711)) (lf 999917878962176150) (lf 113039213253971786519461942)) (node (node (lf 103914654638235) (lf 8264925050528321617936) (lf 103914654638235) (lf 103914654638235)) (node (lf 103915996946589) (lf 1117004865827668044) (lf 103915996946589) (lf 103915996946589)) (lf 15101321375) (lf 16980549853))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 860209) (lf 9150359765465805717532) (lf 860209) (lf 860209)) (lf 918844288368394372) (lf 8121032777)) (node (node (lf 6346382602072256233604) (lf 3211591) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458746027) (lf 7527136367765052981292) (lf 131404458746027) (lf 131404458746027)) (lf 7583965201) (lf 16175194321)) (node (node (lf 5704491033) (lf 117653515821080) (lf 5704491033) (lf 5704491033)) (node (lf 34638710399019) (lf 9372062982216054931510) (lf 34638710399019) (lf 34638710399019)) (lf 66526426767385) (lf 9372063017957968363734)) (node (node (lf 88521357582479) (lf 900799095949033488) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356146207) (lf 1144050653250650196) (lf 35738356146207) (lf 35738356146207)) (lf 123710025179345) (lf 141304358887615))) (node (node (node (lf 188423) (lf 3457297) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (lf 114912455598217) (lf 16846282987)) (node (node (lf 96216999387271) (lf 3440993) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686289) (lf 7084387489496965791790) (lf 11879686289) (lf 11879686289)) (lf 132506252353737) (lf 2023667)) (node (node (lf 84023517546408279848181778) (lf 1008913531800387648) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 35738222026797) (lf 8855337980866691924032) (lf 35738222026797) (lf 35738222026797)) (lf 104576584825608356753915930) (lf 141303956299993)) (node (node (lf 18144022470681) (lf 9298167898639304491024) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200686117023) (lf 1163278) (lf 140200686117023) (lf 140200686117023)) (lf 9445746397716005191840) (lf 70927023841345))) (node (node (node (lf 2885787659) (lf 3211553) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981860438154) (lf 9150548916650155622428) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 44535388872717) (lf 1080992568731861164)) (node (node (lf 82209907429036952849055752) (lf 3457393) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7852236853) (lf 9372080992216517935150) (lf 7852236853) (lf 7852236853)) (lf 7852466261) (lf 136905641205941)) (node (node (lf 2214797335) (lf 79170474541072) (lf 2214797335) (lf 2214797335)) (node (lf 106115557187765) (lf 8855446067257749012544) (lf 106115557187765) (lf 106115557187765)) (lf 6510321741) (lf 16980598971)) (node (node (lf 87046201075363972919820304) (lf 819754091852234776) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 70922862567457) (lf 1990885) (lf 116061638510497148659695680)))) (node (node (node (node (lf 155655) (lf 141303419248833) (lf 155655) (lf 155655)) (node (lf 12148121765) (lf 1144037459110920216) (lf 12148121765) (lf 12148121765)) (lf 1613893) (lf 7986864231)) (node (node (lf 81000834017446539126980612) (lf 3277119) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61027123585067) (lf 9150548917749667250206) (lf 61027123585067) (lf 61027123585067)) (lf 909327) (lf 1080995317913796782)) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 7896071254737473241142) (lf 3825655833) (lf 3825655833)) (lf 1108007568553951382) (lf 140204444672243)) (node (node (lf 846764701413228684) (lf 7896026197850478526480) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084401006900703232156) (lf 9150593979034708475980) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1144037465621446814) (lf 2089087))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 1908903) (lf 8855220867485170778140) (lf 1908903) (lf 1908903)) (lf 712777) (lf 15638241481)) (node (node (lf 7527046286980775231620) (lf 3424585) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 8855301941074556616748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53331750395921) (lf 17248952553)) (node (node (lf 10182981046451145162756) (lf 878307490923020316) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12685107371) (lf 8265006138411358617658) (lf 12685107371) (lf 12685107371)) (lf 103972048137830297584074776) (lf 9372063017957162926262)) (node (node (lf 122606352326799) (lf 8855355968876922372112) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216705567) (lf 9371954913417183887446) (lf 69823216705567) (lf 69823216705567)) (lf 123710025113761) (lf 140204310388959))) (node (node (node (lf 11208417415) (lf 3227925) (lf 11208417415) (lf 11208417415)) (node (lf 32438613270539) (lf 8265006121918684200988) (lf 32438613270539) (lf 32438613270539)) (lf 119311039013001) (lf 16175161517)) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 8855301942174068244526) (lf 16174686353) (lf 16174686353)) (lf 1080987069898653896) (lf 68727597867093)) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738221912093) (lf 8855355995265201438784) (lf 35738221912093) (lf 35738221912093)) (lf 2056413) (lf 136905641238745)) (node (node (lf 35736342749201) (lf 9372026932528314974224) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200551833775) (lf 1540156) (lf 140200551833775) (lf 140200551833775)) (lf 843877) (lf 70927023743073))) (node (node (node (lf 11476770955) (lf 3326241) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 7084333437505344225310) (lf 33538124898317) (lf 33538124898317)) (lf 13758980237) (lf 1957999)) (node (node (lf 114908697059465) (lf 3228021) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443154597) (lf 9371765743541136310324) (lf 16443154597) (lf 16443154597)) (lf 5973401623) (lf 1117027414004498612)) (node (node (lf 84628054252200188107210760) (lf 6641530507245635469328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399665325) (lf 9150666030031676768320) (lf 103916399665325) (lf 103916399665325)) (lf 15101304989) (lf 68727732084797)) (node (node (lf 106113677910173) (lf 1135012667535654936) (lf 106113677910173) (lf 106113677910173)) (lf 106115691389089) (lf 1892547) (lf 141304359002361)))) (node (node (node (node (lf 1106053) (lf 9482770504547611443392) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 7084261378811794538524) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 11953940565911115726917) (lf 16577798375)) (node (node (lf 95118293049483) (lf 3522881) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510351) (lf 6862972516317008347180) (lf 97318524510351) (lf 97318524510351)) (lf 6510223437) (lf 1974385)) (node (node (lf 10403111059) (lf 3211649) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 9298023804341949300790) (lf 12416639157) (lf 12416639157)) (lf 53332287348761) (lf 140204444672183)) (node (node (lf 990895282651873420) (lf 7379562399781945344016) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 1117010363385823316) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70925010280481) (lf 69826975227967))) (node (node (node (lf 13221568645) (lf 3260685) (lf 13221568645) (lf 13221568645)) (node (lf 1908901) (lf 7084360458003596869660) (lf 1908901) (lf 1908901)) (lf 1646665) (lf 9150666052579048063176)) (node (node (lf 2080514063) (lf 3178841) (lf 2080514063) (lf 2080514063)) (node (lf 8781505959233624260750) (lf 1116987273641623596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 10182981059645553180676) (lf 918841536971112478) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819325099) (lf 9371810782835944980538) (lf 12819325099) (lf 12819325099)) (lf 136903762043081) (lf 66528440393817)) (node (node (lf 122606218043535) (lf 1143993478645710864) (lf 122606218043535) (lf 122606218043535)) (node (lf 96114251527134608856891438) (lf 9150666047623862812768) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 141302345474257) (lf 9445881521099734106302))) (node (node (node (lf 9731907719) (lf 3211543) (lf 9731907719) (lf 9731907719)) (node (lf 90067113590792198824411146) (lf 8265042150715703230492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1044953874296242312) (lf 16980517037)) (node (node (lf 783713206245908614) (lf 3457387) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308953269) (lf 963865983540953134) (lf 16308953269) (lf 16308953269)) (lf 1080987069898621072) (lf 112434676557187077582389332)) (node (node (lf 118209782210711) (lf 123158389325908) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570810909) (lf 1080969471202066496) (lf 68723570810909) (lf 68723570810909)) (lf 2056415) (lf 9445854497302812360920)) (node (node (lf 53328528777241) (lf 963856087935844376) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751548590) (lf 1769560) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 876647) (lf 70926889590881))) (node (node (node (lf 13624270987) (lf 3260715) (lf 13624270987) (lf 13624270987)) (node (lf 12684992683) (lf 7896026205547059920926) (lf 12684992683) (lf 12684992683)) (lf 121510062301325) (lf 7449960495)) (node (node (lf 114908697043081) (lf 3162487) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819308727) (lf 9150449850652492824628) (lf 12819308727) (lf 12819308727)) (lf 135804250415315) (lf 66528440377399)) (node (node (lf 12550660251) (lf 9297861653864642740240) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021037) (lf 9372062987713613070400) (lf 139100906021037) (lf 139100906021037)) (lf 1135030266232406172) (lf 141304224768245)) (node (node (lf 123708011454623) (lf 112155823800344) (lf 123708011454623) (lf 123708011454623)) (lf 106115557105825) (lf 1089999768121016514) (lf 141304358969569)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 6641602571436743295004) (lf 12282290311) (lf 12282290311)) (lf 11953940565911115702276) (lf 1108016365787996326)) (node (node (lf 112710479126669) (lf 3227973) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221903) (lf 7084360466799689891884) (lf 131403519221903) (lf 131403519221903)) (lf 7583965257) (lf 13577380161132323012656)) (node (node (lf 1728659) (lf 3342721) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 8855401025763917086774) (lf 16711622837) (lf 16711622837)) (lf 66526426865689) (lf 140204310421719)) (node (node (lf 34636831121431) (lf 8855301925681393827856) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356244511) (lf 1144037459110920276) (lf 35738356244511) (lf 35738356244511)) (lf 106390194929471084095537184) (lf 141304358953199))) (node (node (node (lf 882795696314450053) (lf 3211535) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1515657) (lf 8264952078723155656732) (lf 1515657) (lf 1515657)) (lf 48933703852101) (lf 1958123)) (node (node (lf 81604190059559036492267526) (lf 3293529) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460911) (lf 9371909854331165917228) (lf 12953460911) (lf 12953460911)) (lf 114912724066449) (lf 16846332147)) (node (node (lf 47832447000599) (lf 878307492130979886) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856939) (lf 9372062984415078187066) (lf 16845856939) (lf 16845856939)) (lf 136354006221000) (lf 113643749955257345633878072)) (node (node (lf 8191210140627843104910) (lf 9298122862643030704144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96114251522628260181950494) (lf 9372081019704308629600) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 141302345441441) (lf 9408965512754617893054))) (node (node (node (lf 13490069641) (lf 3326231) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267569981440010) (lf 1116978477548601372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15772262603) (lf 15369609389)) (node (node (lf 44531361898509) (lf 3260783) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053122248850) (lf 8855446057362144362542) (lf 133053122248850) (lf 133053122248850)) (lf 14430134419) (lf 112434676543674628493180980)) (node (node (lf 963870386419851410) (lf 139646433132579) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95509714830349899919687708) (lf 8265105220901695832128) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 2056395) (lf 9445854497302006923448)) (node (node (lf 53330676293657) (lf 1008893184392282136) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 2097280) (lf 1581121) (lf 1581121)) (lf 942115) (lf 70926621089889))) (node (node (node (lf 15944059559947) (lf 3195197) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686285) (lf 9150449838557864919070) (lf 11879686285) (lf 11879686285)) (lf 14832738445) (lf 132507192090799)) (node (node (lf 114909770817673) (lf 3277175) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819292327) (lf 1080962874132299828) (lf 12819292327) (lf 12819292327)) (lf 135804250415255) (lf 65428660084791)) (node (node (lf 4093911069) (lf 6862963493724590800912) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472885) (lf 1080973869248577608) (lf 139101174472885) (lf 139101174472885)) (lf 778327) (lf 141304224719069)) (node (node (lf 123708011454609) (lf 131948912214040) (lf 123708011454609) (lf 123708011454609)) (lf 9445602264933595545776) (lf 15638241477) (lf 141304224751857))))) (node (node (node (node (node (lf 155653) (lf 141303956250849) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 1144031961552699416) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1614019) (lf 16443547813)) (node (node (lf 42334217805837) (lf 3162431) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 1134993975838146590) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7449747471) (lf 140203773452463)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388695) (lf 9372026952319524274228) (lf 16577388695) (lf 16577388695)) (lf 9076798002144061571222) (lf 113038991888536552793096246)) (node (node (lf 103914654638221) (lf 9371729694952907980816) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971885) (lf 8265105227498765598796) (lf 139100905971885) (lf 139100905971885)) (lf 17114587351) (lf 16980549821))) (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 1450151) (lf 9371720694350722990108) (lf 1450151) (lf 1450151)) (lf 8412634141899923931268) (lf 16712016103)) (node (node (lf 7526974222789667537028) (lf 3227975) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 864785692092792876) (lf 131403384971407) (lf 131403384971407)) (lf 62127843418185) (lf 16175194289)) (node (node (lf 5704458245) (lf 711654505380560924) (lf 5704458245) (lf 5704458245)) (node (lf 12819341499) (lf 7379562422871689527354) (lf 12819341499) (lf 12819341499)) (lf 103972048137830297584173128) (lf 9372063017957968363702)) (node (node (lf 105014166282391) (lf 7896107262643771342864) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956079) (lf 8855446079352376918102) (lf 69823350956079) (lf 69823350956079)) (lf 141302345490649) (lf 140204578889967))) (node (node (node (lf 10134560903) (lf 3522833) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 9371783744745506291740) (lf 32438747504683) (lf 32438747504683)) (lf 128107668906181) (lf 16040943819)) (node (node (lf 96217938927759) (lf 3473761) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686381) (lf 9371783754641110941742) (lf 16174686381) (lf 16174686381)) (lf 123709085524113) (lf 2056435)) (node (node (lf 84023517546404981246148614) (lf 1116999922857476160) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 9298059838636526469184) (lf 33539064504365) (lf 33539064504365)) (lf 1827037) (lf 136905775456473)) (node (node (lf 18144022437905) (lf 9371954874934276915216) (lf 18144022437905) (lf 18144022437905)) (node (lf 105015911243935) (lf 1228822) (lf 105015911243935) (lf 105015911243935)) (lf 9445746397716005126304) (lf 70927023808625))) (node (node (node (lf 2885804043) (lf 3244321) (lf 2885804043) (lf 2885804043)) (node (lf 1053944578930204810) (lf 9371909845535072895004) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14027432139) (lf 1135039063197843628)) (node (node (lf 88520417992845) (lf 3482023) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443187381) (lf 8264961099116549947444) (lf 16443187381) (lf 16443187381)) (lf 7852433477) (lf 1135043461982863588)) (node (node (lf 5972893719) (lf 963849490866044944) (lf 5972893719) (lf 5972893719)) (node (lf 106115557187757) (lf 9150593972437638709312) (lf 106115557187757) (lf 106115557187757)) (lf 8389369941) (lf 17114816755)) (node (node (lf 87046201075363972919787536) (lf 105558753935384) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 96718788228420168508112928) (lf 1876163) (lf 116061638510497148659564608)))) (node (node (node (node (lf 155659) (lf 9482770506747171700960) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 1144046255204073496) (lf 11611185285) (lf 11611185285)) (lf 46734412161093) (lf 909415)) (node (node (lf 81000834017453136398098442) (lf 3309887) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 61026049810447) (lf 8855446048566051340318) (lf 61026049810447) (lf 61026049810447)) (lf 12322920488879407054862) (lf 1144046262788374702)) (node (node (lf 188435) (lf 3359103) (lf 188435) (lf 188435)) (node (lf 8120639543) (lf 8265006136212335362102) (lf 8120639543) (lf 8120639543)) (lf 1777753) (lf 136905775538359)) (node (node (lf 990879889489084556) (lf 7084387473004291375120) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697964) (lf 9372062994310682837068) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1843297) (lf 70927023792239))) (node (node (node (lf 4630618117) (lf 3178765) (lf 4630618117) (lf 4630618117)) (node (lf 1450149) (lf 9297942725255005323292) (lf 1450149) (lf 1450149)) (lf 843849) (lf 16712081641)) (node (node (lf 7527046286980976582788) (lf 3359055) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 9150449846254446313516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62127843418129) (lf 16175145169)) (node (node (lf 10182981059645553180690) (lf 1080971123422527516) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12685107355) (lf 8855301948771138011194) (lf 12685107355) (lf 12685107355)) (lf 103972048137830297449857048) (lf 9372058511608756486326)) (node (node (lf 87421577519247) (lf 9150503874056812068880) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638307647519) (lf 9298239994716249522262) (lf 34638307647519) (lf 34638307647519)) (lf 123709890961617) (lf 140204310388927))) (node (node (node (lf 747680011046158471) (lf 3277077) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 58827831877675) (lf 9150449837458353291292) (lf 58827831877675) (lf 58827831877675)) (lf 1044953874766045380) (lf 16175112397)) (node (node (lf 711647915559436422) (lf 3260771) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8855301943827497320592) (lf 9150449847353957941294) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1008921229187940496) (lf 68727597867061)) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723839311901) (lf 9371864829330008408128) (lf 68723839311901) (lf 68723839311901)) (lf 1810587) (lf 136905641107641)) (node (node (lf 53328528793617) (lf 9372062961325334003728) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200551833759) (lf 1556542) (lf 140200551833759) (lf 140200551833759)) (lf 876645) (lf 70927023743041))) (node (node (node (lf 13624254603) (lf 3162411) (lf 13624254603) (lf 13624254603)) (node (lf 11879686315) (lf 8264925058224903012382) (lf 11879686315) (lf 11879686315)) (lf 14027432133) (lf 7584211051)) (node (node (lf 97317584773263) (lf 3277173) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098981675520925860) (lf 837768492375031860) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 65426915254295) (lf 1135041812513980596)) (node (node (lf 10671595675) (lf 7084252365015470014480) (lf 10671595675) (lf 10671595675)) (node (lf 103916399665309) (lf 9298239982621621616704) (lf 103916399665309) (lf 103916399665309)) (lf 16980353229) (lf 70926889558077)) (node (node (lf 123705863954589) (lf 1144019866924613656) (lf 123705863954589) (lf 123705863954589)) (lf 141300197744801) (lf 1990891) (lf 141304359002353)))) (node (node (node (node (lf 1138821) (lf 9482761497348356702400) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 7379409283991684235292) (lf 12282355879) (lf 12282355879)) (lf 11953868503918762827780) (lf 16577847527)) (node (node (lf 86321394720901) (lf 3547567) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221931) (lf 7084333445201925619756) (lf 131403519221931) (lf 131403519221931)) (lf 7583965261) (lf 70926084202577)) (node (node (lf 1237139) (lf 3244417) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 9371810780636921724982) (lf 12953526455) (lf 12953526455)) (lf 66526963769429) (lf 136905775440087)) (node (node (lf 990895282853224588) (lf 7527136352371890192400) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564735) (lf 1080987063388209236) (lf 1564735) (lf 1564735)) (lf 70925010214945) (lf 115457138711701987074490430))) (node (node (node (lf 11074117765) (lf 3293453) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 7527082315773431414812) (lf 1515697) (lf 1515697)) (lf 5436416069) (lf 1925227)) (node (node (lf 3154255887) (lf 3211609) (lf 3154255887) (lf 3154255887)) (node (lf 3288719377) (lf 8855401020266358947884) (lf 3288719377) (lf 3288719377)) (lf 101553901350691461164236816) (lf 1990771)) (node (node (lf 1237015) (lf 107212987596830) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 8265105217603160948794) (lf 12819325083) (lf 12819325083)) (lf 136904298930377) (lf 70926621139033)) (node (node (lf 7010483411371519295630) (lf 8265105194513416765456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96114251527134608856891422) (lf 9298240000213807661152) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 123709890896033) (lf 9445881521099733975230))) (node (node (node (lf 13490004103) (lf 3227927) (lf 13490004103) (lf 13490004103)) (node (lf 90068884532267570048622626) (lf 8855337961075482624028) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 1044953874766045320) (lf 16174915757)) (node (node (lf 783713206178758790) (lf 3162479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12550856851) (lf 1116988373153251374) (lf 12550856851) (lf 12550856851)) (lf 8855446076609772716176) (lf 112434676557187077582389300)) (node (node (lf 118209782145159) (lf 131954482479188) (lf 118209782145159) (lf 118209782145159)) (node (lf 68723570745373) (lf 1116998268757901376) (lf 68723570745373) (lf 68723570745373)) (lf 1826971) (lf 9445854497302812360888)) (node (node (lf 53328528777233) (lf 783713199668314136) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588751548574) (lf 1949806) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 942183) (lf 70926889525345))) (node (node (node (lf 11476885643) (lf 3309867) (lf 11476885643) (lf 11476885643)) (node (lf 11611234445) (lf 864777995511398430) (lf 11611234445) (lf 11611234445)) (lf 14027432077) (lf 8523735087)) (node (node (lf 97317584773261) (lf 3211639) (lf 97317584773261) (lf 97317584773261)) (node (lf 12416639127) (lf 9298023803242437673012) (lf 12416639127) (lf 12416639127)) (lf 119311441748119) (lf 69827109511255)) (node (node (lf 6862900449933387776138) (lf 9371648630159615164432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021021) (lf 9372081002112122585152) (lf 139100906021021) (lf 139100906021021)) (lf 6510338135) (lf 16980599029)) (node (node (lf 106113677893777) (lf 963882476215304216) (lf 106113677893777) (lf 106113677893777)) (lf 141300197728417) (lf 1876069) (lf 141304358969537)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 6715389547731715719196) (lf 15503646887) (lf 15503646887)) (lf 125907840344261) (lf 7584161893)) (node (node (lf 112711552868493) (lf 3260741) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 7084369473998944649260) (lf 105015105904807) (lf 105015105904807)) (lf 5436416017) (lf 111225898279995991730552880)) (node (node (lf 3556974611) (lf 1008913528579162128) (lf 3556974611) (lf 3556974611)) (node (lf 16711688377) (lf 9150548930943806783542) (lf 16711688377) (lf 16711688377)) (lf 66526963769417) (lf 140204310323415)) (node (node (lf 34636831121423) (lf 9150449830861283524624) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356211759) (lf 1117024657037197396) (lf 35738356211759) (lf 35738356211759)) (lf 106390194929471084095471648) (lf 141304358953183))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 1908921) (lf 8855247889082935050268) (lf 1908921) (lf 1908921)) (lf 99135754527527676485861384) (lf 2056427)) (node (node (lf 87420906365067) (lf 3342681) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 8855446056262632734764) (lf 11879702673) (lf 11879702673)) (lf 132506252353741) (lf 16443662547)) (node (node (lf 47832447049751) (lf 878307492667850806) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150619963546) (lf 7527172407557188288576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1117015867454570696) (lf 141303956300021)) (node (node (lf 8191210140627843072142) (lf 9371909838938003128336) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691372719) (lf 9372063014101892137072) (lf 106115691372719) (lf 106115691372719)) (lf 141302345375905) (lf 2105473))) (node (node (node (lf 900799099506311300) (lf 3424537) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 1144000075715477532) (lf 102816082665643) (lf 102816082665643)) (lf 13758980235) (lf 16980222125)) (node (node (lf 44532435656719) (lf 3285391) (lf 44532435656719) (lf 44532435656719)) (node (lf 133053390684306) (lf 9371954891426951331886) (lf 133053390684306) (lf 133053390684306)) (lf 1089988771729391762) (lf 112434676557187076642734132)) (node (node (lf 963870385950048390) (lf 139651063988308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899919622172) (lf 8855401031261475225664) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2056347) (lf 9445854496202495295672)) (node (node (lf 87045020344130017658339344) (lf 1116979577059786776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356260897) (lf 13060808272824844976162) (lf 70926621089857))) (node (node (node (lf 42334217674763) (lf 3244349) (lf 42334217674763) (lf 42334217674763)) (node (lf 103915460010125) (lf 9298023791147809767454) (lf 103915460010125) (lf 103915460010125)) (lf 8117504253868195217548) (lf 140203907735783)) (node (node (lf 114910844690577) (lf 3309943) (lf 114910844690577) (lf 114910844690577)) (node (lf 12819292311) (lf 8265105214304626065460) (lf 12819292311) (lf 12819292311)) (lf 135804116164759) (lf 69826975031351)) (node (node (lf 33537319477261) (lf 7084324422609508073488) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557073053) (lf 1117002666804412488) (lf 106115557073053) (lf 106115557073053)) (lf 1040479) (lf 141304224719037)) (node (node (lf 864779649745649808) (lf 136347495596056) (lf 864779649745649808) (lf 864779649745649808)) (lf 9445602264933595545760) (lf 2007269) (lf 141304224751841))))) (node (node (node (node (node (lf 286725) (lf 141303956250817) (lf 286725) (lf 286725)) (node (lf 1008911880453062800) (lf 1080987063388209176) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1663171) (lf 15369543845)) (node (node (lf 80999653353768227677749252) (lf 3211583) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8265105202209998159902) (lf 1433647) (lf 1433647)) (lf 614415) (lf 1144046262788374758)) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322647) (lf 9372062981116543303732) (lf 135802505322647) (lf 135802505322647)) (lf 1108004270019068054) (lf 113039213253971785714155574)) (node (node (lf 121506840682637) (lf 6715425569931664982032) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971869) (lf 8855401037858544992332) (lf 139100905971869) (lf 139100905971869)) (lf 14967038111) (lf 16980353213))) (node (node (node (lf 873778601320824964) (lf 3318163) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1515687) (lf 7084333436405832597532) (lf 1515687) (lf 1515687)) (lf 1026930679425286276) (lf 15638257865)) (node (node (lf 7527046280383705464964) (lf 3260743) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 7896071249239915102252) (lf 131403384938639) (lf 131403384938639)) (lf 44535388905489) (lf 141303419363537)) (node (node (lf 5704687641) (lf 810733698323603484) (lf 5704687641) (lf 5704687641)) (node (lf 105016045559979) (lf 864793388674187322) (lf 105016045559979) (lf 105016045559979)) (lf 103971162662587912732344344) (lf 9372063017957968232630)) (node (node (lf 122606352326807) (lf 9371846788543219826704) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956063) (lf 9150593984532266614870) (lf 69823350956063) (lf 69823350956063)) (lf 123710025179297) (lf 140204578889919))) (node (node (node (lf 10134610055) (lf 3178773) (lf 10134610055) (lf 10134610055)) (node (lf 25841543503883) (lf 7379562406379015110684) (lf 25841543503883) (lf 25841543503883)) (lf 119310502109321) (lf 16040943787)) (node (node (lf 96217938911371) (lf 3539297) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460881) (lf 7527136368864564609070) (lf 12953460881) (lf 12953460881)) (lf 132505178546321) (lf 1990867)) (node (node (lf 84023517546408279848181766) (lf 1135014321366990912) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33539064504349) (lf 9371846814931498893376) (lf 33539064504349) (lf 33539064504349)) (lf 1810643) (lf 136905775325369)) (node (node (lf 35736342749209) (lf 9150666003643397701648) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551866527) (lf 1310752) (lf 140200551866527) (lf 140200551866527)) (lf 9445746397715736690848) (lf 70927023808609))) (node (node (node (lf 9597722763) (lf 3277089) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422538) (lf 8855446047466539712540) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 114912724082829) (lf 1135035764260307116)) (node (node (lf 97316511015053) (lf 3178869) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685058213) (lf 9150404814656219037748) (lf 12685058213) (lf 12685058213)) (lf 1761367) (lf 9298276040563618513076)) (node (node (lf 48930482233367) (lf 1008885487810838544) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557187741) (lf 9298167925027583557696) (lf 106115557187741) (lf 106115557187741)) (lf 15101305037) (lf 17114816699)) (node (node (lf 87046201075363972785569808) (lf 963875879145439256) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 106115691421857) (lf 1925351) (lf 116061638510497148122693696)))) (node (node (node (node (lf 286739) (lf 9482770506747171569856) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 1144050653250650136) (lf 12148056197) (lf 12148056197)) (lf 55531042086981) (lf 974951)) (node (node (lf 81000834017453136196747268) (lf 3326271) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61027123585039) (lf 9372026940224896368670) (lf 61027123585039) (lf 61027123585039)) (lf 1712209) (lf 1144046262788341934)) (node (node (lf 221203) (lf 3383707) (lf 221203) (lf 221203)) (node (lf 4362543129) (lf 8855301946572114755638) (lf 4362543129) (lf 4362543129)) (lf 53332287348821) (lf 140204444672231)) (node (node (lf 990895282853224602) (lf 8264979093723850162192) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697948) (lf 1008923970718318676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70925010280529) (lf 70927023792191))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 1515685) (lf 9371729701549977747484) (lf 1515685) (lf 1515685)) (lf 843863) (lf 16175145161)) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 9298023798844391161900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53331750363153) (lf 17248952529)) (node (node (lf 10182981059645284696068) (lf 878307491057238046) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16845873339) (lf 9150449853951027707962) (lf 16845873339) (lf 16845873339)) (lf 123709622509769) (lf 2039929)) (node (node (lf 105014032031895) (lf 963849490866536464) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216672799) (lf 9372026971011221946454) (lf 69823216672799) (lf 69823216672799)) (lf 141302345474265) (lf 140203773386943))) (node (node (node (lf 1677860873) (lf 3326229) (lf 1677860873) (lf 1677860873)) (node (lf 32438747488267) (lf 9298023790048298139676) (lf 32438747488267) (lf 32438747488267)) (lf 972891882211803272) (lf 16175112365)) (node (node (lf 783705509597364358) (lf 3309923) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550856885) (lf 9298023799943902789678) (lf 12550856885) (lf 12550856885)) (lf 1080978823225868432) (lf 66528305913909)) (node (node (lf 100615985488007) (lf 1080973874818842696) (lf 100615985488007) (lf 100615985488007)) (node (lf 33538661785629) (lf 963875879145603136) (lf 33538661785629) (lf 33538661785629)) (lf 1827027) (lf 141303956185305)) (node (node (lf 18143888220177) (lf 864776894657298456) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551768223) (lf 1605700) (lf 140200551768223) (lf 140200551768223)) (lf 942181) (lf 70927023611969))) (node (node (node (lf 10403045515) (lf 3195179) (lf 10403045515) (lf 10403045515)) (node (lf 11611234469) (lf 8855220868584682405918) (lf 11611234469) (lf 11611234469)) (lf 114912724033677) (lf 8523751535)) (node (node (lf 114909770817679) (lf 3309941) (lf 114909770817679) (lf 114909770817679)) (node (lf 1499191) (lf 864790090139303988) (lf 1499191) (lf 1499191)) (lf 7986667543) (lf 1135043461982748852)) (node (node (lf 10537361547) (lf 7379400270195359711248) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 9372026958916594040896) (lf 139100906021045) (lf 139100906021045)) (lf 14832738461) (lf 68727329235005)) (node (node (lf 106113677910161) (lf 1008916274136809496) (lf 106113677910161) (lf 106113677910161)) (lf 106115557171361) (lf 1925315) (lf 141304359002337)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 7895918118056491204636) (lf 11745419399) (lf 11745419399)) (lf 11953940561512800755716) (lf 16040911015)) (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 8264925065921484406828) (lf 105015240155279) (lf 105015240155279)) (lf 5436448785) (lf 13577380161132323209296)) (node (node (lf 14161207443) (lf 3277185) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 918834385179476022) (lf 16711622839) (lf 16711622839)) (lf 53332287332377) (lf 136905775440055)) (node (node (lf 1302559) (lf 7896071233846752313360) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1117015860944044116) (lf 35738356244535) (lf 35738356244535)) (lf 106390194929471084095537232) (lf 141304358985975))) (node (node (node (lf 13221601413) (lf 3326221) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 810733700471226396) (lf 1450121) (lf 1450121)) (lf 5973286981) (lf 7449960491)) (node (node (lf 3154239499) (lf 3227993) (lf 3154239499) (lf 3154239499)) (node (lf 7583703057) (lf 9150548925446248644652) (lf 7583703057) (lf 7583703057)) (lf 123709085556937) (lf 7986913395)) (node (node (lf 30238650343447) (lf 864785690750451747) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845889723) (lf 8855446063959214129210) (lf 16845889723) (lf 16845889723)) (lf 123159866687688) (lf 70926621122649)) (node (node (lf 8191075032088930599054) (lf 8855401004873196158992) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96114251527134608856825886) (lf 9372026976508780085344) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 141302345441489) (lf 9445881521099197104318))) (node (node (node (lf 9731907717) (lf 3277079) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 9371846795140289593372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8560262142083443753096) (lf 16980418765)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 102266796671122) (lf 1144009971320127534) (lf 102266796671122) (lf 102266796671122)) (lf 5839167571) (lf 112434676557187077582258228)) (node (node (lf 819742003734659206) (lf 136352529055828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 95507501207548606221221916) (lf 1135012667535818816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 2056403) (lf 9445854497302812229816)) (node (node (lf 35736342700049) (lf 864777994168942616) (lf 35736342700049) (lf 35736342700049)) (node (lf 9371810785588751483038) (lf 1998964) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 843811) (lf 70926889525313))) (node (node (node (lf 13624500363) (lf 3326251) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511117) (lf 8265006123018195828766) (lf 103915728511117) (lf 103915728511117)) (lf 14832738501) (lf 110621361578709332567834670)) (node (node (lf 114909770817677) (lf 3228023) (lf 114909770817677) (lf 114909770817677)) (node (lf 16577405111) (lf 9371810779537410097204) (lf 16577405111) (lf 16577405111)) (lf 135804653084887) (lf 69827109511223)) (node (node (lf 1286173) (lf 6420178585559972954128) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 963880277192114248) (lf 106115557138605) (lf 106115557138605)) (lf 794719) (lf 16980598973)) (node (node (lf 123705863938193) (lf 117653516222488) (lf 123705863938193) (lf 123705863938193)) (lf 141300197630113) (lf 7852564549) (lf 141304358904033)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 7084324429206577840156) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 112713432342661) (lf 8121098345)) (node (node (lf 95118293049477) (lf 3342661) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 7084387488397454164012) (lf 96218744414351) (lf 96218744414351)) (lf 7584096337) (lf 16175194345)) (node (node (lf 5704458259) (lf 1080971122617221136) (lf 5704458259) (lf 5704458259)) (node (lf 1116998273120780468) (lf 8855446061760190873654) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 53332287234073) (lf 140204310192311)) (node (node (lf 34636696838159) (lf 9298023783451228373008) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356211743) (lf 1135039055815114836) (lf 35738356211743) (lf 35738356211743)) (lf 106390194929471083827036192) (lf 141304358953151))) (node (node (node (lf 1543626759) (lf 3260687) (lf 1543626759) (lf 1543626759)) (node (lf 1908873) (lf 9371756723147742019612) (lf 1908873) (lf 1908873)) (lf 119311039013061) (lf 1925323)) (node (node (lf 96216999387275) (lf 3473755) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 9298276000423524368428) (lf 16174686383) (lf 16174686383)) (lf 123709085556881) (lf 2007283)) (node (node (lf 84022336846697872777953286) (lf 878307492936286266) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 900825484228100160) (lf 1548349) (lf 1548349)) (lf 136354476007624) (lf 136905775554777)) (node (node (lf 8191210140077751713934) (lf 8855446040869469945872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117047) (lf 9372081028500401651824) (lf 140200686117047) (lf 140200686117047)) (lf 9445746397716005191888) (lf 70927023841393))) (node (node (node (lf 1138699) (lf 3522841) (lf 1138699) (lf 1138699)) (node (lf 837765199746654346) (lf 8265105201110486532124) (lf 837765199746654346) (lf 837765199746654346)) (lf 1053954476615417994) (lf 1135039063198040268)) (node (node (lf 44532435656717) (lf 3342703) (lf 44532435656717) (lf 44532435656717)) (node (lf 133053390700690) (lf 9372026949020989390894) (lf 133053390700690) (lf 133053390700690)) (lf 64327403610181) (lf 136905641320629)) (node (node (lf 963870386419851398) (lf 1008923977362178134) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95509714816837451367415836) (lf 9150548936441364922432) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9224371956932425629850) (lf 8523849851)) (node (node (lf 87046200935750735069642768) (lf 1134993975837704216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 70922862583869) (lf 1892581) (lf 70926620958785))) (node (node (node (lf 24740957921293) (lf 3277117) (lf 24740957921293) (lf 24740957921293)) (node (lf 12684992677) (lf 9371810767442782191646) (lf 12684992677) (lf 12684992677)) (lf 778321) (lf 132507192058031)) (node (node (lf 6493974569610265067656) (lf 3342711) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 8855401024664405458996) (lf 16577454263) (lf 16577454263)) (lf 135804653068439) (lf 113039213253971786519593046)) (node (node (lf 4093878285) (lf 8855211853688846254096) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472877) (lf 1144024264971288648) (lf 139101174472877) (lf 139101174472877)) (lf 15101321431) (lf 17249050845)) (node (node (lf 1008894837821505680) (lf 1008923970718318616) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9445602264933595480224) (lf 1876165) (lf 141304224751809))))))
set_option maxRecDepth 524288 in
private def p529675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc5e847b98f7a19ac37883950f71186e33586f10c35013609a80af0099113e286848f0816113a198cbcb06622f22139cbcb04e62f22199cbc906662f320a3cbc9179a051c5e1432797960c9c5e642a1979a0a845e44271979209c45e042a3979a2f541518bc88c8f2f243238bd48c8319045e44071978601c45e445ff8bfe2f3a019c033179d107e20f8bce8e0f1c1c5e7460397ae180c5e74405880a2f3a5f7cbcf17a6303c5e84bdf97b22f446058bd494af2f645ef8bc493e32f3c5f78bd28d7f1afc00b832106460b741748bca934f269c4f881cf14ad332e18a8204990b010c21b8be710a31064642885099930b841718cc785ba331635f8bd6998704340cd8163027d330610a82ac98f304340b18c78997f182c3c986768123082404842fb85f60bcc120425584120054009825904aa019414380cb81962f0a182cbc5060a2f6265ec2f706060902427c907108d0c4e18982ec905720ac4274cbb85c20b6a537ca6d14de1f6c5384cb9879a1ed42ae81ba82c305845e2480d901a2f6a65bcc6d112d14f629e8bd2866f0cdc5e64cb5821a04ac0a28cb398ee211a658c03f021a058c657c199028132b6086804309de31c60b18c7098f731ec5ec439387262f2a655c3e103360782392c72517b132a61a686da8e471c8c5ec47298e522f62653c1690a4d32962f085df0f261e3c343cbd50d0e2f6a1e2c3c5179905760ae8bc499470bd418082408f4f2f643d38bcc994318ac31786628cd300dc2ff8424884300dc2ff842885072f2c1418bc084cb10845e74105820a08dc080419580ea05c4132418b832a15340c546658cd217843324c9f802e008405140c78192031c0134047808e019c013472b85fa0b5a393c5e70bda1c8a353c7270bd21caa343c6a70d0d2fb62258bec82b716242c2815a84cf152c2a287b70c2a1ed20b7c16f02e2099a64ec2ff05b1024e049816f0325326e08c817105b92bee0ad8bc48f931f245de87cf17651f263ef87c9176d2be657d87e115f1056e0ad801d02bd27f64fd87dd13f902ae0558bc098f300fc63c42a185422f0a14ccbcd0d0e1a3430882988433086430d42998d0e185c14c8240993317442e6806304b1325e29d84b70a71325620484f50d7a13725ccc7d71731324e2d184f90a6d1b96372865e8237046408d855e99231afc2f94c8f913223ae48488b487d30fa45e647a38f462f5242ac8f911d520fe39686d89047208c41f481f90aa077c40f8864991b1a1c5ea4877905621da645c58118e921be437890911ad1d5e35e86ec8ea71d4c11e8756819b03345e14c898da61cb644e88dd11d91b0e361872c990f23cc642c907112d320e41f8c8191ba222a439c82310e530ae31b8c2a864f0c9c5e44c7f871e0e340bb8c7d84d2023263dc6b90e7a1c9263cc199027d09c61388bca98ef241c42840e581ca2f0a63ac5670b7d31ce35b87330dfd30e635b8c388f0319043c082730cc1034e30a868e81a3034400d80d2906b230441a4c7183360502408c78107ea2042152c2a5179122ee14382890d16191c5e44827904e22ea42cc859118223f2637c81117b5204e4098bda98db241c4504c6b83ca2144483886098d30ed4633c85511f22222632cc2710ad1cfe39f8bd29073241c41c4c6380d6009a630c5cb0db1317e450890711651e8e3d18bcc914b23e445240078d4e2f42001c007000618dc12d472d85fe1cb262ec8f910a9316e0a2885b9056216a303c72d17b117ee2fd86070481312e30a8c4a98b30ccc4654c57880a10a262ac2e106ad232e035864704cd206e40d88cb0bb9314e413885898a319040a34c4f905a21b6483886c989b006c320833304c9312e3d68690989301940308275979209d45e0426f84de2f22623c165025d30866108bc897cf05940868be6988b059408684eb0289310e2e785cb09d21c22620c2ef05e20b6c61fc6c317b130f6178814898770b0c0814c398e661c12610c01b184130c66188bc4986f163c39a8524986b09945e446e58bda1b92099c90910dd04b607281a904090016099800502590fb61f68bc68e871d0c5ec4c338c761a843304c31808e2f0a617c131185b00340474829905620a2615c26b04b130966128bd4985323ec613c8dd114d098e1318bc8984b18ec350868c98471b945eb404b80962f12610c64104c5307e5e28bcd178e069410245bb8b762f1a60ec86f18372424451432b86562f2a23cc01b002611e40534c1988f22f0260bc2e505d6090260ac7310dfd304e1ef876d06b130461338bc8981f007c009843f08da1092606c89f011e20de415883698171854351868a981317f435787790cc1051e03882a1028d301e2de83f5040d301636185f2980711d435784d098031ae42fe85f297ff13840954bfd80522fee270841897f30a1c3498676828f0ccc13341438286002c0a34707806e05e45e047038e0617543834bf78ed2138c36b82e317eb1e045e54bf3886610fc5e9860f008213a42184bf182561b3c0944bef887e2fb62408bd097d70bf408a8160882717dc26f846308252fa6104863705160c8c135825497cb1b0c16f830317c92f9e275814097cb1b0c16f82dd05ee0b9c12040e981d213425f1c287051e098c0388bc286630cc403a826497c3011c07781a301992f7e1908305022a0b7a048c28b06460952046c08d000602425eec0e91781) (q (ReplayFast.packedGroup 6 0x10a45e7409b81362f02239cbd108e62f0204ac0951781027e04f8bc0812f025c5e0406b979201ac5e04037979e00dc5e040679786019c5e046118c222f5233fc67f17a91aa65ea86a917b51a963528bd4852b2f5414a8bc8854b2f541528bc28f471e8c5ed467b8cf62f5233cc67917a91a8e5ea86a317a10ace1ca80af048619ac1594be397c62f2214ecbc9053a2f32220cbcf08822f4221fcbd317a210fc5e746838d062f52322c64517a9190e3218bd48c7718ec5ea44038f7a0cfc0e0840286fb0df45e5437f86fe2f2a1b2c365179510063de81c1072a1002403c80717b520264048bda86f70dec5e5436386c62f2a1e1c3c317990fee3de8395067e0fea0f5c1eb178d07ce0f98bc6877f0efc5e647f98ff22f6a3fac7f517b50da61b48bca87f307041ca833f07f10ff63de81c1072a0cfc1fe43ff8f7a0e5419f81c107fd0e061c08bca83f307e45e343e797962f1c1f38bcc83f707ec5e343f197b60fc45e5436786ce2f2a405c80b17b5200e4018bda8fff1ffc5ed43c187822f32100c201178d08161028bc68407080c5e34207840e2f1a0ffc1ff178d135626a8bd08997132c5e844cd899a2f4240ac81517b51e6e5ed8bd50f362f623bfc77f17b51fc63f88bda8b772f6c2dd8bd28ff71fec5ed43f597b62f1c1fa8bca8d571aac5ed473d97b62f6439e8bd68ef32f6c3bc8bd68e932f6c5e9874917ad1dee5ed877b17ad1d3e5ed874f17a51e7e5e68bdb0f3e2f623a1cbdb0e862f4a350cbdb0d422f521f6cbdb07da2f321f4cbdb07d22f2a5facbf517b51ebe5e88bc118062f6a357cbdb0d5e2f42003cbdb000e2f522dbcbdb17a616dc5e843d187a22f3206ac0d5178513de5ec84f717a51e765ed879d17b11e865ed87a117a91eae5ea87ab17b113e65e984f91789069e5e381a7178906ce5e281b3178513fe5e284ff17b116ae5ea87af179916a65e385ab17a1169e5e985a7178d06ae5e381ab178516965ed85a917a1168e5ed85a517a5141e5e985a317a111f609a86f10a1a141a205c40b00f2123c23e41f583ea2f1a0fbc1f7178d03160628bc2818303045e140c381862f0a0f7c1ef178d03fe0578079038203fa083c1c1091e02bc083410980f2123c0e08108820b070403c848f015e0412080c0af091e01e40e08100820702bc2478079020503ee5e880fb178d027604e8bc0899313245e840bd817a2f0a263c4c717a103de5e38bd101ee2f025eecbc317ba2f42079cbc101e62f42075cbd101d62f0a1eac3d517990f661ec8bcc832301e419f81c103210cf619f839504860cf20c9c079067e064a0c7c33f0382063a067c0cf17850f5e1eb8bcc984b30945ed46898d122f52346c68d17a91a463488bd48d1f1a3c5ea40d181a22f0a12fc25f179109861308bc88d4f1a9c5ec471f8e3e2f62390c72117b11c363868bd88e271c4c5ec42f997b20be45e247178e2e2f621e6c3cd17990bde17b8bd8829f053c5e2415582aa2f12179c2f317990bf65e682fd17890c0e1818bd887930f245e643cb87962f320a6c14d17890ef61de8bcc97ef2fdc5ed412d978e2f0c5e6812d178106a65e68bc703522f0a154cbcd17aa0aa45e1404980922f0a184c3950de204d41844285848601e419f82848077102c03c803a87ef2f6c1fb8bc687e72f2c1f98bc685372f5414d8bc281db2f1c0768bc285232f341488bc88d631ac45e840f5978e03d45e040fd978e03f45e840f197a203c45e140e79782039c5e140f9978203e45e84297979a0a5c5e1429397920a4c5e1480f901e2f6a373c6e717ad1bb63768bd68ddf1bbc5eb46e98dd22f5a60ccbdb18662f521c8c39117950e3e1c78bca871b0e345e54c17815e123c03c8c3a84bb09745e4426d84da2f2213bcbcb04ee2f0213fc27f179509e613c8bca84f709ec5e0427d979609f45e0428185022f02173c2e717950ba65e582e917ad303e60b8bd686df0dbc5e54385870a2f2a1c3c38717950de61bc8bca85db0cfc36482ec86db0db45e5438387062f2a1bbc37717950dae1b58bca87df2f1c1f78bca87d72f1c1f58bcc81cb2f1c0728bc083d307a45e3418597962f040c28bc68b6b2f442da8bc68b7b2f6c5e385bd17a116e65e38bd10b722f4a077cbc7178603bc5e84be1978e2f145e18be117a114e629c8bd2980f2f2c5ed8bd1180e2f1a0abc157178905660ac8bc482bf057c5e247598a1a1b24378875897cb2f645f28bca88ab1434247845488a3102c247845088a714342058452889b1434247840b0899115e286840b091e115a29bc53717a5134e2698bd08a7f14fc5e9453b8a762f4a212c425179d108e2118bce884f109c5e746138c262f6230acbd50c2a2f6230cc61917b1185e30b8bd48d732f5c35c8bd88f5b2f645e687ad17a913ee5e28bd909f62f4a183cbc5179a0c1c5ec473f97ae1cfc5ec432d865a2f2a17ac2f517890cae1958bc885ff2f6417f8bcc864b2f2c1928bcc97d72f345f58bc48d171a2c5ea44d189a22f42074cbc3178203a45e844cf899e2f4225fc4bf17a112f625e8bd0898313045e8447788ee2f3a234c469179d11b65e7846d17a111ee23d8bc088e311c45e8446588ca2f42050c0a1178112ee25d8bd0813302645e0446b88d62f02233cbc108ce2f4223acbc108ea2f42605cc19179d107620e8bce88df2f3c5e8846f178112e625c8bd0896f) (ReplayFast.packedGroup 6 0x59c618815114d206740e281c312fa287c2b585c10b86131425f8aa1091610dc3d184250bbe17843434bd798c62f5c618816518ea2a9c00989390b7214bc55084350bfe314263acc6317ae30c409c8a6903da3162631c1f718b3287c62bc12315493146297842697af25f46288bd7016629a2628c97d0036004c2dc80b314d207b450f80a301022a8c25b8aa117b314645524bd78036004c0f681f112fa036c0514bcd8a3e27825e3c33304c12f16003867d0f822ac2485c2cb02111ef6219852f0a6a242c55289e1155a2f143de8bc7155e1b2c5e485810b8a15ac0918a1e978f2ab42b485c50aa616042c18bc914d21b3c3c481c315360e1c50f4bc58a6a2ab4219890b0a5e2aac5e387c5178a2ac42b485810b892f1e5528bc717921fbc5e24bc9955a2a9c55886f50c2a1ae43914bc7955a2a9c36586cf155e2a6c3f78ab10dea1a9c30a82d30e45242e55089e10a6a14bc4858aab0d2a2f143f7866f15612f165568aa5155e1b2c2fe86610bda308a485c62f0f7a1acc165897d039e071450f8a690ad6160c2e247bd955a2a9c55288010fee2abc55886cb0dea1ae439185df18451dc639d87711206241448546f18866118420685ff04c91b262318aa30816159c2b782008d7f118c2ff466b8d7e2f5a1cacccb178d0cfe65e8bd8848719ac1ca824319810bee17d8bcc86270cfc36483128383328c5e240af8f7a070437880af19711cae5e6872b178906560ca8bc882df05bc5e44bed97b232745e6415b82b62f12393c72717b12f4e5eb8bd3192a2f125e8cbed17a52f3e5e88bd319262f125e0cbd1192e2f4a133c7bd072a099a372c6e517ad10865e78421178119a65e7866917812f0e6528bd0818f031c5e14047978a2f0c0238bc0843319ac378821881270cfc0494bd5993e2f0214cc29917a91a1e3438bd0979731fc5e54c0599222f5a5edcc0517b11e065eb8c7b17b5034e5ec80d317a914365ed8bcb0f022f22247c7bd0a1a123c6454c4d8a1a1ef42478c748eaf1d5c5eb46c397b21b0c5e6481197b62f2c4088bc69897315c5e74c3b9792318c5e045fb8bf62f3a619cbcd17b2312c5ea48bb91762f52604cbcd17922f5462c8bc091972f245ea88cb1781300e5e48bcd18a22f0a3dacbcd189a2f222e4c50d03821ef424785c883db07b45e341f183e22f1a0d2cbc7179a06945e241b1978a2f340d88bc283472f1c5e281a3178517163de848f038217122dfc50d0f7a123c2df45c38f7a070428685c28b8f070428687bd091e171a0dcc7bd0de20e543da4135838204d41ca81b88b8314340e0848f0b8106fe09a8395015e06fa0dbc1c1026a02bc0db41bd838204d41ca80af037916ce5e885b317b516c65e985b1178d16be5e985af17b516b65e985ad17a107f60fe8bc68fef1fdc5ed47ef8fde2f6a3d9c7bd0cd60e5437887b28f7719ac1ca86f10f751ede3de866b072a1eda3d8c7bd0cd61bc43d843c7878e2f320d6cbc5035a2f0a0d7cbcd035e2f120d0cbc703422f0a3cbcbd90f2e2f6a3cccbdb0f322f523d2cbd50f4a2f623d4cbd50f522f3203bc077179101d603a8bc880d301a45e0407380e62f0a037c06f178501b60368bc0865f0cbc5e5433b86762f2219cc33917910cd619a8bcc86532f341948bca8d031a045ea46858d0a2f52064c0c917850f3e1e78bcc817f02fc5e144fd97b213f45e2415382a62f1238ec71d17b113ce5e984f317b11c6e38d8bd88e231c445ec450b8de204d428545318a622f4a297c52f17a513d65e984f5178905460a88bc48a03143437885008a0b1bc428681350a09140e09a850d0a05142628681350de214221e9c3d317991d7628686c90f7a1d723aac7bd0de21b243aa475b8f7a1bc4286875a8fe71fcc5ed47fd8ffa2f6a402c80517b51c5638a8bd88e331c645ec470f8e1e2f623a9c50d0d921bc43de87528e171c2c5ec45358a6a2f4a299c53317a51aee35d8bd68d7b1af45eb46e18dc22f5a36fc6df17ad1d465ed875117a51d1e5e9874717b10b961728bd68e832f643a08bd68e9b2f5c3a68bd285d70bac5eb4035806a2f0201cc039179d0ab61ca82430cd60ab2155c395015e090c15546b38f7a19ac24786b2856319ac057839505610abe3358395048602bc1574181978e06045e041839796060c5e3437186e22f2a0c3cbc7030e2f020c4cbcb03122f023f5c7eb17b520064008bda8fdb1fb45ed47898f7a1b2419f87888ee72f6c3b98bd68eeb1dd45eb47838f062f5a1bac37517951df65e58bdb0efa2f5a3c3c78717950e261c48bca8f0b2f2c3c28bd68eef1ddc5e5437386e62f2a056c0ad178102a60548bc08147028c5e040a7814e2f0223ccbcf08f22f02375cbd717b630245e8414b82962f1208bc1171789044e0898bc4822b04545e2438b87162f2a0ddc6eb17ad06d60e080af072a06ea0c6c1c1026a02bc1ca81b480f301e40e0818c831701e419f81c103150c061808bc4853f2f2414f8bc2854f2f541538bc28e8b2f4c3a28bd88e972f4c3a58bd6806300c45e04045808a2f12262c4c517a1111e5e98447179d112e5e9844b17a111265e9844917a111165e98445179d130e2618bd088872f442218bce97e72f445f98bce98032f5c6008bd88d831b045ec467d8cfa2f5234fc69f17a91ab63568bd08dc71b8c5eb46058c0a2f5a2fec5fd17ad02960528bc08853))) (q (q (ReplayFast.packedGroup 6 0x13449c849d094612845508aab155218bc2b3840b0aa2116c22e8651019a033c55781a3057e041c29785bb0a6a2a9c55286b3155a13bc365867f1801041e6268106847f113411f844e8a372a845ec89e08a23068c065843d80420562217c4a1061725f4069c9e103860c2c02d843301ae07dc554849f15560b2c5528123143e026c0f4810301a507de0fb8a1f18ae2782083c805020e2ab2185caa10932318c55441c3897e130455580ef09762aa44f080b10a3e122c0e187db00a22ab215acaa108562a9a0afc907119218342ee40e18d76157a05bc11502b102c65508aa908c212ec25c897d15560764027820702ee085c2bb8aa1087e02c447288c5085d02c615b884311c6038407180b1091600b404786991062187447c889b082d0146552815f155215840938a9b0246287c550853700a202dc15a87490b42139446188c5120a23944558843087a088c3108aab000e13044be848b01c10ad6554856f056a2aac3e587d515622abc37083870ec21e2215acaa90ac213044be82050b0e05b42bb85991186231448288e51156210c15a84e50dbe1b8c39f86e1155e1f0455882d10f7206a416ac3cf016a2a52168c939178a19e42f942b5898225f42b7846f087a064c111838701c22abc05a848b0f822a543408ab082bf2a940938a9b0246287c026853103da2a9c534813902b20b440af425f954e1444552421795562a9428b85190a36138c091812715522a845568a1f153607dc370897d0cca128c25b41c3955215dc0038aab0b3e053e46288e511c61a5c111869a820f146c552410598620124184410185aa009a069caa9093e2aac23080c9040205dc046882d1062241c47c88d51136034c5588651155e1f0424086a081a72a8424f8aab08c201343c580d300e60354143868108d200b420b85cb0b9a19da069c49f1556032402689390d9210743288649154a2abc28b84810d421a0433e87d301aa17cc55680210e1614cc55384ef02b10326080897d0192016c55080b701a604044be80c900b62a842488aa30ace10ac55381050afe1712082c10112fa032402d8aa102d22a943fb880510022ac45568aaf0622188c3af85650d961dc2080c1d9155205a433a40c981922aa40e98a1f0926127c5518aab1216026a064c0c901a60b2c08481011546124455081690f790406033804d1272026404d8169004e287c3de81c3154229a42158aa702c6052a069caab02d2034a064c105020e0b2c15e8aab152a03245548c7b0b0604045518665094a15a455085c10f7904062c185670b82034e3de849b154103260e984a9143e026c551404d81a62aa402680c9154201540a781d90392074c4be8a69143e0304080810701360b2c55184a91555053e12f814f009a05462418c30829f0324550804d01a62aa40a88a6902722a9c2998aad0926127c2408aa31556053c3504151809a034c55484a1042d053e32887d3155d032602680d3016f126455440538ec206e2026c053009a053c54e830b02a22a9c12f80b701a62aa4064816b009e085e4be81e918b103262ba885f112a231c217404d80a6097c05b80d3155215e4550804d01de03244be8a95009e0ad42bb8841108a243c44a88ad118e16642a08563091a2a8c33884b91555013612f85791542112c02980b7009a085c54a8c5903d202d44be468f903200422bcc25f01a610cc29b857900a210cc029825f016e034c554801d00262a9462c8c750ac205b40f4897d0aee166446288e510860ad434787430e222ac43e087cb155e1944555468f8b0e06fc4be850b09b202d454a83c507920b7a15ac0c901c20ad454a468d800e134a1e3c3cd078e0b7a2bcc43304be034c29f441188220042217c5990437158455241558dc22a6a092c74909ca2a92029c0b701a629a4102805301de049409b8a9d04360132092c0d3016e081407e80ef00a6097c025812515f614dc29c84490976131c18b82410916180431d8662824b02dc069820501de03dc0308aa914d215e412f803d126e139c27d81550c1e2a741858aa50ac21664461890510ba05ac08f812500a2004421884119836206212fc0d31552145c55240b781a62aa40e48a69016e059c2898151154d02de0698aa9039229a40e98a1f02da07644be80b70ade01e404d41b78d1e179c34640b781a62aa40e48a6903a6287c0b681d912fa030405b81b70996122c00341b78182131c24581b71562204c3a18533154e13bc37e814f153906de3d081b50f4502de55180d31552072453481d3143e05b40ec897d018200f400d8013126e2a9463a84c7087e122c555840f08221f2c3ed8ab1155a162429981b7036a2a9c0a787ad079e0f1c2178a9d152a2a7c12f86fb016e09442ee88cf1182209408f801081a7004c0698bd7098a12fc63a4bd798a2034c0298bd7020a041c16582bd15562a5463d858318b215ac04d85c115461ef42528aa098f702e45344c5181a631445538c31018204e453440d397ae25f40e781c5143e29a42b5858301a6170433ac7bd093a2a82069cbd712fa073c50f81c514d205b42c18c51154e006c0098c7b014e036461880c909de04ec09a8a95153a10ac1e68aa11562130c33a80d298f712dc2158aa098a32f5c0b1801318a214bc63a8c5917ae30c40a88a69038a25f425f8105013531d65508aa512722a8c206842298a315fc5eb80131272) (ReplayFast.packedGroup 6 0x23e444d44598e6e1b62214c56f0851113e272802f0bee04bc20c842d843621321e6c3e7035208021e3c637051a096a188c86d112d0c3613a82628447118c11142d58daa1f8c474890912250b462fe86410be50ad635c873d0e51097e4108010844700b420b421b91ba227210bc1850151070e01080a482ab17f432f414f987e1ca2071c7430f3e1a9a058c603037502b631d863d0f6d013e04a81550e3e2a741868051029e01344f0813714d2070c219852f087e2aa40588aa50aee1f6c3e9856115562abc263897d015a0764027857102da166446188c5120a23944818843024e139454d8739070e088c0c980e2838705542a8872f0a7d05564f0815513c2053c39a872f00a2013429f81630b7105560a78735012a1614028804d0a5e2aa428587db0aae136426d8aab0f6206e42638681078e25f40ec845880a3053c04a804d154a01440aa8aa90386161410b8aad0a2a1f6c3e984fb15562abc4f084c70ec225f40dc81d9183d085e0e181551552014455285330a2e27820e1c155155201442198aa5012a0134553850f087e070c55689e1016213940938a9b0dc61b7c3708aaf0cca0b44263848b12fa07640e9c1a304090726272873e83872a940aa8aa9154e143c397853882ab01445528095009a160425b84c3098a2aac332897d0ec20554297843f0b7214d455389e1155a15ec26b81c50622187c53481c309e222c4487890109ca1ce20e1c14f012a06e437c83cd15390556028804d096e130c3328569012a16040a785c3042e2782028c9e115422a940a7804d0a320ad427d8155155e0144556853f0fa21cc455584bd0391014655282b5154214640a7804d0a622aa43ea8aab0c5a070c02881c88387053c368875506362a6a0aac2b515422a9428c84fb0c1e139c0268bcf029e02543c587690ec206e410d8aad0a622aa40aa86b70dfe23ec47988dd120e20cc48887e30d26134c26580d7038611840e9808d08e905565528aa10a320ad40a784fb009a2f3c04a87610372086c0aa8aac84370ad45508aa50a3213ec0a78095009a1cbc398853f0b72072425f897d038a29a416a81b083932a845528aa30aca113a0a7c095029e1fbc3f58aa9155a072429089e0839302540a787eb155a1fb4555861f13c20c440e488c3120a240c39d8aa5009a1fbc10d84cb09ca10fa10dc095029e1fac4f087ef009a02c4219853e839302540a787ef155215dc026821b0b2d053e02681c90b6e053c35788148393053c556804d13c2148c2908aa1155212dc2618664829f025402687f10fe619940a780950fe2199423087f315521cbc3c5804d0866134c06b842b085a2a9c3888bcd0e921adc4f081c30dfe074c47d8a1f11ba026c419808c812b025455089e104be2aa428f8aa50a7e12340e4849c891b097c260848d009a1abc63741c9898212344f0809504be2aa402687fb09a6132c2b681c30392074c5348a1f02da0e1c0c8809a8983025415a448d9562097c55487c7155a1f0455789e1154a055412f8aa915621f2c555848d0f8e2ab44f08aa50c5a1d5418d849d824e2a6a246cab104be2aa43e38aad012a2a844f0851f0e3213ec54e813714d2123455289e1012a097c02684cd02c6048c0f48a1e891b2ac412f8aa90f8e2ab43e58aab012a2a844f0851f009a0146260897d03b2014222cca69009a2a5405c80ef01a10c2e2a78508856f241c46485dc812b013455880950cde2aac357804d156202543378aab098e25f412f8aa90f220c2c102848b0351025612f8aa91562013404a87cb0d462aaa0aac12702a90256219825f009a02540a7c0b113c104960b8833c812b0134003825f012a2a8c5558aa9156215f42b1814f0b3902560928095143d049612f8aa903a6278204ac25f1552025453481c913c10256026800704be134402d81b7057a204c22d8939018a03fc04a82b7009a049421f42b78c62114c214425f956215f4026849d0b7a169428d84b7098613145518665155625f405684590ffa19bc15b8aad036e187c34e88e1121e22b4486848d016629a40b681b50792097c3ca451b809a127428d85b68a8301bc066449d809a127455584bd09862a8c55085410aa20ad42988aad154a113c3988565881a180a2a8c04d0b720ad427d816313c102b64be80ad15451506026849d1556130c28d449d956201343e28aad093a12dc15a851b0a61127655887bf155e1f14556849d0dc22a9454d812713c112763498ab10cde116c3e28aad089e14d43a9861508bb18ec646445b8bbe1784646444f95462a9449c8aa1081a0992056ca1f010202a60548015015911360d18160885f23442ee440b920a2172185c1d913c1097e37b8a9c83ef20bc48488628273107c107803a81c31af40704107806e011a069c0130036028a064c5e9184501360648aa9020e07dc0648aa901a62784026897d0816128c555830b04be14d409c8aa517a213945e484830d02019c067430b8a5e138455241f781a610d455041398c5e1142064c9e10192124c250830b1545034e069844d18162a8a083c9e1019207da069c9e10192113455180d3085e2aa2069c9e1019207dc0698aa713c20324026897d01b62a940918a1f03da29a406681390879034e2268aa313c20324069857f12fa12742518aa11556041c297444d93c203242498aa9092e07dc4be440b88c62a8c4be80db0192)) (q (ReplayFast.packedGroup 6 0x133248bc8cd122d06f62dc84cc831b06f42aa818c99db01b422f46338bf21a7c3194ceb855a09d2674c2f705b5253e0d180cc929b17bc2f58ca30d420f74646894f1282127c3fc894c99cf1db43694ce585e2066c0a4468d8b7a1a32671c7630ad21e22670c2a9036d337e3c48a7c99bb2f7466dc6a319b311d42674cd78c761854350879b191933561998c3491ef23dc47a4cd38bc21a42668c63b0d2d333e31d86a10f463232666c0670199332e143819701a133066148430997b1f8c45f891499731abc2db84ca995f0aa40684ca78c8e2aaa652c0070b6e134a651c2a9193f1e8c6124c9d8f161cbc37f4c97857a0ac264ac79b0d0d1aa6354829b0d15324e34882bf191919a660586688c43037c3104c9180e2322e19582730c8230d2615c05f00c630aa642c4e71903068c57d4c7f8f361a2263dc2a1182131d643c835682cf059c6574c638f361d0c3914c59821a05dc0c28c5782c604aa628c5d3097931160b98134987b18543d68bc90a661b0a61dc6150d821e943914c2b854a0cac608490b8f2623e2484c04109de242a483c7a3101923e6178870891ef082431b881a91d3198c32f82690ed20d7a472c4050b41234e04388d3011123761ae836106420b8416e48db8bb61c22469c26908c2198a460c603189522460cf8be6911f224444748839122220a435c89110d50046460801090d3230443445dd91ba177212fc8dd04bd233646e88da903b23e440e48b791f222da425c8f9109522fe47c88f68d1f24243474899921223a243dc90911312126484887a904b24244244817920e205a31cc8e511a618e22eec8cd0bb9150e45f854280232094008481d903a004240bc81700210c3603586410619307e13482730506018c2e68256983700bc6424b6d96da205250fca1f0e7d25f64be81b08fdb00ac3f6414f85de053a288cc310a2102be2c480ae8dcb17f437248c5998a23122c3c7930b0d12f610484bc8b4318542d0472b822a1caa5efc63b17bd024631b80908273016409c4bc38f162f0a5f3c04317cd22ee14788ba97fb2ff401b44138876104a12dc20904b5095e104825684a708241294bc9987e2f221e3c065078d22b608c88ac908310144204429880a10a22a7c4050a9d2f8e1458be2884710142114265880a0992334c4050cd1109e2028426884b1014212445f880e117a5f7c5ff17dd2f2630a82ff1791165e195806b0b2d302616e82db06420bbc1d94bf18ece06e25f5ccc505ca1d340dd4bd98b2a0f8c0f34bd789de051237dc6a10c761bea5b6cb6d16ce1f6c5b84bd187be0eca5e6c4fb0e512f263d687248d3718ec34d4bc58c621d6a3e6c78b0f9a1f22558c3e306c12abe06c8086955701ac61a4aa98e7e1ae40dd4939846e24e2553c02102ad2a9635c8aa38e7e308a550c23b047a1142012c615004a1682083c405020d2a763c78700953701642284a698eea1e0c2af4421880a108250fc72f0e921e3c38149e1822a238a4edc05500b6032a4bec10d032e06a40b18140926f191c49b493984721142419c8dd106524de1528c10843f185c10f490f8b22329a486c0431889242e0cf8c3c878f08241e349058c8209d4331425984120962481c2db05be0b84190835e9203331461146238812188a479c73d184523ae07280a491c730c417e81b102ad229e1048c2a9143229c46e88571142241c423804302ca0434622812905de32ea470c11502ad235618288d1822a30c40ae48cf85fe038a40ccc31103118763a48cc50bfa1872464c1770149231617485fd0f0a1bb2414c829002122c601e80430c3f0c1430f48af822a30c40ac48ad85fe0cd416f48ab909623e443e484f909e2282390c1a3080206c238fc23b047a114a17cc6b902b2055c38f8721060e0be412182d10f220f7c1fd8948913b08dc11c84529137068c10144dd9126157c204811709b9225620484dc912730c40d6811302b1221631586130be5217e177870490bb0a0c2be484583820b6a421c11505fa0ccc16f48418c06301241fc19707a920be47c88f70e0120860388641052609b4131481983622faa400c4e302ca14a23fdc90711e51fb6086817902c62fc23f5cc8111b515ee662857a8f7f09cc13047bd8b22059c29547b18e92308a3cac2a10c821dc603882628ebf241c442473b8042032a39cc2c302111a6632082750d311bee3bc81548307060c2af46e380c2022236ac8af0d932424417452d8b2205a429646bd85d20b7235dc1a515f51a7619082de8d371e140aa46998bfa1e0c23d86668d2f17f460246798f0a198233ac2a3181119be2dd88148c930b84171862d864a0b5a311c6c709b90cde19b86c505bd18860bc80888c3f04540ae461d8ef2308a2d0c63b1801167e17086ec8b0f1ae43c587910b0d167632385f28b33241c46a427184e2098a2cbc2711869161e39e87228afb1e14332427d84fa09dc19f457b8abe046c26e4579805602222bbc03f033e04fa210cc0b084115d608c81348acb019c053456397ea30622a8c27904fe09022a7c0371875148e102859102ce276c4f481cb12cd14863b486648a3f0a2c320827517c5146e2fb802f09ca106228cc071004d143e13d8281048114260d4820489e306c40b044db987e32ea0a7c743029d1366141866489af225444944c191d6212225ec0650512096a24ec4e5005e17dc41f8418891b) (ReplayFast.packedGroup 6 0x20b4134886d0cc2199412d85ef08e20c840138391022601e26ebc179005604340b18daf109a315c09484e505c233142fe86ec98af043462b4dd588c618826e9c46104d2023a6e8c5e90bbe138427287b09b9f178c6e6462d8c5a0c9c6518bf51b9e34bc00a848117c1373e6bd8ca30c6e018c0d8802b02f234bc0198dc31b6a0a1c14b80d702121abc2368d558cca09a46aa4dcd864a354a316c3270c5a328a6e5c0d701be32ba316c62d064e355e2408d018b7a03bc680481980c6355a316c04302c605e4086802b071617fc40c8daf084e13bc4268857002e04a40a282e105de18b21e2c3c505bd37266da8dc301ae0a1c6aacd55010d371e2f385df0d5e11b432f4dc5830a03940fe4dc38026005406a4dc1822a041a60dc4e11835368e19282ff1b4536fe0948dbd85c206ea663c32505d2331a6ddc73f0e5136e6031886e9b6f018c40b882d010d305618384fb0d750c9e60a81a9064e349417f8325187e0b7c00e8021019a12040774db5802600540664c15864e30546d9c325187e354a6d8c02b0d7e188266dc4e10a4d30561c583271a4a20640338283182a336c2b28013002e033406783c9078a368e61f82de99b712045ee4c15890211d240cc163021a00ac0bc8daf109a04a417082ff07b30c9461f82d8871709cc3ca43278c1e368c154863b064e0f641f381a9195e035c07280ef0716124619282fd07a10f5e27381588717018c0158209021a010c2778daf103a1a3c47d8831114610c42488089011605dc134832507ae0e2c3c58dab05d10f666d182a90c1e336c61881b101aa034402f801500ce035c1ec84e710310f660bc8db1105a1fec19282fd1aa60f6435a8cc50f1630526d8c02b0c76021c044826908c21afc3518dad8d16177c33146bf8d7e1184231842499b7368c31d83270c1e010c2778dad12fa215c6138daf1b6210c4334843519b536b63078da305520c9427781630086043431d832701a2035c6d6878b1b62215c47d81451b560bbc1748cc505b136c60218c27086236bc334843517b936be104802b00c636826d6c163008604340db83d707b21a8c1ed82ef0b2a051442b8c77184e218421881e7086a05e43344dab8e621adc37f4da997c2005467d4da39b4623126d3c5fd1b4b0ba466286ec8b3f167c0944da38c1e1e3439886b71b4623ec37f84e709de20626d1cc030c6e082435b860f0bba17dc334802b00c627846d0c10d0086097a6cfc43509393676236826490df18dc33b886f04ad354e08a8d529b37019c07280cc995f06a46574d9988ea02a26b3c03f1acd35966b2814887fb0ff411a83fe9b2f25042d04d958c761a846464c7b94d231ec2af4d9398521bfa6c8c8d30d261fa26c7c5810b8534761518c9f036e1cd468e4d8d85860a126c5c769102931ee2388154955f01840be8aae864f01c41938c7a87870f0c0db4d619ac2215a278cc31060e13c26c4c4630829361e246841a9b0b20cc0444d6380c203646b14c338c8e0a8c6194d83832e05226c0c31907f535fe19382a304c12f463c88bd09afb13cc27b855e9af730c403882a11af306c406a4d77808613ac2184d7581ae133a6afc5f71abd35ce23784249ae3225c20d4cd38bbe334a6b7cbdd00ce30c40d880cc9adb139c0ae4d6b8f5a0fa400385b70e86204a6b4c4f70b15359e06b80f7033202ea6b2c4e70a75358e0ce80ba9a5318546944d61984e10c242fc4e710bd2a763988a9c9a471cc43c783e11a461c026afc4df086e1062149c29301a935763b486ec9ab70cac16e4d59851a095a6a5c60b0f260a2c6398d4b04ad355e0458d55989e095a6a9c2fd05bd3546305879317d2352c6394d4f8e661adc16e82df05c20bbc36c8d0d187132f634986a10e621db43c783df197a1c0a6a6c6c50371352e43b88fe9a0b1a4464982aa970309a412b494b8332036405d471790da1fec38287030bb21e2c3c9878f1a0a096a2c3c3050e321c5c38984eb12962e042c385a087773234345878b050e0eea6a4c6af0a19351e0cd83e1077135160cd83e10769350e3bc86ee9a6318546984d418e8616dc29e4d3f8906120430a86470f360a943484ce7805a17dc26f84370832225c10d8c6d11da10c42ea860d19ae1cdc6734d3d88ca117a027c04f155934ee0cd8a13144e06340624d3988c2023a69bc16d03211dc615287709a6b035c05d4d33833e02ea698c63b17b534be2ff84269a5b094c048828717bd088e0168463181a088a695c48b179134a63d6863b0d463232692c6150f5a18ec1548690988710dc4518c2710f623ec20c8415188611843c98d248aab154c2aa833c9a4f0f745108a4705820fe2692c78f0df5348e47f888f0769348668686d29a3f068c0ab4d1d8f161bfa68dc837113d34662fb802d0836227c10d883711da1b64369835106a6023a68bc4350445345635b886d0ff6094c3828709050e1cc4689c78b184934461998d0f8c8e0a8c6084d0d913223d2396c5f708361cb436d4d0b910623c2684cc310a31341e41b88bc910320d44404053810e09a40294d05850e3092029c6a30112234c230845b1972132c332858100a5340e2db8d018d5e134a67fcbe3186a0c841d9442f90ee10ba67ec0d708c2133a67dc5ff08da109267cc0d7010d33de01685f709be10dc20c8c8f991e14a267ac647028d33ce2308cb899e30c143034cef88c2)))) (q (q (ReplayFast.packedGroup 6 0x136e05f83e9005e113427284db0bee2dfa26dc043194a20644298bdd050611d44128c590151113602983e9017e10d4240844d05d230fc3c285fd004a1b9c16d85870e7d11361f484350bee00bc2728419112e136c0298481126e08243a784e708462ddc6188115060a11325bbc10d0086205a211c63b00be30ac0c280e505062f5405480a308d611ec00c8db50356068421186230abd1d3e02984db0e9e0fa402984810c7610d42fb802f09ca106444b84db126e08240868043102e017c615818501ca0a0c05480a308d611ec00c8db5032e068460d84231afa2dda26dc8c507d202fc0298481126e10d42fb802f09ca106444f88371be221ec45a889718ee335c141859507c233cc27388d50bee00bc2728419113e21ac415889718ee0434021819b02c63164661844f03ca0bbc06b8bd509b533ce4878ca509f62dda652c0430c5931be07580f103811fa642c8148849f08243c78cad10ae31746d088891a8a093c6a340538fd22fd46d387e919e618ec64883e9005e02fc2fb84e518de340464e8ca51972035c5ee846102f2018c0298d1b9a36106a64ec4e5005e10dc39984e91abe05a46474c6f8d6e0fa427285f719e61fa43508bf50c1e00bc21a8419112e1fec6f68def07ea16ec6428c6f193a20526f7c3e90c1e33cc3f486a109ca17dc01784350832227c41b889718ee2fd464880bf195a04546f784e71be20a0c2b186650bc6116c235847b0f321e8426e4df180c634ba6f7c4e50bee00bc21a8419113e20dc44b8c6d0d422fd421880091a5e0a0c2b186650bca011c04c89a309462dea6f6c4e50bee00bc21a841910f622d439984e90a4a127c5bd47e98fd22312642c4ef186204540d183d6967f326420d47e999e6183c1f4802f017e17dc27287e9108a23ec10d841b0832118421a86a301de133a422c6b70f1e2a746d582ef05e232123f4c7310d6e02fc3c78cf30c76183c1f487e90d46211454e8dab05de0bc42738c31022a05840d98b3f197637a6215849c967f17a459f484599e61a8c35b83e909ca17dc31d802f017e23ec47e88f50436314c44c841b195a1b643698461022a0b843b4865f099e178c2fc860101d603c442247e987c21cc435b84e50bee1e3c01784350b2a106424e889710f60b8463b87fb122632b454e8dab0fd230c408a82ef09ce1a4c16d81610bd21b140d981b9191933ce648860f07d237a45fa8da70c6e082401785f709ca1adc24082b7112e357c679841a9bd302fc648860f07d237a44624deb8c7e01cc69e4de98c6e1e4c104802f0bee139435b881b056e23d444b8dab16ff10ac20c47b989ca10dc5bf47b38f72154c3d94de798ba22246a34851805e10dc27088511219319e6338cc28fd71fac1db4de5832e066c61880cc913716f444d47eb8fd619da6f1c5810f6d375601185a09aaf191c1314d2f805e375268ac43702d2113a61bc60f05e22a066bb880f98ca24321f4c3e90cd1108e30a86430f4a2f6c3268c8c87d3355c21183e90d3d1d3e618811503460c140ab469f880a17fc69843e9884624dc03183e9017e183c40783e903460454618860f084624dc20280bf0bfe36a4540815902ae13e46978c370c221a7c3a78632986f00cc01c8dc30536070234fc63b0c221a7c2f98b3f9a9a3232540c5ff022a0f5c2718733087230dc1fa86a10ac609a46f18b3f15022dec1cf849f1a2a22cc2924de389c62cfc1cd8a80986f1e3c61b8c730ff622ca407c6b71b5e0bc427788fb153a1c1461c870907ea1cbc2dd878b17ea203a6d8cc310346366a286c63b0bfe2fd435085630cbe1434134846100c6023a6cec46104c924de195849a923305e4015816909c604aa24dc071126d0fa62ff8d9d0bfe0fa43c28da487d319a406f81790bfe108c31d8405017e0fa46988c2b022a24645fa86a10ac6197c13c84771b2206b403c8d2f006604244b8849b12dd36462ff86691bc6109a48cc6b70cd2037c0bc802b0bfe0f842ca87310f1e36c40cb81e310ce21a441989191b2136c63078c310cd2378c6d8882d0ff6217e0ac885f02ad378e0198db51b860af40844de180e20a9406a43e98bfe19a42028d31195a109c42b801507d1377e39f853a864f1ae418283269bbb07840ee858d01ae13326edc86510d2212c48c859f0ed21f9a6ecc1e703c2035c6ebc1971b69355e3c28d569ae7180c132438b998a0e2a6adc77d1aaf180c6d24c4f989e023a6aac2730c82199a2e0c56b0b8106f607781bc91e71ae4479413f806e04fa659c0371ae531c60678013084d28562ff8d9c903300ac0bc8c57196618b60868c70892324341d78be6884717fc2408d9c87d336bc6454393851618dc65f414b80ce041c0a580cc87170ba46ad4327822a0ba416d413f88de108a071c043021a2f9c0a0813f09ce13bc17780e2817f0c9c05f8bf505060ca42408ca2865311d4106c6af0cc902fe05f83271aae328a05fc62d064e0fa41c58bf51bae06c405f8dc31b6a0a5c02b810900761abc106820f0cca0e4c1c68471065201e205fc62d07160c9c6518bf51bae373c0d88c3107d2120405f86af02f203340378d0309a610dc2d9807912de28540e58a46817f18b41c5832717ea375c651863707d2120435780bf0c5a0e2c1938bf51bae06c41f48490817f035c618806302f200ac14380bf103211846aa481980c605e401580891032) (q (ReplayFast.packedGroup 6 0x136c6e58c03185f08246db47b189c21ec25bfc17f0316042411d805707f224ac28c44998bb232fa0f7c1e903de07c45238499149524565f4806304d6313a455c5fd10c71de437647e980c61bbe0478b7710590a8608a8cc50dde0b6c31281c081870434410807100a619a40bf802b017e17f406f83dd02c6066c15081dd050e030c4328cc50ed2212c2cf42a1884e004c5bf424b822a0b6a061c82102fe062c06f80c312e625b41fe87788187101408480c3047600cc28c83f91a760452123c60d0ced02fe125805305c6091c0778d010eda0d5401785f709ca02fc6d88475021a13342dc873702ca1b74097882b11e102fe125824706aa17dc0298d010eda03bc171817f054218ec65780bf0ee20f7c44f888306c10a860bf84e5005e1db407782e305420f7c63a80710c8224545f08269021a0d841d8c8ab02610a860bf81a909b6034414382a10c6e018c12b887110961f9a1aacd0101de014c3348da908da33ec0bf84cd1b6a16e40f981ed035205941ef89ce848f092c02982e310c61fa401785f709ca120431d84dd086a106444b889f043631b43af88371056220c4768c2f00ce03946d8810d008604bc09881770696335c3b68c130db609a42ed80a316ee004c12382a5019d0d2e3078c850861091e0bb804300ce09a41a58355048e028c36d8db50baa065c218813b076130be017846302fe1dc46174cd9886a10623f4c8630496014c2ff848119b20a94677810d00861a7c30786b7190a0bc465e81b7084e1e2c6e18709032e1fa2677cc310346378266cc0530cd2120431d877110c613740bf802b0bfe092c1048063084e0994230808f105a21b45bb825303460a1c6e1477184d209ac3b84c9d805621f443f884b106604c4006808698fb36740474c0d832a064a5fdc201018a081a5e6c31905d924560388c35064205fc015835b10f221f43af884b0262042c0868c310346055c177830512271e4c67f48638496218c0728481195d218e43184e50bee00bc029846302fe136c601841b00c63032431c24b035217fc60188630552370c213486380a619a426d817f005617fc31b8819084d1f9e098810d10c5136e134826b0f2911ee2b5818e849711ec26d86a3049613f65ee8cd88497014c27e84db09ba18ec23d8bfb09ca17dc01783dd049605ec17187a10eda335c64e8cb91a06118406b841b1562227c03882a5106e31f413147a18bee0d6c43e848d10aa357c36d86dd0d6a1adc3978615060a2f3226dc47b17f613942fb805309fa0f74171860d09b62f7428f8475099a133c2c686930d5e1e443b687e7122224542cc88550cee176436d44db88f62fec27285f7005e014c27e83dd049630c40bd82e318ea01c43208821022a1e8426d89130ed21db4357865f08c2106c44f8837105630ba489c02f07ba05ec1b0891310fa11846c344db80a6092c61884fd17f60b8c0bd83dd18ea01c441081150f42190423d826909b61da43b686af0cc11e860c583dd02f60b8c2f28601004e00ec11d82ed07f228ca26dc4fd00a605ec5fd82e307ba31d4038864104d230d419d832108f613942fb802f04960d6c43e848d10aa106c6af84190db6118465c86b707fa10ac26d447b97f613942fb802f00a613f41ee817b05c610d420c889f1106120426e835706b609a423d44dd86420c8c24d447b97f600bc272805302f60b8c2fb84350832227c4158131106e0034697889718da002c240824b0ed21db466b86a11832183c33285e308b610c4235847b0f321e8427384dc97f72fec50a4ca58d5e197a489c02b07ba05ec1b0887d10fe21244258833122604c4002800d02d2021c65c80d703b21e4426786930fcd31d65f4832304d621b463a4bfb880a014c27e83dd049630c40bd82e30cd200ac06f8481022a2ac40388821054a14645bfc0cf00660422558c32300c609ac440c08711020d5a27ec24b00a605ec1718d7b09fa00bc2fb84e510c62134425821b10fa106c6af841908c210d46b7826b19721db455848638262042c47144fd849606c443182a91b8613f467d4863849606c46bd805302f618dc27e8d6f005609ac67d881980c6372227ec24b03623642125c05302f60b8c086816309fa00bc2fb84e5089e04a421a884d104a086c431841b08c2092c1ee819b1bb9092e27e84e5005e17dc02982e3021a058c0bd8129109a086c20d8461109621f422784351a2a32e4601876d07c608241b0835b0496368227ec05305c6058c086805302f619a4226802b07ba066c094882510c607740f080d701be163423684cc889b04343348c03005636bc426812887d3082431b82b6843f0a9c024821e862300bc21b8bfa837b10dc6bb40bf89ca00bc6af841b0b7233ba029c44d00a630fc05f86150c761a8c64681bd05d21e142fe802505b61c4c37341bd80a602fc22686a30c2a18ec64687a50f5637ac61f81bd022a0c1416f82db065a0dbc1b5866508e2157c27e8622817f231405f8c91051618dc2268053187e0fa401785f709ca06f46188115060a0b7c16d8321065e0dbc1b583630622347c6188d6d09b50c4635783290cca018c230825b0622106a26dc79107c2136c27d84ff0f6e1ee226dc4e5169d06f61f484e50bee3244226802f0e9e106c23084db1abe06f226dc3e909ca00bc2268c9109b61d3e1048897113e2ddc415806318b22f742c3c2831b31) (ReplayFast.packedGroup 6 0x35bc6d880cd1bca133c266851f07ba06b434986b10d5e11ec3c881dd01521ae452b82750c6e1faa01dc0c3186202846f580bf0bfa014c01581cb00e235ec320882117c20f7410c86af0ef21bac0aa826904de118423684710076340c26980cd1bca05a42c685a5035a0784070886510ce212c4198c2d0b3d00ee0388be1031635ec1ee80d701d600ec046882d10661d7c43f82970d721cf452b8c550dcd0a5e6bd83dd0f26331408a8d09125a24ac33883f90632302210cc0530142030c0e5807117c2062c6bd83dd1042190405f879107fe0774523892b14a23004215871d149107763c983dd07fe1ecc52841cb8056030c618860d014202fc029863704d6018c0e581b1032a21d441a8087011e035c23080d1019a133c143829700421a4c357886f0f1a0be20cac06304d631d412c40c3814202fc02980c30c8207745ee84750d3209d405484cd0aca06540c781ed1b690776050810d0c1a00ac0ee80ef06aa08641a585b902ca13840de884f02550d2e266865509a5086605f80a10186300c0ee8d0106aa03bc015864100e218346f58be3186a0c8410c86b906720cec11184cd08e20d2c0b2873f1afa14f2111c5b504450d2e35c810d0bfa11c411184d30ca2167c4238c6d037a2a8a111c5b90b5206f408d88a084331e4402983df01de183417884ef129a2f4421b8889111616e445f88cd09a61c24349849883bb014c05f80a10186300c01588210c8201c42fe83dd02c6066c0c581ef03c207742c680d7099a134c35786550f220ffc61a8a511426162462241ef8336058c086886110ca31dc4258cad17ce04a435c873f1b79030e30680a100a618dc061828b0646072c5ee8475099e1a4c35886af07be1e443f58197033603446cd80490559072e145802b04d6018c5f4891510ea118441a808701ae133c34986af0f2221ba061c60d0142030c0778355039611d4266858d0b72059427584e1037a10dc62f85268397028406180ef035203441438355005e18dc104810d00a6136c031825701c721c4021881c8187028402980c307c61abc27e805301860f8c0b1810d0056136c0218daf185e215c0e580e28187028405f80530186019c3348bdd08ea00bc26784cd0d5a1abc2c681ef0d7222b417f847b014a004c00b8db5078a033a0f7c69300ce058c08685fd0f1a33146ed81e11bb2065c05380cd01a2192c00f82191809030e0b1810d014202fc2fe80530056136c0c58cc5008636bc0f78427185e213423080d718ae167c267840d0ca62882050c053018602840bf817b1b6102860618c3117b2120402980a100e220841528cef1282033c1ee811516fd02860618c3100a612045ec84dd0c7602fc05083dd07be068c6d88cd70df600ac3b880630c1e1184047882d10da1fec12c82530bb20a1c1d2839d0e12035401083d68143030c029848117b2137431d834b005e10d40508db10ee2118c031808f044620b44368c98814312041a5843500a62f6426e863b017e17f433787170df61a843bc8c19013a02844b784a314a91c5e1fe8595148e2c945a086bf82e211ea337c7710316037c6938a2112de08bc6c6434b8186014c2408bd909ba18ec05f85fd0cd200ac3b880630696068c472860f0cde035c0688db5050e1afc62782528cdf018c01585fd1562021c170882d1066331408a8c8510fe237416d876905de1b9c39787168697018c01580df049f2ac404382e11066331408a887f1aba2372061c053090202fc2fe8043018600bc21a87e90cde2504127817b14a6335c37d87790696118466288a30f6221ec20a4a538fd2014c33784811282093c0bd80e500ce030c21a8bd909ba02fc4a686b9004a365c63880cf05360fec18a831905b52506152830c8cdf1204061843517b202fc02983db07ba0f7c66b86a10ef230dc3a4866e849f014c05f848117b2030c01787e9128210d402184dd0bfa093c529834b129a331445186fb0ef221ec23087b10829294e02980bf09022f64061802f0fd2250403384351b2e31c406681eb03e625bc2508a5298e3007c2d0494d8086043417884ef06961e3c454885b111e052466583b2849f12040618435005e010c0298bd90c7602fc2fe8163049e335c4a6877905e213bc65a8dd11809093e1fe8d9705e2093a4a0c043021a035c07283dd02c6066c0ee886110ca31dc4258cad198604a401282e118811fa624080c3086a00bc021810d17b218ec05f805302fe1dc4231842700e20a943f4808d01ae033c068801f032e168430782f109de35840a447e98902030c017805302fe18ec3b88463084e208421a804317b202fc2fe882d106231b42468d17082a172c270843117d613bc66b8d3107be0fec4a0442784121fa2061c4810c7602fc2fe80530cd205fc3b880c303de01c41528c7083df00ac104806316ee20b463e40c380a6120431d86690ee205fc0158405008604345ec80bf0bfa035c61782a50186168417884ef084e370c0cb81ef02920f7c42b86fb106633ce230808c97b3120405f85fd00a60aa45ec8c311af606c406a80d11b86017c03380d7005605fc26d8087105a20c4436848d084e345c64c8c75864233146a94bd98902349430782a91946014c02184ef18ea10d421888a311521b2442d886b12fa034406b8bd901ca118c0bf84db01192f660bd816317b131d62408043021a014c334802b02fe))) (q (q (ReplayFast.packedGroup 6 0x1d742d040e192ca08ec202809b001218c44d78169195e138c070875b0b41038611d822910121fcc39e8997137a0e841d3898b12f2027618481a281370024318809b08aa016c250809c816f157c08d8894813b259428b89ae8137120c00489ff02d227fc5c781c9001218c422a805b136a015411f89ff0902128c24b8ba5170a10742b7809b02ca144204dc23b13fe257c33d86810cfe17cc04d81650345026e10280cd0b16201c039806f0eba0382004c4830012120429a8533016e27fc318809d136a016c22888eb16b6071c54380bd01360f840b181ac813714cc29a80b7013a26d400489ff0c62016c22888eb16b6071c54380bd018a03040e88a5f0902040416587f10212334c01b809b1895040656c895f174a06dc24a87a3170a0e741cc841f1632040459a409d801214d429980b713fe07140eb8a8716b602742518ba4813b0c7440382c902c61c82004c4810a6614d405b895f171e1cbc21984830012027409689b5195e128c24b89bb174a2e143268d30825b27fc0fa81c8813b1d243fa87ff100e0fd41fb845b17522e940db86d109460a9431d865f18322bf44da87c10139002624184810a6614d405b8b8f0c621cbc219812d0e921d0c35b88c10d9205ac02d80e508a200240ed8177005614320edcb5b04022fec1e681a315b20e944b7400993fe00240e4c12314bd002607280d711821b2430789ff02ee07a454381370e0a23ec6138431007a00040048de104d6021a0b5c9b509461a845d2412d816e14cc29a848309022e3c318872f086604b4228805b195e26ec0e4412d816e14cc29a8b5b09061204318872f0866111c0b5873f0e9a180c4dd8509035204b415480d701da370c625846103b61a4c2bc86d50969076e31d8ba50d161f5c30b8ba904821b8432e821282d7120c29a8533016e27fc318872f0866076c4dd875503520c5c0b541db816e14cc29a8b5b0906120430a895f0c7617fc69285f30e161c345d583a1163105ae58c8137150d02de29a8533077e12040ed80b700b6081c46e84830942127c28489b7132e0f7c35040b78c62114420281db09020efc29a85330866120c23f84a1093e124c05b8b8716ba28045c8841d02d61d243ec8bad0dc222da0b5c16b0f9e2ebc31d82210c2a24b2110ca010e5e26ec3aa88ad062e2c6a0b5c9b701ca15845008b870e5e1d0c2cd86b71186231c460840b09ae1b2431d8ca302d61dc455a808d0cba0d345d6416b861e20441f2878b044225bc0b540b78842124c25084830e5e1a8450b86550baa228c218803d0086068c05b4a1789061cbc50b88c10d3d285e24184930d42128439786558d9215e44dd869e8af317fc31d81a9055208046e181771896023432a87711afe018c2bc48c18c1e228c47a84310e0a010c1778c8083b712041df85330b2a127c3508b5d03b628021dfc31d0a6618c424083bf0e921fd43ff8807036e116c15d8483054e128424f89b717222eb402d86d104822bfc1058c188f83082c14243bf890618c418e88c10eaa165424085330e5e10cc4dd83e7195e06a4154805b03ea03946e184510c0605fc62589d314b2285c093849f026e28e45308a410dc20efc26d86550f8126ee3c7896f1313068c457496f8c1e010c178843118521c0a460c5330c621cfc460894d89021a7a496c70b0be504de1778197026e2bea475c2c711cb042421048dd894225944d7849f024e26dc4c48379070e265c4dd87d90d41230622884e500b612844d747c195761f0455c48b7824e2bfa450c6b7114122b617781a90d7604dc54448a18f261bfa413c82710e91fa613482528f7f05dc0bd88ea8f531854394471784162f3234ec84b10790dc61b8838305b11a66144806504ad19be5ee80cc856f183c15b465189c623022d2c4050b3f08a4115845285670acc11282ae8a7b0cac3df452787160cac2fb8d4e89fb017c0328c8a839709d40e544998bda179c18384fb1b7511ee21a84370b7208121ebc16902f604ac002810b05c20bf416d43c584ea2aaa10bc283042d0d562de820483bb082413a81dc869730fc45642f984d630ba14bc48b0075093e030828d0c6e09ac12b422384d221ba10cc2ef05bd077610481cb80d6190466a41b1821a138c62341ad98620aa46bc40eb805e04340b28bfe818706f465b8310817f180c65940a187720edc177869c80a7010c1788bd68077014c01d817f017d00ee050803b19b902fe050803b0d4618ec05f80c300e2208415282630d1609bc2f486170c2206b461880cf01d631bc08a8c0f05b506b602980a10186300c01d863b0d460a9434585e9093606dc3b3878b17be183c190802b1bd606b407783550446134a0d6c2f107ba066c6348cac8187028402981ad01860f741ef8d008187014c01d81ad09ba0284351863b0ee2030c031802b017e17f40d880d7099e1184047883310fe0d5c1ae8cc505c235720d8c063005617f412741ad814200ec35180530c761dc40618c3100c600ac6f580bf19460aa469281b1036e370c06a80d10f5216ac67d802100de035c0778c7b010e2f4c41881690b26138421b84e9116e149a061c02b021a010c2138cfd185d00ee05080bf00a6183401d817702fe05ec0338bdd08ea340426780a9014a1a4c13a80131b6a18dc067819703520a1c1ef87910cd61faa01dc60d014202fc02980c3186200ec0338bdd08ea) (ReplayFast.packedGroup 6 0x63428b816313ad145e15d84008a1b185461f87228a0b30fc3d444d78c020cfa25ac7ad0c2a2f2429886c2844308240328816835b0e9c34f4073844206b40398ca288ff045c5e9447d8c1e04340b1804309de10c45018a0511521bdc62d441f8bbe1784344440b82f200ac37143e5805610821e6c5f70d6e182c1f4407380e618721dfc77d013908a6134828309ba05ec11443bb86ca19821d3c5f709ca00bc66c43a38c8e165a039c0730b6e120c01d439987460e6c1294271850e0a24323806b04e10d3632f86670d2609a4139828b1b710c3e2ef85e30e450b4e2ff865e859304d40b189d913be1b2c4ee429380e230d2039c073035b12042db414b89ca2d620a1c433029901ce29785b70b76050c0398221035a052c1498115186205646ca8c250bd6189c54d80c68527183c219804309de10c4451887b01c1052e219814b02a30434083414b8866052c2028c3102b218ec35085ff184a2fd4063841f0cbd052e0858115020f183c02184ef08623194672405980b2114420f4073828614bc2d185b70b7616bc3fb87f90fde120c3cd87990f16052c21986b7029a224c618811502ba188c2af840700e6191422f802708c2016420f845101c218ac313889f020e17cc41b832105a611ac06f8bca829b183c02184ef05e23304384414b832e066c45741438a6a14bc2dd83dd029a1fe43f7822109ba050c0cb819b15f60bbc0a541438a6a16ec1ee814d0ff21fbc11084dd059214bc3cc879b0fee1e2c2db858d03ea0a4c19e81510c8e050a164cb31164e1b2c5974293912605cc2778b288443120c2db41f594f629d43658a7c829b16dc241814c83d317fc60c414d8b760f742db84dd029a202c40181f503d20884210817d04530b8c1ab422190fe20cc31d85ff0842197c0be80df19e507a655081e883eb18ec134845b0cc107a649c83f8829b14bc2dd83dd0a6a05340d6c615187e318a0a6c14d035a13740a581e916be2cbc277876311260cf41528c2483d307a437a8b5916661b3c1678af683d32d3c59486cf059e2bc20d6c6a7162a2c4437a8b0a829b0bbc0a686a682a318543fc87ef090613740a582ef029b0bc4468414b82962d545ab8b09164e1b341678aee8297052c5b88b3116261b3c1678af482971b443658af3165e0b3c58841438d160a1c08383dd076e222444688bf10d2050c0a580dd02f6078a0a5c6b7054a183c380870909de224c19e8b270d962cc2083c10702870bbc178811502a20572083c68b050e1adc1dd88891116123445f887301c2183c2418709054a13bc08a81070bfe30ac3f4856281c310cc28d40c98bbe032204ec2e901373314374400988661cbc3188009013603840a58165029a0274149823b00b2050c2c6857f0a5622cc45a8c77104a06b416481f508c207b418581e9090600ac6cd41ad989a1d7411081ac82870a4c11d8237013a00240a58165020218c40a1858f178a1d740ed85a10d66281a0a1c09d029a00240a58165013610cc0b587150e7a08a40a1430b89c200bc647841485930594164822189c20882164c05902ca19441104293801218c422a422989c612844b141c98852064a0a1c1650e5e14ac0ed89f91166281c2718c77100e1fc439e85230392050a110c963092e27ca0fac10d02ca201440481fd032e050401f81430e7a138c4b184a313f507a62bf810d02ca05dc2b5812b025216fc27182e10ffa180c39e87570a0907264368c77021a00fc0a2814105de065c0cf83d5064207241994143832e06a4178814283bf05dc0bf83f5040105360a5810d0012059431880e10e5e10cc2c887bd116622e445a88bd18ee20cc412886b1962053406b805b08ae07a40158179021224640ef82bd0c06065c6e180d51896017c230862083d318c402d8457084105360a580090e5e10cc3de88b318ee32c408681650c62026c07081e9199a019c0cb81410002108445a88251172086c219845709c21054075805908c223220a5c6310012026c070814d013a120c0f4823f029507a60b4859102f2037c4b389610afe17020edc4a312cd02760048631013907261e38cce829b0024318809b01c2053438c845500b6120c0d18aa701990536004823f03b6180c0e48009020218c4070814d05d20bac0f485d9090604540d18db102ae00ac0bf81f50a3201c41498059038107d6191806304d6096440c8875189620d469c41e983b6053400481c90dbe0ba408a863101c207a417781570906068a0f4c1150c060024080863101c21cbc21981e90bce1824382845511f608a402c8c271066186c0138c4b090610c402f84611b621dc4000817f011d07a642081e911f621cc31d82d117d212146d841e98c1e1c120a6c1db039218c4004809b01c207a45e28cc50c061bb43be87fd0ffe1dec3b9824b029a054c10082dd19360cf40c9854e83d30c5c662824a83b70024318875903a308ec22a41c98c62002407081a5038f0bf447041ad8c063134625416b861611f2096c2b9019d040611f840481c3015422a409b801218c404d809d80b6115204dc009047e0384004863108aa015411d8229080a026c24084830946125c080809d0eba20142718b90813b04b440487f3100a1cf45ae8a01036e2ebc0eb82a9074e0e84544809d163504b63ad8c4d0b0637540664101847604045c340e1801218c422a848109060382080c8050eb6)) (q (ReplayFast.packedGroup 6 0xe8c04f8421127236c402180e5195e331421985fd118a06ec61183df09ba0fec17087690eea041c43c8c6d0a321ea42d082cf127d041e072806706b20d6c13481770152028c0fe846b003206842bd409f874605d429a852f0866012c07285b10b72019c039840d0c2a30f461d8c3f11621ea43918305021a027c21084e5005e146c44f8941041220a4211876d0f120f7c0838b56881b012c0728075195d0e8e0ba85b907072a84210432d8c062faa138c22f047a08ec11a8c3f067e1ea20f3c5fd17d505d6025803a823f30fc39186070e8a0cfa08ec8a310f6146a083c1f907f60b04051409f80ce004c00c8031006e033c2288683110901d602580730f1e1adc03a814d012f10cc01d40758d6e01cc3c7804b0c1e30c408a8075153a36ac1778d6c80eb012c6e085f70d6e01cc39888fb11ea086c44c83a709ca1364369406d874e00da025c4830b7201cc04b83e100ea041c036804b04e20a0c13d827502f60ff414483230556289c35f8ac2812f01d4138810700da007419b8075090616b4039863b08ea1a8c1418097066a354c2f18cc50f12197a04bc483020e01b400e833700ea119c2d68507012e157a03ac06d0036120c2dc804100e61634015817900ea344424185b902f201cc2c6804100da006c0158075065a0f8c06c810700c2027c0f381e3032e007c17c826b023a047c17e8c9d15f60d84298876902df1db40648cd0813f00ac433883302de021a03ac0d900c2027c4308867107220cc6b18087050e0a241348d5680db120c2d685070b720104039858d00da018401580d902f205d40ce809f10c2219c41c88331ac6021c143828904d2191c131826100ea0cac03c81b502a505d624185b900da05e406c802b00c2041c039858d065a05d44338833010e09a413583a2865b0cb424185b902f2036408380730c761a8c1928dcd0e56178c1c18377070a197c25f897112e61f5c4b6432d8c7606bc10484830b7205e406c802b00c2041c02086a3065a20b440b810b198e0bf425a8dcd0d6e19242f186630cc21184236876909ca1cb2196c02b1b9e234a0d7c6471afd05d60bc83e303c6065c0e3409f87c206740f1406d890616b4283810704e2119c0368115066e0cb42af8069035e0cd4206809f02e9119e233864519d9103608a8069066a009c2f88d52865b045404bc4f50c4501b62418475090616e40ce807304e2141c036809f012e06d4141815387c2054a04bc271013e005424185b9033a01cc1f08107022a025c0ba832d02a705ec1fe8a12812f15740838483027e0454283807302e6025c29884fb02a61e3c0dc82df198a13943988ba2812f1034138809f012e041c24185b900e604540ae8305015e1e3c4d3842b14ca28140e789bc881b00c401a8107022a09c424185b900e614bc22484c302ba05640e08305015e0ae40db406d820e045424185070b7201b429784c502b206d40b68069014901b624185b9033a01cc1f08107027e04541388507099206d4206802700da16bc26c84e5150a29d41fe837e8b5f11fc31d86a314d20552264c11500d2009c2f585ef0be21324206c933126a103449844c980d204540b68173014a0b7c2648305015e323209fc43f027d148e66284fb0e7e148a2cdc43f017d15be21f8cb284e3120c2d685b9020e01cc31d842108ea1a8c33186650bbe178c2fe856f09fa09c22b7c4e50ed200bc1f1817b0f120b8c3d08763194e0c8c6a94271822a01046e683e1033a09c42b080a11112222c24688230a3602ec2198d748ac31e2c3c784fb19e114ae35b8a9c8a470c143d44505860a141219bc2fd066d06662fb86d282df09ac688410789060664083853502de15bc09f43a38546191c5e34107820e06660cc858d09de148c2b04107821a0664020852b033e0bc42cd802f020e0e8c62e8d6487470664178819f00e61e3c02088890b5e0f7c1d1820900ca097c42b8d648b5f0ee41da828705120c84465416f83320bc40cf80730f1e01042dc85ad031a330c0b78de6820f14ac08681990866120c08385b88b4717f42f9459b8cd2120c21f456f8332010433a802f09de043410480650add14ae08680410cea0824032852b0a76139c210802f0adf097c42b8cb10ac3120c2dc452b80ca08240868199008210cc210802f0d1e228c28cc60f09de10c2008c02f0021066625a84830b72063403983e10ac2146435c873f033216b430a858d02c605bc2b78c7718ba21844448cab02f6166c1dc878b0e4a0bdc295459b85d20094620456f996231e427382ef0f5105be1f0828704e20a241fe817b0c8e284c0b7818e8ac3146435c873f090616e40cc861500e6163406c85610e461ea43d682ef07c2058c6358c788a33120c2dc819900e6163428c878b0f5a0f842b780d903c9162e6b18c831a8d0796086802b02c605e40f2886510d6212c48d87ed18ae04a436887e48adf120c2dc85190f5a06343d281990b5a01cc26c857908ea15ba2bcc3e107fa337a2b7c7ad0d4609c4020863b0506198c2ff8283021a00bc27284fd0b2e082412f868f109a20ec62c8d67015113663b4876d0d4611d426c4561890616e42c684e70a4703640cc816302f2207c6584519890616e403985230a62185461f8bc90e4a0bdc31d85188a57275428b89d68a331a8c28c86888a4718ec241850d0e8e16e430a80730d2212d428cc19907c2) (ReplayFast.packedGroup 6 0x9c601e83eb040907be03286371ab1073e31786b2831f1ce4131417d80aa016c067413780860642025c785020d00f601e84810095045e33186650f1217f2055c10d002101d632083c480e712dc14b404b8096122c01e404b822e01cc01e80ab03ea05f4025873f059216b428385b9026e13cc03a87b702c601cc01e879107c2283c4f68a0d0fa20ff43c28a10826f04dc08b80ab03ea05f41be804b0e7e1ae416485ad0a0e16e401e80730b1a01d43db830f03760ba40b1802f02f607bc65540758ab6157403a41378b7202ac08b819b00e600f43c883e1009605f439f86b903ca141c2ab8559112a1edc09a81370d4e09c453f40ab809605f439f81f50b5a141c0c784fb09e21264055802108bd063e2dc83a303ea073c0f2804b0b5a0ec4134818f01510ec62dc83a302f607d40be837d005e058c086807307c6012c39f82c907620b84094884b10fa0d843b486e4876305f42fe804b1551063e1a5818e8747073c0fa817d059221720e7c04b02fa1cfc35c81cf0b710df621f8d72839f00ac0bc8163021a17f46018daf109a36fa0bec04b02fa073c17f43078bee15ba0f2c4c50075073e08b81f50b7200f4039819b07c21e440f281ce83eb12dc01d41e58b1a035c0f28bdc839f01cc283803d0b72045c0fa81350aba1edc0b6879107c205f4164804b007614bc29a8727061e073c18a84010582198a0e7c9ed1342073c52842c9898600ea0fac1f5007509de1bd836905b907d6039803d0f2216e41f08117033605f42838535098a034413881f5022629fa138c3150a2d05f608b804b0a0e16e401e807302fa066c01d852f0a6a1a9c3db855d0ec20b22128c7670f6d05f608b85b902c605f408b804b021a075c04b844e83af0b8417183d882fb045c2dc843f19f6005c3838649089904de00e873a822f012c13841138ec21eda055c4f1060e044c08b86a70f4e157a04fc2730cc9012e025803a80eb17f42af8a690c7a197a025c4c3096e10fc29a852f007a141c2dc804b00ea224c23f827680eb010c27782f3114622a442d80750c1604340b189f7028a27d450089230de6103c336881a80eb058c501404b807a01cc3c6860b0e621adc02584ef1b260bca025c5350a5e00f4039878d1862278408a87b307c205745b98bbd05ea145c3388ae0807b01cc025803d026e183c03a85b90b5a00ec2978535098a10fc25b84c303ae05f439886b70bee02ac2778c3113c204541f0809f02ba0bbc54e8d2311f623fc190888f09360ee410482510bb905f60eb8cc506fa21e446285fd0dca05d41f1817d03761da4170836086fb3314636875f05e630c44f0811507c2027c0ae82ef076a0c8426e86bc865b0a9403880ce84ef37ac53486e483af1e2c3c78ce080eb01d40eb85b10b4e012c09b82f3007a09dc03942f38086025c28c4277821a010c45188a91092216c0e2864709360a940388263126e33d419d8339064209a41ef817f0f1e014c0dc83570326049c52e41d7807a04dc025807509de010c01d84330a32228c454885b0c5a33d40e2c20900c60646015810d0d1d01d609b8075007a012c039811511c6064406f8179038a0f843c785c50a9615ac0dc8a5103ae25d20c8c04b0346064445741c589f2071209bc04b026e09c627d88d483fb13ec4c441d7858e10020e2c583115d06b602d8108826f012c09b81918a5e00ea0bac63b0ee104de09b803d009601cc25a81750eda0f7c26e81910b720b8c0bf835b10fa12340d6419187be1db40cd817d07fa07142b581910aba05b42bc41c58eda293c6718a4282eb04dc0258937007a018c10484b500e616340158daf16ee219c44b81ad0b7205e40b18caa82df00ac08682e302fe0ec4609413780e61cfc35c86150e4616043d681370d3e1ea4177816f0b7201d401e804b1bbe24e40ba805500b623141fd817f07be07140f685410325071649585a082eb1ae449c84510c5606ec17482cf07f60f7c26e893f1a6105be025804300ea00f403985c50076131421f802d02de04d40b9849b0412018c6d08857198505be0b1816e826f01cc2a685b10ad215ac09a819b02a6027204fcc31032e10f46f24075807a012c039809f0b7216b401d852f0a6a131425b827103ce1cc403a80ab940626e45c48083038a075c0e78ab715162d7c5318d3706f9027e11e823b009601cc04f8175086614bc29a8451065a09c464287311376280c0d482f3151604dc58e409f809600ec11a823b007a042406f823d009601cc297853508a209c41968731137201d62778c3104ed00f621081750a6a14bc0558bc100962f742d68433013e019c0fe807504e200f406782a902a209de08a82f502b900f601e8c310a3213bc0a888a90552216c4be80d083fb019c14d80d1019e004c052856502da063c13b407582ea02ac26184490896119c0258bdd0b5a141c29a852f013e01cc0fe8c3113c20454449862302ba157c18281c10d8a01d430282eb037507f6033816302de0e8c0fe83e107c627f415484e5019e007466343a388020aa41e141fd93ce279449084ef09ca16820b7c0d10552145c1f0819b13ad02ae0ba85350a5e10cc04f804b00e602ac2e285830b0222bc23e850c815715a42b58567154224e405583e302f6100c495816f149d02ae033863b050602ac650803108a1041e2fe8c22813f05d429a852f0096169c2d885b900e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c407a89c082e3098c3528081053601a413c804d07e603b406985950c76159c06f84a3058e08e411a8adb157a2ecc1228755166e18541b183670d122c045ea870b0e2632ea076c63b0ace1cc4298404d8c7601a413c86a50ace020414d826304f60b34076859507c201340698b631592091459580f516ca1f445b6837502f2292a07ac29b0d4a18ec2b540d3807a17242a285c680d3020414d86a504c60f7c1e1806904f609ac02682c30cba03d421180d309422d8a07ac03d091e06da069c4a3084501a6131832301020a6c35283fd05820b1c24980f500d209ac4bd82cf02e605c40ff406981a6127c03440d3864625fc4c8826b01a503d625080f481a7019c167817302e2034c06540f581020a6c1fe82c709260b04352826301ea09ac2518abc892707cc06843c384c60f7c040829b0d4a18ec1e182c11b590f0e14d86a5047208dc13d826b009a0b0c249899b132a12a425289990786264a249c239046e124c5a584ab094e2d8c1e18b42892708e411b84b3096212b45a48b3d0787115401e427b84f6039c16640b3989a00f2040c48301660f7c131828901020b1c07c82bd058609ac54a408184c602cc19183df0512019404082bb05720f0c23a826b00a20254129819f0f1604cc44383b6878718ec352826306460f7c332866301ba2a7c13580a90ae2045c3b0845a81bb19943b1833d0a9a045a040c26301660c8c1ef828900ca1a9431d8239046e08d411280dd059a2604134850f04a621b443c83c3158e02041ae87690eda05521e1c6a5159624ec11c82350cba196c5678d310faa1f445648acd0eb600f206ec26301660c8c14486a5058203741358a93059e05c40bf8a1881bb18ec23a8dac81671a9413c80b301ba120c23a80f90cca0b341c080a881bb124c059863b04f21a942b38263051208e411a82bd057612dc01e87370eba12fc1e180dd042e302c24784df174512fe2b3873708ea138c10b83e116a912de15e86a506a20aec15e863b04f21a942b384b70785124e31d8492896f037425f40b38c7609e4352856704c60a242bd80b301b60f0c249c78b0f1e185464943c385760af4352863b047208d425b859d08460afc34285a7137e247c3ef8493138e26ac3aa870b0785169e11c82350fba1f8448e89c10eaa1c2c24a85f30cae26a22cec2bd047208d401e87370eba15044e3848f092a26b225bc9a11336127c24a8999132a1196247803c8787195c2f941838f9a060c5b587cb16c9060e3e387c516c502ce31d86a504f2160c2b38263051202cc646845b0c2a198c3c782cb007a12dc3dc40b38c7609e435285670b0617dc016857b05760af4131828900ca082411c8235044a02cc1e187ab0b3a1d74385843d007a010426984d1086611842328471082e225c41c88171ac6042c10388950305167605982630af618ec13c86a50ace160c2fb802d057a169c39b859c8b4f02cc31d86a504f2160c2bd82bd0ace098c2d384e3113a10dc5be45a78bee00b42cec03d09a613442198461082e225c2ce850589f614122cec02d00ca08245bb458388da17fc33141ed85760af410240b38af60aec15e863b04f21a942b38239046a1d5435b87310b0602cc0f681b90b12160410241ed8ace1d9c3b086610cca0e342ff846105c200b4272872d0fae2e72059c583133a2ab45b5807f0166293453d81ed0b122d940dc87d50ec22dc22c1c0d907c226722bdc63b04f21a942b382630512120c14a819d0ad606dc34585df0c2a1984398876114e215e62c481b88ad708e411a87550a631854345429581fa0fcc166426384da190429882950ad630843528821052a09843b3826300421a2c30a81b90b1216140ac8235044a13bc18482f1033e29ca2b5c531052a1a940db45678bfa19e22accb7305762b82165c239046a1d5439882ca881f08e411a87370eba0b2e5de8bb915c21f8415d8b72857f0b2c15e82bb057e103c4d042cb95ba261416582c715be1f845684541847208d43ae8737139a0af457045358cca0dd405445318916208220fc03d042e313423a43ad8ece378a0c0c589036d03d61ef830d01ea0ff456482cd0512039a07ac30d064603d420f818100d22b6c59b851f075a0b3c0b98a8c883f03d41a8c47509a1060607a830d030201a634a830d06460d44167806902e605c406980cb0512128c4c143518946263a167c63b067a1d8c3b3841f0cc106061918abd163e2cdc1678b0106a20d3c5da8a670ec6060419e452f807e34ca28cc1710325145e2a281b88a1b0434484450789c635ca27ac03d0a7d126606f849889e31d24480409d8e920272264c0370ac913160318b76898700ac5bb44bf830a081a25ac07104c6051c1438cbe893305e4046447d821a010c17988a31152071442d8053180511ae01e853883bf02240d181de889b122c351443d8b0a06e43884423884626644cd87d5133d108e21187e10fb22722211c9bf0fae270a207c9c50fc2272a1a9c02d0bee106410d88ed10f622d444f88370d6e13a43998352881b18442fc859c880700b420c889f106e00f404780870d46118406b84d086a7100c36986d901ae0d441a9808688071ccc35b84df0a4a34642c684610d46134202ec0fb089601721f5c6150d4231fa1ecc62f0d150f1620285fb17b50f0e30a86430f4a34121d8c0430a310e8e3b686d30d6e2f22187c02f04bd) (q (ReplayFast.packedGroup 6 0x7b60598483044907461f080b30b2a01340c18401090630c4177811503a207b40ae82258a6600ea0f6c03d0f1e2da45b18b650fa21be43988b6d16b61dd427c81b883a3045427d815c830701340e880b30b2a0f8401e8b630d2a07b4112831b03062d945b487d102b62db43b081b90a09089601e831f0e8e1e3c5b481f58496056c6a641ed845e08f411d804d0381074618c83ff062a03c608a824b05ae17b42f180f08313189c1ec410180760a94038817c8167120c01d8101090202cc00481d109d21682059c4810c76120c01d81010b1e02cc0f6867d044a07d40c484e9174e16140dc8765048a168a0fac483007608fc4a641ed890600ec240810103ea120c01d848103da163c3c78bb9047215fc2df85470a0108e62748bb08167120431d8483007602cc64686150c221e3c39a8455177a016c25189cc8167120431d8225047211942c080b30b7e15a416984df173a12545c14239844a120431d858f09062ecc251849513822e2c12382390b0a13a45d342398b1e091411c42478076016c30a8c3f020222142f98457083909162718b9684731204241803b020217f42d081b90ec21d9461142258902120c01d810103eb1cdc39a85a0816716fc05985690dc907b611f869e83a318c40e8875c83b313ec07a41d58d6634c20c4c5810b7e152c0dc4171807a2b72092c32307be152c2a68569067a05543b68b30822712545a44103920a09d403a85fd0cca02a43b185710f11015e2ff810300ae016c21240fd85120c3207acc3f19e103c61b483ba81db0fec0c240d5987e0c1408a82de819b1d6c39a8b72816f0c9c182875d0e4902566c7803c810711cc0c480a880ff04dc429407987c20f7c0c240699742049c506404d809a120402682630d6201a401e807904f201fc2c087b7012a152c33285c303ea0acc14a407f80d20134039807904f201a401e86b104c601341458791047208d42be85410eba1cdc06b8ac1171a156404183e1042d01e603486b1009a1e4413183df064601e415e82bb05720acc0fa866500fe09ac0548095166602b63b18124812b1604089407f812a0eb454f407984c60c8c034804d05161e4404082c1058e0ff42d481f91b3209ac5498251153101a63588263009a0a2c3c880ad05760b041638069057e2b7454c8adf0faa2b8c03c832304d603b4562407985760fcc1c081d5145d01a605682c705820aec3588263009a0a2c03483f300fe01e405b8a9680ff09440e6858901a203640ce897680f302b403483f3009a1ecc16382c105761ac4131828b187e02dc4c180d508e211d403f8079145102de3d98c3f016e19942388475019a01e61bc8c9b00f103360bc8a2b0faa28b205bc7b3187e1e443bb838106f609dc3db82d9003a008408a8bd50b120bbc06580430b1501a605682c705820aec3588263009a0a2c1918069152609ac1a840ad809a1e4413180b7015a0f7c1918b6900d22caa056c0b70d62098c026828b0f2209e406a846108da11d401680f1056602b45b48bb707c21f5c5dd8785081e0b2c2fb84e502e207f2056c04d0d6202dc13c80d508da033405687b70ace1d842728b5117322e52066c04d04c60a2c35880b704f203c415982bd0b121614066820507c229dc6f2819b00360562078cac907c20a5206ac2790d62098c026828b0f2219940ec87770f6e162426880f1057a03f40ce8a6c816f1ac4131804d051603d405b832103da1ecc128858901aa134407882bd01fa06741f08a6a81ab09e43588263009a0a2c3c8863708c211b423a802d00c6096c43888770266123446f888701aa1f8412340d5987e0a2c06a8c0905d217dc272841a83db02dc19080f504f21ac4131804d05161e4431b82bf01ae0734031825b10e221dc24688df03b21184236802d03da105c101c43309a507b62e585f70cee1e143f087d516e9076615f80d70d6213420e6c4750a6902de07a82790d62098c026828b0f2208e411a81ed057e035c16682b3016e2dbc4a487db0faa2dcc5ba87870eee1e143aa8c3f039a080c0d581d913d9073606b8a7f039a0812101cdeb09a6134408d8475018e04e416e40b7809a098c15987910d6208e411a83e10fc21f643e48b39177e0e6c1cb87870eee1e145478b210eaa06ac0d0870d0e3237ac05b41ed81ea09e43588263009a08942c4820307c207b414a420384c6013435880f504f208942c487b3051603541018acb057a134461f82dd08da0914174420384c6013435880f504f208942c480d50f660a2c3ed87d504f630fc16f82dd0e260c141c38acd14f60af40cd820281ab0a2c00e8021019a0a54535819d01a90336010801d057a0acc066427b94fa2dc459883a90e262c4a112c7b3051602b43db85830ace1d943b0866508c211d4016827b044a0acc56587d5159d09ee3f087d909ca2e7a112c225048b13945a942258bee1f6c3ea8b710e260b7c272811502e31d3c20d40f58d62013413183df0646020415e82b9056603d454f826b08ea03a207ac3df0f2215541288b6f012a1f541358b7501db11d43b181250151020619183df05161e445688ac300d31554128404d84c608e411b8235044a18ec3528081053601340788bdf036e1a2c06885df030206e43b387610cc2197c2a882c103ea0f7c1918b2d16561f54598404d8d4a020414d806904f2013416383f301da034c2ca863b0ace) (ReplayFast.packedGroup 6 0x11d410b844d020502c614380fc80f3000405886a30c76185403c878b191901e6041800108ea01e4058875f122202f600086a30c761854041803108ea013434584cf09a200f405985fd0b4224142d282aa816700f42c684d90e6e1f92058c48b006101e61db832100ea30fc03c80a380420282018c00108ea2f7403380b10f22147c0418031099209a41418275012204cc0518887032e01e2041c00108ea0f841ef821680f30edc1918c3f0506028400b80a6806302c428f879100ce00045ee8475009a00ec21980830d2618bc0518197016601d413a830d053e0c8405480a700f200d401880bd076e09042e68889091a2ff428d81e6816702c428f879100ce00045ee8475009a18dc0598283042e029c1f08017006202f41908be4817b18343f540b38f220f7c30680948147019c0008bdd08ea01343378db501a201246758564812b18dc19187ea8107000423a80e917ba020c10b83df0145020e000847501d200f401d80b10f222f7402683e10106040c1ff80810b3e0ab2041c03d17ba11d414184e1010602a4332809507022d62058c00117ba11d430a89410c761a8c22e80e90b0200f421080b1083e0a0c04185c28163000423a80e9007a01341ef80a30b860ffc09240a3807a019c5ee8be102ca13844f281f303f236d4052409b86420c8c03a40018146031405e84830136030407280b10166000401e804d05ee0fec1038177021a0b8c210802f074e139444f882b0261028e06284830136030407280b3000200f40268185040e0fbc18180a3003200d40188481048217e469840a38182026c24180e5030a019c14180a2818b120c04d80c101ca0004059803d018a06141038c3f01960d8c1b28bd505b5032e16f82d906ee2f52062c0bd0906026c06080e5016602c401e804d07be1db406283fb040e061c06580e10f121d8c03a8323165612844c640e196262d9c4cf89eb095e04ec0048b44819702f404d80c109060394059803d009a03141fd820705c6061c3b683df000230fc0658af516da251c176823304220752062c0bd0eda0f7c241809b0182039400080b3007a1d1c0628207030e30fc0658b670942267a065c3df0f121d8c3b080750e4a0c8c30a87911665031605980010e8e031404d831903d602f43b684830136030407280b3007a0b8c0708ae514622ba44f189870196048c255856d162d038605e82e30eda0f7c241809b0182039403380b10002310461f82d9002e2f5419080a504d20d6443e848d074e302a062c0bd0906026c06080e50166000401e80c5040a07fc1ca83db07de0c640bb876d05c630fc16c832106b621f424683a70841032e3b68ae715ca2ba43e387890ec22baa05ec4830166026c0008481017a185439f803d0c7631c406581a10a721cfc35c84f3020e1a5c2038a6881970304241809b1b3503062408001018202c404d80b3090602f434f8463005a17f439f86b91a62012c203840902ea05fc213849b067229a408340c1890202c400084830d3e030424d8937064205d4272816e81830004240869f0bee345c44b802d0162082426240bd807a1eac0d58d68816302cc2418001013607f2000c09b0906000405e80010c1e03043c7809b016600f4241804d008613bc17882f3114622a4613887b10b623ec4228a1f0e1233142e7810d090205240cb821f018a071468b82a500e2101429f80b113b6103460740c5813602cc01e8483009a039410280ed03fd000630780c10f1e026c24182ef020a000402184ef05e60c2445188a9184e085410e887b10b623ec42287090b9e12040628d1700ce0394065810d1b05031631d884080030bbc06283010001013e505812717350006240809b090633bc059803b0a6636c427381a3018200f402680010d6a1adc46285fd07be0fec0ba81bb009e08141758d8c8003026c2418db119de018c01d84330c1e03043c780b3009a1c2447d821b184e20cc218800101c2120c04d81a3016600f402683fb02ea0804102817719f1038646280e1088e11142fd82410aa200e41738212818b120c04d89888183026c05984830c1e03041798c2711f621140f340c185ea02cc0f3860f0136120c42288fb184e0bcc05ec1151862347a04dc0bd018a120c04d803b15421a7a04dc0bd02120c5418e804d07fe0c642ca80b3007a03043988785013503063c780c103ea2ee2084c04d017a16541f080b3007a120c01d8113070502f6241804d016600f41f08595080200ec0898067017a18bc062817d0f1e2da43408109186204141788b0c82fb013405e848300760314059803d07c2165408980670c5e185434f845102fa1a040ec816313d1044e06f81ad1331042601d817d019e114447240c5817a120c02681cf007502f62ca80b3007a060c0628695016600f42ca8183009a02f420080c504760ffc241863b0076044c0848283154217fc60586628227058c0ed40c582c6281a060c163141102f60c1859507c202cc01e8483009a2d8c34a819b14ee250c5b1803b0226128c4cc805b0212026406080c5017a009c0c08574830702cc01e859507c201340c1840103a22c34182878f16d204545b18483186206cc5b287d10e622db43ba81b90b0a16240ac41b3816600f42ca83e1009a1004182878f16d2045434a863b1286120c61881ed02b206cc0dc87670eca2cac16e84dd05d21d5431486250be5))) (q (q (ReplayFast.packedGroup 6 0x384191833d1665011603d87b70f22011435c800101ba0f7c0708b7512921904168807302060b245b487d316e61cfc38a84eb16c1040e0df819f14fd01ce5ba8b6f0cbe1f540398b6881bb0e2c0108c8a808b011419340cb8c820a4a022c6b900f600040708045018318ec2d086a3080e102463d404587be1ae403d804d0f221edc4a48a5716660cf41688305017a18643098c0f008a041c38a861e80f71b0406080dd0aae154c2ad80cb00f629a42fe80e10a96295c07ec79107be00c40bf819314a2094452140e1809a0fec07687410dcd0376060807b064d030603d80010182038406e40ed809a3602070c03100c60a2c31b830501aa02f4190832f05c2096c135886d10f2304a06ec33b01a901ee03d848b01970004060407b8aa60004026803b00f6079407784c709760f840cd813501821e4406583ff08021ddc04f822705160ab418e8a6e819729fc53b8a790ec21f5453e407b8076155c2a5855300620004026807b087e110c28184eb019603740b2817f0326274a06ec60d0f2200c4000863d08da17fc3bb834c81971b0430a86430f4a30ec3488607062e0a9c1e240c58f220f7c5e88ccb0769030630a80ca80f700c4016803b0866152c00080c109ca146c44b8c6d0086031406e843109ce038430a879101da26cc4ad8b7700c601ec648819314b903b601e870f0a71038601d84330a36225c63680430002037421884e7006203142258449007a139431e802d0d82154c02680cb0f220384128876101da12e407e85f3069a1db44ac40fd8d26146c44b85990c02193c19f8be305b21ca433b82e10e5e176424e40ed89a203b42f986010cb60cfc16c872905be0c6c01082ed0e9e30d2076c95312aa1f544ac40e1823e257430085f281bb182430680cb8d461e9422e40c582ca1cdc2758cf68183156c2ab855314d217f406086c1154503062ab855309c2059428184eb13ed02ee16d836b05bd02de01b846f187e2f74033803b0aca0294221844104fa0dc2056c305017902a600b81c2812b00f429b408189ca138c09f40798d6e183c54e40758ec215e201accc505ca0bd41254031806209a401a4031817602dc03a807900ce00045ee808100621e3c04a851f012204cc44380ac812b02dc03a807900ce00045ee808100621e3c23a86a3007603a4219858d007a1cd404a80a502ee02a40568287019e30c4059c4ef12dd02b61d983b705e237945f040a98d4618ec23a88870ebe2124488835d01661da40aa4095807610cc0338013006e36d406784e909c2065c1438525076e223c45e4035817602dc000807917ba020401884750aca020c00b8035012a18ec35180dd0cc60b7c16e83130bf90256000807917ba11d42b280170062020405d8083015202dc03a878f009a1ecc28f80950d26199405682df04862b1204ac0bb0a3e00c43058013016e01e4033800101021e3c04a81970cdd02ee05b807900022f7404080310f1e11d44a08275061a0a7c08184c90aca1a4c356801901761cc435b876d05c617dc16a40bb998a186c16840b780f23244000807917ba11d41418565002e02a403a808100621e3c0268083016e07341b3836d0d460b6c3d9851f04862b4205bc78f00020b741c383790cca2ccc3d986a280eb000403c8bdd010200c423a832100ea0c8c14184c90aca020c05480170cd60b7439886b70bee139417083870db2199447383cd0d4501e604080310f1e000423a80b100f20c8403a83230506020c05080b7007e0bc46338d46816f06743c7804d022a0b7c17a83010556100456880af14d5028623a80f7042d020e3c780010bda178c66286630cce1cc434986a30ed20e4c48b87e280f3122c00086a301060004351863b006201e4178811505de11d405086650cc6178c16f824b01ba0dba050c06500021a8c31d803100f20bc417780b1010211d4134828304a621b443c80a10cbe1da41ac82e104960b8c66240a18bc617f412582e1182501e62458001010200c43c780b10766222c226887308ea020c03c85d90979020e31d8031000211d403a82750b2e0cec48281170a2e116a040c00107c203dc041407980ca0004351863b1112222c45f8873097a094c2e98269153a17f433140318062000403c80f7033a11d4040807504ea19042cb833b0672122c35181170a8a06d432080010d46199408b857102a5020604080310082000403c80f7033a0f8406b80b108ea01341048065017620f441d88230266222c06082af0556185431d86a30d3e08ac11380a1005e043440e40a1987e035408a83210142094c3c5856104d2037405b40c1833a29ac0c680d5064205cc1e381b50d460602040c031000201e407b819d0162013420083ff06320c541138081055602f40c6816313a90206141847500ea0c341b48c970d46199203cc0310162000423a804d00f206740cf821701020fec18c8315017b30fc1254081817a000423a8031016201e40ce821701820c8c041808112762b0c31d86a30b42037426c8d310cb22b3a05ec00108ea00c40588079033a085c0cf80c10106013415782ab0c2a1a8c1158227042a0fec05e83af161e24f43e285a1162230fc3ae8560817b00c40588079033a03040008475042e0c8c03280c504d2094c4368911009a0abc05e40c5809a000423a8031016201e40ce8217033e030415786a30c76037406a40c18002) (ReplayFast.packedGroup 6 0xb7c16b808305c237a423640798f661cc43c7804d06020bd406487550516090c570407580a2013c3d9860b016a006439886b70f1e013403a807905de0c0438088fb119a0324145824307262b8c57087d5018d0326026864119220ac429e407980ea02d408a80790c820cac13982df0bc6198203cc07500a2013c30580b500321adc08a8031005600040318637051601e42f685e30cbe037423085f709ca0f346b84079841202ec16f8665064211b412d85f7085d01d6028804f0f6602d400c87310d6e1e3c08a803100560004026876900ea01e42c185ed0c8209dc14580c904860b6c1b782de81931cc45688adf15c21f84063c75302e101e6305878f006209a41398373070a018c31b828b05ae095c177882f10e101d630586b70bee139436988e711da1fec1e6821b0e021904195827308360bbc23082df0bc6198a027c0b50032014439886b7022a00c401580010c761a8c02782e100ea1da41c2836f0b0617dc272872d0db2118447386630ff6178c10c807880eb013c17080010d4618ec05a801900a21cc435b8115006200ac03485f709ca1b6447388ed0ff6086c03c841b05de1184332865f0bc602ea027c0010d4618ec05a805100320454018802b009e01a42fb84e500ea118420d889710da1fec03c82ef04960b5c2f485e306420cac330806304d2094c143868a80eb000402780690d4618ec05a80510032045401886650cbe027c13485e300c6092c16e82ef064201e447d821b10e6146c1298433051200ea034c6a30c7611b4169404f80021a8c31d80b50032014439886b70ed2013c1bf80f10b060bbc2fb84e51a4201e2027c0b50eee000435180510f1e0064018804f02ee05e403481b900ea160410040698e6201a40638af7024227b2063c03d018e048458287e11605031e01e8a0d0fc2282a027c0b500021a8c31d80510f1e0064063804f019229441c4814b0b05032605a87770ed2000400c80510e621adc0dc8585019203342ff846d01c103362fb84e502e610ac5a7404f816a1ddc3b4801900a21cc435b878f022a000402781b900ea1614064815917de17dc0b98433179d032600c80510e62138c3a984e91725013e398804f00d3138c3a98ba2809f1a8c01e804f0fc201a2063c0010d46006402887310f1e031c0648b07160a1d4c3f0803d1605032605a877700021a8c028801903721604064810315f103262728af8818f02d43bb876900021a8c31d801900a21cc435b878f15ee2bcc519843d07122bc42c1842b0bee05ca05ac01900a21cc401883df0eda0b8c0bf80c7019202d457a40c98f1e045402683fb05ea0c7416b8b0702b62fc205ac3df0f1e02d457b40c7806205fc00c876d07be0144398878f01da02e45b88b73016b1d8405a40b986360bb41198754816b0f7c3c787890a8a15c40dc8a5080a3006408a8031005601ec61f80d5060a0c841258cbb00a21a7c27280b507be1db40bf87a0816b006403d80d5187e0c1412581151976014434f84e50bee0004351863b064200c4015836d06d60dbc1b1832b0cca198403184610bca106c44b821b10da20e447680b50512010425e8d630bb2116408f40b5986200ec5ef8139018e055a028c321006200043c8860d00a20dac1b7832b00c618dc145825b10e221dc24688df0cee122c349803b0cca10cc28d846c80a31e44190803107be1db40bf80ed06b621e44368be9067201440c985450ae21edc5ba40518eda0f7c3c88a51149e1edc2a28788803304540188001009a331401a805107160f7c0bf83fb003201ec06a8a57060a0ce40498791008a064c07e8a5109fe16240b0848b186101162fe85450f060112049c17f0bfa34c4060892b0a8a064a00cc04d006a0454028838b07f600c40bf83df0c823314015800101920b7416f82eb05de03343d9849b0082024c16888411256062c00c80af08921d2c31940af8c1e13a42708437188610c200cc019003e000402681c100ba1cd43ad84370211024e0648051019a1ecc24d8115198a0b7417582df009a00d41c583fb006205fc1ef86410002099c3428611182209840e08093144e02e405a8a1312da02bc07d40cd822a331406482dd05d60b7c3c7804d006a01441c583fb006205fc1ef800112922944168818b030a07040c186a3019a03ec01e844b09a50616356862516de2dcc39a87db007a2da20c1c3010c3503263c7804d006a0454028838b07f600c40bf83df0c8217f4662800106720cec0c1894914a20b440c581930a8a151c2a484710f0631ec5a6866701922d6435186ad04ba1bc43ad8ad1168e14cc14784c70a21060e028833b0672013401a811507160fec018817f07be33143d981b90a8a16142c481931256284c1688685144e02e44574051918a00d46628115006201341ef817f07f609ac028828505d6092c16e83050aaa1e3c5f88a511936064c2a5833c8303010c27782f100c2242442b885b04be23fc46d417d8c1a2a020b9c4e51912146a0b7c78f0e620bc4277870282a70bc4307890910b214aa09ac179000904962738144824709a42b3411f807a080410381971a69045e351869a8227036407f899c821310141ef804d12a2251438f83fa820b343436c41038bfe11b427180e1887e099206ec00108da00c416986a30f220d3203dc55d00f501ce0388be0808b1e4403d87b7008a369435c807b07be)) (q (ReplayFast.packedGroup 6 0x1642238445038203340ae4059808e00240668094808f1adc0048937041200f406289e10002006408a802f074e10d42fb8897113e0adc41b863517ea1a8407685e50bf2038c332846101c2011c02c809916f62de425989a281c300bc01e80e100c637c40ef40e384d20a0c23180e281db1a845fa85630cbe09a4141846101c70384031808a81bb016402340cb97ea1a844064009803210e406e8dc11922018c02589e100022fd401580c50032002406583f5034603b407880e3093e0e4a071c28b0c6e1e4c30588d911ae22fc425813301c6095c1908269071a0e4417082e902ee31cc289800481e3149427388ae81db0a2c31b8063116622e42cc886d10660e4c0718257094612541908269011205dc1c840cb80c600ac29688b3117216644198393092a1882004c0dd1b823244031804b13c200045fa802b018a00640658461001214b46838620801327840008bf501ba07a413486a109d2370464880630096031400c83f5034600ec0008009150620545aa858d0732209c29240dd818a006461881150876037435b87330a36225c43d87fb116a14b40d1860f10bd038e31b828b04b503764f080010efa369a062c9e10002037427080c481bb278400080dd0139038601e80d701be0fd40e940dd89ca03346188115012a111c222815d09ca17fc4f0800100320c0417a85510902158a066c01913c2033418082f5007600045fa8447088a12042a881e8819b2784000801917ea139c01e803b0012111c2228481043e1a840f4881507e21542065c63b0d420b4a00cc1150032238a063c17702f20fd4077889a818b138c6ad401980320004059803b08662fd43578c910096032c2748001016a018c3578bf5018a18dc14580c681970454220844308da1994169827904fe17b40e080ba818f1384185852908c222cc332886d17010316062806880971cbc3998cc5009503162708529061622e4230821b0a36045a059c1690165006601d843313c2112c224843f000200bc04e851b112e227c41b80b317ea1abc64880b5079a018c0bc863b018a0b8400c8c191ba6197a00cc63b0bbe178c30086a90031031628d88970bee1adc10482b700c60f3444f882b0ebe31b4272802f0c1e000401e849d02621cbc0058815101a10c420183db0f161be41268249076502d65fa8283065102ce1fa80ef03460d5204ec77d0139013e030804e814700f426a409388ea198a027c26b009d01f631f8d3c80f718543238c330002325203ac4e709d218543cd80f4809f0a241918252808b0bbc3844031990e106a00cc1c10495000600c810d000201d401d843300f6010c30680310bfe11b421f816509d635dc454885b0c5a050462580ef1bad00c603d860d0f2201d401d84330062013c0bf83df0032043401580830146032466285fd018e0114026809300fa1cbc059873e8127000403a803100560064027817f014600ec219807b0c1a020c08680c9198a01140268c5701de04ac06380431146221c218813b018901f60bf802b10f6212420c84150126174403e8136809b0b842fe8127037611f439f4045806200ac00c810d009e05fc05180c90bfa01d401d843300f61834041803d0f220f7c000804d0252058c5f580ef07f6081c102816d0356064c2a58547008a1edc28580b481930b8c2728130818f0134027832300ea0c84065826f000200ec224844b0c8201c4608829f03ce090205ac4ef16c1028e03a803b00020064018804f02fe10cc03d860d0106112c22480430f220f7c0268847109a212c636875f043636bc43e83b10862146c3208071187e1cfc2fe80a30642032c608826f053e0cfc60782d88147024c1348cff17c604f41db409386ae0d7417087690dcd020e075884f1aed01ee03d878f00021a8c03a803b08660064018802b08fa0bcc0a8814d02ca228c07785cf007a10fc43d84d108c2105a03dc075009e1374018817500320434015800117be0a94104806301c634b203ac04f009a01d4662848b00f6020c1fd80ed004a33a203dc0750bfa00640cf8031009e05fc1ef8001010601ec6988093125e05b4495408380320434018802b0f1e183c0c040758032067c01f803100c2013c0bf83df021a00ac000876d05c6014420285ff020604c4423884b0ff61d7c43e816f06c20d6c61f8d3104d209ac1908791051e19040518c3480a317dc2728131108e20ac40b88f10bb61b6a027c019021a00c4000804d009e0bbc028864119163244139853d0036017c0108015004600fc0cf8287042a0ac41c586a30b0617dc03a883d1296054c60d8c3f1a62017420684d680eb04342468c5d0a3610ac0a4404f809e0146462803100c6082400c802b0002014409b8b771146225c03a8079807601de219851b0d3e10fc3068d7680eb006410480310056018c5bb8897026e20ec6d7885700a200041448891091614bc01e86a30d3e035c101851a80a30064018816f1b5e23ea027c019021a0cac6458c9100420e2c16f8153187d0066000804d022a0064028878f0e6202d402787b300ea1ab403c80830c820cac64582730662032416f82d700ee089c2f186c50d8e1d545918b3b072e0ea45b98a9106f610040d38d5508e2157a041c01900a202d4027800100ea1ab403c86930c161cc435b878f022a00c4031863705160e4c43788d911ae09a445f81330e02228412d8321072e) (ReplayFast.packedGroup 6 0x18ec35180bb05da028c134826b0166178c42140bb8c02082c059c6610cc61da4230872c81470024049817f00c200bc171804f06320c6c0518087155e035c0d2847b04e21ccc24e40a38bee1394017804f001220c406388550e620e8a049c0090166122c35180930c020bb418c80a281670024140871705da028e18d804f08ea0024171848b0d46028c24e87310e661e8c01e8812814710cc21b809f807a132a040c11d013101d621984370145013e241804f016602042458001001202ec35b863b00d2040c03a843f17e61ccc04f88a28177013c058c48b0d3d01ee047808708c2035c26a4075805605fc171846d0002001c03a85f50cc609a405884ca80eb01842368001000e01a42c1876904d21b6c05888ed09aa20cc67c404f801202cc171808102fe00ac030848b000217dc27280bb018e013c230808f083609ac44f882b0192003c088810f0bee106c44b8489090e01ec35b872d056e1dac3b786390a85013e040802b016600240bf80c5113e20ac064800b112e31b42458001009e01d421b809919cd013e040802b016600240bf80c5112e21b4027821b11da17dc27280bb0916000417186a100c20334219807b0d6e100c36d82690a410336004808102fe02cc272802b000217dc05d8cb8818b0004040802b001205fc05984e50bee02ec28d84330189031e27285f71062123428d841b08661184062cd5f197102ee03080db08c6346c04440b3890602cc6628009010205fc015806109160004003863b0ef217f40aa86eb0f621184134808f1062123420a84370e92041a059c48b00021de42418068816300042c685bd07ba067406c8aaf03ee078a04fc89917ed020624180808133183c0208430810302642458001001211d437d82e30d6e020404f85ff016201663998058816300242458099000211d437d82e30102027c2ff802f0c0217e42f18007022a00f426880f701e603e40bd83dd03820b7c16d832105da1e843a883191b15027e00084750df61adc058863b000e197c04989050ed209a4624832304a621c442a86d70db61ccc18340998916012a049c63b0125015e13a84790a9d002602b80091b66000406a8305017a0d8c1b78099007a1d0c40a84810d5d0266004832709c6015c6d9800101aa0c1405e836f06da30fc08a80bb0902122c0598329018e274204ac46d0419015e0048db30097000466b404781b2102a018c1050e0100660b481348013002408a80470096006401784e100ae1ad466284e900620bf43248059886e1272018ccc50bc617b4025800117ea00c4141805908c2118c6524059809617b42f18cc5006209cc1448269000217dc27e841b018a225c47688fb10da0f3434c82530d42174c1908058806300045fa85f70ac6199c30588a108c200c202bc04700321384017804b001204546e6800100ae02542308099013e1a8406685630ace17d435b841b112e086c43687fb11da1b641708cbb05ba0bbc190832b18a21c12066cdcd000204540048047003200bc2708057012a118404c809f009609e413980bb05120bbc18082ab018a23ec6898702818b086c4398c1f0835027e025860b0f26149c04f80c504d202ec0f782ef10e222fc38140c58c1600045fa86610ace17d435b88f71141027e00086930d5e0e4c21d88d9013b123420a409989d2011a04ac0571b9a011c00c84e1005e002408a809909d2025204cc0571b9a00045fa8047003213840258009022a1a8437d865f0cca027c2fc827901760a2418082f505561d6456a409580022fd427e860b0f260a3c29380950d261abc1c9886f08762364134848d0cce17d420c40958c6e19940aa82691a95015e6e6804700321384004863b0c7a190414682b309d2015c3dd858515a5015e02380090c82373431d82b30f260a3400c84e115ad0066004805717ea0064042c48b00d1016666286b50bda17a40258c7318721e2c177868905ae0a1c1708c1f0db1015e023804b001213f408a800105fa0c9466386491b9a0b5c27187530bda016404a8057070e0e145598b830842021452d40958b1e138c0008c0b01b62e5c4d880d308ca07c40fd83d480af138c2ff82d30cce0b14141805701b626c202cc5ff08da01640348d550c16025202cc46d0d6e17fc3b486d704ca239c6368bf2808f002427e81150c1e011c2ff801908da10fc21280151916016400082fd064a373416b85ed012a0e142268582812b11b42ff806905a6199c146878d0d26088a02cc047003210fc2368cb8808f00bc08a80470d6e183c01e800909fa010402c8bf509061abc05a80950bbe178c2fc86011b9a02642458bc31176358c1fa8815023e1cbc0bb809d0a36127444b8cbb0ff60bbc380409d886610ac265868d0dfe118406b8d8511f5026608a80470bee1394017803d107a20ec24686c90836118433284d104d209e405d80d7010e07040bc80fa812b01645fa8115008e17dc272802f001213f435780b5091618ec2b1865f04d2118420d889f106e022c04780d701b205dc6034059822a011c2fb84e5005e1adc307800900021cc417e83250c92373416b8d9f0db217b42f188e711da086c20d846100b20e14226866280b3355432f83e90d45011e3c28cc70bfa000402340198906002600484810031011e66282e90e921b9a004c00913c2000404e800913c200046188115008e2fd40f4827904fe)))) (q (q (ReplayFast.packedGroup 6 0x10cc20a86af0ef211840aa4093801e025c01a889f105604ac0b48be080e703242168d5e808b00240078097006a09a413580710f2a190400086af0dd6160c17184e31abe227c415801917c1009e01a811511c6009c170800905c6331400088aa804f0114000800902fe003c04b8035186200ec01386af01260274039402780de002418280bd001e02c401382ec80df0c1405e800902fe003c01a8c31022a0c640ab81a302d20f740c589ce804f101400086af060a02f406a80351862002408a820f04163424013858300de18f419e40b18e3e0bb4118823308a501ce0008cd70c1a00d401d8305017a003c004877905d619940aa85e70c820ad4048828509ce227403940458c1e0112039c035007610cc004817f001e025c4388875114a212c04a88350862023c043800b08c2035c094865102d2068c6da4045801200d4618800f0002024c3578045007610cc0bf809709d2027404a883110ca21c4043809101ae01c40398de509a205a41ee858d03c10256452884b0862002c098409389c6138466285fd0ef210142368dc7012a1bb432882d105d600541428d8d0259011601a803b08660004004817f001e025c26e80450ef21bec03484e1013901160bf873309c61adc1a9846d000e18ec03485ff17ee342c474400f812e00d4004800f012602c40ba817f008a00ec21f843309ca17dc28d889f105603240068402808b0024058817f006a003c0ba80970172011404780b3892e021a022c093006a002404b82e3009e003c26e80b102ea05fc05c80b303fa1adc3078cef105a20cc43687fb10fe094c02283a506ad02e6618805f00c633bc08082a5065a191c0c740b387ba037c44040b1806a36c404980351b821394004800f012e013c26e800105c600f408a817b07ba1e843b486a101320e9c44f8883045200ec60c86650bca17e406e409997ba1eba04bc035005600bc6e0400f8132024c00788a310f600d404b851a808b00d46188115034632140228156814700246a988430642229a007c00f01321394049400f807a00d46188115009e003c0d1815703460004240807301de081406883f704850216273807480631adc018400f8012013c1ee817b010a183401a8c31022a00ec2198093013200bc2fb851b112e227c3af882b0262002c007807509ce057430f815905de1e4c35b819702be19cc1dc4099806a27c401d4093809e00043bc804f00021d246628106810b013c000800905c20b8c3a4805880eb025c21840598bfa350a027c9e1006b122c0428059009e0bf408a8cc505b6210c6a9833506420cdc0048035090618ec17080650bfa1a8c03a809308ea1bec32f86e11792108439a843712ae2df44d88c0500b6184422940758d4618ec2fe80d7014611d437d84d10cbe16343708bc9084213a439a80750a4a317c04c40a381ae1a8c31d80650bfa00ac0bf826b01b2027437d84d10cbe16d42d486e10326030439a8a5a813b1184236808f086e027441840358c76021402c804f05fa045466282db05d60b8442180651aa60cd419085fd006a0cdc004803d08fe120c35180a30126035c06c84d1034a11c40c981fe812709ac0bf802b11a63274416883111d221b42468461167e11b2042c04f00b23314042848b022a0cdc01a8d53066a0bf416d82eb007a11fc0498483014718ec23384750d4631ec26885ab01e60a62049c085007a013c02c8cc510860194004802b02fe09ac0498087011e035c06d8461089a1342049c04f00b23314421800904d605fc04282fd022a0b6c1708d53064217f4416883310da1fec43f824f032a240c1ab85230ba617643b48c230e5e1d241f187c30d76139c37f408589c210840428507090611b2042c04f00b23314421800904d605fc015806505fa0454049882d10f2021c48180db0ed20212049cc6d10da093c051869e80b3016404984208147120c5f940938126122c31d8059016217fc00482e3022a013c19b82fd02fe09ac051872b04960cd436380b3017228c405d80c509c628da062c0c5018e157c2d584f9147e1bf451c40c78c7617fc2348425002a117a062c447087e036c60b896a817717fc2a28477146a02ec01e857314760994329843f095228f205dc4e90a0228e205cc2fd001204540c581c9034a004c0ab40b382fe17fc50d819308ee15c433340a381260024135817f0916016405885ff022a013c19b80b305da08b4118820f0416028c05d842903920cd46a985e9199e02e43b687890e622afa05dc1a500120bb4105823305fa287405d8a2301721d641f6803d040102ee39886f70f462892059c093001209ac0bf8059016217fc0278235047608bc18c831b050a028c0d281c7002602cc19a81c914460804399803c8167122c31d8059009e0bf41e883d50d02120c2c140a382fe03640c580ff12d1024e245863b00b202c402782fd00120ccc33a82a30e560984137826d0e2e0bb41e983d104760c6c3d181a50e620f8c0894059809e016435b8483091634a202cc5f709ca0024171804f05fa028c24180930e56092c19085ed0bc6122c3518059007a02cc36d86d90ed21db43978906816700f401788ed11e2086c441841b08c21344474817f02f603da051c5f709ca0024171804f01aa0c840518437182a13ec0bd88cf0eda0f8c36d8d0b06b5028e24e872f1a55024e245809309ca00bc00482e3009e) (q (ReplayFast.packedGroup 6 0x2445ef84630ddd01060308041021a05fc01580751baa02141048d10810b0184020810d02fe00b442380eb0e7e2f22039c48b00e501d63b6805080e7023404880730c1a04dc02188a3001e01d401e84e713e214da039c08d021a05fc0158073108e03ac064803d0e7e010c30681370a72228c0424073811a130a034c02b09c200b4423812e805b00b440b400380060022009c529098204ba001c00300021eb40398069002610fc14b4013800600043d680930026010c00781c511450256236837c8127000c00087ad0916300a034c00300021eb402a80688123018c601408d8412300a034c00300021eb42458069000600043d680090086003c4518c03038a004a034c069001101e601a844e80d3004c00180010f5a122c0348063000600046014069800600043d6848b1806082400180010f5a122c03c8013008600b4086830f16ee058c0bc884d112e315c034812880f300f4039800300021eb424580ef035203441e0850880d3146c026c6b90099013e02180088027000c00087ad090211d40278009000600043d6801300ab10cc14b404982f6315a009c00300021eb40098296803f059466d4013800600043d6807308422f743068067002601a42b2801f00aa012403b803d089203a4287864b0c9e1d1c235871d0e3617ca03bcbdd00ce000400980a502ee020a039c003000212043d6406980ce033c1e78ccc80af005c6d14013802636d41e780ce809f000c000848b0f5900a60168d5e80071e7c005879b09021abc004810d0086013c3cd860d0f3e01cc03c8003005605fc01484e50bee030c064803d108e21346368c77043601d420d851b00ee139c230806909aa053c66180ee80531e7c3cd804f001201cc3578079000605fc01582e3021a17fc081846d0262211c4268c6d043601dc132400385c6147c5ee809b00fa00a40178cfb00ae10fc0018c1d001d01f623a860d010e17fc2b7807d001d01e63578009009e1e6c306807917ba108423a80878bee030c01e84d080f3013c00480730f2e1e7401d8043086601e203ec8a3104a06c203cc17f0056008417186af021a01f408d85b308e21dfc26880d701de0be40b18641089e0b4a039c10d0086324405a820900c600ac0e288291146227c03c4071801e319444840698e1e1c74034406f8bee106a034c437086614ea027c48b0f35012e08685f7086e21440b28c1b05de113c0cf81d6808b00f43a1880c80730004694403585fe075a019c10b1b4500c640782f30011002e005885700021de42fe802700120bc4480890d0e91009e3bc85fd11e5006627788f8801700043bc85fd09e2309c0058009001f18342758043091601d2005cc2700021de4005804b07620022005c437087201a2004c035001e002c6e08009113a00ea006c6150f361c92004c035001e002c6e0804f09c2002401d8db10e3e05a41ee83f913c9002e004801904d6018c018800b001a009c0bf800f012e013c0198915012221d441a80b280670c8c000826b00c61a7c37d84e908c2183c047882d106621b43fd887f04a609641ab839d0bb20e943844019801a002c2028035022a34240198019104200e4240802680733314168840d0c2e303a018c00d198a045417082db05fa0004005860310c500660058035080a045468480390066003466282db05fa0004301877910420a84168400b801a3314013800902fe003c04b80351862045427084630876105444b889f0ebe20dc00582e1015a0b6c17782fd0032023c046849900be035c4a7401984d209ac0ba834900e21904489400b801e1384013843b012e118c20a889f10560034004817f006a30c408a87e70262006400581a302ae0bbc0578304801b009c004817f001e025c01a8c31022a0b8c27180310826118c44b889f0ff620dc41580c9003200340d1808f02ae22bc0ba82ef060a139c3058c388063003c271800905c600d408a8405006209a413581750f2a34242ff8641000200e402287330d6e01bc3c9860b18e623ec47a88cd11321b645fb85cd0cc21a4c25a4031801e002417184e3006a01cc00c81a3186204540bf815705de0c1445784e7010e0bd42028097004e1f9c098800d0126342401c82ed00661ccc0008641104200c40e086ab0129021e35b873310f221f43fd885518c230e2018c0710642137460887930c162284143803111f617344668833197e023c2568086812b17fc0bf88e908ee28dc28c8aec81271adc39984e305c60c8c6a88095197a024a04ac87910fa21b442a8c990db1024e6a8863b0bfe10e419184e305c605fc4748461011e183c04a883080e7101400784e3004e00240bf8097006a211c426882b10da20cc45e85ff00e6018c047808701be129c25581a301e21ccc61f8d310122028a039c00902fe003c271882b11e2212c43e88470ff610141718035022a34246018039008a1ccc35b86d90b9601bc4508c3918e613741d0835680df13a4007404580120c1405e806f05d9009e004817f001e0114013800d00c601cc04984e300120b8c04b80350262300c3208001109621f441588f100120b8c00786af0bfe11b4474865f0642035439986b717ed024e0398405008a009c0318cc50c06210c00080930be61de46e34093808a009c031864080e7011401380630c8200240bf8045004e003402f800f09c2024c01a809700e6018c0a380010076) (ReplayFast.packedGroup 6 0x52463283b0804700240cf803f1ac900860048019021a008402e88571211008600a820900120064086807f121100662418009000a00642458023004213bc3078009027e11d402e86a3010e215c65880f680470024002843309de020421f4021801200ac2458019007e001401e810d002a088444b80470d46132c230806f08d9006600480050032166c017803f007a043400a847503ba019434788a310a613bc1d88cb1086603dc266401980120184015803f000a00f408680150412025401681c5105a228c1d8843309161a8c31d84d30996035c2308089011605fc0914005803200c400480050e66008c2768801004222ca018c433086e19a2002c0090046059408680050092014a002c009000a008c662832505d20b641778030809331941794005800a108400cc0090046059423e400580120014662802309da13840178437003200dc0728009086e00bc27084ed0c1e05ac0de823f134a228c636887b11661054255801e806f243c26080c0803300240bf8019085a03aa002c009004613b40b2804908da11f417980bf006e019c4518c6d086602ec051882511660164002404980920024011843702ca1a8c15481b7193e183c23e847500ed01260048023086e023400a860b009e016c02f806308ea2f7404180bb02f606a46da402389060124005802280930024024843309da1ccc40088b3117231b410d851b17e5008e004801500ca008c0ee8049086600fc210805b801213b40b2810d09c200bc187884d117204bc02cc52905c21cbc39a805880470024024803f09da0594030802317e605ac451892303210126004804900b60bc40b2810d0aee215c02ec009007e043400a866904120194187405b8012012401f84ed02ca043400a84750cd2077403280af005e0c3c426885701d604bc658814502ee0b8405080f705de0b8c0548cc505b50146636800e80932854011c009007e0594086802305e215dc42981c50029008e00a800909c20184015803f09da05940868209038a08840348853108e239c1708cb1028a03ac177817702fe0c941f382d9071e1ad466287690e66066200dc03b01a2016c0c48450803300ac2708d88802b006432081470906005200cc00b0032072c00c80150036120c4a0401b8c8200642cb82e300360024178810d00d609d435b80150f26008c2fb84e5074e225c44f821b0ebe20ac4768cff195202f2011c01900361adc0a186688033005432080190906051a00cc00900860062010cc6d05e5006600d800905e2043401586b7002a13bc066848305e6324445188a9184e0b8c0bf88251092216c47d81310292006405886cb075605d41af401b803600540108001090a30ca010c48519ad00760008287051e02b200dc0150c82051c0008d3e802b01243208147002a09cc24581ae802f00fc0bc8c570d3a02e200ac04903960ccc004864102fe00ac086802300a204c4094804702ca058c662807505d601ec00b8261182209b400d8021002a0b7c02e82fa802f00f46628333053a0a4460780fb002e0b7c1de83c90409005e00e801700b901ee224874b09e901d619981cb00f633142fe817f0c820b7437682d9004204643c187791a1e30440c9878d079628fa028c049039605fc199864105c20b8c664809d0bfa3314010811905b2343c60883bd07961bb43c1877903261e34522834114a1008e0248641028e0ccc0118cc90042122c6874023908e002402481cb005619040a3806100a2011c0118b76808f1394081402380a221344198049039600ac0bf8641028e018419985fd198a01ec03a846108e211b4047804709c209a437587b5186a09846068021002a008c14e82a3052224a449382df00ba30143c68343077a0f2c0618c0e80eb0124320814700ea002203dc0270082027203ac84718da0ec421980af089a027a028c8470ff631b402481cb005619040a3806100122ddc2eb85db00a213ac00786a3018901460158061108e2ddc2e8882b11e22134419821b021a05fc01f803d014a106c20c8461086601442fe844d00f6198a028c02b02fe014403a87690d5e199403dc26900f502962ed85d108da0df406386da80931904000800b0d5e012423685ff0206160c16989051a9209a43b482e302fe00ac0048043021a04c4423884b18ee21f41b088e9072e0e6c4868149087e139c2778d4080930004067889718da012421b8009001e0ec466b4049819e225c41c803d014a0a1c00587fb0012036406d889f1056000435780d508ea012426840d58012033c44b8839007a0294143800b0ff6036406d889f1056035206dc0090086000435780b51922358c40840d98f16000c35b8018814b002c067889f10560c3400480a501ab04340bf80bc80531abc05a8bf500520112067c00b0bee00bc18884e50a36106c2198461000232e2024c10d09ca00bc02480bd02fe03da066c60f05e213bc38288fb11fa309c629850d05e5032628e85150829031e23687690eda1abc16940c59a3a30ca061c1850c2501460178050818301241eb40198c1e006205ec02f0191020e21b8082817705fc3df40b980c2252a059c03f02cd02c6305890a808b000c02240af89c2141a056c63b07d50296320853c81471384328409d987e2fb204bc0030f01024e00187248123000c391408580061a9a020c00902fe00ac17080730d3e010415484db011a))) (q (q (ReplayFast.packedGroup 5 0x5dc07584eb105622f400f4017800a001c692401180160014003801500c600ac04680330012010c008400d8016161a003c483000600940168001002e001c2b785df0bc2122c3434007800600140058009004a005c21f8c3f005a00043a1819f007a043401f80610056122c006800705de204c022802307ea0e0442b818d02f2249412f4017800a0024001800b006e1394017802d0002009401e801d016a1abc00b8810806f002c0028025005a00043a183be805b120c0058005004a122c01c8d6a804b0014004801b00960094038869e804b002c00280090036012c2758165021a0bfc1928035004a214c41283e503610096004800b000600fc059814107ce20fa00dc00b118900460048411001d002e00280030016004400086151b29002e00d84210916002c171801b00220004017848100122f74357807c80370024008801517d221c4425800b021a05fc01582e302621204023400b8016004200cc051112d004e00280090126024417781248023001400d8d2500120014086801b0026010c00c81dd002a01945e4869f0e5e1cfc3a18011006a17dc272876d11de1b7200dc0190842001400480190916019c00d810d00aa01e428d8163113e120407281a9105636d423a80bb0179006e009848b003612046f5401b800a0bfc39f808509e613dc2fe834b14d22a92009c0050026006c34f8021800a00240868165086e01e2009c005001230fc17f810d02ca006c5e4869f004a1cbc01784e1086e0b6c27582e10025006e0048165002a006431b801b0062010c275800f0c1a228c4548c6d10f604cc412885b116625f4016802108c2302c185802f0192007a010c005003200c461f801508420024275801900ce00bc2708021006e0392016c009001e228c41281330c1a019c00a863708ea2f74210802180120594086802f09c2020c097834f01760d1c12a401b8032077400a84210012019401f8165021a00bc27080ab061e21d442683c703de0d14097401980120014015817f021a005410480630032006c34f80bd16ee211a00dc0050032185435c802505fe025c02082da8033001403980088007000c002c009004210cc00c8005007a005400d800100161adc02182f3019a0534451872f0f161e4c43d8849038a032c31d86a10132146c033806d01360b8c60585ff017623a200dc009002a006402184ef05e6228c45481c510b610844be802d055218ec068801b17b900b600484ef0086006417988a910b625f445288d9002a228c0e2860f0902005431b8019000a00f423a8bdd013203a4068878d17f1008601d80198032019400a4019804200242198019033e0bc401f810d09de) (ReplayFast.packedGroup 3 0x6600d8009002e10cc00c851a802f001c01d401587ea0cac59940118902006c00280010012001c00584e5005e00543a7802880030004006c007000a3494240800700160014006806717ba0a0c23a8057014d00360058009000a003400a8033005636bc426801702c605e400840178016001c006803d07ce03bc2844011825204ac01a80050012001c026400d800a001c6928011084200240028165001a004400b801d0042009a00ec00b000e164414180310d2a034c50389ef0c5e073c11b80e708ae302c2644017800e002c00883e703523712006c0170012001c005801100622f7414180b5014211d400684c90b26)) (q (ReplayFast.packedGroup 2 0x140008742801b00f4004c005000e1a7c002800d003600240b2810d086e146c61f889710f631dc45a804309d6004c3978800801b001c0028614800f005c0038481002210fa003c481000a001c004800d0002002c0018019002e10cc02184eb001e05f445188a910b602dc5f384910c5a07141d4839f0029) (ReplayFast.packedGroup 0 0xa002c00680030002001c06540058012))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  intro h10 h25 h35 h39 h54 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u103 := (R u39 Z1977 39)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u89 := (R Z5879 u25 25)
  have u118 := (R Z5886 u54 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3304,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u76 76),(R Z5043 u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,Z1657,(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z262,Z3603,Z262,Z262⟩,⟨(R u118 Z1121 118),(R Z5270 u106 106),(R u118 Z1121 118),(R u118 Z1121 118)⟩,(R u39 (R u35 Z1983 35) 39),Z2822⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,⟨(R u89 Z1381 89),Z5577,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z2236 u99 99),Z3021⟩,⟨⟨Z699,Z4802,Z699,Z699⟩,⟨Z1542,Z5778,Z1542,Z1542⟩,(R u109 Z2411 109),(R u118 Z3199 118)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),Z5078,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z1759 u106 106),(R u20 Z2647 20)⟩,⟨⟨Z293,Z3642,Z293,Z293⟩,⟨Z1169,Z5363,Z1169,Z1169⟩,(R u39 Z2039 39),(R u118 Z2868 118)⟩,⟨⟨(R u10 Z471 10),(R Z4080 u76 76),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1447,Z5649,Z1447,Z1447⟩,Z2261,Z3045⟩,⟨⟨Z752,Z4858,Z752,Z752⟩,⟨Z1560,(R Z5849 u106 106),Z1560,Z1560⟩,Z2461,Z3245⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3392,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1022 84),Z5121,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1856,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,⟨(R u84 Z1219 84),Z5416,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2072,(R u113 Z2930 113)⟩,⟨⟨Z534,Z4516,Z534,Z534⟩,⟨Z1501,Z5712,Z1501,Z1501⟩,(R u45 Z2299 45),Z3082⟩,⟨⟨Z777,Z4895,Z777,Z777⟩,⟨Z1588,Z5873,Z1588,Z1588⟩,Z2483,Z3267⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3469,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1071 u81 81),Z5179,(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z1924,(R u118 Z2782 118)⟩,⟨⟨Z378,Z3826,Z378,Z378⟩,⟨Z1288,Z5507,Z1288,Z1288⟩,(R u10 Z2151 10),Z2985⟩,⟨⟨Z564,(R Z4733 u76 76),Z564,Z564⟩,⟨Z1526,Z5742,Z1526,Z1526⟩,(R u45 Z2330 45),(R u109 Z3134 109)⟩,⟨⟨Z800,(R Z4941 u76 76),Z800,Z800⟩,Z1616,(R u113 Z2507 113),Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3309,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u113 (R u65 Z1705 65) 113),Z2575⟩,⟨⟨Z269,Z3609,Z269,Z269⟩,⟨Z1143,Z5299,Z1143,Z1143⟩,(R u39 (R u35 Z1995 35) 39),Z2835⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,⟨Z1392,(R Z5601 u106 106),Z1392,Z1392⟩,(R Z2240 u99 99),Z3025⟩,⟨⟨Z717,Z4820,Z717,Z717⟩,⟨Z1546,Z5804,Z1546,Z1546⟩,(R u109 Z2424 109),Z3207⟩⟩,⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨(R u84 Z1010 84),Z5097,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z1763 u106 106),(R u84 Z2669 84)⟩,⟨⟨Z297,Z3651,Z297,Z297⟩,⟨Z1175,Z5368,Z1175,Z1175⟩,Z2044,Z2875⟩,⟨⟨(R u10 Z480 10),Z4141,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1476,Z5657,Z1476,Z1476⟩,Z2266,Z3049⟩,⟨⟨Z758,Z4871,Z758,Z758⟩,⟨Z1565,Z5855,Z1565,Z1565⟩,Z2469,Z3252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z5142,Z1027,Z1027⟩,Z1861,(R u118 Z2763 118)⟩,⟨⟨Z343,Z3765,Z343,Z343⟩,⟨(R u84 Z1226 84),Z5459,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2076,Z2946⟩,⟨⟨Z538,Z4552,Z538,Z538⟩,⟨Z1511,Z5720,Z1511,Z1511⟩,(R u109 Z2315 109),Z3090⟩,⟨⟨Z784,Z4899,Z784,Z784⟩,⟨Z1596,Z5878,Z1596,Z1596⟩,Z2487,Z3271⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3473,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1076,Z5197,Z1076,Z1076⟩,(R u118 Z1956 118),(R u118 Z2786 118)⟩,⟨⟨Z383,Z3843,Z383,Z383⟩,⟨(R u89 Z1321 89),Z5519,(R u89 Z1321 89),(R u89 Z1321 89)⟩,(R u35 Z2197 35),(R Z2995 u106 106)⟩,⟨⟨(R u10 Z578 10),Z4752,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1530,Z5746,Z1530,Z1530⟩,(R u109 Z2358 109),Z3158⟩,⟨⟨Z805,(R Z5007 u76 76),Z805,Z805⟩,Z1636,(R u113 Z2512 113),Z3289⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3314,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z924 84),(R Z5056 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1730,(R u113 Z2602 113)⟩,⟨⟨Z273,Z3613,Z273,Z273⟩,⟨Z1157,Z5311,Z1157,Z1157⟩,(R u39 Z2031 39),(R Z2839 u103 103)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3887,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u20 Z1414 20),Z5605,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2246,Z3031⟩,⟨⟨Z721,Z4845,Z721,Z721⟩,⟨Z1550,(R Z5839 u106 106),Z1550,Z1550⟩,Z2453,Z3220⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1014 84),Z5102,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u35 (R Z1789 u33 33) 35),(R u84 Z2674 84)⟩,⟨⟨(R u39 Z304 39),Z3716,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1180,Z5372,Z1180,Z1180⟩,Z2049,(R u118 Z2882 118)⟩,⟨⟨(R u10 Z484 10),Z4216,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1481,Z5661,Z1481,Z1481⟩,Z2274,Z3053⟩,⟨⟨Z767,(R Z4886 u106 106),Z767,Z767⟩,⟨Z1574,Z5861,Z1574,Z1574⟩,Z2474,Z3258⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3422,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,(R Z1867 u99 99),(R u118 Z2774 118)⟩,⟨⟨(R Z350 u103 103),Z3774,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u89 Z1264 89),Z5463,(R u89 Z1264 89),(R u89 Z1264 89)⟩,(R Z2080 u103 103),Z2965⟩,⟨⟨Z556,Z4580,Z556,Z556⟩,⟨Z1518,(R Z5733 u106 106),Z1518,Z1518⟩,(R u109 Z2319 109),Z3097⟩,⟨⟨Z789,(R (R Z4914 u76 76) u106 106),Z789,Z789⟩,⟨Z1600,Z5884,Z1600,Z1600⟩,(R u49 Z2494 49),Z3275⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3521,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1110,Z5219,Z1110,Z1110⟩,(R u118 Z1964 118),(R u39 Z2797 39)⟩,⟨⟨Z389,Z3849,Z389,Z389⟩,⟨Z1360,Z5536,Z1360,Z1360⟩,Z2212,Z2999⟩,⟨⟨(R u109 Z654 109),Z4764,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1534,Z5750,Z1534,Z1534⟩,(R u109 Z2365 109),(R Z3179 u54 54)⟩,⟨⟨Z812,(R Z5020 u76 76),Z812,Z812⟩,Z1645,(R u113 Z2518 113),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z969 84),Z5073,(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z1736 u33 33),(R u113 Z2616 113)⟩,⟨⟨Z286,Z3633,Z286,Z286⟩,⟨Z1164,Z5326,Z1164,Z1164⟩,(R u39 Z2035 39),(R Z2863 u54 54)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3891,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u84 Z1431 84),Z5638,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2257,Z3035⟩,⟨⟨Z729,Z4854,Z729,Z729⟩,⟨Z1555,(R Z5845 u106 106),Z1555,Z1555⟩,Z2457,Z3239⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1018 84),Z5109,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u35 Z1823 35),(R Z2705 u54 54)⟩,⟨⟨(R u39 Z320 39),Z3729,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u84 Z1209 84),Z5406,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2068,(R u113 Z2921 113)⟩,⟨⟨Z519,Z4272,Z519,Z519⟩,⟨(R u89 Z1490 89),Z5704,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R (R Z2291 u76 76) u106 106),Z3076⟩,⟨⟨Z773,Z4891,Z773,Z773⟩,⟨Z1578,Z5867,Z1578,Z1578⟩,Z2479,Z3262⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3428,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1048,(R Z5172 u106 106),Z1048,Z1048⟩,(R u45 (R u39 Z1873 39) 45),(R u118 Z2778 118)⟩,⟨⟨Z355,Z3821,Z355,Z355⟩,⟨(R u89 (R Z1283 u81 81) 89),Z5494,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,(R u109 Z2121 109),Z2970⟩,⟨⟨(R Z560 u76 76),(R Z4668 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1522,(R Z5737 u106 106),Z1522,Z1522⟩,(R u109 Z2324 109),Z3102⟩,⟨⟨Z795,(R (R Z4930 u76 76) u106 106),Z795,Z795⟩,⟨Z1605,Z5889,Z1605,Z1605⟩,(R u49 Z2499 49),Z3280⟩⟩,⟨⟨⟨Z247,Z3598,Z247,Z247⟩,⟨(R u118 Z1117 118),Z5264,(R u118 Z1117 118),(R u118 Z1117 118)⟩,(R u118 Z1969 118),Z2815⟩,⟨⟨Z395,Z3854,Z395,Z395⟩,⟨Z1377,(R Z5567 u106 106),Z1377,Z1377⟩,Z2222,Z3009⟩,⟨⟨(R u10 Z682 10),Z4778,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1538,(R Z5769 u106 106),Z1538,Z1538⟩,(R u45 Z2386 45),(R u118 Z3195 118)⟩,⟨⟨Z819,(R (R Z5037 u76 76) u106 106),Z819,Z819⟩,Z1653,(R u118 (R u113 Z2549 113) 118),Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3306,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z827,(R Z5044 u76 76),Z827,Z827⟩,Z1658,(R u113 Z2556 113)⟩,⟨⟨Z263,Z3604,Z263,Z263⟩,⟨(R u118 Z1122 118),(R Z5295 u106 106),(R u118 Z1122 118),(R u118 Z1122 118)⟩,(R u39 (R u35 Z1984 35) 39),Z2828⟩,⟨⟨Z402,Z3860,Z402,Z402⟩,⟨(R u89 Z1382 89),Z5580,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z2237 u99 99),Z3022⟩,⟨⟨Z700,Z4808,Z700,Z700⟩,⟨Z1543,(R Z5799 u106 106),Z1543,Z1543⟩,(R u109 Z2412 109),(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1002 20),Z5085,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R Z1760 u106 106),(R u20 Z2648 20)⟩,⟨⟨Z294,Z3644,Z294,Z294⟩,⟨Z1170,Z5364,Z1170,Z1170⟩,(R u39 Z2040 39),(R u118 Z2869 118)⟩,⟨⟨(R u10 Z472 10),(R Z4097 u76 76),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1449,Z5651,Z1449,Z1449⟩,Z2262,Z3046⟩,⟨⟨Z755,(R Z4861 u106 106),Z755,Z755⟩,⟨Z1561,(R Z5851 u106 106),Z1561,Z1561⟩,Z2466,Z3246⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3395,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,Z1857,(R u113 Z2718 113)⟩,⟨⟨Z332,Z3760,Z332,Z332⟩,⟨(R u84 Z1220 84),Z5443,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2073,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z535,Z4536,Z535,Z535⟩,⟨Z1502,Z5713,Z1502,Z1502⟩,(R u45 Z2312 45),Z3084⟩,⟨⟨Z778,Z4896,Z778,Z778⟩,⟨Z1589,Z5874,Z1589,Z1589⟩,Z2484,Z3268⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3470,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1072 u81 81),Z5180,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z1937,(R u118 Z2783 118)⟩,⟨⟨Z379,Z3829,Z379,Z379⟩,⟨(R u10 Z1307 10),Z5508,(R u10 Z1307 10),(R u10 Z1307 10)⟩,(R u10 Z2152 10),Z2987⟩,⟨⟨(R u10 Z566 10),(R (R Z4744 u76 76) u106 106),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1527,Z5743,Z1527,Z1527⟩,(R u45 Z2331 45),(R u109 Z3141 109)⟩,⟨⟨Z801,(R Z4966 u76 76),Z801,Z801⟩,Z1622,(R u113 Z2508 113),Z3286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3310,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z920 84),(R Z5050 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1712,(R u49 Z2586 49)⟩,⟨⟨Z270,Z3610,Z270,Z270⟩,⟨Z1144,Z5300,Z1144,Z1144⟩,(R u39 (R u35 Z1996 35) 39),(R Z2836 u103 103)⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R u20 Z1402 20),Z5602,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R Z2241 u99 99),Z3026⟩,⟨⟨(R Z718 u74 74),Z4832,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1547,Z5808,Z1547,Z1547⟩,(R Z2433 u103 103),Z3211⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3328,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u84 Z1011 84),Z5098,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u39 (R u35 Z1770 35) 39),(R u84 Z2670 84)⟩,⟨⟨Z298,Z3654,Z298,Z298⟩,⟨Z1176,Z5369,Z1176,Z1176⟩,Z2045,(R u118 Z2877 118)⟩,⟨⟨(R u10 Z481 10),Z4148,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u89 Z1478 89),Z5658,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2267,Z3050⟩,⟨⟨Z759,Z4872,Z759,Z759⟩,⟨Z1569,Z5856,Z1569,Z1569⟩,Z2470,Z3254⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3415,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z5143,Z1031,Z1031⟩,Z1862,(R u118 Z2764 118)⟩,⟨⟨Z347,Z3767,Z347,Z347⟩,⟨(R u84 Z1227 84),Z5460,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2077 u103 103),Z2958⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨Z1514,Z5721,Z1514,Z1514⟩,(R u109 Z2316 109),Z3092⟩,⟨⟨Z785,Z4900,Z785,Z785⟩,⟨Z1597,Z5880,Z1597,Z1597⟩,(R u49 Z2490 49),Z3272⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3475,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1084,Z5211,Z1084,Z1084⟩,(R u118 Z1960 118),Z2787⟩,⟨⟨Z386,Z3845,Z386,Z386⟩,⟨(R u89 Z1323 89),Z5520,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u35 Z2198 35),(R Z2996 u106 106)⟩,⟨⟨Z590,Z4754,Z590,Z590⟩,⟨Z1531,Z5747,Z1531,Z1531⟩,(R u109 Z2359 109),Z3165⟩,⟨⟨Z806,(R Z5010 u76 76),Z806,Z806⟩,Z1638,(R u113 Z2513 113),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3315,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z5062,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1733 u33 33),(R u113 Z2603 113)⟩,⟨⟨Z281,Z3619,Z281,Z281⟩,⟨Z1158,Z5315,Z1158,Z1158⟩,(R u39 Z2032 39),Z2840⟩,⟨⟨(R u65 Z443 65),Z3888,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z1422 84),Z5606,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2249,Z3032⟩,⟨⟨(R Z722 u74 74),Z4849,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1552,(R Z5840 u106 106),Z1552,Z1552⟩,Z2454,Z3229⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1015 84),Z5104,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z1818,Z2675⟩,⟨⟨(R u39 Z309 39),Z3725,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1181,(R Z5400 u106 106),Z1181,Z1181⟩,Z2050,Z2891⟩,⟨⟨(R u10 Z485 10),Z4220,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u89 Z1484 89),Z5662,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2276,Z3055⟩,⟨⟨Z768,(R Z4888 u106 106),Z768,Z768⟩,⟨Z1575,Z5863,Z1575,Z1575⟩,Z2475,Z3259⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3424,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1044,Z5152,Z1044,Z1044⟩,(R Z1868 u99 99),(R u118 Z2775 118)⟩,⟨⟨(R Z351 u103 103),Z3806,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u89 Z1265 89),(R Z5488 u106 106),(R u89 Z1265 89),(R u89 Z1265 89)⟩,(R Z2081 u103 103),Z2967⟩,⟨⟨Z557,(R Z4656 u106 106),Z557,Z557⟩,⟨Z1519,(R Z5734 u106 106),Z1519,Z1519⟩,(R u109 Z2320 109),Z3099⟩,⟨⟨Z790,(R Z4915 u76 76),Z790,Z790⟩,⟨Z1601,Z5885,Z1601,Z1601⟩,(R u49 Z2495 49),Z3276⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3522,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1111 118),Z5241,(R u118 Z1111 118),(R u118 Z1111 118)⟩,Z1965,(R u39 Z2803 39)⟩,⟨⟨Z392,Z3850,Z392,Z392⟩,⟨(R u89 Z1368 89),Z5539,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2218,Z3003⟩,⟨⟨(R u109 Z660 109),Z4766,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1535,Z5751,Z1535,Z1535⟩,(R Z2381 u106 106),Z3185⟩,⟨⟨Z813,(R (R Z5022 u76 76) u106 106),Z813,Z813⟩,Z1646,(R u113 (R Z2521 u81 81) 113),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z970 84),Z5074,(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z1737 u33 33),(R Z2626 u99 99)⟩,⟨⟨Z288,Z3635,Z288,Z288⟩,⟨Z1165,Z5329,Z1165,Z1165⟩,(R u39 Z2036 39),(R Z2864 u54 54)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3892,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u84 Z1435 84),Z5639,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2258,Z3037⟩,⟨⟨Z730,Z4855,Z730,Z730⟩,⟨Z1556,(R Z5846 u106 106),Z1556,Z1556⟩,Z2458,Z3242⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3384,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1019 84),Z5110,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1829,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨Z321,Z3730,Z321,Z321⟩,⟨(R u84 Z1213 84),Z5407,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2069,(R u113 Z2924 113)⟩,⟨⟨Z522,Z4328,Z522,Z522⟩,⟨(R u89 Z1491 89),Z5706,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R (R Z2292 u76 76) u106 106),Z3078⟩,⟨⟨Z774,Z4892,Z774,Z774⟩,⟨Z1579,Z5868,Z1579,Z1579⟩,Z2480,Z3263⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3430,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1049,(R Z5175 u106 106),Z1049,Z1049⟩,(R u109 Z1905 109),(R u118 Z2779 118)⟩,⟨⟨Z357,Z3822,Z357,Z357⟩,⟨(R u89 (R Z1285 u81 81) 89),Z5499,(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,(R u109 Z2122 109),Z2971⟩,⟨⟨(R Z561 u76 76),(R Z4669 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1523,Z5738,Z1523,Z1523⟩,(R u109 Z2325 109),Z3103⟩,⟨⟨Z796,(R Z4932 u76 76),Z796,Z796⟩,⟨Z1606,Z5890,Z1606,Z1606⟩,(R u49 Z2503 49),Z3281⟩⟩,⟨⟨⟨Z249,Z3599,Z249,Z249⟩,⟨(R u118 Z1118 118),Z5265,(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R u118 Z1970 118),Z2817⟩,⟨⟨Z397,Z3855,Z397,Z397⟩,⟨(R u89 Z1378 89),(R Z5568 u106 106),(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2225,Z3015⟩,⟨⟨(R u10 Z683 10),Z4787,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1539,(R Z5770 u106 106),Z1539,Z1539⟩,(R u45 (R u39 Z2393 39) 45),Z3196⟩,⟨⟨Z823,(R (R Z5038 u76 76) u106 106),Z823,Z823⟩,Z1654,(R u113 Z2551 113),Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3307,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z828 u76 76),(R Z5046 u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2557 113)⟩,⟨⟨Z267,Z3606,Z267,Z267⟩,⟨Z1123,(R Z5296 u106 106),Z1123,Z1123⟩,(R u39 Z1987 39),Z2831⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,⟨(R u89 Z1383 89),Z5583,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z2238,Z3023⟩,⟨⟨Z711,Z4812,Z711,Z711⟩,⟨Z1544,Z5802,Z1544,Z1544⟩,(R u109 Z2420 109),(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1008 84),Z5087,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1761,(R u84 Z2663 84)⟩,⟨⟨Z295,Z3645,Z295,Z295⟩,⟨Z1171,(R Z5366 u106 106),Z1171,Z1171⟩,Z2042,(R u118 Z2870 118)⟩,⟨⟨(R u10 Z474 10),Z4121,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R u89 Z1474 89),Z5653,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2263,Z3047⟩,⟨⟨Z756,Z4862,Z756,Z756⟩,⟨Z1562,Z5853,Z1562,Z1562⟩,Z2467,Z3248⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5137,Z1025,Z1025⟩,Z1858,(R u113 Z2719 113)⟩,⟨⟨Z334,Z3761,Z334,Z334⟩,⟨(R u84 Z1221 84),Z5453,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2074,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z536,Z4544,Z536,Z536⟩,⟨Z1505,Z5715,Z1505,Z1505⟩,(R u109 Z2313 109),Z3086⟩,⟨⟨Z782,Z4897,Z782,Z782⟩,⟨Z1593,Z5876,Z1593,Z1593⟩,Z2485,Z3269⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3471,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1074 u81 81),Z5182,(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u118 Z1953 118),(R u118 Z2784 118)⟩,⟨⟨Z381,Z3830,Z381,Z381⟩,⟨(R u89 Z1318 89),Z5516,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u10 Z2156 10),(R Z2993 u106 106)⟩,⟨⟨(R u10 Z569 10),(R Z4745 u76 76),(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1528,Z5744,Z1528,Z1528⟩,(R u45 Z2335 45),(R u109 Z3143 109)⟩,⟨⟨Z802,(R (R Z5005 u76 76) u106 106),Z802,Z802⟩,Z1632,(R u113 Z2509 113),Z3287⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3311,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z921 84),(R Z5053 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,Z1723,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨Z271,Z3611,Z271,Z271⟩,⟨Z1145,Z5303,Z1145,Z1145⟩,(R u39 Z2001 39),(R Z2837 u103 103)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3880,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u20 Z1403 20),Z5603,(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2242,Z3029⟩,⟨⟨(R Z719 u74 74),Z4838,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1548,Z5815,Z1548,Z1548⟩,Z2435,Z3216⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1012 84),Z5100,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u39 (R u35 Z1771 35) 39),(R u84 Z2672 84)⟩,⟨⟨Z299,Z3680,Z299,Z299⟩,⟨Z1177,Z5370,Z1177,Z1177⟩,Z2046,(R u118 Z2878 118)⟩,⟨⟨(R u10 Z482 10),Z4176,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u89 Z1479 89),Z5659,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2268,Z3051⟩,⟨⟨Z761,Z4873,Z761,Z761⟩,⟨Z1570,Z5858,Z1570,Z1570⟩,Z2472,Z3255⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3417,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1032,Z5145,Z1032,Z1032⟩,(R Z1865 u99 99),(R u118 Z2772 118)⟩,⟨⟨(R Z348 u103 103),Z3771,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1232,Z5461,Z1232,Z1232⟩,(R Z2078 u103 103),Z2959⟩,⟨⟨Z554,Z4572,Z554,Z554⟩,⟨Z1516,Z5724,Z1516,Z1516⟩,(R u109 Z2317 109),Z3094⟩,⟨⟨Z786,Z4902,Z786,Z786⟩,⟨Z1598,Z5881,Z1598,Z1598⟩,(R u49 Z2491 49),Z3273⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3517,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1106 118),Z5217,(R u118 Z1106 118),(R u118 Z1106 118)⟩,(R u118 Z1962 118),(R u39 Z2790 39)⟩,⟨⟨Z387,Z3847,Z387,Z387⟩,⟨(R Z1340 u74 74),(R Z5525 u106 106),(R Z1340 u74 74),(R Z1340 u74 74)⟩,Z2199,(R Z2997 u106 106)⟩,⟨⟨(R u109 Z648 109),Z4757,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1532,Z5748,Z1532,Z1532⟩,(R u109 Z2363 109),Z3171⟩,⟨⟨Z807,(R Z5011 u76 76),Z807,Z807⟩,Z1642,(R u113 Z2515 113),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),Z5063,(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1734 u33 33),(R u113 Z2612 113)⟩,⟨⟨Z284,Z3620,Z284,Z284⟩,⟨Z1159,Z5316,Z1159,Z1159⟩,(R u39 Z2033 39),Z2848⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3889,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u84 Z1425 84),Z5607,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2254,Z3033⟩,⟨⟨(R Z723 u74 74),Z4850,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1553,(R Z5843 u106 106),Z1553,Z1553⟩,Z2455,Z3236⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),Z5106,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u35 Z1819 35),Z2681⟩,⟨⟨(R u39 Z310 39),Z3726,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1188 20),Z5404,(R u20 Z1188 20),(R u20 Z1188 20)⟩,Z2056,Z2893⟩,⟨⟨Z512,(R Z4228 u106 106),Z512,Z512⟩,⟨(R u89 Z1485 89),Z5693,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2285,Z3058⟩,⟨⟨Z771,Z4889,Z771,Z771⟩,⟨Z1576,Z5864,Z1576,Z1576⟩,Z2476,Z3260⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3425,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1045,Z5153,Z1045,Z1045⟩,(R Z1869 u99 99),(R u118 Z2776 118)⟩,⟨⟨(R Z352 u103 103),Z3818,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u89 Z1273 89),(R Z5491 u106 106),(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z2082,Z2968⟩,⟨⟨Z558,(R Z4660 u106 106),Z558,Z558⟩,⟨Z1520,(R Z5735 u106 106),Z1520,Z1520⟩,(R u109 Z2321 109),Z3100⟩,⟨⟨Z792,(R Z4922 u76 76),Z792,Z792⟩,⟨Z1602,Z5887,Z1602,Z1602⟩,(R u49 Z2496 49),Z3278⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3524,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1112 118),(R Z5261 u106 106),(R u118 Z1112 118),(R u118 Z1112 118)⟩,(R u118 Z1966 118),(R u39 Z2807 39)⟩,⟨⟨Z393,Z3852,Z393,Z393⟩,⟨(R u89 Z1370 89),Z5540,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2219,Z3005⟩,⟨⟨Z665,Z4767,Z665,Z665⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,(R u45 Z2383 45),(R u118 Z3189 118)⟩,⟨⟨Z817,(R Z5023 u76 76),Z817,Z817⟩,Z1648,Z2522,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z971 84),Z5075,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1750,(R u20 Z2641 20)⟩,⟨⟨Z289,Z3637,Z289,Z289⟩,⟨Z1166,Z5341,Z1166,Z1166⟩,(R u39 Z2037 39),Z2865⟩,⟨⟨(R u10 Z462 10),Z4032,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u84 Z1438 84),Z5640,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2259,Z3042⟩,⟨⟨Z732,Z4856,Z732,Z732⟩,⟨Z1558,(R Z5847 u106 106),Z1558,Z1558⟩,Z2459,Z3243⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨(R u84 Z1020 84),Z5111,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1844,(R u118 (R u113 Z2712 113) 118)⟩,⟨⟨Z328,Z3732,Z328,Z328⟩,⟨(R u84 Z1214 84),Z5408,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z2070,(R u113 Z2927 113)⟩,⟨⟨Z531,Z4428,Z531,Z531⟩,⟨Z1497,Z5708,Z1497,Z1497⟩,(R Z2293 u76 76),Z3079⟩,⟨⟨Z775,Z4893,Z775,Z775⟩,⟨Z1584,Z5870,Z1584,Z1584⟩,Z2481,Z3264⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3434,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1051,(R Z5177 u106 106),Z1051,Z1051⟩,(R u109 Z1906 109),(R u118 Z2780 118)⟩,⟨⟨Z362,Z3823,Z362,Z362⟩,⟨(R u89 (R Z1286 u81 81) 89),Z5502,(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,(R Z2133 u106 106),Z2972⟩,⟨⟨(R Z562 u76 76),(R Z4672 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1524,Z5739,Z1524,Z1524⟩,(R u109 Z2327 109),Z3104⟩,⟨⟨Z798,(R Z4934 u76 76),Z798,Z798⟩,Z1609,(R u49 (R Z2505 u33 33) 49),Z3282⟩⟩,⟨⟨⟨Z257,Z3601,Z257,Z257⟩,⟨Z1119,Z5266,Z1119,Z1119⟩,Z1972,Z2818⟩,⟨⟨Z399,Z3856,Z399,Z399⟩,⟨(R u89 Z1379 89),Z5572,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2231,Z3018⟩,⟨⟨Z685,Z4788,Z685,Z685⟩,⟨Z1540,(R Z5771 u106 106),Z1540,Z1540⟩,(R u45 (R u39 Z2396 39) 45),Z3197⟩,⟨⟨(R Z824 u76 76),(R (R Z5039 u76 76) u106 106),(R Z824 u76 76),(R Z824 u76 76)⟩,Z1655,(R u118 (R u113 Z2553 113) 118),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3308,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z829 u76 76),(R Z5047 u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2558 113)⟩,⟨⟨Z268,Z3608,Z268,Z268⟩,⟨Z1129,Z5298,Z1129,Z1129⟩,(R u39 (R u35 Z1990 35) 39),(R Z2834 u103 103)⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,⟨Z1386,Z5585,Z1386,Z1386⟩,(R Z2239 u99 99),Z3024⟩,⟨⟨Z712,Z4813,Z712,Z712⟩,⟨Z1545,Z5803,Z1545,Z1545⟩,(R u109 Z2421 109),(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3326,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z1009 84),Z5091,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R Z1762 u106 106),(R u84 Z2664 84)⟩,⟨⟨Z296,Z3647,Z296,Z296⟩,⟨Z1174,Z5367,Z1174,Z1174⟩,Z2043,Z2874⟩,⟨⟨(R u10 Z475 10),Z4133,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1475,(R Z5656 u106 106),Z1475,Z1475⟩,Z2264,Z3048⟩,⟨⟨Z757,Z4867,Z757,Z757⟩,⟨Z1563,Z5854,Z1563,Z1563⟩,Z2468,Z3250⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z5138,Z1026,Z1026⟩,Z1859,(R u113 Z2720 113)⟩,⟨⟨Z340,Z3764,Z340,Z340⟩,⟨(R u84 Z1225 84),Z5455,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2075,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z537,Z4548,Z537,Z537⟩,⟨Z1506,Z5716,Z1506,Z1506⟩,(R u109 Z2314 109),Z3088⟩,⟨⟨Z783,Z4898,Z783,Z783⟩,⟨Z1595,Z5877,Z1595,Z1595⟩,Z2486,Z3270⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3472,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),Z5183,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z1954,(R u118 Z2785 118)⟩,⟨⟨Z382,Z3842,Z382,Z382⟩,⟨(R u89 Z1319 89),Z5518,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z2189,Z2994⟩,⟨⟨Z572,(R Z4746 u76 76),Z572,Z572⟩,⟨Z1529,Z5745,Z1529,Z1529⟩,(R u109 Z2357 109),(R u109 Z3147 109)⟩,⟨⟨Z803,(R Z5006 u76 76),Z803,Z803⟩,Z1635,(R u113 Z2511 113),Z3288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3313,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z923 84),(R Z5055 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1729,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z272,Z3612,Z272,Z272⟩,⟨Z1149,Z5309,Z1149,Z1149⟩,Z2030,(R Z2838 u103 103)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3881,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u20 Z1411 20),Z5604,(R u20 Z1411 20),(R u20 Z1411 20)⟩,Z2243,Z3030⟩,⟨⟨(R Z720 u74 74),Z4844,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1549,(R Z5838 u106 106),Z1549,Z1549⟩,Z2452,Z3218⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3373,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u84 Z1013 84),Z5101,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u39 (R u35 Z1782 35) 39),(R u84 Z2673 84)⟩,⟨⟨Z300,Z3690,Z300,Z300⟩,⟨Z1179,Z5371,Z1179,Z1179⟩,Z2048,(R u118 Z2880 118)⟩,⟨⟨(R u10 Z483 10),Z4212,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u89 Z1480 89),Z5660,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2273,Z3052⟩,⟨⟨Z762,(R Z4883 u106 106),Z762,Z762⟩,⟨Z1572,Z5859,Z1572,Z1572⟩,Z2473,Z3257⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3420,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1037,Z5146,Z1037,Z1037⟩,(R Z1866 u99 99),(R u118 Z2773 118)⟩,⟨⟨(R Z349 u103 103),Z3773,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u89 Z1262 89),Z5462,(R u89 Z1262 89),(R u89 Z1262 89)⟩,(R Z2079 u103 103),Z2962⟩,⟨⟨Z555,Z4576,Z555,Z555⟩,⟨Z1517,(R Z5732 u106 106),Z1517,Z1517⟩,(R u109 Z2318 109),Z3095⟩,⟨⟨Z788,(R Z4910 u76 76),Z788,Z788⟩,⟨Z1599,Z5882,Z1599,Z1599⟩,(R u49 Z2492 49),Z3274⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3519,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1109 118),Z5218,(R u118 Z1109 118),(R u118 Z1109 118)⟩,Z1963,(R u39 Z2795 39)⟩,⟨⟨Z388,Z3848,Z388,Z388⟩,⟨Z1341,(R Z5535 u106 106),Z1341,Z1341⟩,(R u35 Z2209 35),(R Z2998 u106 106)⟩,⟨⟨(R u109 Z653 109),Z4758,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1533,Z5749,Z1533,Z1533⟩,(R u109 Z2364 109),Z3177⟩,⟨⟨Z811,(R Z5016 u76 76),Z811,Z811⟩,Z1644,(R u113 Z2516 113),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z968 84),Z5067,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1735 u33 33),(R u113 Z2614 113)⟩,⟨⟨Z285,Z3632,Z285,Z285⟩,⟨Z1163,Z5322,Z1163,Z1163⟩,(R u39 Z2034 39),(R Z2861 u54 54)⟩,⟨⟨(R u65 Z447 65),Z3890,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5618 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2255,Z3034⟩,⟨⟨Z724,Z4853,Z724,Z724⟩,⟨Z1554,(R Z5844 u106 106),Z1554,Z1554⟩,Z2456,Z3238⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R Z5108 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u35 Z1820 35),(R u49 Z2694 49)⟩,⟨⟨(R u39 Z316 39),Z3727,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u20 Z1201 20),Z5405,(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z2067,(R u49 Z2895 49)⟩,⟨⟨Z518,Z4269,Z518,Z518⟩,⟨(R u89 Z1486 89),Z5698,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R (R Z2290 u76 76) u106 106),Z3064⟩,⟨⟨Z772,Z4890,Z772,Z772⟩,⟨Z1577,Z5865,Z1577,Z1577⟩,Z2478,Z3261⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3427,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1046,Z5156,Z1046,Z1046⟩,Z1870,(R u118 Z2777 118)⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,⟨(R u89 (R Z1282 u81 81) 89),(R Z5493 u106 106),(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,(R u45 Z2084 45),Z2969⟩,⟨⟨(R Z559 u76 76),(R Z4664 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,(R Z5736 u106 106),Z1521,Z1521⟩,(R u109 Z2323 109),Z3101⟩,⟨⟨Z794,(R Z4926 u76 76),Z794,Z794⟩,⟨Z1603,Z5888,Z1603,Z1603⟩,(R u49 Z2498 49),Z3279⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3525,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1116,Z5263,Z1116,Z1116⟩,(R u118 Z1967 118),Z2809⟩,⟨⟨Z394,Z3853,Z394,Z394⟩,⟨(R u89 Z1371 89),Z5541,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2221,Z3006⟩,⟨⟨Z671,Z4769,Z671,Z671⟩,⟨Z1537,(R Z5768 u106 106),Z1537,Z1537⟩,(R u45 (R u39 Z2384 39) 45),(R u118 Z3193 118)⟩,⟨⟨Z818,(R (R Z5036 u76 76) u106 106),Z818,Z818⟩,Z1652,(R u49 Z2530 49),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z988 u81 81),Z5077,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1751,(R u20 Z2646 20)⟩,⟨⟨Z290,Z3641,Z290,Z290⟩,⟨Z1167,Z5352,Z1167,Z1167⟩,(R u39 Z2038 39),(R u118 Z2867 118)⟩,⟨⟨(R u10 Z463 10),Z4036,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R Z1443 u76 76),Z5643,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2260,Z3044⟩,⟨⟨Z741,Z4857,Z741,Z741⟩,⟨Z1559,(R Z5848 u106 106),Z1559,Z1559⟩,Z2460,Z3244⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3386,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1021 84),Z5114,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1855,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨Z329,Z3738,Z329,Z329⟩,⟨(R u84 Z1215 84),Z5415,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2071,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨Z533,Z4472,Z533,Z533⟩,⟨Z1500,(R Z5710 u106 106),Z1500,Z1500⟩,(R (R Z2294 u76 76) u106 106),Z3081⟩,⟨⟨Z776,Z4894,Z776,Z776⟩,⟨Z1586,Z5871,Z1586,Z1586⟩,Z2482,Z3266⟩⟩,⟨⟨⟨Z194,Z3439,Z194,Z194⟩,⟨(R Z1070 u81 81),Z5178,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R Z1920 u103 103),(R u118 Z2781 118)⟩,⟨⟨Z368,Z3825,Z368,Z368⟩,⟨(R u89 (R Z1287 u81 81) 89),Z5505,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,Z2150,Z2976⟩,⟨⟨(R Z563 u76 76),Z4676,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1525,Z5740,Z1525,Z1525⟩,(R u109 Z2328 109),(R u45 Z3108 45)⟩,⟨⟨Z799,(R Z4935 u76 76),Z799,Z799⟩,Z1610,(R u113 Z2506 113),Z3283⟩⟩,⟨⟨⟨Z261,Z3602,Z261,Z261⟩,⟨(R u118 Z1120 118),Z5267,(R u118 Z1120 118),(R u118 Z1120 118)⟩,(R u39 (R u35 Z1982 35) 39),Z2820⟩,⟨⟨Z400,Z3857,Z400,Z400⟩,⟨(R u89 Z1380 89),Z5573,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2234,Z3020⟩,⟨⟨(R u10 Z688 10),Z4795,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1541,(R Z5773 u106 106),Z1541,Z1541⟩,(R u109 Z2409 109),(R u118 Z3198 118)⟩,⟨⟨(R Z825 u76 76),(R Z5042 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,Z1656,(R u118 (R u113 Z2554 113) 118),Z3303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529675 ok529675)
