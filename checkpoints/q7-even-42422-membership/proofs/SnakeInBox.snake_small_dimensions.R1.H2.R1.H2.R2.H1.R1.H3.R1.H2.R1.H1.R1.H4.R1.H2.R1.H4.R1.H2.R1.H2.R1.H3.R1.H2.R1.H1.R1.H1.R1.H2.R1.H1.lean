import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s529290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 57349) (lf 57349)) (node (lf 12953460911) (lf 1008923970718318616) (lf 12953460911) (lf 12953460911)) (lf 7315529805) (lf 16040911015)) (node (node (lf 10134659219) (lf 3277089) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8265105202209998159902) (lf 100617327796375) (lf 100617327796375)) (lf 123709085556937) (lf 110621361574202983892762670)) (node (node (lf 2214830101) (lf 3162479) (lf 2214830101) (lf 2214830101)) (node (lf 106115557187765) (lf 7896044233139708969014) (lf 106115557187765) (lf 106115557187765)) (lf 53332287234073) (lf 16712114405)) (node (node (lf 123708011454609) (lf 9371648630159615164432) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744829) (lf 9150666036628746534988) (lf 141300197744829) (lf 141300197744829)) (lf 70925010313297) (lf 17114816747))) (node (node (node (lf 172037) (lf 141304224751841) (lf 172037) (lf 172037)) (node (lf 92487031319406406267060242) (lf 9371720694350722990108) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1504262754990153802) (lf 7449976939)) (node (node (lf 10182836931262867980292) (lf 3211583) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 7527136367765052981292) (lf 12953526455) (lf 12953526455)) (lf 1990867) (lf 1974385)) (node (node (lf 990895282651873428) (lf 3211639) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (lf 136904298930377) (lf 136905775538391)) (node (node (lf 466993) (lf 8265105194513416765456) (lf 466993) (lf 466993)) (node (lf 11953940561512800755778) (lf 9150593984532266614870) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 141302345474209) (lf 141304224719085))) (node (node (node (lf 3020136465) (lf 3285391) (lf 3020136465) (lf 3020136465)) (node (lf 64325524299797) (lf 9150422815860589019164) (lf 64325524299797) (lf 64325524299797)) (lf 53331750412361) (lf 110016824868412175078228012)) (node (node (lf 84023517438318590189256710) (lf 3539273) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16845873339) (lf 9372080991117006307372) (lf 16845873339) (lf 16845873339)) (lf 14832672917) (lf 9445818464107210014928)) (node (node (lf 14966579351) (lf 3178881) (lf 14966579351) (lf 14966579351)) (node (lf 69823216672799) (lf 9150593969139103825978) (lf 69823216672799) (lf 69823216672799)) (lf 2056347) (lf 9372063017957162926262)) (node (node (lf 12550791341) (lf 1008892084880637976) (lf 12550791341) (lf 12550791341)) (node (lf 126458200178888) (lf 1212436) (lf 126458200178888) (lf 126458200178888)) (lf 942183) (lf 69826975227967))) (node (node (node (lf 13825851536) (lf 3293461) (lf 13825851536) (lf 13825851536)) (node (lf 9002857885867424645268) (lf 9298167905236374257692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 101553901350691461298487368) (lf 9298240007367613317292)) (node (node (lf 48932092846103) (lf 3318163) (lf 48932092846103) (lf 48932092846103)) (node (lf 68723570860061) (lf 9372080992216517935150) (lf 68723570860061) (lf 68723570860061)) (lf 14564384919) (lf 16577880243)) (node (node (lf 35736342700049) (lf 1080981565829988419) (lf 35736342700049) (lf 35736342700049)) (node (lf 9371810785588751548590) (lf 9372081002112122585152) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 6510338127) (lf 141303956283609)) (node (node (lf 130304812916909) (lf 963870381587218456) (lf 130304812916909) (lf 130304812916909)) (lf 15638143177) (lf 15906709733) (lf 9445881518900173848766)))) (node (node (node (node (lf 548869) (lf 116061638510497148122693696) (lf 548869) (lf 548869)) (node (lf 11879686289) (lf 1117015860944044056) (lf 11879686289) (lf 11879686289)) (lf 130305886871749) (lf 7584161865)) (node (node (lf 10403111059) (lf 3195187) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 9371954882630858309662) (lf 135802505322663) (lf 135802505322663)) (lf 132505178579089) (lf 132507192058063)) (node (node (lf 85837127663781805736280084) (lf 3285391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399665325) (lf 8265006136212335362102) (lf 103916399665325) (lf 103916399665325)) (lf 12691792317210438467608) (lf 9298276040563618513076)) (node (node (lf 8265006124671624773776) (lf 9371720687753653223440) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171361) (lf 9372081008709192351820) (lf 106115557171361) (lf 106115557171361)) (lf 70925010214945) (lf 2072701))) (node (node (node (lf 13221568645) (lf 141303956250817) (lf 13221568645) (lf 13221568645)) (node (lf 102816619585683) (lf 7084360458003596869660) (lf 102816619585683) (lf 102816619585683)) (lf 1712335) (lf 1941739)) (node (node (lf 10537312389) (lf 3350935) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 8855301941074556616748) (lf 16711688377) (lf 16711688377)) (lf 16443449555) (lf 70926084186193)) (node (node (lf 10551960966121102983190) (lf 3309943) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 69823350956091) (lf 8855446061760190873654) (lf 69823350956091) (lf 69823350956091)) (lf 1810643) (lf 136905775440087)) (node (node (lf 1908903) (lf 9150593946049359642640) (lf 1908903) (lf 1908903)) (node (lf 11953940561512599404548) (lf 9372026971011221946454) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 141302345375905) (lf 139104664527069))) (node (node (node (lf 9887652997286160580612) (lf 3195149) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 103915996995733) (lf 8265006121918684200988) (lf 103915996995733) (lf 103915996995733)) (lf 53331750412305) (lf 132507057823917)) (node (node (lf 84023517546408279781031942) (lf 3211601) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325083) (lf 9371810776238875213870) (lf 12819325083) (lf 12819325083)) (lf 990910679371776148) (lf 9445818464106941382832)) (node (node (lf 18144022470681) (lf 918813493921603600) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251527134608856891422) (lf 7896134310629814681664) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 8389402717) (lf 66528440393817)) (node (node (lf 12483674284) (lf 1144001175226662936) (lf 12483674284) (lf 12483674284)) (node (lf 15436792014) (lf 1540156) (lf 15436792014) (lf 15436792014)) (lf 106994141370981130044981282) (lf 141304358985919))) (node (node (node (lf 5436088337) (lf 3227927) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161715) (lf 9372062967922403770396) (lf 65425170161715) (lf 65425170161715)) (lf 101553901350691461298454544) (lf 69826572574767)) (node (node (lf 84628054252200188107210760) (lf 3162467) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311917) (lf 9150404814656219037748) (lf 68723839311917) (lf 68723839311917)) (lf 16577716439) (lf 2007157)) (node (node (lf 87046200935750735069642768) (lf 864770297587499024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 8855446071655795523656) (lf 1581121) (lf 1581121)) (lf 15101321431) (lf 141303956054201)) (node (node (lf 1450159) (lf 1144014369366392856) (lf 1450159) (lf 1450159)) (lf 119311039013001) (lf 15906676933) (lf 70927023841377)))) (node (node (node (node (lf 155659) (lf 141304359002337) (lf 155659) (lf 155659)) (node (lf 16174686353) (lf 1144046255204073496) (lf 16174686353) (lf 16174686353)) (lf 8707854109071898132676) (lf 15638257865)) (node (node (lf 14161436819) (lf 3326259) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 7527055302971760164908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132506252353681) (lf 131407143362735)) (node (node (lf 103914654638229) (lf 3482023) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 9371846809433940754486) (lf 139100905971869) (lf 139100905971869)) (lf 12691900407449987383320) (lf 66528440148023)) (node (node (lf 12148121765) (lf 7527136352371890192400) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 9371909873022863589454) (lf 141300197630113) (lf 141300197630113)) (lf 106390194929471083827036192) (lf 70926889492541))) (node (node (node (lf 882795696851320965) (lf 9482770506747171569856) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1089971177462849682) (lf 8264952078723155656732) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16040845519) (lf 1925323)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 8265042159511796252716) (lf 105016045559987) (lf 105016045559987)) (lf 16443400341) (lf 141303419363537)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (node (lf 35738356146207) (lf 9150666024534118629430) (lf 35738356146207) (lf 35738356146207)) (lf 1827027) (lf 135805995245751)) (node (node (lf 1908901) (lf 9372080975723843518480) (lf 1908901) (lf 1908901)) (node (lf 15369576645) (lf 9372026976508780085344) (lf 15369576645) (lf 15369576645)) (lf 9445746397716005126304) (lf 9445872513900345000124))) (node (node (node (lf 9887797121271134765060) (lf 3326221) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 134702322573461) (lf 7527172387765978988572) (lf 134702322573461) (lf 134702322573461)) (lf 44535388905489) (lf 139104127590605)) (node (node (lf 100066162565266) (lf 3342673) (lf 100066162565266) (lf 100066162565266)) (node (lf 9224227824150620029082) (lf 9371864819434403758126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1098999269854576788) (lf 7852679219)) (node (node (lf 35736342749209) (lf 918828887084392492) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200686117039) (lf 9371909865326282195008) (lf 140200686117039) (lf 140200686117039)) (lf 16980386013) (lf 113643749955257345633878072)) (node (node (lf 15704998062) (lf 1008900880973791256) (lf 15704998062) (lf 15704998062)) (node (lf 12101532535098593320968) (lf 1769560) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1925351) (lf 141304358887615))) (node (node (node (lf 11879587985) (lf 3473689) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 7896026205547059920926) (lf 101717107957911) (lf 101717107957911)) (lf 132505178595533) (lf 69826438291503)) (node (node (lf 10671595675) (lf 3309923) (lf 10671595675) (lf 10671595675)) (node (lf 68723570810909) (lf 9298023803242437673012) (lf 68723570810909) (lf 68723570810909)) (lf 1777753) (lf 112434676557187077582389300)) (node (node (lf 88521357631633) (lf 6641530507245635469328) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862567457) (lf 7896134317226884448332) (lf 70922862567457) (lf 70922862567457)) (lf 14967038159) (lf 9187586568371679461560)) (node (node (lf 1564847) (lf 1008911876090232856) (lf 1564847) (lf 1564847)) (lf 15772262603) (lf 15369543845) (lf 70927023743073)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358969537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92484965266054652776169490) (lf 6641602571436743295004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1062970472097464516) (lf 16175145161)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8855446076609906966672) (lf 8855513644349823500462)) (node (node (lf 846764701413228692) (lf 3277173) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9298023808194401697948) (lf 9371864823832450269238) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 123709622509769) (lf 113038991888536552793096246)) (node (node (lf 1026919682631049348) (lf 8265060158517142978576) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9445602264933595480224) (lf 9371954909019137376334) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 141302345490593) (lf 141304224768237))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864371) (lf 8264961085922410414108) (lf 64325255864371) (lf 64325255864371)) (lf 44535523156041) (lf 110016824881924623630630988)) (node (node (lf 30238247673863) (lf 3260741) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685107379) (lf 9371864818334892130348) (lf 12685107379) (lf 12685107379)) (lf 16443449541) (lf 132507057856721)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148511) (lf 9372080996614564446262) (lf 34638576148511) (lf 34638576148511)) (lf 1728715) (lf 9372063017957968363734)) (node (node (lf 1515657) (lf 864776894657298456) (lf 1515657) (lf 1515657)) (node (lf 14430101705) (lf 9298276037806919712880) (lf 14430101705) (lf 14430101705)) (lf 876645) (lf 70927023792239))) (node (node (node (lf 13892968593) (lf 3178773) (lf 13892968593) (lf 13892968593)) (node (lf 134702859460757) (lf 9371864809538799108124) (lf 134702859460757) (lf 134702859460757)) (lf 62128917192777) (lf 9298240007368016167084)) (node (node (lf 963870386419851410) (lf 3227993) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723839311931) (lf 8855446057362144362542) (lf 68723839311931) (lf 68723839311931)) (lf 14564384979) (lf 16443662547)) (node (node (lf 18143888220177) (lf 1080976068271767587) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551866551) (lf 9298239982621621616704) (lf 140200551866551) (lf 140200551866551)) (lf 1810589) (lf 141303956300009)) (node (node (lf 15906250925) (lf 1008905279020367896) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 2015350) (lf 13490495625) (lf 13490495625)) (lf 1876069) (lf 9445881521099734106334))) (node (node (node (lf 1204243) (lf 3359007) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 9371810767442782191646) (lf 135802102669463) (lf 135802102669463)) (lf 114912858284177) (lf 110621361578709332567834670)) (node (node (lf 12550660251) (lf 3244397) (lf 12550660251) (lf 12550660251)) (node (lf 95509714830349899919687708) (lf 8855401024664405458996) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 66526426882121) (lf 13724936103172250566708)) (node (node (lf 123705863954577) (lf 7600761199080276983824) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268019740704) (lf 9371909871923351961676) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 14966972575) (lf 17114833147)) (node (node (lf 4362477615) (lf 1080976068271767576) (lf 4362477615) (lf 4362477615)) (lf 5436448843) (lf 16577798375) (lf 70926889590881))))) (node (node (node (node (node (lf 90117) (lf 70926084087873) (lf 90117) (lf 90117)) (node (lf 11879702673) (lf 1080981565829988376) (lf 11879702673) (lf 11879702673)) (lf 7315497029) (lf 2023655)) (node (node (lf 10403094675) (lf 3293473) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 8855401012569777553438) (lf 135801968418983) (lf 135801968418983)) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 33537319477269) (lf 3211631) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557187757) (lf 8264979114614571089974) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769369) (lf 16712114357)) (node (node (lf 864779649745649808) (lf 8264852992934283558928) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389089) (lf 9298239989218691383372) (lf 106115691389089) (lf 106115691389089)) (lf 70925010280529) (lf 17114816699))) (node (node (node (lf 565253) (lf 141304224751809) (lf 565253) (lf 565253)) (node (lf 102816619602099) (lf 7084333436405832597532) (lf 102816619602099) (lf 102816619602099)) (lf 14027448523) (lf 16040960235)) (node (node (lf 10182836931263069331460) (lf 3244351) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16711622839) (lf 7600923344060025405484) (lf 16711622839) (lf 16711622839)) (lf 1728659) (lf 70926084202605)) (node (node (lf 990895282853224596) (lf 3228023) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (lf 1117015867454570696) (lf 136905775538359)) (node (node (lf 1450151) (lf 8855401004873196158992) (lf 1450151) (lf 1450151)) (node (lf 11953832472922519257092) (lf 9371954913417183887446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 141302345441489) (lf 141304224719037))) (node (node (node (lf 5167620113) (lf 3318163) (lf 5167620113) (lf 5167620113)) (node (lf 103916265447603) (lf 7379562406379015110684) (lf 103916265447603) (lf 103916265447603)) (lf 62127843434569) (lf 110016824881924623227781164)) (node (node (lf 84023517546408279848181778) (lf 3359055) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12819325107) (lf 7896026214343152943150) (lf 12819325107) (lf 12819325107)) (lf 16443482261) (lf 9445818464107210014896)) (node (node (lf 14966841503) (lf 3211649) (lf 14966841503) (lf 14966841503)) (node (lf 69823216607263) (lf 8265042170506912530496) (lf 69823216607263) (lf 69823216607263)) (lf 9224371956932425629850) (lf 9372058511608756486326)) (node (node (lf 15772016813) (lf 1080949679992307736) (lf 15772016813) (lf 15772016813)) (node (lf 14362984648) (lf 1228822) (lf 14362984648) (lf 14362984648)) (lf 843843) (lf 115457138711704186634747966))) (node (node (node (lf 113261375897744) (lf 3326229) (lf 113261375897744) (lf 113261375897744)) (node (lf 1499191) (lf 9150666010240467468316) (lf 1499191) (lf 1499191)) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 48930482233365) (lf 3375457) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738221977645) (lf 6863008549512073887796) (lf 35738221977645) (lf 35738221977645)) (lf 135804250415255) (lf 16846315699)) (node (node (lf 53328528744465) (lf 1135039055815114819) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371810785588751548574) (lf 8265060189303468556360) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 6376054863) (lf 141303956283577)) (node (node (lf 130304812884133) (lf 1008906378532012056) (lf 130304812884133) (lf 130304812884133)) (lf 14564270217) (lf 16443580645) (lf 9408965512754617893054)))) (node (node (node (node (lf 90119) (lf 116061638510494949099438144) (lf 90119) (lf 90119)) (node (lf 16174686381) (lf 1135030259721961496) (lf 16174686381) (lf 16174686381)) (lf 130306155323589) (lf 8121032777)) (node (node (lf 12013723795) (lf 3227955) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 9150666011339979096094) (lf 135802505322647) (lf 135802505322647)) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 88521223397525) (lf 3309935) (lf 88521223397525) (lf 88521223397525)) (node (lf 103916399599773) (lf 8855301946572114755638) (lf 103916399599773) (lf 103916399599773)) (lf 12691900407449987498008) (lf 2023543)) (node (node (lf 1008911880453079184) (lf 7896026197850478526480) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197728433) (lf 8265105228598277226574) (lf 141300197728433) (lf 141300197728433)) (lf 106390194929471084095537232) (lf 68727732084845))) (node (node (node (lf 11074183301) (lf 141303956119745) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 7379508363183486566428) (lf 133603213631667) (lf 133603213631667)) (lf 14966989007) (lf 16846282987)) (node (node (lf 12147990677) (lf 3375425) (lf 12147990677) (lf 12147990677)) (node (lf 1116998273120780468) (lf 9150449846254446313516) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14564352149) (lf 111225898279995991730552880)) (node (node (lf 10551960982613844549654) (lf 3342711) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738356211759) (lf 9150593966940080570422) (lf 35738356211759) (lf 35738356211759)) (lf 1810635) (lf 136905775308983)) (node (node (lf 1450149) (lf 9371954874934276915216) (lf 1450149) (lf 1450149)) (node (lf 13758963909) (lf 9372081014206750490710) (lf 13758963909) (lf 13758963909)) (lf 9445746397716005191888) (lf 139104664527037))) (node (node (node (lf 9887797112474236436484) (lf 3244301) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 134702859460787) (lf 8855301932278463594524) (lf 134702859460787) (lf 134702859460787)) (lf 62127843434513) (lf 139104396091597)) (node (node (lf 100615985488019) (lf 3244369) (lf 100615985488019) (lf 100615985488019)) (node (lf 16845889723) (lf 8265042160611307880494) (lf 16845889723) (lf 16845889723)) (lf 1098999269854691476) (lf 9445818463007429755056)) (node (node (lf 18144022470673) (lf 123151745310744) (lf 18144022470673) (lf 18144022470673)) (node (lf 96114251527134608856825886) (lf 8265069192104676802624) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 6510321693) (lf 70926621139033)) (node (node (lf 128655344124076) (lf 819749693805658136) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646665) (lf 1556542) (lf 1646665) (lf 1646665)) (lf 1892581) (lf 141304358953199))) (node (node (node (lf 10035389090458612408328) (lf 3293463) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 65424633258007) (lf 9372080982320913285148) (lf 65424633258007) (lf 65424633258007)) (lf 101553901350691461164236816) (lf 62129856700463)) (node (node (lf 84628054252200188107194376) (lf 3195235) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723839311901) (lf 7379535397975390371892) (lf 68723839311901) (lf 68723839311901)) (lf 14967038103) (lf 66528306159669)) (node (node (lf 87046201075363972919820312) (lf 918813493921251344) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356260897) (lf 9371954905720602493000) (lf 35738356260897) (lf 35738356260897)) (lf 15101321423) (lf 9445854497302812360920)) (node (node (lf 12819243183) (lf 918836583665713176) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443753096) (lf 15906676901) (lf 70927023808625)))) (node (node (node (node (lf 548875) (lf 141304359002305) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (lf 990906280989769924) (lf 16175145189)) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8855446076609906966728) (lf 140203773255855)) (node (node (lf 121506840682645) (lf 3178869) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905906333) (lf 7896125297933001785398) (lf 139100905906333) (lf 139100905906333)) (lf 15101272279) (lf 113039213253971786519593046)) (node (node (lf 11611185285) (lf 8265006115321614434320) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 8855446074954330406990) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 106390194929469984315408416) (lf 68727329366077))) (node (node (node (lf 1677860873) (lf 9482770506746634698944) (lf 1677860873) (lf 1677860873)) (node (lf 1089973376486105234) (lf 9150395794262824747036) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1827023) (lf 1941613)) (node (node (lf 47830433718291) (lf 3178821) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819341499) (lf 9298059827641410191404) (lf 12819341499) (lf 12819341499)) (lf 14832836805) (lf 141303419363505)) (node (node (lf 105014166282391) (lf 3219847) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956079) (lf 9298239977124063477814) (lf 69823350956079) (lf 69823350956079)) (lf 1827019) (lf 140204310323415)) (node (node (lf 1515697) (lf 774704900767711256) (lf 1515697) (lf 1515697)) (node (lf 13490495621) (lf 9298276029010826690656) (lf 13490495621) (lf 13490495621)) (lf 9445746397715736690848) (lf 9445872513899808129212))) (node (node (node (lf 9887797121271134814212) (lf 3375377) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 103916265447573) (lf 8265042150715703230492) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 117658348609682) (lf 3359063) (lf 117658348609682) (lf 117658348609682)) (node (lf 1548349) (lf 7896134300734210031662) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 7986896947)) (node (node (lf 53328528793625) (lf 1080963973643788342) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200686117023) (lf 8855446067257749012544) (lf 140200686117023) (lf 140200686117023)) (lf 15101304989) (lf 141303956300021)) (node (node (lf 1417261) (lf 819750793317302296) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1933420) (lf 14027399365) (lf 14027399365)) (lf 1990887) (lf 140204578889919))) (node (node (node (lf 14027071633) (lf 3522841) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (lf 114912858316945) (lf 61029808201775)) (node (node (lf 10537361555) (lf 3342691) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 9371810779537410097204) (lf 68723570745373) (lf 68723570745373)) (lf 53332287348809) (lf 13724936103172250681396)) (node (node (lf 106113677910173) (lf 7084252365015470014480) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241712) (lf 8855365009061525962828) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 17114587351) (lf 9445854497302006923448)) (node (node (lf 16040583343) (lf 1144019866924613656) (lf 16040583343) (lf 16040583343)) (lf 15772278987) (lf 1892455) (lf 70927023743041)))) (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 1204357) (lf 1204357)) (node (lf 92487031319406406334308386) (lf 7084324429206577840156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1062970472298815684) (lf 16712016073)) (node (node (lf 10182728842672787832836) (lf 3309885) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362543129) (lf 8264961094718503436332) (lf 4362543129) (lf 4362543129)) (lf 8855446076609906933904) (lf 9372026984762365821102)) (node (node (lf 990879889489084564) (lf 3309941) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 9298023808194401632412) (lf 7896134305132256542774) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15101272265) (lf 113039213253971785714155574)) (node (node (lf 12282355879) (lf 8855355968876922372112) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933327044768) (lf 9372026966613175435342) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141302345474265) (lf 139105067245805))) (node (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 33538661834773) (lf 8855256896282189807644) (lf 33538661834773) (lf 33538661834773)) (lf 53331750412365) (lf 110016824881924623630630956)) (node (node (lf 47832447000599) (lf 3293509) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399648923) (lf 9371954890327439704108) (lf 103916399648923) (lf 103916399648923)) (lf 14564237461) (lf 141303419347153)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (node (lf 34638576082975) (lf 9371810782835944980538) (lf 34638576082975) (lf 34638576082975)) (lf 2056403) (lf 9372063017957968363702)) (node (node (lf 1908921) (lf 918820090991050776) (lf 1908921) (lf 1908921)) (node (lf 15503843529) (lf 9372063014101892137072) (lf 15503843529) (lf 15503843529)) (lf 942181) (lf 70927023792191))) (node (node (node (lf 13892968607) (lf 3195157) (lf 13892968607) (lf 13892968607)) (node (lf 6936804533563976614036) (lf 9298086840443081441308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53331750363153) (lf 8855504637150434525356)) (node (node (lf 18143619768341) (lf 3277145) (lf 18143619768341) (lf 18143619768341)) (node (lf 33539064504365) (lf 9371954891426951331886) (lf 33539064504365) (lf 33539064504365)) (lf 14967054551) (lf 16443662515)) (node (node (lf 53328528777241) (lf 1080976068271767619) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866527) (lf 9372026958916594040896) (lf 140200551866527) (lf 140200551866527)) (lf 16980353229) (lf 141303956299993)) (node (node (lf 12684992677) (lf 1080962874132037656) (lf 12684992677) (lf 12684992677)) (node (lf 14564335817) (lf 2097280) (lf 14564335817) (lf 14564335817)) (lf 7852630117) (lf 9445881521099734106302))) (node (node (node (lf 1543675923) (lf 3522847) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 8265042151815214858270) (lf 105015642841255) (lf 105015642841255)) (lf 132506252353743) (lf 110620845065368920025317422)) (node (node (lf 12550627475) (lf 3260781) (lf 12550627475) (lf 12550627475)) (node (lf 95509714830349899919622172) (lf 8855446060660679245876) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 48934106505241) (lf 16712114419)) (node (node (lf 123708011454623) (lf 8264843985735028801552) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421881) (lf 8855446073854818779212) (lf 106115691421881) (lf 106115691421881)) (lf 17114587295) (lf 16980599019)) (node (node (lf 4362477585) (lf 1135019264605519896) (lf 4362477585) (lf 4362477585)) (lf 59928820162629) (lf 1908967) (lf 70926889394241))))) (node (node (node (node (node (lf 155653) (lf 116061638510497148659695712) (lf 155653) (lf 155653)) (node (lf 16174686383) (lf 1144031961552699416) (lf 16174686383) (lf 16174686383)) (lf 114912724082885) (lf 1892519)) (node (node (lf 12013707411) (lf 3326241) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9371909846634584522782) (lf 135801968418967) (lf 135801968418967)) (lf 114912724066449) (lf 132507192090831)) (node (node (lf 4093911069) (lf 3244399) (lf 4093911069) (lf 4093911069)) (node (lf 106115557187741) (lf 9150422830154240180278) (lf 106115557187741) (lf 106115557187741)) (lf 66526426767385) (lf 16980549861)) (node (node (lf 1008894837821505680) (lf 6862963493724590800912) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197744817) (lf 9372026965513663807564) (lf 141300197744817) (lf 141300197744817)) (lf 53332287299617) (lf 16846250171))) (node (node (node (lf 4630683653) (lf 141304224686305) (lf 4630683653) (lf 4630683653)) (node (lf 100617462112403) (lf 9371729701549977747484) (lf 100617462112403) (lf 100617462112403)) (lf 14027448523) (lf 16846266603)) (node (node (lf 10537312403) (lf 3277119) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 7896071249239915102252) (lf 12953526453) (lf 12953526453)) (lf 14430134419) (lf 62129856946257)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 9298122883533751631926) (lf 35738356244527) (lf 35738356244527)) (lf 778333) (lf 140204444672215)) (node (node (lf 1515687) (lf 9371909838938003128336) (lf 1515687) (lf 1515687)) (node (lf 97926681079912863791333380) (lf 9150666042126304673878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709622460577) (lf 141304224653533))) (node (node (node (lf 5167751185) (lf 3350935) (lf 5167751185) (lf 5167751185)) (node (lf 101716973740181) (lf 7600923335263932383260) (lf 101716973740181) (lf 101716973740181)) (lf 44535523123217) (lf 132507057873101)) (node (node (lf 84023517546404981246148614) (lf 3539279) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 8264961095818015064110) (lf 105015911276699) (lf 105015911276699)) (lf 16443285653) (lf 8892402629997261095088)) (node (node (lf 8191210140627843104918) (lf 3244417) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 8855355995265201438784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1810525) (lf 2039929)) (node (node (lf 15772115117) (lf 963857187447488536) (lf 15772115117) (lf 15772115117)) (node (lf 15436726472) (lf 1310752) (lf 15436726472) (lf 15436726472)) (lf 843811) (lf 115457138711701987074490430))) (node (node (node (lf 13825851550) (lf 3162391) (lf 13825851550) (lf 13825851550)) (node (lf 31339772796951) (lf 9298239962830412316700) (lf 31339772796951) (lf 31339772796951)) (lf 101553901283135817486237712) (lf 62129856929839)) (node (node (lf 48932092846101) (lf 3440993) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221977629) (lf 7896026217641687826484) (lf 35738221977629) (lf 35738221977629)) (lf 16577650899) (lf 16309182643)) (node (node (lf 53330676293657) (lf 702640708586242064) (lf 53330676293657) (lf 53330676293657)) (node (lf 9371810785588751483038) (lf 8855355999663247949896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523604047) (lf 136905641107641)) (node (node (lf 1062952877965025444) (lf 1080963973643681816) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 119311039013061) (lf 15638241477) (lf 2105473)))) (node (node (node (node (lf 155655) (lf 141304359002361) (lf 155655) (lf 155655)) (node (lf 12953460881) (lf 1144037459110920216) (lf 12953460881) (lf 12953460881)) (lf 130306960662733) (lf 16175145191)) (node (node (lf 14161207443) (lf 3277107) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9372062969021915398174) (lf 135801968320663) (lf 135801968320663)) (lf 123709085524113) (lf 140203773485263)) (node (node (lf 103914654638235) (lf 3342703) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021021) (lf 9371810780636921724982) (lf 139100906021021) (lf 139100906021021)) (lf 12691900403601495359512) (lf 69827109511255)) (node (node (lf 1008911880453062800) (lf 8264961079325340647440) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197728417) (lf 8855401038958056620110) (lf 141300197728417) (lf 141300197728417)) (lf 106389051217826615441096736) (lf 70926889558125))) (node (node (node (lf 13221666949) (lf 141303419248833) (lf 13221666949) (lf 13221666949)) (node (lf 837769598330101906) (lf 7600869292068403839004) (lf 837769598330101906) (lf 837769598330101906)) (lf 16040714443) (lf 1958123)) (node (node (lf 12147925125) (lf 3408193) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 9298023798844391161900) (lf 1531963) (lf 1531963)) (lf 16443400389) (lf 141303419363565)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211743) (lf 9298167919530025418806) (lf 35738356211743) (lf 35738356211743)) (lf 2056413) (lf 140204310421719)) (node (node (lf 1515685) (lf 9372026932528314974224) (lf 1515685) (lf 1515685)) (node (lf 125907840344261) (lf 9150666047623862812768) (lf 125907840344261) (lf 125907840344261)) (lf 8302034753247350751392) (lf 9445872513900345131228))) (node (node (node (lf 9887797121270329458692) (lf 3260685) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 99517816152213) (lf 9298023790048298139676) (lf 99517816152213) (lf 99517816152213)) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 118208171532435) (lf 3260753) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824091) (lf 7896125293534955274286) (lf 12550824091) (lf 12550824091)) (lf 1098997070428668052) (lf 1990771)) (node (node (lf 35736342749213) (lf 864785690750451747) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608588390430) (lf 8265105220901695832128) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1843421) (lf 70926621122649)) (node (node (lf 15704899756) (lf 864785690750451736) (lf 15704899756) (lf 15704899756)) (node (lf 48933703852101) (lf 1605700) (lf 48933703852101) (lf 48933703852101)) (lf 1925349) (lf 141304358953183))) (node (node (node (lf 10805715081) (lf 3326231) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161687) (lf 7084324430306089467934) (lf 65425170161687) (lf 65425170161687)) (lf 114912858317001) (lf 69826438324303)) (node (node (lf 2080612379) (lf 3228003) (lf 2080612379) (lf 2080612379)) (node (lf 33538661785629) (lf 7600896326860307644468) (lf 33538661785629) (lf 33538661785629)) (lf 16577650839) (lf 68727329300533)) (node (node (lf 87046201075363972919820304) (lf 963849490866044944) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 70922862583869) (lf 9372026963314640552008) (lf 70922862583869) (lf 70922862583869)) (lf 17114603743) (lf 9445854497302812360888)) (node (node (lf 16040468655) (lf 1008908577555300376) (lf 16040468655) (lf 16040468655)) (lf 5302231115) (lf 16443547845) (lf 70927023808609)))) (node (node (node (node (lf 286739) (lf 141304358969585) (lf 286739) (lf 286739)) (node (lf 32439284441139) (lf 7084261378811794538524) (lf 32439284441139) (lf 32439284441139)) (lf 1062963875027697860) (lf 15638241481)) (node (node (lf 1220629) (lf 3195197) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8265082710607389065360) (lf 9372026984762366017742)) (node (node (lf 121508719763613) (lf 3195253) (lf 121508719763613) (lf 121508719763613)) (node (lf 7084401006900703232156) (lf 8265060179407863906358) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14564384969) (lf 113039213253971786519593014)) (node (node (lf 15369347237) (lf 9371810759746200797200) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 9150593980134220103758) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 141302345490649) (lf 114852675792889672658419804))) (node (node (node (lf 4899151881) (lf 9482770504547611443392) (lf 4899151881) (lf 4899151881)) (node (lf 1089973376620322962) (lf 9297969746852769595420) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1958095) (lf 68727060930637)) (node (node (lf 30238650343447) (lf 3195205) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559963) (lf 9371846803936382615596) (lf 105016045559963) (lf 105016045559963)) (lf 16443482329) (lf 132507191877809)) (node (node (lf 122606352326807) (lf 3391869) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823350956063) (lf 9372026953419035902006) (lf 69823350956063) (lf 69823350956063)) (lf 2056415) (lf 140204310323383)) (node (node (lf 1450121) (lf 810733698323546136) (lf 1450121) (lf 1450121)) (node (lf 13758931077) (lf 9372063005305799114848) (lf 13758931077) (lf 13758931077)) (lf 9445746396616225063072) (lf 9445872510601273245884))) (node (node (node (lf 11745353873) (lf 3457297) (lf 11745353873) (lf 11745353873)) (node (lf 134702591025301) (lf 9298059818845317169180) (lf 134702591025301) (lf 134702591025301)) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 117659959222418) (lf 3178841) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738222026797) (lf 8855401021365870575662) (lf 35738222026797) (lf 35738222026797)) (lf 65426915254295) (lf 16577896691)) (node (node (lf 35736342749201) (lf 918844280247222339) (lf 35736342749201) (lf 35736342749201)) (node (lf 105015911309487) (lf 9298167925027583557696) (lf 105015911309487) (lf 105015911309487)) (lf 1810637) (lf 136905775554777)) (node (node (lf 7315365933) (lf 1008901980485435416) (lf 7315365933) (lf 7315365933)) (node (lf 14564270277) (lf 1949806) (lf 14564270277) (lf 14564270277)) (lf 1990891) (lf 140204310388927))) (node (node (node (lf 14027202705) (lf 3375389) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 9150404802561591132190) (lf 105015777091735) (lf 105015777091735)) (lf 123709085573321) (lf 69826438094895)) (node (node (lf 12550643867) (lf 3178861) (lf 12550643867) (lf 12550643867)) (node (lf 95507501207548606221221916) (lf 7527172400960118521908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 66526963769431) (lf 13724918087124272316468)) (node (node (lf 123705863954589) (lf 7379400270195359711248) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241696) (lf 8855401037858544992332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 14967038111) (lf 9445854496202495295672)) (node (node (lf 1958063) (lf 963882476215304216) (lf 1958063) (lf 1958063)) (lf 128656686547147) (lf 7986864231) (lf 70927023611969)))) (node (node (node (node (lf 1196164) (lf 141304358772929) (lf 1196164) (lf 1196164)) (node (lf 92487031301390908245950482) (lf 7527046286976412385308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1695823) (lf 9150666052579048063176)) (node (node (lf 10182836931263069331474) (lf 3326269) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8120639513) (lf 7084387488397454164012) (lf 8120639513) (lf 8120639513)) (lf 8855446076609772716176) (lf 9372026984762097385646)) (node (node (lf 8117414157133615939732) (lf 3342709) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298010295745849426076) (lf 8265069186607118663734) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16711950553) (lf 113039213249465437307715638)) (node (node (lf 15503646887) (lf 9371864802941729341456) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 9372062995410194464846) (lf 565315) (lf 565315)) (lf 123709890961569) (lf 139105067245757))) (node (node (node (lf 5167751179) (lf 3252619) (lf 5167751179) (lf 5167751179)) (node (lf 64325524299827) (lf 9150404801462079504412) (lf 64325524299827) (lf 64325524299827)) (lf 62127843434573) (lf 110016382146554406048989228)) (node (node (lf 47832447049751) (lf 3342661) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393267) (lf 9372026947921477763116) (lf 138001394393267) (lf 138001394393267)) (lf 16443449493) (lf 141303419347121)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705583) (lf 8855355991966666555450) (lf 69823216705583) (lf 69823216705583)) (lf 1728667) (lf 9372063017957968232630)) (node (node (lf 1908873) (lf 927827290380009496) (lf 1908873) (lf 1908873)) (node (lf 15503909065) (lf 9372081028500401651824) (lf 15503909065) (lf 15503909065)) (lf 827427) (lf 70927023726655))) (node (node (node (lf 11678236816) (lf 3227925) (lf 11678236816) (lf 11678236816)) (node (lf 9002857885867424759972) (lf 8855401011470265925660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 62127843385361) (lf 9298240007368015970476)) (node (node (lf 48929945346069) (lf 3293529) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064504349) (lf 9372026949020989390894) (lf 33539064504349) (lf 33539064504349)) (lf 122610110881943) (lf 16846348531)) (node (node (lf 53328528777233) (lf 1117004865827602499) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551833775) (lf 9298276011418640646208) (lf 140200551833775) (lf 140200551833775)) (lf 14832738461) (lf 141303956299961)) (node (node (lf 15906218149) (lf 918834384642424856) (lf 15906218149) (lf 15906218149)) (lf 15638077641) (lf 7315693637) (lf 9445881521099733975230))) (node (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841239) (lf 8855355976573503766558) (lf 105015642841239) (lf 105015642841239)) (lf 123709085573265) (lf 110621361578709332567638062)) (node (node (lf 837756402579759250) (lf 3309933) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714816837451367415836) (lf 9372026952319524274228) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526426882073) (lf 16980549875)) (node (node (lf 106113677893777) (lf 8855139796094808195088) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421873) (lf 9150593979034708475980) (lf 106115691421873) (lf 106115691421873)) (lf 1843297) (lf 16980598971)) (node (node (lf 7583703057) (lf 963883575726948376) (lf 7583703057) (lf 7583703057)) (lf 5436448837) (lf 16577847527) (lf 70926621089889))))) (node (node (node (node (node (lf 286725) (lf 116061638510497148659695680) (lf 286725) (lf 286725)) (node (lf 12953460909) (lf 1080987063388209176) (lf 12953460909) (lf 12953460909)) (lf 130306155323595) (lf 8121098345)) (node (node (lf 14161191059) (lf 3162419) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9150593953745941037086) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 4093878293) (lf 3260783) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472891) (lf 7896071254737473241142) (lf 139101174472891) (lf 139101174472891)) (lf 12691900407449987498056) (lf 16980549813)) (node (node (lf 1008911880453079196) (lf 7084324422609508073488) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744801) (lf 9372062994310682837068) (lf 141300197744801) (lf 141300197744801)) (lf 70925010280481) (lf 9372081034555501134010))) (node (node (node (lf 10000343173) (lf 141303956250849) (lf 10000343173) (lf 10000343173)) (node (lf 102816485367955) (lf 6862999529118679597084) (lf 102816485367955) (lf 102816485367955)) (lf 16040730831) (lf 15906726091)) (node (node (lf 12147925139) (lf 3326271) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 8265006130714777223212) (lf 16711622837) (lf 16711622837)) (lf 14564352197) (lf 70926084202577)) (node (node (lf 34636831121431) (lf 3277175) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356244511) (lf 9371909859828724056118) (lf 35738356244511) (lf 35738356244511)) (lf 1827037) (lf 140204444672183)) (node (node (lf 1368201) (lf 8855446040869469945872) (lf 1368201) (lf 1368201)) (node (lf 11953940559313576148996) (lf 9298239994716249522262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141302345441441) (lf 141304224653501))) (node (node (node (lf 5167751197) (lf 3178765) (lf 5167751197) (lf 5167751197)) (node (lf 134702591025331) (lf 7896071240443822080028) (lf 134702591025331) (lf 134702591025331)) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 84023517546408279848181766) (lf 3178833) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 138001528610995) (lf 9371765740242601426990) (lf 138001528610995) (lf 138001528610995)) (lf 1098999269854691524) (lf 9445818464107209818288)) (node (node (lf 1318945) (lf 3277185) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856891438) (lf 9371864829330008408128) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6510321741) (lf 70926621139061)) (node (node (lf 15772115119) (lf 1008893184392282136) (lf 15772115119) (lf 15772115119)) (node (lf 15436792008) (lf 1458226) (lf 15436792008) (lf 15436792008)) (lf 942187) (lf 141304358985975))) (node (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 9372026939125384740892) (lf 34638307680279) (lf 34638307680279)) (lf 101553901350691461298487312) (lf 69826572574799)) (node (node (lf 84626873552489231146975240) (lf 3539297) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311925) (lf 8264961099116549947444) (lf 68723839311925) (lf 68723839311925)) (lf 14430134423) (lf 9224480056519836713138)) (node (node (lf 87045020344130017658339344) (lf 819734300642705424) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371810785588483047582) (lf 9371864833728054919240) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6375989279) (lf 141303956185305)) (node (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (lf 128107668971721) (lf 16443613413) (lf 70927023841393)))) (node (node (node (node (lf 548871) (lf 141304359002353) (lf 548871) (lf 548871)) (node (lf 16174817457) (lf 1117024657037197336) (lf 16174817457) (lf 16174817457)) (lf 130306960629957) (lf 16712016103)) (node (node (lf 12013756563) (lf 3309875) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7084333445201925619756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 132505178546321) (lf 140203773452495)) (node (node (lf 103914386186389) (lf 3375473) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 7527172402059630149686) (lf 139101174472877) (lf 139101174472877)) (lf 103972048137830297584074776) (lf 69827109511223)) (node (node (lf 417827) (lf 9150404794865009737744) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 9298122896727891165262) (lf 141300197695649) (lf 141300197695649)) (lf 106390194929471084095471648) (lf 70926889558077))) (node (node (node (lf 13221798021) (lf 9482770506747171700960) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376620331187) (lf 7896017197248293535772) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1695947) (lf 2056427)) (node (node (lf 810733704834072708) (lf 3522881) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638710399027) (lf 9371810775139363586092) (lf 34638710399027) (lf 34638710399027)) (lf 14161584277) (lf 132507192107217)) (node (node (lf 105014166282395) (lf 3449251) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956087) (lf 9371954895824997842998) (lf 69823350956087) (lf 69823350956087)) (lf 1810587) (lf 140204310421687)) (node (node (lf 1351817) (lf 9372062961325334003728) (lf 1351817) (lf 1351817)) (node (lf 112713432342661) (lf 9298240000213807661152) (lf 112713432342661) (lf 112713432342661)) (lf 9445746397716005191840) (lf 9445872513900345131196))) (node (node (node (lf 9887797121271134814218) (lf 3293453) (lf 9887797121271134814218) (lf 9887797121271134814218)) (node (lf 134702322573477) (lf 9371810766343270563868) (lf 134702322573477) (lf 134702322573477)) (lf 62127843418185) (lf 132507057627309)) (node (node (lf 118209782210711) (lf 3293521) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845856947) (lf 8855355985369596788782) (lf 16845856947) (lf 16845856947)) (lf 1098999269451923604) (lf 7986913395)) (node (node (lf 18144022437905) (lf 864785690951942188) (lf 18144022437905) (lf 18144022437905)) (node (lf 96114251522628260181950494) (lf 8855401031261475225664) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15101305037) (lf 113643749955258445145505848)) (node (node (lf 15704998060) (lf 918828887084204056) (lf 15704998060) (lf 15704998060)) (node (lf 12101532530700077006856) (lf 1704016) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1990885) (lf 141304358953151))) (node (node (node (lf 14026940553) (lf 3408153) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 8855247890182446678046) (lf 105015777091763) (lf 105015777091763)) (lf 123709085573325) (lf 69826438291535)) (node (node (lf 3959660571) (lf 3260771) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 8264979113515059462196) (lf 68723570810925) (lf 68723570810925)) (lf 9076798002144061571222) (lf 13724936103172250681444)) (node (node (lf 87046201075363972785569808) (lf 1008885487810838544) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 70922862583841) (lf 9372062992111659581512) (lf 70922862583841) (lf 70922862583841)) (lf 15101321375) (lf 9445854497302812229816)) (node (node (lf 1433767) (lf 918839882200645656) (lf 1433767) (lf 1433767)) (lf 13893214411) (lf 16443547813) (lf 70927023808577)))) (node (node (node (node (lf 548883) (lf 141304358969569) (lf 548883) (lf 548883)) (node (lf 63225878470707) (lf 9371657643955939688476) (lf 63225878470707) (lf 63225878470707)) (lf 1062970472298815690) (lf 16712081641)) (node (node (lf 29139004497941) (lf 3244349) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8855378520966094717072) (lf 9372026984762366017710)) (node (node (lf 121508719730837) (lf 3228021) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697964) (lf 8855355989767643299894) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16711885015) (lf 113039213253971786519461942)) (node (node (lf 12148056197) (lf 8265042144118633463824) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 9298167932724164952142) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 141302345490641) (lf 114852675792889672658419772))) (node (node (node (lf 9731907717) (lf 9482761497348356702400) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 9371756723147742019612) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 68726792233005)) (node (node (lf 47830836387863) (lf 3227973) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528627387) (lf 8855355984270085161004) (lf 138001528627387) (lf 138001528627387)) (lf 14832836757) (lf 141303419347177)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148527) (lf 9372062982216054931510) (lf 34638576148527) (lf 34638576148527)) (lf 1826971) (lf 140204310192311)) (node (node (lf 1908913) (lf 819740897712504856) (lf 1908913) (lf 1908913)) (node (lf 1026932878649892996) (lf 9372081019704308629600) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 843877) (lf 2089087))) (node (node (node (lf 13892837521) (lf 3522833) (lf 13892837521) (lf 13892837521)) (node (lf 134702859460773) (lf 8855355975473992138780) (lf 134702859460773) (lf 134702859460773)) (lf 62127843418129) (lf 9298240007368016167116)) (node (node (lf 117659959279767) (lf 3211609) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738222026781) (lf 9371909855430677545006) (lf 35738222026781) (lf 35738222026781)) (lf 12618104422856315822102) (lf 16846332147)) (node (node (lf 53328528793617) (lf 1008918473160097859) (lf 53328528793617) (lf 53328528793617)) (node (lf 105015911309471) (lf 9371954901322555981888) (lf 105015911309471) (lf 105015911309471)) (lf 2072797) (lf 136905775554745)) (node (node (lf 12685025453) (lf 819754091852234776) (lf 12685025453) (lf 12685025453)) (node (lf 15638012101) (lf 1998964) (lf 15638012101) (lf 15638012101)) (lf 133056612319460) (lf 140204310257855))) (node (node (node (lf 936845490254913672) (lf 3391773) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 135802505339063) (lf 8265006123018195828766) (lf 135802505339063) (lf 135802505339063)) (lf 132505178595529) (lf 110621361578709332567834702)) (node (node (lf 10671579283) (lf 3195245) (lf 10671579283) (lf 10671579283)) (node (lf 95509714830349899919687724) (lf 7896134304032744914996) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 53332287348761) (lf 13724936101522781798452)) (node (node (lf 106113677910161) (lf 7526974222785304559632) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288176160) (lf 9150548943038434689100) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 17114587343) (lf 8523849851)) (node (node (lf 16040452263) (lf 1008918473160097816) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 16040927463) (lf 70926889590897)))) (node (node (node (node (lf 1089541) (lf 141304224751857) (lf 1089541) (lf 1089541)) (node (lf 92487031319405306755432466) (lf 9297933718055750565916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 12322920488879407095882) (lf 1925227)) (node (node (lf 10182836929063844724740) (lf 3162431) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 7379562415175108132908) (lf 12416639157) (lf 12416639157)) (lf 1761491) (lf 9372022478413690945710)) (node (node (lf 990895282853224602) (lf 3162487) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808193998979228) (lf 8265105215404137693238) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16711885001) (lf 140204444672243)) (node (node (lf 126456052433063) (lf 7896134284241535614992) (lf 126456052433063) (lf 126456052433063)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (lf 123709890896033) (lf 139105067180221))) (node (node (node (lf 3020038149) (lf 3260675) (lf 3020038149) (lf 3020038149)) (node (lf 64324987412501) (lf 7379535384781250838556) (lf 64324987412501) (lf 64324987412501)) (lf 44535523155985) (lf 110016824881924623630434348)) (node (node (lf 84022336846697872777953286) (lf 3424585) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107355) (lf 9372062976718496792620) (lf 12685107355) (lf 12685107355)) (lf 16443482309) (lf 141303419314385)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705567) (lf 9371864826031473524794) (lf 69823216705567) (lf 69823216705567)) (lf 2056395) (lf 9150697582724241866934)) (node (node (lf 8560118009300832780424) (lf 963856087935844376) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 15503909071) (lf 9372081032898448162936) (lf 15503909071) (lf 15503909071)) (lf 876647) (lf 69827243729007))) (node (node (node (lf 13825720464) (lf 3277077) (lf 13825720464) (lf 13825720464)) (node (lf 9002857885867424759956) (lf 9371909845535072895004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 62128917192721) (lf 9298226494919463764140)) (node (node (lf 48930482233367) (lf 3342681) (lf 48930482233367) (lf 48930482233367)) (node (lf 68723570860085) (lf 9372062977818008420398) (lf 68723570860085) (lf 68723570860085)) (lf 16577667287) (lf 16577880275)) (node (node (lf 53330676293661) (lf 1080981565829988387) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551833759) (lf 9372062987713613070400) (lf 140200551833759) (lf 140200551833759)) (lf 16980353181) (lf 141303956283625)) (node (node (lf 15906349229) (lf 927841584031383576) (lf 15906349229) (lf 15906349229)) (lf 14027399305) (lf 7852564549) (lf 9445881521099197104318))) (node (node (node (lf 3422740499) (lf 3244321) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322675) (lf 9371864810638310735902) (lf 135802505322675) (lf 135802505322675)) (lf 132505178595473) (lf 110621361578709332299202606)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 9372062981116543303732) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 66526963769417) (lf 16980582645)) (node (node (lf 123705863938193) (lf 9297861653864642740240) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421857) (lf 9371954907919625748556) (lf 106115691421857) (lf 106115691421857)) (lf 70925010329681) (lf 17114816755)) (node (node (lf 11879702701) (lf 1008919572671741976) (lf 11879702701) (lf 11879702701)) (lf 6241787981) (lf 1958119) (lf 70926621089857))))))
set_option maxRecDepth 524288 in
private def p529290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134c1e289e917aa0d5c5e58c1d001a308406f80dd178a2f040398be700be07a40f7812d0226272444f411383ce180c1e281c302262f24088838f17b61ef41a7834d055a0da40e78315031a0c6c314862f04b2167c3d6438f8b520e340c641138c060f141ee83df079230945ed85a9022606341b4838f068a06fc157802b02e72f1c042801c822716a427284e901fe05cc0898651183f18bc31885428ca30f4c5e680230c06306c0e788b7055a20f41a7884b0f6e19445e9840303aa0142328c6bb093220d441986510e42175a0e1c3d3179a008c0f383dd07be180c0e981c30382306c45b883d109623e460f8bc9184a2f6c2d48c29031a03fc02883f708061264615c6bb17a530a61b4838f068a06fc1578195178e309e37085d6984b1ef41b6834c983f074c08881db03be06fc5e982530712188420185dd06321e243204c1d8852050c5ec8603078a21944e4c8391166272460dc3d3179a0e741e586030046303c5e98bdf17ae177c5f54bdf8daa179c2eb49c98852050c5ec8603078a0f4c5e683cb0c5227221abcbc3018610a40a18bd90c060f141e98bcd0792137c5e883cb09a627a45ea81f117ce01940398bc501be003443288391166303c5e9862906ae0742061c429024a030c544c06513bf07c45e540538852014a4e4cc0f17a512962ec85dd05af175c0b2c62917a5050e0b2870b08522f0c131826b04da2f1c5e582c303e201940e881430ba217541e483c5046a0f6c04884ee82cb2f0c214870b13d22f544ef8bcb13921f040b285d10baa18a4317863107920f145e983d307be0f6c1ee8bcd17a2037c06e8bc5178201cc5f3805f03d207bc0e381390fc613bc29484a5003a00ac20c81bf08062c6414c829f046505965e189df179627a45ea87c11392030c2fa842918362f7c0f381e905ae0f141e185d302ca0d3445188a5107a210449189070e3a1c5c2e386cf0da619e45eb8bc70d422a242b48c1f00be30942d2817b183a2f42612cbc3178a051406d80f7059a2f041288232983f01cc5e280df17d3144c5e84a8993be2f2c0618429183627a45ea8be900e62f1406f80db17a212f45e0416588522f0c4e489df17be079c0f482d7078a174c1e181ef179627a45ea87c10186306c3858c1f178a037c06d816506de0dac5e88bc117b62f2426d85a317d201545448a730fc60a643c18085049208ca60fc429178627244ef8bdf03ce07a416b83c31796030c60d870b13d22f54039805f02722fa42d28c1e97d31f042fa849b092a1a845f481cf055a0d3c45188a5107a210449189070e3a171c33c4be987ee1a842fa81d30c9e2f4c31086791202241441c883d11ea248c31e85bb0e390b5e4ef8bcb13d22f543e080c30852306c1e583d307b62f345e880df01ba2f145e0807300be04e45f4834f069a0ab41b481cf05ae122c0c6811117920db41578bdb178e1aec04281e50056007216bc36917962f543e085f5183a1c6c48f89291072210c42388b310d6308460782d717a60fdc0ef8499179216a41b68bda85af074c0118c0f00a22f4c16b8c2383be2f22610c00b0022032260ec70b0e8a1d2c5ed85a918412fa61ce85f5113e228c4528839107a21044598923120e1c7438b85bb0b8e1d2c33c83a117b61a841fb85a909312f7e2148bc317ce01940e8807301f22f140a280df0aea2fa24f4c429182617fc0fa862d17ce123c34c49c99786277c5e580c313922f540fa862d13d207424e4cbc30852306c006886b108624a4434883d120a228c5e5870b0cc617d43e0871d0e2e171c36686cf0da61d145eb8bc7183a272426d83db078a17445ef834d0cf20da435087ff17b6168c610c835106e1de43f149c98e1630844e485730fc614ec2774c218aea307e24f84ee983b0f244e28a0513c2172c302857b052e1f8c12387790e11306e26984d517d30f0c1ed8bd093d32f2c2148bc317ce019403980f9028a15d42bd83c307920f6c2ff8bd117aa13543e08a0493bf10a40f88be700ca019c0398125027a050c5e289e917d20f1426983cb091e0f4c1ed8bcd17a2037c0068865107222cc6078bd30c521a640e88bd506af0d6c1ab89de93d317442ff81cd03a22f540e982ad05960b0c1ad82b306ae2f1c5e4818f0da601fc0828221110e20e4423885900060fdc1fa80c71782277c06f8bd107b60f0c26c84b70a85277e4f489d30cea277a063c10500fe008406d823b0131030e2148125024e017c0398bc4801b030c00680c68e2f1c5c2e0871a98331e2437786f30bb6090460bcbd30f4e2f2260ac4c5178100b60168bc0982710d42ff83c4982317cc2fa8bd5086a0f12607c023181b0e7420185dd0749302e25c809b01ba2f42604c3d517a1301e2dd85c70c813016131826b178e1b6c601c251010a08c2600c27d011603625ffc6cf00f2022c0408bc71782063c11f826904392ff62f985f517aa10d41ea83c497f71b3c3a484d50e2d2fe61ce85df17ef0ff41d04bdd8c421a945ee4bf583ce073239ac237047a09045e38bc10dc202142eb873504612fce1db802d09952fc615f81ce97df00043018beb17db10a41e24beb87960f4c1d38bcc97d30f2423c83c697cf10a40304be5873a0e825f1c0730262017a5f0c2ad055e2f1c142808b04692f7e0f381d100a70184032807301f20512027c1d5020e000e027800300a52f762ee83fb0c71) (q (ReplayFast.packedGroup 6 0x3645e1482f905e2f6a34ac18f0d2933ae64d88588a47148c5e842c7978e0b1c5e54ce980f6026c062886510b108c61188bc699cf17d431445138a9a127c28984c899cb15541f7841099c7082c670c2050399337e1398bc698df0fec6374c85990a2f6218fc31f179133761318c3e99b7030466cc12500bd0a1e1438275037d335e31086a30c713356368807d047e1bdc62a821e8e771cec5ec47398e722f62669c51b08ea0faa657c6210d461e4431d47d388ee32ba39fc73f17b114f6297853d099d109e21383ea8f4f127c28a84c8846708cc5e347418a3e1c041bb46958da61722330cbd50d2a2f6a155c2ab037d035606a8bc287b70f6c5e7465d884e2f3a268c271050206fa18ec31d179113365ec87d317950dde2688529099907d60fa87a6824703d40e74119824614bc08c43758cc2173432e41a186ea06841bb473d84c6099c6508c3e8d631cf42e987408d2b1ac434a4cd189a613541e486038c062f6261fc26704da30fc5e34a2589461b9411840d78af615cc06b4a178a5a149c3ef85fd0fb9284e36d8708884b10945098a250662285a509c333066a284a212ca4f14460d0c50a4405880a10941fa41c5838a175a344c08f01ea08ca342c61908ee1b1434286890bad0d665e383590461299e06b8bc28feb1fbc5dd87f517591fbe40087ef1761298e53387ef14c5333e28d84750b55333644389311125332e13487149993023c0488542998f1b6c2eb4cc5908a2242661c507198322d465fc93311ad13161e684c487030e045e547d18fa22f5265ecc9b116532ee492891698af328c37a4839910e20e462b42bf85820afc2a14cb9800a000406f8127017d32de34a8bd498ab3154443483d91f220f448b86ee996b221c41c89130de932ce2f387ab04b21c22658c56d18f9324638f872f16550d661ac8232810b02141288c90995f082c3624cad8ea61b5412c87a30e1132ae2c28a0082230e34088818699531ee45d845ff8bfe2f52653c5fb0bad1dbe06f89e2845b098c136826b179608b45e3476b8ed606ec3b74c8b854e09740d887748f3f0adc3cf8c8a994b1bbc651c8b912122462650c085178d327e64d88f4993b069c1f583c68d8f153c2d58533082d1b0636381b70d81184e30985d6993720e44434c9991221bc464bc845123904be0978bc49897312c5e34c95923e24c4459488b924a222a649c9091149210642088fa99230b0c11944c5898a2f32647cc4f124132363a286ee827b322409e854299171b7431287869913180c27484330791321e0888bc48dc30c6418b80ff03a6000a124c0850dc209241184c858daa1d4c39d4c838f2608f437b4c8198ce10c41e442bd810a092411982bb057a150a432c93110c931fe21a83c898fb153c2d54c7b8bbe0e8263cc6cf0e921c4a63bc1f517a907ce5ea81f3179531d630f80c2987b1b3c61e4c7181fe044400181d517911e9e0e98c708c531a94310867683bf18a43d381df0cb119163278645039931ce00188fd109f238442748338f4e0e344194c718c5a07321c7c78d0f262f6c5e48111071d31be354846098db31b45e9484390862372636c6250bad21ae43588e1125112ee25d8bcc87ab180c26f83d498d720cc5ed4835906a2f6a621cc43179531a648488cc98cf021c04185428d5f1abc5e947558eaa2f42632c5db0b91318e2db86f48fa31f445e545e98bd22f4a630cbc904922f1a62fc6e1178d31763588bce98b718f431c81d30f120c7a624c085189121a6492886898b31614288486d908a21b23a1c74317b1315e48986f687ab0f541e345f18bca17c40df4c559262244a629c923124a2412628c7890f1a0c641c08bda988f17f4623447f88fe2f3a475c23705e920ee36785db107623ac2e44007800e00143698220989f24cc444422d810a0924158822c989b210c43540ab81562f02625c629018531263708234988f1f5434f4c45847a08ec60acc1517ad310e2dc85b70f6e1f3c33b86a717b5310606e809e984b0abc10d45bd8b7a16ec1578c24987f08c43708bd8987b1d2438c4c2580fe3092618c5830e96141a051c5bd0b760c7c18d8237055a0ac4618409d8146001404e4c3b80f6036c04e4c39855a07421c3c38717891d6e3ad8bd8986f188c3568658986b0284619c01100a130c610f8bc6985f04040b74c2d845a2f1a614c07b01410d9e1b38bca8b4f169c5e24c2584ce088215ccbc705722f2260ec247049e06fa428c36d0f1e0bda35dc3cb083a0d5e26983c283e3008c6078403117a01440a1c84510a1044e2f386bb0f421962061c1f105860742029cbc30852050c5ec860307920f1426984df09d20f2c1e983df07ba2f445e680c30226098c1ab8be7033e019c0398075178a037c0118651116622dc45c8839107a2104432884b10be30745e08c25039a07440e9805305860acc5e38bc900fe0414060800b0091309601182630baa18a45e9840303862f1c03f826701822f2c005804b009a04140e98bc90566072260ec02301be01ec4e4c101013519461e98bcd0796303c0b28c1a86af098c1ce81e703e207a40f78bcb04ce2f1c37084a503862f0403d80dd004a0e9c45988b5117220e441d8841113e235c42f850d0136027c3a282370e7608bc3db82ad05720d2c1728bc88387021400e8231005609140df41139786030c0a18bd90852180c1e484df17a2) (ReplayFast.packedGroup 6 0x169e5ed85a717a1207e40f8bda871b2f6c5e2838d17911afe5ed86bf179d1ade5ed86b717a51d4e5ed8bd90ea62f5a3d0cbdb17a61e845eb476197b62f443b08bd68eb32f6c3ac8bd88ecf2f6c3b38bd08f9f2f2c5ed87cf17b11d6e5ed875b17a11ab65ed8bd50d5a2f4a1c3cbdb070e2f2a1c0cbdb07022f2260bcc1717b530ae5ed8c2b179d31765ed8c5d17a9168e5ed8bd10b462f3a2cccbdb0b322f12274c4e917b11f365ed87cd17b113ae2758bc289bb2f4426e8bc2826b2f1409a8bc2828305045e147d797961f5c5ec413982722f1226dc4db17a1165e5ed8597179d16565ed859517a110561cf84370c6610523dac7e50dd20b4c31987b48f671f9431982d30f65132e27880950dd2132a20cc39f0c661062209c39f086e104a0bec17d178905fe0bf8bc482ef05dc5e24077886e051c03b447d88fa2f3a036c06d178911e623c8bce892312445e7448f891e2f3a037c06f179d0d8e1b18bca823f0b4c0a3811e824302541698120823b0b4c04a814702391b9e38582130dd21b9a168c32105a6084c168468f8d1e2f52345c68b17a910b62168bd48d271a4c5ea46918d222f52218c43117a910d621a8bd48847108c5e7442988522f3a215c42b179d08d611a8bc6845f08bc5e3436586ca2f2a34bc69717a91a6e34d8bd48d3f1a7c5ea469d8d3a2f5228fc51f17a11bfe37f8bd6895b2f5c2568bcc899313c41cf809509911bf637e8bd68e0b1c145eb47018e022f5a25acbd7096a2f4225fcbd7097e2f32261cbc109862f5a056c0ad1781129e5e884a7179912ce5e884b3179913065e084c117990dde27886e9073e02541bb44b1978212c45eb44af978212bc5e644ab978212ac5e844b7978212dc5e844cf812a1ba41cf84ce898f1ba41cf84f1098d0ece1d98bcc897b2f045eb84bd17a112a65eb84a917a11c1e3838bd687630ec45e644b997ae2f4425c8bcc8d631ac45ec47378e6e2f62398c73117b11c8e3918bd88e4f1c9c5ec472f8e5e2f6213ccbd904f22f0a149c70b0162084c190829286bf0d7c5e54cdf99be2f62148c70b0642084c14842958e1602c41098294853302c4190870b04260a62111c223178d08ae1158bc684ef2f6413b8bca84eb2f2c13a8bc284fb2f2c5e1827d178d0a0e5ec8283178d0a265ec828917950d561aa8bca86bb0d745e54c1998322f6a609cc1317a904de5e581371789197632e8bd4852f0c8438580b1052d0a3e058832104260a3a12dc21305a6025412d425f84260b4c374809504bd00c604a839f00610e465ed839117890e165ed838517951af65ed86bd17a507b60f68bd480e301c45e2437d97920df45e546b597aa1ad45e7407580ea2f3a1c5cbdb07162f220f5c1eb179502be0578bc0906320c45ed47098e122f5a61bcbdb17aa30dc5e9431b86362f2218cc31917910c5e18b8bc88cb319645e9465f8cbe2f4a051cbc901462f2a323c64717a519363268bd28cab19545e9464f8c9e2f4a0edc1db179107760ee8bd283b307645e941d783ae2f220f1cbc903c62f4a0f0cbd303c22f22126cbc7049a2f02128cbc7178209445eb424b97922f5c1258bc6983b2f5c60e8bc6848b2f041228bc684bb084c37482d304b91c0e3818bd686230c445e4426185a60254374826084b32f5c5e482591781094e5e0825317910c261848bc8844b08945e340a7814e2f02113c227178d04be0978bca87132f141c48bc887072f141c18bca82e305c45e24c879792321c5e0459f979e167c5e245a997b62f142d48bce8b4b2f145e785a517a101ce5e28073179d2f8e5e28bc317c62f3a068c0d11785034e0698bc28ee313c4374870b0ee10fae278839f086e0faa0e1cbc103862f1a605cbd718162f3260acc1517992fce5e686e909e22fca24dc49b179d0ede1db8bcc8bf317e45ec45fd97aa17f45ec46018c022f525f7cbd917de2f3a36acbd70daa2f62142c28517b1317e62f8bd88fab2f645e587d517a9138e5e18bd909c62f42276cbc309da2f62145cbc317960a2c5ec475597ae1d545ec44df89be2f4215dcbc905762f1a121cbc904862f1a138cbc304e22f1a13fcbd9179609fc5e342b197922f1c1588bca98c331845e04ca199422f02114c229178d30065e58bc318022f1a34cc69917a9195e32b8bd286eb0dd45e9465b8cb62f4a24cc499179d125e24b8bce87570eac5e6447188e22f3a237c46f179d11ce2398bce88db11b45e74487890e2f3a244c489179d103e5e6840f17a510265e6840917a5102e5e68bcf08162f4a206cbd3081a2f3a203cbcf080e2f4a242c485179d105e3198437082d106e1cf8633086e106a208c633073e10dc20843ad875a2f32241c483179d12062408bce83cb18cc16981e48fc31f94331870b06421f825f8cbf11791308e6118bd285872f1c1618bca81872f2c0618bc685672f241598bca8c5b18b45ea40538162014c5e745e98bd22f32014c02917990ebe1d78bcc876b0ed45e6402d805a2f322f6cbd70bda2f325fecbcd17fa2f4225dcbc109762f425f0cbd917c22f0a250ccc70bae12842674cfb8bf60f1a67cc19d037e17e414b427b8bea1f0433c426f84f609bc0df4cf783ce0172139c273050606fa67ac07d047e33bc679cceb014133c614f826099df063c03e86d1047e087226fc4df17b12116422886299db08dc11f8230850b2f0c1428bc681b3))) (q (q (ReplayFast.packedGroup 6 0x35e06b8bc2880b2f3c2028bcc8cc71f941908a16850f2f2c1438bc28c6718cc33187d297ab0e7c6694bc997da2f3a509cbd714262f1a342c7e5199d07d60fa8bd489e318cc34244378c6610dc1cf8ce4884f2f54278839f084d144e04a839f0a251e9e04a839f0f4d1d0604a839f0e8119863308bce8dc31b845e44c67978e331c5eb4c27978e309c5ec4bdb978232045ea4bd398ce2f025e2cbd7190a2f6a088cbc517b62f040888bc8845b2f241168bc0857b2f045e482bd178d09265e08bc717b209245e446458c8a2f4a0efcbdb1792077c5e94085978e2f045e5808517ad04f65ec813d179531d65e58c75178d31fe63f8bd4991332245ec46c789e218cc21b87e50d8d1e7e5e58bd317921e7c5ec4c9d8fca13c421b8cb0992333245e34c7d89e21f9421b8c7c991732445ec4c7197822f245eb8cb317a5316e21b84f1073e327215fc2bf179131465e48bd717b22f046568bda98932f046388bc4898b2f042628bd68427084c27886e905a61f94645438f978a2f041c78bce988b2f045e38c4917b1310e6218bd890672f6c5e48bd310662f120b9c17317812f466228bcc87ab2f445ec83d5179917c62f88bcc988f2f2c5ec8c4717a9312e62d8bc88fbb2f2c6288bc88b6b2f2c6258bd2828f13c40a387e5086e16d20bac175178905e60bc8bc482672f145e58133178504fe5e1813f1795032e0658bc282632f140988bc28b631f9421b81470b6116ae27887e5086e16aa2d7c7e5028e13c42d745b3828e13c43f284370b651c2e3f2870b06421f720a2c14701620c840a245ad89e2051c21b85ac8b432f6c2d08bc48b3b2f442ce8bc48b372f442cd8bda8307060c5e2481b90362f6a408c81117b51f6e3f2866306421c2c3ed47e38cc60c8438587e28fbf1f9433183210fbd1f663f286630e161f621adc35b179504ee09d8bc2825b04b45e247c997b61f245e547c797b21f1c5ed42cf859e2f1a166c2cd178d0b165e582c5178d0b2e1658bca85930b245e542b597960ad45e442b797960adc5e442c185822f22067c0cf17851cce3998bd88e5b1cb45ec47258e4a2f6228cc51917a1139e2738bc289df1c2c27880b109dd136626c8bd089cb13945ec436186c22f2a3bac4f10dd21f943ba476d8fca1c2c374876c8ee71f9438584f10ee5205e40b8bda904320845ed4827904e2f6a394c72917b11cae3958bd88ed713c4374870b0fca1daa390c72117b11c7e38f8bd88a3b14745e845218a422f4228bc51717a1300e5e38bc118062f5a36bc6d717ad1b6636c8bd68df71bec5eb476997b61da45e8475d97b21d745ed4255978209545eb424797ae091c5e3476397ae1d8c5ed475797b21d5c5eb476597ae1d945e8425797ae095c5e4424f978e093c5eb402b80562f02017c02f17991b263f28663086e1b22085cbc502162f02087cbc1021e2f22086cbc9021a2f12185c30b179104565e481151789045e5e08117179102a60548bc0901b20345ed4825904a2f6a407c80f17b51e665ed879917a51ec63f286e905a61ec23cecbc90f3a2f5a3cdcbd70f362f4a3d4cbd30f522f5a186c30d17911e8e5e48bdb0f462f5a189c31317911eae5e48bd30f562f5a089cbd717b62f4c0898bce812302445e340a5814a2f02047c08f178d020e0418bc0810f021c5e040cd819a2f0a5ffcbff178502360468bc2811302245e14081978602045e0408b9786022c5e34315862a2f2208dc095028e046a08cc09505a6051c08c428197860a045e3428d97b20a345e141f783ee2f523afcbdb0ebe2f5a013c02717810f761ee8bce87af0f5c5e6447588ea2f3a28dc51b17a1145628a8bd0891b12345e743e997a20fa45e743e187c22f421f3cbd107ce2f3a245c48b179d2f7e5e98bd717be2f6236fc6df17b11b7636e8bd88dc71b8c5e346e58dca2f1a36dcbd70db62f1a343c68717a9192e3258bd28d871f9433186330d851b063f28633086e198c36046cb8fca10dc31986ca88ef11dc5e7447b88f62f3a35ccbd30d722f3a2f1c5e317ad17be2f78bd68bcf2f5c2f38bd28ca7194c5e946498c922f4a2f0c5e117a517ae2f58bd28bcb17945e647358e6a2f622fbc5f717a91ace5ea86b317b51f463e88bda8d071a0c5ea46af97aa1abc5e744e1978613845e843d987b22f321f1c3e317a10f7e1ef8bce97d72fac5e74c0998122f321e9cbcd07a62f3a1edc3db17a127a65ea89e9179d30165e08c0517ad024e0588213012a024a1f2cbd1179e0f945e64be797ce2f3a362c6330cc610dc36247ad8fca18cc37487ac8f5f1f9416986e90c661eba346c68d17a9189e3138bd28c4b18945e9462b8c562f52311cbd50c462f4a328cbd90ca22f3a60dcbcf18362f62187c30f17910c0e1818bc887371f940a38321073520a64148bda905720ac5ed430186022f221a9c35317950e563f2832105a60e520bdc17b17890dee5e4837b1795207640e8bda903320645ed4307860e2f221c9c14706420b4c1c943978fca051c19082d3072d0e663f2832105a6051c1cc437f97922f141bf8bca830306045e24305860a2f22409c81317b520b64168bda9047208c5ed435186a22f2a0c3c1871789062e0c58bc4831306245e2418d831a2f120c2c1851789127624e8bce8927124c5e74495892a2f3a41bc83717b51f2e5ed8bd50f962f623d2cbd30f4a2f6a40ac81517b5) (ReplayFast.packedGroup 6 0x52428d885287ab0fe455083d5139a05241ff83ab10a50ffe1fc8aa107aa2a8c4c3844507562a7a1fcc3d5154627340a4843f087610e420083f907fe261c5538a9f0bd205e453684510ad214641de845901ba02d42578a9709de1cc416b445988722a7c21f8987087a2aa430c843b154e14640bf8a1b02f229b40768567042213b4094887b1162231449c84210d9211644128827155e2ab455587bf0e921e52228c9cd02922a8c21d8aa7087e261c0bc8a6d08722a7c21e8aa90c322a9428d80b709fa299c55583c90546209c3b9860287ab15c41ea8aa1080217a443c8aa1154a27340a48a9f076e1144226801b130e2a9c0bc8a6d016e034a1eac571154a27340a48343154e0eac54f84fb0b4e12e428e8aab0e8e0f525e1c9cd07fa2a845e1834307de2a9c2a7841297870ff4550898702922a8c222844b08922a7c5548aa70a9e104c20d85330a720fc402f8131026e146c2a78c7d19a2206c3568aa5155e1f041de84c717bd21e643c8aa107fa302250bcc970ded244604080d290f32a842b88aa510f22aa45f68453154e15ac2a885ab139a208427e8aaa90f315c455288790ad6244243cc571154a21e4488cbcf154d23065e68a9290f3153455285ab104e2aac27e89cc8ae321e44c385711542114448845718ae2285c54f4571918215c443c898708b611745538aa918fa2a3e4138aab0a0a273250bc3ab11820f34488c3b9153d21e643c88c187722a7c5f48aa7089a2a841a189cc90f30ee454f857110f227342828aab0a9a16ac413881715522abc02c8c130cd22a3a43ccbcb154d215e098805c889f0f2c227851b154d113e2be8343154611244c3821110aa0f242e8844f00aa073242ac9cd00e6214c01d8aa310ae2a9c2238aa90c32215428a487191c223f242bc9cd00e6214c01d854f0a3215a42d5885707560fac30a849f098e104c20d83f10f42196242bc61910ab0fac1d5485395462a7c221844115522a9c10883c5182617ec36488270b4e141455543438afa0d0c4c38163031a0fbc22d8a9f0756157420947e58dae150a374c7090d0708dc050434388e610742be83428c130fbc2aa8412879f2a7c55384850906261c0b18033031a3214035812b8152029400e40e7978e039634185d680d714c407280dd00d62154488887101ce2a9c42b88b11182214c49e88c310f22aa424f85130a9a132c09583ab153e18242828aab0e062a4c04b8a1b02fe261c22e83ce82571534298849f099615a406e8aa915422fb4322870715562a4c2828097153e286c0bf8175130e29b422b85a908ea1fac5518aaf0ace0fb43bc812b0fbe107a298c0dd154a13dc27d84fd154e2a7c555861b08222fb432288210dfe128c3b5877504f20352208caa509ee2a9c2a684fd155613ec54f80dd0756120426483770e8214c429c84a30dfe31f420880d3102e1d4c61b81330f822aba035caa9093e1ba45508bed0aae19142658aab0e0e140c5498aa7012e286c0bf898703fa115c03546e98aaa132426583ab153e14042828aa715561c0c5498097143605fc4c3845d03fa01aa073c0e901ce140428184f7153e2aac552849f0c8a2fb42aa87a7075519162ab84cb0dfd11662d4881b087a2aa2227caa7088e2aa420e8a9f07ee05240c380ff0006212c49288b7089e2a7c30c806508b21b1463b445987ee253c204802307450d0e0a48343153e2a8c1f78057089f285c1d54343954e0524220845915462aa41f7805700b2061c2ae84170c890cee1568364829301a44c3833b00762a7c0a48aa702a611045368057154505260348987067600ec54f8149154610e4550854f1962113a0a4c0690292261a19dc33b154e054c53680571546111c5e18aa886772f0c19d4149867615ac02b805914da2a3c0a48a1b0aa616c43f2881b06862aba227c6bb17b10cee554844f0a9e32c428d8a9f08862a8c2b5805707de01642d88a6d151e1ba40a4833b14362a7407a811b082612ea658c0df01c616b40408cad8ad215bc069444f95522a845f6843d089e15445518a9f0ad616b428d4c8587b62a7a640cc5d09351d3e3a788e5125e24b234ec60307811a6e34e85d10d352fb65548aa1155a18d41ba4bd997d22a925ebc7b5190d2f3e27b89cc979b0bc418f4bcb8a0227325e3cc5d0d0e1fa45574bc3842201da188c31114352f0647883a5144b238445d47e594da15ac0a486e914362aa42a9881b104e16b45578aab17d229b45128aa48dd315ac4e68a6d0292286c2a985ad029e1a8437487d1155e1f942278a9f0a3214845528a2515551f963e8898715420fbc20b80030826188c02c884d0bd219641b289090f12305c156889905f51ba62b589cd14da052450d85530b5a053c4c386a50dd22a7c2278aa107de104c02c83d5151e19a4557853d0fc91ba64e68a6d029e261c2b585190a421ba45528aab155e289605b870d0516299a50bc3fd1542104c2a7855d030d1f9635085e90cb2203440887a115562a9c3a4845918122a7a374c6a10292054c50d8aa70aa6204423e86a50b5a0dd41f784130bd2302432c853d8ba22fa41e344a189c203521cfc20b040e20da04ac6e9012a0e7c29e4321978e02541cf84a0816302c41908cf884e72f641398bc684df2f2c1378bc685a70b4c374809519e113465e384d117851a263448bc68e7b1cf45e047d3944a2f1a1acc3591795)) (q (ReplayFast.packedGroup 6 0xc441c783b9077610441e884598a3e1cfa208c51f0d610f4636f86dd0baa15dc38f87df164610b43458b210ffe1ff43fb8b07163e2c942a887b10a860c3c5f8438f87760ee422c873f0d622c8c36a86df08220e3c1e88c088923182458943d18c120f421c7c38f1036124458f438f89222c7c408838f0a9e131c1d544918a062782208c41107b511661dc84590f9e205c40c8815163e2c1c590842908be262c02c805715860cc453844598eba1d4c3ad83bb07721d0c59385d50b9e1b7462f86df08220c4422c856b105620844138b07071e0ca419a83ef0a9e2c0453880f90a8511665938b1f0b0a11642488829160e0ccc19a8ac300b629c2248cb2518d60e3411e879315ca19640c8825c88b3208c40f8b0716420ca419a8453160229c4589857901f20fbc2ad854288230ee4236847707a60e3c2ab84c6871f2c8459285cf0baa0e3c58943d187fa2c4a1e7c93d12750e3e31a865686230ee421a83cf06220f4409f8a6686230c441ea86a7071e2c84107821113c22c1c0b0898a879f0ee421a8311079d0f563ad87cf0d610f3e4ef83ce87a3037c4f043cf826e0174038838f0f9e0e1c1b3438f8d4e1b2459043118c3618643588b210d4e1f3a16fc7430e720a76151861b0ee903a631186250fbd039e098818a81cb020406a406b806a07f44e680e90ae601ac07384e317d2145c5538aab0ffa1fe43a38aa9155a1c1437e87790fb21a1c07240e7953e07f42b980350a0a2aac392876b10e61c0c37f87d915262ab43c18a9d05be0c5a035c0e903fa15cc4e6803502920f2c28a806b154e0f3c2818aab0e4a1dac1de87010dfe1bec2eb8aad17da039c095c7810fb101ae0748515025607f42b989cd006a05242d78481091612344c38593006601ac04080a9003903a64e6803503fa0524552879501d213dc27e8aa7155615b42a685af0902122c2468bed0a62164c3bc86ff0f62321a074c9cd0f2a0f2c2088aa3154a158c01a81490a3e146c1e78aab154e2a843fe829d0a8e2aa4247898702c600cc2c6885301d104ae01a81fd0a9a15642ab8aa7155a0f543fc8aab0e4a1dac381403583fa0c44408880d154e2aac01a8503139900d60a481fd0622203c4088411006a0f6c249403583fa0c444068aab139a203c55486070256239449788bf1022052401a83ce825727342088aa303fa0c444088aa70ac20524292858b02a6056c2a28a6d143603c408d812a862327340a4838f0b462a9c2088aa30ac22ab42a4858b11ca24bc45f8311155611643058035806a0f4222cc14919090e3e1888aab029227342828503153e2a9c240848b17d90c460fe8149102a205c5f68491082207f440b83cb154e27342808517078507f6208838f078a17cc3f486ab03fa2a9c1c78a9f139a14042088aa3155e15940a4894f129a145c55588351062182c14e8c5d18561e2433686890ae2176c47a88fb12622424474889908b217243a786eb0a962a4c17f83108d1307f43f486ab154e0e3c54f89cd0a02145c418855715560a7430581490f461bf425e87070ea22a4c4968097047624bc50d868911ca047429247e9871e1e5620883c28d572abc0fe8aa70fda2aac1c78a9f139a140428b458f990e063220fc93111d217221c7c14908222a8c557841f0cce2aa42c781fd154e120c2478593130e27340b1818b026e1f041c78aab0a060f6a1c7c1491856207c5568987139a058c0a4875b0ea613dc3c9838f154a045434ec49f0995163e0a4841115462abc20f86671552123c4c381fd154e1ef43ca8521826e062a20fc1fd154e2abc0a4841f0fe21fa43f68aa9155a2aac241848f0d5e261c2c98795139a157c28f84f7154a127c37f84cb17ad107e1e581fd0292107c248c3cf1399107e0fe814908222a9c5518aaf0aca2a842a383ed0922163c20f88e2892307f4553849114da054c4e644918822052462e81fd0932015434d41fd88222a8c5578565029212442908481091612345508bed1552261c1f688210cce07f455586070d56243c20fc93d1186107a290c1490922168c557841115462a7c4398667151e2aa2248caaf02921484554848b09221a743dc8be90fd51a765f4869c892305242908aa9090e12442c9855309162abc20888790f721a742b485af02ea017a34ec4110d39164e4c38593154121e60a485211552122c4394521955e104455181490cce14842408873882221562ff83c48fd710442ff83c08a432abc3f38aad0fd62aac37f84110d422a8c55786670d1e1f9c55685510fd62aac42a85210ed617f465b877b0f5a188a42ac4110a3a1dac2fe83c1093e131c5f9468f8b96173465b415d82ba0632346c68f0d1a175a2c9c0431435164647985c88a4b164c292859090a721cc45888e68f7f1e040e5479582c627323a7c74f0b1515c65558aa70d42052455787ed185620c431085db0f1218ea22cc7470d9e30ac3108c648823052421443ff926621f21fcc55b082d0f5655688c114350d0e36c87e482930ffc1a18aa70a9e0f5422783ff06862a9c4e6814908b205e442a8a6d154a0fe405b8411122111665e183d488a3153c227c3ef08250ffe1ea83fd15410d0e1ff8451139a0ffc55284f708b2261c0a483431546214c223844f155111465508451089a21e454f445988aa1124550834315450ffe2b88aa3139a052421d8449154221544c343f9939a) (ReplayFast.packedGroup 6 0xeec1dc841d06d20aa42bf87750f6e1f5438f858b0d161a8c3458791100e251449288b70ca11a2e2f382d68b171d141e585830d4e202c4a38909119a11841fe8c1486a700cc2b08267029e0eec1dc858b06a61ac4154857e8d130f74368878f0e9a1dd439f85d50b9e149435187af1771162e2b0803304ce053c2bc813706e3161c1b880df13e216062d984748aff1ac43a1861b0eea1b520a7c0330772053c1ea838584ce0204250414f87720eec2988033029e1d742b082670f9e1d0c2ea85cf0afe277c3e7875d0e8a08f436883cb033e0d841c380df070a1bd448a89191266242446b88b90a22161432843859046186c2ed85df07a60f641c2457f8b9e175403f861b0e8a08f4368818f077610741e582ad043e222444889331152240c46b891d0dea1bcc2db85b90bb6177c3c483d307b215fc0cf838506ce04dc06f8c58870b20a44158387070a196406f8585037e06444ec457f8b9e17540f381c1186e1964350867a8ac30ee4072414f877200cc35887cf01ef099c07240eb81f20b42019c3bb077200cc29885610e8a03dc0a78817104e20843a185d50b9e1b3462f818f01d615fc11e821d112222a448e86f50bb6162a2bfc3b907761584019814f102e1d0c62f86cd0b9e209c3a285310b0215fc07b815c8aff0ee41dd85610066053c40b874318be1b342e788270e8a14c4187857f085a16042a68bda8aff0ee41dd8033061e14c42b0875b01ee053c40b87430b9e317c36685d51042209c3a2857f0851182e0998a668aff0ee42c080e50afe15ac06f85a1085e2f4a2c0c23f19de2244454891d0dea176c0ef414f81ee00cc2b0875b07720eec214814f18be1d0c40a82f30622022c06e89e313ca114c1d589dc86230ecc00e42f399420576016801c829f00cc2b0875d0eb61d141dc83bb0a620c440c786d101d6053c11e821d112222a448e815d04be09740c8858113961bcc17980ab136d160627b86f3153602ac1798a3882bb275c27b8ae6829f0ee41dd80330a6215843ad842902ba053c2c0858501c6278a2c0c18f077203ac368821d111e238443085810c0f008404f458181ba15c60988a6682bb00cc2b0875b07720eec2988429047e053e0728593071a044402b858e81ef00cc2b0875b0c361d141dc83bb0a620c3c214831107960fac01c803b01ee1d0c2ea85cf18be02cc002823d0b0215c40ae838d0b0a26344f1814f00b629ca2b8c8271042181c2b88c7e8b03160441388210d2e15c4303c4510cad16060ae88290d2e15c40ef415d8c0e15e4217801d17a6020408b8593031903de298875b061e1f2c3e788170e3e205440c857102ca181c02d858117ea308c00e81d102ba03dc16846078316299c2c9c5850edd16064e984f7158915c621b85808ac30ee41dd80330a6210a418883cb0e7e1ac42ea85cf0d9a317c36f87cb01d615c42b08c0907c212dc2278593101e181c362863319c1181e2ef818f0cbe181c484888d043a08f46114607873a22e401183a68b27177c0c787cb0b02195c3c48c170e6a20e410e458187f61a9458b45618ac216042c984fd0b1a278a2c9cb2b0b1b153426345818ac21604595881110362cc4352858b8756195a2c0c4fd13c6204440d857f8756279435286568ae30f2c0598c090ac215c427e856313c515c659585638a9a132a2b0c4f709ea279a298c6d50ea61cfa26bc23f19de0084218c88f013e0e864708860803320fc00c430f8f8e1b743a14239855a0d8a019c3cb086230242b186d518be02cc2a88429006612dc2b04109911a242445c8bf881df0e745fb40b38bbe0e740128cef197a0e9a019c3b90ac6317c075818f0862302436a85df0dba1b342e785d507c210a418883cb0a3e00cc10e800511221fe450b40338d621624075818f0bbe0e7411b823d190e00cc40087f90ffa02cc110888d121222e45fb40b3855a02cc2a3831d166610dc32740eb80f201fc06a40b38aee0ab4059837f061e1f7c34981ca81672c2c29883148067162411e8c8704721ac42bf8581031e279c51e80b307420884077810910ea21dc49e893711a621bc26b80eb016e00cc53a8057131d0e862ef839d111a224448488a9117224741d086ef07ee1e242a340b380f202cc06a456388620eec1dc84588ac30ff42278b148863154421483bb0772160c21887430e7e186c2b085630eea1564261870314722b9c04b89e28ac7186c2bb8583077615843ba86ff0e021c0c59685d70d1a2b9c1f987810d4e1f7c59485310d922a6c0da820f05de0fac18b84ad056a150a2b0c583036606e41f583b10d1a1a9c3648b28886310a42c1855107760ee436e86d518be1b7c3a68b2b1916186c3ba8b2f036606e415382a907d62b9c584823f047a1fcc0168b2909821b24218842d17b6150c08780ae8aa315ac2a5c42907a2146a2a4c9091171151e2a2868b0d8214c432f45458cae0fec354878d170514c6345820b0d9105761bb8ca1046214c427b80ab12ce05744db4531961202ac1b5818c800b1b440c785df073a1bd448989191262242444388b9043a00141d3452587a6177c32b87890dde246448488b918350e3e2f3865686230eec1dc838f062211d423b865d07ba0f6c58f8b210ffa1a8c4018b23160e0aa43ba850382ca2f7a188c38f07720c442c18b1f082315ac1e8c54d0b550c461dd83b906221d5436a873e8623)))) (q (q (q (ReplayFast.packedGroup 6 0x35406e8c3f0a8a16042c38a0113da02f41ad89c68a8b037430d803907760dfc2a283b307d62f54328454586fe007c1e5835b0dfe0ecc18c85450dd703fc04d46858e8a0ee406a83bb079601ec06e809f10b624cc46b85110b0615141e945478a3e03dc00d80bb07720c3c1e580d500f6037423b83b286a70d4c1d9430f847e317c67640f7817600cc1dd83b9079603dc18786850a8e0f6c28f86928d571b4411f86f48d27162c012839d0bbe0e9c45c89091232107439f86b10d9a317c133823f0faa0d4c37b86a70ff2094a2c5c75b07aa162c39f454781760c3c1e5868501ee01ec06e854708ed1a1605d830f01ee0eec1dc841d0daa14c439f87450eaa037421483cb0b06144446d8909119a31bc345430f87760ee418786d50a6217b43a1873f0aee1a14613868d07e61e043ef8703097e32441ac4685817603dc18783bb07721b5439f87430aee14c4019801d07a630242c180dd095a1c0c25f80930d0a03ec4ec821513d90c3e60480f700660eec1dc830f0e8a1d3439f86b10f9e162e1338c5e861f02ec1878547846e08fc1208c5f084f0ae4117430f87ae30241e980bb07760ee421386cd0da21d0c39f830f054e1d7411880910a8d0c3e1dc83bb084e1b343a185770da21cfc1eb8c0901ee02ec3ba87cf1032205c187801d011e02440a284cb00ae15640c6430f87720eec21386cd0e861cfc1eb8c090eea205c40c830f017603dc368857707a601ec1e583b1184e0fcc00e8c910ab2061c2b0c0210d25109e213801c88f322c44574427981202ec07b80dd00f6109c30383b907761d0c60483d30066107443184791152099c48e86f50bb2176c297c165184d109e62f86df012614bc26540f7817600841dc83bb01ee1d0c36a80bb07961ac43a286cd084e022c11f835318120f4c2ea80790ac21bd42ed86930c16162c533469381c6161404f85110d1332fc42d458b831e15fc10f888f11c2218404f80e300ae016c42b457f855a0abc2b1cc23039d158648d88e110c2027c071857086a70e7401285df18ae0e9a07bc4270116063c046807901760eec1dc83cb14ce03dc368823f0ac230241ce80250bbe0e9c45988b9126224244438919043e1bd415687450e7e016c1a94561884e022c05d8079011a03dc1bb842700f2022c04680f701760ee453384cb0ab20f4c02b805b10ae038c2c2854d020227022a3c77503660a9c2a383b10d19151e2c186a70d92158c57d40f78772299c2bb83bb0daa14c439f87570eaa151c1ec85ed01ee175c3c087df027d151e1dd83b90daa1cfc3aa853114ce02ec019841d07960e74012856101c604cc2a3865d0d1a160c2ec85e718de04f41d34579924a22da2a3c7550aee151a2b0c561004a15dc1dd83cb0a8a151c04f813306b608542c0858713d91586380868c8a8f1f7c29684c88a8b0e7442f8909117212941d3447990c622a448e8859126224043e787d518861d3437a4477873a00942ef809f074e11662a4885e884f0ee406a41098002027a07bc61b0f961a3421387750bd902ee01983b90212092407b80ba842f161401683fd00d22fe4109c463027b04f445a40bb8852042401983bb0772085c05d87430e7e15dc3e787d50c36116410983eb08ee1dd460a44778b061a9c0d986c901ca0f4423b42138c36084c23685830d4e0ee40da81b900761b243ba80e508f2045c64385ab00d2269a23cc0af098611e222cc3b9077602ec22c4383827a23da129c0ef07fa0e0c45a413d9266232205dc2530f9e1c7c2bb86d50b9e175421480330772039409e874d0b0615142d58a0901762e822a2c4c10aaa151c30c85570a89151e2ab8546827b094c36f83b90776085c08484b70aee10bc5e9813c84a70ee435882530a3d14961bf8371826e061a09ec13d0a860ad408780fc84a70ee4358861b077610a423682530afe160c0d981b905520fac260801d07720394358861b0776085c214810900660dc423cc3b917a61a1421686a70d9211de5cf80bb140d0e0e49988c908c1094e084838104a6016c1c1447580d225ba129c1090702094a236c03907d600b21c1c2b306c10dc62bc825385660d8a10bc6dd099a1d0a109c25904a61dd2084c10918be328411880ad02e5053e17983eb007205ca084c03307760ee41e5818f029e158403f826704260f6c6048383042e0dc439f85d50b9e1b3436a87350212087a1b8c18f0e8a1d54368823d0f1e177c64c821e842f0ab410a821708da1cfc25287450eaa1e3c1b8446d93be0d4a1c1c6b10e861d143aa86cd047a1e3c2ef83718de2246448488b901dd0d4e2ea81d0842700cc2b08267029e0eec1dc841d04261cfc35885d50b9e1b3436e86d50faa1cd43c7874d0b1611b423b86890a4a0d4c1c186a301be283a1a9c3b90776053c20e80330ac2099c10986b10e7e1b3436a85d50b9e1cd43c7858b08f211d42bb835306e2062a2c5c74d0faa1edc2c186a7100a25044a28931124a240448b8c430de1084e1a980330ac2099c03f814f031e0eec1dc87450b16084c3a183630d9a1b54156823d0f1e087c44888a9123a1bca109c58b0c361d141a980330ac2099c0a783bb083a0f2c3db85770faa1c7c1b886930b061a9c355823d0eea084c0d986c913b602d453746ab8d161a8c3c88805128e24244668c6f18291a4e23a865188f2062a2c5c61b0e8a00cc2b08267029e) (ReplayFast.packedGroup 6 0x15f42c18387031906660c0807f0066098c0cc84d70066007c00283d703020664219842f086a0dd41dd846d003a0a7420086a50d8a0ffe1d589f8833300cc0c08375000a0f5c00f83bb01ba11b421a842f0866007414e84010d4a1b141d583bb053a007c019826307722dd427b84fd16f62e041d884c1014a029c2a58723104220ac5e981990bae1e1418c4375834606cc147429d8bd213045e986dd18d9066611e8546817f060400283d7003e00cc2c280df00d202fc13f8127029e01ec0808021013605a40a6c3ff10b502fe019801f000a060403480df0b0a0f2c05f814d033108a6200896a829b00cc131801f000a06041ec8229079602fc14e80df07ae049421a842f08660eac0a642df899a1e7a0a6c069029a1a9420089f912d60844362414d80d2161426085ad029a25bc3e780770422016400e820d04120dd45e9877d06c90a7603480df0b0a049c0ccc43303320a364b78057138d09e620e84610d4a10d20ccc4c10b5905362c2874d053a051c50440bf80fe037c2c2826319de08fc444888f1266238443388d710c2144461d809f08661d34081800119720e0405f814d072227c20c0c0050066098c1428181045206641be4229805a066608082de83030014019801f04f20a2c142828d045217a41eb83d904c60ee420e83cb086a04c4069801b01020d4c677888912662324450802103c633d40f080ff0b02019c03881bf033206040c3857d08d21a8435381de830306041c683010e9a160c14e8b408b0304c442b818303ce0da41c687bd068d09762ac84ca83c7008412e41e183c2078c0df425d820e33d2114c3b9083a0f2c114825d0a6115fe64380ae8a8f176c368818f055e1e4c41c821a861f0b7c643425d8bb61b441318081019633bc11f8889112224cc45488c9123a1aac37b874d0f260e3412e80ff05bf008467a425d830e060c2be806708d218d4231422984c610742c284350d4a08a4040825d19de08fc0718889111e24cc47088c910c211a40a5809c8453007401680e3045109762c280810196038c4e3856b0721094e2a785ac845301f426b4005803e0ddc1e583b9077600cc00f8005045206dc0d481b10376186c30c861504a60974613862d17f222d445b8933124a232447c82df02c90976187828f0f9e20d41c08387047a09742c280df13b10c3e04080d30102107409882170039094e2b5839106ee094c1878545810214c609880d2861f168414787cf0e721b7c26342538afa177c20e8c270c5a094c35281648453001400f803307760ee41e583eb18b600e401d830f04510e462a685ac87170e342c7430f84c602cc187828b07220e2c1c385208723153426384a3003905560c5858501be271c4f8815512dd0e2e2c280df08e90c3e0dc828f06f908a600f83eb007208a216fcc5f083a0f2c1fd86a509e22f7423087890f2615f42c2838d106e1c9c635422986ee05ca002c01f00660eec1dc800518be09fc16f857718fe1f7c296853b098d08962bb8c5f184e1a343c087de800b0f2c0198263003e1d34002823d046e02cc14e85830776089411486190c2a15442c1874d175a1a9c35486230bae1b7c39784c7176a155c3f38bb2845311b40578087098e15542a683fd16f908962c18559190e0ff40a3844f16f9007e28f801e832b1e3466b40918cfa16fc33f401f98120f841f183db00660eec1dc83cb003e0c3c62f873918fe05cc012839d0bbe0e9c45b892511f222d449988c90aee337c141827f083a0ff400e8225045202441c587df032a187c0b286a517ba119431e87890f2601a40e9838d062d065661381d1039e06540f481be871714b4267430f803e30242ef83db0066098c20e83cb01661b44187843506fa01fc1ad437d81020072187c3bb077231fc019828b04c630241ed841d0179056e2558542817b01fc36883cb031e177c1fe80ef116622d445b89311266249444388c91096088410e82ad046e08f428d80bd08ca056c3538380817b019c034837f0a41007e60485df07c20f8c1ed803304c60eec1dc841d079602f401583fd01de22cc45a88b7126224cc49288871192212c187818f0da2007c145828904ee01fc0df8221043a0ab411b823d0a360df421a815b00ce01a42c7415b88ca1b8435386a5182d007e015801b003e31fc07788b7124a212c45a893311920ff4131841d06b6004403f8279051a06fc069813100ae01a4232846300961a9c0af815b020a0e2c4b4435b831e03bc45b892511f222d449988c9116624c444383fd0442087415682af046e0d4c31086a517ba18f4232878903a601a4643831c86a705942bf430f81de22cc498889f0056006c1318c5f050a09fc13987390aee10d418780ad04650c3e3db87830fbe0c3c09281270b4e01c41c8818a861f0ab41a4836905720dac2d380710152063205ec01b181200cc13183cb0166317c05e8237048203de15c8232817b007c1e58c09073a177c1d388b91212217c01982630166317c142807b00360f8c05080bd0466041c15c40bd832e00c205dc187020e0e32019c3bb07720f2c01980bb01ee006c05e873f0daa0c3c1ed8c090d260352187c0bb07760ee405e873f18be03dc36a86cd0066006c18786b106a61d343e7826701a90d4e1e58352817b03dc05d803307760ee42a386d50a621d543a185770036007c1dc8685046e08c403e823b042a)) (q (ReplayFast.packedGroup 6 0x141dd83b9053215442984743826200bc143873980e207ac02e45518aa21ce214cc5ed011a12fc14c45518e7e09a4369818f00fa0084071810106a6088444788e110c2026a14cc0890ede1702109c561000a0d741dd83b9083a0f2c2a880250e8610bc219813f0d2a0a6410987dd07d600ec4ef88568fbb00941ce83cb07fa0e8c45a893311920d7400283b9083a186c30c87dd0afa118435385a10992128c06947dd8f3e0e1c3d088368f3f1a9c3cac74b0b062eb2109c025073a0f2c2c283fd00d2084c1d142998796009434a82988edf18942a14695873a17d431083fb0bba2f0434a4299827e0a6431284b50952034c04485428533179c09f82988eaf1a9c2c18ca88e871544012807d073a0014369818f06ba10741e587c104d21d0c1a98221111a242445c83fd07451d0e1ce85f50c4217746738695120a1cbe49288ec8c17222c45145518772020439c860b000a0eec1dc80e50dc21542305c4bd0ac30014369835d0bea0ee41e5872f18121d243a1823f0ea2158413180f319de222444889331152248446b891d0e2a144437987b70f7204cc3c4838710621684069808d09951586002835d0e5e30243a487430ea20ee41e5860b047e01f42b047518da617d43e082690e9f1c546478cee8e871cbc39fc08102b90a2e040828a8e7304fc069472f87961cbc13180b3010200141ae83b901a604fc13185df0bea10743e0805b01de22cc4988901110e18a400f81650e6b308c0e6472f800a0ee41e585df073a039403e823f004a02cc1d382691172182c484885f0e4f0404050472392662122288c58501c6144238fc55d082d1c162c280df0b5a280213cc58504f11c0636d8c028dfb0ae40e746e1835206ec14846df897e150a342c7ab071d17c601d896e8aa30fac62d81b905210a662a880d285270a4c0d282988b83022404687e50bad16fe3d587088aa3022404685d70dae12d42a1452f8f56196214ac52f07d6316c0dc82948a5f06a40dd829487e7130c2a1428b8266034a112c1dd03b206fa0adc23704820ac461640f5896e056a079c61b05461dc205fc61b0ee206e41f54005800a10a2019c0f505a1001600286d507760ee4145852f0bda309c1f980330ea61ce42bb87c7062212fc64840338b7e02fc35283b907760014019828b04fe03cc29785ed18121b042c182250aa22ec22dfc3bb000a14bc2c0c5ed0daa0a22297c033051609fc00283bb077210741e5835d01e602fc31086a507f6177460788b3116e24c4492890111f2024431e81e703a60754281c2b903910d761dd83b918fd0a2e002803307760ee421a84330a060a2c29786a706ba302405f86c10d090d7601183fd073a10d41dc83bb000a140c29786a7083a0f2c1ae858308c2232c49288b707450d761fe843507720eec00285030a5e1a9c36a8033083a0f2c3aa873906be0d7402e806708ca231c4658931124a240445b8c4301dd140e219842f086a001436a803304c60eec1dc841d079603cc3498c090bda140c20086a50be21d4c2df85810b821b362aa84168b832dd427a8b808b03107421a83b907760014079803304c60f2c36a86930a060f5c1d985808b7f1a943108401031e11842df88c71192079c49889331202221c47b86290b6e170431e81d30392305415686cc8be31a942c186c10bae18bc3ef85f08d9b01f41104693831e0ff4252868b01de188435288b3116a22dc4988933124a240444388c911f2024431484650c7a079c2e0806700d2074c0e4805d055a04c403f822081e71b543db87bd01e51a3649889008d0b160c2a58c150cfb037450345818d8a081410883750b01194630c86c50c6b06d41f545f1970a31f45d845bf812211a4230458180ba032c00e452f8daa1d4c3e7873889e3188c5ef44d7924a22dc5f2446992160ffe47088ce851318b42eb41818daa1d4c3e5873881e71d4c39c40bf800a1b541dd868a800b0014214401f8da2063c11e8c24800b007c20e83cb000a060405f80f307fe03fc21a846900f60374010809b10b6217c4998909119223ec14485db0802188435281950c721194230863d0f26019c2be81d3071a062c15c805b039111a61eb814e87ff00cc0798cdf0506317c05f8181000a0f5c1ec801f086a0a240a786a50802037423480710be213c41ff44698d4a10041d589bb13f225ac3198041139d0a261dd800501e606662f4852e81e702fc0c0800507ae0f6401982630776063c368807f03320a2413b842f086604dc234830f047a08744468909109a277c02e806700e206fc0178559003a03cc090829d08023122187c0ff061d11a601980bf033204dc21a818100fe1b440c78263083a0f2c23485db0c421a9420084d7047a1e4c0ea821d193e18ea26bc37f09ae119423080670afa062226bc18f118e23244988933110e23dc10e8237189511a60198005017e0664144827708d2060403f83d707b2007c13184d7111e23844308581047e181a2c0c433085e0f5c1dd846d053a00722a3c9df00b913de368818f043a088411b823d055a0dfc18c44d78da2063c10e8221046e08f4156837f03c20c52234c0330332060403f80bf000a0f5c00f8263077610741e580dd086a10bc21984cd053a100431086a5014a176c368818f08d2231c46489311266221c47b821d044218e411b823d055a1f72266c46d003911a6232846100ce) (ReplayFast.packedGroup 6 0x8760c7821c8437063c10d4221831e08820c0c5fd030112d63a083b0895317fc63f42bb84961b6c38484b509521e742a18c91057608ca417c23304620ab4131834690471e0c385481983ee07b40df43a587f6177401283a4901f2d645aa87fd16b920361b683469017186436546858c461a123f9c61b0ee51fc614f828e89e317f427847ed8f761c523f5c27d06b91e0631687808fcb31dc39a4799921221323c3c06900051e0663b81d08c0318040cf46b189c61ac214cc6210d460a6238dc74b0f721c6a39cc6a30ced1cbe1188235046e0ab417e4705859a150a1eac27f07a90d663f183588dcb033c0c246d98c5e074236bc22303a11a5649988f68d270e545ad467f8116034a328c72f0b9118ce42e8925112d18562ee8c0f0806075445d88710c8118262ee8c0f080622ec43886388bf3064412d456182ca277c61c454b831e0abc1338218827704ec04480d289ef179c0b2865689eb01f43f244918d1a23d223ac6150bf2175a234cc230cbd10de0c6858501c611d21f0c2630e310eee2348ce6877308ec08380a086bb04fc06843438f421d8441743218f4220ba188c2b91859001600284288127022c13e82c3046900e62f68c66800b024c190808b007200141ae83b9083a0f2c09687c119ce241449288b7181e0c42190c35d00721a943108093000a17d420e83cb064213541a183bb0d9e176c3a482f304de235446b89311266240448f89150c52158433d8c3d0dde1edc3e081e704c61e4c158838106c10eee2198321000a13541a1809306ba0eec1dc85ed18ce305421b87c107c21e043f1443786420d740498039000a13541a18c1501ba0f5c35283b90586277c0e4863314050f8606e8a0486870d7401c86a507720fec328843716e90c861ae80390d4a188404980050bea10741e58c0907f6177460788b3116e24c4492890111f218a433d863d0f82079c0e982c785860722085c27d094100e6049810b01160c44002835d0772024c085812d0f82022c21985f5077610741e583430d9e2fe445989311202247c01c874909ed00e609685f502b6022c00e80390d9e1f041f082c709221f8c19084f50cfe1a84353859b0f4a20bc3a284f78e2a098c06a44f582ca2fd40ee80308923059437182cf0bae073c11982350bd60b4c61143218116007401c815b07c20c84163437184c61282190c03902ca0c82163c0e5005613420adc16503d207640e6412d827e3002085c093000a0d742fa83b90796042c60484d5025a1d242488c79187a1ee43e08263058e056c26084d50ab2153427a838706e113d606e8caa82b710cc2178c9109ea01ec06e826f02b6235c499885b0c0d13d6219842f19220572248c74909aa24a447088dd04de0bca163c6250dc60b1c3cc82c58f921e1a137c0dd0a1904b6002810b181217a41eb83d9086610bc049835d07760ee4633862509aa1c1425f86db09aa3244256801d0a8600b401780dd025a1f043f18a04825b04b416282350e7209ba085c093000a042c13685b4886308dc509410b800a0d742fa83cb021613541a18bf9192a30f21adc931123d0d0e04983bb04f1042e1fe8433085e024c002835d0bea0eec20e83cb07c609e43678bf9116622d449889331202247c44f88c90b6a05943e087150e8a1d1c085852d0f4a166c3f1882f10621a841b4809108ca079c03381d100ba0ab40928348821709e40b285b507fa113c08583430a76133a1a1c16519220074190c3210bd600c219dc0db0135042e6508173021602b411982cd059e03d2085cca10f821b8c37287e30a860b340e8805b14fe03f4093810a84f31b6c34542139926241a049c00504260f2c1ae807f04d6024c1a18c0909aa1884369818f0bea0ee420e840109ea277c1ad8c3d124e24844848933120e233444486290ac209e411087b7070e04dc19d435b880210bc26a83430d9a305406e89f48687008c34a40b39846072a049c005042609ac03f86d3031e0d742fa8093181213540598c3d124224cc444822106a60014109826b0166024c60486d300fe063c26a835d0bea30f449089331112087411e83cb0e9224a447088dd052a0c3c11082ad046e10cc1bf84f7062a305c326876b0a961e7a14ac58501be143a059c0050426024c60484d5086609ac1ae83bb077202cc3e08293164e1a2c36b87e28167024c2178433077602ca05ec18f08620872059c1650d16277c0e882c9097e0d0a049c005042609ac1dd83b907fa024c26a82950921024e1fe8433000a084c135835d077610741e580b301261f0414986930dae1f8c3048b1881270eec002835d0426107405984bd07c6059434587e913be1b640ee81d100620b24049801c816709ac03f86d3079602cc2ef835b01791fa64ef816503991f9e498889e8e0b12fc3824547826e151a3f2c18f0476040c10e876f99d602622b0c5f50d4e0a663dc867685171e0c3f14213800a0d741dd83b9083a0f2c2b0821318120f641eb829908021dbc27a89df05161706098801b0e860362145c28b026210043528433085e17b420e84ad097e215c0338465119224cc00e88490112170402785430f021e143eec37f06c913d635286d30bea1f041348ce7120a242c49288e11246233c38e871509ea11823b7c299080215841098c09079609e4465892510ba305403e85518042038c4e44299886610bc2b082131812))) (q (q (ReplayFast.packedGroup 6 0x2a961ae84c309620f0c0428c1504d613bc299857500a6104c03284c507fa2c3c14989de94470d7451184bc91730acc45c4aa38d4619e2550c78919ae1e8a511c9d714462a3e1ae8c150046100c04286d30bba0e746098621151d288e0b2835d1446180c5ef4a2386ba30540118357010a1b4c1ae85e70f560594611865f07ee305460883c50fd2073c1e185d304d2127c2618a23098a101c02984eb057d2a7e2e883c4953b0fdc234431d855a0c721b1c37b05460d8a511cc710e8a288c38c42f78f2608f43168c77137607540e882af00ca04c4075836b0f060bdc34f88930bfa326c4444a979082249a2bfc0810afd234e31681d711a50d761ae8c12926b0acc49a4a938c5a07cc6234a718806008c1d4435d86ba18842ed80850da229c41ce840300462a3e47d818f083e29d62f983c49393176c4e488f894e300b41ae801d0e7e0f141e1808700a6172c30184bb076e13bc2aa8a6f8a66105a536c2a507290d761ae8c12947b17d44ef83c31473134c44e49cd80f202041338220901b1ef440649bb93be04fc032483d989e248461e435d810a20f411e86d1078a0f0c2f9860309a628e42ef89bb0102238c3a486f512260d6c64d89cd1112098c1ae49bb8046177c3688053116e0ff44dd888c94731b4425d873f0e9222dc1358c4f12421c62512c555098d072e15981ca907b308c0b280850da21fa41e283c306a62fd42e585f30c06134c13487c10e3a249c490892b0a92313c43e8221069e01e403f8125003a238c02f802d0e8201cc41e89a694371b341db412f825e03f2162c2b70589285e06f80c093cf1f4434d49c9997622d226bc4d711f1243e016890e87c3135c465411789a60f82087c10f022e150a4a2c715124221bc37a48fb91660ea241ec7470f760dbc41e8719024a24ac032887d03ce0d1a3f6c7470fd920f63a387bb06de251438a4085907a1c0447d808504e20f141e185fb019e05cc013802b037e24ee0f48064810b20f436d80851392279c4eb893b182a1c0447d8251052e0a8c1e285cb0bfe284c31087890c2a13140294a158b52126a4eecca10db6094407b493b897a20f64e48c130c4228544eb86cf0e92279c3c981d5127600b44ee85db076e0fdc41e8640927707543c985db127528564e489e703aa1e4c60986210bb612ec49dc023080624ea4f3c8c10ba60f12460cca11181272665089c90e02094460a86db04c6008c11989e713da021416787c1142a0d5c50b84c507fa286c3a287171447249c2a483a294371f042f38a130f421d2c3ed8b6e942f272412886db0986328411982cf059a101c02983c309ce13ac2a14a15939212f24f6c5e70bfe188c63349e793921b6c4f2c6030d15272665089c902b9278613e82349393275c4e4835713c21d04459835b182630442da87c118f127864eb89c902ca008c4678c1313c216d2499c7490d9e08cc11a823704c61bd44998c3c93c317d43a483570d9e177c3e08c79124e24842a4886f07521bbc1fb87890f1e30ac32b89dd8b960f124e4c9d70d9e177c60989dd0b6a238c1fe85f500460f0c26989c893bb014c47149db8e8a1c5a4ecc3fd0751275e30183c493a7176c3a6878d0ddd273e2ed878d0d4618ea4e6c3571879272e64a87149393227449389bb8a920ea24dbcc611942317c07b49a79856077a4c7c12706de0d324c5c5e70ea6261e3d08a1292d7155c3d8496998ee1a7a4b3c5fd120d101e0b2840707e9253e0938a1500aa288a4a6c3f700a1251e45983a6928b24ac43e8348927b04c4068493b923e190249cc5df00460ea445e85490286246437a86ef05de0bc402849378e321c4c13187b70f721f041c3813305860d8a49ac62d03e60742499c86f124124c62ef83a919461bda497c7b90e25247e48f88f8925b21ec48e492582862472491c84b123f15e41d449178b462456615849a92232fd40e782ad068d243e2f4840b076d24261d38cc10a19241e63b8698920318b406148fb833a0f122f7c5ef0bc6206247bc7930ddd23ce122824d037d09fe13f82c3188923c647c863c91df152448c857911f21e4c60386f691db328414284e301a923a6098805e91cf16a464048e58c06137c1e048e389c20f0a470c3fb0f3b0f343ce48dd8c461ab43e88cb68f6b07cc03147af8f6a14b43d748d999421dd415182450461234e0f681cc919f0ae4466cc23118705940e748c198c203da45fc7930c291a5e3e5869691531b4411e88a89177059445c4853981e188451288529173277c0e848b780fe09ac10e48b58da2320a458c78918d522be07c814491531e3c37848a790f622f244fc8410c7922763e0826d0e39225632d865703a61e2417e4891989e2226134801e910f0bec17f82ad046e08ca442c02311070ff41d1487d9152229a43dc8a9113921e6454888490ef238444145c99212172200cc909003121d6484890690e7249446c485d924a2172438c925124521be499891490cf24cc45a48639266225242dc93310b52186458887a90af24dc49a45c991de1722429c8f10b9121363018849878e00141e440bd80fa02f241fc07b1815203e40788368e3717d438d458b84c6162a41cc18f19a9003e0078bee853317d414c47ff80fe152a0cac5db03291fbe3ff87ee8f3b0e7463d43a7873a0e9a1d1c39d0745087e0c7821e87530e741d44741879a2fe210cc18f0431) (ReplayFast.packedGroup 6 0x216442d83a106b6235c48d892f0a161bd460c85850bb6177c5d946018d421aa44f344f5810a025c4eb83c3078a174460982410d9e134c608800101b6040c03d8021013221641ad889d0185000606d807b116e09ac44784f5189a000406241f783ee1802435c6210f7a2a8a281c1d30a051f863b085228eab01bc03a84d08a6b21ac06445178fc214d43ed40978eaa025c57380851826275c1e283c31822172c2698a530a2e2aac53185a900e612541fb8bcf04961e8c509849f0aaa300a531c4d30f8202141fd8bcf04961e8c5314aab8a2e0f142e889d718222b9c5558c128a2f294c1e184d3078a172c4eb8c1115ce304c3e08755012e021428b8c17122a0ff45e7824b14c7284c24f876109920f34293852d0aaa1f8c5b3451794a60f142e583c313ae304c3aa809715ce02145b5807314c6092c3d58a13093e144c28b84c9081a1252531c08515ce304c4eb83c50ba2298a5b5c5d10b961f04531824b0f56284c24f85130a2e13241e685830cc62daa529cc1314a618841e184d3078a17444eb8c110eaa021404b8ae70806040415c81cf03a62f1c029808b179e03da555c755012e177420182b9039e07440e981e70921294e1e183c513ae30446098755012e2b9c5558a52980713243b04a53982e172c4d380850202134c1fe8bcf0496284c24f85130ec20f342c284c90ab2294a5e7c7c1010a00942ef86cf075222cc1ad8c79113a238a555c3c3078a17ec2e985cb13ae304c5e78aaa8427084c1a54a8f97ea2444109c2130cf1124631086a30f7a18f424886788eab2a3c4eb46e98daa040404d80e30eaa1ba2600cc7717f718b40e64a8f95ce09a43698c11010a01f40c78097073a304c1e187c109a61c744938921189e2f5c547835297ef0d4c10f4bf3847e177c03e80250142217c2a483a908062aba5f7c5db0f1a160c3a686410a0e210c47e4bed8f761d2c38b4be582622db25edc085004202825ecc2b90f012f5e369826904411e1e08081f508021e1a5eac2ad0f012f2e1ad811781a6045c0684b0f961e235a5b6cc7700c92c0630b86c895fb2df443f4aaf80fa1b4411f835315530284675821e942b1a843518a14952f2c0454b819481ef1b6c07b493386b61c7238dcc2302ca197a36cc5530b591b1e2a182bf0db1025e5e5809717c62f2c04b81310786139c27588e309a60f142fd85d30ba2172c6098ae713ae1f0460880850e36188435284010d8e24cc03287a31552079c13d890510e21c7438b86d30e8a092c38446c78d4a1f0436087e10eae1b1c5c2471b8e36305c611865f039e103c20482be9553098c1348aae8e371f04531874b0b061f8425f85ab0eae2ed436481b30ee5025e0298bcf17960f0c26983c50ba2172c4eb8c1118262b9c04286a5012e1c6c20084b90c42176c367889d124e21d4420827b0c7a28460e98bf48e3703741c686a50c4209b43e0871b0f46284444e87170da62bf2508c26d124e24a443a8c4d04f600340f3812500c91c6e20086a50c4209b43e085db14222fec3c48927108218e204bcc130d4a275c573826d0786134c1e285fb0c0a1f0404286c10e36136c3f0809717362db422289ac9423037413687c117f62aa40338a10979f0f142e889d718262b9c61181cf055a2a9415c4afd8e8a092c5094aa981ba008403d8aa917f61d2449389290f32313442183a1018a09bc04f809b0016113411b80ff009a074c18f4a638e8e1d4461186fc942309b44948c4d19b2003204bc6a715ce09b43e0808500e21b2459a8b9b16da0a5c2208389053e0a8c5d88b5b15fa28440bf809714c51c6e06e858315861c6a5e5c3c309a60f142e985cb18262b9c4eb8c11010a2f2c47180e317aa02142e584d31796238c07187c1004204045e788ce97ab008408087c112662f3c04580f7849603da5e7c07d0da609a404d871d179b0d6c42c49338bb61d243a8808b057224ca554c74915512abe045824b04612aae47184d3010a2abc555808b0d9e1eac1258a1304620a8c3b94bcb8f82049c06d826d001a3134494889d0e2e1b3c36987450496284c3d1871b09712f1e352806916452f0e369841e978301ec19d42b787021f2415b8364977317a41db85550812150a07ec10d01f924562d4807312292c4e01083b707ee026c5898050976717442e58c2b0816195a5bec85d01352dbe36d8232964b176c31c4b238bba100c639863c962b00841db83f70006026c589c85d10952c3e42d809a961b038c2718a66960f308c3f44b018e8e1b3c3894aa9955231e2573c3c50ba222e2572c5dd09712b0e3a58aa893c3022c4f04aaf89a61ee42fa80850da62aac471826b0e3a248462788b719de08dc3d585170e112aae2fa85870e96038c4978aa99252210c28547b5826e1ed21cbc39703660e62553c9df00c52a963e0826918221b4c03f8221189e0f0c49084d30e392a3e2ee86210b9125a631689689447188c3568cb686bb127c277408586ba021425e4a17826e018a403cc8f0e391e6e0928a17026d021604289d68d7b1af432c4085810a2a9404080ad003902161e183c50bf618142e985cb182630441ab808506ba288c55284eb151e0204369815b1376007415782690f82009c015871d037e24ac1ad887d12821e6c384876305520a8c1b687e116191e6e3e087890f421e6c37f874b0fb20db44068b9d0cd6201a497c74b125d)) (q (ReplayFast.packedGroup 6 0x217c3cc800307ee0fd436fc4ad0dbd10e60ad8165039a19640f786b7037d05260ad817b0db6059401c8247049e179c2218227055a059c04b8085020e05240e082f500ca018444c806702e205dc3cc8a43148a10e40014443810a01ec04b8107004205ec25c883f01ba334442c8b1516262194033800b19b5089e00d8029016208d20a4c24f048e05940ad85e7029207340e78659072a07bc11386b7003a00a40df42ff82ca05ec04b8085020e0bdc27a8599125e00e436d815b0042179c17f836d0f421ed4123824f1266110c00e80290162239c397493382ca041c0e7865f143e0b34207812085ff05ec04b8085020e008447382fe925f025c15789328b3313d404b8085020e00840bd85e7046e08ec3da87890f420db42cc47b582f60214509883f0e8a21641ad89d70cab1f0413683570e2d16660b2817b012e021411d80390db608dc0ad84f505ee041c2cc81dd0886007466e8233110e08c401482ad0382224c03280b10fce049466f87c10691110e04b8085020e05ec2f3801b011e0edc25f864f0caa04845328a5b088629522ccc23b046e05940e681ef0f69059e042807b012e041c010806906d6036c0938afd02cd13d617b817b0bce26ec0ad89df14a6021403d8097020e01a406d892f16290be6045823085ef025c042810702f6179c0e989e702ca0bdc174836d0f42196432f840f0246296c52a89d708821f04530881b14d50bde2cc81d302ca279c042817b0bce0bdc3c4865f13ae0be4045894e85f301f40e782ad0f822f5c1348c4f1142244217bc4f5012e074c0b281cf055a279c042810705f2225c42e82f7154623be04b8085020e01f45ed42f789ea025c042810703a605940e782ad05f2224c64d89e717ea05ec17b807d17ae275a2ccc4f5012e074c0b281cf055a279c042810702f6179c43d88ef06da1e8432f8933081e102416781230b3123be042809713ce13d443d81d302ca073c156815b020e05ec2f388ef0f12196432f840f0812048c48a8933059e16662cc894f876a0072499caa513ad2456364860d078923be042809709ea074c0b281cf055a041c010817b05f2239e473889690f701ec083802100d20dac06d812702ce053404c44f5812e074c0b281cd03de279c5fa817b010a08dc11d82ef05c60bdc27a88e90f6b05942f387b513161e843e0826d142619643b18815052e2ce23dac10700421ef435384b9107e160c42d8943101113d6042809702f6279c0e9816517ea073411d82ef05c60bdc11b81070bce01b43da84f50b8e21ec4c587a10f82284c32c8761102a20a406e89f291cf217441f487b82f6021425c80dd0b0633444eb8ac314591ed604b816502f6021411d80390db608dc0ad81d30bce022c00e8231005e134430683b50cb513d60b280390be60084109c21302ca179c4c587a10f8209b432c86a1151d084e03d81cf055a2fd43de86a70cf22a3c1098905016a2df217bc15b020e046403482f712fe25cc1cb87a085ef01dc0dc8029003a0e4c4a7808a82f7025c042824102f60bdc01285db0806075447783a885ef025c27a891500e621ec3da8bd502f60754042824111ce214444b885d0042041c61482f690f7025c0bd87930c42176c48a81d509ea01cc50a863b11fe21ec47a868d010a09040838933012e0214083802111f22174120850a922b05ec04b879309ea02141208021020e075448a8bd505fa2f9444b807b147321740504915810a025c27a817b0f26176c48a81d50802041c12086210d4a190447a88ff0d1a21ec499c2fd05fe0c9413d89d6922b07542008137122a213c47e864313be18063528600922b013c0338aa68457211448e417b89ea08ac0bd8097122a02146098107004a1e3c03982410b4a0db45f9816515462f8c0e9807b05fe18ce31980a08b4b04dc553417b922a01cc04b808517c6102c083849500be16940bd8175026e03741b689b88457304c1158a63010a177c012809704820ff408383a9116622f41ad8845014201ec555422b982608ac04b8085020e008453184f504822abc51c813100be019c573808b01a2098c14287c101160084050801101a6034402484d3050a211c60886cf126528e60428a63012e041c010824100f6028442c835b13ae0f0c60886cf1471048e09181209457061c02a818c8457025c0e98165010a041c01085e914c62abc11587890f1e197c1da8a2a96d701ec48dc859014108ae0428a63012e041c0108aaf03a605940e7815b0bd213d448d813101160074014802f04552b9e42c835b1557275c1e188e318221f042698c788457022c068822b194e134248dc097010a09040e98165020e00840e6807b014221641d0835b12362aac37b86cf13ad2aae2dd8a2d947a275a515c08503a6025c0b281cf059a0b3c08385e909ea09041db840f0812048400e85999922089c2cc8a2d145611045184aa3839e0ab4083802105f2224c44b87e710ba028403c807b02620344131828515131f044884a6389ea294e09b8a888a17028403d850a93cf074c3f442f798ee18b417b8061039a022c03a81e5113700bc00e44938c42021408182ff1132226c4208877195e190431d83f70d42125c24980670afa168c071816e925f0184014807681d71e0c075450b814201e403e87ea89eb13d404b80850206090460989d7078a0f0c4718c110d9e134c3a480e3013a) (ReplayFast.packedGroup 6 0x1a3464d886b072e1b6c045801d005e079401a839305420a94118439785ee025c1b5808900de0754042802102f601f411d817102ce0c8c2dd8897092621743c486e8867704641b581d511260c8c045801d005e079419d435782320dac0ea8067009e1e6444c832301160074017829f06770ed450e432384760abc17a42f7816226ea16ac07b0476152a058c08900a5023e14f89b28113025c037808f011231dc3168be500c2073410481e5035e01da044c08f011201bc04280970d4a0b54030805f03d204c41b5811900d202c44ba897d12e625e4220882d12f50b5604b806f0802021404486a50c42023c0ea8067009e2c8c423884f0d1a326c47e863d0b76059c045801d005e0a7c4eb806f0d4a188413d8a9f17e90a7e10481e482cf01f411d82af043d023e609808f00ce025c037840101121a940ea805f00c204940f389d70c421f0413d826d1206243434a887d0c7e0d3416c834e811f01bc35286210112100404b81d5010a00840bd804f1646211c425884f0bda326c42e88fd0c7e18f43c485bd011e1ed20a4c6d3116d02264ef8149137601bc20080888293019c0348a168113021403d809700de0084027884b00ca217419d813680df304c04b8085020e0524044817b0bce025c0428021137605945f1836b02ce30ac3d08113071e074c0ee83f7081601bc48b849b19b2038c2be816b10fe220442e87991866026a037cbe313760dac033806f0062000c42387991936226414f86d50ea62f844758708853f26ec0b88213811600720b8c07d055e2f5a0b3c097010a02240a48be3023226ec1b5815b02ca05ec3de839902ce290c5228a4f17be1aec3998a4682cf1f041b583990a2e293a0a4c08900a5031e2dc83a88113022460940b1812e0dac042810305ed023e11b8c288113031c042808902f6179c04b814902b6023c045816701620dac1b6813100da1e8403281ef02e2084c14f824f0062007214fc6db0466284c0e08761079a2a52109c6db046e0b9c1198a1303821d841e68ab282e31e840b285e703a60ba417181cf0cb2197c16686b7183a05c20b3c097010a041c02f8131023201a44ba83cd11c502c60a4808f011602140448025018e0ff40ad817b0db600dc098806d00ca275c1e288e30c0a079c3e085fb079a30741d1882f10fa22f201bc077006e0072047c097010a022401280c707fa041c0bd814902ce023c1b680b1042608dc614885910be21943f3879900c2017c0f38125053e275c3e0826d069d0a7e042810707fa009416a832300a20d5c61042138f42021403d85e71316284c3a2876101ba19545e6809a816305ec04b836d0f420214083815b02ca179c033806d016230a442f87990006074c17481cf0cb2197c16686b702e207340f78c1c82e3041c51a8555024102c60bd809706da1e8404281070bce08dc171898b1426000c3a2884706b61952047c167012e02140448025018e0ff408389d7078630443e0826d011e134c09280b100c2079c1a688a3114a21a4438857910ea1e646108a3d009616ec2e380ef088a1a02058c17102ee05e45218a4508822922047c167012e02140448025018e041c0ad8165029205ec2f3806500be079c0f7806700da023c15681c101622dac3f382130f42196435b8c1d053d02c604b80850112031c0b2814902f608dc05887e704260a7e4c587c104da2442109c7e7012e203413689d6816308dc01283fd020e059445983a90b6e16e4109408f810a01ec04b8089004a0ff40838165039e074c001884b10ba1a0c04b8085018e041c0b281cf03ba056c0bd81490db6179c119822f011e1a2c05882a10546284c3d087a902420a7a0b3c08500f6025c04480c7020e056c0a4817b02320dac06d887b046e059c17bc397053d052604b80850112031c0a48097055e021403e8438829308ec03e8107004a246a063c9bb0112025c04287e90b6a22ec4ef81d3055a0ff40838149108e216400180c700ce285a0b3c0250bce1e8404d8a1310b61d143b088d7079a14420a4c097010a08ec03d8c9b043e1b4c4eb408982f6179c04b84f502ca056c0a480890072022c00e8029005e059c1b5836d02621e840328443044d059e0a4808901160074017802902ca05ec01c815b09ea179c04b808502ce1e24113824705ee04c4032844383de307430682ff876a195a17bc107023201a403b839312e50a7e35389151495059e0a4808901160074017802902ca05ec01c86db02b613d417b8097010a041c2f388871132218c3cc894302ce1e841138247053e04c4032805f03de019c60e80030c1a0fdc32b429f820e04641c98a4c844f022c36d8a130462183c26841678f7a1a9c404858309710226042809702f613d40a4816705ee041c2f3807d055e089c17e82f50f120dac098806500be019c17f84430bf2070414f82a701a2006c04484bf162a048425c8a3f0a0a2902221c13100be019c04b82af010a01f40b2810702f6179c32f83f70006211c21cc9d719362f5a17fc085020e0bfc0e08aeb15da289c220817f15dd0bfe0b281070cbe28642078122844f225c42e88ee82cf056c0b2823704761b6c01c808b003a08c4014802f0bf613420a4c15b02ca13d417b8097010a041c010817b0bce059c2cc892f0db600e417f87890f6a091c12784430052089c16782cd02920db421c81c100ca018409c8067107e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5841e481330e4a1cac002817513fe281c4f18a0d04ce199c0f9869a82eb02e40b083c902661c9428f87450796037c368850711aa235c64d886f02ea20cc11e87ff0de60e1c45841758da2176c45a86ef071a22c205cc161079204cc39287290e561c8430d851f0e8a0f2c2c1877511b206cc0dc82a7055201fc1f583b10a0e235443282890d921a9c5038bb1165205d406f80b90f7a1e6c0c34175940e2bec06f823d190d0586099851f0ad20f4428f8133079215a42be87250e56186c2368745079620ac0b0803b07d605d426085ad02f205fc05782370a0e05cc46a86d100fe326c10e821f04ce08e20bac61b0a3e058401d83eb098207820b0c1330ad20f24394851f0e8a0f2c0b081750b4207862be851f0e8a0f2c0f081fb99861d020f0c8271056208409985690e4a1ca43958721000a07841d685d707e2105c14e41e183c210040f58bd303f6173434786a517062e145a28b170f260cbc16241fb8c5e175a0f5c63107e907862f4829d0c4e195a0bac0df052a16b446d852b0a9e15243a0806904520a720b0c1330ad2147c1c8882b026615f41e487250e561c8428f8745079616840b08183190e127c0558507098e08c446a86d100fe2f4464d821f0ffe08e20b0c1330ad215f41e4861b0a3e11b43a283cb02a202bc11b850711aa326c0b986d100fe0874133813682a31b640ba4133800a12a430d851f02c204cc0fd884d02a21a9c3f987b903661b245d4856d0fb214b42d541518a3e186c01d88490c0a17442e5884d026620844158817104e05445a88ba9140a2eac21e86a50cd62de432c8ad70a9e01546588a8502fe1ce452f8b2705d60a8c0f04151904e20ac410803b0c36199c33a87c1174e2d3c5018ad503d60154541873902a22c840bf82a301e60d5452e81bf05d6095c18c41fb8876205c4138b91171a19a4569884d0f82277a0b0c1330a3e186c14383eb036a06e4254884d017e1dcc410882b102e209c229899f13fa1cbc5c78b4917221ddc14d816103f61f041bc88ad10ae1c0c3cb82e715ed114e2908b4f1752268c50181610f821692143c28708a6117c25444978a9e105a22fc5ed0266147c30d884d1092174422f87f31042209c1d584968a43112c33389a4892f195c35289a3087e2dd222fc1b30ec61b2435387b913462ea421f8c9d16e9114e14381330afa147c30d8745079612a442687710ed60a9c41088270a0e1b3c2fa88d511b60d6c38986670cda2be45d3895f12c21bb42e44287933e12a4099851f0c3610ec4138b8d08ae0a1a21dc6a7171a1b240d9877310990a1e1d58b70826710ec002851f092e160c2c2861b08a62e3440a881f10522e445a4845f07d60eac5b88455133e0844426861b0a3e0fac1d883ab000a2e3c14384a90e5e1f0409942878766186c60a877101e60a9c58d875d15ed04ce4fe80dd0266212453385d1050e077432f445f807612a43ca884c88a7147c30d845308be2dc44cf83ab00760faa21dc4970a3e186c223843b0a420fac3da83ab16e91ed6254884d0a3e125c21d861b0a420fac2c188150f6a19d43e083ab13be2b323dac3ab16f1148624b84470892147c2c18585007612a442689a3102a20a429087c113491d76173822d0afd125e24b851f0e8a0f2c28388d506b6280407180dd079212a43da81310eb9125e0028b8b100e0f6401d84971342112c5cf48078c36147c236880705462c7c42680e504d605ca403c61b0a3e0fac60a877110991ed62fa87170e321f04369812c8f53099c00f44979402147c30d83eb007612a442689a1092e20a440a8b4d174605843cac7c10a411d76540873984c6049405a8a668dd31b3c374472f8d4a1b145c646e98f821c4a35dc5f30bea0a22341c4d309511956276884c888b1f042fa86d304d21c74222892710ea339a31ac4eb09510f2600283c88bf333bc368823f0672087a12ec4d309aa2132052c4a304ba02922dec6a90d961e522d7cc1707020c5a2ccc26b0da61c6213bc2770f9e1d7439d454b907a33ba288c05d083a079c34044f58c421ce224bc6190c6a1b2224ac6d513c90f2630184ed0791124e0b882690da6201a059c2b9016512460df84d1048608c2222c07d06a609a4369880717ad110e2ac812082372fc42ac811a8883063c5e1443988060ea21e1c5d90bda1e4c3204397847e1b4405e43578f722a5a097c10d025d0bde03d82f6867708dc1208b6e862b15a41ae42f7907e0b5612080a0856301ec6204097846e08fc1588314806b021404b8107006902c6012808f80f6037404d408980f608ec3b782d4800308ec369800080df15d427740359826022404b806f03aa05ec04280b105ee0cec1fb84030bda0edc01784bf09722f8c071836b0232023c030805f092e125410281410b5e07944168034811f0754047433b85ee02c453a8089012e01bc0ea808502f62f8c1b5833b0bba0d5c0308cd903ce07a424883c30fce0e5c36d808b08721f041428231046a091c0e08393006910e61a6834b04c60ab411a439787861f9c64d806f012e075419d85dd05ee29d404280b102f602245f1835700c2079c2488cd906d601f411d82af02e208641cb834b0daa1d4c13185cb0f6e1cea1e1c06f06761774042802111f50d5e2ee802100ce248c027433b85ee025c04480b1010a2f8c1b58a7500de07540bd85ed06ae01840f381e90676) (ReplayFast.packedGroup 6 0x305c3c4851b020212ec2d185a700d215f46098bdd070604820c3c6d1030708fc03e821e82ab02942d3851b0b2a168c2cd857d02a905a631086a5080218e20aac36b029f01a40bd842f02661b3c3e0814f02aa2414485887107fe05fc1e385cb0ba205a43508a9d08cd05fe2fa84d3113a13820b4c5cb03bd055609987c102ca308c5fa81cf01220afc35084d90cb2172c1e3414f8d4a10041dd84668267137c42641218d4a0fec233410d994223cc11940f386d6040c19140f187962fe2057c4e11091029660985190951028e04d809d00fa10c2037c51f026601bc05180af01e215a41e880a481e302bc0dc81b501e201bc28f80a301ba001430d80f30b0604343f98775019a13c43648a0681e702bc037851f014604cc052c3d9093e1e9c1bb8527014902be28f8133000a01bc05180af01e2186c1f580f3029e05543a984ad097e13bc29b857503160614090838c82ab147c099800500de028c05780f10c360fac079814f00f603743a283cb04de235446b869d10ca216c2ac8185031a04941c680c1048204220a7c0dd0b0627fc4b7843f075627da079c51f00de028c07880af01ba04cc3a283cb0afa15a428788d511ae219442d8021029e0f4406e85a11056060c079869d0ea5053e03d80dd0dd504362c186cb0d52281a078c51f00de028c01d81330c360ef41f580af01ba00141e5802102fe235446b886510b6053c0328125026e05e40bb80f3001a1c94133815501e20ac411b8241021905564ea89f1066628320a7c3cb0a3e04cc002806f014602bc1de817f11ae216c010807b01ba01540aa809b00aa037407f814f0ad20f420a7ca2b0552053a0aac8d50e8a05a405d85a10d3a05543a9417f8e8a09ba0b4c02102c301ec06e8b0e829f28ac0a785830fe6271c4e0872b0e4a041c4f18a0d06820dfa0a7c0bb105227044de84471385043603280f30e421cac21340f1821a160c06e87450ea603c4032813701e609b4436892b029d03c62be802100aa03c20aac35b13be09b40a7c7170f6e1f044b4410d8e8a211446f826e81e7049409b826d001902ee07f80ba81e303c4083883e81e300841c6818701fe20fa057c06f014601ec28f874507960a5446b885b0aa1028e037851f0266028c05780e30b0a0404034896f12ca15a436c40cd92de112c4ff40bf873a0e92057c1330076028c00280af019a01941018076815f00ec05180af036601da057c51f079204cc1de806700de028c07183cb0e8a161428788df10f2236c3cc88d506b600143f980af020205bc0b4832d066a1c5a057c7eb027e1b4c08b85f50f0e2372051c13309da01bc28f861b026602bc05f83eb037200ec3f980a30f4e168436d87030ab21b9417c40a38a3e186c05f83eb03721fcc09984e7007601bc05780a30e8a144c26484b50ab206341c682af0df603ca05fc0af014601bc28f81330e8a0f2c2f683b3095a12fc38186fb0c8a084c05f80f3055e0e3427583bd01e103ce13486d300fa2f5c662892b0d761c62078c2ad0632043460f85d6817f09a45f68929108630c2057c0a300de147c3a280f3127a1b3c0458bff047e09a464d854b1226318a051c005137501be30d851f08da0df4057806f0c36147c09980f107d606d40d381af037200ec05f87f3029e028c1ae87a10a4e15d42b4841302aa20a427b40a3980a0ff4088849f09de15d42b4815501460e1c0f281d5052e2a620a7c5330a7213ba088c41b0a56105205fc51f07fa008c0378745079602fc3a940af8a3e16143a283cb01e2008c1fe80ae81e301bc60a40bf8b0602be2838cc107450296277875281470e34643818880df186c28f846d0266028c3b881b303720aa4037849f09de15d42b4801d02aa029403b818680df147c09980a3017e1dac30d877101e611b4260806f054e020406880af026203c408f40b98bb623da037c61b08da0df418a822d0b26044424f806e8147186c28f874502c202e4051814f0b0a11b40bf83b0829f147c0518585017205841e481330e4a1ca439587210c3611b43a285d70c3e053c0d0838d0b1e059431685db0d4a078442084010c721e2403886c518d507862c2838d0da222343528c870b1e149400e807104ce27343628b3506522c2a0d0c23d0da2187c0b2862d0bb61a943c986f1123221040ea863a82ff0fac01d838b02e6177c368823d02eb1bd448c810f8a921d02070c5d90de9028e05c8161079204cc39287290e561c8430d851f08da05d440f882902e6028c0878a0b01c22cb2087c17f0f26043c32386490bad05fe4f88b0901c3037c13380e0821f0ba455d8a9b13a20cbc06f80e1826e277c1b340a381c20f241e587450a3e04cc002861b08da1c8439587290e4a058405c8175103e20a40b9807f0da2063c0bf826703f2037c14a89ff141a252c46a866d0cde326c64484e5083e17642ed8c230bae0b7c0518627021d05fe58e8593165e163c088867500aa2b12070c51f02661cac1e48161000a186c23687290e4a02e40ba881f105205cc0708a2302fe07840d082670b262cbc1878b09066628ac56241e183c22e5a0d0c78b0341038613280e113c506860d087c3045228320d0c93f08f206844f8822981be07e66438524834306841b980df03f207cc4ea41e194162cb45db8b5501be099c2b281a10f8a0f3c455417f8f262cb41338a9282eb186c28f846d02e6)) (q (ReplayFast.packedGroup 6 0x1f2a141cc5f188a0a0c08642eb99421b6c128823285bf13541368bec85330f1420e83c709be10d45e487c10c421a9467389030d2a100431e428785be1512052c6190d9100de09980370a3600d42b58287053215342d88be90a3a12ec25c80a50d4e17d43dc874705be33ec175813706290bae3dc86a70a2e0bac5dd431585d62e9450780b715150b7e367813114ce19fc131874e85332fa428d803502660a1c22883fd0ad6107416f81e7014a00dc353857d078e172c2e885fb0532242c1ff846700ce01a417587b907fa1a9c5c285170a8d0a663dc86a7053207441758657170a1df43ec431380760182175c6c102b61b2216fc51b014a00dc14386a70afa00d420e81330f720244482890b0d1a21c41ff894105be12e41fe846700ce01a42a3859d0a2e113c5688b8503d21b0436481650bce18341e38c670da605fa174c07d05cf0d4c5eb42df8f7217d4367874705be1c543c7878d160e09a446742df8f721d1c40242c583aa32ba15fc07f01b633bc080823f00421dba15ec48d08fa00d215ac48108de00d20acc9f3132a0564527429b891611ec01a42958f061f7a143c51b04ff10a401a427598ee0182132cbd50441097e1e5803484af04c42fb869109a201c402e42498c461f9211cc1370fb906be35481f5035d08a625582bc83f3008403d8241020e18cc42841af8802176c3c68642834f1e342ed86f683431ec45b0417b8d9e1fb2097c025025d05a60d784bc82ab17fc32e83c0827b09ac110413b855a2f5c15c412f8bbe0e9a090c26304ce092208ec2b5025d02ae36a85d6806f00dc052409780fa0874110823b055a0e041b2408d8bb62b9201bc097024200dc2d38169181212ec0aa824102062fa41e385d1011a30ec42c8c9b027a030a046c037012e1654055813f17d204b409985a70b36048425d81550206090409d80d314ce047404682750a86097c28e87c9146e28cc3868a2e82ab025c604853d006e22e2055c097181210bc01a4097824200dc2d185a7012e055405541698d9e1b4426f83d482ab055436786d104fd05560798165018603cc08283fd00d208f445d89e7055a000c4238c9b027a086c0a6c08106e104f603f8149043a180c26f858a8217138406940ab806e025c09085a3004602ac2ef81d313b215e447c8c2307fa1a94310863c81572c1c1c0813d0af223e45ee878905660c5c055831a812f04842ef80370b46169c012814d07f61a94310813d116622f42bc884511f2042c31e838103a6055403d809682ab177c1ce80af0caa174c2f986cf0126063c20f409781b62f0404f80ff012d042e120810301422f0403c807d0215053601281210bbe00dc2d185a707fa0ea445e8845160e0904081850a824300dc2d185a70b3615f428d84b9024212f209ec5dd07f60ea2090c035083a01a41fe844f027a048423387a10d4213da09ec10107fa01a401288cb119215e439183a9000617744f340f38c4204140ea8bc6806f00dc25c81a101e60f2c60985a3027a169c2be81330f82339c48583ff00d2048209ec0f3079600dc2d3857d0bce1e8425e80250a2604f4131814d04d221320a6c7611426092c11b836b020605340a7c08b094104f62d380370ec2179c3d084bd006a15f409e8a13049608dc1b58103078e17440a6808b0cfe035402d86d6829b049c06d8c29029a05aa09ec7a10ec221342f384bd00fa1b4c09e8709046e087444783a10e4d04f62e983c681e700dc25e80250b46169c2be83fd01e604f41d140378a3600dc60940f380d20ff423140958606196201bc51b02f606840aa85950b46169c2cd857d01e6053c01b8ca1097605a440e81330f8201a422783fd02b6007404a899c82d312ec6508069089e0ff40ad801d132202560138076806f053c2be859b0b4e168c2ca851b02aa0684079813304ae09040ad803702d2040c3e084cf012a14ec08e87e3149d05a61c982a505421f4c267403782b6040c034811910f6022c27080af003a00dc67d8605005200bc4b88973054a06fa0a7c57d0b36169c2d185950a3606842ed813318221f0431489030d2a05a43c48793029d03ce0798229034e223c485801f0472095a0d3c0f307fe21dc0fc807900fe069c270825701a60494034810502d9095e60b814e83f30ffc079822903f21b4411081a706a508a6131838483f30ffc07986d1031e331462788a1034e12ec1ce85df03f204cc60882690f8216443328353068d07e61fe806908cd069e0348121097503ce07981a703f2223a0d3c07d047e1b442fc8cef043e0cdc0d341f990ee01a461740f380fa08fc36880db0452079c0fc821f111a326c43a8893047205945fa873503a603ca11cc133045b1f0467341f9855a07e40e842298452069e03481a6845301f409285f9111a313c43a88a1045208b41a387c1026508b606d826304d22c32114c33f01221a941a941a780fa08fc36881a702020d4c0b684010d4a22046348466834f069c305821e83f3174405741e18bfe02ba0d7c4bb0bbe008c4ec41a7868a0d2c131826704d21edc3ad86b08343146c0c641558a3605540c6c41d0069062e35286210c720e0c23341558b4e0dac0aa8c171022209428d85a30b36062c034836b06d2063401a81a100ae0164212830d062607220d0c401133625dc4ce86a5061a0c4c19481f51309063620b83ef0069062e2d3836b02aa) (ReplayFast.packedGroup 6 0x23d447e868d109e18a419287b70471004e00485d11092134c05785cd000200fc01a842f086604cc20e87c104da339c482887102fe1c5c3678745057500260008133080200fc01a841d0d4a188406187c119ce240c34a808d0c7a074c0ea86fc800300fc09981610656015401f816102660cac2008035083a1a9431083390002174442480af0976134c135844519de277c4468071113d000601f816102660b1c00480130656100401a841d0d4a188400087890c7223d447e868d1936213c33d862903ce1f0403888b9027a0144083873e80030ce401f816102660cac352835f09c200042f2828319c61b12141c26b12a6258c149833e800304cc270826b080200fc0b084d306ae136401a83bf0656107425d85d70002111415f86e703560e1c3e4828286bf00fc0b08133065600d42178401006e1a941e385fb0966105c4ad895512ae1b1422d821112910cfe3c988b8867300fc0b08133065612e2000c133007e00d420e84d309c211144ef88b9039a000419ac29f0a8d0cae1ce85dd058d0c96034810100050b1e200803f006a10743528621031e1b4c220865111ea241431e867b0c52079c3e08070851f277c163413d83a2030c15686d300fe04f2141c037106231ac3b386c482c3304409940558bb612e201fc055000a018401f81610c421a94459868d0266079c13d89de82c300fc60481518796303a01fc00500aa0c940b080050d4a00fc22a8449075a2dca01fc00500aa1a940a88b93080200fa0a8c16102a210fc35283ad16f505460b0843f000a015401fc05f02c20f2c2b78151007e177435286210222303c52b8579008223c201fc161007e1a94034813107560cb460a416180aa1a941958401075a266a01fc00500aa0c94200828f00aa1a9401f83ab133500fe19a8401051e302400280550d4a1124034828303aa00fc020805f026233446048161190e0eac52b416182c20ce2141c069066a1124200828f1812176c00280550d4a188431e88f910e60a0c19c8cd111d10ce61e585090a0e03743a483c8850718842ed84010d4a18f447c887300d20cd4224828f181200141e5833917de141c3a483ab079200b41eb83d912b2256c55b82830ca21b440b942838ce619bc5678b85038207fc3e782430506099c58b433989a633442a2433588020a3c00286a507020cae002805506490a3e14783fb000a01541e586a50c42044460788b30d1a01840f389df03d209ec1c5884d026613944cd84490b1a2dea147c00500aa0a3c192c38b040a0182170c83b12050a3e1fd86a5000a04445b9417d871a20c20afc515109104e60e680c303ce09ea065c789164a1e8a038c1d300e101561d6805480e3075415981c880ab1a94200805504120844101820d156e01c45678b4503aa057c0e4832b056501561c5803b0d4a100403b80cb156e04e402a8a7d0382277c59e833f064e0ce45c28b4502be05f452b82430a2e0e3440982e1170504e6200838b007601dc0028139026e019209cc6a5000a2dcc5678675170a019409c8177168a0cac192815f167a1e0c3f182438e6e2132065c4010d4a00145b981d303aa032c1218acf039a072403286750ba218bc15c82b302722e1442482670fc61cdc0af42438802075406586a503ce01540f789df14fa090c099884d06be099c0af8737051e2e141c4833516890d7e62f88c1065b03744fc42438d4a10044ad8959079618842fa87c104da09ec5c2815f120a240c28b8297052615e441d82430546303c2f687a31425032e00286a512b6256403383cb0c4204c44dd83c900ca29f42fa87c103ce07bc5c2827b0a2e242c481838d07fe20ec5a2846b0f460cb4193857d106e057c59e876305220ae2038c6a5034606cc1048203080201c455b81d503920ae4159837505221952038c0710d4a04441d7800518121614065854f14de094a065c20317262b6433a8bb1127600741af857b070a032a0afc6a5076208241088203041a2c2c0388401162e073431884170aba153c51d815f16510ec601d80770761094e129803687631a94038838b08022c5c1d6c11107550e2e30c86c4870b082403888af03910c5632a80530c0618b463b8c13086a1a6434f80610c32084418a43838bce092c2df42f780f60bdc050823f119d0e061d58b7286ff1edc2698741116615e41ad88f906f205942eb872d0bea31e21bcc3fd0bba1a9431081d50c790dce20183d286e311fc247808486cb21d442f43518f060d443ed84a886a315cc3858724864316b401b414b837a052c1f58611109215a41c8414b829602040de8cad0721052e01d80df04ba0c841a883910ade15a44df896d029627121a8c58501be0d42190c0df00761614190835180d217c2190c25d01be1b642b4806912d906f60408321037a0072190c331010906f62368655066202142c281b7037a0f5c30c86110c362124275806900ee0ff44d489990e961d2408883210f4220dc2aa841300c2017c29f8351019e1f8c1b24331800a1614034837d005a0cc41e6899686630014040805900ae00742c28027005a01dc1e683fd041208345658a7b16c62ac45a183310222279a12cc259063d0d964c6870104d21c3c3e889aa86bb134406a43558dc608ca1a2c1dd09a10d0603982748653197413a431b8796008c1ce8c0f13da177c5f543198bfa1ab434b4317805607940e643158d96))) (q (q (ReplayFast.packedGroup 6 0x234009842f000201c4034838d011e2704000804f002610bc200807100d202341c6808f022a105c4fb408f81ba039a038c9990e3e25ea027c0210802004c20e80010d4a019c02c804f08ce231c46588c91936217439180030096074c0388011011d013e009805900ce0084200841d00021a9402780a310be31a43cc84650006012c28084f300e2002c222865504ce33a2051c40100ce004c02c804f00fa008420e80010d4a028c23288c71192326c391800303a601c4047c1c90276023a051c5010135013e35286210a06000c425814310ba23fc027863d0bb6092a027c0210026107400086a50c42000c0a188d111fe0ae4232863d0a02176c04d86db00f208ca004c087012e0024200808d0026107400086a50c4200840ea8107017e019c02788471096050c346835b10ba234447f846708ca18f431f83c30b0a13cc27f85010b6e16ec2ed878901b2026c051823b00f624dc3a940bf810e041c04b8001017e1614034811912f502fe043810703aa008404b8009007e10040468013085e107400086a50c4202fc0798237048217b436d8a1b003608c413185470222023c2fa87c119ce241448188710d2a18f431f85bb0f121c543a28a12811f023c32a41118c42216442f868d108218f431f85b70f1219dc50987c10ea503ce08381d500421004009841d0d4a188407980d910be217442088970c7a16dc2a3867b0cee0ccc19e82f481b3004c20e80a10a1601ec06c40f380422414485885d109e30d205fc107004201f411d80a103aa1004352862110b2217c64d8799108218f40b085bb02cd021e04b80090802004c20e8001182a176c0438585017e1e4c034818a817f004c0008331001230542ed802d080210bc21980010b0a004c20e803f0d4a18840348a1b08ce173446486950c7a074c5f888b9039a049c0a280591305021e05f8c87010d02fe04b8009182a176c01684010d4a18843c98639139205ca043c097002602341c68009085e10cc016801d010e020c2608a2b0d8d002601f84010026107400086a50c4217741e680bf11c2219c2bc88c911f211842328bdd0c7a16143c980090222321c0208a5080130004009841d08021a941e680bf11c2219c46484610b0a02342bc88f917ba1e4c1c686210bba18f40e9878908ca019c45e8845004a002418f8189046e0ac409840bf822e02fa004c40100020f343528013083a002443388c908ca019c2308585117a2114459868d01fe03ca08bc40100020f343528013083a002443388c908ca019c23085850c4217742bc88f90c7a22f442288b30d1a0104079c547016203661168654817f00041e685dd007e100404686a50c4204445b18585181e18242bc878911f218f41bc81d3071a321c12c40978802004c20e80010d4a15f404b85dd079a0f8423040978a9a025c0168173012e30542ed8013011a02ac4138401085e000405f87490bea105c4ae82c6817f00fc04b8c150da2063c2ed802d0026023405588271036100421786a50c42180c32a8417076e173c2f2873b0d8a082c102837500e22ae431e8a9112a223e43388650812f000405580970caa21342728603017e004c2198321011a2094413881b007e10bc20b802101b204dc34e85ed0daa0edc3848277003600bc12d811d0a86277c15b40d981ba099c1cb85ed0daa2f143f88708812f02fc0098433064202344168827103615f401f8401085e107400086d3082e025c3e0844516ce13e45c340978802004c20e86a5026e277c02e836700ce098c23380971116232a05fc08d105a2094413881b0802004c2178001017e036424b8749170e1a743e08b7709aa04b206cc08d1036209c412882d017e004c2198321080210bc00085ed0db6284c25680f3076a045c09880d9077e00e409587850e0904ae4f087c114fe2d1c1938b3e81b304c400d803f078e33ec06c85d10d8a088c0f481d0822f097406e84ef13e903ce2f68013085e00fc08b40bf807e1004009842f00022134301865509ca317c39d80bf0bda284c125822301e6045e24b83b681e703741da89eb13f60b644f740bf89960002055c013085e125c01f8401011a004c21980010d4a2d941e6854d01560c8426285ed095a0edc01480bf01e62dd467d84d509f217045c087c1102e2e12079c029003613bc09880d113f214145c088170ebe2e143e08742817f0cb432a40ab802610cc046854d0642000401f86a512b2256c055802d095e0edc2e58849017e19544fc8505170220843958b83162e1e4c09080b5026e29f205fc6210bea13bc367883b0e9204c40408921022d02ae265869d094621345ba84d50a610236009843300020f4400085830d82004c219803f0d4a2da41e6808d017e02ac079812b0ead03ce00086c10b061a9401f8b69017e131433e8654815717b407980aa817f00042c186a50d8200fc5b483cd00261e3405f8557175d03ce3ab879f0fb21dfc3b585ed0bad02362c183bf011902fe3a6878d175a2ebc3b587ad0f5e213430187250dba1df43bd872b1762175c3de85e50eea0dec1b1805b06c102365cf84fb140d004e01f803480130f3405f4001811a00242e88001080200fc35286210026075431e829911fa0a3c4278161097605cc0798193066905860ea8401064a013c0338546802700242ea8001080200fc0b08035083a1a9431082b91182004c4ef80710c7a) (ReplayFast.packedGroup 6 0x49c0338057051a018c539405b802600ec1cd82a1054a02342c4804f006e01a44b78063131900ee04681270b120dbc0278037002629dc01d805700b6264a01dcb53006a2d2c2258993007601da046c58906de013c01b8013011a0e6c04b408d811a013c2c4836f006e025e5a986a703c102362c4836f009e00dc009839905520a8404b8b2916561a9c3fb8bd5011a2cb204bc097054a004c1cc82a1011e013c1348132811f022c17c8c2d0baa173c04740978b120dbc0278037002600043548b5307360a941508b29140e0784031c0db0e79013e04b8067009e000420080630d5202ac20e80350796160c23588c7119623241ad85790d2a17fc16f8c0f035e160204bc04f000202ac20e8274812b00d463b831280c7004c055841d009e018c04b8071012a16f432a409781561074027800117c90256055841d006a18640dd804f0d52160c009836f00e20e6c5a9406380020112027c0ab083a00d4031804f0d0601ba027c0630b06013c05d8095012e1a0c5d08573017d025605d80630156107401a83cb0b06025432a825d03f613c204ac0c100c6013c34386230bd2175c396884c809f018c04a80ab083a018c02785fd12d1013e055841d0b061eec5da8071095215a42d5804f0a52154c5c384ef14d2028c1f680ed0ace108409488611189030603186230156107406085ff196d0306060856d07a1030605d80630c4602ac20e8967018215cc25440c18b06018c05fc70b0f0602fa05dc063012b1d343a584f080c702ac20e858300261ef435380950182032c301884d1912018c3ef852d0b5603643a680ba80c702ac3538013083a025406080cb1912160c1e8806281971ef43a58517177503060558013083a025401a858300de134c12e884d0a2e1fcc03182a300e215c2055c1110156032c0798435008a0302088c0ab019603cc2c18517022203042088bb48223004c58080ab0a2e1a9c079858300c610445cd40cb8e9602ae64483d101961b5430180ab086a03a6000868a8177000407480628157322430180f30196160c009803517320f2c05580bb01d303a45ef40f38196160c00987bd0f76304c64483cb07a202ac05d84f08197160c3a680cb0f7a1eec21a804519120442065c74d0b06032c32a8c8904ba03cc002806f02230f445ca40f399122134301874d0b06004c60983d101b21c94580806281b31a9c0008013176a2eb439680e90c261b22065c74d0b061dac0608433086a145c1e88bb48183160c5ca8097173902fe5ea8b4081771aa43658b69000a2e4a055c6d50b06001430c8b9308ea1aa4353862281472e74546843f02f226ba04bc56d0b5614b43854095814a00d2047c307012902365818307161101e662f8285011608d2031c7bd0d4e2ec2022c5ff09520f14269806e8027056c03c86a9008a004c0f6862d039a234c105820706da1e4434d806316b1021e1e58c1280f301e4009865c80f3004c02286b5036e06d40d981ab10321a6a022c013008a2fec00981ec808b01140eb40758e1617f434c40638cba10b420086a907f22d12022c04500f207fc103820b0412004c0ad862d00c61de43d986630ab61a64002849d08021aa45a240638026056c3c8804500f207fc103820b16b2203c354865d0c5a1a642fe83510f0101160ff820b002615b431684350d3217f438587830f01010e6508c610465004e02180790086081c105801302b61a8c0eb879116b21de43d985270fbd010e009815b000207a4021857b0aee01d4031404383d2004c14a87bf0fbd004e3de815b0d46004c021820303fe08145c289ad008a2af2021c0430f7a056c351820b040e2d6c03cc36d03ad010e043815b00021ef403a81c90086262431b804703aa0232021c7bd02b60004351804500862af4510820f053601e455d836d0ff60c34560408d9362260418681c8810f004c3de815b00021a8c5c2820f0416084414d8b47157226745bf81c906da1fec0208b89061a296203cc1fd008a2652009c15b0002004c03a81e717cd004e3de815b00021a8c0d981a300262b741078487090611c45648adb10021fec56f8ae100f22394471829704da2b1a03cc1b703661dd437f401382b6000415a87bd0402056c351820516b60db41fb807904021a8c1028b5b17621fec101801280f31ef40ad86a3040a08045ad8bb10ff62ef43fa83f7083a02444818695032a1bfa009c6a3177a000424d83cb07b60f4c00985dd09ae2a82038c037028e149c2d9405b96a611742258b43000a2d2a027cc7d006d00fe20585e90cb5005e2f3852e802b001424e4013836e06cc3a6877517762ed456f880304022d7a000c0010012068c0d486c50155000600080170d4a004c00481a303521b14200801516f614044fc40178802004c00481a303521b1401f86a516ca00561f786cc801300240438097002a023407f8101071a004c000801700ae10da00bc08d020202ea00ac0870042002404b808d0002013c0388585071a023c02d80a30136005400b807900fa01ec32a8cf70bea004c20e86a50c4219ec17080f6814700fc2008013083a1a94310885910be1a3442080cb00ba079c33d809103d230443db8c6b10621d64362405b8002025c0438009009e01c42c2808d071a023c01084010026049402d81370262097403d809b10b2217c43287990182003400582670a060142038c04f0802)) (q (ReplayFast.packedGroup 6 0xae401ec78d0bb60904088400f802e003c48c89d3007a022c0d382370466174c057403d801e24643c685db191a003c48c89d3124e00f426f8096807b00ec3dd874704da1c5c38a84d30bea0552007c03b001e03aa00cc1010139003e42088750bb6008400b803b0c4206544e780bf007a15242e185c50bea01e4007807b0031005e02c816f0236008403e823f002e188408e8195139e011c6798129120a005c08d816f00b205e40c18cef04ce0cdc046412980b2005c0b7811d032a18844e78047023608fc03e80211471047602c8017023608fc0bc88f91976069a00bc01702dd046e0b78017023a05bc02c878d0c421a8c30483cb023504760b0811b833e0212088c1d50155016606d805881fb0f2c60783e481d7197442a40e78bba29c203acc0f07a5016601d80e700b204a403a801700760164094832880eb05e40c7819f006a0f2c13a85dd073a03aa02cc0e7073a05e40c780fd00b217740cf8035079601d4075c8530bea195203ac19f007631dc5f180eb0f022db43168061020a0b040a0837100ea1a6a02cc0e70076005c32e805917c6041407540fd81ce03f408080eb8076044400b86af0cba092463b878116da03ac34d411186de00ec0cf80350796303c45988bd0d1a21e408d806100ca019c092816d0b0e0f6a07ec03b0255005e0b2801681cf047401d873f022203f415a812902760da41b780e68277047439f8111007603f4094813b0236243443e890510ba31dc3de81e700fa00840a2803517c633641f2810106960d3407182150131051601d81290276046c486887d18ee1a8c0f781e7056a11c432a87bd04d2145c1a68bb1135a2d6c59a815707120a4209dc03b17cd04a623984850069046e0f38c77011b023432a411182f20db40ea8167199a044207ec03b09721cfc03e8021023a04a43de86a3023603f41b7810101c6161c0a28afd02d6019c0928cd900ba10740f3809106ca026a07ec6310c5e17b40988be300e60014215805d076e1b7c0e3801b01f9046e01d84b9023604ae2148be28237047439f812902f2040407185870276046c18581d103ce19542fa808d18a604aa09dc36f0d4600ec009813b073606ec36189c28277292c14d8a48825300ec32e8c770f020d0431681cd00c20c2c181836f0202161c0c4411d8076102c60a811d111e0e840b280170276016208ec03b081630542f6817902ce1eac38d40598d5e1a1200bc01701d900ce1338654802f005c13485f50e8e05ec3a889211122053200bc11d002e04a4451849504d2145c157880d0f7a0db41a4812503ce00cc296854100ba0164032413b804201f41dc4033855e0db43de803b002620341a481e7024a0744032805d006610ac03987df07320414527412982f2047400b888b10e2059c0bc813b092904762fa8494802f1eac2f387bd031622cc3468c23023a2fd400b8091025206320a6cc23029a179c3d5819b002e04a4042414d831622cc64d8179029a01fc133819d86a608820a6c19d031622cc1ad814d02f619520cec03b0f7a062c4598c2317ea06742ef854912321f9c64d835b02f21d3409586ef0dea1e2411b865502f201fc133898f061e0c74110418b8076068c0c5819d87a6243a0c5c19d034617a40c58789184600ec3de803f17ea1a840d489050cf216e41a98838835308fc03e817911162fda0d1c19d033e177c011825f074d067e01d8428833b179c3d5846903160fdc011819b04be0e8a0cdc7ab0bce11a401d84711846005a0c5c03b081611a20c4c2bd149105e636980ec82df00ec4f4416180760f4a0a3c3d3017d05162c380e315fa05ba052c74b014904ee25e812b8f7609a43a58714825300ec009861909061b0c38d411d8d421a8c0b28c230cb1032e01b80ca822f07bc0cf411581fe041409881848223041c19140f396c21df459d40f1802629b2076c0db0ca9016601d801300e6016402b8399023e041421240db8076014a06cc6250582158a066c285009d032e27185228183014c32a40bf8f7a063427a40bb8bb6247c0ca40b38f762d841a88b5c81571bc44968850814b1eec341871681471b6c123827105f1025e01b8522811b17d4435406389a62122027cc5f05f100ee0278133011a00ec0278063015e04c4270860514ce0a4433f4063809e00dc009826d0146018c00086a9095210d460984db008a202c04b4063814609b403187bb009e00dc00986a70a2e2cbc59a86c9014a185c5888b37089a1fe458c864b1671028e136808d0f76004c14b82930352066c0ce80a301561a9c364851702ca02cc1b686928157212426987bb009e304c4f68c090e8e1c5c64a80f08147013c42484db0026000436584350d321a6c315870a812f1eec59a8b2916621c2c3fc8779166502360dd804f011a1d143b282a3012e10d402240978f7600ec02780130d4e1b242fa8517166a09b42708286811b06ec3dd804f006e004c04680630d4e1b2428b87f516b5018e0278062811b06ec02782a100c61eec02780130d4e1b2428b8b35177609b438884e1175100ee027803b00c712a428a8c1280b71454254403b807616241b7804f006e004c3de86c903760e6c5ab8517026500ee02780370b120234009803b07360a9415080a30372016c03b80cd00c626342258b1c80b7013c01b8589011a004c01d839b054a0a8404b805a8147281c0318b28812f) (ReplayFast.packedGroup 6 0x9c414083cb003617742018c0f0572075431088b30af218543f388f90f1218f416786a100721f8c1f9801304fa0a143e08009010a0f741ef800f04c6022c1fa801d090200ac63584d106d2081c4884039810a0f4c1e58c0f117a050c0ea84030a4e14cc2758597083212640338003020a151200dc26307a6008c2fa87c1002e0f741ef800f044a044a00bc3d3073a0f6c36787490bbe272c5f54013810a0f2c004808b0e0219541ed83d30d9e1d242ef80e509a613ac27380d100460e9c459854906b6246437a86ef046e1e241188c2d0baa173c37180f9002e004c2fa86e90585005e3c982b880271abc203801b0cad002600b801317ca005c31a8009072206f200bc08b003a19542fa800100260214004846d005a010c2fd814b09a609e436787490e8222cc1ad89368027004c1fe8009079a10d400286550116084c00b844f00721b6c380825105d609f43e08b670f0615dc1ac403987fa0f3400086cf0e92177c3a08549015202b448c8a5115ea233c17886ee802f084c0048013079a195421a85f5083a022c26186cf0e921d0410b88b302622f2a009c08b02b9002625d8009010a00dc04583fd015e1384219842f0ba600742a2867f096e02a40348057089e08a408a8976801312ec1fe8515079604b42a2867f11da0394034812504c60a0400980ef109212a400488b3117a17443e087e70286233c1b58105069a284400140138bbe12f2007c0130076005c00780db00aa03343dd803906d20dbc1b6857f007a009c015802d026a01d4020858f06e2011c270800f00aa00e41b6836f01b6004c00b806b0afd011e3f78059019e127c38084c70ed6155c5da87fb177d010601b859f00b2033c24f84c70e0100e600b80db00aa003c0098039008215fc023806b804e00ac02cc0e509a2010e2fd88488083010400b80db00aa03343dd800f194200ec02182eb185a1d1c138808d16be1dac3b6803707ce2d5c4f9808502a6058c53c80571329010e01c80170571010601c801701b6015406687bb001e328401d8013011a010c1cd81b9037606940d680a304e20aa42488747185a17542e7830706060c145df8abf14d21e34020865f011e12244d740438072005c02382b9002e003c02185d31091011e06d8039007a005c02a800f1942033c188403d801e036c00b8ca101a61384007805501b615fc0158027002e004c65080d109a2098c06984d3005a033401d8bed124e011c1ee88750bea02fc4674039802e036c02a80cd0f76003c650801300720e54051827105521e3c3a382310dc625ac5df80d700e900e600b80db00aa03343dd800f00b201ac04680390e962d7c3b586db01460bac3b985e30c1e071201cc0db001e023400b8055019a1eec25b809d01fe12f4046801701b6015406687bb001e32843c7803916c208cc371803c813b2bcc52782dd05e212f407981a0811b005c06d8055019a01d42b985170951016602c81f480eb005c06d8055019a003c650870b10460d5202cc01701b60154066803b0f7a145c57982db05da0bbc59d8a4f16c20b342af811f0255015606d800f002e004c1288c61049a0914078836d00b203b43dd874702ca01d428b8b5f0eda178402a407583ea005c007825101b63184078836d01da1d1c367878f046e01ac03a873f17aa177c05540758026036c00b800f18c20934078836d00b2059412880ed0e8e1eec3c782450a2e2d845af86530eda015630785d70dc6015202cc1d503ca01aa02ac78f12d62d82023c00f002e00ec32e808507b60c6c64a80a4801f036c007401b881a150a007c01b001e005c467401b803619543a3836d0f1e0904083804700b2015457840598f76005c0458013072a09c41548c2d15fe035c411405586da1eec02a8af2808f041c00d878f06da19543a387bb01e2011c5ae8b5f00ab1de401e4047854e09840d8876c807b0db43dd87b10a4e157c3858a4e80731e3c1b687470f7602cc3be87b10a4e157c4118a4e8037003c24a8017001e006c28b89ec8037005c04586db003608cc12782350f76004c05180f7072a0db4007803b0d1600e435c860f16b62d7c3a587fd006e2d5a01cc0170076004c26883df04fd006e3dd8013002e028c04580f7072a041c1b682cd0036110c527401b802e0b3c38585730af619fa007c01b002e003c316803d0bfe00e201ec01b007600f41b6810703aa1e440758bd507960bec4538c0e807b006c00b8bd8803700ec00d83cb007a23e42bc8074807b006c01d8373008d006e02a803d002e003c36d801300b2011c1fb84030bda0edc00d802f01ee08cc0f2836d0f221c1c0788aac80b300f400b803b11ea1a3405f85f500a601e2023c0550d46188431e863f0f22011a02ac017001e00ec0ea80f700a6022a023c017001e03dc045803b0b6e16ec2ee8161017e0154482825d10e22274060403d802e00ec15682b906da041c0ea879105f6224c44c868d10820b142db85dd028d003e00786cf01d9003e3c685db002e00ec009800f079600f402383d3194a04ba023c78d0bb600843a6874701fa0f941f483e718be15e420188f9017624c411b8241045e09cc02386410c3e076c0e7404783a618b40e7403d801e1e3400b803b055a0ae41b6810703aa00f417d874d112e15e407e400f808e003c1568017057207540fc4047808e1d143a687470195011e00782ad002e)))) (q (q (q (ReplayFast.packedGroup 6 0x195413486d30bea1f0443a800f0f42179c00c82af00361c7438a84d300c61d1427e85d30c0a1c2411b821b111e0e84014807d0c0d00a612a829101c9006e2f388750caa1f0400c82af02ca003c3d082690da61e64490892b189e21f40b88bd70436001c008801b0cae19641fb81d300a201341728067068e0d240f3812500b9006e43a8655001e17d43e085490d4230ac33b84c50b7203bc39f401982ca003c0ef8c230d422fd4048401588520152009c5fd0f961cea004c3cb079a09fa001c031000617b436d808b0126007400780090f42059400986b705fd004e01880030116007401480190012056c36d868b0c0a3072004c0030116007401780310db6024c00a801b0026002400081d5011e31dc3168131039a0a7c02e4019802600640ea80310db6022c118827d000617b400a801b0026002400e8029005e0064000808f17ca095c14440198006022c00e802f005200c436d823104fa003c2f687a102b6089c345400380621b6c00a80090026041c00d804701160ff41e683a3116622f43f38143003208dc19d80cd0462098c13e803f00060c94033813100be01740028c7703821f040348ab4807f074c0fa81d505c6059454440198036002400a83cd008e0ff41d188bd108a050c0188013020e028400c8011026219fc028804b03aa019c0b285e700be0efc6334031802a002400981070036011c045824100621d041fe88b3117a0d6c0a1884505aa0064008813100a2034433f81f504c60a1426985f5187900c600d800900260904045804303a607d40ea87e9003a17a40b2815b001e00a401780310e921b3c01f87c10bea31e4493892110ea21bc37a8c190b72196435081388087006c00480130482005408380470116010c0508019002204c406882850d9e016400d80090026090402180190262022c08380d104c60a1433f84d300e6011c00a850b0142004400e802f00521d24007816502b6015c26886b7009d01ce36787491126225c1ad8cbb18c630f202bc2ad17aa07443e085f50dd2079c04289270b7221d43cc827b00a2115c024404f8bd2041c1da88948087002400981070036211448e885d112e01e442c835b0482022c00e85b502b600a401780310e921b3c37a85b7007e1ba461e8c7917aa0cbc17a403f8116134c021835c8063004c0048285009e015c13040158012004c08380150062004401f80730012004c12080470142211442e891d112e01e42da8165001e027203cc0090026090400d87930bb60bf437c82ad0e9201e204ec85d112e211448e80090026090400d8c2b0bd2102c44a8657055a01e43a486cf183101ce01f86db0bda024c007809d0bae01cc3d08bb280e71b6c01f809d080a0054049808b003a00bc00d80130012023c0988be300e610ac02e81e903ca073c16782cd0dbd027600a86db0126003c01f85ed0146022c00e802f0052006c00980090ba20594047813117c601cc002805d03d207bc0df86bf0ebe187201fc015006200440048013020e011c01f86db013a02942e88165094a10e2052c0090026041c00a803100220274023803f0186003c21480350796303c1d18c2b0f420fdc1c7409d8036011c00488bd108a026c071812a807f0b5422c8074802b0024009801b008e074c0ea87e902ca003c6158113007e090403a88bd108a00640988be300e616a40c280150aba048a03ac39d0bbe2fac13f403181161fac0048013020e022c03a808d1136002400d8013020e00c403a808d0482022c19d82cf059a023c5f1842308561b7a047c10701c60dac08c89b31372081c0f2408d83e210a412f4075806208dc004801304821b6c17c808b0676003c035875f00ea1d540b2811303822f9a03ac00f02ca07740894057850a013c0048013020e006c04582a501a204c4071836b023226e2018c42900aa00d41ef80090026041c045801d17c600c408c81970326286202ac3d30069011e01080088037078401b84e1025a003c00d80050fc2006c214800100261384096805706d619543e080af0ba60024045824102b6053c1388075072608cc0348af28037011c00984e1025a015c1b5800f015e18142fd85d10b961954045803500aa0f2c1f18001011a006c06a408d806e1d843d0806b183a0e7c35e401b84c61f04004812f11661f9c00d8910808f138402b812d0caa3024023803480af04c433f40478012004c25c82410012004c08c836b020600dc04587c1003a00bc046827101aa034426e8057008e05641528a36811b0dac0818261146228a44da8163072608344b840858d9e251203ac22305a60644461406b8bce261a034c577051501662ed840103aa1e4c02889250ded01561ed88e2808f0a2c11a86e30fc501060128c0c8033038c00c403d8db6092c3b087088027233c009803b80022f62009c009011603dc214803507b60ddc1e940098026002421440398e921bba00dc1d90689004e004801304e20a1413e826300361a0c316808507a60c6c459835b001e31742ff83df07b6198434c87b70e2e1d242f78c668037021400483d30046004c142827d04c617d43e0801705d60b3401c84b1003500e600480850026098c14283d3004617d413e87c1002e0bac12886db079617442e6861f1092134c13c8c0f05721854459878906b6276c384401b801202140098263050a0f4c01185f504fa1f0400b82eb001e) (ReplayFast.packedGroup 6 0x884447805900d6029e426813309a60374017406b80b20224467816511720d4c368865500fe099c110888d0a92003c60b80d90492005c035884d026613a438d83f70f3a103c02b40598112233c0b288b906a61b4432a807f04ce08844468549002e180c09980590bae1d042f440598112233c0b288b9049208fc42684e509d204cc0078c1701b2173c38d8a2500b102263a28089048208f40264089909a13a409986030caa1d1400b8089009a1b44051888d0a921d04016801d053a10bc052c40903d5028e03f87ff0ac2087a035c6550e8a013403f86d10266180c00b85cf0bd201ac131821d021e2232026c60302ca317c613804d00d5022609986030caa005c03d80dd01120664050c3cd08ed027e017888e81130084083808900bb22ec156805c80e731dc039409d98460acc2d7408f80f6041c047406d847a1b443a48cb500d9024e3a28096811f009416a408b93be04f2042c17f09bd020e07085e680a717d437440338bea2272011c5ff0065005e029801513d2030421489bb0f82000c13480350bea0104011801680f31d44020401b8c5a006a034c069008501ce311831880e30c4c01a406f83aa279a036c8890081007e00f804080d7010c39d40678fc6010e021800f0faa019c36a860301d20302033c133008603042c1800f0e9a19543eb8243109a1c94033813700d60f4459580b5150d01ae2c1874d07a22822033c58300e2037c50440638a1a1a2404f405d8042041c0c38ceb0a15013e16488ba8087010c099404d82b632842f085eb04e6009c00e40438caa013c02680430f961f1c3e7884d0e661cb439b805d0bbe008c00483a71166326c3d480c100020dfc0b9815b0bc2017e01381170385017601682f3055e08f4133801d0106029c1688ae2809f010c3e5804f0f8e1f3402cc4c100af00b400a801d00022f4c60b85e908121c6a027c133009a013c36885df00861f2c3e786550242195403f802300120e9c4598c9b044203040008352809f010c4db404d80861f3c02082430e01010e099884d0f961f3c396804f00860132027c603002a00042f482d6809b0ddc003403d800e1b441a98182802712cc15684b9094e061c382400d8082003c3d1800d007a172c0af8007001e1e8c020800d007a172c60980011791003600780410006003426a8013009a013a02ac0011825013e0038015000201bc609404d801e001c020800d00261d1400184d50bba002402680dd004a2422026c04113b9004e12587a30006284c2e585ed1092127c277852709922772006c04113ba003c00387530082092c3d18a130bda002460788b310ca1b6c00180dd009a1f2c0c0801309a6144c1318831001a049c1c6404d8086001a020c0070082010c00380410629010e00080c080830134021807d04d2001c5ea8bd7111a223c2a48c4d0082013c609800518121a0c02a80dd001a04945b64055800e010c026807d17aa2f5c44687990a92010460980050f0e2f92027c39d010e0e92020c00701d60f2c0208014809b17d400380010c42010c00a8429073a1774012803508820f2c4a34043800e010c026800100a50136021807f04d21b4c2ff8bd517ae013c662892b0099013e60a8043000e01fc5eb888d0a9205446084043809e010c25e404f8bea001c3108c150bba0e7422088b314e10136031871d0f6e17fc025cc13000a25a2021c9e9182a0df40218c12808f052c60940338cba1982018c54901ce3052003c00f0bce1e84003888d124e00c4023804b009a00cc3e085f50da609a438e821b046e1c242e98062806700cc0258047000e223400787a10bce1b546288709046e1ffc32a4033809a012c0238007111a003c3d085e700fa2f5c36a8709046e00cc10c404d86a6012e023800710be003c001806b046e094403d804b01ba181a025c003001e011c03582510db608dc1c1800710be12e401281071851011e0188007124e003c3a287610ea61f042fa803f000609b426a8716807f1b4c6654031801e00a2003c00f02ca001c356801a800f001c25c8023000e04cc01885f50f82056c0b2800f0ec221d42a487a1007e00d4219842907fa011c35080c70ced011e01b800f0f42179c1a186570fc614b4227403f826617d401b83cb000a0f6c1f180ef0b721a0433b81e70d420184032883700ee05da018c0070a9206341e583db110a3022003c00f000e00a63568623003717fc21a8906800f21d4007800700061b6c24a87c104da17d426a868b0bf618140ad88cf0036037403d802900d608dc60e802f12521c742e38021013e2164432800d024a049c036851100bd00be03d8c4d0742042406240298f821d1438b892907420084083809a8037000c007870104a20a5c151806a800f001c24a826700fe17d436984d5113a2484627819c800f003c3d085e70caa1f042fa86d304d2006c01780070e3a1c5426980630e8a174c30280290e11001e1a9818d083a09a43698799001e24844958c4f10fa088410d8007002200c40b2808104d2003c01f873f003a010c6158be30cae04144a640438102052c23686e1127900c604089a703be1adc266402f84d21b4c2fa87c100fa00bc38e84931242313c5eb82ad119900be13486d30bea1f0400787a10bce018c2e9802f046e1c243a287151242313c174402f80fa09a436985f50f820874662892b0e2a13f401080bc8037)) (q (ReplayFast.packedGroup 5 0x304460987c1007d0066002804d0d9e005c3a48027182606343e080851092172c0b481e30031009e1e58bf91811004e03f816505ce022a008c04d0e8e003c00286cf002600ac11e801104d601fc0a48c9b198a244c49588a90b6e009c2cc87b90d050046002800f002600ac11e804d0e8e1b3c00b88bb055a00b464d821f030e1cfc1fe8011127100b6007806f0f1e08f4449891305fa22a408385df0e7d00ae0b28c230395009e38a8c8f0439004e00789de800b059406180131942000c026801702ca003c136802f006e056c467802d0d6e1ab43e0803309a6212400e85d30c0a009c015810d037e070c16682cf0ed20a8404b81690152001445987e7006a0734488836b145500d601b81c10c9e193403281eb106215ec07a402d805e004c016801b006700bc026800300261b3c00b803300d6249a016c15b006e003c650801702ca134c2548849003a172c2e986050bf6009c015802d038604340df82cf05421da441b88350f4a01a403385330af6104c03281c10cb500be02686cf00061d2426a826d0026328400b88cf003a00b41fe8741127222cc008800b10ca0d6c0648053024a10d45b6401380060134367802100f6004c3a484d501ba16d413688cf0482018c0178087125200ca009c1650186008400180170026177c1fe83a9117a211404788ce80270134010801702ca017c00588cf1812041c01a8c13083a10cc21787c100e6216442f868d19361e6400988c303a2074c0f3804900a2115c048407385ee000a02fcc09009a000c136807b00421b3c4678c13020e1f0402f807309a614d40424073809a2ff4367807310b20bda02fc04d1812304c3e088cf020e09045fe800304da01ec01086cf00be134c05b809910b201ce1ad80930e29004e167801280bf013401086cf006624a41d082f680b331543554057846e08f404e404d82ca056c42686030142015c0618c5f009a05cc00787590e56017a02bc0a1109a13a40998655002e1b4403f8059046e022411e873d001e0d4c110888d0a921d0460b80d9049217a402b840f0e35016632a807f0da2028442684e90266180c02c8043002e0594051800f06a6099c0398221111a326c2a489130106175c36e87210e622c1457480a5182e1c6c18083f710621e7412985a100ad029600b82d10e8203ec0ae40a38da2028442684e509d204cc3018655002e2c1c45d804f01460b2c44685490e8200b400e8bb9053a001405240a1814208fc02e823f0caa099c01e80a7111d028632a813301ba01ec3018017119e066412080a081130594583823d018501ae2a4816880bb0174583405982ca195404488b9119e099c1a986d100fe) (ReplayFast.packedGroup 4 0x64020818f0caa09a43a48029004617d43e08715124e00ac1ce873e80571724310800480530164677402397aa009c32a8683000601043a48269002600640078029000a18b4015806d14e222cc433854906b6235c48c87170dde1edc3c48023079a10d42838047008a15f40be402b8006010400c8027002619543a4873f005308fc65a81868027000c0098040804f00140f08001002d007e0008005803e056c4ef8017004e007c0148005096222ec165804f085e10cc1f940298042001400f8165018622e445d807d0476041c15684950da62aa2013c06100e2019403b8136803f001400340198da20102009c5db0009004602086da800b01340028011003e09a40f18005009a007c1348013198a24ac44688750a920044124801900f1007e0028011047e0172009c011000a061c01e85608023004c002804d0d9e005c0b2873f002209a41a98027003e308c1248bf50f8200a42fa874913961d02014c08102d222cc3f3834f024a042a013c005009a004413480130e7e177c00b888d198a152443a892b01de0f2c015401180261cfc0408011000a013400b8057027e042c2ef86cf0e9205d2009c005009a09ac008801700262234662854910ea24ac01485f5005a009c017802b803200aa017c005002e059445c81e302d100b626a8c3c8057))) (q (q (ReplayFast.packedGroup 3 0x14004800707b6000402d400984fe015400240078006001c3a486cf0046135406e80210012001400f803a80130054001800900ea33041374007804a001c008800d0016000404380190f0230042f685ff0389002e0018025000e00340ea8107004209b426a80dd19d2002c0468014804b009400b8005000224d2012c025004e001400089008033000c083801908b202c2013c00309aa0374135823b013e0522012c005002a000c01280090bba0e9c45e8845020e02c2011c00309aa0374135823f013e33ba00fc003004201ec08380b90456026a001c013000610d44dd40198042220a009c01f002d000e00980270006) (ReplayFast.packedGroup 2 0x1e00280170802004c0fa80090082001c350801a8013004c49a800500121e4c2ed86cf002607cc21a80170c02075460983cb0802001c3218c7511f222fc65d8039181100260018001180a004c480800b00122232005c00300fe1b4c1324009800200c40024007800600142ed8793047a190c64f81488003)) (q (ReplayFast.packedGroup 1 0x10d46098009052607dc4f4801b012a1e04600804511a618640ed830906060aaa000c001000e3284004800f00260014000801b18ee18b400e86b3062d) (ReplayFast.packedGroup 0 0x180130002012a001c0130bfd0006021801300022f6400180010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529290 : (runProg 6 (evenMask 217) (s529290,get4 s529290 0) p529290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h6 h7 h21 h35 h76 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u20 := Z989
  have u84 := Z990
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u71 := (R Z5874 u7 7)
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1213 84),(R Z5042 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u6 Z1940 6),(R u113 Z2614 113)⟩,⟨⟨(R u65 Z434 65),Z3472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5298,Z1381,Z1381⟩,Z2067,Z2813⟩,⟨⟨(R u6 Z682 6),Z3818,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1527,Z5592,Z1527,Z1527⟩,Z2260,(R u106 Z2986 106)⟩,⟨⟨Z823,Z4767,Z823,Z823⟩,⟨Z1636,Z5811,Z1636,Z1636⟩,Z2449,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3302,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1261,Z5087,Z1261,Z1261⟩,(R (R Z2003 u7 7) u35 35),(R u49 Z2682 49)⟩,⟨⟨(R Z484 u42 42),Z3608,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u84 Z1425 84),Z5364,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u109 (R u106 Z2115 106) 109),Z2840⟩,⟨⟨(R Z722 u70 70),Z3852,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1553,Z5639,Z1553,Z1553⟩,Z2285,Z3028⟩,⟨⟨(R u20 Z1000 20),Z4889,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1733 u42 42),Z5854,(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2477,Z3195⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3324,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,Z2035,Z2759⟩,⟨⟨Z534,Z3660,Z534,Z534⟩,⟨(R u85 Z1482 85),Z5417,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u106 Z2180 106),Z2887⟩,⟨⟨(R u71 Z768 71),Z3887,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1572,Z5699,Z1572,Z1572⟩,(R u109 Z2327 109),Z3050⟩,⟨⟨(R u85 Z1051 85),(R Z4916 u76 76),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5875,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u49 Z2496 49),Z3229⟩⟩,⟨⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z3418,(R u71 (R (R Z349 u67 67) u69 69) 71),(R u71 (R (R Z349 u67 67) u69 69) 71)⟩,⟨Z1340,Z5185,Z1340,Z1340⟩,Z2051,Z2786⟩,⟨⟨Z575,Z3756,Z575,Z575⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,(R u99 Z2224 99),(R u113 Z2934 113)⟩,⟨⟨Z794,Z4679,Z794,Z794⟩,⟨Z1601,Z5752,Z1601,Z1601⟩,(R u45 Z2384 45),Z3090⟩,⟨⟨Z1117,(R Z4985 u76 76),Z1117,Z1117⟩,(R u99 Z1852 99),(R u113 Z2549 113),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3288,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1220 84),(R Z5048 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z1956,(R u20 Z2647 20)⟩,⟨⟨(R u65 Z443 65),Z3555,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z5306,Z1385,Z1385⟩,Z2072,Z2819⟩,⟨⟨Z694,Z3823,Z694,Z694⟩,⟨Z1531,Z5603,Z1531,Z1531⟩,(R Z2264 u42 42),Z2994⟩,⟨⟨Z827,Z4798,Z827,Z827⟩,⟨Z1644,Z5816,Z1644,Z1644⟩,Z2455,Z3158⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3308,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1273,Z5104,Z1273,Z1273⟩,(R u99 (R u71 Z2010 71) 99),(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R u106 Z503 106),Z3613,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1438 84),Z5369,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u106 Z2165 106),Z2854⟩,⟨⟨(R Z746 u7 7),Z3856,(R Z746 u7 7),(R Z746 u7 7)⟩,⟨Z1557,Z5643,Z1557,Z1557⟩,(R u109 Z2314 109),Z3033⟩,⟨⟨(R u84 Z1011 84),Z4895,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1737 u42 42),Z5859,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2481,Z3201⟩⟩,⟨⟨⟨(R u6 Z268 6),Z3373,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨Z1320,Z5143,Z1320,Z1320⟩,Z2039,Z2773⟩,⟨⟨Z538,Z3690,Z538,Z538⟩,⟨(R u85 Z1487 85),Z5463,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u106 Z2184 106),Z2891⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,⟨Z1576,Z5726,Z1576,Z1576⟩,(R u45 Z2332 45),Z3055⟩,⟨⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R Z4936 u76 76),(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5880,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,(R u49 Z2505 49),Z3241⟩⟩,⟨⟨⟨(R u6 Z368 6),Z3425,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1354,Z5191,Z1354,Z1354⟩,Z2055,Z2796⟩,⟨⟨Z590,Z3765,Z590,Z590⟩,⟨Z1515,Z5518,Z1515,Z1515⟩,(R u99 Z2232 99),Z2946⟩,⟨⟨Z799,(R Z4740 u76 76),Z799,Z799⟩,⟨Z1606,Z5779,Z1606,Z1606⟩,(R u109 Z2409 109),Z3097⟩,⟨⟨(R u85 (R u71 Z1158 71) 85),(R Z4990 u76 76),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,Z1862,(R u113 Z2554 113),Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3293,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1227 84),(R Z5053 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z1971,(R u84 Z2664 84)⟩,⟨⟨(R u65 Z452 65),Z3561,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z5318,Z1389,Z1389⟩,Z2076,Z2832⟩,⟨⟨Z709,Z3830,Z709,Z709⟩,⟨Z1545,Z5616,Z1545,Z1545⟩,(R Z2268 u42 42),Z3009⟩,⟨⟨(R u84 Z920 84),Z4850,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1652,Z5827,Z1652,Z1652⟩,Z2460,Z3173⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3313,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1285 u81 81),Z5110,(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u99 Z2020 99),(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z512,Z3620,Z512,Z512⟩,⟨Z1474,Z5377,Z1474,Z1474⟩,(R u106 Z2172 106),Z2874⟩,⟨⟨(R u71 Z755 71),Z3866,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1561,Z5647,Z1561,Z1561⟩,(R u109 Z2318 109),Z3041⟩,⟨⟨(R u84 Z1015 84),Z4903,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u106 Z1752 106),Z5865,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2485,Z3207⟩⟩,⟨⟨⟨(R u6 Z272 6),Z3380,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨Z1324,Z5148,Z1324,Z1324⟩,Z2043,Z2777⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z3696,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨Z1496,Z5480,Z1496,Z1496⟩,(R u106 Z2188 106),(R u49 Z2902 49)⟩,⟨⟨Z783,Z4279,Z783,Z783⟩,⟨Z1588,Z5742,Z1588,Z1588⟩,(R u109 Z2358 109),Z3078⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z4947 u76 76),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R Z1843 u35 35),Z5885,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2511 113),Z3246⟩⟩,⟨⟨⟨(R u71 Z387 71),Z3436,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,Z2059,Z2805⟩,⟨⟨(R u109 Z648 109),Z3773,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1519,Z5540,Z1519,Z1519⟩,Z2242,Z2968⟩,⟨⟨Z805,Z4754,Z805,Z805⟩,⟨Z1622,Z5790,Z1622,Z1622⟩,(R u109 Z2419 109),Z3102⟩,⟨⟨(R u85 (R u71 Z1169 71) 85),(R Z5007 u76 76),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,(R u109 Z1905 109),(R u113 Z2558 113),Z3272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3297,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1256,Z5074,Z1256,Z1256⟩,(R Z1975 u70 70),(R u84 Z2673 84)⟩,⟨⟨Z480,Z3602,Z480,Z480⟩,⟨Z1393,Z5343,Z1393,Z1393⟩,Z2080,Z2836⟩,⟨⟨(R Z718 u70 70),Z3847,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1549,Z5624,Z1549,Z1549⟩,Z2273,Z3023⟩,⟨⟨(R Z934 u81 81),Z4871,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1656,Z5831,Z1656,Z1656⟩,Z2471,Z3186⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3318,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1292,Z5122,Z1292,Z1292⟩,Z2031,Z2755⟩,⟨⟨Z520,Z3637,Z520,Z520⟩,⟨(R u85 Z1478 85),Z5389,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u106 Z2176 106),Z2878⟩,⟨⟨(R u71 Z759 71),Z3879,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1565,Z5652,Z1565,Z1565⟩,(R u109 Z2322 109),Z3046⟩,⟨⟨(R u84 Z1019 84),(R Z4910 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1796 99),Z5869,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u49 Z2491 49),Z3216⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3412,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1333,Z5164,Z1333,Z1333⟩,Z2047,Z2782⟩,⟨⟨(R Z564 u67 67),Z3727,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1504,Z5499,Z1504,Z1504⟩,(R u99 Z2217 99),(R u113 Z2927 113)⟩,⟨⟨Z788,Z4605,Z788,Z788⟩,⟨Z1592,Z5748,Z1592,Z1592⟩,(R u109 (R u106 Z2362 106) 109),Z3083⟩,⟨⟨(R u85 Z1106 85),(R Z4974 u76 76),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u99 Z1848 99),Z5889,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2522,Z3258⟩⟩,⟨⟨⟨Z406,Z3460,Z406,Z406⟩,⟨Z1377,Z5267,Z1377,Z1377⟩,Z2063,Z2809⟩,⟨⟨(R u109 Z660 109),Z3813,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1523,Z5573,Z1523,Z1523⟩,Z2250,(R Z2972 u42 42)⟩,⟨⟨Z812,Z4760,Z812,Z812⟩,⟨Z1631,Z5806,Z1631,Z1631⟩,(R u109 Z2423 109),(R u109 Z3134 109)⟩,⟨⟨(R u20 Z1187 20),(R Z5025 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u6 Z1928 6),(R u113 Z2603 113),Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3284,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1214 84),(R Z5043 u76 76),(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u6 Z1943 6),(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R u65 Z437 65),Z3473,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z5299,Z1382,Z1382⟩,Z2068,Z2815⟩,⟨⟨Z683,Z3820,Z683,Z683⟩,⟨Z1528,Z5593,Z1528,Z1528⟩,Z2261,(R u106 Z2988 106)⟩,⟨⟨(R Z824 u76 76),Z4779,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1638,Z5812,Z1638,Z1638⟩,Z2452,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3303,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1262,Z5091,Z1262,Z1262⟩,(R u99 Z2004 99),(R u113 Z2708 113)⟩,⟨⟨(R Z485 u42 42),Z3609,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u84 Z1429 84),Z5365,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u109 (R u106 Z2116 106) 109),Z2842⟩,⟨⟨(R Z723 u70 70),Z3853,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1554,Z5640,Z1554,Z1554⟩,(R Z2293 u76 76),Z3029⟩,⟨⟨(R u84 Z1008 84),Z4890,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1734 u42 42),Z5856,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2478,Z3197⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3326,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1315,Z5138,Z1315,Z1315⟩,Z2036,Z2760⟩,⟨⟨Z535,Z3680,Z535,Z535⟩,⟨(R u85 Z1484 85),Z5437,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u106 Z2181 106),Z2888⟩,⟨⟨(R u71 Z770 71),Z3888,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1573,Z5712,Z1573,Z1573⟩,(R u109 Z2328 109),Z3051⟩,⟨⟨(R u85 Z1053 85),(R Z4917 u76 76),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5876,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R u49 Z2497 49),Z3233⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3420,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1341,Z5187,Z1341,Z1341⟩,Z2052,Z2787⟩,⟨⟨Z578,Z3758,Z578,Z578⟩,⟨Z1511,Z5509,Z1511,Z1511⟩,Z2225,(R u113 Z2937 113)⟩,⟨⟨Z795,Z4715,Z795,Z795⟩,⟨Z1602,Z5756,Z1602,Z1602⟩,(R u45 Z2393 45),Z3091⟩,⟨⟨Z1120,(R Z4986 u76 76),Z1120,Z1120⟩,(R u99 Z1853 99),(R u113 Z2550 113),Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3289,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1221 84),(R Z5049 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z1962,(R u20 Z2648 20)⟩,⟨⟨(R u65 Z446 65),Z3557,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,Z5307,Z1386,Z1386⟩,Z2073,Z2821⟩,⟨⟨Z698,Z3824,Z698,Z698⟩,⟨Z1534,Z5604,Z1534,Z1534⟩,(R Z2265 u42 42),Z2999⟩,⟨⟨(R Z828 u76 76),Z4832,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1647,Z5823,Z1647,Z1647⟩,Z2456,Z3163⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3309,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,Z5105,Z1274,Z1274⟩,(R u71 Z2012 71),(R u113 Z2718 113)⟩,⟨⟨(R u106 Z504 106),Z3614,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1443 u76 76),Z5370,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u106 Z2166 106),Z2865⟩,⟨⟨(R Z749 u7 7),Z3857,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1558,Z5644,Z1558,Z1558⟩,(R u109 Z2315 109),Z3035⟩,⟨⟨(R u84 Z1012 84),Z4897,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u106 Z1749 106),Z5862,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2482,Z3202⟩⟩,⟨⟨⟨(R u6 Z269 6),Z3375,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨Z1321,Z5144,Z1321,Z1321⟩,Z2040,Z2774⟩,⟨⟨Z550,Z3691,Z550,Z550⟩,⟨(R u85 Z1488 85),Z5468,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u106 Z2185 106),Z2892⟩,⟨⟨Z779,(R Z4103 u76 76),Z779,Z779⟩,⟨Z1577,Z5727,Z1577,Z1577⟩,(R u45 Z2333 45),Z3058⟩,⟨⟨(R u85 (R Z1071 u81 81) 85),(R Z4939 u76 76),(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1818,Z5881,Z1818,Z1818⟩,(R u113 Z2506 113),Z3242⟩⟩,⟨⟨⟨(R Z378 u7 7),Z3428,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1357,Z5192,Z1357,Z1357⟩,Z2056,Z2797⟩,⟨⟨Z591,Z3767,Z591,Z591⟩,⟨Z1516,Z5522,Z1516,Z1516⟩,(R u99 Z2233 99),Z2950⟩,⟨⟨Z800,(R Z4742 u76 76),Z800,Z800⟩,⟨Z1609,Z5782,Z1609,Z1609⟩,(R u109 Z2410 109),Z3099⟩,⟨⟨(R u71 Z1163 71),(R Z4993 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1870,(R u113 Z2555 113),Z3269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3294,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z5058,Z1235,Z1235⟩,(R Z1972 u70 70),(R u84 Z2667 84)⟩,⟨⟨Z455,Z3598,Z455,Z455⟩,⟨Z1390,Z5329,Z1390,Z1390⟩,Z2077,Z2833⟩,⟨⟨Z710,Z3842,Z710,Z710⟩,⟨Z1546,Z5619,Z1546,Z1546⟩,(R u106 Z2269 106),Z3020⟩,⟨⟨(R u84 Z921 84),Z4854,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1653,Z5828,Z1653,Z1653⟩,Z2461,Z3176⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3314,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1286 u81 81),Z5112,(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u99 (R u71 Z2021 71) 99),Z2734⟩,⟨⟨Z516,Z3632,Z516,Z516⟩,⟨(R u85 Z1475 85),Z5380,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u106 Z2173 106),Z2875⟩,⟨⟨Z756,Z3868,Z756,Z756⟩,⟨Z1562,Z5648,Z1562,Z1562⟩,(R u109 Z2319 109),Z3042⟩,⟨⟨(R u84 Z1016 84),(R Z4905 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z1753 106),Z5866,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2486,Z3208⟩⟩,⟨⟨⟨(R u6 Z273 6),Z3392,(R u6 Z273 6),(R u6 Z273 6)⟩,⟨Z1326,Z5152,Z1326,Z1326⟩,Z2044,Z2778⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z3716,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1500,Z5482,Z1500,Z1500⟩,Z2189,(R u49 Z2908 49)⟩,⟨⟨Z784,Z4455,Z784,Z784⟩,⟨Z1589,Z5743,Z1589,Z1589⟩,(R u109 Z2359 109),Z3079⟩,⟨⟨Z1076,(R Z4953 u76 76),Z1076,Z1076⟩,⟨(R u99 Z1845 99),Z5886,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u113 Z2512 113),Z3250⟩⟩,⟨⟨⟨(R u71 Z388 71),Z3439,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1371,Z5242,Z1371,Z1371⟩,Z2060,Z2806⟩,⟨⟨(R u109 Z651 109),Z3774,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1520,Z5541,Z1520,Z1520⟩,Z2247,(R Z2969 u42 42)⟩,⟨⟨Z806,Z4757,Z806,Z806⟩,⟨Z1628,Z5792,Z1628,Z1628⟩,(R u109 Z2420 109),Z3103⟩,⟨⟨(R u85 Z1170 85),(R Z5011 u76 76),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u109 Z1911 109),Z2575,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1257,Z5077,Z1257,Z1257⟩,(R Z1976 u70 70),(R u84 Z2674 84)⟩,⟨⟨(R Z481 u42 42),Z3603,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u20 Z1411 20),Z5347,(R u20 Z1411 20),(R u20 Z1411 20)⟩,Z2081,Z2837⟩,⟨⟨(R Z719 u70 70),Z3848,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1550,Z5626,Z1550,Z1550⟩,(R u106 Z2279 106),Z3024⟩,⟨⟨(R u84 Z967 84),Z4872,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1657,Z5834,Z1657,Z1657⟩,Z2473,Z3189⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3320,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1294,Z5123,Z1294,Z1294⟩,Z2032,Z2756⟩,⟨⟨Z522,Z3639,Z522,Z522⟩,⟨Z1479,Z5411,Z1479,Z1479⟩,(R u106 Z2177 106),Z2880⟩,⟨⟨(R u71 Z761 71),Z3880,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1567,Z5662,Z1567,Z1567⟩,(R u109 Z2323 109),Z3047⟩,⟨⟨(R u84 Z1020 84),(R Z4912 u76 76),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1797 99),Z5870,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u49 Z2492 49),Z3218⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3413,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1335,Z5170,Z1335,Z1335⟩,Z2048,Z2783⟩,⟨⟨Z566,Z3729,Z566,Z566⟩,⟨Z1505,Z5502,Z1505,Z1505⟩,(R u99 Z2220 99),(R u113 Z2928 113)⟩,⟨⟨Z790,Z4607,Z790,Z790⟩,⟨Z1595,Z5749,Z1595,Z1595⟩,(R u109 Z2363 109),Z3084⟩,⟨⟨(R u85 Z1107 85),(R Z4975 u76 76),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u99 Z1849 99),Z5890,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u49 Z2527 49),Z3259⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3467,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,Z2064,Z2810⟩,⟨⟨(R u109 Z663 109),Z3814,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1524,Z5577,Z1524,Z1524⟩,Z2251,(R u106 Z2975 106)⟩,⟨⟨Z813,Z4763,Z813,Z813⟩,⟨Z1633,Z5807,Z1633,Z1633⟩,(R u109 Z2424 109),(R u109 Z3139 109)⟩,⟨⟨(R u20 Z1199 20),(R Z5027 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,Z1936,(R u113 (R u99 Z2604 99) 113),Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3285,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1215 84),(R Z5046 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z1951,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u65 Z440 65),Z3475,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5302,Z1383,Z1383⟩,Z2069,Z2816⟩,⟨⟨(R u6 Z685 6),Z3821,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1529,Z5595,Z1529,Z1529⟩,Z2262,(R u106 Z2989 106)⟩,⟨⟨(R Z825 u76 76),Z4787,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1641,Z5813,Z1641,Z1641⟩,Z2453,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3304,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1264,Z5101,Z1264,Z1264⟩,(R u71 Z2007 71),(R u113 Z2712 113)⟩,⟨⟨(R u106 Z492 106),Z3610,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1431 84),Z5367,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u109 Z2122 109),Z2843⟩,⟨⟨Z724,Z3854,Z724,Z724⟩,⟨Z1555,Z5641,Z1555,Z1555⟩,(R u45 Z2297 45),Z3031⟩,⟨⟨(R u84 Z1009 84),Z4893,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1735,Z5857,Z1735,Z1735⟩,Z2479,Z3198⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1317,Z5140,Z1317,Z1317⟩,Z2037,Z2763⟩,⟨⟨Z536,Z3688,Z536,Z536⟩,⟨Z1485,Z5438,Z1485,Z1485⟩,(R u106 Z2182 106),Z2889⟩,⟨⟨Z773,Z3889,Z773,Z773⟩,⟨Z1574,Z5721,Z1574,Z1574⟩,Z2329,Z3052⟩,⟨⟨(R u85 Z1058 85),(R Z4931 u76 76),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5877,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,(R u49 Z2498 49),Z3236⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z3422,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨Z1344,Z5188,Z1344,Z1344⟩,Z2053,Z2791⟩,⟨⟨Z581,Z3760,Z581,Z581⟩,⟨Z1512,Z5515,Z1512,Z1512⟩,(R u99 Z2229 99),(R u113 Z2939 113)⟩,⟨⟨Z796,(R Z4733 u76 76),Z796,Z796⟩,⟨Z1603,Z5757,Z1603,Z1603⟩,(R u45 Z2396 45),Z3094⟩,⟨⟨(R Z1128 u70 70),(R Z4987 u76 76),(R Z1128 u70 70),(R Z1128 u70 70)⟩,Z1855,(R u113 Z2551 113),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1225 84),(R Z5050 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z1964,(R u84 Z2661 84)⟩,⟨⟨(R u65 Z447 65),Z3559,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,Z5311,Z1387,Z1387⟩,Z2074,Z2827⟩,⟨⟨Z700,Z3825,Z700,Z700⟩,⟨Z1536,Z5607,Z1536,Z1536⟩,(R Z2266 u42 42),Z3005⟩,⟨⟨(R Z829 u76 76),Z4833,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1648,Z5824,Z1648,Z1648⟩,Z2457,Z3169⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3310,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1282 u81 81),Z5107,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u99 Z2015 99),(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R u106 Z505 106),Z3615,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,(R u106 Z2170 106),Z2868⟩,⟨⟨(R u71 Z752 71),Z3860,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1559,Z5645,Z1559,Z1559⟩,(R u109 Z2316 109),Z3037⟩,⟨⟨(R u84 Z1013 84),Z4900,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1750,Z5863,Z1750,Z1750⟩,Z2483,Z3205⟩⟩,⟨⟨⟨(R u6 Z270 6),Z3376,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨Z1322,Z5146,Z1322,Z1322⟩,Z2041,Z2775⟩,⟨⟨Z551,Z3692,Z551,Z551⟩,⟨(R u85 Z1490 85),Z5475,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u106 Z2186 106),Z2893⟩,⟨⟨Z780,Z4269,Z780,Z780⟩,⟨Z1578,Z5738,Z1578,Z1578⟩,(R u109 (R u106 Z2356 106) 109),Z3064⟩,⟨⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R Z4941 u76 76),(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨Z1829,Z5882,Z1829,Z1829⟩,(R u113 Z2507 113),Z3243⟩⟩,⟨⟨⟨(R u71 Z384 71),Z3430,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1360,Z5197,Z1360,Z1360⟩,Z2057,Z2801⟩,⟨⟨(R u45 Z622 45),Z3769,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1517,Z5524,Z1517,Z1517⟩,(R u99 Z2235 99),Z2964⟩,⟨⟨Z801,(R Z4745 u76 76),Z801,Z801⟩,⟨Z1610,Z5785,Z1610,Z1610⟩,(R u109 Z2411 109),Z3100⟩,⟨⟨(R u71 Z1165 71),(R Z4997 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u45 Z1873 45),(R u113 Z2556 113),Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3295,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1236,Z5062,Z1236,Z1236⟩,(R Z1973 u70 70),(R u84 Z2670 84)⟩,⟨⟨Z459,Z3599,Z459,Z459⟩,⟨Z1391,Z5330,Z1391,Z1391⟩,Z2078,Z2834⟩,⟨⟨Z713,Z3843,Z713,Z713⟩,⟨Z1547,Z5620,Z1547,Z1547⟩,(R u106 Z2270 106),Z3021⟩,⟨⟨(R u84 Z922 84),Z4858,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1654,Z5829,Z1654,Z1654⟩,Z2467,Z3179⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3315,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1287 u81 81),Z5113,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u99 (R u71 Z2022 71) 99),Z2748⟩,⟨⟨Z518,Z3633,Z518,Z518⟩,⟨Z1476,Z5381,Z1476,Z1476⟩,(R u106 Z2174 106),Z2876⟩,⟨⟨Z757,Z3874,Z757,Z757⟩,⟨Z1563,Z5649,Z1563,Z1563⟩,(R u109 Z2320 109),Z3043⟩,⟨⟨(R u84 Z1017 84),(R Z4907 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z1756 106),Z5867,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2487,Z3210⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3395,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1330,Z5155,Z1330,Z1330⟩,Z2045,Z2780⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z3725,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨Z1502,Z5495,Z1502,Z1502⟩,Z2199,(R u113 Z2921 113)⟩,⟨⟨Z785,Z4555,Z785,Z785⟩,⟨Z1590,Z5745,Z1590,Z1590⟩,(R u109 (R u106 Z2360 106) 109),Z3081⟩,⟨⟨(R u6 Z1096 6),(R Z4961 u76 76),(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R u99 Z1846 99),Z5887,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2515 113),Z3255⟩⟩,⟨⟨⟨(R u71 Z389 71),Z3451,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1373,Z5244,Z1373,Z1373⟩,Z2061,Z2807⟩,⟨⟨(R u109 Z654 109),Z3810,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1521,Z5542,Z1521,Z1521⟩,Z2248,(R Z2970 u42 42)⟩,⟨⟨Z807,Z4758,Z807,Z807⟩,⟨Z1629,Z5803,Z1629,Z1629⟩,(R u109 Z2421 109),Z3104⟩,⟨⟨(R u85 (R u71 Z1171 71) 85),(R Z5023 u76 76),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,(R (R Z1920 u69 69) u97 97),(R u49 Z2586 49),Z3274⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3300,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1259,Z5079,Z1259,Z1259⟩,Z1977,Z2675⟩,⟨⟨(R Z482 u42 42),Z3604,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u20 Z1414 20),Z5352,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2082,Z2838⟩,⟨⟨Z720,Z3849,Z720,Z720⟩,⟨Z1551,Z5627,Z1551,Z1551⟩,(R u106 Z2280 106),Z3025⟩,⟨⟨(R u84 Z971 84),Z4875,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5836,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2474,Z3191⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3322,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1295,Z5124,Z1295,Z1295⟩,Z2033,Z2757⟩,⟨⟨Z531,Z3641,Z531,Z531⟩,⟨Z1480,Z5414,Z1480,Z1480⟩,(R u106 Z2178 106),Z2881⟩,⟨⟨(R u71 Z764 71),Z3881,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1568,Z5676,Z1568,Z1568⟩,(R u109 Z2324 109),Z3048⟩,⟨⟨(R u84 Z1021 84),(R Z4913 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1799 99),Z5871,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u49 Z2494 49),Z3220⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),Z3415,(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,⟨Z1336,Z5179,Z1336,Z1336⟩,Z2049,Z2784⟩,⟨⟨Z569,Z3730,Z569,Z569⟩,⟨Z1506,Z5505,Z1506,Z1506⟩,Z2222,(R u113 Z2930 113)⟩,⟨⟨Z792,Z4611,Z792,Z792⟩,⟨Z1597,Z5750,Z1597,Z1597⟩,(R u109 Z2364 109),Z3085⟩,⟨⟨(R u85 Z1109 85),(R Z4982 u76 76),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u99 Z1850 99),(R u49 Z2528 49),Z3260⟩⟩,⟨⟨⟨(R u1 Z414 1),Z3470,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1379,Z5281,Z1379,Z1379⟩,Z2065,Z2811⟩,⟨⟨(R Z665 u69 69),Z3816,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1525,Z5583,Z1525,Z1525⟩,Z2252,(R u106 Z2978 106)⟩,⟨⟨Z817,Z4764,Z817,Z817⟩,⟨Z1634,Z5808,Z1634,Z1634⟩,Z2435,(R u109 Z3141 109)⟩,⟨⟨(R u20 Z1201 20),(R Z5030 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u6 Z1937 6),(R u113 Z2612 113),Z3281⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3286,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1219 84),(R Z5047 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z1953,(R u20 Z2646 20)⟩,⟨⟨(R u65 Z441 65),Z3553,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,Z5304,Z1384,Z1384⟩,Z2070,Z2818⟩,⟨⟨(R u6 Z688 6),Z3822,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1530,Z5602,Z1530,Z1530⟩,(R Z2263 u42 42),(R u106 Z2991 106)⟩,⟨⟨(R Z826 u76 76),Z4788,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1642,Z5815,Z1642,Z1642⟩,Z2454,Z3153⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3307,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1267,Z5103,Z1267,Z1267⟩,(R u99 Z2009 99),(R u113 Z2713 113)⟩,⟨⟨(R u106 Z495 106),Z3612,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1435 84),Z5368,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u106 Z2164 106),Z2848⟩,⟨⟨Z730,Z3855,Z730,Z730⟩,⟨Z1556,Z5642,Z1556,Z1556⟩,(R u109 Z2313 109),Z3032⟩,⟨⟨(R u84 Z1010 84),Z4894,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1736 u42 42),Z5858,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2480,Z3199⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3372,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1318,Z5142,Z1318,Z1318⟩,Z2038,Z2764⟩,⟨⟨Z537,Z3689,Z537,Z537⟩,⟨Z1486,Z5442,Z1486,Z1486⟩,(R u106 Z2183 106),Z2890⟩,⟨⟨Z777,Z3890,Z777,Z777⟩,⟨Z1575,Z5724,Z1575,Z1575⟩,(R u45 Z2331 45),Z3053⟩,⟨⟨(R u85 Z1064 85),(R Z4932 u76 76),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5879,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,(R u49 Z2499 49),Z3238⟩⟩,⟨⟨⟨Z353,Z3424,Z353,Z353⟩,⟨Z1353,Z5189,Z1353,Z1353⟩,Z2054,Z2795⟩,⟨⟨Z586,Z3764,Z586,Z586⟩,⟨Z1513,Z5516,Z1513,Z1513⟩,(R u99 Z2230 99),Z2942⟩,⟨⟨Z798,(R Z4738 u76 76),Z798,Z798⟩,⟨Z1604,Z5760,Z1604,Z1604⟩,(R u45 Z2397 45),Z3095⟩,⟨⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,Z1861,(R u113 Z2553 113),Z3266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1226 84),(R Z5051 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1967,(R u84 Z2663 84)⟩,⟨⟨(R u65 Z449 65),Z3560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5316,Z1388,Z1388⟩,Z2075,Z2830⟩,⟨⟨Z703,Z3826,Z703,Z703⟩,⟨Z1541,Z5608,Z1541,Z1541⟩,Z2267,Z3006⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4835,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1651,Z5826,Z1651,Z1651⟩,Z2459,Z3171⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3311,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1283 u81 81),Z5109,(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u99 (R u71 Z2016 71) 99),(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R Z506 u76 76),Z3619,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1448,Z5372,Z1448,Z1448⟩,(R u106 Z2171 106),Z2869⟩,⟨⟨Z753,Z3861,Z753,Z753⟩,⟨Z1560,Z5646,Z1560,Z1560⟩,(R u109 Z2317 109),Z3038⟩,⟨⟨(R u84 Z1014 84),Z4902,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1751,Z5864,Z1751,Z1751⟩,Z2484,Z3206⟩⟩,⟨⟨⟨(R u6 Z271 6),Z3378,(R u6 Z271 6),(R u6 Z271 6)⟩,⟨Z1323,Z5147,Z1323,Z1323⟩,Z2042,Z2776⟩,⟨⟨Z557,Z3694,Z557,Z557⟩,⟨(R u85 Z1491 85),Z5477,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R u106 Z2187 106),(R u49 Z2895 49)⟩,⟨⟨Z782,Z4271,Z782,Z782⟩,⟨Z1579,Z5739,Z1579,Z1579⟩,(R u109 Z2357 109),Z3077⟩,⟨⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),(R Z4943 u76 76),(R u85 (R (R Z1074 u69 69) u81 81) 85),(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨(R Z1841 u35 35),Z5884,(R Z1841 u35 35),(R Z1841 u35 35)⟩,(R u113 Z2508 113),Z3244⟩⟩,⟨⟨⟨(R u71 Z386 71),Z3433,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1368,Z5231,Z1368,Z1368⟩,Z2058,Z2804⟩,⟨⟨(R u45 Z628 45),Z3771,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,Z5527,Z1518,Z1518⟩,Z2238,(R Z2967 u42 42)⟩,⟨⟨Z803,(R Z4746 u76 76),Z803,Z803⟩,⟨Z1616,Z5787,Z1616,Z1616⟩,(R u109 Z2412 109),Z3101⟩,⟨⟨(R u85 (R u71 Z1167 71) 85),(R Z5003 u76 76),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,(R u109 Z1899 109),(R u113 Z2557 113),Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3296,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1248,Z5072,Z1248,Z1248⟩,(R Z1974 u70 70),(R u84 Z2672 84)⟩,⟨⟨Z471,Z3601,Z471,Z471⟩,⟨Z1392,Z5341,Z1392,Z1392⟩,Z2079,Z2835⟩,⟨⟨Z716,Z3845,Z716,Z716⟩,⟨Z1548,Z5621,Z1548,Z1548⟩,(R u106 Z2271 106),Z3022⟩,⟨⟨(R u84 Z923 84),Z4863,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1655,Z5830,Z1655,Z1655⟩,Z2469,Z3180⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3316,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1288,Z5114,Z1288,Z1288⟩,Z2030,Z2754⟩,⟨⟨Z519,Z3635,Z519,Z519⟩,⟨Z1477,Z5386,Z1477,Z1477⟩,(R u106 Z2175 106),Z2877⟩,⟨⟨(R u71 Z758 71),Z3875,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1564,Z5651,Z1564,Z1564⟩,(R u109 Z2321 109),Z3044⟩,⟨⟨(R u84 Z1018 84),(R Z4908 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1761 u97 97),Z5868,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2490 49),Z3211⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3399,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1332,Z5161,Z1332,Z1332⟩,Z2046,Z2781⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z3726,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1503,Z5498,Z1503,Z1503⟩,(R Z2214 u35 35),(R u113 Z2924 113)⟩,⟨⟨Z786,Z4603,Z786,Z786⟩,⟨Z1591,Z5746,Z1591,Z1591⟩,(R u109 (R u106 Z2361 106) 109),Z3082⟩,⟨⟨(R u85 Z1104 85),(R Z4966 u76 76),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u99 Z1847 99),Z5888,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3256⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3452,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1374,Z5263,Z1374,Z1374⟩,Z2062,Z2808⟩,⟨⟨(R u109 Z657 109),Z3811,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1522,Z5560,Z1522,Z1522⟩,Z2249,(R Z2971 u42 42)⟩,⟨⟨Z811,Z4759,Z811,Z811⟩,⟨Z1630,Z5804,Z1630,Z1630⟩,(R u109 Z2422 109),(R u45 Z3108 45)⟩,⟨⟨(R u71 Z1174 71),(R Z5024 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z1924,(R u113 Z2602 113),Z3275⟩⟩⟩,⟨⟨⟨⟨Z35,Z3301,Z35,Z35⟩,⟨Z1260,Z5086,Z1260,Z1260⟩,(R Z2001 u7 7),Z2681⟩,⟨⟨(R Z483 u42 42),Z3606,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1422 84),Z5363,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u109 (R u106 Z2110 106) 109),Z2839⟩,⟨⟨(R Z721 u70 70),Z3850,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1552,Z5638,Z1552,Z1552⟩,(R u106 Z2282 106),Z3026⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4877,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,Z2476,Z3193⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3323,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1298,Z5128,Z1298,Z1298⟩,Z2034,Z2758⟩,⟨⟨Z533,Z3654,Z533,Z533⟩,⟨(R u85 Z1481 85),Z5416,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u106 Z2179 106),Z2883⟩,⟨⟨(R u71 Z767 71),Z3886,(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1569,Z5679,Z1569,Z1569⟩,(R u109 Z2325 109),Z3049⟩,⟨⟨(R u84 Z1022 84),(R Z4915 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1808 99),Z5872,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u49 Z2495 49),Z3222⟩⟩,⟨⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z3417,(R u71 (R (R Z348 u67 67) u69 69) 71),(R u71 (R (R Z348 u67 67) u69 69) 71)⟩,⟨Z1337,Z5182,Z1337,Z1337⟩,Z2050,Z2785⟩,⟨⟨Z572,Z3732,Z572,Z572⟩,⟨Z1507,Z5507,Z1507,Z1507⟩,(R u99 Z2223 99),(R u113 Z2933 113)⟩,⟨⟨Z793,Z4677,Z793,Z793⟩,⟨Z1598,Z5751,Z1598,Z1598⟩,(R u109 Z2365 109),Z3089⟩,⟨⟨(R u85 Z1111 85),(R Z4983 u76 76),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u99 Z1851 99),(R u49 Z2530 49),Z3261⟩⟩,⟨⟨⟨(R u1 Z420 1),Z3471,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1380,Z5284,Z1380,Z1380⟩,Z2066,Z2812⟩,⟨⟨Z671,Z3817,Z671,Z671⟩,⟨Z1526,Z5585,Z1526,Z1526⟩,Z2259,(R u106 Z2984 106)⟩,⟨⟨Z818,Z4766,Z818,Z818⟩,⟨Z1635,Z5810,Z1635,Z1635⟩,Z2443,(R u109 Z3143 109)⟩,⟨⟨(R u84 Z1209 84),(R Z5031 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u6 Z1939 6),(R u113 (R u99 Z2613 99) 113),Z3282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529290 ok529290)
