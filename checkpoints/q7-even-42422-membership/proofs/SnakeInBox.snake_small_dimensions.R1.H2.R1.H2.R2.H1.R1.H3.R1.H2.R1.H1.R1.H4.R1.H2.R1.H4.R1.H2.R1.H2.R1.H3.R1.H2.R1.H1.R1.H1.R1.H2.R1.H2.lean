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
private def s523846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 16174686381) (lf 7527082315773431414812) (lf 16174686381) (lf 16174686381)) (lf 1062963875027697860) (lf 132507057823917)) (node (node (lf 5436088337) (lf 3490145) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1761491) (lf 9445818464107210014928)) (node (node (lf 6862900449933387776138) (lf 1144014369366392867) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084401006900703232156) (lf 9371873831031705026614) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2072797) (lf 2039929)) (node (node (lf 1008911880453062800) (lf 7600878292670588829712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115557105825) (lf 9298240000213807661152) (lf 106115557105825) (lf 106115557105825)) (lf 1876069) (lf 9445881521099197104318))) (node (node (node (lf 565253) (lf 3391773) (lf 565253) (lf 565253)) (node (lf 1089973376620331187) (lf 7527046288075924013086) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1712209) (lf 69826572574767)) (node (node (lf 12013723795) (lf 3211631) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8855355984270085161004) (lf 105016045559963) (lf 105016045559963)) (lf 1761367) (lf 16577880243)) (node (node (lf 990895282853224602) (lf 1116971880478343184) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 34638307647519) (lf 9371846814931498893376) (lf 34638307647519) (lf 34638307647519)) (lf 17114587343) (lf 16980599019)) (node (node (lf 1450151) (lf 8855337954478412857360) (lf 1450151) (lf 1450151)) (node (lf 13758931077) (lf 1933420) (lf 13758931077) (lf 13758931077)) (lf 7986864231) (lf 70926889525345))) (node (node (node (lf 4899086345) (lf 3277117) (lf 4899086345) (lf 4899086345)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (lf 62127843385361) (lf 140203773485263)) (node (node (lf 47830433718291) (lf 3228023) (lf 47830433718291) (lf 47830433718291)) (node (lf 35738222026797) (lf 9371810776238875213870) (lf 35738222026797) (lf 35738222026797)) (lf 15101255881) (lf 16980549861)) (node (node (lf 999887088878043286) (lf 6715326490739862650896) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115691307167) (lf 9372081002112122585152) (lf 106115691307167) (lf 106115691307167)) (lf 15101305041) (lf 141304224719085)) (node (node (lf 15772115117) (lf 9298239956233342550032) (lf 15772115117) (lf 15772115117)) (lf 1477224663142137864) (lf 16175145189) (lf 141304224751857))) (node (node (node (lf 1207006484530167812) (lf 3293509) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 135802102669491) (lf 9298086841542593069086) (lf 135802102669491) (lf 135802102669491)) (lf 132505178595473) (lf 70926084186193)) (node (node (lf 963870385950048390) (lf 927820693310300176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 95509714830349899919622172) (lf 9371810779537410097204) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1826971) (lf 136905775538359)) (node (node (lf 87046200935750735069642768) (lf 6862972500923845558288) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371810785588483047582) (lf 8855446073854818779212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 942183) (lf 69826975227967)) (node (node (lf 1433647) (lf 1144019866924613656) (lf 1433647) (lf 1433647)) (lf 13893197963) (lf 1925323) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3326229) (lf 286727) (lf 286727)) (node (lf 8855301943827497320592) (lf 9150404801462079504412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1695823) (lf 139104127590605)) (node (node (lf 114359947894920) (lf 3195235) (lf 114359947894920) (lf 114359947894920)) (node (lf 4362543129) (lf 9150404810258172526636) (lf 4362543129) (lf 4362543129)) (lf 1728661) (lf 9445818464106941382832)) (node (node (lf 4093911069) (lf 918844280247222307) (lf 4093911069) (lf 4093911069)) (node (lf 9298010295745849426076) (lf 9372026953419035902006) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16980353181) (lf 141303956300021)) (node (node (lf 12148056197) (lf 9371765723749927010320) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 9298276037806919712880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7852564549) (lf 70927023841393))) (node (node (node (lf 11074183301) (lf 3211553) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 8855220868584682405918) (lf 1482805) (lf 1482805)) (lf 53331750412361) (lf 110621361578709332567834702)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 9298239971626505338924) (lf 138001394393267) (lf 138001394393267)) (lf 1761491) (lf 66528306159669)) (node (node (lf 2214846487) (lf 6641530507245635469328) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856891438) (lf 9298077853035035983936) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 70925010329681) (lf 17114816699)) (node (node (lf 1450149) (lf 8855355968876922372112) (lf 1450149) (lf 1450149)) (node (lf 13893181575) (lf 2097280) (lf 13893181575) (lf 13893181575)) (lf 16577847527) (lf 70926621089857))) (node (node (node (lf 13490069641) (lf 3211583) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424759972) (lf 9371810767442782191646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 101553901283135817486237712) (lf 131407143362735)) (node (node (lf 47832447049751) (lf 3342711) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064438813) (lf 9371864819434403758126) (lf 33539064438813) (lf 33539064438813)) (lf 2040009) (lf 66528440377399)) (node (node (lf 1318945) (lf 8264852992934283558928) (lf 1318945) (lf 1318945)) (node (lf 105015911309471) (lf 9371864833728054919240) (lf 105015911309471) (lf 105015911309471)) (lf 141302345474209) (lf 139104664527069)) (node (node (lf 128655344107658) (lf 711654505045000216) (lf 128655344107658) (lf 128655344107658)) (lf 13490495625) (lf 16175145161) (lf 9482770506746634698944))) (node (node (node (lf 5301985297) (lf 3359055) (lf 5301985297) (lf 5301985297)) (node (lf 105015642841239) (lf 9298239963929923944478) (lf 105015642841239) (lf 105015642841239)) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 10330428900450345598996) (lf 783712100156727324) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557187741) (lf 9372062981116543303732) (lf 106115557187741) (lf 106115557187741)) (lf 1663131) (lf 136905775440055)) (node (node (lf 88521357631633) (lf 8855220860888101011472) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862583869) (lf 9372026965513663807564) (lf 70922862583869) (lf 70922862583869)) (lf 876611) (lf 141304358953151)) (node (node (lf 12819226791) (lf 1117010363385823256) (lf 12819226791) (lf 12819226791)) (lf 5436448837) (lf 68726792429645) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 1138821) (lf 1138821)) (node (lf 92484965266054652776169490) (lf 9298023790048298139676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 936845490254913672) (lf 3342691) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16711622839) (lf 7527136367765052981292) (lf 16711622839) (lf 16711622839)) (lf 1810581) (lf 7852679219)) (node (node (lf 103914654638235) (lf 1080977167783411747) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244511) (lf 9371810782835944980538) (lf 35738356244511) (lf 35738356244511)) (lf 6510338079) (lf 16712130745)) (node (node (lf 11745419399) (lf 7527136352371890192400) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 1212436) (lf 565315) (lf 565315)) (lf 16443613413) (lf 70927023808609))) (node (node (node (lf 1105927) (lf 3195187) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 7527091324072197799966) (lf 64324987412501) (lf 64324987412501)) (lf 62127843434513) (lf 110621361578709332299202606)) (node (node (lf 10182728842672787832836) (lf 3178869) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001528610995) (lf 9371756733043346669614) (lf 138001528610995) (lf 138001528610995)) (lf 1761431) (lf 13724936103172250681396)) (node (node (lf 86441664369572614550798358) (lf 7600761199080276983824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96114251522628260181950494) (lf 9298086860234290741312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 12986944728738600452128) (lf 70926889558125)) (node (node (lf 1515697) (lf 8265069165716397735952) (lf 1515697) (lf 1515697)) (lf 15503908999) (lf 1892519) (lf 116061638510497148122693696))) (node (node (node (lf 3020136465) (lf 3350935) (lf 3020136465) (lf 3020136465)) (node (lf 9002857885867424645268) (lf 9298059819944828796958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709085573325) (lf 8855513644349823500462)) (node (node (lf 84023517546408279848181766) (lf 3219847) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (lf 761939) (lf 113039213253971786519593046)) (node (node (lf 53328528793625) (lf 9371657637358869921808) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551866527) (lf 9371954905720602493000) (lf 140200551866527) (lf 140200551866527)) (lf 141302345375905) (lf 9445872513900345131196)) (node (node (lf 12685025453) (lf 864777994168942616) (lf 12685025453) (lf 12685025453)) (lf 1646729) (lf 7449976939) (lf 3187075))) (node (node (node (lf 1216014783430656006) (lf 3260753) (lf 1216014783430656006) (lf 1216014783430656006)) (node (lf 135801968418967) (lf 7527055302971760164908) (lf 135801968418967) (lf 135801968418967)) (lf 132505178546321) (lf 132507191877809)) (node (node (lf 3959660571) (lf 783713199668355102) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021045) (lf 9371810780636921724982) (lf 139100906021045) (lf 139100906021045)) (lf 6510321741) (lf 140204310323383)) (node (node (lf 123705863954577) (lf 7600869285471334072336) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241696) (lf 8855446074954330406990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 106994141370981130044981282) (lf 140204578889967)) (node (node (lf 1450033) (lf 9150359765465805717532) (lf 1450033) (lf 1450033)) (lf 130306155323595) (lf 110016382146554406048989228) (lf 3326221)))) (node (node (node (node (lf 1204363) (lf 3408153) (lf 1204363) (lf 1204363)) (node (lf 92487031319406406267060242) (lf 9372062967922403770396) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 131406606508239) (lf 9298240007367613317292)) (node (node (lf 3422740499) (lf 3260781) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 8855301941074556616748) (lf 1531963) (lf 1531963)) (lf 16443482309) (lf 16443662547)) (node (node (lf 121508719730837) (lf 702640708586242064) (lf 121508719730837) (lf 121508719730837)) (node (lf 69823350956063) (lf 9298239979323086733370) (lf 69823350956063) (lf 69823350956063)) (lf 17114603743) (lf 17249018041)) (node (node (lf 1035927981531652230) (lf 9298023783451228373008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 97926681079912863791333380) (lf 1540156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 70927023611969))) (node (node (node (lf 11208417415) (lf 3326259) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025331) (lf 9150404802561591132190) (lf 134702591025331) (lf 134702591025331)) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 10537312389) (lf 3309941) (lf 10537312389) (lf 10537312389)) (node (lf 16845856947) (lf 8265006131814288850990) (lf 16845856947) (lf 16845856947)) (lf 16577650839) (lf 16980549875)) (node (node (lf 122606352326807) (lf 9297861653864642740240) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200686117051) (lf 9298239982621621616704) (lf 140200686117051) (lf 140200686117051)) (lf 15101321425) (lf 141304224768237)) (node (node (lf 1908921) (lf 8855446040869469945872) (lf 1908921) (lf 1908921)) (lf 126458200129670) (lf 7584161865) (lf 141304358969585))) (node (node (node (lf 1206988891270283268) (lf 3178821) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 65424633258007) (lf 9298077834343338311710) (lf 65424633258007) (lf 65424633258007)) (lf 132505178595529) (lf 1974385)) (node (node (lf 118209782210711) (lf 3244417) (lf 118209782210711) (lf 118209782210711)) (node (lf 68723570745373) (lf 9372026949020989390894) (lf 68723570745373) (lf 68723570745373)) (lf 2056413) (lf 113039213253971785714155574)) (node (node (lf 53328528777241) (lf 8855211853688846254096) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551768223) (lf 8855365009061525962828) (lf 140200551768223) (lf 140200551768223)) (lf 942181) (lf 2089087)) (node (node (lf 15906349229) (lf 1116987273641295896) (lf 15906349229) (lf 15906349229)) (lf 13893214411) (lf 16846282987) (lf 3252619))) (node (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (node (lf 135801968320663) (lf 9297942734051098345516) (lf 135801968320663) (lf 135801968320663)) (lf 8855446076609906966672) (lf 141303419347121)) (node (node (lf 10671579283) (lf 1116987273641484332) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472877) (lf 8855355989767643299894) (lf 139101174472877) (lf 139101174472877)) (lf 15101305037) (lf 9372063017957968232630)) (node (node (lf 1008894837821505680) (lf 9150395787665754980368) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421857) (lf 9298239990318203011150) (lf 106115691421857) (lf 106115691421857)) (lf 1925351) (lf 140204310257855)) (node (node (lf 11879702673) (lf 8264925057125391384604) (lf 11879702673) (lf 11879702673)) (lf 130306960662733) (lf 139104396091627) (lf 3260687))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (node (lf 12953460881) (lf 7600869292068403839004) (lf 12953460881) (lf 12953460881)) (lf 1062970472298815690) (lf 139104396091597)) (node (node (lf 114909770817673) (lf 3514795) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728659) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 918839882200645667) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 9150548930943806783542) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1810589) (lf 70926621139061)) (node (node (lf 417827) (lf 8855256889685120040976) (lf 417827) (lf 417827)) (node (lf 141300197728417) (lf 9372026976508780085344) (lf 141300197728417) (lf 141300197728417)) (lf 7047258181) (lf 9445881518900173848766))) (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177462849682) (lf 9150359766565317345310) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 44535523156041) (lf 62129856700463)) (node (node (lf 14161207443) (lf 3244399) (lf 14161207443) (lf 14161207443)) (node (lf 138001528627387) (lf 9298086849239174463532) (lf 138001528627387) (lf 138001528627387)) (lf 1540295950055694418) (lf 16846315699)) (node (node (lf 990895282651873428) (lf 5829873768000938803216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 69823216672815) (lf 7600977398250670227520) (lf 69823216672815) (lf 69823216672815)) (lf 14966972575) (lf 16980598971)) (node (node (lf 1515687) (lf 9371846788543219826704) (lf 1515687) (lf 1515687)) (node (lf 1026932878649892996) (lf 1949806) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040927463) (lf 70926889525313))) (node (node (node (lf 4899151881) (lf 3309885) (lf 4899151881) (lf 4899151881)) (node (lf 134702322573477) (lf 8855301933377975222302) (lf 134702322573477) (lf 134702322573477)) (lf 62128917192721) (lf 131407411798191)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738222026781) (lf 9371846805035894243374) (lf 35738222026781) (lf 35738222026781)) (lf 16711950551) (lf 16980549813)) (node (node (lf 999903581619609754) (lf 6862900443329807499280) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 140200686117039) (lf 8855355999663247949896) (lf 140200686117039) (lf 140200686117039)) (lf 17248821469) (lf 141304224719037)) (node (node (lf 102266259734666) (lf 9372026932528314974224) (lf 102266259734666) (lf 102266259734666)) (lf 1477237857751474184) (lf 16712016101) (lf 9482770506747171700960))) (node (node (node (lf 3154255879) (lf 3342661) (lf 3154255879) (lf 3154255879)) (node (lf 105015777091735) (lf 8855401012569777553438) (lf 105015777091735) (lf 105015777091735)) (lf 123709085556937) (lf 111225898279994892218925104)) (node (node (lf 963870386419851398) (lf 927820693310562320) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95509714816837451367415836) (lf 8265069185507607035956) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1728715) (lf 140204444672231)) (node (node (lf 87046201075363972919820312) (lf 7084333429808762830864) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9371806279240076607646) (lf 9150593979034708475980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 843843) (lf 141304358985967)) (node (node (lf 7449600047) (lf 1080976068271767576) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228362) (lf 1941613) (lf 3326211)))) (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 1466419) (lf 7600923335263932383260) (lf 1466419) (lf 1466419)) (lf 7449747535) (lf 130307497500845)) (node (node (lf 114361021636744) (lf 3228003) (lf 114361021636744) (lf 114361021636744)) (node (lf 8120639513) (lf 7084387488397454164012) (lf 8120639513) (lf 8120639513)) (lf 16443400389) (lf 9445818463007429755056)) (node (node (lf 4093878293) (lf 927853678659469347) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808193998979228) (lf 9372062982216054931510) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6510338135) (lf 16712130805)) (node (node (lf 15369412773) (lf 8264979093723850162192) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595480224) (lf 9372063014101892137072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906709733) (lf 70927023841377))) (node (node (node (lf 13221666949) (lf 3244321) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 9150368773764572102686) (lf 64325255864371) (lf 64325255864371)) (lf 62127843434569) (lf 110621361578709332567834670)) (node (node (lf 15944596496389) (lf 3342703) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107355) (lf 9372026947921477763116) (lf 12685107355) (lf 12685107355)) (lf 1827031) (lf 68727597867061)) (node (node (lf 34636831121431) (lf 6862891436130552741904) (lf 34636831121431) (lf 34636831121431)) (node (lf 96114251527134608856891422) (lf 8265069192104676802624) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 70925010313297) (lf 16846315707)) (node (node (lf 1515685) (lf 9150503874056812068880) (lf 1515685) (lf 1515685)) (lf 14430052487) (lf 1958119) (lf 70926620958785))) (node (node (node (lf 900799099506311300) (lf 3244351) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002857885867424759956) (lf 7527172388865490616350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 101553901350691461298487312) (lf 140203773255855)) (node (node (lf 84022336846697872777953286) (lf 3424633) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738221977645) (lf 8265069182209072152622) (lf 35738221977645) (lf 35738221977645)) (lf 16711950537) (lf 69827109511255)) (node (node (lf 35736342749213) (lf 8855148803294062952464) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551866551) (lf 8265069196502723313736) (lf 140200551866551) (lf 140200551866551)) (lf 17248821457) (lf 139104664527037)) (node (node (lf 128655344124042) (lf 783712100156669976) (lf 128655344124042) (lf 128655344124042)) (lf 1712329) (lf 16712016073) (lf 9482770504547611443392))) (node (node (node (lf 5301985311) (lf 3178833) (lf 5301985311) (lf 5301985311)) (node (lf 135802505322675) (lf 9372026940224896368670) (lf 135802505322675) (lf 135802505322675)) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 10330428900450345598984) (lf 927827290380066844) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139101174472891) (lf 8855274924974350483510) (lf 139101174472891) (lf 139101174472891)) (lf 2056347) (lf 140204310421719)) (node (node (lf 106113677910173) (lf 9150368766067990708240) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862583841) (lf 9298276018015710412876) (lf 70922862583841) (lf 70922862583841)) (lf 876579) (lf 141304358887647)) (node (node (lf 16040452263) (lf 7084261378811794538524) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 68726792233005) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 1204357) (lf 1204357)) (node (lf 92487031319406406334308386) (lf 9371810766343270563868) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 131405666967755) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 7600923344060025405484) (lf 12953526453) (lf 12953526453)) (lf 2007237) (lf 7986896947)) (node (node (lf 103914386186389) (lf 1080977167783411779) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356211759) (lf 8265042167208377647162) (lf 35738356211759) (lf 35738356211759)) (lf 6376054863) (lf 17249018101)) (node (node (lf 15503581351) (lf 8265006115321614434320) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1228822) (lf 1613893) (lf 1613893)) (lf 15906676933) (lf 70927023808577))) (node (node (node (lf 188423) (lf 3227955) (lf 188423) (lf 188423)) (node (lf 64325524299797) (lf 7600878300367170224158) (lf 64325524299797) (lf 64325524299797)) (lf 53331750395977) (lf 110621361574202983892762670)) (node (node (lf 10182836929063844724740) (lf 3195253) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819325083) (lf 9371765740242601426990) (lf 12819325083) (lf 12819325083)) (lf 16577650899) (lf 13724918087124272316468)) (node (node (lf 88521357615255) (lf 7895909104260166680592) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691405495) (lf 9298122889031309770816) (lf 106115691405495) (lf 106115691405495)) (lf 106390194929471084095471648) (lf 70926889558077)) (node (node (lf 1450121) (lf 8855364976076177129488) (lf 1450121) (lf 1450121)) (lf 126458200178888) (lf 1908841) (lf 141304359002361))) (node (node (node (lf 5167620113) (lf 3375425) (lf 5167620113) (lf 5167620113)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (lf 132505178595533) (lf 9372026984762365821102)) (node (node (lf 84023517546408279781031942) (lf 3416479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661785629) (lf 9371954891426951331886) (lf 33538661785629) (lf 33538661785629)) (lf 761931) (lf 113039213253971786519593014)) (node (node (lf 53328528793617) (lf 6420241635954756255760) (lf 53328528793617) (lf 53328528793617)) (node (lf 105015642808479) (lf 9372026963314640552008) (lf 105015642808479) (lf 105015642808479)) (lf 9445746397716005126304) (lf 9445872513900345000124)) (node (node (lf 15906250925) (lf 1080950779503951896) (lf 15906250925) (lf 15906250925)) (lf 14027399365) (lf 16040960235) (lf 3195139))) (node (node (node (lf 1216014783430770704) (lf 3293521) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015642742935) (lf 7600842279266732589100) (lf 105015642742935) (lf 105015642742935)) (lf 132506252353681) (lf 141303419347177)) (node (node (lf 10671595675) (lf 1144001175226703902) (lf 10671595675) (lf 10671595675)) (node (lf 139100906021021) (lf 7600977392753112088630) (lf 139100906021021) (lf 139100906021021)) (lf 8389402717) (lf 140204310192311)) (node (node (lf 123705863938193) (lf 7896017190651223769104) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288176160) (lf 9150593980134220103758) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1892581) (lf 140204578889919)) (node (node (lf 7583703057) (lf 9371720694350722990108) (lf 7583703057) (lf 7583703057)) (lf 130305886871749) (lf 110016824881924623630434348) (lf 3162383)))) (node (node (node (node (lf 80273610948740) (lf 3424537) (lf 80273610948740) (lf 80273610948740)) (node (lf 102816619602099) (lf 6420241643651337650206) (lf 102816619602099) (lf 102816619602099)) (lf 16040714443) (lf 1957999)) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399027) (lf 9150449846254446313516) (lf 34638710399027) (lf 34638710399027)) (lf 16443482261) (lf 16443662515)) (node (node (lf 846764701413228692) (lf 711647907975200784) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576148527) (lf 9372026955618059157562) (lf 34638576148527) (lf 34638576148527)) (lf 14967038159) (lf 9445854497302812360888)) (node (node (lf 466993) (lf 9371810759746200797200) (lf 466993) (lf 466993)) (node (lf 11953940559313576148996) (lf 1556542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15369543845) (lf 70926889590897))) (node (node (node (lf 1237127) (lf 3178813) (lf 1237127) (lf 1237127)) (node (lf 103915996995749) (lf 9371765731446508404766) (lf 103915996995749) (lf 103915996995749)) (lf 53331750395921) (lf 140203907735759)) (node (node (lf 12147925125) (lf 3342709) (lf 12147925125) (lf 12147925125)) (node (lf 9224227824150620029082) (lf 8855301942174068244526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1843415) (lf 139104664576181)) (node (node (lf 122608365609119) (lf 9371648630159615164432) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691372719) (lf 9372026958916594040896) (lf 106115691372719) (lf 106115691372719)) (lf 17248821471) (lf 141304224768189)) (node (node (lf 1908873) (lf 9298167898639304491024) (lf 1908873) (lf 1908873)) (lf 126458200178822) (lf 8121032777) (lf 141304358969569))) (node (node (node (lf 1207006483456327684) (lf 3195205) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 65425170161687) (lf 9371864810638310735902) (lf 65425170161687) (lf 65425170161687)) (lf 114912858284177) (lf 70926084202605)) (node (node (lf 819742003734659206) (lf 702640709056036880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 95507501207548606221221916) (lf 9372062977818008420398) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1810587) (lf 113039213249465437307715638)) (node (node (lf 35736342700049) (lf 9150359758868735950864) (lf 35736342700049) (lf 35736342700049)) (node (lf 9371810785588751548590) (lf 9150512914241415659596) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 827459) (lf 70927023792239)) (node (node (lf 130304812916909) (lf 1144009971319816216) (lf 130304812916909) (lf 130304812916909)) (lf 15772262603) (lf 16040943819) (lf 3260675))) (node (node (node (lf 270353) (lf 3375457) (lf 270353) (lf 270353)) (node (lf 7010591510958326464662) (lf 9371729710346070769708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8855446076609906933904) (lf 132507057660081)) (node (node (lf 10671579275) (lf 1116991671687995444) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472861) (lf 9150503894947532996662) (lf 139101174472861) (lf 139101174472861)) (lf 16980386013) (lf 9150697582724241866934)) (node (node (lf 1008911880453079196) (lf 9371756716550672252944) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744829) (lf 9372026966613175435342) (lf 141300197744829) (lf 141300197744829)) (lf 1990887) (lf 9445881521099734106334)) (node (node (lf 16174686383) (lf 9150368772665060474908) (lf 16174686383) (lf 16174686383)) (lf 130306960629957) (lf 132507057873101) (lf 3293455))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 286725) (lf 286725)) (node (lf 16174817457) (lf 9297969746852769595420) (lf 16174817457) (lf 16174817457)) (lf 1062970472097464516) (lf 139104396091565)) (node (node (lf 114910844690577) (lf 3539297) (lf 114910844690577) (lf 114910844690577)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728709) (lf 8892402629997261095088)) (node (node (lf 2214830101) (lf 927847081589604387) (lf 2214830101) (lf 2214830101)) (node (lf 9298023808194401697948) (lf 9371954895824997842998) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980353229) (lf 13872528070710259417144)) (node (node (lf 12148121765) (lf 9150404794865009737744) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 9298276029010826690656) (lf 141300197630113) (lf 141300197630113)) (lf 7852630117) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3359007) (lf 10000343173) (lf 10000343173)) (node (lf 1089973376486105234) (lf 7084333437505344225310) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 53331750412365) (lf 69826438324303)) (node (node (lf 12013756563) (lf 3260783) (lf 12013756563) (lf 12013756563)) (node (lf 12685107379) (lf 8855446056262632734764) (lf 12685107379) (lf 12685107379)) (lf 12618104422856248672278) (lf 16309182643)) (node (node (lf 990895282853224596) (lf 6346382602065745772560) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 69823216607263) (lf 8265060184905422045248) (lf 69823216607263) (lf 69823216607263)) (lf 17114587295) (lf 17114816755)) (node (node (lf 1368201) (lf 7600977371862391160848) (lf 1368201) (lf 1368201)) (node (lf 14430101705) (lf 1998964) (lf 14430101705) (lf 14430101705)) (lf 16577798375) (lf 70926889394241))) (node (node (node (lf 9731907719) (lf 3326269) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573461) (lf 9150449838557864919070) (lf 134702322573461) (lf 134702322573461)) (lf 101553901350691461298487368) (lf 140203773452495)) (node (node (lf 47830836387863) (lf 3277175) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723839311931) (lf 8855355985369596788782) (lf 68723839311931) (lf 68723839311931)) (lf 1843401) (lf 9298276040563618513076)) (node (node (lf 999903581619609750) (lf 7084261372214724771856) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 140200686117023) (lf 9150503904843137646664) (lf 140200686117023) (lf 140200686117023)) (lf 15101304993) (lf 141304224653533)) (node (node (lf 128655344124076) (lf 9298275985030361579536) (lf 128655344124076) (lf 128655344124076)) (lf 14027399365) (lf 15638241481) (lf 9482770506747171700928))) (node (node (node (lf 3154370577) (lf 3375433) (lf 3154370577) (lf 3154370577)) (node (lf 135802102669463) (lf 8855446048566051340318) (lf 135802102669463) (lf 135802102669463)) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 7896026205551422750854) (lf 136347495456792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899516968988) (lf 9150548929844295155764) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056403) (lf 140204444672215)) (node (node (lf 87046201075363972919820304) (lf 7527055287578597376016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 9150666036628746534988) (lf 1581121) (lf 1581121)) (lf 843811) (lf 141304358985919)) (node (node (lf 12819243183) (lf 1117004865827602456) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 68727060930637) (lf 3350935)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 32439284441139) (lf 8265006121918684200988) (lf 32439284441139) (lf 32439284441139)) (lf 7449862223) (lf 139104127393965)) (node (node (lf 114361021759633) (lf 3260771) (lf 114361021759633) (lf 114361021759633)) (node (lf 12416639157) (lf 9150422824656682041388) (lf 12416639157) (lf 12416639157)) (lf 1810629) (lf 1990771)) (node (node (lf 85837127663781805736280084) (lf 1008918473160097827) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (lf 6510338127) (lf 17249018103)) (node (node (lf 1026919682631049348) (lf 8855274904083629555728) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9445602264933327044768) (lf 9372081028500401651824) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16443580645) (lf 70927023841345))) (node (node (node (lf 13221798021) (lf 3277089) (lf 13221798021) (lf 13221798021)) (node (lf 33538661834773) (lf 9297942726354516951070) (lf 33538661834773) (lf 33538661834773)) (lf 62128917192783) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845873339) (lf 9298276000423524368428) (lf 16845873339) (lf 16845873339)) (lf 16577716439) (lf 13724936103172250681444)) (node (node (lf 4228128799) (lf 7084252365015470014480) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 8855365002464456196160) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 70925010214945) (lf 9372081034555501134010)) (node (node (lf 1351817) (lf 9371864802941729341456) (lf 1351817) (lf 1351817)) (lf 15503909071) (lf 16040911015) (lf 70926084087873))) (node (node (node (lf 1269899) (lf 3277119) (lf 1269899) (lf 1269899)) (node (lf 9002839869819446395028) (lf 8265042151815214858270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 101553901350691461164236816) (lf 9372026984762366017742)) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738221977629) (lf 8855364992568851546158) (lf 35738221977629) (lf 35738221977629)) (lf 136354475983048) (lf 66528440148023)) (node (node (lf 18144022437905) (lf 9150296708473952649232) (lf 18144022437905) (lf 18144022437905)) (node (lf 105015911243935) (lf 8855446071655795523656) (lf 105015911243935) (lf 105015911243935)) (lf 15101206689) (lf 139104127525053)) (node (node (lf 1417261) (lf 783713199668314136) (lf 1417261) (lf 1417261)) (lf 14027399305) (lf 9150666052579048063176) (lf 9482761497348356702400))) (node (node (node (lf 1215997190170869766) (lf 3211601) (lf 1215997190170869766) (lf 1215997190170869766)) (node (lf 100617327796375) (lf 9372062969021915398174) (lf 100617327796375) (lf 100617327796375)) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 10330428900450345582600) (lf 1080949679992365084) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399665325) (lf 8855301946572114755638) (lf 103916399665325) (lf 103916399665325)) (lf 9224371956932425629850) (lf 140204310421687)) (node (node (lf 123705863954589) (lf 9297942718657935556624) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567457) (lf 9372062994310682837068) (lf 70922862567457) (lf 70922862567457)) (lf 942147) (lf 141304358887615)) (node (node (lf 16040583343) (lf 6420241642551826022428) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 110016824881924623630630988) (lf 3260685)))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 1138823) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 9150548916650155622428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 1543675923) (lf 3195245) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 7896071249239915102252) (lf 16711622837) (lf 16711622837)) (lf 1613973) (lf 16577896691)) (node (node (lf 103914654638229) (lf 1117010363385823267) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356146207) (lf 8855355991966666555450) (lf 35738356146207) (lf 35738356146207)) (lf 8523604047) (lf 141303956283577)) (node (node (lf 12282290311) (lf 8855301925681393827856) (lf 12282290311) (lf 12282290311)) (node (lf 11953940561512800755778) (lf 1310752) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 15906676901) (lf 70927023743073))) (node (node (node (lf 10134560903) (lf 3277107) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447603) (lf 7896026205547059920926) (lf 103916265447603) (lf 103916265447603)) (lf 62127843418185) (lf 140203907735787)) (node (node (lf 10182836931262867980292) (lf 3228021) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845889723) (lf 9371783754641110941742) (lf 16845889723) (lf 16845889723)) (lf 14430134423) (lf 13724936101522781798452)) (node (node (lf 105014166282395) (lf 8855139796094808195088) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691405487) (lf 9298167925027583557696) (lf 106115691405487) (lf 106115691405487)) (lf 12987084341976450596896) (lf 70926889492541)) (node (node (lf 1908913) (lf 9371873810140984098832) (lf 1908913) (lf 1908913)) (lf 117661570236550) (lf 7047274569) (lf 141304359002353))) (node (node (node (lf 5167751185) (lf 3506497) (lf 5167751185) (lf 5167751185)) (node (lf 34638307680279) (lf 8855355976573503766558) (lf 34638307680279) (lf 34638307680279)) (lf 114912858316945) (lf 9372026984762097385646)) (node (node (lf 100615985488007) (lf 3383707) (lf 100615985488007) (lf 100615985488007)) (node (lf 68723570810925) (lf 9150666020136072118318) (lf 68723570810925) (lf 68723570810925)) (lf 1827037) (lf 113039213253971786519461942)) (node (node (lf 18143888220177) (lf 7084324422609508073488) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551833775) (lf 9298276015816687157320) (lf 140200551833775) (lf 140200551833775)) (lf 843877) (lf 9445872513899808129212)) (node (node (lf 12684992677) (lf 1144001175226662936) (lf 12684992677) (lf 12684992677)) (lf 15638077641) (lf 16846266603) (lf 3219847))) (node (node (node (lf 1216014783430770694) (lf 3342673) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 135802505322663) (lf 8264925065921484406828) (lf 135802505322663) (lf 135802505322663)) (lf 8855446076609906966728) (lf 132507057856721)) (node (node (lf 10537361547) (lf 864785690750451747) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472885) (lf 7896125297933001785398) (lf 139101174472885) (lf 139101174472885)) (lf 6510321693) (lf 9372063017957968363734)) (node (node (lf 123708011454609) (lf 8264952072126085890064) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421881) (lf 9298167932724164952142) (lf 106115691421881) (lf 106115691421881)) (lf 1925349) (lf 140204310388959)) (node (node (lf 11879702701) (lf 6862972507520915324956) (lf 11879702701) (lf 11879702701)) (lf 121510062301381) (lf 110016824868412175078228012) (lf 3211535)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 133602945179827) (lf 6715389548831227346974) (lf 133602945179827) (lf 133602945179827)) (lf 16040845519) (lf 62129856929839)) (node (node (lf 12013707411) (lf 3342701) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 9298023798844391161900) (lf 105016045559987) (lf 105016045559987)) (lf 16443285653) (lf 16846348531)) (node (node (lf 990879889489084564) (lf 864770297587499024) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576148511) (lf 9372062984415078187066) (lf 34638576148511) (lf 34638576148511)) (lf 17114587351) (lf 17114833147)) (node (node (lf 860217) (lf 7527172381168909221904) (lf 860217) (lf 860217)) (node (lf 11953940561512599404548) (lf 1605700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074085041038983332) (lf 70926889590881))) (node (node (node (lf 1368199) (lf 3195197) (lf 1368199) (lf 1368199)) (node (lf 103915996995733) (lf 8855274911780210950174) (lf 103915996995733) (lf 103915996995733)) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 810733704834072708) (lf 3162487) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548349) (lf 9150449847353957941294) (lf 1548349) (lf 1548349)) (lf 1761481) (lf 139104933028069)) (node (node (lf 105014032031895) (lf 6420178585559972954128) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115691372703) (lf 9298276011418640646208) (lf 106115691372703) (lf 106115691372703)) (lf 15101321377) (lf 139105067245805)) (node (node (lf 8560118009300832780424) (lf 9371954874934276915216) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 1646665) (lf 16175145191) (lf 141304358969537))) (node (node (node (lf 1207006484530069508) (lf 3227973) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 105015777091763) (lf 8265069173412979130398) (lf 105015777091763) (lf 105015777091763)) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 963857191810515078) (lf 918813493921341456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 95509714830349899919687724) (lf 9372080992216517935150) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1827019) (lf 140204444672243)) (node (node (lf 53328528744465) (lf 9297933711458680799248) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371810785588751548574) (lf 9298086866831360507980) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 827427) (lf 70927023792191)) (node (node (lf 130304812884133) (lf 1116992771199516696) (lf 130304812884133) (lf 130304812884133)) (lf 13758980235) (lf 1958123) (lf 3285391))) (node (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (node (lf 9076653869361651925158) (lf 7084360466799689891884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8855446076609772716176) (lf 141303419314385)) (node (node (lf 12550660251) (lf 1135006070465912884) (lf 12550660251) (lf 12550660251)) (node (lf 103915996946589) (lf 9371864823832450269238) (lf 103915996946589) (lf 103915996946589)) (lf 15101304989) (lf 9372063017957162926262)) (node (node (lf 8265006124671624773776) (lf 6863008529720864587792) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744801) (lf 9372062995410194464846) (lf 141300197744801) (lf 141300197744801)) (lf 1990891) (lf 9445881521099734106302)) (node (node (lf 12953460909) (lf 9297942725255005323292) (lf 12953460909) (lf 12953460909)) (lf 8707854109071898132676) (lf 139104396091621) (lf 3326223))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 16174686353) (lf 9371756723147742019612) (lf 16174686353) (lf 16174686353)) (lf 1062970472298815684) (lf 132507057627309)) (node (node (lf 96767761850504) (lf 3162467) (lf 96767761850504) (lf 96767761850504)) (node (lf 3825655833) (lf 8855256905078282829868) (lf 3825655833) (lf 3825655833)) (lf 2007251) (lf 9445818464107209818288)) (node (node (lf 33537319477269) (lf 1144019866924613667) (lf 33537319477269) (lf 33537319477269)) (node (lf 9298023808194401632412) (lf 9298239977124063477814) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14832738461) (lf 13872528070710125199416)) (node (node (lf 15369347237) (lf 9297978747454954586128) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 9372063005305799114848) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7315693637) (lf 2105473))) (node (node (node (lf 13221568645) (lf 3178785) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376620322962) (lf 8264925058224903012382) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 62127843434573) (lf 69826438094895)) (node (node (lf 14161436819) (lf 3285391) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 9150666019036560490540) (lf 103916399648923) (lf 103916399648923)) (lf 1540295950055694358) (lf 2007157)) (node (node (lf 1302559) (lf 6420169578360718196752) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 8855355995265201438784) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1843297) (lf 17114816747)) (node (node (lf 1908903) (lf 8265060158517142978576) (lf 1908903) (lf 1908903)) (node (lf 15503843529) (lf 2015350) (lf 15503843529) (lf 15503843529)) (lf 1908967) (lf 70926621089889))) (node (node (node (lf 9731907717) (lf 3162431) (lf 9731907717) (lf 9731907717)) (node (lf 134702859460757) (lf 9298023791147809767454) (lf 134702859460757) (lf 134702859460757)) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 3309943) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064504349) (lf 9150503890549486485550) (lf 33539064504349) (lf 33539064504349)) (lf 2040033) (lf 2023543)) (node (node (lf 999903581552459926) (lf 7526983229984559317008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911309487) (lf 9298077857433082495048) (lf 105015911309487) (lf 105015911309487)) (lf 123709890896033) (lf 141304224653501)) (node (node (lf 128654538801290) (lf 9372062961325334003728) (lf 128654538801290) (lf 128654538801290)) (lf 1646789) (lf 16712081641) (lf 9482770506747171569856))) (node (node (node (lf 5301854225) (lf 3424585) (lf 5301854225) (lf 5301854225)) (node (lf 105015642841255) (lf 9150666011339979096094) (lf 105015642841255) (lf 105015642841255)) (lf 114912724066449) (lf 141303419363565)) (node (node (lf 18143619768341) (lf 139646432731160) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557187757) (lf 9298167918430513791028) (lf 106115557187757) (lf 106115557187757)) (lf 2056395) (lf 140204444672183)) (node (node (lf 87046201075363972919787536) (lf 8264925050528321617936) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356260897) (lf 9298239989218691383372) (lf 35738356260897) (lf 35738356260897)) (lf 942187) (lf 141304358953199)) (node (node (lf 16040468655) (lf 1144026463994478616) (lf 16040468655) (lf 16040468655)) (lf 59928820162629) (lf 68727060930605) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 1106053) (lf 1106053)) (node (lf 63225878470707) (lf 8855301932278463594524) (lf 63225878470707) (lf 63225878470707)) (lf 12322920488879407095882) (lf 9298240007368016167116)) (node (node (lf 936845490254913672) (lf 3309923) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (lf 2007261) (lf 7986913395)) (node (node (lf 88521223397525) (lf 1008919572671741987) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 9298023806540972556346) (lf 35738356244535) (lf 35738356244535)) (lf 8523620447) (lf 16712130793)) (node (node (lf 12282355879) (lf 7379562399781945344016) (lf 12282355879) (lf 12282355879)) (node (lf 9445602263833815416992) (lf 9372081032898448162936) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15638241477) (lf 70927023808625))) (node (node (node (lf 882795696851320965) (lf 3162419) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 64325524299827) (lf 9371729702649489375262) (lf 64325524299827) (lf 64325524299827)) (lf 53331750412305) (lf 110621361578709332567638062)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819325107) (lf 9372062976718496792620) (lf 12819325107) (lf 12819325107)) (lf 2023639) (lf 112434676557187077582389300)) (node (node (lf 4228112407) (lf 7526974222785304559632) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 9150512907644345892928) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 12987084341976450695248) (lf 2072701)) (node (node (lf 1908901) (lf 7896134284241535614992) (lf 1908901) (lf 1908901)) (lf 14430101639) (lf 2023655) (lf 116061638510497148659695680))) (node (node (node (lf 1663115) (lf 3326271) (lf 1663115) (lf 1663115)) (node (lf 9002857884217955877012) (lf 8855337962174994251806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723839311925) (lf 9371873826633658515502) (lf 68723839311925) (lf 68723839311925)) (lf 778333) (lf 69826975031351)) (node (node (lf 35736342749209) (lf 9297870661063897497616) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551866543) (lf 9298167929425630068808) (lf 140200551866543) (lf 140200551866543)) (lf 17248821409) (lf 9445872513900345131228)) (node (node (lf 7315365933) (lf 819741997224149016) (lf 7315365933) (lf 7315365933)) (lf 1908937) (lf 1925227) (lf 3162371))) (node (node (node (lf 1216014782356914182) (lf 3244369) (lf 1216014782356914182) (lf 1216014782356914182)) (node (lf 135801968418983) (lf 7084333445201925619756) (lf 135801968418983) (lf 135801968418983)) (lf 123709085524113) (lf 141303419363505)) (node (node (lf 2080612379) (lf 1144000075715076124) (lf 2080612379) (lf 2080612379)) (node (lf 103916399665309) (lf 9298023804341949300790) (lf 103916399665309) (lf 103916399665309)) (lf 1810525) (lf 135805995245751)) (node (node (lf 106113677910161) (lf 9371729694952907980816) (lf 106113677910161) (lf 106113677910161)) (node (lf 96716463925156082222497824) (lf 9372081008709192351820) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 942115) (lf 141304358756543)) (node (node (lf 1071961176731410598) (lf 7084324429206577840156) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 114912724082885) (lf 110016824881924623630630956) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 9372026939125384740892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 3244397) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 8265006130714777223212) (lf 16711688377) (lf 16711688377)) (lf 2007189) (lf 16846332147)) (node (node (lf 121508719763613) (lf 1117010363385823299) (lf 121508719763613) (lf 121508719763613)) (node (lf 69823350956079) (lf 8265069188806141919290) (lf 69823350956079) (lf 69823350956079)) (lf 15101321423) (lf 17249018089)) (node (node (lf 15503646887) (lf 9150449830861283524624) (lf 15503646887) (lf 15503646887)) (node (lf 11953832472922519257092) (lf 1458226) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16443547845) (lf 70927023743041))) (node (node (node (lf 1122439) (lf 3309875) (lf 1122439) (lf 1122439)) (node (lf 101716973740181) (lf 8855256897381701435422) (lf 101716973740181) (lf 101716973740181)) (lf 44535388905489) (lf 132507192090831)) (node (node (lf 10537312403) (lf 3277173) (lf 10537312403) (lf 10537312403)) (node (lf 12550824091) (lf 7600923345159537033262) (lf 12550824091) (lf 12550824091)) (lf 14967038103) (lf 13724936103172250566708)) (node (node (lf 105014166282391) (lf 9150287701274697891856) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691405471) (lf 9371954901322555981888) (lf 106115691405471) (lf 106115691405471)) (lf 12987084341976316379168) (lf 68727329366077)) (node (node (lf 1515657) (lf 9150548910053085855760) (lf 1515657) (lf 1515657)) (lf 126457663258758) (lf 8121098345) (lf 141304359002337))) (node (node (node (lf 5167751197) (lf 3547567) (lf 5167751197) (lf 5167751197)) (node (lf 65425170161715) (lf 9150503881753393463326) (lf 65425170161715) (lf 65425170161715)) (lf 123709085573321) (lf 9372022478413690945710)) (node (node (lf 118208171532423) (lf 3178881) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723570810909) (lf 9298239972726016966702) (lf 68723570810909) (lf 68723570810909)) (lf 1810635) (lf 113038991888536552793096246)) (node (node (lf 35736342732825) (lf 7527046280379342618640) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200551833759) (lf 8265069198701746569292) (lf 140200551833759) (lf 140200551833759)) (lf 876645) (lf 9445872510601273245884)) (node (node (lf 15906218149) (lf 864785690750451736) (lf 15906218149) (lf 15906218149)) (lf 5302231115) (lf 1941739) (lf 3227907))) (node (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 8855220876281263800364) (lf 135802505322647) (lf 135802505322647)) (lf 8265082710607389065360) (lf 141303419347153)) (node (node (lf 12550643867) (lf 864785690951942188) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 8265060179407863906358) (lf 106115557073053) (lf 106115557073053)) (lf 1843421) (lf 9372063017957968363702)) (node (node (lf 864779649745649808) (lf 8855247882485865283600) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421873) (lf 9150666037728258162766) (lf 106115691421873) (lf 106115691421873)) (lf 1990885) (lf 140204310388927)) (node (node (lf 12953460911) (lf 7084333436405832597532) (lf 12953460911) (lf 12953460911)) (lf 130306155323589) (lf 110016824881924623227781164) (lf 3244303)))) (node (node (node (node (lf 172037) (lf 3375389) (lf 172037) (lf 172037)) (node (lf 837769598330101906) (lf 7084324430306089467934) (lf 837769598330101906) (lf 837769598330101906)) (lf 1071978771065200842) (lf 69826572574799)) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (node (lf 12819341499) (lf 9371810775139363586092) (lf 12819341499) (lf 12819341499)) (lf 1098999269451923604) (lf 16577880275)) (node (node (lf 8117414157133615939732) (lf 1080943082922508304) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823216705591) (lf 7527172407557188288576) (lf 69823216705591) (lf 69823216705591)) (lf 14967038111) (lf 16980599027)) (node (node (lf 1368229) (lf 8265042144118633463824) (lf 1368229) (lf 1368229)) (node (lf 13758963909) (lf 1704016) (lf 13758963909) (lf 13758963909)) (lf 1892455) (lf 70926889590849))) (node (node (node (lf 1677860873) (lf 3244349) (lf 1677860873) (lf 1677860873)) (node (lf 134702859460787) (lf 7600923336363444011038) (lf 134702859460787) (lf 134702859460787)) (lf 53331750363153) (lf 132507191861423)) (node (node (lf 1237015) (lf 3211639) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 9298023799943902789678) (lf 35738222026805) (lf 35738222026805)) (lf 2040023) (lf 16980582645)) (node (node (lf 855771900802187414) (lf 6641539514444890226704) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200686117047) (lf 9372062987713613070400) (lf 140200686117047) (lf 140200686117047)) (lf 123710025113761) (lf 139105067180221)) (node (node (lf 12550774923) (lf 9150666003643397701648) (lf 12550774923) (lf 12550774923)) (lf 1477237857751474244) (lf 16712016103) (lf 141304358904033))) (node (node (node (lf 1207006484530167824) (lf 3260741) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 101717107957911) (lf 8855364983772758523934) (lf 101717107957911) (lf 101717107957911)) (lf 123709085573265) (lf 70926084202577)) (node (node (lf 963870386419851410) (lf 918813493921603600) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 95509714830349899919687708) (lf 9298023803242437673012) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 2056415) (lf 136905775538391)) (node (node (lf 87045020344130017658339344) (lf 6715398548333900709904) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371810785588751483038) (lf 8855401037858544992332) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 876647) (lf 70927023726655)) (node (node (lf 1062952877965025444) (lf 1135012667535654936) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 15772278987) (lf 2056427) (lf 3293443))) (node (node (node (lf 5436088337) (lf 3473761) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 9150395803058917769260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728595) (lf 141303419117745)) (node (node (lf 12550627467) (lf 1116992771199623222) (lf 12550627467) (lf 12550627467)) (node (lf 139100905971869) (lf 8265069186607118663734) (lf 139100905971869) (lf 139100905971869)) (lf 1810637) (lf 9372058511608756486326)) (node (node (lf 1008911880453079184) (lf 7527091316375616405520) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557171361) (lf 9150666047623862812768) (lf 106115557171361) (lf 106115557171361)) (lf 133056612319460) (lf 9445881521099733975230)) (node (node (lf 11879686289) (lf 9371729701549977747484) (lf 11879686289) (lf 11879686289)) (lf 990906280989769924) (lf 132507057823949) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p523846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16842eb4cc789fe0f641fe4cc583f6071a661c261172d17fe2ff868a86170c2c5cc4cc181fa0722606c253181932fe1398263037932f62e8865b0bd930c6348809704621ad461882169977233c3e746f78dee2e9a19cc339173532e6216842516851bd637a8ba6996f174432d87350bdd323622c8c8c8df71bec5d34cb58e061aca112c225172d32ce5c9812701b932c634985708c9b2e8c3268ba8869b0d345cd40e181c22e4a19ac33517350f2e1e58b9e882f105c5cf4caf84be09b40de430986122e623b9cba70ee62e6a656c0950c3300cc00646158a4214741d9437386e6135c1e5841e86e7127c1e584e3083d023604681b30111049602680f70391046e09284db02350dc630c85750c29066e1b8819b06e5087e134821e8dfb15e42d881ef03ea072237cc5790afa1bd2336c6f90af61bf2326c66d0c9916be2d78ba6981b095412d8c0d172d037e292851d01bd32ae1ec852109d932a626c84d50f0216a43bf4ca78d361b120e0c1c10afd03d607a80f70395329613582209947029407b82249943037c5c94b6396c62d943d58b6096c71ea43d68b6296ff32845c5879916fd32863d587931705327e64f896900d626ca64fc06700ca2b3206fc0df002e038a64ec82f119e20ea154c03305512d363c587891699326e5c78b870f422e2a64cc1fd071d0cde19b8b9a814f029405384ec992f1a6c2bf4c958fca20e21bdc37b17351db63b68ba299271bfc42c4c37912e22d646188b48ffb1f943fe47dd990a1aca3e8c82f0fa230da156c7dd0ff10aae15682ab09d91f6640781610fb220aa648c64d174530c6618882e991f225c3ec88b50d5931d645886b2813b02741228c74991b08043424c8b8e121a5412387430d8916ae2d58ba29913094c12d8259183f2e6c60f8b96990f1ab4642c85f114e22da641c09d172d30ae34d8c2a8d0f141420184e70e9d1a0634381b50d011bfe3e8882e8d431a8437f4c8190721abc63fc7e5117504d609a8b9498fb16ac33385d30c9d31ee46788589067230c4194c798ff2229c4264c4b989622f263bc7dd113131d6157822498e7308c45f4c718e021ab2633c7370b0a1a446334c6f87b60f740e442a78d420a9a08ac115172931b65cb826b183d31ae0f081c6847b0274350823d044531a639b8c67845e1ad2632c12f17350aa609480ca854f027411e8225054e0aa42764c63919e202a630cba303da2e6a5ffcbff10151d1e081811500be073c5cc45d78cba174431441d98bae1d1c0ec861098bf181c2fd81c698bb017c62dc89b0fdf21e43f74c5983c217743284c3d987a01ba62bc5dd0c99204e4098879118d2dde5bb8886986b16bc2578c348f931f245d44c558e021f2e3e58ba898a7059c40588cf104d21c645388708cd319a45d04c51919e1fca627c5850ae1313609381e100d91db63b68b9a8b27164c5d04c4b8fa2312645886ac88c32e6411e8b96811f11840474c478ba2196c31747fb8ff621e445443c58812102c5cf83c5076d31163508b96988719b45cf4c418be217b40e6872f061530fe39786ac983b027460e46ff84d61bfa61ec7f71877230c40748158fca205261cc6ff174d30de45886b4986b0f1c1dc4c338b1e166c0de4c31919e22c2617c229042930b65cb8c2b813a08f414e8224982f16a460b4c2988c22e7a166c68f0cae19443ac876d0cb22ea438187330da21ebc2aa82cd0d5d125624a8b9c9113102403747d58d1e16143ea88890ae1309e1bc823d053a0c02612c80d184723444184c2189420f1c1d94c1f813a08f414e821e8fc31f844094c1d8d42089a60dc0150bae0abc0e44c198fc21fea60bc7770cad3056117822d093b12745d24c138aae15543b081e30c65304614d8212981f005c129825b181b088c3508ba6981707fc0454c0991a21fd25f9c01517e5301e018806d025e00ee01d8b92980b0a8c39f830686fb0df45ca470d8e1a2e9a601c5d30cce1842600c12700dd1f8e3f287e297ff233c3f34bfd840e022a5fdc7cf16ef233c4354b2f96ee2cbc5b987a916552cbe3d387ad165d2dde5bb8b710f562cb25fcc21f172d2fd65fa8ba297ef025405a436186c22e6a5fac5d30cce194a01cc03917252fce2eb81c68a9f153c5ca4bf183f2011404547c58f92132c3e242a5972e0a945cc4bef80fa01c25f6c49502162e425f5c239048606f216ec3690e660b725f4c00f07a60fdc1d14be780422f1c1f68be590c601843f8c7e50fe119de2c886770e8218425f1c3c5173a0ef45e38bcf17ad2f865cb809d00352f7e0e7806097bb19dc5d04bdb8d4215fa5ecc75f06d20cba5ebc3c5173a0e441de85af00422f1c5d08bd5174a16245d94bd58d2a16442bf4bd38b02161c5e8c57f179f175c5d04bcd83b22e6236cc4a107960ed2015c02b020a2e4236ac6d50ac21b625e5cba10e8e2e6224ec49d17212f260158b90978f00841c883ed0b0e0e625e2c5550abe17d25e1c5590ace17d25e0c245013a088a5dfc3910b122ef61f4839497771a84113826f0d42089c1128261047606f25dcc1cd0bc610141ed804f054a07225d5c5d10cba2eaa378c229045e08cc5cb8b910d4202742bf86f104452ede155804d03912ed601880010b5e2ecc1dc84b900662e4a5d9c3bd078a0e6c5ce4bb185320a6c5cb82710142089a5d7c1cf0216017a5d6c12d00e52eae2c383e70bd9) (q (ReplayFast.packedGroup 6 0x1ee45d4454f8a9e2ea23e0c7c117510e0e5d48b9507062e6233ecba90cfa2e7a339cba90ce62e82384cba9174e1c245d2474197522e843a08ba48e272ea43898ba48e2f1c5c5d4476997362ea43b48ba68e1b1c345d4466797522e8c3338ba086fb2ea41be8b9a86f72ea41bd8b9897972f2c5d44bdd97522f745cf4bfd9752310c5d1454b9752152c5cf44ad895a2e9a3b5cba90ed62e8a3bacba30eea2e9a25bc4b7172504e65ca813917251de65cd8779174d1dbe5cd876f175114fe5ca853f173d14f629e8b9488332e8c20c8b9e8a7714ec5d445398a722e7a200c3930842178c20047578f0e1a9c15e85e30ead1d563c385e3057a1d52202c3930bc610121ffc39308420ffa0b9c173172905be0b78b94810f0524043409188420524048408d82921084046408988420524044408b8842022a5f8c42117f9117e22f8b9e8f8b10845f84083973e020c5ca445b88b62e7a239c473173d11c62388b9e86c71f145d4435d86ba2e6a15dc3631735048615e81490241048e05482bd0245047e15e80a90292047a105c30d057a082c15d46458c8a2e8a31dc63b1745106e20d8ba28c97192c5d1463f8c7e2e8a324c6491745107620e8ba2883f186c210841e882f105c5d1441188222e7a20ac415173d089e1138b96844308845cb435f86be2e6a5facba917ea2e82327c64f1745194e3298ba28caf195c5d146558caa2e8a5f9cbf317411afe35f8ba489172e942458b9c8d731ae45d246c18d822e92247c48f174912665d284991739126e5c8849b174902ee05d8b90890b12145ce448d891a2e72244c489172112462488b90893f02a43538393093d125e5c884971749121e2438ba48d871b0c5d2466d8cda2e9a379c6f3174d1bbe3778ba68dc31b845d346e78dce2e9a376c6ed174d09965d3826517251ba63748ba684ff1b1c05f820b061a09fa1abc3571735320e6618ba681ab03545c9427d8d8e0c34105827c85031b1c05f820b05010a1605f830d0d8e082c142421b84362e5a199c33317350d2e1a58b9a84bb2e6c12e8b9684c72e6c1318b9284d32e6c5c98269172d0d261a48b9a84cf2e6c1338b9684df2e9c1378b9684eb2e9c13a8b9a86a70d4c5cd4347868e2e6a1aac35517350cee19d8b9a85070c3436380bf050509ee05f830d041609ea126c0a90d4e082c126424b84160af435380a9049500be0548393005d0e165d48385172919fe5d4867f173d19e65d4867917410e065cc838117290dde5cc8377173507960f28b9a8ce32e8c3388b9e8cf72e8433d8b9e810b2e540428b9e817b02f45c847c78f8e2ea2362c6c51749300e5d48ba318062e82183c30717310c161828b9886070c0c5cc46118c222e8230bc617174118163028ba08c1b18345d046078c0e2e82605c421181507560ea8b9883af075c5d041d383a62e820e8c1d1173107765cc81dd1741076e5d081db17311aee35d8ba484772e5c11d8b9884832e5c1208b90848b2e5c5c88245174908fe5cc8ba5047e2e5a5f5cba517d62e5a10ec21d172d08de5c88237172d092610586a7057a0922127c20b01520af4353824e85e30bc45cc42ff85fe2e62128c2bd01521a9c12842ef85de2e62123cba51732091c5c842fd85fa2e62176c2ed173104ee5cd813b172904d609a8b9a86ff2e541bf8b9882d305a45ca4115973204545c84547973e151c5ca455197522e542a88b9e8a9b2e542a68b9e81b7036c5c940dd81ba2e4a071c0e317252eee5d38b9917762e5a2cec6a70bc60e4c2ce4493974a124c5ce449d893a2e7223dc47b173d0e8e1d18b9c8b4b16945d345a9974616a45d345ad8b5a2e8a5dacba7176a2e7a34acba50d2a2e9a138c271174d31166228ba68eef2e9c5cd8777174512e65c984b9174d09de5c98b9b04ee2e9a385cba50e162e9a11acb99046a2e5a12fcb9304be2e5a135cba7173609ac5cb429d97322e5c14e8b9a88c311845c84c7b99062e42328c6511745183e3078ba086e30dc45d046138c262e8223cc479173d17ee2fd8ba0873f0e7c5ce445388a62e7a228c451173d115622a8b9e889f113c5cf446988d22e7a235c46b173d0fee5ce83fb17410fd65ce83f5173d0fce5ce83f317410fbe5cf83ef17390fde5ce8b9f07ee2e825dccb9907262ee45cb43f997420fe45cf43f1973e0fc45d0460b8c162e82304c6091741119e2338b9e8807178c2108402880f0e4c2f18421080d0ff62f1839308420ff2232c465173d118e2318b9e83bf178c15e81de8f071e1c30d86c7061a1e0a5dbcbb717312f365e68ba0855f2e5c1578b9a853f2e6414f8b9a8bbb17745d14bed97da2e722c9c5931739009e0138b9c87430e845ce4bc997922e72015c02b1739165e5d285971739125624a8b9097d32e745cf8be917412ec65d38bb11725202e63d880a999b00442ee8ccc99c302540738cdb199202ca66fc0950256039c0654cdd801e169c1db4cdb812a039c1544cd98b421d843154cd784ce09740de426184c209bc0de4cd5812e08c44048cd3999602d2668c28d04a1333e11887d1101133360f381c69013060c04b869104620852257c4af174d1f963f2880884e32e4c1388b9681cb03945c947c38f862ea2658c1831961332e37f87fe85632e5c1588b9a98d700446354cc998c61ffa111c223172d3196019809501ce04a406641ed83c207b463280728baf) (ReplayFast.packedGroup 6 0x4545468a9b029e0bcc5118aad06a21e3455740ef836206d438d870313b22e5c5cd809b034209f407780bd14fe08bc1bb81151536053c0ad8a2312b60d5c1038aaf0f2e2a9a077cb9703e206c40d4824906ee2a6c1448ba313e2055c09b836f1446214c42a80ef11aa220c41288230262133c0864ba385fe0454556814f0f1a288c1ab8aae973706c40d0828104b22a2247cc58911f2055c35688b7114e217c1ce83e900a602144ad40bb836206d438d870301762e5e0d881a9049a08c453f46a7999a2e8a130cba704c22e5a15ecb9b19ae2e5a054c2bd0d4e02a46684b93972e32bc5c941ed83da2e8a3c3cca3172d087e5cd8b93043e2e5a37ecba7173632945cb40df81be2e4a37cc6f9174d0c363c3830d1951186e30d830d0df905263c38149057a32622ffcb9b197e2e4a210c787084217fa2f1c5e30c3632321c9cba5194e2e5a1b9c6a701520e4c30d8372973f178c2108393198d19363268b9e97b72e5c64b8ba497332e5c5ed8ba697232e646448b90854f2e445d38b97054e2e62615cb9917222e6c6368ba6847b2e445cb8ba7047a2e625d4cb9117322e5c5d28c2b17352e865d18ba118fa2ea260ecc5f174107665d48b9903b22e8204ecb9717222e6c04e8ba48d0f10842f186a70f0e1a1a053c0a7172d1a865d38b9b0d422e5a155c2ab17312e565cc8ba5174e2e446458ba88e8f2e443a38b94811f05240474c1597222e5c60e8ba697c32f845c84b9d982a2e721e2c3c51739310662b8ba2986b2e9c61a8b9c986730cc5ce42cd97460b345cd4c1797362e9c60b8ba2985b31645d14c2198422e72613cc411731307e5ca8b9117362e5c6138b9898372e645c88c2d17351dfe5cc8c1f17211b1e5cb8b9b18362e820b6c16d172905c60b88b94826f2e545cd81371725154e3c384210292154a0a3c7870d8e0c343bf40bf817e0c340a34141829202fc0a04145829202fc18681448a932ea42a48b948a8b15145ca45438a862ea22a0c541173d05de0bb8b948f7f1efc5d447b78f6e2ea23bec7870c360c34363877c8f0b186c18686c70f091e063c3861b061a1e023bdc7870c361b1c3bd435186a22e6a09ecb9b027a2e4a099cb9502662e4a3b2cba90eca2e6a3b1cba90ec62e8a3b8cba30ee22e9a602cba1173630145cc42b985722e5a15bc2b7172d0ad615a8b9a85670acc5cd42a197360a845cc42a397360a8c5cc463d8c7a2e8a323c64717450d661ac8b9a869f0d3c5cd40d981b22e4a375c6eb174d1b963728ba6896b12d45c940d781ae2e4a259c4b3174d0d6e1ad8b9a8e371e1c36386a70e351eee3dd8ba88dc71b8c5d346df8dbe2e9a36ec6dd174d2f065cb8b9117822e9234bc69717491a6634c8ba48e331c645d447118e222e9a11ccba504722e5a38acba50e2a2ea2121cb9704862e92014c029172100b60168b9c8d131e1c30d84210d1107be30d830d03dd043e5ca810f1721044e5c88113173104465cc81111729045e5cc8117172904665c88119173102e605c8b908f671ecc5d447b58f6a2ea239dcb990e762ea239ccba90e722e823a9c7870d4e0af43a9473d974a1cf45d0474997421d245d242f385e62e623a1cb9917521d0c5d2474d97321d345d0474b97322e843a58ba48e7f2e6439f8ba08cef2e945d48ba10cee2e7a05bc0b7172102960528b968147028c5c9409f813e2e4a04dcb9301362e42050cb9301422e5a180c3011731050e0a4830d028504fe0a480bf061a04fa08ec0a90292047208dc0a9057a052408d426d972609b45cb41eb83d62e8a139cb9b04e62e4a13ccba704f22e4a387c70f174d00d601a8b92804b00945c8445788ae2e7a237c46f173d0f561ea8b9e88db11b45cf4bd597422e945ea8ba68d3f1a7c5d3469d8d3a2e9a351c6a3172d1a963528b968d372e9434d8b968c7318e45d14665974619945d045f98bf22e82301c60317411a0e3c3861b0bc61a0a340c7870bc6108430d86808d171e1c21085e30d15116622c8b9e88bb11745cf4675974219d45cf46bd8d7a2e922fec5fd174116362c68ba48b3316645d24591974a16445d046018c022e822c5c58b174116562ca8ba08b37166c5ce458f8b1e2e72378c6f1174d168e2d18ba28cdf2e8c3378ba88cd72e8c3358ba083cf079c5d1476d8eda2ea2209cba308262e7a31bc637174518d631a8ba28cd32e8c3348b9e896312c45c943c987922e721e6c3cd173d2ece5d98b9e878f0f1c5ce41e983d22e6a607cc0f172d0f4e5cf83d317391b6636c8b9e8d0b178c30d84210d091d3e3c385e30d4e1d3a3a8c787057a1a9c2f187508c87190c5d146418c822e8a2edc5db174517562ea8ba08bb317645d145d39746174c5d04be3974e2f8c5cf4bd7973e2f5c5d3438f8f0e0af40a4838e867b0cf45cd42f785ee2e6217cc2f917310b9e1738b98871b1e1c0a4830d07190bd617a8b98868b0d145cd43878f0e0c3415e838682d705ac5ca433f867e2e6a1bacb9906ea2e6a3dec7bd17510bae1758b9887131e1c0a4830d057a0e221c5c787061a0af40a4838a85f70bec5cc437997322e541bc8b9a82eb05d45ca42e985d22e621a0c34117350d0e1a18b9a82f705ec5ca417f82fe2e520bec17d172906060c08b9482f305e45ca447d88fa2e7a23ac475173d11de23b8b9e8f9b1f345d4476797522e8c3b38ba68e8b2e843a28ba88f73))) (q (q (ReplayFast.packedGroup 6 0x2a4405589d6894b1e4431d8a9e869f0d3c2628a96869f02ec0558a93085e25541a7834d07750d3e4eb834f097a0672251c879113510861ee83fe833b2a4c05d8a8f0856067454c43bf8b8210821a7c9d70176119c1da89d708d62a640428467017612bc1db85ab0b620efc0f7834e8157149c055895502ba06041ec843f151e0e7c28383fe87b71a5c27640ab88aa02ac32c843d151e0f6c1cf40ab88aa149c54c84a301562a3c0248bf089471154046807707b2149c1f280bb09aa146c2918521152a287c0bd8a9f018a040c06e80e30142100c02f809b04a6180c3f38a9d119e1e2c41787c710121c4a1edca99085a2a4c1b0c3d909fe0ffa140ca8f152e0f9447b846712aa05740c08103073e00845f2839681ef18d42bf40ab952e10f454c820708522a4c1ec83bd01d202ec20f85ab0c7618fc1dc84b1095212bc0458a6f153e2a4c1ec83e5034a06dc0558a1f02f60c94283836106be0a0407b82b109d902ae0198077024e05a403789ef0fe6233c3f3805d01560eae0108494833b2a4c1a683b681d302040468954817702ec01d40d789922a3a05dc0d7151e128c06b8a8f0176287c06286208177035c54780bb0e2a2a5c1d48a93084a10bc2168a9112aa2a6410385c909922a6c074840b09fe0e7c1a6866707fa137427483db017e0d5c1a9865681d31a2c301879d1539035e05d8715152e10fc21e8955153201145f840bb8e2a2a5c05d83ab033a035c06a8139026e2a54540850b050e03a4547804301d6205c40e88d510ae21dc44285350a62134427984a5153a1d7454f871d028d03a61d5819d01aa2a0414380d7152a02ec38a8a9707a6160c07580e9007e25540b4846708e227bc5488a990bca042c26483ed15361e9c5e545838a16205c40e88d510ae21dc442853109a21294366851189922a6a0cec19d09a70f2c54744a39502031c25e8a9488e71f4c00643af8e0a21f446688ca833b010c1de83ab01761c5454b8473033a2a6c26685bb0caa147c1d784af07862a7c549886510ce2354466886910fa14d4298879d09a62a74207871d0ef511ce286850b08e506761de83ab01761c5454b819d0a6a14c427984f509e22a744f78a9101e605a425f86bf152a031c540829109462a6423d87950a462a7c05f83568947171c229871b08ff16bc1d9419d807a010c1d580bb0e2a2a5c43d887d11aa233443b881b10ce0f0c1e085b3033a16d42c185b901da2a64288847f153a1e2c54f84bf152a031c540829106ae0a0c373447f897e2a5406385010d7e2a0424f829108fe1c6c2514511804623dc47a870d0e262ff45ee868f0ba215c444788790fbe32b21d5c0bb0e2a2a5c50f851100760314061812f152a2a041d783ab15262a3c035804314de0d5454f86550d9f12fc54d46558b761e441e1853510ce233443e40bb8e2a2a5c0a88a1f02b227bc079815d12aa011400b86cf0a0e11542358a93010e04740908a9903f229bc31180bb0f2e194e32a85790ca502ee07987950f422a7c54e852505fe0bcc0a08143043e1ddc05d84968d9f1c5454b8151143e05644f780f302ba255400b88231526116c6148523153205040a1850301ae035454a84cd1502179435f86cf0f2a2a7c1a8871d15161d4c17f8a7d041a087a367c70d0f661b3c54f45e595322a4454e85e506e1208e38a8a9702a2287c0ac89ef01e610241e5847500760d340a0851f07651e5e3b581430ed91c5638a84bb0f2e208c22f846f00760ecc2a584c701ce16bc54d8703092d208e3cb808d0e291e5e38a807b12a91c5638a8171143e12ec54a80c500751c564aa854d0e2a287c0338a9300760ebc0628a948e2b05c403e89548c430eac54a4473952a0ebc549440d953215e42b987690dc6197c32d8a9b0c261e9c2288a96877f29bc0f18579038a0abc0e38019002a18843118a9f15260d441a58a81075a0964072434f877e2a642bc8573069e2a4c1d683a708be115454a8a8f152e2a4430985b90a1613c432d8796869f15ec2bc861f153e0d641a7835503922a0400a8019044e096406d43bf98522a4c1a6c5b10b5e16ac204840b069a20944aa847108e62a5c4118a9d0f6a1c743be877b0a4a147450f8a95076a01ac01d8a6f01920d54540434d8b56103420585af0af615e454f87610c4e29bc1df895500ce287c1a6835303922a0400c822700f6096409b43bf8b5e16ac54f875b17ba19fc3b085b10b7a11ac238847315222a3c54b84f10e2a2a743e08a9b0b7614bc43e88cd10ce0fb41df471595221cbc3e383ed0af215cc1d18011005a009c0e481bd053e1cdc38a482389e61cbc2d5840d0b6216f42bc8573104a2554235820708e2185c3418823151d2096034806714de287c0fd81ef06b1208e3dc8a9b0b761e5e297887d119a219c1e1804313ad023e103808e8f1b0bfc4f74377911e0e641b7c87910c10c2e34a86f485130fa42c941f18af2056e25d83b8826300ec25880e081df12c454a40bb826202ec0774131836206d438d870302b607c41bb8b970d26276409880ee83e306c40d4822f049229fa0adc1b10342095c13e8a8882632f2400e80b9153627c4185872f11f103be0d881b50e361c0c4ec8b971736026c0d480ef1512095c098824906ee2a6c0ad89f102ae04dc01d80da82b70bfc08a8aad02b61e8c4ad8207154d04c64ec8b97017a29fc117820d06ee) (ReplayFast.packedGroup 6 0xa0222dc3e9033a2bda227c8a710bd10de21b863b0d02108c30b44378c1e0f9c330873116cd108e31d82010d11103e5e6837087af1a440c1858907221acc45888b7119e229c417885f042a000c1cd43c38b22183a1d7cbcf17a90e7e38586950df50a0626486fa82a30e941e583c706c205420acc3d9083d054e0c2824882a30fa457a40f783f2022a077c70d0ed219b2075c5d30baa1e0205dc09b01c102e602180ef0172147425c84bb097e2a5c54d87a70f3a1c0c54c8a9d0d821ae438e877b0c7203da05cc9d7017610dc1de804115262a54289804301561324262828115362a5c54887a7051613c454c847112aa057401f8531016f1c540754043815603bc0a987b50f6e010402183cb08e9010e07781530f662a6c4eb87b5153216dc05b887d119a219c3db80ab00860a0205bc9d70176010454980ef02a61edc54b850d0e3a02ac1e0852f02a2056427784f1143e27bc54880f30a4a047405c8489016e006c1ee84ec82a7275c055854b152e0104549850d153a13cc297887d119a219c0a98a9b073e16ec021c04307850e7e05584d282a703bc05587b90f7617941eb8041077a275c05d84bf076903be02080ef13ae02ec1db859f089e103c0a98a9701de2a3c4eb804115262a7c28a80ab11ee23d425f8a9b0f961f1c2dd828b17fa2f74397862508b6108c2c288931132233c453888710820e7c2b883af0d5213d453e82e50f19116e0a9844f081e2a5c0778a8f13ae12fc3e3850115360a2c2dd80ab0e861ae424b86c30e0e29f446580ad045a23344f7878710fa047c1e0444f93ae02ec077843780820ed2207ca9f02a62a5c3c886ce869b04540c04287919e221c2b840ef815601045498a9f050e187c54c834d17ba119423880ef02060ef45f383d2869b01045498a9f050e187c54c862714de07ec2e48153152e1e2c3c8875b0d062a7454d85f90bfa275c05d834d07761b7c2bf428782a62a5c54f82870f221442143c3bd02a602ac14383d78502275a143c1530156010454b8a93153e145454884f107ae0a1c299887b11aa21a42074287808202ac5fe815308f2012432981f9010d054e055854b153e02ac0a98a9908da10dc3ad84bb050d10de25d804108fd03be4aa80ef152110362d583b6850f01040f9c5ab0765054e54f878f098e2a6a0a6c74f0ba5034632286410afd01060688041153202ac0a98a970a9a114422f85170976131c2f28955152a275c54d80bb02aa05343c789ef143e2a7c079814306ae2a0406381f306a203843618a8b0142083453e41f381a2010454c8153152e131c54d878f153e02ac22f89550a9a275c0a68a1f0a2e05544f780f308a2179438e814306ae2a0427b84bb0e061d4c17982ff151629f43bb840d0df60834622415381a2010454c87a70f421e5454d8a9d153e1afc0a981f305221c6c37341f381a2010454c87a71536275c05d87a1153a140435f8795153e1c743a784bf152a132454080c701c2038c00980f90906026c655849f0b260e8a0a9c0d100822a643d38a9b13ae02ec25f84c90b7e0ee2077c05313dd035e448857081a3275c0688a9b0156152c06b84cd09422a3c02087cb0a422a5c0a9815102b2287c4f780f3028203ba0a9c0430156152c54b8a990b6e054c1e040d78156275c0688a9b0a962a5c0208a990b6e113c22d83d3152225540f9815d078221fc45788ad07da198a068c0d70156152c54b89d700822a6402180d108aa25540ae8287078314dc2678534850f16e40a940d1953216e4055854b152e2a442f284f10f6610dc54f4041815630a4229845908ba25545488a8f152e010427880d1050e2f743dc8a9f0a1e275c0ae853310fa233443383ed07810a1e06880ab08a62a4422e8a9709e230a44aa8459151e010425285e90a422a5c4aa80ab13ae05740bf862115021ba43728a950a160a1c2988715903a215c44246e98f061dec1a883590d931c9c0e2462186ae1e0c3734287818e0a1c07545e98156116422e8a9701a212946148955153e1d7c3ad89d7017605740bf8137097e2a540638a810dd20ee2268c83310111296055841681a302ac22e8a97153603442528bfc875f0ebc297442395362a5c32c80ab153e1e445ee87c70ba2161439785ee873f1c0c3478bdd0ba2313a068c0ab08b22a3c54d85bb08ba2a5c2298a9109e230a44aa8041073e146c21184af01a210de287852f02a721f44668867078503462d080ab17ba17442508459151e16ec22e8a9708a62a442788c2912aa010432c840911ee23d454f86290f6a228c54e88c30bd2203c44585710d922a0421b83c310ce00cc466887d0a6e05740a980d0886f2a5c4aa80d913ae05740bf44238f221e7454f8a9d0e3a1dec257439f8156117422c84cc869f1fa40b8c8d1105103a634c83da815703a40558a9709f205c40ce80ab073e2a5a0cec3d907fd03a60b883e9152102ae21189d701d202ac549819d085a0d3c54c4423952210cc3108a8e873f275c262819c82e3108c548817113ae0e7c0ce442382e22a4c2128a9708461314547417189a21c5454883eb0b2618845488a9513ae03a405d8a8f074610dc219801312aa2a5c0b88a1f018a037238ac9d701d202ec0558a970a9e124c2638a9b0e0630d2382c3e909291956290841e8c432a442dac3e9078d16ce63f86b48b07026c06e44d1874a2a3c25d8a970866)) (q (ReplayFast.packedGroup 6 0xca410982cf0be91ed63a183830f991b7e1d78391077a1b7c13b8021178e13c627884ee8dbf196c0f186e90f6903c61e3803f01e209ac1388409077a1f7436f4801854a070a3eec58709491eee461885d072d1ee627f84028dd31a543ac875f0dd103c6017803f074e0e9420483bd01e209dc3c687b90cbe0f1c03e839107d200842248bfb09dd1ee634a87770e161bd2078c07d005e1a541d383a508120ef407881e3075e0fac32e844910d6233c44f85b703121c243ac86f481e300bc07885970d2a0e9c38340f1805e0e9c1d283bd0e161a5420486f50eb203c40f183af0cba1ed65e3818910b21ece467889e81e30fa403e84090de20ebc5e3866101e11e5e0fd86888f1b1a5438487690de91e1e2e98bd48ee722a438ac87910e51c1e2ee857e8de31a5438487670de91ba638486f48dbf00bc34a83a7099d1b3e0fa81ee89df060c27746c18d22060c1178c108d5304b4331c07b00e518e600f805a8c6300cc09780ca8a27164c289462f8bba193a312c22f0c4905c60b8880083bb007c31741db83b607740de462f82163352313c115017918962c2869103060a6c39b87d10425187e1c1834c8a6f060c29b461989c6107a2fcc0750bd3314442c45e580fa03c642d80f10891178e3988cbc8b6f078c32f875f031318bc2af8630805f0f1c1e5803f077a00bc2c48188805f00bc1e383cb007e0ea41d283bd0b6e1a4412980c10306162420483e9004203b403e84a510b2217404d88cf1186037441787eb024e016c2418103000e30bc05e45bb981220c229bc0990a6d16e639986b48b6f00fc13b83c70b6e0f2a244c48909d916de04c83bd030616ce2c48537872200840768859088b233c3e78618805f0f1c2c48391079e0f441e5803f07520e941de801d005e03b442c88cf0f9e06240c18691088a13bc13b444581da217446187eb07d200a40088013003a1024222807d094a01741328279039a1a9c0de444584a6102421b8007013203740938482886f060c076885d1186225c42d88d110da2164467882f07d2086410a8299053608a41cf85d10cba2eac2f884490e5e0734040811506110e7e5e785308313102413884a504d500be00983c7007e094c1de80c1188a00bc1148233018b0a94112402f803a0ef41e383910b120e6c42f88a7100a00fc12980c1188a09c404a801307a202d4017822502160a92017c189005d00fe062803f074e0e941de8437078e0e7c1e584c9088914d634882310d6511160778023072216241cd885f114e22dc20486fb0cda1a34622825504621ddc29586b50cbe1e7422240ef8e1a03bc37d8255188914ce26a841e8a272f3c5cc4437874a0e9c21b8c390d2a03141de866d0e021a3428980a1046214ac1e3453185320a6c297cbcd039114ae1c880230b121f741cd44378a26028405180c5074e0e941de8521073e1a4411883cb078e0f3c1c880230b120e6c42f88a7116e1acc35a87010e5e1bec2be8577093e13fc21b83730ecd0e7e1d283a7073d14a6461885c8a2b0e44011858901660e6c22788048a270ea41d280e08a23148c07d8142850303c442d410d8a460432062c3a5074e0314140450f81e22252222c0ed07d2111442d40f191a221b2062c695074a0f2c07883a9077a0f1c2c4823d072203b401080c4888b234443684448a1b01dc0c0450b8092022a27ac37b053e0d72062c859119e1f3c0c180bb018a1862279c00d09e332ec42c44ef81321862078c0f1182a0e946228bc1075210241de83cb078e162405d82af094b04bc019848381da083e03e885b181201ba078c03f074e0e941de8183094a120c04c825507960f1c1e784f1041e13bc37d857d0aee1a3434a86f101e2085a277c1830e021c2c348822f0e6616246408216841f083410784f30df62f4c380870b0e6613ba279c7730eee14842be85770d2a107c26b83d90ea610da278c66d18721c04385868d045e1ccc2c484ef8d5e22dc453885f01d9134e461885d17c5133e2c88bd0894f0fa424e44a5807e0e940778255013604c2241c3a5075202ea23fc0fd0415116e630864e821b0f8420f403f807e1c341d283a7007e108c1e583a9077a1bec336857d0aee1a346228767018a116c1e383cf092204340ce847f0f6a120c34285e31989120e2c481830c2e120c4538835042a08bc5e644838722217c010839a88ff16240c1876708fe183c3978bcb0de21f4410a447f87ce197457c445b877a03041e344238d2a1c2437d43d790f2201a1cac7db001908ae14c835c82a32f2c307410d87c219b4290841f0ecd00fe1de83c708fe1a5462280c1098a0f2c01f849108b503c641a88a710be2efa076c391177903062c4839100462024649839a807f0e941d4847f188a03140c183c70d2a162434e868d0aee15f41e783d1079605441de84c9007e08541eb88390f3a16ca01fc66d0a5a03140c18589072208a41178115007e1eac3ce87a70182086441a88a710be2ef2060c299018210dc1848b07173e181a062c09301320382060c521053203041bc82f90f02192c0e240c195da108c180403f8a5a08bc08a822b045219b4294852b0306277450480c1072a086414c80f1021a207c41088d511a621dc40c84a701da031401f8a39130a05bc6058300872b16241c888351072229c428885f11760e5435683e50e5e10da060c0930182038223fc3a7074a) (ReplayFast.packedGroup 6 0x233c45e487f81ce02c20edc69b099d038e0178089077a038c0ed83c690e70de40bb41db8042076a071c02f01c6102427783c690cb2f3c423cbcd038913be03e839107d200845e784ee903308b408580ae8f77196440c46bb919e211a34cc5a10cbe10de3ad862886ef1ca43c240e381c60f1a139c05902162f320edc3910b4217441f3858706ee32c209ec37d0f95038e0718873004610dc017869301120e9c1d28409077a0f441e7813d013e0fa403e88650f761f4c129826304e61a6420f84d5033a2f3c2c8857f0d72076a34cc5910812135c1ef83d90afe076c3a586bb045a048c0858a0083b7025c0c186990c2e085411681da8f770fa40118391020a016c3dd87ea90fb0df40bf413d81c621cc04483a9074a0fa406e807d0a4604f409b841f020a023426b83d9023a24ba432c3910b42174432e83e70b0e11245bb8cb081c700bc044887307520e940714531914603c6461888a81c71d8404b81e310fe006404f80e309aa137426f85230a4232840788531073e2ad410588648a630f9c1fe8ac881c7078c12b87610d26107c27383df07b21e1443e818301c62bf409383e70a620cc410c88859066212a43fc1e30ec203740988523083e139c1ec878510fb03c41f48ac881e3063c07881ee90f71d041e14877811a269a439c437092d21a6291841f09d2050a21bc437078d219e45a88a290af1a4c2d0876104ae1b4c63988089047026c4114437877a215c12980c1013600bc04483a9074a0374291810d086e0d241a9841f07be072a21bc10d024e094c0608589086d21965e7885f979a071a21bc2530d2610242418007086d215e01783a9074a0ef42c483910176025c118802301820e6c12b885f0fa6229c4028839820a02d2418c6590c9d20be03e805a903721b43f4c8d10fd1086e63d8115103502260448409077a0f1c1c883e70b0e086c24b80230732216c42e88d1118621b43f5807d00b62ebc2248447020a196433085270e261ed2414c0bf014a03f411347db81fa050a3e9c1371941179e34d8bc0843702241e3858707ce0e440178409077a1a3c3e982530436008c060839910b6217442f88d11186229c43687eb116e01f402e805b175e11240e68103020a0a9433085e70706209435a428580fe2eb210dc7d3005e1a3c04483c70b0e0f9c1d283a7075210241de8bc700fa008442c885b10ba233c46888c3105e1fcc43687eb0892017402d86590cc2073408185dd043612940f682848437177403e825301360374093848300e6086c003800903c220a410c47d3805e1a3c04483c70b0e0f9c1d283a908120ef45e3807d0042216c42e885f11a2230c453886d0fd622dc224805d00b619840e681cf0bce040c2ee87d3020a1ad41c1822904620a9418047d3804201f41c880bb094a13bc3bf449980fe123e094806e87b7069c0dc827c86c7126427640a38e960f0a044c3630ba60e9c2c88bdb0fa6025c01786930306106c20e83a5075210241de83c707a20f3c1c8802307d201f4277883904a60224131827307b6123c06e80a30e921a6410a8219045a0a641bc81db022e209234cc831106a2344453886d0fda112402e8659039a1842247c0970306041402d87e70fd2233c468882f10da085410c8447045208b414c852d0e960dec0ed8302811310242c88bdb07220fa4011807d09de02243ed80dc811316445ed857f0d2e1a64247807d011204140a1851101fa03cc1cf892a9073174c2c88bdb078e0e441f4802300fa13bc41c43db80fa049c09b810500b61f9c3f488cf11a21fcc43680730892111c0f086590a5a0a163b6864e84ff09fc0d182848147027c05183db0afd214e3a586c4891f04cc24748398b2204c43edc09f014615fc34b848f891e13b23e9c363092d17e63a5861089df1a4c0c180990066096427787d30f9e1f6c46888cf114e1fd43f3883500e201742fc821890530a640e2482584520c021b1c363078d208e09b80dc904304cc276481f87ca040c02d481986fa153c3e646df845208cc14e8bf886c71b7c1b18818903b1db41af481b88c202f240cc5890ba60ef41f4802100fa03b442e88c30fd601740e682af102f31840e244898922122236fc6df06c616242e983a5075210241de83e90042129403e80ed0142216442e88cf11861fcc3f5805b00ba040c0e6821b02160374093807303c2203e15281c48437028406e812700e607840e381c50022086c05e480783620a0a36fc3630b120e941d48409077a129436f47dd820a016a36fc0a101c10d8e2c483910ba60e941d3802f075210241de86df07d2008403e80ed10b2216c46788d10f9e21b427784490cb20d8c12980c1013603743c6c35706a6193a295c09b01790d8e2c483910d1e0ef405d8023012e08c41cd852b10be1c0c4538ca10eda199c402813706c6041c05a46e98eda31845d0436386f62f2c1b146df83061624017868f0ba60e941d48409077a095c06084a50136037409383e90042120c03e80ed000e216442e88cf118620bc3f987eb043201cc02e85f985320ebe0f081cd038903c60d8827c807f0a4438d402f874e0e9420483bd007e00bc078845708b2105c1e983af0dbe09c41358033025e078c2fc8bc68dbf0ebc2c385d104a60ef40c186df0e121e340f186e907da2f1c42c885d119e230c44f882f0fe6211c44b86330d5215843da829b039e)))) (q (q (ReplayFast.packedGroup 6 0x19d4604858b0b9a08a43808717194f1ccc3ad86af194e1b42604cc7b044a15dc25f85cc909f00cc2d0825b025e078c46088c511920ab4427806d17b201dc63f4be9981e30b42c48d010b560ecc1db84a1002a32b412d8be91a0e196433387030e661d741b48c090da9341e03e83e900422a346038c810fed2fa62d583b7002a32b401e8037076612ac2548c0f179e31ec66b8669192219440f38d0717d208dc62f828318ae089c38b86a3028d2fa62d583b7006e003c1d984ab18f608943518147017a12245f48087021d341e66b82b7057213b40a383f917f53416352857e9a070fa41ce4d0198f611841528bcd179e08940e4857b19ff00541db4cfd825201ec0364cfb8b0a1cc432d85ee99ef33dc4604cf98c9a2fa45fe875900ee194436d81e1118a04bc156806c99ef231467ac44f073933ce64886510eb207841984cf18ffa2322677cbdd03b133b6134877e99d704ac1b5832e99d304ac1b5832a99cf1d041c94cbf8b5232fa672c5010ea5338e2a6847a99af2f3c02783f107c533462758752999b1c342a584cc998f1c342a784cc998b01dc0364cc3825e01b265fc5d3173132ee38086b29973074c3534cb1992617d2657c58900420e74431844f0fe222dc35986ad05aa0b5c0304cad855e32ae2ee8c61039532a605e82291949329e44188be994b16241ce8c850d69328e644805a9933322402e4c9799120182649cc81112d323642288ba9917073402c4c898fd63206294839c90870b843f7884298ff152c5ee847a98fb164c1fb83a29897162434787030e66312c36b4c6d8eda2ff43294197832e00f41db4c698b5e0eda2ccc5990b1a29fa0a2c54d08ed04fe0a284e1027d317e11b82410379316638b85cc98af162c33285cc989f09ac1578c149887211444e4c31889e22dc29488970e6e2f0c35a4c2f988a31ec11b8c83044530b62d784af0765307e3a98a469823174c2d486670ece3242607c03b09620ed2604c7af111a23625fdcbdd17eb152c23a47578eae13643a84be997fa152c23d4be78eda2fd25f2c1f903dd2f4e0f381c68fbb02043ee4bd1854a2f345e781c89783118406248cf80f6233a247c07b091d2ee65e782af177a071430981e50b2a2ee25decbcf03a6075c5dccc7b055e2ed615e8bf9044e08dc2bd81bd03d2072c0ccc01503312eb603d8143025a251a5d3c015039509e62d481bd14fe09e401c8198974b01c403a807b024e04540bc4ba3839a2fca5d0c7670c9d2bb6348822f15d92e7e04c825904292e6e3488c68972f17443194b778ece1c3437a4af5812e1f8a576c7330d5d2ad645a86ae955b15c441a48d38572089a460c761118123462be8226919f04b403748c38e5e1ad2460c25b0db522ce61188a784ae1b02452c73511a622941b4826890a30164428805a914b0b8417282990452089243cc56f0db521460e683e50c25213e428884e908b2144422400d90f200322b8c8a70ae10e564538394911f229c45247d791861f5a401c8c31005223646188c088e72344239488391a222ca42dc8d110b520f6468883c8f9f233c3e74881910622022b8c88d0ae11f7e4478570801b1f7c00647d78fae00323e7c7cf00192aa601d8a9e954b16bc54fc3b9005e0eea166c2cd182d186e30d85aa940328043e640ef84a603ba54dc1cf17712a560c18c309527002c5da48f58b4223d2448c09911211b7e11886de8b6f102c2db45e38b0a178a10fc0a1043d2a4608a8c1e8c4314943104a8f885232e2546c1e318590e6e1c8839a872f0e441cb439987220e6210bc183042d0e761c8839c8423060c108421583060852109c183042508660c1821893df31144f746f18b521bc2545c255181d01060208a929513164c5f449ef8b5209ac4f74a818e52051a53fc1eb03ce06f253ec3e70b0e008c1cc4a398b521c1a511c4d5080521ee333887a874f199c1d3487b8ba621ea504c04d0395280659c8b350f4e2cf24f8c369065127be3bb86f68147174c05149dd80f601624ecc01901b5275e3918754930b14143aa428d851a09ea3c3c5a90f0d256e1b2817e92571d7436945f38e6a19842f9473d8e7a1d2427647ed914e1fb247cc5ad033123de25c866c91eb174432d843691ab196c31448d38446089c114829905c5233605080da9197177c0e547e38fc6003245ec7ab05c92256468889481e303c42b848af9006230c41f48ad954a2d8402a89b890c32d9c4e080551551128e2c38bc707da218425185ec9123060c14d8255042114c63ad85d10b0e196c65885310c5117162c88bcf0c1d16962e285a50afd17965e68616894b1c0436943a9845a042c05a43a78e821f0a017c02f07950e961528bf886e7028413481db855e089a071c59717b5022632e80e2805f0224017865d08120ef41e380e387ce17945e3402f81c6076c050802f01120e9c1d483a5078e0f441e784a50ff2224406e852306e522460f1876101420374291810d083e2f8427383d907d201f44488785159207e44d647f9814209a409844a5814216445ed83df083e148c06e43af914e1fe403a41db81c60e9c20483bd078e076c2c484a50812162401982af179e0eba42ec8630fe71fc402e43af87d2008403e80ed10b2217446788c30fe61fac03883af00b9227e46188c10da522661298130912302ec0148b928563175435182b10e72222e3b2872c910f) (q (ReplayFast.packedGroup 6 0x34a6c9c0a101891e0e3c184df0ef9333625c8ccc8fbb008c3ee4d918a4a1e026c7c39f042d36362c98cbe9b17007c05a4d898d26095c10c4d87979a184a442c8850431315e2d18c56984b095466f8c25101135f61388c45014235f26c2c0970d2208c41cf8ccb816a332c10b4bc58cb2196c5e24d0d9aaa34342f140c58d3603123eac7d50925360e5e68bcf0c2d360600f8105054a02bc11482209aff1f8c4554d7d854a089a465c4ed0556232a062c23f018935ee37f88089af315ec2bc82a29aef0c1c180872f0e8608a42c2868f0d6a30dc2f64d758d260a1a43fc09510fd1f761f487dc9ae7073403043f38b260e8c27f83f309d90b0e14e82c29ae31f3c3f3805c9adf08c42494d6d820605ea058c803016135ae27683f50745357e135829d1abd35a60118cd49acf0a7411f8d658d36089262ec58707da31742f84d6390061faa28ac2310a29358625c8ca09abf31141134d5d853a31141104d5b8d2609641714d598512355e1f283e907453556381868f0da1354e12982290429354612987d29a9f161c24942c381420b0a27dc4fb0ea90e261c481b1071535363ad86d29a2302640198d109a97174c3338c909a9300ec2064d4786fa05ea0a2c0770289351663986da9a871a4c0198d1293e3078c4f84d41826e036a4eec10913b934fe15884969a7b1fec03a4d3b8206045403d805a9a73196c3154cbd8e5e32f43a14d378306026401987e29a6b16bc5ea4d31807612e41da4d2780f6328a686cc77118932c603d8cb097a7026c31342cd8bba07445e942b19a4e177468682b10d2216ac1d983b709420054018803b092a30b4699822f0e6e34c45cf8c6119561bfc61181c7053220ec45888d7117e07341664d33872202640c18d2f1a46204401083949a6322446128d229a5f0a7c6554d2d8bba318460b4d238132348a695c3ed1a5300841ce4d279a1a17442c282b10d2212541c883ed004230cc0c182870b3e16841d983b7097200c404c87ce99f3161467c88968d0f0fac32e87310d022de43438b589a4b0a4c1c34d1f98c231b2689c1830132347a40bc29f102d343615886911a1a16ac1db83b3094200ec6898bcd045e02640188183185a12545cf839100423472689c099006200545e78bf30392318414c8d129a2304bc6884d23825e09540694d2180ea31e419649f18ebe27c2256c4b3095a13b2686c2b11a1a08bc3488183092a0e440108c0f185a02640198d1f973e347600688369a371d643ad87390e5934663e787e69a2f0a7c0e281c9002a34525d2c07100ee01ec2a68ba49a2b02ec1a985829a1b2f345e782b10d2234342d783b3076e128425c8015006202640e48299053e344e09782551a23034c61282189a1b2f345e782b10d2234346548c0f00420e442d08d0f0306026401982591a120e543fb8835118a33f410c811505320b8c0e48379002a1b644604d0d856234346074d0f83c2078c412c29f03890a8e39d82a285c7086410a829910490b3616682e28f731ee41d14d0d881613bc24a4d0b826a0402445c75b0c550a8e151888a9a130e4401087d699ef0dec67b4d078cb217ba680c4a101c133e645a8b9a99ef1c343e34ce3991e017402c83e50212153423a4cb1825a01b2654cbc918f9046632c8c8e8227044c08c84ec991f01dc03d8ce298971b4c45f88830d6530ce42c839c92571c0c4954bc58aa211ea545cc7b0d36091406242b18562125a3f9c58507460f9464785f48b37073c39b858515150ac615887f3039e1cdc2cd85d10b0a1254545c02107da32c23f9c2b10b0a2f042bd857d076e003c00a87f28b37125415885850bba16ac1db800f002a00ec2cd87f3039e1cdc656868f025e00c463d802107da30cc5458ca9178930ce1f6802100fa01743f387eb0fde3144294889b00de0e6421585f695170ac42c285dd0b560ecc1db800f002a00ec2cd87f3195a096c34780310942312c67c47f3854a07240e6849507da1fca2cdc5ab076e00ec00a8cad025e00f401b85dd056231146178b9917822a2c2c7859b186629fc3288201038d2a2e0e787370b0a00841f6839d10b2218c2948c310d761fc444b822900c217dc54582c70cb233ca5e0cc7b178132a644d87ef00c2040c65447f380420e7410d886300f61fca158c2b1092d2fa62c885ab0ba62f6a427c5af099d0ac61588494858709a411342b1979e30b43478589004234046078be9109e0fa416182af006601f420582b1002a1b1c0e581cd03c201740388c0998a21f9a158cd010b1230b43478be9109e0b0c1578c7b076e0ed42bd85a7094212ac1128229194e0ac41578bcf0022341a158c2b117c22ef6026804f09110b0e1f48c0f00421d8412d8bbd006201f4205812f03c601c43fa82ad0fd2213402d832f05860cc25decc0f07d2168401083b5094233da427cc090b4e213c6848037177a1b1a684cc7b181215ec42782af044a08a42d38cd717d22f3c61685891a020ed436c84a90956329c1588bfb07f213b4026801b1a0f07240128bbc994f16843478703194d213e60485a70b6215ec2b98c0f19ae2fa45e78c2d0d1e340463d884f09421b6401b8d07046e317c14181d30cf6089c5f986110c260ae40fc85050ea631fa683cc7b044a088c15b82b905060a442668539091130266078c2d17d2168434785891a020ecc1db84a1006e213c15786c7177a) (ReplayFast.packedGroup 6 0xfd61f6802307221d9402d8103060e0c0439782291a860fd411f450d8e760a7c06583ed08420ec42a683791a7e008c2f0810310aa07343b2850d00b9215618385050fe731bc20245e181961cec1f685871a7e008c2f081cd192d1786616873b053e032c1f683b106f234fc01184210eca016c03b8c8f178a1fcc1db80150392178420285070a0a0c1a3f9c29f07da17442bc85a70392071402781e5080a1a0c2838d768ecb161c0118c888e770ec41bc8c2d1a7e032c011839108420a7c5e78cd7179a07240e28bb7002a00641db83b50e5b15cc2bd84ab09521cb4276874d07f2185a396c73f0e5a0c0c1aa82291a86089a1fac68f19490fbe2d08077191e31fc32c888a8763032c69f810500f605142e883ed1ae2188c48581cd18b9051669f80cb084200cc04a8bcd121633f43fb8c3b1a1231940c186c70db1032e0658d3f021605140e7801f08420ec41f283f507de153423b8077074201621facc210db215cc00783a287df007c4ee8bff18c90ec60658d3f021605140e7801f00c20e863f588031a31066e2b98579074600440e541358fea22842e88c5a8223241448780cd83360f0444088548197032c69f801f053e05142e884210066025408880cd076e3084007801507420e8c2a685750761044661680cb053e05142108d3f07ca0fd41f783e306f2153408883b3026a0eda1f1c01f0066041403d8d65091d0ec60e581e115590e860198d5b091d032e14f81450842032c06683c50766003c00a8017006e12ac25483a30aea15dc2c7848d0976072c1f1847708ea079404386831b6e0a8c27640cd853e15cc2bc85a70746003c0098011004e123424283b503960f8c25d84ab03ca11dc23a80870d0636dc6bc84ec819730b469f801f006602541f283a1020a039c094807b00b61f9c3f58c63100603340658c2104a609642bd8d80874310841f783f507ca30b414f814506f2153408883c5076604d66108015002e12ac2548db709da168424984bf1a1a1d9439d87c682230e842d385b10af215cc210854d07de0fd41f28c2d053e05142e88493090a1a3c0888015006e0ec40e581c903ca07340ea81bd099a1c0438c87310fe50446210854d06f230b42d083b50db212ac6868d7909da044409a817a9a1b1d6c6864db78222342a6b8c01f0066041403d8cfd1acb302402d4bf58cb2196c5fa4c5b80e2316c3164d5b8fee30ec6324c5b80ee2f120a2c421006634fc1fb8c7d003e316c0858d190ffe201462887ed179e356c6b2848f18d607340a280589acb00cc67e814500e1356e62d8d3f003e10841fb810b1a321ffc4438c7d001e0f142cf85af0db22fec249875b1aa9076e129825903b5346604a8dba98b7108463e80110a5f2f3c14f852e955b11dc23a80770cb213ba342c1830b421a4c5568b9e884310843428c5b1a7e174432e83e7122300cc04a807d1221316e210868507ce161c69f80230cba17442058033012a01f4277890b12270734471c05d18b617c2470c229046635923dcc88f0f72159431647b9911e0e542b1862c8d0b108432e85d1081600cc69f8095003e01f41f584ef12221ee434281cd11c623846b84911803e073c5d787e70fde226c2f888658ab615743e746859a7e0254019840b0842174432e801f00fa13bc1f587b9039a302c0e8805d03761f9c342891312221f3a3dcc1c31a1e004402785750f7113be03888651832158c277490b8386343c00a8579076d21960388c6918321594277c8a90c5910862058d3f10ca13bc2108023072200cc04a807d07d2042c4708d1900b510862778d3f10ca102c03b8023072200cc04a83e90216016c3f38c510f9e01c40c188eb121607845e782af0a0e10840e54481890213b2634cd5b00e113be6348d3f10ca008c1c8840b0066025403e83e911c21f5c3f587dd00ba0de40e684ee9ab71f5c3fb4c6980ee02341bc8bcd09df21941f48d3f00460e442058033012a356c00a80191b6e1f9c458805b020631a420584ef053a359c1838db50b121a3c4614db798a201c4602cbcf1a1d219620580331a7e025400f807d10ca042c60288e311c21f5c3f587f700b601640388d59039a2f3c6354c059a7e042c00f80951b7236dc6024dbb9b62124a6dccd3f021601f400f8095039a01646dbc7eb0926200c6d8c2330169301603e859300b60f946ac8027179e2fc4309486580fa34fc00f840b0066025460288e311c21f5c3fb8071053e07844324d5b838601c43fb87d703062f42602c08d06f236c40818bcd180a356c00a8011076a120425d84ab02f604d41f94d5b80fa34fc2058033012a070c03887f7106630b46ad8bd09b6b08a4118829d060136c60198d3f003e01f45e6840b1b62005400883b71ab215e402d87e718a236ce68780709b6301f469f801f0b26102c0e180710fea1fa402d83e51ab2003c01383b717e215e430941c383c20a7c0e14daf85820cc26d6c32f065a094c14c822685b708b414d82da9b57025c116829b042d36a61168b9f8d262e7a6d3c097053636226d2c4770c0e11ea0afc15f1b4720ac401887e891713fc091436389160d8a6d0c0a1044530c62c283ed039e30c41ce4d9f900602d2059c0b31b3b1f9445d48af915e02d26cdc80501693666092812289fb13f408f48b987ae22e435a4d398ba21d7c69c4801839a20026cbc6b31b2b1c0426648139026))) (q (q (ReplayFast.packedGroup 6 0x16ac62e80e70066059c612882718c6336c632825b094217743868767191e2e62048c14b098a152c2a784091a7e01fc205812d0b5631bc1db8d49006e039c48d89d1040602420a5c4c50a96153c0a584091a7e01fc205812d0b5631bc61683b71a9200dc01e80e704b6246c4e788070121052e2a7836705522f2c3db872f0a76152c2a183eb0296248c24a840105fa053c18c89e692470fac3558081025a02344a38bad01e624ba355c081080613a41ec811d011a24c20a5c54f06ce0aa45e5872f0296041424a82fd8a960fac2a780810a4e1004177808d18de251a177cbab0a1e32d2176c231012e085a154ccc90a9e0d9c2a585270b5631bc03f812d18ba00cc247808d0fee31444a788331876209c355893f05520bb408182ef02c2250c073830f08c21a4404c821485db24fc1b38365060e248c14c810508c21a4412a8212855304b41b382fd05da248c4a18157020a0c3c154809908c11aae35584c7129933262628cc899c7168425088c1096133262a783670a76152c293807f03c60a14628886b199219741f5844a99930234160841f07b213a41ef8bad07d2164c2f24cb58cba325e1f3844a991f15cc2bb86f49913164c3074c7f98f6317c11245e98bd203b2637c5ab027e31762588aa894fb049c0978d4690fb0e4453e482f803e042c4174407826e21f2200c40709ae100262dc4d509ba0ff24dac40b0ec226d25ffc5810d6508ae3488099042e22441154bfb89f2100a0c2c18503bd2fd612a86c097d7094c09380c319412d8e284874e955b164c2bf4a9b8036244e1ee8402921f12e455246fb8b521bea485c0f90a4602fa482c8090d2208c418e821691e3078c03948ed94ca29542198a4e91d7200c3fb46b98ea61ae2474cbcb06f60c0a46dc2590d261b5a46ac3d30195222e2d58a9e91031c0429a48798ba2235242ac18301321f8a427cb63164d1fce34a884e8e77174c64844a58a123662160c2c1181d0ed61528846875f19640c442c1826a032c019812f075e0ed4616876104b6032c0f18d3f003e01d43fa82ad0fd221345ec832f06622f741608ce2876b0ebc065812f006604d40f18d3f185a1d8412d801f021601f403a87f5055a1fa442680591b5e0cba1d7c0cb025e00cc09a81e3075e032c09780331a7e025409a81e3185a096c06984a1076a005403a8761055a2134198839f17a10ebe1d78810826b04d42d08c2c826b303c2528d3f0816032c0f18095006604bc616825b026a31fc5ec884b1876336c069854d0db211ec6d2803d0cf607bc5f9413580ee129461680cb025e00cc69f80950e76008c1c8840b03c604d408587f300da021436c87f7007a34240f788f102d223a2252cc0f019604bc0198d3f012a129439d80230722102c61687f30db200545e847f384b6034c40887e1072a231c2b788c0894b303c25280cb0b3e15842d083b7076634c400a84a104aa1f7e1cf8d10894b032c12a812f006634fc04b81830e76008c1c8840b03c6342469b84210fee23244068cb100da034c03b84a118fe30b42a684cd0ebe1a4c252473b8816032c69f8c7d003e003c1da83b7094216bc39d810b181e0254019812f04b6346466480d28e7734fc0658c7d0022003c1da84a1076e167c2d787610e762f423b2c1bd172608d4111473b812e0e7c12b86931a8a3622396c5030245188e34d83728bc32f3c5e68d0e8a1b22d435944778eb218a2210c183012e11ca1f7c1831ae90dbe04b815f845a02d20a2c7df06de04461f6839c8197303c69f80cb0046044408581450b0e0fb40e78c96828b34fc065811102be143404a80330722008c0858421185a16841d882af0a9a0fbc5fd847708ea1d6c03b8083010a196433a8145039a01643f387b30f9e15ac31443ef9a7e008c08583e50bc214a41f78d088bc32f3c3f588a300b6018403b8c8f039a31fc32c81c50eb607840c4450d821600cc04a811b091e23ac68487f682bf34fc04a803301960e440118111179e042c21081350a9a30b42d083b1055e057c5fd847708ea1d6c03b8083010a196433a8145039a075c02c82bd0fce1ecc3e7856b0c5607840e5801500320edc2bd8226828b34fc1c8802307620abc5e78033012a1b1c0e281c9076e1b640f480190af623840ed8225028a2fac45885890d1e32d20afcd3f012a00cc06583910046044461683b1055e042c1f2815f039a0184255c7e70fd61f3c29483ef8aba0e721d8c22d1a85057e21083f907ca30b42d08d3f012a00cc06583910046044466b8bcf021607140e481e1002a006402683b5076e1b6425584a90af613b40ed8d1b028a1f9c02d806701a6204444783950ad60fba0a2c88710f21f3a09acd3f0216008c1c880e7023604a403d813517f60db40af413580f600cc04a83e51ae2016c31187e70f9e236c23588ec8233215408b87f28223108469f83b1019605141f683e3006615342c385d100460e4404a8c2d022204640e6890b026a2ab208cc8930fce017408c85f0822315341bc87b30f9e23d408841359a7e00cc06583b1028a0fb4210829f07c60de461685a100460e4404a88550eca242c0818117026a018423981831535051669f80cb00460e44210814506f20a7c5e78cd7179a07240e28bb7002a00641da83b70e5a30b21d8cd3f0196008c2108c2d07620de42a6873b0ba2161c1f6829f0a1a2fd423b80771226) (ReplayFast.packedGroup 6 0x8f42a181e10bba152c6748299177a072a2a5c36b109a1aec15688d7091e1ec420486591519150e6588c7919d508f612982550479132e39787310e6619a42074469803e039c0828da302cd083e1f2846908a2118c5468d711a7d05861b58389183d02be054854d0b52149c25d8543015e34fc26586f9041d02be03d8129012a007c073810502c2209c4158c631006336c05782530462311461c4543897602a42a6807b025216a449785270812123c62888270a86039c1404543891e1fdc2a185150929150e62284c70de914560c180991a11127e03d812901ce04143ec8c6488af07dc1c6420f88ae11b464840a9898a00ac05486610b5224bc29384bb03e60fac03e844b10d621bc4368c51112a01bc09787770a2a060c04c820f06171c2c185420f9a120fac3308585092a1cc400f85ed0ad21f5a054c4bb00fa1314054820f025e24bc0f9878711ee01ba107c4bb041e145404c81830eee174c2d4892f0a4e13140f9839100fa34241f4802110de31a422581e11061083e24a80a98152083c262853d0a8a145424f84bb0b261ddc2e985a9185a106c61a8015002e1e1c2bf84c7090a1a7433684ed04a60774150c2a11b6d14563bb85a913de130c350449f80460e443bb85a9125e060c25787870b1208c4348849f0e021acc57a88ba893f1bd434f849e841f174c2d4820f081212bc61683c7079e0f443c383bd09960bf46228b990df61654130866b03ce194217ec2550181083e497812f05fa1e1c1078d8d0b12008c68142fd825e174c2d4825517aa01f440485bb00dd0a3634a857e815324bc015852700fe04a407380a906d6059c4138c6319be319412982550942311437d84cb03e60bf2054c0e7012a16a44978777015210242578c2d0d421e1c1de8515078d02a624780e7025201fc2938c51051902462c486b4805700ac05480910dd102a62a583eb005612ec054854f0a8607cc1f189228a8702a42a5854f078e0ef403f887d10c61fc4095453b90fa0f1a271c5851a9d0c66011816285531774143c5ab0c9d07ce20481f28257041431c40a98a9e152c0158081092e23dc4978409091e248a040c4c51a7d00ae04080910a76152c1e380cb083e153c2a1854b0a7602440958081092a00ac0838233078e032c27483d9023e01fc1438c5d0ae60e8c009802d026202340548928850f039c0a08129139100ae2a5853b012202041e380cb0056107a0acc7ed1b3500ae0488081078e032c14383ad0b5e15cc0ac85430a9604ac24a854f09d20f6403f83a3098e0074015811d011a24dc48c89330d9a039c66a82c2850f0a1c2a5853b0122020424a83c70196153c62e80e709762a7c03f8129083e003c01b84e909c60fcc0a0865d13a62fc448d41598a9614ec0488081078e032c0ac815b8aee15ec1e383a3001e056a143c54b0a76024404083c7019605c6273841e810304ac048854b0a9e149c0b8831901021a3c3488c4e8103042401083e9010216241c882a9189e102c24c85a100b61f9c3f88c5110ea01cc037844b0012187414342a9821208bc15445c581362262154c02107d20204205849900b61f9c3f886ff18a221d407780730896187415440ef81322e7c10a85af095e03ba24cc12702520dca223c03b072712c406e4373807612c42c14319812205c4095854b0a9e00841b9831918ba12c42bc8d1686330c641b9c589039a340c2948897179a0fa432e85d10be10c662c4831910b2340a18ccc5106322f3c03f840b006636ca18cc37b07ce058c43185290fe2225c5d5872f053e34ec18342a98b120e4462e803b121e15ec2cf868f06e6060c14341718256024429d854b0a86131424f8619019504ae048854b0a9e150c29384c5092604ac24b41638b0e0f9c1ce412b8196102404083e9033a04ac65a844b0e8219642e2412b90da1fa43ee409d8d360272048c0910926152c095840b0122152c2a7852702c6248c03f812d04b605c40738cdb18c60a364138281820a05820b1c4af0de104ae2a7854b02c6248c09583e707c605c6048849682c7152c09583e705020ef42a785270cba058c3b085d711521c540408cb482c70244389853b0a96153c34a84af0b5e30b437a812d083e21a43df83d914a904ae14083bd0122153c29385910e82125c01184bb02c6094c095825504ae00ec552412b8e260e4c11f822906ce041c09580a10261058e2a780910e2616443a0854b0552125c29d828d072608a418c412b8256039c5fb817102c50c66670893e851b0aa43a085910e260c6434a8aa50b5e108c362803b007a0a3218cc591092e025c160869306321b141148215106e0f5c41c43198ec215ec34b8c5d0f0a04ac073886913a90ac6611884906550aa64918be9125e095424c87f71876336c24b42818122125c011854b0a9e149c1f482a905020e5a154c08107d2111a0a5c2e70c210246048814b098a14ec2a5854f0a4e01fc09682a903c60a1462882ad104e21340b2816712860c6408281e3050a3144435807f0562107c1f08495196a0e7a4a1c1e3050a1fdc294893f01ce0cb249fcc0f014200ec258886901b90aa62a7854b0122052c293892f055223dc467492f8066248e2d58c5c91ef1fdc294832c900f00cc691432d892a16240108d0286330c9c196825304aa095c3ac870d11ed0aa603f82a885fb04b403f8167104e314446742a9825a)) (q (ReplayFast.packedGroup 6 0x9962a686390252099422ec07b010203e40aa802b12d225b43cd878912d625bc261833f1941099604080f9057615042a6826505f2048403d8109124d0aee2318451019509962a6802b0102150407c8639025209944a9896505761d4c17d8057124d0aee38e872312de0aec3ad827684cb01ec2a64163851e0aea0aac46d08ba032a07cc5410a721534040802b03c604b407c81550f021ca4275871d0286058c38a8a2d0e62099431cc07b12790996237845f0581058e0a1812d06d6291c3998731179a0c1c03d811d02c625120aac02b0102153439e813f04ca00ac040854d02aa1c5429c873d028603cc3af836b0c71055629c854d0056020439e814301e61d7c0f189ff0f6225bc0aa89da8f63153401580810e7a04fc132c46f08be303a07cc02b01021d7c2a6836b03c614e425d849704ca1cf409f814301e603e43d8871513b627fc0aa80ad12de2ac4101829307191ec60f18ac10c722f940c7819101c1099624b84bb098e13142a6812d005602041b585390f061e04275871d028609945228a4713a21e6c0738a4308ba303a132c12d03c61c544e68a2b145a039c3cd8ca114520994102838c8e7b04b43af836b03c62924517871588ae07dc0d181ee8df7196c0e783ed0df62a840d881ab03bd1bee1b6865b039e0fb4593814915411be60e78cb68c7327844cd81551425187639487808c3308a411982311ab917b657c80c716bd175e42a80d68b77025c482454b8e5e1ccc20745458b2213b439e85d50c1d150e00f809508e514f600f80950466042c45782dc8983311437a8c390e1e0982255c73306d20b7417082290466040c63d80bc893f08bc16e43b18e62161435a42b185623622040c08112450cb63a98b4085c7177440b423d9902212a10ec68f1255083e011820e82c711bc22f8d3e819f04243998937138a33440904081819e020424a40a9813209640694081819e02a4497802b0a4e00840b1821d10b2218c42d844f18a21fc443688b702e601f41f4805b00ba07340408409091e01bc225812f0cc22a445f4873305a61a3c38185890d5d0876067816102e5058e0108391019e02a4497818301321a4c12c851510aa0e543f587f710c620d410c816307d205ce20b8167879634fa0b1c299019e24bc0b1807b19fa01740f081cd0a95058e2a68161865a125a067c0a9125e149c04a823d0d1a007c0b9839102c2127c2a6807d07d2058c12c84211a26203410e80ce82c705cc2938161093e15341f4801f047a1a342be80a900561a6c3818589195e0e74294816302ce31841da416182e602a449785270942222c00a81610502209c4158c630a2a336c12d8cac82c305cc1c8801f047a1a34054802b0a9a0fa40b08d430d361c0c2c486b3190a0e720b0c1730a9a0fa403e80a909420e4400f823d0d1a15f42bd8095125e00ac10e84c709561c0c366869b0306145421083b102c21fac406883700b601743188103039a0de417144ab8a9a1514445803707d201f449089e517e21f140ce8650843b0e4400f80ad0956016a0b9c0a90056131c25d84930e0608742608527093e27a42a680ad00fa28540b989b6898312ec27b823d078e15ec260802a843b08f401584bb09ee0f1c2bd821d09833084260832b0a2e154a10ec21d047a131c25d80a90056124c381868d003e150c2dd892f078e0254293849f13d224542a680c308e601f40f987f500dd087611e84c7097602a401584930e061a3400f854319c21304572821d16051306054823d0976153429e868d003e124c01587030a861a8c26384f70af630840ad888b0836005420184c08b77245c47288fb018e087447f454384b208c44048d430dfe156c63a44c18e0632b45e8875d028e1ccc3a98b8e82c7161c011823d0d1a02a401587030e621ab445888b718c6113c0b1854d07960cac2508c6481fb03f405f432b8b56105c1d9423d865608f43f585430996130469742818252039c03d82808997007c08584ca8983150c11e87eb002a0044445801f0a4e1284260849f0a9a01f402e854f87d635622a5c5dd0389150e19580a90b56073400f8c610bba205c38381c5039e0abc2c98391076108f61958095015220cc63085dd047a07340e28299055e1a4c12c8218847b17741958c61116a02a4497802b0b561c1c2c085430b26133c28a868f0e0608f41da45438b56007c04a892f0056152c3eb856b0306150c6568417079633fa2a5c5ab003e00ac29383910ad2150c2a684171842127a2a1c07d07d61984471432b8152096c097801f012a24bc2ee832b02ce20cc61d8cdf01a61534250807d1116005423481c9039607345e681e107d601b4604805c88d30a646c482a482cf1774097801f015224bc01585270fd61fdc41581670a9a14f403e806f00da10240f085ab0cae051c39481c5039a2f341f5805c82cf04bc073836b00f6059a195c5dd0152096c097802b0eba007c1b4810b08d21fac425832f0656078414c81c5039a132e02c89dd00fa1532234c0a904b624bc2948c3b1006337c2a685ab0e0e1604085801f1a06346211ec2330d65083e2c4839a82c30e44011800c815f198464b40a9815e1a5438580a90a9a04a42d4802b0a4e01ec25d86f50df61ddc129836b092e039c6298cda815f02a42a681290a8214e42d4892f0056149c05787590eee1dc41b5813f00f6083c23484cb02c2) (ReplayFast.packedGroup 6 0x14845988525148e1df422f812f00d62afc3238aa888bf14740a386e487730ee44c989950f4226621dcc3b90f5a1e944e043b993721e8c4dd438f937a1eb44e143758f2a1e2c4e0435783c601cc3fd818886a310f4216899d005e26921a3c5ab15510d060108c32866f1a8c11242d585aa0b5c02c42ef81060f3402542938bba077c0e24279806e04d213bcc45185e16a413c870704ee162c2ca8a7e84ef31145e082930e6e16a438381e7189e30bc2ee81cf095e2ddc13b8369070e1d5c53f8187153909de2d282ef04ed0a4e6228c2f0b5216643834279892e31142d485dd092a09e414981d30cd6071c0e2864f009e013415c877509110a4e0da81a90b3a1c1a13cc495188a2f046278c2f0b5209e41498757066d0a4e2d48293066f12bc5bb42938e6e009c2d48369070e1c1c149870f0b822802149c7370b3a061c0e78a9c84f331145e08c4f185e16a42ee83350e660da41c38293066e2afc4ef87070b161654130827915de030c1918a4716820cf62928828866f12443a942938b5217743b882b90c9e199414943358b52199c5d042ff804230c217dc5a90ece19bc32742ef8c9634fa149cc45182a09bc63f42818e5e1f1a13bc5c3191d099620b83d31a7d087e63d869b048a08920f8c5dd14fe195a0adc55715d9053e1c88023072904d62578aa48203102409a409f8b421d840f18b9681031724344402b812e0e7c6c44027813e0204205802b0cbe149c0a780270ba201f41f581cf0896143c2f94027829e040404f8081081600ac32f8527092a01f401383e50896206c41740278202053c2628495013e2f3c2c980810056124c1d184f7004e056c0ab82c082b71ccc085807d09ce13a43a9812319122fc449c414f8202131404f8081029e164c5e782c1179a145c20f83d907c2184c0ad885f039215fc0fd829f02eb16c40f7414f82020204015809f0cbe1a040a784930e6205d40f88517083e135c3a783eb16cd07c601587310102027c34081010816197c5bc848d0e9d05d620584df09ce107c343414f813e13e40a784e70805053e27c80810056027c3408101098a102c32f814f09261cc43a78b7902af145c20f414f89ba0f64065875f0f022dea080c09f0202100404f810107ce020401586810ba2102c32f852716b2145c20f84d70aa601f465a82ef135221ac39881750f662c9c34c879f0e162d92080c09f0102102c015865f0a4e04040e6802100fa0fa4225881b00b9040601584c5013e02041608517083e135c1f083d907be139c29381c9038e040407c81fb0d1216f42c586170d7215fa080c40b0cbe0a7c03e83e90b6e1dcc22540f98c260dc43a98590819f197c5bd8797159d031e1a381c8813f0f2c04080f905760554067809f020215cc0a48577018e033c04080f9019610242a6852718ba123c3fb8c510a2a209c1408c1a829300c401984b1077104065e78d86818f027c067808101f20aec0aa8a890b262f340f88612813f033c040802b0cb6020407c80c7013e055429c854d0056131c080807b123e26fc0a781570f261e7c4a5893513862704079835706a20bfc0a08983131a087c1068976820301ec4ca40cf8a9a01ec2a6802b06da020407c80c7013e05542a08539132a131c48e89970f1e1e6c4cd89990e3a1d4c3bd8497020e039c49682771ac203cc27e40c788de117c065409f86ca020407c82bb02aa1534293809f024e0d04063810100f60424067816506e220b40e687ed09960eac4ee40cf805602042a680f902aa0aec04f8341068a031c0808337067a15045e7846d038a12ec0fe80ce8203103c17d82f900f63014493895300ae2592063c08101f20aec0aa854d0056196c063807b0292125424981050e6224d417d89c0818f0204015865b01f2027c19b834102aa153439a80c70eae11b2063c07b1381027e07c809f0676020401581010cb6031c1a18264818f020407c81550a9a130c6508129146e274c0638a6284cb0204015865b01f205542a6807b13861d6c13241018202027c0fb80f9066a0cec1a18081057605542a0854d00562f3c25d807b019e0dd45e686130ae6162c23186f70eb61c0c4e340cf871e0a4c14b8221045e01ec06789770f1e25ea25dc5770c1e184c38f875305f1118e01584c30e3630e2080c09f01f20cec1b284630b22020407c82bb092605542a68527179e01ec01083c30c261d2c0e6810913ba1fb4416816502520402231c08101f2124c1c8809f068605542a6802b0cb6118c2d0875b138629ac03381290a62188a231c0f906760d0c3858265897619b2080c4b11941027e04f808101f20aec249836502aa15042a6802b04ca0a6414f8463020216441e186130e5e008408481cd10862772080c65b0e6a275c0808ad688c71bec5e74265813e020407c82bb092605542a6802b08da118c13283c288db020407c82bb092605542a6802b08c6020407c82bb092605542a085390a9a00ac22e81cb038a013c17c86fb090e1512231cbcf04cb196c0a4c3ed00f626a204fc08101f20aec0aa85410a9a00ac04f826502c605245e787210e9d058e14f82b50ea505260e282f90ea6052438e816288bb0acc504426584ca0dc42a58bcf179a01ec084893901ea0482132c7310cb604064e0806514d1027e2a0854d005618e4094826508ba027c275875305f60bac17a8101002201ec2958105124d))))) (q (q (q (ReplayFast.packedGroup 6 0x27b2020c01b03fe080c05580090cde06c403f805f0bba071c17d83eb039e023400a804f009a010418a83130b56222c3278a8d0a3a1d8c01780d5050602fc50e40d5896a13b42a480d501b205ec2838a2081ab2a1c541843d1509006e05580090cde06c403f819f03360d9c00d8315062617741f582fb037e25fc4a3828301aa036444541bf801216ac54683d908062fec07ac5070301017e2048170803702ac004866f033e066c1b38209039a17741f582fb12ca10040df80f51792006c60387f50fd2017c3a382d1030225b43db8bfb07b2194a00dc01b17c2026c12b827f12bd03d6085892701ea122a0dfc015003200440df8a9b12c21414162896c833f02ac1c281fd0012177435381c707d6073c08480150032255c2658924833700244b1899507d626440b883d9005e2fec4c7843d132505c62d58a8c81570da40b880ab040e080410281cf12a902ae330836902e202ac4ca81fd039e2562055c20303fe073c05541718e6a1984004819b02e2176417b819f0d1617042de81af0afe1cac14942f780121c8c38e82750d1606bc14942758bb20a1a0b8c1710a021d520b8c7350cc205c40cfc36915ae2ce41c3838b051e05bc583832114d105c60b8868a8337002413a85dd03361d740cf871d0eaa13540a3419f86d219844cd819f1385066e0cd80ae84eb0da439a8661138226640cfc68b03720e1a0cdc3690e6a01fc097819b04aa0a6c0cf8941130e25f4391847e833f198413d81b9051e1a2c4ca419b801216a41b487350cc2066c6418387133226543ab8b990b1a1a2a0cdcc45025e00242d4819f128224f40cd83230ee225420cfc8290a46149432b419b801216a439a86611296253c5cc868b0ea2163203fc00900fe00f447c41978a22148c3ed81ca80ff01fc0bbc009124501fe019819504a6067c0d080091116128403f826704ea026434982f70812065c0cd829305320d241998219106a20dc3f687e101a604a40d281a107d601f4045882f0e8e05da0cdc76d00660a7c1bd807d06be049c61e80a8832f00242ee807f04ce02640ca888b04a616b40cf81a7034a0684330868b0f1a193c1a58293038a0fac03e808b1296065c0cd42f7801217742d681a3033e069c0d281a103e21944345876c8337049c0948872832f073403e84a10066040c17b805f0fce318c06981270252009c0bf407f832e01fc004819f034217740e381cb03be0a920cbc07f032a002444584a104a616b4403827f10221bbc3798c770bba1c1c0e3864f039616040e6865905320fac68885670be101fe09781950012222c25080330b5a068c0cf81a7034a01fc403827f10221bcc15681f100fa222203fc07f025e0654004888b094200cc12985dd07d601f40cd80d300060c6402e87e718a2065a18cc1cd039e203a0cdc12f00662044156819780de10241e3819680ff0654004888b097a01fc20e83e7025e06940d0804d00fa1004045819a850b025443e880b01a5066e05f894682e306ec04541418a4602fc274841e815f00ec48740898a4205c43c2407f807a16c41db400981120024616800900fe022409a800f02820e8c2ba84d7001204d400a800b00fe00ec24a8095006219742e8840b00fa007c277400b83c2078c14f81ca8013135c044800b01960a7c00481e1015e0de40cd841f07be0f840e5419b8a42148c1af414187b2288c20f40af811201fc00580cb09ae002424a83eb03c20a7c20583e3020a31740cd83d90a661aaa004c07f0b42102c32e85d10c5a228400485a10cba102c2e8862d011f22a460c8bee8017078c205809f115230642e8807f0b4222845f780098012002c3ea407f811201fc0658c2d06ae303a03fc4d7011e01fc62e857b015e0b0c14283f4815f01fc01d890f0b42023c01183e70b0e0e442e883ef186501fe04783e70b0e135c205865d0ba205041ab831910b614a4436889700fe17c40e6807d015d0fd601183e70b0e30ca057c29f07e901fe1bd837900fe14b4057435788161974097876100fa0d5a0a0c08f00460f9c2c38141050a30ca0a0c135002e12bc04783e70b0e135c04481411abd13de01182310d221cc465241418046009c26687010e160e746428534811f0f9c2c384d7004e022427b84f909fa04d42578279001e005c0478115099a331c05e84970e021cc42f18229028113f626b84f709f20f9c20580270cba168427e850f153e128428d841f07be0f8428b829d17522f846868025011e0724605861e8a2f2e442d080330b0e0e442e881830d261a1404c853107de035c114837b1126205461380d302520452287c5a10b0e0e4426b85d10af6306c0c1869301ae008469b44fd89ae0e442c384f709f20f9c2e8800f002e00dc0478115017a086c114868489f300ec62e84b1017615e468a8583021a0d240e544f7850a21640b04499913e228a142c1e30816022432e85d10f66314466c85b7050a12bc6634141986e1ada047c0270112197403f849909ee107c27483d90282023a27bc07f004e022432e852318b6023e4a3808f11d9135e32e85d107d601f40e784e30be2225c44d85290fde2ebc0b04089881602241e344cb8a0e2a6a044c3bd0111131e09788f0898b102c1ab44c38b2208fc42944bb803e2062237c3ed07a511b62d58650867b118c3738aef0dba1b8c394845f16662aa40648255067a291a231c729028e) (q (ReplayFast.packedGroup 6 0x7f410081ff00ce010c2ee80650e3a1d5418685050ca200bc23e83eb0cc22c9a032c0670086177439a805306ae07f410081ff036a06c459c8a010772198403284190c8a104c19e8b0f06360a6c57786e70e36051c01780e309b2101423e405386ae07d40fe820103fe010c0e8873502322afc4cc805300cb01a4598405396721984228806500f62ca4523805302da284208cc71d09f5045e63d84610449019e033835700ce07f410082930086196c0e8873516721c743aa84d50f01019e14980430cb6045c08c817d0a4a14840f180670406081464f8a2880cf2aec5128ab7040e019c4b1417d822e05f41494119822e0a4c021800906d6021408c817d8c3a1b243c0411986d60d943c184df0a4a1464290817d03c604643d587a5033628b41998a2a8233259c51380671595045e14981f903ee0f7c1b5836906960f7c1b4836b00860a4c0fc81f703f61e0c32d811707ce18743c087270e4a1c741f783f50f4a0e3c08c8b15115a0c440b68a5487eb0dac58c8311061e29a4583816d0c422e043d58b8887df0f941f688610e6217ac3cf8597154e1b8c2bf43e783f607e400484dd0a32148423c847b07c310141e943df80860a4c0fc81f703f6196c54c899500a201545078b270a0e0f7c3c085250a42290c0338b2c87bf196c3c184e70e4e1c9438e840516720e3e39885970b5e15fa1a5c34b0a4a14640be434b8c3a1e0438e830685271d7c021865b05260d2c0fc81f503f62da44e1805515550d2e1a5875f0086196c10081fd16760d5e1b481d086970d2c021865b0ebe0d5c0f1835f94f601544b74357840e078c56c434b85261d7c0f18ac886672d8c35f432388fa00bc23c429383c61d7c02180090cb606c40d0829315b211942298c2d181e0a0c12d8ab285271d7c02180090cb607e40fb81f503f6270c5558b3b06d60a4c2288b7b0646019c535432382da014450b429380860c8c0fd81f905250c8e3af80430cb607ec0fb8b3b17061e945c68b7f07ca10240c488a1112a178c35f429380120a4a17dc3cb1859067e1fb85930c25033e2928146815702ac55c87a7157502ae3d587a915a1010e5e781d3008619ac0f38cb917e607140e3804d019e1ca40cf80ab076a11b42048521028e222c01780af09660fcc17bc03301f10b6620b8650841702141c0820881f304bc28a87f700dd02ae0cf81d3179e010c0f381c5019e1ca40e3804d00322fcc335820b01f20b6417b85210c8a11540a38b990f0e18240558733025e02fc4a742f783ce071439481c7003219442d481470a4a147406e81258362068409242d981f2074c5e7804303ce07140678729038e0134105804f17e619ac16c83ff0b2618443a98be881f3074c5e7804303ce0714067872917e619ac07c82d989aa0aae0a38134833f074c5e7804303ce071406787290cd601dc03d807d04120e040cf861301f215cc2a382fb0ca1067e0e98bcf0086079c03d866b00ee08241c0807d036206a41fc8173021636640cf86110b221ccc12882331409067e021807d07f201ec0e981e70cd601dc1048381179e07140678729038e013410581731b32182465f81470a7e14940bc41258db20a0c12d812f1469033e5e7804303ce19ac143404383c61d7c013812500ee067c17b8043036a0a4c20580ce8087049417b819f004e1d7c0f182ab0a461cf419982d90646010c1c08b3b0f4e2cda199c19f0556148c39e812500ee009c4ad43218b2217e216cc19f0556148c39e812500ee009c16c838102fd0b6615584df09aa067c3af81e305b21d4c3998add03ee2d0216ccbcf03a6049417b85910d7e1842155c12505ee067c03b80270ebe078c0e98bcf055601f417d83210c220b643a5836900861afc1914043824a0bdc0cf80270ebe078c02181f715a61e9c56c404386d2049417b819f004e1d7c02187a716750c8e59f81f715b50b660da81b10e361c0c16c4321836a06c42c886090e361c0c64d42fb805e11f217bc07d0cf50aae2d7875f033e2f3c0e98d35036206840578135095e04bc00a8bf3039207dc1558577187209ec15282b706d202fc52442ab979e184c308857f07b2141439187530d3e0aaa16ccb8b170e2b6c3d681f7167d067e0e98bcf0f06067c29087810e520724168c0150269067e0cf81fb024a01dc013807d05270f2c23d4277947e29743d68a5e837f04bc650419f8f06074c5e781be824b009c3af81e303a62f3c0928783033e06fe5f981c50e521e0428e8aa4833f078c3af81250f0607e40fb81fb07721c743c085250a3a067c1b5836902fa0bcc0e480151549067e4a2819b825e02ba092c12503f207dc0fd838f13350496569896f040e080c56c87ad1581035629285230ca502ae0d981b1035209dc3c38c4504e20944111404383a62f3c1b480d51482010c07d8cc080870da45e781d301aa2904055866b008503560da81b3036206a409780d514fe1d7c59b8783015d03560978ab9038a01ac1928b2b166e14843948147015d010e1b48a97179e010c05581e7197208240e281c702d2006450682d90216015c59a80bd164a141439187530d8502ae1b4875f166e1e0c2928781017e1ca43928bb11619010e1b48389021228345e7812d024a29040a184d5024101060198cc2803702ac00d820303fe073c0218041003607fc004836707d6073c5388401124604bc50d816917da) (ReplayFast.packedGroup 6 0xf640348521124604bc01786410c96006c03280d5028e1364275871d07fa02fc534873109250356491812f04f204d400a80f5149e10fc045894a80cb02ac02980690a42248c320864b01aa051c09a801500ca03d607e81ca80cb04bc325806501a2182c5f940d58c82192c394872501a2182c0e24069815601a40f082a880d302ac0298069005e10f43d684430f2a14b44d18b2102de294c097892280d302ac034827515b21d743c587910b522b5c56a864f0a0a053438540698156014c01383d90036190c32480d50eba03d4291802f124609e409a84af01fa242c05f8015007a136c092816d04aa01a4575416d84f61c442664125988a2e64260818b044903d606a87910f161e643ae80ab00a6190c00d80af025e290c5348a670e220e1c17582f505f228f418f8a37031e1b8413d82250032072206ac0ab00a614b401383d9083a00bc4918b53025e10fc53589c301fa02fc0b78b1b09b603ec59d8b7f061e2c240c78291050601a2055c05307b2006c3af865f03c6107c290852315b229ac0f7812f00cf064c62e40538036014c033865f0816078c3c18acd03de064409a406780a6009c03386610ba602ac2d48771151a194406a80f5024a2c5c0b886e702da2bfc18e8a5c82e32f545978b730f362dd428287530c120bd42bf8b9915c61bb41068afe82db2c5c3738aff061e2cac14b845702de01f44d841258cc21d6422187ad087a066c03987f7055a14a4426832f0f0e094c05782551b1a083c60a40f5804e019c33085d3015616a40298a8d0ca203543ac8775015e0a6409780fd17aa297408c87a11732182453040d58eea006c2168431085602bc09780f501fa035208cc25501321a44442833081eb02bc097877501ea25244c580bf09b613a407d806881eb1f1409a40ab80ce014c0138923025e096c05580f50a4a147413b8a33051e0a0c0ca888a81eb04bc0a384eb0e3a02fc53087a114b902ae09786610ba6006c2168431085616ac32880ab028e13ac05f80d59292142c52640ab825e149428e89490f8a222a042cc4504e20284113406988060ffc1cf8d8c80cf019c0298923025e01a452f406780a6248c03380698a4a02fc27584e9028e30b41e384db07fd019e0138923025e006c5328429085e293c285894a80cb31143768255146d014e029875f0cbe102c5bd40538b563102021c5ab09920eda00dc06500fa010c1f5805300ce079c2ee801b03a2071415280ab0b52193c102820701aa01a44b28317132101a603380530bba079c032807d0086006c0e881c5054a02ac2d4864f040e06a40da81b3036207c4166804f010a2fec200840300d21274282812d032e1cc44a740d580ce014c2ee81e700ca01f4021801b03a2071415280ab0b52193c1038205059a013c04283eb133626b41b58bfb069902ae02180650cc2014c0d881a10eba09f412b8989040e2c22042c05300ce06d40d981b1035202ac04284090b5607c2055c067125d0216032807d00861984029806703ce177400d81d1038a0a9404b8085119e01bc0388381062a0c944cd82071675021603381e70bba07440e282cd002a1fdc4198469026901a61c0834c80cb0194033841680cb019c0298671036a06cc0d881a914fe194a029c069015601940338043004e014c042867102e1021603d852d07d621da029c02700ce02ac03480650086021433083eb00a6081c02f8b5880a702ac0f0805300ce17740e2806500d2009c0428043038e01f400d82a507020fac00a81b103422644189897f04fa04d2042c0850ce211e2034c0ab03c2014c033804300d213fc20185db07ba071a034c0670ce20354034836b015607840328053008606c40d085dd038a071c3288015003216a40a385250a3a0494072827d054a0c641c4816c81ab02ac0f0805300ce03d2034c0ab03c2014c03380d500d203d62ec87290389035605581e100ca014c0338043040e021454685dd038e013c186840280d302ac0f0805300ce010c03485050eaa035448981f480d3046405581e100a6019c0218069041219c431a80270d4e071c00c80f5153501a6055806500a601a402141198156078403280530086005406a8119041201a61c08735039e2a8c034895c8233005405581e100a6019c31a81c681ab019c02185050eaa0b32055c04300ce014c03280d502fa04640fc81f50e6a073c0558a7883f3010c033805300ca03540be81190cc2009c0fc81cf070201f42ee86a7038e005400c8a9b061a1414328820712da258c3d2896683f329cc53b8a75040e10bc4a94119823219840fc41198ce2021423c81f502321cd40e78a7883f301f41f58ac5040e25920fac671041505f603381e681ab019c0da81b3036206a453f80d482db04b405c813f143d03561b5805300ce010c0b68a6f039e05f4338812d0bba2edc51280d5028505f62968027157105b60328067040a05b418685dd0ca105b6021820502fa080c0328067004e11e423d81f502da0f820fac4dd07c105f6330852d004e2b42032c05300ce1904290864b038a071c39480150555014e032805281571c744c2405380a60d5c0fa81fd040207fc0338043036a06a455d8ab9015619843d08abd157e1c740be81f908f214143a786be83f3106406881470db905f635e859d0e9e0f4c282847c80cb01940e8416d89ce176c0a385a90ca10196029835703ea))) (q (q (ReplayFast.packedGroup 6 0x22c4e34043805616ac01f80530036171c34584c9008500fe029801b003a0efc01585ab0bba107431f89230eba04bc12d807f147609fc5ed870314da171c01f402b8eba0074029801b00121a240f180650112180c0d385c7004e07bc56d8ad30f3a2b7200ec01d0b6a00aa040c3e9008d01fe05f80fd01f6072a015c01b00a600741f580cf0eba0344015868903c602240d381ef158610cc03f402b8b56317400e8081005600446ab402b819e16ac00e83eb010203ac54f8033025e1284015870481d7003c6ab40d180a6006c03285ab0085033e04080cf0746003c09a40cf87d20072040c01d07d60a2203fc02715a5010e1db83b31a7e352400a8031094204bc015401d80a6006c00e80650b56010c34581a7037217242e08cdd076e0ecc69f8d49074600c4250812f004e12bc12d8283050a2bcc2148af68087006c029801d00ca16ac02183b7076634fc6a4801500621284097802b0f0e01fc3ac80f504aa1a443ef402b812a1d7412d80d3101a205461188c900561b543818be88087006c029801d00ca174c2d583bd0102010c0678bdb0afe1c0c35184c90eba2db45ad863d028e2b1c292806b14ad033e02183bd01021d7400d8053003a01942e985ab04ae034462e857f025e09fc34b8afd019e28c2068c5ab0e06132412b875d16da2bec2bf827f0e4a2aa425b814680870ef4040801b00a6007403285910e06010c12b84c901a22bea021c5910e06014c2fe85770eba006c00e80650cca03ac021871b002e0a4414a822281d7174c5b68b6b0c7a03aa040c01b00a6007403286650b5601fc3ac80810aee16542c98125095e0eec61c803704c104962c08537015d020600d8053003a01942d585d3197e15fc09a868d015e026412a801b00a6007403285ab0ba601fc3ac865703c204bc32c8015073e086441a8c2310e22124193879900fa113203fc0af025e006c029801d00ca174c2d5807f0cae07840348081197e15fc12a811915fa0e7c37780150775020600d8053003a01942d585d300fe01a4057812f14b6199430085fd0b2a2dbc39980810a3e0eec647803d006e1c440de4081825e296c5db80be80ff02bc2e985ab0c7a1dd403f85770c0217f42c880810de62fcc1dd4081825e020412a882914b203ae39983b4810304bc51880fd038901fe3ba80af0ba616ac65f82550afe02bc09786ed0dd628c41dd80fd174d0196004808105810076029801b003a0024344875f03c6069c2c585a703de2b24290878301d615fc34e8780803b019402985ab0c7600743ae870316da171c38d8c5d0522096c57e401d80a618fc31b863b0b5600bc204801b015e007403f868b037217042e380f9973209ec257866c803b02bc00e859301ea028e019807d01f10076019812f197e060c04c807d01f201bc02383a30fee237c00e87d680cb014c00d80650b5618ec31b80a30eba01a2051c5ab00a6006c03480a30d162fa412b8afd01a309fc49140a38b822f6c1ed825715f901a634a87870afe1704345406580a6006c00486890ebe078c2c881a70b4e07bc56485210f0603ac146405380d2009c032805301462a3c0688b59024a248c057875f01122da2092c05300d20344013806501462d0c21f89a9151e2d64296812f14aa05040b7884f164e278c25f8799111617b45b4803d0dce0a4414140d187d2009c032843b00d2028c21989a100a6006c1f58046814701a401380650a5a014c051802f16b2102c02f842f12462b144d4812f14aa05bc0a5884e814700bc0138065084a10ec03489b30036142a034c02700ca014c21c87a1087a10b40348b47005e2d72034c053004e019421c87ad087a10b4034866100a6009c03284390f2a1e9c3d6843d085a049439f865f0146174c221852d05f20dfc309858b06a205bc068871b029a2d24525845f0dce06fa0a6c053004e019421c87a7087a10b4221866106a203442b9865f0ba600bc328814b8f8a010a092c01b00d20e1c14b80d1968a00bc5ad4069963e00bc59140658036014c032807d00d2022c022804901562d5c5b88435169502ae205840c80d326e44d88427134d0196032865f00a6006c03e8069134e022c0d281b7124609e412d828315ed011e2c9804680d301f403286610036014c21a83e90b26011c017899e80cb014c00d8b6107d60fa403e85931372011e045804700920e8a029c06900ca014c01383d9024a148400d80ab00fa26e40458279028e034426c8402824b01a403280ab00a6009c20483e517061d742d4862f00fa112c4358c5103da02ba034c0650156014c03481250c961d74013802f16a21104013864b0eba26f43e2888b06c212fc2498703170d049603480ab0cc2174c029828701a314840a384d90e4a06742c980d081ab0bac0a54069815616a433085d300ca014c01384090036107401780af025e00cc3c3806901aa110403787f7106603d412a880901f2125207ac5a90ba62e642ca8279095e130206ac12f16a229345a680fd017e2d3c58980fb0c120e7c5cc4069881200bc20e864b0cc202bc0198787025e174c09a801500d2110403787f5107a0492034c12f01ea2932032c0ab00a6102449780690c961484320802f124604bc03286610f42110c21e806f0fea20f406a81470f0e04d4092c00f002a072c5f9885f0532073424f84aa81ab04bc275871d017e2942032c0ab00a6) (ReplayFast.packedGroup 6 0x16ac13dc417025e33ca0dfc0eb01aa007414181bf0b56105c019827b06560edc25080151a66124a13dc0d50132007401983bd07a60e4413d428381aa0264075827d830600740ce427b830600842798bc6833b105c1328d3f00660e44010858707da0ef43f18863073103ae07580e081fb00cc684849c81d703542e8865b01d61fdc451801d006604bc0f1807519b20672075c0d50132060c0198d090925035600e80d503d6248c05780fd0e02009c1e580ea8403105c6a441eb8536007410040d581aa07ac0df849684eb161c69541eb81c2081c611884901aa03841b4827503c21e1c3ae81ea84ef01ec084885084eb00740708bcf0cd208e62d582d881ab007406a8835111e08e4100c0e1040108e649181e3019d08761de820d978e0f4a105c5870221081e2e9820681ab02bc06a8d8881c32f3c07040cf819e02ba0dfc1f906d2073c6d58c9d037d082612b80ae840f071c0f341fd845e125a0f3c0e11245071e00e80e10cd207e404c8255042a0864114829b073e00ac0198bcd003200440f08321033e202428a87f71962189a070c1f903ce02bc04c825501c220d40c8c21905a20e7a070c0e10aaa079c057801d089e0ab45498be303c604bc080807481c3079c057825503fa071c07081911af621620fec1e7038e07f4102c255015d07f614d86c1184621244f841e7838e095c2d08703043a215c45f88b30321071e0f381c7053607f442587f304ae27c2101c01f012e0ea20ffc097097507f60fc81e7038e20cc6d5849683cf16843f941c78e9616443af80e110b21ecc5e681c703c60c840c481e7020106465e681910b221d2c0ff832103ce34fa0c8c01d01c221640ca80210722060c0c88099088906460708859110e171410e80ae81c300740c880e1032b0f4c65440e1840a06442c981fd0e9a1cbc0ca8bcd176e00740fc875f012e08c40cf81e30406335c32c801b01c2228c31581890aae2a541cf802b002a05d41e240e18462025c0fc88331012085c129825704aa0e7c256801500320382101c659081211640c48c7d114600444198d8e832308141c8802103c6080c2048191001a01fc381885683230814103875f179a078c101874d0e7e2edc0c8885f0056071400882f305e214ac09781188323007400d81ef02ea064420a841109022a7a101c5890042080c1cd418d80520632103c2050b12078c01082070ae60e6c1c8858900421d7c00e83bd040610241ce83e5081e19640c488a9114230640a484211749081e1028589179a008400e85e50c220f942298203073108162c8874b0bca07f41f2802103fe080c1cb41ff8e9616442f2801d08a607fa101c3bd058108062e9866903ff2f3419041fd803a0fdc2f241f983f21a4c34887f283f315840fe81f90d221a4c2b68183093a007c04b81f483fb1a440fc85970d261a3451c41f98d2602bc010856d0ab213c469541f583c601fc6bf8d3883e300741e940bf89d602fa0f5c2570651079e00e801b0b9211943418d82838f196432d8bcf179a18420e0c1cf0e6a2a740e08b0e82e3009c0b841bf82160b6a0cac01d07ee06520d9cb410e462c420d3c01b1a49066e0f088ca832b17540ca400d8306108404b87f5001a01d441b85ba817f02fc05741938e02321c1ce40bf89be02fc0cd81bf034e064a0cbc01d0341064e097801d032615942b1812f00fe1a7427384e509b2137c0f181b3081201d43fb87f5055a14542a1884d054e31ec0cb41bf833615942b1812f00fe00740d383d30342078c0ce80750fea1ff42a188ab188e32a20cdc12f00fe1a7400e85af033606840f181b3081201d43fe88ab1a72177c55641b3803a0bea0d3c01d034d066e00e819b034f1d7c0d0c41705f5066e09784df017e00740cd819389ce13643b8841703260fb42028a5a833700740cd819d88120bea0cdc1e3072204bc03f869d09ce139426c84df00ea1fdc3fa87fd055a1454455884d0c6615ac684854301260a9c0cbc3691b59065639f85e4832716a433487710e7505f6138806882e312e4266414d83c634e20a5c5851926178a0a0c3e519e904963ae8b4108c62cf207fc6af191a0b7207ec69304ae1d740f185a10932033a07dc69b0472097c6d040f9877a0e6a07ac027099903ae25884cc81ab025c24b40d189422a7a067c5a11a71028e2508aa880ff00cc0574069988a3682032c0191b59014e0508da117f215f42bb80d480870024267402b85320a6c423401d80a6006c00e83bf005616bc057804308120f64032868b0d12181c2fd8cbf083a18fc2bf80a30d3a1a7c1fd81c5038e03fc276406580a6010c00e83d900ca00ac05785af00360efc0d381b90b8e01a431b80f880d3014c021801d07b2019401580af025e006c3af81e3028207bc51740658caa18ea021c02b00a6010c2e48c2c808700ac05785af00a6006c00e83bf00ca17745cc82550e0e1a343458043076e0ecc00a84a10fbd010e1de802b0b5e006c02980650bba02bc00e83bf173202640c18069007f16cc1e3402b80a6006c00e83bf005616ac383803f0c7a18ec39281470a3a18541dd85c9002a1a2c60e403f805617742d5875d00a6006c00e83bf007e248c097825b004e010c3818bdb04fe2c1451d8b010a5a10bc3d5898902de2bc2021c75d005600fc491802704b616ac2ee865703d6006c0218b0b170e2df4141842f036e)) (q (ReplayFast.packedGroup 6 0x241c477838707160a3c0b5890111ce030c4794111805a015c0328be9005a00741e582c081d7124c032c035025e00cc067810b06d20254016801f00ae1ccc11980e30b2602d43ff8803110e1aec41f80e105ca0b7c6228cbf039a0a643af81e3179e01940e440e38722162405a87ff0fca1f3c45d856f0d69033e0168057003a006c0678bcf17a20ed400a818f03de038c2d583cb076d038e02b802d179e007406783b5031e006c0f7841681c31a3c00e83cb01c1033e01a8095005a015c1528bd1002a0064019812f018a089c2bd8c450eba1c0c12d8a9f0942044201ac02d00ae007400d80a1006a02bc3ae8703019e248c3c180e30cea04945e782a517a22f345db80eb044e2fe402781a30aee1a8c352871b16162c74187831d167e29b417a838d0272360c1fc84ec824b015c09240e39246033c016805701c6049613680eb80ae006c5e781ef0769038e07180cf00ae02840168bcf054a2f3411385770c21038e0578923019e00d4381875d00ae0284016801f003a1cbc0718bcd179e067a071c5a10d1e162435688b1116e221c22786d3179e0a945e6839d04a60f9411385770c25033e01a80af0e060da439982330216033c07580e315bd03ae3ae80570142006c1c3825f052e2fe457480df1501038e1b4875d01c62b82067c10b006a1ccc1b480af0e061d740d380cf167a2cfc071c71d0109033e14a8251035e1c6a042c3690eba1d4c26a8509028e284a035c73306d21c0c3ae81250e461d4c26a85091502284a01ac02d0fe6015c01680350f062fa201ac05701421a6c03582250486089c3ae801b01f603141c3810b06d200b400e8a13099e046c01a86750b7e2cec59f87a7004e2cda01ac057179e007400d8b93006a020c1e6804b0022186c0e5406b8eba006c02b80fb014203141c3810b06d20adc035872d142501ae02b82b9056e006c07d80a1018a0e1c08583690d3600b400e8783028e135420c8525024627ac50584cf0c8e01ac4fb40698abe159c369402d80ae01a434d80cf113a211401680a1018a073c042402d819e225c294889318c600b4034801f003a0254075814d0bba038a0a6c12f0066096c06984a10655038e02b85a90416038a075c0cf112e14a400e821c819f00b402b80690bba033c2d580e2819f015c034869b019e028406281cf010a20fc2948274819f0fb42c3801f012a033c08581cf0e6a17d42b5803300c234243f540cf87da161c01685dd00ae01a434d801f047e0a940628221025e0064129817103960784067856b0be217d43c487a3047a0cba067c033012a0e4400f87cf10b209d2042c0a102162292016c01d005a0ef404288970a520832042c02d003a11bc0c5402d81d6033c02b80690d36006c042818b07ca0fb42cb83a3002600b4062822503be0da439a86c3034e2a72042c0cf003e015c44988970f6605342b185650b42021404a80330fad062e075865b0ba2138c2f840ff87da124a075c0cf00ae01a434d801b039e08fc0628221003220040c781ee819f015c14c82a506d2042c0e7873505c220ec42087b318ee1be42aa814c80d3015c2c280eb053201a41528233039e0b7462186f880d303ac14c80cf0d1e1a3402b85a901fe09c403482a50e62006c1b481cf0eae069c0e08a9d0316077a07fc0ff01d7015c067868f010a02542b7856d0d1a15843988585003e007400d81f500fe04bc23987d70f9e1fd444b885901aa07c451c858f00fe1774042802701d6073c0b88319002a006400881e1177633f417740eb8ace17bc5e1865907ca11d423e840900ee01ba067c7310b0a015c00e801b019e0ef407581c703ce0f4a0f5c5d119f5079e643820e838f1cc42c2801f0e0608741e983cd07aa311429483ed112e052c652822904660894110801904c205c42fa85cf03aa07220b8c1cd0bba0722075c0cf0e62015c00e8299054a0da408581cf05c220fc294821c819f03ac06780ff8532015c15281cf0a7903ae07587010e0605c2075c0cf0532015c15287310b0a08cc07f40cf80ae033c45b80eb01420ec41148225037f15ec62e40eb819e22dc398858518e2033c46280e1095e03d2070c01d0eba1c0c12d86d50da612842d0832a819f113c06780d501c20254075825b0e061d7400e8033025e16ac20b8c210223204c36a40eb819e065a070c923019f223c2c2801f00ae0074067814c81ab161400f8110819f113c2b185650b42021454980950729015e06a80eb037e007c04b823101c217440e385e319f6015c66981e7114603840df80eb01aa07e4176880904aa0c6c06741e781aa038407581c70bc6174467d8057037e08c404b801f1b3d071e06a80e1037e08c40fc8897116a0ec2070c0e101d506fe07580e1092a03ac06a87310ba2196c1f684a30bc60ef44498d3f0f661024075865b0ebe04660f1818881d7046406a80eb030600741f684f7124602640ce4193804e064c26641198232007413280eb01aa07e411883b111621bfc10488088233035407587310b0a07e412a8ccf01d6026413e40ff839e03fa075c01d0cd2174c075829b179a067c1c8802103ce060c04c81c700663472075c01d0cd2174c06a81f9040e325461188c9109203ac12b892b1246167c13d40eb803a19a406a85a9082e02bc39d8a8d025e1d6408c40d583f2035404c825501d606fc0f582191846212400e86690ba6) (ReplayFast.packedGroup 6 0x1cc00086590962049c42885830216038208bc01b111e113c3a0859117ba0f2c307810107ca0fdc6098d28820f2f3c00d8713004e1fb43a085911806199c43d83a7039a2f343e683e50eb21d9c3b5876305360d940838487022e09dc030805d020601dc03e817907f20fc44104117803e0446010849c820f095c04c812f056103ee04b8bcd045a369c0858cd281ef231c3f0880681d7006c14d840b19dd038600d81d90cb2046206fc7430aa21ed41c1865908ee1f1a06ec8b1110e340436840d98d1e312a05cc59119cd00b62d0862d0c6619643ad802c803b00743fc40b78c22184c39783e51949028620488d480f3018402c83e500ee11f200ec01d1245019e03e83e91945014e00d85270aa20d9c096807b13ba0d3c0b2402d8aa20c8a00ec0af003a094c3b081e300a600b41b3812d065e213415686a90812102c032c3cb181d00b6016805302161d8400d806500ce01e40508181127601f42a840a180f2019c032801d04da1d8400d8053005a028409184e9026605fc2a8815700fa26d2050c1e30036152428485070f920284560896f15ba2b2403e82cf06be19fc5ee8185156102860fd81ee80f3019c032802d00a6042c03c80a10246135426c878481431384275878480f3006c0c08551081601f4044893080cf0194016805302160074136876103c6006c1c281ef004e02e43de8067124e27e44fd89cb00f201f41e0828b016d019e0508066817300b4029810b014227fc033c16b088d0196050806502de111a032c01d04da2f9401680530216078c05084470ec204e40b489ff13ee1e141bb871d13ea0b144fe401d8ec2014c01680a100ca0074033810b003607bc3678be5035206c40fb81fb017203644f9893b1426073c165807d179e19dc1288a0681b303642a485090f9103660918d99056e234205cc10b06ce01ec08d892c803b028400e87850a4a147401d80e480cb014c01680a100ca036409c80b90216037205cc37701710376032802d00a60364099876103c627fc2818053024600b206cc76103c6041c06c84e109d603cc3c289fe81b3041c0a184d50a4a047c4ff40b9844e1a8c3c2406580762332029cd7d00a605dc032405380ca02e442c87b300a6248c04f83cb010902e605c805281ab1a3c1d8886711e902e605c8922819f01ec09540b980ca364c01680d500ca17440f18761054a364c347805707a6021431988a3111a0f4c3b08057004e028462e84b10af6089c1298d950da502162048c0e80d703dc60581c480cb248c62e85730af215ec161801b054a2f340ec81c50cf205d202bc59f18b9014e0df82c280a31a6c11f87130d8900d633e8c58805b00b4152802d006a12840298116806b0194129802d08c205f402b85a119da1d840288409006a01ac451888d0db61a345e0406b8036027c677857717810196016846101420e92029c57b155100b63fc805300a200d40ca841703c6006c0298497006a2f740288409005e00b466687610b4212c43478021004e13343808caf07ca11f403b80650fce22c435982d50d5901964438c510da601c412980310175015e01a841700a1014e0288409006a02bc20b85d1092a161c1f6859b0bce09a404f87b30681014669f83cb006b01f401a8d3f0812028401d84b10262248c06e826903c60584093885918a201ca01ac49500fa12f41de80a100760d1c09880dd081609a409381e3005a17a4039402d8b12125a00ec6a311a5006e01a84b1005a019400e836906d600d400d805700a22f4a00ec057006a0194016801b00d600745e980b900a3003c012802901762e4c2d38aa8803b007402b803500ca05f43ae802d18f6006c028821f17f21c0c12f80cf167e1c6c01381bb166e27840ae8087133501460358057054900760358057006a01940be875d005a31ec00e801b010a03641c681b70372068c0d580fb04be0a5c3b2870317f215f42bb82eb05ce0ba45c78aaf14321cc4028861700a611ac4e340d980d6015c01a8065005a2f4c00780b9054a015c01681170af62a7a05cc03500d602e402b8065005a31ec06c83a4817300b4032803517a6003c02b8c7b07250216032803500ae00b463d801b017214742928085071a2f4c00780dc810b097c06f406b80ae00d4032817d0eba00b463d801b00d60e1c07d825f052e1ccc38182230d4633945c780df017101ae01a802d019e015c032817d0eba12440708103092e033c02b803500ca05f43ae802d18f61ccc0358b41044a1a8c04240e195c2284c16382d7092e06cc19640cf80ae00d4032817d017214743c183468173015c01a806502fa00b463d814715020cda032c035005a015c00d824508c2090411b81a706d202e4070875d0e062f3c0328783167e1c6c2c585bf0afe1a8c06740b9839e077c05c40e1806a02ba067c73319ca2d0205fc59503ae063201ac057005a31ec00d8035017e3114617812f019e1d7c0f180e10532045c1138369070e09bc0f78a251b222b02070c0cf03c61d7c0978033006a015c622802d18f600745e083691a4236b4204884b09a634fa067c197006b0194016801d006a030e204816680cb00b400e8172806b04bc019825b005a015c0f180750fee0ab4446884d01c22f64545402d803a007c0168035012a044420484170ebe078c019812f00ca03ac03a83910fee1fcc3eb8783019e042c1b480350036)))) (q (q (q (ReplayFast.packedGroup 6 0x6c02180b9095e2a9400a803d02a20a6409980230b12005c2d780af17ba08cc0b38bf303de2f940fb81a9036209446068ce10aa21f24191872f0c122a545cc416780562f3c00d8043017212bc5528015026608cc01180af012a078c097807f17ba0734090810b016a038c029820d100a1cbc3e1870102f105460e486cf039504ce2d78151095e04ca0a8c01b179e33bc0878b988267006c386818c824322dc22788b118a22f3c03a8bd70201043e24b81950b120e443488183079634fc20b808304ae06bc3b085a1106a32542b888c900d20814043c70101e9020e00d80af0e1a04d4257803d02da062a01cc0390e72020c0b38bcf0822105401d84b11a2a1174244408380420e440228bdd092e00cc0418467010e08bc1058150810f0f545dc4083808a00e439c874517ba2f3c69f840908aa020c0438c7b055e2ee42c580f3082a104427685a71a0903ce026810f1a15021e0198021092e0e44117820b022d020e019808703ce06d43fb85151771011601c87450e5e2f7424b8bcf035a06dc0228083009200946548d3f00421624204845501e604640f38033039a1fdc30988b50a2a15dc63d82af189e089411381c50d1e08a41aa833b18aa1aba079c01d0136092405e812101e60e4a01ccbdd079632a469f840908aa0dc40e681d3004200e43e187cd04560cfc1be8345008a04640b5403997ba11541b88021039a102424b85890e0200e4041811913ba00743f58691045e143201ccbdd08aa0dc401081d3179e183c2c581870722125c5dc822f02661c640de80871a8617fc01c81f284571f34043837c84470aec2288c6117cd0876630823884330fdc397873317ba32220b7c18302dd064e2c48192801b003403240e38046038a0b6c02702d908461f58910841f08bc115420d9b0a00aa047c009011d05c61188170823300cc08c420b8d26344a104c3910a61041e0838496840f008c6d840678042019a094c12914f9081667184ae83f708cc6da41f980122f120fac5a1118102e62d580b883e7026c6a040518e8601420f8c2fd00c9058e00d816283b7096c0ed41e78066123a0efc85700c9071e5fa80648267010c09940a188160282055c4090155070e2e983348383102c0f941bf80860c2a0dccbcf076906ce11688e0835f229c03241ab8d8201920d3cc450df9069602186a08347010c37b41978ef6010a0c7c0430de906360218c8e8317010c3364177989e125c0bac3cb022d054603f8c4f17c62154431412b8e66038a08dc24b0356093a07bc74b07da161c65e404382361a542d7815100361ddc02184af02361c2c01380f6823702bc0a8801b0ef21ddc3ac817502ee060c3488099004e04d4257807f001e046c095818b07962a242c4817d1162365a0c5c01f0036023c399810b01c60f1c2c980cb02860f641d1411b815e05dc04c818302a2006c08b811b007e0f2a047c40b179e2f34687808f02c906163e787e50ab622ec29a417d872200843e7417782a2006c0bb4179815e025462285af179e144c2bf814f0ade2ffa0bac151003605d40bbcc4504d60abc1138017026905d60a8807f00361ddc32d80090eb205d40508177031222a44508c19112a01c42f1805503d505de0a8801b0eee00240ba83d3015e045c0a8801b0eee00240ba80a1015e02640c1807f0b0a1d6400f8135002a05dc44981eb0df207340e141778f661f3c2b1887882eb054400d814b0eed05c634880970d62367405a414b80420fb40a5416f8d22175a0b5c09b01b505a622984650195059632f840b03110576204840b05f5055e5ee874507f2183a060c3bd01820f4a0a8c7670ed21c34057812f00fe12bc01384cd077a0f2c1e38009081600ac0a3c5890905050e004841f058104e65ee81508267009c38687c2825b009c1bc811502f504ae118826b0c31049604980991abd047e013872f0e621da467b411b877a02bc08b8c4e8233123c60489dc822f125469f8409004e01fc1c885890042145469b87f71176218c2478117045e04643b4870d06fa1f2c0b082ff17b9046611786910b71045e1bc8115069a05ec03b8c0080cb019405785af0056006c01384af026a1bc4211803d00120f2c0b641078926008c05a40f1803e1f5a075c71301e90196032802b092e025c12b801b0b56009c3898c5d0926161c01180eb102220d43188cdb173e369c05687b500ce2ff2075c023072224bc04b81830729019607586930306168401580090ba20194204809f0926228c1c8858701e103ae2d087610056002400d80eb0942009c38980f787961332075c2570d2603dc36d40b9882e1932044c587093900ae00d85910e82041c41a88c5022e046405c802b01121d842d08d890d26095c04c86db042608a4362857b0145022604480b90232041c41a801b0e82164434a8b950d8a08a444880ae811300ac05c8119020e20d400d87410b22025c6c486950d8a08a41028210805702e408b859100360a6c0758bcf19de0764015867900fa05d40f78bd5034a063c3b082570116260404489888173007400d81190172091434d82290986041c40284930046042c5fb411980361c4a08bc92300361d042c88c0317d2045c0838835013209546c482110d2a1c2411486c4822f0a6c5e64107820e045c5f44107820e045e3f9876103c62f3c3f682ad111e164408b840b00fa2fbc0c484c7180e) (ReplayFast.packedGroup 6 0xe4400981830066150c3fa8cfd06f202446a1822904621d2c1814091807a018c168852e80c700f45e780910146042c009822d008a025c0318805040e041a031c03d0796032c20a81010146042c02280230026025c01c8183179e223c3f6814f00fe05243ad8573018a19640b480a50312018c05b8059056a07340cb8617094a24ea062c3cb012e060c0a781490ae600cc25887ed004e042c011827700f21f4c0e6825301ea18446b486be816f07840318c8b0389029661484710195028e051809b008a125c2c480130d2200e4057870300ae2bb44588887014a1d6c44c86d2814b00f45e78090814701140108013092e08bc1c8803d1a8605da01cc013007a028c01c822903fa01ee5e6829f11d100e6022802117ba0e44009803d179e00e45e6829f0a5e0dec5e581c5002a006420782230f92010c1aa83591a86036a01cc027014a0114051802117ba004c01e803906460f94062807f016e0df403d805b0fd6145405740c5808a2f74051803d00720c8c1f280a5092e162401083910026350c6938406816f011405184970b12004c348802117ba0e4402187c90f961cbc38086af117634dc05740a5808a028c01e8103021215441be80390301028e00980a5045a042c05140a597ba004c01e8bcf179a0a7c677837b17960b8c33b83710606165415d824d052a1f32051c013012e01140108bdd0722060c5e780a3014a02dc1e1860f0b12081c2b987ff100a05f42278bb3029102de022802117ba0e44009803d179e088c3e687c3068a010c1a1833f0672350c0e5801513b10296051809700422f7438080a50cee0f0c0e683e502b20182052c0970d22162410387e511761aca051c0970e5e1d0434885891172081a022c013179e164c0228bdd19de067c0ca81cd0216007c1168097016a20143f689dd0aa20f4c03c4045807a2f3c02280918cd20872022c045032a024400f810b039a004c04b822d07ee0f4c05a88050fda016403b80a3004e11f2051c045032a004c116801f0216025c05a8803107e073401e8bcf02aa1814249811b043205c445e8ae68123164c1fb803d179e067c30b866907a6032c63e8411082a004428081c9056a0acc0b18362808b00f429780110171004e01e80130a5e004400c81b9055e009c05c804517ba0dec5e58cef0f9215dc1aa8226808b00f45e78013179a0b8c687852f0032357c062868f0b421c0c3ad804500221b1c157801d0b120084048837905de028c36980d9117e08a44418c3f0605028e009803d0a5e006406280211abe1a3c0dc81e9179a0abc03a801d179e094c0ed86df17f215dc05b8235047619d40de40918066041443f88eb19f9011600e803315222e4467e8cf10da5004e01e82af002631ec0ca8c4f013a1624347804517f2094c04887330e06312444381730b423532048c027002631ec01e82af008a089435186a50aee2fe40ca8021003a2f3c5ee81570072024413b87e718a205cc0f383cb0201024601380f306fa05fc09d835309da013c0e54045807a0abc0228075979e074c0f281c4808b08a401e8013013a313c34781950b1200740138075004a0f3469f8409006e0bbc02581e7008a1fdc3998703156901d6114803d00260654010809d0b12313c63d8bcf055e007401683d50b1619d469f8409012231842d380750d8e15fc2088415039a1a8c08c80f3091102461ea8589039600540b985a700eb173438b80d1194d00b61208c7b055e317c15e81e9044e072c2bd819880270074085801f012a00b405a802d007a0abc5e78229046606cc2c8869b002e004c00c80a50442072c0e48bdb06760d4c0f281d7003a007c085887f004e0bbc0bd82bd024616f428385090c1d00b600e8095007a007c0858bcf00660abc3ff88050f66318c22787ed00ea08a411981b3034e1a6c0098019044232ac0e581c904a607840e68cdb00b2018403b83e5005a05f405c402d8aba15ac01680a101f2040203ac7e5117620143f6844f0ffe1ecc00e8095007a007c0858bcf0066009c1e580750aba15ac2b2810f01220e741f280fb0b222fa408080a30cb210dc5ee40758fca22ec40287ff072a05f42ad856d00e9043e2b7855d0fe609ac2d78c450d661c040d140a38146184a07dc01f0216038c095872f17ba0dc4051c1cd00f102462b7855d00eb124c10c86b480a702540858206807b0f2c01580530b120e4401e868f00362f7403a81d9179a2f2c2b9857700420dc41f28091178234fc12b84170ec216841ce885910c6221c69b80a30db502465e6801b17ba2f2c1b883e500a600840ec85770056162401e868f073a218c22787f1116e033c2a883830f9a1c0429a86b317a20a941148019044901d6015803d0d1e01d400e8201021e36ac0ef8c950e02232410280f480eb014c015803d0d1e04bc019825b01f634fc204841703c61d8403a87f7055a22d44268331065e0b1415f809081f700f412d803300a6006c5ee802b004608cc04a8ce10aa203ec11980230b12042c07182070e5e20140a0837081f7014c011801b17ba00ac0e6810b040e358c03c4053807a006c5ee8bcf07ee164c0ca819f07a604e40e6801f021603ec029801d074201e201ec4af154a003c01e80b987a631f201ecbcf0036010c05c84af154a005401e81510266078c057812f00fe2f74015858902ce0764152818d024222020b3c02b179e)) (q (ReplayFast.packedGroup 6 0x2ec3e9808d135e25cc08d852f021a13d202fc029005a004c006803d009202dc347803f0dae1c0402f8809042a001c04d89230962111c20580f5092a049c1de814680bf20d42278031096203d2024c68f04ae00fc36d8761124500fe46288bf089e308c4048160807b00b4014800d002600f405b8049007d014e5e7859f0b42199c068404980260034014802d007a02dc5cf8835089e00c4156803304b212840e08bef03c20124025403f973e20dc1eb87e1106a113c0138033013202a409481031b16058201ec0290132060c006868f002600f4250805303820ef401f4053825e004c0068029006601f412c82f700de125426887f6809307740b04031877a2efc1e3402d802601f40068703003600a4016804b045e00c45cf86ff11622bb42ad8589092a007c6a14031803600b40258029001a004c49187330e06006c20585a10eb6197c01887af06da04dc0248093088d0126205804880972f3c5e688248093197c3ad85a10e06006c347822f0e6600c43d7836d009212c46a840498da631cc10a403191ae23643d988b502b618a2016c00d0e06006c014868f00260784630840b0b421d6c0b288a3115222344018c190da61b445f7807304a609642508031024e2fac0728019013607fc2974029801a004c00e805f00fa00cc040802903c23184205875b00e21fec0b2402980a6017c048802d179e0abc03a8029011e003404087030096004c03e868f0372071439980490a9e02fc0628caf008d0316013860d170a2e2421e8b54817f271430689aa809301244e2860d13560fa41e44091811e003404087030096017c157807500262f3c03e81bb011626fc32f8c6118ae168c0178650811f0034040870300be004c029868f011e318465681b9002202442e580be8123003401681b70e35023e040800d0096017c1578075003a2f3c019805300261d6c04780910052031c01640918026197c03e8bcf0376162c2e585bf011634fc2bf80c5138502060258091010103463b6845a8123162c38b85a7079e1732040c0530096024402f82af00ea2f3c014802d0102031e3808053001a1a3c00983d1017f12542a78cae8103004c05f86e88097012c02f82af00ea004c5e7807d00a6003438180810376162c2de85c90cca171c0458d3f0eb6271c2bf80c58a421a8c0cb4081801a1c0c02f82af00ea004c5e7807d00a61a240168c61036e06e40e2871b0e66181c3028b6b01022712025c05f055e01d45e78053001a1a3c00986730cce00a4016803707a202fc5f08d3f092a153c0258701021a0234657812c817f00dc1e88be11a7e03d4027851b028500b6157807518f62f3c0168bf9017e0af2014c2af18f600940148bb480bf0074029801300fa017c20580b5098d017e00e812f0066004c03e801b00a6199c02f80b58fee14a40b04091978215dc0ec405f80da017c037403d80fa00cc01e4053803e00740098bcf00a60abc03e80670b26024408583a1105e01641f281cd039200441e383a28123014c15780670b260074019801300fa009c00f8bcd0a5e06e4171801103c2102c03887f50fd20f1c0658d57021a35c402d83791ad9019e00f800d0d1e004c2c483e900ce0e7408181050216113c1bc8bcd116e0c1c0fd88c280a7007c00e8013012216241f4839d10b2218c62887e500a606e40f080a380fa0102048c01d0066164c00d801d012a00343478013078e01f4097803d0942070403787f50fd201a432c86670ec21312034c01f179e07640858850807b04bc12d801b01a6204440a82ad119201bc03681f50cce017a01cc0870da5003603180390122007c0068231012e01fc01e8135002a14bc08580a30169003603f8069001a0e441e380828147025c0c181850ffd0246009809100360312031c4af0b5e31140d2818f00361c3201cc0130146031403180af00720f1c08b40c58812102c69640b7845208bc03d40a380c61a4403f8013003601a4057809904aa02445f787f710660642048c40908163042034c01b03c2078c0e14063989e006c62285af095e1c340c74045889e058201ec0af0e022f3c01e85a9008a018c6308d2d08ba102401c85930afe1a7434f84af083a00bc552800f07e5018e009807d0b52010c00d86671a96070c20481ed05ee1fdc2c98833038e076201ec701007a011662285af095e063a01ec01308161c0401c803d179a08bc2c9807d0816010c0138135078e09e40078d57010612541d18c0b07c6046c303860d12f625d41ba813c807b004c20580390e022f3c09a83c7095e00545f98083018e062a01cc01300fa02640c1807f07220fa428a80210fd631a402e81e1174604d2009c03d00c614bc00a8135008a2f3c01e8063179a0b8c0518589004200e41c880130b421d6c3818091006634dc0b78259119201a2048c03d002600e45e78063053e2f340e2852f002a0b8c05180910b421d6c34880b7118a223c227803d002601141c88039179e018c14f8bcd038a0084297801505c6028c04885a10eb6031438186910b12343c356839d17661cbc1f28101075e103a05bc703016d03163818691116222ec4438d37016f1b442508d14812301145e7803d00c62f3417180a30b1214bc00c80150072004c04880af0d2616843ad82310e06036429a825301b9028e2c8874b064205a430b4091979e00f40318bcd05c6343c0228021053e) (ReplayFast.packedGroup 6 0x102400983ed02960f8c02084ff080901061bd8027121a0334481403f800e002c019803b8016042c00f8233004e0254000803d0ba21cdc0e780e30076201468c403b8fda31dc6838078805b002c0c186931a6e035a00cc1830031001e00080ff0796001c2d58417076e0054697800b003e042c0e780610fce1fc444e8c6100061cd4636400780160f2c00080ff0066032c20483e3005a0a7c1bc803b114622a445087ef112a124c005801f0a2a03dc11f80071ae60c0a01dc5d10b4223d438980de805b002c2e880ff003e025408581cf00c21f9c3f887b310ca227447a85f50be21c4c39787ba8057042c5ef40199ace0064656400b8016248a014c02107da21745e34025839a0b8a00ec025017900360108c98801700141e5800b003a02bc34985a1092e12542c480288017001400e84b1000200fc0758231003a060c05786930b420034065840900021744258803f01d6004c2c28c5d0ae600ec6bc8579082a104404b802b001600b4458801d010e14d2015c4850055004e2c28391002500fe25880af0b4200340658409003a08246b7800d0196102447a88a90fde228c419801d0d26025c06a821501fe094c06787d28077007400f800d039e00ec075803d173622c445b86ff0fda20244ee8d508077007411685a1001a032c204820901aa124a016c5a1003a1a4c00687b30dfe314431982150eb2094c27a81270cc604da015c011009a35aa006c01d00ca000401580af04ae202441a888f12460024060800c80570074032803d007e015c24a80298722000400e818312461744009c02102890036042809e800b0024000400398a200340018005003e008424e85850bea17dc2e785d1005234fc20486590066004c0ce40298cb231441e9802f0b5601f433080d1151a0102006c033001a025401485f50b0a0222014c033001a02542ab85cf0ba217dc0148d3f077a0f1c5e388630fe2017403e81728053196462880330812105c009c07d0cc216ac037812f01a1003643285f50ad215ac3e740078206042c14e8304800300ac0068001002634fc0038c61179e117402385ab083610742bf849b01d1004e015800718c2012c009800d0002129c04e8bcf005e305c014818312460f1c497809902f900a603e87e712460f1c1c8802100ba016c1698d42800f001c000c00d0fe600ac0008c61009600345e78029038a00ec3f5880304062fa2014c02b00023184025810b003e0a641578097045a1a4c6654001802601f400f800d000222a43f7803b005a00a402d83e9092500b600088a90fde004c3ee802c805700340154047801a164201fc69100c900f62c2800c8077007c009807d039a09ca016c00d092500a6006802b0206042c14f83790e960c1a003c001007a00343f9802b013a1a4c00984a711521fbc451883300fa017402d81cd0206001c08482d305922e7c109803b04a607ca003c00d00560a7c3a58247061100060068497001a00ac5e7800103c211742f08013081601f400f810b000e1fac016882f00b21d241f481cd024631ac0e2854f055e00bc3618b9d1405001e00085e10216007c0098803000e0fa41b78d190039001e5e7800d0fe600040f085e1000e200c4198013081601f441787e718a201bc014801d09621a4c04b81ff045a2fac10a40299b522f3c006802b0216007c15781cb003206cc5fb40079066001c019801d0d2608b410b82150532094c0e5801902610006009840b001a01f42c88bcf0052196432f81d90e8218441e181cd07ca0004401803f003e01a408587e718a201c4003803302be0072000c7eb0fee000201fc00d092d00f60068110800301c4000805c805300343f985a10026102c0c4862d0eb21d6c2ab85670ad215ac01e8529008e03b424e8803003e00fc00e8203001a1d04009807d0b22360c01483e50fe221d42244047900620cc006802b00260ef40658497007e007404b82030a5e0a7c03d837b021a354c1ae403f812a00cc078403d801a1d04009807d0fd61fdc0398071024e0004019802906e600b6009807d001a16445e7810b105e01641f281cd0c2d00a60068741002601f40158591179a0a7c1bd8d83103e0c1a006c013001a012401e803f094200ec411808d068e102c014802d016e01f45e780bb0b06345413183490096072c0e2810d02a625c2006c049007e128401e802d179e00ec5548573009e094c0068bcd0a5e2edc14f8bcb06f6360c183801900ce0fec072811d026d0036006803f009e1b3401e84a1155215cc014802d009202dc009807d0236014c023806880a7042c04b801f02b1011e33c810b003e004c03e8bcf105e01641f283e9039a011c30b87c112f1013e01e803f09422aa42b98347001a00b40248053005202dc009807d101220d437f888f0fda22c40348659009e07742f0404f88161a3c0c4862d0d96155c3594049807e1284009807d007a00b4014800d04ae01244048835111e1fb41a38aa90816078c3b085730312196403440498942095c009807d00760d1c554840b03c61d842b980490fee1ff441988ab03560382024c09b196601ca01fc03d00ae004c0068029007a017c3ac803f04a600b4024876f0eda02dc03e803b096202ec3e9808d009d00fe347803f0db5013e009840b135e25cc20f811b009e14ba02fc029005a004c006803d009202dc03e805f04a600ec49184b10816))) (q (q (ReplayFast.packedGroup 5 0x30c00581e3025e00cc0008d3d013d006600c800100120f2a00cc007092a004c015829f000e34fc204800100820dec0048415082216142e885a10722008400c802d075a12a463d8bc108c21dfc02681130aee099c12e8301003a07540e88035037900ae0038d3f081200040208495001600040e7802707da0084024811900ba01841be80770206060200cc0010ba2004c0038d3f0812010400c8009082a10442c285a1072200840168c7b17821184026857b0d4a2a7c089800f01790066003849500021cdc34783ed0042064a009c497000f002c00983bd000e00cc015807d078e0f441f481f1000200a400480190802073c15285dd00d62372015c3cb002700c4005801f0002001c097825b0066025403e800907d6177400987e7116200ac02e805b0d1e161401c8811101a0ab4611806d1012078418c4039801604bc01980950c62034c05684a1008d004e005803318c63144069801300dd00c60058001000e04bc00d8033004e0254027802b0d1e00c40a684170b562ff4408847b151a0ab4662403180160004003812f0066078c2e880390fee228c65880308073002c00387610b42096c4468205007100ae00d80650055013e0058001000e096c04a8c6319b6013c0a6402b81fe1f9c42c802b00a209d42cb402b803e00aa027c00b0ba2078c09780330f663144018c09f19b201b4204807703f1009600485dd0cb219840684023801608c43e880ee8033002c04a8391004613cc43e401389420702003c00700fa0064009800107d6009402587eb0a5200c2025c00b07d601f40198c61004a1f9c3f88c51113a012469782e3053e00540e680ab00060f8c037873106f2049c40e404980161fc444e87e70e6e073c001403f8016007c04a858907d205f46194019800e01f40098019077a00041f580250fd614a429d4019800e00041f5801300fa009c01287e70926002c1f58033012a10040be856b00322424486843d0421009600f805d175e0092009c005000f0f2c00985ab082e0edc00a8d2f002616ac20b83b7002a002c0038233003e004c0008d1f195a1cdc3ab811b11fa350a009c00b003e0f2c0658409012a004c08280e703ce02c43fb4013800e0f2c06584090002010434785a1082200fc009841500920134242848d0095013635185df0545012e27680a7009a0a82024c00b079600fc00380cb08120004020837b0d1e168401e8033004e096411880ef106e1bfc64a87e11162232402384a101521b6c46d81270eb21c040bf80a50279011e65d80f48083002c2d0868f00661c0c47a875b114622a4450888d183222546aa86d30bc607ac064805500dd004e00580010ba2) (ReplayFast.packedGroup 4 0x8a008c0a3001500260018011189e004400c822f00020bfc0e7800904ca0fac00187370b0a16a40128cf90bed006600884968027000c0ba800a8013002c0038013045e1a4400085d10b361cdc00481cf007a02641e98cf9006602840f585f50bde0f9432c8c6711621bfc6288217042a079c14c82530aa20df423e820f06b601dc62640138016000c00380010012004424e83ed0042161c2e881cf0132060c07e87eb112e277437c85f50e1215441be8280802300040068011000634b40d0802f00950046000800d0012000c03f83cb0075003600185af095e06fa003c0430007002c001812f0002001c006807d07d60044046813f128e100424a4011800e004c015846118f6009c00680030036006408a821b0c3e007400880288057002c006807d000604bc12d827f0056023409f89408057002c00180070026009c006801b0032187c015888b0942201c02288108057005401b8029859a022a009c0010026003400381cf00fa0fac02483ab00b9003600c800702e5000e00c8001005600341de800300fa00a41e340038016003401783bd00020064015800704ca0e441f68021178e216443185291a6e225c63082af000631b4398821e801b001c00c8d3f082e004c24a80010b0a0fac03e800d005707340e782e2803300640008009000e)) (q (ReplayFast.packedGroup 3 0x195a006c00f016a0022000c00f00021252002c0050013006c0018009001e30ac009800c800300240058003024a003c6158183006605f442c8000801f002c001806303060034019800f0036020c01f83c6801f00240018135002a003c0028d2e801f000c0058009003e04d400b8015001e018c00686910462025401981a107960bec0ae84150822007405c8585023e1744242848d00321ad4010865b116e039c3dc82a103350086005809501661ad200ec00b0006018c0c1800d0d2208c425780950b12053c45b8046800309d400040098002000c006800900c5006e00183cb0106018a004c00b0012095431240198d22) (ReplayFast.packedGroup 0 0x2c0018007001200cc03e8001025e00142d4800d002201bc0f084090bba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok523846 : (runProg 6 (evenMask 217) (s523846,get4 s523846 0) p523846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  intro h6 h7 h21 h35 h44 h76 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u7 (R u6 (R u1 Z195 1) 6) 7)
  have u70 := (R u6 Z247 6)
  have u71 := (R u7 Z300 7)
  have u20 := Z989
  have u84 := Z990
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u108 := (R Z5885 u44 44)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s523846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1221 84),Z5106,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z1973 u70 70),Z2773⟩,⟨⟨(R u6 Z368 6),Z3762,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1391,Z5341,Z1391,Z1391⟩,(R u109 (R u106 Z2110 106) 109),Z2887⟩,⟨⟨Z665,Z4465,Z665,Z665⟩,⟨Z1547,Z5631,Z1547,Z1547⟩,(R u109 (R u106 Z2361 106) 109),Z3052⟩,⟨⟨(R Z829 u76 76),Z4830,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1646,Z5864,Z1646,Z1646⟩,Z2522,Z3261⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3452,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1283 u81 81),Z5199,(R Z1283 u81 81),(R Z1283 u81 81)⟩,Z2030,Z2796⟩,⟨⟨(R u65 Z446 65),Z3820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1476,Z5386,Z1476,Z1476⟩,Z2189,(R u113 Z2934 113)⟩,⟨⟨(R Z721 u70 70),(R Z4748 u76 76),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1570,Z5716,Z1570,Z1570⟩,(R u109 Z2422 109),(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1008 84),Z4864,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u106 Z1756 106),Z5886,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2586 49),Z3278⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3602,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,Z2049,Z2827⟩,⟨⟨Z516,Z3853,Z516,Z516⟩,⟨Z1502,Z5463,Z1502,Z1502⟩,(R u108 Z2273 108),(R u106 Z2989 106)⟩,⟨⟨(R Z772 u71 71),Z4771,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1587,Z5752,Z1587,Z1587⟩,(R u108 Z2472 108),Z3195⟩,⟨⟨(R u85 Z1058 85),Z4899,(R u85 Z1058 85),(R u85 Z1058 85)⟩,(R (R Z1840 u35 35) u44 44),(R u84 Z2667 84),Z3301⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3639,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1371,Z5290,Z1371,Z1371⟩,Z2066,Z2854⟩,⟨⟨(R Z562 u76 76),Z4017,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1524,Z5541,Z1524,Z1524⟩,(R u109 Z2321 109),Z3029⟩,⟨⟨Z799,Z4801,Z799,Z799⟩,⟨Z1604,Z5807,Z1604,Z1604⟩,(R u49 Z2496 49),Z3229⟩,⟨⟨Z1129,(R Z5011 u76 76),Z1129,Z1129⟩,(R u109 Z1912 109),(R u113 (R u85 Z2726 85) 113),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1232,Z5124,Z1232,Z1232⟩,Z1977,Z2777⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z3767,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u20 Z1411 20),Z5349,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u108 (R u106 Z2166 106) 108),Z2891⟩,⟨⟨(R u6 Z685 6),Z4553,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1551,Z5649,Z1551,Z1551⟩,(R u109 Z2365 109),Z3079⟩,⟨⟨(R u84 Z923 84),Z4837,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1655,Z5869,Z1655,Z1655⟩,(R u49 Z2530 49),Z3266⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3470,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1288,Z5218,Z1288,Z1288⟩,Z2035,Z2808⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨Z1480,Z5413,Z1480,Z1480⟩,(R u108 (R u99 Z2217 99) 108),Z2950⟩,⟨⟨(R u7 Z729 7),Z4754,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1575,Z5723,Z1575,Z1575⟩,Z2443,(R u109 Z3147 109)⟩,⟨⟨(R u84 Z1012 84),Z4872,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 Z1798 99),Z5890,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u113 Z2612 113),Z3282⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3608,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1336,Z5267,Z1336,Z1336⟩,Z2053,Z2832⟩,⟨⟨Z531,Z3857,Z531,Z531⟩,⟨Z1508,Z5480,Z1508,Z1508⟩,(R u108 (R u106 Z2282 106) 108),Z3003⟩,⟨⟨Z777,Z4779,Z777,Z777⟩,⟨Z1591,Z5760,Z1591,Z1591⟩,Z2477,Z3201⟩,⟨⟨(R u85 (R Z1074 u81 81) 85),(R Z4904 u76 76),(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,(R u99 Z1848 99),(R u84 Z2673 84),Z3314⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3680,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1379,Z5308,Z1379,Z1379⟩,Z2070,Z2869⟩,⟨⟨(R Z588 u44 44),Z4129,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1529,Z5585,Z1529,Z1529⟩,(R u109 Z2326 109),Z3034⟩,⟨⟨Z805,Z4809,Z805,Z805⟩,⟨Z1610,Z5813,Z1610,Z1610⟩,(R u49 Z2500 49),Z3244⟩,⟨⟨(R u85 Z1166 85),(R Z5044 u76 76),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u6 Z1937 6),Z2751,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1256,Z5146,Z1256,Z1256⟩,(R u99 Z2004 99),Z2782⟩,⟨⟨(R Z405 u70 70),Z3774,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u84 Z1429 84),Z5364,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 (R u106 Z2175 106) 108),(R u49 Z2902 49)⟩,⟨⟨Z700,Z4633,Z700,Z700⟩,⟨Z1556,Z5662,Z1556,Z1556⟩,(R u45 Z2386 45),(R u108 Z3088 108)⟩,⟨⟨(R u84 Z968 84),Z4850,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5875,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z3270⟩⟩,⟨⟨⟨Z88,Z3555,Z88,Z88⟩,⟨Z1298,Z5238,Z1298,Z1298⟩,Z2040,Z2812⟩,⟨⟨(R Z481 u42 42),Z3842,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1486,Z5430,Z1486,Z1486⟩,(R u108 (R u99 Z2224 99) 108),(R Z2969 u42 42)⟩,⟨⟨Z747,Z4760,Z747,Z747⟩,⟨Z1579,Z5730,Z1579,Z1579⟩,(R Z2457 u44 44),Z3169⟩,⟨⟨(R u84 Z1016 84),Z4878,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u99 Z1811 99),(R u113 (R u99 Z2617 99) 113),Z3288⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1340,Z5275,Z1340,Z1340⟩,Z2058,Z2836⟩,⟨⟨Z537,Z3868,Z537,Z537⟩,⟨Z1516,Z5499,Z1516,Z1516⟩,(R u45 Z2298 45),Z3020⟩,⟨⟨Z784,Z4783,Z784,Z784⟩,⟨Z1595,Z5782,Z1595,Z1595⟩,Z2481,Z3206⟩,⟨⟨(R u85 Z1104 85),(R Z4926 u76 76),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u108 (R u99 Z1853 99) 108),(R u49 Z2682 49),Z3318⟩⟩,⟨⟨⟨(R u7 (R Z323 u5 5) 7),Z3692,(R u7 (R Z323 u5 5) 7),(R u7 (R Z323 u5 5) 7)⟩,⟨Z1383,Z5318,Z1383,Z1383⟩,Z2075,Z2876⟩,⟨⟨(R u45 Z628 45),Z4193,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1533,Z5607,Z1533,Z1533⟩,(R u45 Z2331 45),Z3043⟩,⟨⟨Z812,Z4818,Z812,Z812⟩,⟨Z1629,Z5828,Z1629,Z1629⟩,(R u49 Z2505 49),Z3248⟩,⟨⟨Z1182,Z5085,Z1182,Z1182⟩,Z1953,Z2757,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3433,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1261,Z5191,Z1261,Z1261⟩,Z2011,Z2786⟩,⟨⟨(R u1 Z420 1),Z3814,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,Z5369,Z1447,Z1447⟩,(R u106 Z2179 106),(R u113 Z2927 113)⟩,⟨⟨Z716,(R Z4733 u76 76),Z716,Z716⟩,⟨Z1563,Z5703,Z1563,Z1563⟩,(R u109 Z2411 109),(R u108 Z3097 108)⟩,⟨⟨(R Z988 u81 81),Z4857,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1735,Z5880,Z1735,Z1735⟩,(R u113 Z2557 113),Z3274⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1318,Z5244,Z1318,Z1318⟩,Z2044,Z2818⟩,⟨⟨(R u106 Z503 106),Z3848,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u85 Z1491 85),Z5459,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R u99 Z2235 99),(R u106 Z2978 106)⟩,⟨⟨Z757,Z4766,Z757,Z757⟩,⟨Z1583,Z5748,Z1583,Z1583⟩,(R u108 Z2466 108),Z3186⟩,⟨⟨(R u84 Z1020 84),Z4894,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u99 (R Z1815 u97 97) 99),(R u20 Z2647 20),Z3295⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3632,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1357,Z5283,Z1357,Z1357⟩,Z2062,Z2840⟩,⟨⟨Z557,Z3889,Z557,Z557⟩,⟨Z1520,Z5505,Z1520,Z1520⟩,(R u109 Z2316 109),Z3024⟩,⟨⟨Z790,Z4795,Z790,Z790⟩,⟨Z1599,Z5792,Z1599,Z1599⟩,(R u49 Z2492 49),Z3211⟩,⟨⟨(R u85 Z1111 85),(R Z4949 u76 76),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u109 Z1899 109),(R u113 Z2718 113),Z3322⟩⟩,⟨⟨⟨(R u7 (R u6 Z354 6) 7),Z3756,(R u7 (R u6 Z354 6) 7),(R u7 (R u6 Z354 6) 7)⟩,⟨Z1387,Z5325,Z1387,Z1387⟩,Z2080,Z2881⟩,⟨⟨(R u109 Z657 109),Z4303,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1541,Z5621,Z1541,Z1541⟩,(R u109 Z2357 109),Z3048⟩,⟨⟨(R Z825 u76 76),Z4823,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1635,Z5833,Z1635,Z1635⟩,(R u113 Z2511 113),Z3256⟩,⟨⟨(R u84 Z1214 84),Z5097,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z1964,Z2762,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1225 84),Z5107,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z1974 u70 70),Z2774⟩,⟨⟨Z397,Z3763,Z397,Z397⟩,⟨Z1392,Z5342,Z1392,Z1392⟩,(R u109 (R u106 Z2116 106) 109),Z2888⟩,⟨⟨Z671,Z4517,Z671,Z671⟩,⟨Z1548,Z5640,Z1548,Z1548⟩,(R u109 (R u106 Z2362 106) 109),Z3053⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4834,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1648,Z5865,Z1648,Z1648⟩,(R u49 Z2525 49),Z3262⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1285 u81 81),Z5205,(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2031,Z2797⟩,⟨⟨(R u65 Z447 65),Z3821,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1477,Z5395,Z1477,Z1477⟩,(R (R Z2210 u35 35) u44 44),(R u113 Z2937 113)⟩,⟨⟨(R Z722 u70 70),Z4751,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1571,Z5717,Z1571,Z1571⟩,(R u109 Z2423 109),(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1009 84),Z4867,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1761 u97 97),Z5887,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2602 113),Z3279⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3603,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1323,Z5264,Z1323,Z1323⟩,Z2050,Z2829⟩,⟨⟨Z518,Z3854,Z518,Z518⟩,⟨Z1503,Z5472,Z1503,Z1503⟩,(R u108 Z2274 108),(R u106 Z2991 106)⟩,⟨⟨(R Z774 u71 71),Z4772,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1588,Z5757,Z1588,Z1588⟩,(R u108 Z2473 108),Z3197⟩,⟨⟨(R u85 (R Z1070 u81 81) 85),Z4900,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,(R (R Z1843 u35 35) u44 44),(R u84 Z2669 84),Z3311⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3641,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1373,Z5299,Z1373,Z1373⟩,Z2067,Z2866⟩,⟨⟨(R Z563 u76 76),Z4019,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1525,Z5561,Z1525,Z1525⟩,(R u109 Z2322 109),Z3030⟩,⟨⟨Z800,Z4802,Z800,Z800⟩,⟨Z1605,Z5808,Z1605,Z1605⟩,(R u49 Z2497 49),Z3239⟩,⟨⟨(R u7 Z1149 7),(R Z5025 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z1920 u97 97),Z2734,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1235,Z5140,Z1235,Z1235⟩,(R u7 Z1987 7),Z2779⟩,⟨⟨(R (R Z402 u70 70) u71 71),Z3769,(R (R Z402 u70 70) u71 71),(R (R Z402 u70 70) u71 71)⟩,⟨(R u20 Z1414 20),Z5352,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u106 Z2170 106),Z2892⟩,⟨⟨(R u6 Z688 6),Z4589,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1552,Z5651,Z1552,Z1552⟩,(R u45 Z2383 45),(R u108 Z3081 108)⟩,⟨⟨(R u84 Z924 84),Z4844,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1656,Z5870,Z1656,Z1656⟩,(R u113 Z2549 113),Z3267⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3471,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1292,Z5219,Z1292,Z1292⟩,Z2036,Z2809⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,⟨(R u85 Z1481 85),Z5414,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u108 (R u99 Z2220 99) 108),Z2959⟩,⟨⟨Z730,Z4756,Z730,Z730⟩,⟨Z1576,Z5727,Z1576,Z1576⟩,Z2449,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z1013 84),Z4873,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u99 Z1800 99),(R u113 (R u99 Z2613 99) 113),Z3283⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3609,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1337,Z5268,Z1337,Z1337⟩,Z2054,Z2833⟩,⟨⟨Z533,Z3860,Z533,Z533⟩,⟨Z1511,Z5483,Z1511,Z1511⟩,(R u108 Z2285 108),Z3005⟩,⟨⟨Z780,Z4780,Z780,Z780⟩,⟨Z1592,Z5763,Z1592,Z1592⟩,(R u108 Z2478 108),Z3202⟩,⟨⟨(R u85 (R Z1075 u81 81) 85),(R Z4906 u76 76),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,(R u108 (R u99 Z1849 99) 108),(R u84 Z2674 84),Z3315⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3689,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1380,Z5309,Z1380,Z1380⟩,Z2072,Z2870⟩,⟨⟨(R Z590 u44 44),Z4157,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1530,Z5594,Z1530,Z1530⟩,(R u109 Z2327 109),Z3037⟩,⟨⟨Z806,Z4810,Z806,Z806⟩,⟨Z1616,Z5814,Z1616,Z1616⟩,(R u49 Z2501 49),Z3245⟩,⟨⟨(R u85 Z1168 85),Z5062,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u6 Z1940 6),Z2754,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1257,Z5147,Z1257,Z1257⟩,Z2006,Z2783⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R u84 Z1431 84),Z5365,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u108 (R u106 Z2176 106) 108),(R u49 Z2908 49)⟩,⟨⟨Z703,Z4635,Z703,Z703⟩,⟨Z1558,Z5667,Z1558,Z1558⟩,(R u45 Z2393 45),(R u108 Z3090 108)⟩,⟨⟨(R u84 Z969 84),Z4854,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,Z5876,Z1712,Z1712⟩,(R u113 Z2554 113),Z3271⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3557,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1307,Z5239,Z1307,Z1307⟩,Z2041,Z2813⟩,⟨⟨(R Z483 u42 42),Z3843,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u85 Z1487 85),Z5442,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u99 Z2229 99),(R Z2970 u42 42)⟩,⟨⟨Z751,Z4762,Z751,Z751⟩,⟨Z1580,Z5741,Z1580,Z1580⟩,Z2459,Z3171⟩,⟨⟨(R u84 Z1017 84),Z4879,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u99 (R Z1812 u97 97) 99),Z2628,Z3291⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3614,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1341,Z5276,Z1341,Z1341⟩,Z2059,Z2837⟩,⟨⟨Z538,Z3875,Z538,Z538⟩,⟨Z1517,Z5502,Z1517,Z1517⟩,(R u45 Z2299 45),Z3021⟩,⟨⟨Z786,Z4784,Z786,Z786⟩,⟨Z1596,Z5785,Z1596,Z1596⟩,Z2485,Z3207⟩,⟨⟨(R u85 Z1106 85),(R Z4933 u76 76),(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u108 Z1855 108),(R u113 Z2708 113),Z3319⟩⟩,⟨⟨⟨(R u7 (R Z324 u5 5) 7),Z3694,(R u7 (R Z324 u5 5) 7),(R u7 (R Z324 u5 5) 7)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,Z2076,Z2877⟩,⟨⟨(R u109 Z648 109),Z4249,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1536,Z5617,Z1536,Z1536⟩,(R u45 Z2332 45),Z3044⟩,⟨⟨Z818,Z4820,Z818,Z818⟩,⟨Z1630,Z5829,Z1630,Z1630⟩,(R u113 Z2506 113),Z3250⟩,⟨⟨(R u20 Z1201 20),Z5087,(R u20 Z1201 20),(R u20 Z1201 20)⟩,Z1956,Z2758,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3434,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1262,Z5193,Z1262,Z1262⟩,(R u99 Z2015 99),Z2787⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1448,Z5370,Z1448,Z1448⟩,(R u106 Z2181 106),(R u113 Z2928 113)⟩,⟨⟨(R Z718 u70 70),(R Z4734 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1564,Z5704,Z1564,Z1564⟩,(R u109 Z2419 109),Z3100⟩,⟨⟨(R u20 Z1000 20),Z4858,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1736 u42 42),Z5881,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 Z2558 113),Z3275⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3598,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1319,Z5246,Z1319,Z1319⟩,Z2045,Z2821⟩,⟨⟨(R u106 Z505 106),Z3849,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1496,Z5460,Z1496,Z1496⟩,(R u108 (R u106 Z2269 106) 108),Z2979⟩,⟨⟨Z760,Z4767,Z760,Z760⟩,⟨Z1584,Z5749,Z1584,Z1584⟩,(R u108 Z2467 108),Z3188⟩,⟨⟨(R u84 Z1021 84),Z4896,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u99 (R Z1817 u97 97) 99),(R u20 Z2648 20),Z3296⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z3633,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,Z2063,Z2842⟩,⟨⟨(R Z559 u76 76),Z3977,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,Z5507,Z1521,Z1521⟩,(R u109 Z2317 109),Z3025⟩,⟨⟨Z794,Z4796,Z794,Z794⟩,⟨Z1601,Z5793,Z1601,Z1601⟩,(R u49 Z2493 49),Z3216⟩,⟨⟨Z1117,(R Z4965 u76 76),Z1117,Z1117⟩,(R u109 Z1905 109),(R u113 Z2719 113),Z3323⟩⟩,⟨⟨⟨(R u7 (R u6 Z355 6) 7),Z3758,(R u7 (R u6 Z355 6) 7),(R u7 (R u6 Z355 6) 7)⟩,⟨Z1388,Z5326,Z1388,Z1388⟩,Z2081,Z2882⟩,⟨⟨(R u109 Z659 109),Z4411,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1542,Z5622,Z1542,Z1542⟩,(R u109 Z2358 109),Z3049⟩,⟨⟨(R Z826 u76 76),Z4825,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1636,Z5834,Z1636,Z1636⟩,(R u113 Z2512 113),Z3258⟩,⟨⟨(R u84 Z1215 84),Z5099,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z1967,Z2763,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1226 84),Z5113,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z1975 u70 70),Z2775⟩,⟨⟨Z399,Z3764,Z399,Z399⟩,⟨Z1393,Z5347,Z1393,Z1393⟩,(R u108 (R u106 Z2164 106) 108),Z2889⟩,⟨⟨(R u6 Z682 6),Z4521,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1549,Z5646,Z1549,Z1549⟩,(R u109 Z2363 109),(R Z3077 u44 44)⟩,⟨⟨(R u84 Z920 84),Z4835,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1652,Z5866,Z1652,Z1652⟩,(R u49 Z2527 49),Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1286 u81 81),Z5211,(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2032,Z2801⟩,⟨⟨(R u65 Z449 65),Z3822,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1478 85),Z5408,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R Z2212 u44 44),(R u113 Z2939 113)⟩,⟨⟨(R Z723 u70 70),Z4752,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1573,Z5720,Z1573,Z1573⟩,(R u109 Z2424 109),(R u109 Z3143 109)⟩,⟨⟨(R u84 Z1010 84),Z4868,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1796 99),Z5888,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2603 113),Z3280⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3604,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1324,Z5265,Z1324,Z1324⟩,Z2051,Z2830⟩,⟨⟨Z519,Z3855,Z519,Z519⟩,⟨Z1504,Z5477,Z1504,Z1504⟩,(R u108 (R u106 Z2279 106) 108),Z2994⟩,⟨⟨(R Z775 u71 71),Z4773,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1589,Z5758,Z1589,Z1589⟩,(R u108 Z2474 108),Z3198⟩,⟨⟨(R u85 (R Z1071 u81 81) 85),Z4901,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,(R u99 Z1845 99),(R u84 Z2670 84),Z3312⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3652,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1377,Z5303,Z1377,Z1377⟩,Z2068,Z2867⟩,⟨⟨Z564,(R Z4111 u76 76),Z564,Z564⟩,⟨Z1526,Z5574,Z1526,Z1526⟩,(R u109 Z2323 109),Z3031⟩,⟨⟨Z801,Z4804,Z801,Z801⟩,⟨Z1606,Z5811,Z1606,Z1606⟩,(R u49 Z2498 49),Z3241⟩,⟨⟨(R u85 Z1157 85),(R Z5026 u76 76),(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1924,Z2748,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3424,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1236,Z5143,Z1236,Z1236⟩,(R u7 Z1997 7),Z2780⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z3771,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u84 Z1422 84),Z5360,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u108 (R u106 Z2173 106) 108),Z2893⟩,⟨⟨Z694,Z4601,Z694,Z694⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,(R u45 Z2384 45),(R u108 Z3084 108)⟩,⟨⟨(R Z934 u81 81),Z4845,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1657,Z5871,Z1657,Z1657⟩,(R u113 Z2550 113),Z3268⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1294,Z5220,Z1294,Z1294⟩,Z2038,Z2810⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,⟨(R u85 Z1482 85),Z5415,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u108 Z2221 108),(R Z2967 u42 42)⟩,⟨⟨(R u7 Z732 7),Z4757,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1577,Z5728,Z1577,Z1577⟩,Z2455,Z3153⟩,⟨⟨(R u84 Z1014 84),Z4875,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u99 Z1808 99),(R u113 Z2614 113),Z3284⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3610,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1338,Z5272,Z1338,Z1338⟩,Z2056,Z2834⟩,⟨⟨Z534,Z3861,Z534,Z534⟩,⟨Z1512,Z5484,Z1512,Z1512⟩,(R u108 (R Z2293 u76 76) 108),Z3009⟩,⟨⟨Z782,Z4781,Z782,Z782⟩,⟨Z1593,Z5779,Z1593,Z1593⟩,(R u108 Z2479 108),Z3204⟩,⟨⟨Z1076,(R Z4922 u76 76),Z1076,Z1076⟩,(R u99 Z1851 99),Z2675,Z3316⟩⟩,⟨⟨⟨(R u7 (R Z321 u5 5) 7),Z3690,(R u7 (R Z321 u5 5) 7),(R u7 (R Z321 u5 5) 7)⟩,⟨Z1381,Z5311,Z1381,Z1381⟩,Z2073,Z2874⟩,⟨⟨(R Z591 u44 44),Z4173,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1531,Z5604,Z1531,Z1531⟩,(R u109 Z2328 109),Z3038⟩,⟨⟨Z807,Z4811,Z807,Z807⟩,⟨Z1622,Z5815,Z1622,Z1622⟩,(R u49 Z2502 49),Z3246⟩,⟨⟨(R u85 Z1170 85),Z5073,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u6 Z1943 6),Z2755,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1259,Z5180,Z1259,Z1259⟩,(R u99 Z2008 99),Z2784⟩,⟨⟨(R u1 Z408 1),Z3811,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1435 84),Z5367,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u108 (R u106 Z2177 106) 108),(R u113 Z2921 113)⟩,⟨⟨Z709,Z4681,Z709,Z709⟩,⟨Z1561,Z5676,Z1561,Z1561⟩,(R u45 Z2396 45),Z3091⟩,⟨⟨(R u84 Z970 84),Z4855,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1733 u42 42),Z5877,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 Z2555 113),Z3272⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,Z5241,Z1315,Z1315⟩,Z2042,Z2815⟩,⟨⟨(R Z484 u42 42),Z3845,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u85 Z1488 85),Z5453,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u99 Z2230 99),(R Z2971 u42 42)⟩,⟨⟨Z753,Z4764,Z753,Z753⟩,⟨Z1581,Z5745,Z1581,Z1581⟩,(R Z2460 u44 44),Z3173⟩,⟨⟨(R u84 Z1018 84),Z4882,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u99 (R Z1813 u97 97) 99),(R u20 Z2638 20),Z3292⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3618,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1353,Z5281,Z1353,Z1353⟩,Z2060,Z2838⟩,⟨⟨Z555,Z3881,Z555,Z555⟩,⟨Z1518,Z5503,Z1518,Z1518⟩,(R u109 Z2313 109),Z3022⟩,⟨⟨Z788,Z4788,Z788,Z788⟩,⟨Z1597,Z5786,Z1597,Z1597⟩,(R u49 Z2490 49),Z3208⟩,⟨⟨(R u85 Z1107 85),(R Z4936 u76 76),(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u108 Z1861 108),(R u113 Z2712 113),Z3320⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z3696,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1385,Z5322,Z1385,Z1385⟩,Z2077,Z2878⟩,⟨⟨(R u109 Z653 109),Z4269,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1539,Z5619,Z1539,Z1539⟩,(R u45 Z2333 45),Z3046⟩,⟨⟨Z823,Z4821,Z823,Z823⟩,⟨Z1633,Z5830,Z1633,Z1633⟩,(R u113 Z2507 113),Z3254⟩,⟨⟨(R u84 Z1209 84),Z5090,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z1961,Z2759,Z3384⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z1265,Z5195,Z1265,Z1265⟩,(R u99 Z2020 99),Z2791⟩,⟨⟨(R u65 Z440 65),Z3817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1474,Z5371,Z1474,Z1474⟩,(R u106 Z2182 106),(R u113 Z2930 113)⟩,⟨⟨(R Z719 u70 70),(R Z4740 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1565,Z5706,Z1565,Z1565⟩,(R u109 Z2420 109),(R u109 Z3134 109)⟩,⟨⟨(R u20 Z1004 20),Z4859,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1737 u42 42),Z5882,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2574,Z3276⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3599,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1320,Z5254,Z1320,Z1320⟩,Z2047,Z2822⟩,⟨⟨(R Z506 u76 76),Z3850,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1500,Z5461,Z1500,Z1500⟩,(R u108 (R u106 Z2270 106) 108),Z2983⟩,⟨⟨Z762,Z4769,Z762,Z762⟩,⟨Z1585,Z5750,Z1585,Z1585⟩,(R u108 Z2468 108),Z3189⟩,⟨⟨(R u84 Z1022 84),Z4897,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1818,(R u84 Z2661 84),Z3297⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3635,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨Z1368,Z5287,Z1368,Z1368⟩,Z2064,Z2843⟩,⟨⟨(R Z560 u76 76),Z4013,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1522,Z5508,Z1522,Z1522⟩,(R u109 Z2319 109),Z3026⟩,⟨⟨Z795,Z4797,Z795,Z795⟩,⟨Z1602,Z5794,Z1602,Z1602⟩,(R u49 Z2494 49),Z3218⟩,⟨⟨Z1120,(R Z4988 u76 76),Z1120,Z1120⟩,(R u109 Z1906 109),(R u113 (R u85 Z2720 85) 113),Z3324⟩⟩,⟨⟨⟨(R u7 (R u6 Z357 6) 7),Z3760,(R u7 (R u6 Z357 6) 7),(R u7 (R u6 Z357 6) 7)⟩,⟨Z1389,Z5329,Z1389,Z1389⟩,Z2082,Z2883⟩,⟨⟨(R u109 Z660 109),Z4415,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1543,Z5624,Z1543,Z1543⟩,(R u109 Z2359 109),Z3050⟩,⟨⟨Z827,Z4826,Z827,Z827⟩,⟨Z1642,Z5836,Z1642,Z1642⟩,(R u113 Z2515 113),Z3259⟩,⟨⟨(R u84 Z1219 84),Z5100,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z1971,Z2771,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1227 84),Z5114,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z1976 u70 70),Z2776⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z3765,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u20 Z1402 20),Z5348,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u108 (R u106 Z2165 106) 108),Z2890⟩,⟨⟨Z683,Z4549,Z683,Z683⟩,⟨Z1550,Z5648,Z1550,Z1550⟩,(R u109 Z2364 109),(R Z3078 u44 44)⟩,⟨⟨(R u84 Z922 84),Z4836,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1654,Z5867,Z1654,Z1654⟩,(R u49 Z2528 49),Z3264⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3469,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1287 u81 81),Z5217,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2033,Z2807⟩,⟨⟨(R u65 Z452 65),Z3823,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,Z5412,Z1479,Z1479⟩,(R (R Z2214 u35 35) u44 44),Z2946⟩,⟨⟨Z724,Z4753,Z724,Z724⟩,⟨Z1574,Z5721,Z1574,Z1574⟩,Z2435,(R u109 Z3145 109)⟩,⟨⟨(R u84 Z1011 84),Z4871,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1797 99),Z5889,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 (R u99 Z2604 99) 113),Z3281⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3606,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1333,Z5266,Z1333,Z1333⟩,Z2052,Z2831⟩,⟨⟨Z522,Z3856,Z522,Z522⟩,⟨Z1506,Z5478,Z1506,Z1506⟩,(R u108 (R u106 Z2280 106) 108),Z2999⟩,⟨⟨(R Z776 u71 71),Z4775,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1590,Z5759,Z1590,Z1590⟩,Z2476,Z3199⟩,⟨⟨(R u85 (R Z1072 u81 81) 85),Z4902,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,(R u108 (R u99 Z1846 99) 108),(R u84 Z2672 84),Z3313⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3654,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1378,Z5307,Z1378,Z1378⟩,Z2069,Z2868⟩,⟨⟨Z566,(R Z4117 u76 76),Z566,Z566⟩,⟨Z1528,Z5579,Z1528,Z1528⟩,(R u109 Z2325 109),Z3032⟩,⟨⟨Z802,Z4808,Z802,Z802⟩,⟨Z1609,Z5812,Z1609,Z1609⟩,(R u49 Z2499 49),Z3242⟩,⟨⟨(R u85 Z1159 85),(R Z5028 u76 76),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1936,Z2749,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1248,Z5144,Z1248,Z1248⟩,(R Z1998 u35 35),Z2781⟩,⟨⟨(R Z404 u71 71),Z3773,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u84 Z1425 84),Z5363,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u108 (R u106 Z2174 106) 108),(R u49 Z2895 49)⟩,⟨⟨Z698,Z4629,Z698,Z698⟩,⟨Z1554,Z5661,Z1554,Z1554⟩,(R u45 Z2385 45),(R u108 Z3086 108)⟩,⟨⟨(R u84 Z967 84),Z4849,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1658,Z5872,Z1658,Z1658⟩,(R u113 Z2551 113),Z3269⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3553,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1295,Z5221,Z1295,Z1295⟩,Z2039,Z2811⟩,⟨⟨Z480,Z3830,Z480,Z480⟩,⟨(R u85 Z1484 85),Z5416,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u108 (R u99 Z2223 99) 108),Z2968⟩,⟨⟨(R u7 Z741 7),Z4759,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨Z1578,Z5729,Z1578,Z1578⟩,(R Z2456 u44 44),Z3158⟩,⟨⟨(R u84 Z1015 84),Z4877,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u99 Z1809 99),(R u113 (R u99 Z2615 99) 113),Z3286⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3612,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1339,Z5273,Z1339,Z1339⟩,Z2057,Z2835⟩,⟨⟨Z536,Z3866,Z536,Z536⟩,⟨Z1513,Z5487,Z1513,Z1513⟩,(R u45 Z2297 45),Z3018⟩,⟨⟨Z783,Z4782,Z783,Z783⟩,⟨Z1594,Z5781,Z1594,Z1594⟩,(R u108 Z2480 108),Z3205⟩,⟨⟨(R u6 Z1096 6),(R Z4924 u76 76),(R u6 Z1096 6),(R u6 Z1096 6)⟩,(R u108 (R u99 Z1852 99) 108),Z2681,Z3317⟩⟩,⟨⟨⟨(R u7 (R Z322 u5 5) 7),Z3691,(R u7 (R Z322 u5 5) 7),(R u7 (R Z322 u5 5) 7)⟩,⟨Z1382,Z5316,Z1382,Z1382⟩,Z2074,Z2875⟩,⟨⟨(R u45 Z622 45),Z4185,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1532,Z5606,Z1532,Z1532⟩,Z2329,Z3041⟩,⟨⟨Z811,Z4812,Z811,Z811⟩,⟨Z1627,Z5816,Z1627,Z1627⟩,(R u49 Z2503 49),Z3247⟩,⟨⟨(R Z1180 u71 71),Z5077,(R Z1180 u71 71),(R Z1180 u71 71)⟩,Z1951,Z2756,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1260,Z5189,Z1260,Z1260⟩,(R u99 Z2009 99),Z2785⟩,⟨⟨(R u1 Z414 1),Z3813,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1438 84),Z5368,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u108 (R u106 Z2178 106) 108),(R u113 Z2924 113)⟩,⟨⟨Z713,Z4683,Z713,Z713⟩,⟨Z1562,Z5682,Z1562,Z1562⟩,(R u109 Z2410 109),(R u108 Z3095 108)⟩,⟨⟨(R u84 Z971 84),Z4856,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1734 u42 42),Z5879,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2556 113),Z3273⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3560,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1317,Z5243,Z1317,Z1317⟩,Z2043,Z2816⟩,⟨⟨(R u106 Z492 106),Z3847,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1490 85),Z5456,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u99 Z2233 99),(R Z2972 u42 42)⟩,⟨⟨Z756,Z4765,Z756,Z756⟩,⟨Z1582,Z5746,Z1582,Z1582⟩,(R Z2461 u44 44),Z3176⟩,⟨⟨(R u84 Z1019 84),Z4891,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u99 (R Z1814 u97 97) 99),(R u20 Z2646 20),Z3293⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3620,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1354,Z5282,Z1354,Z1354⟩,Z2061,Z2839⟩,⟨⟨Z556,Z3887,Z556,Z556⟩,⟨Z1519,Z5504,Z1519,Z1519⟩,(R u109 Z2315 109),Z3023⟩,⟨⟨Z789,Z4790,Z789,Z789⟩,⟨Z1598,Z5791,Z1598,Z1598⟩,(R u49 Z2491 49),Z3210⟩,⟨⟨(R u85 Z1109 85),(R Z4941 u76 76),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u45 Z1873 45),(R u113 (R u85 Z2714 85) 113),Z3321⟩⟩,⟨⟨⟨Z353,Z3716,Z353,Z353⟩,⟨Z1386,Z5323,Z1386,Z1386⟩,Z2078,Z2880⟩,⟨⟨(R u109 Z654 109),Z4271,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1540,Z5620,Z1540,Z1540⟩,(R u109 (R u106 Z2356 106) 109),Z3047⟩,⟨⟨(R Z824 u76 76),Z4822,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1634,Z5832,Z1634,Z1634⟩,(R u113 Z2508 113),Z3255⟩,⟨⟨(R u84 Z1213 84),Z5091,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z1962,Z2760,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3451,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1282 u81 81),Z5197,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R Z2027 u71 71),Z2795⟩,⟨⟨(R u65 Z443 65),Z3818,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1475 85),Z5372,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u106 Z2187 106),(R u113 Z2933 113)⟩,⟨⟨Z720,(R Z4747 u76 76),Z720,Z720⟩,⟨Z1566,Z5708,Z1566,Z1566⟩,(R u109 Z2421 109),(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1007 84),Z4863,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u106 Z1749 106),Z5884,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2575,Z3277⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3601,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1321,Z5260,Z1321,Z1321⟩,Z2048,Z2823⟩,⟨⟨Z512,Z3852,Z512,Z512⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,(R u108 (R u106 Z2271 106) 108),(R u106 Z2984 106)⟩,⟨⟨(R Z771 u71 71),Z4770,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1586,Z5751,Z1586,Z1586⟩,Z2470,Z3193⟩,⟨⟨(R u85 Z1057 85),Z4898,(R u85 Z1057 85),(R u85 Z1057 85)⟩,(R (R Z1839 u35 35) u44 44),(R u84 Z2663 84),Z3298⟩⟩,⟨⟨⟨(R u6 (R Z271 u5 5) 6),Z3637,(R u6 (R Z271 u5 5) 6),(R u6 (R Z271 u5 5) 6)⟩,⟨Z1370,Z5288,Z1370,Z1370⟩,Z2065,Z2848⟩,⟨⟨(R Z561 u76 76),Z4015,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1523,Z5540,Z1523,Z1523⟩,(R u109 Z2320 109),Z3028⟩,⟨⟨Z798,Z4800,Z798,Z798⟩,⟨Z1603,Z5803,Z1603,Z1603⟩,(R u49 Z2495 49),Z3220⟩,⟨⟨(R Z1128 u70 70),(R Z5010 u76 76),(R Z1128 u70 70),(R Z1128 u70 70)⟩,(R u109 Z1911 109),(R u113 (R u85 Z2725 85) 113),Z3325⟩⟩,⟨⟨⟨(R u7 Z362 7),Z3761,(R u7 Z362 7),(R u7 Z362 7)⟩,⟨Z1390,Z5337,Z1390,Z1390⟩,Z2083,Z2886⟩,⟨⟨(R u109 Z664 109),Z4459,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1545,Z5627,Z1545,Z1545⟩,(R u109 (R u106 Z2360 106) 109),Z3051⟩,⟨⟨(R Z828 u76 76),Z4829,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1644,Z5863,Z1644,Z1644⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3260⟩,⟨⟨(R u84 Z1220 84),Z5101,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z1972 u70 70),Z2772,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p523846 ok523846)
