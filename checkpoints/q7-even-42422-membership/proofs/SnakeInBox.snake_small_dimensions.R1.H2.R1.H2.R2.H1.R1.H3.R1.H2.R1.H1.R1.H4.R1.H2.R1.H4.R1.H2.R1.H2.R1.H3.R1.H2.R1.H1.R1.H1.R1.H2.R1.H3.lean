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
private def s523793 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727732084845) (lf 57349) (lf 57349)) (node (lf 128655344124042) (lf 783720897659125804) (lf 128655344124042) (lf 128655344124042)) (node (lf 141300197728417) (lf 9150485867354883948574) (lf 141300197728417) (lf 141300197728417)) (node (lf 876611) (lf 9298240000213807661152) (lf 876611) (lf 876611))) (node (node (lf 1216014783430656006) (lf 70927023743041) (lf 1216014783430656006) (lf 1216014783430656006)) (node (lf 134702591025331) (lf 7600842263873569800208) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306155323595) (lf 8855446056262632734764) (lf 130306155323595) (lf 130306155323595)) (lf 68727060930605)) (node (node (lf 963870386419851398) (lf 3326223) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819341499) (lf 783720896249823256) (lf 12819341499) (lf 12819341499)) (node (lf 123709085556881) (lf 7896044233139708969014) (lf 123709085556881) (lf 123709085556881)) (lf 62129856946257)) (node (node (lf 87046201075363972919787536) (lf 3293529) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356211759) (lf 7600869292068403839004) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827019) (lf 9371954901322555981888) (lf 1827019) (lf 1827019)) (lf 16980549813))) (node (node (node (lf 172037) (lf 141304224522429) (lf 172037) (lf 172037)) (node (lf 16040468655) (lf 702640708586242064) (lf 16040468655) (lf 16040468655)) (node (lf 11953940559313576148996) (lf 9298167906335885885470) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 1704016) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 116061638501487749844697152) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9297978747454954586128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448523) (lf 9150449847353957941294) (lf 14027448523) (lf 14027448523)) (lf 132507057823917)) (node (node (lf 6862900449933387776138) (lf 3244321) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548349) (lf 918834384642424856) (lf 1548349) (lf 1548349)) (node (lf 16443400389) (lf 8265105215404137693238) (lf 16443400389) (lf 16443400389)) (lf 141303419363505)) (node (node (lf 1008911880453062800) (lf 3309933) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96114251527134608856825886) (lf 8855337961075482624028) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989)) (lf 140204444672215))) (node (node (node (lf 1368199) (lf 115457138711704186634616894) (lf 1368199) (lf 1368199)) (node (lf 16174686381) (lf 7895909104260166680592) (lf 16174686381) (lf 16174686381)) (node (lf 126458200178888) (lf 9297942734051098345516) (lf 126458200178888) (lf 126458200178888)) (lf 1908967)) (node (node (lf 83417800140907063963435012) (lf 141303956119745) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505339063) (lf 8265060158517142978576) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412305) (lf 8855446057362144362542) (lf 53331750412305) (lf 53331750412305)) (lf 69826572574799)) (node (node (lf 8117414157133615939732) (lf 3277117) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33538661785629) (lf 1117004865827602456) (lf 33538661785629) (lf 33538661785629)) (node (lf 6376054807) (lf 9298023806540972556346) (lf 6376054807) (lf 6376054807)) (lf 7986913395)) (node (node (lf 1035927981531652230) (lf 3309941) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 105015642808479) (lf 7527046288075924013086) (lf 105015642808479) (lf 105015642808479)) (node (lf 14966972575) (lf 9150548943038434689100) (lf 14966972575) (lf 14966972575)) (lf 9372058511608756486326))) (node (node (node (lf 5167751197) (lf 140203773386943) (lf 5167751197) (lf 5167751197)) (node (lf 133602945179827) (lf 9297870661063897497616) (lf 133602945179827) (lf 133602945179827)) (node (lf 5302231115) (lf 7600923344060025405484) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063176)) (node (node (lf 47832447049751) (lf 3293443) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9371954874934276915216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 101553901350691461298454544) (lf 9150485879449511854132) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203907735727)) (node (node (lf 999887088878043286) (lf 3195205) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 103916399599773) (lf 7084261378811794538524) (lf 103916399599773) (lf 103916399599773)) (node (lf 8120967193) (lf 7600959383852160712768) (lf 8120967193) (lf 8120967193)) (lf 112434676557187077582389300)) (node (node (lf 1515657) (lf 3539327) (lf 1515657) (lf 1515657)) (node (lf 70922862567457) (lf 7600878300367170224158) (lf 70922862567457) (lf 70922862567457)) (node (lf 141302345375905) (lf 9298167932724164952142) (lf 141302345375905) (lf 141302345375905)) (lf 1121531563521933496)))) (node (node (node (node (lf 155655) (lf 68727329366109) (lf 155655) (lf 155655)) (node (lf 12685025453) (lf 1144009971319816227) (lf 12685025453) (lf 12685025453)) (node (lf 9445602264933595545776) (lf 9150503881753393463326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 9372081019704308629600) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 139273) (lf 70926889590849) (lf 139273) (lf 139273)) (node (lf 99517816152213) (lf 9150368766067990708240) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306960662733) (lf 9372026947921477763116) (lf 130306960662733) (lf 130306960662733)) (lf 110016824881924623630630956)) (node (node (lf 2214797335) (lf 3277077) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 1135001672419213336) (lf 103916399648923) (lf 103916399648923)) (node (lf 132505178546321) (lf 8265006136212335362102) (lf 132505178546321) (lf 132505178546321)) (lf 62129856716849)) (node (node (lf 123705863954589) (lf 3375457) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956079) (lf 7084369465202851627036) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056403) (lf 9372062987713613070400) (lf 2056403) (lf 2056403)) (lf 69827109511223))) (node (node (node (lf 13221568645) (lf 9445872513900345131228) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746023) (lf 819734300642705424) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713432342661) (lf 9372026940224896368670) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 2015350) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 141304358969585) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7379562399781945344016) (lf 1499191) (lf 1499191)) (node (lf 131406606508239) (lf 7600959373956556062766) (lf 131406606508239) (lf 131406606508239)) (lf 139104127590605)) (node (node (lf 4093911069) (lf 3309861) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311931) (lf 1116992771199516696) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832672917) (lf 9371909859828724056118) (lf 14832672917) (lf 14832672917)) (lf 141303419347153)) (node (node (lf 88255274414894044026257412) (lf 3244399) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117051) (lf 8855364982673246896156) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980353229) (lf 9298167929425630068808) (lf 16980353229) (lf 16980353229)) (lf 140204310421719))) (node (node (node (lf 13490004101) (lf 141304358985919) (lf 13490004101) (lf 13490004101)) (node (lf 8855301943827497320592) (lf 6346391609265000529936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 126458200178822) (lf 7896017206044386557996) (lf 126458200178822) (lf 126458200178822)) (lf 2023655)) (node (node (lf 10182836931262867980292) (lf 9482770506747171569856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322675) (lf 7896134284241535614992) (lf 135802505322675) (lf 135802505322675)) (node (lf 44535388905489) (lf 9372062977818008420398) (lf 44535388905489) (lf 44535388905489)) (lf 69826438094895)) (node (node (lf 1302559) (lf 3211583) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 1144027563506122776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16577716439) (lf 9150485882748046737466) (lf 16577716439) (lf 16577716439)) (lf 16846332147)) (node (node (lf 1368229) (lf 3228023) (lf 1368229) (lf 1368229)) (node (lf 7084410014100092207262) (lf 7379481342685233922078) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321745) (lf 9150666036628746534988) (lf 6510321745) (lf 6510321745)) (lf 8658034807))) (node (node (node (lf 1207006484530167824) (lf 9445881521099197104318) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 1089971177462849682) (lf 7084324422609508073488) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15772278987) (lf 9150449846254446313516) (lf 15772278987) (lf 15772278987)) (lf 16846266603)) (node (node (lf 84023517546408279848181778) (lf 3514795) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526455) (lf 9298275985030361579536) (lf 12953526455) (lf 12953526455)) (node (lf 132505178595533) (lf 7896134304032744914996) (lf 132505178595533) (lf 132505178595533)) (lf 140203773452495)) (node (node (lf 1318945) (lf 3342661) (lf 1318945) (lf 1318945)) (node (lf 106115557073053) (lf 7084324429206577840156) (lf 106115557073053) (lf 106115557073053)) (node (lf 1549304248956272664) (lf 9371864829330008408128) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 13724936103172250566708)) (node (node (lf 12550791341) (lf 3277185) (lf 12550791341) (lf 12550791341)) (node (lf 96718788228421268019740704) (lf 8855274911780210950174) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564843680) (lf 9372026966613175435342) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 8523849851)))) (node (node (node (node (lf 1106053) (lf 141304224768237) (lf 1106053) (lf 1106053)) (node (lf 15906349229) (lf 1008906378532118582) (lf 15906349229) (lf 15906349229)) (node (lf 565315) (lf 8855364983772758523934) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9372081032898448162936) (lf 1925351) (lf 1925351))) (node (node (lf 5436088337) (lf 70926621089889) (lf 5436088337) (lf 5436088337)) (node (lf 134702859493557) (lf 7896017190651223769104) (lf 134702859493557) (lf 134702859493557)) (node (lf 1062963875027697860) (lf 9150395804158429397038) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 110016824881924623227781164)) (node (node (lf 10671595675) (lf 3211543) (lf 10671595675) (lf 10671595675)) (node (lf 12819325107) (lf 1144009971319816216) (lf 12819325107) (lf 12819325107)) (node (lf 8855378520966094717072) (lf 8855337975369133785142) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 111225898279994892218925104)) (node (node (lf 123705863938193) (lf 3228003) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216705583) (lf 9150422815860589019164) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 8265060189303468556360) (lf 2056347) (lf 2056347)) (lf 113039213253971786519461942))) (node (node (node (lf 1105927) (lf 9335178535360133824700) (lf 1105927) (lf 1105927)) (node (lf 7583834161) (lf 1008885487810838544) (lf 7583834161) (lf 7583834161)) (node (lf 13758931077) (lf 6715398563727063498796) (lf 13758931077) (lf 13758931077)) (lf 16443547845)) (node (node (lf 10403111059) (lf 141304358904001) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680279) (lf 8855301925681393827856) (lf 34638307680279) (lf 34638307680279)) (node (lf 1712209) (lf 9150503890549486485550) (lf 1712209) (lf 1712209)) (lf 9298240007368016167084)) (node (node (lf 103914654638235) (lf 3162419) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 1116994970222805016) (lf 33539064438813) (lf 33539064438813)) (node (lf 120960373522580) (lf 9371954895824997842998) (lf 120960373522580) (lf 120960373522580)) (lf 141303419117745)) (node (node (lf 15369412773) (lf 3342703) (lf 15369412773) (lf 15369412773)) (node (lf 140200686117039) (lf 9298167905236374257692) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321431) (lf 9298276015816687157320) (lf 15101321431) (lf 15101321431)) (lf 140204310323383))) (node (node (node (lf 1663115) (lf 141304358887647) (lf 1663115) (lf 1663115)) (node (lf 32439150206995) (lf 7084261372214724771856) (lf 32439150206995) (lf 32439150206995)) (node (lf 4899512329) (lf 7527091331768779194412) (lf 4899512329) (lf 4899512329)) (lf 16712016103)) (node (node (lf 10537312389) (lf 3162371) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 9298086833846011674640) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192777) (lf 9297978767246163886132) (lf 62128917192777) (lf 62128917192777)) (lf 110621361578709332567638062)) (node (node (lf 4228112407) (lf 3326271) (lf 4228112407) (lf 4228112407)) (node (lf 95509714816837451367415836) (lf 1144031961552699416) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510272585) (lf 8855401027962940342330) (lf 6510272585) (lf 6510272585)) (lf 16577880275)) (node (node (lf 1908903) (lf 3342711) (lf 1908903) (lf 1908903)) (node (lf 9371810785588483047582) (lf 8855220868584682405918) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 70925010214945) (lf 9372062994310682837068) (lf 70925010214945) (lf 70925010214945)) (lf 136905775554745))) (node (node (node (lf 5301739527) (lf 70927023841401) (lf 5301739527) (lf 5301739527)) (node (lf 64325255864371) (lf 8855211853688846254096) (lf 64325255864371) (lf 64325255864371)) (node (lf 1679437) (lf 7600977387255553949740) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 100615985488019) (lf 3260685) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711688377) (lf 963856087935844376) (lf 16711688377) (lf 16711688377)) (node (lf 114912858284177) (lf 9298122882434240004148) (lf 114912858284177) (lf 114912858284177)) (lf 9372026984762366017710)) (node (node (lf 53328528777241) (lf 3244369) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298023808194401697948) (lf 7084333436405832597532) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1007643) (lf 9150512907644345892928) (lf 1007643) (lf 1007643)) (lf 16980549875)) (node (node (lf 15772115117) (lf 98960543219736) (lf 15772115117) (lf 15772115117)) (node (lf 141300197744825) (lf 8265006123018195828766) (lf 141300197744825) (lf 141300197744825)) (node (lf 942181) (lf 9298167937122211463254) (lf 942181) (lf 942181)) (lf 16980598971)))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1080977167783411779) (lf 1433647) (lf 1433647)) (node (lf 55530505183301) (lf 9150548917749667250206) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1458226) (lf 1876069) (lf 1876069))) (node (node (lf 114359947894920) (lf 116061638510497148659695712) (lf 114359947894920) (lf 114359947894920)) (node (lf 134702859460757) (lf 7527091316375616405520) (lf 134702859460757) (lf 134702859460757)) (node (lf 1695823) (lf 9371783754641110941742) (lf 1695823) (lf 1695823)) (lf 139104127639725)) (node (node (lf 10671579275) (lf 3326231) (lf 10671579275) (lf 10671579275)) (node (lf 16845889723) (lf 1008905279020367896) (lf 16845889723) (lf 16845889723)) (node (lf 1761491) (lf 8855355989767643299894) (lf 1761491) (lf 1761491)) (lf 132507192107185)) (node (node (lf 1008894837821505680) (lf 3178861) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 69823216607263) (lf 9298023790048298139676) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369885) (lf 8265069196502723313736) (lf 8389369885) (lf 8389369885)) (lf 140204444672243))) (node (node (node (lf 10134560903) (lf 70927023792191) (lf 10134560903) (lf 10134560903)) (node (lf 11879702673) (lf 6641530507245635469328) (lf 11879702673) (lf 11879702673)) (node (lf 13893181575) (lf 7527055302971760164908) (lf 13893181575) (lf 13893181575)) (lf 1892455)) (node (node (lf 14161436819) (lf 141304224751809) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091763) (lf 8265042144118633463824) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523155985) (lf 8855364992568851546158) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007367613317292)) (node (node (lf 121508719763613) (lf 3309875) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 1080973869248479256) (lf 35738221977629) (lf 35738221977629)) (node (lf 1761367) (lf 9298276005921082507318) (lf 1761367) (lf 1761367)) (lf 9445818464107209818288)) (node (node (lf 12282355879) (lf 3178869) (lf 12282355879) (lf 12282355879)) (node (lf 140200551866551) (lf 9372062967922403770396) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967038159) (lf 8855365009061525962828) (lf 14967038159) (lf 14967038159)) (lf 9372063017957968363702))) (node (node (node (lf 5167620113) (lf 140204578889919) (lf 5167620113) (lf 5167620113)) (node (lf 92487031301390908245950482) (lf 7895918111459421437968) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15638077641) (lf 9297978762848117375020) (lf 15638077641) (lf 15638077641)) (lf 15638241481)) (node (node (lf 1237015) (lf 3227907) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9298122862643030704144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 101553901350691461298487368) (lf 9298023803242437673012) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 132507192090831)) (node (node (lf 122606352326807) (lf 3506497) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472891) (lf 1144037459110920216) (lf 139101174472891) (lf 139101174472891)) (node (lf 5839069209) (lf 9150666026733141884986) (lf 5839069209) (lf 5839069209)) (lf 9224480056519836713138)) (node (node (lf 1908901) (lf 3416479) (lf 1908901) (lf 1908901)) (node (lf 35738356260913) (lf 8855247890182446678046) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345490593) (lf 9298122896727891165262) (lf 141302345490593) (lf 141302345490593)) (lf 141303956283577))) (node (node (node (lf 5301854215) (lf 70927023808625) (lf 5301854215) (lf 5301854215)) (node (lf 64324987412501) (lf 6862972500923845558288) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315529805) (lf 9298077842039919706156) (lf 7315529805) (lf 7315529805)) (lf 1941613)) (node (node (lf 819742003734659206) (lf 3211535) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064487963) (lf 900806791724777496) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709085556937) (lf 9150666023434607001652) (lf 123709085556937) (lf 123709085556937)) (lf 9372022478413690945710)) (node (node (lf 87045020344130017658339344) (lf 3178841) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1564735) (lf 8264925057125391384604) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 9298122889031309770816) (lf 1810635) (lf 1810635)) (lf 16980582645)) (node (node (lf 102266259734666) (lf 819741998096760862) (lf 102266259734666) (lf 102266259734666)) (node (lf 106115557171361) (lf 9371810767442782191646) (lf 106115557171361) (lf 106115557171361)) (node (lf 942183) (lf 9372026971011221946454) (lf 942183) (lf 942183)) (lf 16846315707))))) (node (node (node (node (node (lf 155653) (lf 70926889558125) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 810742495423397932) (lf 1417261) (lf 1417261)) (node (lf 141300197695649) (lf 9298059819944828796958) (lf 141300197695649) (lf 141300197695649)) (node (lf 876579) (lf 9372026976508780085344) (lf 876579) (lf 876579))) (node (node (lf 1216014783430770704) (lf 70927023611969) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 103915996995749) (lf 7895990169053459496976) (lf 103915996995749) (lf 103915996995749)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (lf 62129722466349)) (node (node (lf 7896026205551422750854) (lf 3178773) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105016045559963) (lf 810742494416699416) (lf 105016045559963) (lf 105016045559963)) (node (lf 132505178579089) (lf 9150422830154240180278) (lf 132505178579089) (lf 132505178579089)) (lf 62129856946225)) (node (node (lf 87046201075363972785569808) (lf 3342681) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 35738356211743) (lf 8855247889082935050268) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 9298239982621621616704) (lf 2056415) (lf 2056415)) (lf 9298276040563618513076))) (node (node (node (lf 565253) (lf 139104664527069) (lf 565253) (lf 565253)) (node (lf 12819226791) (lf 711647907975200784) (lf 12819226791) (lf 12819226791)) (node (lf 11953940561512599404548) (lf 9371954882630858309662) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 1933420) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 141304359002361) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9371765723749927010320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131405666967755) (lf 9298023799943902789678) (lf 131405666967755) (lf 131405666967755)) (lf 139104396091597)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 963870381587218456) (lf 35738222026805) (lf 35738222026805)) (node (lf 14161584277) (lf 8855401025763917086774) (lf 14161584277) (lf 14161584277)) (lf 132507191877809)) (node (node (lf 303139) (lf 3342701) (lf 303139) (lf 303139)) (node (lf 96114251527134608588390430) (lf 9150485866255372320796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810637) (lf 8855401035659521736776) (lf 1810637) (lf 1810637)) (lf 140204444672183))) (node (node (node (lf 9731907719) (lf 115457138711701987074490430) (lf 9731907719) (lf 9731907719)) (node (lf 12953460881) (lf 8264843985735028801552) (lf 12953460881) (lf 12953460881)) (node (lf 117661570236550) (lf 9371729710346070769708) (lf 117661570236550) (lf 117661570236550)) (lf 16577847527)) (node (node (lf 10182728842672787832836) (lf 141303419248833) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 8855355968876922372112) (lf 135802102669463) (lf 135802102669463)) (node (lf 62127843434513) (lf 9371954891426951331886) (lf 62127843434513) (lf 62127843434513)) (lf 69826572574767)) (node (node (lf 990895282853224602) (lf 3309885) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810925) (lf 963883575726948376) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986667543) (lf 9371810782835944980538) (lf 7986667543) (lf 7986667543)) (lf 7852679219)) (node (node (lf 466993) (lf 3342709) (lf 466993) (lf 466993)) (node (lf 140200551833775) (lf 9297933719155262193694) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587295) (lf 8855446073854818779212) (lf 17114587295) (lf 17114587295)) (lf 2039929))) (node (node (node (lf 1206988891270283268) (lf 9445881521099734106334) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 133602945163411) (lf 9371657637358869921808) (lf 133602945163411) (lf 133602945163411)) (node (lf 13893214411) (lf 7896071249239915102252) (lf 13893214411) (lf 13893214411)) (lf 1925227)) (node (node (lf 47832446984199) (lf 3318163) (lf 47832446984199) (lf 47832446984199)) (node (lf 9076653868811560468630) (lf 9150666003643397701648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 101553901350691461164236816) (lf 7896125296833490157620) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507191861423)) (node (node (lf 999903581619609754) (lf 3227973) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100906021021) (lf 8855148809891132719132) (lf 139100906021021) (lf 139100906021021)) (node (lf 8120770585) (lf 8265060184905422045248) (lf 8120770585) (lf 8120770585)) (lf 13724936103172250681396)) (node (node (lf 1908921) (lf 3178881) (lf 1908921) (lf 1908921)) (node (lf 96718788228421268288241712) (lf 7896026205547059920926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942032) (lf 9371954909019137376334) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1153058410315186360)))) (node (node (node (node (lf 548871) (lf 68727329366077) (lf 548871) (lf 548871)) (node (lf 15906250925) (lf 1144009971319988270) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933595545760) (lf 9298077834343338311710) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892581) (lf 9298276037806919712880) (lf 1892581) (lf 1892581))) (node (node (lf 270353) (lf 70926889525345) (lf 270353) (lf 270353)) (node (lf 134702322573477) (lf 9297942718657935556624) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306960629957) (lf 9298276000423524368428) (lf 130306960629957) (lf 130306960629957)) (lf 110016382146554406048989228)) (node (node (lf 3825410071) (lf 3293461) (lf 3825410071) (lf 3825410071)) (node (lf 138001394393267) (lf 819750793317302296) (lf 138001394393267) (lf 138001394393267)) (node (lf 132506252353681) (lf 8855301946572114755638) (lf 132506252353681) (lf 132506252353681)) (lf 70926084186193)) (node (node (lf 106113677910161) (lf 3514795) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956063) (lf 7896026204447548293148) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 9372081002112122585152) (lf 1728667) (lf 1728667)) (lf 66528440148023))) (node (node (node (lf 11074183301) (lf 9445872513900345131196) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731410598) (lf 918813493921251344) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15369576645) (lf 9298275992726942973982) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 2097280) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403094675) (lf 141304358969569) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 7527136352371890192400) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040714443) (lf 8855337970971087274030) (lf 16040714443) (lf 16040714443)) (lf 139104127590573)) (node (node (lf 4093878293) (lf 3260711) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504365) (lf 1135007169977434136) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443482261) (lf 8855446061760190873654) (lf 16443482261) (lf 16443482261)) (lf 141303419347121)) (node (node (lf 12148121765) (lf 3260783) (lf 12148121765) (lf 12148121765)) (node (lf 106115691372719) (lf 9150548916650155622428) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 9371954905720602493000) (lf 14832738461) (lf 14832738461)) (lf 140204310421687))) (node (node (node (lf 13490069641) (lf 141304358953199) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 6420178585559972954128) (lf 1466419) (lf 1466419)) (node (lf 1646665) (lf 9297969755648862617644) (lf 1646665) (lf 1646665)) (lf 1892519)) (node (node (lf 10182836931263069331460) (lf 9482770506746634698944) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 100617327796375) (lf 8265069165716397735952) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192781) (lf 9372080992216517935150) (lf 62128917192781) (lf 62128917192781)) (lf 110621361578709332567834702)) (node (node (lf 2214846487) (lf 3244351) (lf 2214846487) (lf 2214846487)) (node (lf 95509714830349899919687724) (lf 1008923970718318616) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14967038103) (lf 8855355991966666555450) (lf 14967038103) (lf 14967038103)) (lf 16443662547)) (node (node (lf 1450151) (lf 3252619) (lf 1450151) (lf 1450151)) (node (lf 9371810785588751548590) (lf 7527055295275178770462) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8657838161) (lf 9298239989218691383372) (lf 8657838161) (lf 8657838161)) (lf 8658034805))) (node (node (node (lf 1207006484530167812) (lf 9445881518900173848766) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 1089973376486105234) (lf 7379472327789397770256) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 13893197963) (lf 9298023798844391161900) (lf 13893197963) (lf 13893197963)) (lf 15906726091)) (node (node (lf 84023517546404981246148614) (lf 3178765) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 9372062961325334003728) (lf 16711622839) (lf 16711622839)) (node (lf 114912858316945) (lf 8265069185507607035956) (lf 114912858316945) (lf 114912858316945)) (lf 140203773452463)) (node (node (lf 18144022470673) (lf 3359055) (lf 18144022470673) (lf 18144022470673)) (node (lf 139100905971885) (lf 7527046286976412385308) (lf 139100905971885) (lf 139100905971885)) (node (lf 1549304248285069336) (lf 7896134310629814681664) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 139104933028083)) (node (node (lf 11745468555) (lf 918813493921603600) (lf 11745468555) (lf 11745468555)) (node (lf 106115691421857) (lf 9150422816960100646942) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214430625952) (lf 9372062995410194464846) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 17114833147)))) (node (node (node (node (lf 1138821) (lf 141304224768189) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 927853678659469347) (lf 130304812916909) (lf 130304812916909)) (node (lf 614467) (lf 9150512888952648220702) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1212436) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817673) (lf 70926621089857) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702591025301) (lf 8264952072126085890064) (lf 134702591025301) (lf 134702591025301)) (node (lf 1062970472298815690) (lf 9371756733043346669614) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104396091627)) (node (node (lf 10537361547) (lf 3227927) (lf 10537361547) (lf 10537361547)) (node (lf 105015911276699) (lf 819754091852234776) (lf 105015911276699) (lf 105015911276699)) (node (lf 8855446076609906966672) (lf 9150485880549023481910) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192107241)) (node (node (lf 123708011454621) (lf 3260771) (lf 123708011454621) (lf 123708011454621)) (node (lf 69823216705567) (lf 7600923335263932383260) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 8855355999663247949896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 113038991888536552793096246))) (node (node (node (lf 73735) (lf 9445872510601273245884) (lf 73735) (lf 73735)) (node (lf 7583703057) (lf 1116971880478343184) (lf 7583703057) (lf 7583703057)) (node (lf 1026932878649892996) (lf 6862972516317008347180) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443547813)) (node (node (lf 12013723795) (lf 141304358772929) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161715) (lf 9298023783451228373008) (lf 65425170161715) (lf 65425170161715)) (node (lf 44535523156041) (lf 9371864819434403758126) (lf 44535523156041) (lf 44535523156041)) (lf 8855504637150434525356)) (node (node (lf 103914386186389) (lf 3195187) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 1008911876090232856) (lf 68723570860077) (lf 68723570860077)) (node (lf 134155184259220) (lf 9150666024534118629430) (lf 134155184259220) (lf 134155184259220)) (lf 9445818464107210014928)) (node (node (lf 1026919682631049348) (lf 3375473) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200686117023) (lf 9371954881531346681884) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321423) (lf 9372062992111659581512) (lf 15101321423) (lf 15101321423)) (lf 140204310192311))) (node (node (node (lf 1946296325) (lf 141304358887615) (lf 1946296325) (lf 1946296325)) (node (lf 32439284424723) (lf 7379409277394614468624) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027399365) (lf 7896026213243641315372) (lf 14027399365) (lf 14027399365)) (lf 15638257865)) (node (node (lf 12147990677) (lf 3187075) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322663) (lf 9371873810140984098832) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750363153) (lf 7896044232040197341236) (lf 53331750363153) (lf 53331750363153)) (lf 110621361578709332299202606)) (node (node (lf 88521357615255) (lf 3350935) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 1080987063388209176) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8120967255) (lf 9150548933142830039098) (lf 8120967255) (lf 8120967255)) (lf 16577880243)) (node (node (lf 1450149) (lf 3187075) (lf 1450149) (lf 1450149)) (node (lf 9371806279240076607646) (lf 9150368773764572102686) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106390194929471084095471648) (lf 9372081008709192351820) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141303956300009))) (node (node (node (lf 3154370577) (lf 70927023841393) (lf 3154370577) (lf 3154370577)) (node (lf 33538661834773) (lf 9150359758868735950864) (lf 33538661834773) (lf 33538661834773)) (node (lf 5167996997) (lf 8265060173910305767468) (lf 5167996997) (lf 5167996997)) (lf 1958123)) (node (node (lf 118209782145171) (lf 3293453) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 1144000075715018776) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 132506252353743) (lf 8855446060660679245876) (lf 132506252353743) (lf 132506252353743)) (lf 8855513644349823500462)) (node (node (lf 53328528777233) (lf 3260753) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298023808194401632412) (lf 7379481341585722294300) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 104576584825608356753915930) (lf 9298086860234290741312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664576181)) (node (node (lf 12550791307) (lf 113254932439064) (lf 12550791307) (lf 12550791307)) (node (lf 106115691323553) (lf 8855301933377975222302) (lf 106115691323553) (lf 106115691323553)) (node (lf 827459) (lf 9371954913417183887446) (lf 827459) (lf 827459)) (lf 17114816755)))) (node (node (node (node (lf 1204363) (lf 141304224719037) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1008923970718318659) (lf 7449485359) (lf 7449485359)) (node (lf 11953940561512800755778) (lf 9371909846634584522782) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 1540156) (lf 7047258181) (lf 7047258181))) (node (node (lf 114361021636744) (lf 116061638510497148659695680) (lf 114361021636744) (lf 114361021636744)) (node (lf 134702322458773) (lf 7600878292670588829712) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449747535) (lf 7600923345159537033262) (lf 7449747535) (lf 7449747535)) (lf 130307900154029)) (node (node (lf 12550660251) (lf 3490077) (lf 12550660251) (lf 12550660251)) (node (lf 12550824091) (lf 1080962874132037656) (lf 12550824091) (lf 12550824091)) (node (lf 1990867) (lf 9150503894947532996662) (lf 1990867) (lf 1990867)) (lf 141303419363561)) (node (node (lf 1008911880453079196) (lf 3195245) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96111964126363120197550110) (lf 9371810766343270563868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843421) (lf 8855365006862502707272) (lf 1843421) (lf 1843421)) (lf 136905775538391))) (node (node (node (lf 1122439) (lf 70927023726655) (lf 1122439) (lf 1122439)) (node (lf 16174686383) (lf 6862891436130552741904) (lf 16174686383) (lf 16174686383)) (node (lf 15503909065) (lf 7600842279266732589100) (lf 15503909065) (lf 15503909065)) (lf 7986864231)) (node (node (lf 7748434236364146507923) (lf 141304224686305) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8855337954478412857360) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412361) (lf 9150512897748741242926) (lf 53331750412361) (lf 53331750412361)) (lf 1957999)) (node (node (lf 121508719730837) (lf 3326259) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311925) (lf 1117002666804314136) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986667603) (lf 9372062982216054931510) (lf 7986667603) (lf 7986667603)) (lf 9445818464106941382832)) (node (node (lf 11745419399) (lf 3195253) (lf 11745419399) (lf 11745419399)) (node (lf 105015911243935) (lf 6420241643651337650206) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114587351) (lf 9150512914241415659596) (lf 17114587351) (lf 17114587351)) (lf 9372063017957968232630))) (node (node (node (lf 5167751185) (lf 140204310388959) (lf 5167751185) (lf 5167751185)) (node (lf 92487031319405306755432466) (lf 8264852992934283558928) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027399305) (lf 7084387488397454164012) (lf 14027399305) (lf 14027399305)) (lf 16712081641)) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 8855446040869469945872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 101553310987325458780586000) (lf 9371810779537410097204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203907735783)) (node (node (lf 122608365609119) (lf 3522881) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 1117024657037197336) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120885273) (lf 9298239979323086733370) (lf 8120885273) (lf 8120885273)) (lf 2007157)) (node (node (lf 1515697) (lf 3359103) (lf 1515697) (lf 1515697)) (node (lf 35738356260897) (lf 9150395795362336374814) (lf 35738356260897) (lf 35738356260897)) (node (lf 141302345474257) (lf 9371909873022863589454) (lf 141302345474257) (lf 141302345474257)) (lf 1153058410315284712))) (node (node (node (lf 5301985311) (lf 70927023808609) (lf 5301985311) (lf 5301985311)) (node (lf 64325524299797) (lf 7084333429808762830864) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241755205) (lf 8265069181109560524844) (lf 6241755205) (lf 6241755205)) (lf 62129722662989)) (node (node (lf 963857191810515078) (lf 3244303) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 67624059232307) (lf 963857187447488536) (lf 67624059232307) (lf 67624059232307)) (node (lf 132505178579145) (lf 9372026952319524274228) (lf 132505178579145) (lf 132505178579145)) (lf 1974385)) (node (node (lf 87046200935750735069642768) (lf 3211609) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356244535) (lf 9150368772665060474908) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 8855446067257749012544) (lf 2056413) (lf 2056413)) (lf 16712114405)) (node (node (lf 128655344124076) (lf 1144001175226703902) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197728441) (lf 7527172388865490616350) (lf 141300197728441) (lf 141300197728441)) (node (lf 843843) (lf 9298276023513268551766) (lf 843843) (lf 843843)) (lf 16846250171))))) (node (node (node (node (node (lf 286725) (lf 70926889558077) (lf 286725) (lf 286725)) (node (lf 4094009381) (lf 864785690951942188) (lf 4094009381) (lf 4094009381)) (node (lf 141300197630113) (lf 8265060166213724373022) (lf 141300197630113) (lf 141300197630113)) (node (lf 942147) (lf 9298276029010826690656) (lf 942147) (lf 942147))) (node (node (lf 1216014783430770694) (lf 70926889590897) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 103915996995733) (lf 8264925050528321617936) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510062301381) (lf 9150666019036560490540) (lf 121510062301381) (lf 121510062301381)) (lf 68726792233005)) (node (node (lf 18143619768341) (lf 3195157) (lf 18143619768341) (lf 18143619768341)) (node (lf 138001528627387) (lf 819749693805658136) (lf 138001528627387) (lf 138001528627387)) (node (lf 132506252353737) (lf 7527136373262611120182) (lf 132506252353737) (lf 132506252353737)) (lf 70926084202577)) (node (node (lf 88521357631633) (lf 3473755) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823350956087) (lf 9297969746852769595420) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 9372026958916594040896) (lf 1826971) (lf 1826971)) (lf 2023543))) (node (node (node (lf 4630683653) (lf 139104664527037) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 774698303697911824) (lf 16040452263) (lf 16040452263)) (node (lf 13758963909) (lf 9150666011339979096094) (lf 13758963909) (lf 13758963909)) (node (lf 15906709733) (lf 1949806) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422724115) (lf 141304359002353) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 7527109330774125920272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966989007) (lf 9371810776238875213870) (lf 14966989007) (lf 14966989007)) (lf 139104396091565)) (node (node (lf 2214830101) (lf 3293473) (lf 2214830101) (lf 2214830101)) (node (lf 35738222026797) (lf 1008906378532012056) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443400341) (lf 9150548930943806783542) (lf 16443400341) (lf 16443400341)) (lf 141303419347177)) (node (node (lf 319523) (lf 3162479) (lf 319523) (lf 319523)) (node (lf 96114251522628260181950494) (lf 8855355975473992138780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2072797) (lf 8855446071655795523656) (lf 2072797) (lf 2072797)) (lf 136905775440087))) (node (node (node (lf 13490004103) (lf 141304358985975) (lf 13490004103) (lf 13490004103)) (node (lf 16174817457) (lf 9150287701274697891856) (lf 16174817457) (lf 16174817457)) (node (lf 126457663258758) (lf 7084360466799689891884) (lf 126457663258758) (lf 126457663258758)) (lf 1958119)) (node (node (lf 10182836931263069331474) (lf 9482770506747171700960) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 105015642841255) (lf 9150503874056812068880) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750395977) (lf 9298239972726016966702) (lf 53331750395977) (lf 53331750395977)) (lf 69826438324303)) (node (node (lf 990895282651873428) (lf 3326269) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810909) (lf 1008919572671741976) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577650899) (lf 8265042167208377647162) (lf 16577650899) (lf 16577650899)) (lf 7986896947)) (node (node (lf 860217) (lf 3162487) (lf 860217) (lf 860217)) (node (lf 140200551833759) (lf 6715398556030482104350) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 9150593979034708475980) (lf 1843297) (lf 1843297)) (lf 70926621139061))) (node (node (node (lf 1207006483456327684) (lf 9445881521099734106302) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 837769598330101906) (lf 6420241635954756255760) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 15772262603) (lf 8265006130714777223212) (lf 15772262603) (lf 15772262603)) (lf 7449976939)) (node (node (lf 84022336846697872777953286) (lf 3326211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543129) (lf 9298239956233342550032) (lf 4362543129) (lf 4362543129)) (node (lf 114912858317001) (lf 8855355988668131672116) (lf 114912858317001) (lf 114912858317001)) (lf 140203773485263)) (node (node (lf 999903581619609750) (lf 3260741) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557138605) (lf 9371657643955939688476) (lf 106115557138605) (lf 106115557138605)) (node (lf 1549304248956272712) (lf 8855355995265201438784) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 13724918087124272316468)) (node (node (lf 1908873) (lf 3211649) (lf 1908873) (lf 1908873)) (node (lf 96718788228421268288241696) (lf 8264961087021922041886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1013431976714698912) (lf 9150666037728258162766) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1153058410180968632)))) (node (node (node (node (lf 548883) (lf 114852675792889672658419772) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 963869282075697204) (lf 12684992677) (lf 12684992677)) (node (lf 9445602264933595480224) (lf 9371864810638310735902) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925349) (lf 9372063014101892137072) (lf 1925349) (lf 1925349))) (node (node (lf 663569) (lf 70926889525313) (lf 663569) (lf 663569)) (node (lf 134702322573461) (lf 9371729694952907980816) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898132676) (lf 9372062976718496792620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016824881924623630434348)) (node (node (lf 2214797333) (lf 3326229) (lf 2214797333) (lf 2214797333)) (node (lf 12685107355) (lf 927837185984806936) (lf 12685107355) (lf 12685107355)) (node (lf 8855446076609906966728) (lf 9298023804341949300790) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 111225898279995991999184944)) (node (node (lf 123705863954577) (lf 3162467) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576148527) (lf 8264961085922410414108) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056395) (lf 7600977402648716738632) (lf 2056395) (lf 2056395)) (lf 113039213253971786519593046))) (node (node (node (lf 13221666949) (lf 9445872513900345000124) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 927820693310210064) (lf 4362477613) (lf 4362477613)) (node (lf 13490495621) (lf 9372062969021915398174) (lf 13490495621) (lf 13490495621)) (lf 15906676933)) (node (node (lf 12013707411) (lf 141304358969537) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 7896071233846752313360) (lf 65424767508531) (lf 65424767508531)) (node (lf 16040845519) (lf 9371846805035894243374) (lf 16040845519) (lf 16040845519)) (lf 139104127393965)) (node (node (lf 85837127663781805736280084) (lf 3457321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 1008908577555300376) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443285653) (lf 9150593966940080570422) (lf 16443285653) (lf 16443285653)) (lf 132507057660081)) (node (node (lf 15369347237) (lf 3285391) (lf 15369347237) (lf 15369347237)) (node (lf 140200686117047) (lf 8855446047466539712540) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353181) (lf 9150666034429723279432) (lf 16980353181) (lf 16980353181)) (lf 135805995245751))) (node (node (node (lf 900799099506311300) (lf 141304358953183) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284441139) (lf 6715326490739862650896) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416069) (lf 7084369473998944649260) (lf 5436416069) (lf 5436416069)) (lf 8121098345)) (node (node (lf 10537312403) (lf 9482770504547611443392) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 8855364976076177129488) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750395921) (lf 7896026217641687826484) (lf 53331750395921) (lf 53331750395921)) (lf 110621361578709332567834670)) (node (node (lf 34636831121431) (lf 3277119) (lf 34636831121431) (lf 34636831121431)) (node (lf 95509714830349899919687708) (lf 1080981565829988376) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16577650839) (lf 9150503897146556252218) (lf 16577650839) (lf 16577650839)) (lf 16443662515)) (node (node (lf 1515687) (lf 3277175) (lf 1515687) (lf 1515687)) (node (lf 9371810785588751548574) (lf 7895990176750040891422) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510223393) (lf 9372026965513663807564) (lf 6510223393) (lf 6510223393)) (lf 141303956300021))) (node (node (node (lf 2080514055) (lf 9408965512754617893054) (lf 2080514055) (lf 2080514055)) (node (lf 1089973376620322962) (lf 7527046280379342618640) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15772246155) (lf 9371810775139363586092) (lf 15772246155) (lf 15772246155)) (lf 1941739)) (node (node (lf 84023517546408279848181766) (lf 3195149) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526453) (lf 783712100156669976) (lf 12953526453) (lf 12953526453)) (node (lf 123709085573321) (lf 9150512901047276126260) (lf 123709085573321) (lf 123709085573321)) (lf 140203773255855)) (node (node (lf 35736342749209) (lf 3178833) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 9371720694350722990108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 12691900407449786056728) (lf 8265069192104676802624) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 16712114419)) (node (node (lf 15772016813) (lf 927820693310300176) (lf 15772016813) (lf 15772016813)) (node (lf 141300197744829) (lf 7527136360068471586846) (lf 141300197744829) (lf 141300197744829)) (node (lf 843877) (lf 8855446079352376918102) (lf 843877) (lf 843877)) (lf 16980599027)))) (node (node (node (node (lf 1204357) (lf 139105067245805) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 1117004865827602467) (lf 130304812884133) (lf 130304812884133)) (node (lf 680003) (lf 9298086841542593069086) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1228822) (lf 1990891) (lf 1990891))) (node (node (lf 114910844690577) (lf 70926620958785) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915996881045) (lf 9150395787665754980368) (lf 103915996881045) (lf 103915996881045)) (node (lf 1062970472097464516) (lf 7896026214343152943150) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057873101)) (node (node (lf 12550643867) (lf 3277079) (lf 12550643867) (lf 12550643867)) (node (lf 138001528610995) (lf 918833285130780696) (lf 138001528610995) (lf 138001528610995)) (node (lf 8855446076609906933904) (lf 7896125297933001785398) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 141303419363565)) (node (node (lf 123708011454609) (lf 3309923) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638307647519) (lf 8265006121918684200988) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321741) (lf 9150503904843137646664) (lf 6510321741) (lf 6510321741)) (lf 113039213253971785714155574))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 11879702701) (lf 6346382602065745772560) (lf 11879702701) (lf 11879702701)) (node (lf 14430101705) (lf 7084333445201925619756) (lf 14430101705) (lf 14430101705)) (lf 15369543845)) (node (node (lf 14161207443) (lf 141304224751857) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 9371810759746200797200) (lf 65424633258007) (lf 65424633258007)) (node (lf 53331750412365) (lf 7896134300734210031662) (lf 53331750412365) (lf 53331750412365)) (lf 9298240007368015970476)) (node (node (lf 103914654638229) (lf 3227955) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 1144019866924613656) (lf 68723570860061) (lf 68723570860061)) (node (lf 134154513055892) (lf 9298239977124063477814) (lf 134154513055892) (lf 134154513055892)) (lf 9445818464107210014896)) (node (node (lf 1368103) (lf 3482023) (lf 1368103) (lf 1368103)) (node (lf 105015911309487) (lf 9150666010240467468316) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114603743) (lf 7896134317226884448332) (lf 17114603743) (lf 17114603743)) (lf 135805189939383))) (node (node (node (lf 3020038149) (lf 141304358756543) (lf 3020038149) (lf 3020038149)) (node (lf 92484965266054652776169490) (lf 7526983229984559317008) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15638012101) (lf 8264961094718503436332) (lf 15638012101) (lf 15638012101)) (lf 16175145189)) (node (node (lf 12147925125) (lf 3195139) (lf 12147925125) (lf 12147925125)) (node (lf 135802505322647) (lf 8265105194513416765456) (lf 135802505322647) (lf 135802505322647)) (node (lf 62127843385361) (lf 8264979113515059462196) (lf 62127843385361) (lf 62127843385361)) (lf 110621361574202983892762670)) (node (node (lf 105014166282395) (lf 3375425) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187757) (lf 1117015860944044056) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510272537) (lf 8855446063959214129210) (lf 6510272537) (lf 6510272537)) (lf 16846315699)) (node (node (lf 1515685) (lf 3219847) (lf 1515685) (lf 1515685)) (node (lf 1581121) (lf 9297942726354516951070) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 8265105228598277226574) (lf 141302345490641) (lf 141302345490641)) (lf 141303956299961))) (node (node (node (lf 5301854225) (lf 70927023841377) (lf 5301854225) (lf 5301854225)) (node (lf 64325524299827) (lf 9297933711458680799248) (lf 64325524299827) (lf 64325524299827)) (node (lf 59928820162629) (lf 8855355984270085161004) (lf 59928820162629) (lf 59928820162629)) (lf 2056427)) (node (node (lf 100615985488007) (lf 3326221) (lf 100615985488007) (lf 100615985488007)) (node (lf 1531963) (lf 783713199668314136) (lf 1531963) (lf 1531963)) (node (lf 123709085573265) (lf 9150593965840568942644) (lf 123709085573265) (lf 123709085573265)) (lf 9372026984762365821102)) (node (node (lf 35736342700049) (lf 3293521) (lf 35736342700049) (lf 35736342700049)) (node (lf 9298010295745849426076) (lf 7600842270470639566876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1827037) (lf 9371873836529263165504) (lf 1827037) (lf 1827037)) (lf 16443662517)) (node (node (lf 15772115119) (lf 117653516083224) (lf 15772115119) (lf 15772115119)) (node (lf 141300197744817) (lf 9150449838557864919070) (lf 141300197744817) (lf 141300197744817)) (node (lf 827427) (lf 9150666042126304673878) (lf 827427) (lf 827427)) (lf 17114816747)))) (node (node (node (node (lf 80273610948740) (lf 141304224653533) (lf 80273610948740) (lf 80273610948740)) (node (lf 7449600047) (lf 1117015860944044099) (lf 7449600047) (lf 7449600047)) (node (lf 11953832472922519257092) (lf 8855446048566051340318) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 1556542) (lf 7852630117) (lf 7852630117))) (node (node (lf 114361021759633) (lf 116061638510497148659564608) (lf 114361021759633) (lf 114361021759633)) (node (lf 6936804533563976614036) (lf 7896026197850478526480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449862223) (lf 8265006131814288850990) (lf 7449862223) (lf 7449862223)) (lf 139104396091621)) (node (node (lf 12550627475) (lf 3178785) (lf 12550627475) (lf 12550627475)) (node (lf 16845856947) (lf 1116991671687872536) (lf 16845856947) (lf 16845856947)) (node (lf 1728659) (lf 9371864823832450269238) (lf 1728659) (lf 1728659)) (lf 132507192074449)) (node (node (lf 8265006124671624773776) (lf 3244397) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251527134608856891438) (lf 7527172387765978988572) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15101305037) (lf 9150512912042392404040) (lf 15101305037) (lf 15101305037)) (lf 136905775538359))) (node (node (node (lf 11208417415) (lf 69826975227967) (lf 11208417415) (lf 11208417415)) (node (lf 12953460909) (lf 7084252365015470014480) (lf 12953460909) (lf 12953460909)) (node (lf 14430052487) (lf 8264925065921484406828) (lf 14430052487) (lf 14430052487)) (lf 16040927463)) (node (node (lf 1220629) (lf 141303956250849) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 7600977371862391160848) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843434569) (lf 9371873826633658515502) (lf 62127843434569) (lf 62127843434569)) (lf 69826572574827)) (node (node (lf 846764701413228692) (lf 3178813) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311917) (lf 1008918473160097816) (lf 68723839311917) (lf 68723839311917)) (node (lf 5839151127) (lf 9372080996614564446262) (lf 5839151127) (lf 5839151127)) (lf 9445818463007429755056)) (node (node (lf 12282290311) (lf 3228021) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866543) (lf 6715389548831227346974) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967038111) (lf 8265105227498765598796) (lf 14967038111) (lf 14967038111)) (lf 9150697582724241866934))) (node (node (node (lf 3020136453) (lf 140204310388927) (lf 3020136453) (lf 3020136453)) (node (lf 92487031319406406267060242) (lf 8855148803294062952464) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114912455598217) (lf 7379562415175108132908) (lf 114912455598217) (lf 114912455598217)) (lf 16175145161)) (node (node (lf 47830836387863) (lf 3260675) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9150593946049359642640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 101553901283135817486237712) (lf 7527172400960118521908) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192058063)) (node (node (lf 105014032031895) (lf 3547567) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916399665309) (lf 1144046255204073496) (lf 103916399665309) (lf 103916399665309)) (node (lf 8120967241) (lf 9372026955618059157562) (lf 8120967241) (lf 8120967241)) (lf 68727597867061)) (node (node (lf 1450121) (lf 3383707) (lf 1450121) (lf 1450121)) (node (lf 70922862583869) (lf 9297969747952281223198) (lf 70922862583869) (lf 70922862583869)) (node (lf 123709890896033) (lf 8855446074954330406990) (lf 123709890896033) (lf 123709890896033)) (lf 9445854497302812360888))) (node (node (node (lf 1215997190170869766) (lf 70927023808577) (lf 1215997190170869766) (lf 1215997190170869766)) (node (lf 103916265447603) (lf 7379481334988652527632) (lf 103916265447603) (lf 103916265447603)) (node (lf 7315497029) (lf 9298086849239174463532) (lf 7315497029) (lf 7315497029)) (lf 62129722662957)) (node (node (lf 963870386419851410) (lf 3260687) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638576115739) (lf 1008893184392282136) (lf 34638576115739) (lf 34638576115739)) (node (lf 114912724066449) (lf 9298276004821570879540) (lf 114912724066449) (lf 114912724066449)) (lf 62129856946281)) (node (node (lf 87046201075363972919820312) (lf 3227993) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356244511) (lf 9297942725255005323292) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 9150593972437638709312) (lf 1810587) (lf 1810587)) (lf 16712114357)) (node (node (lf 128654538801290) (lf 1144001175226966046) (lf 128654538801290) (lf 128654538801290)) (node (lf 106115557105825) (lf 8265042151815214858270) (lf 106115557105825) (lf 106115557105825)) (node (lf 843811) (lf 9372062999808240975958) (lf 843811) (lf 843811)) (lf 9372081034555501134010))))) (node (node (node (node (node (lf 548869) (lf 70926889492541) (lf 548869) (lf 548869)) (node (lf 7315365933) (lf 819750794189783086) (lf 7315365933) (lf 7315365933)) (node (lf 7121298999747529801888) (lf 8855355976573503766558) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 942115) (lf 9372063005305799114848) (lf 942115) (lf 942115))) (node (node (lf 1187857) (lf 70926889590881) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 8855220860888101011472) (lf 134702859460787) (lf 134702859460787)) (node (lf 130306155323589) (lf 9298239971626505338924) (lf 130306155323589) (lf 130306155323589)) (lf 110016824881924623630630988)) (node (node (lf 1677910037) (lf 3227925) (lf 1677910037) (lf 1677910037)) (node (lf 12685107379) (lf 864785690750451736) (lf 12685107379) (lf 12685107379)) (node (lf 123709085524113) (lf 7896071254737473241142) (lf 123709085524113) (lf 123709085524113)) (lf 70926084202545)) (node (node (lf 106113677910173) (lf 3318163) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356146207) (lf 9371756723147742019612) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 9298276011418640646208) (lf 1728715) (lf 1728715)) (lf 69827109511255))) (node (node (node (lf 10000343173) (lf 139104127525053) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 810727101253746704) (lf 16040583343) (lf 16040583343)) (node (lf 125907840344261) (lf 9298239963929923944478) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1998964) (lf 16443580645) (lf 16443580645))) (node (node (lf 3422740499) (lf 141304359002337) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 8264979093723850162192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040730831) (lf 7527172397661583638574) (lf 16040730831) (lf 16040730831)) (lf 132507057627309)) (node (node (lf 33537319477269) (lf 3326241) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026781) (lf 1080963973643681816) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443482309) (lf 9298122883533751631926) (lf 16443482309) (lf 16443482309)) (lf 132507057856721)) (node (node (lf 417827) (lf 3211631) (lf 417827) (lf 417827)) (node (lf 106115691405495) (lf 9150503880653881835548) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810589) (lf 9150593976835685220424) (lf 1810589) (lf 1810589)) (lf 136905775308983))) (node (node (node (lf 9731907717) (lf 141304358985967) (lf 9731907717) (lf 9731907717)) (node (lf 16174686353) (lf 9371648630159615164432) (lf 16174686353) (lf 16174686353)) (node (lf 126458200129670) (lf 7527082324569524437036) (lf 126458200129670) (lf 126458200129670)) (lf 16040911015)) (node (node (lf 10182836929063844724740) (lf 9482770506747171700928) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 9371864802941729341456) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843418185) (lf 9372026949020989390894) (lf 62127843418185) (lf 62127843418185)) (lf 69826438291535)) (node (node (lf 990895282853224596) (lf 3162431) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570745373) (lf 1117005965339246616) (lf 68723570745373) (lf 68723570745373)) (node (lf 14430134423) (lf 8855337977568157040698) (lf 14430134423) (lf 14430134423)) (lf 16577896691)) (node (node (lf 89464347826477860477239304) (lf 3211639) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 140200551768223) (lf 7084333437505344225310) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510338129) (lf 9371954907919625748556) (lf 6510338129) (lf 6510338129)) (lf 8121147509))) (node (node (node (lf 1207006484530069508) (lf 9445881521099733975230) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 1089973376620331187) (lf 6715389541134645952528) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 13758980235) (lf 8855301941074556616748) (lf 13758980235) (lf 13758980235)) (lf 16040960235)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 9372026932528314974224) (lf 12416639157) (lf 12416639157)) (node (lf 123709085573325) (lf 9150503893848021368884) (lf 123709085573325) (lf 123709085573325)) (lf 140203773485231)) (node (node (lf 999903581552459926) (lf 3293509) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472885) (lf 6420241642551826022428) (lf 139101174472885) (lf 139101174472885)) (node (lf 1549291054145536024) (lf 9298077853035035983936) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 13724936101522781798452)) (node (node (lf 8560118009300832780424) (lf 3244417) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 96718788228421268288176160) (lf 8855256897381701435422) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564941984) (lf 9298239990318203011150) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2056315)))) (node (node (node (node (lf 9518817198302440767492) (lf 114852675792889672121417788) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218149) (lf 963870381587324982) (lf 15906218149) (lf 15906218149)) (node (lf 9445602264933327044768) (lf 8265069173412979130398) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1990885) (lf 9372081028500401651824) (lf 1990885) (lf 1990885))) (node (node (lf 5436088337) (lf 70926889394241) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 7600869285471334072336) (lf 103916265447573) (lf 103916265447573)) (node (lf 990906280989769924) (lf 9372080991117006307372) (lf 990906280989769924) (lf 990906280989769924)) (lf 110016824868412175078228012)) (node (node (lf 2080612379) (lf 3162391) (lf 2080612379) (lf 2080612379)) (node (lf 16845873339) (lf 1008901980485435416) (lf 16845873339) (lf 16845873339)) (node (lf 8265082710607389065360) (lf 7527172402059630149686) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 111225898279995991730552880)) (node (node (lf 106113677893777) (lf 3195235) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638576148511) (lf 8855274910680699322396) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 7896125307828606435400) (lf 1663131) (lf 1663131)) (lf 113039213253971786519593014))) (node (node (node (lf 13221798021) (lf 9445872513899808129212) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 963849490866044944) (lf 4362477585) (lf 4362477585)) (node (lf 15369609413) (lf 6641611587432091074604) (lf 15369609413) (lf 15369609413)) (lf 15906676901)) (node (node (lf 14161191059) (lf 141304358904033) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 8265006115321614434320) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071978771065200842) (lf 8855355985369596788782) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9298240007368016167116)) (node (node (lf 88521223397525) (lf 3522857) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723570860085) (lf 1080966172666970136) (lf 68723570860085) (lf 68723570860085)) (node (lf 134155184259268) (lf 9298167919530025418806) (lf 134155184259268) (lf 134155184259268)) (lf 141303419314385)) (node (node (lf 12148056197) (lf 3309935) (lf 12148056197) (lf 12148056197)) (node (lf 106115691307167) (lf 9150593952646429409308) (lf 106115691307167) (lf 106115691307167)) (node (lf 8523604047) (lf 9372026963314640552008) (lf 8523604047) (lf 8523604047)) (lf 140204310323415))) (node (node (node (lf 1269899) (lf 141304358953151) (lf 1269899) (lf 1269899)) (node (lf 30240126951443) (lf 6862900443329807499280) (lf 30240126951443) (lf 30240126951443)) (node (lf 7047028805) (lf 7379517379178834346028) (lf 7047028805) (lf 7047028805)) (lf 16175145191)) (node (node (lf 12147925139) (lf 9482761497348356702400) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418967) (lf 9150512881256066826256) (lf 135801968418967) (lf 135801968418967)) (node (lf 62127843418129) (lf 8264961099116549947444) (lf 62127843418129) (lf 62127843418129)) (lf 110620845065368920025317422)) (node (node (lf 4228128799) (lf 3309887) (lf 4228128799) (lf 4228128799)) (node (lf 95509714830349899919622172) (lf 1117010363385823256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1108007568553951382) (lf 8265069188806141919290) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846348531)) (node (node (lf 1368201) (lf 3309943) (lf 1368201) (lf 1368201)) (node (lf 9371810785588751483038) (lf 8264925058224903012382) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8657838113) (lf 9298276018015710412876) (lf 8657838113) (lf 8657838113)) (lf 136905775554793))) (node (node (node (lf 3154255879) (lf 2105473) (lf 3154255879) (lf 3154255879)) (node (lf 1482805) (lf 7600833256674315042832) (lf 1482805) (lf 1482805)) (node (lf 1053955576194228362) (lf 9298059827641410191404) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16846282987)) (node (node (lf 84023517546408279781031942) (lf 3244301) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622837) (lf 819740897712504856) (lf 16711622837) (lf 16711622837)) (node (lf 132505178595529) (lf 8855401024664405458996) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762366017742)) (node (node (lf 35736342749201) (lf 3211601) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298023808194401697964) (lf 6862972507520915324956) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1549304248956157976) (lf 8855365002464456196160) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 136905641320629)) (node (node (lf 12550774923) (lf 927820693310562320) (lf 12550774923) (lf 12550774923)) (node (lf 106115691389089) (lf 7600923336363444011038) (lf 106115691389089) (lf 106115691389089)) (node (lf 876645) (lf 9150593984532266614870) (lf 876645) (lf 876645)) (lf 16980599019)))) (node (node (node (node (lf 1138823) (lf 139105067180221) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025444) (lf 1080977167783411747) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1613893) (lf 8265105202209998159902) (lf 1613893) (lf 1613893)) (node (lf 133056612319460) (lf 1310752) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 96767761850504) (lf 70926084087873) (lf 96767761850504) (lf 96767761850504)) (node (lf 134702859460773) (lf 6863008529720864587792) (lf 134702859460773) (lf 134702859460773)) (node (lf 1062970472298815684) (lf 8264961095818015064110) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 139104127639757)) (node (node (lf 10671579283) (lf 3293463) (lf 10671579283) (lf 10671579283)) (node (lf 12819325083) (lf 963869282075574296) (lf 12819325083) (lf 12819325083)) (node (lf 8855446076609772716176) (lf 8265060179407863906358) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507192107217)) (node (node (lf 864779649745649808) (lf 3342691) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 69823216672815) (lf 8855301932278463594524) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241755165) (lf 9371864833728054919240) (lf 6241755165) (lf 6241755165)) (lf 113039213249465437307715638))) (node (node (node (lf 319495) (lf 70927023792239) (lf 319495) (lf 319495)) (node (lf 12953460911) (lf 6420169578360718196752) (lf 12953460911) (lf 12953460911)) (node (lf 15503843529) (lf 7379481350381815316524) (lf 15503843529) (lf 15503843529)) (lf 9003074085041038983332)) (node (node (lf 12013756563) (lf 141304224751841) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161687) (lf 7527172381168909221904) (lf 65425170161687) (lf 65425170161687)) (node (lf 62127843434573) (lf 8265069182209072152622) (lf 62127843434573) (lf 62127843434573)) (lf 9298226494919463764140)) (node (node (lf 121506840682645) (lf 3277107) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221977645) (lf 918844280247222296) (lf 35738221977645) (lf 35738221977645)) (node (lf 134155184144532) (lf 9372026953419035902006) (lf 134155184144532) (lf 134155184144532)) (lf 8892402629997261095088)) (node (node (lf 88859811120685952352403462) (lf 3539313) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911309471) (lf 9372026939125384740892) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 8265069198701746569292) (lf 15101321375) (lf 15101321375)) (lf 9372063017957968363734))) (node (node (node (lf 3020136465) (lf 140204578889967) (lf 3020136465) (lf 3020136465)) (node (lf 92487031319406406334308386) (lf 7600770206279531741200) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13490495625) (lf 8855256905078282829868) (lf 13490495625) (lf 13490495625)) (lf 16712016101)) (node (node (lf 810733704834072708) (lf 3219847) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 9150548910053085855760) (lf 135801968320663) (lf 135801968320663)) (node (lf 62128917192721) (lf 8855274923874838855732) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735787)) (node (node (lf 105014166282391) (lf 3408193) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557187741) (lf 1135030259721961496) (lf 106115557187741) (lf 106115557187741)) (node (lf 8120885321) (lf 9150593969139103825978) (lf 8120885321) (lf 8120885321)) (lf 16309182643)) (node (node (lf 1351817) (lf 3391869) (lf 1351817) (lf 1351817)) (node (lf 35738356260921) (lf 9371729702649489375262) (lf 35738356260921) (lf 35738356260921)) (node (lf 123710025113761) (lf 8855401038958056620110) (lf 123710025113761) (lf 123710025113761)) (lf 141303956283625))) (node (node (node (lf 5301985297) (lf 70927023841345) (lf 5301985297) (lf 5301985297)) (node (lf 64324987412517) (lf 6715398548333900709904) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448837) (lf 9150503889449974857772) (lf 5436448837) (lf 5436448837)) (lf 1925323)) (node (node (lf 118209782210711) (lf 3162383) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638710399027) (lf 819741997224149016) (lf 34638710399027) (lf 34638710399027)) (node (lf 132505178595473) (lf 9298167918430513791028) (lf 132505178595473) (lf 132505178595473)) (lf 9372026984762097385646)) (node (node (lf 53328528744465) (lf 3342673) (lf 53328528744465) (lf 53328528744465)) (node (lf 9298023808193998979228) (lf 7895990175650529263644) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810643) (lf 9150548936441364922432) (lf 1810643) (lf 1810643)) (lf 139104933028069)) (node (node (lf 15772115083) (lf 927827290380066844) (lf 15772115083) (lf 15772115083)) (node (lf 141300197744801) (lf 9298023791147809767454) (lf 141300197744801) (lf 141300197744801)) (node (lf 876647) (lf 9298239994716249522262) (lf 876647) (lf 876647)) (lf 17114816699)))) (node (node (node (node (lf 1089541) (lf 141304224653501) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 1144050653250650147) (lf 12819243183) (lf 12819243183)) (node (lf 97926681079912863791333380) (lf 9150593953745941037086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1605700) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845490254913672) (lf 116061638510494949099438144) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 9002857885867424759972) (lf 8264961079325340647440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322920488879407095882) (lf 8855301942174068244526) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 132507057823949)) (node (node (lf 12550627467) (lf 3211553) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 864791188308672536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16309215443) (lf 8265069186607118663734) (lf 16309215443) (lf 16309215443)) (lf 141303419363537)) (node (node (lf 1008911880453079184) (lf 3260781) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96114251527134608856891422) (lf 7600959364060951412764) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 16980386013) (lf 9298086864632337252424) (lf 16980386013) (lf 16980386013)) (lf 140204444672231))) (node (node (node (lf 1237127) (lf 115457138711704186634747966) (lf 1237127) (lf 1237127)) (node (lf 11879686289) (lf 7600761199080276983824) (lf 11879686289) (lf 11879686289)) (node (lf 14430101639) (lf 8855220876281263800364) (lf 14430101639) (lf 14430101639)) (lf 16577798375)) (node (node (lf 29139004497941) (lf 141303956250817) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 7896125277042280857616) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192783) (lf 9371909855430677545006) (lf 62128917192783) (lf 62128917192783)) (lf 69826572574823)) (node (node (lf 990879889489084564) (lf 3244349) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311901) (lf 1080976068271767576) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986733143) (lf 8265006138411358617658) (lf 7986733143) (lf 7986733143)) (lf 1990771)) (node (node (lf 15503646887) (lf 3277173) (lf 15503646887) (lf 15503646887)) (node (lf 140200551866527) (lf 7084324430306089467934) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587343) (lf 8855401037858544992332) (lf 17114587343) (lf 17114587343)) (lf 9372063017957162926262))) (node (node (node (lf 5167751173) (lf 140204310257855) (lf 5167751173) (lf 5167751173)) (node (lf 102816619602099) (lf 9150296708473952649232) (lf 102816619602099) (lf 102816619602099)) (node (lf 1044949476249731208) (lf 7527136367765052981292) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16712016073)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 9298167898639304491024) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 101553901350691461298487312) (lf 8855337974269622157364) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203907735759)) (node (node (lf 855771900802187414) (lf 3178821) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139100906021045) (lf 1144050653250650136) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510157849) (lf 9372062984415078187066) (lf 6510157849) (lf 6510157849)) (lf 13724936103172250681444)) (node (node (lf 1908913) (lf 3408255) (lf 1908913) (lf 1908913)) (node (lf 70922862583841) (lf 7527091324072197799966) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345474209) (lf 9150593980134220103758) (lf 141302345474209) (lf 141302345474209)) (lf 1153058410315284664))) (node (node (node (lf 1216014782356914182) (lf 70927023743073) (lf 1216014782356914182) (lf 1216014782356914182)) (node (lf 101716973740181) (lf 7527055287578597376016) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724082885) (lf 9150548925446248644652) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930637)) (node (node (lf 963870385950048390) (lf 3293455) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559987) (lf 1116979577059786776) (lf 105016045559987) (lf 105016045559987)) (node (lf 132506252353741) (lf 9372062981116543303732) (lf 132506252353741) (lf 132506252353741)) (lf 70926084202605)) (node (node (lf 87046201075363972919820304) (lf 3277145) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956091) (lf 9371729701549977747484) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827027) (lf 9298167925027583557696) (lf 1827027) (lf 1827027)) (lf 16980549861)) (node (node (lf 128655344107658) (lf 783720896249823267) (lf 128655344107658) (lf 128655344107658)) (node (lf 141300197728433) (lf 8855337962174994251806) (lf 141300197728433) (lf 141300197728433)) (node (lf 942187) (lf 9150666047623862812768) (lf 942187) (lf 942187)) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p523793 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x386c103880b04ea3e9c348876109261bec3e1859d0b5223127bac30107da1d0c71084710c3a2664046896d11d619e43248fb304de3dd47d686151f2a385c7b9837106da16a410184930d22118c37d8f589f6726e44b687650ece1f0c3ff88c711921bec2e284e29eeb0c041f68743137226644b688eb0c3a008c70f8649000600047108471011a3eb43af87c30f6e14e47d8898f11ae24447c880eb01de385c2b081491ee63dd426d83cf1d2e109424c84449f6318740038eff0cc6089c0fd86f11f5f080c37d86909f5b1ffc7808fab86de048c10180689f17126c7c54ef78ea619241648ee30f820c4c18a8ef69f5308640fe4fa7844e3d7a7d2ce191f4702b43a9828504d13e8630e86871016386c34582030ffe001c002800305621d0c77f8e1d13260fb446f8f2706e624dc13782f504b53e7e3a387cd0f713e7670d8f9b90163e6613a87669f2f00647a284ad08913e562e6808f09c6136c37d84990ddd3e4e0a88e1c9f23000c00081091f1f052c0724f8d815a0a1413583090616164a7c5c151043a02127c4c937135a264a7c3c42508813e1600180010296023c0728f8509c53cee001800102963cec0728f8592da3dae4e9890e9e77000c000814b011e039426d84e31226126437d88db1ed623ec79d4f838b3a178a7c0c1090b9e15b27bfc62108353df63a087c70f193dee30e89b90ec209bc18882649ef338947bbc2271c393a9e753890e9d771d0475d4f7580060004077814902a238741fb81969ee7048c09a8069040e386a7b8c7010cca1b2a7b7c66d103e08443584e93800a000c7494f6d8d4e1a540fe4f6b8c861bda7b4c9a11ecf261c4794f6580060004084814d01cd3d8e17b8ec29ec3207c20088ca9ebf119423186f89ebb086433986f29eb73c7403f4f598ce61bba7abc5cb1eab1c2c26c4f539ea2388a4c0c8e313013d4633486169e9f245c4c389ce9e9b232c7154f4b8f863d264668e2a9db33b6470e4f47935a25ca7a2c0af0156164a38bc7171c453d0e4b68f4193a623da79fc7c70e8215ac4bc897b11a6235c4e289bb0f1a17b43b24f3d82923cee10c807c9e73214c70e4f2b8c5a388a01fc03f1e553cde4698f3593721d7a799ce1b050a3862798c74f0ea214a42c94f2f8cca1bfc36848ff91fe261c4d74f2d8932126c7108f2b88a61112794c7531c313c9e30e8f229e4b1c7c7104f238d161a1c10187ff06ed3b8e0568ee29e430b243e04f058e7e1d0c7824f1f81ca3c7647d8f1b9396244a78cc9d101d63c5e47389189e0b3c147134f158f8238a2761c00500063b0a789c9b90ecd3c4616083ef07a13c3e314863503cd3c3625685929e17274c4dc4f099392272c4d44f078a46164a761c7431d853c1631886169e0709bc12c4f018ffe200c1b883ed1c553bfe30e8e3c9dfb386477dc0ad050a0bfc1354edd8c863b7227bc4f71c4103b6056875301d93be624c807e9def15142a485929deb1d0430e88d7131e1822779c7cb0ebd3bc61f5828505fe0db2777c00500061d1412e4eed92223bae4ea89329dd302b414282ff04c93b9e47189169dcb02b414280d681a7034c7094ee38ea609b2770c0170cda0c440ff4edf91c623fa76ec85d0df13b6e13a82731cb7396c7134ed98bde17b441a884f0d961c147154ed7814e09cc76ac107018d3b4e34b86169da317bc2f68ecf907a087436a4ecd8ea63b2e33686169d930bdc12b4ec780320aa415b8ec584d21d4c7144ec384ea096a760c23f01353afe4ea88f89d7b14b47134ebb8f8e1e4a74cc0171d313ae6018807d02a23ade01f8e149d6b172c3e485649d5717d42f8837706e609bc17a82ff1d553ace182881706e5032e065800301893ac61fb8e169d5f199c38a86b09d5b052403f4eab84b63862754c8e711c93a9e4e988ea9d4b005c1208e989d47091c04d4ea191a2274c4b64d719d4235c46ef88931ad935c644888971ae13a866f28ddd112a35ba74fc2651c313a6e74d8e249d3b0f4470e4e9b8cce1c5437a403d807a385274cc66d03f93a5e11c804301353a5601080669d270ac412e4e919c320c1c70d4e8f811a0202746c2810516079a745c3dd100a0d2a744c053001d3a1e0118e5908fa3a164b4806b11eb239c47a4e838c561ca440c86b09d0304940614e7f88a6387c2258e591cce39ba73ec5e10802068273dce191cf302b400e4e778cea19dc2c94e758e52388a739c7530c2d39c641d83dd074539be2298e1f0822112c32480231cb2388c7368e270c4238d2736c7470c56185a735c6190c3e39a630b8e678cda388a732c2111c35398e28c854e81db0c4413640e981d2002407647918f2217e43ca4e618ffe1d7c3b1861d04f6397e711881f1c35397604684791c5e396e2968e12805b00b47094e598046395e208847d0c3e107a72ac1070185394e2f685f70d1d39462f885ff0d1d393e15482b51c321d34726c28d015a09a2725c2c70166040a724c7410f8e150c3c84e4788221884722c4770835390e3a9826d059a1d4c136826b057a0a0c0f34e2d8cca1c047164e4184de09d413d8e191c261d4c05686170f6209a271fc433005a14ca71ec1a70e86182271dc30d009e07fa71cc44b083538de01880010c9238d4223854d006a385271ac44b08a6108470f4e338822106a718c2f505ee386416780b304d938be103812b00d138b630f84750d0d) (q (ReplayFast.packedGroup 6 0x271c46988d711d624cc7df4eff9c523bfc7f64ff7843a3e2c0a883a51feb23f47f9c9ad12993fc679b89c49fdf007c7b28e17026a035a7f6ce291c3a3f7c15b85430006000475d8feb939e238c48b8fe382a203ba77fce23000e001406c8eff1c363f8c70c80ad1fd20aa47278e270e821f1c30e8f7b11a6263430486630cca0c447128645044e1be41e583d3040212b41fb811902c13dee4058f7a9fd3388c2a18e2108e2008c1038e1f1fd238943808ebd1d76187440589cd133e1a427f4ce23040e11c43228ebd1d76187440589cd1fb2267e46f899e9fcf0c441354fe39c463bfc70d8543056a3f367e68fdf9c4e3f5e0118fcf8a5a387a7e6cebb1f763e8677589c69dff150c0038005000600041f68eff1c323ba417f8efb05521cfc3a68e271d7618744e389cf11ae238c4c789171f42182277fc0231c3e0fb475e82b50a86001c00180011d760c044e389cf11ae238c4c789171dfe3e8607786650292389411383ce9eeb0c041b84ef78c92008c70f8f7505523e7c7138fa11c363f7c31683251c3a0ac47e743258046387c24584830c923e7c71380050006388477b8e190e8609d47eb8e25064a234c47b893104b60bd4761c001011a126c7e6807f07ee052c70b43258c923e7c71380231c3e120c2458ef71c3238847eb8e250002247419282f51d8624cc46b88f9011a126c040807f030608640a483d0864b008c70f848309163bdc70c85230c92008c70f862d0cda185c3a7891d11d638847cf8e271fae389413a87430916120c002800308e2023424d818307960f347e6821f11f2235c499825b064a1ab40ff8017009e164c2a485c108910c967f18069064a0ccc5598b99030a02727f1c129066a0c9c70b8d7302b612ba7ebc7150cce3f5a7efce1b0552192471084711c46081c4058fdf1c3a0ac470c80ad0ea609a43dc826f0f863f8446988f71fc63f967c58e249fc738743248fbc9fc318744cc89b91ca21d827efc4711c461874103880b1fb2267446d89bd1f323f767ca8e189fb71f0c3af4f99901618743a18f989fb31a3c34886630cca1bec7128fd7844e1bc27d0cf75055219247108fa31c320ac470e83ed1f42084446988f71fa63f567e08e249fa7000438a86670de21bbc10c84991d1d084640f83ed1c4224741084fc1811a3f027e8c74f0cd21ff2108c30104220f341b98149024604d470b808d021217340bd4fa185523e8c70c82b11c3a0fb47cf8e27000e388c7d0899911a6263477f86651c4a0c047e2c22707953e861548f9f1c4e388c30e8e2108e23e5470c8fc51c4a1c04332868b1f42080c2d5849306023f1e232846703fd3f1611383ed05520c041e54f758046387c3248e211eea388c3168483091614b47138fc511a623dc48789311f8e386c7dd8fcf9d9a38627e3cfb11c4a008c70f852d1c4e207c7d6800500060fb477b8e190e86097412c82f504de0dc409a8f911c2d3f162388e211eea388c7d88e25123a25b47e28e1b0bb238740468fc68bb33ec471280231c3e14b4713848b0906148c77b8e191f7624cc46b88f9122202340118e1f0916120c316864903063f34000849b1f22020403f8e17043205241e8866d062e0c6430b85930f3a176446486a31199060e1ea83f71c2e04242e6812903053f36000849b010201fc10c8149079d3f162388e211eea388c7d88e251f8a38740468fcb92da3f1a7e4c7531f193f1e001800109363e2c0a888fb11b6244c07780e50ab2155426d4fc59eea388c7108fc3811a11c471088eb0046387c241848b1dee38641f6881f0a5a389c3a18fbf1266235c47c8fb11c4a3f06000849b010201fc10c814906020f3a7dfc0050006097412c82f504de3eac1b880911f7304d470b4fb18046387c2968e270c5a192400087150cce1bc43778e730432126470c808d010223e446b89331f623eec70d4fb18e2a18b47b74f758046387c71084711eea389475e8f898cca1c0430e8f891c36081c345899911a623dc4988fbb1c323e547d6ce1d1f1700047c54f898c3a001c0028f8911a6263477f86091c321cfc7d64f898c3a24744cc868b0d0e080c02a87ff1f1238747ce8fb9000e001400187431c7a264c46f893704b2097413782f506dd3e762008fb1029a385a7c4c61d000e001400183ed1f2a0c041b78e1904de1d0c71e8f8904b13dd60118e1f1d7a19247108f7511a623dc7ce8e1d1f7b0004046815100fe01f424c82190ce61be27ddc00500061d0c13a82589f733ebc70c4fb79c323ece1648ee89f3b19e41138f5f0b46124a7bac61d0cf2008c70f864901b211c4475891d133226e47ba8e1d1f3a38643a98faf1c36081c40586910d1e1bec33186170de21bbc31a8221095a12ac10b84930afa16a40a8816717853ebe3a98fad815a0a14183826a9f3b18743a18f9d0e86187433c800500063884238808d02a23eb412c825d04de0bd43398fb11f561ffc2d4849308c6119c3778faf03fd3eae7d583709f630f542008e17021217340c04fad800e0004499893711ae237c47c899300fe01f477f84990432198c37c4f75937218743248e2108e202347ca8e190e863dd47ce83ed06021d0c4dc899911d6187400180011f6a09bc7d68fb10ebe3ecc4c74fb58e860014001800104b21d944998fb38ac6155c46b891101d53e5616480ec9eeb26e44cc861d0cf2192423887431eea) (ReplayFast.packedGroup 6 0x386c40285cb0f3633c67698bdd8c2e199c34a8e250e0a38025d6cf8308e238840038e2b0b96389c3e58cfd1c3e18b4245848305523e8c70c82b11c3a404c2c9900302660c0c3cd8ed31c56172c79086170d37199c34d8e250e0a2eb21b2c4711c42001c71585cb1c4e1f2c67e8e1f09160aa432487c10f7e1d4c3a78e1906ca386c416880504ea308c67b8cf10bc616dc0708bdc98470bbc14f81d90fc90d9615486490f821d4c70c87510e9e185430787bf08e238840038e2b0b96389c3e58cfd1c3e0d9475e808d18461f940ef81e50cb6197c04d844115b612b47a8c7051c49308e710808d03b6078404d8a3101be2b521b2c2b11c3a11c471080071c56172c71387cb19fa387c24584831f06164c099830306ca1f3c3568e3a975b320402e8bac86cb0ac470e8e2b0b961ffc79086b106ca1c14439888d1c4a37cc6c086f101c20ebc61143659c06355443b824d1af60d946794f218d4e196c7c0837499fb11347bf896111ae25ec2b280df0add3346324815b1c56389c3e581831c42172c7a88e1b100a33442a48f830046387c3168cfd1a5a34bc3cd8ed299fb1eb43d38ed31c093346713815b1c563d4470d88050c92060c71085cb0046387c316848b19fa1f043df87530e9e386441682751a5e33442f185b305de3fa42204cfd9c4e38ac70d88050c921f2c7108f210f6e1d4c3a78e19105a09d467e82e7053e074c0eb809b011a2ba27a8c64902b638ac71387cb030638842e580231c3e148c31690110a923e0c80b8d2d202a1e6c7a850178046387c31687ad0f4e3d448015011a01e38740118e1f0c5a148c3248e2b1c4e1f2c71085cb20223c843e086150e9e405475e901702a21bec3828be51c4a170437750118046387c29186491c5638843db86150e9e4042790c79d1e41403e0118e1f0a4638ac71387cb201e152480990150f4e400a809c305102e3f42807c0231c3e148c3248e2b1c42404c3e087bf0c2a1d3c80a8ebd201e405e710808d1c56172c54f8d2b0cb63a8c0f087e4a02b008c70f848b0906388471585cb1f06164c6988133171a017462a86ad0d4e34bc4398d2aa027389c0118e1f0c5a148c3248e2b0f96388479086150e9e1e74808d003201a403e37d87051c4a12b4377500d9c42008c70f8e2b0b963af4710808d15ba37fc751803b0096111a801c0231c3e122c2418e211c56172c7c185931c0e04cc5d7805d19061ab43538e0510e637fa790c6491d95060e0c18f211c9e38a43248e4f1c520aa43a387b90e8e14b4295877b20061232790c15b1bef38ac7118e2710061f2c710870b0b963fac6fb8e051e423802805c44d1efe40263af8fef92ca26b44df4f81851e1f92790c65b0e7a076c3f24ebd8b663e1a3e7cdf101be2d5a0c1c15b1c563884711870b0b96000c00081831c3a1f3c71485430f9220e43ca89c5138e273c46988d711c6278c49989171132227c0778803100e0df47138e1b1dde0a647f78871815a38623e7c18302b603647c087470c9214b43e785491f0621c42d4848d08ca1dfc30b48719c4238ac2e58ebd1c563884711870b10e21ccc2328f5f1e4208ec313873c8f9f1d1c32487c10f6e1f443e7900705b214ac3bd848d08ca39ca803c1cf037a117c2234f8182b63e027f4c4550fc93e067158e231c4e200c710870b0b963fac39c8df78b3a178c2c084928e7338ac71387cb1c0a380469782eb0e71060e0ad81831c523fa470d84711c5638842e58e230e1638a42a18df71c4e03642968e1f089a3bec70c8f810b5212342c085871f06153c6d0ce2b1c521f246d08d211bda37bc32e82eb0fc53bee3a68efa9f031f242a187450f2627147f688d307d625e47c08e169bef1f243a08ebb0c3a200c4e288d3133226e44f186910d0e1d8445082030cc6199419b8e251c360c0411381fa8307056c0c180231c3e14b46fb500388ca185a6fbce2b1c42388c38585cb1c4e1f2c4018feb1bee15247c18d2f0f4e38127f5c5a9092616344144df79c56389c3e58d271bf637dc16087398cb61f92399c73903be1cca438cd2b1c02380c3d388711bfd3c863a386169d7b168c24641838c92056c7158e230a723bfc70c80231c3e3af40118e1f0a5a056c18086490a723bfc70c8e270e8638ac71188030f9618740118e1f08e23c843a781831c2e04d41f58feb0b5220a27f5c743000a000c1b98371040609bc7f082591f9b234c49841839f2224640c1875e9e4338840468e2b1c46389c40186490e161edc3e082eb0fca077c0f286290cb6026c57285a310521fbc30b4eff8ea63c8275ece1b1d7a201c30e8fbb04ea1f2c3a18ef792761d840c1c8e71385056e77b8e290a86056c70e82b70046387c801800300023faa0adcef71dfe38a42a18003000238847e682a9056a38640568ee91c36008c70f848309164014712831104da023476187570eaa23dc47d88d311b624744898183079a052407381091c2e05540ad8592a00b089c8004ffd82aa385a7e6c5431f9a38640118e1f1ffa400e75d8ebc9ffb272446d88fb1fa638941888ffc9fa719147e950018c8a1c5433386f09fff27147efc9d312bd3f362a18fdf1f9a386a7fec9c911b623ec7614ffb939624d27efc47107da207c7ef8e19050a0bfc77d83710e9a04d47138e171d7602444e888f51f553f7e40f84711fda3aec7ef4ff98046387a7f6c745138a))) (q (ReplayFast.packedGroup 6 0x173470b8e230bee17b423883f71232334470d880b1aa635de103868e99a311c47118e210b9a385c1fb89190c7217e42fb85ed000e04d47d98e19190633441378f750ffe16a4409900b1c3e148c6a986870d1e1bec38082031c4a0db4377830308c63c326a9c5f90bda33c64ce88db137a1d7a48cc5c50bee17b400180010f86154c2b088cd119203ac37d87ff12321a1c47389a299a338842e68e1707ee388c2fc85f70bda00140018471190609bc3398e250e023c8c4cc899d11a6236c49889bd04ba0bd4780875e990717e42f6800500062eae12c87df9262234c4dc8764821f3f5c08747398c56209414c878282b72eac695410f82b6043c4748e211c56172c06c8e270f961ce46fb87df1c521f6c2a18def0b76153c2c488668fbf38743e585cb106a001c23886490fbe386c40283dd113a278c4f288d311ae24c44b08f631c321d4c63f8e1f0c5a33c263fc44d1efd1f7e70e87df17bb0aa41588fa48fbf19243e585cb11421f7a5d5c7a31bfd1ce60878e2b1c4e1f2c0ad88e91c42172c06c8df70e7238a43ed85431bde16ec2a785770b0e162428f88630c8a199c247862d0c2d23a62da8f828e73056c0878df71c56389c3e58e210b96001c238864910be21647c1873919fa387c291862d0906122c2c9805d1c3620b44028e050f322f7202ece2b10ba38943828e270f96172c099869b0c2e1e646ff8baf0d4e017464147399c562174712870510b2217c71387cb0b9622844748e1b100a1ce42d4882c91d338ac32485cb0046387c291862d0906122c2c981330d36185a450c7990f5634b2087cfd7021d21563a6828d015a39343b5c3b904d514b6056828d1fcd05563e687470532206c3c1410f82b6388406c84711c4e14b4711876b1c52043c15b8e1d10a6212442a80231c3e18b4241848b0cda398c0118e1f056a386405682b71c3a0aa40aa861304da148c189859282ab0adc70e82b51c3202b42a186170eae164c18988a102aa04bc090801719a122867108e170bca0424384c5cd1695043e713876b1c521d040ad88350a861f1c3c689cf11c6245c001800101b203bc4c788a11c4a00040018e290e8220d42a187c70f1a273c471891701d6042408580ef1392236c47d84711c4214b4711810f1f59166620081350335043e70b814910de02f41bc884910aa0fdc63f819b115e22ac4538dfb1bea35dc5d5870907d2166419f810f12b204b4474891a98ff16ac09780231c3e120c783498f90a63e4a450c5bb1cc51dae2388e2102b6389c2968e230c92213c70e876b0d2f0ac470c866d0d2e39ca3b5c15b109e38744258e250c9211c47108e270a5a388c41a876b115e19b434b8e731c323dbc6a98e1a8ed738840ad84710a5a388c427884b1c4a228470e88350cda263c70b8c7f1c361dac3a98e191aa70bdc7fb476b8c921daa668c4af089131fe40f81350802233c353837305ea3fda4c7c003000204240a680e51226236c47d8f8a914319243cc87df8cda1dae30b86978c5a3fe2296c835000e001400180010c3a14b471485430e821f1c3c689c7139e235c471898f122e18243328e2510a6387415b8fe28a5b1874425884f1c4a387438086651f120aa41588e191f46386c40583b58d0e266446988f71f15060e2aa8b2682b7388406c815b1c56060c3ef862b0a5a386c6688e290a861f247278fe90d2e16cc2d8876b114234946fe88371072389470e86450dde1be435386a3076a31fc6fd83331aa52286450876d0c2d22867148e2b0c8219143f18e2505d620dc694476b8cce1a547128705106e37e234bce2b1c521f2431585cb08e21a5c2dc90191be6184c45086a30ed637fc3778f509be738ac71487c92036381c41b8df2a037406c30b48a1800a000c39f874d0f2638644e289c711a6235c47589e312663bbc12c8323065e0cac19688a11bc2130c034501b9c5238ac32086450fc6389417588371a61406633386951c4a1c14801c8371c053fa67158e210b963e0c73186969be7185c6f8c6451c491a5e7158e290f9218ac6f78d211be20bac34b876b0fc6190430b469b8d2a1a6a296c62b1c4238ac2e580d9104a0a646688e290a861f247278df30a5a37bc7038e050f0634b428c8837107221dc30986150a9e389470e8d7d0b720eac37c452d99a238a42a18e2b1c9e37cc4128e210b9603646f885190a9e15d42964f8182122c926f9c59d0bc614b62c0852d091d37c67158df31a4237c443982eb1bda196c3f14cd18c9219b473647df9c42056c71585cb01b2389c3e58cd11c52150c3ed87df1e4215d42bb859d0a9e37ba790ce271c56386c40287db0f9638842e58f211f02160c2d8882d1c093e067138e2b1c3620143ed87cb1c42172c7c1854f1c0a16244164f219c4e38ac70d88050f9638842e58def1bf6178c2c1882c8fbf334471487df1da70aa415b82b51d7b38747748e188fbf056c66887db1c52150c7158e270f96060c71085cb0006000406c8ebb139e238c48b80eb01de04240a48e17026a1f7c28c854f0b62066c70383eb107238723efce211c56172c6928dfd1bde20dc41c859d0bc616cc7128e1d0c8a199c37786f907d61a9c35183b506e51f6e3ed81e30fbd33460ad8e2b1c4e1f2c0c18e210b96001c238864919a20aa467e8e1f09160d94291862d0a923e0c5d68e1b100a3af43dc8e050e9e20b275ece271c56) (q (ReplayFast.packedGroup 6 0x388c7158803021e17e42f687cb0bee1c2c78640539c4e388c0878639003e388406c80530552246470d880b01da16745d885810b1a163c231846710620fdc70e82b11c321d4c73c87b90f8210f445e816702a2300c60a84bd184d0fde405847118420fdc7ee4c218c7217dc2f686870df61c0471282270ce61bc21fbc2750bf217b44ce88db137a1d9a076ce271c46386c40582a9021e18e400f8e2101b203b42bc85810b1a163c231846710620fdc70e82b11c321d4c73c87c1087a059c0a88c03184212ec60a43f79c4e386c40586390bf217dc2f684711f4e0fdc71280ad0ea609a438087b904de3b0a076ce271c46386c40582a9021e18e42fc85f70bda11c40768e1d05623864056875304d21ee413787c30ec226f446d899d1aed03b6711810f1c4211c424985a901da0fde7138e1b1c3209d440585f90bee17b466883f71196232437d8ec38f861a1c3b08e89933a398e4e589bc99a3385c08485cd16ad246602982a91c46043c31c85f70bda38842388fa31c320ac470e83ed1232167473187ff1176124c6418cd09cc7167408782a91f4638641588e1d1c4638845d885810bca04d41f685f70bda11c46a98e250e020c041b982030d16268c7618df591ce24025d8c59d09252466087805305523e8c70c82b11c3a0fb47118e2112322ec43ff85a9092617dc2f684711be92ec609a82a91f4638641588bb11c392466087805305523e8c70c82b11c3a0fb471185f70bda388423889190ffe398c6facd5319a3389438086871332234c47b8fc098ff1c6c71249199c2e042408782a91f4638641588e1d18fe0fb446588c90fa6334424985ab1231334670b8df51c4131fe1f68e230c7238842e28c7f0df61c044658e250b523e7263fce2107da388c2fb85ed08e231fc3ff85a90d0e266446988f70926354c7ea4c7f9c42173470b81350b8a2ec61f688cb11921f4c48cc30106e609047e2873691e717e42f6844d1efe1b1e7f7876480a7389c711810f0c72388448c86c71c36014c2ce8fad11e52eae2fc85ed04ea3eec5d4c93111a63c4a479ce23101618e42fb85ed000e000c0008e2108e21a1c4cc899d11a6236c487893112c63eec63f8e191c3e3e5470e849308ca118c7398427088214e47f140539c4e386c0878ba91756388c40585f90bda001c710847100a61bec46288cb0f860fdc8058e1d1c3e0544610818b15be13542128da880a7388c40585f70bda388423886871342238c47980530246081c046806880a717dc2f686871332234c4878bb100a63e225d4ce271c46386c4058ba9175716a4418858d0925237e46f88fc9753385c0848b568d8f043c48c8e230c7238842388cd10b3a3bdc09a8ba90ffe22ec7d28e230c7217dc2f68007000a000c0008e2108e21a1c4cc88d311a2243c3638f88975324645d48e1d0b3a388c31c8e211f5a2eaa186c30f061a164a5d5c401026a17e4002800308e20c1c13782851c32096449988d711f23f9431c8fbc860f17e42fb83711e4e26644d0830711a6238c70c893111e63efa5d4c59d1c4618e471083ed17561ffc45d8fa51751320e23284630ddd2ea67d98e19026a388c31c85f70bda001c0028003000238842388f030d0e3e244cc88d311a21b1e24984631eb23a247128ba90d8e2eda5d5cfb31c320fb409a8e230bf217b4002800319061bec46387c31eea09bc5d54f038bf217dc2f680050006243c48888d311ae26644998f031e453bde7108e170bca04242a485b30882112c7c28f3b0e023892668c10f1c42334470e8f3708e238847118e1d1ea23a4c2d487ff0c72233477b8e170342021c7c48fad8df63e963808e251f3b3d6423184929f1318e42fc85f70bda000c00086871336267446b88db12de26f427184df08961264220853901d6158c3af48cd8bf217dc2f6890f11a626644dc86870df63f6c4664f51824604d470b8109029a3bdc048891302f6236c4904e939d263cde2008e171dee243c469891d01223e72749c5f90bda001400188c91d261f0c13782851756386277bc003000204240a680e499a3388c08785f90bee17b4002800308e20fb47d98e1919a21ffc2d48f511dee1f0c46686fb0d0e2664469890f1262096412e826f05ea0db41208f370e6e07947c88e171d46068279bcd5309253bde7d98e190c7217e42f68ef704de3cda7a8c5a90ffe388c31c8e2108e204d470b849308ca118c7a886fb0e023d8e3778e249ea317dc2f686871332234c4878f909e6f3cdc7a84ef78bf217b400280031dee0962785cf0b12613d462388cf11fb13cde7d98e19000a000c101836d05ea097479b89309e1b33c43434cd187da388c0878e21119623243e98cd1026a16ac70b8493021237d60488d530e6e091c5184d538c723e9a668c3ed11961bec641cfb31c3217e42fb85ed000a000c2388f7504de096449888d313321a2c101830106e5246671185f70bda000c0008cd11c3a246470d880b190626646a988d30aa6158448780ea9907202c2388d76923338842e68e170b8a388c31c85f90bee17b40008471026a100448c8c831bea3a4c3ff8d530d0e1bec38084d71c4a1bc410c875f02a201f4783cf4113713a4e2fc85f70bda232c1b886fb05ea3c8c18389991c32234c4988e929beb38842e68e17080211946fa8e638b52124a641c26f050a320c70c4df586ee07c41b84cd19c42) (ReplayFast.packedGroup 6 0x38a46fc87b503d20f42193ce2b07c2385c1ee8e1d0b6a176434d8327077e0ef45ec8bff17a20ce434b8b631822064403b8a5c864f1d4c0c487af17060c9c66b47af86460ce45c7475397b20c8c5f4469b8b6a38ac1f08e1707ba387434d87530bc61f242838e29103e0ef442983231636156c30b87af19dd214e59786170ab61ebc6a8481f903e2a1c03d8acc903f01d40398cb88ea7337c19183391a8e2e841de8191195601cc55d469b829216d471583dd1c3a1a5c66f83230c2e351c37483b910c634443d780fd1c2a036c59c469789da178a2eccb5b0d2e36b2267ce2b1c360f8470b83dd1c3a220444985d9099e33846d983230672185c2da8d4917460efc1dc83bd03223004689866d8c5a036c374866d1c29133e71588931102386c1f08e170d2e33fc19183391abe2ee40c48191185a2bac2678e2109da07a431646979c560f7470e85b50bc613b4283869719da2a5434d807517b51a6e1e3807719211a5e2da8e2b07c2385c1ee8e1d06460ce434b869b077e0ef46098a5f00ee2f4a34dcb9103122faa34bc1490c5a0f0c1de8d0301b6185c70a86eb0cdb03f43d788628c5b18b4567807b151118b6039807519751766715889311020f7470e8b3b163a2d7c19185b50bc62cc42768507077e2d1c519807515fd03f607e80190201147e17a81fe87db24c44e9893c86cb00d47c7432590ea21cc6d242859c22381c4458e0c84230acc3c7413587660eb407c410f804e00e4026405d816e02e42c9405380a63f5c02e40ad8e9a185a02ec10f1c420364713805d1c52150c3e380ad1c561f6c2e581351c363c84402859d0b52381209ace21021e389c02e80ad1c56172c3ed8e290c76389433387c70a8618e406c8ed30046387c316813511d237bc2dd854f0a3e185a09ac0231c3e18b47108e2b0b961f6c3338e271c521f1c09a84ad0dde1a9c35182111c3a20e470385b11bf9084625686ef0df61be41088e19050a3ba417f83ab06dd08462c1857f1c4238ac2e587db1c4e38a43e3824b201a1d642d88df2826b388471585cb1f0637cc6f7851f0a9d02b6714863b1c4a1f1c31c80ad056e38744299004815b38a42a18003000202b441a8791139e238c48b898f01dd02b638a86670006000480086ef04321264046808111f6236c48980ef02a23dda02ece27021e18e42fc85ed000e388423880ad1c56172c3e5805d1c3620148058e1f0c5a122c3368e731c322eac30b874f105a04d41b288e90f32381209ace211c56172c2a4879b1f06381202ece27015a38ac3e58e210b96043c31c800708e204d41548cfd1f46387c70c862d0906122c29182b11c3a0844474885f10b20172108c4711c42001c71380ad1c56172c3e5813519fa387c291810f0c720d942a48bac826b389c0568e2b0f9638842e5810f0c72008c70f862d026a23a44508eca826b38840878e27015a38ac2e581351c3a3d440118e1f0c5a1f2c31c90110a9215147c190170d3640543a78616826b18e4710900f004623a442f88591c3e18b4241848b0a46017602e8592815b043c31c8e21015a212c4278e251c3a1a5c238881e815b043c31c80071c4211c409a82a90422386c1928e1d05623864056875304d21ee413787c311e6387c3168ecc842304d41548e211f4638641588e1d07da084446988f71fa63f5209ace2108e204d470d88cb1c420c941648e191f7624c4469891d0bb104d67108471026a232e70e8fb11c4a207e0468f8b1e823f2a09ac81f021e17e400280031c420fb47d98e191f62389409a8f7504de096449888d31f8504d609a8e171f823c747c847c191ce24ea029cfd700a51d762b2871b92c20ed64ea897a81db11347e7405587da3872029ce23021e38842388e2700a637dc02a80ed1c350c1e79c8e2481db202c2fc85f70bda03b471487c70e3503b6425884f1c4a387438083b480ab37dc41a8e27021e007c710847100aa38a42a1863b0f8e3b4c712879110a6273c70e88e31196245c07688a711663b947f68e1880ab37dc4278e1d17ba3ebc70c85a31c4237dc4278e1d1c46212c7128701021e17dc2f684710926125c23183b51c4237dc4278e1d1196388c4258e250e02389c08785f90bee17b4002800308e21ffc3ae85c511660c1c13782591262234c4b6899913721a2c02a8fb509c51d767108df7109e38744658e23109638943808e27021e17e42fb85ed000a000c23887c10eba0964498893311a6235c4b68999137224443458fb501da01542a984e2919704d47a885cd1c2d1f067118e211bee212c7128701021e11c43e085390f661e840768d3311623c0a3e0c10f0c723e1a1fbcfcd12bd014e7138e23021e11c40298e290f8e0fdc70d85f90bda202c2fb871b99e235da1fbce271c521f1c711810f0bf217dc2f68e2108e23b4c1fb8e2b0e16200c78643f79c4e388c0878e2108e20fdc70e871b0b3a16ac2d48e928e3738740878e290c7638943e385431c4618e471080d908e21c6c2e28f51092616042c384631906153c37d88c3117a22ec22483071a4a010414282e28e37043c714863b1c4a150c31c8e2101da244c46d88fb1f790fde711810f08e21c6c249859d0b560fda38dce290c76354c71243f787da38a431d8e250a86389c07688cd0ffe3dd446588c9051e1c6c3f040ed8006000407580ef021205242cc8e1680a7014c2388e211c4e)))) (q (q (ReplayFast.packedGroup 6 0x389a6f9ce2b1c4a3abc711437386e6386a1b8c3711c350dbe1b78e1a8d631ac471146b78d6e388a6e4ce1b1d563872352c6a51c451ab63568e228d4f1a9c7114d5989623b02106c20d1c35083e1078e228417082c71142098412386a10ace1b042a388a109ce230426386a3bac7751c4d1dce3b98e26850738641418e1a851338641448e12851b3864709828d1c4d0a1e70d8e27050e38626abce271d1a3862130c2611c3109fe709827f1c310a7e125875b06420a7a152c24b017a0c843ad82a48efb1df4713435f86be386a1b5c36b1c350a9e19080bd0eb60a9a1aec35d1c350a667138e1b0532384a147ce13051e386a14ace1b052a384a1adc35b1c35033e0678e129aa73ff470e43f99c2e0fe470d43ef9c2e0fbc70e4185830a385a6a8ce1b1f72384a2eece210bba385a2f0ce2b1c2e17847104d4d9c3638ac7108e7d1c2d03e607c8e1481f703ec70a4101820238523f0c75b0f0a1f826a4ce291c36390c70c46378eb619e420b863688bf105c258845e9a8f396c70f4d139c3e1d6c71f45158a2a3882219c4331c3d18fe31f8e288c8738943218e288c8f191c7124d119c5238dc71047479c4e1d1c71442cf859e38a2681cf291c5121767148e1d10ba38922a6ce150a9a38a216ace151c3a0b5471443099c360c2470c427d9c3609f470c42bb9c2a0aec70c42c99c5238741648e1885ff386c70c82ff1c3933f67998e1290e321c47094cfb9c3a38547258e188de71bcc71246af8d5e388a1f2c3e51c451ace3598e228a27144c71045118a22388234ac6951c4510962128e1e89d313a471044e789ce3882275c4eb1c4113962728e208a03140471044ff89fe3882281c5031c41122e70f848b1c45121670f84851c41120e70f84831c4511fe710847f1c3d121e70f8e21090e388a244ce2309123882240ce210902388a217c42f1c3d1aa63548e2289fb13f471044938cf212c42494497882e19e42588496891b19e420b84b10919109e2138e1e89f713ec71044f989f2388210bc6790642085a435c86f0d761e141bc886a99f338ec70d4cf59cca388a188ce1906223872180ce1b06023872339c6731c4933be7138e5d1c3d339e7958e1e805300a470f44298852387a218c4311c3d00b60168e1e8c63389c3188e1e99cb38a47188e1499c33f7c4874c01802619cc6004cdf802219042234cd7814603945d580c299a3028c0828c831756031a648c0110c821112322c0110c8a1122641c0a3020a0d92612c63b107a1b3215cc2c50572079a15ec2bd059a079a610c0a504f22fac60fcbb50191300e13c8ba917d5300611081fc97d7069c052874304f20962473c8e712192fa6137827904d10b3e70a82cf1c312f7629c810382063852462c8c51c55235e0d388d697b71dec32b8636976b3f3448143159c320c5470e4bb180263ea25d6c0a3018603ac5d5cf6b120509a61348e18974f00d405181051747052c07342278432089c7c98082974318ec7b84b918b36245a5c7c2bd1c312e0e23a8f548d3f1a7c39e4b639f3e38a25aec013044a07f21bbc3771c352d0608d81fe96770aa43a94b3187be05340be4b2f85a20afc0f34b1d8cca1bfc3434abb8e86029413c87671e16096a543c9d311a11ee63dc8e2887530ea470e477f8caa1dfc34e8636826b387409a8e148f6f1edc714498f89da117a48cc6650dfe201c34447bd8f7a38a2253c4a708bd245e28c853084d709ac70c48f38ef614d2471ce15029203ea46dc10d0acd235e3a2860891a71834305883d10721bbe71286ef1c550eee1dd8e1c81ff03fc70a48cd894e3882465c01303f921f615d82cb03cd0dd61ba8e1a90b338a442c8e1c90a700d400746b98a3214ba29bc5bf0b76110229ac5370aee14d235ac6530cba1bc204ec09d03ba02620a3c04f022a07fa09ec1470afa04f21f2c6b90c1a1ad20e1c3e503860f9a3dfce150ed617040b347bb85520ac4438875284cb0b1c13247af8c22192c115823503fd1c7e3dd86130f7d1bbe38f86ee8e53178428a850f0e5212523b5c5390a861124324c6491c511d4e15882b71d8a386207ec5c30b7603f236ec57b0aea21a432188668d371d343c141f183e2185a34cc113022a0802336c2c904cd18b632e84ef0e6e1b6436e8616877b18b470c43278c3e388c3108e27104a206434c86ad0d4a20544118619064e0ef2316c76b04d10f4607e8e14877b38ac70d83e11c2e0f7470e87810ef21dc431683d11102224c6e88ce7168216d419183390c2e35345d383bf07720ef40c88c090cda346a1e8ce2b0c5a386c6728b3f1b920c8c19c8d4b174a158c1e8462d8c5a372444a8dc28c5b224c44b8dc4864f187c71186211c4e206471588251c360f7470e86990d4a2054411861908321e043bc8771064e1a6c4408893112e381c5aa8cf51b4e185c1918d57077e0ee460f862d1a591a6e70d83dd1c3a176434d889519e62d4c6d28617064635541df83b9183a18b4695469b9c3633e45ad8dad0646185c6ac83bf07723094699862d81b6385421d80fc8bb3133c70688831bfd133e44a887d1c050c9e70d8e2b099e0c9c3168323067217641e88d5d10fa3562316ccf910fa33ea1e8ce2b1c360f8470b818907a117665db887d17690f4670d83271c560f8470b819107a230946d681e90c5a16cc34b43d19c360f7470e83d510fa2d7430b87c90ab6) (q (ReplayFast.packedGroup 6 0x204671588111c4520b6437875b064220b240ace27102a388a411ce231046389a1b1c3631c35206e70d8e2b1036389a413ce1b104e388a412ce1b1c46209471348179c36205c7114e6d9c4e38ac7118e831c4102e605c8e18819b033470940b7816e3862055c0ab1c2502be0578e12816b02d470a40b181623852054ce150152384a059ce15016638621b6c36d1c35058e0b4837902c5057e0b480d906f2057a09fc0bd02d204fa09ec0bd064205a409e42cb9c2a0b2c70c4225844a3892168ce1d05a2385216bce2905ae3852114ce1d045238923ebce2b0fae389a01cc0391c29009e0138e1288b31164710445588aa387a276c4ed1c41141e2838e208a0b1414710445d9c42117470f4e659c46389c7368e288ea31d44714474f8e9e38a23aac7551c311d5e3ab8e188e9b389c3a68e1884c7098c70c46db8db63892389ce250e26388a349c6931c451a8e3518e228e6b21bc35d86790e691cce437867909621aec399473d90de12c433c873c89df13bc71044f389e63882393ce230e4e388238ece250e3a38823bbc7771c4d1a7634e8e228c4f189c71346338c66389a315ce270c56388a355c6ab1c451a863508e228c4b1894711462f8c5e388a31ac6351c3d18a63148e1e9c833904714463d8c7a3892390ce250e4238aa38cce250e32388a110c2211c490c1e1838e2a894738942518e208db31b6471246d78dae389238bce250e2e388222bc4571c3d116e22d8e209c6b38d471044539c3e114c710422384463872730cec71c31393e7098e4f1c4d02ee06c824b017a02ea39bc6790d7612c439b482990de19e43ad8828905721bc190875b0cf220aa373c6e71c491b963728e248ce319c4712466b8cd6388a334c6691c4519be3378e248ccf38943338e229cbf38a473f8e209cbb38847378e2886d30da470d435586aa386a207c86f02d20de420748bf917e38aa460c8c11c550d9e1b38e1a87670ecc70e440990de0de41908408830f061c70b43ad875a38721f8ce1d07e238aa459c8b31c5522b64568e2a86b30d6470d440782d20de41908406881721bc0b483790642102a206c86f06f20c840b4840c8327064c70b43eb9c36385c1f58e1c832b065470b43fb9c560fec70d435786ae386a458c8b11c550ebe1d78e1c880738ac2018e169187230c71548b9917238aa1d8c3b11c39066e0cd8e16833f067c70b419d833a385a0d0c1a11c2d06660cc8e168a2f145c710450d8a1a3882287c50f1c41233e4678e2a909738ac712884b1c51208671588211c352076711881d1c5531fe63f8e2a915322a471548b5916a38aa200ce2b1c2e100470d472f9c561cbc71047259c561c9471147cd9c5638a43e68e26903338ac71188191c4d1f4e71587d31c51213e70e8e2b109e38a238ace2b1c4a1c547114e5b9c563ac470e40559c56015470d4e4b9cbe38aa721ce2b1cea388271fce2b1e4a38921e4c3c91c3915262a48e28909b38ac4268e2890a338ac4288e2490b7389442d8e288a97152c70a41599c2e056470a48619c4a218470e485f9c3a217c71445d79c2e175c71044a99c4a12a471045d59c5617547104491882e12c433c8490906721bc3ad83210cf220ca417c86f0cf20c844174533817a1d6c29948318cf20c843ad8830892b105c33c8494891f105c258848e831f063c70b41918322385a0c5c18b1c2d025e0b48096813f12c40b4809e813b05a4258809c813312c40b48098813712c404d4e3b89623a8a27ac4f51c4138de2588e96812738840498e1689e313c4710450b8a163882284c5091c410f361e68e1c87a70f4c70e4143864205a40a14145817a0c840a24141864202f40b481408eb31e14125875b0eb10c7e1bc832104960c7a374c6e91c491b7e36f8e24895712ac71246ed8dda3892371c6e31c4912b62568e24895f1aec25884ae919b233471244a189423882252c4a51c4109b61368e1884cf099c70c43cf879e3872718ce2b1d36388a378c6f11c491bd637a8e248df31be471246f78dee38926fece991c451de63bc8e268a43389c2908e1e8a63105c05e85308ee31dc4713477b8ef6389a293ce270a4e387a295ce130a56389a06ac0d51c2514a670985291c3d14d63ad8417017a14d2292ce130a4a389a291ce130a46387a297c75b082e14ba216c42d1c3d1e063c08e26885710ac70f471f8e3e38a23d9c7b31c511ed63da8e288f5b1eb4714479d8f3a38a23d1c7a31c511eae3d58e28858738a41618e148f631ec471442dd8f0a0364125837905b90f161e28e1c971f2e3c71440f581ea385216dc78506f2092c16d42df8f0a036412582de85c703641bc878504960b8a12fc25f1c310e9e1d38e1c87730ee470e42c19c520b0470e42bf9c3a0afc70a42c79c3a38541638e18876f0edc70e42c59c3a0b1470c42cd9c520b3470c42d39c520b4c70e43c1878238721e1c3c31c3903ce0798e1487570eac70e48c7918e38aa6fcce611c550b861bc878501b20b8216cc0d906f2092c16c429d84960c8405e829c854702f43ad824b05450a8612583210eb602f415044059c56101470b43f59c560fd470e47319c561cc4710472b9c561cac7114df79d4a388a1f9ce1707e638721fece1b07fa385a10fc21f1c391c8e71287231c411cb6711872d1c41025670b80951c410ffe71583ff1c35035e06b8e129193232471547838f06) (ReplayFast.packedGroup 6 0x41c5ae842509f214c429a88f30afe161c28e87791d8a123407d88ab0f9a37cc0ab883d18d93bee2d285330ef138ae17a83ce9c53318445284449c4f024404e8a689c4b16c42db80fa9c4317040cd4e1d91aa003a70cce3f0a291bde32484408deb1bdc30886f49c2f319c62f8c6b0cfe0f92709c85102c60c1a600c8331aa12d7675b8b5d160e04247098c691802178445e8c671c2e2efc06e8c63087e10f463084bd18b9385e0c68e15811a29a2709c5630ab6317421e8c6298032d7475b8b07021230040c8818914d22efc06e807518c610fc6304c019d6e2c1c0838b5d0032004406b859b05de1df43f287db0ca2195c32f865b18ba319c2ac8c63087e16c43d0879b0a321ae463085e318da185c68986c110e6121c337882918d52d766328b5d18c62f6e2aa8b0697230d141bb4b5d98ca10f4597cc5d131f157c58348a58c9619246f884990936263c5ae8a690a12142c6328b2f18d622943f5886510c6170c2dd8bbf18c6110c03d8eb7186a03841e18c4c931f37c424d86490c261844636883d0d9230d44c78a6900ea2efc1dd83c103fe313400d826d01160ad40ab498f8c9237c463688371c861cc441e864b0c9e140c284850b18ba31945c88c6b116a263a5c8cc5f0ffe232423e86110c1610cc009802f005207fc0f3830110161f62597c7ff1be2192c32786110c162d745348503048e142435b8735165e31725aec07700ea30d45df823b04560f1a597c8a9131f157463446db9c7e1b6c43a8c6c90fb261c4b3486f88ee339a3dfc219095e399c23581fc8f77300471242bd9c520af470c46458c8a389215cce1d0572386233cce1910fa385220bc679082e2f6a113c2271c49099670e8e1504ca38623d7cb5d1c4919b63dd8e12877b0ef470e43799c5238743368e1881fb03f470a40d981b20de43df46b58d6a38923bfc4170efd1b7643783790db91aee35d83790f5d043e70a810f1c251a7e70e8b2f1c2912c643784b10d3d234e4698e208eb7105c4c7469b9c4e1a6c70c46b98eb6105c35c462d8cf218b2253ce25082e129a05ec0bd082e2e4248bc0bd082e245a479c0bd082e23ca34bc86f0d2d1bbe3778e208e53385c20b8e2b0e52388270dcfab1c35056e0ad8e28815b38640568e269ce738647398e289def384c7cb8e249b433d14709478590de1e146d04b639c4e2d8c71545999c2e38ac70985991c353b4e70d8ed31c253bc67098e1b1f1a3862774ce131c5238647e48e1a9dcb386c7098e1d1f6e38a2771ce131c3238a47d18e1a9dc3384c70d8e191c4e3bec70e4e239c4a388c8008e2a9dbb3db47114edb9c56386c7b78e228a5b38647098e1d0a5a389a76cce191ef63872766c4b10cf21d6c4378fea9d9738747118e1b202638a2763ce291fa2388a42ace191c26389c42a8e1c91d321bc25888e880bb017470c4ec590de12c47c148a1914238a2761ce291c3a3bfc70c47399c26386c71387391c45308e2588417200d0c361868e1a82ab386c7138e291c26055471543219c263dcc70b40539c2612c402940ed9c2603b4713424b84961d6c190886f18453b067af8e249d7b38a470e8f111c2d3ace7098e191dc638a2758ced91c513abe7158e1b1c463d8470b4e1f9c52384c7988e1e9cf739ec7094eab9db6387a752cf2d1c3d3a8e7ac8e249d373c3c70f4e999c3a38a476e8e249d2f3d747124e939e0a387a746cf231c353a0e7938e1a9cff38747808e1a9cfb385c7098e1d1c323bc470d4e799c36384c77e8e1c9ceb386c75e8e128bd7386470e8ee11c4500fe70a8e21007e387a0b4c16910de12c42f541898312385a0c6c18d1c2d055e70b8e1d02ae3852078c0f11c29178e43784b10bc5179e43781690bcd17a60b4886f096217a2433c86f0f0a0de443345e582d212c42f2416781b20de40b3416182d203640b0416582d203641bc81648bb738842ed8e2a8bbf38ac2ef8e16832f065c70b48af915e38aa453c8a71c55219643786bb06f21e14432486d8d760de43c2886c90d321bc35d837910d1218e43786bb0f0a218a1dfc3bf1c39057670e815d1c29054e70b81531c29212671588491c39211671488451c55211e71588471c49215e71288571c5139be7118e1d1d66386a185ce1b0616386218ec31d1c310c6e18d8e18862738741898e1886330c6470e4317862e3872181ce1d0606386a182ce1d060a386a187c30f1c351b863708e248dd71bac71243c7878e387207bc0f71c291ea63d48e288f431e8471445478a8e38522a7c78501b2153a2a2c5451c510f2e1e58e1c8fcb1d6c43787e48fbb21bc3c2875b0fb91f8e43787850fc522ae4558e2a916f22dc71548bd917a38aa3d2c7a51c511e9e3d38e288f3f1e7c71447db8eb61e1443787da8f371e6c71447998f3238a2726ce191c26393471347498e92389a3a5c74b1c4d1dbe3b78e268edb1db471347d59c521f5471542939c260a4c71342919c360a4471342819c4e0a0470c47d99c4e1f6471547d19c521f4471342979c4e0a5c70d429b9c4e0a6c709428b9c320a2c713402b8056384a017c02f1c3d1cee43786bb09621cea115c6bb06f208aa09bce13026e385a097ce17025e384a099ce130266386a098ce1b0262385a1b0c3611c3504e670d81391c2d04ee709813b1c3503460688e129147228c71548bb917638aa452c8a51c55204e70d88131c55))) (q (ReplayFast.packedGroup 6 0x721f3c4cb1a2a08c623184ae838b1f543e6865f086e10d478a8d290c2a183c3a78d030ea208c40e283e70b66230445b88bd1a0e1b6c1bf838b08c616746808be30236164a1f3cd291a4217341f385c9117e341c1c4837f071632546808be30dc608ec2e08737095e118c0f486b68b93349c7a6840104ea202c66686b10b8f06ac14f43e7917222d46838d2306fe0e2c2658d0117c634542e0811b08c616a42c94231886a139427784530db608b62d2852e838b10dc21a85c9095a217438f8ec31e2a34a432f87470d921f540e28d210b8e17344218e5b13b6341c4ee8955038609d4666829f0356314c11683e905ca2c8a0e2c74710ba34a438f88c1116e22f46838d271a461fa4118883f13b627744aa89b30db616742f283e707d2202c0e2870c8db7348c693860f0c2a25ac68a46c98b961f9469082f10bc6341c2cf88771a4d172621a88a50d9210dc36d89891a4217242e385cb109e396c6838a05095e170474e83cd101e348c26b8a9d160f012c4efc2390135203e4278d29116a08ec69387370fd221044ef89d913ae203c19e81e918a528162318d15099a132c54e8f0d1a45263e4ee89da93131b6c2d984af0af211a423185e31a2a213c45b88bd1e2a349c691860f12d719fc35748a58b9a348443fc5b30bca1fbe2bc84ae8e1f396c74e46db8f7a1c7c69287470f96213a364c65f0cba1c7c6918705109d1a4e175865f0fc91936333866910d1174e05480fe865f2c1c2e9864d18ba08cc2dd849f0ac631a43d087db1e661df43bc8863188a31ac3fb8c5b065e0dba326c5d3046616ec583849f0966112c3268c65140a158463487a10fb610ec3bd87790eda185c6358e170db61fd4431464d8ba6193411985bb093e3a1463084b30bce13e42838a691e762da22e9cb0716ba127c11984b318c6174c2aa855b18ca31a42da859b0bce13e428285071c2e3bfc5b487eb0ef220b46a8464d893e08cc2cd85a70b4a31946358b91110e31a43d087db0ef9127e119849f114e228c6328c690ac22c1a24fc49f18d212cc58385630ac2317463284f90a0a385a24fc233096622a44558e17093e08cc455898e8ba73a142214233846631940bb8b2e8b2b35440d0446193a62634304417789663a146308c6d02ee1b0463384611c8613ec2848b690246112c74384528a17146429944619d0a318463681770d82319c3648c35047619741198c6510ea21ec41b873518d631a4349869d16ba2294224879b0c2d05de1198c6518da12cc230887f10ea21ec6338c6b18d213ec284871714d22da40bb8b070b5a155463185190ef214cc6004461889608cc2598461093f28145834461846612cc7428c6518c231b42d78c5f0b2a118428585d3131227744b5849e8a173a142598e3f0466144c02586f50472025a119ce8518c231b42d784b30a1617842ea87ef09f214142838e1718ce29a45b488b70d8208cc63486f50c9a1c3c4d989dd13b601d45df811102c60f0462688428fdf142c6368e8518c2317479986c11e4a319a285c4b30fde319c27f850b16d216842828a6918da3a146308f37106e3ce42d885e71e77062403a8bbe9e733a1437b4b6994d22da462f4f3789661fbc63385051e673a145ae88799be211123f7cc6d10e631ac43c8c690ef23a1437d8c6118da1b044398c6b0b3e21e463487db0c863d8c3f788290ccd3cc62978d129e43182c3068f6282e705cc0d04f138dd21b9430b4e859e263a146324f139e6231a47908f130966139c2d984ed0b36179c70b8c5d1e6614646318559160d2da602c8b689e671de477d852f1a2618a467387e5105220cc17787f11aa20db2798cf31160d265e4cb86089e432c1c7908c691e6312cc2b0856318ca13b462e4f219e2612cc7428c6509ce22dc70b4e85960e157c2aa8e8518b93c4e25984f318ca13bc5974efd8fea07ea714c3c510d61e8a0bbc177160d31363c48c4c9c4f23b448fc9d5123d2e466358b9116d138562d488c897b71d2c78844b39c522f6c632859d09663c147148bdb18ca2c1c7138b5d1c2a06347898bbf18c6037477e8f289e1f1674782c463091d38a6259847718bd2f6e5838f051e42318425a84c118be3c4c53444b38966317c5ed84251c5112ce5ed8c61097212dc2598a691e1e319a5edcbdb1e42318c58384250ab23172796c52f1cc93cae2df84ae9e5302a407d4bdb98be3c846318bdb18ce385c2658c650b66167c2f18b07116e156c6344bdb9e42318c79485b317b53ca67908c631e522f6e5ed8c6497232e446224f298b36318c2f188bd18d2156c5834f25917a31a42b18b069e4310d462e85b9089a263c583856318d2166c2f188bd116e385c231842f095e124c6f9498f931e3192789cf131c52012c6308f2518ca12fc7908c669e4f261c4d04f259e2638a4025859d0b62178c790842508be196428c852f091e125c23288190d613c8e233848e9e43197422f84249c5331845ae8c5d097a38a463344b18caa12c2789c50118ca2c1c2af8a049e231d242c94f0f98ba3c360258e3a9e0b15546314f0388c6168c2474e85886a318a502cc5d18ca11c450284fd14d205dc0d08123084a008c742841c9e031fac41646db8db61b5c30b4eff820e2d7463185550ab2156c6328c5d18d2197c77e8e171df622dc3bc851d0fb61f9416180fe9dfb318c2aa8c650b36156c634855918ba) (q (ReplayFast.packedGroup 6 0x4b672d80d98b9a04240a58afc817f10dc21c8435017e2e445df87c30836036445588bd116e3c5430a860f0e7e340c0d38183025a09d412c893b12a6270c3b2861d18a504b621a8437177e02fc06c88ab1e2a340c39f860f117a1f0c5c88309025a10e420d802d003a11ac21a8437177e02fc06c88ab1e2a1d443078615118216cc58f815b0a5210942c989b30232047c68e8d0517be0e2c1e6412d886a10dc5df80bf01b222ac78a8d030e7e183c45e87c317222c7c09684ab0612166c77b412d886a10dc05f8b1f17222efc20d80d911563c543078d030e7e185445b88c1117a17143e1815b038a10e4225812d06ba2fac49989d512f615bc08681070ae3055c080435d8b66174c2a0835d0d5e14a438085e51a6e342c69a81c30fd2256c420895d13c10d762d984630b3a3682096c43508720c242e98183025a09bc62280ab0b66042406e8d5106e20ddc0f4821d02ce2f12096c1a7025a0962184c27917d604b649d895313861d9430e8eda81b3106c05f8bbf0faa10d421b8b9102b6071421c812d1a063c542df884b109e22a4456898b0ae203640598107164a2c9c26584251641036607f826904da316c184835d01b2066a2b8c27b0ae20a9c0d889dd9ce6276e23484ae931721c40168959803a165e23584ae825b02fc5df87d50f8610d421b8b91038a10e40d38743030604b413a82591276254c4e1857105420a7c0d58597160a1d8c1a380d315dd165e2aa876318aa034c1a38b8c8ae32c4c2aa8cce825b10d421c8437017e2e440c18743034e2efc3ea87c302b607140968259126624ec4ea895311f2270c2b88df90eca186430e81a7086a10e40c1874304b224e44c3890b0b2e246e01080c68b2f15540838ccf020203fc05a8533054617042bc81ab095e37ca2b8c4990ba6316c20085990b2a0524043803500fd04b620d8457017e10d421b8b9102b6071421c826f04f200b42e9854118b610046a8859901ae1704212811702ce2c2c2aa8d09171a345c0e1859712aa25644ee898b13b6246c0968571109e21046984b0b880216545928b21099638ec593441b817e2efc32f87c3086a10dc5c8815b038a112c310845f00962c2c78a86150c1e340c1fb887704ea106c62f8c5d0801106e20884990b8a22f445b8c6308ea106c4b089d512de023426d4c639e1e1aba62fc59518bb17340478a9e9617212c42788ab18ba08745854c5d839e07741154c5b8b9a3e02585cb0b0aaa325a5dfc435086e02fc5c8815b038a1ef438f86150c1e1d445df884a989b2ea412c4bbf977e313462e855b18b62c9262ecd2d18b7166c2974c4d977e313469688a7115e34cc3808c53884a1aba626c55b164a229c4578c45884a2c9c38086ae9803166c2994bbf8aaa154c5944b918e8e1f343de4b8b84f22fac0108b699272031c5aec98712152cbe4d68035165723740074b1f908a1d3c78a4a299ff60962502c2f5079926ce23584af08f21c544c4ce4b0d5d22062088e4487ef1884208802517d60fdc21041838142029c07f40bf9312056c21b84350b96220478a87bd0cbe26cc0c187e50b4e14ac3be8b8d199e02fc59241838cbe16fc2e5843713661f943bc877b0efa34bc30b8f13199e11a43fa870510d234ac0c1873b18aa0774122834308be0dbc29083030b2526ce2e581db03c2117c2158f130e0a1cec695488182b6172c4c48437086a1d3c3a38d030ea21f2c69688a10cbe1f9469881db03c20bbc178845f199e342413c8275110200b469585290e7612b42558ef70b2604cc06b49898b660f9c0ad480f935a259235fc5c90dbe1ccc0c186b68b931abc23a870b1006372a0c1c6df04821cea0b9c59b0d2d056e0e28437086a13b427284f109de233425285c908a6056c0c18d031e2a1ef442788ad02e614d477141738a6a21c413486bf0aaa034c514817315dd1afe68480d307b606820c1c45302b6060c22586bf0a6a203c13a88770ab62c92407ca9f1a2e01640458d5117191afe229844b0aaa154c43b86bf04ea203c725896b99ea0f92452c7d503cd203e40787bd11462c8433f8b2a901f1d443cc8d1b0cfe14bc4108d388d7f1d0c22986210822112c78a86150c1e1d4436d8665101e229435f8e3d132a26344c389d312ce26e471c867f0ebd229668e852f0cfe208469e48778e86069c31084110eca26e44df89d3135a24c44b2825900061082407c7430c42104413a880b0ec626e44df89d3135a24c44b28fbb0841056e22984590f96056c78a86150c1e1cfc36d86ff0307060c69546db88a6188435787ff0ebe26fc4d689651cb9056e0ad87cb0a6a1b6c6968a9f0fca0bc45928d0902ea22340d08d2f0b5a3c046a846db8f96155444b888b0db61ef469c875104591b6e3f282f1163d056e3e5818302b517263a38f150f7a1f342e488690fea1b6a386c62b0d5d1b6e3bd86168b931f343e186c90dfe056c2e787791a6a223c40383eb1a15071621b8435038a172427684ef119a11646908d2311221bfc44b8d251a0e0bc43f286c99cce39922e4c1c5086a172c69085b307cf166c2f141c5886e10d40e287bd0e3e34943a387510b9222bc1f38d208b930f9c69088a70db61674297842487cf158459141c5886a10e43e681c50b7e213c455884b114622a46908d271a460f9c27284f108a6345454e821d0cfe32541f2853500b22e2c0f580d1019a) (ReplayFast.packedGroup 6 0x104448489ad12ca39ac2104b1b921a254c4e1890313a62694427885d1d621f2c3b24a938822009431080c70842203c48444a7887210d407f435d8002031a06fc65f10963c4c25387e50c61036605f8439086a0364771835d01bd2a1e2e0811902c5227e2e6802d08ee024472384db0b2f17244b0422d8b82165a06fc22d01b202fc21b8439086a2a4c06f8f150f7a16fc427885d0cbe227c22f8a870fca351a543c5cb0e0a076c39d85d307ce2e3244fc65f16362d6c2e58705087210d40ee81e100961cec3f285d3113e04ec6a885e301222b6a44fc0d70a562f62420c99b0b9327544b740df9082213c3cc85bf0e8e183c30a822d017e10e421a85d30f96172c2e485e316aa037c6f745c98b9214a235fc8031c0917262d186bf0cba16942e446bf8b4a1afa420c4350e3e197c3a88437152608b406c843916b62a1c0718b1b0b96076c0f082f108be14a4420801d01ae11ac44f8133095a164a420c4350872174c38f865f086e2a4c11680d9017e21045ecc4351b421a5c25587050e762e366f680df16a52a1e06c8055086a1c7c3ea822d0cbe2d6c3a38a8717b22e342e081490872007405480ab00aa197c24c83bb006a058462288bd047631762ca8c538096026a622c60f0c2a112c76d821f044607fc30e820d07de115c0f34bd981b21b6e02a86da977f16cc2f24b5b8092117c0164a8781b2015421a8751086e2a4c116846b113e12b45ad81190b262a1c5c6c30107952a1e41080550dc62a1a5adc05508d61d441e68e9d06061b8c2c98821150f166c7a6489f88d612bc420c5c10db70c041e6422d81b202fc21b8439086a13b427284ef119a116422984a509422104549889f0036004c54387470ea208b436d80551e9a20842c98119023e0f3236dc71f1636035c09d852e845b114c3a387510e7e183c30a8799109e1f2c36d86ff100608b47054a87886a10dc21c80bf01b2210422c8ee31e2a1ef44278b1b150d2a4e3a788591e29227e21a8439086e02fc06c884108b2227c78a87bd109e2a4c58dc299051e1f92549c435087210dc05f80d91082227c78a884f1dc62a1e27884ed06022a1c6a883eb03412a1e04585cf154e0934549489f88a6104477181a70e8e188444f861508a6104400e80a1015200d40118e5d13d3003c4c5ca8712bd227e0d3801f1c6a257c4e988d1113e22e60538852913f005407f484186ba3b8a06cc437087210d406c8d031c9a21c47598f150f7a09a432f828905de1f9445488a310821394229889f01aa39ea44fc1f703de39cc31b83e4908310d421b80d91a063c543de865f1c9a21c413482ef0fca212c2df84391316117c02485971cf51f3e0a8803507df220404689611d7e01fa1d7c2450e75092e30a85970401036605f88410562036421b84350932092c3de871f0c2a183c39f874f0e8e217472088050f96227c27284ef11721b6c1d783ef0dfe04245ad43af886a10dc06c8499017e2104158824b0e3e1ef439f87470c2a183c7208805113e13c427685bf0f9e0ebc0cf489f8f96217441a85cb0e0a22644f189e713a6272c4d289bd1d621d82125c7cf017e210415880a701b2069c21b84350f86227c1258f15079a1cfc3a382f504ea201412d893b12a6270c3b1424b913e197c3e187cf017e210415880d9086e126422588350b7e21743cc83af164e172c38289e904ea1f9412581db0e762c6c06d8bd893d32c2c37f8807113227a44d689731706351a593c4ed163f13c40cf489f8cbe1f0c05f88410562036421b843509320f5417880e30fca20d442e8799113e2c2c37f8b0b100e226c4f38b139396258c72f4b0b8c5639a244fc7c30896172c382889f13d226b44b984d9136711dc6a347cf817e210415880d9086e10d43e783b30e3e0bc407147cf8b8203640b987ce917311643a188050f961f943de86150c1e1b6c37f882b1c151f3e42080bf056203642e083af006a354c05381a7086e10d445c85cb13662bbc3e784af10ba387c78a47cf8b1a15e46a38805105a1f3a577c8e508be012c0d049b38b9607640f1865f0cba196407187bd10ba18543a387051c820a7c67948e5826e061404684771e0a2b0245cc4530822008c20dc00f11ca254c4b48e5e875f173c1f08109166605de2f484ec81c71c7c78a865f0fca1d1a06cc435086e2e4413a8743017e10e424c844b08361f0c32f87d510820ac44278f150c2a183c4d988b902ee0f3472d810901b21d944dd89d512f615ac07080e315dd036672d88c10c42036422941778432029c13a8743034e12640a483af006a2bbc30e862108a6115c58288fb139624d44de825b0ec6087c194833302ee083c11181e6960b02340414aef843209d43a187651372274c47b80849173213c3ea87c304ea1d0c22581c10796396c08488b90eca26ec4df89d5135a25ec4b2856f0b9a397a45cc8b90cbe1874310845308ae2c124d9c60f0c2a029c32f87c304ea1d0c0d384370872126417a825b126624ec4ea8953134e270c3b287630bda17bc30e86210ffe114c22b8aef03822c144d98e9c960b22fc4608e5b07ea1ac408485cd03ce06ac58c4aef8c1e185410c81e91be61ac437d86ce936717041dd81c11c4612bc23186af0d6e1cac10781e6908310d421c85d2883710d405f84390e3e213c1aec2b10ba50c2608d831e838b3de437841838c1e3c520adce5b0799))))) (q (q (q (ReplayFast.packedGroup 6 0x10d421c8437017602bc02481df03a207640f1865f0cba19643ad88771ce619cc723896112c627544e5896f133a18b4733487790ee0b644278f4900aa396c13a829f0b9a042458c4877855202a416a80fb11ca1edc7a4874f113e054c200827505ee0a7c18f887719a6154c66a489f8932227c63648e58b82212c257857911c91d6e2d98b170bbe1d6c634884a91cb161c297475b8f6e1d442974049815e02ec1548437087210d4225845f1846012458f890d095a212c472875b162f166c2f2475b834e18842ef875b07ee02a407d818901ae14bc137851b10ee1f0c3db48e5886a112c21c80bb015e117c024804b163e0aa41fb81e103ae188463180a905aa03ec63688e515de09d414f88770aa6158458b4aef88021652472c45f009207840eb88e515de035c14f840098db2a1c00e4c63834e1d6a486c2a907ee069c3108c63121931a62978587095d05be0cf85cd02122bf4599816f1461318e0f082d901522fa607d822d00392c7e05d82c9059e18842258b1e8c5b340c24c844b08ea1c043168e2d09b21ffc40585c50b9a100446787a31e9903660428f4112bd02be31080bb0932112c05780d8970716242974b558b7e340c7398f130fea21a2057c44b01760aa43e5887704ea09bc1fb86930b9610dc5aa80af0cba19645c18bd98b6605ca5c1c5cb0f9637fc382870b0cce185c3a887ab0a5e381c2d288731c0902be5ad80d7015e14bc2d1859b08ee37125aac5cb0b4e354423b81691e0a37125a5c08d0b9325842e484dc965b200c58e46d3843a1c1441d86d18da217dc3694b1f89321f3a58dc74f0c2d277675f8932921b0b543adc0a7094d1d4e38285d109c11a5e02a8f48894f1044011888112be274c4688852877f069c4408963139626744b089d512de257c4e9893108ee097412c82f505ee09bc08e86650e0238b434584dd0ffe080c0488d5106e904767338c6281b30b3c3e782c8817f3a4413540bb81b210dc21a83bf0f7a340c05d87470e7e02fc21c801501c61c7c08e87cb109e0ac407f411d889604721dfc0bb01b202fc21b8435094e1d1c5c88f150b7e005400f8439086a1a5c1378269014a09cc12680ff020e1d4c3ad81770b9e2d2c59680e1077e2bf23adc1070cbe012421b83eb121a10b422f875b163d24361f5801f08960efc3bc842d06e22d5409180c28d2f1f0c21c843501fe10dc22580a3020e031c48289d512f615bc2e58b5508a5129e05d801501b210d40718439089603fc0518107152610b208ec6c70859038e13c8d0317d1037e3a182790ec902ee06c80bb0896037c25380a3020e038c54940df81b202ec01284a7014602fc21b84350932112c3a38b911e2a1ef42df87c3020e037c27684e509e22d5406181230efa04742e7819903420ecc158890d0ea5047651880591679037e22585cb0ade25fc4d6897317062c2a05dc437086a037c3a38b910c623c543de85bf017639cc78984690fea21a43be852700ba0ef205dc0d9094e037c21b84350e8e1ef478a85bf08a62e442e58107017e10e4158885d0176149c34b8b4b003a03841168afc8177114c2e581070a421df429380bb0d2e047458c824d1659037e25380bf086e10d406f87c30f961ef438f884f0562340a06fc0d901be038e137827904f6340c748826681bf115422980d9086e10d4071873f0e863c543de80df05de1f5413480b917b1243605b816681bf10d421b80e30e7e3c543de84570e86037c2df84530856277235fc02118d9038e22b8453094e02fc21b8439086a1afc07182b10ea6340c00e8f150f7a11ac2df82ef095e037a071c6bf01b2129c083845508a6028c21b8439086a1264225890d0e3e3c543a8801d08d6038c58d8533171b15d42574b1b8faa3b0c08380a3093200d458d495b92ba256a58dcefb0a66169c2cd8b1b0b9a396c7a6819b03421c540a480870c3a01fc7838764963715bc58c897912f60a8415189d313aa01540d58931137637243b240e3886a10dc78a87510e3e036407185cb03b60bbc5c68b19095a05ca486cb1b12351afe06c84a7020e028c35f891b086a10dc78a8453017e12644868b1b12a60ac44e187650c3218744edce671ce51afe6818751017615f429944a781b2008421a84370d7e3c543a380d908961c7c3e1873f094e02cc13c86c708a6185400d80a1017e10e424c89db0eca1874636857118d20f42636c10d0b9a031c2b783b5876a2412634c149034e1264631825b126624e44ea898711f2242c064808d0256020c67a8fa898c70bd417b8c5f99ea07fa4edc1a7137227044e98987126223dc485825b018e04341e8815702920e3458246c78822009431086c708411afe25380b301b2028405a89db0a6a129c05080b3016a276c06c84350b7e10dc2298c5f0f7a185430785330af212bc42586df0f96172c212859b0b4a1afc3574c5f88aa114c25380b301b2028405a89db04f216fc3cc8bd910961fbe3f7853297b31f940ed82ef171a10ac7894b8d8b961c1439d8c0119e5276e21a85bf086e1d1c3de87d1171a114c22b863101be276c30b4b8d886e10d43a387bd17220f4406c80bf0932112c208802517b204340ab8b8d119a3c4c2e586190c562e0c2cb8420988b272c4b14b8d8b7e2e325eccbd9004a16fc21b844b16aa2e340638157077e09340bb85cf16592f663bd8f12971b21a42bd853096ab) (q (ReplayFast.packedGroup 6 0x2c0c3648e590e161722683c65d0e6e077422f4d0184761cea679c7470f9a213c3db4ce38cce399266ac77d01ad31362d98ec49893272c4b18e32988f26bc5c5c98712e92c663188b158ce6185a581c7470f9a212c3db4a298f9a1eda512c0490e8e10dc585491f904a0f92024c0bb0932112c02484ed09ca13c427788cd08a61044310891f059e0b2401a8151043a008c06c842093e30544084816515e926f611a822a923f114c31084110552112c1fb891f004610844af89d311a224c447b88b905aa087448989011aa1247e3a184530c421044154844b004610844af896312ca274c4e589ad11a224c447b899d137e22e416a821d1226240448581a108fa2cb420048b9834e22e2489c743034e09d4764490b99ea0f943ff8ef31c9524060a7867f8116020a062c02100c902be01a815101c9012605d80c50592247c057804908aa115c21b84350896340c24c803502a2023403f88fb1202272c4a989bd12ee268c1f9861d08f23d5c26d84dd0b8a1bec38084ad0956212c3db87c30cfe202c1038e510ebd19fe42584011e9a2084409805d1d2219cc6a482210de10fce67389da819f048c58c40c5819e244c05780a70e86069c48f80bb05521264225803513e20314046847907e635441908275145223ba1f9c049084a27c405d804908ae02bc48f891308f20b04053867f1ab2026c0e983f3121609d4103829f188d242e30e8743034e0aa4180836d06e609bc3ff8c4c8cff033c4f8808d18d9031630e80a70e860aa45f58279126624e449d89d5130e254c488896f1216270c07280c50ece0524091880b07d619fa4f8c0cf015e029c05d82a91716023402480cf015e029c3a181a7123e115c05d82a9144a048c6a8827504b224dc4d688dd11e2312404680d3162a27c451388531ab2017c5814a258092033c05d891305820b4c2128ce708aa115c0468a251c763564634ce670d6528965108a2b00c2289410a8c6904ea289a64ac3eb1aa2065a067c0af1226012422b8437086a1264225808d019e11e464a842508f2023455f8e3b013636fc11c870110ba334e33986f0992b00d42aa80dd09b628367a1807e819f023405780350092041c0538743034e247c22b80bb055210d424c80cf0246354413a8259126624dc4ea89ad11f22374478807f01ba2834624c47100a60192506c08d014e069c0698ce3141a2a444298d5900be3122067c913123e012422b8c95019e118c25785b30b8206640cd83f30135033e64a804919ce244c48f8457019e38ec6ac809b0d660fcc23484af0b663882067c91f019e16cc2e08198819f02bc083804908aa339c05d8457123e029c48982d3058200d464a8cd3019e023421b8435095e11a430b879d19aa09d4548855b152933561f582150b2a0ddc35981731175334e0468b5b0e86069c154849901ae333463482591266275447c808100fe08640a48e6703f61efc35983a70b66333e71d819e992b0124673808d08aa02bc0838b5b0176244c16082d308ae10dc25684ab0cce24d406b8c69084a14a43598e3b0e2a1f2c2e586930bc62b72634c5c704292ea672d81a09227126405d82a9015e244c053803502a2039448a89ad11fa31a2489c0bb015e247c0248455055212644894a238396076c16c493599ce14a46d0874f1ea5244e0538743034e112c01a8151011a01fc47d89011396254c489893512ee03bc12c825d0aaa333426d801b08f2047248fc0af01761734084809117520b240a68a230146049401080c302f6247c4824a23812210e42258871113e02745114ba9817602bc0488109055212640538ba9121931b623c8a2a9753052c0574b1f90b23b2a486c0351eb60d92078c499011e136a057c04901760aa416a82cf01e224340574b1b9c9637ca057c439086a02bc054875a960b169c29940f181760b3c1548b05015203c4472c021175103c605d82cf160a02a402482c305aa0b5c47280f1016a115422b82a9042a008461081231636074c1fe82a303360ddc2cf85329637026c0cb819917b2100210ac213042a079a582c0bb00920b0c16a82cf05ae239422a8457055210dc21c8435093203ec0a485c102a62c6c5f5893313aa23e458f8b0519ce0874255866719ea185c3a787510b26122c41386b6963f0aa458f801f175304ac6104b1f854217046738ba903ce0074235822d0cce185c3a787510b26122c1058b1e9753083c0d94b1b887210d407d85c1009202ec16182d5059e0b5c4728ce708aa10dc5ad85230a520074235822d16352c7e733801d0d6608b438c4b1b8cce2c6c2c948e5855210e421a84990896239458f80fb08aa333430e8743034e115c5d48c6d13aa24cc4dd8beb04ae1d943b38d510f961ffc2008c94999b09bc13c827516b6325e6a880d698db23e44b781490c3a1d0c2258ba918da24ec4a989c30eca1d9c3e187cb0ffe100423c808d09ba136c37d85c5119d325617a8373041a08240f34c6d8e86069c12c800918d3023403f4ba98c3a1d0c0d382f710162ea412b4b199632354258fc61d0e860aa405480f117d609e4499893b13aa254c4b789c301be1d9c3e5880b080219fc0918b198042308233fc19b032e171404384e10cfe136a472c2a9029e23943ad890d805a02be08680ae91cb173405480f1021a2bf443bc5b3162d1d6e63680fa8c5b16742f240af814a2e2a024c5350896) (ReplayFast.packedGroup 6 0x199c0ab82e30b9a0434092847102f6248449189cb135a241c4b988f10182138403182730df6080c48f4f03886a10dc04682630cce18ac05684ab095a012421c82b31e06012c22b80ff08ee28cc2d18a989e0701241318667086e18ac05682b3086a12ac25684391dee03fc780c52714653bde046845f08ee077c04d8f03153137160258a309847117c6118a3b83c20b6a04cc08d013204940b18a870236044408e8a3a85c702340a48157024a019447588ed13a6275447b896f0106137426d82190df6174418386f085bb0b740e682e2946702c405a8f110c2d0f16412878282ef098c6a382630cce10dc31580ad095a10d402484390932104423b8023011a036405485d301f6349422f8c2303c2012c16d8a33078a0f040ab8e230b9a1f240bb8adc9a4b07440f1865d05b634f25a7c8250d6103663a281a7014e00d415a88b911aa234446e89d513a626b447c88eb126e020403380d904b928ce15f86670cbe1f8c38a8dc48b9314ac2c9451b84de0db2131c435086e012421c84990b921f1c1318a330a362c8c1638e21169d2c8e010808d0f8e112c69b80350146150c083856b12f225ec4e989d5121e23dc4828ba701ce02040638149043209ec17f83eb0791146e67386671646146c30b4b238a6615ec3ac86169467098c02485c90f8e339c22b8667095612b421a8437087228cc30b87550eae023459182c71c42150c56b8e3b1ab210943594b2399ce00b473d808d0f8e199c2e9854316462b5c71d8d590d66122c60cc04f0b252c8e3ed8d289467098c02485c90f8e115422b8667095a10d421c808d113e3884519854315ae026c0e581db05bd28ce05482d1057e28cc54ec15701f528ce04685cd01322b7477b85e4913f02343e385d3056a150c6928a9d0fc2076c04d4263809217243e38ce708aa115c33384ab095a10d421b8439113e306430b87550eae2c8c710826314662d3e2a18107169d28ce15d82cb146603ec0a985931def122c67385a50d6e3336107820b03cd28ce0468099021a28ca591cccd056e150c0838b22999b1f1c69b8c198e820acc13c88e517d633d4499893b13aa254c4e389c301be1d8c2f687ff0f1e20e46f9489f809217243e38ce708ae199c25584ad086a10dc21c844b005a33344388e7b0c2e1d543ab8eff1c42227c78081510a863bdc60c4f0181f614a40a98592913f02340a78099113e297a77fc5d302a20adc2a18be31def04640b34ccd8b9200b421a8437011a01243e38ce708aa1d04333843909320acc75f80a90eb6333458a8ec9122624ec4a989c3084a1d8c3ff88050e2a1aba779c4711d97048c0324ec999ce33d421285230d6e205c3ac4ebf8566029c01a81510a8601fc734cf1d01dd385e137827b05fe3a7a2e4ce170b9239a2750ccfd01ad39a63108667089611dc011808d1102258c4e588ef00ce080c1888e459ef207ea0b0c14b0212058457d4315862a1d541364e418c4211dc011808d110225844b1896513aa272c4d6896f11de26fc26d806500ce1d943af85cb0b9a048c101826f068a1ffc71cc40106ed388632f82eb0fc1385e70b85c90c42199c21a84390932112c23b80230f9e023444080b312be258c4e989cb11ee23bc03280670246080c710812b01f6052404182191c5b3a440fd4e21816603ec0a48083043207f40fd801304be035a70fc405119d385e2e48621086a10e424c844b0f9e34da6f7c12500c934de05980fe8b9318842088667086a10dc02484390932112c2e4847700460234440895f12c225944e989d5135a23444b789bf1172137437d8d3705520fdc0548dc581f634f61e283c10de134de31087c701be174a0b9c1731bdd34ce05480d69a5709e43634d29860e2d567bc8e228d93197c3f081e108bd17260d3862100921d0433384350872126422582b307ee1f3c05480fb029211dc01183ef011a2204004895f12c6274c4e5893111ee23bc12e808300ce036617a8219040607ea05dc1db05b5012621b84350932112c05d80490b9213b427788cd08a61b245aa82cf059200d40a8821d01b239625aac6c90c3e1994154844b034e2d543e68cf3043a1b4c23e8e5912be258c4e989cb134a24c447b8947133a1b5448085f91a460bdc103839d04ae0cec3474d239036348620088ce97b3045418f4b558d9210442258b5505aa008c72c898b931622e25aac6ff043a1b4c6904a259352272c4b18e588b9301243a38437086a172469186311ce611a46948a250f9a3cac3db4a259a5228943808435086e012405d85c905921b4c69186310e66172c5aa8bd91c0534a621b80491a4618c43a38b149a4702ec2e482c9059e12642258d231449349e74881f89a47187c3e74a298b46124a369c747106a20ec51445c9834e01243a380bb086e10d424c844b011a172416a8cf3006a029c36987051a4618c42e58b0b0c2e11e43998469095e15d42d984931b85348e046841108ee008c26e8ea111711b4e67987470896172c58c841108ee008c0078ea109b5172604680490e8e10dc21a84990896172410e86c908f21c0426e896d13a6269436986d10f9a20d43db45c9809217243188747086e2c522e4c08d00921d1c21b84350932112c23b85c90f9a172c26d89711396258c72c8b0a8b931d1c24c87b7106a172410e86c90e02348672c8d158da2257c685c9d31349172623b808d0932))) (q (ReplayFast.packedGroup 6 0x308e2bc853093eb026449d80490cbe19744fa85b30b7e28cc54ece5b1e9128ce38285cb200527d64fa809892771734086808f1276012c43b8a309277023c08685cd08be077c32e809f127616cc5184a2b9cb6067a4c8c5710932012404c883d13220acc01280a508221d140d38439086a112c51580fb0036047412e8933126e27544d689a712ca3b442104a2b8b8227d625785790b0e14c24c8c4110c76199430f8ba111ae26a44e589908f0b3fec4a540bb837202ec11545718ae210d421c83f7015202643c280fa9277023c2e684af0af211a423185e515b61c0438288dd90321c323c2c08f0b9a1704257857908c6179423b86bf813a2b022b8c049086e10e421a85d305c6308a078c0490e8a026431d8439086a112c3e380f104f205cc2b882a91c422fac499893b13aa254c4e3897b13861e3c3c28763106a20dc0ab87ff1cb623242ef80fb016a14ca2b8c04901321f1c0788173087210d4225857104f2029435f41738e8a18ec41e82b30f1e3e845f540f1809203c43e38099087210d4054802d0ba638840b983f70b9a023c4ac85b310a7027456e43f781522a720b9c04901e210d421c80990ba60aa43e387450c7610dc24c883d0f1e27344e389ad13aa26ac4998f711226399c6738ec90c2d03c622580f105520fdc0548049013210e421a80fb0b8208b40b983b7078212bc234820082e708b40a482a907ee18840b943bf99ea07f20b9c2a90e8a12641f78009077d03c60248439086a112c31084110ba6029413c802507ee108415989651a4a26b44848125019102660248437089602640b98d3701e2214c3a68b190146041c2a180350932104423a861f004a10844af896113a62754487896f01d6039c5d38f5705520adc0a48e5b06223852429c17301e2028c08380490a8610d401a81a7056a03ac48a89ad11ba27d4010885292c704c42c940f19a6e10dc078874d163203c469b874d02e602642558435086e1264225841108ea187c012842112c227544b78b150cb2117c025808d0922136c55f8555145503c669b8173013210d421b80490872112c70f8745055203c431884ab095a2c540468eff0a4e28cc5ed815301f503c605281a70932104423a861f004a10844af896112c6274c4ea89cb126225bc477825d04b203c47ab82f504de09cc40d840106e2048c76cc08d00c9387e69b84ab095a10d421b84391c3e3b62783c02100ce38bc101830107d60dca781c7c30f920c1c780ce5b11913bfe0108479024a03c4032896f1def27544764ed98c62149c07f8a33816202d4519866f0b25387e0b980990956012424c844b082211d430f8025084225844ea896f01e23d5c70f82b3011a3bdc248804b1531387e0ab8f79113d34de0b98099086a012421c844b0e8218743e38e1f1a6e00d42a18107014615ac4bc897b13a6275448789bb01d6039c5d387650ebe0aa415b814904f6200c17f83eb060e0f3269bc44b086a10e402481730132187470f87c71a6e388429a845708f202342128ac51ab2026c63b8239040e19cc7164d37889610d421c804902e6026430e8e1f1a6d3a862128ac49c3f1f1c06f89b91376274c4ea893112f62fac15482b505661e142b84e1587921bb41e647858b9a04342b7475b8b56124a0b9c1730132112c0468d4708f2126472c802312c2258c4ea89cb12de23bc7ab80f100ce0c8410182070532206c71c40f18b9a03c20b9c099095612b421a8437009210e424c844b0e821f1c720845708f202343ad8173055238846fd8e150a861e146e08ad70926167471d809b0b52387a70ac871011a11e407d8f0110e200b406b842b04c22c5247bc8711aa23a820b9c4390896126421a809900921d043e38e41005a1d6c73d8871011a12b477f8e750ba63b6401a854313a623dc040807f043205240a5889f0b961f6c0b9489f860e1c3a3adc09908f2112c24c843500921d043e38e4108aa115c25584ad0872227c1548e211bf61d6c2a182dd0f0a37041838e5b0926167470a475b886a12b402487c7013211e424c843908961d04720845708aa227c7108dfb01521d6c54e4dfb811a173404e8add0c5a2b123adc0a90092126421a8439089602643a087c71c82115c22a889f1c42023423c802d09561d6c07d8dfb1e03061409b8493158937ee054808d005a035c21282e7158a0b6c0e5809a8f0b1f1c38585cb10061e146fd859f0bc502de0b380b7023609b2692c15707a128ee0938178941b1d347264973941a1372131ce9106d905de0478101829601fa04cc435086e012433382630c5602b40bb80a50042026401a82b50a86041c0758915135a23744fa88b8813310d421b808d02ee012413186670c5602b43a284390932112c04c8101055225cc0e781e108ae0b6c6924973886a10e421b84ad0956199c1318177011a026408082a9009218ac05687450932112c51d89731a4b008405281a7082211dc20e895f12c2258c4e989d5139624c44b788ef04b2097426d826f04e60bd42e6882507d6386a51dc435087210dc25684ab0cce098c04c81010c5602b402482e308be25ce07d862b1e010b8e0e881e305b502660bb82630cce10dc31580ad0092126422582e31e0602640e78a3a813310dc024866704c618ac056844b093205dc1718f031a4a12ac256845f0c2e02643a4874b02a6248e293859285c70524010808d014a) (q (ReplayFast.packedGroup 6 0x14d43108741082221c4011842112be25944e989ad138a26fc3c9876505520adc13784f186223a7a1d7c4530c42104431d844b09e219941d78e3c89e3114c31087c70e8210441898437937e26b44b283d3804638d2189c76504ea242a0b0c09908a6104402488cd0c7613bc27284370932112c0b083130e9a1dbc332861f07a60094210895f13a62694767848d81660b1c21cc31104d90f4e332874d0c763934163883d043a289436a4313882218ec18986650c3e235c1d7c995130e259c72c43139cce2c2c3b8870c82c302642298411119a13c42768049086e112c01a854307a61d343b7861f02c2028c08380250842257c4b289d3135a243c48480eb018e0aa415b826f0622099a0b0c099119a126421b804909da114c27883d30ede19943a6863b1c9e21c41468e4d04d60bd40b0883d02a208741d786d482c3012404c8543094a10d418983a7076e058459343d38c7602d44ea88d50822008c45c40b5856a029c3a28543006a24444e380eb01de1e4c08481490f92067c0a88e5a8133012424c844b01320f4c38080b5107a2e844d78479011a261c4ba84dc816b2d4421b80b50e1210d421c804901320f4c24689f5152212641638b2296a302d438484350872026424680b31c812a4631880ac93eb02cc3808469095e15d42e085bf19f6040c41e821d059611e42498cb3045608ec6e64709889612641e980990e0224c2246c09907a6199405a80490c7610dc21c84350932112c01a8543091a115c22a87090f8e2a440518107155a25e44e989a5121e3dc44fa8ba701d6039c41a883d0622396c1548b4b82920f32548c5430e0200b473d846b095e15d423c808d09262afc3f7ce3b1b7d1c262a187010e9a18c40568469095e16cc2e085bf152214b418881070e121fbc41b8e5b079e087c39b8b4c891b1c0423a8d071b7e118c5c6848c926311d45a58e588fdf041c5a843d3816a026402484370932112c3b7893119ce0f4c73386170eae1fbc2ba853287a7112c24c84390092026405a83d3016610d421b876f126239060168e7b045a03ea498c7c70e8239021e9c049013218ec24c803512621d043e383d3107a0adc0a8821d0f1e273447ec9ad11fa02121e9c0490a8624c43e38035016a10e421a849908960f4c0518107155a25e44e9890f01d60aa459143d38092150c4988ec908aa115c3e380b5013210e421a802d10e20074235822d095e16fc1888e67011a0f4c10f809b15ae1f8471082f107990f4e04687c703f60f4c6ac8e2115ad3b2602487c70e8212642258e409d0325a447a80669c570aa407f4709820e1c22667c9d5120a246a56cc8490ff92ab6083856a92e7274c4e24931816a10dc3b74105820a030a3b7c74d16150ebe1d28ff3135502d602480990c76126422581a70e8a02d405382b50ede1994380803508f202341d7890d09ba25cc4b6814913a626944988f7113ea1b3c12e88351cb608647154a91907a054460d493387d6065a3b7c049016a0ad40538745034e026431d8437086a126401a808d01b2115c22a85430ede3aec4e689c7135a275447e89330102096412e821904ea0bd44c8ce670ee733d40fd476f8932029c15a808d121a3afc2a180d90ede20941f58773095e16cc2e085bf199e26423b9c62b011a11a42318d470d6e041c6ac8a2e8edf023458587730b6616fc4c88e3b15aa172c40c8e5b11922b64556876f06762a423b9c08d095e163c2bc8d470ee604ac0a28d59148124360a5810912190366046841108ee008c73380d89c3f1734084856c86070fac098830306e12da60d38b6904b13856139812b0181251e4e989469a6f26b447e808094672f6c58549f58c761c143dfc8370d951dce31584af0f7e163423484630d661adc30b8819104a1dcc41b873b10c609cc11d8c9291db1fdc436457187d60f3a1d7c7010e8a18ec41e82b3174226a44d789cb130e27244ba87970f1e154c26c40f1804202ee0868e80816b02d40788049013218ec21b8439086a126422580bb0b6617042df83af0ae21c04046847909ba351c4b6896f0042274c4ea89a511da3dc40328e2f106e20f4091881b1e0d15c622a8457089602342b883f70042264437d8e3b13ea11c426e896f13aa23b4032812302560fac0ce4991946626424fac5710c622c2c733876d0ee21adc120873b1e01264640c8e5b1e990ebe05a80bb0b6617342c2857501e226446a340bb81e202d402480990c7612642258d47017627d40ab83af0cca1c04046847909ba25b44b789d313aa26944768f710d9e38bc41a821907d60c041e743af8896012404c80b508ae03c431884af08c6351c4fa80bb08d215e422a84370932008404683af0b8a178c40c870d0d6e1bec10184e112de27544768c2380c604ac67a43af82ae18c430b876d0ee20ebc35b8e3b04821cec51549f5895e15e42c785cd0bca26460478125013a04fc52140bb813212bc2c680490e8a18ec24c844b107a0acc43680bb174226a44d789cb130e27244ba878f0f2e154c046847909b502ee231846901e202d431884570132012404680bb127738ec6ac86b281770874159883d154602ec5464571843a20f41e880bb19862c442aa8cbe875f0ebc72d8819119d0ebe38287c90b9637fa05ac991013203c42b8893b02ae012421c843513ea117c02580fb016a308c25785b30b7e067c72d83af1465) (ReplayFast.packedGroup 6 0x274280dce431db539d61638e74a0330f541cd414d829a0f7c1d1501790321a6a80ac7cb0ed1402e321900aa023169441647b59a0621c410b8635051209a413587b503e13d962d28830932b081c681812902120f6c0a69015132a11e449e894112863dac47889251eca05f42e29010a02b04a41038d0307b626544a088f1011601a2809ce6700a21206240846ea02305e4043850f08e201aa807c14316c140360a8807ca017199c739500792be1082802c6670e2e3d8a801c20b0f7540067f88eba9ffb3f7c3474ff98c42008c2118969101e23d44df87650ebe0d0c1a2806a9fef1e4c3c682a9106a20dc41e8e5b02ae0c441e64ff386223fb63398f7904013fae49689c69fd318842118fef0ecd3f9e7eb80649fcb20dc3c64fe39fae01aa7efcfd513393f764a289c29fb723d44e14fd98406018a7ebc8ef1fab31142114fd3869e3d9c4a14fd1843a07fc17a839c9f9f339c243843281d3042415b814d1d763d3c0744fcb8e3615aa7e4c26f0ec13f1643886130c7a191c7da82689f8724b43af4fc1860e38fc37a41bf837e01042224fbf8c9211127dec673162a1be47ddc6330c4e3d4a7dcc74d043a14b2640c10919012e0e2d28b8310593ede405875e82cb37c422084450a323adc29785750a9d057e0b2858502bd3ed613f828903cd3ece31287130cc13ec616483111d653ebe4a289a29f5b203c4df8c45133a202c7d5ce510ecd3ea6681887104fe2e3c1344e198bc238627d3c6670c861c544258f629f373e6c44e4fa588ea11347234fa38c1a1be27cfc6670e2a0c1c7b14f9d91363e6e4ae89e6906720cc2bd882a9c630c1c7184f97847208aa7cac5390a863adc2214f9390961bba7c8c22103f93e3e37c823b1ec53e3615e82689bdf02446f74f8b9d2233d473381fe9f1333f405f49d38116274a080c08b02013e1673383111f0e07ec359821f0c5e3e127c3ce670416083c7c2c87106223e0e15c8e9f04da09fc30981e7044608047c0c01703813dfe0458163029e29527bdc80b12cd3dde00b8200807b190c0f38f5305ae00f40e04f75934a25a42104f7390961bc27b7c69f01f127663a1827513b13db672c866510fa23827b0c0a7056a09625d1c10917453d7e2d3852e9ebb14e42e94e1d8e863e6a6dfc7ff1e992cae33286d4964f012c04f49d9900a1d824ebc31d04d9272641e89c893ab185413649d3829e01fa4e5c7ff0ecd272615b879693773bac4dac2b3122526b64038b27132a0f7416349ab8e9a283429682a91b7d264e031899300c926561a7835305ea09bc1354993840611c4359498788ee10724a9c4011d220dc24a8c95312a125164a98944924f254c493400f930e003a492c987124918264d68608930b26b459541a5935a06924bec9ad135523464e588d092c3272c4be49079396241a4aec9cb139124be4ea8e1c925b27544dd492b93aa2582482c9d5120914f64e9853c91b3257446c41c7936a071a494c9d913ad18264c9860891c326543044573930a15ca0e3c92d038d236649781c6834b24ac0d241a39252068a007c8e1001d234646c800e8a7b2344007453b8a76192429c853d0a833adc223453f8a823adc29c853f1eb31924223c44700921122189c74306252436045890c96d302945b44e558146395235dc6bb1be13cce79988ce8f2b18ec3ca4eb19d62217255dc1a7157539fe4058e7e9a23002c68847bf8c761efa74bc0a711ad385e13c8e16965b187459646d3907a1b4a132c0b304c939f66a88e7c9c53170c71448d3906a234a267c893099d391e2088f7e8353087474b41a3834606a2210c41108411076208841c883f104420f4df7847637da12dc1a704b5108e2088422836f113472341a5834a06da12ac1a704a909660d3825884af069c12b425d834e0972788cd031e213c963398f249607190c5814e61856239823d7c6730f5d23ce479842a98c33a146304f118c860b247884f558fee219a7a9c2250442079a7a8c4750c3e009420f4f45808a03ea7a1c64316293cee2ba84929e731bec46248dd8e2a199c46e4f37809e0802799cd831afe22446c34f2787ba0e72792c64310ba0712788c85d0f713c3e2dc85bf0f6d3c1e32f87e29e03022c0314eff900e1a42767c01b01f13b263f8882e9d5316a44174e4d85ce0b62671c64319c5390641c878e9c7b205441185929b7f20e43c848f1935a23c267dc6470381236e2e688da8f7f199437f87be9903052c07447958f9220dc3ca4c4790361e0a5a8c6ff0d952c9e134826d04de0bd41a84b238636164a512c0b301f1285643683bc93eb03dc0cc49c58cea08024d2cea9001d266e44a8352931b27544cd4975920e272c49f49678c3e396423e820712ce3c9c34749659902370c02d8ada921f372c572805b190d242e30f8e5908fa259c7938686853b06ac14e48d7834e0bdc158825491ab18ac384ce670d5d18fe2bc85e289df196431f861689cb33d435b443785521e4a1d7cc4717410586139812b0191026640c88c48093112c024809909ca13bc46684530c7605841d784370cca1c2405986210f8e1d04208844b08fa39644af896513a626b44c689bf0c121d943af8a1504de202c71088b99d223a7a384c63b0e1110de22986210f8e1d04208863b08b2116c2258709086e02cc73387650ebe09bc3ff86af07ca183c317820b0cf209a2384c7c70a86)))) (q (q (ReplayFast.packedGroup 6 0xd415a905b130a23ec49b89cd2062354428d83eb0a862722833ce6719ea41c40b2849b20ce3adc22284430c16184c32586410a8e152c8398477089a363483ac5a30a5d41ce7338cf519f200b4219848b0906164c186881703f61ff4358823b0e7608ac424507184320874837c30103f541b640990608a37097412c82f50a3541ae3e589d8a0d328a421950678c76126c0468035056a020447d854312ba3aea832cd530241129e310844d094d418e47d8f1b01cd41861828ad8a0bf11f4011905d934a25a4211505b8822008c46850599e3603ba7d1c60b1f4538ce23a8e32a0af0c1c37a505588e2080c37d868aa0a71bec34450518a7203fa827ce631c394136054904b851e035a624cc4913393ff60438d4c9c83053c03e4e2b805a3f3a21bc539086d04ce099813b0b252d963c789ab938e24b43b2499592be108a3dac7c51c8106fe29c8e2a82cb21c44d58165141a0a346a3874d055206fc13580230c3e11f417a87b5132a081c296831d1ffa3adc15d8445088618e46f886410a8e152c07b8665107a285481a80270056079c7dc904b0d16246438089e50252053c0688b64a09726644d08d0b128e3d9c36a83a500ea019a81ac8710e9a0a34135831d063614ac00e902f80a2164a7fec1650e9a14b44d58995040e1ed46a3847d0c3e28340df828d05c2076c0ea82171fd6004400984450c2237c411581fc9fd7008c43880d71f87048c7f14fbd810e1bec7c7c5e10a2926560b2889b90e21d3414680be8f6b21c40b2874d051a09ac4d58d4708fa187c0118a0d05523ea432482cf0882111429c85490a8a1ecc3d3801700763a4418d831d1f7a19943da87ff100e1e0c30686330c4e14ac15e84230b26257c2378f6b092e32044f247b5840e11f430f80231ff905964d588710c3a059433287b50e8218ec7ca87c71136202c1038a67005a33c4305860f088a3e1c75b8995062133c630e843308e233c43474f878f8e1d04135826d04de0aa47f5876095ff184c82249958c761d047f889c891371ed43e38f9502ca18ec3a089ab0c3a21c467e8e91168e3a7c30982a9088a3aec0088eb7138e40bc7e147b59356059433288711a063ea43248fb1168e1104222880b040e14e42a68017006200ec0208995043a0544533889b1d3608ac3da8e73188207e43fd85291061226e103880b0cca187444d90290d1e11e44f2c09515fd226e10e880b133226347a089e500fa021c0468aff0f961bfc41d83dd11352bfe2f087310a29299e103880b0c3a008c23e8ffc82cb26ac30e8df10ce6110422285390022005c01d80411d6e3fcc0a890350e820adc3e38aff10163e1c7f88791106a20e437c8f8f14ce1bbc0b2861694cf20d410386290c6a234c790808d1c763d4c10b8a7305d6299a57fc87119fa3a445a38e9f0eae0b842a782eb0b7a23dc0848afea06b37c42228eb7002e3fcc0a88041007619cc4d58d031f5239cc5a38f870c5218d474d8f530de63e2612081fc9f0f081c405861d004611f4211895f12d231147d6894711ea2674137806b0d22398419686fb203d2d1e4388f8882cb37c42228eb70022110430787570a9e15d42c0849302ca10ca4d5c871168e28341468d470e9a0aa4011826b1f0e3e74296831d107a3e544d580ed08ee40d43e1879120832734407841ca06b20f4315869b10321f244328db293572d1c146874d0a563e1c7ca887104d60c7418d8a0d037e404c4d58eb70886151c819c54b0b2526ae7ce874d0a5a20f4438828d04d60bd450682a90c560b841758fb902a21a6c1d2881912961f244ae89aa9f3b18ac6f8866701593e1e5a3874d1b3b19245854b47a0663e1c0168ce71f9e10cc2388523206a3e547338f9d1da20c44046849b168e005c0188eb70bd608040299040968f0c443e38871088a110c3098641091a09ac2a7827f0b621f845a38ddf0abe3672768c63b0f8e20f47be89cd138e25f446f88f1125a1d04046849b043a0204768800120931d943af834500c93e767338f951be2110422280171d6e3fcc15b854f1f3a14dc7b15047858e09b281acf8713b7339c32489da9f0f40cc81a87410f8e3e1c821c4771ff13e1e81a87c71f2a399c3a08621004640cc43890430c7603a41888ff908e2411430987570882111401d8eb70bd6153c7c385b10e4e1432822c7c70e8209ac136826f05521d947f5cfeb1d7503a631d87c71f2a1d04310883d1efa27344e3880f125a108c3af84710ffe2014721850d0d5e178430580e91d6e1112821c7c71cce1d046f88717088211147b186f300763adc7fc853704423de4238854f0a2214342c4809710ce1782820c2030432019c040903f9e8223aa81ec63b0e821f1440288370ec23fac3c6503b8f861e427cec6fb0e2a1f14402883907ba3e743c850398eae185a81ac6211f52192422084450a9a15242a28017006200ec0208fb11cce054473986250c5e079c10581ff1bfa0c6c18e8221047208ec81a844d206f126c1f75035a0261454288859d0b2540ce4388cfd1d2233d4733826b03fe184c00b8444a063052c045807ca05f21c467e8e911d3e0aa475d89cf1dce40bc73f8c811aa140be07488f6a05b14a4249502b8c3a1f2c401875ea053187440186ff0d11409e7ca8eba9fff3ffc3c75025939a408e4078422a04333f44388d03017d407e7b186f3106a08641d2501d9bea) (q (ReplayFast.packedGroup 6 0x974196832b00c601ac043808d08e2404c28887290f2a1c5a79ac15701f13c060948f009da31f247f24ecd91fe0212720c1231aa2022c0324b1d8dfe1b3239cc7ff163a206a147c7390112351c0b281a7051e3afc05380350c3e104482f4de7834e029c01a89a4851f1ce40448d47004611f40b287450c3e10446f38eb7088a0a3c6f84de78822069c053803520b90a3e332828e8e73399c0448739165f192473247398112351c011862b104a399c67a86b708e20a6420881650e8a3e5439c80ed165e3adc22286130c7214ac6f3848f0566014418081fe965f1d140d380a7056a2cbc72047398112351c0b287450c5620947338cf50d6e1ac414c90130e2e406c393848920e63adc22284430c2614642a58739061a1f8c178836e9d7f3adc2a684429cd308641e74e338c3e03b47194e41806a029c48a89371c822e8c12e8d5105ea0dc2720c035014e10545d183ea9c330bd41ba4de78e721f0c82087929a73022c7f348098fe23d923f3c08b1c811cbe0548c968e0719cc1048f908dfb0bac16d44138822029c0d3851b082a2454199c023130902260448df1088a3adc0188017088214e4339833302ca104c13a880b0cc23de47f6849d0df20c643e382b5060e0ee47b287db1a71198674b8eed0829104e0448df1088a005c209851b86023fb2209c08902ca37c42228eb7014e00c400b84410a7219cc199861d0e860ac40a88415122a24447b588df1dd6097417a8201043201f48188087011a38644018412893b19cc7bc8e98882b029c76844138f963cd217ec47d0046108a044c3330cca18740b287430112104423e8023051f265413bc1a708c218e431d8441088a153401880a70a7902261998089040e202c0b28275005a199430e82770c92110422285390a9a00c401d8271051e0b04053880b0c3a1a3c34484710df614342f08e1d029604244dc8f6b01cd0b0630e904f13390a3e332861d0f962764744902884e31994046849b0e0211e434582711342014c7b3806684ef19943a1863b0f8e41ec6788eb70c161112044c3330cca18740b28743011219242918441088a14e42a4854d002e0064018803b0082029c17e828f0562054413b80ef010e022c48a89111aa2267c775892d205610042f0851b0a2a4154287428f805a0c04160826f052a0a3c209884f00aa10540ff81f90c1a087c0f3872f0fa6198220ac20906d6079c39787d3118d104e332861d10061f2c3b089bf133e2cb48148471040610cc30681fe85830c0401686650826213c02a84150866183430781ff04123a6c3ea82c10f7110560168471090a11fc24e842f0829127633a813301ad1056180861d03fe080430b820304321d3c3d681330b260f3473f8d530d1e40c46fa89a288270c0401686650c3a200c37f8413086618340ff902b040626fc4cf8688882711c483c42fd82ca022432484410a9a029c222803b0062005c29c8333034e023424d870108f209c4029908104ee0c040ff8677205909de053821d05620544734807c84e3023455e8e3b1b71069623c870110061ccc6f38ecd1b71022631d802d0666199430e81650e86069c7ca87c71d7e409c0548eb7007e110c00e860b0c22184c2a58547009e01442198471090a164c3f390791026418410e883d05661e344e689c712fa23c43048eeb125a1b3436a800d0016001c209841504ba1d7c34087030dfa12740d282fd1012019c2b9808904b209dc13881c6a0f32cb4744902aa04f1f1c7ca83330c3a05943a180a7006a0ad483d902704de273c4e38ee71dd624b40778c8104ba05446a882f520ef39fc3af4ebf8c7600b41998665011a126c38084791d7e02a475b8445003a182c02890689d7f0ccc30e8165014e0ad483d8ebf121a409c1378d5107d627344cf8e8ca0cf0bb420446c5834e029c3624e458c8606a219ac3011c890cce0b28743066a37c422284410a723adc8338cf50022399c1998ce70866185c35385231ec614dc2a787a8a0cf029c01880171cce37f40ff8f7905ea41e2793c15120ed3b460a882b101dd37960428ff507412b6641d8f26866b05948338e67066a2b62362cf610d7b003c49c43358c42104413a8743034e0ccc75b84450886182c31c86490a721f1c81e8ff90eca11c423b89b91c8625cc230850d0d5e3df435e88b70d8a3792199c0230c42104413a8743034e029c01a84a720b626144d288ef126e26fc4b4825b0eca1d9c21187cb066a0ccc2388e4300c6021c2884ad982ca419c13a8e670e8600b46738e2b086611c424584830a46420c0548eb7088a110c00e86130c72192429c854b009e1f1c7688593063242147be89c7125a1d8c3ff880515b1421641a883710221ff2841cce7005a148c2198483091611c4715849b02ca419c13a8053210618ec83d5083806a029c0468e67034e192422084450c2e152400b803b0e9e1eb42c990811bfa07fc71b831705622a6a840c08d0406356403389ef20ff14f4475507b8e863e5483d507d9dd6271c75d507b8f8e3d8415a8eeb138e1e4a1e0c5d307823ca2833ccf51cce05943a190670c92110422285390a9a005c01880a703fe0bd4180907982a20ac483bc0ef1dda0972833ccf51cce05943a1863b20ce38ac310802320e63adc2228f950f8e182c80d88371efa27344e3880f125a108c3af84710ffe1ada839c023082218ec83881a7014e) (ReplayFast.packedGroup 6 0x2741f58cf501b3264423b8089004a104424d8035014643fc00b801b20e623ac4dc806502463efc24d80d905fe42241b990fd0c421d044e550739e82020473390709323126c01a8089014600840468991025641cc4f789ed11a223bc47d806500c6020482082031cce2ec2839c08902560084673907321f6440e47789071ca941ce044812b011a080c6ac802920e5440613d80c8a1f70234673806508e241040148e671c761aca4c8c08d0112008424d8035014643ec4f789ed11a223ec04083010432264287fd0f9010223ec46881a71f1543ee04e83eb21f6048c0448cf519ce43fc00b8013088610cc2d1850b220143fe87f9101904a0c041b950ff811a0224010849b006a43e404088fb120e43f476ac0a31da943f6137827905fe0db287dc035011200840468cf5093643ec00b8013088a4104308806511d63d048388080a1f70234044802119ce126c87c808111f23bdc03284712082004401484451c76184435950f984320c040fc50f7804a395287ac5bd0a9d0e861d183a105520bd41364fd79fae38ba1a4c27305ee0d2246bc0a304e6235a879c23f042d43c6052827305ee096a7b0c7451ec143be6ab8268a1db029417b90c0a0e7028c83950eb8b460512874c521124541ce0839072a1cf02cc13450e5804a3eb630e847d040e3eb421150e38e6a1782870c9070191437e47389c292eb25d406450dd9212032286dc14702890bb617682a6a0af1bec3859056a1b32d744e08766a1af11c405e850e963b199441d8b1c9a4f080c6934f4f9e9e03ba86ac9730f2121ae435858310c9434e244850e99c3338421050d185221e0a867c5b510d1427e012909ea19b170c43450cb9f9a096a864c839218f1f243c850158c3a200c80a50c599ce402a861c66f10261ff2860c74505660972847c47900d11e163c2825c9f6718f47d9443781f610dc07c5055a0aa25ea490d08f124127161678d030166271285fc0a50e8609e408e8bb581922ed412d50bd8df61bfc7c750bb8e820acc13b8beaa173271c3cb50a98e9a42a285bc5c50b9e390c28650b599ea42ce73386b68b4316842f250b182460672857c9a513612716748826c861b164c18689c4a15b25f448a50ab83b61f8a854c287017d429e4b98902a14b02cc14382688d3714e40448f911eda02cc3a08825050e1a6c13482eb0fc5428e7e68bea9d13184c308906c8d0f0dcc1b687ff103609bc30e87410ece3a2434350a18e8a1182082c0a30209427e23b8deea13b080c035509b99ce10cc2d184830b25426609881209f7b0bfc7de50978a7a23ac0335095824601aa218cce7004210c406186b71212080c849c8f100c54246010905f00c9423e48380c2a11b164c2428432a09f0b2417f904ea11709bc0634c21804a3082844c2ff210f0a1c842c74d04d5420e30e8686a1031d5c2c95073804210cc238806920bf030c82ec90711dd415648280c2a09f340c136504785fe340c133504190de40b623884770865409e3e287410f19404e154826f04b13f9617f828704cd3ef605990469f2314e404487451edb18ec2e787c9021a3b444e789810ad13c9e7e68254975f167c417440b8816076c2064b898cea164a5afcd530b25261e05380351e4d227633387151ec51ca628c854e865b3adc43c428f9c7a22742c942779f421e5a138c5b50bcd05963f182eb01f102260448d4700460a3c2088165034e09dc3a38ebf0c92029c01a844508822614007803b0a7224544d0841517460cb45858e6b08fa081c33289190d1609c434787cd1cb61bec2f087ff119d0cb60b28ebf006a192422085390112351c20880a70046069c4c28915082a127213bc0891a8e008c147841102ca069c3a28f95065a09bc40a8eb7088a110c30886130c72192c6f886410a96151c394861f08fa081c3328f6d11c2182413b80ed1ece27344cc8f0100ce3b447de868a913b1224386472982ca02246a38411004609bc40a80a905260a6c147852b0efa1e0406a80d3003a013c02885930e520aa415980f90632055c3fe812910921f242e785e7175d1ca6044852b1f2a05943a2828f1a8e22743948937139a095c3cb82f5210922762088023102a02a43a28ed1139a271c4e888f1101e3bac4a8898704ae0bd417b87fd026a227407b83c303f6080c1058f0103ce024c0cb489d913a03e240ac745006a1b12196c1650e8a02246a380230822069c196861f08fa108c4af89691bce3adc22286391be21994230432d811214ac7ca81650e8a0a3c6a3862b065a02a475b84450886184c31c864b1be219042a588150f061f0c5af87d90e5227343c982a9056602a4733862b0a5603e40ae815702862e2406b88ef004e00ac62281e7130e082c73647299cce0224315852b1a8e008c14788f1101e2e244c390131c8639b4394870d0406021c2388066930f008c07689869b67024c34f4b89804604a40458065132611dc7214b5f8e8a3b443f189cf13a20bc4175892512a203e40a4889d0566055c09483e10b9e022c0bf489d913a0bdc56cc21d15b122760ae815702520f840a18b88902b022429585251f2a05943a2828f0ffe1de440c88150f9220dc768886312e636cc67f89e301da404c2c9804f003a03445dc8b5f0672157c44e432d9f2a05943a280891a8e008c1478411034e029c15a80351bce416c4c286c513a223bc48a89371746))) (q (ReplayFast.packedGroup 6 0x23ac4b98ed11d12164c058804f21313c6603280670246080c1b9878106d939be0498015005e285a734c08701b23adc222860b0c263ef404480a5024a0434180909108e210cc4f68029043e025a343c90301e110be21880d91d7e3adc221854b011211e404687010936199431d8021085e0fac0ab83010872342c7b886cf106a39a221cc8eb12da019c03284df0406048c2e586868863036475b84450c263ef4320861108863afc7ca80890872121c7e78015005200bc21885110e5a390c34f8f911e6910c60178029002a3ef43a280a5010e285c092810d1eda392c2184a1782ae02547b7443999ea022406c8eb70886152c24d842f07d6008475f84450c263ef43a286110a8e3e5431d843911d625cc1808ed103fe3a2467c8013213510e6046830119f207fc0099041213601940918e6e885f0234092809d0b9a28fc2d08aca81b30224217802501b204ac21c89f38c3e11f41038fe28873022421780d9087204ac0448025082200d4051810721ee240c4f9853c8873022406c812b085e009420880350146041c87b86f7175a240c4848f6b0a7a23c407381a700ea399c1888063040617ac0ff84450036184c21c86488a1b3c8c09c8f1881b3022450b842f01b211f4286830107d6187c01280a3020e108c4b48c4511ce267487b80c70a6a048c137873906e13c8e1b985a91e333f1c24a4ea7804a0194091837306da1ffc412826f0e823fa250bc089085e009401a80a3020e1bdc18080d90c3e11f42118a1712be25a41f58f6b11ea239c07390f7018e01d4091826f00ce080c1b640d98dee022408380d9006a028c733830119ea07fc00b801b088a182c3098649203610e478c8794942f04940459090885f10bc50b80d9011200840958ea71caa02240958207004200d4051890312123d04478899f020201ac0318471010e143c2f08a1912313a9e21780890256285c1038021006a028c08386f715fe240c4848f6b11e2039c03a806295ff04ac0108e5493db182c308843300260802286c021006a04940459105020110be286808900420c0450b866501b210bc01a808901462bfc22084450022005c219860d0c62080428582190b3627b257fc0350112028c3058611086600440098f23040208644f6442f8112143406c803515fe11042228539002e006483d83eb0602442c23f8485004210bc2858519221242248588ea695ff022428686491f2a2bfc83dc03521fe0402509d06d0b2514360448021006a028c083850d08e2441c509807b00ee080c03388eb1ed61dae07386f78a723e5437b450d8112041c0108301142e036401a910d002200540098029005e324475284430ed6184430986490c9607fc21c8f230a3208245d6850d03ce048c092873507f641ea886c301142e036404484330c16183431886291d4a110400b803b0082146428581ff0aea166c2d282090a9e143474d873507f6213c3ea88c8a20f0224238910701120fac06c847f090a00841808035085e2bfc7528441002e006428c850b2112442485887470a92185c33a8593221704c483250b18a72041c2a782b50b7a16c48588baca21311c408380a3010e1404848812320f64194753c7470a922e265c4861695ff02241f580d9090a11c408380210602285c33280350146184430986490c9619047ca8aff0a423a9c85e9109002e006401d81ff08724224104820d01d62eb40d381e7122a2444091892f0522267c2f98e8ca2133e540448107006a110c791854f0b7a16ec0ce83cd02460aa45d64ea79f2a11c40448107004200d405180870a024244091907b0886005c00c81ff0872080c0758ea700cd41ee2a785bd03352bfe7ca863901121874299851d15fe09e483d5107804200d4092808b2062441681f8064a1ff23ec78d8ba6942f036401a8089090e3f3c0108011002643fc0958e5512063d047339105220e086410082f5142e0c42883c0350102021c791850ea20b43fc044802101b204ac72a89031ed63f3c00a8011006a028c75286130c92150c21c810701d510e615482b5087143fe06c8fcf0026317e733830118bd3c8e222844313de19224f6c50f0a1a021c37d899081b303644f690ff011219943808475006a028c0468f22a1ff03644f684750c3e022401287010cca126c01a80a3011a2644509820300ce3da4345508584de09ec8424ed792fa3b5c2fe86cea12f041c0518909122a03ac1548e9f04de3b5283fc0a301822eac0734ed792fa26142fd86ce942f09cc0d380a31dae240c7e6853d0c0a096a4fbc2a904d927be2d8872893db03643808665093600d404480a30042023423c89911e4627dc50b820313de27b484b4f238042081c71788eb1ece26843458a198be617d429e4a178112028c01a849b01b219943808021011a264423c89f704063564104806703ca23ac39b8a19142e14f24fbd0f920e2004c028860d20d1264604089f71dbe17ec4c84a13a1f241c400b8611088927de0408fbf1dbe17f44c8c9af0d9d036624d8089132203644fb8025082200d4051808d08ee04ac4f6907f00c927de06c80891322126c0438025082200d40518477025601944758f410a7a02040d389f71426086473383110b563c8c10050738a32164a7dfd073010103667df808913220094208849b006a028c046847713da2344477909f00ce0fac10180d8a0e7234447d4fbf810e) (q (ReplayFast.packedGroup 6 0xad47cac7450f253e46229806c9f1f2cfc5a984c516710fc615f83f11d39311e1378c469ee341f45f54f6f9be2111a6cec2f51769355e10c86d497571f0c06f4b518cca2d42465c1a7014e269234dc63b0e8a3b42288c7471b39143e3338f62888719242a68eb7089105e6465850f02f23adc222864b0c22110c2a585471d7e01e4036821d01121a6c1158f970e5a1454288859d0a62121a465c50f02f23adc222864b0c22182c221854b1d7e01e40368089043a04ac046869b045626f47cb823b147e1ac42d690da8d3704ac41e8cbd16ea21b434c857b028909de87682b30e8a09da287c1791d6e111430986110c161bdc0368ebf0c7601e4044850f01661a6c7918f6e8d3705e4044806d00f23afc37b8eb7088a182c30886410c96143c046876b04563e5c11d869b1db51dae74887728a1f20f431d821d05661d1485d8cf50f2e20944e686b112fa11fe37d86d082f301b40a8803500f20874074806d02a200d404480a3020e1daa074c8fd122901e6287808900f2009424d806d08fe2eac75f8eb7088611142a3860b0c22184c325864101d23e3c036883d0166022410e80870256232c0a7810d07b605e41d089471239232e0598093012a3dc41158d57041e232c0d9447f80f2126c5d58eb70886151c23f8f8f811214c405e90d29e4742a4748862120891a6e3e4886b107a08745468aeb215608aa23fceb7088a190432586130c16110c0368ebf107a143c059849b043a11fc43587c90d36024c04a8f6d045607543f18cc8975701b40a88079043a1a1e01a80890146009408386f701ce24544888687120a43da343c80f11be10444c2807d0bea0164211450f80da02245d586870a1e3afc41e82b30e8a43b437b8276975701b431c85f90c7611142208ebf002e14e41588a17823a261a343c08900f2126c036850f1d7e3adc41e8443088a1bdc85d85470c161844412853109121392287c06d056200d404480a500f2009420885e7122205ee08380ae80f3126c0368089090e3f3c0108011002a004c014802f1922110c22285390c2618e4324864b107a3c8c7b7812b175601e40bd850f0a22166c396850b0cf243ba0bdc06d043a02240438f71029e1f9c08690b71e8224740bd4079811204ac036883d09363f3c0178029002a0044243821d001201c403c86871ee2144450b872d10d608ac5464f71843a025411581e70cf209a407c828105de06143e38b7a8d0f0f6c343894707412eae051803502a20adc72a8bab01dd3dbe044806d1f9e004c00884430a72111431c8649107a3c8c7c54f6d83ce19e413e82689e47029408e82b30e8a09dc8604ea78b4e0512737c74d091939a67338cf520e1367e73187649b1b20d436545e7834e029449740d98b4e04fa036c0d901123afc75b84450c26179c208802500da187c6b0895f08613586332863b091a2e7e0d390a0885f187c012847d1fad01b604480d90bce0094217806d1d6e111430986110c163afc7ca863b02562e7c043808b142e123405282730e8a03248538ed0973f04ac31d848d014a09cc3a280c9120624244b988f11da2390c4c945e7885e01b406c8eb7088a190430986110c16110c2a58ebf1f2a0224010812b0bce081c6c6806300d63c040438471217a143c2f08f6f0e8a12322f3c4871f9e0054014802f173e143c288859b0e5a390c34f85e71e692e7e01484871cde025c123823f0d6510be03680d91d6e110c2a38089093610bc22680bd0a6236642d285a70b9617346cf8b9f1cb60cfc6b0442f811a10bc23c806d01123634717442f893601b406c8eb7088a18440448021011a04ac6c68063085e080c51f85a721b5363603680890256008406c8eb7088a184c4778907091a27b6052896384e60322217c08d1fb243ea036c0d91d6e11143098ebf0c7602247de81a70e8a10bc208802500da199430f88e191c221f4218c47d084501b606c8ebf1d6e111422185470c263ef421784310e8a258c4f6806d142f390c7c7406d942e036475f8eb7088a19043098fbd0e8a022421780250886151c21889ed02ae104405281a70c223e5431d8ed10f9227344c2830100e201b467a8c1303fe006c0b24a1781b23afc75b84450c263ef43a28089085e110c2a3843112c627b41f58f950c7611fc76889cd11e20c0467a90d71d4d27b67ca80891eda11fa4b1c0d91d7e3adc22284430a8e184c7de842f086202243a286410c22182c7ca863b010e11fc7c88ed10f920fac04989cd138e23c4496830119ea07fc753801b002611c450b86b703661ffc412826f0c421da223fc60b203510c6044849b089a14c42d184771b1910be06c8ebf1d6e11143098fbd0e8a110c2a585471f2a18ec218842f1cd23c8c0ab90bd08fe3b447b7897313d911fe1f585e11d12143c0ce848508fe258a7b7c6650c763b4441b89cd12fa1b3403b87be93db0364791815707d639a475b8445085e10c4044864106023dbc23889ed0a22143c10f90e29edf23ac01080650246065a791ce6901b23adc222860b085e3afc3098fbd0e8a022405286410c96110c2a38f950c760494045810d0d0e25cc1808ed1212211c421989ed0a22143c014802f043e22f42ed88bb03ce344c8684e6981b23adc222860b085e02240108ebf0c263ef43a286410886152c2a38f950c76021c73483eb02ae39bc2198471090a11fc28583011e32) (ReplayFast.packedGroup 6 0x1c6c20e43858a9e1f3214ac1f3003908562008d510339084e0f38215052a06ca085c65f02ea042c3f081db03c20bc410985190a9e16f42d8809b02dd084e0ba804902161b243ed865f0fc238845ad8529042610ec17781d503b610f405480f901ae1094215838502ae061404683e308ca22a4451870888cb0eec44e43e3842e11e41038a6c8777126c41e8ad2870b04440a1422f8c3a3eda109c65f03c20bbc0ed8b5b04264134397854b0b9a16842128091013e2b2c5608479096e2b6c24d8714842727bc7698c5b0b3207d628c90f48217197c02487c30886084c232810b045e18642e6844b0856117c0eb804b0c6e2bbc7d381f51f62126c3e7430f90260c3c3fe42ab80a211ba117c10b0b9a1194109844302ea1e943d3879b0cbe10f43e1844b0c2e0aac1178385080216542cc80870a3216f473386730cee19d438083bb1e8e11e424d84dc877717342cc8915006a10542948b5e870b09d43a186631cce19cc30e870110161d844df899f067b081c344422f96b608ba155cb5b087a117c0258aef03ea08be438826d03ee39ea0fac6210e8609d43b289bf101e06da0e1c6190ec9042e23287d5042605d43d087a50f4e1e6c02481f5116a22fc1c2810b0386126c13a8de11ada33ac19e85c718f5070e08584430092084c23281f5117e070c084849b1689070e7868594821705d43d38443042601243cd87a50f4211940fa88b5117e0e140858743113a1c841dd822f03860ac46988d0906fe261a117c4cd1bc1070e40081c282170aac0858b248387070c41f822f16b1070e4f0895b03862ccc117c10918b9070e0e183e3021208bc5938a30899b2d5c6978e091afe042415885af0386210c4c789548777202c69782b109390e16771887104da0eec24d889d101634bc70483851afd0eee68f8de31ada0e161c2831083eb084c22181750f421e943d3879b0cbe2d6c21e8049099a21c4136859d03ea126c68f8de31bba39ec06d86c3023e303c65b85bd02ce0eea0fac6f503ea3d8a2cecb4516a62d6426186c114622c1c37a44cd8426110c0ba87a10f4e01242668b4516a62c945ac82b10d823de437a44cd88ca084c22181750f421f0c22581090e8615944bc897b1f9a24b42668eaf04ea3a5c3b18e5b1b7d13363a1861d1c3a1d7c2008dbe88cb084c0ba87a50f36197c02485cb0fca076c0f0845f08562c5439d870509363772109c1750b620f9c0ba84430b6217143d087a50f4e1e6c32f8b5b087a1f0c22588c10426012c22f854508ca14a42f2818d0322035c215826f0aca13344bc8743014e3f3412c825b05622812232c65f02ea10f4109804b08be14a4232421382ea16c422187a50f86112c109859d0bbe11923aec75d1c8d11962e287c3089611943ae81b688cb22f446088b702ea16c43d087a50f4e1e6c02487e9084e185c232849312691fa600d87e908f21fec6d0880d0c1a3c843808dcb1b9a359468c880b070a4182406c6750c2d1fee33b846e8fd3339c49a866b0d5d16760848e1f0bca25fc2bc859d101e06dc0488c6d1269084e0ba85b1162e23040ba85c508861e843d3879b0f86112c2ef8213032e1fa46a847ef884e339c23c880b040e085c63c44b58e86029c25a47e98a32034c2b2852f04d225e43a180a71d563f3425ac25b1d2e2812109c5df117a230445b87d502ea16c42e284430f4a1e9c3cd865f16b601243e1844b02920fa406b851904de14bc2b284250856115c4bc897b1f9a3d0449684cd0e86084c3b284b50c3a07047d3849b006a086404244cd9cf609b4739811f0ff611b42c9421383a609bc3a180a7053e09643b282b10c3a084c6e444b584de079c7da81ab0e8631a430e876487d316840c442e58042179a0bac049096a197c0ba804b08be0b947b78df10c8a3adc1f488ab117a3a8a1f4c019099a38ec1f4870b1699133608381090322035c6a382ef0fc90fa63338e370de50b9632f8175009612d424d8db5115622f46ed8dd70d86277c65a4175896a197c266845f03ba078401d8f6f1eb21b243f188b7118222ac24d8ac9168643ec6ec8d6b1bb61fa41728175045e20f41f4895712521df4406833b19d113363f78a8309363dbc75b808d099a28ba55fc59d09252a0e3f7849b0fde12d47b78eb7011a28bc0848abf0312296403d81511ef22a0a55fc6451ede006475b808d145e041c32f80d7084a0bbc55f87e50fc211e47d34db58e0a375c39d873303b61f8c6fb8f58899b041c6a344cb8356085a25ac4b5009236f432f84cb1bae375422f84251b6a133471d8ac89bab012402587ef811a2b22265c65f0996135c6da8ac9084a012c22f44b59b7a442c32f84b5097e130422f8dd5084a1fba6eac425157d36f60248dbd221a115a6decdd50cbe117c2128dbd09722b5425b8e3b1bd9443e1588912a21b01246ea865f08be442e01d849b1edd44167bc9104a2130aa40a480db07a1441e2d68828a20b0c441e550ef8e8243ba87fcce70c2d43ee38087371bad43be41e878ca1c7007486bc4670925434e31c863b162942ee29c8f6ea16f15347ac42ed83560bb2858c5c102cd42ae6f88b14a14f152c7b744438092110a850cbeb0e8609e41c7825aa13308740414b058a72150c7ac451d82a200d420a80e7020e39ea066c51d160a033283ec90711f528ee1ed8a3aa0f72174430854e9faf392c02a836e9f8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac478f807e96931044012898480f3126403c4b2b8c7620f410e8b2a968b197439d4b43814a04748604b3d8c9608aa599c5b3095d2c9e35983e5105a18aa592c7051bd2340465e4b0f86020c644164b0d862e3cda569c4f909ce01b2564c50509e601b2556c20712312a0e3fb8868946709bc13d8279208d265e4658996945702948504a058ffe20144b546698c56164c71e86690d5d27d601080a3125d25d601080a304f604ac4ba8e8a93df200c30e8766866b19cc19a49e19faa252a3dac7410f69235601288d48a0f141c27a8088931f0f840a78163081629424adc3c3078e0f4218ac2c70629255e05382b501dd2556011841f1cb218847ce49358236059a494cdf1119a1102491c479208123ce17a90c11d212356310842091831044012800e916f1f9c7fa814c90870aa41588ee29083340c78a483f834e029c82d480d846e103a276c4ed0a0a3d8a400c7470c2d1ff631087668ff737c437840c5824a03123f4c8f121b91e962c684ae8edb311420f452d8e9a14b2394c4750c3e023c0a784db12da25c47a08c45083e000403f471b812211dc26d430b8cde211c409875506161ff2384c3550d611b2601a84148d87210426f45bd8e8616be13c8577814a096a1d7c70108f20ebc26f444388f2137a1c2c60b0c1e1eda10acce70d5d05d64388fb504d5042e6738df2819b05d408580cd042a110c2d883e70709110e10a81e103ba15dc08580cd020e012432f85bd0b9616bc78387e50886338c39d8b528b7b085408580cd070a05d22b6c0251f9610721c2c4570a32245c29a8575070908560ba80490216033410a85770cbe117c2b686c30d921f3429085270a9e16142de819f0332051420046c982ea012408580cd042a15dc32f845f0ada1b0c05181070f86112c556897912f6142c7b589050b4e06640d081490802039c13d835c8d87041c2e58b45146212e42128b3c8adb042c0668577042a041c0ba87c3089617142d8856d12f225ec7b58905004214c41f380a3020e23040cb8149006a039a2bbc215021603340ba80490896012c21d89df0aed16be2e5873d0e162d4a2bbc0350146041c3e185af0b9615b44bc8f6b01d6039c154814902a215dc587807b168915de2d881950bc63a742bd85770f42218c83d45af810e041c3e185af0d92171445588bd0ada1bd44bf849b1e8e138458686c316911b2608386c902a22bd471d81a88d93028c08387c31cb6066c091802120aa2ab22d7c0350146041c3e1814901ce3dac4bc8aac8a63048c72a42158216033405187c30896387c4bd890501e103360858175019a0854236c10d0b9a04940488a31144216c42d044439462130c5a2442d88223d4210ac10b019a04342e6804902ea197c025845f0876110c2a5809f03b608e412387e11e0e149c2f28b53168a2c3c24d81a920ae3e7a0fbc01d009e01445ed8b88819b05d42a6810b0cbe05d410a81f708be07840258f07019a245c2ef83058e9a1df42d389f521cd033632f81f708be078478381750a8e012c0858215019a1f0c05e853111e6169c0d0840105ee1db42d741f7842a033408581750f86112c318842d0a42149c3be876d1df610940fb83050b5e0bdc200854b087611b22d7c2b30e8a029486087c113a2434c3c9446d85ea0dc40988e770c2d07de318843d016609ac00e811f03ee0c2c21d846d206507de08f863103ee07bc09581450d6e081c23c8b6a899b00840958ed888cb00bc0d94305856643244e789811d690856085865f02ea1f840ed81e105e2142c2cd85a701360682066c10b02ea10f422581570b3a02943a2821504f21f6c7108e5b01f20c14066819a860b1f0c2e288ab0aca0f344bc82f52195085632f81750216085422f804b017a119210ac175087a055c2ce82150876152c2d780f3099a1db41f580b10c62055c30b83050cee248a182c3050fea0f322d7c42d0cbe055c0ba843d02ca396c07c82a90b3a08542a5843b0e8a13342d786c90b8a22ac40d86310f86112c3be876d0aca0c0c23689790b2625cc18287930c76430a364c1570c62197c0ba843d02ca396c2d7859d099a206c10a854b0876066c098876d08da164c33a906088db007423686168b5f169c2ef819a8b3b0b1c51244cd8216197c0ba843d009210ec2a584cd0b5e149c2ce45af810e09cc3a280a502ae1f0c07c81650552096449b87c111e227443c9863b1f3e11e4717459d88ae055c05880f3028a026c0ed823904863c1c74e88ab0335133613980a502ae1f0c23284cd1cb622ac45e85df032e167415480f9016205122cec74504b21f044e887930c763a8a266c5270bc511960ab83e3033e0bc43f142158a3205d2085c10b042a351a1f1c157145508562ce865f16b6042c10a80a919aa04bc6a8813702ea10f4024845f08ee11940ee81d703c2012c21d854b1e0e1b242668217040e16bc1f184c118e11b26247846700391336519866b055508562ce810b0cbe05d4266845f03ba073c0eb81e1009611947838497042a1ca440c85750b7a16c4247816f117e235210ace4f08ee124428c854f0b7a16c40b782151cb6085c10382e118a11b061378f610519125e2c085870a9d124624b8579092116be103821707c631c463984c3117a31d2232c4770046042c3e1844b08ca1f322cec5cd0f86112c266802308ee10aa266c10b1a8d11962e5842b8aca) (q (ReplayFast.packedGroup 6 0x111c2d88b1682d7197c22f90b70fc2351a048c0a910a62c5c2db85b11d6e03ea022c045012202a44298e25162d0246022804b02122c142d08091162e16dc2d88af1145e05ac57d40918b9a042404845a18212011402585cd0b4202460488dc48b432c1408485a10b6202445174853813a02440b6c16d0f1202220b6c5cd009205b456547898b9a01243c481df03ca28c4048809f15711e2642980491d6e42dc2e680910f1200b404e844d15711e2605485cd0f1203b43ed87e105de0bc417580d701f2169c088801d02862a1c1168e1306023de41e54a31889a3adc85b885301da1f6c314865b0c823adc22385b9005a012421985a30a46118c0548493003a12bc3338617021630643f981eb0de1042e08588111831214e2e68a31011e214a518ceb7216e17343e380ed0f130124047809d157105b675b90b70b9a023c24c849b065a42ec7b780cd013a2b743e487c702da1e240868a3082db03dc5188a5b029e05b403d8aaf07562a123c4ca9f141a0acc3c4830715c118de6f8854087131fbc23e861f0cae004c7f9802b00220e2414a867310e2085c0ff88bf12e6251c5848679141a03fc7e288cd0a72187c23e88bf12e6008c044844b083e3dec40785f7137e18da584c2f5056e05444668b6b1c7e37c480f48bf804626523f7cf9d119a195c008829501120d0e22580230c42108440789bf125625ec4b488f50e8242ec3e383428ef70c74349c75504d5195e14a88f70ce637c446680890c66257c4b989470cae005c75b8ff302a20adc5b586ef1c7e2e2480f82f518d9195e46680890c66203c4df892b12f625a447a844b004642ec32b87c70e8218841a1c6930ebe1d940438343068a018a349c7c70e8215947fc822f0b8a11c438b85128caf37c4146874d1f3a39ac103847d1fd518de3e387411efa08bc41a90048c67112c01184111cb23e743108e348713009c049803b08b6013214ac137004e0a546818643162a19cc1c485250ef600ec81a885b1e1e1be21c4cd03168e04dc0ee81d7052a18cc3218b1503ca3ec47d48673101618dc32b884b0de21be471f86931706081c04687ef188231bc5848c8f14ea0e247428563073222fc0c58c2a9707075c0ee82168eff19cc10b81fa8d27075c0ee8f65042e0c740fd465790160f7420488330cad18ce09b82951a06190c58a81d703ba2d1c7d88fa90ce643146718dcb07ba1024213c8050ce6195c35486ab0efe16940fd831d164d0a566818643162a186409b802703ba2d1c7d88fa910e20a5401a8151084e4314671803b003a013c0f98eb308ba02247d3869307ba1f2c2048f590a92059c5fa445d893237641f788cc884f04dc14a8d030c862c5401381e503ae07745a38871042e081c22e8089008a109c00e863703e631b222ecd03168e081c7d88151006a086409b80270c8619cc4388499010a23e477b845d051a2a4406b802308fa425222ecd03168e081c09b81d703ba085c10c861903ca3ec4438880b0c6e14a4319826f04d60c6c22e4295804e21c41678039052a3aca319c499006a054404288fb11f2398c4c687671ca211e4466445d9016340c1358269063a0b3c418815121622f0a213c45d084e012c23c808d14d904de3218d03162a18cc1108225026e3ed41378fa90c8619cc6398b831a062d1c6eb8624826f18cc32182210ce6340c7d8887104d20b3c58a813700560af4277808918f2233209bcd030c8621c47d48633044219cc1128c7317062c547d88269059e054413581e906360c745a380d7026e14bc2a2857f02ce33a47a9862f1016081c4188bc299d313bc6de8ce89707340c7d486431f762c52319cb830a56190c3398ce30c661be425686430ce628341678ce30c661be40248c6d06360c745488fb11b923b042518475089a05440b38bfa8c672834636831b063a190c3398a91051a340c5a38fb11096216c3d183dd100e3b246e4878300a2189c31981fd057a090411e847d0de6118c6b34dc98a4a164a5c1cd03168e3ea432186731b922e0c0ef8dbf100a3754105871903f61bcc18e80490fca1f2c6ec90111b61376622688cc9bab077c0e98637162931fe2e180b6970737246818b471f623ea4321867318fe372c1ee8409100a2e0c32bc7cb1b0e2c5432b87e49b97190c38a8f7298ff340c5a386430ce621c46ea8dcb1066212c3788c7f116a36d43dc831d04be20c409b80d69b9719cc6818b471baa372c6e44dd780463eb26eac0130056085c0fe4dcb8c42340c5a38dcb0246081c23e80231fc5372e6818b471f623ea4321867310e2035c1448b151016190c31b84170caa1bc442583dd08121f2c6c34dc99a063ea43218673162a18d43148dc918e60af402081c09b93340c3218b150c522d1c862880b1f623ea43398dbf10660f7410387cb0fca361c11e8c8a9b7f190c42587210de136f637680889b6b340c75982cd02e935ae681826a9a5f1f0c3e585e1153934263ff88c89a03022432e8f6299d3195c1c24cd5889603b465ac8cd011131ee294859298f3186424c862918eb11343e74c739d3639ca638c8cd08a60222636c8710e9a0a3413546c1925a3bac13786c11ec218743e3874119fa202c3b04c698ce63d4c37c4c5d9aa2100462dc81b06e131467198d46971320d418382b71c912dae2a182b721912d7e1838e2296b317bc4ec4b5782a200d4862808d014e) (ReplayFast.packedGroup 6 0x22a459984630af104b61f883af099222a424c87010872110c2c384af0b72170409688bd089a24c245ec1a5117a1cdc32a8cdf086522f6123816e8b0f22a4234846b0af211e42c38f890e6d161e04681e50cb638ec562855d158115e60d28479011a2f2a221c3af1152069411d87370caa193c32d84430b7212bc2bc858708d2125c30b8f310e8d110e0d28cdf086611d42268d951b1e154c6c84439957a22a21f8c3af11520694380847907e210e425785b90b82110c6d18bff01ba2ce2221c8a908f20fc421c84af0e022ccc2dc844310ef37b42ac8b5288871c042af8551169910e61d788a9034a1c042318d93011a110c2e287011152086401a849909be25b47a08e8e87e311e41d784c9115212640d28701011a0fc42c0857908c611a42358ac3195e2fd4100831105ea029c21c8e5b1aca21dc2e28191031a137c59f8ba5180e25b406d83391e4d21de6c98443917a370a21cc5cd0bca370a1f8c4c9075e22a43808b33095e17041f885cd029630721f8c5c10b7e16e42c185751cb62a745688e9d1e9a0bac188830105be20c43248cf2875f132421c8877011a22ec45484990e020ebc2e587bf135e2e2c22143af9152069438083f1095e118c23c83af1b250fc645d8eb71152069438085b90b7e17042d9844707e219041d78da31b5e36943c385cd1b5a396c3f087791e9921de21c8eb7099222a40d2887714162f3425785b9088e184432087370482091c5358a7d040e41c25e6c87711520694231847917972adc12387371743079404d4a0b899210e443b8733115206940478157141612bc2318479194e01cc5fd4a0b8992023c04388a90b660f8a43bc08d0e660ebe45d863b115212643808479075e269c4b789c71742137c41a855d0b9a15440ab8e5b1d3a0aa47ca82c6875f22a423c88bb1dee0ebc06288770f110ebe454849914160ebc41a8eeb02ae396c74e84d9079e0aa4163874105ea0c0413a8256941724b44c68ef708f21c04332855d0b9a396c26c861d0e8208bc3b2830118de26561378e1a89b33bdc23c844d01da33bc01083011e3110e645d863b099222a424c81a50e02199410c86cf135e342c5c58f6709b208ec39b86550c9e15042dc8547095e15e42318479132a11342198d131a8e0234677801f018a0c041f58438932b22a424c8701011a137226cc8bb0c761c0445484990cca086436789af171613244ca847909b213747ab85c50b9a282604383e2932b22ec31d87011152126433282190d9e26bc5c581a5011a11e455e84df0b8a22f62af8f8e899322a4380823104563e5c11d84c9117620f43d2808d15cd13260a88bc9011a2972118c21d1152069438082311956132441e88bb02a22f245e844c9843a12643688cc7135e16fc3d28edf095e22ec63c858f08c605442648167180d08c610e88a90932069433288bd0c762cac41e87a5134e28245058cad1dea11341188d46917b1ccc10e88a9034a22ec0a88995087e22f45e4c5c102ce163c25748bd979a2f242ab855117a622f45e749959176054410e88a91eb216e4257858f08c6059c23c8bca91773adc85b48419d6e2fa2118c21d1152126438082310c7218ec2a6854110821b444d78edf1329153610e85390a9a22ec01a8107014605448314841906a150408380a3132a23ec78d80af05520ac44204995915212640468c788463087445484990e02199436789af1dbe08c441e864911762652118c21d0e0222a424c86650d9e26bc76f8733034a08c429c8c190f4a32b42ab8551199222f46614c198c9226564ca85408463087438088a90932199436789af1dbe26a478d82310c9222ec7ac85410062041c0518acd82a2039a45dc49911761532118c21d115211e43d28cbf196616e411847a58b7e1e9443648a9834a1c04036821d0936306441e8c7f191e2b3465c8cbd0e6622bc4548cb70aba32ea566c49b04563e5c11d808d1599323e020864b088931fe0d2849b00da08743808d9b195208ec11581d10e6d10b6226842c9833069437b849b00da08740448ebf006a041c051815101ce245446f8e8e97eb086410e830104012b462df85c1079d2af62318f3b095d29be4d78edf1d1d265610e849b117700d4747475b973e2652214c02504f21d0c4018fe8834b023424d81a5009230643808acd1596341c3998bf5117609045688a6f0d0a109455e41a5834a012460c87010b96126c5668d0717ea091463f8241150229bc10e8479040e2af440d90f9060210a400b801b06e60cf62d590e2834b11e40248c1908961c04332849b011a069456684dd157a2fd41228c7f12de0904540898d043a0cf46379071060219dc3ad837298ff08ec5fa433d8c3a202c19e4c738802232260cc49b18321c040248c7308f236e2639c44b18e6109263cc151213131ce380849b126131be3ff9083103530ae3e184369833091c5fac65d0e6d0f16315828707892f0e0108e149707081c3454b0988fa114a27bc4f70a120222578c4fd01112b7e6f886f2953f24540734a8790ca1e8c68687990f3e1fdc5438d790a8203841588c7f17ed21963fb88670b7e35cc2e18bf710ca2a1c0a8807b19461bac2a04a878b76219c3d04a3194622abc558888b156528c65188897111e2b92518cadb111a2b7a517cae1112e2b9a329c8ff0da116865608ab70a2e134456140459d6e214c022845f0ca6))) (q (ReplayFast.packedGroup 6 0x97c5f881c902322d020e4c3dd1cce082c12f8bf104621c640e4425f83be07740ed81d302a2097c7a9883b1b0221ac45d425f82a232740fd807b073235b46c085bf0fee219c45d41c987ba319473381c904620884801824903f607f40c2801b172a0d1c09580611afe035c6b185a90fe220b43c0423187ba20ec6c0886b0b8621a40b387f70fe6339469f41c987ba102c0948b951cce053c0a38bf1032f058c2ba814281eb00d48064069832e01a4121823f040e127c07a8069047e065c096872103b603cc1ed8479040e30e461f8491039222ec1188bbb07060e2c1be8c31188630cc16d825f108e30bc19c833b16ce31042d58115106205146a34231831a30f458084bf0abe30ec0248c36839327fc5008c39006a054403e88f91dee27d4029806681eb01a411f8243032e04b439081db01e60b1433981fd1b7e11e4103809d002e01440278c61070e0e046f88f6f0de206a42dd8847009203d41708167177903d62a385930bbe03d407b819b0b562f0207acc57189e134462a4069832e04b439081db01e608c40e483db00d20e1c1c0867308f236fc1698a9914aa0b8407a80f71edd0b4e0968df10352118c2498abf05a316ac0d042c589320692034c197025a1c8411881c907b60924101867308f236fc53f8491058a0b4401682d31d7223e477b806906420cfc0d08a8b114e2afc23186f485a7007473d80a905660b7453b42d1825628dc34c90ea858b005c00d801303de438c53c85a906522a2a118c197080a08f409686730f7607f423c82070252005c00d8a6d067a28d20e4c12d14f62ac423c8aab034a118c0248abf1552134455741a59be206a20cbc3dd032e06941238241048a081c53441a58e160f740cb81a5156208f41038a70834b090c11f82070965065e403870b025a065c0d2866f0462072439e86550c9e076430b87f90efd08c609687f10fd608c439e81d90efd08c633787fa834b06942d2882e834b201c38581a503930f746628d8308121034174818b1a6a0e5461341a597421cf20cbc12d039219cc0cb8839034a1fac417857510cd06961ee870b156a06945734197832e22ea0e4c3dd100e1c2c5728ab3034b1cf40f18408832f0f7440380f302a2065c15882f7034a29345508a970fe20c220d2c70b05b2078c174873d1561065e096864307ba201c3858197171e10245598ab1106639cc313873c832f340c0a8812d0c8606945268a4b032e0e5c42b8a62834b02dc2e085c30df1065e0968643100e1c2c52e8a611ce61cf4415862681e704b404f804119f5027e0d282d1037a073c0e5812d1ede429c07b80f3011e027c0a785cd162e296a079c231009203cc2268475039e072c046809b09222ada079c231009204b425581a5037a3dbc07980f70a8e429c33982d105960b5c32381cd03a2073c0e5808d01360b14378873d032e1f843e382d2832f04b433986470392072c3188b1520d21d2400987af032e080410b835485a7297c575839915110b160e8812d0dbe0b1438581650f922b8a162c6730392072c4238197080222cc3bf8bd90331065e0cf81970bbe1a642c94231834a06f40968f6f01ee19cc32381cd039207440e781cb18d21bcc39e88af1162026c0cf41a5806a06f415481c9039604b47b78539034a0b1416980a70e8a110c24c823107721dfc17a83b7074e097449b893911e23b9c077814b039e072c23c808d01361334190819687730c1c01a830100aa02341e7814906d33d6c4ab4231825a19cc0d282c5014e06f47b782a90c8e07240e881cf03961c2c39e8d3d0de20ee43bf81fb08f2023404d8a5d04620da2221c12d0ce6191c0e681c903a2073c0e58c690de61cf418343698292052c49942318406023429c803502460da403488eb1ed603bc0a4814b079e067c09c83070b76178a0d2c231034a04b40e481cb0ce607f410082171d2108c60d281bd025a3dbc29c82a90c8e1b2416e89150f5a1ecc4cf8673162a07f437882010c32080c37d82f508f2261c2ff868a834b05440de812d1ede14e401a8647039a07240e881cf034a1b2416e89150f66237c634808d1df106960d282cd02a206f40968f6f0a7200d41548647039a07240e881cf039619cc23c808d1522110c077800308d2019c47589731e8208c2234c203040e38b2221c151006a04b432381cd039207440e781cb122a3c5c46f89d1046301fc03e8499035231a439e8b88834b04b41188c8f095a11d40a881cf0396013c046849101360692118c1d1039e117a0d2c16714a904b6454812d0082192c22385b9088606940e084af0462125c16941a5888604b40e581d10e6e06942cd84791152192c02084470b721c040dc85e5095e118c68c808d1586063460380db167d110e0d285c508f222a424c87010cca22ec31d844304321b3c4d78b8b011a137a221c12d0c9601040e0823105a106960d28701115204b40e581d10e6e0104325844708f2073c2dc84af08c6370c269809b1585069623c88a9025a072c0e88737034a1c046c9843988c628a21f8c6310e8e2d8c7268782875f0a1c1bc412d91520694380812d0e66172c1d78da507e212bc2dc887687e3172c39988a90e02118c23c8dc2875f16cc31f8b32825b0ebc01a84c911521264380866507e204b42e288c3166611a42358439011a11e426f896d12de3d044c684d91d1e18745c18bf48873) (q (ReplayFast.packedGroup 6 0x2acc0c4844380ee35ca0c4cd830e16139c039808b1ace2fdc02c818917310f463f58bae877321c467e826a868f148c2c9419d833a10340ce823d04820d1c0e486ff0412201c6c187eb105e15d4434419d868e072437f83d1033a0ee42e185bf043a110c1218245103e2f42221cc9f178e326c123807514f50ee61e883b9068d06761e88347039204b41ef8095033a0ee65418efd10d106761ef83d510d6160c2e185b50b7e067410e8443112a223c16b8bd507722f4a221ca85179e01d465b43d1868e08e411b849f07be0f741e8849f07ba0f7c0e48347047208dc11d886b0dfe04e42598a8310d21fd43f987eb0992136444784430a1a352c4b2837d0312301a26cc3df1ab60df41bd8c271a6a06247148e01112a382a264c47108fa243c4018685111218c4642879f0c2d12ce11d8239025a16042da85bf0a26145424a8452893f07241a38239046e08ec37f8c671562015c02d8b971aca16ac24f88690b8616fc5f980751add127e37f886b0b1a1fd43f987eb092a360c221c8030c62192430b43d187a2170c2da819c87a32a0c43487eb06e50d1e41d81c90dfe0d1c1e88239046a08ec6e68ae700b632221e8c3d11076072437f8241047a3614206c3dd04110f461e881c90dfe20ec206821d084f310c02d8a8c881b091c10e8cc687a30d1c41d821d19650ee68838778874f145c0248512868f087441d81c9025a1bfc1a38cc7048a13fc6528cc3112a223c6648ccb03be076c3f28778868f20ec0e4812d0dfe08e411b823504762b9c6448d8507be0d1c2738de9074e01d461443a78312015c5db4347907608dc0e486ff047636141ee8471074e08dc37f823b1b0a380c4478239068d0e9e41d81c90dfe08ec11b8d851c06223c70785d908e2126436889a7131a2cb43bc43478dfe383c09685150896114c1a3861f18921ce20b4c1690aea17a21cbc7431a550b4e2438ce70d6508ce2e18866846308c464e8891193d08c644a889319810726733820b03921c6411090031bfa07ec0fe804f04661fdc16982310ed62b7c24c85bf10ce3dbc02488bb0a8a426c1cac03506110e2e46686f2870702541fe82488613054441f88fb00fd08c6169820b1cce072411081fb04661fdc0fe804f003637f438c831f06120e0c1c585bf0dd213ac4338e73131e338c3548231100a05440b38a60871708840fd87f703fa006c379864310ce170c2dd80fb050b076c0e5828487070c241058e67039208840fd82330fee07f4027831f00a21c641c1848f19ce1ac44168f9c870715d424586dd10ce1bcc73984990c3231d445d43098416399c0e4822103f608cc3fb81fd009e0c7c1ee82d320061c640ed81d307ca1acc593860b0c1e18ac67385750b5a167c3798049061241042d08243084d0c2628b8243012a04a40a7816316c10b4e1058e67039208840fd82330fee1c64043808b011a09241fe82d30d662c9c30585dd072e1bca169c20b1cce072411081fb04661fdc0fe804f01161c64043824907fa0c7c046900303b6074c24384890cae04ac86d82d30d6218ac40282a704f62e12169c1c9011a1224045820b04421c64043824907fa399c80181fb04661fdc0fe804f063e121c32b90db0d52402c43385d70b860662142c54305c20adc0a88be28467399c0e482210e321fea0e4c1df043a20ec11982d3010e0c241ca828507160ee41ee81c907060e9a1dcc20b1cce0d1c19e438b89362c921c1c5151cce076c7838382867b18ac5a7428585a60e541848087046620ec10e820b1cce0e2c0468397050a1ac419e882507ba07243bc83a683930b4c1ca8309046620ec10e81c9046e330c4488cc683930f741698395061208cc41d81c9112236121d3cd89046e332219ec1df03b61f743e2833c850b077c0ed862b0d521f743e28284872f012428b4395811a1cb21c5c21d107608cc1848e6707072cbc1a3c1df03b61f2c3f2833d9c1a381c6648897046e3622184c20b1cce21ac184823b067a16fc434857b0fee1fac0ff86b1002e18ac67386b91eb10cf6184823b10d60b4c04382330416399c19e88690fee1fac0ff86b107ca023400b801b0c32339c23885150822008c225841f12d2203c45d8f59006a2c146f387b3212e3aca19ec309047608dc43582d3010e08cc73385750afe0cf424d85150c923cb4229433d8b76170c6b887a3067a0cfe5f78c0f112e304219ec15107a10c26435820b1cce0cf2169c233107608741058e6705a621ac184833d9bfa07ec3fb88690b763d62184c21d10760b4c4358239046e08ec51887eb10d2170c2dd830907be0f740ce836303fe005c7ac430994a20b5e0a888ba85a70b4c11c8237047628bc55a42d399862a341238243198e225c6524233907608741058e6705a608cc184862b05ae2a3412386b3198e1c1428042d78416399c11c823b15ce1acc38282d68613077c0ed87e50f962bac11c8cc885a7082c73385b510d20b4c2c487eb03f608ec35883e50c5641d467342339076082c733808b011a177439682d706120f941198b27046e1fc40fd43098416077c0ed808d05ae247c3f287cb1ba2016c64642d789ce13e40bc423390760f7411982d70116015c0c48b9a85af20ec1ee8d850e0a08cc5fc80751aea139c02d8d6885a71fdc867425f8b86170437a423183ba076c0e9813719c6340c16782a704d107261058e6707ba) (ReplayFast.packedGroup 6 0xac405384150ab203920e4c44d218906f60a88dab17fa0c9449a81671b52351408c86a9023a39ca0d2c70b1176126467187cb034a188463a41a5a18a339c15888a11e25062e08b8c4d08c612bc2df85cb0391045e0d281170e0a126c1184117833a069408b870b0cce06f4321885703521bcc11f824704be353c14287a30316347c1c78c0e850b39946b88ddf110a37842d4882d0d520d9c30b8e7319d61eac1268d1e8317353c3d18d1f06f635b4178880d03160234565425f8e1620d426b889709a20b5c04188fb11be31144a683a319c60aa445d82b1218a23547594247834a045c3858667037a190c0ce81a90de608fc41a885b11760bd40a889351cca303c124888b1ce61aa460a423f90b61c2c03b84bf098612f445d8151047e24d412342498562029c3a18785074908fe45d815110b6092452d8aa702ce15f42c78119047d092671b8169048a1f2c671424580ee314c6d341bd822e06740d28077037a091425f84c31d6e0cb43e4816918a62b72122ceb70b961f240b48dde837b054415b82450492170c2dd833f17c20ba417081bd1edd09260a888670b221fac0b38c151116303a122c1510e16199c03b84bf098612f46f886f3048a219c2c88167048f296c6298bfc848b05442e185bb14b638dc7b742439a060b3c059826c847f124c247811d2189045e0d281170463172c6ee4117834a172c08b88bb1d6e1f240b48dfe822f06740d282c50b9633043738df102a230742e181670b2215f42c7811b0232045c43384931aaa399408e87cb1a0609b43d18dfe839320ec3828e02834b23a40cec19d10761c1424d8de8833b37c475141699be23dbc2228539019901de0b4808d00ee06740ef81dd03b6074c0e481a5093237c463441c9833a19cc110807703be076c01a8df111761f8c3e486f11072091c57541a582d202340e484790e1601dc0ce822100d206944e9807f01020ff41c38399156a091c6c241a5839205a43858f4112da172c26f418984de15dc143416982d206744664169833a01dc39181df03ba076c0e98f530de901de0c4859b03121b7403b8169047e06740e481a508f206a4123808d0485069639181a8831301dc0b4823f033a07240c48231048a1c8c0d242458116174423c86be846306240ce816900ee08fc0e482310e1611e41228247058a36e2122c19d047e01dc0c482310392023423c82438b962b02118c095046106260b482190312067433981fb0fee08fc2da85e310ce1c8c72242318e46144a03bc169043206240ce81c900ee168c249867108ce07f203bc19d0e4608c403b83df02d2086411f81890392076c0e5867303f607f437980170036190c43385c30b760a1408182db1d2211a4205832e846305a410c8189033a090a03bc169043206240ce823100ee090e33787f703f508c60b48219047e06240ce81c9048e02540d4867303fa014436e849280ef05a410c8189033a072403b85a9105e08c486b824480ef090c0b48219031206740e4807704921c8c36b88e90f7607f400d82d121c501de0b4823f031201dc0e4424382d2086411f81890392005c1188243049201de1fe8807040e31f403b8a748487005c0b482190312067436b81fc846306740e485a9105e1c0a0b4c1c9033a062411f81690486097c18f8245100e081c1188c40863f07240ce8189047e05a4121825f0e1623a418f820707fa023433987bb03fa005c00d90e30dba16a43798247151629ec4478a84863f30ec61f8c3d048e1304532425f863e1c2c12f431f8e460254289824507a2201c1038c4084bf023423c8caf048e29fa122c7230705090e0ce822082d306740ef81dd03b6074c7a983df031206740e48243186a081c0b48723029e19cc67c8bc704be058a0b4c5d102d23272121c23f033a091412186dd0ce61bca121c24304e2173c0458a84847f08fc0ce86ed0dbe0724466870b08f232bc47485cb198108fe0e48189047e090c18f819d0dca16fc37686df03f607f43fb804f10ce3a44206838108720254275814f02c62fb43418bf288731c2c23c8d6511d2172c6bd43818b7e067437681890dca07ec3fb886703fa013c11f80170dbe07241ef8381070e02543858f6f11761ecc0b38be6881b090c0e48e8507be0e0404a870b18ae288c45d431f87ba081c742423f833a1b9437485bf0dda1b7c0c481c903ba076c0e98249047e07ec0fe87f7009e219c20684390706201c103831f088604dc23e8a91106609ec1538c4a8873053c0458f7f02c610e43418a48881b09240e48471081a110c1c18359029e022c0b18a490d022982221c2f5033a0f540e481dd100e081c205831f026e00840958fd300d510360e4843907063aa42064439829e022c0b18a5c881b201c1038c86847f067436f81c90e1608fc23c808d158508fe21c81c88313110c0c442318fd63aa20c4c189081a08d411e8241047e06740e481df03b6327c64e82310e16222c6508ca30fd6127c25185130b5220a43bc44a389523c4c4338798893f1f943bb4443841206242068235047a090411f819d039219cc22187eb105e1b742d486f30092145c23c870b1ac9110e0ce81c90ce6201c0c4840d047a090411f81df03b6360c7998a310e16110c25486e909462a1c6a0838d05ee34343d187dd10ce0124548857b092a145a0c4c40d046a08f4120823f0392082440383d11946)))) (q (q (ReplayFast.packedGroup 6 0x6740c581a50dc219242588b150f520724220419d822e01dc0c584b1042637c458a819d0dc21b7c3f988670b7614dc0e4c4490cba005c39e8edc833b084c6f8867304661be4112818b107209140e482b71072172c3e48d31033a381a122cdf10a82152c1968ec505c108ce03b818b107231342e582470509084e41c818b022e01dc096873b043a06943d286a303a2196c626822b1992330c4438cca8393054441c8ec5063e150c2d88c1a831701dc1198219022e062c23c81c9168a199c6f880490cba0c2445d8151044a091429c8b050c8a005c00c803b08be339c8628e930562029c08e825d12723bac7738949015e0e6c084810707ba084c6a8904a848b0c2403b811703922d140c5847919c61f2c45d85cb0092112c06683251bbe12e41228adc864b0c7c0a88077182612e46298a5e863f16dc2f1857d02cd0c2603b811703922d1411986e1043201240c588390f920b841848151006a2dac2a189cd019a237c6f584b900f90c266f885410a960f9a170c7c90b96012470380cd02d2150c75b423380ee045c0c5847903922d143338df100921be42e5823305c20c2443385bb0b8618dc0a88543182d0c262bd85890fe6185c315852f19cd0b862da85e305af15ec433423380ee045c0e48b451be2062c23c866700921be445d885b07ce05442e58077022e2d1433386f90466303c25c8a5b057b11dc11f423390b6199c08cc167126a046410041c980ee045c0c58479046620e40e482bd0e7608743d281d10cb608ac3e48cc8857b045c0c584790466072441c84ad0dbe01dc2e5808d08ee08fc1f38ae08393045c03b81a51be20722119c23300ee045c0c584790c9222ec15e81a5088a1104671900b002e14e417042bd917608cc0c5847909320af42198011005a3d64083854d16ad0af623b818a8467062c23c886e839311142208089065a005c018853902a20b5a0c5c11700ee062c0d281c90e7a197432a8c9101120cb4219844d020e2cda0e4c077022e062c0d28df1046611142208089065a005c018853902a20b5c67182bd03920b861588743142d0b5e0518839056e03bc4888f171dd627445a187910f8a3e72119c077022e062c0d286671be2112c15e82d7046602b430b87c50eaa1f6c41c8dd11b761b844338cb10b8601ec604423385ae112c15e8077022e062c0d286671be20c2411987c905c108ce159883900ee045c0c581a51be205a475b861702a20b743a48d1d04662f7a184cdf10f8a1f6c170c2b31072374468d861705ba1fcc2a0854b10cd0b5e22582bd00ee045c0c581a50c56339c3e282d705661f6c68d82dd1d6e172c85d875c85af18ac3e281170d3a183c41c80770316069438982d702d21f7400c82eb05de09a216bc6671ba2373c3708308857b01dc08b818b034a1c4c6f882d7106a0b84307862f0c56339c18f82bd0a72172c3e5875c857b112478a803b05790c7e30c8c6311750b8603b8117031606946f886672016185c45d82b100ee045c0c581a50e8e0b847b781690f961eb468d42e18e7e22ec05382b100ee045c0c581a51be2199c16b88350df208640a886fb002e047412e89371dd63d1c4a4839b1106023427142d79176054403b8117031606943338df105ae1be410c823105c2402c30b82b10492347408e87ad002e1122170c077022e062c0d28df10cce0b5c11888bb02a23034350869d1ba6201417085b70b96371a170c151181a33e40b342d79176199c6f886e110b60b5c30786a10d3a18ac17087b31bfa1122170c15105c20ac405b8c0b061320143b542e182a22f7c49a81fa85af216c45d86671be2402c1588617117605443d587a917be112449a8f76834b04b45a281788317045c03b818b025a1cec41d821d03a21894320822b196616fc435864d0c2e1d3c434418b8316045c36f81a510721f143ed8dd0834b045c37186d91be2062c024849900ee22ec0d280f30e7a078c32a865b1ce60ac416c87cb1a35069645d81a50c32339c16881c90f9d0b4601a808d0611069601a81512016069c053808d061201fc11f843311f627ac00f88d08317012408b8077034a37c436f86d9031620e4118418b9be2045c03b8d9704620b4439e862b011a2b1c226818a85a3195405682e305663472118c74719c6185c32a873c834b045c03b812d0e7620ec10e862b03a219041158cb30b7e21ac3268800833b0bac1704117833a172c08b419d87ce16d42d9819c822f01dc08b81a5011a08c404d80430096097c6db8ddd098e366212fc49b10f108c656d8acb096e2b020d2c1a50e16045c03b808d04622b0404d804b1b22113411fcce7031508c604681a50e1601dc08b84c708ee339c0c580491571069608b80771b8611e423b808d19ce2b6c0c5c09b008e012c2194117834a172c08b8c4d08c608fc2df80491b4a01dc0c5808d15b6026c0218f6f16a6097c43382310af6124a12fc7a10ac637fa11fc1a50b96062c08b8c4d093211c470188390c86334c04684df12da3d0411388ba834b172c0c58117034a097c11f4285811a026c570425f8dda20e462680491b56135462686ed10722b8403b809b048f07940f087c90fc6381a11fc1a503161c2c33381170ff608c62df88670af61fcc7828ce71e2506f61ac8708834b062c321870b0cce172c08b8c4d093212b402488bb02a200d40d281bd09aa01fc47d8f1b0392) (q (ReplayFast.packedGroup 6 0x97413782f7023a047c67a801304320cf41698beb20b61cbc47d87e6882b045c067871708ca029c158825904ba09bc17b811d023e00d467a801b0026086419e82d317d620fc47d87e7192d033e23284491176029c15880cf122a24dc1b1c25d023a00d420a80171609033e06785ed089222ec08b880f11be344472f821d02a206ee03c8084819f112445d82b108ce0d8c0dd80cf2146257a233c44906c6119c261c2b11175119e17b89131dd6252456c444986c60acc31d87c50f6a05cc4e389bb019d0d8e224836305ee119c4a5851105662b620b0c021014a0582260c0a51785119e224895d08ca123c28844498c7614421b1c8250c5620ec0dd895f1a1633d4224821d067a1b442338078819f33d4067862b104a130c19e84670111053600490c10391033e08b883b0376257c67a821d077e188440789bf128e3f344b984650f96123c3af87650ffe09bc45d8465014e0ac40a680cf1c3209720ddc11703760d8c1dfc4531c550d8e26a81bb19ce13043ff8cf5022e20ec169821d0df601dc1b189a90d9a1b442f78abb023a047c00b8b3d1d490d8e13c84651cc61f2c3b140ff803603fa0ddc4d50822008c10e84c9093206ec20581c90f8a05ca0ddc4d509ae20ec67a821d0992209c40b8cf903760efc08f81fb00260d8c1af8d3302a209220ddc11700ee08ac59e81bb094a128483984468993188401184c90841136631781b3805606ca26bc4d50c420874011842108ca104431080231076132424c842308e225ac37d86d1135226c44ae8de7091e22ea26ac62b104a139426084710046130c264841c8987209431584e5022e13a426144c9889605e2263c6670e2e130e67a833c8983045c24384e488cb11943a287430a2101d603a899288cb17e426184c10e861d1430281a71a8e008405284bc852f18c4106829708c9130e3a184c10c621d1439f8f4289831d1445d80230c0a17c44c582fc897f203c72c44bd843a07248578b1c8973045c22943e78b220f9a259c93d12e612c615984a38f92091a24fc2b30739123e41c82b30f921e3a233c11700ee197427d87352169112637d86ff1cce33d435844438e8e1f448684439840e201c63581f11a810d2609583488313062414c441b80ee419a206c6431631102e0d385e7014a23e40078085127228aa1f3c3e711750ff61038efe87cf160c08b8167081a18e422183fd106a20ec33783e70432233437c43e78b06059c206844307fa20ec0a88117119a19bc41a85f70c7216342bd83e71ec611f424a86fb08162fec48584ed10ea3012205c44b0d0d0ff60a88117087217f42fd85ed02a207243a7858d0b1215ec2c1821d07fa126404288fb11f2237c41f89f5129a3ba4438840a87fb087401181510392045c03b86870896116422d84490836029c1fe441b822e106a224c0a31ee9110e20685fd0bf605442c181670392045c221845308ce087424784990dee1124044448f810a23e46fa89f513623cbc715440d82a2160c0b381c90e9e045c324840d08a6110c233821d091e12640428df513622c7433a90fe891f1bdc04481790146041c58e90ad01cd119e2298857119a31c44fd89fd0dee112601080a3020e261454f4443822e114c324815103921d3c03b8835107619bc4668c711ec6111437b80210146041c38e80190076039c30b89110c3218c4482892d0f963b5406f827b063a3522206c64902a2160c0b3874f0b1a15ec08b840d106a20ec33788cd0df20f9c7b1821908fa1254343871d0a0a185c602887510f6220c6058c0917da1ddc17887e4881b05442c18167022e103421cc58d0af6215c46683e708fa1254606440d8cea008c208864902a21d3c2c4857b022e01dc10e840d09321a1c277845b1cbe257c4b48d0b1bce2c7418e8db50a663992206c21d082205440e4874f0b1a16242bd8583010a23ec47c8df511be20fc4d8894d0daa180c82d89f501423ba4205c3dd07410ff618e8db487cf190c38b88570a1d0f4615482cf02a20e6a1adc26906b609b20bec92102f90e1e16781bc87070ac44c34381814a072445d8151020e0ac4072433f820e00940518ce101cd0c9610e8b1c863f18747ef8b2c861311c481142e19072362c4328d8685a31d847ee8e8a850b3fc4140c7c5048f20e43c88b6b0a7218da122c74d05020aec873423388961082118c63b1639089629c8540839300d445d41bd9a06439a0d2c01b0741067605990e71d3e185430781bc831704b4585411f85ea0bdc3b94117822e01dc0c584b1033a192445d81a50932118c0e4873d0e761a9c34a900b095a1b8c30b82d10e9e1d4424581fb03fa047c2c941c9822e06940c5819d1176192403b84b103a2078c32d82250db239cc15882d90391089608b81a50316118c109819d1176054403b883b043a2f241158bd684273cac36f41c9833a22ec0d2818b189a0544324811700ee172c5f28d2d17921f2c36c8230834b067445d8649022e01dc0c584b1034a07243398e730df208c415882250426078c32d8d0105b2041c3e58b288427067445d8649022e01dc0c584b1034a19cc73982b1162a1cfc39e8213088a110400b8539142d084e03b81170e7a067445d8649031612c40d286731ce6029c1588b150e7e08c437d85cb0f96084c7ac81690a921eb47628d2c8427112c2388017023a097449b808d1e8e138a0e4c077022e) (ReplayFast.packedGroup 6 0x28c20880210a7a257c24f41bd816604ac4d641b1822e06c422581bd133a311427641bd8362045c58481bc836308c40d8800f007a1d3403b8243037a11c423e86310866005401790a904d6085c1ee88070f02106c6354243836200840078999133a342c19285fb0bfa18ec12180a3006a23420dec2310dfe1994345868d100e06f2118c1b1001e00f43a68077040e0a1c85482670036349c0dc822a837b003c01e90a90166006c00a80a1003217b419289a9160a3c6c28e41b1801e0bd474883dd0256081c403834f127a2504685899f155a17b4192403d801e187419982f5007a3a4413d82071d163ebc556403d86660bd401e87410e7e003c3218231059e06f4748880300ee0f741038833083610e463581b1042d08c61188333801e00f43a082430146181c30285f90042045c25e81c902a224bc29e891112be018425c810701ce0b4646686f6858719948144285a0122352123c2030ce607fa118c2f5001e3a441038974807b1f2c01e82f5001e3a44401861d04f6091a01ec03d137e40aa067cf4f0f2100f601e80a30042003c8158107137227047b5897316ba2dac76a8d0304de099c15480ae807b00f4401861d001e02cc12187c5019e1d844dc897305020aa413687550eae1f6c3e288390a6615d42d288671c21032e09280ca819f003c12187c5016600f4401861d04de3a7c1548284807b25f430e8021001e045c01e832480c318740108430807b203c2fd85fd0c76090c68880a31309003e01e800f058600840528279019e19941688b2d2052018460f83331352033c161800f007a11942d78beb05620e341184333807a033c00782d1165a19948148061058609e4052802121c10b4601e80cf058609e4232899d1cc627ba067c0cf001d0b0e00780cf05a2003c01e88030cca1bfc23e890b165a112c4cc80891a160b0a168c03d08ca045c25c8e2b01120624161c499001e1bfc41d8251843a1b420c4c1891351003e128803d001e069c08b847d08520b0c053824e8587003c168844b1cb2257c4b982c285a3003c01e847d0852045c65a425184a2045c638800f007a119413c89ef13723f342248bea84a300f400788030c3a11941588c0304a1094e29c80ea84a3003c053838a848f081c16841899cc640aa0a6c4110665003e08b87170cce069c0a682f719ea0b4c208802303120d241c082471272003c1298250870312c40e44349807a199c08b8717029a0bdc67a82d30c42008c208811d002e27344078df1119a38d42224189834e029c20a80350d79053601e84170f8227440a682b30501053608b8717007a190c46688bb0a1e06a40a88835049100f6232803d014e0ac40a68349031209747758949022e1c5c3338df1119a054480f4349829a00f415881170ce60fb41a48df1119a00d41c08929088a14e400b86c908263c5c31889d10c2e128c3a34381807a029c08b80350896114c208838087db00f4053814d0717069c08b824e8703069c01189e91cb1093e4668c71011200d420880230c3e11f422589a512d2107a0a6c03d0562045c41d80cf0cca1bfc0a6824f11f6252c4ce89a9006a054410e90311ce202141d186cd1aa20a6424c83d50bda02245848e8c849f029c0d3817b806a416c6a3414d807a199437f814d1352008441d8035043a309436685fb0702179c488414d9e3600f415880a702f500f6232814d031200f410e83ec807b05340c482f70ce60e2c1278203098e0a6428080230c3e11f4233803d09ae0acc27f44678046022c03388eb11de3d0462289d308ce107a280cd47098f0e2c26388ba8993127c20644c7814a069c08b82b3094627345a4848e89672334196424f8966093c45d44b3829a19cc17a81fb043207fc009838b05ee069c08b8edf0fce0e7c05288c1091f37c4466803e873f0a64397438b829a062408b81c90566128c6f888cd007e2734174c80f093d093e15989cf0945062617b8117073d05361c58939029a062406784c883130624232838b127243c4054814d1342250c1ee81a700ee081c403834b069e09bc091852b01ae3aac00f80130056104430f847d042e2ab445f832f0ce614f420481ff049e0ba47648c588717123c0c4838b100e21f41ee84c7096622ea263c20706963aac24fc61f05f90e2e067838b082f0534264438b9dd625240c480cf07ba0e2c10c8ce31072127a1fcc08b0252264a1c5c117019e399c38b82f39be20e2a0c4c117031224dc3e0897d13a20bcc1cfc0cf098d0bce161821d04610b0e25888ba8313062445d403d8c861d1c03b872f004e00ac01686170c4e105c01e83f905860bca0c4c48f029a132423281890566430477780a5073e135c27fc95f12e6128a1cfc839022e0f7c0a7839f1296253462288df13a6126404484ef889613b672c845289af1cbc01684d58c3e10c2264c667048d123e10e8465019e0fb611889a912ba22ec31d848e819f399c0674231846222ea1a4c46507ba081c87883ed0691091e20a824708930acc45d4247882a045c067871708ca1124001825104ae091c67a833d05a6188445d87c5050227344e3880f125a108c3af84711409119e22584990111091e13a80cf19c6033c41c83dd022e1c5c3e4824713a225446f888cd03520e72128c117019e1c5c23282f704a233d419e82d30c4222ec3e289ab0501112620a8117019e1c5c23281a704b2))) (q (ReplayFast.packedGroup 6 0x3c02681a5070e20e401e8871022e01dc28380fd10d6090c25485bb0b8602247a2809682e31f242e78f071af903f65cd8d8102e22cd202bc07b001e01340d28387107200f4438811700ee03f40de840f03c2078c0e681d5048a0aec1788f6d0f8a3a7c30a860f06b20d541ab8e11191a2ee440180570d6e06742818aea837b01ec007804d034a00f43978011032e3a44007803d0772184c2234197809a01ec067800f034a00f443880f71171033e01e81a5009a1cbc007801110e203e415480fb0a7200b4009838721922734067897d0c760c947c540fd834a0134007803d10e201dc12185bb0b8603f4207872f002203ea07ec2bb01f901ee007804d034a0e1c41c803d10e201dc03d8409048a0aec17888050f8a09a43aa90111c2203f4121407b801e01340d28387107200f403d832f032e1f246c487db0e9a091463687e30c4e19440f84197801e01340d28387048616ec435863680f700f400781170406081c733807b0e2e0b4c3f78129029e065c0de82430b0a170c8074243801e01340d28387007a21c44338f550d2506f6007804d034a0e1c2ba82d6832f01ec08b800f040e00f41018e670e2e0b4c3f7814f025201340d2838710722e6c5fc8111032d01ee1038e67001e01340d2838700ee20ec10e886b19b6329419583411a8601ec3a6862b167a185a0d2c00f007a33f4146841b07ba06943e28839100a06f43ed8d870fd640420dec7c503671f6c6c441a5809a22ea09bc62f041e06ca026c03d022e0134016845318e23f3c044883b0dfe126401a8151043a194c042404d801e00f44388077009a0f9c6818fa902a204dc41d821d034a0bd41dc826d07ba1024166822b178e433465241a5826e087441d8151006a01340078d03007a21c408b8b4707ba37941d0849912962c4c0444137801e0134681803d022e2334044845b0c6625a44938b47026e04a42e781091661013615b80cf1072008c208803d001e045c01a8151043a013445b849901122dac4e689d1101e254473883a3074a33f46a883d505ea0dc41b683271c69033e01e800f022e233404484ff0c6501360a88035056e00f4007821d010a23ec46f895d129a06f4738889a807b01340d2803d020e054401a80cf0256008466b82b70a2106960268151006a033c09583dd014600f4010800f100a09ec0ec8ce70192240c4838973128e24fc0de8353069a340c805820305ea20ec10e8e67034a07fa0ecc4110c42032448188e70a7a270c3038766819f013401e800f022e01dc0678e671f1633d43b58017003600d40a881b9045642a438b82d30c4207647b78df10a721114225833e83b3003c01e8e67022e033c3b581b900ee08ac46641bd856e20e472440cf809a028c01e800f1d223e2c00b801b006a0544854826d0c26340c41c87c5056e111c29c80ce809b00f4007811700ee02cc02688bb10721f140de81d910d6090c393828b1cce3a447c58cf519f20a041368e9f00a2073430787550eae1f7469d8d5f06f60e3c6c48c2d06ce103c0ac90b505a312242c9428b801e0a2a121c1d9037a00f4007824305170b2c140c00f00ee399c115876a8487090c0de800f016600f47338e9119ea09b430786b0848722ec0ec81bd009a1f1441c800f016600f401081170ffe090c67a8e6705a5090e31d87410c421d7c4dc89bf12e6203c3c78e671d2233d421182a908e209b430786b283b306f402688bb0f8a1d0400780b3007a008408b86670e2e076413782430ffe0dac1af82d30c423fa43b2847113721acc4b9860f13ee0a02121c1d904de045c01e87170cce06f402688bb0f8a1d0400780b30042090c3108765137226fc4b9880f0502108c154847107ca1abc307835a83b3045c01e81bd1176013400780b3004207641218621051611c4211895f12e60a0415488b88517045c01e81d90e2e06f44b542438e2e199c243821483b306f401e8827009a142c31b41bd809a22ec3e283dd100a09ec09581d9048606f466c42439072003c059807708120aec1788e9f19fe03f47aa41bd87ba20e40de8cda83b304ac026880507ba22ec3e28839083607646c38d89037b1fac0de41d985de0a9c0ec87dc837b0f7441c882d0aea16b44338b9a80f720141ee87c510720b843f8882d0aea16b47aa8b9a809b00f4288800f007a01344358f9c809b003c059874d00f609ac145826d107201dc12290a9081204ac1ee803d17362c2c09e804d0ca21f246c4404d801e399c08b80770cf200e4049845b009a004c35d820080f720e403b800f048a02cc854840902560f7418d807b1d4e2e6a03dc00f063a0c6c03b8245016642a4204812b07ba1d3401e811710d6219c2ba84a90b8605145b08b9316161bac03d8b70836317dc2ff878e807b003c01e874d0486268c4a281b1016642a410381bc8363090c4ce8c4513323dac0d8803d0042045c051834905a219cc1a742d182a200d415b82d101dd0d3e007864309aa2a421a4c243133a31144cc89730362003c01e874d089639645b5840c848706c4007803d0ce6090c6f88a908487003c01e874d048602cc8548207037a24fc199cc45093d090e23e861f0042028c121812b040e201c3478603006a01ac82d88ee848711f430f81b10ce6003c01e874d00420a1c74890a904ce054400d82a9048e080410c82310c061a2c3478873111a27841d14231806a) (q (ReplayFast.packedGroup 6 0x3c8448fbd0fb618543ab81710b9606740cb88270a6506762458532832f339c10a86b7048208fc0468c0115b905c66738487216a121c673882708a6344a0b5ce4b19ce42d2087c7c70eca43544dc40ad8f861f1c3a683c480ef1d34852406980ee3a4403b80690a72065c1dc4069821e0aa403b8cfd070e05c431d8e75107a02b424c806902d626a44ae87970e7e2d1a0b5c00f1656406c3078b46821f01dc67e80b3117101de0568069119a067408782c7141a05ac0568069016612341888fb10c1e1cfc74f826f0f8e18ec7338eb700923cd4715808b025201dc01186211c861d947ed8992833b14e4087848d032f184c2a0410f833a008c056804902e2065c0b58069001e390c0598e67021e22ec0d2883d0c761d043e389c721de1e3c75b81be821f399c0348e43015a1d34506828d1cda20643c1820b041e1abc3eb867909d6043a0d2c92d1256188445d84230e821f1c238875f0ffe1aba0cec16b015a01a40248e2a832f02b403488cd00d205ac31586250c1e182c30c800f1c8602b424c80b3043a22ec3a0883d0c761f1c75b84a50942111c29c8547208a1e3418d831d139a164c43688df103a176c4628f4d1202100c3f0417180d22334056416b815a126403488bb119a19940b5861f08fa299c50682c71656342c45f416b815a012403484a1119a129475b88bb040e1264059802d1a8e007430e880b009e05ac219813b0c1e26e42468d0b165505ae33280ad093201a40598471090a1a3c4cc8d0b16560c54840848c8277351c3a087c70ebd045e10381291d0d02b60348eb7022e0aec16782c7055204ec85d86730112114c319895f12e6003c71f8df108b61bbc37988350f221f1c7dd80ac8277022403484530046045c16782c7055218ec41e811b18da0c6c0b58525027505ae0348089022e0aa41678453004618ec163883d023631b4146874d1d6e112c308860d0cc6111c29c876f1cb23a444b3895f0ffe25cc81d8782827701a4044811705520b3c22980230c760b1c41e811b18da003c15d82cb089604ec30f847d1cb23a44103866512be31144b38947133a1ffc345831d0df605ac43685c9022e0b1c167883d00d2022422c845b1d6e003c15480b300a211bc00e84f900563d3433c83d5047a3f420b5c08908a6112c72c896911ea081c23e80230aea16042ea84950a26021c033413b8552114c011863b107a046c22c845b001e3334736411b88a610443a087c70c423ffc71a41178112112c03480b3141a22ec75b84530e821f1c310810b0a72152c2a380f9004610844af880f12e626fc3b2875f04de1ffc1348e9f022e185430787550236004c09d80d10c7643bc188413b90163a42068c71701a20b4435741179ebe035a085ceb70ba50346335848080f7190c339849d001e3e4a03bc7c70e82201441b8ed107c2173c7cd406981663adc03d90a700d20b1c0688f3480d3042c046800f00f618dc2a380770112112c75b88bb00d2045c30f8475004622044b488f500ce0c84101820719fa1004131411782d237c404486671f3a1c543e386f3160e2b3c57184b720ea2b12034c08d001e01ec75b807702d237c404488bb08ae351c3e380690cce1c5437989df159e2b8c25b8ea080d322ec085802d1a8e1f1c47b8eb70166007403b808908ae023403d816908f2045c034809b1d41045e10389df03d629ca085ceb700f6429c068cb1710a501ee03b80891d6e04b403d874d048a2834146862b058e0b2c00788190f0605ac0ee804b09363ee4115808d150101ee45d8eb700ee022406887c700f503460668e211eb901ee24d808d025a399c567804b1ab2026c11c8cbb03f6087418840779d6e22ec059804900ee04b403d844d08ee042c335846b08c6023400e80d1156e009c315893a821701ec23b844d00ee012445d80b30216045c78280d10e9a28341468c6d058e20f46cb87f70b7e2852068c01308ee113409687410f8e18840db880f01a203544df8b9d19ba3e2c1a2875e822f2e3403b410b80ee02cc02b407b80ee3adc059802d003a11ac02b407789323adc45d80b30c6e429c255808d0a8e01dc03d802d0a52007408580d702261dec2c9410b80ee22ec24c8eb7214e12ac024808d0c6e151c059807b005a23dc00e85291a8e42ec13f810b040e41a4249860f0c521f8423c87410f8e08bc4df899f101618747298c7703de4112085c6370a8e37c475b90a70166339c33386170eaa098484d815301f1033e1018207021501ee226802308ee01ec20e85cb12d223d403380650406048c067874d1f3a14ac1038ef0819f1d043e3852f1ff2169467e8e3880f7113423b84db0b2e255203bceb7214e2c5c3c44057895e16e4420404d840e423a01ec75513ad003e03b8117001e00f402681a5070e20e402b83d507be0f7439780cf0022009c015802d02b2090c03d859509ee133c09d80f70a32283429787db0b4a381c4478e1080f7177409d80f70a3214bc5064057801e01340d2803d00ee01ec02b872f032e0044013802b0277174c33c80fd8c82150202bc057001e01340d28387107200f40ce8c6d0f8a06cc026800f007a21c40d2819d1d3e0aec03d80fd0276015c1c3811710d6090c13884a902e202220cec07b001e3a4207ec057001e01340d28387107203f40ce808b1569067602681a5007a090c2dd85c31a66004479440fd80ae) (ReplayFast.packedGroup 6 0x1a401f80fb04f604ac010803911763adc19687410f8e12640bf861d08f205620bfc0fb0e8200e40348021007e04ac0b8808d0ce6050413d800f01661c54673899311d623bc4b98f41120e398c0648765001217b403f8149086d05c60a08039091d05ae035806308e2021c28b4159840e202c0ac416388e2121c103880b0c3a05660358fdb0ecd0506034803f01f604ac01080390c42049c09ec8bb1d6e12cc4668342824f023423b8fe681f703ec034803f0256008401c89f31f3903ee3a68039018b18c48554047801e17142f083db029e022c7808e2702fd00f62f083a6807322ec01e82a9107a087401f806900720f6c0a7808b0746253c492810d147500e6034803f025620f40078039008e031407d81a1148e02342f040fb818a011c01c803d059620f4007803f00d203ec0a2858f02a6067c2f08b33011a0eea07dc21d001e177c2d685ab1e9a03dc6528a8d199632cc046833b084e1cc472184cb192503de11d822a818b011c01c8069007e04ac06280f7028a15d42bd886c81ef16142c8886c818b003c0d085e1093602343d28a3e808f00f4165800f080a08ac01c8069007e04ac41e821d008e2dfc5468193011a330c58885610aaa157c6648cbf195a38841828140808f00f4165800f080a08ac01c8069007e04ac10e88b3115a3adc023818715da2de42b08b7a808f003c4598199007e01a405980fb0b76049a01cc069007e04ac01e82cb107a08740078f970072063c0ca8aed16fe2de42b088ad16f500e601e82cb1f2e01a401f812b107a087407b80c5025a126c73380391ab207f40fd8051009e011c2ba814516fe1e945ba4047893620f410e88ed095e32f201cc12d016600e4025804701f605e42a5895881ef20f40ac818516fe2dc443688ed0fd62dbc1948b7c818b003c01e82cb1f2e20f410e803f00d202cc75b80c5030a03ec2a580f7024f21b42bd8591028903de6528bd706fa32642d3831b028903162f0808700d200fc0958b7f16f203145bb85410aa2154c305861116e62dec22984fd0a12228c21786ae818b03dc0cd403d907a003c01f806901660314095803d027a072c0e781d1039a049c4ef80970bc205c40b14127816601a401f883d018a00f409e81cd039605ac203812682d705ac0b8c0b300d200fc75b80f902a63a9a0b5c0c5016601a401f883d007a04f40e681d10256003c523808d0bc2058e5d98af30ac22ee43f0877d0e9a439a09ec12b001e08ac4de8f9703a6076c11b823b024e04f45b68a471736081c19b808d1cce39b41538b86827b04f42ef85ad1e9904f60a290db06362752093c12b07b6022c09e8a3c807b02cc01e886d0b8616ec75b8102818b00fc03480b3018a049c0ac816b0256058a0b5c8ed02d5058e0628069007e049c0a9883d043a2dfc2d3803f028a01a20a0c91708a5049e41e821d024e05042c28591022221b45bf4141824e058c2ba85c302822dfa0b5c26d0eaa21b2062ceb7144900fe01f89c4817f019c032820302460db2056c8351aad01de04580c4807f3a4401f4061804a395a01fc07700d202fc00780ad0166421c3a087c70c3a05ac1128021007e38fc259844b08a605c4142847d04de1ffc215856d1d3e17140868e211a4100fe31d90ef139a203c4be80611656126401f417188961b1c229416b8f8e1d0430986391be209b4135883d055209bc5b240779d2202b40968069017e003c059802108f2023485487410f8e18746f8807712fe25ec478892d1bde1d946fc8401132901de05980ad017e01a401090a90f8e04b4339808d08f23a44007830b044a05c4200807711de019c0328203048e048c67c801700a20dcc4108541214e151c2c94077817e003c2008225015a02cc03490a90c3a1f1c3a0812d0ce6023423c8e9100ee0aa4185895d1cc63aec3c887651bf23adc2a090a70bee20d4137854706de386c1b8820311ea04e409889a30b261a2c25586fb1ec501de059807704de22e203bc0ad00ee18743e38741017e003c096830b00d202cc3b289bf138223c44c08e911d6e37c42a090a72176151c0b8816b095611e40d280f88367277c6ac81fa834b003c20081530b2620842ef813906e6068410180871d2905ae0348077015a04b40598e911d3e09f4141826d0c2a26fc4078fa511e20cb422b8455011a3d4c010847908d2019a05fc0ad00d202cc16382ff2112385c7de87410f8e18743b2861313722704112897316ba260405f816b1d6e05c40cbc1570b3905c608685cd0ad105ae22980cb07d6055c1e688351efa18ec25940cb821a032a05fc0b3211201a43e38741015a18741638e170eca26fc4078060815b01a405980ad02d6009405f86130c1e1cfc3a682250c4205c41638e170d8e1d94225844d137212cc4b9863b1da2406a0b8c0ad0c2a183c3a68cf5001e392c3108b1b0d6e18ec8778471204902fe034816b004a02b40598fbd001e399c0cb8471034a05c438a8cf516360cf430c87410846203c4df876504de02fa0d2c19708e2399c7de800f1c9601a40b580250a72089431b860b107a087467a86b10df6390c226849b1a2a10720cbce671f7a003c725816b0166065c0b882250c1613920cbcfbd001e01a40b5853511b905c631d8f2282d705c40b58fbd19ce399c30b8cf51c962c6c358872b167a1daa0b5c06902e21d343ab819d02d505c605680690166))))) (q (q (q (ReplayFast.packedGroup 6 0x7c06882b30e8a06ac3c987c31a8e1e5c41a81bf12de047e66a8eb70152007c0078673162a11f40e5862709220774024845f16b61be4025801d011a07cc55240d185661d1400f8613044a034408f8003001206643e181cf03561e4a0e7c7c30c26089430a801f001e17b475b8cd51a8e073c4e68791106a072c23a8169083e257c7a081cc839f0ba400f411fa18224dc407811e83330acc3a2801f039e095c0cc8936823f047c00f41cf8006184c11280d10e96183c30a801f001e07442f685f719aa351c0e78e3f05e608640f181eb8012007c24f895f1e821f9a0f1ce3f0bc2348c4b38207068a3a1a0e7cd471d6e429c66a82b3003e11d420f892b12de073c248802703ba2d6c0ef82e3011a026c54c41dd81122cdc6ca808d0932158426d40458b9a011404484990e51073e05481ce83a3351c309822505661d1400f80d103561e5c004874b0c1e18540df88f9001e20d40e58eb7214e335400f861f015207341968d0116b6073e29581f6839b1264747839907dd072e46686ee837f24ac24f41ab939a0666407811f893e351a068c2b30e8a069c00f8665107a18ec3cb89cd138e3bac860800d0c1200fe30f8d46803f003c3158819003e24dc4e680d1033200fc08f81ab107a18ec86087450566029c3cb825704de1e0c3098224835706ac01f8199003e24dc00788190c561d1c0aa878304de3a5c45d41ab823e00fc0cc801f126e003c40c862b014a43043a3878304de130c12a411f807e0344315800f05ee06ac733901b1db6047c395808d167a08ac73281cf037220f4159809b15361e94551403f8332007c484800f007200fc137828d037b028c083891a8333034400f89cd001e1f0c3e6883d0c76061c01c82b70a861e420c3c7450421034600f89cd126e003c40c862b1be61c5433388dd08e237c47ce8153033222ec0c387450566430466a82251dde002406887c30f221e4c41a85ed1c463d8c10c8499119a3a3c6a3876d11f5034600788190c5637cc7ce8153033222ec159801f126e1d1412b826f21823bbc0c380a90c6e151c75b90a719aa37c446e847104061e0c2d18d470e9210744b488f519ea07dc0338013011a23340684199801e20643158df31f3a054c00f8937014e0ac486082550e8e1f34137878282a70bdc67a40f78046351a00fc8f1001e206431580f71be237cc46e8f9d040611c40de8cd5162a14443a58749003e23346a3808d0046019a00fc00f0e2a199c6f98cf505ee0acc6f88b150e7e06f4478880f1ec61bcc41a885103d6034486087c11dd627444a4901f02a23adc11280a9003a1e5c00f802d0bda107a068cdf30406199c38a8003014e0fe403580670246021c04685e101a2054c0cc41bd91e2080c67a812b004201aa0d7c0a519ea09cc876812b183d063e0518ee716ba0d7407540f7843a03dc01c8151006a237c407800f01ea0214046807908a6112c0c740f781ee14440d2c63b0e8a150c4e48197939e064e77386c881ef003c40c862b11763adc41e863b0e8a0acc0c980f7034a1e5c3c78539044a1f0c309864b032e1e0a0d2c1ab05661d1441e88f1001e271c4e88eeb12a2095c7778e67034a087424d839d074a390c19c80748357003c17b81a481ef18ec41e862b001e03dc13b81a58936406a07bc0a505661d1431d883d001e206431582250c22184c32581a504de09cc3c187c30f1e271c77590c1023e03dc76d41a5814a0acc3a2863b107a09643e089d10f1e156c0108b68832722ec15987450c7620f475b897d001e2064315819505ee064c3cb878f0a7208943e1855b0c26192c3c1826f04ae24e45ae8197014a246a0cbc29305b6174a0c9c62b12fa22ec41e819505ee399c007881905661d1447889c713a23bac4a882571dde064c35786b108e2080c0358339043a0e720c9c97d117620f40c94195801e3b6c0c9c6fb04a1063e72188190c56399c3578471004610720c3c00f103218ac01c80a521821d1c3e6878304de096c01c87451175061631d87bf1e123b420bfc81b0bc2348c20086fb1b1a23220b8c27b0f8e1d043634159a1262422034c9b912e641443c6404d8e822d9201fc62b202d00e601c803f1cdd00f631d86cf0daa1bec41b803c807f22ec3e3806900421d0475b804d02b2339c01f827b007205c448488e711e2270c3b187ff02fe3c0403b820308e242ca0bfc0391d6e065a0b8c0690196065a0acc03902b21cfc246415982e205640b8844d00d200fc13d87c70d8d05c601c8d03091905663108069007e09ec01c813d0c761f1c3b289b9138212344b98b5d0c26032c1128ff6816718bc0d586b10d661ffc2388fe8809b00e401f806901660c4424690850e9a439401c803f091a1d3439f860f0c2a0c4413280b300d242140268453004204ac0b18433002606bc0ff8201043e085a0a0c6d10d9e20d431c863b16c503ee24c8f90809b0504385803f00d203ec30e812b011a11e40268f6907f905060968039058e00fc034830701f60c443398f79220a099417681fa81f739bc01cc03f00d2003c01c8021025603ec13d814102e20234339817f11de23d473189a302b2081c405861d08f23eaa0acc03f001e00e40348021025605040b8808d0ce605fc4778e6311d625cc0ac80fb04f61c5486287411d6e37c402487c72176143c3b288350bda3df20bfc04d0e2a339c4c9415982e2) (q (ReplayFast.packedGroup 6 0x9bc043825913ba03d20b3c01901563a940b3890d0b310476074884b109e20d40b7811d02de069c0118411109e14e445d80a703921b244978910823b069c0118621082222ec7ac80a7043a07240a88017134a09244b48431023905be071902081d3038c427806118da0bd450687b10f66007c14680390cda212c0968835043a07240a883a51296253462288df1cbe021424c844081c722ec324884b109a213c41a810701c63d6410e8151008203a40cb8d0303320aa45c880b70f7a22ac4568afd15ea2bec2a885351f2e2be40b784528333041c05180af199e24420cbc0a300c20ac45f58eed015d03a600c8151014609bc73080af1e36252c1d282f51ad609e403040e38f661ea429c88bb020e028c425884f043a07240a881a5122a244446f890501d2065c07184990109038e45d810701461924222891b0032038a0cbc21d08a6126c74740e9909e22ec0518107034a24444828915101e05440e480e9032e112c19f88d50c3e007a074c84b109e126402480e90a72066445d81070146240c7b581a583922b32074c8bb020e028c32480251eb207240a880e9018e240c7b580e5055214d45c840e982a20874051826f01d10666427884b043a065c24c88bb02a2028c01281c9020e031c13781991eb203a673080e901c9066645d810702a2028c0e4853901d2039a0cbc8bb014619240128441088a1ea43d98019020e031c071c26f01c601841344193825a12bc0bc41879c8626220c1c279059228ca050c0a1014e413a0aac101207e3c020a0c3eb1aa216540cd80871d59047e219847109d241e479241198c16060a05ec89b00c3003c0c3881b00c222ec15887cd02a2064c03d80bd028204641158199023d046603088bb032e14e436482b1001e064c03d821d02a202f448885490392061c5038bc50232183417281548283018445d8151001e1f340c9807b043a0ac40cb85390d923c6c4a58649017a2d8c41a83a307aa24544be880f003e19940c3881b02821bec46781998bc204240af8af68283050424c8e5f191d02f603081970a92003c3e6819300f608740c3881b11761ecc05e81b913e2178463940bd832e01843d98193001e061c40d88bb0c921f3416c83f107f6231c46480bd09e61414044419780c21d1c00787cd032601ec10e88bb02a2061c40d86491eb22e443db8011002e00640208a23109a0b64115829108861834100811903fa0d8457a810701ad064e03088bb001e1d1c00f812d160614e43648915101e3d0c318842d1c65061e03088bb003e061c29c819303921b24330891504e6203c628419380c2064c03dc8cd00f5064e00f80611176061c29c81931a8e187c17b82b1001e1f3433281c902a21b2410e8661122a3c6c4cf894b074a0e6c41a83d507b60cec19b85e10d121bec7a4419391ae064c49c418785ee018445d82b1014e19240d3800f16061b4c10e8151074a252c7fd88d702f5047e1ff8731119d034601088d080c3007c06880a505661d14007802100c2127c23e895f12d23f3447a825921da23cc03b826f103610041b8836f02464272030c0d10042047c0308df1003e0294339800f0c62185c2478479011a061c860893711e237bc0338065099a1004101812310361dd41bb418780c2047c247808d003e11e431880d1004219cc1598745001e0bd417b8187093212ac0249069002600a412382010366019c10c86ed11d63d04041890107260df42008ab4830f123c0468479004202940c3810d00ee049482f4187891e0cb440d84791be219cc31886170e9218dc2a58401030e019c4758fcd04b209bc1b88131084a0aac87441878c6e152c2a38eb71be2080c12383730036004c09c81f6823f034415981a705ba150c01a81510d9224444fa8a0f03ea27e2038c2190df1018600f81a70e8a199431d883d056601843cb89cd023e04b422981a5003e18ec41e82b30e8a01843cb89cd12fa2cac75b84990cca087461289c71dd623c446f812d01a2069c0078445191e065c3ec802105b6061c30482e50cf619f40388066830f0874007800b140e1f9c4f28b3c80c318ec41e801f025a01843e18187139a203c4be8b2b093213bc37b40618a7206942a0863b107a007c09680d105661d140cb89370f82203c4be89d116561e3c24c85570dee018422941978c26182c06880a505661d14007825921da311a0a7c2b30e8a065a068c2b30e8a03440a7883d0c76150c0cbc1970f2d053e06882dd0566351c0a780d105661d142a18986829f029c0d3801f001e0bd417b847d049e12440a8829917be057c62e40d181a218ec00f86651a8e187c2088b9f12be0bf208fc4110c3e1822068c2b30e8a007c08f8639029e03440cc826f04ae24dc0d5c80f093e2c620ccc2b3023e18e40a78cd50e8a007c0078d47093e257c4b48c451f9a23d44ce90c104ae06640d58203040e206c6a88e388357008c23e8e531d0e019c0918345010e02346a641998ce6335400f800f008a07ac71f821905e5053e66a801f001e0bd417b867310360a6462e8d47029e022c022849f08fa38fc46681cb12be25a40d48835128e23d41d183d51c35047e1598745003e003c08f819905ea0bdc3398c5d1be233546a38045044a072c0df88352171047e3a2826f05660a6417b82570f82274449b80d11be208943c987970f8620d46a38df11e8e047a0cccdf1044a) (ReplayFast.packedGroup 6 0x11c4296810b0286045408981110d323fb445d87450c763adc00f80f9086e0f0c3e1809882172884521855f083902d67218ef707f2019c2f08a088157390c73388190e1a39b4101801f0a5a029c2438023082211c40d38e670a2205ec18d863b006a23bc569892f00ce021c05a4095803e14b43158e670a22351c3a284110046059418d810b139a274404a88f11bce013c0ae831707f202aa085c8370c761f24163878f0a72150c154810a812b1444733801f0c5614b46a384110046059418d8837053627344e888f11bce0fe475b83f70a96151c18f809508b21904036861709421d2414740959d6e0ab409a80951b650a6e107829b09b10c7e733801f06362b4c2ee86690942090218dcf7905e505960d387270e2e13dc564863b106e04d40538035125e02d209ac7c901523adc18d8157055a05940cf8135075630b4575807319910c6e3e4808b0b9e0f845578ae115ba0ecc0b24315890e1ffc4028e43042908e60058238836b069c0da430f881601820c4c1891a8d076601281d8821f1d04087413d827a123a185d09700710c1613a84b485e342fc00f41d184f207420aac03502a90bb61e882c885cb1d1436242e3804a4402093c023024d0b865c480b68387070c31542dd84f643f216bc63b21dd0b3e09690bc859700d433042c78c763b4215dc035174505de01a8176855f00846f741218c762722055c0ab0241072e6f881ca855b02a479a42ab855e0ab401c42a58cea0c3a150c00f161d040601a810082e705cc0304293816e3af2148d10f00c103ee24d80fa84bf126412f428d8cce372a145ced310850a16733876a850709cc8424281936a018213fc91300c109f6681837884ef02dc7614271816e3c52132c0b716c5098e05b87b884c3218c05b4255816e3b1a128c0b70f6d046605b81188493150c1124245989a139a121c0b70709090633b82aa847b3adc853423b816e1c7a0f5c62120d507560e48fb11cbe232c4b441bf9176028c095802104de07240c58511100a07620c5c64907e614440b7c2a103aa0a9205bc649037e1d1c585816f031604ac45d80a3004202dc007885d106a072411c81eb155a17d429e89031ca907ae09680a3001e26644ce81eb120e43dc07d4239825a003c2f98411155a03ec0f58998831706fc3a3864903162c2a0fac021040a240c063418b83ea07240c588bb02de041c0518021016e003c42e88350dfe08e407d81eb12062664180908b0cca028c010823d0d9617b42fd892f11f208ea11ec665014600844d489af01a23b7c2f9823b82020fac298837106da1ffc101868883eb06fc3a380b7001e069c0fa41eb8dfe199468581eb0bfa1b2a11cc1c902de00840df8747117602dc007841108fa187c2118969119607d618883ae831706fc3a38649016e003c0c5885c82df02dc007885d037e1d1c324818b039206fc6a38023082222ec05b800f10aa029c0d3885d040a23444af899911f607d414c823902de040424c8e5f00d908e6412847d0c3e1ce20fac1bf0e8e192405b800f10ba14447358aac824304bc09041bf816e1f2c11c81c903ea06fc007885d106a126c11d880503ee278c4f38d0b1cc63ac44ec423b8936399c67a907114de038a11cc0b70f9607d43a181bf1176003c42e81c90472240c4af89b904760efc20880230c4220fc71a87650ebe23ec03c826f0ffe04044ec816f86020fac0b7423b917602dc007802103063b5211cc1c9037e02dc3e588bb03ea029c0d3800f040a0efc01081831daa084629e88e70be6270c06f42058822008c29e41f78e0a172c44c41f5816e003c7d888bb016e003c0c18021039206fc3e58ed51212239c4e181f19176028c68186491cce0fcc30b8b490c0e070a0dfc8bb016e003c0df8fb10042060c76a90df202906fe05b81c9001e217437f812d106a06fc07d81f10da226bc4d38edf131a0204596805b058507c605b800f10ba04b40df845300da12843a1885f10b208640f88523005a047c3068b0d18f507c605b800f11761d0c010818303c507ae685853d0bf62d420f1d02b21be3b520dfc0b7001e06fc42e41dd8ad60ed406341d18e8602943b190df019106fe011847d063d06d63a18996823b02a407c40e989d213ec03640e38e0a126c36840b781c6212c426884f106a03a408e88bb043a07240a881b50896192402481cf08221884011842112be25a46228f41128e232c4ce87e701ea21c468183a1037e399c043808d07aa185c72185e10a261aa446787a3016e067a0e7c21d039205443248453025a126c04288fb1ff6443c1f941b5906a213c42580e301d2047445d81510392087442280890932021447d88f91bea237c76f8c451ff6398c4c689b1129a192488786d110e23ea468183a10df60f541ed83d707b206d41f9812d0cca202c7b285e10daa233c2fc87c30f4609a430e8fc8836b1bec6818621004606dc0df842308421784733847108a2113c30b85170e2218943178095012626dc7c681e704de06d446c8205034506fe310866508fa202c6bb41b39c86207424486ae823b047445d416f9aa20dc208ec11d1166229c42780e3108620d442580e902de029c10e81c902a2092417a81b31aa217841b9812d19e9047642780e31086212c08e80e9109a19240b78743014e08740e48167033206ce08483651e3a40c20ccc21d005a354405380d715de))) (q (ReplayFast.packedGroup 6 0x9b410086131f0101d603a8aff007101d601c80a3003200840958e67006a0c4448189091a163dac40788f100ea09bc13d828304fa1d3400a801b04ce3fb410081ff055208641018c8300c601ac0438471022a081406a41158bea180c01e80fb046601e203ac9031ed600e40518019025600d4188810700ea07d42298fcf002200540098b051fda03ac03682a9094a3a7c136818b0c261d5c2a7844680eb239c4e1890312e600e400c8607022a150c03a8717058e390a03ac0191cce0c4401c80750635045630385f50a220b243248d030eca1f0c13140758c0e17f43018107121223c448189731ed6342c0518021006a150c15d907f01d60b1c72d814905520f341e4883504323df436a862b00e9006600f812f0822188408a801912be0f4a00cc1150032007c0978621026a026401c8543056e112c0b887c71ed625cc64082d70fdd04d600f8019022a1f1c09780490c4210440078e431db604d4305860f11a6008c5a382491c6a0acc86a895e822b007c0978621082200643a0800f1c86045476d8cf51c96182c307802307ca11c409a8b4701120acc466883d0c76108c4af896912e6379c1128796826b33d40078e431c960f94238812f00463b6c307801f0c4200643a0842312d2203c47a89bf00ee178420088cf0f86037c3b28f8b1d2209bc00d826a822b007c00c8135007212cc08a87c702e504d6097801f00321d040a88035056e04d40448499119a087441e808511f6237c731894d074a0e8c19483230ff904d600c82b7006a04bc0078e43003e009413d80a319a2178409a827b004a188409581d905c61ffc484830907c904d60978025001e390c00f820302560b8c82e816a825f00640078e431cce121c67383bf05a6114c0c38203004204ac0d780470072440c0b54019825e3d64008801901ab114c7e740199cce003c05b81cb025e3d6400b8041026a0bd406a821d117605440e48e43003e188400c8edb1d22090c0ae8baa8033007c733800f016e072c0978f59002e010409a82f501aa009431080190c9222ec721827b029a37f41158f97046e074c0ed82a7167633442f08f4d074e1ffc3548abb1ce5053600f8e67001e02dc0e5812f1eb2005c020813505ea035413d80251176028c10e81510392390c101815d025603240ec804705e224243ff88c50f8607c209ac1ff137a0802097ce67001e02dc0e5821d117605440e486490a7204bc68183f31cd604d406a80a3020e0cfc0d2844b122a01e447e41358c9222ec0e48539025e0fcc7338e73003e15142a48151001e390c17a81b30046095409a8cf5035a04ac13d810720fd04d673381ff07ca013c02882d0825f003c721801f1cce069c3a180a70d920e0c48a8153029a0b4a06ac6490376183c45d801f026a14e406a8b470e860e0a06ac01f0c9206ec09a85390c4a18bc307800f077e18842088e43022a21c47d4812f04d23acc06a81150c923acc00f800f077e390c02081c103d2055206ac01f001e03540aa820b03de079c01d801c82ab151483a86b9103a0f92097ce67001e02dc0e5821d1176054415482cd02aa04bc17641bb801e399c80d81151ce504d67ac80411cce003c05b81cb043a22ec1df801f0c1e090c08c87d505520b645a38155026a0bb20d6c6491cce045468186170c4a21c400782f504da06b47ac8017007608040ff82351b6906b672183bf012a15243d38545035a06ce733881d10221aac0ff804f205d06b605b88c50bb61ae2097c035129604bc82c415d937e203c4dc8f411cce021472e807882ab399c00780b70396390c1ea83db0bc23d247a687a70d521aac7ac83a71f2e37f209ac21d006a054431084111296311478d812f01de02bc2ac8023084104be4a688df129631140018e350375045604a83bf0c421d0c13a809911760a4415880a7059624e47e68ee7137202bc2ad8764813309d43a187c70fbe0a0204bc099103a390c04b809500721d0c01186210ffe399c45d87c70ebe26fc47881110a8e14ba088ceb7088e0fdc30583f8812f008c20881111c86025401a809709fa045413a82e503a9045622c8f84812f044404c8811103a390c7338089093213ac04b811510e20c447c28625023a129425085930c8240e208ec04f025e419208ac03500460254310841104ea0b946f380b7138634bc1894097806a025c08081df11f620fc7c24111813220743ff8e43012a399c0eb81e10126012c0138e2b0112008c310849909d604440aa8101006a080c47d86b31cc620fc307887106223ec4135826d03f61d0413783c307563d2c3b04111807202a414f80d70286162c29740999c86025404c8e2b0112126427583e50406082c0118115118a233c08883ad1cb60ecc02181550239045672184eb07ca008c1018499012a18843e1811501260554780803911de1d0c13a8d9e822b1f0c72184eb07ca082c73386af0c4a06b404a8f850046188420883131386025c6f3869f02273adc15640999c86399c02584fd0d5e0f9432c820b1f0a0264088c8cf012e396a04cce671c860854011844b0f8618841898fef08410256733801f012a390c40c870d016a02642758af0816b2b4c27380ab9ef238c204cce670c56007c04a8e6d0406390c40c870d08e2121c01180ab016a271c0d983e31e0223bc62280988217157420e4099803e0f8c04581290152008c73388190e1a) (q (ReplayFast.packedGroup 6 0x23432180b7001e1c5444e828d0932089c1ca88fb19ce3fec1488eda809b190c05b8011218a3c44007889d09320132019c7c30022126c019804d13b501be68183111f620b2413e826d031601a600d8c5e809b340c310844d0f9e0b2432482628067004404680190066080c67a8275006e00b43e58cf504ea083c6738011011a126c3e180b71cce192430b874f0ea201340e7845700923564547829f05ce08ec54d8a2d0a92158406d81091596295c2cd8d53084a09042c9404d99ce05e421984630d4e1ab459988c4806f008409581591da900ce008849b003207240198e8f11f63fec78d80a70e861f0c73387cb006e005c0ff82f504b609741378275056202ca01bce6719ce192430b87510e9e029c0e480b700222c147ac86c9057615243d68e5b006e0c0472586db11920fa41b94037814e1d0c7338275060a096c0a48d530a3e039c028810718f500ce008849b0032339c04680a70e86072405b8e67043208748388dfd03f609d417a825b126e237c0bb807f029219247ac86170f961eb438740198022029c0d384a68023399c00c80750022025c0198cf506020cd4838806f006e01340e480950f9601a204ac04d117501a63a18621004610446f3883f138623ec81883eb1aa20db41b9826f0ffe1d82026c0111cce00640198cf5066a01bc3108023012e104403a863b106e1f1402680351bce06d415a89d10361013600c8075012e399c019830119ea07ec62f8017066a01bc01b863b106e1d0c02689cd12fa203c00c80750022104404b8e6700660c0467a81fb0046317c00b833500de00dc31d883700d21f143a1862120e21d7c2118e350ffe11c403c847f12d501363e2804c80d31f143a189b9138625cc6f3804d8f1a14e41e040378022399c00c803319ea0cd4037862118be006c00b809700ea00dc45d87450c7620dc13c87c5009a037c154806880df18ac412833d01d21ada01bce67003200cc67a833520e200440118301082201d40d380351bce27d44e188f920620fac01b881504de09e4412836e806f01d400880970a2218843e580de8067006473380d5012a04ac03a8273002200940528097034e399c06489031212239c5ae8d0b12e63f3440788f1138607ac31585110e8a18ec41b869b1692096c12c853f0a7600cc01b82f505f60be415580b50896113c03c8111084611c423d84730ae601bc36886fb0e0e1acc0e38203034501be10c806f1fb207ea088c5ef08321b540378064816b108420e85ef0c36188c23d84730ae6071c10d87070d99025600880950c42025c03a8275082200647338023016a07ac4df813d11760594478903d0a72044205ac011004601d404a80970822379c4e181ea812f01d400c812f012e09bc0598275012902ce67a83011fad025e00880231c86104403a80191cce025c67a830118be015472581fb002e006c4b580b51e9a02dc1e183c7102a03e204bc12f0022390c03a8e67012a055404b85db0a0e17840458743004614bc2c585190286290451c80b3053e2884177855b1489025e0aa8011025e008c72180750032025c1d3847102e607240ae8e5b01160194477883f117505ce0088e43025e006404b83a708e2055404a86210046104403a88151a720f8a0aec011025e025431080750e86008c7218411016e3d347a487ff0f861d844e18de711750556008812f0032048c09485e11cb6025c0d0412f80ea0554139812b025d055672180750032399c67a83012036015472583351cda0f941b7862f15a60a8c17788ce825f01d40088e431cce04bc0ae81730e1a1abc61081550c16183c15487c704c505ce00880231c86104403a80191cce02d446788c5076602dc1d883ad075220541008171802e3b3a0aec12f014a008c72187c302aa39b4386820308e21fa40354155814a1d0c31082e3029b239c4e18764825f02943ff88190e86188486c82e2802301d47338ce70022390c80d82d3077e080c095802104e60294064890911e23c042f0845302d5004600c8e670022035638b831a802303541df812f004204ac1018075014a09cc2438e67019224244788f01029a08543ff81530ee200443208b0a82a71f2c0e8414d81aa0efc03a8273004204ac05280c9120e24fc10180191cce1c9c56486a5002205bc18a81d1133633da008c0d5077e01d413980210256029422980c912063f344b98fcf00520054008820b041e006428887451ec20b1c34f815717b904be67384870032399c16986b70e2e114c0368fcf0942129400985a503fe0c6418b82a121d1035600c8c5f0026035203ac01900ea317c00980d500ea006462f801b2152413c3e380390a8633d419a863b0e82399c83885eb006a3c8c309860f0eae406c22387db106e0b1c2a7812f139a16ec0518a1f1691041601a8125020a41f4818412f807200d473e8ed3206240743c7407580320c4403a8871025e3a7c154826b0c1e14b47d88741077e188473380390a861f1c7fc8471029a390c18d86af0c761ffc800414d803201d42968fb10f8e00e42a1831110e204bc74f82a90e820efc31088050ebe26e47b5897319021e543f7412f84de04ba09ace670416087c0fd412f803201d42968fb10e820efc0118621082200e42a187c71ff21d9423889b9137e3d0440784211c6a022424c8dd9020240f472185e1012e145a08ac28910e20c447da82b90446) (ReplayFast.packedGroup 6 0x9c01580db00321f1c3a081c30022023412f80b501e201a40ab8e5b01be1c541e683c90bde02b205aceb7055a02243c48529177d025e75b8011014a02441564057806600444e68eb7101e06dc4e38eeb11be009c01580db00321f1c04687411ee2095c12c80a9005a0bd4004801d026a014402b80cd08ae0124048809b07ee2b3c21d849b1f3d015e0548eb704be0224747805704322d7a019c02b004e00643a08011056a029c2a1803301b6014c7b08fa10085014e73386390c761c5409340438a863aea015c011011a00643e2800f004e00ac025827500863d847e687c1137227444ec85ed0a863f1a021c00f0056012c01380190022010c40280190f8a009c3a080111cce37c431b823d0fb6172c2a380530c2e410c67340538f8a1d642bd87ed0bc63812021c8050f8a126c31d88370e0a010c0fb404b9cce33d4837404393c6279c6858e6316b21b2a015c0190f8a003c0138741002208647bc849b0c7620dc07189a9135e25744838edf0f1e1e34747808305520ad429c803102924424081801b0152130462f40278032004401c80b5011a00d4021802704323de424d8837010223fc0714027812e02d4088802b1cce0c4409a802700a6006402187c5022a00440468741050a07ec402804b0112248c090812f1ff208fa097c2450d5a381470584d11b61048657486ad1589012e0258ae90d5a2b1423b84568223014c00c80430f8a045405a8311026a0044733808d03ca026c57187051ef23ecc31e80490de5014e00c87db0087045405a8311026a00e473380350022023404b88710032048402181e50c4a026c3e385430222197c32880890932049c31d8617025e086404088fb11f231144ae8ef7036e3aec01684330552120c0298e9f16660fe40698ba8825f080412580170b72111a093c307038904460088e6702220c1c7bc86b51f65010e04b80b5005607847338311026a009c08a801100321f1c3f08d29011a00e4088809d0096010c0448e7b00a22ccc25785bf1539045605a8311026a0044733808d012e00e400c81150e4a1c54013802b0f8e150c0f087e10222027402580431cb602244918e7b00a22ccc25782130b7223243518dc08223150c24d8acf15ae10d424b8110822b02d418881350022399c046809700321f1408a81e50c4a193c32e87130cb6026c044883715d6185c2df875504c1045600c87c5016a0c4409a80111cce023404b873b00563de40f0828503f61f7440286a70d4a373c15e8ae8822316e40c9402b862204d44388e67022a3a7c09b82b8804f0c44438802700563e0a05ac00f012e00e400c87410022150c04681110e2a02d4090cb470c1e3b6a088c49b0242407463c40b58072054401a8011011a003c38a811111f6257405a411180fa0b1403f40b580321d0401c87c71be2003c38a80110a8600cc0018151006a023415b80971cce3aec17085ed1c463d8c22e82190092339c01680f5205a23ec47c8e631dee412204bc03900321d0400880a30a86025c019c08d006a00ca04bc0390032150c3e3802100220c440468035012a33d462f8285066a006c10c849b1a6e0c2a04ac08d020e028c010827b02563b540ee909111ce13144c1856880eb008400c87410022188423b81270846048c092812b101e0fac67a89bf06e60b744e5406f811a03d2034c0211cce3b6c09589928067054415b800f01de245478b88df13a201fc03e81210e2a0b1200cc019004202540e48033002201a404b8e8f11f6311473181b713b602d4187406980d200640e480330022060c088803900de028c08380748223060c01080b7014a037476a80cb01920b540ab812b0db5037605281a70422240a05ac5f301bd01a600c80210022023404a81c9001e04cc03481a7014a02d4095880502a502d67338cf5066a41c44c886011f7d01a60078d03062209f416481bf00d209b204ac011016a003c04a40d59e16037a00cc01101aa006404ac4990936127200cc0110222172c06a81330c92025445d80a7011a069c0198e6700320374673802d0896185c0448433205a091402984df025e25b2099c6fb0e0a3c92097c1c91e8214f403f8a1d0f361e7450d80e11421037645d8095003200b400881110b96029c04680d5034e07240198e6701ba11c402984db12da25c44b78f410a7a398c77b8e8f0be6019c4ec820320e20cd206ecce70022172c0e480330866012424e870509c225b44b88f4112c201fc2b280dd0add044645d80d5012a036c00880b5011a072401980b71cce006467386490222185c47d8e8f020201fc10c8e5b02923a741e782930f5a1e741808f59007637f46ac85c71529044606a8011012a006405387431ff6036c12d82f5022204d412c82a91e3600b467380331cce19242918617025e005c020803b03fe3fb4107813304761f4c4524133887e10f4036412f8e9e029c05a808d016e3d6458285490f360aec72d83050796354c84d84570092277c567411199ea317c58f80551c96005c02883731eb2148c2a4813281b709bc13a80b281ab02543a181c90022003c04b88bb014e0ac405a8e8f11f63fec78d8362816b126424d8fa6812f003c10c821d0519025673386491ce618641f980391f62054400781c90022113404a90371f4d025624c83ee80eb1134549404d831e24e2019c8bb0f8600cc02680751ef21f2c14640758022)))) (q (q (ReplayFast.packedGroup 6 0xae37d8f4108a601246f8808d0e16049c0d480f4803300d400c80a300561a3c30e803e805700d400c80a7014617bc33186650d221bec0158089089600c472c8e8712d2048c47a8067010e023404582f308b20c6c1108389001e3532018c9730df6114c6f8870b15220b847b1402b8df63d0401a8499119a00a6046870b1be201fc0a881268033286434786010c0614f2008c12302560bfc1b84001810200640008011011200a47bc8e67161a01d46f884ab095a185c2958bda802302040148f790022006400089b30a5a399c0248e311d3237c437986f90df620d4430802b12e609243e480cd1bf61e4415482b5022500ae225808d12da172c27140298056000600c8511010200047bc804b0032399c01481fb006623bc48381611f3900a604080011ef2012c095802105ea0c4405282730e8a2ed2000c011011a126c010801900ea399c0008511135226bc4838b8b1ece00cc04180311326019437d847108ee1adc01488190b961382041c001135e3d9c0198b8b1352241c00c85110022023424d80751cce0abc84f847100521adc3a988188103006400f4075803218aa034c74300c1015e30e801880a701843a64029806600440468019003e399c225806d00520274092807710fe1314521814701b100ce0108011011a080c611402988960084008808d0032007c3158e67006201944c98471205a1adc00a8029104a20643b887810ef2058471d88370f920ef457540318032007c091812b06020fac41283728057000402980190a22007c2968745002226cc4d78f6713523fec046806700ca080c091802b02520d041988f6104ae3adc15482ac8057006400f8301104a0a641ba40018022126c00c8511011a007c015852d0e8a00c4622895d0066008c00088f512ee015c01a883e80af008c4d9863b00ae03b42e6871a80af02a475b8157086e03b408584da806700640158d468063006401588ef01ee00060088019005626cc00f852d1cce000410c8b0d1cd21444046806700ca080c09483411bfa07f40fd80510632351c208881507ee149429590328057006400f8e67000208645868e690022126c0468021025600c4477802b099a018c4118477040605145d881fb12460c4402487811d562e02018c0011cd204ac010890713da395401c4027920e3fec0188009006a00e43a284c104e6096c12c82f50552080400d80f9021a055a000c01109360064046862b1cce009c37d87051db62064358870d040611c4000890700660084034812b11d63d040408009006a258c01c400191de23ec00040338022023424d80190c56009c37d8e670e0a206435882030e1a11c4019805701da136a02bc0190a22007c29687451cce206438684710c561ac4101863b0022126c04685c500a6019c4758f41010602040a48031006a02a42e6895d1cb630ac4674053803203da019c96d12de3d0477b80018102000403340278032144431d801109361b443678835106e17bc2ff86010c0600cc62280571102351c483802100a600e40b0801910320044046862b216a009c23888f512ee137202bc9071ff6006400f8011089601b40768053007202940b08c5f060202cc02a822d20260f32029c0a3006a0342019c0191032004404688ef11f625c40408001004e00ac4d980ed09b900ae008808d003218ac733812b099a018c23882030d6d009e00c88190022023400f862b19ea0c0402a90b51de60dca00cc0110032025c01980570a723adc1fb809d0c6e126c013802b01b6023473385d31e520f0415f83b7009608040fd822d0b8e2a3a00cc09700ae14e4019802b1cce3adc2a0860b00a60aa400c8cf518be33e41808e4b00aa42d41b9801b00ea122c081813f02ad006600c805700a61e2c01985390a82182c013802b012e036c008808d02de02b40558068815b04ac05280210fd102ae395812b004200440468e67099a018c2388477040608fc35b88b51529014e01980570a7215043058637003200ac04b8053004e036c008808d17d624dc7e6897d11e226e403486fb0156239473440ab89361d0436886cf0f0e17bc3b2409780ae14e4008808d006600ac01380190566025c5f5893712fa23c431b85410936087441e860b0da21bec03440978a720acc008808d1d6e18dc2a0849b043a20f4305809711f637d47fd89b104fe065204bc0a911c6020a02bc011011a00cc01580270032015c2f686390c76014c2a08eb7047a1c543e382b30a8e025c4e388f90f2220d444e8e23093212ac10c8081010600240008393218224dc7e6880f11e226e40db831319ce11c424580691db6019c054802d019e007204bc027003200ac02982b30c761c54008892b1dd606dc13f8ce71db5015e01580270032004402b82b31d7627344e3880f12fa3bac0db827f19ce33d458d849b107a065202bc0190f8e00cc01580270e82004406d80570f261e341548835012e3adc5aa806d015a21fc05540ad82ae396c15686db079a0084052812b1b3902ae046809d0b9a1e242368ad4812f00643a087c700ae1e3441a87930552004406680270056036c008808d00663adc02480ab09362b3c676809d02ae0ab40b786da80af009c01580db00321f1c008808d00661d044e689cf138e203c4be88f116ba3bac49681b700ae0aa404b825b05ea04d405680cd08ae012404d8acf093602aa056c0331d6e) (q (ReplayFast.packedGroup 6 0x1f240258e41004e173c21540278012055c1f580270a0e066a025c007119a0024259844b0002123c72c80331f8231144ce847d0c3e0ff433986fb0635009645d8007007212cc247802508961f1c1cb404584060cd2019c00700123de2012c001000e002401c8eb70966123c85d844b08fa127c4b488f511ce01dc0ab816107d600943e187c91c7e17846914025804210ac2e2819f0336021c7654007806200040128007001222ec017c02b08a5009e0048c94804b001c0008665089600e445d84530c76104430f8025173e401a003c031005e009c00488bb000200ac0148d470f8e001c294800900aa00b403684a509423adc054801d009e00cc02285470096183c3068a12809710cc01f8ad301d221247a64045815200b475b801d001215043058e890a4600fa019c4a50942204c4108346800f1874013802d0cca00e43a28009040e202c13a8cf10ec2183c4dc89bf1ac223c40038f00805f009c004806d093200e445d8745000200ac0c487be804f00c401c81a711761d1431d80010cca00cc0138021014a002403684990602011402a802f04de09e440d836f06e2080c0918065009607b401e80c3103612942508009021a04e41818bdb20da43a201ec9031212342c478806b00c611c4043808b0079012e004802700020c040228055005e09bc01c827910360dc4091836f0412080c0d388bb0e8a18ec3328033052e01b425284a10042029424c804a80cb002401380010602011402a802f04de00e413c881b06e2048c1b782090406069c45d87450c761994019829700da12942508021014a126410c804b809623ac4778d0b120e030c0048055021a055c2f083e302fe0f2404987d70d3d012e318806b00c611c404584330a4e14841818013061900be004802700020c040228055007222ec33280a500da1264025821900ca240c01740658c7600e43a280091a163f347a086d504b220d415486db029219fc0ab404b8012009c0008301008a015445d806d093200bc332863b00721d1401080a50012240c4848d0b1f9a23c412c82a907920f2c0ab8835024a022c03b86cb0d06018a022c8bb0c7600e43a28eb7001201b424c8837030a1f243df86ff0a7209244d480fd0c222574483878f055203fc100821f0e6a0114126895b1ab9011600480cb1a4900be0108039014a002406480cb0246055c2f0819a804f22ec01c800900da12640138219014a09cc00082070cca04ac01080c91206242468588f100c63c04035808708e200f2013c03911761d1413980a50256000402282590552096c17a81a70c761994019800900da12942508eb70042126401386110c1a19d41248541030a151c01f81f9009600bc00e84330162058c874404b807209cc00490f3042e076c1fa829d0792055c086808b144d00fe009804f2119009e01c827311761d14052812b008a096c17a800900da1264013803e808b008460f403f8002081c095803904e6008405280090192240c4848fcd11e2096478082a902ae396c1e440278072029445d8001004200240d3883704721efc4d4802701a100ce208861f006500365318a53149e15442ac837f0301002e29c82a904e1002601f803900d201840d388bb05661f1c02280090c7620f43c789cd138e237c775827f00960034005841104b200b4137872f043a1f9a025c6090cca0002022c0d517d5002601c800900020114247847905ee3adc45d90bb047a0acc01f8061001e02a4016801d009e01440328d5108021cbc826826f0a520204087849306fe3412022c039001219cc00082f705ea3adc45d90bb00c21f1c159803f00d2003c011847d05fa257c4b4880f12e63f3447a89bf0f222fac72087650ebe20d413787ff03960dc422680450801002675b88bb217600e403087c7056600fc034800f00960004339807501320bf44af892b101e25cc7e68f4112f626fc3c890c10ebe20d400487ff039611340e68565008a05a42e28c7280eb00e40308069007e22ec3e3804b000202a475b90bb047a003c247802d08f20074027806500ea020c57782751016081c1408fcd1fc1020e0008479015200e403088bb0f8e0acc75b80830102025c2d190e2812f346c68b8b21019a157c687408383b6078404d407580720184034803f11761f1c02580a91d6e0074028800108f2023455f8075031a064407c80d705ce020616d81b901e501d600082b3154a2a6456281f3013e1bf2032c08d013a3dfc316816c809709e43ef85bc807f00e402b80608067008c4704031825a0002015c61f0cca18ec20880230066081c533803111d6266448c8f01005500ce23e80230c3e199431d84110066108c4af8973173e00e47698042806711f4011861f0cca18ec208875b1dc100ae23e80230c3e199431d8411040e299c01580870a5a019c5cf88ea80632e7c296402b825a1784103847d0046396c30f8fc3034100a671586651a8e1d043e3863b0052351c715861d005a02242f08e5b0072055c1f181a70b32066c2758275040e202c21987610c6a034c4dc90f314061182014ce2b1a8e1f1c04484990bc218ec2a184a1094a00a401a8fc7139a271c46f8eeb1ec209d40a040299a8e18744388311023a00a45a3880b1f0d00a63ab875518f50066154887109e100167a080190006001401080231a8e187434786910cc61994015808909321bec01a8029049d) (ReplayFast.packedGroup 6 0x41038001001201946a34019802e000400488cd18e2022430f844b00321d0440587c70ebe12fc4df4019801200140308c6d05ea001c0048017119a02242258005001e38fc6f881a918e2054415b8001040e396401381171d0e257c04385e10246251c80c81a0800b001c00b8001005200642258005011a11e4013854308ae033401287c7084a02345628d5918ed00960048d46800b001c00c80490896000400b8029001231c4208847d004639644af8969188a379c4ce8f79062200147e0880318d9006600380010032187400b80090112233423c84ab0052019401690690c1e009473c880b027626e44df899f000900960038001002e00a40048089119a01942a18019011a009424c80a7056a24340158149000e000400b8009011212ac466802d20d218d430687c708f212640148df11ef200cc0178307024e396c44f8721079e0b7c180880905d6202c10b8c8a805f187440185cb0d861a42015c007006a0da2014c203040e0cd200cc0090112351c00b88cd093237c4000800919aa00cc4984017800e005c41e82b7000204b431d800902a2087400c84990112112c2298543004639640a7811b12be31b44a382f507490066003821d02a200d40008ecd1655005e00b8001025a002401740178012022424c80010072005c00380090112126401a8001025a150c01580290296040447d88f91e361b044ab8019190100e600080090056351a019c12d0ce61bec3858126804b04b411480f28037001c47a89a311d6202c1038004802f001c31d8741006a1f143df8837135226bc4d3895d1dbe2634813878f165a0b0c070805b00fd0056478899f20a605aa008c01b04d900260038543020e028c01a801100120adc0a880af122a3dac40788df12f200543e3856b0ad2134c25d807e802b014c00f812d085a0312004c007002200d42a181070146002422580170e821f1c012856b12f225fc4bd8f6b12e6203c4968ba701d6039c46a82a9029200cc17f83eb07920f3441a8f7d1e7e17b431d8e170ebe005437086e701721ffc401819d0429005e0038543002200242258035020e028c000812d002e00f43a682ff050e099c1548038807b001c0088001025a005c2a18009089600d408380a3056a00e60758f6b12f2001c2a181070ad6159c75a88db0b8a206c78140178002001c0088107014611e4046812b2121002600380110a86041c00487410f8e0094000803305fe001c30e80a3004211e4046803d212209bc0918e7f002e3f6c3af4033812a001a012c0070a86041c15a8279009a2faa004c007006a028c2a18107001203ac48a8001004a00440968df1101e10b4318874d162900960038001002200d40518543020e0024075891512223bac47884790e8a3d8412e826f04e60bd400bc021011a01dc1f580be802b0c1c0ad4009800e000415a80090e9a0aa401a80171fc90046008800908a5004600380350a86041c05180210022003c15b8197015e2444482892d175a031c00a8123024a04ac13787410f8e10047488df906e100560038021006a028c5d680c702460494095826f1036254a008c0070012008401a8543020e028c000801100661d043e3861d004a00f4180826f002a0aa40758bad1222048c4969076802b09e41378e1704ce005405c860f086612142994033802e0c0401c8745006500e6844801b1fe500ce00380210a86041c05181a7056a2da40758bad04de245478b8123024a26144e883eb0bf63f1c1b887c91035005e00386310042150c08380a30256081c0618bad12120aa415a88f10e9a0c44035826d08e200542194011800e00040048021006a150c083863b00da03ec00b87410f8e18740c2802500aa00cc01e826f008a004401c4045800e041c0518813104237e44dc8f6b01d6128425282a900ba385a01ec007014605340634039800e150c08380a301862eb448182a91ed625cc0738f7d029220d436d4033800e150c15a8f70804b001c01080a3025608bc86f80c2802f000400b8301000e002407d8021006a150c08380a3004a1d341438267055203ac5d6890d122a048c1f5897d06e21efc40d4025800e002407d8021006a150c08380a3056a1d145b48bad121a0614137812307d6316a00bc007001203ec00086650042150c08380a30256081c72a8007006a240c484803d1ed623c4073807300c500260038035020e028c00482b7015e24544078b490bea0bf40004009800e104401080350a86041c05180010c3e0bf44af89691ed625cc10288e71bce2e9c07580e70bfa43dc063831105520524095826f04ce0fac3a683cd106a3df2003c8bb002e0094048801700020094004804500ca00b401c87450e5e0e7c13787c70c3a1d944dc89730066001a004c017004a000423c820700ca0244054800902ae351c01c874500021f1c30e880b04ea1d847f089bf12e6267c7298eb7086d0196046844d004d005e45d802100720294012808d000211e43a28065008a019c47588ef12e6241c01980bb000f00241f58157000e0c0428d83cf0792005c41a8307055242ec8634045800e0024022406580720294000802508f2001c0048273099a23ac4778fcd120e096c12c84c105ea0aa40868fed02ae05c2025c529068d009e011847d1d023962012c8bb004a000400380091d6e12cc466848f2176112c011847d1cb225a447a80331f82))) (q (q (ReplayFast.packedGroup 6 0x22c4868c81001a029c7484015800600243a38061168d00460018011119a1272008c0030012002c7728011077e351c3a18017004a005200bc017002203ec001800500121f4c3ea80550016114c04484a1094a14a4291802d0c920c0400c86150c1e1d3c3ce879b007e0f2c22381ff0446087c01d820d03cd00660048005000e000c18086490142002c1528da10b260474027890d003a0aa421f8270802f000c0038009000a002c772801108a6022425084a51a8e1d0c29480fb005a0efc32480a1003e183c12182630552243400b8019054a009683c902b00be26fc4cf82c280431784577401f800600240028433023e2b4c07486968033000c0038009000a002c008845301121284252852901f61924050825104c60aa44868017002a0a9200bc0090602368408e8024802b001c001800900163b940088d470e86114c04483bf0cca03ec01680a1006a40ac37f811f137e18344cf8ed720e2080c16140118012001c00180a100163b940d38035040a257c00c400b800e001400180a3020e00546818649002e002c4888905122a267c46f800f0022008400f8ed5018603c4137802708a600e40038009001e10040918151006a087403e8085010e016424c8079059e19947414027800e000c0028151006a023400d807f0432087424c8fa31e85002e00380030015007e48a880f0033127c00040178006001c00486490022005408380a305920bfc13b81830a72005c48889050379005e0038009000a00d415d80e707d62d2a008c007002a00d40048003000e0a1c00b800f0f9a340c40d87830c62007c08380a30c9200441748914802b00240018007000a00643a182790002041c0cb80a3006a008476a801516d2078c48187c3055201547b58fcd047616f429c82f51696039a00cc0030e8e009c00c840c804f000c0048007000204b40108107032e0064229806d094a192407d86310e8e0c0430b80270cee19d4137802b043207b408283eb06da04c4874402b800a000c0038649014600ac3e6803707960f3c154890d1aa643a201bc009000e008408380a307aa0fac092814b0b9e05f2015c003000e0024002874704c60aa4874890d1aa615c2013c0070012000c00280210cca1d1c0cb81a7014600d4063890312123dac7a0853d0202192430283eb00222da43e682a90dfe0f2c10c8ed68033001c00081a704610056003827901ba3b52004c003000e00140138019005600240a88035002a190c339829507b604242e6808f030224747a0807f00fa12640384027800e00040048291004e0182005c0af0016069200cc003000e002408381970032005432186731522001c13d802b0002081c0468036807319cc0e5402b8006005403d40198006000400a820700ca01ea00ac003000e00ac00a887100320004405861d0cca04b41038d0300121924533852308a602240e48529043a054424c84a50942021447d88f91e36398c4c6868f0d1211c437d80390f861da4137826b063a2c8a01cc003000e001401684330c52340c004800f04a2098c29c82a9059a32042f08f49118a145c2028809012605d200ac007003209ec010812b0002202c30e8665025a081c0048dd71daa114c48480470029006e0378006803300e40048d47003e19940968003000e002400f847d0c3e081c00787cd006a119c2f0801b003100e6010812b0012000c0038107001e1924132803502a20aa466b402b800e0014004800f05ee0a4403089371f9a09d43a1899f127a26e40008057040e04b4332880b0ec21a241a8834b0f861bec09483d50bc23d22013cfcd13723e62012c0030a8a15242c940118006001c13182510552094a004c00300123ec4004802504ea00046eb8207002231c423c800310161874321803305821a42012c001002200246a38007040e029c0d38065049e001a008c007000a004413a874300021994533880b025a081c02b80a708a60b0401a80fb05861a3c34484710df63e644dc8fcd1e82096c12c810105ea0aa42f08e5b0a2e0c141e580871e79006e199899c80330014347868b0ffe3ce2008c00700060014000812d0012351c23e80230c3e199410380a7034e05ec477899d1e022ab434787cd0bc2396c6844009801200640018d0305920c440088ff28033000c000801b0306006200dc00300120004095874700360094484880f0991009600381070042028c060826f002d006e00480010006001c3a38643020e13040d589088013000c00080210012060c30e880b00320b2400180071a0619241318ed50f86437c3b440198042001c76a90df1f31002600180090592005c00187470c921df4131401780060c4413e40098002001c00182730042028c32481070982001c0018035034e240c4848fcd0a7a28644cf8605155a09641548264800b02dc001c0070002006423c808d000600140a880170012150c00d8025004e23dc04e815f0b9a296452a8a5b092e2afa013c0010012004c01680651d22091a012c0070e82150c15b86c90706245478b88df13a203d41c88e488037001400480bc8033001c0018005056e003c00b8df1000200244668c711c7e02240d4802308fa112c2a18e5912be25a47b58f4111ea320407a8e411ff9000e0038001004a202c00c800502a200d415b8207011a11e400d80670006001c000854301de245478b899f13a2394c02140258032) (ReplayFast.packedGroup 3 0x34046800b006a022424c807f11f6311478d84ab002a005c7d286c9005a41a429c8b050486046402087d505b1004e0018011093a01240018009000a002c04484990022190c006808d00020c0401986730a363de423c8029161a004c028806520d2351c307802f054a0154568804a802300c4006c00300f6001c00180090022002c00684530822008c00a86211c6a25a46f39020801b000c004800700220874005828b02a2003c01a80890932021447d8f411e36247432484a5002a003427a8017014e20fc3a1890d02ce066200bc00300124082006c009001600440078021000a001c004800b01121264145815102be)) (q (ReplayFast.packedGroup 1 0x2c009828b02a2023401a8673002e1be47b180a704321bec00d88fb1e823c6c4b686c901ca155427140158092003e0018007000200440098151001e) (ReplayFast.packedGroup 0 0x240018005000e0054007844b001a000423c80110c86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok523793 : (runProg 6 (evenMask 217) (s523793,get4 s523793 0) p523793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s523793 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3163,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4255,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1648,Z5274,Z1648,Z1648⟩,⟨(R u49 Z2500 49),Z5864,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u7 (R Z323 u5 5) 7),Z3273,(R u7 (R Z323 u5 5) 7),(R u7 (R Z323 u5 5) 7)⟩,⟨Z1318,Z4805,Z1318,Z1318⟩,⟨Z1953,Z5408,Z1953,Z1953⟩,Z2749⟩,⟨⟨(R Z563 u76 76),Z3390,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u85 Z1475 85),(R Z4937 u76 76),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2071,Z5592,Z2071,Z2071⟩,Z2843⟩,⟨⟨Z802,Z3730,Z802,Z802⟩,⟨Z1558,Z5107,Z1558,Z1558⟩,⟨(R u109 Z2319 109),Z5746,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u106 Z2991 106)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3200,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u85 Z1159 85),(R Z4733 u76 76),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R Z1736 u42 42),Z5305,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),Z5884,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3290,Z406,Z406⟩,⟨Z1337,Z4836,Z1337,Z1337⟩,⟨(R u99 Z2004 99),Z5461,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2773⟩,⟨⟨Z665,Z3471,Z665,Z665⟩,⟨Z1500,(R Z4982 u76 76),Z1500,Z1500⟩,⟨(R u106 Z2170 106),Z5638,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2875⟩,⟨⟨(R Z829 u76 76),Z3816,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1577,Z5153,Z1577,Z1577⟩,⟨(R u109 Z2359 109),Z5774,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3031⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3234,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1221 84),Z4762,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5325,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨Z480,Z3309,Z480,Z480⟩,⟨Z1374,Z4871,Z1374,Z1374⟩,⟨Z2039,Z5499,Z2039,Z2039⟩,Z2795⟩,⟨⟨Z720,Z3602,Z720,Z720⟩,⟨Z1517,(R Z5026 u76 76),Z1517,Z1517⟩,⟨(R u44 Z2196 44),Z5661,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z988 u81 81),Z3848,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1596,Z5199,Z1596,Z1596⟩,⟨(R u109 Z2423 109),Z5804,(R u109 Z2423 109),(R u109 Z2423 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3257,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1265,Z4782,Z1265,Z1265⟩,⟨(R u45 Z1873 45),Z5365,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2675⟩,⟨⟨Z531,Z3325,Z531,Z531⟩,⟨Z1392,Z4897,Z1392,Z1392⟩,⟨Z2055,Z5548,Z2055,Z2055⟩,Z2822⟩,⟨⟨(R Z772 u71 71),Z3633,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1534,Z5062,Z1534,Z1534⟩,⟨(R u44 Z2261 44),Z5709,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z2968⟩,⟨⟨(R u84 Z1019 84),Z3886,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1622,Z5239,Z1622,Z1622⟩,⟨Z2481,Z5830,Z2481,Z2481⟩,(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3175,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1104 85),Z4365,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1654,Z5282,Z1654,Z1654⟩,⟨(R u49 Z2505 49),Z5868,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u7 (R u6 Z354 6) 7),Z3277,(R u7 (R u6 Z354 6) 7),(R u7 (R u6 Z354 6) 7)⟩,⟨Z1322,Z4810,Z1322,Z1322⟩,⟨Z1964,Z5414,Z1964,Z1964⟩,Z2756⟩,⟨⟨(R u44 Z572 44),Z3417,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1479,(R Z4950 u76 76),Z1479,Z1479⟩,⟨Z2075,Z5603,Z2075,Z2075⟩,Z2850⟩,⟨⟨Z807,Z3758,Z807,Z807⟩,⟨Z1562,Z5116,Z1562,Z1562⟩,⟨(R u109 Z2323 109),Z5751,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3205,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,(R Z4738 u76 76),Z1173,Z1173⟩,⟨Z1751,Z5309,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z5889,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3295,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z4849,Z1341,Z1341⟩,⟨Z2011,Z5465,Z2011,Z2011⟩,Z2777⟩,⟨⟨(R u6 Z685 6),Z3495,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1504,(R Z4988 u76 76),Z1504,Z1504⟩,⟨(R u106 Z2180 106),Z5642,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2880⟩,⟨⟨Z908,Z3821,Z908,Z908⟩,⟨Z1583,Z5168,Z1583,Z1583⟩,⟨(R u109 Z2363 109),Z5781,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3241,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1232,Z4768,Z1232,Z1232⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5334,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R Z484 u42 42),Z3313,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1380,Z4877,Z1380,Z1380⟩,⟨Z2043,Z5507,Z2043,Z2043⟩,Z2807⟩,⟨⟨Z724,Z3608,Z724,Z724⟩,⟨Z1521,(R Z5035 u76 76),Z1521,Z1521⟩,⟨(R u99 Z2232 99),Z5669,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u84 Z1007 84),Z3853,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1600,Z5212,Z1600,Z1600⟩,⟨(R u44 Z2446 44),Z5811,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u44 Z3058 44)⟩⟩,⟨⟨⟨(R u6 (R Z271 u5 5) 6),Z3261,(R u6 (R Z271 u5 5) 6),(R u6 (R Z271 u5 5) 6)⟩,⟨(R Z1285 u81 81),Z4788,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u109 Z1911 109),Z5370,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z535,Z3337,Z535,Z535⟩,⟨(R u84 Z1425 84),Z4901,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2059,Z5560,Z2059,Z2059⟩,Z2830⟩,⟨⟨Z777,Z3641,Z777,Z777⟩,⟨Z1540,Z5077,Z1540,Z1540⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5724,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,(R Z2972 u42 42)⟩,⟨⟨(R u85 Z1051 85),Z3890,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1631,Z5254,Z1631,Z1631⟩,⟨(R Z2486 u108 108),Z5834,(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3186,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1111 85),Z4451,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5288,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z5872,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u6 Z368 6),Z3281,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1327,Z4820,Z1327,Z1327⟩,⟨(R Z1973 u70 70),Z5428,(R Z1973 u70 70),(R Z1973 u70 70)⟩,Z2760⟩,⟨⟨(R u109 Z648 109),Z3424,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u85 Z1484 85),(R Z4965 u76 76),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2079,Z5613,Z2079,Z2079⟩,Z2866⟩,⟨⟨Z818,Z3769,Z818,Z818⟩,⟨Z1568,Z5135,Z1568,Z1568⟩,⟨(R u109 Z2327 109),Z5756,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3022⟩⟩,⟨⟨⟨Z88,Z3209,Z88,Z88⟩,⟨(R u20 Z1200 20),(R Z4746 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u106 Z1756 106),Z5314,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z443 65),Z3299,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1353,Z4855,Z1353,Z1353⟩,⟨Z2030,Z5478,Z2030,Z2030⟩,Z2782⟩,⟨⟨Z700,Z3553,Z700,Z700⟩,⟨Z1508,(R Z4999 u76 76),Z1508,Z1508⟩,⟨(R (R u106 Z2184 106) u108 108),Z5646,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z2886⟩,⟨⟨(R u84 Z924 84),Z3825,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1588,Z5185,Z1588,Z1588⟩,⟨(R u109 Z2409 109),Z5786,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3043⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3245,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1241,Z4773,Z1241,Z1241⟩,⟨(R u44 Z1833 44),Z5343,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u84 Z2663 84)⟩,⟨⟨(R u106 Z503 106),Z3317,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1384,Z4881,Z1384,Z1384⟩,⟨Z2047,Z5519,Z2047,Z2047⟩,Z2811⟩,⟨⟨(R u7 Z741 7),Z3612,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨Z1525,(R Z5046 u76 76),Z1525,Z1525⟩,⟨(R u44 Z2247 44),Z5694,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u84 Z1011 84),Z3857,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1604,Z5218,Z1604,Z1604⟩,⟨Z2455,Z5815,Z2455,Z2455⟩,Z3082⟩⟩,⟨⟨⟨(R u7 Z307 7),Z3265,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1292,Z4795,Z1292,Z1292⟩,⟨Z1924,Z5382,Z1924,Z1924⟩,(R u113 Z2719 113)⟩,⟨⟨Z550,Z3376,Z550,Z550⟩,⟨(R u84 Z1438 84),(R Z4915 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2063,Z5575,Z2063,Z2063⟩,Z2835⟩,⟨⟨Z790,Z3691,Z790,Z790⟩,⟨Z1549,Z5091,Z1549,Z1549⟩,⟨(R u45 Z2311 45),Z5729,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u85 Z1058 85),(R Z4067 u76 76),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1639,Z5263,Z1639,Z1639⟩,⟨(R u49 Z2492 49),Z5855,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z4635,Z1129,Z1129⟩,⟨Z1724,Z5300,Z1724,Z1724⟩,⟨Z2522,Z5879,Z2522,Z2522⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z3285,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1333,Z4829,Z1333,Z1333⟩,⟨Z1977,Z5453,Z1977,Z1977⟩,Z2769⟩,⟨⟨(R u109 Z659 109),Z3430,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u85 Z1488 85),(R Z4974 u76 76),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5621,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2870⟩,⟨⟨(R Z825 u76 76),Z3810,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1573,Z5146,Z1573,Z1573⟩,⟨(R u45 Z2339 45),Z5763,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3218,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1214 84),Z4754,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u99 Z1798 99),Z5318,(R u99 Z1798 99),(R u99 Z1798 99)⟩,Z2575⟩,⟨⟨(R u65 Z452 65),Z3303,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,Z4863,Z1368,Z1368⟩,⟨Z2034,Z5484,Z2034,Z2034⟩,Z2786⟩,⟨⟨Z713,Z3560,Z713,Z713⟩,⟨Z1512,(R Z5017 u76 76),Z1512,Z1512⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,Z2890⟩,⟨⟨(R u84 Z967 84),Z3842,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1592,Z5191,Z1592,Z1592⟩,⟨(R u109 Z2419 109),Z5792,(R u109 Z2419 109),(R u109 Z2419 109)⟩,Z3047⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3250,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1259,Z4778,Z1259,Z1259⟩,⟨(R u99 Z1850 99),Z5350,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u84 Z2670 84)⟩,⟨⟨Z512,Z3321,Z512,Z512⟩,⟨Z1388,Z4892,Z1388,Z1388⟩,⟨Z2051,Z5540,Z2051,Z2051⟩,Z2816⟩,⟨⟨Z757,Z3618,Z757,Z757⟩,⟨Z1530,(R Z5050 u76 76),Z1530,Z1530⟩,⟨(R u44 Z2251 44),Z5702,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z2942⟩,⟨⟨(R u84 Z1015 84),Z3875,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1608,Z5231,Z1608,Z1608⟩,⟨Z2471,Z5826,Z2471,Z2471⟩,Z3091⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3269,(R u7 Z318 7),(R u7 Z318 7)⟩,⟨Z1298,Z4801,Z1298,Z1298⟩,⟨(R u6 Z1940 6),Z5388,(R u6 Z1940 6),(R u6 Z1940 6)⟩,Z2734⟩,⟨⟨(R Z559 u76 76),Z3384,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1453,(R Z4927 u76 76),Z1453,Z1453⟩,⟨Z2067,Z5581,Z2067,Z2067⟩,Z2839⟩,⟨⟨Z798,Z3725,Z798,Z798⟩,⟨Z1553,Z5097,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z5741,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u106 Z2984 106)⟩,⟨⟨(R u85 (R Z1070 u81 81) 85),Z4203,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1644,Z5267,Z1644,Z1644⟩,⟨(R u49 Z2496 49),Z5859,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3169,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,Z4259,Z1076,Z1076⟩,⟨Z1651,Z5275,Z1651,Z1651⟩,⟨(R u49 Z2501 49),Z5865,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u7 (R Z324 u5 5) 7),Z3274,(R u7 (R Z324 u5 5) 7),(R u7 (R Z324 u5 5) 7)⟩,⟨Z1319,Z4807,Z1319,Z1319⟩,⟨Z1956,Z5409,Z1956,Z1956⟩,Z2750⟩,⟨⟨Z564,Z3412,Z564,Z564⟩,⟨Z1476,(R Z4938 u76 76),Z1476,Z1476⟩,⟨Z2072,Z5595,Z2072,Z2072⟩,Z2844⟩,⟨⟨Z803,Z3732,Z803,Z803⟩,⟨Z1559,Z5111,Z1559,Z1559⟩,⟨(R u109 Z2320 109),Z5748,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2994⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3201,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u85 Z1166 85),(R Z4734 u76 76),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R Z1737 u42 42),Z5306,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2532 49),Z5886,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3291,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1338,Z4837,Z1338,Z1338⟩,⟨Z2006,Z5462,Z2006,Z2006⟩,Z2774⟩,⟨⟨Z671,Z3472,Z671,Z671⟩,⟨Z1501,(R Z4985 u76 76),Z1501,Z1501⟩,⟨(R u106 Z2171 106),Z5639,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2876⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3817,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z5154,Z1578,Z1578⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5775,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3032⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3236,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1225 84),Z4763,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5326,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z481 u42 42),Z3310,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1377,Z4872,Z1377,Z1377⟩,⟨Z2040,Z5502,Z2040,Z2040⟩,Z2796⟩,⟨⟨(R Z721 u70 70),Z3603,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1518,(R Z5030 u76 76),Z1518,Z1518⟩,⟨(R u44 Z2199 44),Z5662,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u20 Z1000 20),Z3849,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1597,Z5206,Z1597,Z1597⟩,⟨(R u109 Z2424 109),Z5807,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3258,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1277,Z4783,Z1277,Z1277⟩,⟨(R u109 Z1899 109),Z5367,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2681⟩,⟨⟨Z532,Z3326,Z532,Z532⟩,⟨Z1393,Z4898,Z1393,Z1393⟩,⟨Z2056,Z5553,Z2056,Z2056⟩,Z2823⟩,⟨⟨(R Z774 u71 71),Z3635,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1536,Z5069,Z1536,Z1536⟩,⟨(R u44 Z2262 44),Z5720,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R Z2969 u42 42)⟩,⟨⟨(R u84 Z1020 84),Z3887,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1628,Z5241,Z1628,Z1628⟩,⟨(R Z2482 u108 108),Z5831,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3176,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1106 85),Z4367,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1655,Z5283,Z1655,Z1655⟩,⟨(R u113 Z2506 113),Z5869,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u7 (R u6 Z355 6) 7),Z3278,(R u7 (R u6 Z355 6) 7),(R u7 (R u6 Z355 6) 7)⟩,⟨Z1323,Z4811,Z1323,Z1323⟩,⟨Z1967,Z5415,Z1967,Z1967⟩,Z2757⟩,⟨⟨(R u44 Z575 44),Z3418,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1480,(R Z4953 u76 76),Z1480,Z1480⟩,⟨Z2076,Z5604,Z2076,Z2076⟩,Z2854⟩,⟨⟨Z811,Z3763,Z811,Z811⟩,⟨Z1563,Z5121,Z1563,Z1563⟩,⟨(R u109 Z2324 109),Z5752,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1180 u71 71),(R Z4742 u76 76),(R Z1180 u71 71),(R Z1180 u71 71)⟩,⟨(R u106 Z1752 106),Z5310,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2553 113),Z5890,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3296,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,Z4850,Z1344,Z1344⟩,⟨(R u99 Z2015 99),Z5469,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2778⟩,⟨⟨(R u6 Z688 6),Z3503,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1505,(R Z4989 u76 76),Z1505,Z1505⟩,⟨(R u106 Z2181 106),Z5643,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z2881⟩,⟨⟨(R u84 Z920 84),Z3822,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1584,Z5180,Z1584,Z1584⟩,⟨(R u109 Z2364 109),Z5782,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3242,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1235,Z4769,Z1235,Z1235⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R Z485 u42 42),Z3314,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1381,Z4878,Z1381,Z1381⟩,⟨Z2044,Z5508,Z2044,Z2044⟩,Z2808⟩,⟨⟨(R u7 Z729 7),Z3609,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1522,(R Z5042 u76 76),Z1522,Z1522⟩,⟨(R u99 Z2233 99),Z5676,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z1008 84),Z3854,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1601,Z5213,Z1601,Z1601⟩,⟨(R u44 Z2452 44),Z5812,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u44 Z3064 44)⟩⟩,⟨⟨⟨(R u6 (R Z272 u5 5) 6),Z3262,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R Z1286 u81 81),Z4789,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u109 Z1912 109),Z5371,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z536,Z3372,Z536,Z536⟩,⟨(R u84 Z1429 84),Z4902,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2060,Z5561,Z2060,Z2060⟩,Z2831⟩,⟨⟨Z779,Z3680,Z779,Z779⟩,⟨Z1544,Z5079,Z1544,Z1544⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5726,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,Z2973⟩,⟨⟨(R u85 Z1052 85),Z4015,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1635,Z5255,Z1635,Z1635⟩,⟨(R Z2487 u108 108),Z5836,(R Z2487 u108 108),(R Z2487 u108 108)⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3188,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,Z4589,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5289,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z5875,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z397,Z3282,Z397,Z397⟩,⟨Z1330,Z4821,Z1330,Z1330⟩,⟨(R Z1974 u70 70),Z5430,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2762⟩,⟨⟨(R u109 Z653 109),Z3425,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1485,(R Z4966 u76 76),Z1485,Z1485⟩,⟨Z2080,Z5614,Z2080,Z2080⟩,Z2867⟩,⟨⟨Z819,Z3771,Z819,Z819⟩,⟨Z1569,Z5140,Z1569,Z1569⟩,⟨(R u109 Z2328 109),Z5757,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3023⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3210,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1201 20),(R Z4748 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1761 u97 97),Z5315,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z446 65),Z3300,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z4857,Z1354,Z1354⟩,⟨Z2031,Z5480,Z2031,Z2031⟩,Z2783⟩,⟨⟨Z703,Z3555,Z703,Z703⟩,⟨Z1509,(R Z5007 u76 76),Z1509,Z1509⟩,⟨(R (R u106 Z2185 106) u108 108),Z5647,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z2887⟩,⟨⟨(R Z934 u81 81),Z3826,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1589,Z5186,Z1589,Z1589⟩,⟨(R u109 Z2410 109),Z5787,(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3246,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1247,Z4774,Z1247,Z1247⟩,⟨(R u99 Z1845 99),Z5346,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u106 Z504 106),Z3318,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1385,Z4882,Z1385,Z1385⟩,⟨Z2048,Z5526,Z2048,Z2048⟩,Z2812⟩,⟨⟨Z751,Z3613,Z751,Z751⟩,⟨Z1526,(R Z5047 u76 76),Z1526,Z1526⟩,⟨(R u44 Z2248 44),Z5695,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u84 Z1012 84),Z3866,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1605,Z5219,Z1605,Z1605⟩,⟨Z2459,Z5816,Z2459,Z2459⟩,Z3083⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3266,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1294,Z4796,Z1294,Z1294⟩,⟨(R u6 Z1931 6),Z5385,(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z554,Z3378,Z554,Z554⟩,⟨(R Z1443 u76 76),(R Z4920 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2064,Z5577,Z2064,Z2064⟩,Z2836⟩,⟨⟨Z792,Z3692,Z792,Z792⟩,⟨Z1550,Z5092,Z1550,Z1550⟩,⟨(R u45 Z2312 45),Z5730,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2979⟩,⟨⟨(R u85 Z1063 85),(R Z4089 u76 76),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1640,Z5264,Z1640,Z1640⟩,⟨(R u49 Z2493 49),Z5856,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3197,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z4675,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1733 u42 42),Z5302,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2525 49),Z5880,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z402 u70 70) u71 71),Z3286,(R (R Z402 u70 70) u71 71),(R (R Z402 u70 70) u71 71)⟩,⟨Z1334,Z4830,Z1334,Z1334⟩,⟨(R u7 Z1987 7),Z5456,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2770⟩,⟨⟨(R u109 Z660 109),Z3456,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1490 85),(R Z4975 u76 76),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5622,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2871⟩,⟨⟨(R Z826 u76 76),Z3811,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1574,Z5147,Z1574,Z1574⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5764,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3028⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3220,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1215 84),Z4756,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z1799 99),Z5319,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u49 Z2586 49)⟩,⟨⟨Z455,Z3304,Z455,Z455⟩,⟨Z1370,Z4864,Z1370,Z1370⟩,⟨Z2035,Z5485,Z2035,Z2035⟩,Z2787⟩,⟨⟨Z716,Z3561,Z716,Z716⟩,⟨Z1513,(R Z5018 u76 76),Z1513,Z1513⟩,⟨(R u44 Z2192 44),Z5651,(R u44 Z2192 44),(R u44 Z2192 44)⟩,Z2891⟩,⟨⟨(R u84 Z968 84),Z3843,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1593,Z5193,Z1593,Z1593⟩,⟨(R u109 Z2420 109),Z5793,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3048⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3254,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1260,Z4779,Z1260,Z1260⟩,⟨(R u99 Z1851 99),Z5352,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u84 Z2672 84)⟩,⟨⟨Z518,Z3322,Z518,Z518⟩,⟨Z1389,Z4894,Z1389,Z1389⟩,⟨Z2052,Z5541,Z2052,Z2052⟩,Z2818⟩,⟨⟨Z760,Z3619,Z760,Z760⟩,⟨Z1531,(R Z5051 u76 76),Z1531,Z1531⟩,⟨(R u44 Z2252 44),Z5703,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z2946⟩,⟨⟨(R u84 Z1016 84),Z3880,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1609,Z5232,Z1609,Z1609⟩,⟨Z2475,Z5827,Z2475,Z2475⟩,(R Z3099 u108 108)⟩⟩,⟨⟨⟨(R u7 Z320 7),Z3270,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1307,Z4802,Z1307,Z1307⟩,⟨(R u6 Z1942 6),Z5392,(R u6 Z1942 6),(R u6 Z1942 6)⟩,Z2746⟩,⟨⟨(R Z560 u76 76),Z3385,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1454,(R Z4931 u76 76),Z1454,Z1454⟩,⟨Z2068,Z5583,Z2068,Z2068⟩,Z2840⟩,⟨⟨Z799,Z3726,Z799,Z799⟩,⟨Z1554,Z5099,Z1554,Z1554⟩,⟨(R u109 Z2316 109),Z5743,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u85 (R Z1071 u81 81) 85),Z4249,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1645,Z5268,Z1645,Z1645⟩,⟨(R u49 Z2497 49),Z5860,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3171,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1093 6),Z4271,(R u6 Z1093 6),(R u6 Z1093 6)⟩,⟨Z1652,Z5280,Z1652,Z1652⟩,⟨(R u49 Z2502 49),Z5866,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3275,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1320,Z4808,Z1320,Z1320⟩,⟨Z1961,Z5412,Z1961,Z1961⟩,Z2754⟩,⟨⟨Z566,Z3413,Z566,Z566⟩,⟨Z1477,(R Z4939 u76 76),Z1477,Z1477⟩,⟨Z2073,Z5599,Z2073,Z2073⟩,Z2848⟩,⟨⟨Z805,Z3738,Z805,Z805⟩,⟨Z1560,Z5113,Z1560,Z1560⟩,⟨(R u109 Z2321 109),Z5749,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3202,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1168 85),(R Z4735 u76 76),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u106 Z1749 106),Z5307,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2549 113),Z5887,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1339,Z4840,Z1339,Z1339⟩,⟨(R u99 Z2008 99),Z5463,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2775⟩,⟨⟨(R u6 Z682 6),Z3473,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1502,(R Z4986 u76 76),Z1502,Z1502⟩,⟨(R u106 Z2172 106),Z5640,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2877⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3818,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,Z5161,Z1579,Z1579⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5779,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3033⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3238,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1226 84),Z4765,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5329,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨(R Z482 u42 42),Z3311,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1378,Z4873,Z1378,Z1378⟩,⟨Z2041,Z5504,Z2041,Z2041⟩,Z2801⟩,⟨⟨(R Z722 u70 70),Z3604,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1519,(R Z5031 u76 76),Z1519,Z1519⟩,⟨(R u99 Z2229 99),Z5667,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u20 Z1004 20),Z3850,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1598,Z5209,Z1598,Z1598⟩,⟨Z2435,Z5808,Z2435,Z2435⟩,Z3053⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z3259,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R Z1282 u81 81),Z4784,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u109 Z1905 109),Z5368,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z533,Z3327,Z533,Z533⟩,⟨(R u20 Z1411 20),Z4899,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2057,Z5555,Z2057,Z2057⟩,Z2827⟩,⟨⟨(R Z775 u71 71),Z3637,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1537,Z5072,Z1537,Z1537⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5721,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,(R Z2970 u42 42)⟩,⟨⟨(R u84 Z1021 84),Z3888,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1629,Z5242,Z1629,Z1629⟩,⟨(R Z2483 u108 108),Z5832,(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R Z3104 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3180,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1107 85),Z4399,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1656,Z5284,Z1656,Z1656⟩,⟨(R u113 Z2507 113),Z5870,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u7 (R u6 Z357 6) 7),Z3279,(R u7 (R u6 Z357 6) 7),(R u7 (R u6 Z357 6) 7)⟩,⟨Z1324,Z4812,Z1324,Z1324⟩,⟨Z1971,Z5416,Z1971,Z1971⟩,Z2758⟩,⟨⟨(R u44 Z578 44),Z3420,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u85 Z1481 85),(R Z4958 u76 76),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2077,Z5606,Z2077,Z2077⟩,Z2862⟩,⟨⟨Z812,Z3765,Z812,Z812⟩,⟨Z1564,Z5122,Z1564,Z1564⟩,⟨(R u109 Z2325 109),Z5753,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3020⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3207,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1193 20),(R Z4743 u76 76),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u106 Z1753 106),Z5311,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z440 65),Z3297,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z4853,Z1345,Z1345⟩,⟨(R u99 Z2020 99),Z5472,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2780⟩,⟨⟨Z694,Z3512,Z694,Z694⟩,⟨Z1506,(R Z4997 u76 76),Z1506,Z1506⟩,⟨(R u106 Z2182 106),Z5644,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z2882⟩,⟨⟨(R u84 Z922 84),Z3823,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1586,Z5183,Z1586,Z1586⟩,⟨(R u109 Z2365 109),Z5783,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3041⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3243,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1236,Z4771,Z1236,Z1236⟩,⟨(R u44 Z1829 44),Z5341,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u20 Z2646 20)⟩,⟨⟨(R u106 Z492 106),Z3315,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,Z4879,Z1382,Z1382⟩,⟨Z2045,Z5515,Z2045,Z2045⟩,Z2809⟩,⟨⟨Z730,Z3610,Z730,Z730⟩,⟨Z1523,(R Z5043 u76 76),Z1523,Z1523⟩,⟨(R u99 Z2235 99),Z5677,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u84 Z1009 84),Z3855,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1602,Z5216,Z1602,Z1602⟩,⟨(R u44 Z2453 44),Z5813,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3079⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3263,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1287 u81 81),Z4790,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u109 Z1917 109),Z5372,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z537,Z3373,Z537,Z537⟩,⟨(R u84 Z1431 84),(R Z4906 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2061,Z5563,Z2061,Z2061⟩,Z2833⟩,⟨⟨Z783,Z3689,Z783,Z783⟩,⟨Z1547,Z5087,Z1547,Z1547⟩,⟨(R u44 Z2267 44),Z5727,(R u44 Z2267 44),(R u44 Z2267 44)⟩,(R u106 Z2975 106)⟩,⟨⟨(R u85 Z1053 85),Z4017,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1636,Z5259,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z5853,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3189,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z4609,Z1120,Z1120⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5290,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z5876,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z399,Z3283,Z399,Z399⟩,⟨Z1331,Z4823,Z1331,Z1331⟩,⟨(R Z1975 u70 70),Z5437,(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2763⟩,⟨⟨(R u109 Z654 109),Z3427,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1486,(R Z4970 u76 76),Z1486,Z1486⟩,⟨Z2081,Z5619,Z2081,Z2081⟩,Z2868⟩,⟨⟨Z823,Z3773,Z823,Z823⟩,⟨Z1570,Z5143,Z1570,Z1570⟩,⟨(R u45 Z2331 45),Z5758,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3024⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1209 84),Z4752,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 Z1796 99),Z5316,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z447 65),Z3301,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z4858,Z1357,Z1357⟩,⟨Z2032,Z5482,Z2032,Z2032⟩,Z2784⟩,⟨⟨Z709,Z3557,Z709,Z709⟩,⟨Z1510,(R Z5011 u76 76),Z1510,Z1510⟩,⟨(R (R u106 Z2186 106) u108 108),Z5648,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z2888⟩,⟨⟨Z936,Z3830,Z936,Z936⟩,⟨Z1590,Z5187,Z1590,Z1590⟩,⟨(R u109 Z2411 109),Z5790,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3247,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1256,Z4775,Z1256,Z1256⟩,⟨(R u99 Z1847 99),Z5347,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u106 Z505 106),Z3319,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1386,Z4889,Z1386,Z1386⟩,⟨Z2049,Z5527,Z2049,Z2049⟩,Z2813⟩,⟨⟨Z753,Z3614,Z753,Z753⟩,⟨Z1528,(R Z5048 u76 76),Z1528,Z1528⟩,⟨(R u44 Z2249 44),Z5698,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u84 Z1013 84),Z3868,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨Z2469,Z5823,Z2469,Z2469⟩,Z3085⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3267,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1295,Z4797,Z1295,Z1295⟩,⟨Z1936,Z5386,Z1936,Z1936⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z555,Z3380,Z555,Z555⟩,⟨Z1447,(R Z4922 u76 76),Z1447,Z1447⟩,⟨Z2065,Z5578,Z2065,Z2065⟩,Z2837⟩,⟨⟨Z794,Z3694,Z794,Z794⟩,⟨Z1551,Z5094,Z1551,Z1551⟩,⟨(R u109 Z2313 109),Z5731,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u85 Z1064 85),(R Z4099 u76 76),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1641,Z5265,Z1641,Z1641⟩,⟨(R u49 Z2494 49),Z5857,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3198,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u7 Z1149 7),Z4699,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1734 u42 42),Z5303,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2527 49),Z5881,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z3287,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1335,Z4832,Z1335,Z1335⟩,⟨(R u7 Z1997 7),Z5459,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2771⟩,⟨⟨(R u109 Z663 109),Z3469,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u85 Z1491 85),(R Z4976 u76 76),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5624,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2872⟩,⟨⟨Z827,Z3813,Z827,Z827⟩,⟨Z1575,Z5148,Z1575,Z1575⟩,⟨(R u109 Z2357 109),Z5765,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3029⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3229,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1219 84),Z4757,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z1800 99),Z5322,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 Z2602 113)⟩,⟨⟨Z459,Z3307,Z459,Z459⟩,⟨Z1371,Z4868,Z1371,Z1371⟩,⟨Z2036,Z5487,Z2036,Z2036⟩,Z2789⟩,⟨⟨(R Z718 u70 70),Z3598,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1515,(R Z5024 u76 76),Z1515,Z1515⟩,⟨(R u44 Z2193 44),Z5652,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z2892⟩,⟨⟨(R u84 Z970 84),Z3845,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1594,Z5195,Z1594,Z1594⟩,⟨(R u109 Z2421 109),Z5802,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3049⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3255,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨Z1261,Z4780,Z1261,Z1261⟩,⟨Z1857,Z5363,Z1857,Z1857⟩,(R u84 Z2673 84)⟩,⟨⟨Z519,Z3323,Z519,Z519⟩,⟨Z1390,Z4895,Z1390,Z1390⟩,⟨Z2053,Z5542,Z2053,Z2053⟩,Z2819⟩,⟨⟨Z762,Z3620,Z762,Z762⟩,⟨Z1532,(R Z5053 u76 76),Z1532,Z1532⟩,⟨(R u44 Z2259 44),Z5704,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z2959⟩,⟨⟨(R u84 Z1017 84),Z3881,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1610,Z5233,Z1610,Z1610⟩,⟨Z2476,Z5828,Z2476,Z2476⟩,Z3100⟩⟩,⟨⟨⟨(R u7 (R Z321 u5 5) 7),Z3271,(R u7 (R Z321 u5 5) 7),(R u7 (R Z321 u5 5) 7)⟩,⟨Z1315,Z4803,Z1315,Z1315⟩,⟨(R u6 Z1943 6),Z5395,(R u6 Z1943 6),(R u6 Z1943 6)⟩,Z2747⟩,⟨⟨(R Z561 u76 76),Z3386,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1459,(R Z4932 u76 76),Z1459,Z1459⟩,⟨Z2069,Z5584,Z2069,Z2069⟩,Z2841⟩,⟨⟨Z800,Z3727,Z800,Z800⟩,⟨Z1556,Z5100,Z1556,Z1556⟩,⟨(R u109 Z2317 109),Z5744,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u106 Z2988 106)⟩,⟨⟨(R u85 (R Z1072 u81 81) 85),Z4251,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1646,Z5272,Z1646,Z1646⟩,⟨(R u49 Z2498 49),Z5861,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3173,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u6 Z1096 6),Z4319,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z1653,Z5281,Z1653,Z1653⟩,⟨(R u49 Z2503 49),Z5867,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z353,Z3276,Z353,Z353⟩,⟨Z1321,Z4809,Z1321,Z1321⟩,⟨Z1962,Z5413,Z1962,Z1962⟩,Z2755⟩,⟨⟨(R u44 Z569 44),Z3415,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u85 Z1478 85),(R Z4941 u76 76),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2074,Z5602,Z2074,Z2074⟩,Z2849⟩,⟨⟨Z806,Z3756,Z806,Z806⟩,⟨Z1561,Z5114,Z1561,Z1561⟩,⟨(R u109 Z2322 109),Z5750,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3005⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1170 85),(R Z4737 u76 76),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1750,Z5308,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z5888,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3293,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1340,Z4844,Z1340,Z1340⟩,⟨(R u99 Z2009 99),Z5464,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2776⟩,⟨⟨Z683,Z3475,Z683,Z683⟩,⟨Z1503,(R Z4987 u76 76),Z1503,Z1503⟩,⟨(R u106 Z2179 106),Z5641,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2878⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3820,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1580,Z5162,Z1580,Z1580⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5780,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3239,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1227 84),Z4767,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5331,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z483 u42 42),Z3312,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1379,Z4875,Z1379,Z1379⟩,⟨Z2042,Z5505,Z2042,Z2042⟩,Z2804⟩,⟨⟨(R Z723 u70 70),Z3606,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1520,(R Z5033 u76 76),Z1520,Z1520⟩,⟨(R u99 Z2230 99),Z5668,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u20 Z1006 20),Z3852,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1599,Z5211,Z1599,Z1599⟩,⟨(R u44 Z2440 44),Z5810,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u44 Z3055 44)⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3260,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R Z1283 u81 81),Z4786,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u109 Z1906 109),Z5369,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z534,Z3328,Z534,Z534⟩,⟨(R u84 Z1422 84),Z4900,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2058,Z5556,Z2058,Z2058⟩,Z2828⟩,⟨⟨(R Z776 u71 71),Z3639,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1539,Z5073,Z1539,Z1539⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5723,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,(R Z2971 u42 42)⟩,⟨⟨(R u84 Z1022 84),Z3889,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1630,Z5243,Z1630,Z1630⟩,⟨(R Z2484 u108 108),Z5833,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3182,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1109 85),Z4447,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1657,Z5287,Z1657,Z1657⟩,⟨(R u113 Z2508 113),Z5871,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u7 Z362 7),Z3280,(R u7 Z362 7),(R u7 Z362 7)⟩,⟨Z1326,Z4818,Z1326,Z1326⟩,⟨(R Z1972 u70 70),Z5417,(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2759⟩,⟨⟨(R u45 Z622 45),Z3422,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u85 Z1482 85),(R Z4961 u76 76),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2078,Z5608,Z2078,Z2078⟩,Z2865⟩,⟨⟨Z817,Z3767,Z817,Z817⟩,⟨Z1565,Z5134,Z1565,Z1565⟩,⟨(R u109 Z2326 109),Z5755,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3021⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3208,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1199 20),(R Z4745 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u106 Z1755 106),Z5313,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z441 65),Z3298,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1351,Z4854,Z1351,Z1351⟩,⟨(R Z2027 u71 71),Z5477,(R Z2027 u71 71),(R Z2027 u71 71)⟩,Z2781⟩,⟨⟨Z698,Z3515,Z698,Z698⟩,⟨Z1507,(R Z4998 u76 76),Z1507,Z1507⟩,⟨(R (R u106 Z2183 106) u108 108),Z5645,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z2883⟩,⟨⟨(R u84 Z923 84),Z3824,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1587,Z5184,Z1587,Z1587⟩,⟨(R u45 Z2396 45),Z5785,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3042⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3244,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1238,Z4772,Z1238,Z1238⟩,⟨(R u44 Z1832 44),Z5342,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u106 Z495 106),Z3316,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1383,Z4880,Z1383,Z1383⟩,⟨Z2046,Z5516,Z2046,Z2046⟩,Z2810⟩,⟨⟨(R u7 Z732 7),Z3611,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1524,(R Z5044 u76 76),Z1524,Z1524⟩,⟨(R Z2238 u108 108),Z5682,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u84 Z1010 84),Z3856,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1603,Z5217,Z1603,Z1603⟩,⟨(R u44 Z2454 44),Z5814,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3080⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3264,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1288,Z4791,Z1288,Z1288⟩,⟨(R Z1920 u97 97),Z5380,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2718 113)⟩,⟨⟨Z538,Z3375,Z538,Z538⟩,⟨(R u84 Z1435 84),(R Z4908 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2062,Z5573,Z2062,Z2062⟩,Z2834⟩,⟨⟨Z785,Z3690,Z785,Z785⟩,⟨Z1548,Z5090,Z1548,Z1548⟩,⟨(R u44 (R Z2268 u42 42) 44),Z5728,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩,Z2976⟩,⟨⟨(R u85 Z1057 85),Z4019,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1638,Z5260,Z1638,Z1638⟩,⟨(R u49 Z2491 49),Z5854,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3193,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1128 u70 70),Z4633,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5877,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z3284,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1332,Z4826,Z1332,Z1332⟩,⟨(R Z1976 u70 70),Z5438,(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2768⟩,⟨⟨(R u109 Z657 109),Z3428,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u85 Z1487 85),(R Z4973 u76 76),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2082,Z5620,Z2082,Z2082⟩,Z2869⟩,⟨⟨(R Z824 u76 76),Z3774,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1571,Z5144,Z1571,Z1571⟩,⟨(R u45 Z2338 45),Z5760,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3025⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1213 84),Z4753,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z1797 99),Z5317,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2574⟩,⟨⟨(R u65 Z449 65),Z3302,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z4859,Z1360,Z1360⟩,⟨Z2033,Z5483,Z2033,Z2033⟩,Z2785⟩,⟨⟨Z710,Z3559,Z710,Z710⟩,⟨Z1511,(R Z5012 u76 76),Z1511,Z1511⟩,⟨(R (R u106 Z2188 106) u108 108),Z5649,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z2889⟩,⟨⟨Z962,Z3832,Z962,Z962⟩,⟨Z1591,Z5189,Z1591,Z1591⟩,⟨(R u109 Z2412 109),Z5791,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3248,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1257,Z4776,Z1257,Z1257⟩,⟨(R u99 Z1848 99),Z5348,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u84 Z2669 84)⟩,⟨⟨(R Z506 u76 76),Z3320,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1387,Z4891,Z1387,Z1387⟩,⟨Z2050,Z5528,Z2050,Z2050⟩,Z2815⟩,⟨⟨Z756,Z3615,Z756,Z756⟩,⟨Z1529,(R Z5049 u76 76),Z1529,Z1529⟩,⟨(R u44 Z2250 44),Z5699,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u84 Z1014 84),Z3874,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1607,Z5221,Z1607,Z1607⟩,⟨Z2470,Z5824,Z2470,Z2470⟩,Z3089⟩⟩,⟨⟨⟨(R u7 Z310 7),Z3268,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1297,Z4800,Z1297,Z1297⟩,⟨(R u6 Z1937 6),Z5387,(R u6 Z1937 6),(R u6 Z1937 6)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z557,Z3382,Z557,Z557⟩,⟨Z1448,(R Z4924 u76 76),Z1448,Z1448⟩,⟨Z2066,Z5579,Z2066,Z2066⟩,Z2838⟩,⟨⟨Z795,Z3696,Z795,Z795⟩,⟨Z1552,Z5096,Z1552,Z1552⟩,⟨(R u109 Z2314 109),Z5740,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2983⟩,⟨⟨(R u85 Z1069 85),Z4157,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1642,Z5266,Z1642,Z1642⟩,⟨(R u49 Z2495 49),Z5858,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3199,Z35,Z35⟩,⟨(R u85 Z1157 85),Z4725,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1735,Z5304,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z5882,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3289,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1336,Z4833,Z1336,Z1336⟩,⟨(R Z1998 u35 35),Z5460,(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2772⟩,⟨⟨(R u109 Z664 109),Z3470,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1496,(R Z4980 u76 76),Z1496,Z1496⟩,⟨(R u109 Z2121 109),Z5627,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2874⟩,⟨⟨(R Z828 u76 76),Z3814,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1576,Z5149,Z1576,Z1576⟩,⟨(R u109 Z2358 109),Z5766,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3030⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3233,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1220 84),Z4760,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z1809 99),Z5323,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u113 Z2603 113)⟩,⟨⟨Z471,Z3308,Z471,Z471⟩,⟨Z1373,Z4870,Z1373,Z1373⟩,⟨Z2038,Z5498,Z2038,Z2038⟩,Z2792⟩,⟨⟨(R Z719 u70 70),Z3601,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1516,(R Z5025 u76 76),Z1516,Z1516⟩,⟨(R u44 Z2195 44),Z5658,(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z2893⟩,⟨⟨(R u84 Z971 84),Z3847,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1595,Z5197,Z1595,Z1595⟩,⟨(R u109 Z2422 109),Z5803,(R u109 Z2422 109),(R u109 Z2422 109)⟩,Z3050⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3256,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨Z1262,Z4781,Z1262,Z1262⟩,⟨(R Z1870 u108 108),Z5364,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u84 Z2674 84)⟩,⟨⟨Z522,Z3324,Z522,Z522⟩,⟨Z1391,Z4896,Z1391,Z1391⟩,⟨Z2054,Z5547,Z2054,Z2054⟩,Z2821⟩,⟨⟨(R Z771 u71 71),Z3632,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1533,(R Z5055 u76 76),Z1533,Z1533⟩,⟨(R u44 Z2260 44),Z5706,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R Z2967 u42 42)⟩,⟨⟨(R u84 Z1018 84),Z3882,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1616,Z5238,Z1616,Z1616⟩,⟨Z2477,Z5829,Z2477,Z2477⟩,(R Z3101 u108 108)⟩⟩,⟨⟨⟨(R u7 (R Z322 u5 5) 7),Z3272,(R u7 (R Z322 u5 5) 7),(R u7 (R Z322 u5 5) 7)⟩,⟨Z1317,Z4804,Z1317,Z1317⟩,⟨Z1951,Z5405,Z1951,Z1951⟩,Z2748⟩,⟨⟨(R Z562 u76 76),Z3388,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1474,(R Z4934 u76 76),Z1474,Z1474⟩,⟨Z2070,Z5585,Z2070,Z2070⟩,Z2842⟩,⟨⟨Z801,Z3729,Z801,Z801⟩,⟨Z1557,Z5101,Z1557,Z1557⟩,⟨(R u109 Z2318 109),Z5745,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u85 (R Z1074 u81 81) 85),Z4253,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1647,Z5273,Z1647,Z1647⟩,⟨(R u49 Z2499 49),Z5863,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p523793 ok523793)
