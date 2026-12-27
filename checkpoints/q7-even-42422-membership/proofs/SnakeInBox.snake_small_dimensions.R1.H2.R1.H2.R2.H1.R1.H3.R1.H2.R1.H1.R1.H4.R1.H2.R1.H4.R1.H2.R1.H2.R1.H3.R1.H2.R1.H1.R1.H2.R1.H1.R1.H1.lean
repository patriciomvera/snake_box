import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s445022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956054201) (lf 57349) (lf 57349)) (node (lf 88521357615247) (lf 864785690750451747) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 9371909854331165917228) (lf 106115557187757) (lf 106115557187757)) (lf 104576584825608356753915930)) (node (node (lf 42332338626571) (lf 70926889590897) (lf 42332338626571) (lf 42332338626571)) (node (lf 466993) (lf 9150368766067990708240) (lf 466993) (lf 466993)) (node (lf 9371810785588483047582) (lf 9372062982216054931510) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 141302345441441)) (node (node (lf 88520417992845) (lf 3162391) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879686289) (lf 1117005965339246616) (lf 11879686289) (lf 11879686289)) (node (lf 13758980235) (lf 9150593980134220103758) (lf 13758980235) (lf 13758980235)) (lf 16980222125)) (node (node (lf 819742003734659206) (lf 3473755) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 6862972508620426952734) (lf 135802102669463) (lf 135802102669463)) (lf 14832836805) (lf 2007157))) (node (node (node (lf 1204363) (lf 68727329235005) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843104910) (lf 1008913531800387648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697964) (lf 7600959373956556062766) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1810525)) (node (node (lf 95117487743109) (lf 141304358969585) (lf 95117487743109) (lf 95117487743109)) (node (lf 1908921) (lf 9371864802941729341456) (lf 1908921) (lf 1908921)) (node (lf 141300197744801) (lf 9372026955618059157562) (lf 141300197744801) (lf 141300197744801)) (lf 1876163)) (node (node (lf 5570207763) (lf 3244321) (lf 5570207763) (lf 5570207763)) (node (lf 92487031301390908245950482) (lf 9150359765465805717532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 1310752) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422)) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825639449) (lf 8264979101420431556638) (lf 3825639449) (lf 3825639449)) (lf 1761367) (lf 69827109511255))) (node (node (node (lf 13221798021) (lf 69826975227967) (lf 13221798021) (lf 13221798021)) (node (lf 87046201075363972919820312) (lf 1080987068958376032) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823216672815) (lf 9371810779537410097204) (lf 69823216672815) (lf 69823216672815)) (lf 8523620447)) (node (node (lf 43432789794827) (lf 3195139) (lf 43432789794827) (lf 43432789794827)) (node (lf 1548461) (lf 963856087935844376) (lf 1548461) (lf 1548461)) (node (lf 55530505183301) (lf 8855401031261475225664) (lf 55530505183301) (lf 55530505183301)) (lf 1892455)) (node (node (lf 29138736029701) (lf 3309885) (lf 29138736029701) (lf 29138736029701)) (node (lf 64325524299797) (lf 9150422815860589019164) (lf 64325524299797) (lf 64325524299797)) (lf 13893214353) (lf 9372026984762097385646)) (node (node (lf 33537050976269) (lf 3252619) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 8855355976573503766558) (lf 138001394393267) (lf 138001394393267)) (lf 1108007568553951382) (lf 140204310421719))) (node (node (node (lf 13490004103) (lf 9445881521099734106302) (lf 13490004103) (lf 13490004103)) (node (lf 1008911880453079184) (lf 9297861653864642740240) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117039) (lf 9372026952319524274228) (lf 140200686117039) (lf 140200686117039)) (lf 1843297)) (node (node (lf 96217938911367) (lf 3211535) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452263) (lf 1080966172666970136) (lf 16040452263) (lf 16040452263)) (node (lf 1468229558850879494) (lf 9150512912042392404040) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 15638257865)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 9150503880653881835548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16175079569) (lf 1974505)) (node (node (lf 6936696433977169445004) (lf 107215269134360) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 7084369473998944649260) (lf 33539064504349) (lf 33539064504349)) (lf 12691900407449987383320) (lf 70926621122649)))) (node (node (node (node (lf 90119) (lf 9187586568371679461560) (lf 90119) (lf 90119)) (node (lf 122606352326807) (lf 878307492533633076) (lf 122606352326807) (lf 122606352326807)) (node (lf 103916399665309) (lf 7600869301964008489006) (lf 103916399665309) (lf 103916399665309)) (lf 2056413)) (node (node (lf 24740957921293) (lf 70926889394241) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450151) (lf 9371756716550672252944) (lf 1450151) (lf 1450151)) (node (lf 70922862583869) (lf 9371810782835944980538) (lf 70922862583869) (lf 70922862583869)) (lf 876645)) (node (node (lf 11879456911) (lf 3293463) (lf 11879456911) (lf 11879456911)) (node (lf 16174686353) (lf 1117024657037197336) (lf 16174686353) (lf 16174686353)) (node (lf 12249052438445024641036) (lf 9372026971011221946454) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 138554572898476)) (node (node (lf 963870386419851398) (lf 3473761) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617327796375) (lf 9150368773764572102686) (lf 100617327796375) (lf 100617327796375)) (lf 14564237461) (lf 13724918087124272316468))) (node (node (node (lf 1089541) (lf 17249050869) (lf 1089541) (lf 1089541)) (node (lf 18144022470681) (lf 1135014321366990912) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808193998979228) (lf 8855364992568851546158) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6241755165)) (node (node (lf 6346382602072256233604) (lf 141304358904001) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468555) (lf 9150548910053085855760) (lf 11745468555) (lf 11745468555)) (node (lf 141300197695649) (lf 8265042170506912530496) (lf 141300197695649) (lf 141300197695649)) (lf 133056343867586)) (node (node (lf 10403094675) (lf 3309863) (lf 10403094675) (lf 10403094675)) (node (lf 133602945179827) (lf 9150368772665060474908) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322920488879339945998) (lf 1605700) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140203907735783)) (node (node (lf 10671595675) (lf 3457393) (lf 10671595675) (lf 10671595675)) (node (lf 12953526455) (lf 7527136360068471586846) (lf 12953526455) (lf 12953526455)) (lf 7986667543) (lf 113039213253971786519593046))) (node (node (node (lf 122887) (lf 141304358953199) (lf 122887) (lf 122887)) (node (lf 88521357631633) (lf 702640708586242064) (lf 88521357631633) (lf 88521357631633)) (node (lf 96114251527134608856891438) (lf 9371846808334429126708) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6375989279)) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686285) (lf 864777994168942616) (lf 11879686285) (lf 11879686285)) (node (lf 1459221259681832964) (lf 8855446067257749012544) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16040927463)) (node (node (lf 10182836929063844724740) (lf 3244351) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 7896071240443822080028) (lf 103915996995749) (lf 103915996995749)) (lf 16175079631) (lf 1657395039200723048)) (node (node (lf 88521223397517) (lf 3424633) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 9150512888952648220702) (lf 105015911276699) (lf 105015911276699)) (lf 66526426882121) (lf 140204310192311))) (node (node (node (lf 1138699) (lf 9408965512754617893054) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 7600770206279531741200) (lf 12148121765) (lf 12148121765)) (node (lf 140200551866551) (lf 7896071254737473241142) (lf 140200551866551) (lf 140200551866551)) (lf 12987084341976450695200)) (node (node (lf 6420178585566483398790) (lf 3326223) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 963875879145439256) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973286981) (lf 9150593976835685220424) (lf 5973286981) (lf 5973286981)) (lf 16175145161)) (node (node (lf 84022336846697872777953286) (lf 3260743) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 9371909845535072895004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1080987069697327248) (lf 1990771)) (node (node (lf 8117414155484147122316) (lf 900827138327379996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 7379562415175108132908) (lf 68723839311917) (lf 68723839311917)) (lf 123709622509769) (lf 141303956300021)))) (node (node (node (node (lf 9518673074317735018500) (lf 16980599027) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 105014032031895) (lf 1144014369366392867) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115557138589) (lf 7379535394676855488558) (lf 106115557138589) (lf 106115557138589)) (lf 1826971)) (node (node (lf 42334217805837) (lf 70926084087873) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450149) (lf 8855301925681393827856) (lf 1450149) (lf 1450149)) (node (lf 70922862567457) (lf 8855355991966666555450) (lf 70922862567457) (lf 70922862567457)) (lf 942183)) (node (node (lf 11879456909) (lf 3424537) (lf 11879456909) (lf 11879456909)) (node (lf 30240126951443) (lf 6420178592157042720796) (lf 30240126951443) (lf 30240126951443)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (lf 62129856929871)) (node (node (lf 48930482233367) (lf 3162467) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (lf 16443482261) (lf 16980582645))) (node (node (node (lf 9463472261) (lf 16980549853) (lf 9463472261) (lf 9463472261)) (node (lf 18143888220177) (lf 927851487487967304) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356244511) (lf 9371954891426951331886) (lf 35738356244511) (lf 35738356244511)) (lf 1810637)) (node (node (lf 7527046286980775231620) (lf 9482770506747171700960) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12483674284) (lf 9371954874934276915216) (lf 12483674284) (lf 12483674284)) (node (lf 9445602264933595545760) (lf 9298077853035035983936) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16443580645)) (node (node (lf 12013723795) (lf 3227955) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177462849682) (lf 7600869292068403839004) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14966972559) (lf 2015350) (lf 14966972559) (lf 14966972559)) (lf 140203773452495)) (node (node (lf 10671579283) (lf 3195253) (lf 10671579283) (lf 10671579283)) (node (lf 16711688377) (lf 8855301933377975222302) (lf 16711688377) (lf 16711688377)) (lf 135804653084887) (lf 113039213253971785714155574))) (node (node (node (lf 10134610055) (lf 141304358887615) (lf 10134610055) (lf 10134610055)) (node (lf 123705863954577) (lf 6346382602065745772560) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251522628260181950494) (lf 8265105214304626065460) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15101321375)) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433647) (lf 1116987273641295896) (lf 1433647) (lf 1433647)) (node (lf 13490495621) (lf 9150666030031676768320) (lf 13490495621) (lf 13490495621)) (lf 16577781927)) (node (node (lf 10537312389) (lf 3350935) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573477) (lf 9371810766343270563868) (lf 134702322573477) (lf 134702322573477)) (lf 16174915785) (lf 1657395039200673840)) (node (node (lf 88521223348365) (lf 3416479) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550824091) (lf 9150666011339979096094) (lf 12550824091) (lf 12550824091)) (lf 53332287234073) (lf 9372063017957968232630))) (node (node (node (lf 1155211) (lf 70927023841377) (lf 1155211) (lf 1155211)) (node (lf 1026919682631049348) (lf 9297870661063897497616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 105015642808479) (lf 7600959378354602573878) (lf 105015642808479) (lf 105015642808479)) (lf 17248821471)) (node (node (lf 7600842271574581174406) (lf 3457297) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 1144019866924613656) (lf 1450033) (lf 1450033)) (node (lf 14564270277) (lf 9372062992111659581512) (lf 14564270277) (lf 14564270277)) (lf 16980517093)) (node (node (lf 84023517546408279848181766) (lf 3391821) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65425170161715) (lf 9150666010240467468316) (lf 65425170161715) (lf 65425170161715)) (lf 1990867) (lf 16577896691)) (node (node (lf 34636831121431) (lf 1144000075715076124) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570810909) (lf 8265006130714777223212) (lf 68723570810909) (lf 68723570810909)) (lf 16711950553) (lf 141303956299993)))) (node (node (node (node (lf 1597573) (lf 1144052860663513274) (lf 1597573) (lf 1597573)) (node (lf 122608365592719) (lf 1116999922454822970) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 8855301942174068244526) (lf 139100905971885) (lf 139100905971885)) (lf 2056395)) (node (node (lf 81000834017453136398098442) (lf 116061638510494949099438144) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515697) (lf 7600959357463881646096) (lf 1515697) (lf 1515697)) (node (lf 106115691421857) (lf 9371909862027747311674) (lf 106115691421857) (lf 106115691421857)) (lf 942115)) (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (node (lf 32439284424723) (lf 8855148809891132719132) (lf 32439284424723) (lf 32439284424723)) (node (lf 1810637) (lf 1146892) (lf 1810637) (lf 1810637)) (lf 61030076637231)) (node (node (lf 84628054144109948558278664) (lf 3162479) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9076653869361651925158) (lf 7896026205547059920926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1098999269854691476) (lf 16980549861))) (node (node (node (lf 11074117765) (lf 2089087) (lf 11074117765) (lf 11074117765)) (node (lf 35736342700049) (lf 1135017070347386952) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956063) (lf 8264979113515059462196) (lf 69823350956063) (lf 69823350956063)) (lf 14832738461)) (node (node (lf 43431850270731) (lf 9482770504547611443392) (lf 43431850270731) (lf 43431850270731)) (node (lf 1417261) (lf 9372062961325334003728) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (lf 1876133)) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 9297969746852769595420) (lf 33538661834773) (lf 33538661834773)) (lf 1071978770998050958) (lf 1144046262788341966)) (node (node (lf 1286173) (lf 3342709) (lf 1286173) (lf 1286173)) (node (lf 105016045559987) (lf 7600959365160463040542) (lf 105016045559987) (lf 105016045559987)) (lf 135804653068439) (lf 140204444672215))) (node (node (node (lf 1677860873) (lf 140204310388927) (lf 1677860873) (lf 1677860873)) (node (lf 864779649745649808) (lf 7600761199080276983824) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691372719) (lf 8855446060660679245876) (lf 106115691372719) (lf 106115691372719)) (lf 17114587343)) (node (node (lf 113811198713999) (lf 3260685) (lf 113811198713999) (lf 113811198713999)) (node (lf 16040468655) (lf 1116991671687872536) (lf 16040468655) (lf 16040468655)) (node (lf 5302198279) (lf 9372062987713613070400) (lf 5302198279) (lf 5302198279)) (lf 7584161865)) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 9150485866255372320796) (lf 134702591025301) (lf 134702591025301)) (lf 16174915729) (lf 17248952559)) (node (node (lf 121506840682637) (lf 3211649) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 7600842279266732589100) (lf 35738222026805) (lf 35738222026805)) (lf 12691792317210438467608) (lf 2039929))) (node (node (node (lf 13624270987) (lf 70927023808577) (lf 13624270987) (lf 13624270987)) (node (lf 15503581351) (lf 9371720687753653223440) (lf 15503581351) (lf 15503581351)) (node (lf 7084410014100092207262) (lf 8855355989767643299894) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101304993)) (node (node (lf 18143082831885) (lf 3227925) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953460911) (lf 1135017065582231576) (lf 12953460911) (lf 12953460911)) (node (lf 14564270217) (lf 9372026965513663807564) (lf 14564270217) (lf 14564270217)) (lf 16174915757)) (node (node (lf 100615985488007) (lf 3490135) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957911) (lf 6862963501421172195358) (lf 101717107957911) (lf 101717107957911)) (lf 14564352149) (lf 16577880243)) (node (node (lf 86441664369572614550798358) (lf 900827138461597726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 95509714830349899919687708) (lf 9371810775139363586092) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 778333) (lf 141303956283625))))) (node (node (node (node (node (lf 90117) (lf 9445854497302812360920) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 878307491996762156) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 9150666019036560490540) (lf 106115557187741) (lf 106115557187741)) (lf 1827037)) (node (node (lf 42333143932939) (lf 70926889590881) (lf 42333143932939) (lf 42333143932939)) (node (lf 401417) (lf 9371729694952907980816) (lf 401417) (lf 401417)) (node (lf 9371806279240076607646) (lf 7379562422871689527354) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17248821409)) (node (node (lf 9731956877) (lf 3211543) (lf 9731956877) (lf 9731956877)) (node (lf 16174686381) (lf 1144027563506122776) (lf 16174686381) (lf 16174686381)) (node (lf 13893197963) (lf 9371954909019137376334) (lf 13893197963) (lf 13893197963)) (lf 138554573095116)) (node (node (lf 963857191810515078) (lf 3318163) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642841255) (lf 7084333437505344225310) (lf 105015642841255) (lf 105015642841255)) (lf 16443482329) (lf 13724936103172250681444))) (node (node (node (lf 1597579) (lf 17249050875) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843072142) (lf 1080971125838446656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697948) (lf 8855337970971087274030) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510321741)) (node (node (lf 95118293082253) (lf 141304358969569) (lf 95118293082253) (lf 95118293082253)) (node (lf 1908873) (lf 8265069165716397735952) (lf 1908873) (lf 1908873)) (node (lf 141300197728441) (lf 9372062984415078187066) (lf 141300197728441) (lf 141300197728441)) (lf 1990887)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 92487031319405306755432466) (lf 6862972507520915324956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5302214671) (lf 1458226) (lf 5302214671) (lf 5302214671)) (lf 110621361578709332567638062)) (node (node (lf 2080612379) (lf 3309935) (lf 2080612379) (lf 2080612379)) (node (lf 4362543129) (lf 8855274911780210950174) (lf 4362543129) (lf 4362543129)) (lf 7986683991) (lf 69827109511223))) (node (node (node (lf 7231862348606289805445) (lf 115457138711701987074490430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87046201075363972919820304) (lf 1117015865977405536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216672799) (lf 7600959377255090946100) (lf 69823216672799) (lf 69823216672799)) (lf 6510338079)) (node (node (lf 43433863667727) (lf 3227907) (lf 43433863667727) (lf 43433863667727)) (node (lf 1417357) (lf 783713199668314136) (lf 1417357) (lf 1417357)) (node (lf 1459221259950293061) (lf 9150548936441364922432) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7986864231)) (node (node (lf 83417800140907063963435012) (lf 3326269) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447603) (lf 7379562406379015110684) (lf 103916265447603) (lf 103916265447603)) (lf 15101190345) (lf 1144045712428351662)) (node (node (lf 85837127537679366701088780) (lf 3277175) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107355) (lf 9150503881753393463326) (lf 12685107355) (lf 12685107355)) (lf 1777753) (lf 140204310421687))) (node (node (node (lf 13490004101) (lf 9445881521099733975230) (lf 13490004101) (lf 13490004101)) (node (lf 1008911880453062800) (lf 9371648630159615164432) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200686117023) (lf 9372062981116543303732) (lf 140200686117023) (lf 140200686117023)) (lf 70925010280481)) (node (node (lf 113810124955783) (lf 3244303) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819226767) (lf 1116994970222805016) (lf 12819226767) (lf 12819226767)) (node (lf 1468229559387750406) (lf 9298086864632337252424) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 16712016101)) (node (node (lf 47830433718279) (lf 3162439) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857885867424759972) (lf 8265069172313467502620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1080987069697327304) (lf 2105585)) (node (node (lf 8117288054694580748428) (lf 139646432731160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 9150404810258172526636) (lf 35738221977645) (lf 35738221977645)) (lf 15101272279) (lf 113643491687329514818043960)))) (node (node (node (node (lf 155655) (lf 9445854497302006923448) (lf 155655) (lf 155655)) (node (lf 105014166282383) (lf 900827139937992756) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 9150395804158429397038) (lf 139100906021045) (lf 139100906021045)) (lf 1810587)) (node (node (lf 42333143965709) (lf 70926621089889) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515687) (lf 7600896307069098344464) (lf 1515687) (lf 1515687)) (node (lf 70922862583865) (lf 7600959380553625829434) (lf 70922862583865) (lf 70922862583865)) (lf 942181)) (node (node (lf 88520417976457) (lf 3326231) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497320592) (lf 1144046255204073496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13758980293) (lf 9372062999808240975958) (lf 13758980293) (lf 13758980293)) (lf 138553767592108)) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 9297942726354516951070) (lf 135801968418983) (lf 135801968418983)) (lf 16443449493) (lf 13724936101522781798452))) (node (node (node (lf 1409392645) (lf 141304224719037) (lf 1409392645) (lf 1409392645)) (node (lf 18144022437905) (lf 1144019866924613667) (lf 18144022437905) (lf 18144022437905)) (node (lf 1564735) (lf 9150512897748741242926) (lf 1564735) (lf 1564735)) (lf 1843421)) (node (node (lf 7526974222789667537028) (lf 141304358772929) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550774923) (lf 9371909838938003128336) (lf 12550774923) (lf 12550774923)) (node (lf 141300197630113) (lf 9298059838636526469184) (lf 141300197630113) (lf 141300197630113)) (lf 1876069)) (node (node (lf 12013707411) (lf 3506473) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 9297942725255005323292) (lf 133603213631667) (lf 133603213631667)) (node (lf 16040714443) (lf 1769560) (lf 16040714443) (lf 16040714443)) (lf 140203907735759)) (node (node (lf 10537361555) (lf 3482023) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 7600923336363444011038) (lf 16711622839) (lf 16711622839)) (lf 103367511432038939215151126) (lf 113039213253971786519593014))) (node (node (node (lf 188423) (lf 141304358953183) (lf 188423) (lf 188423)) (node (lf 106113677910173) (lf 864770297587499024) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608856891422) (lf 8855355988668131672116) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 15101321431)) (node (node (lf 81605370723245044590043146) (lf 3293443) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12684992677) (lf 1116979577059786776) (lf 12684992677) (lf 12684992677)) (node (lf 1459221259950268420) (lf 9150593972437638709312) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 16577798375)) (node (node (lf 10182836931262867980292) (lf 3277119) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996995733) (lf 8265006121918684200988) (lf 103915996995733) (lf 103915996995733)) (lf 15101190289) (lf 1657386792662138928)) (node (node (lf 86322065875085) (lf 3449251) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001528610995) (lf 9150548917749667250206) (lf 138001528610995) (lf 138001528610995)) (lf 48934106505241) (lf 135805189939383))) (node (node (node (lf 1006739467) (lf 2105473) (lf 1006739467) (lf 1006739467)) (node (lf 15369347237) (lf 7895918111459421437968) (lf 15369347237) (lf 15369347237)) (node (lf 105015911243935) (lf 9150449851752004452406) (lf 105015911243935) (lf 105015911243935)) (lf 12987084341976450662432)) (node (node (lf 7600770206283894702214) (lf 3375377) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 1008911876090232856) (lf 131403384938639) (lf 131403384938639)) (node (lf 7047028805) (lf 9150666034429723279432) (lf 7047028805) (lf 7047028805)) (lf 16712016073)) (node (node (lf 84023517438318590189256710) (lf 3293511) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424645268) (lf 8855446047466539712540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1080987069697294480) (lf 7986913395)) (node (node (lf 8117414157133615890572) (lf 927827290380066844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 7527136367765052981292) (lf 68723839311901) (lf 68723839311901)) (lf 136904298930391) (lf 136905775554793)))) (node (node (node (node (lf 1106053) (lf 16980598971) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 878307492936286266) (lf 105014031999119) (lf 105014031999119)) (node (lf 139101174472885) (lf 9371783754641110941742) (lf 139101174472885) (lf 139101174472885)) (lf 1728715)) (node (node (lf 80999653353768227677749252) (lf 116061638510497148659695680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515685) (lf 9150449830861283524624) (lf 1515685) (lf 1515685)) (node (lf 96716463925156082222497824) (lf 9150503897146556252218) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 843811)) (node (node (lf 10805715081) (lf 3473689) (lf 10805715081) (lf 10805715081)) (node (lf 63225610018867) (lf 6641539521041959993372) (lf 63225610018867) (lf 63225610018867)) (node (lf 14832738501) (lf 9372063014101892137072) (lf 14832738501) (lf 14832738501)) (lf 69826572574799)) (node (node (lf 48930482233365) (lf 3260771) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322647) (lf 8855247890182446678046) (lf 135802505322647) (lf 135802505322647)) (lf 16443285653) (lf 139104933028021))) (node (node (node (lf 10000343173) (lf 16980549821) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732825) (lf 963880284506996808) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956091) (lf 9372026949020989390894) (lf 69823350956091) (lf 69823350956091)) (lf 2072797)) (node (node (lf 7527046286980976582788) (lf 9482770506747171700928) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11678351498) (lf 9298239956233342550032) (lf 11678351498) (lf 11678351498)) (node (lf 9445602264933595480224) (lf 9371864829330008408128) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15638241477)) (node (node (lf 14161207443) (lf 3277107) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376486105234) (lf 8264952078723155656732) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16040714383) (lf 2097280) (lf 16040714383) (lf 16040714383)) (lf 140203773452463)) (node (node (lf 10671579275) (lf 3228021) (lf 10671579275) (lf 10671579275)) (node (lf 1116998273120780468) (lf 9150449838557864919070) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 122610110881943) (lf 113039213249465437307715638))) (node (node (node (lf 11208351879) (lf 140204578889967) (lf 11208351879) (lf 11208351879)) (node (lf 123708011454623) (lf 6420169578360718196752) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405487) (lf 8855401024664405458996) (lf 106115691405487) (lf 106115691405487)) (lf 14967038159)) (node (node (lf 113809185431687) (lf 3178765) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585039) (lf 864786790262095896) (lf 61027123585039) (lf 61027123585039)) (node (lf 8412634141899923931268) (lf 9298239982621621616704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1108016365787996326)) (node (node (lf 12147990677) (lf 3375425) (lf 12147990677) (lf 12147990677)) (node (lf 134702322573461) (lf 7600959364060951412764) (lf 134702322573461) (lf 134702322573461)) (lf 13758963857) (lf 17248952559)) (node (node (lf 103914654638229) (lf 3359103) (lf 103914654638229) (lf 103914654638229)) (node (lf 16845856947) (lf 9372026940224896368670) (lf 16845856947) (lf 16845856947)) (lf 66526963769369) (lf 9150697582724241866934))) (node (node (node (lf 13624254603) (lf 70927023841345) (lf 13624254603) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 6420241635954756255760) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551833775) (lf 8855337975369133785142) (lf 140200551833775) (lf 140200551833775)) (lf 15101321377)) (node (node (lf 7600842271574514024582) (lf 3522833) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3288719377) (lf 963880277192015896) (lf 3288719377) (lf 3288719377)) (node (lf 15638012101) (lf 8855446073854818779212) (lf 15638012101) (lf 15638012101)) (lf 16175112365)) (node (node (lf 84023517546408279781031942) (lf 3490125) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633258007) (lf 9372026939125384740892) (lf 65424633258007) (lf 65424633258007)) (lf 1728659) (lf 16443662515)) (node (node (lf 34636831121423) (lf 837756396002107422) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570745373) (lf 8855301941074556616748) (lf 68723570745373) (lf 68723570745373)) (lf 16711885001) (lf 141303956299961)))) (node (node (node (node (lf 1138823) (lf 2072701) (lf 1138823) (lf 1138823)) (node (lf 7010483411371519295630) (lf 900827140743299136) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971869) (lf 9150449847353957941294) (lf 139100905971869) (lf 139100905971869)) (lf 1663131)) (node (node (lf 81000834017453136196747268) (lf 141304359002361) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450121) (lf 7896107262643771342864) (lf 1450121) (lf 1450121)) (node (lf 141300197744829) (lf 8855446063959214129210) (lf 141300197744829) (lf 141300197744829)) (lf 13060808272824844976162)) (node (node (lf 1543675923) (lf 3359007) (lf 1543675923) (lf 1543675923)) (node (lf 63225610002451) (lf 9371657643955939688476) (lf 63225610002451) (lf 63225610002451)) (node (lf 1679501) (lf 1163278) (lf 1679501) (lf 1679501)) (lf 69826438094895)) (node (node (lf 84628054252200188107210772) (lf 3211631) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9076626847213796245654) (lf 9371765731446508404766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1098997070428668052) (lf 16980549813))) (node (node (node (lf 13221601413) (lf 70927023792239) (lf 13221601413) (lf 13221601413)) (node (lf 53328528744465) (lf 1144024269602144328) (lf 53328528744465) (lf 53328528744465)) (node (lf 34638576148511) (lf 8855274923874838855732) (lf 34638576148511) (lf 34638576148511)) (lf 16980353181)) (node (node (lf 25840603766799) (lf 9482761497348356702400) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450157) (lf 783712100156669976) (lf 1450157) (lf 1450157)) (node (lf 1663171) (lf 9298086860234290741312) (lf 1663171) (lf 1663171)) (lf 16443547845)) (node (node (lf 1220629) (lf 3195197) (lf 1220629) (lf 1220629)) (node (lf 64325524299827) (lf 9371756723147742019612) (lf 64325524299827) (lf 64325524299827)) (lf 13893214409) (lf 1144046262788341934)) (node (node (lf 18143888187405) (lf 3162487) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341499) (lf 8855337962174994251806) (lf 12819341499) (lf 12819341499)) (lf 1108007568621101266) (lf 140204444672183))) (node (node (node (lf 4899086345) (lf 140204310257855) (lf 4899086345) (lf 4899086345)) (node (lf 1008894837821505680) (lf 7895909104260166680592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691372703) (lf 9150593965840568942644) (lf 106115691372703) (lf 106115691372703)) (lf 14966972575)) (node (node (lf 96217938911371) (lf 3293453) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458762415) (lf 864791188308672536) (lf 131404458762415) (lf 131404458762415)) (node (lf 6912925769) (lf 9372081002112122585152) (lf 6912925769) (lf 6912925769)) (lf 8121032777)) (node (node (lf 30238247673875) (lf 3195205) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 9298059818845317169180) (lf 103915996881045) (lf 103915996881045)) (lf 16175079625) (lf 141303419363505)) (node (node (lf 103914386137229) (lf 3244417) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 9371729710346070769708) (lf 35738222026781) (lf 35738222026781)) (lf 12691900407449987498008) (lf 70926621139061))) (node (node (node (lf 1269899) (lf 70927023743073) (lf 1269899) (lf 1269899)) (node (lf 12282290311) (lf 7527055287578597376016) (lf 12282290311) (lf 12282290311)) (node (lf 9371810785588751548590) (lf 9150503894947532996662) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 141302345474209)) (node (node (lf 10035244966473436872712) (lf 3277077) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 11879702673) (lf 1144024264971190296) (lf 11879702673) (lf 11879702673)) (node (lf 1044953874296242312) (lf 9372062994310682837068) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16980418765)) (node (node (lf 118208171532423) (lf 3178841) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669491) (lf 7084324430306089467934) (lf 135802102669491) (lf 135802102669491)) (lf 16443400389) (lf 16846315699)) (node (node (lf 86441664369572614550798350) (lf 927828389891694622) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 95509714830349899919622172) (lf 7600959372857044434988) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 761939) (lf 141303956283609))))) (node (node (node (node (node (lf 155653) (lf 9445854497302812360888) (lf 155653) (lf 155653)) (node (lf 88521357582479) (lf 878307492130979886) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472891) (lf 9298276000423524368428) (lf 139101174472891) (lf 139101174472891)) (lf 1810643)) (node (node (lf 42334217674763) (lf 70926889525345) (lf 42334217674763) (lf 42334217674763)) (node (lf 860209) (lf 8855247882485865283600) (lf 860209) (lf 860209)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (lf 9445746397716005191840)) (node (node (lf 9731956873) (lf 3227927) (lf 9731956873) (lf 9731956873)) (node (lf 12953460881) (lf 1144031961552699416) (lf 12953460881) (lf 12953460881)) (node (lf 927853687049044106) (lf 9150666037728258162766) (lf 927853687049044106) (lf 927853687049044106)) (lf 138554573095084)) (node (node (lf 963870386419851410) (lf 3375457) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642841239) (lf 7600842271570151194654) (lf 105015642841239) (lf 105015642841239)) (lf 14832836757) (lf 112434676557187077582389300))) (node (node (node (lf 1597587) (lf 16980599029) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1116999922857476160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401632412) (lf 9371846805035894243374) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8389402717)) (node (node (lf 112710479126669) (lf 141304358969537) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560118009300832780424) (lf 8855364976076177129488) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 106115557105825) (lf 7600959383852160712768) (lf 106115557105825) (lf 106115557105825)) (lf 1892547)) (node (node (lf 5570453523) (lf 3293473) (lf 5570453523) (lf 5570453523)) (node (lf 92487031319406406267060242) (lf 7084333436405832597532) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6375989263) (lf 1540156) (lf 6375989263) (lf 6375989263)) (lf 110621361578709332299202606)) (node (node (lf 3959660571) (lf 3342703) (lf 3959660571) (lf 3959660571)) (node (lf 8120639513) (lf 9150422816960100646942) (lf 8120639513) (lf 8120639513)) (lf 5973401623) (lf 66528440148023))) (node (node (node (lf 1105927) (lf 141304358985975) (lf 1105927) (lf 1105927)) (node (lf 87046201075363972919787536) (lf 1117024662070427760) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216607263) (lf 8855337974269622157364) (lf 69823216607263) (lf 69823216607263)) (lf 6376054863)) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 810734797835190296) (lf 103915728511117) (lf 103915728511117)) (node (lf 1459208065542299652) (lf 9298122889031309770816) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 909415)) (node (node (lf 10182728842672787832836) (lf 3162431) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716973740181) (lf 7527136358968959959068) (lf 101716973740181) (lf 101716973740181)) (lf 16174932169) (lf 1974385)) (node (node (lf 85837127663781805736280084) (lf 3309943) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16845873339) (lf 8265069173412979130398) (lf 16845873339) (lf 16845873339)) (lf 66526963769431) (lf 140204310323415))) (node (node (node (lf 13490069641) (lf 9445881521099197104318) (lf 13490069641) (lf 13490069641)) (node (lf 319523) (lf 6420178585559972954128) (lf 319523) (lf 319523)) (node (lf 105015911309487) (lf 9150422830154240180278) (lf 105015911309487) (lf 105015911309487)) (lf 12987084341976450695256)) (node (node (lf 113811198697607) (lf 3260687) (lf 113811198697607) (lf 113811198697607)) (node (lf 16040583343) (lf 900825483422728216) (lf 16040583343) (lf 16040583343)) (node (lf 1468229559387799558) (lf 9371873840927309676616) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 15638241481)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 9150512887853136592924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1008919579920498832) (lf 17248952497)) (node (node (lf 8117414157133615939732) (lf 711654505380560924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 7084387488397454164012) (lf 35738221977629) (lf 35738221977629)) (lf 14564384969) (lf 113643749955258445145505848)))) (node (node (node (node (lf 155659) (lf 9445854496202495295672) (lf 155659) (lf 155659)) (node (lf 122608365609119) (lf 1080971125033140276) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 9371756733043346669614) (lf 139100906021021) (lf 139100906021021)) (lf 1827027)) (node (node (lf 42334217707533) (lf 70926621089857) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368201) (lf 7600923328666862616592) (lf 1368201) (lf 1368201)) (node (lf 70922862583841) (lf 8855337977568157040698) (lf 70922862583841) (lf 70922862583841)) (lf 827427)) (node (node (lf 9731940489) (lf 3375385) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1144050653250650136) (lf 1466419) (lf 1466419)) (node (lf 1679563) (lf 9150666047623862812768) (lf 1679563) (lf 1679563)) (lf 1957999)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968418967) (lf 9371729702649489375262) (lf 135801968418967) (lf 135801968418967)) (lf 16443482309) (lf 13724936103172250566708))) (node (node (node (lf 4630618117) (lf 17249050845) (lf 4630618117) (lf 4630618117)) (node (lf 35736342749209) (lf 1144021520621748288) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244535) (lf 9371873826633658515502) (lf 35738356244535) (lf 35738356244535)) (lf 16980386013)) (node (node (lf 7527046280383705464964) (lf 141304224751841) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791307) (lf 8855446040869469945872) (lf 12550791307) (lf 12550791307)) (node (lf 7121298999747529801888) (lf 9371846814931498893376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852564549)) (node (node (lf 14161191059) (lf 3162419) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 9371729701549977747484) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 13893197967) (lf 1949806) (lf 13893197967) (lf 13893197967)) (lf 140203907735727)) (node (node (lf 10537361547) (lf 3506545) (lf 10537361547) (lf 10537361547)) (node (lf 12953526453) (lf 7896071241543333707806) (lf 12953526453) (lf 12953526453)) (lf 135804250415315) (lf 113039213253971786519461942))) (node (node (node (lf 9597689991) (lf 141304358953151) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954589) (lf 927820693310210064) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608856825886) (lf 9150503893848021368884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15101321423)) (node (node (lf 81605370723245044590043142) (lf 3318163) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11611185293) (lf 1144001175226662936) (lf 11611185293) (lf 11611185293)) (node (lf 13758963909) (lf 9298167925027583557696) (lf 13758963909) (lf 13758963909)) (lf 16577847527)) (node (node (lf 10182836931263069331460) (lf 3309887) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702859460787) (lf 8855301932278463594524) (lf 134702859460787) (lf 134702859460787)) (lf 16174932113) (lf 1657395039200722992)) (node (node (lf 103914386186389) (lf 3187075) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325083) (lf 9371909846634584522782) (lf 12819325083) (lf 12819325083)) (lf 66526426882073) (lf 9372063017957968363734))) (node (node (node (lf 9597722763) (lf 70927023841401) (lf 9597722763) (lf 9597722763)) (node (lf 12148056197) (lf 8855148803294062952464) (lf 12148056197) (lf 12148056197)) (node (lf 140200551866543) (lf 9298023804341949300790) (lf 140200551866543) (lf 140200551866543)) (lf 12987084341976316444704)) (node (node (lf 7600842263877932630150) (lf 3408145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 1080969471201902616) (lf 131404458745999) (lf 131404458745999)) (node (lf 4899512329) (lf 9372026963314640552008) (lf 4899512329) (lf 4899512329)) (lf 9150666052579048063176)) (node (node (lf 84023517546408279848181778) (lf 3342663) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (lf 1080987069563076752) (lf 7852679219)) (node (node (lf 1302559) (lf 927848736091652124) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 7600923344060025405484) (lf 33538661785629) (lf 33538661785629)) (lf 136903762043081) (lf 136905775554777)))) (node (node (node (node (lf 1138821) (lf 17114816755) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 900827140340645946) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 7600923345159537033262) (lf 139101174472877) (lf 139101174472877)) (lf 2056403)) (node (node (lf 81000833945388945089052676) (lf 116061638510497148659564608) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351817) (lf 9298023783451228373008) (lf 1351817) (lf 1351817)) (node (lf 106115691421881) (lf 9371873833230728282170) (lf 106115691421881) (lf 106115691421881)) (lf 942187)) (node (node (lf 11879587985) (lf 3522841) (lf 11879587985) (lf 11879587985)) (node (lf 32439150206995) (lf 7084261378811794538524) (lf 32439150206995) (lf 32439150206995)) (node (lf 1679557) (lf 9372081028500401651824) (lf 1679557) (lf 1679557)) (lf 62129856700463)) (node (node (lf 48932092846101) (lf 3342691) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 9150395795362336374814) (lf 135801968320663) (lf 135801968320663)) (lf 1098999269854691524) (lf 16712114405))) (node (node (node (lf 13221568645) (lf 16980353213) (lf 13221568645) (lf 13221568645)) (node (lf 53328528777241) (lf 1080973874818842696) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356146207) (lf 9372062977818008420398) (lf 35738356146207) (lf 35738356146207)) (lf 1810589)) (node (node (lf 1171471) (lf 9482770506747171569856) (lf 1171471) (lf 1171471)) (node (lf 12483657866) (lf 9372026932528314974224) (lf 12483657866) (lf 12483657866)) (node (lf 9445602264933327044768) (lf 8265069192104676802624) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2007269)) (node (node (lf 12013756563) (lf 3309875) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322962) (lf 8855247889082935050268) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 131405532717199) (lf 131407143362735)) (node (node (lf 12550660251) (lf 3277173) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 9298023791147809767454) (lf 1531963) (lf 1531963)) (lf 135804250415255) (lf 136905775538391))) (node (node (node (lf 11208417415) (lf 140204578889919) (lf 11208417415) (lf 11208417415)) (node (lf 123705863938193) (lf 6641530507245635469328) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691405471) (lf 9150548929844295155764) (lf 106115691405471) (lf 106115691405471)) (lf 17114587351)) (node (node (lf 96217938927759) (lf 3195149) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819243183) (lf 1144009971319816216) (lf 12819243183) (lf 12819243183)) (node (lf 5839118409) (lf 9372026958916594040896) (lf 5839118409) (lf 5839118409)) (lf 7584161893)) (node (node (lf 12147925125) (lf 3506497) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447573) (lf 8265042150715703230492) (lf 103916265447573) (lf 103916265447573)) (lf 16175079629) (lf 1974511)) (node (node (lf 121506840682645) (lf 3383707) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029082) (lf 9372062969021915398174) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66526426767385) (lf 9372063017957162926262))) (node (node (node (lf 10403045515) (lf 70927023808625) (lf 10403045515) (lf 10403045515)) (node (lf 12282355879) (lf 7084324422609508073488) (lf 12282355879) (lf 12282355879)) (node (lf 140200551833759) (lf 9150485880549023481910) (lf 140200551833759) (lf 140200551833759)) (lf 15101305049)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1080973869248479256) (lf 7583703057) (lf 7583703057)) (node (lf 13490495625) (lf 9150593979034708475980) (lf 13490495625) (lf 13490495625)) (lf 16980517069)) (node (node (lf 118208171532435) (lf 3359055) (lf 118208171532435) (lf 118208171532435)) (node (lf 65425170161687) (lf 9372062967922403770396) (lf 65425170161687) (lf 65425170161687)) (lf 14564352197) (lf 16846348531)) (node (node (lf 34636696838159) (lf 864777994168983582) (lf 34636696838159) (lf 34636696838159)) (node (lf 95507501207548606221221916) (lf 9150449846254446313516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 136904298930377) (lf 136905775456473)))) (node (node (node (node (lf 1204359) (lf 68727732084797) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 927848738507571264) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905906333) (lf 9298023799943902789678) (lf 139100905906333) (lf 139100905906333)) (lf 2056347)) (node (node (lf 81000834017453136398098436) (lf 141304359002353) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1908913) (lf 8855337954478412857360) (lf 1908913) (lf 1908913)) (node (lf 106115691389089) (lf 9150593969139103825978) (lf 106115691389089) (lf 106115691389089)) (lf 1892581)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 92484965266054652776169490) (lf 7084324429206577840156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13758931085) (lf 1212436) (lf 13758931085) (lf 13758931085)) (lf 110621361578709332567834702)) (node (node (lf 84628054252196339615170568) (lf 3244399) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651826838) (lf 7084387480700872769566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1098999269451923604) (lf 9298276040563618513076))) (node (node (node (lf 11074183301) (lf 70927023792191) (lf 11074183301) (lf 11074183301)) (node (lf 87045020344130017658339344) (lf 1117004870861127756) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216705591) (lf 9150422829054728552500) (lf 69823216705591) (lf 69823216705591)) (lf 6510338135)) (node (node (lf 43432789811215) (lf 3162371) (lf 43432789811215) (lf 43432789811215)) (node (lf 1417381) (lf 810733698323546136) (lf 1417381) (lf 1417381)) (node (lf 1728707) (lf 9371873836529263165504) (lf 1728707) (lf 1728707)) (lf 16443547813)) (node (node (lf 29138736029715) (lf 3244349) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987412517) (lf 7084387479601361141788) (lf 64324987412517) (lf 64324987412517)) (lf 15101190349) (lf 1080995317645164718)) (node (node (lf 33537319477269) (lf 3211639) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107379) (lf 9150485867354883948574) (lf 12685107379) (lf 12685107379)) (lf 999917878962176150) (lf 136905775440087))) (node (node (node (lf 4899151881) (lf 140203773386943) (lf 4899151881) (lf 4899151881)) (node (lf 1008911880453079196) (lf 8264843985735028801552) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 140200686117047) (lf 9371954894725486215220) (lf 140200686117047) (lf 140200686117047)) (lf 17114587295)) (node (node (lf 113810124955787) (lf 3326221) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819226791) (lf 927841584031383576) (lf 12819226791) (lf 12819226791)) (node (lf 1468229559387799624) (lf 7896125307828606435400) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 16175145191)) (node (node (lf 47830433718291) (lf 3227973) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702859460757) (lf 9371846795140289593372) (lf 134702859460757) (lf 134702859460757)) (lf 15101141137) (lf 16175194289)) (node (node (lf 121506572181645) (lf 3277185) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (lf 12691900403601495359512) (lf 66528440393817))) (node (node (node (lf 1663115) (lf 70927023743041) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 7600842263873569800208) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588751548574) (lf 9371873831031705026614) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 17248821465)) (node (node (lf 10035244966473436856328) (lf 3293461) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 16174686383) (lf 1080976068271767576) (lf 16174686383) (lf 16174686383)) (node (lf 5302231115) (lf 9150548944137946316878) (lf 5302231115) (lf 5302231115)) (lf 16980418733)) (node (node (lf 118209782210711) (lf 3211609) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091735) (lf 9150359766565317345310) (lf 105015777091735) (lf 105015777091735)) (lf 14161584277) (lf 16309182643)) (node (node (lf 86441664369572614550765582) (lf 1144001175226703902) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714816837451367415836) (lf 9298059827641410191404) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 761931) (lf 136905641238745))))) (node (node (node (node (node (lf 286725) (lf 9445854497302812229816) (lf 286725) (lf 286725)) (node (lf 105014166282391) (lf 927848737299611694) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399665325) (lf 9372062976718496792620) (lf 103916399665325) (lf 103916399665325)) (lf 1810635)) (node (node (lf 42332338626565) (lf 70926889525313) (lf 42332338626565) (lf 42332338626565)) (node (lf 89464347826477860477239304) (lf 9150395787665754980368) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 35738356260897) (lf 9298023806540972556346) (lf 35738356260897) (lf 35738356260897)) (lf 843877)) (node (node (lf 10805715087) (lf 3277079) (lf 10805715087) (lf 10805715087)) (node (lf 16174817457) (lf 1144037459110920216) (lf 16174817457) (lf 16174817457)) (node (lf 1679437) (lf 9371954913417183887446) (lf 1679437) (lf 1679437)) (lf 131956697825452)) (node (node (lf 963870385950048390) (lf 3440993) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322675) (lf 8855220868584682405918) (lf 135802505322675) (lf 135802505322675)) (lf 16443449541) (lf 13724936103172250681396))) (node (node (node (lf 873778601320824964) (lf 16980598973) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1318945) (lf 1135012667535654947) (lf 1318945) (lf 1318945)) (node (lf 9298010295745849426076) (lf 8265069182209072152622) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510321693)) (node (node (lf 95118293049477) (lf 141304358904033) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550791341) (lf 9150512881256066826256) (lf 12550791341) (lf 12550791341)) (node (lf 141300197728417) (lf 7896107289032050409536) (lf 141300197728417) (lf 141300197728417)) (lf 1990851)) (node (node (lf 10134659219) (lf 3326241) (lf 10134659219) (lf 10134659219)) (node (lf 102816619602099) (lf 8264925057125391384604) (lf 102816619602099) (lf 102816619602099)) (node (lf 7449731087) (lf 1556542) (lf 7449731087) (lf 7449731087)) (lf 110621361574202983892762670)) (node (node (lf 3959676955) (lf 3375473) (lf 3959676955) (lf 3959676955)) (node (lf 12416639157) (lf 7379562407478526738462) (lf 12416639157) (lf 12416639157)) (lf 65426915254295) (lf 69826975031351))) (node (node (node (lf 1543626759) (lf 141304358985967) (lf 1543626759) (lf 1543626759)) (node (lf 87046201075363972785569808) (lf 1144046259834699888) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96111964126363120197550110) (lf 9150485879449511854132) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8523604047)) (node (node (lf 81605370651179753903570950) (lf 3260675) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685025453) (lf 819741997224149016) (lf 12685025453) (lf 12685025453)) (node (lf 11953940561512800755716) (lf 9371909865326282195008) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 974951)) (node (node (lf 10182836931263069331474) (lf 3211583) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702591025331) (lf 7600923335263932383260) (lf 134702591025331) (lf 134702591025331)) (lf 13893181585) (lf 70926084202545)) (node (node (lf 88521223397525) (lf 3342711) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325107) (lf 8855364983772758523934) (lf 12819325107) (lf 12819325107)) (lf 53332287348761) (lf 140204310323383))) (node (node (node (lf 900799099506311300) (lf 9445881518900173848766) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 9371783759039157452854) (lf 105015911309471) (lf 105015911309471)) (lf 12986944728738600517664)) (node (node (lf 113811198828687) (lf 3293455) (lf 113811198828687) (lf 113811198828687)) (node (lf 16040452239) (lf 927847081589604376) (lf 16040452239) (lf 16040452239)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (lf 16712081641)) (node (node (lf 47832447049751) (lf 3227975) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 9298086840443081441308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1080977173958426768) (lf 1974449)) (node (node (lf 8117414157133615939724) (lf 878307490923020316) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 9150422824656682041388) (lf 35738221912093) (lf 35738221912093)) (lf 16711885015) (lf 113643749955257345633878072)))) (node (node (node (node (lf 286739) (lf 17114833147) (lf 286739) (lf 286739)) (node (lf 87421577519247) (lf 900827140072210486) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 7084387489496965791790) (lf 106115557138605) (lf 106115557138605)) (lf 2056415)) (node (node (lf 24740957888517) (lf 70926620958785) (lf 24740957888517) (lf 24740957888517)) (node (lf 1908903) (lf 8265006115321614434320) (lf 1908903) (lf 1908903)) (node (lf 70922862567473) (lf 9150485882748046737466) (lf 70922862567473) (lf 70922862567473)) (lf 876647)) (node (node (lf 10805715085) (lf 3408153) (lf 10805715085) (lf 10805715085)) (node (lf 32439284441139) (lf 1144052852273938456) (lf 32439284441139) (lf 32439284441139)) (node (lf 13758980237) (lf 9372026976508780085344) (lf 13758980237) (lf 13758980237)) (lf 69826572574827)) (node (node (lf 48929945346069) (lf 3539297) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 7084360459103108497438) (lf 105015642742935) (lf 105015642742935)) (lf 14832672917) (lf 16980549875))) (node (node (node (lf 4630683653) (lf 17249050813) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793625) (lf 927851479636181027) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356244527) (lf 8855446057362144362542) (lf 35738356244527) (lf 35738356244527)) (lf 15101304989)) (node (node (lf 7527046286980976582794) (lf 141303956250849) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102266259734666) (lf 9298167898639304491024) (lf 102266259734666) (lf 102266259734666)) (node (lf 9445602264933595545776) (lf 8265060184905422045248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1908965)) (node (node (lf 10403111059) (lf 3195187) (lf 10403111059) (lf 10403111059)) (node (lf 1089973376620331187) (lf 7084360458003596869660) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16040845519) (lf 1998964) (lf 16040845519) (lf 16040845519)) (lf 132507191861423)) (node (node (lf 12550643867) (lf 3178869) (lf 12550643867) (lf 12550643867)) (node (lf 16711622837) (lf 8265006123018195828766) (lf 16711622837) (lf 16711622837)) (lf 119311441748119) (lf 113038991888536552793096246))) (node (node (node (lf 10134560903) (lf 141304358887647) (lf 10134560903) (lf 10134560903)) (node (lf 106113677910161) (lf 1116971880478343184) (lf 106113677910161) (lf 106113677910161)) (node (lf 96114251527134608588390430) (lf 9150512901047276126260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17114603743)) (node (node (lf 81605370723245044522893318) (lf 3326211) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684992653) (lf 864785690750451736) (lf 12684992653) (lf 12684992653)) (node (lf 15369576645) (lf 9371954901322555981888) (lf 15369576645) (lf 15369576645)) (lf 16040911015)) (node (node (lf 10537312403) (lf 3326271) (lf 10537312403) (lf 10537312403)) (node (lf 99517816152213) (lf 9298023790048298139676) (lf 99517816152213) (lf 99517816152213)) (lf 15101173961) (lf 13577380161132323209264)) (node (node (lf 103914386186381) (lf 3219847) (lf 103914386186381) (lf 103914386186381)) (node (lf 16845889723) (lf 9371954882630858309662) (lf 16845889723) (lf 16845889723)) (lf 66526963769417) (lf 9372063017957968363702))) (node (node (node (lf 10403029131) (lf 70927023841393) (lf 10403029131) (lf 10403029131)) (node (lf 15369412773) (lf 9150296708473952649232) (lf 15369412773) (lf 15369412773)) (node (lf 140200551866527) (lf 9371810780636921724982) (lf 140200551866527) (lf 140200551866527)) (lf 15101321433)) (node (node (lf 7600842271574581174410) (lf 3440913) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781505959783715618958) (lf 1135012667535654936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12101532535098123517960) (lf 9298276015816687157320) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1630370142700265546)) (node (node (lf 84023517546404981246148614) (lf 3424585) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680279) (lf 9371954881531346681884) (lf 34638307680279) (lf 34638307680279)) (lf 1761491) (lf 7986896947)) (node (node (lf 18144022421519) (lf 1080971123422527516) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810925) (lf 7896071249239915102252) (lf 68723570810925) (lf 68723570810925)) (lf 15101272265) (lf 136905775554745)))) (node (node (node (node (lf 1204357) (lf 17114816699) (lf 1204357) (lf 1204357)) (node (lf 122608365592727) (lf 1080971125435793466) (lf 122608365592727) (lf 122608365592727)) (node (lf 139101174472861) (lf 8265006131814288850990) (lf 139101174472861) (lf 139101174472861)) (lf 1728667)) (node (node (lf 81000834017446539126980612) (lf 116061638510497148122693696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1908901) (lf 9371810759746200797200) (lf 1908901) (lf 1908901)) (node (lf 106115691421873) (lf 8855401027962940342330) (lf 106115691421873) (lf 106115691421873)) (lf 876579)) (node (node (lf 6493974569610265067656) (lf 3391773) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225475784723) (lf 7895918118056491204636) (lf 63225475784723) (lf 63225475784723)) (node (lf 13758931085) (lf 9372081032898448162936) (lf 13758931085) (lf 13758931085)) (lf 69826438324303)) (node (node (lf 84626873552489231146975240) (lf 3457387) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7010591510958326464662) (lf 7600878300367170224158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 990910679371776148) (lf 16712114357))) (node (node (node (lf 10000375941) (lf 9445872513900345000124) (lf 10000375941) (lf 10000375941)) (node (lf 53328528777233) (lf 1117002671837872200) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823350956079) (lf 9372080992216517935150) (lf 69823350956079) (lf 69823350956079)) (lf 16980353229)) (node (node (lf 17043571204107) (lf 9482770506746634698944) (lf 17043571204107) (lf 17043571204107)) (node (lf 12483674250) (lf 9298275985030361579536) (lf 12483674250) (lf 12483674250)) (node (lf 9445602263833815416992) (lf 8855365002464456196160) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1876165)) (node (node (lf 14161436819) (lf 3326259) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 9150395794262824747036) (lf 1482805) (lf 1482805)) (lf 131406606491791) (lf 140203773255855)) (node (node (lf 6862900449933387776138) (lf 3309941) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638710399027) (lf 9371810767442782191646) (lf 34638710399027) (lf 34638710399027)) (lf 135804116164759) (lf 140204444672231))) (node (node (node (lf 747680011046158471) (lf 140204310388959) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 123708011454621) (lf 7084252365015470014480) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200686117051) (lf 9371909858729212428340) (lf 140200686117051) (lf 140200686117051)) (lf 14967038111)) (node (node (lf 113810124972175) (lf 3244301) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702671) (lf 1080962874132037656) (lf 11879702671) (lf 11879702671)) (node (lf 6912860233) (lf 9298276011418640646208) (lf 6912860233) (lf 6912860233)) (lf 8121098345)) (node (node (lf 810733704834072708) (lf 3547567) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702859493557) (lf 8855337961075482624028) (lf 134702859493557) (lf 134702859493557)) (lf 15101173905) (lf 16175194345)) (node (node (lf 103914654638221) (lf 3178881) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (lf 12691900407449987498056) (lf 9372058511608756486326))) (node (node (node (lf 1171595) (lf 70927023808609) (lf 1171595) (lf 1171595)) (node (lf 11745419399) (lf 9150359758868735950864) (lf 11745419399) (lf 11745419399)) (node (lf 140200551768223) (lf 9371846809433940754486) (lf 140200551768223) (lf 140200551768223)) (lf 17248821469)) (node (node (lf 9346855575561) (lf 3195157) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702701) (lf 1117002666804314136) (lf 11879702701) (lf 11879702701)) (node (lf 15638143177) (lf 9150666036628746534988) (lf 15638143177) (lf 15638143177)) (lf 16980517037)) (node (node (lf 118209782145171) (lf 3359063) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 6715389548831227346974) (lf 105015777091763) (lf 105015777091763)) (lf 16443449555) (lf 16577880275)) (node (node (lf 52231030431759) (lf 878307491057238046) (lf 52231030431759) (lf 52231030431759)) (node (lf 95509714830349899919687724) (lf 9298023798844391161900) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1117015867454570696) (lf 136905775325369)))) (node (node (node (node (lf 1597575) (lf 70926889558077) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 963877535526600768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 9371810776238875213870) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9224371956932425629850)) (node (node (lf 95118293049483) (lf 141304359002337) (lf 95118293049483) (lf 95118293049483)) (node (lf 1515657) (lf 9371846788543219826704) (lf 1515657) (lf 1515657)) (node (lf 141300197744817) (lf 9150666026733141884986) (lf 141300197744817) (lf 141300197744817)) (lf 1990885)) (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406334308386) (lf 7379472334386467536924) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14832738445) (lf 1228822) (lf 14832738445) (lf 14832738445)) (lf 110621361578709332567834670)) (node (node (lf 84628054252200188107210760) (lf 3260783) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7600896314765679738910) (lf 3825655833) (lf 3825655833)) (lf 1098999269854576788) (lf 2023543))) (node (node (node (lf 13221666949) (lf 70927023726655) (lf 13221666949) (lf 13221666949)) (node (lf 87046200935750735069642768) (lf 1144027568137027662) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638307647519) (lf 9298023803242437673012) (lf 34638307647519) (lf 34638307647519)) (lf 6510338127)) (node (node (lf 43433863553039) (lf 3187075) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992653) (lf 864776894657298456) (lf 12684992653) (lf 12684992653)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (lf 15369543845)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 8855274910680699322396) (lf 64324987412501) (lf 64324987412501)) (lf 16174932173) (lf 1144046262788145326)) (node (node (lf 33537319477261) (lf 3228023) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 9298059819944828796958) (lf 103916399648923) (lf 103916399648923)) (lf 1108004270019068054) (lf 136905775308983))) (node (node (node (lf 9731907719) (lf 9445881521099734106334) (lf 9731907719) (lf 9731907719)) (node (lf 8265006124671624773776) (lf 9150287701274697891856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691307167) (lf 9150666023434607001652) (lf 106115691307167) (lf 106115691307167)) (lf 9371954918370892693662)) (node (node (lf 113811198697611) (lf 3162383) (lf 113811198697611) (lf 113811198697611)) (node (lf 11745419407) (lf 1144014369366392856) (lf 11745419407) (lf 11745419407)) (node (lf 1468220762757857286) (lf 7896134315027861192776) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 16712016103)) (node (node (lf 30238650343447) (lf 3260741) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 8855355975473992138780) (lf 134702322458773) (lf 134702322458773)) (lf 16174882961) (lf 17248952553)) (node (node (lf 121508719730837) (lf 878307490117713936) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064504365) (lf 9150395803058917769260) (lf 33539064504365) (lf 33539064504365)) (lf 103972048137830297584074776) (lf 70926621139033))) (node (node (node (lf 1155085) (lf 70927023611969) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652230) (lf 8855220860888101011472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9371810785588751483038) (lf 9372026953419035902006) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101272225)) (node (node (lf 79724190736521) (lf 3326229) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460909) (lf 1117004865827602456) (lf 12953460909) (lf 12953460909)) (node (lf 13893214411) (lf 8855446074954330406990) (lf 13893214411) (lf 13893214411)) (lf 15369609389)) (node (node (lf 118209782145159) (lf 3293529) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505339063) (lf 9371720695450234617886) (lf 135802505339063) (lf 135802505339063)) (lf 16443400341) (lf 9224480056519836713138)) (node (node (lf 88521357615255) (lf 1144021518340046878) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 9371846803936382615596) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 614427) (lf 141303956185305))))))
set_option maxRecDepth 524288 in
private def p445022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124469084891a4e0f641f28a1915b211bc2368bc914de2e24571c0ef017e346a56ccb41049a2e9250cc1ed150211cc2368c651432057c3548d1f0e662a9e0c287c510bd2a060f680ef1a362b6455380c315012b6605d80bd18552b2e699888d10fa12246938af715b22c341ec8ae30a861574237846d01de2c045278acb017a346a0fdc0fb03f623ac4ea891a830b061400e81889cd30ed415a40b181623462496c92d139a24e2712c0471c490b8e1718d1a90e321c44378ce69ccf07b410982071a36348403580f9018d399613c86d29cc70dc43d54e6185fe12da72fc46308ba060222ac4551a4d3976019804f00cd396e18284b69cb304d409b861e9caf1dcc3544e5591a224da729c95b139e25f224dc49b1a4d21464288d2c936737cc4ac48c5918a26cc3c54e51938226ca474c8d111d137b67208788917f24b445f8dec91cb232447243c3878a0f0c30f4e4f9a32346c03680a8920b241411f88c51241393639c8d2c9bcb37944964e4b91be26ba724c6b510660d743ce4007800e001419b83531a460edc18e4e3388d20cca095c12b06a638ca723c7e90ee20d74415879c83a7129c0e9825c9c8b273c4a341cb839634626e8c36d06ea0dcc403cd271ba2348a401c8030542201a075c0eb1a35390e3c18e4192be26844da4e3f8256348a6f9c8bf12591de63bc8df29c7b24dc3c288d11371080e1018d209c7726ec71cc9cd12b124c64e0893083b7076c68c4e3791ca38d64d0894a9c0b38144dd4e33878e0cca718cdd313790f063bc83c09c5f074c6904e2d85720262161c3b500e20b0c15a4e2b85a20aca1a5c12b0ef20d2c1984e298ee21fa43e74e2786761e2a712c1ef02d10f06095834b06660efc1e0861e9c470e1c6e683c90796187a710c1f51c3f0b4c0674e1d939a2402080c1011a35177e0c886630bbd36b635684c2905f1dac3ee87a885cb34b41728d268e831dac6d64077857201dc15942c1905e0b0438240f18d9a1d02077c0ef003603c246dc98311b5386e0f8816a9c330edc6d748b7905e129c45b497f85a21cf2466c8cd12fd24264848983138916262c48d289c2f22dc6994e158fb222e645c8d329af335e44b34e1380da04040e880aa9c2327344b14e0f848a24044e6891c825b0b9c68d4129825a04a430f4e0d8896382e48289c1129138266cb89068fdb1fb469548df939a237a703c071004d21464288d269c0b22fc701c9af0f053806692834b1a4537fe36284e08a2312e428880730a0937f64718dfb9382259a6fcc7791a4537de40d87829beb198c2f04dcd825637323ebc7791bb61f5a6f9c3870fad37c64e08904921723444854def8fae34c26d7c007000a36ba6f6c9af0f1537ae1bf849d090137766ee8d189bd31acc35f82a49bcf270c3d94de5939a26ba6bcc9c113390afe03882bf1af136be3b68dae9b931b346e44de3878e37726f0c7d90b4212e426985ed0bba34aa6efc33707e9377603882b69bb71b042704517821e145c0554dd98fc21e0a6ebc49906960ee420f4dd59206374e4e7892e9ba304ac1a583b90659373e466890882a7054c68e4dcd8ef20cd26e5c01b078e0ad2473c8cd11cd372642c87429b8f01ac6e2c2c31a31164e2c98d2e9b87048c19c8dc1831e05226dfc6890d0e210416987269a97063c08d8d4a9b7b1a24343843f08861c9a6ddc3b7063d36e60c7811b0b4a05ba6dbc68b0d0e36d62d187b29b231a3434583b71b2136ce19887791a6136c61ba81729b5f0cec1914dad8fba1eba6c8c1231b21369e00d82b2829b369c68f4147829a00140a34dab876a0ada250c4a11a411fc63f88d308ea71d4c3824da983da031a6d3c0511a3536960a58da3801a026a6d0c1650291233e46888ce9a0b12241fa4d018d1a00ac08d801099ff33fc6828d01111a32d2682c88b112232e267fcd0519fe223c65b4d9f865a348a60ac309060a30a44488c149b27364c6964d9d8236052a6cdc7b31b33270c6cbc9a112d136562408d269b271d4c39f405580aa347a340c6811a4136461b783249b1f273c4b243bd9a460ef46924d8d803e1b346b8451d8036004c28e80ac9b17147468c4d89868e0d441524d87805600426c2c489103e0fda6c1c01f002613c428a84d29b03258404d88dd91a223726bfc6cd0a661d5439e4d7d8d6a1d8c41487049af701dc17183c7056d35e61dd82ae9aef06ec0a24d758256009c198803d068a0a926b9cd230256009a6b8c7790d5135be41f8489089d35b628d87630ad135ae3b886b50d5135a601484c89acf178c6954d65858234926b1c009001a05ca6b0c1bf024600ac0c681718672050a0b6c16d001605c23d6c7ad0d221ec26afc81b0f0e0d046aec82f1a49164e2c98d1c9ab70124270403f807e34726acc4e709e234ac6abc6c7009235562d184e29aa7161c0a2818f1a5535461b683731a461dcc6a7c35302560cc26a6c3850262062a6a4c779066a0e2c6a44d4b8b4a05aa6a4c779066a0ccc1bd83490549351e16882d31a8b0acc6a1c0771a35350619d83411a4634740958037004d34fe19b833b0682348c68e877902561aa43e383309a7b134c01f85989a770f0c03d82b49a73121c0f9844c82070144083820501d502761da83b71a460e34098833481330264001809c819b03d4081810f1a36348416981f30197032c00480cc9a6f15a469ac1031a31) (ReplayFast.packedGroup 6 0x34c469388591a5931ce6968d311b1a348a2dacd1f1a6216d469543939a3e349c1c98d308fdb34bc3f68d30877f34941df8d22868734941a18d2286f3347c1bc8d22870f34c469383871a450ee66928d230772349a632ce011a39317e71f8d1c98b7349c68f8d4d1a451cf639e8d2c98b334dc68d44cd899a34a2289c5131a51142e2858d288a2b1454694451f8a3e3462287c50f1a31146e28d8d18989f362c694486790d61c343cf842b10cd1b4e386879f0da5015e0ac80b500ad313669d8d24878f348c1e38d269897349c6918d7b1a350eee69283bb1a4d0b8e1718d268d6f1adc6944035806a34a201fc03f1a511aee69786bb1a5112e625c8d288b1334742c48d2a988f34a46c18d2a988b346c6988d7f1a590276698809d1a3d13c669484f11a552bee54f8afb04622d72480c04b09d2352c2648e39120130ee27485a317452ef600a8bbc985715b42b484e70a422e3a0b4c11b02d22d5c0a24c29823607c40c681689847046c0c68e249817148436385a909c90e0e36188410e3d0dde1c1837705492f4616880e981d2346a1bdc37b07160a925e4c11f067e23fc5e1cb6102952f064e688f4874f0e9c1b54bbd85b20aca58cc603163123fe133811f0eda0cfc19048d191a223fa464c337067e0cc23e9c4c912be23244da8bbb171e1a4436387891a621f643e94bbb8096061a5d1c4c916e2290a1c6cd1f071a348a5cac47510c61874110418b8316347a5c9c4c916e21372458c8b11a652e3e26484e116e338444ac4b6d8c06181c29c4b6b91a225b25b0cdf311e917de2fb8d2a8797348c1e58d2696bf00547154b59823605140b78b579c3a23d2198c3311a452d06023811b031a2cfe0f7816a8bc718ac2b785e30b2d2cd61bd8d22963318342ce4b118236012c2d48b09831a386a57fce291a6119f633e8d2a885310a46924afd836a0ad2520c36d14812bde24681f104810df61c7837d05492b8e6908d1b1a4e088424681f315922e3c09f8b1495c31db408f833f0f1637941914ad9802226bc4e688bc8f9f1f3c6984ad78a4e1d563aa8d2c88af115c69347638ec634ca565cd271cbe347a553c37119011f363e68d30954b1f4c6984a9d8c16185c2ce4a878d8e1382540c25b091a348253fc56f0bca165a199c3331a4529b63628a6c94df1a74420883d0e7334b439c8d3288d711ac6934187830e347a536c5271ab5114e2298d26948b0de41c482a4884f109c69248559a622154693459f808e00422cdc59f0c0a166a173c03b0d6e134a167cd25059e346203bc2e700ed07ae03d81af056907860f5860b03c1036e07080db004d1f561b6836f1c7e2902028c05100da009a196c38506591f463e886a30fa91ce63ac87389487148426e84df0d8a0124299cd2d0a66346a520c36f06ea36cc6914a3d8ae61df419841858cba19540c24a1989fe196430f4a178c12180c43286cd10c510e61d888a5095d10de3b9879c886b285c21b8b2d086a2c6a21bc43708722c4250bcb51164a111458a4a0d8972142c29685048dc306b40d782b688d30e1c19743e5813e06b40f441fb87ca348a0d3c6ad1a5e20cc41487010dee209435581a703f50f96719833087b3061468f41fb9a6634942488d210912349c3cd87910f1e1b840fd887d111a33ec6268aff147a193c1ec83e50d52324c5b0846f08d211b412a8bc3143231ea0fdcd330dc234942448d2718962bf467b83d907ca21e46488b5f19f211bc23481fb178231e42ea815f1a56347c2f181848dc31b8467b888f19e51b86446889119e9069e3568d2f105234cc4198d25092234842448d270dee209441884bf090a1aac260879b0f221e3c0d38a1710fa22344488d111486316c67486a907b20f943708c9d141a2db250bcd25092234842448d27090a123c50b888f1482316467386a907b20f943708c9b141a2daa50bcd25090a317c5228ceb07b20f943548c9f16e21b84506c46f035e0984051806503d2162c27d448f8902344c43f8d0c8903223c43c8d0e834f3494699848f034e28341ec83e5090207ec6508879193d283662f887918c107ee6998d250922348412681fa89032dcc43c8b7083f734940d38d330922348412a848117a207ec67544819a4a1224693848510f2291c5858ced0d5217bc69587df0b9a34c468487cb054e12020d3cd33092234842448d27034e283450b846f08da2e4c5dd8b8707ca150c58c8bc704aa2b8c5364a17942e09345378b3507b630ea537c3d907ca2cfa50bcb9307b22e8a506cd33092234842448d2714de2a042f78d2b0fbe15746988a7f08da285c1ec8ad7141a173435487c518a5285e50b8ae10d5217343e28c9694ff07b40778d1b150e29fc0618aa4950f02f405d8c28950307b462283d907ca32345ab846d04aa308c0778a9d0176346a537c1ed0c9e34cc2448d270a86311451a83d90d523234398846910be31cc3e281851a3e057c57a41a79612069c675448f9a6634942488d210912349c43e888d1596123c6238a3719e20f641f286a90c9e323c5ac846f08d211b412a8bbd18ea2866540815f0e622a9c68f448f9a66223443e8d25092234840d38c6307b20f946518b75049a09545ea81fb8a860a9c54041a79a66124469084891a4e123c32785430aba29bc6278a8700b22b645ca8a190c9202f40d381fa95b3082c23b8d1b017e302a537c64f1a66)) (q (ReplayFast.packedGroup 6 0x1afc69446b38d6634a2674cd3f1a6102ae0558d1883b734740ed8d24814b029468c4ce79a823462053c0a71a3100de68e80371a3102860508d1880e301c468c403b9a5200ec68c406d9a3601b468c46c98d9234b23adcd2d0eb634ca16cc2d91a5904b60968d2c90a32144699452b8a5634b216ec2dd1a4d0c3668e8d511a5d04e60ac830d027604e2279c4f31a5112de43583d7044e12da22dc45b1a4d105620a8d248803100469244b590d6089c21584b48827104c692446388c6349a257c86b08560f5c257424b84963482129c2531a41117622e8d26892b349424a8d26915722ac69948a5914a34ca202c4051a4912b6113842b07ae12b2258c86b044e10ac1eb84b0896721ac21583d7044e12ca20bc4171a49095e12b8d208933349469084991a4d128e69984a31a49100e2018d24915322a4699445f88be349a254cd3309523482230c4611a4d097612e8d2084c30984690425f84be3482131c2631a41096e12d8d20917722ec69948499a6634b44248d30905b20b469948a1914234ca340cd330d0234aa253cd331a42129c692475f8ebe34ca3f4cd331a621fa469748299a6620a469747fb9a6634ac3fd8d2e8fff34cc3ff8d2a909b349c699884d1a611fc669987f11a55128669984a11a4d126e699849b1a4932866ae8d32993f34646b68d328eb334cc3ac8d2c8cfb19f4699447988f2349a079c0f31a3516c669885b11a55212e699884b1a61213e699884f1a59215e69688571a6116ce69585b31a3d085e69382171a3d082669082091a3d085668f82151a3516e668f85b91a612176696885d1a4d216e693885b1a61086669382191a3519ce3398d208a5f14bc69646718ce234ca337c66f1a5516fe0ac879f0b8616fa2ccc5c302761e042cc425584aa348206ac0d51a3503460688d1a849f093c6904117816a01fc1138116821734840858d188227044c690410f9a42043c68c4c9d9a6a346a086c10d1a3104160828d1a88fb11f469344838906349a0f3c07f07ae089c0f341e9827601fc1eb81e883cb0f5c09d822703c91dfe3cf830d0f021dfa1eac42b07ae0c341ea47318e6234b2395c72b1a5914d669685351a3514de69685371a351cde39b8d2c81cf039c68d472f8e5e34b239ac7351a5914e638680b50a71038e0718d1a81af035c68d40d381a6346a06ec0dd1a35036606c8d1a81cb039468d452d8a5a346a298c5311a3503b60768d1a866b0cd4691432f865e348a23fc47f1a4d326e6c98d328e771cec696473f8e7e34b23a1c7431a5903be0778d1a819b033468c45f38be634aa3c8c7911a5d15ee697857b1a51165e2e184bf0276165a3c7c78f1a5d1e663cc8d2e8f2b1e5469745839a5e160c695458d9a5e163469445919a3a1644697415582aa34722bacd2b0aea34a22c0cd2b0b0234a22c7cd1d0b1e34a22cdc5c30f0212fc09d859a8aff34742bf8d2e8afb34742be8d288af334742bc8d2a8b0b34742c28d2a8b3b04ec3c084bf0b3916563c084bf0b861652268c4d11a51162e68e8d2f0b1634aa2bbcd2f0aee34aa3cdc79b1a5d133e2678d288b0f34bc69585871a511f463e88d308f931f2469847cb8f9634c23ddc7bb1a611f0e3e18d30870334c41c08d1e8f8f1f1c698447588ea349a59acb351a6105e60bc8d1e82ff05fc68f43998f3e10ac186839887371e7c0ac830d07350c9e1938d2286570cac691437f9a620dfc69343859a4e347c1c28d2288cf119c693438b9a620e2c69143919a620e44693447188e2349a232c4651a4d11ce2398d2682ef05dc68f445988b2349a459c8b31a65325e6af8d3281ff346c07f8d188417349c690820b1a350bb66938d2d05da346a029c0531a3501360268d1a873b10ac3cf815907390e5e0ac842b061a0e5a1b0c30d07ae04ec1b0436782761e04186836686cb0c341eb878102760d92021c13b097e01fc02144ab9a6612ac690449f9a66127c69347658eca34ca252cd25094a348224bcd25092e349a16dcd2705b634b216ac2d51a4d1d763ae8d2c822b045469041098212346a088c1111a310b5e16b8d1a82af055c68e48b5916a34ca3cec79d1a5d1d4e69987531a5910962128d248847108c692442188423492051c0a31a310b1669282c51a310b2e1658d24858f0b1c69242c985923462166c2cd1a310d2669183491a490d3e691834f1a390d4e6918d1d06a634ba1a6cd251a5e0d346914c939a5e362469143298652348a1a2cd1d068a348a1b1c30d0f020f5c1b14369861a04ec1eb878106d11e5e3cb8d2e8817102c69244198832349220dc41b1a4910462088d2486d70f5c09d878106d510262048d2486bb34bc692835d1a390d5668e83551a490d6e692835b1a39103e2078d24880f101c692420d9a4e083469042038406349a24ecd21093a349a0e8cd211a3a074468c41019a42040468c4249849234820ebcd251a32075c6904c919a4a38bc68e46798cf23482341cd330d06348233fcd210cfe34aa083cd21020e346a081cd211a3e040c68d41818302347a0c1c1831a3d06260c48d1e9013170c3c0879f1011323e6988d251a92348a27dc5c3097e13ea646cd1d1aea348a63dcd2f1aa634a22c9c5931a5131e669487810b8634f2269c4d31a511b2e3658d308d9b34b43668d308da31b4469846cf8d9e34b23b8cd2f0ee234c21c6c38d1a6131d66fc8d3090b3) (q (ReplayFast.packedGroup 6 0x8e45908233040e09741ec856f1ace192c2dd4239883632446028239110e29dc1848c0283f32b4425f815717be0cec187849719222f9c5fa822d081a2df4602846f10e6301a0d1c299053a20143ed8ad1097e0e6c09382890732068c0ab8bdf0676125c6488bf5045a08e45be8a7708ea0c24603887d1805068e25f82f105320a441b1849717ea0e8c5228b210466081c2498b7d12a625540d189d5131a246c48c81f90bf20712522c41b19223014116887316fa11d4603439b85320a241cd837317c521ae35682330f0626d44d0895f0996022c08a8a768f030a6414e88050fb6055425fc29905220d9c19f8bde86070c0c17f88ba82771e0409d84bf15390f5e5de8d2c86f734c41bd8d2286ef349c1bb8d22874f0f5c3c0813b074d1e7e6918a451a3d089e3c0813b097e2c6205ac86b044e1e7c05a8b948e1b1c3405a8b6c865b349c68f832d1a451f563ea8d1c947b28f469141fb83f6349a234cd311a4e11a46914185830a347a571c86b07ae089c72d442b844e02d42158ae2941b346c5068d28942f21ac2158a169a9f347c7338d269a3321ac11383d71cc10b9e69482e71a3134ce68f8e5d1a390df6693837d1a3d036e06d8d1a80a3347c68d80511a3134be386879f1cc910de69784371a450f9609d83d707c901de69680771a35178e09d84bf0bc529fe09d84bf14fd10e61eb842b087134966918e571a5d34866918d711a6104a60948d1c95ff34bc57f8d3283a734846998d1d03a634926a6cd251ba234726a4cd1d1a4634c47118d26878334746988d23078234921a5cd1d1a4634c41a58d2481e334c40788d2c858334cc1608d248257348c68e8d27025634ba6a0ce591a451de66988d270ef2348a69fcd1d1a4a392469742c3858634621e1c3c31a4934f66928d2f1a6234747238d32800f34bc0038d1c9a7734c46938deb1a41144669485111a3134de68e8d231b9a34c245bcd331a4a22dc6904d359ae63472695cde11a51145e6908d290a2e3462686cd211a3a34647098d1a99f3381c68c4cf79bd234a267acd271a623724696497f92fe34b2679cd271a46378c68c42bf9a4a346415f8d268faf348c3eb8d3090c7348468e8d271a46375c69248079a4a201c68e46859a46372c693424d849a3482128c2511a41081e6908d27040e347a109cd1f1a4e084c68d42059a42347c1028d1a8b8721ac11385c30d09087e435879f0856218a0acc22702b210ac10f422582b210ac05a8224843b089c0ac80b50439088e1138159085602d411146778cee34ca33dcd330cf6348233ac6751a55096612c8d20914f229c699489f913e34ca430c86b0e1a10ac3cf886090d31c34215879f10d12196435870d0856219242fc86b0e1a1e7c42f446f88de349a107cd1f041e346a108cd270422347a0ffcd2103fe347a100cd210402346a422cd31108a34ca423cd33108e34b2429cd2d10a634c2037c06f1a3101e603c8d1a80eb01d468d407380e634621e9c3d31a450f461e88d228793349c1e48d22879f0f3c69343cd879a349a1e2c3c51a491cb63968d2c8e671ccc69640e181c2346a23bc4771a4d11b62368d2681bf037c68d45b79a6216dc68f417d82fa347a3e2c7c51a6116b669585ad1a611f063e08d308f731ee469845c18f3e05642e045eb8bd634aa2f4c5e91a5516be69585af1a3d05ee0bd8d1e8b77170c3cf85ba8b7b05642e185bc88f711ec693480d8b861e04435880c900b21ac3cf87811009202e435879f0b86202a451c8a31a6522b64568d32915f22bc69947bd8f7a34c23dfc7bf1a611ede3db8d309007170c3c0879f10d6200a3dac7b51a6117c62f88d2a8beb17d469545e78bce34aa2f6c5ed1a5533c66918d1d1a9e34ba3c9c7931a5d200669988011a551fde69587f71a611fce69887f31a650d6668e83591a5d0d5e69283571a5d0d1e69783471a451fbe69887ef1a5d0d7e697835f1a390d4669183511a5d00f601e8d1c807300e468c4041808234a2177c70d016a10ac17741d59a3a075469041c99a42072468c41c79a42071c68e41cb839634720e6cd1d039a34920eecd1d03ba34620eccd2103b234620efcd1d03be34920e7cd25039e346204fc09f1a3105460a88d1c9137226c699489d913a34ca411c8231a6520de435878107ae20da412c8251a5d20c64188d2e881b1034692482b9a4a34cc4158d2e906b20d4692441d883a3492419cd25106634ba413c8271a4902ce0598d18815f02bc68c40a981523462056c0ad1a311476694851d1a31107e6978d7d1a6504de09b8d22829f053c68e4135826a348a0bac1751a3d04ce0998d1e825f04bc68f41279a3e049c68e41319a3e04c46914221883e349210dc227016a10ac11041e3844e056405a842b043501fe09d807f044e078a0f0c13b00fe0f5c11381e08713347c1c48d2285c30b8469642df85be346a1c7cd27071e347a1cacd31072a347a175cd2d05d6346a174cd2705d234b23facd2b0fea34c23fccd330ff234ba3fecd2b0ffa34ba3f5cd2f0fd634c2018c0311a31013e0278d1e806700cc68e45ef8bde34aa2f2c5e51a5513e627c8d2a89ef13dc69544f589ea34a2676cd591a5133ae6978d6b1a611dde3bb8d308eeb1dd4698477b8ef6348a3bec77d1a451dce69787731a451ca63948d2c8eaf1d5c69646b18d6234ba35ec6bd1a5d1ad635a8d2e8d7f) (ReplayFast.packedGroup 6 0x13140348d80817318fc5f484f1017226ac4c4866b1116038205cc2f511e226a407d80fd0172149c016809b0e96235c36a89c112ba131a0cac749032a063c36d88f11356244c3128bf10c9623ac4ea897512362fcc2b785e303fa13345f485d517ea17f45fb868310de16ec3dc8bf883fb18ac3a4856f0b32192c0c78bf317d61c242fe879b17ea2f742ea813f17d22c7412a824d14ea2dec341854310ea2fb45fc8649017a13f440781fd10ca14a23a4c18f010e2fbc2e385cb0b9a2fc45f48bf50dd61d2438485fd115a1e442b98803101a0e040c3474997de171c5f885cb0a9e2fa236dcbf30ade1d2438486330bfa16645fa879b0baa174c5ee8be917e204fc58e8255049a29d45bd82f501f6150c36d47498c62165c2cc84cd17d217442ea8bf117ea1e5c5ee813f163a09541268a7516f60bd429e80fb0db702f45f64625833e065c2e885d30b8e2fa45fa8bef0ade17f4384863114fe13322fec6330b321e422fdcbf10c7e1d645f9866b05e726244d589a9050b1d24142874c850315bc2dd41a3805a1622078c127006e0142071c5f317d1034640f878c810f03c45f880d103460a04043817b02f208241038bef17c218f41cf80e317d201740cf890d122a27544ab8977131e19ac33385fb0c4a16ac5fb883d17f209ee407821e81c70a04043817917c20e7c0bd8bef034603440788bf101c6067c0cd805914ea092408785530abe2c745f98709038217cc5fa888b1941038e31e890d122a27544ab8977131e199c2fd85ab0f4a03862f98bf4810f0a040d180d101e22fc40438be904f6041c07180e114ea2fb45eb805905e618fc47588f313aa255c4ba898f0cce17f4311852917d61c542a88bf284f7068c0438be909f2015c13d8be102ca17945f7464391820042043c28101a203c400d808717de059426a8be117da09ec071865b00ae044c13181a9044a11c423382ae810f190c04342f381c203ec1798bd682b71d642b5408789ce0a040d180d101e22fc4022801b002628045fa85f7074a1b6c2d086570ade17043f185f90c8218fc5fc8bed0f92038c5f0815b1232222c5f9853f0a9a1cac5f58a75015a1b14043806b12a71394439c8730021246648c866c8fc71b6c1d287e30cd624663f28987139627223f1c56f0db60e9402e888b11062fcc5fb86331232199c4c389cb122225bc4e481a109de16743f149198c461bd45f546438346179a140c0d101e22dec130805f020e0a040af8be104f6015a1cdc5e717e90a0607880d104ba09840838bf116f6190c0d1839b17de18d448c84e700ba13542fb8bed0a8215345f58bf30e12188c36c87910cce261c4c489cb135624444b789a9033e06642778281044e16743a586130a7124660838be90be6154c2af854717ea2fac5f98bed0dae188c44585270cce1d244c489ab13510e6e06880f104c22fc45bd8643034605fc5f0839f073521ce6c788c08737179c2f28bf517d201740cf891512ae263c33586671116188c5f9855917d5068e06880f117e217442e985c717d22fd45f780610dd615bc27d84cd099e068c130855f0e0d068e32b85bd02f503460788bf1045e2dec06881910b8e05ec5f740d181e22fc41178b7b046a2c740d4823b14ea034402f801d073618e42a080a50ab22fb408b807f03ce2fcc17d8bd70e2a068c435873e834706a443d888517f22fdc32e841b081a087410d832d10b2068c2c5439b81e22fc41178b7b046a2c740d4823b14ea034400e839b17da151c2a6865b17e6087410d863502f605e45f785f717c21c243c8887310f62fe4237880f17ca20dc20d8bdd061e0cb2439c7f111361e9c5fc439b81e22fc41178b7b046a2c740d4823b14ea0344290839b10e6158c293875890e703442af852710d62fe445c87f10bda2fbc2d487a702f22f82435c84f043621421cdc0f117e208ec53a839b0abe17cc5f9888b17e90e6e29080f117e208ec53a822f16f6034402f8235163a2fa42b18309022e0e6c0bd871b89aa2fba1cdc6350352063410e858b03b6183c41b881f17ed03c64398bef01e2152c2ae839a81e321ac53a8231163a08ac5bd81a90ca221cc5f7801b0026246405680f9029a038c07085a902ca05645f68bd717c2135423a8be917f2156c38d80f09233153c29e839b87362fa2439cd670c9621ac0098a03032205340bd8b7b03e608ac1148a75163a18bc2e1854b0aba155c5f68be90a4e13a442884d30d3a1ce2435c91910d605344a98bef0c9621cc4a98d6717dd254e48c886b029a169433f491992322fbc2ae867f0b962fa248cc64b1ace15bc2de85bb029a152c2ae856117da2fa429385d50d9a2fd43dc8e4c90d729d400d80130ce619fc4358bed017a2dec1268b1d0152022c5f5854f17d2172c5f7817b10e715bc2de486b8cfe004c501853d0a862fa427487818d6e134a25fc3f10851125e2e88ace89272fcc34e884d0f6e2fd4383888b0a7a2fc21d1c373040d0e6e26a8bec85e31dc43e6423987260f62119c503056507e6109821717f211bc23b88510a4e0abc5f685030a71068e0fc8781034507e614c829d100a1f6c1198239092e12fc3b78ad103f2068a11cc29905220cec1b18bde84670a64144837107322f8a0fcc03f006e00a40a88bf5164210a440d886a83470a6414e88050fb62b4425f839b024e0a440d18be306e207e41b1849717ea)))) (q (q (ReplayFast.packedGroup 6 0x296567808700b62fb40c48233113e2fc431f880f14060e7c332823b045e08d4310862314ea2dec58e8beb03521974052807f02a215e40a780270a02187a119c2f30cfa08cc3b188ba85e708cc5fa8acf0baa174c5f48bf10a9e156c384423383122284451870905e6062445087090a0e228c5f887d91072016c5f684e70ad603d426a84d717de19543dc82810ff61dac567839b0f5208d44e18b1d1342029446c8098831318942fc818917e208cc5f48acf0ba2179c320c7631171189611981fc8bf32fe40c48bf110ee2fd41198be9159e17442f345cf9922098a266c10701dd0a164e689910d3508ce02d8bed17f208cc3898bf3050a1d8a249c56f0b310a1602d8bed17f208cc3898bf30abe29d40c48bf1107e19241308527041508ce0c48bf117f20a1443d8232850b139c0c4828505e702e4567428583121d6402d8bf317e22fb45fc864717d6188c14282f30cd10a160c48bf1050a2dec1178ace850b016c3ac81890ad2019439f82fb17d622e43758bf317e22fb45fc864701aa045c249898d135a0a12249c4fd0c46262c4b9866509f614220c4c05b17da2fe432381890d0619c4249854f0ab615745f5870917e629d405984fd115a1c4c17a8bf50e7e1b5c3a789a713aa25d44e98529017a2dec0d4821b08e224344214493831219f45fc805b17da2fa424987130daa2fca249c1890ce219f402d875903fa15bc2dd81f8831306245f9855b092613066b381fc892706245f985550ac202cc317855b17d229d45fc805b17da124c41d81fd0c96170c1268acf16f6021c2ea80bd01d62fd4010856f0f7e16f40c040b394ea02cc5f54493831208ce3aa8bf283132fe443a8bf50312153c5f481fd0bd613a428a41fd80b613320c4cbf910de2fdc43a8bf50f22016c3a28bed17f21c4c071886f17ee18b443a8bf5031217d440181f98d9a39320c4c05b140617c4266856f0b2a31e2071c69d1c99016e071805b17e607e40c48bf10cfe14f42a5864d1ace17c43848a7517de2b3c5fa8087046208ac43a8b1d16f62fe40d4880f03fa11d45f08165046611bc0c3879b17ca04c41878bdc8467038c02d8bf303f206245f885f117ea21d45fc854b14ea19fc567822b16f619341188b1d035214f4384880f03fa11d45f0862b1ace1f6c41b840d08362f945ee8493154a0c3c63a41fd90ca086c299418981c6016c5f9888b110a21ec5fa8bf717f21e440fe8189075620143dd418983f2038c02d8bf311162fd45678087110a2fdc319879110f62fe440785e717de17cc5018be102ca061c0c48017036215cc0938a190b3a1e020fec1f901c6016c5f9888b17ea2b3c043888517ee18cc3c8887b17f2203c2f38bef0cb2280c3fa86e30dbe087c2d486a90e0e15c40fe877f0422316a0fcc1f917ea13041198bf0898307e45fa805b140614f42a1862b0e122fa4260856f17de172c56740b3963a022c057c0af002a02ca260c7910b2a1adc63c41f989822b3a07dc9950d35038e02d8bf3159e038c5fa84c10cfa2fc445c86590b9e2fa402e81f90a8213fc53a823b01f507e656780e317ea130433e85cf0bee15bc5f4805b1172196441c8bf117d615b431185f9045e08d45bd8b1d01ae06a410d821d03f117e602e867d17e20e945f986d712320e7c4c389cb1222170431245cf959e038c5fa84c10cfa2fc402d8bf30dae151c53a82f504760e7c4c489ab13521d42260c5d30baa2fc42a18be881c7016c071823317e214f4456870884672b3c02d8a030cc217442e38be901722fbc38486530ade18cc3c885bb0b2a1ed43de84cf0d51038e11980e2892f272c48842338cfa2fc4567805b17e60174119854109fe29d411d82610cb603ee07d839f8cda17e433540fb85ea1b644c489ab11e226a407d85390e9d08ce5f986d90fe21fec3b5867d17e21f645008beb0e12188c40d889b17f2190433289871312272c4d5896f135213bc26086c70f0626bc4e689910d361c3c142405b8ec6173c29f8beb0a922fc4311854d14ea15145f4805b0eaa125c119865917e229d4567823b04c21d2c5f0874d0f722fbc31e839f1237199c489c91512ae263a3a6c86708de11dc158474b88ea219c3dd439f82ca0e7c0cf42338a8a2fa42a48bf10b9e125c3aa854d14ea2fe441f8acf04760984103820b0cb6179c5f7816517c211c411985388c9308ec56745cf8a922fc45fa85cf0c921d622e7c54517d22fd42a48bf10b9e17dc5fa874b1226194c2d085210d8a1d3447549138a922fc42a28be90b9e16d43ed8762921b1e8c5f0474d8d8a15243a2852112ce27044ce874d10721c9416882b300fa14e46a1474d97ea2fc45fc88770ec51d2e5fa854917e21d2c329874d0ec523ce2b785c091d7012c272474d940621dc4418bf917ee203c42f87c519d51d2e2a48bf10a8a2fa45fa85cf0bed1cae46a89cf123d12fe5fb84bf16391c6e01d80508db7049c0c144bf897e2f7236ac8af17ea1754567464990ee1cac5fc45fd8042060a1cdcbed159e155c05c871b0aae15645f9810717da2fc456780b90ba2149c2fd888b073513365f4871b17d909564e689910d8a1a6a0fec53d0a7e07f427f85710c3d07f65f98bf1102220545fb88851c2d03863ce8337029502e65f48bf10a0e021c501853b0aa615445f68a7517e608ec02c8263037202e40ca81d1099a05440a7802d004e) (q (ReplayFast.packedGroup 6 0x366426e4e2f84ce0edc1b7831c9c5720e43934171837a05c2714c3930fa138962f284f10a5a14c42a285470a76150c362852109ce162c2c18577005e0a0c41288330c3e01d45b5804b09c230ac4b289cf125e34566c882e3079a0ada5b5c14d041e04bc0c14937926e2dac2704d0f9a1e344c4418d149aef047c6bb4e238dca1b2c3544e1b9aca1c2a709c3390382052a703c2130301380641c88b49bf320a43fd88b09bdb20a44584deb859e27226f4c36d07b1378e1678c5a9bc30ef46cf4dd98f120cec4d34dd79bee1c226e8c131070a37361e383348b3f00b42cf4dcb8d7634926e4c1d104b536ee1b681869b6702cc01e879e9b27350c16b82bb056526ee4e689ba9b1b06340a24d8b87a20f4c44e4d899c6a267a6c1cd65056136066a1874e9aff0ce40e081429a8b0b8c6a24d7d91a6112c4a2c9cd128935ee1718daa9323082c4c84d7784ce0ce40de83211aeb2d840a14d7390761c72486c7db121935c640b88689adb00840744d6b8056064c6bb4d5f840a060a6aec4a11171356e25082609ab324c44a44d5390520a0a6a8c76f0d8621041b887ab1c6223fa5efc12717bd34c66b282b29a5b1b840db4d2980d6025246ac9cf11a92dee62f8c9116f5349e1128135036a0cd2691c1b50435347e038811f04ce0c841928339076a280268ec20707b1346e3b98cf099e707440e5821c98b70ef415a4c0585b223c2601c1ef018d2fe62c6861e97e720cc141451f9b8a1ad4418851f0e152fb66e2870a97d720cc3ce4be990661c125f3c1a90c3e086c0ea4be58b22187a450c3b511412f8e0e581dd0c3d2f8610d818297bf081c0c14bdd857a2f5e15d82a4977b0b946794b95866e0d041dc8d9e96fb00dc62f81db16f731940ab4b6d878e2c8617282b0963b01bc44ec58511390f2e1e5877b06692c6637583ab10112bae168807105652b460988186959f049c0ab4a9d867e1d2a53bc3ab100929d60d783d4948b1dc435442db85b61cea4ccc9cd133107260368101039202aa50cc2cf0565280e2c185770c3d280616782b48f2f1e5c0ab49d58d761aa24e9c7710fd2272e42487cc939320cc38449b385ee0bba2b8c5710f9926b616989a9076e121c0f9892f1c8a111a2cfc2670246167a4d4c76d04ce0cec6dd49a79aca1c2440d8dd9194126560f980f901950c3e01b830e92df06e44b7499185c603a24c5c28905320e5a4c4c06d01592616650875292ef18d42cc42cb858e0b2c15249759922055a4b9c03b19f125be64881d700562f224afc5c51871257642688b292ab129c2e749198c2a1652489c81b0e1124461d5880c921b1db4133833b103e0b0c3c28de5063d226e01b889a91fb1fc416186448e4b37146a347238e461a3c39248f3806e34d2478c0710c420aca456c81f0f1522861728ddc8c430b24310489d8af2187a44dc1db059e02c2437c20b04c1167e035859e90d70ef419948438426062a3f3c33f18ea23223f2c76d067e1e223ccc7f1033a1e6455247e3859e1c223ccc36f18e91e3e1de832e8f03392c3c4477f8272182c2cc475191ca031a3a7c3b5076e1d366b282b48e9700bc3568ded09911d264e0895c8e5312d4575470f8c12165a36ccc4f0daf371405846d5805e1ab40a484c90ce312fc47d466d80020522335c65b01ba06cc10d46698eea21546f7466583b602aa326c017030d192601b8cf88c8f3714159464584ce1f643f6876d0676207c3568e3d064518fe3c288931362273c4ec46258d6a1aa2310c2cd054917f60da83d48bf70b9439d45f98d3e37ba294cd43004d14060168dc489fb260c47e44ef918e004226bc26906cd1306356802f11fe26cc26444bf9342257a23ac1d7015d0e6e167870a861f01c405542f39aca1c22141c6b50e0508ce0aa802683fb18cc2ca419d8fe221343e841958b4a012c26f40b9829a17f408140a58dd6203202dc5e509822fa4043818901721f245f08acf014a016c5f68bf10c7e220c3f18bf7046a06344078633163a162c0a9883717ba10341a5830f17c902e60c4865511e6021a059c127030d021e052818914062b3c05c8655010e02cc2da8d670bce2fc45fa888b11061f6c5f98bf70f321e3c407885f0e521aa2059cbe90ade062432a85d50165021e05c856f0312195456785e5010e2fc42e980b397ea16ec3dc4087817217940ce856f031219545678087014a016c5f68a030b86153c2ad855d0e1229d4059880f00b209340ca8b7b024e05440e380bd004e01e430f40b9959e02940c48bef03fa02e42e385cd17e22fd4327862b0b86153c2ad855d0e121d24059880f0f2220dc64840b9959e07f4273805b17da2fbc32280a50be617bc05c8bf517e22fac44583a50c462fcc2af8a7504760164333819f9226067a0cec0a5031218ac31a863317e22fdc25f888317ea1ee44018796814b0624119889f11362fc45fa80a50ba62b3a052c1890466227444f805b05e6158c2788bed17d613f444d8bf5159e0e945f986d7014a261c4e589c90fca1f9c4c489ab135224444c289d512ea021c5f8863f101e18cc2f28bef0f4a16a45f0819d027616741138573030611d443485fb10d614a20cec127033a060c141865d08ea21a43a742f3831208cc44d8bf5159e0e9444e8bf30dae02944c389cb13921f943f3896f1222227c05c863709ce01742fb84ef0caa15bc2e0859d0339) (ReplayFast.packedGroup 6 0xfdc752c6cd0ee218942fd8489095e288c512888b14413a8e30f806f1c8d3a66366836d1d323a862da8aa48bf71b3442c85fa9d331b341b6836f1cfb21643e748c787ee1fb403186cd0ee2099c6dc80490a42139c35a853b0a8a162c08f83391cfa230446389cf134225944998a4309c216843488aa506da0c8243ec6530cb21f321fbc53b0a8a2fcc74c85430a8a139c2908db900921b1c27089691342270c3b787df0b461ea468a8e9f091e1ebc1b9853b12ca273c4608963139a24e402486b5050639f4383881b024e0ae46e3887d07ed3a7e375880a87ef099c1fb83fb066e0c440dc80110052055a43ec26706320b0c0168010891f20e443e848e91430edc4504e9d86460dc44504e9b81f2024a74cc6b509ce14846dc80490d8e13844b289cf1182258c4e6895904ce3a64419858b023e00bc6c384c5059e141c3854e9989ce14846dc80490d8e13844b289cf125e23043b7858b04ce047c19c8d8705860c8a74bc0710569275625c89d49d2b00840c04e938d9a0094675471b89721c6a748c48504c13a3e41e87aa9d1b081436d4e8b904a20c430f48738096046c43984e09d131f643fd8e81907a1eb273cc1311c4305341c28e069b73018c2994db19a8604b469848d9934223624b3c12d056d09f60258db88253141c262406389ce04a4536853b0a8a25a44d0890700c6259c25c86bb09e2164c27984f504fa1dcc7108131071a0cc431287070da236c2710c7730092352c0fa8625078e1c1c36884691b630aec649427d8b261aec25c8a6d12d226844838963139a24e46d887731c4204c431282830e0e1b4c40d8833057209f473c4e218ee601246dc836d06ea0f1c31283351a5e008415b4db18d763a0a680c1f51b6133c60f7816c92cf018c3b984e7025229b44b389c1133a25944e788c112c627344ac89390a8a14ec02485210d6a33c40178e8305061c1c035881b10660ae40e084c9034e34041fd8dd11b7e0272678c0630ee6139c0948a6d12d226844e189671382238c2a2853b009214846788e8100d63882740c0630ee633c4273812914da25a44d089c312ce270447185450a8e14ec0248521006e3a14710c58b1d020e3471083869d031dcc678836d0d8a168c6a987b18fbe20ec3d8406389ce04a45368965139e23042a2853b0092099c03186bb0b26047c6c38e829cff2134714459f80e202b2031ce7f1d021dc4273812914da25944e788c10a8a14ec35a8e7d1d0e167c0938e890ca614e425d85031c46018a744c1290a7615142738a6d12ca273c46086b51cfa3a1c2cf812700d639fc740877112ce27044a488e30092148474482d3019e07b414183d9106638f44144e898a420e4c6a78e8b03161bac7444e8b8a420e4c6a78aa503161b2c744c06109f53a1e35a8e829d0b01a46e380ac82e3047c0b84e7d84ce012473e4e839b8a1c1a740c4e70a8a14ec2908e831d0213c26c3c06b1b0d3a0e27385450a76148473f8e819c66354a73fc4e7025229b44b289cf1182151429d826700921ad42c58e7d823e00bc0088dc70e0d39ee3b785a906e61eca73cc1c11cef0cc419a8337076a0ff273ac3d10c3d38963698624825304a44af458d829a14a2140c9691342241c4b189cd11ea012c0c7811b1b7239cc0a141298b1a04a43b98e25050214c42a2853b0ade16f41c6813106621e6c1414e7386da39c619b83309a1b04c40c0458d82523894140852d0a62151429d85431ce212e43b9858d0af6372c141879b104a1e446a0861f18aa0cc46868c509ce3389409482810a5a14c42a2853b0a8639c414187730f36209441887911a82165c62a8331097a33ac1c68d0d8f8e16946864e719a2a39143b98cf105060e341c38833104a169441f84891cdf12bc4328cc68503389409486c50a42139c3ef883b0b4613744b18969139a26844bd89c30f5a0db429882810ee633c43ef85dd031e39b60988e6b829a061a733c02f187507ee43481fa9ccb0f4c15b4e61869a397e35a88330be61e72467c8cf0021389629d8e249cbb363c2704e258aee160c2a281290a6214b43b982830f36209430f8d4107a20cca6c7c04500962b461c68ad09a1b30e46844bd182622f4262ac839107e0e1c3e84c53870e0f2419a4c51871a0534107818a9873341c4458d0a97a305340c14bc191f2270449e4b379b1e24ba094c12912bf151429d8d528ccb2f4439345c59782258a268c06d006e19920e4c0371a1904a6712852d0a6215142a3853b0a8614842738129023e3974412883310621e443cd83390b8a12e4268857b0c3e072401581c1029623d44e68963032a05340978528839301d416181c90156198c0d78c388b8b0ce42cb8a7f0c2e31444af81c103d22cdc2e28b3292bf0b0c4af83d5187b37146a2495f92be30f2628cc5318a2222c62a4e5d8d6a151429d87029cb7081425a82129cb3012c439819486c309a41b04d15853e0a8427d412989ce14847128e330a5a14c42a285470a76164c2bf85911c8a0a0c41288330c3e04a403a8e471a2a05341078e578ee2060c0c087c90f960e4c1c08625107e392624484af1459345601680750a4216940ca8965139e24bc68a8ba29c8f00dc5f180aa80c713ec0308063004d391614d829d09f538fe0178dc29c7b0db41c9883f09120edc2244e3984ce1a2c1918e359a8635ea719c6c50ede1f7c41d85a30f52))) (q (ReplayFast.packedGroup 6 0x37cc49c83f48b3f018c35684e70a421f4c2cf802f1cce2e8c26485a10b4a25644b084bf1c2223444da8ddb026202941c68bba9bb7047c19f87e50b9a052259fc0490b4a1f5e0c88b3e814b31d436685330092018c68a86ad09ce14845d184c90b4216944ac838d1c221f5c55280a5109128f662f86ad0d8e1dac2d187dd09c225946cb895713861e243a0833706da055c51e86350b2936be2d08d8e937f26bc4df870898b70b0c6d74bbb8d8a29b4270814d177526ae42487f10f991f4e27380630d5a167c01784c912b237cc7088961135614843e9804914da2e3c26f8ddb0d221a4c2d08c5b1d9a31d4098838d154a23243ec874a9d9b047c19f8273119e0ed40348dc70569316e2d086ad005e13244b0811b1b42233c63a80691b8e272c62d47d389ce018c356859f005e13244ac8e111356148476685b5029a3b4c63a8131071a23243e98bbb1bb53b4e27380630d5a00bc26489591da337cc3b6811f067e3b3e16182729d9b139c03186ad0b3e00bc290804b171e1b142994ecb823606e46c681d693971ab401784c9097e26d41a0874b0f161f6440f89ca9b43046c356802f09922584468833f1b421302764c3d31a6d3b1e53689cd1d8b25b447480ce9d8737140564ec1836a05622f6c6cd10b23ae42f687789d7f207c3c24ea38a563a8a75ece510f093986366877510a61f3249bc123009624dc13949ab935639842cf4e81825a0ef415b4d5f8d5a00bc264896111a20d040a581bd1abd398603186ad0d8e139c0178521171e012c098804917261684022864701ce060a6dcc3d30669340642089b093ab07cc06349d1809216a468049cf83da1b6a4e6c2d10c8d270662f83cb113926fe40d878a93630dd43d949ab80c61dac36386ad09ce14842cf833f098200bc3a587a51725268600084c8933f1c1c38182b910360ff24cbcdd313270dc44d4459f806e151c29d83f79b8a167a0d3cdc51311018e1fb80630ee6069c36689d50a7615145f9852107ee018c6dc8969034e14ec2a289931a2a39142a186b51d5e1c0c3c88ea4932700b4366806b00921dcc27387ed1d72162c75e898312721ad473087071d26070424487030572206c4c649839c22138426f86930b4222f4552811b0719069e4b48db900920fdc03184e70a421b1c27089830a5e14ac29d8545034e1aec2c9802b12ca24ac3b98eaf17e61c1c38181c10572206c41888251a8239dc140898d09120e120d3c5450a76018c295852f1306168c29084e71b72012436384e11b2e270c4b2892b12d20fdc3b986b51d5e2fcc38387030fbe0ae440d8831104a35044c98e670382069c4c649938ee6346c095836d1d0125e604989790129260e29084e71b72012436384e11b2e270c4b2892b12d201ac1fb877300c613c4297852b0a7615142a1802d1d5e2fcc35a87030e0e206c4188825057235042c581c11cee0db44c6848913060e143ec85a910e61a643d7498d87f60ffc1da83370665260e1b686c70912123c1c285a910e6260634c87b292f30ae4283870692a307d46a5494f92a2253a4a1c9511285249e4a889268023260c0084925930624924b5c98312d51a6e4d0869a89df268427749719342267a461c9c1118523e64e088f892b727044df4643939e190a4abc9cf136124ee4e7895a9257273c49d48f7939e23da45ec9cd117924564ab8914925326344bc46ef93561bba48bc9d112e1232e4e889168ddf265c377469b93261a6a300c9810c010a1e495828684cb24a4132401191960042461c8c3002122f645e80108c8f01c43234dd98eda376271ece3d0719191632287f0920300bc4804c79897231e263dc11b18f53a9e75388ba9d133a243f647b18d861ec23ccc36d0f3102e610280b8816b197405a4ae184ce2b82003c00706b93ad60258eb487371ad41cd4e618ee63982742c06b1d0939ee3638e7a98ab20ec62a4c51825e31426b4c1231c5d2e5619f8b948db300ec36c432d82620cb2431cc9110c5145e01d851694df20e45374481911a12026a5c04b1a9525fe169897e864735a401d427384ce0c8a132c26504e50c76133831c8643099c190431f84ce0c7a192c26706493ae663a8eb898a704d46294dcb8972372a4e9c6cd13a525ce25c8972941b01e450642e789720b9a269c4b909a5141625d8504988f1adc6234ebd8d9a012442489d315fe16842da836d09be07d408d8ebb92da242c0b94eb98d9a0e1c73e4ead86660cc41da8e9d86da11226c3c817043d291617082d9054925a629d85451d0d24be2a28e8291831244123406180c2060a1fbcdb90092148427383f709721aec756892f0b26361c46089cf12ca137c27085a30d8229124b1c8591bdd24be75683f70d7612e46dc80630a86151429785930af63ae427386c70ede168c67685bb12c625944b489cd139e26844bd892f13863a7475d882b1d7a20e442883710f653af63b78e171162126c3ec83710f5d3aee3ef85d70f52198c43f883d10f612646604eb98ee23ade36686a89d6b048c1b98eb38b5205ba758c6cd19d53abe3ac8d52873720cc1cd4ead87ee161a6c3c267023e361a4afc7591bd90fde1fb895e9d3b047c19c8e9c9d531b3c1524e9d8ede099c74e832087ef0fdc7544eab80f60ada754c53b0a8a2fca753ccd3199a222c66b48c7891211221fbc5450a760a0c3c88063118e15142a18d151c8a) (q (ReplayFast.packedGroup 6 0x3c4c5be4f4580e614127a1c6cd18ea0e342da8d371bde0f640da8857043537266e48f41821e19fc28d85649e7f141c2654de380e2378a79ec345069e0a9279dc7ff0dd937266e4876b05ce1ab428d8ef30fb620ec5be8f39903e12443c1895713b2224c44a87450cc2158a6e4c5790b0a00dc62f8f3903a2043c33f815b16fa055c2b58dc904c615941a2875d095e143c106845b04060f2c30f4a0180e2280279cc76b05ce1ab401b8c5f0a361d5477985670ac61f6c086866116fa207c248878312ae276444a8839107a1cfc72680e305d21b2438380a30c420d140ab4f378d5e1d5c3764f35870e0f1c69b4f338a360722798c037193a146c0d34f2f9d0219fc131856b060e12ba735cc5f071a16d47354f2d8d9a31d41c388591d72179c6f74f2b98ea317c1a28f29966a0cc2261c4c316e2138a793c51b11353c963ed8f23903e1e0a790c37503e205ca78fc61d0449056e341815a9e3b204c31688369e3737f45364f198ebe1bb278bc2ed0e7d3c562488bfd1a3232aa789cf0b0922207c3668f0f03de1d5428d8e4d0ac6159c42b885310b219d457182231e2320dc5da4f0f993a1d54786c51b0acd3c2e3668de69e130f1c15a4f078a0e158a782c7591c9a1cf441c885105a2121c1ba844f0f663c0e4ad89489e0301b40754eff85a207b40774efd9b32138a4b5c96b09c93be64ad89da9de71d8c33e85629de3146c270896d00e2371415a88e9015a03341e34eef85da03ba774c60f0c2a17024b5c96b136d3a063ac867d0ad539ce4288c9a9cbb0bec1774de790921ce26d0c60f0c2a16f26afc76b0f5e39cc3c242e7989e0b9a2cfc37b066110e64508272814b10e429084e700c6167c05287d3009214cc3e9804b0262012400580450d5a00b426489591c221b1426e85a11abe30ee6a189cb877a1d323e9c6ad005a13244ac8e1109c2137c36086910d8a1b1c2d08c751396260c03587d293071ab426489591c2213843638c750d261a443608961119e260c08c811b0fb20e343f3874a8fa701a4740443989ce018c356859f005a029426484bf136a258446885210872376c5d144398d5a00b4264896111a2047c19f814b037613041b689591c2210e4024804b040a0f642d085b50bdb1b1c26e44398d5a00b4264896111a2047c19f814b037613041b6826712b2384426f88bd0b423684035820507b102962cf802d00c61ab427385210fa610e461d84c9174602944ac85a10d8a384472e453598ca21aa21cc7d318be3bbc7798c750d9a13e427b84390b6a0e3419881871bde0d1400d87371de20aca21cc52109ce167c3e985351de63bbc2f680630d5a0124295852f09ee13e42a185450a76151c62f802d03ea3be452185a11dd21b340fa806b13aa033c168873b10a610e46f382b0887331d46b282bb057a0dec6938aa50872098277cc6cd18ea01ac01686ad12ca25b4495893b11d2131c06780c701160b44046873b10923be438482b110360ef477dc48913193be663a8d6505760af440f837b1ced3bde0fa8ef58b6a0e341ec4ef38b3e14d4024802d00c61ab427385210d8e2e3a4eac06b01f22752601c06b01f2300a777c59f0a6a012401680630d5a139c29086c5171d3b761e38edb05621c1c16a86b919193b6e15d82bd191b317c1e383771b3e0cd41a286a3054a0b7415b8537803609fa29ac7d3191a14d429b812d1a86362c15b4de787a22272646c7d31bce31d429d854509f213dc6c98d431dae1c1c15986a10d72039416f837b19193b5e6c98c7518be0af41bd8d3706620a9c1a282a500a61b4413f4de78fa6317c2cf802d00c61ab427385210ed614ec2a284f909ee379c0a68d931dae0af43cf81870b422e8a76bcd431b26053438382b30d72039c3cf81809bcf1b1402585a909c2312c6cb83751082379a3e9c4e700c61ab42cf802d0fa6132425f89b512b237cc7088ba30b4a168461d85430a8a14ec3b685211dae269c3b6833b0f161e2440d881f0fb221244584ed78eda1b14270800b134e376419d87d90fc209cc1db8e7e8fa73b5c3e98edd0a76151427c84f70a5e14ac7778d650e12313476d4eef8bf616d409386cd1dde3bc438386b9148a1cec6d382b1102e17f436d4ef185760af47764eef8b6a1fdc1c087d11cc20f640c387370bfa006c15b4eed8d9a0a9452283951dd7015413f4ee991c63b9e3a484c89dcb01ac06480cf01f207b4648825a9dc70ae46d34edd8b3e3b74035804904ce00b403186ad09ce048c467896109913b86424873a9daf167c01680630d5a139c29086c71dae3b7276fc37d03013b7629987d380c6167c01686ad09ce148436287d31daf01245c74a518eda0cec75f47d389ce018c356859f0fa614842a3853b0a8a13e427b85310a5a3b5c528814d0b6a2dac059839507020b2c3848edb904e2272528c2670d8a00b4025812309c225946a18d651276190c38482b5098e02040428083081a294276bc4e700c6167c3b687d30a420cec76b814d0b6a1b6c059821301ce081406e836d076e121c0df89a91be624e41fa8ed985720aca76bc6c5126e0ed41db8ed59a86399a3e9c0630b3e00b435684e70fa63b4e4b2893b0991399e17182b69777048c1b983208fa71b14031876d0b3e139c2908a4314da13842d085a9029a002c36d80b30426039c10280dd06da0acc3a782b91aca0c9419d8487037e) (ReplayFast.packedGroup 6 0x36ce3aa85630ad6141c07a8a639ec6025a195c5a90d8e19fc083856b0e8a1dac6258f590eaa1f6c41e881f0912224c77c8d0083f71dac36381fd03f6168c3ee832b1e9516fe4a189b8865706fc01686ad09d23b1c4d087890f0613241f7895912c224ec70888dd12fa138c2eb80090476024a0fdc5bf03fa06fc3b58589005a1ab453185a103f601ac02480f90656121c0f98db30a4e0b4c42089d511c623844728e5111aa252c049844f1a721e941ef87889b6707cc07c804900d600b43aa827b11a6235c46a88df0e92247c063824309aa198478384c6865703e4024806b005a06fc1c280b307b2006c0f68e810a4e031c1e388e1056a235415c809283f707f436385bf0b12298c2d08c5f029a3884059818306f208546d98d43108207b41b684870d5a00b40df876b1b263ce42568f6303f603d40768f5905a21f6c2278f030f5507ee6a1809905720acc15a80d5064e0cac1e981fb152d3d8e46b8f618e92132a7afc3fb1eab236c4a04db398be05343aa8d431b2604b439e80ed0d4a1b240828db3004d298e0fe8a6301f2012403581bf0d8e3d7c0f98dc90a4e00b407c806b1eaa09ee04982b904f53d560f988d31eaa237c41c883d018a0b4464d427b8eaa02544bc850701c63bcc2b187090c9e09ea7afc1fd005a298c07c804900d616fc0df86c718be0e147af852709ca37244b281ed11aa060404983c700360ae415a4f5f8b7e0e1462f8e8103da3d760c08f5b80363d5e1728f4f878e0ada531c1fd0d8e317c2df8e21029a16240df84871e9e21046c98f2506da02cc0c085b3041e3ce453180f51eb212cc4338cb31eae2d427acc67d15431d8c2b54a639e72350c420802d037e3d5404c82b905660ad406a83d310d22a845318f578a32079a79cc8410d5a1dac2838ef30fb63ce27aac6ad0ed6234c46b89bb0e921ea47a9c7db1e7e3bca792c6c70ed6350c42087b3138626f44e388d912ae253c7a882b91e4a03d407680eb05a207b42274f258d5a1dac04c85071e4a3bca7a8cd47056a0ed42244f4f98be05347108f4f016616cc6a1812d056e03b41e9810502123c143a1873d043e1d627a7c14d07120de43aa8d43025a364c159873d01da0af4364810505493d361c281808b7f07f42d485bf0fba06447638f4b807e3d1e35b851509a53cce0778ef181ea024a763c02d0d5a13a426489dd9ca617722dfc5a900961b1c0fe89dd0b7e01ac07c81ef1b92149c74083751d8d3a061728e730922317c3aa8ef10e7a0a6414f8f048b7f16a43b586c718960dd424381f10b7e340442089c7129e113c2258dab9a860b446d545bf8b12312c1ba89dd0b521b1c2df87591d0204140848f05025a1cf2782cc5f0d461b243678f3d06613bc673987db0eaa1cf439f86a30d920cd4402845708de2eca4eec1fd06da2774763c5890d8e012c2d4806b01f207bc6e48527037e1dac01685bf0eb219f42b18507012a234c4dd88df0f66031441c82d10e7d37262728dfd018d33c646a809293bb0db42d4804b0ed61b1c625848703e2162435689dd1a0221044e189c5138e365c6e7894f09ca3c84227800f0e321a6a4eec36d0b521dac36389dd0b7f1ab43b585be93bb1d540f885a90d8e19f478286cf073a20041d485f7117215e442785c08d7b1ab426385071de516fe3ed881f1c0a1eba0fec1fd16f9130e35e86b1148907f60fe8353006e317c51e89dd0d8a07f42c582e709d2346c1b684c3071a0e1c2d2804b032207c42718e0902d9130e4ee81fd0b160b9c274857f1a36317c2d184c30a4e28c466f85bf02fe19224eec1fd18be0d4c01b89dd147b07440ab49dd83fa162c17384e918be1dcc1a98333076a346c1b689dd071a0e1c2d28191090e07c40b68e1d1be225ec4a485dd0bb2112c43b8f0a93bb07f42c582e709d2317c3b9835306660ed468d836d0b461b1c261804909c625b4485894f13ba0e1424381f3088e112c1688839107a326a4eec19119e1130e0fe858b0b460b9c274857f1a3600dc62f806d098601440a6838506f228cc243817d143603cc17c84ac898706442df8af283fb2df426181fd0d8a277417384e9006e3ccc29380491de1130e0fe86c513ba0b9c2748a3d18ea1ab42618527009229b45c7896d000a000c4858ec7167e07cc6e844c3947a31d44ee82e7006e317c0368f47103e130c1c6833102a6146c64e80aa898707f436289dd05ce13a435685a50096130c2838c9d1b9107f65be8a3d1e56277417384e90d9a3c2c3f0881f03fa3484357880d19de24663198919106d3d261c68dee9ce30e347384f4789d207f401b8c5f00a206442d28af915e618cc2b7859483fb12f40fe8a389e27141c2b24c558a36043c0574a3d85ce277462a8b7d006e28f47894f2f866e055a796c4e9099128f62748527009228f2789c6c313ba1f743b582e70d5a13a42d189a10f06207c64e851b1b931d8c2b349a1935e26d470884bf1342138a62ac9dd05ce168c36384e90fba3c3c02484e30a361d54708856312f619842eb49dd93ba3d02571c0f5019127766f18f131e6227346e485271e5615e42c2851b1de6207c24889dd15c632ec41b860f0c32203c6a4883f197927762b285670cc2359c2f8874518aa1c8c44b897113b93c4e6e48f2b1e5a3c4c0e88b7d021e3cba7a1c10f044719fc2b241e3844618440f14f139e6237247968f431e56))))) (q (q (q (ReplayFast.packedGroup 6 0x207c2448b4504ba098c08981070466180c30785b1106e182e66284d5197508ce79a8489103e31d462f82251a4e1874305807b036a0e2c41b833300ae28a41194b5b80963c2c7ac8f7f0d8a03d408385a1177d016e35e81fb1e6a3cac63a81fd18be016c2d084d516b619fc7bf881f09122d142c28cbb168e20dc0a98efa96b71ab40f88b5b090e207c2588cbb168e3e045d54b5b9de63d64283851916b5016e35681fb1e6a012c7958c7503fa2ff440f848900b619fc5a28ed71e3e3c545a48cc503aa15e45d4860f106d3c7e0f681f5020e098278ac5b10b5a3cd463a8ba98cfe317c2c28ba9038e054c30f8efb87a60cca76bc07d17eb14342824ba98912207c58a8b4f04c620dc78f8106968b12bc18383050ad5016e79a8489103e3cac0fe81f109622ea42d88b450cc219d42f5805b05723e245f7c1f10912207c58a8b4f02b2249630e883680b716c47958f35096207c42448c7518be3bec49c8941128a249412180f501f2350c02d8bef1a6e0adc1b682d11ade04b25f7c3d1054e0564077405b80b62fd25a2c1fd103e3cd424481f11e5612c45d486ad005a2fbc15c8b4497532eb45a48f8119892d1679a81f103fa16c45a285070ac615943aa8d47175207ac0f381590c762ed25d4c1f1162a2c940f180d4968b16c479a8f2b03fa07c476b8b45175207ac0ac4ed78a322d6c2b586f51f122d3a5f7cf2b1e6a12c40f88489103e31d40fe8c5f1df624e449f89411256387446c892513b23c547b185631dae2fbc37b8cc49ec7141c04c80f5047615ac37c8bf09daf3cd40fe85630aca1d143aa876101ea20fc049889300d6016c0828ed69e2b08f40b580f5001a1594283809a97fb012c7858ef31eb21b14283851901ea2d6c0838bbf80d607d42938dc896b703d4016848703e23d8c04c8095057201a403582b3056a364c06a83d1095a2be60f38b148d7b1af42d081fd005a07ec57c81bf1efe19fc40f81b90d5a3cac63a8c5f0bee16143ec87f5099212fc4da878d066e0fb4198833302ae0e2c1e98033007a20dc15282bb17f92be635e85a10d5a07f401681fb1e6a3cac63a8c5f1e2a19fc7bf85f7103e12242c287d9099212fc4da878d066e0ccc1e9883716b62be4655816104962efa78ac1f11e2a0ae47c38487103e12c46558b430c763e260f581e69e2b2c7c78a8f878fe23e1633e85f69e2b121c40f84b11e2a2e9c7c0c63b0352079a7bfc7f10d0217da35ec6ad03fa00b40fd8f3500963cac35e8f7f01220fb41f984c712b212fc70889b509c61a443c54f7f80963dfc70888df09c61b043628f0b0eaa3e0439e867f05a204b42b5806b03ea3e0e07a80c49eff1ab47bf4f81891207c42588ba7194e2d0c0d4865702b11af60fe81fb00963cd462f86bd037e19fc7c08e1111be138c36086c50eaa15ac39e80f5020e0b4403581f501893e0635681fd1eff00b47bd46bd8d5a00b40258c751efe1af4263881f0912141c4c689391282384449284e30d8a1d542b185670cc219fc07a81f104853dfe63a895912c238444a184e30d8a3c2c77dc81f1df53df63ec87889ef725642644f798cfe082c083825a9eef21647bac7551c9907ee0fe81fb1a363dd41c2858b0b46164c274802d06da1b1c6db84e30092350c7bb81bf02053dde0fe81fb1eea162c2d1859309d21b1c68d836d005a0e1462f8db709c601242c883530ee60ccc1e883791eee0ae47bc8f689b6f13a44b28d971276270c2648db709893de624381e71686055c256801505f20aca7bbc1fb1eea317c0fe8d1b070a162c2d1859309d20d4c3b9833307a20de4016836d0d8e3de47b4806b0092138c4b28d9711aa24ec4e1809b099236de6db850710823dda7bccb1f0c6a079a58fc487163e2d0c17f84ac87af0aec1eb4f7583f61dcc0fe8593005a346c1b686c7009616a47ba84e909c625946cb893b138604ac26284c90a0e1a2c6db8d011eef20f47574f7583f6162a7b9c9c7129e112a195c03f097216320fdc1fd0656317c0fd85a31ede3d2a7b8cd990e813dbe363802d0d5a13a426489591c2226ec2718741008a0124025836d1ebb08140c0432b865616227a9c8390f51323610383851eb9298e00d8180865707ec0fe86ad06563da433f804900d600b43b58a630a4e3d4c2d085f70fb23db42838ef30ac6159440f883b0e8a1d9c3b081130f0620144d782931332323416987229edb1ab401684cb12c212fc46e89b50f121e0c1f783f101353d4e356876b0d8e13944b28d971276270c7a98f6b8f5e1ea41b68839107621042508207078e11f2531c7550cfe1ab40fe8a631e7207f27b4cd43020536ce33f81fd005a36ca7b2c7db1072326a76dc2e5056d3a060ab83371e050cae76d81fb03fa0cac33f806b0b52012c3b586c71d023d94531c6ad005a158c2b5850701ea298c3b583ed07e63c0a7b3c95713793c0e35684cb1c821e2a740c67f0d5a07f4016876b0d8e3a0429384e512ca365c49d89c31e06132a76dc1fb065607f433f806b0b52012c356802d0ed61b1c76d8f391ecb1d542938d011b32139279cc02d0ac615ac28380f51e0f3d8c04a4edb8cfe07f4035876b0d8e0f1c740852709ca25946fd8d9711aa26744e18edb1e07141c77987db1df320ec3d44edb8136025415c80f5056215ac7ac82d10e8a20ec3914e81878e0b943aa873d056215ac36481131db5) (ReplayFast.packedGroup 6 0x41c0f88487088d22d641f88c68e8f350c19d876d1a8a0b8c15c82b7076a09cc3228df312721c441fe83f51036207c242867d109a22d2388c1b9037e3de22d8c5ad0b62187a2d5c6c504ce16a45dd89331ba6365c34d89bd11d61c5c73d44ed9e9600b435686c500b6049419d876d09d23ee47d3895912c212fc7088df3128626d453687890f161f643f0881b067a3da43b181bf09d626a41db848706da09cc1fa800b0572138c38285a10d3a1a7c55244eb829a350c171848b842603ca19ec04b0b4a138a143cbbb002224d2132c0f50acd07de7b18932824b016c1338d650d8a1c4403580491fa2149c57a8f4b0d5a00b477d8ee511c623944738dfb12b624c47288fc71296268c53684e509d613b42d08fd91f0a3e1c41f87230e8a08cc092836d063202cc1ec80551b4e07b4177844d05f61234448867f154504963a3883f0b4204943b6826503ee006c36d81ed08a2113c18a8887111a1e120fbc83f0eda1d3c7a8831f08a2122c19e81f7050e24a42d54f858eda0dc442087ab0fb21f6c7c24fd987760ac415a801b1f153b9603580c901ea03e433f8ee49f1702cc23886da9df71ab45a2c4e9171d2bd6293804900d6099c0918f4b005a3f1c45e88e312b23e3c0648fa70cfe03d477247119aca364c6a18d45056a0f147c58efb029a0cac0168f690e2216d405986db1f0e0e0472d8215107e12344328cc7195a135465e47118d5a049c6b282b5078a351c02d874f0d8a31343b6826709d23e9c4ac8df3128a0a14388836d168a20fc246844d03da0602388cd470e9e1b14192800b171e1c5c3888f5108a21234116876315e93bee7c58d651a860acc16f8d451a8e016c3a78d930eda048c1b783251266374c25f89471e9600b47d38efb0ec6329c6508f590fe219f435786b9020a22ec25182a49f4f1ab47964f8b9aca350c15982df1a8a351c02d874f1b261b143b683711fae0534195802d020638ec7c58033007a273c3b18ca7194219f43578bfd854a200425188ba939f2ff47b985a1139d3e2e0938d431aca35143a7858d1f4e1a846534e3b8d5a13a47c58e3b09910cae093832a9faf0dc436281230b52340471883249fab05cc6ea83249fa718c42ca4fd185a20b4c1dd82b09f9f1f845284203840606da7e6cc4f09a53f2e0878fbb032207bc4718df102d53f260c8816a9f8f00b44614fc5993a01b40a6821301d53f0e2d487ae9f8316840c34e4f993a393a7dfc5b5030d3ef62da81ed07b13eee07a810f03de03121aac12706aa055a268cc9d09a13ee636386ad0b461f7427489a10f113ede04b80930a0e06fc33f85629f6b16841ec4fb39e163ec640f8faf8d5a0cec3b6878b135e26d46f984bf18b613227d6c1f301892c764998d9709c501ce0398b1c839b07340ef861e846703d407c82329f571eac7d4c9bd12ae1e225fec7db107a1ebc4e3894f17fa1122747c7db1d1d3e9e1b8876d0fb620f43d589bd138e374c4a7831f08920cdc24689749f4b211c44e4f738fb620f42468f730f553e8e4b688e901913dde1c985b501660f64022814d0a4e353a6ddc6cd1eed28d62d08dba83fb1b3472685b5024e060c05981ed06da1eec51a85f7129619fc47281fc9f4301f430f4f9f98be1dcc1a9886a9f3b045434187650ad514d662f85349f370e1419a4f998fba1dac1998335066e0db43c48f670e813e5e46f88d29f2b01ec03e889c87b7113c1ed84509f271b0c3b587db103e20ec3c28f670f513e463be86a89f1f07bc0fec0f90189016e02d8c5f18ca07f43b9886a9f1b0db46cf4f8b8b461d027c4cf6f0f653e064b28f7f9276132a7b7c9c31ec712fc2654f3985a20ada791cc6518be3c8a0fec05b18ca317c0fe8f2398ea21aa78ac033020a01340334efb907e07ec2248451192219fc763c48503da097251ace4d0e7a20e4168845083fb3d2c363805b03fa317c01686ad146a168c3ee8f6f09d23b1c264819112b2258449d88071c2226ec46e897d09c620bc2eb8009108208d411d875514de25e251ac6ad0ed61b1c02d8c6503fa317c1de8d651b3e0ccc15a82b106da1a7c03480151a860b440248ca70fb628d44038b7b107a03e40f987ab018a36ce47489c6946b016c62f8c65077a0ccc34f86c71aca0ad46a18ca705620b440348d9f06da16a43d789c3138e365c25f894f11d6149c1728a35107a2efa653c7630581201e1c2880697fb1144242848d03da324433f825c977f07c4246844e946b1d540fe802d0cfe36cc79c8091099507ee0f8848d0895016e0fd805b1a360e1c1c6859306a63cac2c585a509d22efc2448a3519be28cc6538eb1095e149c6c94a3589121f243e587bf19d628dc50d8a3b10ea12bc1838a34977f1ad43f4860b905210da02dc05b1e9503463668d2080b7182c62f81fb18ea016c1c68331066e34dc0fe802d0d5a13a426484bf136a0f441e98bbf0fc203425dfc02d099225647088f0b14da05345a2c0b30b7216dc76b87630c3e19dc28c85628c1707ec02d838d0b6a0f6469b8f2b18ea3e1c40f8dd107a612245d48b450c1632aa5a2c4b104a62d125d4c633106d016e0fd81fd0096016c2d286bd1e952d6e09687428d7b00b435684e90992256425f8e11136a138c34886c51e161f84791405b80b61622119c67f0ad5016e0fd8f3503fa016c0df8b5b0d7a07f402d81bf0cfe06e40fd8f351e56)) (q (ReplayFast.packedGroup 6 0x1d541f583711b6d0fae1728e730e7e1f7c7a943e9824a164c2d186c709d2326c02484e312ca1ad46cb89c300b600b4035896d1f7223a446a876f1132149c7ee8ef91a9e20a45dc8fe719c6128465283dd07d20fac6458bfb01260a9c05d8c2099371b1c2d1805b0ede04942c984e9005a22647f78ff1029a350c275812d056e0edc1b880f30bfa205c7d98f8119353fc6363876f04ce048c1b9804b067a25946e98643064a01a41da83b71db53fbe2d1805b024a164c27488991fde13ac7eec6c70ede0edc1b88fdc9fdf1b1c3b784e902460dcc19e89651b2e350c6e989c3064a34046bd4fed903622ea7f5c51905053fa63b78047050d3f9e035802d037e03e43b189789fcb124433180f904853f8e10381809d3701ac0df8e9a9df31f7c77c4899824a22642c54e679a860eec7334fdf80d606e464880f901293ee61338123008e233a44cc1250d6a20cc6b2870b0a36049435a88331aca1c2c283870506ba164c01684e91fbe1dc469e8d3f0fb213144ac893b1c22276444c8a6d0ea922663a28d651a863514159812d0d8a20fc19e81031f72123444c4fdf824a164c274802d0d6a20cc6b2870b0a0e016c2d186c71fbe012427189651fc324ec2624fdf8d8e1dbc6a18d4505661d3c1b8812d1fbb21047edc7b31f67270c4de8d971ba63eca73ec6cd072639f27ecc4bf098a3f562838e1a9f73198c08180151d01210e0a683931085381e0a681270726381a7dbc6630bad3ece192800b09c511fe168847e9f5b01b401b816f02e606440f68157020200740754f858b4a011c0918267005a13bc48388c71b753e063ef87ae884f0ed42134f7990ae3932783c0f91e0d3d9646c80949eab20041524f3180d603e47d64e81824e25d267ac3bb1db5231e09188c695eb1684272427b85a20afa0fec02d099507de03588bc824b016c092827b03ee00dc3238dc500e20b9415a81fd15ea1b3428d875501621c24726880f14e9316e1d684ae95eb0b9c3568371121a146c77941fd85ce0cec3b684e91f723eca0fbc05b04f60cec0928af500921db40358f4b005a33d40fb8f0b0d9a36ec40f83b718b6049c3aa82331c9a25fc42981fd0026006c5d48e8105723edc7aa8d849d031db415a870914ea141c74041f780b61db4092827b06763d2c0168cf50d5a2bd40358755046607dc3ed8f3114a20ae44da88d91f6d07de3b6833b005a33d43568ef30a0e3d040fb89929e830b947394f3186761db440f87db0f0a26bc6f9899305ca0ac439e873f102e1a745d48704850f099c091828699eb3ee47d38f0b097e207c3f089b50f0d2a8e4ab878684f72a8c6b28c4d024a3cc413d86cd1dae1d54726885710a6227213dcf311aca31340928ed70eaa09ec65380e3109e3e9213dcf3100b6049457a85890d5a1b1c3aa82331dae35945908371005a33d403580490eda099c3ed883d0f56270c4de88d9097e13bc6e9895704f606e47a0831f066e2b3c00a85850af20ad426583c30a0e19bc2b14f418eda0c543c44f3180b6049457a806b1aca2c84024876d04ce3d2c356802d1f4e256425f8945117a26d43aa8f271e161b343f08e4d12fe1e243c18839066e0c4418a881b089212142468c9108513c9e36383711c7533d60928d6516422a8c62dc05b024a2bd40fa81230092099c0358c5b0b1200b47e3864311c61d54481823313a20314366897e96430eec5904c5b80b6049457a806b024601241338f4b005a233c4b08fa695eb350c09682b3056e0ae46b283b515ea13ac0a680f30bfa205c3aa873e95eb0cec3b6812304e637cc6e98939137a2bd436385a906e639ec7b287ae95eb3c2c6c28cf4935b07d47ea412580b61db409280370c8e371403882e705a20ad41da86c515ea0cec79380490a4e316c7988f791e8226b41b683710b6a146c05980ad00aa04441774f4180b6049417386c515ea3c9c293804918b63d027bcc05b024a0b9c3628af51e4e01242938c5b0eda00dc6e280710c8e0b4415a83b506763cc4356846b08ca0f642d085b51f2613944b2896d1ba623a4139800d019203d47ac4f31824609cc499851b11ca02b407a810f03de032a62dc4e91df6138459b8c5a9e4f04947984e69867a2cdc6b44af5824a2a8e0388f26918f07d41b781728b57046409384ed86de0c92092c05b024a0cec3628f4b0d5a00b427685ab118e01ac024852715ea207c55185b51cd20b4c1db8489107e3ddc0f683d906da38f46ac89a89eef033c7b1ce37089939a62da806b07263ddc0598d1d11c2006c0df80f909222354495809307f20ae47344aa3903e0cec3b687db15461e146f2899295eb3d2c35686c5118e149c024806b09da049402d876d1de619f42838af51e4b13942d085f71bd31f647b64af5805a3e02551c81f10763e4c3ed85a10f0a26bc4dd88df0f56353c6f448c789da16ac7a5805b024a0cec0a68f6909d606fc24383b7118e16d436d8f87016607b440f883f06da112c1fc892b128d231e362899306e2374c79289bd0b423e122d5c4ed1e9600b435686c500b6049419d876d04ce048c02585ab118e01ac29388bd119e190c4d7896d11c2139460185a10cfe17dc7c389298fb22942463c05b0eda049419d8f4b0d5a16ac025812309da1b14133874706de0edc6b489331be6374c6cb869b1272251c4638d470e320ae42728d850b423e1a463c8b51eb2) (q (ReplayFast.packedGroup 6 0xcfc3a78bc90295352e00b805b03262d646a588f7123e091e123824101ea07b47cd4d4b828a051c08f838d0fcd2f265b082728bb7088c2ed8f68946b0dc45e448998ee63fc22edce670446016c35b8f470a2a00542ed8ff68f6328d43d545db80b6064c2d18b59194e210436288990fbe176c4bd89bb0f521ec43b48ff496b3198433187630ac5088e5ac8d4b0b4a399c02d82e71e8e145400b8ffd020e088a7fec02b009607c40c681bb1ffa05a2800c3bf06693ffe01d8fcc9ffb0db41b78c751ff70ef419a4ff987860ada6a5c04b1cce016c17386b71e8e14546538ff9020e15947cd86610cfe07b40c78d4b1c3a25ec6b285db0e161f844194ff9805606ec6c68b571613046c5844b599cce0dd402d82e71e8e145400a8b591fef3bcc2c387db1aa2272a5acc05b005616a4025818f04fa2d646e781bb138a1ec45504ff586da0dc47f74ff38572351a7f8c34d10d522663ee88989fdf04c41a683309fd7146c3b187089b1b046c6c64fe7877228c2550c683020e2a827edc69d0ec614543814e8d870e0ee47464fc9805e2f2215fc2e3057d3ede1dc834d1f5b1dcc1994f9d872616d468e4f9b802600540754c2189d230827c2c3b918ea28c2777c1930b6a0f62746cc75066939ce2d085a50fa21fdc3fa82a49c9f0ee463a832e99f316840c14ca58e7a1a743834c8b8fb61dac3d44c558a0e0252610c67f04c12fee08180151e8d2ee608d804b09dd28f610983d8913322644174a3182623e6a507c06d020203aa466c7450e0922664e288cd0bb51ce6507859287d3082c777405b87d2016c092c1d11b8a315202dc1250b26283c44c873900b63c2c248812507ce12c46dd4a0f89d2162a258c4b1053212ca1f3ca1b1d61016e092858b07d200dc44c81250b26016c51e812709d20f9c1db8a0f05a6149c6108a31191601c467c82a700aa0bbc17d82f90152329424381d0941f226402d83e7076e04942c98739147a13a409383e9006e01b40a68e730206327407680eb042a2ee4507836d00a2121c25d84bd142a286c5f182f9102e12cc57f4a0f890e014450d8a0f05f20e042564bb99c9e0a9c50a8cf887cf04942c984e91772149c1f48899024a0b0c4e68f8107ce322c6108b5308a607442488ca4977328f41f48fc4947b0fa444c81250b26016c5dc83b706de13a436285a500960cf44b2896d1ba6242c4638a3c9773016c09183e9024a164c5dc84e90a4e29b44b6890b167e07445a983e787d2226416189cd191630846e2845317f60f9c6524bb980b6048c1f481250b2613a436285a500960cf44b6890b17723274719c2e301dd28f6091831d02de0cdc0c881d11f591ce609287390b151f5e3b78fd68e73016c3b783e9113204942c985a30fae0edc1b88e33147a13a402486c711823ecc2718839107a1ebc4b287d91ba60c7c19b86b510521ce4351879c935b048c02389ac947b0dc41db876f006e1b0c42082d30f6626f44e38dd3129e16ac18f8d39066e28f2719c05b0fae0dc444c83b70b461dbc1f48037024a164c3638e330f6620e442084e91cae049c5ad8e738d4a0142719c1250b26016c2748fb28faf168c02d876f07d200dc09285931c6639cc3eb812709d2012436384e31c22365c4bd89c305ca3d043ef87a910721cfc3a187570d4a1b3c324804f11e20d640ab8fb703a11f5e739889900b60fa471988a10b461dbc0918373008e0c9449a8dd31b9e26f43eb810f02b61f7c36387ae9ce738cc092859309d239ca719c05b07d204942c98e8d09d2149c7198f818d6a146c7a9c7631d053a36361805b07d204942c98fc509d20b0c72b4e739132016c1f488a100da1b1c1768e57029a122a72bc37316390fa609283e90b15366e03d8211079a34b26c8ce8b1fd6187a671c4e51b321ea2670cd9b09c931c607a822298870dc43b78123009616a419289351ba6373c4de8f211cf6041c41e815a963b1dbc091804b0b522c741924927890e06fc42083b710ce12cc5a88c89035e29d430481e691831dbc7ed43e99132016c1f489271b760edc36688c100d604943b8859309d23a4c78586251f0a122400f8a1514361d5439e8e4d05b2214c25785fd07020602493c8c1024a0fa43b8859309d222642938a310c4a1b4449382d318420bbc4d982f9083e1224652492787d204942c984e91182149c518877114da259431286cb0da21ad402d826700d600b40248643023225b47dc88e911aa22641c98d4f18e20c641888c8b18860f341af835907b20604493804f1fce3e74152492794621dc431285b90b6e1ef43e28ce119ca21b46718ed71d1523061f481251132016c46089269953053474649278d9a1dc46a18dbb025a0adc3a188530bfa03cc00f8624918323040a68127024a0fa43b8859309d2226435a89270fd220a43ce815502a63da429481bf13d1249e6c988c109d60fa4092859309d22264244883f124e06fc33184b3168632a4656862f1937193c2e14927829a049c1028e5691831b14092859309d200b444c805b067a25944b68dd31276242c49388c11b221322460cd93024a1ad402585a500b6048c6a183e90ee222641718d45057a2ee407980ef003e013402986250d96230415287e910520d643ce48c181ea041c0df81910cc623025dcc1ed1f92082a1f4c1250b2613a4016805b0ede168c3638c9b0092138c6cb89c307d2) (ReplayFast.packedGroup 6 0x3f82807c92111f23632789c94f12c10e0e34a838282e306340b84bf982621dcc21b83310dbe1e7a2bdc57b17f138ce1ba8d7b8b461eb24edc13106611e3608f82b5076a210480283711ba6251c7a84681831e1a02217c3fd085e0ffa1f4c9db00b602e41a081071542207c5fd802f0d5a0fa4507851b0236159433f87e1031e1e340a48bc191a226e21f4c9db17f61ab405c8aa1103e041c02d834103822f041f48f1300ee12244b0894307fd2f060e0802f103e041c1a08e330912403c6a18d7b02060ae408d83ff1782052a719c20b1c652fee55081070172016c1738bfb0a2a3d1c0e085651f3619fc129824d0416063c2448abea0571b1c80d84e2a04b23ec0a54f61805624f449f88f911b2052c786c00d01253a860f581e89c5b0eb41b54da591ea052a6bdcd43056a0ed40e0802b07f224e449e894511f2052c08c811b029a08140c0836d071a21047a84d778296046c6bb4b59857235124eec62f03c9276e4ed875513ba327478649dd817235ec4ed8ff700b640ac356802f090e2d640de8341201e2cc440f8f0b13ba3bcc7ac850701ea132c4b08d43025a237471682b296631ab41fc893d0e9239447d3878b0f1a1da43b587d90d9a0e3475049db80b640ac35680b91af6121c1a086c516623274392851b0aca159c33087450ec620fc40f889713ae276c4cc8e510e3e1a543c54b3180b640ac356802f017235ec5ac814d037a0d048078d431b2604c48128b311ec2206c40f87630e06141c265896111ba23446d24f6180b600bc24381bd07fe40b47b0893c9663016c05c8b59029a35ec81581bd1a86364c8078131204a0ae4598881b103e1d8c382502583c2121c0de83410d421ae40138043053e0dac2568b2e9663016c6bd80b9037a40ac8078341090e350c15c82b507a60ed40f086ad005e2d641fc893d0e9239442658fa709921e2c283808d1de61dac59884b109aa4092815cd7b16b2053405c805b037a0b9c35b85151e8e00ac00a8bc920561d5480485630e0604b44b38fef0e7e0f4c10a821f113d40ae02d834120560ae4816881b103e40be3b18702a05b016c0158487037a0ffc49e893f125623e446c89d90296051c006819301263bcc07a823b107e159c3a28896a0571c2c15a8707102618cc41b87629ff7205c2fe4b31890e2cc45a38a59060a0eb42564d7b96b213aa6bbc14b0232047c7104b598172016c0de8341023606346bd802f0d5a050c47d88f7097e247c26585071aee121c0f88b589aef35dc6254d7b9aee016c05c834100b6063408d80b9037a0b9c625802b090e07c40a188f7123e08f412080f50cc214542b249b789fa26dc3c54d7780b6063408d80b9037a0d043b68ffb1af600bc0a188f51be6350c6bb4d7b80b63fec3b680b90682358608d82e71e8e358400a88f51be635de6bd82729777063408d8bbb06e624d46bb8dcf000205ba796c02f1e5940a6274833ca04f30a42d087989e27016c0178fa7099619fc7895025891a40942cd85b4a04b20fc663822710c93b2e76580aea047046c02588bc9613012c5844daf805e1ab45c78daf172540863c4901f8fb217da80ec10502121e7a7b0c5071ec102e605c8c3a93bb016c01784e90fba168c7d3819313b9406e2d4814d0262081467c501980f22fd2433c8670c1e21825aac63516a9405e70584468faf1f5c226501383da07c40a680ea9b1316d47c347d79b121c7a1abc36d06de3a82070c3570f3902e607080b90a360e6a111c64f10c9038605c88330d6a1f5c02d811f044600bc7338d431aca1d3c159870b0e0a0b4409685070e8a1b1480980e1202e24cc4b884bf09961a2438f883f1541405e02d8223005e047c05c87d70d6a20cc6a18e670e9e3594385850720260384159812d0d8a1c143a282d10ee2405c34a810315420dbc41f831d0e3e0cdc4ce879d1be209f43f6501780b6088c017811f01721f5c35a88331a86399c3a78d650e16141c80980e1064a0dbc081501390661ad43b8811f005e23d447d8df3097e404c3f6879d066e09cc34584caa02b008c75840e18ee206ec0a281930fda03823ebc0b900b6399c80a8d431aca1d3c159812d0fae040a80ac8330d6a0dc408f8d431aca1d3c1598705200a04b46e98841128e3d442468762a02700bc2748fd88173016c1118e670d5a1db419f80b9146b01b408f82cf146a40463a78272946b00bc4998935097e13f4265814b0a0e06e464e80ae8173016c1118e67146a403c0dd90110b3616d405c50118d5a099c017836f11fe24cc25f8bb90106132a807c02f1a862f2251ac76d0446016c0178e670d8e0dc451a88ff0376374c4de8e8f15411a063408262a01b20f43ef87aca017241c13e500989721adc0684a0f829a08145074223844636c2803c1310e3540163b783710649400e2da89aa9ffb064c0a445718ade15c27fdc04b048d3fde1da89679a86259a7facd5906493fc63648f369fdf350c09680f29bab00544e5424786de30a46ea88fe8447091c1118f689ce31dc41c68fee9a972114425861e96b3090411e866101ea15922edc38d18ea04c47fd42478bb6088c733805b05ce1adc01581bb1a961dc42c381931e8e145400b8ca716b21234123892111f205140a3811f1ce1352e02d82e7037600ac35b85db044605347338f470a2a005c00a8ca7091a352c2da8bc9071a061a5e4c11f0eda)))) (q (q (ReplayFast.packedGroup 6 0x1e22760c05b037613a45a9863500fe185c2cb4dc39b860b9a5afc06b0056149c02486c504ce047c63888bd12ca23d427284e1038200ac2e58145028e046408f8b5e9b87010c04c8dc31d9603e47604ecb9b8640ec02d81c10086149c04c8a5903c23b0610385151e8e159c0098017006a01043b387611dbd3966035802b009203246ef88e3023e37ec1c28fb509c9370e81d80430a4e012436280991b86259447084e51a9e3d1c009801719f1370e07a805b0382010c035802b11aa31c404983c71e8e0ae400a82b498e3099c08f864296cb371474b4475859e11d24a9c68304c11bd61e3833708d1026637a805b12a600bc08d8043139a146c5b28c43013201a46e382b5076a0f1c19c903f18e223d471f81711e8531c64cc8df304e61a54348876d0e421ad4629c7451d05310e6e28ec08133146c02189cd00b600bc023811b117a230c47a891d11c63eec2b385650ec6198404c867f037a06340f78491048102665dd81b901312d9637a82cf1c5e1bd41678ec10a36010c4e6805b12a600bc023811b117a230c47a88e31f763b2a37ac04300b6046c0238953005e310c0e0806b207e39643628dc30cfe1bd42b280f516ca1a5c13389eb1e120f1c16882b1056e18d41f24b6580d600bc023811b1f8e22f432188e311ea259406384e502c2051237ac953008601ac81f8dc30d8a016c621811b008e070428c86f504ce27ac1e381e918e22d8e63a8c528deb1464283805b008639640358dc30cfe0704017804702363f1c32188d712ca025404d84e501ea08cc15c85a91eb21bd47508b6316ce207c44187ed16c9370e6e1805a98e3010c02d802f038201ac28390430e9231c47e35043808601ac46b899d012a026c07a823305723d643a282b11076410616887229cb3070403580470236078460189eb1f8e238a638c68d0995310e81f804300d6016c4a9802f008e046c63884991cb219fc1dd8d65056a3f4401086c51886238c06780c903da03d41304e59a07e010c035805b12a6370e017811b09d228bc72c4c71a07e010c035805b12a600bc023811b180635944718da31f8e00843498c4296bf0f1c7d64b5780d600ac02381bb01f23e3c7cb809492a7010c023805b05ce14547a3802b00d6005481d81c118f623d447d88df11b240fc4a98c0305a22d7c15b82b9078e024c6e18c7092a7010c035805b0056011c08d8f8f019203d42b385650e8a19fc5ab869712a540fe2938042a07b0db41b98dcc98f7046c63d503b9e8e005481cc3bb0e99254e021804700b6046c2d286c512a53c2602185650ac603d43a28f089f5b0cdc1a08fac96af25c427786930e4105ae08d814316ae05aa6e1c2670236370c80ec8bd11e93c3e1b683349e1303246ef88e70d26268c3904ec184ce3ace0388f089c5f01a46d14e0d9b4601a46efc0c91b83230c4714da387760ad263dcc7b1ab30d040a54c439bf6230c47582670b523a325fdc11b1b81122e0a682ed09152eee017811b031e05125a4d02916e23cb24f7c11b067235d41c149ed86721dbc5dd44cd889e11341b683b506690fa619c83b707e90e0e08d83391c5d0a061b7831c847b012c1ba8eb28173047c19c83b704e5010e05c805b0086070411e404380863c3a11ec0430eaa0fa405c805b1a86364c09689670e7e0acc39e8817057a1a8c36786c9047a0a040a68fef01da17f4082901d0262324c198428180b602e41f4823d00861d54096873d0d46259c39f88171072311436383b5005640646218383020e2fec140856a87070dd424381f11c1a2c4211ec4cd09d5010e05c805b008606e40e08c9d0a360262021c0b900b608f40a6804300da327428d8a0f01d6159410789dd013337140574043847a0fa435a80b900b600ac6a184eb1b26040c24383830ec620a420f828305720af4283851500863d642b59013032619841208921124623e446c8da30289010e6a1810303c213ac24380f5020a010c04c88d311b237cc4a2893f13da1dc43f4809d1bbe1e724f6c4eb090e21045a18773026216344f789e713da1c5425683ad1d592d0e08f83b720090e0e05c805b047a350c08181e109d6121c6c983e9107e12cc1c18b43168e279c5a88ceb09aa1f145a443839082121c259886716a108f61f480b900b608f464e851b0a3e37140578565131207ac0f2824d1f3508f602d811b0d8a00ac11e810717f60e0c37c867f031e40a4550c5c502891be62b286f90ad50e0e02d80b907d2133411e8aa1107e2fec083802b1a861b1480c8d47056a0ed41c187711ab20f441e982810aca1464760818f0fda16c42fb42818cf20a02760c77100b6046c2838519050215ac3a2814511ea23ec4cc84bf0e3e1a2426542818cfe19cc8148d410501356619c836f1ad22c766ac88b4870720fc05c8489020e1b141ba85a9163a22d42748949129619fc4ad89710ad61ecc3a28382847b016c05c83e9099a00ac6c98d43090e06340f881e1201e090411e866101ea15942b587630df220fc25982b516a22c5432e8ec0899b00ac6258ed505c62d641da895d041613324aec339031a05c447a88f91c3a24f475a83f507fa1214248881b0ec61fa44ae5037838206f45075035825a191a815c01f1d612c76025805b02361b1c1ba85a9163a40ac41e896d1216253c0b98eff089140ce46b8749098940c631a81e4a05b07ac0f24fe18a0e) (q (ReplayFast.packedGroup 6 0x356e1038d5a9beb16ec3de4d798bae394c2624d2b855a009a68fc4a71922097a678c2a505960d6c1384cdf80fa1412379c6f30d51314e1718d94972312f42de4b3f80d62c4e0158c7096070dbc4d44b018d8e012c1ba84e31b321eb256ec36d03da057c1ec42db8eba1b3442c82da958b1dac42087a892ef13a42c9482b8d8a13923bfc6c719c104e6173813909e117661da83b71401135e3668aa4899f09a47164139804200ec76182e7099e15cc2ec8127193a20ac3bf85990c0618ac01d8021016204bc093813102720cfc08781f30326086c4bb84d7158925de0f9833f12ee2e445898663037a329a4bbc29306d20b3a415c10f193a0b9c267813910561764098876f02720dc464e812705ce139c2d186c70092138c4b28dd31a3d20ae0f980f509ce12e43b88eb714da37f4415496991fe1db419f843b04e5176664e81190bb20b9a415c5270f470b4c06545d989ce151c08785a503222cfc4838e1d1b2e25ec5368ced0bb2198c785477f8ae625dc0a746d78a66010a28bc8f911c514463f88aa489171a7c34e900283570ed4500413985ce04e427841759942126c2104139827205d4010827b0356053c36c41ab8ae61dfa09cc57302ea00ec2c9827b004204e40d586d688730dcc3b787ae846f327407541778da22a920bac2e709ce05d411b81770b0e10e424589331b2e168c415448b82ee00ec0988175046e1dbc17381270042046424582cf015a157c4e4448b86723b3a21cc1770b0e0b9c0988175046e1dbc09380210232168c24589651ba610e467a417785ce05dc278448b89ce290c676848a82ef04cc093803b0042166431a86d682eb145c28886c302621dbc0bb81750b420b9c2738133024e00ec4158e111b2e25ec4e184cf0bca16ec3258ef90caa194c7e2852712d2064c6958b0315ba1e8c58049698942043c130485d85a21c9a415c6c514da13742908fc48a231adc093813305ce16d42dc885d097204bc35487c5105616644b485110c3e0f3c745881890bb1a7c3b88599105718d43198021007602ac2af87028a2f0b9c0998127004200ec28b85b510b21b344158cdf0ee120ae28b86cd024e04c425c885d12ca255c41586a890bb145c17385a109ce290c6dd482b8d561a7c35d8e7d0fb21f9228bc2e70bca0b9c629897b02621dbc2d084e70266049c01081190b76180c42e864b0ca616642458ced12ca374c21c8517032617743ef849b10561d6470b451783ae145a21cc3390871314e70881750b420b9c2738133003a13c462986c10b76138c32980491fdd314e17384f109ce04cc70885a10b761b1c271885d0ca601245ad42858d8e0a1211bc2e70266049c098802102320e4c01d84e7047207b4109820718a608dc36688591bde1dc42f98cdf8b3218d4055855f0a8e393211bc7d90092139c2938a6d12ca25b470888f711d225ec66f819d0fd2064c19f8ffd028e17840018237018d337e27384f1032637d2629c3930fa220e442c852714da37ec4ce89cd0d6e310e6298722973f1b145368d790e4d233e1338123119d2dc62938a6d16bf35e43914233808601ac02d802b0a4e012405b82d304ce047c6388ddf13362a641194b53877a360a5a2c97115331d143914a2f85de369a4f5c899077a1ab47cc478180d2272a37cc2a50f3e0d0c198456596e229b205bc6f9016e09ee6e28eb2816f1be46218043139a09ec02d8dc3005e149c02486c50132047c19c82c30f0227ac5178565040e3e743b782731266365c27784e1016e30843238453173d159602185271b8609ec37c89cd0586016c19c878113d6310c01780490d8a146c2b285670cea1d1454c8dc7205a02ba54cc11f18e213bc4cd89330e421a541394a2f953229f4545845308d63d645468491184127ae02d811f188600bc021804901ea377c0348dc70c8e0ad41e68453021e016c0de851b1de612448188b468f03047c29380490d8a13a43c08a6d0d1625946e982728f0300bc5a2427b8df227ac02186f9059e38bc6218781145e09ec02d8dc3005e149c02486c5023e31c445e896511c223d427080cf09d2146c2b280af0cfe06e411581448f031be46e1804301321e0402d4a2f80861be46e1809900b603d43c049eb877228023c0c27b005e149c02482cf188638340068119023e3edc35687808df3016c04c89eb040e33c45178b530cfe159412d863903d206bc0d686f905692d4e02d8a2f0382370c021852709d22d7c66f8b5316c6396631a81e8945f33c404c89eb040e010c035805b1b8600bc2938049093230845368a2f12ca190c63881190fa63eda678c09913d6081c021806b00b6370c017852700921b1407a8e5903823b7c09883851a3a06042d0868509ca0ae467889649dbf070401782671e113b063b98dd09cb303d404c89eb040e010c02d83bb0a4e1b146b28fd1056a396400d802104ce3d3266fc05b09d2168c66f856f0b76180c2cb4b679aca3f424f5c0430a4e370c760805b037601ac02480991dbe07844f58f431ba21dcc3be859d0a3218cc779881f16cd3d0e0178f09823e0ce46d2c8bd1b493b7e04c8f091dbe04c47db4edf808603e402d8dc3005e3594293806b00923b7a784c04301f2016c6e1802f1aca149c035804901321ab43c08edf84ce047c7e88dde8f03149c0248fe702620e147c2869f0ed22e547e88ca701921f6c3c04ecb9ca2) (ReplayFast.packedGroup 6 0x7cc33e848d00e62414098821d007206dc1df80a1837a12c458a4039836a359c01c8265014e028400a8073120a19fc024867d03e61234098818706da0e3405a883d15f61f344a588e50ac213545b48b0504622aaa2b0cf39019d00e6018803900e6241409882650cfe19f42f484f70a86156c0c381830f3e0e3405a82f70e7d04ee0398905026219bc33f813b0bd215740c1821b035201bc055413b80e6241410e8b17026219bc33f85f11ace061c0c18389043601bc09d81a9036a009c3b980ab06661a943508561021a04443768c92962f04c4337867f097200ec0138d6700de2c5a482c90504c904e66278138920b087408f8267057219fc024867d120a0b3c6e38491037a228419c823f19e725041fa4b17830e060c10d838495b31dcc2da87ed071a135a2ecc5d915c12ade3be859c943313c47ff45d9876a3a5a132c6750cfe087403980490cfa241428d8755005e1c1c38486ab0d3a1a7c35a881b0bb228643c08264943320dc4098e9684cb04c40248fe7091a07cc50c8ab7099a25244a5874911ca293c06780c509ce14841324ab7907220f42da8f488bb3099c08f8ae1067e1db42ec88a10f1638bc56c4aa98d8e29ae3b58e8e949f00bc2aa49258aba152c02d491387ea0fe4486c2b912251e9e24881f3043612c453343cb88e611dc1ec42298d3a1cf210ec67f0b1201cc024867d0cc218ac2f785f11ace162c2bc805b0d5a19bc290852b0a9214f42a5821d01f208a4730889d079612447ac878f90b238a21e5cd65189908a607c806b0a421ab43ed876b149e0c34114881b05e508a63c18ab7135e209c46f81cd018e08a452f430d837e207c52f8ab7124a079a10ec05b0a9614f429086610fc63a8c73086c70fb61dac3c189af12ae38444ec84e5024e08740ed82cf015d08763ed8491112a20f43d3890d02db0e141e540738f1e16243c78aa9009201cc3c789ed1b2e270c4b6890b11d225944ab867f03de19d43378a6b0cfa14842a1853d0a961b1c2d48cf518be05b41b68375061a0f2c3ed86ad0fc63a8c3be8d5e82db07bc6b1816d018e08c410e8cf30cfa17c46b3858b0fb62f2a10ec1ef006e02ac0378d67043a2c5a67ac12306e605ca57bce1113d92aa62f7805a94d72bdc035878f00e6012433e8cf511d219fc0f780f918063e3c29082d100b617a42fa855d0ab616a439f8aa914d602d43ed8d1a99eb1e3c039804912da27b25a0c3371d7e31924f6cc0b13da016a57bc02d00d601cc024826702460dcc27789070cfe07bc2d4817293db139c1ab49058bde0b9a3c7c78f00e619842d489050cfd225e1da900507791e3e08d80730f1e225c6f889d0912f01cc1ba81f50cfa20f44a487cd0912286422885d91bc51f36227844b05a20ed46ee478f80e616a40388cf5177a27b433f45558d5a13221abc6c70b52138a11fc02f002101ce36680730fda1dc411f88591e8508fe039858b0cfe078c33e848d047e01cc3b887ed03de19d43668661031a15541ab87cd1c3a37c448e894915ee06f43c7844f10721f3c59a905a8f1f0d343b8836d0f1d1f365a08c230b420db426b435783de1b341ab85d9202e308a2aac48d05a2286425881bd162a1b840f2423f80e61dc43f6867f03de1b3433e866101f2359c3e684d710b20db4246858b031a383c61140738cfe07bc33a866f0d9a012433e8661047e20e442c8853091a078c03980f90aaa09147888247201e4144168889703f60ed47ca82b6912f12344a5894511ca275c60188970a421d144bf50519e6238dc5df500f86da0dbc1a54f119036207c3aa82f296af317c2664245805606340dd900f0489155628385550a7a153c4bf8b5700b501ce33f823f10b2078c42981ef0cea19bc33e87e3048e146c0394247891a12c4788407390b2214c0248073048e378a039c073113508fe11f90508fc7206c40f87550a361f8a11fc67f0d9a19846b3905f047e415c02d423f81f207bc08d802b031a06ec11f891d1242387447c8c2302860db419f8c751bdd417e6b3867f01f207bc36680490cc2148460188df123a417c0c681bb047d417e60188e300d6417c82e8588a0bf31d42f887cca0bb099c0918fc6920b03e40f7818d037624145a050519ace414282dcac320b22b22828c5f120a1416617c84b4a0a319d433786cd1cc23b3c3e6877720ae3ffc8288ea380b614f42a58ea2a0af150c2ad8e4c85e31fb417850558d720dea6e0c0c702ba3702829c2e50c8d41463e687770b39413e133802f0d5a1db4264895912c237cc766504d86de1302825c0c715d7032c0358dc715d54126356878aa08f141c4cf50458d3a1cea694c1bb005634a2821c5a109ba137c363804b0b6940ee0a682130db540b646c902482571dcc09550038bde010a7e2c14d016539b608d8e6c9f77251c22548cd8e4a21043918dc511993ece20087049f330db41b78371029a16d40594f858b6a1b6a7acc1f3037e275412188e51245231e02388c69e9b184c2ce4f439ace1f32784c76d1dbf0cfc08f82729d9f1a7434f87cc9d871adc3814eb79a860ad2759cc5f1e7a0cca736c6c7009616a42718e091e4128661688071143131ae363804b0b520dd477e87b298d3121c0de83e88f431f446378c6b0f4231a2729c36d0fa20dd47364e2d83720704253825c9c1b13f40a54d0d870a34326fec76f0d8e0dc41db8fb30f5d))) (q (ReplayFast.packedGroup 6 0x17a42fa8ecf13160ea425a82ff0e0d262e5788a9704622d423eac55b0a92010a123c15d139e1ec4337867f007219f42f780430a96152441f848d03e2091c5d88bb70f7621945d9880f11022ed2123c3a90962091c25a89d913160bfc63a87090b5b104c2028332848f0ea482c415da00619f401c85ad107e19fc4e781f10cde05741238ac702b218744328ade848f05742a5853d0a9219f401c85ad107e19fc4e781f10f6219d4337836f18ea1f541238ad302b22b344328615101e16747614ad3826a4002123c1f1103e12c40de8bef048e07923eac36f091a07c48078d3709620ed4641806d006e02ac0d78159159105762a5853d0a4216b44e780390f621b1433f867d031a05741b7900f0faa059469b833711d60ed44b28c83125600dc5b6898882bb19fc4e7818d0a4216b40f887b1009600e4362866f0cfa2b4c091815d1d7623aa569c83f091a34dc1a584b118de270640b886482bb273c0ae867f0cfa00e42d6876d1a8627043a78324938320fc6e989470e9e07ea2d6c9cf0f6219fc2d6818d0b1227040918e7a938319fc4e785ad031a1ec43378b6313821d1e29690188b5b1ec433a866f1d4616b4021852d0e8e15e46a447479d2e399c4e787b102461d1c61e45ad9d4616b449289cf00721ec433f867d0bea156c2a187d115a612447334ad395a603bc2308ac915d2059c56d4ad388ee118c5698ae70e2a2bb2751ce970d5a273c3d8811b005e393c36a84e71d45393e19b8341067e393a751c0430a7a15244e7811b0cfa052446889b91d461db46254ead8922207c1fd4ea3924e1e2a74bc9cf0cfe13c42c48f47002e2e546258e670eda35822d6c9cf0f6217a4021852d0b5a19d43378d490246162473dcc3d1adb1d1c7334a35919e03ea4ecc01d1ad9273e3d880390cfa16d44e7883f13b1273e80187b10b6a053401c86750cde19f42968543139e1f6467a8e7b146a1f440c58865102e037407382b6946b1ec42da8b6b0f620e343b6836d0a5a273c3ec866f0cea16d467a867f1d2e187c44e8575067e1ab47e481bd037628d274bc7b1071a0db433f867d0cde19d42da852d139e1f6467a848d029a00e430a8e971b5623fc36d80dd01ce3fe274bcdf31ba624e44a38d431ea21d3c15c83bf1ac939ee33a8017024e04cc2ce8f4699eb210c1c9812f02661f4442a861e939f14f42a487b10b6a19fc4e789d9842608e24e7c5b50cfa19842468927112a275c4ec8df3128a24ac4e78cf51b5631d4735809d1d2d36ae3b689a901723e624e7cd43029a30ec679874f05a2039c22686db12d3047c4b449279036207c17947b18cfe00e433e86610d8620ec2f780430a42249c4e787db0ed636ac0a681311c42123473d87b1191539ee4dd89d7112a207c61d4dab809616a467149cf807219f433f89cf129639ec751883b06ea2efc6d581fa9d47249c6254e97837a0fe273dc9cf129623ec2f78043124e152c29680390cfa20ec33a866f0cfe053409885771c42219c73d8d4301d2083c732ce650c3d39ee246877305a213347568337068e0d4c1a69059037a2a5c1158146939f249c3b985ef008614f42a4852d0cde19fc6cb8e0f026215dc35a8a3d00ea083c1e888991d060ccc0db81e106a5249e2f780430a9614f42a4852d007219f441d866f0cfe04ec0a689cf0aee1ad451e8075041e03a41418d931d060b8c4938832947b1ad47458702939f00e433e883b02761dbc36187db139e322c3d585a106da0dc451e49cf807219f441d85ef008604ec0a6853d137a374c4e786ab0d5a134c7a5801711fe0db46b38186939f00e4361867d107626f44ab87db027605343b7867f14a2350c6b28e670e9e351c6a88371139d04ee7078d991cf500e601c813a9c6304b46a180ec9c5320e441e8f169c1f16a402586c706ae0f244754d5f8056046c3214cf586820cec7354cf39a8634c2641c489103e07c40df84b1190618bc0f382478c3a06a41234c83903e2d3c78e8b3c96db0ae46c24b178b6a2c5a21cc6c70b5223ac6cc8438962f08141c083d8953b1dbc36387db15f6053454e86db016640ec0f6836d1fee3dca57dc6c7009616a41b98357146336643d74923903e32ac6418813106d241640f84891b0a0fec19b83410372317c0ab43c989ce148402143bf86763612132c6a7004d087641e90051c6239ea09dc5332005029e63a87730ef620f410f8073906e336a01cc0391b8a099201cc039003619fc10e80490cfa1984035802b037601bc09d849105ca3d5c76d82b304ce047c19c83b505720044679406f81f201ac037891d1246237c46c8f3101260b4476c40398cea19bc33f821d009219f4330803900d600ac07c81bb00e607cc037891d1246247c46f88d918e23cc404982d105720acc158807b077a01fc10d80a080e719fc10e8039037603e4015806b00e6012433e86610276029c491891f11b231c404982b916d904ee6b28b20814f06ec0158491048607b46868267023e0ce400888c3126a235c172809305720ac43aa83b50bf61dbc139406f891a07cc12140398cea19bc0398265120a1f340378dc7007101be098838502da04ec30f806f04220f241df80a7036d1f36287852b1e890efe098806f0792009c3538a30827704c42d781868073146c33f81f30cfa0874132866f0276029c01c821b059e028624680a08073099405380150cfe) (q (ReplayFast.packedGroup 6 0x1224226455d98be1dcc1a983328a97169c1ba900c86af012c1ab44b789ce13a47a544958b4a1dc436684b912ee117c02d8f0b09f639143aa8dbb0fd6393469f87c9095e122450f445f80c628cc3298b9088b7207c3c18a510ed63ae20cac04714da06541ab85211b75115601784ee882f00e424e826085ff00847a7422d8d960a920f7c11f03dd08ae6a1899083df1d3c802417183820d046a18c7b1aee08145e48bd0818f012c6af40998e0e1c2441b86b480ff38445364039807219f433f8675013201fc0ae81b105fe05c40f784e70bea150c5368527009225b447480c7045608b4248830d87762802116c5270092031c65b8cb911021ad465d862116c908ae29380491d06031e03580f9018e29341168a8c83df02640f7803900fe02dc33785390a0640e20f7c67f01320c3407c81ef045600e403f81b102ba17c46b38ecf1d0508ae0f78039013219fc18680f9139a19f4248807f05fe05c441d8c1f0be2359c5788cd9198e08ac3d28bb708e21e820f7c67f01320c3407c803900fe06c40ae866f0cfa07bc42f880f1b8a1c220f7c4170072026433f830d01f2273433e849100fe0bfc0b8867510aa11540f78ac9170608c40c6847308da2c542c581531a6e207c41b833b187d115620b807f047316d411c44178072026433f830d01f2273433e849100fe0bfc0b8847708de0b0c607430d8cfe19f4248803900fe0bfc0b8815d0cea19bc54885f114962a4c43a8881152e2a54407883710be162c0de818d14ae0e4c77781a913b90bfe2ae854b016d05c603f817108be191c33e80390cfe026403f815d036205c422f8463082e115422d86750bd20ac440882ff0619105e1798417082a02bc07c8fd1015e294c539809114f505c63d8817105f201fc229845908c200e40d8815d013219d433f867d10222d9407c830d092a3594383869d0d5e17ac3e7883b0fb62ae2186c4b7075a0ec4197833b01f20c3454288751511204634f87030e0e204441b84148bd719f42f588051bdd1ec60b882d10d6a00e403f81b10b0e057404c867f1d0601ac07c802d05061c1c41982b91d36234c46f8527009203220b8c171007201fc0d88587090a057404c867f0f620ed41dd86b50506191c383881b005a06fc15c8f5f1d351ec60b885e9807201fc0d8815d0cde17bc15b807d0aee28f20b8c03900fe06c40ae80990cea19fc33e85e902e218861dd83cf106d05c61588415106e346440781708bdf0f3475545e98e12191c4938d6501f206fc53086e103cd06c62a7853d016d05c61d4848282bb156c2a480b680ff026433a866f0cfe00e433e82d303e606c42f48865102e185430c861d101e086c03f84b102ba2e040b88a6501f206aa0b8c54b0a4e2e1203fc21b03e612345da881f1aca05c421280f900fe249453345e98cfa00e441f867f091a02642f4815d0bde152c2938cbc8bdf19f401c867f013217a40ae866f057e086c0d4883f091a262a2f4c0990cde19fc33e8039057e086c0d4883f05a62cb42f48a8304622b522f4c0990cfa00e441f82d30a960c1e2938c2c836319f401c883f0cfe123404c82d30cde359c2c58307057e078c10d81a9036217a40ae8ad5165a08c409f8a83181a0c141d684b48bd30b4c60f898b1cba09d413b8186860f162c6b385f10bde026433f81f30cfa00e441f848d0cde219c43288170ee21874407821b060e2ecc5da8b9d159222040c68bb107b202742a4838d04662802183c1f305a605745618b891716063444083d9170e0e0418384b4857f07cc41f848d05a62edc5c6815da0b20be414582ee813319fc0ae82bf0f6202643f682af0faa19bc01c867d0b1606342f48865101e0a0a2f4c67d007220fc2468b0d15e22c2c44084b110662c3a15fcd43200614b404c85770f6216d40a6867d0072057441f867f091a0abc12387d50cde1ad41418707147a2094419820f18a2219425880e9076e0a9c6444171878628020aec7b101321fb415786750cde05742da884319ea0084296850482bb02642c5867f057e06f415780990b0e00bc33e849102ba091c3ea87b10cea17a415c80af0e12079440d8b63067205c416188f9127a0fe22f4c67f057e06f404c8587005e063408d867d092205742f48337028623e449e82c307e917a604c86b50cfe06f41578587005e19f424887b10fda1dc43ea866f0f3a206c2f78577028a010c47c852d127a28f41ff833916c50afe0ae82af01321f546f5415d813219fc0ae8e67005606ec5ac8c4b1c6a2572122c3871a3505762c580998f6219fc4e7815d06da09141c3812301320afc6b6858887230cec73342bf8246063447f81bb067e00ac6ba40998132150c4e7815d0f6209141c3812306da091c157867f0cfa0e4415f833f0eda06f47e48d60872301b43b684d1006e124440f833b131202ac19082b9037237cc49c83fe81331ec40ae824506fe0e441c3836d139e091c15780390132139c27c84f709e213042f480370c4226222f4c09909e2048c6b642478aba152c0214245939e0abc33f867d03e212341228246855f153c29e8042848b198407a8925048a3272123c67d0cde00e433f89cf048e056430e8865036a01d40d4883f091a05742f480e7055e32cc54b8b51183e022c39242af875212d417f82ae8bd319f433780390cfe273c12381590c3a21940d4883f091a05743ea87b10086) (ReplayFast.packedGroup 6 0x139c0358299099225647088495009227b42f2879f030d125601686ad099212fc4da893b12fa258446e876b0b461f7448140a784ca00547ab801902161b244e780a700b6139c27b86c71232168c24a84e2814f1abc36482a1053a1dac3aa802d0a42029429785330dda1b1c48c806b0fb23bec7b687ff0a0e122440f84af0e0618cc05342ab948a1cf415986cf17ad0996155852b0a6614bc052810b0ac22dec48c885f0b161ab43b5803918be26ac0ab8337068a0d3c3aa8265113a0f4c3bd89dd066a0aec5008023139e1e7c4f68ee912ca17dc4ab8f7c939f1b244e74a019eae0adc39a8737148a1abc37687ff0d5220f4724426587a201ec15b8f57036e0b840ff8057073a099469349dd87a61dec15882b50e6a291401189cf8d5e1aa24d5c1c7120b317c0a9889d07a60ab63bd83328557042c2b08b7b1232217c2c586ad0ed600e4363802d18be016c27384f70556006c00f8f570af216142f284c912b2258470889bb11ba250c1ab858d00aa01ac15681570372071c48282d913560ad41e98ed70c3e08241ec865f06da3a3c42746f1805a13244b088dd0072026c04987550de126ae1538d9f13230af43cf49059eae1ab401c802d056e0acc1da82b9120a026c04987590de3141c07a8c2a855b0d141a78f3d148a0aec6d342ab8216158448c86f113220aac016885f00b60aa403d807d09ce1ab41568959098e1d542838ca49323042c01685611232217c02d86f1055201ec03e84e70aba1ab47bd82ad82161dac02d84e712321b1c62f8e1113760d5c2718c8d0b4233e40c3820906da3a3c3ac8fa50e7d0aa627b84e718be0b6417082ad05523cf42ae8eb31b3e1ab434f84c904e2256457b879e8de3217c02d84f709ce00b462f8d3504ca1a8437882d905c23acc79e82a70662162c138879f0d5a3b4c4f646f18d4a1bc24aec1071c6124660228049020e14cc718490392061e0c3c480f507df0fbc1f8809292071f743b585d71eda198428387550ad11b8e41788391ee9158662f80330dc61d5c035810b0092217c40884f90036013c02d8f5703ea27b4290852f0a5625b44748d8b0ac1217e363802d09d2168c271896512763e9c2ae8d1b078e0db46db46e3822600cc085801f0d4a008c40880671eae168c36384e9014a12541ab84e30092040a24ac5a3005a25946cb893b13863e9c3aa855d1a361cf4153836d201a107a085c6cd1e5631d479a853503aa0a6c0198495003e008c25e84b90dc604b4024810b0226204403380a51bce122425789e113be287405e89f71086093451085d30b8e289435e8a1f0f7e346a421cc5f02ae098c1a986790b29204608984f900cd042e0198c5f03a2042c0ab80ab00ce0d4c7e984f88dc7125425c81d5053631d429a8f351e561b344088489095e1b8c2748a1b014a1bc63aa873c8dc73cd40ea829b1e5631d429a8811095e122424a8023056e0f4c2c58919103e28a224acc5f03aa00cc3ab86e318ea1b34354829b0a6a3cd47958eb11022125424484af0de11d5e02685288de3207c42186fb0dfa1bc431982b107a60262371cc750d9a1aa435581d50a6a04b43ab875b008e402475886e30b4a1af401687eb896e2e8a371c0330dc51d6e0198c5f071a013c6958d368eaf125409646e383a201c46e2810b015112560ea8033053631d429a8f351e561b3462f8495135612bc371838d009e061a371c039022613e4131826100b6071c2978224892b00e43aa811309f215b4033850d0dfe146400d82b507a60f442d841d598ea3cac366849503aa1aa435786b9148919be09682e105b231d47958c5f148a1e8479e803d055a0cc40138057071907560ea8f2b092a0b6417086a10032188452287a11e7a0a9c13846218d9a1fd43ab84c389ee1bb222fc6cd0fea13dc79b41d59e561b3424a82d905c217ac22f86ad025a31d429a81d51e7a130c3548c73097612f427480490c4216943ab866f005a2e8c35e466f9fa63a0a310cc5f071a061c2dc8d3707a60f44153861f0c6618c438544c3892a0b6417081d51e7a1b3463a86a10dca1b8c261805b0e6e21f42b787cf0b7a0e320eac49508be3cac36682d905c217ac63a8c5f066207543548621007a1abc1bd462198ea1b3462f8f2b092a0b6417085eb08be07540968331071a0ccc1568057004d130e71187eb0c41075600c84bd02ae07542ca445f85b231d479586cd0aba346c1a983d307a20a9c1c684c30d52162c00c84bb0b4a09c442f897706f6215c22f866e892b1d6c2c58d1b071a3cac24a485f897a2f9224ac4951d611d6e63a85351e561b34804885f053a1d6c40f82bb0eba0acc158873b0e7a01f403d83d310ae029444e880d0fc212dc5d48cee90bf217c63a85351e6a3cac3668811103e12242578903123228a460e8aef0d521abc35c837b054a3bb4636827f02be11040298bb519b6197469349198b0a20da481c6cd10a60f4c39d87570f41217e8048c750a6a3cd479586cd10221224257881f1232210e3f08a2919ae1aa4371880c90231b343ac8ee08eb71b34424875b0e751fae39b805a8f6313ec2c947a589d22e8a3d0cc751a6e0e2c759467f98ea0cca33ec7d90fc21a0c6ae46759bca2942337c05b0dd23932310c6e31d9d17d609185a5009605bc48389031b2e374c19286910eda25dc19e45f18b1e187a2f5c4b919ee34822f4c8391092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac417e87050e121ad47e986b6861f03d441f82bb1b26102407c86790ece0e8c1f98709061e026417c88130561102607a82bb1b26191c5b282f905fa0c3c28d8709081a02ba1f9c0390576364c14e82990746272440687e119f6023460343a38072145429e854f0a4e13a4672430f907e12240c4830f0ca20e8c5b2851b015e06d410d824c874703e4044824d16a10c3e41f848903120afc5db8679017a32f429e8709013232cc409808d16c9088e40b822285eb2f6c0448b2c83ab196443241b38cba196c39f40bb85360a6414881d51d6231d41c6836b0661024615d8d93091202ec5d7809103662bf2048c4891b260aec05d8baf05ea1d74048823c81770a7414d8299052202ec52282fb107e2a3c66780bd196a0c0632c886503d7186429c40bb83e6305c05d8115151d02462448bf11b2607ac17a82d907ae0c2c15882b3049200845a583f3038202446668157195e18dc40988370f350bd6244883f199e219c32e8865044a205c40a809d190907ae24484b1037e2d2c6c981f303d62ebc128c21b0c06079a11ec28905320a6c14e8c048463180c10f41c38cd6196c69182b6834303d46ad41998a060ada0bdc03b1311058e2d085a5195105460fa87a2829f081477a40fd8d6a0d345f5409f805635fa02ec11b1c1e25b4485823d1d6a312a02ccbb5013e00e42c58ccd15de036c02e8a950b9e098c02c81c7029e054c61f83a10676068448a898f073e03f42f985e700b6331432d863d0cce188c65884ff120903f601c8ccd19ae21dc66d865d0b161f6c7538589187e0cec63a833106661f2440b85f7113a02942a88cde81b700e4666816301462a5204fcbb5145203f40518a9502c63334328862b0b862bbc0cc81910462335c0938b4f0baa17340d48151195633142a7855b0a8615bc0bd8cd30e1222cc65d8027013e03e40f380db00f2073460e8715108d058e11d8aee81fb2ed407e825100ba333207eca9515de01640b18cd7074a174c2ea85cd199a32ac662854f049a1a0c2ad85430ade32c45a787e10fbe334c65d808b0b260bd443a81c9006e03f44218cdb017e23bc3e48c1d092e31b423b836f032d058e54a8aef00b2058c655805b0ba2172c6668cc50c5609342a4853d0ade2d3c6698cb1011618a417a803701fa02ac47680211196245c3cb81c30b2a17fc284419995de28a40c8812701462a541188b4f02a216340a8863515de06440938a29152a08ec07c8ccd02c619442e18cab00b622bc2e5853d198a1c240bd809f004d058e54a8aef1452058c118823b03222d3c66681270352054c0a886510ab6150c4308cd31976228c66d87130e7e036c10d80f908d6076c64388a10659058e54a8163199a09342a78b4f1962022c187416395de19842e385cf04c633140a781530cae15bc6fa85bb187e28a43da87bf06620cec3ca86a880bb2bbc02e85d1060232aa02ec66100ba1ec4753405d8b122ed41248b4f0c4e2bbc51385f30bce32ac02d8cc500ba148406b863d01ea043c333806b005a261c24b819902c63702051c7b10602016c2a08709195624946668409176a2bbc2e882350b0a2d3c05181a903ce3592180c925199a0c04083889712060c063d885530e120c040328925199a0e8c08b80a3169e08d457743a38f62154c38485471976249408783a3169e32441248bb508cf030c60e8ea70dd6149c1538c8705ca10ec1db8f1f18da15740858379014e20242c443a38a8e32ec3d88cd3124a257460e87150aa632c4087809117ee04542a38065074630fc134846692bb016c2a98cb1021e02445fb89250f623a9c375806519760a9c4ae8c3f04d20ebc2938a448f6315342af805a88cf157c753873d0dd60ebc75443a3997625741538c1d017e030c54a8bb506020e8c4d587b115de119c09f8cdf13bb154c02d49ab8376045c032805a8f63044c1288aef027e016c2af8ea70e7e17cc37587bb16321ec2233c95d197630740618bb5036a02fc54a8337037231b42208cdb0cba205c112821b04a22bbc09f812700b6055c2af889d00263a9c39e80b30ade37d21d1c46707760f1c6dd8c6d037e0e8a4aec3370372321c1f08422923314e43868f4c9207035c06a8c1d008632ec2a9855f19a61c54114870290c308ec1188ccd169e00e431785c28e5b3d8c062413d902e087c327865d199a225c1308817043e196432e864f199a225c5da8cbb10c204f4669872d183a030c0834897976a10261178aee827b205c10f86591976193c666865d176a1844301886112063314083810f03ea030c60e85a309aa0f64655825d075609d4278813d073207a4053413d910a2ed44458cd710f6336c40b8903198a289c20481d719222bbc61f802b027a3c7c083806b0b8e225a481c655043e1ee244bc0490bce00441ec8935112e1eea42fc85f151e2a444428a9490bf217c44888891565217e5568887155d15865588891156912560a68f0080a307cc0f88050855702a42a980b0814f099400a8f57007a00642b0802d02160f5c0538d1b0ee60db44e786c70f3e162c6db9028814f09941eb8755002a3d5c01e80130ac200b40858c5f0d5a029c15585210a661b1c48c806b1df600e442f81f513da16a424a485f80721e7c0c381810b4207b427284959b92259407a893b1e7e30aa155c0a70ac209940098015007a1ab40858755005a317c02d895d0556) (ReplayFast.packedGroup 6 0x146c7cd81a6892b1c945b283b5089a1f5c4a486891dcd05a602185e30dd21f542b3883f00da327428d8091091a404c24a85e50be618ac02581690966073c01b89890dee016440f858a839f06340de8af115922afc32e81a902b105a60368c9d2026146c26882cf031a00bc05780ad0372073c7cd816902b20dbc32e8e528c57010c28d85670bc61f5437484950bca01b464e9013091a139c392883f029a18ac0178ad10c9606ac1cd844d1e26293a325c11f037a0edc19c844d029613f44a6462b8a3613447358fb10b1512562468043193a0244331864b092a345427d862b1cb600c40c98a21024e1d5a325c043032218ae331848d0122345439445e38ace20fc0368c9d0a36316401c862b0bc6404c1ce85c30ca2192c24a86fb8b4a2f322f1c51b18b218ac01c80430ace20fc0368c9d012211d40e481030ce612242f185970c2a34542d28e6e8acf1bec28d87550a66316401c8c4505d632742b386cd1c9a01b4315839d0392040c2cd85e30b2e1dc435a82830f22135c25e8d15072e349237dc6cd0a661d5472688530a3631640368c9d051200ec76182cf015618ac41b839d2056093411b4667829a3d722b0c13113b6367c34f85608cb7168c68546378b4217da316c3b5076e360a314c0490ed61b1c41e87db19c6168c01c85a103da0f641b68e8f1386365c54384e714ee17da311c609043d17fe41b8d648bab00dc0388e8316ca0e6c4e586ab076a249c57045d39d0637145b286b50e1202bc409863b106d159663a8f488ac310147d9455b872e1fdc2fb45579ec6032a27fc36f02461db47fa845089633a7c2f944a5929e25b2247c04f0549102663a838d02620cd21d1c80b0fbe33621cecc9b00710e6662f8c6506650c260c4808d152d075e246848903ad0c1e1d182ae86031ab426542d9910a336a14dc51b07e50a66247829919a221ec665429990ee21d466442898a2a1adc38342238cba087a05dc0bb182e222c60c40bb911e2234617409181220b6405d8b5305761d742a78223056600846d3823d1b260a641448301060e197432a885705360e640c543078562205c159807b00fa008c035821f0d9a1cf4290840900921adc01689d511c623843a48c711f4e2272180c115094a0c2a15fc06b03ea4174471904a81770afc15d809105b20ac41118817056601ec01180211b4e1d746c983d506020c1c32c87310a82087c69087a71d621bec05d881f03ea0894538430785b20ac440b82b300421cf4366821f0cba19540c1829b85320a2414d43018576024416c82b10446205c159807b091208f43ae8d930e121c1c04c869d0d6e180c31d862d0e7a02942b68305022a06fc0f9821b16290afe15d809105b20ac41118817047a1d746c980f501f20c2c25282bf0e0e026434e867907e61cf215fc2bb01220b641588223102e0acc03d823d1b2603e43ae80f5061612941ea83d705320a4428a851904ca070475082bf0e0a1ad440f836b06822ce215fc091047a364c28c80f905760b643ae80f5061612941eb82b10446205c159807b07aa14541328ea100461bec068821f0ce6197412d429b8b520e741ba81f51731088e15d809105b20acc03d807d05621d7439d873f208a1b343838705107a0afc14d8222857f02443ae82d90e761b3441e82bb053a0a64144854f16a620143ed8399154d088e4098637106e018c2a0852f0a2a2a7c111861e85370aec04882d905621d74822870510261c1c31b873b0d9a20f439f82b300f601f41eb823d1b2603d407c830b0a5e14ec28a84a50c3e0f5441b826503823a845ae822389d215da048cd9305a620fc111830901ea0a6c3b38091057e0be418342bf9b2615ac273852716e2340c4488cbc81231d9c14d8223107e364c16983010cb60afc2ab84ff096202442528cd51116333a2abc29b1b260c0432d82bf061203d41118e908a9f1ad45f444ff8536364c180865b057e0c2407a822309fe129413045098d8a3bea27fc3010c1e180c14d883f1b260b4c27f8837103e30dc17c8cda89ff0aec3b386b50f221c12180c767060102463b3829b044620fc6c982d301220be4618888b1865024624487670536088c41f809111163352258ccd905f230d21f9c56d0e0e029435b430185360c2407a8223107e364c16982bb07e60c0424bc5390a1a15b405284f088131c1c38286a909fe18dc40988370eee0f0a1f9c6b50e0e0c3e27f853886030a7414c87e1101a344c6888c3511220be466c429b9b260c0414d82fd061203d411182bb1b260c3c4328817101e2d9438287090d561adc283856b005a139c2b284c6861f0a6c17e82f910ce088c6c985270caa197467f87bb061e2eac5e28891178d0c3e6c981f507b10a6e433830901ea088c6c982d305760a7414d8299051223c415882b301f2205c03d876710ca0c2c32e8659094a15a42b583d50a2a149c7228ef717090c26111883f1b260b4c15d8309061e0ac440b88650cb2149c6138c1514f90c3e169883f06120bec17c82fd10be203c432865d0cb20c3c246848904be10342938a6908622a2a187c52715190c2618482fb05f20bf42b08a96861330c45418309060a30cc4488c1e844720fc6c982d3057600e4111830f07e61ad42048a830612155c38344098576364c17e83a30e0d0fce14e8299101a1f8455c82fb1869088e01c82bb0c9e21941118615101e)) (q (ReplayFast.packedGroup 6 0x112c2c58161013d0b666a181590a4214cc06f85bf0a921d140bb86c5009620fc4ce89991bf6275c27290290b420b64175c7ed0bed0b66244881f203e224a06fc77502b205dc06f85330d8a012c41f85210c321854307803b01220b6451e8ec3005a3bec01c856d020e035c24681f105d612cc31442d98a661b1441f85210eea183c28385150a7a0b644e086291a860ad415b86ff05a218fc39386890d2a192c31583351a6e00945a486a90f8a18ba325c12306de0edc58e83248c7f1b14025899d126237ec81484e50b4218bc6d583830b1518be3158335004a1aa43db85f68c5712240488b350f8e1eec25786a91d4e288c4428a2085b31b1441f877510320f14244862b19aa0b64667462b807600b40258775012212bc1d483ad053e0a2c14983b10f9e39cc34e84e50f3a25943568f7e81bf14cc362804b107e1484304803b0122204c407862b005a20944138efb091200e421a856d0e02351c06f84af07520eb4197836f076e319a06fcc1f01be0ad221ac03b0122041c06c80d70966079c0df84348c5720fc40788130c321854304860f0076024428a8f4b147a3d1c413802b038207a400b801509122f245a883350bab0ea4257417782b214cc362804b0a421854304860f007602442738063014a14ec2a284e109e213d427989650b7a16943148dd30c56170c1448ec313520af4409837b1a6d05663078091008605dc12381070abe154c24681f102b210dc41f82eb0966209c17942eb976e2ebc5d8880f110a2ed20bbc04309ce1854304860f007602440bb84f109ea16f42d282eb0d8a0cf46fd86290baa18ae0c781c103d22b022f1c8271c350bae3ba86cd10a639843a18def07560bac1cb85ea82ef05dc2f186299a8616fa2f1c5d51bf624c402184e70122159c19e84f709f217641e987a08bb336ac2c545d5886e010c3ba80911292350c2df85c30aae0ed41db82b705a235bc0f680eb003e013471187a08b870db41b78ec88b7f0f143a64557907e122445a8eff089510de366843682ef155c02186150c1202442ce81768acf1b0436284378eaa214c72641778c3218543078e8b0d6a159c3ba860909ee13e43f6843706a2324c53f837b02ed159e30a870e8aaf046c02184e70eea186430a86090c1e0dbc8268e8b0096350c3a785570b2e1fb22abc6b504ce00ec016879d066e0c744998df3097e11547ec8939098a02140418d04880f0cc4203833489af16d4776838109ad0d1e3668775068d13465d78bb710ee2eca23ac38d04990fde3a2856c868f214c3e7413d907a336c09e8cd685371e142df8d84846338145544223907a35ea0f7c92d07f1075e407822283931dcc1a3837913b505ee27384c881cb00e42fb40a18b522c0201dc1c901ca01b464e80a1007620f428d90351b8a191c16f85d302f626243a28761003200dc3c681d70fb61dac40f83410d5a18fa0ebc7731c490726072806d014200ec28d84d1059e40d43c68c3a81cb0b0c01d80e506e2378c01d81c910ce03941b8837506da2734050883d0122075c3b989db068e12bc5168c1f05de09e431241d7807602844e680e506da0dd41b881c903ae1b0c41e851b0462149c0f74231907a252c4e1844d191607b47da41ef92e2310a0ebc83d0d561a7c35a86af13b61f6c3b5881f066e1e144d789450a4e18a422641c9807603941b88375014220f428d80910eaa2d9432381d71d06378c1e882310a4214bc39b86b50d5e043c10d862909662eda072c51b039207bc3aa80e50463174c6f141ef8392028401d883d139a11244a489310a36024443380711b8a191c05682ef006e0a2c13a81ef18de12bc6f141c98142273407a810f03e6072407a80a1007620f44e684491296239408781f301962b5c29080e503af00ec28d8b651b8a378c1e98e83013208c407140e584ae2d92050c48d021e075a01dc0e5139a00ec07a810f091a07cc16181c916ca028412bc7550a3601c46e28e830e121aac35a881b1026176401b889b14ea02c2050c0e50076043c0f9848d021a03d44e6851b16ca37143238de307a60f441da81c90eaa3a0c04c86a10c06086c05041c9907e149c2ab40a198ea0244366875505c21aa44e7870901321ae4152863b01423caa01dc0e5139a07240f681f30075093663a89da8077146c23a89cd012201c46e286470ba602b43a28755007620fc1778b71051612bc61041c983921d5436681d70a360fdc41c8e4d0a5e37140578289053618bc05280390b8613a412b824d174d0fde0eb856701ca01240e487550a36252c4a288e513ae0fdc29080cf0baa3a121fbc75503ae146c2b48e87007219843f187e1112907260eb80e50a36024441f83f705a600a400b8019006e07246e2800d015e2d9432381b9076a0bbc22686d104ea252467588f90fce052a1fbc51b07ed159e161844c892b008426641c985a6012429382c31eed05a678d80ce81cb146c64e80e51b8a05ea072cc9d03ae159c392806d0a3605a429081c91b8a191c05680e5002e12542eac5d30ba912560f686c5107e1d14391899d134a37ec4a78f5106da06040b388ea839307242b341d78a3612342448474839314c42908725107e327428d8b651b8a191c1da89c1015e039c0eb8bb7089a100c4a58b450ba505a62b3862b03da178c3a2804309ce20fc64e851b02d211d40e48489005e1b1424a462b993a) (q (ReplayFast.packedGroup 6 0x20fc65e848d1ed110de20884339aca153a208c53f1c350d7617a80df0782219441f877101220b4c293835d0d521b441778c2d186e307c444888718621524619435d8a4e12ec29c8a3e8333149c61681990a710bd606f83c110ca05dc2198d650a4e0b4c02486c5107e39c43b8803b05ea1e743f6835d0b2625dc0168b8f0d122e7a1aec52700d600ac6388965133629b439184e90e8a0a2217ac52705a600ec03580490d8a20fc73882670ee202441ae84110056047c6388ddf12ca0bd427282ef0b421b441ca8dee886702440bb80e1096a350c6b28e1b020614fc38240e18ee21fbc07043c181be06220f7c4bb0d5105de3b880df087a05dc0c4ceb10eaa12ec25e8d9082ef12243b880df007620fc432809d19120f541c6824d06a60704268863516a1037e3ba818907821854307861902ee07bc06f8e8b0d6a10f424486090122027421584330c4a1b2c26881270b1a00cc01e82a506b210da268c83f091200ec0e081e916a2270459e443d812212bc16c84378fde1e72219c83f14262704516442b829a1b441ca82df04fd106e102825a87d307041f443c58a2a178a1e0c1770c5106260bb80df031218a40f787750c2a18240488489103e02741e084af0966165458b43c1907e183c1d589c1101e321a1d5ccdb1026322216cc09118b507be36688530a662d6a0c4c17701be0cac147876d067e350c01d86290e9e122440f81c103de02e20bbc17701be0624366877509720b62146c26718e2047c4708011019e24d44b44189807601ac02486190c1e20fc16985390a4e06243a2872316e2266c273805b005631c414741898a4e183c30c8539107e1dd428a8ec31026203c413809d192905de01d806b0092037c30c86150c1e00b40c483c10a0e05dc41f82d30a72149c1468745147a0eac77d8a6d007225b42b488e915c505de1e0850701be062401d802d00d601243ba86190c2a183c3668853086e1d5439d8521014a28f41688efb007216d42b68def0aca03d41b680c911c605dc49889a88783037c0c4803b005a01243ba86190c2a183c1e086cd10a610dc3aa83c509d216d47308def0aca0bc43ec836d0d5a05dc33a89a8878b029429084e112ca24ec26386ab0d5a1aa47458a3d147628e429e8870878300ec016883f05a6149c1d58b9f14da1a244b2893b098d0eae30786190a72139c2748233051f0f4c204428d8a4e0b4c41f803b00d601243918b711346139c27488e70466033c0f68ef48313037c36288530d821a1c01d802d0eea182404884370eaa02940c48def070205dc244809d095e0a3427484db0072331c660887b197d0a3649183e6831316843d285b482ef0f14413881881bf183c06f822502ee1b040c4828d107220fc14782d10eaa1cea147c0df0c1e08940bb8189051a20fc34981f5007601ac02486190c2a182404884370a42033c47188e120ba031c1e08f2b091212bc08581e7037e2c52146c6930d8207d402487750d8a214c4ff842b0d5200e45e7828f05a210dc0fa803b00d61484067828d1abe2382147c75520890a3629081f5007601ac5c680cf0e5e238c4728bd320ba252c4488b5682ef037c0fa860f044a00ec03580490c3202440c483ab107e14e429382d302ee27ec5c280cf078a0bbc47188e1051a0a3c82e8d5f0f410eae01d8189005a037c0fa860f044a01ac0248853086e14841d585a109ca37244b2896d01f2242c7dc810b07a6046c063817313fa10f44f943ab8076037c035860f044a07d40c484370a42214c36680490eea02447308def07561d5439d82d105c2033c1cb88e307a637ec40c9029104e00e42448177095e2ebc1a3c87b1761062606f81f50c1e089401d806b0092186404885bf031214e429382d313f6033c5c288e105de357c13a900f172d06262df83c50972037c0fa860f044a1dd436688530d521afc35986bb068e0ac415a818905a20b8400d8021002a2dfc215843308362e6c1b783348837214c0fa842b00722f3c20d87bf111e2f52219c4f10072214c36680490eea00ec0488e611bde156c1d5836d0bd6414408980668857185430785bd0df50d1e366877509721aa435d86b30b7e0f14429881901be07d430782250c2a106420e8415068e10ac2de85a50fc224445e5442b807209742158588868f214c3668775068e37bc6d085e68313214c36683c500921dd401d82b1056a0b4400d8021002a06241a38def066a16846d088c70fee241c522881111ca3cc20c4c77503ea0f14429881905620b8415a802103120b4420d843310f221fc5d28ba10756203401c441b8eea0f1442988190b5a07d4024803b08360e5c1d58e6109a2368401c441b93ea01ac29a8333018e106c4708b15011203120c4cb79087a10cc5bb81890b5b0ea41cb85ac8b7f12e43ba8177107e1b3416cc6b70d5105de06f81f50c1e089430c803b02ee170c2df88530a72149c16c45bf891202445db85d517350b662448091175617545cb417783ea183c112806b009218240e081e913ca2c6c063885311c205662938e1e81bf1dd401d809102ee037c3b08d430b7e05647a58f470056070400b8041006a31ec47a8df307060f4c1bd833482b30564290853301be1d14362804b107e00ec6a185bf09120b64391871d05a2351c34a82b705720ed41e9812306de0c9449989351be6374c6cb84fd1272251c2729029077e) (ReplayFast.packedGroup 6 0x7ec025844b05a20b4c6a3810703da03bc15c852107d21ce427040eb86261b1411983b701d6048c27640eb80760c4c36282330172162c4bb83b70b56037c17a894911c620fc04880eb00d60b4c2938049019e38f40f6818107b201542dc82ef10ca30b40318c2481d70c4c36282330172162c4bb83b70b56037c244883f012205342c8857f01d6010c296853110ca187c656820f095e0ea40c040eb8656037c3b88489012203aa17ac3130d8a08cc2448091126237ec4ad80b905ea1dc406f858b12ee29b419e832b070603ae0318d151ed212bc331831701d6388c1238a20870729b4244883f0122010c52185310b42219465484b319590c5e195805b01d6019427d42f586260bd2119c8330d6a20fc01d817707060c5c4ac82331c2235942a7854914da010a184cd6506121ad441983830a9e152402d4309807620fc0bb89591c2235946a3828d005a37cc18982670612048c1b7832500961d3c03488bc86130c2441f817712b2384401d8d651a8e0a344a288df13760e5c1198521078a33cc7cc814d01ce29ac7c243c58076012477243979aca0f141cb83b514da3ada1e2c03b086e3e621cbc83f14d611242da848d14da32a2184c83f02ee25647088d651a8e0a3435684bf136a24ec4be89451be6266418987e10f061e2440d8337072e049c2748a6d061233cc6a1814d0a42290c073874f0e4616840c588871d390e5e189812306de2efc4b7842706490c2641f8a6d1a863da43a7848d0cc6112422685d70bc2168456e428d85123d2c3a284e709e22dc41cb4177907e0c4c0bb828d1e96139c2788d650512351c3a28b710656350c091836f067a1d3c59b8324851b10440bb86b7062e20d440d83c51aca3134189883f023e0cfc1448d47051a3b5c3a28309133a1c7c391868915c20ed42938eb686130cfc08f83131262394447f82730f0e0db41b8836f0e9e1f842d8801b0042061a146c7450a4215143918f47133a0054498901082ef104441f803b005a1ab46b28d470866135c290817709960c24035855b00920a322adc41100761ab4219883f1aca351c26b8177005a132c184855b1a6218b41588015081a102c56781f509fd156e290803b005a0244177827504ee3e9c03580491dca238c6fd905d15ea02ca184c8271aca20fc01d853119e63adc06c80e709d221942068405061200e4540427984f20bba0bbc03b08221ab40bb44d78d5a00b411984c8894b1ae421ec03d04e110de2938a6d009225b44748ee4886700ec20886ad1aca351c626802d099200ec356802d107e08cc29084cb0a0e0bcc3a28723133a268c4cd893111ce10cc7d3806b009231c477244338626350c274874f1dbe14b429886291139104641f803b0d6a20cc70d83170a0e00b41c1823309890e0e41986b5086d08ce27384e904650c4e01d868b0eda1ad418988330706256418b802d1faa132a1c1c3130eda0e0c207c75508650e0e4cc876d062620cc35a86910d2a20fc26d871f1aca351a12cc337029606e40dd8107040a096c12c82af0faa103c4e443178a2a386a189c76f01be1db4348869500760244244831309723ac42c98587107e0ce40e0831709ce018c1e08e691ed212cc0f0866301d6091c5a543178eda164c0e08339023e00ac0a584fd0706148481f43138eda122401d802d062e20fc18984e709d208cc2908739023e0ce40e08e0d07071a4434a894113460fa47f9872686270c5c41f84890ede037c34a809107820e0c021853110ca32b425782d9075231241898c7687071a5418b883f078200ec01683b709121db435a876f01be1a2c048806308220e0c259843d01d6157c2a987030e0e206c15c83fb1dce24f221ec02d087a06344f7443d86de0edc2c581910be903ae6a1883f076e12240a680eb0bfa08544328c8887070c5c1db8691020e3da41b78557129224c46fd838320521762208c317076e1db4348803b038206fc0838f6906de162c81484a50aad0f061698527173d0c5e01d802d076e12243b686b50ede1a4436687551d263ac400c83c109ce018c726873d10720b440968049087a0c5c0dc815705b21e6c509831b854e1c1218bc049005a0edc3b686b50d221a2c1338411062e0c6c2248949128e1d244959047098d104603584ef0c86230c4a58965082110f603583b704ce047c0e08c71118625944a3841191ae138422680bd12f10f063b7876d1d620064749803b005a0edc24480df078213a450a83e714ea0b644f481c102ad0f063aa876d0d6a1dbc3b4803b012200e43f686211d4a0a7c14984d70246162c19c81c117860e0a1cbc33d0655037e30e80de86bb1b34168843f0e7a1cec15b806310a617f44fc422386e2162c3ef822285eb0bd42c5430786e2112217ac83d06e21f7c3d54177805a1322070c0df10ca20fc0bb877101c20bd4244843d19b628b4312830706ba1f54667888319b21fb43de85a5198d0d7611281f5176d0c1e66d8cd50e0622141838cce85eb226401089ca81c3037c432883f01c21dc406f8489087a0edc1ea8c8881c305dc1b780df10ca20fc3b880e105ea15241ae86a90da20e5c20880430a4e31f21aec4bb097228ec2748a0285eb136c070817706de037c432883f0ee2291c63f83970da21aa20bbc17706ba0bd42908043078215262a88e1a89b71d141e0cd650e090bd606f835d02ee0f0443282f5086e)))) (q (q (ReplayFast.packedGroup 6 0x39544e380c506e22aa2062c04900de24cc01d806b034624d401d806b04ce03141ae8029005a3d1a062c935018a012406f8df3135e24cc47284bf002200ec0028119023e016c7a585210a5e14ac3568fa713aa00e42da85f7113a16142bc87d900f607fc0e38a51078606da0d1c0df097e1d5400882670076139c10e84ef023e15540d1421d805600b40d1c6b70a2a0a24381858f0bfd03166e7803b00d6099c09181a3118d0046189826700760044091836f018a0c9449a821d00d626b40d1c35d0b4a00ac0d1421d80220314091808f043a088e0968c448023031400841f98072097413181ed1f0503161db838280230c6c008893500dd004618d806f1caa271c1c184fd1ba6251c1f4803b07060c6c46d86b5062a00b40478755081e239c244806b04ce049c11182d10092004406280f503f21dc475886cd05ea0db41888411061207b42f487ce85eb0e0c047848903f21b340938755062a0bd4224844705b220e40f68c2104c239342a183e683f320f418340c58706023c3aa848900760c6c03580c9018a14840f68411089220e441e81f888230db41b8902b0301103e03580f9072f06fc4bc42238446023c3aa848901be3ac4366901500321cf415b806314ea1ce450d82d902ad0e0e047840e86bb0124008406f809201ba18dc14d011e1d542998db1025a259c7f78ffb0e7d0c662a0855300850c5628a8593063224d427e808f07d20c5218cc5150b261aec18980b91066386a18ac75517e503ae037808f1fee03ac1898edf0656023c09681ef811e14cc02184e71fee1d5439e873f188a1b0441c83711182168454e8ca882ef1234079c0f9022e2a4a037c03b00d603ac04787550626099c037836d06e203cc0bb8d650a9e0a2401686ad1f8e13bc45e88e3136a25647d380390b6a07bc19f904f09ce40820f7cd650166004c00d8da70e9e0b441398f31066e3a020bbc3710d9a037c1b68313076e02e413985ab066e0cec35a87711d6240ac0f78019097a06040c381570cae2f9a079c0eb06e20db404787550122001408f8311063203cc2448177202a3ac42c584b9096e0d7418a84af05b2345450543158d6a28245098a050f360c6a184c6b5091202443f784af1412284c5028793063508ce25c8489012228dc5128d15095d05de189881f02ee0ae46c2893d1ca207363c3878b0fc21ab42c44177903e037c047875506260a2418b85b501660f6400d85fd056903ce04787551aca153c1448311023e00141b8836d062603cc78183170a0e16d422f870701661a7c35c804f1b4e3a643fb8a4481e71ab418880051036249c38285070d3e132c25f89b50f121f643f08e9880df03ac0478755062603cc0028119023e05dc18f8337039a01bc6b28d310a9e0a2435682330fb62aa44e189bd097e255c26587830a0e249a119c2d104663244740803d0066004c3aa8d650a9e0a24356803b06120c54242842910360c5c2da845f01660e0452243178d5a1f847218fa6862b1b343aa8447089207b441c81831c9a16843f585b486131ab44a4894b0e9223947d384c91dca0a66273852100b508ce01d848d03e63cc471b844680df0cdc047875500760244244833b0d6a0bd425981bf00de08cc3308663107a1fb414c42f5811e0bd406f8eb10032055c0e381890a5e215c33985b90412197a0e6c337011e0c4c0e6833b202a0bd62c584b70fbe168c6fe423380d606fc07c81f31afa25e20e6c07b00fa005400d87551aca3a042a781f302ae08cc17a80df0d9a07342978f7885eb1b1c7b942338c1a15bc5f04177823e0014047875506260edc3a783151aca01f403d854f05121ab40bb87db1f522aa20bbc6ad01be05dc4da84bf09923e9c273889d0a5e016a0bbc7890f161f643f0886d1036220401c889d10ae343a079c03b00d603ac04787550626099c1908325066e0edc3a7862d1aca0054168854f051223fc7e38e8111c63cc2075c08f0eaa0c4c01d812306de0c8419283371fee0edc3a7862d00d6011c6b28021002a0b442a7828911fe41744718f3112e9023e04780eb0626099c01d86c502ee0c244ac89610056047c19f8df304e635941da8eb700923b32047c6c501d608cc1b7836d01e6037c1cb881f06760edc244883f062600ec048808f017216ac139800b001a056449583bf07f20ae40448d4705ea06040a68055145d0bd60f6872d040905664b288e1051a0f6465481ed02b10a362d085b5096e138a047c0f301d608cc1b7836d103e0cec1db8489107e00ec4998df31ba612fc6cb8939128e0efc1fc82b90382023c6a3828d089a3e9c7de4233876e26a46f98dd31272251c1df8ff3116903ce07583710d861f6c5358d51137a265c18440eb86261b1411983b705ea2524075837110ce3f5c1db88b505a6350c41f8489089607b41688383029a182430e80e9086a03ca075c2f5129224f43628233076e122441f80df01d60e5c49989351b2e13f418b838306da10440f6820505a61132208c3d90b4216d41f48127096e060402284e287d300ec1e2c02b023e384a04fc11f013d0e5e1db8489107e00ec04884b3037e0e5c43286030c220f540f38b3c872f0edc244803b012212cc0df8c8914ea2d421c1c3b7091220fc01d8091116a112c16882d303da350c0a682b701e603a453a8531020e219425981bf16a10c5e1db8489107e0c4c01d836f0c96) (q (ReplayFast.packedGroup 6 0x13c413ac93b046715a428384c683af088c068c0c3002202440eb877301a202fc0f78231895e0b647498f2881a302d40fa8047007601ac08d802b107e0b4c3628527019e238c47488c3134a1a5c39340bf83ae1ad405a81f50076030c0e08489002207bc06f80d1017e27dc0d489e683df02d408d803b005620f436381ee844f02d40eb8587031e00ec06181c1023600ac0a288f51c3a25420ebc0b503ea011c01d806b01860704244811b0056004440f834101d612e435b814b11ea23e44dd8945127a068c1ff83f918ea034415c83b5107e0b4c24a82b481d71ab40a588f511a222f44dc86990f15030e05a811b007600ac008809101860db44e58c3b1aca2d4c626801b00d2008400a8023008e07d4168827505de22643aa82890d5a075c113823111c63e3c075890118ea034440889cf20a908c608d87491be2293c26a8172844f07d4023811b019e238c46189fb044e08920ebc0111396008444c8d651876030c5a9827501220bbc3aa82890d5a0b4405a81f5008e008c00a806900360ef41b6811b0a42033c075890111c631d46f889cf1852204464740d589ce293c80484f10d8a0cf2061c0b5023600441de89cb1876008444c833501d631d205ac011012204c405a80c3107a1f6c11980d510ce075c3b08307077a272c6b28c4d04620cd46cf807d05161a7c3bd877d100a3204651842d087633645ea8413096a082470d85190c3d0c1e008830683af0354119801103ae0c1e1c482318022024461d82ef16a5075e0eb8233002204c41de8d65066a1a7c38241d78186035411980b50fb620f40088131007600ac40d81d71aca0a220ebc6c30ed61ab43c189af136a26ec25f87ab077a3594265836d0a0e0cd434f870681ab08cc05a80c30fb61dac0088131007600ac3aa80d5066e075c40d841908160a243568f030f12141c4d7870713761a7c7878aa883af035419b8755046602d406187db0ed60044098803b005604fc3568789135e26d44dd84bf1552132c1b685070e121c0c34f840681ab08cc06180b5002204c401d802b01aa04fc35681d70a0e132c4ac89bb15520db46f041d781aa1d5411982f2827f1d5428a8ec281ab1d5411980b501861f6c3b580111036035420a856105120db4356823081ab08cc41a88270eaa030c41e80b5007603540dc81bb027e087c0eb864f04b904fe1848307188204fc578430780720c1c09f8c6111223172184c7db1006124c32d430780722c2c4488b0681ab08cc41a8755018620f405a801102620354183830916a103561198827016a030c41e801102620c4c10f81d70c1a195406a8183044e311a06ac233104e206c05a80d501850c4e3aa87db0626200c5ba859b083a0a22189c8350eaa04c401c831311220c245b94313906a1d545b78309883a10341448ab706650c1e1198835104e1d5406180b5043e1834297864f044e14542b1859909e108ce05a80c30fb600ec244881f068207041198309060e30fa184c83d002204c404884af06f20ec46cf8c63030a361a183c489107a0c1c62042338076070405a881f0912030c3ed883d05b208cc66b8cd9060f203c09e4233875e0dac14b8804827b122441e88370c0618ec10f8b5081c3207c24487db107a04f440988370c0618ec6c38b50818702d40088131007600ac06f8c7508120e341da89db1192030c80480e10912207c0e08b3081c300442ed40c380220ef441f80110076122440f81c105b20f4406181e90c0618ec4328cda8187207c244883f16a22d3c4328603106d02d60088131007602443b981c9113212240e084af016a037c204809d071a0f4405f883f018607a42688b510b72196432e8b470316149c0a640c38d6a180c41880e0817f070435a80d10312279c30181e8816b024400881c902622264257803b038212243b9802b060e0ccc19a835106da0c244338967009202d43128dcb13ce078405f80c309ee1ff479b40c38d8e168c2748db709c502fe00c801f002202443cf88110fbe202c2748232816b0c1c184886712ce0044098877306660d4419a809103922264257803b038212243988a170e661b2415b82b10f3e0f945a38b25018602fc58a8a57016a044a184c01102621dcc183833306a20cd441e809103922264257803b038212245168b510c4a0784188879f0612013c3aa83a3022600e427c88110ad6005439a82b686231d8436f8cd519b21f7c4458039199d0c2600883890da50c1e41e8091002207240988899095e00ec0e0848907a20c1c72c8b50860f00441e983d1012207240988899095e00ec0e084890ee6219c10f86030a5e195432e81e913ce2c545a386250e662c940618bd085eb1a3c34a87aa843b274436b41ef809616a41ba806b13a2241c48584ef138e26020d1c83d0fb60dd42d487ac81d70dd436389d1121229aa06ac8030fb620f42cc86030c66087c68b408f8376051a008c08f002103164da878a80df04b439e873f0d821b3441c83710b462302008c75500de035414480111be624e40628d648023035403780eb00963fdc00883131dbe0caa06ac06f01d6002c7fb80d5200a088a06ac0110d5a01bc299804301d6012c000804509ce1d544998e55097e271c52784c71f4e049c0f7850700723e642b48aa901aa16d40c14119897e1552075c06f002203ac6f989391b6203167fb801100ee0efa037c01100de) (ReplayFast.packedGroup 6 0x346008808500b211d401a8c5f043e361c15640bf8022021402c84750c06188a051c03b014201dc008803505721d5414480a703e606fc042805908ea20f45a88bb703520942050c2b90022021402c8475107e351c4338a2d1882307c1ef83ed191203843b986b50d520c446974059806a00441a98c65068a0b6424480a1107a1f6c02c8867145a336440286af0145016601d8011006a319416c848900b20ae41a980a10fb61dac41e8c5f0eaa01dc144802d0d5a029c5a081bf03e626bc4da80e1128a2364158840f05a21a7c2664059802200d41a9808518ca0b6424480a10fb61dac40f8337010e02fc02c832b1fee1ab414d4059817e004401a8c65012200ec1a982d9091202843ed883d103e0d1406880591006335c4078ba880b302fc008803518ca024401d835305b202843ed834500b213dc27c84f1014e20140bb4059812200ec008803518ca0b6424480a1017e0d4c1a2883d01a2207c02d8f4b0a5e029c10f81f3101e0162068c7550fb6207c66d8cd90e02200c402803905461bac2b68f4b022e029a05fc011006a319416c848906a602843ed883d103e0d144338a2d19b6336437e880501471b7c354877b01a102860088085071a037c01a8c6509120b641a98c5f014220fc051814d01a2219432a865d0315028e04280a10d8a20fc008803518ca31d404e838d09120d4c40f8337007601ac02482d30a4e3ddc0f681f31dea05643f084b712ae1e1c34a83c08143004401a8c65010a31d404e848906a6207c19b803b201200b408581bf1661021604280a30446021405186d709ce00d441e80a1016b1f6c3ef858a8147021401a80a31c1e365c4e181a30a96162a051c83f0146122401a80110122037c79584af016a0d4c06880bf10c9034640f8ba919b502fe051881f0122004401a8f2b095e037c2448603106e336c32e864f176a07c478f40b5802231d4362803518be02445208333076a02d402d84e7017e25246fd833d09ee13e42cf80c38d720af421e40bf907e028c042855703f6041a05ac01118ea00d462f8331066602440518f2b095e037c41f8489010a0754298852d145a0f4444e85a5198e1f2c3df8cd90fc233aa051c085002200d462f8535113231d40d18d991c1d02160258011006a317c042853511321da463a87db107a16a436380a10532338a042c0b505a207d401a803b0122122404284b3037e078c07c8b1514ce1b8449287b103ce2ebc5d8863b110a028a042c011010a00d4085883d0076029c7a5859309ce1dac63540b5810a00d400880b5107a042c01d806b009607d404280b5107a1b3441c87551c9a148406788df123a024400880351e5602fc2578489037e078c07c8347048502fe05a883d002231d401a8534816b0044042803b00d6012c05a8f8f006a07d4067852100b6042c2738011006a317c1ab8c6b014225b43b4876b0fbe253c26683530912397a05ac1f5009600d44718dfb13da23944a58011006a317c63a80b4810b07d401d806b0096004401a8c5f107e0b4c29380cf010a239463a894b016b13342448534810b07d4023803b00d60dd401a801105a6033c47188e512b6252c0d18d6f1f3d00d60b385210076030c0e080b50056004404880bf09ce034429885330d8a021425c86b71e8e010401a8c7b11ea384470788eb01be348443286d10d960dec739408582ce034429986c5107e14c405f80b5009614842748039010a0dd44338e0f0b5233846cb8dfb0d2a1dac4e1899d0e3a3a2461c85770b81021605f84e901a200ec0b38521018614cc41f86c50a62139c24480b50236037c43281d703de02140b380c301a214cc41f852d0a62122405a8091040207c425981ce810b0704015881f06821ab46ac88fb11f212fc49e84cb010a0ffa100c107002231d406f80390b06280c6a083d104020ccc16c826083df00e40e0811b0056031c5dc896511f623ac6ac85a105d5075e01d80c30382122405a8091145627c425784b30752092c50889e302be27f205fc0b50096059c29080c3002200ec04881d70fa61dcc11381ef060e08c405f43078076089c03581670a4202d4015883f0d8a0f0434b8872844f059c0eb80a5016a012c290803b018607040158533107e1b14270830712ca37ec01c893b11ee26746c684c9098a041c344850707ee1c720ebc0b50096059c290803b0186070401582270a661b1418984e082cf00ec06181c1016a00ac068804309ce075c362816709e20cf4189c96511ee31ea0b3c1d70d8a20fc068804309ce00ec06181c1091202d408d802b00220c1c0b38d590ee61ad4189831b062a1f6405087ec8637034401d802b016a030c0e081670086139c0eb86c5060e046c6ac8d8d020e0514189804b12ca251c27181650aad0c560e0802b127624ac26484c506121a3404280c68627024406180d1076a3adc15e804309ee13e46a182b705be0a940eb883f091202d4008877319260cbc2f28b350752219c2d48cc682cf034402180b50076030c0e084e703ae1b1418384f909ee012c41f84890022024447a88fb11f238444a284bf127a0d5c2718a4f1a8631d43f686b502ce0ed475b82b7057a0b7c1bd8c93065d059e18482b91ea2351c0b3844c86130fd41fd833710361e72183cbbb0b8a0cf20ebc1d7107a1d54068804309ce02d401d802b00ba383c7368c6b031e2594083868b0072))) (q (ReplayFast.packedGroup 6 0x37e07884bd00da037c304859481bf05340788c9d046e12ec25e82151fa6391a055c6c5009229b4293896512da3bec49d88e9000600a40168dad00e2141c79a82d3019a033c05581f303a103763628d1b0d5a04c42d1876b0fba26843c483370662367c3be80b50092149c6718841078d034668d80a30d5a016c2738131017e1b1c2d1876b0fba26843c4833706621a8c3be80b50092138c6cb89c30dc502d6098814d030e060410a85ba81470cac05180b5017f1b346dd80111bcd02d668d805b0d8e168c6768d97138620bc41c805b09ea14543aa86b70e7e1c1c72682f71e09028e02d84e7065629b46cb89c30d8a346c27984f50092149c4b688e90122168c41788390ed63be43ee8ac5026237441e3877d1b3e0d144048cfd0b76085c23e8483093e0b7479e4091807e04c41268f3505a60244627897300e2033402a80ad01430b2479e4091802201ac4ea80cf01921a0c0f680f502a6096a044c36d071a1b1c7b884dc810f16842d186cd10921592042c6ad0b1501ce1b687b2806b179401a814d008a16d436385b30b4200e4008805b0a4213944b688e90ec601cc3ff8ff1092e0b4c07a80cd00d60322039c0110ec616d43638035008a168402d852109ca25b4474817f00aa05341528f3d0bce0ecc4ed84a90d3e275428d8e82806b16d436385a10072004401a80f50bca01cc1b6879f0ebe1ffc2b685890b161ab43b585071fe2146c420802d1f1101ce098818100b603d42d785b3007200443b18f4b0ada146c03080f9092e029c4aa406180221d8c2b6850d00b6083c07380dd00c101663bd8db8806b179409885af0b6600e402d80350a5a01640c082050cd6083c06b80e700c300443b1856d0a32399202cc5b50dae210402d85210d8e168401c801106da1e7c3af85890b161dac35687b319c2270c0008009097e2364265850718761abc2b68e83072e041a01ac05b0a4204c42da86c70b42004402484e51b2e270c01a81ed03020db43cf87ff0b161dac3d988411fe100d62da86c700b614842d0804909ca25b44748aeb1b91004601d8011006a021402c8475107a0184242848d0912324474080b5005200fc0f68205041201ac06880730b9e03d43d88087011216842f286c70092016c045c5211b91022601a805900c212242468c91010a02440088475107a02d47408013006600f401f820901a200ec0148073090a173c3d880870b1603d4102806b03da02cc1b6879f09ee1b1c024805b14d614843a889c2810f120404385a31a0e2244684408782fa15bc68d8595100618cc68888891a2d01ce33080390cf224943ef807302fa15bc2ca8d1a80e7168c2748aab1af2022c5b440618022021402c8475107a00d4039808700c2324405a80bf041203446208b5115e2331c1d08089199e168c01c40898b8e18f4313891b033501860438011010a016423a883d006a317c01d8091014215746cf87db06f2018466c8803100a00e415184f7199e2bc402d822f04762edc54b811701ad01860428011006a317c02c80a11b3e0de41c4807307321a7c04481df010e11d4048886701a20e7429786550cba016c03080a309ee1b6c0098cf0814301cc00883bc8113021c008808500b211d441e803b0142037c5a88089152e03e404582af1965037e0428059006a034432a865d159e004c36d40a1810e0044042805908ea20f401a8c5f00760244492808910ce034429786550cba016c03081170141028e3ef86631d3e332a044cb51199e08d4578408780e60044042805908ea20f401a8c5f0076024404380a3096a0a7c150828b052607241bc83b10df21f6c6cf869f080a10042018c0716ea022438585610ab22ae2051c073010e0044042805908ea20f401a8c5f007602446488e81002600cc01e803f014602d410281ff049e094c05f81870f3e037c1de8011010a016423a803507321dec2d184f7113a016c2fb852b0dce125a06fcc9116d22aac5828d0718ae189c07b80890742065c600890f0802232c64c81a5038902fe0428073016a004402c803518be05f46f040b5806a01640428e81007a00cc0098c91002211d441e8c5f0122060c0c085a106da1e7c05a803909ee162c12d805b0ed6041c36385210092338205ac03500b2021474080110026317c64881830ade00fc05185bb08e9028e04280350022016423a8c5f041219cc0c1818104b616842d9836d020e403436384e900923bf2043c059010a004401a8c5f0122034432a865d010e12d474080130305021e1bc818480e70044042805908ea20f401a8c5f012201cc25781c906f20ec440f87db06621dec5d48d17030a0342039c011010a016423a883d010e28b403987df19b2200c3b981c910161ac436f86a880e7021401a80870022016423a883d0b0a01cc0dc858b010e0044042805908ea20f401a8c5f103e038466d83330ef604f2039cc4116a20f841f8858b075601ca043c085006a034432a865d010e02860a686da810f00d4008808500b211d443380d10a5e016c0c28379096202d4008808500b211d406886550cba193c01a88670a5e016c01d80bf0c22028c13087b101be09740dc860f0142021c6688cb91996330c44284670b4604f42c540df975a2ebc5d885a3111617cc5d940a3837e07cc57c40a1806a004401d82b901421d5403b8289014e06fc0f980a3017e0344308865d15f1) (q (ReplayFast.packedGroup 6 0x346c01d852109ca25b44748d4f1ba20f1c79a8d0d0d461a7c6cf804f00aa1a1419b834f068a0aec7c982a50ec63cea044c131006a38841c2804900a205b4290852b0a5e01142d085b50d8e139401a813100a23884024803b0a4225b44748d4f1eb63432022c3d90422227201ac03b00a21484008803500d602242c58589014a00b40228d8900921b1c3b5809105a2029c07c89d503e6070c4708dc911aa168474d8ee30db5024602480110b120214016858b007201ac3b180a109ca16842fb87d91eda141c2b680f50192238c4708e5111aa0242050c96d11d226540534045806a0b4c00880890b1600e401d806b0ec6014429080a5010a362442086c3008a16842d98049092e139407a8fa2808b1dac016803900d617dc3ec8f6d0a0e15b407a804511a626bc048c78907de1e0a022c9bb11be1eac064836d008a02ca044c03b012200b402880a5006a028404480110a4200f43b180510ee6346c1a9841f10521e7415d82bd0e061fe43cf85411a650246050803500763d2c2c984e709e613d453680490d8a365c4e180910fba168c56240a1807600d4035801100a214840438049096e137c4b68d9711d2270c4ea810b014e1b1c2c9882f0e82110422180ce8113004401d80510d561adc0168089096e021c5d140898d6a00ec35b802d006a0144290803c80eb1b0c030c0491df500f60248508806b00ec02885210a661b1401e86ab0d421adc35a86af0d7200b401a84b71df62e4c2d085a31b1d00d609885791cd6364c2c680330f3e00d201ec051029a00443b1803b026200f403085410a8e041406b8109020e1c1c3818f4b037e121c15c881b105200b44c6893d0e923e9c15e80a2807b014400887630a4204c435186a70ee61df463a8d93065616340528033007a00d40508f3b0f3d00d60a680b5006a02ca030c0510a661b14008803b0a4204c403084bd0c2e18142bc80ed096e01d429d85151a6600b46c9858d007a02243568b930b460e340aa824c81130d4c4148bf880eb014425b80110ec614843838703057220a403a8089071901d601d80510262199c4ed81bf03ce0d1458f80a50655018603080510a6214b40088763026201d43818829105a187c0a983d10669054e0288521071a0cac05280a101e300e42b6407580a214c429681310a32187c1e88075041e0ccc0a981b680c30144298814d00221d8c29081310c2a1dec41187030e0a14f429d8515063234cc15d82bd07a60a3c2ae833500c20284051c0350db500ee02881310a36028c296853101e201b464e86a1097a391c0b6803b104640ba09ec05505d209fa076c4bd1f21028e09e875500a203b405280e10a3604c45de823d0c8e3a0c170869f0d421ad43578f3d0cde028c198413d8a3600dc098807104f637143238011015a39743b180551d061a8432440ed8a3601447a586b7125d028e02880a501c21484050803906f20e24008875900a208f409284ad01460ca41938ddd1d661cdc3ff88b881c3043469940a380a214bc2958037159e072c48240a189d202262d1808881230e3419580510a4225b447489d50122042a028c13101420db41c2838d00a2038405188990aba0d4c3b9802d0d8e004402d84e70d6a1644414858b0f3a168c3fc84fb1b6e00cc271815700920f440f38f688147016c050836d071a0384028802d01ce13dc27c80a301c70aec4c840e181420e3402d84f10b461b1c1b6832b19da365c4e187410b25028e02880a1070a00441bc838d06da016c3b18ed70512107c01680a3076a0c9c1e883bd094a039c27c84f701c61e7c52283d70e7e038456740e78d8e38ea071c3851a8e0e344208011083e1d8c14486ad07120db4273803909f213dc3cf8d9314da149c071896d17b230244a783e30891038e5368e5d04ea2592051c0a1070a004420f876305121ab4028802d071a1b1c1c4805b09ce3adc15882b50092028c53685271cba259477d893b007208ca051c01505a20124028802d01420e341c2805b04ca3cc447187491f4e13e4154405181420e1400880a30eb21f3401b805b00e2014435284bd1c9a213c4238be31b8a0aaa028c0a3024a02841bc8de3070a08f4256848700221d643e68037071a0e2402d81310c920144027817f02f22eb42d184f70f3e3cf41668271159e038c0e580e1909e2412051c03701420e1402d84e700e2028c0788a6d0a4e25b44748dc50a36033405640a3870a0e3442083790712378c05186a10a4e0b4c5b88a070e8a26cc068c51b0e0d028e00f8071046e3da464e817d090e03b416b84ad13be278450f823b0b4600e451040a180b6028c06880a109e200b4024808509ce179426480b307b22564009801b1c22237c53680e11eae099410d8f31036a3ce2070c21704120044798875905a206ca050c0a30af2034402d84e702622df407085b3030a02cc1ec801b00aa085c10485f301421f440a983311b3e1a8c1da8f7514da2104169896d129e34e2070c0d100b6028c27b84f90072179405983d90036015407080a117c6143c28240a1806e13dc27c8acf01420aaa070c1310c3a05b43bd803b0436276c08781d104c612ac79e40d180b6028c0a685e50165028e68d805b09ce04c405180d101ba1024126834b076a0cdc055866701be00b40df8fa712c2250c6a184eb0022121c3b183f907ea206c15c870505661a84357875b09f5) (ReplayFast.packedGroup 6 0xa2434e802f00c216d4288409d806a00ac02c85270d8a00443b1809d014629b46d7896510523f8414140a38022139c2748d88813b00443b18035010a07040358059071a093419b85270d8a10241e88c75013a012416986b7051214544cf8703127224f441688291c22237c47c81e9099e13945368995014607e205ecdc50a3a25ca02cc0bd002200d406680f500b2056c01c8c9e80b302f402c838906da021401a815b02ee191c01c88410d860044177816705f2385c45c881b0fb21fec1a0876b0f563d9c3c340cd817a01641c4884105a600440428035019a043c34180f702b605dc54182ef1366059c17c829114f222e454b83e30ff60e9c54441778cb207ac43440f78022033434180bd021e327a066c05906da21041698085090e07cc227894b11ca149c06540bd80b20db442082d3010a02f424381f3089e252c4728527132902f600880cd017a05e407b80bd019a0044042803502ee07a40ff895282ef004433d863b0ec6385a0b3c2fd05dd03de05e80cd006a02140be80f703d2180c304886881ef184430e8868817b033401a8085038201641c4884105a6004425582ef02ce00e405e88a502ee294c5938b29157603dc1cf83a5033d05de0088059071212ac1778085006a18d437081e8817b00d404281c1165a2a0c1258b8d017a30b438681e90c220f440cc416782b600d2066c035010a07040158059071204c407a8e5d02ce093c066416780b20e2472e80f5006a02140e0802b05a604c40668841041209245968b2510d235c44078b2307ba2caa066c06b0d860b4c02485270192238c4708dfb11aa13940498ee319f1016636182d30262033403580590092149c0c381810b4207b476284e482b7149c02488410d860b4c2d1816709ca1d145af405980b200d404280cd02b6004402a82ef1366397417c82fd02ee05f4750867b0c76385a0bec01102f31a0c13141778382121c07c81e114ad016601a8085019a07040ad813100b221a430186110cba193c32c865503d2062c02a82ef1cba149c17c8a5901f2097a066c15b02620044042803502ee0d046e280cd0d6e25cc627870700aa1d9417740cd8ed61b0c008802f0d5a0124293806100721d8c28d8feb1856206c0668e4b0f1505de0ad81310ee60cd4153816d8022107a0adc085006a04c40ad816d041205640bb81c10c8d05666b8815882ef056c01a808502da07fc42082d3165a18d4042803503d2191a0b6c84105a606f40b686110c3a06a44348b2c82db06f410d86030cba0794596415b8262056c1da8a63056d056e293815b10821b0c169816d0e8a1c8c4ce8dfb0092168c272416d82b600d40b3c8410d86004402485a309ca25946cb8dfb1276270c4ce882f1b7e20a479685150505056e42086c305a604c401c83d90b4216cc0ad80490a4e35c42728c2d12da37ec474899d02161c8c3a2849682b721046098159866a1dec4344085810a176a0a3c1ed088a10fc67c8ce0828703e4694410b81ea032c06481f300d6043a084c76b12ca365c4ab89c30f121ebc19b8f8c811f064c0474085806a04c40858085021200bc0a187690ee6168c0a38385172a054e274874a828f021434f87731aca004465086ad130a1c2c3618ac50a0e3dba0a1c10b006a0424017808502623f9c00881470a0e054c0a187591aca26142a786ab0ed6132c25f89b50f120cdc43541538b46042a0a3c10b021204c40a385a30285051e7f38011021600d4084859b1d5d050e36189ea8213050c61d81091fce1adc25c86a91aca32844c287050eca09e45a94109806a042c0a187730efa051c08441438216021461d8035026200441c28fb7172a3f9c3be8142828f144c2cc41438d6e145470d85150ed61adc40d88350f0e31e44d78e1119d9042e08586b70a2a13c46ea84d2821700d4017813102161dac363803918761e04024814319421d8c02881470d3a1a7c35786b91fce054c0ac85210a4e29bc4bf8f31094e22ec0fc87d90372056c527874b12b223244dd836d0f55056e29084e709aa158c0ad87a90a0e03d47b289c282b330ec3c086c70092050c650813102161d8c02881470d3e1abc35c81531fce1dac01c89d5094e22dc1de8d6513960ac445d883900360b443ec80cf19c607b467c41538262042c3568035005e00e447188e10e92235426585070e1230ac15c82c7080e03d4049879f0376044a0a3cca7028704c408586ad006a00bc3b58c3b00221f6c1c283b9172a3f9c6cf87890d3e26bc4da8999097e132c2838e1b08321c1c3a287550a4e20ec7e88722821720cc7db86b500220372084cca10d6e386a06ec773069a1fec3ce40b599421d6445840a38b96051a050c7591d8502260058142810b1f643ee877301f9014665082cf1fd500ee27387dd0bba25ec70885ec806b00d44038011194e1a7c29a4035806a0e140428089007616842d18c750d9a258a01dc08500a2022425b8533009214bc01a83851a3600ec2908a4312da23a46a78091201215f42dd83d8812300b43568ba2811300d473c8089010a00d41c28d1b00a214846e88f350ed21b0c3ee8049096e338c06e883b1e9614543b184f309ea3b72044c085006a168c79a4085806a0e1401d80510a4204c42c48e21005a012404285a11a3a0f640598d4f11c21a1446a82b91d35021601a8385026202243628e21009216240428051014a))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec36280390076053401a81310b0e00bc0b38205029e406c0c0884106da066c3d9868b0d2a132c38e85070e8a041c0ad41678392003c01d808502ce17940c2804282cf0214243896d129e00ec0a68131030e2b440c1836d108207b4227816705a20c9c0bc417780da08da020c03b029a04c40bf8041071a3efa020c035010a161c1a08040801f00e401d814d006a04c402c8177001e08140a7901b03020db40cb819b8a423da20cbc6c502a600040058841020e096c0dc814b11ea26644dd87b31a861a54332400f80b200ec042800f032e07240c241998d6a20a45f6418580221fec01c81850d6a20a48174185802214fc4148d930309065e007817700b200ec0a68197008216d45684041806a021401d900703c212e424381bd0072053409888410a5201040cc8379030e06042d980d702b2262c1d68b3a8333121c0de836b16662cbc55e823b095a0c1452a4197801e016400880a51b12003c05286ad02ee0164362803b029a04c4420876b032e06643ec8789135e26ec7e087a8833302943568035005e02140de8011007200ec0a68131033223ec25f84cb0302141c06b87630ad9066601c8198832f1dac3568035005e02140de803900760db41bc817d0fb2065c0ccc14b001617dc2d08152832f1ab400888d113721e2c40d8d930ec6061625688ba82fb1dac7d5400f810a01642438035037a05dc362803b029a04c402184e702fa05fc01786ad149e25644b0894511a2052c005800f02a613842d0818715a2060c1b688410ed607b412a8719089d05fe01d84f1008505f601d804300b2059c3cd805900221dcc2738085090e00d401d814d02621ad42c385e5005e061c5688183064e21040f6817d12921d242628507205d05f626682d102f3350c15b41678022059a0bbc0590022021401a83370682059e3fd814682a713941e484e2828f1ad430541438cb235c202cce790077016401d8ec082431b0c39087270e8a20ec0b340f38a0e145404d84e920650286367813c813b2a8c4b240919036207c050403b8076027402c8385010a00d41e38bbd05ca0cb415882bd0576133c1b5847b08f20a7c1d78851040e1f6c24880f28077024404e86c700b20e14098852704f600ec7a38013023b01ac0248181030e07b410385a101f2372201dc0350a4e024404e86c70ed613c467687dd0b46365c01d89c303263daa048c05901221da46e8409180b2027404883c70659027602c8c751ba10246048806b006a00bc02c8049013a149c4c18dd109ce1df405b870d0b39027601a802f010a0d0402c875501ee0dac04e82b901e21a7c6e840f78d7209a4078c7050e0e206c2838f02813b00d40428091038201ac017834100b20eb41d7809d01263a6c07a82071842105c3ee874a813b1ab401a802f00b2021446b817d1ca21f6c22d409180b209ea045c04909ce13a4043803901ea17dc2b185a10115021e27384e901e101660438179013a01640088085006a03dc3b5813f012213c467687dd02a6259207bc08700b24022065c09b0126141c07a856c812301ac01581c106821454008875901221aac38387030572206c0bb856d0ac603d429080931ec2234c1fe83ff085e237c21880ca812301ac28a80110eb204fc144881b05721e2c0bb89b50ada23647784087806a02140bc8341013a0704015806b00b20044356817d009203dc28384cb028625644b086831c2223446ac800f0242047404380910fa6139c6c486c70ed63c92048c6ad0996256429085250a4602fc3b58f03050a207441086ef0c01021e01a809d005605e4356805901ee141c26589591c22004404384e90122033405f40f7806a02740158179010a070407b896111a2356400589591c2201640088147010e13a406680910d79051e01a809d005605e404281c101ee25844688d59001612fc4da86ad00b200441a0875900d6051c27380a5017e1b1c3b586f1121a1e2a0a3c039006a021404e81c102f203dc4b088d100563564005895911be004402c817d0eb201ac0988ef31b1215b429086c70ed603d4085904b01260b44771814681ef004402c8035013a00ac04281c102f20d04356817d0eb201ac52784e700923e9c01c8ef30ada148407a897901261a7c35786b909160ae4363876b0e12206c46280f711c60dac4ea89db022a044c3cf417d806a1ab4042834111a6235c708874911f2394452784cb1ab2139c283800b1f4e00e47798d890a421b1c3b584e50f12168480f417982f21dcc01a8085013a0704015806b00b20044098875910520a0c20f85070a1a0ae404d817711a6235c4dd874909961314343868b09ce13a456c87fb1bf220e4427884714060f442fb83350b4201ca0bcc059002220a409f417780221984341848703e603e474d872b0485059e341815b8ada018c2b4415392ae325a07bc039100217dc2d0896b0f150336363804909c5028e2908a6e813b027402c8011010a00d428d8eaf06821dac05186b7019a03463ee8152819b00d40428059013a004428d8eaf0682028c35b802f0d721abc34f86ab0eb204c401c86c7009230ac087810d022206f4243879f066a0cc41da836b166220041d68fec8147004428d87591d05027602c8011010a00d463a838d049a1b344248aff0f9e1fcc1b5826f04d21d640684059802200d402c8c75071a1b14293809d0a361d8c6e2841f1d06) (q (ReplayFast.packedGroup 6 0x1a241da8153056e135442e413f802201bc3fd80391b2e05fc09f895f1b62259c42488470bfa383c0a685331fdd04fe0bf8d430e9e004403787fb097e20a435a813f0ee2161c3ce83370b16059c044811f0d1609cc49a84fd02963e040e08ca6827f01bc2c38011097e1ad40c1813f09aa038a0c1c01112e220a435a88cd005a01bc008858b02ee107a0bfc06f0022099c024858b0b0e047c22a806b1f0105e66e3809a82ef047c6b28dc506722d0c0e08bc282cf00ac0178c4f0331056e336816e82b30044039c3b7194d01be4b88d97002220a435a806f0d8a04c400780730ede0dc42d188410f66271427e813f0bda23344bb83c5194d04fe3628d970022149c0a984d91fba329a098c6c50b4a012c475852702a501be6cb801110521d6407f807300de0d5c00740ff89d204fa037c6c70b46365c26e80cd0a423fdc03740f38a7a257a039c073097e004427480e38ec620a435a841f0e063714283802d098901ce3b884b9002220a403940d1810a004441486b5001e047c80287710fd21e7419b8273063a0db4007876f0d1625647968769002220a43f480411fb62a92042c01110521ad4007811f1c2226646f990050ee21fa43ce833704e60c7434586950d220db401880d1008202143e8852705a638aa068c0110ee21fa41b6803110521ad43ce8337001e047c01c85870b6a00bc3e8884b108a02244b088d1029617dc1ec84e714da2dac1028a03037606f4287839a811304c4265408580221dc43f4836d0d1620a435a879d00822a9404288fb097e3cb47ed4085866e0044414800f023e1d8c7ed8283005e146c0a581c104b101de18c80e880db041c11540418b6e1dc43f4803100823e0401d806d105212e4039cfdb0c4901b63b187710fd21ad4414879d05821c0c31882af0b2e37b445d81270cce0d64256884c80771b142d080490a4e00ec272802d09d2259449d815880b31dc400f804f1c4613ea020c7710fd200c46c98f810d8a149c2d0804909ca25942dc800f00d62c4c01d8e4500b620a43b285390a1a0aec384403b801e012436285270b4213944b2806b1626164a01ac1390e35003e01d8d93001d00c636688490f9d003e01d804100ee04040a6806d040a03a4168900700e602940188521001e13a402c8011006a038c09682df0d8a02141c6824d1b5e1fa464986b10d963c62042c6c50b4621042f68b931bf61a244ce872680ef00ec020900700e6029400784e900b200d40428193090e2b942cd81c9095900c601d8041029a00c407f806680e700ec0078041200e016401a814d010a010c0398a0f1a2a064c2438177095a083c8188abe808300d404281c100ee0104006808901a200d4042834101c600ec0a58c4b002223e449e88d1137200d40428341001e1d8c35b8515133e1c0c1da84090fba1dac64b40d1811212e43b986bb1ba2004435488291fb5022601a8085038201dc020800d001201a400780d10076038c0448c4b002203cc47a8e110206010c2738159898a04c63b188290a0e0a0a081c5210a6613a46ff40f3806a021401d80e3001e02240a68131028a052c0c983371f5a0814081810708ea14cc031814301d2210427482a717fd034600780e3007600d44ac89611c2223440a2814b03260cdc102810308ea2f4429085330d862bd2044cd590ce23e9a03bc035010a003c071803b0572350c6a280110ec6107c14483411f4e2584468808f040a040c083868304b60fcc31c8ea0808300ec0988e21008200d404283410111010601a8085001e00ec020838d049a056403b85210a661b14079836b01a213a46d740f3810a00d4044c1c1001e038c0088763105203cc14140778082004401a80850382003c071803b008602243b180f300ed02260ac8085071a093401a800f011203441b54159871a093401a80850382003c01d814d02620eb40c082050326121c0f08abe81a312e41c6824d007604c4136858c811334541b58295052e13ea03bc0111aa501063638011006a02140e0800f01c600ec02085330b4621043b180770326121c0688dfb11f202240a940d18382235c49e809b07fe141c40d82831d861dac06840778ec600ec6a1800f0b4614cc2908035010a0704071814d02620814083868301d20b4403b88d7133a026c06587270a0e139c031868907e6290c3ee82a7021101de2d18dfb12b6290c41784e90a2a056a020c035010a00ec00780110ec6010c27381c101c6168c079804111ae248404980f51a863da480985690326121c3308240808337ec47c84e30016052a007c0e30076021401a800f00820164008815900ee070429986d709e2139c3568a4f1e16258436388d11ab2002c00686f082b300ec0078059002200e4299814f993a327a071c03b006a00ac0179006808300ec09880411c4101ce01d8085206e00d2020c0110ff6003c0e480390076021435a88290eb21d4c45d8303095a01042f286d6808300ec1028bd0801f00ec0a681310d8a003c6cb89c302ce01640718041040a053c80d818110821dac03940e3807200ec042803501c606e40e081bd021e106a071c03502ce003c4b2893b0076293c27380430a6200bc35684cb0a0e016400880850682255c47b86c5007204c46ac800b1b121dac3c5878910361f643b18c2b0e0622c438481050d5e038c0ac4167807604c4710800f1bf626746cb89c312ca) (ReplayFast.packedGroup 6 0x266446f815b05a601242938a6d02be1c8c08584e91dae1d140b0c039092d057e28582d30c26181c293872302161d1400386b70ada31e401c415b8a5a010a0acc0070eda1d3c76f41518b020ed42c385751e1239d209bc2d30a4e1c9a037c84b109a23ec25f87c70f8a1b34351869d00de141c180800680df13a427388f511f623e46f9893d00de1d8c3818707010e206c31982b90b3a3bcc48c80d301ae04dc2b9818a826f329c6b481c1026e39da0a3c849109a20e4169852702a21d14391899d1bf623e40a34151909a212c424852705a607d401c804b027e23ec0a3896d11d2054406780f500d6125c64f41478a4e1b1408d8a6d11d6139c2d081650f321a740a48029805200bc0158fcc827f149c01c8d9711ca29b40a884e701ea125c2b5413d85a607d42428337067e0d0463a84a7077a0cbc1b68c291c16113a088c0390fe222c2080c7790fa224a40ce40ff867e0e1c72740fd811e038c79a833b02461db4273805b0a420124829864716ca0b0c47e846d08ca09cc3e889330b42365c41540e389ce023c0598f3481c3300c7cb8e9a81671624035805b0a4200e402486ad005a41747dc88e31372300c05980db109a1fc4250864081b70cec3b688ac8167126464885cf04ba03d46d4408f8092139c0078393011e02cc06d80391f3a16d40ce881f01c202a4356805b0bee0f6429087d91a9e392c52840e18b6a3d1c623864c81b702cc035808f001e099c02484b7023e00ac068d01d078902ce27382e7001e023c1c984e709d200e47ce85b5033a207c05480b301c201542fb83d90fea1fdc10b80d10d9a1f34334804481a3124440f80b70e1a14e430c883711e22d9422980da81531ab419d876d023e00bc0de878b17823562047c39309ce023c06880a9001e03442da80390bee1f64173833f0eda1ab43c48ed1135d02a62da803909ce02cc01b81db01c6006c02780550bee2b3c3fa835b054a0b1408880a881a30e4c2da8f9d001e012407e82db0d9a216409e878f01a21fd43fb80ff0166004c0278cf081ff03e40358267023e00ac0dd80410eaa235c4bc40fd9f3a03e4035800f04ce012429380fd023e00ac5b38dde81fb16d401c83930166006c02780550bee1fd43fb82cb1b4503ce4b688e91a9e0f62047c4e709d2023c2dc85b70d6e145463c8607106a03fc29c8dc281c7076c1aa408f861a0e4c024806b09d2003c13384e7096e3d1c08f833f0056004c00b88bd031623d4047820681a31a742fc408989d2139c25b8b3f05cd0216098800e80e7139c7c3405d8b0e00bc0a5405984fa38240984041805601ac461403189c60a64272400780de270c01880e300e6001c42086c30ede0dc43d985a30b15001e03980d101c60174018806f1266004441486b50ee2164c69e879d0b22162c2bf833706b235a4362897700820db418e831f000e002c3458b8f09921484293895900b61d8c80c8e111c8a138c146816316d612b46a588b2808301cc008858b0d6a34f4071806f1266017441487710f3a0cdc6b4897706b20d7c2c980d10062252c0208aa50fa202cc1ec86cb0da220e44258845029a013c02c85fd05a60a9402d8c111a721d9417d830f0d0615b2039c0d101c601740378933002220a435a811f00e640143b885870f3a00bc19b831d04e60dbc345808512b20222068c0e30d6a0562039c0e3006201bc4e1807310821b0c3b783711b6901ce071805d002220a435a87710f3a0cdc03980e3023e01bc499828101a1038e02e806f11f600440078147066e0d4c08d80e3031e059c0a440e381e60db4071800f002201740a3835302361dcc19b80fd006201bc4a588fb0072161c0178d9d029206e40e081bd02be1c94161813f1072212c22684850d0209746938100827f004402e80390ec637b2079c00f002201740a3835310521dcc19b80fd006201bc4a588fb201600e42c3802f1b3a06e40e081bd0e4a0b0c079844708a2121470040f383da07d4080825a81c7003c008805d028e0d4c08d833700de241c47d837501c603cc0c7815a81e7003c1ba80311082004402e814706a61dcc19b80fd00de252c47d80390b0e00bc6ce81b9038206f439282c308a23b1c22440e3801e0dd40188841002201740a3835302361dcc19b80fd00de252c47d85a70b0e00bc6ce81490382058439283da80bb00c403789c300221f643fd87e910821b0c02e8e33001d01763b78e628063004441486b50ea601bc48380e30b0e164c079818f12a209f402e836d0ee21fa401840f380de24cc007816d01a1038e00888290d6a1d4c037893301c62564708813f001e03cc363816d200a0214005858b01fe35520b6c3b71ac903ce75787e91e162124079413f81c62564708806f120e004409f87710fd23c2c366884913a621f42b8895f0b7a00e209fc6c71c1e40a44e8811b0b15038e00888290d6a1d4c28080111d5e141c3ac806f1386132c26286870d16139c27480390ff637e441c884901ba003c1b886370f6503762d489b080df004441486b51b2e236403780390ff604fc00780dd0b16161c01780e30ea63abc4af82b90a0e146c42481c102f2383a071c01100de04fc2c587fb10521ad42c3802f028e0cdc007811b01ba00e446c89711b2e12fc0b682b91b8a07040a588f9127a1b14025876301c637e438188bb09ce20e428384850196132c1fa806900d6))) (q (ReplayFast.packedGroup 6 0x1bc02d8521019e238c6fd85f70b421b14018406f80d601a6273852702d1006601a80d70b12212406b86c500f2012c3f8806f00d200d4426802d003204fe3568039160624cc25f8d97006216840bd85f681db13e478a4019806a317c63a80190d4a1b2c36887c70662364c0a88f3c803331d401a80d70fe22114425813f154a31d462f87f11b261d8c0a980ed1a42051c25d861f07a20ccc1a7801909860dea00cc019003e13e4082806682a7364c62f86a10d5e1ae41bd815180661d5a09fcc75006a317c6a180d7108a1f24198833507a204fc6c981510d421abc69a875700a63cf20a8cd21028e12ec2d841478ec620b428c8702827f317c0aa8330827b24cc6cb813081af01e40378069006a2124422884b109a04c44b2893b1ba62c0c62f8c75026e15f409e87c7066a0f4406b413d909a01a40378079109204c44b28dd3160624ec09b803518be12e401f852900a61d5c7958d930bd504de0168fa681af28342f8407980de01a401a8849109a20e403c80d7065603ee0a686c5001e0cec1db876d04ce049c356802d09d23e9c4ac8e111be6251412a831f04e60db400586671df6138c24387190b4211340f6818a81af053400783b70b6a3e646d586db1952374c0f684871f7501e642486c500d2012429380790d5a00b401e80390fe216d42fb84e7171d01e642485270092213416986c500d201bc007833b0eda00d403c80d50b1101e6035800f076e3cc40678683021607b4130825b090a22a40dc8079127a14544894079801e24c46fd831f00620db47da406f806a2124426806f0b1201e419582d30092149c06a8f310d06042c4aa40d591c637ec041c4b714d901e64268849006a01bc2c48069201e01e444f88ab009604c42d2896512da374c4858f230eda048c190832502e60cdc1da81f11922108a03cc84d006a21240378589201e012c09885a512da242c03c81231e4501e6041817280df01a401a8849108a212c426883900de3c8c01c86ad00f2012c06a8d6501ae313429382bf044a03d407c8d1e81af35946c08d4709fd035601c808383da07c40e940798fe200e401685b50bee139c2648ca11aca25646268e11128a2274536876300f23e6445d84851ea101be0168069006a2124041806f09d23e9c3dd89591c2229b40988fc481071684034802d0d5a212436284e91f4e2e4c4ac8ca11aca14842938e11189a40643b1813105e616dc28c8d4a80df00b42748fa712b2384453681310ec6364c093842b05821a7434f86a10d5e2a942c6838100661ae41524069800e213202cc11b0262063c5504035909a00d400340438d6e313c7a94035806a012c09b88490d8a2134021836f00b223fc4998d9702a616847c384e7098213c2021c763006a046c025813710921b144268c3b068201a4041802b0382010c3568b491ab200e447a88fb1c22387425f81530996293c06a85a10a0e01bc2b687991852041a021c849026e00d461d876300d2020c0e0802b0682046c422884b0a2a052c47a88fb1c2237cc25f813101aa350c01c804302b615b42ba85811a96054406b80d91a59020e1a08c9d00e600bc05e40738a361b1404186b7143201cc09840838096020a034c763006a012c09b88490d8a01a464e81390a3600bc041c6ad169200e46154069802e21344248137006a30ec1a087630236012c3628845109600ac0e0806900863d1c290852d0d5a2d246ac8daf1a8223d403785191c2238740438153204e041a034c02b0682012c27380690a42029427084f100e7259447b8bfa80d300841a0876302362fd46a086770a3220b42b48107031a1b547614035806a0004007884d000e0cfc08f876d026e21146c08273126624d425f84fd1a8601a47d38ffd02961adc10281b9027a1b62034c00f000e0cfc08f876d1b0209cc49984bf0b6a01a40398a4e806b003c4268007067e047c13381371092211401a86891a86056449989351b2e13f407d84bf005e132c22a8a4f0296141c0418763193a021a07dc6c502a61684034c069000d00d642681371092211401a85b5001e001c362876d04ce0cfc08f8d8104e624cc34d86ad00d301a407d8763051103ee0078d6516d60f52034c00f067e047c3b68d8104e637cc49c893509fa3adc5b282b91aca00ac6348170806b003c003876d0d8a00d40a989651ba6360476f4035801e001c07d86ad001e001c19f811f0d6e00d4015806911ea35ac0a58205027b070471688a7058101a6015811f0eda099c6f988bd1dbe01a43a740fb800e1db413386c504aa03ec47a89af1caa376c76f802b058504de42486c5109a20e40248527027a04fc0078007028e29b427284e709d217240af81370112266a0afc11f04ce1a243f282e7135e00ac0fb4147800e1db44b28dd3167e3b7c05c81aa827f04c47048950827b2124024884b109a20e40af85a10b6a046c0fa813f120e231c0b9813d028d057e3f8803910920124426815f02c6003c01c893302ca139c2fb4165800e1db405c8edf14da259459f81aa82bf1fc401c884d1092057c0a381650bee059c003413f8a4e0b4c4b88a99027d059e29386c509ce36bc27841658072001c47f893302c717dc6cb84e714d9057e426813d067e001a09ecc75066e213442480490fe200e441c8007027a0d041de8ca10cfe0cbc21088bb004a1f1c379415b9092212c42688391c22) (q (ReplayFast.packedGroup 6 0xac19b800d0012312c6a28d9305c60af41b0829f05160dfc1d68d951ce607b4105818d02d5010e5dd8d5900b9008e01688bc8033005c7a3400d801a008c35d84b901be0064008885b10aa21640348151008a0b8c00c801110b2215442d80df001a008c35d84b900d2054402282d10a2a164c01585871072012403580430e8a3b0c41981c100b2003c133811f01a101162c385930bde01147a380631dae15ea022c02b0026005c00a9039056e070423780590315010e2938b710e4626744cd8dfb01120212011c00d0032004442c88390046399c35b85151aca1c1c81c8fd10e8a00545b884e71e8d008e00c881f001a12e406f801110b6216435b806919d2008c02180b709ce13c43f080450056070403f800f189634842d285270f6e33f203fc76d023e1e1c5e0814a808b003400c801110b6215442c8f350b1e1db42be87870c3e26bc03f80ba80871b14290853918963b543b683b5006a162425b8937065500d601581c11e122d846bb4023801a12e435b815119d2145400c881f01be004442a861b0c0e3b5c41b8ec30e16151415e8f471e96005c0e081e916720da463a8dcc801b037c00c801110b62164016802309ce13a405b8035001a0124035808f01c614e408d80ff0a0640e440f81c101d5003601a86ad0032004442c802309ce02dc29084e901be1b14063800d008a010c0f78e66808b006400888590046139c27480b7006a1ab400680810f761ee4296885b10aa03bc022400d802200346258e671daa1db419d83b504e637cc4d780da8103008c2748019002202040a985b52075054e04080ef81de00640088035066e0e4463a838718be0cc2077c04b0032037c01a802d01dd04a63b68a3481df00446258e670eda233c40f89b90399020600c801110b2037c362802309ce02dc29080c709d2020402140c784ce312a021c0190022008c2748042810300e406340358032004442c802309ce02dc27480350a5a02ec04040c7818e259431b88ea81770f3476a40818032004442d8855140500d601184e90032004442c84e7016e216c29c84bb0fda00e435a80690bed008e06f802d0032004442c86c501760204536852700c225944b680350032004442c8a6d12ca012406f806b001e31c4093896d11d2149c6a783930d6a235441c80ef0046054c23682b305723a6c7f1812907b1054e093801900220e4c06f82b5056e0ae474d8fe3079604a600f80688047006400883930036008c034818a81df1ad44198d6509b63f445b8403591ee1dc406f806b005a00640088fb9070e3cd41e3832f006a0d32040c0bb01be00b400c801110b204a402581310b4a25944b68e11127624ac4bd8fa70d6a0b8c6258ed502a6233c23784570322041c11580ef10de007c05281b100d233740408a9a82a71ad43b880df003200441718e671daa2d641da846f029e041c11580ef003e02940348af2829f177c0df84910fb20c22094c0bb01be0064008885b10aa0e4c109814d02520602099c127030104a6093812f0266004410982e309d62764052852d048e041c30f866303762d5205dc0bb025216d400c80110726037c42c804914da149c07941298176006400880428177037c00c801110b21b140258129017613844b2896d125623a460180df003200447338c4b1daa06fc5ac849102460ed475686450ee21ad418440bb8252006400888590a4e053c006801900220b8c42c8521016e00e406f8e6718963b542f78491076a11bc22b864501de157c0a987150176306a0a9c491037e33445a68cc91106079c31d8cd2829f006400888590a42149c094804b01be00b41718e6718963b540df8b5920ba11bc46b8f32825300e400c801110b204a42908527020e082c0a780ee8253012c06f802d0032004442c86c509c2259449d81290096006400888590d8a13846fd899d12da00e406f802d10720554052815f00d63ee40a98c75070e1c9c16883c705fe0cd20afc107041615a407787452081055606f804b0032004442c86c509c2259449d8dfb133a25b401c802d10b620e405b815502b6041c2b687450e3a1a24264415b91d2012c03585391f72032428182d11e9d054e00c80110d2e25b44b2804b02a6037a0aac04b0032004442c86c509c237ec4ce8965127625b406f802d107203d42b687450e3a1a2434b84c70102054e06388cf1e6905463e187c70d51053e230886e829314fc2a880b681bf006400880aa81af15b405285688157191c2368b6480f306f46c640698f8a1f043544043842608e201ac02f023638fc0c7814918ea1bd200cc035003200dc0218069193a069a034c0190a35010e01a804300b60064424884b109a20e418780510092016c29080370ec601a4341810f0ad901a616182d31a723714038894b015a239408540438032010c4268007003201442738019006a2124426806900f202ac02486c514da149c4b28efb1ba63862055c33b014a139c3628e6901bd01e605284e700df00e403782d30092149c536896d193e23a4085406f8072053a034c84b109200d400c84e7006e01c46e280690156146c64e80ac80d32d941e88dc500e2029401b8ed7120a0aaa00cc849109a01e400c82d3009201ac0fa806900dd0356169804900d607d4034406f909a212401a8079003201bc0fa806b00920b4c02d852101aa033a037c1f500d6012416980390fe2) (ReplayFast.packedGroup 6 0x1d8c2a087091b8a00b415c852100321ab43ec804d022604140708e9b001e235c3b6833b1d9501363ec87630a821c246e2802d05761c0c357826b0d3a148400c8edd067601d4026810110020a9402a80d308720df413f405580d6045c7f4837d00aa04ea026cedd005a13a40264075805a148406c82dd05ca0a943f980751001020e3b184e700ca154c76187030e1209ac3728dc505763b7401680970fb2020c02682dd1ea9025e45888bb0942115c08b8ed481071d8c76187091b8a00b415d87030dca09ac34e84e70fb20134080880102be0a941be8eea809b1ab46ec8e410991006600380190ec620a4141807f009a15044ee407f836214f47a0404d8d6a001c00f8019083e0ae43b188290506141c28a802d009a01dc03f8965028e162c6ad8e9b11ae1d240038d5b01f206fc01688290506141c04b81e7035e06b40418eda812f292452e85d1098901fe035876311aa103c04b8683034101de6a182e30426053403b404d8ec61ad441482830b16007c28a802d000e04ac02684b700fe3b5415783b51bda054c3f4407f80d63ee44b68194809b04ac41c80c1001900ee41d80c08033162c003812b0d6a007c25b80190ede168c3ef815f00fe033401d8d97009a1d5203fc5a309d6290c299804f9b2e01364e18168807700ec15d82bd000e04ac35a801f003212dc3ef815f0d8e168c3b78049019a25944b68d9711aa24ac4ab88e9138605a43d487af05ca02840bf883906da148439d8d4f03061b246ca802d081e1274247813a8077001c09586b5003e006425b87df02be1b1c2d1876f1a8a03344b28d9711aa270c0b487af0eaa0b941b682891b4e00b4207813a803f146c01b8dc500e23a0c3d880ac80331dc425b800702561ad404480131a86364c5ac8ed51a8a0b8c1da82bd1c0e1694098896d1c22250c4bd814f020e082c08e80e9003e0134029822d19d5004e044800d096e149c024806b14da25944b68dfb1276374c46a892b12ae23a44ce80d10306031c09b83930d6a00ec00c812f0fde01fc09d8013009e0af4138407f809201fa097c7710032164435a8393005a29b46fd899d12ca235449d80490a4e1b14046879d0b7215bc4128b8f098a1a2428381850e8a1bdc39082d1056604bc7d041858d6a1dc43ce88250b220e4c04c840f057a04ec027849d076500ee3f4803b1cfd060e03585150d6e164c3b6833b01be1e1c0e68763051219f415c81bf01f2050c4cf83ff0192353c1da848508fd037e28a881b103e1d8c76140d18092149c362801105a6034400380df0ec6033c030876d067636f428a878b10363b0a0bfc3eb1b75010e02480428253099c0944125808e3f2a075c02f01d5029e053812482f716a4739404f800e013a070c04701c105e663a859e82e30994092416f87e615a20b6c76f050d017602e858a81bb1b1c06e416b805e35620b4c6c31df1059e0358f8e82cb3f7c0ed41418d86340209dc1271fc503062d483730ede1b1c3d989bd0096270c6cb803119c204ec09189c51b9e05cc060816f1ba60c840a08c7082c720ec714415f8ede2bea0aac3752079054e3638e56825f04bc6cd41518b56317a0a1c047180504760068d3a82232c0c0034101801a044207fc143001903ce19c8fac81df371c71740e39326001a06fc9a9000d036e63a846881a3386400340a1871e0282048c00d1d9d023600687d08113003425b86cd017e1d5429085330bf61cec024806b0022001c168876d0112238c49e899502160324067868303da22dc12d8261076e0cec0dc848507ea0fe415c808d10360a246f488b081131db43a48dfb1ca204dc27086b70a2a1a1c65380911c4d006600480190112031e016806b09d206544b2896d12763ee409b82448113022400c80091e6a1b34016806b00920034467896d1b76148405280b30e72410c1784089803200b4035804900123cd4467896d02620202042c6ad1f9d020679a858b009201ac01688cf12da03f45364019805a01240048393024e0064293806909d200f4536835f06b225944b688d511d2013c03f8fe2809f007c027805519d61b2c15282bb05aa369a03fc5270d8a049c016806b01f23a6c06482b905a2369c08e40698a4e0e4c024800d0b6a03cc3e88a6d011e1fb200cc6cd072600b4004800d00d21d246fd8e5100fe06fc00c86ad1f4e16d408040198d9a00240938393001e012400687712056006473e8def0302247c3f685a10b72084404480311486159c0c4407f824e0e4c7ce8fe3026e40aa034c1270726238c4908069205600640df8fe280d3003c0168049103e1db418b8dbb047214846a74019824e0e4c3b8902b1cfa06047f187ed03da3f92004c33700560704004800f04ce047c00c8049008b01ac6d240438d8a149c2728d4f1f690066004800f00320d846a2401984260e4c00683ad18a5002619b8009008600641768c44808712e480480451d6100660358049023607040158063202a00641338f56803301ac024811b0382008c47a8bbb00b900260e0802b066e002403580430031018e40f80ea8087046c02180598a4e1b1400688f511a2384481189b9026223ac34682670d3216841c387d10fb21e243f6401980d600ac02c88f51c22408c536826709ce31d41c383c700320cd202cc1c1005631ea022c36505260da2004c337018e002408d81c100562ee481240098382)))) (q (q (ReplayFast.packedGroup 6 0x7e2002c00312c223744ac8df300221d8c0038647005a00143b6862d1e1200040a88d65194234c467981010e1200541b88507063e05947974005800e004400780050fb21fc43b58082800b001c00189591376003c03c8b530c8e00b401c896111ba00443b1806f1172001401f4079907200343b580dc800b191c5a981bf001e07c424380110ec60aec6c980050562078c45d8b1507a220b40f3406f800e000c4b088d10c8e003c5a9806512b23844008876300c20aec25581150615019608d81c102d50186007804b014e1b1401885a10b52039404684f709f20e2c1bd8f3d018500fe007804b1c3a384425683a9007e1b1c58885a9006100fe149828b053e003c0068f2b02f62c22002c7630576364c255830500d603e40df8c5502dd000e03780610022001c01f80650002003c35684e9026e3e9c2d2851b0c8e37140388323000a000c16880ad024a3272037c061007e0044003806500023cac006876300721fc445c806f0a36191c6e2816f05f612b4087406f807200443b1803f001a1fc445c8061000e01940008f2b001e1ab401684c90996141c0438305095a041c053806b03ea1b1404540658ec6014465081370201018601f80070d5a00443b1802f1e5a293c08084cb09ce206c6508507010e018400783b715c101860088ef30a421d8c3f88007020232841a0881b0d5a012c02988f511a238444dc878b0d2201842724053823600bc03c816b0382043a01fc0070d5a00443b586c7007e019400783750b52012c029802f149e046c26584e70a0e3bcc29088eb0efe25b4420890b0439014e032800f009616a41ba80530fb200fc01c86c7000e1dac35680110ec600c44b68d971216270c06e8141107202d405381f11e42358c00284c90996139c283808b0dad019600386ad00221d8c03280011aca0144650802d00dd01961b880070ed61ab401788ff067e132c0bb8df30a0e26fa029c03f0072001c3b586ad00a600b40328d650106003c0bb800081071b1c1ba85a900961ebc4e189c51b2e373c707803102362742032c0070ed6020c04889af00c9024636389bb1be6038c00783751f85020e00386ad007e00e4029802d00221d8c650806f9e7e1c22032c06f0a0e0192037c0070d5a00fc01c81fd00a5019600386ad0ed600443b18dd680a7001c3b580110ec6146c32380511b8a01c41618feb1d0605bc168881b0d4204340878c9d03e6121c0248053135e1e1419d8ce7001e015e13b805680a7237c4a2810b0146113201fc6c7000e1dac356801109d21f7409b85a3134237146fb8fea8003006419d876d00221d8c00f86ad007e0004080881b00a6139c6c488bf0221014e0088763007e0004080881b00320cec3b6801f00a636240888df3135e4122029c011007e00043f8801906761db43b1801f014a13dc27c80bf0d8a01bc01680530b6a024404680f107020e545ee4053809604fa000c03f0072006419d80110ec6007c35686c701c624cc6f98e551b2e26bc4e3806509ce02940298001005a138428d8b6518b2149c12b40658d8e0dc401c876d00221e2c3c4881b0fb222c441c87b300c31684072405381c60464499403f8022007c00c84b7009e00b4793803e809f37147d7881b1fd500fe25b83b700320cec3b68267003e1ab40168137002602244ac86c51be60954734827301f6002c38b8efa803f006425c86b7007e3d2c2c484f309ea007c273804f00221d8c14482bd0576020c0328d430656014c1db8e6902a61b1404440538b4a317c69a8053054a3cf40308f2a80cb00642c48f4b09e613d427386b7003e013c008876305120af415d808300ca003c04e876b012d027600780d52011025e2d283750d8e1f745188cec81070cdc19d800f18be05e42d3806186ae29043b586c70fba28c2027cf4b09ce13d427985890a2a006403080830676003c79a8edd0b4e06543b58755009e1d8a041c0611e96139c00c80df0b1201940078f35032a1dac3ee809c80cb006406f85891e961db400987dd013a33b2030c57d1e96139c2c4858f00321d1c6258ed501760cac3b6833b076a0f3c30f8153024614c405f813d04e50136026881b01ea0064016806118962d6476a81070eda0cec1da81bf07fa24e449f8df311b23c341394061805a013440d80f50032018403280758a42003c19d876d00d6012403a9049135e37cc46f8d4f01920b4436d83d900360db415b83b5063d01d6007833b0eda1ab429080c50b42012425f8d97026e410c27286c701f9019602d8f4109ce1ab436280490a4e2e3a030c06b005a01543b18019008e019405285531e82018419d816d00260202030cf351dba1b0c27b852700c10196023802d00aa03d43b1801900b614842a0806500ea3cd40538edd0d86020c0ad85a912da00c2041c5210cb2357403087fe80f701ec0e3820280eb011c035802d00321ab419d816d1f72003405989b90cfa3762032c04700d6045c0a1829d11c6417476e4055809a20b440d876300320a5414f811300ca00cc08681051e96016c016806b0d5a14842a0805501c2050c02382b911c61c1c728905d0d3e317c1e38f3506660cd4158876b066e11cc22c8e150f090156007812706c6055c0f386e10c22186c29c82e4809b1d8c00c80831e96016c29085410e120ae46e282bb005a013445888bb012e1174250846300be04140708132809b) (q (ReplayFast.packedGroup 6 0x356a009c01100061d8c00688b900261fc200ac005002200040dc81bf0d06128402682628023000c00a83390382004200ac763000600046b283bb194e126c6508b21083e1c2421086b903620d9c1d788ba8023000c08f806b000a1d8c133800700220054141816b11ea0124011401580d6001401687630006000403f88bb1162118c006846108ba115c7f482b700363a52008c007023e00b43b187d90022107c14182b90a0e40b404d4011823e1db4356816b11a226e43c44007823e206c414876d0d5a26dc0b540058006099c00085150d6e00143b18ca705123b0c741801f103620a40e0802b0672047c3b6814b11ea23446f989b90f1638e46e380491179001635b851500060004002801f0672001c61e8b591daa02ec0e083b50022267c1fa87d5090a124410581071cb2097a008c939127a37cc47c8f09013e161c0c78193029a01b2007c00105c6000c3aa8c450a66058c06084ea800f001400f80071b8a00ac0e08dc70006047c19c826700923692003c0050512000c00f811f06721adc1338049000e3ffc01481c10089001e02487550006139c2af8a6d12ca2cfc09c80bc800b1adc28a80030002359473390391c362c847e88289002a206c41985270e8a3d1c003876d09ce1f843628a6d12ca37ec4ab899d0f061a2439040038002312c0018d6520722c847e88021002a3a3400286b71e8e0a2465384e70e8a20ec5b840058006000481c802111323a3400287dd001e169c6b28b210d860f1c3568109026100160008003207200540108b53078e00e400380050ec6126c6508ca71c2e1a7c2398334800f13c47a340058002312c13d80031aca2c847e8903900423a3444c876b0d861f6c41d8005002a1a141e3800f0d5a00b40038499102200443d5817d137a0cdc4ab8df70841004600180012072008444c827b005a3a343b58b5305ba35941e38011001e0db40aa8b951b3e1a7c078834306921d841524007808e06ec6c6851702cd0016007804710c635340b38db30f55000e00780011896011c001801f1e6a04ac356876b000a207c3ed8af71c05001600380390006317c00083c7000a0ccc3bd877d0d3e367c13d801f005a3cd40078c4b008e1d8c0a3804d002e103c57b88d2802f00e403d84a104c20834238861f00fa0ada003c001078e000c62f80051b3e0db40958f3504f6007c01680e6800b00041e38011066e001c002401185760b5415840078002000c0958f350ed609ec00f86ad0fba1e244da84bf026d001619b8001000604ac79a876b003e1ab413d8c4b001e00e4002803309f2016c29080071022019c0a1805511c6207c3ed8ebc800f000c27c805b0a4200e4000827b003e00b409586ad1e6a312c1e3800f00361a1402f8edb057216a40708f930ec612840b0820d04c1001601c8337000209ec001801f02561ab479a8c5f18960f1c007800509ee1abc3b0801105ca001c00786a30dbe0cd42d4845908e63e4c45c401189ee016c290802d0d5a003c15882b70572005403e80e102e2001c36f85390ca60392003c6ed0ffe16a47c94005869e317c1e38f3d06ee0b7419a82b70d4614da001c00104f6003c0e0802b0236000c0a58003000209ec1e38337068203cc35a8773003a005c0108025026a0cbc15b82b51a4a116423882d5057a003c08d802b038236340a2818f0072204412e837703d21b7431c863b0e05000e007800104f600ac0e08c4b00d60f1c47a88fb1332387446c8003066e0d0407980db0ee600841978edb056e0ad41b682d10572308c049809b01ea141c81186970a4e0482001c8f513763844000827b0056312c035800f008e408c34986990006169409887550bf6302c0bf4003805601ac47a90230d1a23444dc88fb11b212fc08d81c1008e00e400184cb0992141c27380070d6a00440028706802323d481186930d2e26643a287550ec6149c6b98058800f00ac0e080eb00c6206c3b18709000b0ae406540038d321a342c380df0f15000600880070ec6000c28a86b705123b0c7418ca70572206c00f8341038200ac000800f0096046c0a588f511f2387449e83ff133e10b4218827d02e613c42d085a91f0d000600186b700221d8c28a8e83194e007c01581c1000e0d04000811f1785000e0088763000e1ab40018959097e38446f989b5000a13a401f800f0eda00041608d651942269c35086b90d5e014c5368d431b2633cc6c0814d05be3adc157815902a2009c01984fb054a016c25180ff1c2d014e008800312b237cc708800509d200fc007800100a2001c6d88049209e355c044403f8b4a04c41ab8a431e150016001896111a2256446f89bb1c2200443b1800700720014168806f001e01e404180531b26383c09687f1117200fc0838061005e0d04032807280a7000c4ac88df00720014168806f000e26ec00780790106258446880110ec6021c28d8dc500e23a0c0b786a100a6043402b88f2810f01bc00781f50006256446f8039000a0b4400389bb00f2020c025896111a201940358f31019e149c0534083801e012c008876300a230ec79888b680df000c4ac8df300221d8c0008ca100de0402000c0070eda02e4000406f800a0b4401c800312b237cc0088763000e038c1b882c11aca014465088ff0d721abc01687090a0e01bc6c980ed05be2ff2037c96111ba256446f8011009201ac7988165094e) (ReplayFast.packedGroup 5 0x24d435a840f04e60c8410383b506da120c76d84790036008456540098026002c00380030002005c01c80190e8e3b5405d83b5079e005435a801d0076003400487710fda1e744188a030b6214c410c865e803b000476a83cf05c602ec3a38d430aee13ac109814d0a6203a42a68d908033005c00580130382000c19c8005005e047c003826700d60124031802311ea017200bc00b002607040018339000a00bc08f8001029623d447d8e111be612fc19c811f09d23cb45368e388027002c000851b0c8e2d946e29053079a11ac229801302ba005c057801903ca098200ccdc50a3600048298013002e02bc0058007000a000c0ec851f103e02a200bc54d0abe02da009c00116ca0f3c6e2851b0016001c00280030ba61c2404c810f103602a4418400b800e0004005851b16ca37140388037079e02c405681dd0f620262005c0050032001c40f80030eda00b418b80130016001400c86ad00061db4003800100221f6c3638a51135e38444dd88df002e20ec3d5836d0085005e0038003000a0064356800b002600443ed8a51136a23644d78df31c221b1c016881f06761db4000875505ca012401885a1002e03e420780750451005e68e8bdf06da006c18f83b51db5004600080690021004e005806b000a00b400180190676001c0008fb91fd226e4042808100231d542fd400b800a00b400c86ad000e207c001833b0eda00045ac8ed5062e003c1da800b024609cc6f989390e220ff2005d03b1c0e16847c94007800a000c0008013005a00447338ed5076a001c00c876d0676005c2748fa712b238446f9803f04e613ac0058102802f000400980111cce000c003801906761db476a83b51a8a1d8c0028039009a035c03b8701024604041398b371c1d001e000801300223b541da8e67000a00b43b180030672070400380150506141c19c811f029623d447d8df3097e38e42654015867200d2009c0050006146c6e281991fd60b0c356881b15c21d8c28d8e830d5e1ae46e280050332014400180010c8e2d9422982d505ba02ac0388037015a249408688b9054a200425b804e8023000c000801100260cdc00a833b003100566b283bb02e9004e0358005005a1d8c0018001002635941dd903909363284158801b00420bcc03f8e17001a11cc23b8fe90301004e00880050ec6000c00c8015002600e433b89250d0603e43b6802d0b2a185c2b781e714b6295407b836314920ebc2e68a5e80270054002801100321ab4035802d0ec6000c000804d01ae141c00b80490026128407c809511ae1d2482e808f098d005e00287630022000402680d70a0e005400c86ad00d600b40018fe91e0e))) (q (ReplayFast.packedGroup 3 0x1ab40168fb920ba26e44718167093232441108425066e206c3c2400f800a00040048d6516420034356830d005a399c077800700061b0c41d87db001e011c7dc812906e6271c17a400f8002000c00380091cce0eec6b282b12072006c590800d00161b0c41d876d001e270c6cb8f8b0b420124018400f8fb61ea42d08f8a8017001400080091aca2c847338fd1061a03bc0058002801b1ad4419854f02921c2a005c11f005a099c024852700822cfc6ef88e312ca03d407c80cf14da12640f68c208013001c002800304ce0004005811f005e0ce400981c100121d5417285fb0ede003c024806b1fd2010411f806311ae) (q (ReplayFast.packedGroup 1 0xeec73380ef061a2c847e8800d00160124007905d0026238c3f085271dc9003e007800100123594590800d000a0c340168e670022149c01e40138eda) (ReplayFast.packedGroup 0 0x10006001400380091aca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok445022 : (runProg 6 (evenMask 217) (s445022,get4 s445022 0) p445022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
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
  intro h21 h35 h40 h54 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u104 := (R Z5884 u40 40)
  have u118 := (R Z5886 u54 54)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have good : Claims4 f s445022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3097,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z752,Z4269,Z752,Z752⟩,⟨Z1528,Z5407,Z1528,Z1528⟩,(R u45 Z2312 45)⟩,⟨⟨Z251,Z3275,Z251,Z251⟩,⟨(R u20 Z1000 20),Z4810,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1604,Z5651,Z1604,Z1604⟩,Z2480⟩,⟨⟨Z381,Z3422,Z381,Z381⟩,⟨(R u84 Z1220 84),(R Z5033 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u109 Z1906 109),Z5829,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u118 Z2780 118)⟩,⟨⟨(R Z559 u76 76),Z3738,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1377,Z5210,Z1377,Z1377⟩,(R u106 Z2173 106),Z2946⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3177,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z774,Z4536,Z774,Z774⟩,⟨Z1548,Z5465,Z1548,Z1548⟩,Z2329⟩,⟨⟨Z285,Z3295,Z285,Z285⟩,⟨(R u84 Z1020 84),Z4875,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1642,Z5704,Z1642,Z1642⟩,(R u113 Z2509 113)⟩,⟨⟨(R u1 Z415 1),Z3471,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1259,Z5085,Z1259,Z1259⟩,⟨Z1977,Z5877,Z1977,Z1977⟩,Z2810⟩,⟨⟨Z591,Z3823,Z591,Z591⟩,⟨(R u20 Z1408 20),Z5253,(R u20 Z1408 20),(R u20 Z1408 20)⟩,Z2189,Z3005⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3229,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z800,Z4696,Z800,Z800⟩,⟨Z1571,Z5541,Z1571,Z1571⟩,(R u45 Z2385 45)⟩,⟨⟨Z315,Z3319,Z315,Z315⟩,⟨(R u118 (R u85 Z1111 85) 118),(R Z4915 u76 76),(R u118 (R u85 Z1111 85) 118),(R u118 (R u85 Z1111 85) 118)⟩,⟨Z1724,Z5739,Z1724,Z1724⟩,Z2575⟩,⟨⟨Z473,Z3603,Z473,Z473⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,(R u104 Z2060 104),Z2838⟩,⟨⟨Z688,Z3854,Z688,Z688⟩,⟨Z1480,Z5281,Z1480,Z1480⟩,(R Z2241 u99 99),Z3037⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3259,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z828 u76 76),Z4766,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1588,Z5583,Z1588,Z1588⟩,Z2435⟩,⟨⟨Z343,Z3384,Z343,Z343⟩,⟨(R u85 Z1168 85),(R Z4998 u76 76),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5765,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u84 Z2664 84)⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,⟨Z1335,Z5162,Z1335,Z1335⟩,(R u104 Z2076 104),(R u118 (R u104 Z2878 104) 118)⟩,⟨⟨Z718,(R Z4080 u76 76),Z718,Z718⟩,⟨Z1506,Z5341,Z1506,Z1506⟩,(R Z2268 u42 42),Z3064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3102,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z757,Z4380,Z757,Z757⟩,⟨Z1532,Z5423,Z1532,Z1532⟩,(R u109 Z2316 109)⟩,⟨⟨Z261,Z3280,Z261,Z261⟩,⟨(R u84 Z1008 84),Z4825,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1610,Z5662,Z1610,Z1610⟩,(R u49 Z2491 49)⟩,⟨⟨(R u104 Z389 104),Z3428,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u84 Z1227 84),(R Z5051 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1946 u40 40),Z5859,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u118 (R Z2784 u117 117) 118)⟩,⟨⟨(R Z563 u76 76),Z3761,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1381,Z5219,Z1381,Z1381⟩,(R u106 Z2177 106),(R Z2970 u42 42)⟩⟩,⟨⟨⟨Z35,(R u118 Z3195 118),Z35,Z35⟩,⟨Z778,Z4548,Z778,Z778⟩,⟨Z1552,Z5484,Z1552,Z1552⟩,(R u45 Z2338 45)⟩,⟨⟨Z294,Z3299,Z294,Z294⟩,⟨(R u85 Z1052 85),Z4891,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1651,Z5712,Z1651,Z1651⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨⟨(R u65 Z437 65),Z3505,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1265,Z5099,Z1265,Z1265⟩,⟨(R Z2001 u40 40),Z5882,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2818⟩,⟨⟨(R u109 Z648 109),Z3829,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u84 Z1425 84),Z5259,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u35 Z2209 35),Z3020⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3242,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z805,(R Z4733 u76 76),Z805,Z805⟩,⟨Z1575,Z5550,Z1575,Z1575⟩,(R u45 Z2397 45)⟩,⟨⟨Z323,Z3324,Z323,Z323⟩,⟨(R u118 Z1118 118),(R Z4926 u76 76),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R Z1736 u33 33) u42 42),Z5743,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z483 u42 42),Z3609,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1319,Z5142,Z1319,Z1319⟩,(R u104 Z2064 104),(R (R Z2861 u40 40) u54 54)⟩,⟨⟨Z699,Z3860,Z699,Z699⟩,⟨Z1485,Z5289,Z1485,Z1485⟩,Z2250,Z3044⟩⟩,⟨⟨⟨Z194,Z3263,Z194,Z194⟩,⟨(R u84 Z920 84),Z4776,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1592,Z5602,Z1592,Z1592⟩,(R Z2459 u40 40)⟩,⟨⟨Z347,Z3390,Z347,Z347⟩,⟨Z1173,(R Z5006 u76 76),Z1173,Z1173⟩,⟨(R u35 Z1820 35),Z5780,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u84 Z2673 84)⟩,⟨⟨Z533,Z3647,Z533,Z533⟩,⟨Z1339,Z5182,Z1339,Z1339⟩,(R u104 Z2080 104),Z2893⟩,⟨⟨Z722,Z4152,Z722,Z722⟩,⟨Z1515,Z5363,Z1515,Z1515⟩,Z2273,Z3079⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u109 Z3137 109),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z762,Z4465,Z762,Z762⟩,⟨Z1538,Z5444,Z1538,Z1538⟩,(R u109 Z2321 109)⟩,⟨⟨Z267,Z3284,Z267,Z267⟩,⟨(R u84 Z1012 84),Z4855,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1622,Z5676,Z1622,Z1622⟩,(R u49 Z2496 49)⟩,⟨⟨(R u104 Z395 104),Z3434,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1238,Z5058,Z1238,Z1238⟩,⟨Z1957,Z5867,Z1957,Z1957⟩,Z2790⟩,⟨⟨Z572,Z3765,Z572,Z572⟩,⟨Z1385,Z5230,Z1385,Z1385⟩,(R u106 Z2181 106),(R u106 Z2984 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u118 Z3201 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z788,Z4560,Z788,Z788⟩,⟨Z1556,Z5502,Z1556,Z1556⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z298,Z3311,Z298,Z298⟩,⟨(R (R u85 (R Z1071 u81 81) 85) u117 117),Z4897,(R (R u85 (R Z1071 u81 81) 85) u117 117),(R (R u85 (R Z1071 u81 81) 85) u117 117)⟩,⟨Z1655,Z5723,Z1655,Z1655⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z446 65),Z3557,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u81 81),Z5107,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u104 Z2012 104),Z5889,(R u104 Z2012 104),(R u104 Z2012 104)⟩,Z2830⟩,⟨⟨(R u109 Z657 109),Z3843,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1438 84),Z5264,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2221,Z3024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3246,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z812,Z4752,Z812,Z812⟩,⟨Z1579,Z5572,Z1579,Z1579⟩,(R u109 Z2412 109)⟩,⟨⟨Z331,Z3328,Z331,Z331⟩,⟨Z1129,(R Z4949 u76 76),Z1129,Z1129⟩,⟨(R u106 Z1753 106),Z5747,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u106 Z503 106),Z3613,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1323,Z5147,Z1323,Z1323⟩,(R u104 Z2068 104),(R (R Z2866 u40 40) u54 54)⟩,⟨⟨Z708,Z3875,Z708,Z708⟩,⟨(R u85 Z1490 85),Z5307,(R u85 Z1490 85),(R u85 Z1490 85)⟩,Z2260,Z3048⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3267,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z934 u81 81),Z4782,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1596,Z5609,Z1596,Z1596⟩,(R u104 Z2469 104)⟩,⟨⟨Z351,Z3395,Z351,Z351⟩,⟨Z1182,(R Z5011 u76 76),Z1182,Z1182⟩,⟨(R u104 Z1855 104),Z5787,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u118 Z2771 118)⟩,⟨⟨Z537,Z3672,Z537,Z537⟩,⟨Z1354,Z5187,Z1354,Z1354⟩,(R u109 (R u106 Z2115 106) 109),(R u113 Z2921 113)⟩,⟨⟨Z730,Z4185,Z730,Z730⟩,⟨Z1519,Z5368,Z1519,Z1519⟩,(R u106 Z2280 106),Z3084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3153 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z770,Z4504,Z770,Z770⟩,⟨Z1544,Z5460,Z1544,Z1544⟩,(R u109 Z2325 109)⟩,⟨⟨Z271,Z3289,Z271,Z271⟩,⟨(R u84 Z1016 84),Z4860,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1635,Z5697,Z1635,Z1635⟩,(R u49 Z2503 49)⟩,⟨⟨Z406,Z3456,Z406,Z406⟩,⟨Z1247,Z5069,Z1247,Z1247⟩,⟨(R u118 (R u104 Z1964 104) 118),Z5873,(R u118 (R u104 Z1964 104) 118),(R u118 (R u104 Z1964 104) 118)⟩,Z2803⟩,⟨⟨Z587,Z3818,Z587,Z587⟩,⟨Z1389,Z5241,Z1389,Z1389⟩,(R u106 Z2185 106),(R u106 Z2989 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3211,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z794,Z4584,Z794,Z794⟩,⟨Z1563,Z5527,Z1563,Z1563⟩,(R u109 Z2364 109)⟩,⟨⟨Z304,Z3315,Z304,Z304⟩,⟨Z1076,Z4902,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5729,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u118 (R u113 Z2555 113) 118)⟩,⟨⟨Z455,Z3598,Z455,Z455⟩,⟨Z1294,Z5113,Z1294,Z1294⟩,(R Z2029 u99 99),(R Z2834 u117 117)⟩,⟨⟨Z671,Z3849,Z671,Z671⟩,⟨Z1474,Z5269,Z1474,Z1474⟩,Z2234,Z3031⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3255,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z824 u76 76),Z4760,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1584,Z5577,Z1584,Z1584⟩,(R u109 Z2422 109)⟩,⟨⟨Z336,Z3376,Z336,Z336⟩,⟨(R u85 Z1159 85),(R Z4976 u76 76),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u35 Z1772 35),Z5751,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u20 Z2647 20)⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,⟨Z1330,Z5154,Z1330,Z1330⟩,(R u104 Z2072 104),(R u104 Z2874 104)⟩,⟨⟨Z712,Z3888,Z712,Z712⟩,⟨Z1501,Z5319,Z1501,Z1501⟩,(R Z2264 u42 42),Z3052⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3271,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z969 84),Z4798,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1600,Z5621,Z1600,Z1600⟩,(R u104 Z2476 104)⟩,⟨⟨Z355,Z3415,Z355,Z355⟩,⟨(R u84 Z1213 84),(R Z5019 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z1862 104),Z5813,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u118 Z2776 118)⟩,⟨⟨Z555,Z3722,Z555,Z555⟩,⟨Z1370,Z5196,Z1370,Z1370⟩,(R u106 Z2166 106),(R u113 Z2934 113)⟩,⟨⟨Z747,Z4216,Z747,Z747⟩,⟨Z1523,Z5372,Z1523,Z1523⟩,(R u45 Z2297 45),Z3089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3099,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,Z4272,Z753,Z753⟩,⟨Z1529,Z5412,Z1529,Z1529⟩,(R u109 Z2313 109)⟩,⟨⟨Z256,Z3276,Z256,Z256⟩,⟨(R u20 Z1001 20),Z4812,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1605,Z5653,Z1605,Z1605⟩,(R u104 Z2481 104)⟩,⟨⟨(R u104 Z383 104),Z3424,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u84 Z1221 84),(R Z5035 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u109 Z1912 109),Z5831,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u118 (R Z2781 u117 117) 118)⟩,⟨⟨(R Z560 u76 76),Z3756,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1378,Z5211,Z1378,Z1378⟩,(R u106 Z2174 106),(R Z2967 u42 42)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u118 Z3186 118),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z775,Z4540,Z775,Z775⟩,⟨Z1549,Z5469,Z1549,Z1549⟩,(R u45 Z2331 45)⟩,⟨⟨Z287,Z3296,Z287,Z287⟩,⟨(R u84 Z1021 84),Z4878,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1645,Z5706,Z1645,Z1645⟩,(R u113 Z2512 113)⟩,⟨⟨(R u1 Z420 1),Z3472,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1260,Z5090,Z1260,Z1260⟩,⟨(R u35 Z1990 35),Z5879,(R u35 Z1990 35),(R u35 Z1990 35)⟩,Z2811⟩,⟨⟨(R u45 Z622 45),Z3824,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u20 Z1411 20),Z5254,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u35 Z2197 35),Z3006⟩⟩,⟨⟨⟨Z87,Z3236,Z87,Z87⟩,⟨Z801,Z4700,Z801,Z801⟩,⟨Z1572,Z5543,Z1572,Z1572⟩,(R u45 Z2386 45)⟩,⟨⟨Z320,Z3321,Z320,Z320⟩,⟨(R u118 (R u85 Z1112 85) 118),(R Z4922 u76 76),(R u118 (R u85 Z1112 85) 118),(R u118 (R u85 Z1112 85) 118)⟩,⟨(R (R Z1733 u33 33) u42 42),Z5740,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2586 49)⟩,⟨⟨Z480,Z3604,Z480,Z480⟩,⟨Z1315,Z5138,Z1315,Z1315⟩,(R u104 Z2061 104),(R Z2839 u117 117)⟩,⟨⟨Z693,Z3855,Z693,Z693⟩,⟨(R u85 Z1481 85),Z5282,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2242,Z3038⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3260,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z829 u76 76),Z4767,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1589,Z5585,Z1589,Z1589⟩,Z2454⟩,⟨⟨Z344,Z3385,Z344,Z344⟩,⟨(R u85 Z1169 85),(R Z4999 u76 76),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5766,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u84 Z2669 84)⟩,⟨⟨Z521,Z3642,Z521,Z521⟩,⟨Z1336,Z5167,Z1336,Z1336⟩,(R u104 Z2077 104),(R u118 (R u104 Z2880 104) 118)⟩,⟨⟨Z719,(R Z4117 u76 76),Z719,Z719⟩,⟨Z1511,Z5349,Z1511,Z1511⟩,(R u106 Z2269 106),Z3076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3103,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,Z4384,Z758,Z758⟩,⟨Z1533,Z5428,Z1533,Z1533⟩,(R u109 Z2317 109)⟩,⟨⟨Z262,Z3281,Z262,Z262⟩,⟨(R u84 Z1009 84),Z4841,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1613,Z5664,Z1613,Z1613⟩,(R u49 Z2492 49)⟩,⟨⟨Z390,Z3430,Z390,Z390⟩,⟨Z1232,(R Z5053 u76 76),Z1232,Z1232⟩,⟨(R u104 Z1951 104),Z5861,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u118 (R Z2785 u117 117) 118)⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,⟨Z1382,Z5220,Z1382,Z1382⟩,(R u106 Z2178 106),(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3197,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z782,Z4549,Z782,Z782⟩,⟨Z1553,Z5485,Z1553,Z1553⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z295,Z3300,Z295,Z295⟩,⟨(R u85 Z1057 85),Z4893,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1652,Z5715,Z1652,Z1652⟩,Z2522⟩,⟨⟨(R u65 Z440 65),Z3514,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,Z5100,Z1274,Z1274⟩,⟨(R u104 Z2006 104),Z5885,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2821⟩,⟨⟨(R u109 Z651 109),Z3830,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1429 84),Z5260,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2212,Z3021⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3243,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z806,(R Z4740 u76 76),Z806,Z806⟩,⟨Z1576,Z5555,Z1576,Z1576⟩,(R u109 Z2409 109)⟩,⟨⟨Z324,Z3325,Z324,Z324⟩,⟨(R u118 Z1120 118),(R Z4934 u76 76),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5744,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z484 u42 42),Z3610,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1320,Z5143,Z1320,Z1320⟩,(R u104 Z2065 104),(R (R Z2863 u40 40) u54 54)⟩,⟨⟨Z702,Z3861,Z702,Z702⟩,⟨Z1486,Z5300,Z1486,Z1486⟩,Z2251,Z3045⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3264,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z922 84),Z4778,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1593,Z5605,Z1593,Z1593⟩,(R Z2460 u40 40)⟩,⟨⟨Z348,Z3392,Z348,Z348⟩,⟨Z1174,(R Z5007 u76 76),Z1174,Z1174⟩,⟨(R u35 Z1821 35),Z5783,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u84 Z2674 84)⟩,⟨⟨Z534,Z3649,Z534,Z534⟩,⟨Z1340,Z5183,Z1340,Z1340⟩,(R u104 Z2081 104),(R u49 Z2895 49)⟩,⟨⟨Z723,Z4157,Z723,Z723⟩,⟨Z1516,Z5364,Z1516,Z1516⟩,Z2274,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3141 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,Z4472,Z767,Z767⟩,⟨Z1539,Z5453,Z1539,Z1539⟩,(R u109 Z2322 109)⟩,⟨⟨Z268,Z3286,Z268,Z268⟩,⟨(R u84 Z1013 84),Z4856,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1627,Z5677,Z1627,Z1627⟩,(R u49 Z2498 49)⟩,⟨⟨(R u104 Z397 104),Z3436,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1239,Z5059,Z1239,Z1239⟩,⟨(R u104 Z1961 104),Z5870,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2795⟩,⟨⟨Z578,Z3771,Z578,Z578⟩,⟨Z1386,Z5231,Z1386,Z1386⟩,(R u106 Z2182 106),Z2985⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u118 Z3202 118),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z789,Z4568,Z789,Z789⟩,⟨Z1557,Z5505,Z1557,Z1557⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z299,Z3312,Z299,Z299⟩,⟨(R (R u85 (R Z1072 u81 81) 85) u117 117),Z4899,(R (R u85 (R Z1072 u81 81) 85) u117 117),(R (R u85 (R Z1072 u81 81) 85) u117 117)⟩,⟨Z1656,Z5724,Z1656,Z1656⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z447 65),Z3559,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u81 81),Z5110,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u104 Z2013 104),Z5890,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2831⟩,⟨⟨(R u109 Z659 109),Z3845,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1443 u76 76),Z5265,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2222,Z3025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z813,Z4753,Z813,Z813⟩,⟨Z1581,Z5573,Z1581,Z1581⟩,(R u109 Z2419 109)⟩,⟨⟨Z333,Z3372,Z333,Z333⟩,⟨Z1149,(R Z4955 u76 76),Z1149,Z1149⟩,⟨Z1761,Z5748,Z1761,Z1761⟩,(R Z2626 u99 99)⟩,⟨⟨(R u106 Z504 106),Z3614,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1324,Z5149,Z1324,Z1324⟩,(R u104 Z2069 104),(R u118 Z2868 118)⟩,⟨⟨Z709,Z3880,Z709,Z709⟩,⟨(R u85 Z1491 85),Z5309,(R u85 Z1491 85),(R u85 Z1491 85)⟩,Z2261,Z3049⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3268,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z962,Z4784,Z962,Z962⟩,⟨Z1597,Z5613,Z1597,Z1597⟩,(R u104 Z2470 104)⟩,⟨⟨Z352,Z3399,Z352,Z352⟩,⟨(R u20 Z1188 20),(R Z5015 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u104 Z1856 104),Z5807,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u118 Z2773 118)⟩,⟨⟨Z538,Z3677,Z538,Z538⟩,⟨Z1357,Z5189,Z1357,Z1357⟩,(R u109 (R u106 Z2116 106) 109),(R u113 Z2928 113)⟩,⟨⟨Z732,Z4205,Z732,Z732⟩,⟨Z1520,Z5369,Z1520,Z1520⟩,(R u106 Z2282 106),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z771,Z4516,Z771,Z771⟩,⟨Z1545,Z5461,Z1545,Z1545⟩,(R u109 Z2326 109)⟩,⟨⟨Z272,Z3291,Z272,Z272⟩,⟨(R u84 Z1017 84),Z4862,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1636,Z5698,Z1636,Z1636⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨(R u1 Z408 1),Z3460,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1251,Z5072,Z1251,Z1251⟩,⟨(R u118 (R u104 Z1966 104) 118),Z5874,(R u118 (R u104 Z1966 104) 118),(R u118 (R u104 Z1966 104) 118)⟩,Z2807⟩,⟨⟨Z588,Z3820,Z588,Z588⟩,⟨Z1391,Z5246,Z1391,Z1391⟩,(R u106 Z2186 106),(R u106 Z2991 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,Z4588,Z795,Z795⟩,⟨Z1565,Z5528,Z1565,Z1565⟩,(R u109 Z2365 109)⟩,⟨⟨Z308,Z3316,Z308,Z308⟩,⟨(R u118 (R u85 Z1106 85) 118),(R Z4906 u76 76),(R u118 (R u85 Z1106 85) 118),(R u118 (R u85 Z1106 85) 118)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5730,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113)⟩,⟨⟨Z459,Z3599,Z459,Z459⟩,⟨Z1295,Z5114,Z1295,Z1295⟩,(R u104 Z2057 104),(R Z2835 u117 117)⟩,⟨⟨Z682,Z3850,Z682,Z682⟩,⟨(R u85 Z1475 85),Z5273,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R Z2236 u99 99),Z3032⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3256,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z825 u76 76),Z4762,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1585,Z5578,Z1585,Z1585⟩,(R u109 Z2423 109)⟩,⟨⟨Z340,Z3378,Z340,Z340⟩,⟨Z1164,(R Z4980 u76 76),Z1164,Z1164⟩,⟨(R u35 Z1773 35),Z5752,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u20 Z2648 20)⟩,⟨⟨Z515,Z3633,Z515,Z515⟩,⟨Z1331,Z5155,Z1331,Z1331⟩,(R u104 Z2073 104),Z2875⟩,⟨⟨Z714,Z3889,Z714,Z714⟩,⟨Z1503,Z5326,Z1503,Z1503⟩,(R Z2265 u42 42),Z3053⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3272,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z970 84),Z4804,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1601,Z5622,Z1601,Z1601⟩,Z2477⟩,⟨⟨(R Z378 u40 40),Z3417,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u84 Z1214 84),(R Z5020 u76 76),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1868 u99 99),Z5815,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u118 Z2777 118)⟩,⟨⟨Z556,Z3725,Z556,Z556⟩,⟨Z1371,Z5197,Z1371,Z1371⟩,(R u106 Z2170 106),(R u113 Z2937 113)⟩,⟨⟨Z748,Z4221,Z748,Z748⟩,⟨Z1524,Z5374,Z1524,Z1524⟩,(R u45 Z2298 45),Z3090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3100,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z755,Z4328,Z755,Z755⟩,⟨Z1530,Z5415,Z1530,Z1530⟩,(R u109 Z2314 109)⟩,⟨⟨Z257,Z3278,Z257,Z257⟩,⟨(R u20 Z1002 20),Z4822,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,Z2484⟩,⟨⟨(R u104 Z386 104),Z3425,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u84 Z1225 84),(R Z5046 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1920 u117 117),Z5832,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u118 (R Z2782 u117 117) 118)⟩,⟨⟨(R Z561 u76 76),Z3758,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1379,Z5214,Z1379,Z1379⟩,(R u106 Z2175 106),Z2968⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u118 Z3189 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z776,Z4544,Z776,Z776⟩,⟨Z1550,Z5472,Z1550,Z1550⟩,(R u45 Z2332 45)⟩,⟨⟨Z288,Z3297,Z288,Z288⟩,⟨(R u84 Z1022 84),Z4879,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1646,Z5709,Z1646,Z1646⟩,(R u113 Z2513 113)⟩,⟨⟨(R u1 Z426 1),Z3473,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1261,Z5091,Z1261,Z1261⟩,⟨(R u35 Z1995 35),Z5880,(R u35 Z1995 35),(R u35 Z1995 35)⟩,Z2812⟩,⟨⟨(R u45 Z628 45),Z3825,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u20 Z1414 20),Z5255,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u35 Z2198 35),Z3009⟩⟩,⟨⟨⟨Z88,Z3238,Z88,Z88⟩,⟨Z802,Z4712,Z802,Z802⟩,⟨Z1573,Z5547,Z1573,Z1573⟩,(R u45 Z2393 45)⟩,⟨⟨Z321,Z3322,Z321,Z321⟩,⟨Z1116,(R Z4923 u76 76),Z1116,Z1116⟩,⟨(R (R Z1734 u33 33) u42 42),Z5741,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨(R Z481 u42 42),Z3606,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1317,Z5139,Z1317,Z1317⟩,(R u104 Z2062 104),Z2840⟩,⟨⟨Z694,Z3856,Z694,Z694⟩,⟨(R u85 Z1482 85),Z5287,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2248,Z3042⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3261,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4769,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1590,Z5595,Z1590,Z1590⟩,(R Z2456 u40 40)⟩,⟨⟨Z345,Z3386,Z345,Z345⟩,⟨(R u85 Z1170 85),(R Z5002 u76 76),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5767,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u84 Z2670 84)⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,⟨Z1337,Z5169,Z1337,Z1337⟩,(R u104 Z2078 104),(R u118 Z2881 118)⟩,⟨⟨Z720,Z4121,Z720,Z720⟩,⟨Z1512,Z5352,Z1512,Z1512⟩,(R u106 Z2270 106),Z3077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z760,Z4408,Z760,Z760⟩,⟨Z1536,Z5430,Z1536,Z1536⟩,(R u109 Z2318 109)⟩,⟨⟨Z263,Z3282,Z263,Z263⟩,⟨(R u84 Z1010 84),Z4851,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1616,Z5668,Z1616,Z1616⟩,(R u49 Z2494 49)⟩,⟨⟨(R u104 Z392 104),Z3432,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1235,(R Z5055 u76 76),Z1235,Z1235⟩,⟨(R u118 (R u104 Z1953 104) 118),Z5863,(R u118 (R u104 Z1953 104) 118),(R u118 (R u104 Z1953 104) 118)⟩,Z2787⟩,⟨⟨Z566,Z3763,Z566,Z566⟩,⟨Z1383,Z5221,Z1383,Z1383⟩,(R u106 Z2179 106),(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u118 Z3198 118),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z783,Z4552,Z783,Z783⟩,⟨Z1554,Z5487,Z1554,Z1554⟩,(R u109 Z2358 109)⟩,⟨⟨Z296,Z3302,Z296,Z296⟩,⟨(R u85 Z1063 85),Z4894,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1653,Z5716,Z1653,Z1653⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z441 65),Z3553,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u81 81),Z5101,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u104 Z2007 104),Z5887,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2822⟩,⟨⟨(R u109 Z653 109),Z3831,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 Z1431 84),Z5262,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2218,Z3022⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z807,(R Z4743 u76 76),Z807,Z807⟩,⟨Z1577,Z5556,Z1577,Z1577⟩,(R u109 Z2410 109)⟩,⟨⟨Z325,Z3326,Z325,Z325⟩,⟨(R u118 Z1121 118),(R Z4936 u76 76),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u106 Z1749 106),Z5745,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z485 u42 42),Z3611,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1321,Z5144,Z1321,Z1321⟩,(R u104 Z2066 104),(R (R Z2864 u40 40) u54 54)⟩,⟨⟨Z703,Z3866,Z703,Z703⟩,⟨(R u85 Z1487 85),Z5302,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2252,Z3046⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3265,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z923 84),Z4780,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1594,Z5606,Z1594,Z1594⟩,(R Z2461 u40 40)⟩,⟨⟨Z349,Z3393,Z349,Z349⟩,⟨Z1175,(R Z5008 u76 76),Z1175,Z1175⟩,⟨(R u35 Z1822 35),Z5785,(R u35 Z1822 35),(R u35 Z1822 35)⟩,Z2675⟩,⟨⟨Z535,Z3651,Z535,Z535⟩,⟨Z1341,Z5184,Z1341,Z1341⟩,(R u104 Z2082 104),(R u49 Z2902 49)⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨Z1517,Z5365,Z1517,Z1517⟩,Z2276,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3143 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z768,Z4476,Z768,Z768⟩,⟨Z1541,Z5456,Z1541,Z1541⟩,(R u109 Z2323 109)⟩,⟨⟨Z269,Z3287,Z269,Z269⟩,⟨(R u84 Z1014 84),Z4857,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1633,Z5686,Z1633,Z1633⟩,(R u49 Z2499 49)⟩,⟨⟨(R u104 Z399 104),Z3439,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1241,Z5062,Z1241,Z1241⟩,⟨(R u118 (R u104 Z1962 104) 118),Z5871,(R u118 (R u104 Z1962 104) 118),(R u118 (R u104 Z1962 104) 118)⟩,Z2797⟩,⟨⟨Z581,Z3774,Z581,Z581⟩,⟨Z1387,Z5232,Z1387,Z1387⟩,(R u106 Z2183 106),(R u106 Z2986 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 Z3204 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z790,Z4576,Z790,Z790⟩,⟨Z1561,Z5507,Z1561,Z1561⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z300,Z3313,Z300,Z300⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u117 117),Z4900,(R (R u85 (R Z1074 u81 81) 85) u117 117),(R (R u85 (R Z1074 u81 81) 85) u117 117)⟩,⟨Z1657,Z5727,Z1657,Z1657⟩,(R u118 (R u113 Z2553 113) 118)⟩,⟨⟨(R u65 Z449 65),Z3560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1287 u81 81),Z5111,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2019,Z2832⟩,⟨⟨(R u109 Z660 109),Z3847,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,Z2225,Z3028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z818,Z4754,Z818,Z818⟩,⟨Z1582,Z5574,Z1582,Z1582⟩,(R u109 Z2420 109)⟩,⟨⟨Z334,Z3373,Z334,Z334⟩,⟨(R u85 Z1157 85),(R Z4965 u76 76),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u35 Z1770 35),Z5749,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u20 Z2641 20)⟩,⟨⟨(R u106 Z505 106),Z3618,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1326,Z5152,Z1326,Z1326⟩,(R u104 Z2070 104),(R u118 (R u104 Z2869 104) 118)⟩,⟨⟨Z710,Z3881,Z710,Z710⟩,⟨Z1496,Z5311,Z1496,Z1496⟩,Z2262,Z3050⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3269,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z967 84),Z4788,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1598,Z5614,Z1598,Z1598⟩,(R u104 Z2472 104)⟩,⟨⟨Z353,Z3412,Z353,Z353⟩,⟨(R u20 Z1201 20),(R Z5017 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u104 Z1857 104),Z5808,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u118 Z2774 118)⟩,⟨⟨Z551,Z3680,Z551,Z551⟩,⟨Z1360,Z5191,Z1360,Z1360⟩,(R u106 Z2164 106),(R u113 Z2930 113)⟩,⟨⟨Z741,Z4209,Z741,Z741⟩,⟨Z1521,Z5370,Z1521,Z1521⟩,Z2285,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3165,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,Z4524,Z772,Z772⟩,⟨Z1546,Z5462,Z1546,Z1546⟩,(R u109 Z2327 109)⟩,⟨⟨Z273,Z3292,Z273,Z273⟩,⟨(R u84 Z1018 84),Z4864,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1638,Z5699,Z1638,Z1638⟩,(R u113 Z2506 113)⟩,⟨⟨(R u1 Z411 1),Z3469,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1256,Z5077,Z1256,Z1256⟩,⟨(R u118 Z1969 118),Z5875,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2808⟩,⟨⟨Z589,Z3821,Z589,Z589⟩,⟨Z1392,Z5247,Z1392,Z1392⟩,(R u106 Z2187 106),Z2994⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3218,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z798,Z4612,Z798,Z798⟩,⟨Z1566,Z5529,Z1566,Z1566⟩,(R u45 Z2383 45)⟩,⟨⟨Z309,Z3317,Z309,Z309⟩,⟨(R u118 (R u85 Z1109 85) 118),(R Z4907 u76 76),(R u118 (R u85 Z1109 85) 118),(R u118 (R u85 Z1109 85) 118)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5731,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113)⟩,⟨⟨Z462,Z3601,Z462,Z462⟩,⟨Z1297,Z5127,Z1297,Z1297⟩,(R u104 Z2058 104),(R Z2836 u117 117)⟩,⟨⟨Z683,Z3852,Z683,Z683⟩,⟨(R u85 Z1478 85),Z5274,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R Z2237 u99 99),Z3033⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3257,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z826 u76 76),Z4763,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1586,Z5580,Z1586,Z1586⟩,(R u109 Z2424 109)⟩,⟨⟨Z341,Z3380,Z341,Z341⟩,⟨(R u85 Z1166 85),(R Z4983 u76 76),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5755,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u84 Z2661 84)⟩,⟨⟨Z516,Z3635,Z516,Z516⟩,⟨Z1333,Z5156,Z1333,Z1333⟩,(R u104 Z2074 104),(R u104 Z2876 104)⟩,⟨⟨Z715,Z3890,Z715,Z715⟩,⟨Z1504,Z5329,Z1504,Z1504⟩,(R Z2266 u42 42),Z3055⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3273,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u84 Z971 84),Z4805,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1602,Z5631,Z1602,Z1602⟩,(R u104 Z2478 104)⟩,⟨⟨(R Z379 u40 40),Z3418,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u84 Z1215 84),(R Z5025 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u45 Z1873 45),Z5825,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u118 Z2778 118)⟩,⟨⟨Z557,Z3726,Z557,Z557⟩,⟨Z1373,Z5205,Z1373,Z1373⟩,(R u106 Z2171 106),(R u113 Z2939 113)⟩,⟨⟨Z749,Z4249,Z749,Z749⟩,⟨Z1525,Z5380,Z1525,Z1525⟩,(R u45 Z2299 45),Z3092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3101,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z756,Z4340,Z756,Z756⟩,⟨Z1531,Z5416,Z1531,Z1531⟩,(R u109 Z2315 109)⟩,⟨⟨Z260,Z3279,Z260,Z260⟩,⟨(R u20 Z1006 20),Z4823,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1609,Z5661,Z1609,Z1609⟩,(R u49 Z2490 49)⟩,⟨⟨(R u104 Z388 104),Z3427,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u84 Z1226 84),(R Z5050 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,(R u118 (R Z2783 u117 117) 118)⟩,⟨⟨(R Z562 u76 76),Z3760,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1380,Z5218,Z1380,Z1380⟩,(R u106 Z2176 106),(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u118 Z3193 118),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z777,Z4545,Z777,Z777⟩,⟨Z1551,Z5483,Z1551,Z1551⟩,(R u45 Z2333 45)⟩,⟨⟨Z290,Z3298,Z290,Z290⟩,⟨(R u85 Z1051 85),Z4880,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1648,Z5711,Z1648,Z1648⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z434 65),Z3475,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1262,Z5097,Z1262,Z1262⟩,⟨(R u35 Z1996 35),Z5881,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2813⟩,⟨⟨(R u45 Z634 45),Z3826,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 Z1422 84),Z5258,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2199,Z3018⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3239,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z803,Z4720,Z803,Z803⟩,⟨Z1574,Z5548,Z1574,Z1574⟩,(R u45 Z2396 45)⟩,⟨⟨Z322,Z3323,Z322,Z322⟩,⟨(R u118 Z1117 118),(R Z4924 u76 76),(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨(R Z1735 u33 33),Z5742,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨(R Z482 u42 42),Z3608,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1318,Z5140,Z1318,Z1318⟩,(R u104 Z2063 104),Z2849⟩,⟨⟨Z698,Z3857,Z698,Z698⟩,⟨(R u85 Z1484 85),Z5288,(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2249,Z3043⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3262,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,Z5597,Z1591,Z1591⟩,(R Z2457 u40 40)⟩,⟨⟨Z346,Z3388,Z346,Z346⟩,⟨(R u85 Z1171 85),(R Z5004 u76 76),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,(R u84 Z2672 84)⟩,⟨⟨Z531,Z3645,Z531,Z531⟩,⟨Z1338,Z5170,Z1338,Z1338⟩,(R u104 Z2079 104),(R u118 (R u104 Z2882 104) 118)⟩,⟨⟨Z721,Z4148,Z721,Z721⟩,⟨Z1514,Z5360,Z1514,Z1514⟩,(R u106 Z2271 106),Z3078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u109 Z3134 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z4432,Z761,Z761⟩,⟨Z1537,Z5443,Z1537,Z1537⟩,(R u109 Z2320 109)⟩,⟨⟨Z264,Z3283,Z264,Z264⟩,⟨(R u84 Z1011 84),Z4854,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1621,Z5669,Z1621,Z1621⟩,(R u49 Z2495 49)⟩,⟨⟨(R u104 Z394 104),Z3433,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1236,(R Z5056 u76 76),Z1236,Z1236⟩,⟨(R u104 Z1954 104),Z5865,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2789⟩,⟨⟨Z569,Z3764,Z569,Z569⟩,⟨Z1384,Z5224,Z1384,Z1384⟩,(R u106 Z2180 106),(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u118 Z3199 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z784,Z4557,Z784,Z784⟩,⟨Z1555,Z5499,Z1555,Z1555⟩,(R u109 Z2359 109)⟩,⟨⟨Z297,Z3307,Z297,Z297⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4896,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1654,Z5720,Z1654,Z1654⟩,(R u118 (R u113 Z2549 113) 118)⟩,⟨⟨(R u65 Z443 65),Z3555,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1283 u81 81),Z5104,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u104 Z2011 104),Z5888,(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2823⟩,⟨⟨(R u109 Z654 109),Z3842,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1435 84),Z5263,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2219,Z3023⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3245,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,(R Z4748 u76 76),Z811,Z811⟩,⟨Z1578,Z5563,Z1578,Z1578⟩,(R u109 Z2411 109)⟩,⟨⟨Z326,Z3327,Z326,Z326⟩,⟨(R u118 Z1122 118),(R Z4941 u76 76),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u106 Z1752 106),Z5746,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u106 Z492 106),Z3612,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1322,Z5146,Z1322,Z1322⟩,(R u104 Z2067 104),(R Z2865 u40 40)⟩,⟨⟨Z705,Z3868,Z705,Z705⟩,⟨(R u85 Z1488 85),Z5306,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2259,Z3047⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3266,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z924 84),Z4781,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1595,Z5607,Z1595,Z1595⟩,(R u104 Z2466 104)⟩,⟨⟨Z350,Z3394,Z350,Z350⟩,⟨Z1180,(R Z5010 u76 76),Z1180,Z1180⟩,⟨(R Z1844 u40 40),Z5786,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R (R Z2705 u21 21) u54 54)⟩,⟨⟨Z536,Z3654,Z536,Z536⟩,⟨Z1353,Z5186,Z1353,Z1353⟩,(R u109 (R u106 Z2110 106) 109),(R u49 Z2908 49)⟩,⟨⟨Z729,Z4176,Z729,Z729⟩,⟨Z1518,Z5367,Z1518,Z1518⟩,(R u106 Z2279 106),Z3082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3147 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z769,Z4500,Z769,Z769⟩,⟨Z1542,Z5459,Z1542,Z1542⟩,(R u109 Z2324 109)⟩,⟨⟨Z270,Z3288,Z270,Z270⟩,⟨(R u84 Z1015 84),Z4858,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1634,Z5694,Z1634,Z1634⟩,(R u49 Z2501 49)⟩,⟨⟨Z400,Z3452,Z400,Z400⟩,⟨Z1245,Z5067,Z1245,Z1245⟩,⟨(R u104 Z1963 104),Z5872,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2801⟩,⟨⟨Z586,Z3806,Z586,Z586⟩,⟨Z1388,Z5239,Z1388,Z1388⟩,(R u106 Z2184 106),(R u106 Z2988 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3207,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z792,Z4580,Z792,Z792⟩,⟨Z1562,Z5508,Z1562,Z1562⟩,(R u109 Z2363 109)⟩,⟨⟨Z302,Z3314,Z302,Z302⟩,⟨(R (R u85 (R Z1075 u81 81) 85) u117 117),Z4901,(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R u85 (R Z1075 u81 81) 85) u117 117)⟩,⟨Z1658,Z5728,Z1658,Z1658⟩,(R u118 (R u113 Z2554 113) 118)⟩,⟨⟨(R u65 Z452 65),Z3561,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,Z5112,Z1288,Z1288⟩,Z2023,Z2833⟩,⟨⟨Z665,Z3848,Z665,Z665⟩,⟨Z1448,Z5267,Z1448,Z1448⟩,Z2231,Z3030⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3254,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z819,Z4757,Z819,Z819⟩,⟨Z1583,Z5576,Z1583,Z1583⟩,(R u109 Z2421 109)⟩,⟨⟨Z335,Z3375,Z335,Z335⟩,⟨(R u85 Z1158 85),(R Z4975 u76 76),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u35 Z1771 35),Z5750,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u20 Z2646 20)⟩,⟨⟨(R Z506 u76 76),Z3620,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1327,Z5153,Z1327,Z1327⟩,(R u104 Z2071 104),(R u104 Z2872 104)⟩,⟨⟨Z711,Z3887,Z711,Z711⟩,⟨Z1500,Z5316,Z1500,Z1500⟩,(R Z2263 u42 42),Z3051⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3270,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z968 84),Z4796,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1599,Z5616,Z1599,Z1599⟩,(R u104 Z2475 104)⟩,⟨⟨Z354,Z3413,Z354,Z354⟩,⟨(R u84 Z1209 84),(R Z5018 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z1861 104),Z5811,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u118 Z2775 118)⟩,⟨⟨Z554,Z3716,Z554,Z554⟩,⟨Z1368,Z5195,Z1368,Z1368⟩,(R u106 Z2165 106),(R u113 Z2933 113)⟩,⟨⟨Z744,Z4212,Z744,Z744⟩,⟨Z1522,Z5371,Z1522,Z1522⟩,(R Z2293 u76 76),Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3171,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z773,Z4532,Z773,Z773⟩,⟨Z1547,Z5463,Z1547,Z1547⟩,(R u109 Z2328 109)⟩,⟨⟨Z281,Z3293,Z281,Z281⟩,⟨(R u84 Z1019 84),Z4867,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1641,Z5702,Z1641,Z1641⟩,(R u113 Z2508 113)⟩,⟨⟨(R u1 Z414 1),Z3470,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1257,Z5078,Z1257,Z1257⟩,⟨(R u118 Z1970 118),Z5876,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2809⟩,⟨⟨Z590,Z3822,Z590,Z590⟩,⟨(R u20 Z1402 20),Z5250,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u106 Z2188 106),Z2999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z799,Z4648,Z799,Z799⟩,⟨Z1570,Z5540,Z1570,Z1570⟩,(R u45 Z2384 45)⟩,⟨⟨Z310,Z3318,Z310,Z310⟩,⟨(R u85 Z1110 85),(R Z4910 u76 76),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,(R u113 Z2558 113)⟩,⟨⟨Z471,Z3602,Z471,Z471⟩,⟨Z1298,Z5134,Z1298,Z1298⟩,(R u104 Z2059 104),(R Z2837 u117 117)⟩,⟨⟨Z685,Z3853,Z685,Z685⟩,⟨Z1479,Z5275,Z1479,Z1479⟩,(R Z2239 u99 99),Z3035⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3258,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z827,Z4765,Z827,Z827⟩,⟨Z1587,Z5581,Z1587,Z1587⟩,Z2433⟩,⟨⟨Z342,Z3382,Z342,Z342⟩,⟨(R u85 Z1167 85),(R Z4990 u76 76),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5762,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u84 Z2663 84)⟩,⟨⟨Z518,Z3637,Z518,Z518⟩,⟨Z1334,Z5161,Z1334,Z1334⟩,(R u104 Z2075 104),(R u118 Z2877 118)⟩,⟨⟨Z716,Z4008,Z716,Z716⟩,⟨Z1505,Z5337,Z1505,Z1505⟩,Z2267,Z3058⟩⟩,⟨⟨⟨Z247,Z3274,Z247,Z247⟩,⟨(R Z988 u81 81),Z4809,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1603,Z5649,Z1603,Z1603⟩,(R u104 Z2479 104)⟩,⟨⟨Z380,Z3420,Z380,Z380⟩,⟨(R u84 Z1219 84),(R Z5026 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u109 Z1899 109),Z5828,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u118 Z2779 118)⟩,⟨⟨Z558,Z3730,Z558,Z558⟩,⟨Z1374,Z5207,Z1374,Z1374⟩,(R u106 Z2172 106),Z2942⟩,⟨⟨Z751,Z4252,Z751,Z751⟩,⟨Z1526,Z5381,Z1526,Z1526⟩,(R u45 Z2310 45),Z3095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p445022 ok445022)
