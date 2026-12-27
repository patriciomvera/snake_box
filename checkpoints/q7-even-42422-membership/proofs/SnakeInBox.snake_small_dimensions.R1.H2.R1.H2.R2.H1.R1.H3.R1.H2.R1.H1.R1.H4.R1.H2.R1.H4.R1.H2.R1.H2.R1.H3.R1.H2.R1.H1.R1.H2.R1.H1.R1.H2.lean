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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186097745982) (lf 57349) (lf 57349)) (node (lf 88521357631633) (lf 1144046259834699888) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691372719) (lf 7896125300132025040954) (lf 106115691372719) (lf 106115691372719)) (lf 106390194929471084095537184)) (node (node (lf 42334217805837) (lf 9482770506747171700928) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585039) (lf 9371954874934276915216) (lf 61027123585039) (lf 61027123585039)) (node (lf 8412634141899923931268) (lf 9150666037728258162766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712081641)) (node (node (lf 11879456909) (lf 3277119) (lf 11879456909) (lf 11879456909)) (node (lf 16443187381) (lf 7600878300367170224158) (lf 16443187381) (lf 16443187381)) (lf 16174915729) (lf 16175194289)) (node (node (lf 18143888236557) (lf 3211639) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 9298086849239174463532) (lf 33539064438813) (lf 33539064438813)) (lf 16711885015) (lf 9372063017957968232630))) (node (node (node (lf 1204359) (lf 9445881521099734106334) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 7895918111459421437968) (lf 12148056197) (lf 12148056197)) (node (lf 9371810785588751548590) (lf 9150512907644345892928) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 876645)) (node (node (lf 7527046286980976582794) (lf 3178765) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 1144009971319816216) (lf 4362477615) (lf 4362477615)) (node (lf 15638143177) (lf 1146892) (lf 15638143177) (lf 15638143177)) (lf 7181279277)) (node (node (lf 1286291) (lf 3293511) (lf 1286291) (lf 1286291)) (node (lf 105015642841255) (lf 9371810767442782191646) (lf 105015642841255) (lf 105015642841255)) (lf 1777875) (lf 16309182643)) (node (node (lf 14832607389) (lf 3178881) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472891) (lf 7896071250339426730030) (lf 139101174472891) (lf 139101174472891)) (lf 1810635) (lf 136905775554745))) (node (node (node (lf 122887) (lf 70926889590897) (lf 122887) (lf 122887)) (node (lf 1450149) (lf 9150359758868735950864) (lf 1450149) (lf 1450149)) (node (lf 141300197744825) (lf 7896125307828606435400) (lf 141300197744825) (lf 141300197744825)) (lf 1990891)) (node (node (lf 87420906365063) (lf 3522833) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 1135039055815114776) (lf 1466419) (lf 1466419)) (lf 14832738501) (lf 62129856700463)) (node (node (lf 84023517546408279848181778) (lf 3490145) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 3825639449) (lf 9298239963929923944478) (lf 3825639449) (lf 3825639449)) (lf 65426915254295) (lf 16712114357)) (node (node (lf 122608365609119) (lf 927848736225869854) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 9298122879135705120814) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8389369885) (lf 8523833403))) (node (node (node (lf 1138699) (lf 141304359002353) (lf 1138699) (lf 1138699)) (node (lf 15772115119) (lf 8855301925681393827856) (lf 15772115119) (lf 15772115119)) (node (lf 1614019) (lf 8855365009061525962828) (lf 1614019) (lf 1614019)) (lf 7986864231)) (node (node (lf 1187857) (lf 3293473) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 9371864809538799108124) (lf 102816485367955) (lf 102816485367955)) (lf 1071978770998050958) (lf 140203773485231)) (node (node (lf 48930482233367) (lf 3244399) (lf 48930482233367) (lf 48930482233367)) (node (lf 138001394393267) (lf 9297996777246626889772) (lf 138001394393267) (lf 138001394393267)) (lf 1777753) (lf 113039213249465437307715638)) (node (node (lf 18144022437905) (lf 1135014321366990912) (lf 18144022437905) (lf 18144022437905)) (node (lf 69823216705583) (lf 8855355989767643299894) (lf 69823216705583) (lf 69823216705583)) (lf 8523604047) (lf 141304224768245)))) (node (node (node (node (lf 90119) (lf 141304358953199) (lf 90119) (lf 90119)) (node (lf 123705863954577) (lf 774698303697911824) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200686117039) (lf 9150593969139103825978) (lf 140200686117039) (lf 140200686117039)) (lf 15101321433)) (node (node (lf 81000834017453136398098442) (lf 9482761497348356702400) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403519221903) (lf 9298275985030361579536) (lf 131403519221903) (lf 131403519221903)) (node (lf 6912925775) (lf 9298239994716249522262) (lf 6912925775) (lf 6912925775)) (lf 1925227)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 7527109338470707314718) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16175079569) (lf 1990771)) (node (node (lf 10478164998020239958042) (lf 3309943) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (lf 15101272265) (lf 2039929))) (node (node (node (lf 1597587) (lf 9445881518900173848766) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 9371657637358869921808) (lf 11745419399) (lf 11745419399)) (node (lf 9371806279240076607646) (lf 9298122889031309770816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 942183)) (node (node (lf 43431850270731) (lf 3293453) (lf 43431850270731) (lf 43431850270731)) (node (lf 7583703057) (lf 963875879145439256) (lf 7583703057) (lf 7583703057)) (node (lf 13893214411) (lf 1458226) (lf 13893214411) (lf 13893214411)) (lf 7583932461)) (node (node (lf 98966516678788) (lf 3490125) (lf 98966516678788) (lf 98966516678788)) (node (lf 135801968418983) (lf 7896125284738862252062) (lf 135801968418983) (lf 135801968418983)) (lf 16443482329) (lf 68727329415221)) (node (node (lf 34636831121431) (lf 107212047671312) (lf 34636831121431) (lf 34636831121431)) (node (lf 139100906021037) (lf 9298023799943902789678) (lf 139100906021037) (lf 139100906021037)) (lf 1827019) (lf 136905775456473))) (node (node (node (lf 10134610055) (lf 70926889525313) (lf 10134610055) (lf 10134610055)) (node (lf 1515697) (lf 8264925050528321617936) (lf 1515697) (lf 1515697)) (node (lf 141300197728441) (lf 8265069196502723313736) (lf 141300197728441) (lf 141300197728441)) (lf 1876069)) (node (node (lf 96217938911371) (lf 3277079) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439150206995) (lf 9150359765465805717532) (lf 32439150206995) (lf 32439150206995)) (lf 1695823) (lf 110621361578709332567834702)) (node (node (lf 118208171532435) (lf 3195235) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 9297942734051098345516) (lf 12953526455) (lf 12953526455)) (lf 119311441748119) (lf 9298276040563618513076)) (node (node (lf 105014031999119) (lf 878307492130979886) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244535) (lf 9372026949020989390894) (lf 35738356244535) (lf 35738356244535)) (lf 15101304989) (lf 17114816755))) (node (node (node (lf 1155211) (lf 141304358969569) (lf 1155211) (lf 1155211)) (node (lf 128655344107658) (lf 8265060158517142978576) (lf 128655344107658) (lf 128655344107658)) (node (lf 55530505183301) (lf 9371909871923351961676) (lf 55530505183301) (lf 55530505183301)) (lf 16577798375)) (node (node (lf 10035244966473436872716) (lf 3277107) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1089973376486105234) (lf 8264916051025648255006) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 13893214353) (lf 9372026984762366017710)) (node (node (lf 10330573028832560988168) (lf 3342703) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911276699) (lf 7896071249239915102252) (lf 105015911276699) (lf 105015911276699)) (lf 66526426882121) (lf 140204444672215)) (node (node (lf 53328528793617) (lf 963880284506996808) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216672799) (lf 9298239977124063477814) (lf 69823216672799) (lf 69823216672799)) (lf 15101321375) (lf 139104664395965)))) (node (node (node (node (lf 286731) (lf 141304358887615) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 9371648630159615164432) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866551) (lf 7600959383852160712768) (lf 140200551866551) (lf 140200551866551)) (lf 17248821469)) (node (node (lf 95118293049483) (lf 3219847) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226767) (lf 864777994168942616) (lf 12819226767) (lf 12819226767)) (node (lf 1468229559387750406) (lf 9150666047623862812768) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 1958123)) (node (node (lf 1237139) (lf 3227973) (lf 1237139) (lf 1237139)) (node (lf 65424633258007) (lf 7379562407478526738462) (lf 65424633258007) (lf 65424633258007)) (lf 1080987069697327248) (lf 8255332403)) (node (node (lf 103914386186381) (lf 3506553) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899919687724) (lf 9150666019036560490540) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 1117015867454570696) (lf 70926621122649))) (node (node (node (lf 9463472261) (lf 70927023841377) (lf 9463472261) (lf 9463472261)) (node (lf 401417) (lf 6862963493724590800912) (lf 401417) (lf 401417)) (node (lf 70922862583841) (lf 9298167925027583557696) (lf 70922862583841) (lf 70922862583841)) (lf 13060808272824844976162)) (node (node (lf 43433863667727) (lf 3244303) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686383) (lf 963880277192015896) (lf 16174686383) (lf 16174686383)) (node (lf 13893197963) (lf 1769560) (lf 13893197963) (lf 13893197963)) (lf 13429788193594113032236)) (node (node (lf 17044108140551) (lf 3359063) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968320663) (lf 9298077834343338311710) (lf 135801968320663) (lf 135801968320663)) (lf 2007257) (lf 13724918087124272316468)) (node (node (lf 88521357615255) (lf 107215269134360) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 7600977388355065577518) (lf 139101174472885) (lf 139101174472885)) (lf 2056395) (lf 141303956185305))) (node (node (node (lf 1677860873) (lf 70926620958785) (lf 1677860873) (lf 1677860873)) (node (lf 1908921) (lf 7379508356586416799760) (lf 1908921) (lf 1908921)) (node (lf 141300197695649) (lf 9371909869724328706120) (lf 141300197695649) (lf 141300197695649)) (lf 16443580645)) (node (node (lf 113811198697607) (lf 3408153) (lf 113811198697607) (lf 113811198697607)) (node (lf 63225878437907) (lf 7379508363183486566428) (lf 63225878437907) (lf 63225878437907)) (lf 6375989263) (lf 110621361578709332299202606)) (node (node (lf 118209782210711) (lf 3178861) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711688377) (lf 9150395803058917769260) (lf 16711688377) (lf 16711688377)) (lf 135804116164759) (lf 69827109511223)) (node (node (lf 8191075032088930599054) (lf 900827140340645946) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356211759) (lf 9371810779537410097204) (lf 35738356211759) (lf 35738356211759)) (lf 16980353229) (lf 9372081034555501134010))) (node (node (node (lf 13624270987) (lf 141304224751857) (lf 13624270987) (lf 13624270987)) (node (lf 12685025453) (lf 9371864802941729341456) (lf 12685025453) (lf 12685025453)) (node (lf 1459221259681832964) (lf 9298239989218691383372) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 8121098345)) (node (node (lf 9731956877) (lf 3195197) (lf 9731956877) (lf 9731956877)) (node (lf 12416622771) (lf 7084333437505344225310) (lf 12416622771) (lf 12416622771)) (lf 16175079631) (lf 9372022478413690945710)) (node (node (lf 3959660571) (lf 3506545) (lf 3959660571) (lf 3959660571)) (node (lf 12550824091) (lf 9298023798844391161900) (lf 12550824091) (lf 12550824091)) (lf 53332287234073) (lf 136905775308983)) (node (node (lf 53328528777241) (lf 1144024269602144328) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251527134608856891422) (lf 7896071256936496496698) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 17114587343) (lf 1153060609606779068)))) (node (node (node (node (lf 1138821) (lf 140204310388959) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062800) (lf 6862900443329807499280) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 105015642808479) (lf 9371846814931498893376) (lf 105015642808479) (lf 105015642808479)) (lf 141302345441441)) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 1135001672419213336) (lf 131403384938639) (lf 131403384938639)) (node (lf 12101532535098123517960) (lf 9298276037806919712880) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 7584178253)) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669491) (lf 8265006123018195828766) (lf 135802102669491) (lf 135802102669491)) (lf 1990867) (lf 16846348531)) (node (node (lf 103914654638221) (lf 3416479) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899516968988) (lf 9372062976718496792620) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 614427) (lf 113643749955257345633878072))) (node (node (node (lf 1351813) (lf 70927023808577) (lf 1351813) (lf 1351813)) (node (lf 1450151) (lf 7600833256674315042832) (lf 1450151) (lf 1450151)) (node (lf 106115691421873) (lf 9372026958916594040896) (lf 106115691421873) (lf 106115691421873)) (lf 1876163)) (node (node (lf 81605370723245044590043146) (lf 3375377) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12953460881) (lf 1117010363385823256) (lf 12953460881) (lf 12953460881)) (node (lf 12249052438445024641036) (lf 2097280) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 13429788193593710182444)) (node (node (lf 47830433718279) (lf 3318163) (lf 47830433718279) (lf 47830433718279)) (node (lf 9076626847213796245654) (lf 8855401012569777553438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1098999269854691524) (lf 139104933028069)) (node (node (lf 105014166282391) (lf 878307491057238046) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100905906333) (lf 8265069182209072152622) (lf 139100905906333) (lf 139100905906333)) (lf 6510321741) (lf 9445854497302812229816))) (node (node (node (lf 13490004103) (lf 116061638510497148659564608) (lf 13490004103) (lf 13490004103)) (node (lf 11745468555) (lf 8855256889685120040976) (lf 11745468555) (lf 11745468555)) (node (lf 9445602264933595545760) (lf 9372026963314640552008) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15369543845)) (node (node (lf 7600842263877932630150) (lf 3391773) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 9298023790048298139676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 13893197967) (lf 140203907735759)) (node (node (lf 963870386419851410) (lf 3309933) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105016045559987) (lf 9297978762848117375020) (lf 105016045559987) (lf 105016045559987)) (lf 9076798002144061571222) (lf 113039213253971786519593014)) (node (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 9298023804341949300790) (lf 69823350956063) (lf 69823350956063)) (lf 6510338127) (lf 70926889558077))) (node (node (node (lf 42332338626565) (lf 141304224555201) (lf 42332338626565) (lf 42332338626565)) (node (lf 12684992653) (lf 9371909838938003128336) (lf 12684992653) (lf 12684992653)) (node (lf 15369576645) (lf 9372081008709192351820) (lf 15369576645) (lf 15369576645)) (lf 15638257865)) (node (node (lf 88520417976457) (lf 3326269) (lf 88520417976457) (lf 88520417976457)) (node (lf 12148170917) (lf 9150368773764572102686) (lf 12148170917) (lf 12148170917)) (lf 16174915785) (lf 141303419363561)) (node (node (lf 10671579275) (lf 3277173) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026805) (lf 9298059827641410191404) (lf 35738222026805) (lf 35738222026805)) (lf 12691792317210438467608) (lf 140204310192311)) (node (node (lf 53330676293657) (lf 1135020364117164067) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405495) (lf 9371810782835944980538) (lf 106115691405495) (lf 106115691405495)) (lf 1843297) (lf 70927023792239))))) (node (node (node (node (node (lf 90117) (lf 115457138711701987074490430) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 1135043453861691427) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 8855355991966666555450) (lf 106115691372703) (lf 106115691372703)) (lf 12987084341976450695200)) (node (node (lf 80999653353768227677749252) (lf 9482770506747171569856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 9150666003643397701648) (lf 12819243183) (lf 12819243183)) (node (lf 5839118409) (lf 9372026966613175435342) (lf 5839118409) (lf 5839118409)) (lf 16175145161)) (node (node (lf 10805715081) (lf 3326271) (lf 10805715081) (lf 10805715081)) (node (lf 12685058213) (lf 7896026205547059920926) (lf 12685058213) (lf 12685058213)) (lf 16175079625) (lf 17248952553)) (node (node (lf 33537319477261) (lf 3228023) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 8855401020266358947884) (lf 68723570860061) (lf 68723570860061)) (lf 123709622509769) (lf 9150697582724241866934))) (node (node (node (lf 1597575) (lf 9445881521099734106302) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 8264852992934283558928) (lf 15369412773) (lf 15369412773)) (node (lf 9371810785588751548574) (lf 9298086860234290741312) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 942181)) (node (node (lf 7527046286980775231620) (lf 3195149) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 864791188308672536) (lf 3288719377) (lf 3288719377)) (node (lf 14564270217) (lf 1163278) (lf 14564270217) (lf 14564270217)) (lf 7584129101)) (node (node (lf 1286277) (lf 3342663) (lf 1286277) (lf 1286277)) (node (lf 105015642841239) (lf 7527172388865490616350) (lf 105015642841239) (lf 105015642841239)) (lf 16443400389) (lf 9224480056519836713138)) (node (node (lf 8117414157133615939724) (lf 3211649) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399665325) (lf 8265006131814288850990) (lf 103916399665325) (lf 103916399665325)) (lf 2056413) (lf 141303956300009))) (node (node (node (lf 188423) (lf 70926889590881) (lf 188423) (lf 188423)) (node (lf 1515685) (lf 9297933711458680799248) (lf 1515685) (lf 1515685)) (node (lf 141300197744817) (lf 8265060189303468556360) (lf 141300197744817) (lf 141300197744817)) (lf 1925315)) (node (node (lf 113809185431687) (lf 3162391) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 1144046255204073496) (lf 32439284441139) (lf 32439284441139)) (lf 13758931085) (lf 69826438324303)) (node (node (lf 84023517546404981246148614) (lf 3514795) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 9372026940224896368670) (lf 4362543129) (lf 4362543129)) (lf 7986667543) (lf 16980549861)) (node (node (lf 87421577519247) (lf 864785690750451747) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298010295745849426076) (lf 8855446057362144362542) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1843421) (lf 17114833147))) (node (node (node (lf 1006739467) (lf 141304359002337) (lf 1006739467) (lf 1006739467)) (node (lf 102266259734666) (lf 9298023783451228373008) (lf 102266259734666) (lf 102266259734666)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (lf 909415)) (node (node (lf 9346855575561) (lf 3162419) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598330101906) (lf 9371909845535072895004) (lf 837769598330101906) (lf 837769598330101906)) (lf 13893214409) (lf 140203773452495)) (node (node (lf 10330428900450345598984) (lf 3260783) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107355) (lf 7379562415175108132908) (lf 12685107355) (lf 12685107355)) (lf 53332287348809) (lf 140204444672243)) (node (node (lf 35736342749209) (lf 1144021520621748288) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216705567) (lf 9298086854736732602422) (lf 69823216705567) (lf 69823216705567)) (lf 15101321431) (lf 141304224768189)))) (node (node (node (node (lf 155655) (lf 141304358953183) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 1080943082922508304) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117023) (lf 9298239979323086733370) (lf 140200686117023) (lf 140200686117023)) (lf 17248821471)) (node (node (lf 81000834017453136196747268) (lf 3162371) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819226791) (lf 9372062961325334003728) (lf 12819226791) (lf 12819226791)) (node (lf 1468229559387799624) (lf 9372026971011221946454) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 909419)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 8264979101420431556638) (lf 1499191) (lf 1499191)) (lf 1080987069697327304) (lf 7986913395)) (node (node (lf 10805813403) (lf 3342711) (lf 10805813403) (lf 10805813403)) (node (lf 68723570810909) (lf 9150593961442522431532) (lf 68723570810909) (lf 68723570810909)) (lf 16711950553) (lf 70926621139061))) (node (node (node (lf 873778601320824964) (lf 9408965512754617893054) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12282290311) (lf 6420241635954756255760) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 9371909865326282195008) (lf 1581121) (lf 1581121)) (lf 843811)) (node (node (lf 25840603766799) (lf 3326221) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702701) (lf 1080969471201902616) (lf 11879702701) (lf 11879702701)) (node (lf 15772262603) (lf 1540156) (lf 15772262603) (lf 15772262603)) (lf 8389435469)) (node (node (lf 1237015) (lf 3359055) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 8265060166213724373022) (lf 135801968418967) (lf 135801968418967)) (lf 1810649) (lf 68727597867061)) (node (node (lf 34636831121423) (lf 774698303698001936) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021021) (lf 9371810776238875213870) (lf 139100906021021) (lf 139100906021021)) (lf 2056415) (lf 136905775325369))) (node (node (node (lf 11208351879) (lf 70926889394241) (lf 11208351879) (lf 11208351879)) (node (lf 1450121) (lf 8855220860888101011472) (lf 1450121) (lf 1450121)) (node (lf 106115557105825) (lf 9298086864632337252424) (lf 106115557105825) (lf 106115557105825)) (lf 958565)) (node (node (lf 113810124955787) (lf 3293463) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878454323) (lf 9371720694350722990108) (lf 63225878454323) (lf 63225878454323)) (lf 7449731147) (lf 110621361578709332567834670)) (node (node (lf 118209782145171) (lf 3228003) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 9371729710346070769708) (lf 16711622839) (lf 16711622839)) (lf 135804653084887) (lf 2023543)) (node (node (lf 122606218043535) (lf 963877534318641198) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356244527) (lf 9298276001523035996206) (lf 35738356244527) (lf 35738356244527)) (lf 1810637) (lf 17114816747))) (node (node (node (lf 13624254603) (lf 141304358969537) (lf 13624254603) (lf 13624254603)) (node (lf 128655344124042) (lf 8855355968876922372112) (lf 128655344124042) (lf 128655344124042)) (node (lf 1459221259950293061) (lf 8855446073854818779212) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16577847527)) (node (node (lf 10035244966473436872712) (lf 3309875) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1089973376620322962) (lf 9150359766565317345310) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15101190345) (lf 8855513644349823500462)) (node (node (lf 84628054252200188107210760) (lf 3375473) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610995) (lf 8265006130714777223212) (lf 138001528610995) (lf 138001528610995)) (lf 48934106505241) (lf 140204444672183)) (node (node (lf 53330676293663) (lf 1008916280780783688) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216607263) (lf 9372026953419035902006) (lf 69823216607263) (lf 69823216607263)) (lf 14967038159) (lf 1153060609606975708)))) (node (node (node (node (lf 286739) (lf 141304358756543) (lf 286739) (lf 286739)) (node (lf 1008911880453079196) (lf 6346391609265000529936) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 105015911243935) (lf 7896107289032050409536) (lf 105015911243935) (lf 105015911243935)) (lf 15101304993)) (node (node (lf 112709673787525) (lf 3227907) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583343) (lf 1080950779503951896) (lf 16040583343) (lf 16040583343)) (node (lf 1468229559387799558) (lf 9298240000213807661152) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 2056427)) (node (node (lf 1269907) (lf 3260741) (lf 1269907) (lf 1269907)) (node (lf 65425170161687) (lf 7527136360068471586846) (lf 65425170161687) (lf 65425170161687)) (lf 1080987069697294480) (lf 7718199347)) (node (node (lf 10805813389) (lf 3187075) (lf 10805813389) (lf 10805813389)) (node (lf 95509714830349899919687708) (lf 9298239971626505338924) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 778333) (lf 113643749955258445950943320))) (node (node (node (lf 1122437) (lf 70927023841345) (lf 1122437) (lf 1122437)) (node (lf 860209) (lf 7084324422609508073488) (lf 860209) (lf 860209)) (node (lf 70922862567457) (lf 9371954901322555981888) (lf 70922862567457) (lf 70922862567457)) (lf 1892581)) (node (node (lf 81604190059559036492267526) (lf 3260687) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460909) (lf 1117002666804314136) (lf 12953460909) (lf 12953460909)) (node (lf 8634004080183119200394) (lf 1949806) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429734147099646853164)) (node (node (lf 30238650343447) (lf 3178841) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 9371864810638310735902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810629) (lf 13724936101522781798452)) (node (node (lf 88521357615247) (lf 109964249595928) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 7896125293534955274286) (lf 139101174472877) (lf 139101174472877)) (lf 2056347) (lf 141303956054201))) (node (node (node (lf 4899086345) (lf 70926084087873) (lf 4899086345) (lf 4899086345)) (node (lf 1908873) (lf 7527082309176361648144) (lf 1908873) (lf 1908873)) (node (lf 141300197630113) (lf 8855446071655795523656) (lf 141300197630113) (lf 141300197630113)) (lf 15638241477)) (node (node (lf 113811198828687) (lf 3424537) (lf 113811198828687) (lf 113811198828687)) (node (lf 92484965266054652776169490) (lf 7084387479601361141788) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7449731087) (lf 110621361574202983892762670)) (node (node (lf 118209782145159) (lf 3195245) (lf 118209782145159) (lf 118209782145159)) (node (lf 1116998273120780468) (lf 7084369473998944649260) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 135804653068439) (lf 66528440148023)) (node (node (lf 8191210140627843104918) (lf 1135009369000722467) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211743) (lf 7600959377255090946100) (lf 35738356211743) (lf 35738356211743)) (lf 14832738461) (lf 2072701))) (node (node (node (lf 1269899) (lf 141304224751841) (lf 1269899) (lf 1269899)) (node (lf 11879686285) (lf 8855364976076177129488) (lf 11879686285) (lf 11879686285)) (node (lf 1459221259950268420) (lf 9372026965513663807564) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 7584161865)) (node (node (lf 9731956873) (lf 3244349) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025331) (lf 7600842271570151194654) (lf 134702591025331) (lf 134702591025331)) (lf 15101190289) (lf 1974385)) (node (node (lf 10671595675) (lf 3178869) (lf 10671595675) (lf 10671595675)) (node (lf 16845856947) (lf 9371810775139363586092) (lf 16845856947) (lf 16845856947)) (lf 66526963769369) (lf 140204310421719)) (node (node (lf 53328528777233) (lf 1135019269370642508) (lf 53328528777233) (lf 53328528777233)) (node (lf 96114251527134608856825886) (lf 8265006138411358617658) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 14966972575) (lf 1139548161054572732)))) (node (node (node (node (lf 1204357) (lf 140204310388927) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7084261372214724771856) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 8855355995265201438784) (lf 140200551833759) (lf 140200551833759)) (lf 17248821409)) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458745999) (lf 864786790262095896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564270277) (lf 9372063014101892137072) (lf 14564270277) (lf 14564270277)) (lf 7584178221)) (node (node (lf 12013723795) (lf 3211591) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8855301933377975222302) (lf 105015777091735) (lf 105015777091735)) (lf 1728659) (lf 16577880275)) (node (node (lf 121508719763613) (lf 3359103) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187765) (lf 9372080991117006307372) (lf 106115557187765) (lf 106115557187765)) (lf 104576584825608356753915930) (lf 141303956300021))) (node (node (node (lf 1613957) (lf 70927023743073) (lf 1613957) (lf 1613957)) (node (lf 1515687) (lf 7895981161854204739600) (lf 1515687) (lf 1515687)) (node (lf 106115691421857) (lf 9298276011418640646208) (lf 106115691421857) (lf 106115691421857)) (lf 1925351)) (node (node (lf 81605370723245044590043142) (lf 3408145) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16174817457) (lf 1135024762163740696) (lf 16174817457) (lf 16174817457)) (lf 13758980293) (lf 1957999)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 9150548917749667250206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1761367) (lf 16980582645)) (node (node (lf 122606352326807) (lf 900827138461597726) (lf 122606352326807) (lf 122606352326807)) (node (lf 7084401006900703232156) (lf 8855364992568851546158) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8389402717) (lf 9187586568371679461560))) (node (node (node (lf 13490004101) (lf 116061638510494949099438144) (lf 13490004101) (lf 13490004101)) (node (lf 15772016813) (lf 7896044212248988041232) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933595480224) (lf 9298276015816687157320) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1099005867796758692)) (node (node (lf 7600842271574581174410) (lf 3490077) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 92487031319406406267060242) (lf 9371810766343270563868) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 16040845519) (lf 140203907735727)) (node (node (lf 963870385950048390) (lf 3342701) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819341499) (lf 7084387488397454164012) (lf 12819341499) (lf 12819341499)) (lf 1108004270019068054) (lf 113039213253971786519461942)) (node (node (lf 1318945) (lf 1008913531800387648) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 9371810780636921724982) (lf 34638576148527) (lf 34638576148527)) (lf 8523620447) (lf 8658067517))) (node (node (node (lf 24740957921293) (lf 141303956250849) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 8855446040869469945872) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495621) (lf 9150548944137946316878) (lf 13490495621) (lf 13490495621)) (lf 16175145189)) (node (node (lf 9731940489) (lf 3162431) (lf 9731940489) (lf 9731940489)) (node (lf 16443154611) (lf 9297942726354516951070) (lf 16443154611) (lf 16443154611)) (lf 13758963857) (lf 16175194345)) (node (node (lf 12550660251) (lf 3309941) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026781) (lf 8855355984270085161004) (lf 35738222026781) (lf 35738222026781)) (lf 12691900403601495359512) (lf 135805189939383)) (node (node (lf 87045020344130017658339344) (lf 1144027568137027662) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405487) (lf 7600959380553625829434) (lf 106115691405487) (lf 106115691405487)) (lf 70925010280481) (lf 70927023792191))))) (node (node (node (node (node (lf 155653) (lf 141304358985975) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117047) (lf 9371864826031473524794) (lf 140200686117047) (lf 140200686117047)) (lf 12987084341976450662432)) (node (node (lf 81000833945388945089052676) (lf 9482770506746634698944) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702671) (lf 9298239956233342550032) (lf 11879702671) (lf 11879702671)) (node (lf 6912860233) (lf 9298167937122211463254) (lf 6912860233) (lf 6912860233)) (lf 16712016073)) (node (node (lf 11879587985) (lf 3350935) (lf 11879587985) (lf 11879587985)) (node (lf 16443220149) (lf 8855256897381701435422) (lf 16443220149) (lf 16443220149)) (lf 15101141137) (lf 17248952497)) (node (node (lf 51129505521677) (lf 3252619) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311925) (lf 9298122878036193493036) (lf 68723839311925) (lf 68723839311925)) (lf 136904298930391) (lf 9372063017957162926262))) (node (node (node (lf 1204363) (lf 9445881521099733975230) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049348) (lf 8855148803294062952464) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9371810785588751483038) (lf 9371873836529263165504) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 827427)) (node (node (lf 7527046286980976582788) (lf 3244301) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703087) (lf 1144014369366392856) (lf 7583703087) (lf 7583703087)) (node (lf 1044953874296242312) (lf 1228822) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 8389533773)) (node (node (lf 1482909) (lf 3424585) (lf 1482909) (lf 1482909)) (node (lf 135802505322675) (lf 8265042151815214858270) (lf 135802505322675) (lf 135802505322675)) (lf 1728709) (lf 2007157)) (node (node (lf 1302559) (lf 3244417) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 8855301942174068244526) (lf 139100906021045) (lf 139100906021045)) (lf 1810587) (lf 141303956299993))) (node (node (node (lf 9597689991) (lf 70926889590849) (lf 9597689991) (lf 9597689991)) (node (lf 1351817) (lf 9371720687753653223440) (lf 1351817) (lf 1351817)) (node (lf 141300197744801) (lf 9371864833728054919240) (lf 141300197744801) (lf 141300197744801)) (lf 1990851)) (node (node (lf 96217938927759) (lf 3211543) (lf 96217938927759) (lf 96217938927759)) (node (lf 30240126951443) (lf 7084261378811794538524) (lf 30240126951443) (lf 30240126951443)) (lf 14832738445) (lf 61030076637231)) (node (node (lf 84023517546408279848181766) (lf 3539297) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120639513) (lf 7084333445201925619756) (lf 8120639513) (lf 8120639513)) (lf 103367511432038939215151126) (lf 139104664461493)) (node (node (lf 105014032031895) (lf 878307491996762156) (lf 105014032031895) (lf 105014032031895)) (node (lf 9298023808193998979228) (lf 9371954891426951331886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101305037) (lf 16980599019))) (node (node (node (lf 9597722763) (lf 141304359002305) (lf 9597722763) (lf 9597722763)) (node (lf 128655344124076) (lf 9371810759746200797200) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (lf 974951)) (node (node (lf 18143082831885) (lf 3195187) (lf 18143082831885) (lf 18143082831885)) (node (lf 1089973376620331187) (lf 9372026939125384740892) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 15101190349) (lf 140203773255855)) (node (node (lf 10330573015638421454856) (lf 3285391) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16845873339) (lf 7527136367765052981292) (lf 16845873339) (lf 16845873339)) (lf 66526963769431) (lf 136905775538391)) (node (node (lf 53328528793625) (lf 918844288233209928) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638307647519) (lf 8855401025763917086774) (lf 34638307647519) (lf 34638307647519)) (lf 15101321423) (lf 141304224719037)))) (node (node (node (node (lf 286727) (lf 141304358953151) (lf 286727) (lf 286727)) (node (lf 123708011454621) (lf 6346382602065745772560) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309487) (lf 9372080998813587701818) (lf 105015911309487) (lf 105015911309487)) (lf 15101321377)) (node (node (lf 81000834017453136398098436) (lf 3187075) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745419407) (lf 9372080975723843518480) (lf 11745419407) (lf 11745419407)) (node (lf 1468220762757857286) (lf 9298276023513268551766) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 16846282987)) (node (node (lf 3422773267) (lf 3178821) (lf 3422773267) (lf 3422773267)) (node (lf 34638307680279) (lf 9150422816960100646942) (lf 34638307680279) (lf 34638307680279)) (lf 1008919579920498832) (lf 7852679219)) (node (node (lf 10537361549) (lf 3424633) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 9298167914032467279916) (lf 68723570745373) (lf 68723570745373)) (lf 16711885001) (lf 66528440393817))) (node (node (node (lf 1089541) (lf 2105473) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 6641602564839673528336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35738356260897) (lf 8855446067257749012544) (lf 35738356260897) (lf 35738356260897)) (lf 942187)) (node (node (lf 43432789811215) (lf 3162383) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460911) (lf 1135012667535654936) (lf 12953460911) (lf 12953460911)) (node (lf 13758980235) (lf 1556542) (lf 13758980235) (lf 13758980235)) (lf 8389238829)) (node (node (lf 30238247673875) (lf 3457359) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642742935) (lf 8855355976573503766558) (lf 105015642742935) (lf 105015642742935)) (lf 16443449541) (lf 13724936103172250681444)) (node (node (lf 34636696838159) (lf 878296495001272336) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557138605) (lf 7600959373956556062766) (lf 106115557138605) (lf 106115557138605)) (lf 1826971) (lf 141303956283609))) (node (node (node (lf 11208417415) (lf 70926621089889) (lf 11208417415) (lf 11208417415)) (node (lf 1908913) (lf 9150368766067990708240) (lf 1908913) (lf 1908913)) (node (lf 141300197728433) (lf 8855401035659521736776) (lf 141300197728433) (lf 141300197728433)) (lf 827461)) (node (node (lf 96217938911367) (lf 3326231) (lf 96217938911367) (lf 96217938911367)) (node (lf 63225878470707) (lf 8855220867485170778140) (lf 63225878470707) (lf 63225878470707)) (lf 5302214671) (lf 110620845065368920025317422)) (node (node (lf 100615985488007) (lf 3260771) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (lf 122610110881943) (lf 66528440377399)) (node (node (lf 122608365592727) (lf 900827140072210486) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738356244511) (lf 9372080992216517935150) (lf 35738356244511) (lf 35738356244511)) (lf 2072797) (lf 17114816699))) (node (node (node (lf 10403045515) (lf 141304358904001) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 9150503874056812068880) (lf 1417261) (lf 1417261)) (node (lf 1459208065542299652) (lf 9150593979034708475980) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16040911015)) (node (node (lf 10035244966473436856328) (lf 3326259) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (lf 16174932169) (lf 9372026984762365821102)) (node (node (lf 10330573028833030774792) (lf 3457393) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 8855301941074556616748) (lf 12819325083) (lf 12819325083)) (lf 66526426882073) (lf 136905775440087)) (node (node (lf 18143888220177) (lf 1117002671837872200) (lf 18143888220177) (lf 18143888220177)) (node (lf 96111964126363120197550110) (lf 9298276005921082507318) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17114587351) (lf 1153060609606975676)))) (node (node (node (node (lf 9518673074317735018500) (lf 140204578889967) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8265006124671624773776) (lf 6420178585559972954128) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551866543) (lf 8265042170506912530496) (lf 140200551866543) (lf 140200551866543)) (lf 17248821465)) (node (node (lf 95118293082253) (lf 3252619) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452239) (lf 864785690750451736) (lf 16040452239) (lf 16040452239)) (node (lf 1646665) (lf 9372026976508780085344) (lf 1646665) (lf 1646665)) (lf 1925323)) (node (node (lf 1466515) (lf 3293509) (lf 1466515) (lf 1466515)) (node (lf 105015777091763) (lf 7600923336363444011038) (lf 105015777091763) (lf 105015777091763)) (lf 1080987069563076752) (lf 16577896691)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 95509714830349899919622172) (lf 9372026947921477763116) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 761939) (lf 113643749955258445950812216))) (node (node (node (lf 1155205) (lf 70927023808625) (lf 1155205) (lf 1155205)) (node (lf 860217) (lf 7379472327789397770256) (lf 860217) (lf 860217)) (node (lf 96716463925156082222497824) (lf 9150666030031676768320) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1925349)) (node (node (lf 81605370651179753903570950) (lf 3293455) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879686289) (lf 1135017065582231576) (lf 11879686289) (lf 11879686289)) (node (lf 1679437) (lf 1998964) (lf 1679437) (lf 1679437)) (lf 13429788193594112835628)) (node (node (lf 47830836387863) (lf 3211609) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7896134291938117009438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2007261) (lf 13724936103172250566708)) (node (node (lf 105014166282395) (lf 138546786885656) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 8855355985369596788782) (lf 139101174472861) (lf 139101174472861)) (lf 9224371956932425629850) (lf 9445854497302812360920))) (node (node (node (lf 4899151881) (lf 116061638510497148659695712) (lf 4899151881) (lf 4899151881)) (node (lf 8560118009300832780424) (lf 8855247882485865283600) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 7121298999747529801888) (lf 9298167929425630068808) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16443547845)) (node (node (lf 6420178585566483398790) (lf 3522841) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031319406406334308386) (lf 7600923335263932383260) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 12322920488879339945998) (lf 140203907735787)) (node (node (lf 819742003734659206) (lf 3244397) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 8855256905078282829868) (lf 1531963) (lf 1531963)) (lf 1108007568621101266) (lf 69826975031351)) (node (node (lf 8191210140627843104910) (lf 900827140743299136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 9371909858729212428340) (lf 69823350956087) (lf 69823350956087)) (lf 16980353181) (lf 8658067579))) (node (node (node (lf 1663115) (lf 141304224751809) (lf 1663115) (lf 1663115)) (node (lf 12684992677) (lf 9150512881256066826256) (lf 12684992677) (lf 12684992677)) (node (lf 13758963909) (lf 9298276018015710412876) (lf 13758963909) (lf 13758963909)) (lf 8121032777)) (node (node (lf 10805715087) (lf 3277117) (lf 10805715087) (lf 10805715087)) (node (lf 12685058227) (lf 8264925058224903012382) (lf 12685058227) (lf 12685058227)) (lf 16174932113) (lf 8657969263)) (node (node (lf 10537361547) (lf 3195253) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 7527172396562072010796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66526426767385) (lf 140204310323415)) (node (node (lf 35736342700049) (lf 963883575726948387) (lf 35736342700049) (lf 35736342700049)) (node (lf 96114251527134608588390430) (lf 8855301948771138011194) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17114587295) (lf 1153060609204125884)))) (node (node (node (node (lf 1597573) (lf 140204310257855) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 7379409277394614468624) (lf 12148121765) (lf 12148121765)) (node (lf 140200551768223) (lf 9298077853035035983936) (lf 140200551768223) (lf 140200551768223)) (lf 9445746397716005191840)) (node (node (lf 7526974222789667537028) (lf 3326211) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 927837185984806936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (lf 8389484621)) (node (node (lf 14161207443) (lf 3227975) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 9150449838557864919070) (lf 135802505339063) (lf 135802505339063)) (lf 16309215443) (lf 16577880243)) (node (node (lf 12684861581) (lf 3383707) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187757) (lf 7600878309163263246382) (lf 106115557187757) (lf 106115557187757)) (lf 1827037) (lf 136905775554793))) (node (node (node (lf 1105927) (lf 70927023743041) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 8264916043329066860560) (lf 1368201) (lf 1368201)) (node (lf 141300197744829) (lf 9372062987713613070400) (lf 141300197744829) (lf 141300197744829)) (lf 1990887)) (node (node (lf 81605370723245044522893318) (lf 3440913) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16174686353) (lf 1144031961552699416) (lf 16174686353) (lf 16174686353)) (lf 13758980237) (lf 69826572574799)) (node (node (lf 47832447049751) (lf 3440993) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 8855446048566051340318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986683991) (lf 139104933028021)) (node (node (lf 105014166282383) (lf 918841536971112478) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697964) (lf 9150512897748741242926) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6510321693) (lf 9445854497302006923448))) (node (node (node (lf 13490069641) (lf 116061638501487749844697152) (lf 13490069641) (lf 13490069641)) (node (lf 15772115117) (lf 8855274904083629555728) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933327044768) (lf 9372062992111659581512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1892455)) (node (node (lf 7600842271574581174406) (lf 3359007) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 102816619602099) (lf 7896107269240841109532) (lf 102816619602099) (lf 102816619602099)) (lf 14966972559) (lf 132507191861423)) (node (node (lf 963870386419851398) (lf 3162479) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107379) (lf 7896044227642150830124) (lf 12685107379) (lf 12685107379)) (lf 1108007568621101206) (lf 113038991888536552793096246)) (node (node (lf 18144022470681) (lf 1116999922857476160) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576148511) (lf 7600959378354602573878) (lf 34638576148511) (lf 34638576148511)) (lf 6510338079) (lf 8389566525))) (node (node (node (lf 42333143965709) (lf 141303956250817) (lf 42333143965709) (lf 42333143965709)) (node (lf 846773498580074636) (lf 9150593946049359642640) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15369609413) (lf 9298122896727891165262) (lf 15369609413) (lf 15369609413)) (lf 16712016101)) (node (node (lf 97317584773261) (lf 3211583) (lf 97317584773261) (lf 97317584773261)) (node (lf 12685090997) (lf 9371729702649489375262) (lf 12685090997) (lf 12685090997)) (lf 16175079629) (lf 17248952559)) (node (node (lf 6862900449933387776138) (lf 3342709) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 9371864818334892130348) (lf 68723839311931) (lf 68723839311931)) (lf 15101272279) (lf 9372063017957968363734)) (node (node (lf 87046201075363972919820312) (lf 1135024766928781398) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691405471) (lf 7896107285733515526202) (lf 106115691405471) (lf 106115691405471)) (lf 12987084341976450695256) (lf 70927023726655))))) (node (node (node (node (node (lf 286725) (lf 141304358985967) (lf 286725) (lf 286725)) (node (lf 106113677910161) (lf 711647907975200784) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691307167) (lf 9371909862027747311674) (lf 106115691307167) (lf 106115691307167)) (lf 12987084341976316444704)) (node (node (lf 81000834017446539126980612) (lf 9482770504547611443392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 9372026932528314974224) (lf 16040468655) (lf 16040468655)) (node (lf 6912925769) (lf 9371954913417183887446) (lf 6912925769) (lf 6912925769)) (lf 9150666052579048063176)) (node (node (lf 6493974569610265067656) (lf 3375425) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443154597) (lf 9371765731446508404766) (lf 16443154597) (lf 16443154597)) (lf 16174882961) (lf 1153054011731804336)) (node (node (lf 10478164982626875817996) (lf 3277175) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 33538661785629) (lf 9371909854331165917228) (lf 33538661785629) (lf 33538661785629)) (lf 136903762043081) (lf 9372058511608756486326))) (node (node (node (lf 1597579) (lf 9445881521099197104318) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 9297870661063897497616) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588483047582) (lf 9150548936441364922432) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 876647)) (node (node (lf 1171471) (lf 3260685) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 927847081589604376) (lf 7583834161) (lf 7583834161)) (node (lf 5302231115) (lf 1310752) (lf 5302231115) (lf 5302231115)) (lf 8389533741)) (node (node (lf 1482885) (lf 3391821) (lf 1482885) (lf 1482885)) (node (lf 100617327796375) (lf 7600977379558972555294) (lf 100617327796375) (lf 100617327796375)) (lf 2007251) (lf 66528306159669)) (node (node (lf 18144022421519) (lf 3277185) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399599773) (lf 9150449847353957941294) (lf 103916399599773) (lf 103916399599773)) (lf 1827027) (lf 141303956299961))) (node (node (node (lf 10134560903) (lf 70926889525345) (lf 10134560903) (lf 10134560903)) (node (lf 1908901) (lf 7084333429808762830864) (lf 1908901) (lf 1908901)) (node (lf 106115557171361) (lf 7896134315027861192776) (lf 106115557171361) (lf 106115557171361)) (lf 1089999768121016514)) (node (node (lf 113810124972175) (lf 3227927) (lf 113810124972175) (lf 113810124972175)) (node (lf 63225610018867) (lf 7084324429206577840156) (lf 63225610018867) (lf 63225610018867)) (lf 990904631520952460) (lf 69826438094895)) (node (node (lf 84023517546408279781031942) (lf 3162467) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 8264925065921484406828) (lf 12416639157) (lf 12416639157)) (lf 135804250415315) (lf 16980549813)) (node (node (lf 105014032031887) (lf 1135014320024813612) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 9298239972726016966702) (lf 1564735) (lf 1564735)) (lf 16980386013) (lf 16980598971))) (node (node (node (lf 10403029131) (lf 141304358969585) (lf 10403029131) (lf 10403029131)) (node (lf 128654538801290) (lf 8265042144118633463824) (lf 128654538801290) (lf 128654538801290)) (node (lf 1613893) (lf 9298122895628379537484) (lf 1613893) (lf 1613893)) (lf 16040927463)) (node (node (lf 10035172900632860393480) (lf 3227955) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089971177462849682) (lf 7084324430306089467934) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 16174932173) (lf 9372026984762366017742)) (node (node (lf 10330573028833030774806) (lf 3309935) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325107) (lf 7600923344060025405484) (lf 12819325107) (lf 12819325107)) (lf 53332287348761) (lf 140204444672231)) (node (node (lf 35736342749201) (lf 927851487487967304) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216672815) (lf 9150548930943806783542) (lf 69823216672815) (lf 69823216672815)) (lf 17114603743) (lf 141304224522429)))) (node (node (node (node (lf 155659) (lf 141304358887647) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 8855139796094808195088) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 7527172407557188288576) (lf 105015911309471) (lf 105015911309471)) (lf 15101305049)) (node (node (lf 112709673787531) (lf 3195139) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040452263) (lf 819741997224149016) (lf 16040452263) (lf 16040452263)) (node (lf 1468229558850879494) (lf 9372081014206750490710) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 16040943819)) (node (node (lf 5570453523) (lf 3195205) (lf 5570453523) (lf 5570453523)) (node (lf 65425170161715) (lf 9297996769550045495326) (lf 65425170161715) (lf 65425170161715)) (lf 1080977173958426768) (lf 7986896947)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 9371954890327439704108) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 136904298930377) (lf 70926621139033))) (node (node (node (lf 4630618117) (lf 70927023841393) (lf 4630618117) (lf 4630618117)) (node (lf 466993) (lf 6715389541134645952528) (lf 466993) (lf 466993)) (node (lf 70922862583869) (lf 9150593972437638709312) (lf 70922862583869) (lf 70922862583869)) (lf 876579)) (node (node (lf 43433863553039) (lf 3211535) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 1144019866924613656) (lf 11879702673) (lf 11879702673)) (node (lf 15772278987) (lf 1605700) (lf 15772278987) (lf 15772278987)) (lf 13429788193594113032268)) (node (node (lf 47830433718291) (lf 3490127) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802505322647) (lf 9150503881753393463326) (lf 135802505322647) (lf 135802505322647)) (lf 1777861) (lf 112434676557187077582389300)) (node (node (lf 86441664369572614550798358) (lf 878307490117713936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557138589) (lf 9298059828740921819182) (lf 106115557138589) (lf 106115557138589)) (lf 2056403) (lf 141303956283577))) (node (node (node (lf 747680011046158471) (lf 70926621089857) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1515657) (lf 9371729694952907980816) (lf 1515657) (lf 1515657)) (node (lf 141300197728417) (lf 9298122893429356281928) (lf 141300197728417) (lf 141300197728417)) (lf 7852564549)) (node (node (lf 113810124955783) (lf 3375385) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610002451) (lf 9371729701549977747484) (lf 63225610002451) (lf 63225610002451)) (lf 7449862223) (lf 110621361578709332567638062)) (node (node (lf 118208171532423) (lf 3309923) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622837) (lf 7379508371979579588652) (lf 16711622837) (lf 16711622837)) (lf 135804250415255) (lf 69827109511255)) (node (node (lf 7010483411371519295630) (lf 878307492936286266) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823350956091) (lf 9298023803242437673012) (lf 69823350956091) (lf 69823350956091)) (lf 1810589) (lf 16846250171))) (node (node (node (lf 1171595) (lf 141304358772929) (lf 1171595) (lf 1171595)) (node (lf 4094009357) (lf 9298077826646756917264) (lf 4094009357) (lf 4094009357)) (node (lf 11953940561512800755716) (lf 9371954907919625748556) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577781927)) (node (node (lf 88520417992845) (lf 3178813) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325524299827) (lf 6862972508620426952734) (lf 64325524299827) (lf 64325524299827)) (lf 13893181585) (lf 9372026984762097385646)) (node (node (lf 2080612379) (lf 3482023) (lf 2080612379) (lf 2080612379)) (node (lf 16845889723) (lf 9150449846254446313516) (lf 16845889723) (lf 16845889723)) (lf 66526963769417) (lf 136905775440055)) (node (node (lf 35736342732825) (lf 1135017070347386952) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251527134608856891438) (lf 7379562422871689527354) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 14967038111) (lf 9445872513900345000124)))) (node (node (node (node (lf 1106053) (lf 140204578889919) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 6715326490739862650896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551866527) (lf 9298059838636526469184) (lf 140200551866527) (lf 140200551866527)) (lf 15101272225)) (node (node (lf 112710479126669) (lf 3260675) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458746023) (lf 1116987273641295896) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973286981) (lf 9372063005305799114848) (lf 5973286981) (lf 5973286981)) (lf 8389533803)) (node (node (lf 1728659) (lf 3342661) (lf 1728659) (lf 1728659)) (node (lf 101717107957911) (lf 7896071241543333707806) (lf 101717107957911) (lf 101717107957911)) (lf 1761491) (lf 16443662515)) (node (node (lf 14832378013) (lf 3375485) (lf 14832378013) (lf 14832378013)) (node (lf 95509714816837451367415836) (lf 9298276000423524368428) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 761931) (lf 113643749955258445145505848))) (node (node (node (lf 13221601413) (lf 70927023808609) (lf 13221601413) (lf 13221601413)) (node (lf 1368229) (lf 7527046280379342618640) (lf 1368229) (lf 1368229)) (node (lf 96718788228421268019740704) (lf 9298239982621621616704) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1990885)) (node (node (lf 81605370723237347941498886) (lf 3326223) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686381) (lf 1080976068271767576) (lf 16174686381) (lf 16174686381)) (node (lf 5167947789) (lf 2015350) (lf 5167947789) (lf 5167947789)) (lf 13429788190295175299116)) (node (node (lf 30238247673863) (lf 3359067) (lf 30238247673863) (lf 30238247673863)) (node (lf 9076653869361651925142) (lf 9298086841542593069086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2007237) (lf 16980549875)) (node (node (lf 88521357582479) (lf 1134992876326117404) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971869) (lf 9371864819434403758126) (lf 139100905971869) (lf 139100905971869)) (lf 1810525) (lf 9445854497302812360888))) (node (node (node (lf 9731907719) (lf 116061638510497148659695680) (lf 9731907719) (lf 9731907719)) (node (lf 12550791341) (lf 7896026197850478526480) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595545776) (lf 9298239987019668127816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443547813)) (node (node (lf 7600770206283894702214) (lf 3375389) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 8855301932278463594524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16040714443) (lf 140203907735783)) (node (node (lf 963857191810515078) (lf 3260781) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638710399027) (lf 9150404810258172526636) (lf 34638710399027) (lf 34638710399027)) (lf 999917878962176150) (lf 113039213253971786519593046)) (node (node (lf 8191210140627843072142) (lf 927848738507571264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956079) (lf 9150593965840568942644) (lf 69823350956079) (lf 69823350956079)) (lf 6510338135) (lf 8658067573))) (node (node (node (lf 1155085) (lf 141304224686273) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 9298122862643030704144) (lf 11611185293) (lf 11611185293)) (node (lf 125907840344261) (lf 9372062994310682837068) (lf 125907840344261) (lf 125907840344261)) (lf 16712016103)) (node (node (lf 11879456911) (lf 3309885) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460787) (lf 8855220868584682405918) (lf 134702859460787) (lf 134702859460787)) (lf 15101173961) (lf 13577380161132323209264)) (node (node (lf 12550643867) (lf 3228021) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 8855337969871575646252) (lf 1548349) (lf 1548349)) (lf 12691900407449987498056) (lf 140204310323383)) (node (node (lf 53328528744465) (lf 1117005965339246627) (lf 53328528744465) (lf 53328528744465)) (node (lf 96114251522628260181950494) (lf 9298023806540972556346) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9371954918370892693662) (lf 2089087)))) (node (node (node (node (lf 1138823) (lf 140203773386943) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 7526983229984559317008) (lf 15369347237) (lf 15369347237)) (node (lf 7084410014100092207262) (lf 9371864829330008408128) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 843877)) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1080959575597105176) (lf 1450033) (lf 1450033)) (node (lf 13490495625) (lf 9372081032898448162936) (lf 13490495625) (lf 13490495625)) (lf 8389484589)) (node (node (lf 12013756563) (lf 3260743) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 9298023791147809767454) (lf 135802102669463) (lf 135802102669463)) (lf 16443449555) (lf 16846315699)) (node (node (lf 14832345229) (lf 3506559) (lf 14832345229) (lf 14832345229)) (node (lf 106115557187741) (lf 7600923345159537033262) (lf 106115557187741) (lf 106115557187741)) (lf 1810643) (lf 136905775554777))) (node (node (node (lf 1543626759) (lf 70927023611969) (lf 1543626759) (lf 1543626759)) (node (lf 1908903) (lf 8855211853688846254096) (lf 1908903) (lf 1908903)) (node (lf 106115691389089) (lf 9372081002112122585152) (lf 106115691389089) (lf 106115691389089)) (lf 1892547)) (node (node (lf 113809185431691) (lf 3457297) (lf 113809185431691) (lf 113809185431691)) (node (lf 8855301943827497320592) (lf 1117024657037197336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 112713566560397) (lf 69826572574767)) (node (node (lf 84023517438318590189256710) (lf 3473761) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655833) (lf 9298167906335885885470) (lf 3825655833) (lf 3825655833)) (lf 5973401623) (lf 16712114405)) (node (node (lf 122606352326799) (lf 927828389891694622) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697948) (lf 9371873826633658515502) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6241755165) (lf 9445854496202495295672))) (node (node (node (lf 900799099506311300) (lf 141304359002361) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791307) (lf 8265006115321614434320) (lf 12550791307) (lf 12550791307)) (node (lf 9445602263833815416992) (lf 7896134317226884448332) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7986815079)) (node (node (lf 7600842271574514024582) (lf 3178785) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 133602945179827) (lf 9298059818845317169180) (lf 133602945179827) (lf 133602945179827)) (lf 16040714383) (lf 140203773485263)) (node (node (lf 7896026205551422750854) (lf 3211631) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916399648923) (lf 9150422824656682041388) (lf 103916399648923) (lf 103916399648923)) (lf 1108007568553951382) (lf 113039213253971785714155574)) (node (node (lf 53328528793629) (lf 1135012667535654947) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705591) (lf 9298059833138968330294) (lf 69823216705591) (lf 69823216705591)) (lf 6376054863) (lf 114852675792889672658288700))) (node (node (node (lf 42334217707533) (lf 9482770506747171700960) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 13758931077) (lf 8855446074954330406990) (lf 13758931077) (lf 13758931077)) (lf 15638241481)) (node (node (lf 10805715085) (lf 3244351) (lf 10805715085) (lf 10805715085)) (node (lf 134702859493557) (lf 7527091324072197799966) (lf 134702859493557) (lf 134702859493557)) (lf 15101173905) (lf 141303419363505)) (node (node (lf 1286173) (lf 3162487) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 7896134299634698403884) (lf 33539064504349) (lf 33539064504349)) (lf 14564384969) (lf 9372063017957968363702)) (node (node (lf 87046201075363972919787536) (lf 1135030259721961507) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117051) (lf 9298059835337991585850) (lf 140200686117051) (lf 140200686117051)) (lf 12986944728738600517664) (lf 69826975227967))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32da6efc665091d0ba61748ca899cf198c6734ddd8e1e18c26edc6350c661ffc3fd86e799661b9c65c4413882632b20adc15b1949339e2698ce687f70fec65648178d161b4a1e1c317064e095214ac3c31955067665b88171959028e016819d014501be14a806e9bb30b7419940c9819a03240154dc186160c346da8d1880930124032802a85c70c8c17147858c7619043be47818f0218f43c246e78dfa1b9a26fc4c9091612343318041088b32cc26f8ca281df06940c98213042211140778dc11959346618683131a3232a228dc51b0e420b9a0acc5f50bda05626ebc4a90be216d26eac5a30b3a209c33588249ba71c5c3a44dd188c212ec26c84b29b9f0974323417582ea05dc1354bbd864a0b92208cca908220b9a5ddc159194929d65398c9b107e3242539c85110723252526c1a501b6328c5268a4b016229ca526c0ad01562eea0aec1a501b6328c0ae8a75016229320aec0ab015a2ef20acc159004205726e6c0a319410a461488ca29b9706940e481b91946329c03180e501693726159845e87fb0ff46564dc78066011c02f48ed8e2e191a44fc89f11d9355e4878995126910f621e8cac90232044659489592aa22544bb873291c7255445bc98512ed22ce44f88b68df31be4659488d91c622346ab4899913222ca6e2c36506c616d26e1cca11946019404d4dc1835a328a6dfc5750e5936f63738cb29aa335444714da9912a25dc396441188220ba208ac11505f636a26ddc79b0e2a0c143f28748832b113c0ca8212831b06346504d2b86160c4c18887b9995a34ac65447b58f6a09443dc40d781ae328a6dcc72d1b6f244c4b289789b6b04546544d478e2e351a6d9c88d11c506d60da8ca69b6325fc4c9890c91cf26144734daf833a32826c0c8b312ca24026b5cd6b12fd230e6c088c29b5b1ae46d5c89912ad36a61b382e886c31f74325870d06c1369e25584ad04d11c7638e835e9b4b06546534da399520c946954da1877e0ef40bf826d01110bd608a871d05ea0b9a6cfc7150f361dfa6cec7dd06c30bbc399435f822a0bd4174835f06c216d26cdc3251a4a0da41b585b49b3306b46cbc281017909e613c8caa9b2b264c4614d9381de328a6c8c6f109ce1ba26c7c64f08d5363629b8d8b8e161e343ab429399660a4c6564d7d8d1233e2689c70b1a2501be136806f1af9362626f86fd01bb19ac37740db81b6007c06e4d878c961f7413781830d6e02244ac88a9927222a26c2c005000205840d4813e9b070d5c68a4d81932625426bfc29504da09bc65080651afb1a441334d7b84fe1a443754d798fae1f7465c8cab032a33d26adcd5b0179232e4658939131114be2978cae910b221465c4887910e32e26a7cd4f123935de03280ef032602726bacd01129135ce4c98918822f0a546514113822e044c2da4d719a0a23223cfc79f196122b64c988ac9adf01a40154d6d8c9618c2408c8111959226e49086311136253a6b5c88d1ad325cc3964d6799560bd46544d618cc6123a38dc7190e36358225fc461097e01ac2594d659162358e4c2891c9ac314cc2da48b5916a24e44b34d5f84f232ac32587dd1abb0bbc3974d4d8e3a32a2367c68b0d9d349608a8d249a6f11846a647878e3a34dc3c34d3b9a7632826a6c7090e1a35326adc8b1118f261446348cd913e23326a6cd4d196935663c38cb69a2b001c0028d149aaf25cc3994d3d9a7a32826aac6530cb209526a9c42b072135464c989729a9f26144b04cf780d209e467b4d158e1a34526a6c6550c8d352e3e987d7077e10f465c4d499952351e08a82f506b20ba2690c66b1a413516358864b0a6d350e1b38d3c9a8319041354d3f8fb6215a69ec0690d2209aa69dc06904d534e6385864b112322444a486309a6f19742474d3581fe130c04e4d338f221cb2698c007000a1c3c16d4d2f918a34b64ca88e49a57045417a835905c534a644d88ca9a4f32dc335881b0f0e19043784d258e3a0baa691c89b1169348640d86f09a3f0bbc29b4d1d8ffe0a043694d1b86ae0b5268cc2e70e3a32da68bc313028d345617782d88a6f14dc65a4d138f1a1d72686cd0d194934462228ca68f4b1e9465b4d0f834a02d2686c0491945227644f889c9a170b8c6544d098ec2341e4c38d0592ca247a213c427195901360268ca49a0732946568ca70372085a30cc619194d34064ca891a86bb32a41ae8caa99ff10bc3ec839099fb00bc67184b719f7245c04588ab913e22aa67cc06f05220d9c1354cf786b6098a67ac61b089e0862679cca9022a00aa678c6950b6933be137808a99db1c743234ceb8ffa10bc1fa4ce9805a11c23afc27919c632822bec57d19610516004800f028d05060a0800b02891d6e3ad86290ebd339e020848e99cb125424d8cb10cca010429e849099c700bc25b864d08dd338630f86270d6d337e311862d0d6d3376185831119521c5c66dc2fb022a0b9a66cc26d00de0d741758cd78c8209a266ac70b0f1a15043ad4cd3806e02ec04e4cd184fe0a04667c267199b01bc6514ccb85de32a408a80350055332601d8480998f0d8c0398268998b10b40d583f29987012407a81b701ad33061aa835719520cac08d82ea811b09fc037826b01b2037c07a817b03a502260448003011902ee07080f101fe328c6538281035602e605c8009017532fe25a84b7197b144465dc0f11941) (ReplayFast.packedGroup 6 0x329c2278caa8e071c0c65c479b997232dc3cd8cb48f5b32e465887ad19691e8e65c87a3196d1ec665c87b1196120366568cb9101a32da3d2ccb90f4a32c265dccb91a2232b221eccb9087a32aa37eccb90dfa32ca40fcde91971107e20f8cac81bf037c651454b996e152c658480b9972202c65b480f9972203c65948199966206465b454d9962153465241cd995a073465241bb994e06ec65241cb994a072c6514553994a154c65b481d9966207c6564813995a207465b47f5995a204c65c460d8c1a329a0dfcca7037e328a26dc4db1965182e3058cb88c131824658455b82561d2c2b0855a8fe720b439283770fe91fc641683770fe1131e1bb87250fe501de2338077098d03160628ca2818303046514207840e329a083c0a700ee076c08340f9994e03e465041038206329a04cc099194103fe65380ff19411c8e65d8ca281f703ec650408f811e328205fc0bf194503ce0798ca28847108c6564429885232b20d1c07706ee076c0d142c18e960b04392872286eb0f1c1bb82c106e91b8e3718cb28db31b6465946e58dca32ca069c0d319451b7636e8cb289c31aec05384e0819f033c65140c7818e328a061c0c31945032e0658ca281a3034465144d989b2328a26ec4dd1945036606c8ca285d70bac65442e585ca32a2212c42519591ba63748cb28ddb1bb465946f18de232ca377c6ef1965036e06d8ca2817702ec650458d8b1a32c239dc73b1969148e65a8523195d1cde39b8cb48e871d0c65a473f8e7e32d2294ccb50a5232c229ac535196914ce2998cae8a4f149c65a45258a4a32ba290c521196114ae2958cb08a731c9423385610a7111ee23d8cae8a6332d42988cb08a3f32d428f8cb08e8f1d1c65a447988f232ba296ccb5196214b465747818f0232da3bcc779196d1dee3bd8cb68ed71dac65b431f996e0c7c65247778eee32da3b7c76f196d0cde3a5812b05820f1c19b441b883632b26f6cded196d05360a68ca482a7054c65243358e960f1c160833486731d2c09582c106710cf609583c70e960b0419e42dd85ba32a21fcc3f919590c7665b831d19590c6e656831b19490c8e6568ca5064632a2207c40f19590ca665b83291951106620c8cac881b1034656414b82963292200c401195922064408cb8837b32b465381bd19450a6e6568cb30536328a025c04b194501160228ca286770f1c3a5812b06750cce09583c705820cca229ccb908a6329a221ccb9088632b2382c7051971112e655844b194d0a266598289194510e6655843919590a0e1418cac8e031c0465940fd994e03f46504105820a329a07bc0f71945113665c844d195504060808ca0850b0a146514cd39942334c6574883910632e23a4c74919690f061e08caa877f0efc65543bd877a32aa04ac095194109d613a8caa84f732ac13d8ca084e309c4655427384e6328213bc27719411d7e3af8caa85f30be465442fb99520bec65a42f7995632d417b8ca885bf0b7c65442f185e232a2184c2c10e4a0ddc18447418e8232d21d2c3a519550ede1db8caa875f0ebc6554305996a0c1465542fd85fa32aa181c30319550eb61d68caa87470e8c65542e185c232a20e0ccad0382329a0dac1b51959111e6538447195510fe653843f1959064e65381931941364e6538d93194108061008ca6833332ac6508199194d36966d28caa8c27184c653461b9972186c6534617994e185c65840f5994e03d46514cc3994e32946618ca299eb32ac65c8cf5194d05560aa8ca482af055c65247bb8ac21c943a587ba8cb71c94233865a894b158423384a48a6f14dc6574cc9999232ba240c481195d19a63348cb68cd732cc3358cb68cdf19bc65b466d8cda32ca38accb50e2a32da195c32b196d35366a68cb6903732dc656881b1965153e6528cb70a9e32c2197cca5195a0cbc65b479f996a1e7c65b4317994a0c5c6544325996e32b41928ca886b332ac654835919591bae3758cb2997b32f46514cbf997e328a23ac475195d13062608cae897712ec657447d88fa32ba049c093194112f625e8ca088ef11dc65744c3995e130c650427d80ee0ddc13e4829905a1aec3a583c71051013e09580a7009d331e6638caa86cf32a41b38cac99f332b46548cf919450d6e655835b19590a461488cac84f309e465046918d2232ca23fc47f195d00ee01d8cae8cab32d432a8cae88c31184657408d8256328c1e3808c8a5f14bc6584cc1996e3304652449b995e126c6584e05892e14f46ff4e0180321a4470048b58a2a144424a84c91be503c63ff80f119460a0433284d30da622d405d4df5899219942a184928c2b1bcc30a8df50a16132405d43218cc21ffc365431586420c5412a4e0384fe035606a8ca286330c6419482549c030a1c1334dff88e237c426f432b994a0cac6544dfd883620942d981d49bf72434239415f82be3292636c83b106a31b43548b8a9bf311c46f8848a90ff21fc65c4ddd843637726fbccb11beb1bcc37a85150c2a32e26f9c471091e37c66b9890c8b4316742d084e08b231644658436b99520dac65642e785ce32a26f7c1a7027d37b618c8ca89b3f367c65b4deb88e611c425a84970a1a37a630a8cb0878b0f146554d19861634626f3c68b0dea1aba6f2c99311151dfe3bf8cb687ff0ffc6564de38e7e19f432d477d8efa32da6f0c68b0dea1f6c35847838f06)) (q (ReplayFast.packedGroup 6 0x3282095c12b078e376228dc51b195110462088cac977b32dc6568bbd195105660ac8ca48f0b1e1465b4ca3994637446574dc5905a0f1c6ea4cab994a372c6564377905a076c1bb8dc8814732ac0518ca09b77371c65240c98192328a024cca5194601246504cb5996a374c6544daf9bd632e2037ccb300de328a6c6cd8d195d36866d08caa91db32a44768cb499db32a46768cb69b3f32d46cf8cb8832b329c65c8195195534ae6958caa9b3732a465b8d9b19590d7e655835f19511c7665b8ca90e3a32aa6d1ccab195a368c65b42f5995232dc17a8caa9a8f32ac6548cb51a8e32b206eccb701ba32ca6c8cd911965362665c8cb7196636246514115995232b408a8cb49afb32b46518d7d195135fe6e28caa9af732ac65a8cb71b7632e26bccd79194d12fe65784bf1941349e6568d27196534966548d25196d1c6e65b871b195d35166a28cae9a3f347c6574d35994e32bc69a8ca09aef329c6508d77194535be6b78ca09aab35546574d5f994635fc6594d21995a32dc6908cb29a9735ec6594d43995a32a46598d43194134f669e8cb299ef32ac6508cf7195934de69b8cae9a9332b46a58caa8f0f32a43c38cb690c732ac6a48cac8f731ee4655461d9abe3282102c205194d08261048ca68373329c65681b9194907266528cad0392328a0dbcca7194a06dc6514561905a076c2b0861c904b20b43a583c71049074e0ed812b078e074a0ecc12b078e029c0ec41d183b604ac05381d083af076c09583c7014e075a308c6111971183e3078cb0841f083c653482b90c632e2411c82d0d760f1c3a58822904f1aec1e3874b1055208641686bb078e209a40ac82d0d761d2c4104417882e32b20e1cca50386328a0e2ccad038a32920e3ccad038e328a0d8cca7036232920d9cca70366328a402ccb7100a32e2403ccb9100e32ca3dfccb3102a32da033c067194101c60388ca280db01b4651406b80d632821b9c37319510dc61b88ca886c70d8c6554369995a0da4654436f86de32b21b6c36d19590d961b28caa8db71b6c65940cd819a328a20ec41d1959105620a8cac8aa332dc2a88ca482a3054465247758eea32da2a3ccb10a8e32da3b9c773196d1da63b48cb68abf1d2c095855e8b0b161465845838b0632c22a4ccb10a9232920a7c14f194915562b0874b0aa915663a58561025615622abc12b0ac2155a2aec56102561d2c2ae4421884232b2392c5610e4a20b43df47b7905a1d2c39287b68f7b20b43a585610f7921a64348cb890e721cc65c487b90f632e23b6c76d196d1dc63b88cb68ecf1d9c65b47b58ac21c943a5882d0f691d963b28cb68ec71d8c65b458b8b1632c22c7c58f196116062c08cb08b0f161c6584cdb9952336c65a473d8e7a32d23d9ccb90f6632c23d5ccb10f5632da3d3ccb70f4e32e2180c30119690bfe65582ff19690bce65a82f319511ebe65a87af19711e8665b87a119690c1e1838cb4853b1aec05383c70539065e0cb8ca68317062c653418f831e32aa0cfc19f19410e9e1d38caa833732ac0cd8ca68343068465541919956064465040918122328242fc85f197121864308cb88fc732ac3f18cb88fdf20b439283770fdd1f8665c87e119690eae1d58caa8fcb32ac65c87e519691fa665a87e919550ee61dc8caa87530ea465540a5814a3282050c0a11941026e04d8ca0813f027c650411f823e32a20a4c1491949047608e8ca48233046465241118222329208dcca5023632a21ddc3bb195507560ed80a7078e07520e7c1db0256029c1e381ce864f32941938ca8851f0a3c659428d851a328a196ccad065a3292198ccb70662329214cccb30532328a14bccad052e32ca3d4ccb10f5232da3ceccb50f3a32da018c0311941011e0238ca48b131624658457f8afe32c2251c4a3196112862508cb0893f127c6574ce599ca32ba38cc719196d1c7e38f8ca88e431c846544717996a1c5c65446d78dae32ca383c82d0d761c1a37dc6fb19651ce639c8cb48e8b1d1465a46518ca232d232bc6571969196632c8cae8ca7194c657409d813a3282688cdaf1955025e04b8ca0898b13146504ccb9996328201ac035194101a60348ca0806f32bc01b8ca080cb328c0328ca08ccf199c65946ff99661bfc65c4287850e32ca08bc117196520464088cb889af135c65946d58daa32ca145c28b1959337666e8cb499b332a46558cd91945127624e8cae8fd720b439287ea8fdb20b41bb87250fd91b863708cb28dbf1b7c659468f8d1e32ca346c68d1965117e416837703b6117a201c40319590ece1d98caa873b0e74655445d905a076c1e3845c90fb21f465c43b1876232aa1cdc39b1955102e2058cac88af20b41e3837708ad080e1018ca68417082c6534405880a32b2220ccad088232e2437c86f197121ae4358cb887430e84655445583b60f1c1bb845488b320b40ed83c706ee116222dc82d078e0ddc0ed845a876b0ed4655420d841a329a21dccab194e10ec656444999721124655439f873e32aa436c86d1971101e2038cac90cb219465c445199721144653487990f232e243ac875197110262048cac8427084c6534217842e329a10ac215194d086610c8ca684230844653487790ee32e2444c8891971202665c8cb3101232da3f3ccb90fce32aa37cc6f91971219e4338cb88c3332e430c8cb090e321c465c444f9972) (ReplayFast.packedGroup 6 0x125437e8b6d14660864154805102fe03ac07680a919f908be37e8b6d16d62d8c33980550ae2181449e893f131e25bc469896d0dee08bc0b645458a2e1552114cd0d00960cea06ec02f0a5d03360888035009103062c68b6280f303745b580c10452177403c814f029a06ec0dc8b6916a6175c19f80cd16c601540b588cf11aa26744858931128a18142ff85950b7615145b887fb16e61f0c41240cd8bba01e40a68b53067e053c5b48229018203745b5849b019a05ac0288a33045703fc27d84b716c903362eb88cf11aa26744858931128a17fc2ca85450ea616345b740798bba08a406080dd16d601e45b1822b01ea033c0668a3316ce2d140288b570bb222e4460899d121624ac4a285ff0b2e16e426a8b650d8213e45b6422b845201e45b184a3009e08ac5a9813b0afe2da203cc5dd0182037400f807916d204ec2418b5316ce08ac06785f3009e040c10c817303b21064207826280f3237403c4b57819a03ac1518b4489571bf42894079892a177411480c101ba2dac01e801f002e270c5b78591068a19d429d85ef0a2e157c25585930bb617645b98b670ef2033c5a9812d16a221345b684e709ea1b645b28a33013e198c03c80630926223e447801496a32bac30344ab8cea0d14255860515d71e5c49e8773931e2632255c5170bde0d1402a8843106e2dc45b987c30ee61dd425585ff127a263c469816c895717344e285bd0b722b1c5b281730b6a1fac25587430c8d237611485808bbb030406e8ae7042e015c07a85dd02662d4c115804e8ddf16045b745dd81ba0304109817f042e03fc5b58ae70bba08a43778b6911ba01542418b6709d213d45b28b6d0b7219cc2ff893d131e249425b849891bb03d407f806316c633f424d46ef8182037410b8b6b15ce1774114815316a60cfc377488f9a02223a377c5810afe2dbc5b1805502d6235448589450c0a17fc42685b916da14045b24229818203745b58021002e15c42b9856716c62dbc5b480590d0a145c252847508f205bc5738217042603d4082850709de173c2c38b670e7602c45a281251b4a08a45a682251a3e013c0ed8d0b03bb1f1c263416f8bde155c0a740c181ba2dac0f28ae7018205842b3814f16d1030606e8b6b03ca2b9c0f88ac702e607dc51980c100ae00840ee85d309d2025c2808b67020e068c5b682af168a1b040b788dd0ddb1bbc31d86ec82df05cc41d884716e62dc42fa83b7075607440ea82e3103605bc29841dd81ba2dac0f28ae703e22b1c0b981f71466030401081dd16ce13bc27a85f316da07440ea85cf029e05345b4859116a6161c39d8aeb10762dcc20b87c316b61fbc1db8b4d05860b8a575c7a510be1d545b9458796da2d943528b7083bb03745b581e515ce07c4563817303ee28cc06084c903ba161c28584d30df9161e060850709a623745b988870f4a161c5b485430eaa05345a948dd901e075440841dd81ba2dac0fb8a3303ba141c2c68b6d109a2dba0eec4c901ba2dac0fb8a3303ca2b9c060805703e22b1c5b1850b057a041c0ee814f0c2b120c5b441dd8b9e05cc0e885311a2216ac3f787d916e103760ee8b6901ba13cc282861481bb237451981ed158e078457381730bd207745b4801f002e2bac04f80e51a1a033c06685430276074c5b38b4516a6120c20d8b6316e6140c36380dc95d713dc27286158c2a2d8a0eec57d0bc6237400b89c502c234340a78ae7035607840ee8a33158e17242b084f30a0a13fc5b38b6309a6125c40884810c6618d437348dd95d623746868b5116d2178c54b8b510afa2da25a8caeb11ba343429f861695d72bac5b485050c2e15ac5b14aeb802e27142f1857d0a2e155c2aa8d0d09e6141427f850916ce2d8c26984970aea19ac2408b6f0c6a1da46de4ac98a4a155a46eca33003e005c306861711ba2d9c0568ae7040a2b1c04d807d16ca13dc5b1856b16d2053c54bc5170aad237630b861b0c2628cc00f8017138a13c427284eb16da2d9404f8b6300fa125c56384810caa1a945b888db8fe63692419c38b078920b62b88a948e972db437a880c8d770c440dc461589062d9a21cc3b7158d10d649c891486731c543be429f865e2eea0d7c1c9039a2dcc20b841d1022134c1318b67096213820b7c1af024e05ba0d7c249049a1edc3c5829f067210e43878a97035e05ba19cc24904820bbc1848b50853f092411c830f066a2d5a0d7c03b006a00b40918b6f15920f143e9861482df092412687b70f162a5c19c8111048205bc5ab830f035e0c2421c8b6f053e2b240f781b904262eec28b857d0bc6155214fc3b71b4a2e5c0fa884914820af45c841af952e04a45a882ef058610e46d28b5f16de078c1d58aeb172e105c4198b9882df092412687b70f162a5c19c811104720cd40b7812916a20bbc21c8da516de078c0fa8aeb1482106c15e8b99107a2e420b7c29f04920904184843916de0d0c35d8ac903de06e421a8aeb120e24240b7899d1286237446d81af0b26062235dc3b71b4a2e5c0f1883315d6106c5cc4339849208e419c831116ad185632781ef0e5a25e44b2891308e601f40828a408b43380465940f181e2328218cccb7063232a21e1ccb9196218546504315995a0c5465441db99520f0c65240a7905a076c3a580a71bf9119e2338de2878f1aec05385a085c732b465282e3195103be6538cb901de))) (q (q (ReplayFast.packedGroup 6 0x8d41ddcae703ca2a5211ac0530dfa006c288805d0dda0abc5b288870d0a22145b58b6716e617840628107046a250c4cf83bb03aa16ac2ea873b098e34421ddc05316ce178420988010f822d6a11ac4a70b72250449485fd094a12e200dc05316ce2dcc2f0801b0c36182c11a84f70a0614145b2858716da28cc05284a710e61af41548b6f0dda19c437b896b133a24ac4cd84d5015a2b9c0b981d5083232b440142358036207c5b9805316ce2d8c11a86bd11ba2db211acb6300361844305861b103e014c4e286fd0dda06bc30384970a2e15542ab866b1b7a1a3c34685b51992046402989c509fe130c23f8a3301ca0324686806d01ad006e11a8b6d0a06006c2be8606814b28cc0528b64803708d45b6850316c613f44678b63092e181c2f189c50776195439d84810b86145c3a08017003615842aa855710661dc41028154877727143eb8b710b8e15843f585af077508d65b9805316ce1bcc35e882f106a2dc45b785c7046a13dc30385850c0a1cea303c053117108d65b9882f16e220d45b7873b00a61bcc5b38b730d7a06bc4178b710b8e20d45b782350b1e18163da866b1b7a164e3e287ea846b014c4e2858b1172145c29c8cc8835f18cc31a8dbc81831b8c36f864680a703040298b6d035e08d45b5861709ca13cc2f2857d0b16161c5198b69152a2dbc03c81ed03c220d45638ae716e605cc3e1859308362d4c09d8605082e056c3a38b5b02360b0c5a646058182014c5b681af046a2dac2c58b6f106a2dcc2798a330c2e2a540f08ae70bca07b4563817309ca161c3e185930f161d2c40d45939042075422242358182014c5b6884d16de211c5b885cd0e7620ec5b987c30fd506be0d78b6f0b2608d45b54593835e2dbc0608053138a13942f284eb0b8615842c38b630776145c5b4856b15290296563807d0143028400c80a487771cec29c8cc90ca61c943f587f3069e1f1c6d283ba835f164c54a40eb8b3e131a060c05316da2a540608b6f0b26207c5b588870be218145b18055035e13a42548a3303ee03aa0d7ca9501822dbc2c9881f0c0a164428b8b6300a6221c2f887f716d62d9428a85b90c0e07940f88ae7158e031c0b981d503a206ba303c055103e2dac1a28b6d0ce22d44151893d131e234c2af81628c0b2a540608b6f0b26207c5b5805316da138c277849b16ca28cc15481f700a20a8c49f896f117e1b422c9c5730aea2dac2758b628183014c060823516d613944398586846b2a5402989c50bf215c42b38b630b2a2da427785870bd6145c2e68a330e76155429c81f70eca1db423c82170432191c0b984af0f8a16d2060c235018115be4c788d2846b207c5b58a9500a62db402a823509d212a451981f7042e17cc075c0eb0547181c2c9860481d70aa4339893f12de22fc4b680eb09c21bda11acb6d0ce61e943d6870b103e2dac3c489c316ca161c2dc87d310be2dcc2ed85fd127a263c492849908d2199439689731326251c34c863080a713244e184f509ce13b42788a3316ca2d8c5b5856f00a61bf443388710d162dcc5b886ab152a07dc2b882170f5a1e9438586610ffe18c40dc8949132a150c48d8ca880a715bc2738b6509e22dac2dc84f5146613b45b18053054620b411a85f116d628cc54a81f7042e2bac5a98caf0ed22da42eb8793196717fc658c8d512162512657c829102a105c20e8ca78f960992575c41b10521daa3c9c13b067e05aa11ac4ed16c613c45b5856f105a0a8c27a8a3309ce2dcc3fe8a9503ee085c0dc858116d204ec5a9841904690a8e2788b6b09da2d8c27384f50dba1b64416823594662d945b58b73168a176c15185b916c6014c46085ff0f2624f411a898f11a605b454a48c183ee2a523c9c5b900a617fc49e893f131e25bc49288bf09321b4625b80ec8adf13c45b58b6f0ade230437e456f89da2d8c5b784f116d615bc36885908e9b2bac2fe46d196de1e4c3a685eb0a76132433186d119511d362788b6b09da2d8c2b784f50a9e329c3c5874d195b1d445a946d18cc61e4c27886f30992246448e8993130a25444b08ca50fee1b24368868904fe099c03a84e1199932965b78b6b0de62dcc41b88830d16192c3e986b099431c2c3458d6c8f2713b45b18b6f0cea13c45b5856f09ce2d942dc84f50de6132465085eb194a1a2c3c9874d0ea22d4c65385170abd1d36330868b0a7613c42738b6509ea1bcc26489c316e61b24430896116e22614355891d129618c43a68b53194e32a60218492994f2dac5198151152a07dc10b47938a76153c3c980430cc62634249898f123a24f44c285fd12c2176c3644ca58a7620dc4218b7316e21f0c40a854f0086198c249891d130a258434586c8994313c45b584ed16c62dbc2b785908187030c05f802a90672dc44198ac696bf00dc0244b57802e007c04d49318222055a419c8331699237643d88cf96de15d454a48c1906e1b645b946ef804a055a30ac93912b102a65b38a9509fe165430a84ff0a022db407a8b6716d62a542ca857109a602a442686ee91732d8c30a8b668bbb1bcc37e868b0d6625442cbc993128e198c318459596c62dac25a8079138a13ec51981f7043205fc0c9847502460484017802b08da018467d422f8daa191a115c55b0aae200c2f781ad15cd02a65b585d9152a08bc24d822b16d61764302893f12de22fc54a822f0936) (ReplayFast.packedGroup 6 0x842705c98513061d62704c30b02b525fe4c9897e9c0f0dc4700c3730e9537f613c809a91f7264c47d4deb8ff21b226f4c7cd104d379621d84249bc7009406a4dd99976221a6eaccbb042d374e4b0894b930a252a650c111194137460ba817c9b9732ec44148a3932a228a20fc41f0dca108a6e4c64d08d52da66da8da516d1371e0ec811f02f60baa6b6c17b03a9350e0dc8bba9a371c5c66d4cfb850e177a65cc0350f3132de0d380b4867b08fc1288334866f0cdc11d833c996314d42da4caf86aa1e4a656c18d033e16d2652c1d502ad32860dc815696e70bb43994b6f8526350a5b5c0351b6a34445b4cd6702512d9e14982648e9714ac3a5436b86d61c7c1754b658d0a0d2c3dd4b6384fe01a41334b5b86ba09925a9c11b02b52d460888128969b09dc04f4ac784da378413c496d8e2a1fdc3fe896c952b264c4ae49c588aa0e7a4e1c27904cd14a6294851f0b69267e13c826893371c543cd880d0ef91d063a08128931f19544c6c6910c8d25de38a879b10121df24b6c79b0ef9244601a89108a3314643be496b8e1a086c1778d1a92af06ac07280b8928f00d423f493b850e1ba2495c29101a9083e21d8da5041d24a634886e8924b08e4124833292270bbc46049119b6a35ba46ec17f1b99236e032809e91a7369409448cf806e35ba460c64b0e1a086c1ab87dd111a0b5245fc44f077522e63e58820912f0d2c39248679a223732419cd93032606f4108482f8fae379a416c03519e5200e25a8dcc8f3304446b745df80d2099c13985de8f270a4c69e474d831a067c3a5c5210b691cde4c2891108d51c9e1ae82e88daf07240af46d1913202d2355c985122105e62f980cb02f20752351c43d06b6108a33ac719033a3562339c30505fa1c92303cd110139181600a8de51219180e01a8d6e8bbf09dc12a45dd82f60dd22ddc2930dd116de31b8d588b2b333401545878e2a1e6c3c1455d912e00522a2c18f025113f64b28912895b066405044999a2211fe034809c8873049c015423582f616d2118c5cd0a7108be4ce899a82d71e94406878082d332ec21340e98a7e010c24640e78d0a1c92052c11102b501e6054801b138a2a5407485ed00f202942a7857d0b022dac5b7884d10861e2c5b68b710e861cdc3e188150dae08ba052cb630a2e006c2f68575014901e60748517003617b454a857f00f22dac2b980a596de15543b4407981d215fc0738517003617b454a80790152014c5b389c50ac213dc28185050b0e28cc05287c3040a2b9c0888123031602b401580710b6903a654a80a900362da430380e90ace15b45b58b6f0bce170c2b084f70a0614142c380a50f861cec3f78da481d32a54303849500a62d9c5b485df015216342c4859516de2dac5b2884d068a16e45b68507146607dc02885ff196205aa073c0a90036170c2e785cd16d62dc4419884316de1da43da87408153006c054882b10be2dac5b780e70ae62a52073c01b01522184415805301d2142c42f8b6f152a0d145b6867101ce24f44c7898d0f2e24fc4b7896d11a601e43e1857f16d21d4c2a18b53022205a40ab82310bea106c41386f681d3006c054885f16de2a541a2886116da19c4073893d131e26343cb88d31056165424a80550b2217b428b855f02d1039e54a807900a62d9c00d80a910562dac2ec87c3138a0a8c2fe81e503e216dc2dc8ae7158e2d940b985f502461484090802b095a16d2054ca9501d2207c5b5805316ce17645b885bb0bfa24fc4b788bf127a263c4c689250152222437e8b6f13860d1407384950cea01543cc879709321c2c32584d30bba12d425b87230a19039e5b5805316ce2d8c2ca849b0a0e2d9425b84d3146607dc02880e681d302a45b78a950aea15cc5b18b6b09ee140c2c340a98036219c4348587046a006c4338587096a21a45b587890fee014c5b384950a260384241848516d217b43b485450f5a1c2c54a80a90eae07c44c38ac712ca025c4538088803703a45b1805316ce121427e847f00362dac0748b63152a15c40298b6716e617844e1858116de221c4418675068a1bf43e986c30aba3294325895112ae264c4b2894711ea3284318874d0e4e16f45a683990871157600d8b6b01d22d8c54a85710a6113f6074860688ff2dcc00d8b6b106e2dbc0748b63152a15c42c043bb9b4a0862119c5a70ab908ae4c989470c6103a60298b6716e608ac35e8b6d08fe006c5b584f916ca16e42838a330bc22a540fb8603042e24fc4b788bf07761ffc27e8b6f0ae60d1424d874d096e134c11980e889fb21c45b88a33152a07dc6bc879a88ff014c5b38b7304561af45b685071466006c5b587fd1182085c1ddc4d3037908ae00d8b6b16e608ac41d8831106e2db45b88b6f09f2141c51980a51182175446d873a8457125400d822b046b165454a422b80361bf444287d300a61bb413f88870f122db424a8b6b16ca1444070823501fe03d403180410d4612dc24d822b077606940598a951162159c4c2891d12ee1cec248847b8c521cb21ddc01b042508ae02986fd0036144411a80ff16ca2dac5b38b730bc216e430184b7093624ec4ce899b01ea017437682af110e1a1444281af04022a5403c856716d2145c23d873b024204941158da5169a08940aa82ef03b508d600d8b6b08fe2b1c11a8173077511fe00d8b6b03e22a5211ac01b16d6)) (q (ReplayFast.packedGroup 6 0x334e2618cd29aeb19946ba4d8d8a823632664c461199139b6736888899b309bc66c40a78bea029a6a4c7dd1a911876386861c922b198448a4e4f84de393a55bc665156d31ae0338c6a9c57042c715482f8c9620ba4b6c7ff12d90b8e08d82e29a6b00dc69a4d8990123622051c02f01452bae2fa8aea82570d1c0954ddb8fee376a539c84f14e5352e1408d4a85b3086c16c42d384360b4a16bc21b05ad0b5610d82d485b7086c16d4e679a9a39e21b4c6911ccd047e08f836891db118447649778cd625da467c461119d328e0388ca28903118424044b388c612ca73dc923119a051a73cc66b064a399273bc355072139d617482e706aa0c2c1f74e718f9a2092674c28f050e0952644c05902ad00a6014853694d319ac4c649cf84f2373248cc6f310fd00a66f58041028a132424a8029139e19ac404879b12ee14ec2468919132623bc48684eb0c9a338c67484e309de13b443f88870fa61f942158e4f00d232bc04e817f0729273e0148deb0082051426484950cca123c48c8993121a14c427184ef09da136c26b864d1aea338c034864d0a7a149c23585551c621a7434c87e11911247e3368254805337ac0a2891f0e2a19ac4e7853109d6138c27784db09ae39c434284a500b60c140148d111b4a12dc2fd80e514d100a609485350e7e00a4089868d0c8d39c60a284d709b613bc271891f139e19343358715092a0c1429385351ce200bc6ff853b0efa1b7c37287bf1afe16d4739c07304d539c66888035013a009409449cf8fb614c4276824f1c5a051448f866b0e2a273c3488e67085e115c39d873f1cdf27844c649cf8fb614c427684eb049e38b40a2891f0cd61c543488e6706ae10bc22b85351cda1d0c3f8898d0f8e273a736cc371862213461d4e6b885e0fba734c5b500ce38c2733c66b103616ea732c81b0efd39762f585f10ef9247e6f58041028a132424a86650e1e123c48c891f1326259448689870a6214f43c7875d061e39746718e63852633da72ec495099237ac0208665091e24644c981451cb9398634287bc9cbf1fdc41e8a749cbb12544868ce300d223bc3ed84e309de00d4727809d02fe064c2198395195f0d5c6574e5b81ca020a72cc7db0d71263e230898e9caf00940aa4e558f8e1fc2729c5d10fe12d7e2308b5e9ca31fec3ac4e4d836e24c270dcd0d0646386a6f5c145088934763488d1c9b3306dc06a48a792ca229a68ec11704d5345e34881171385336e336822c929334340e4829b01a924760d68d16922b1a2c37a8dea828b125448a8ce70d16252438b891f12ca232448e898512c222c402084c919b6347419581450a7e14c268ec7170082198c298853d1a3a051638b81451b3204520a2c71719b60c2c0a281ad0229390e0d381409c53046c0ed895c9293252429b4d77901a38a24a4c91509c613bc24a8ce71232264c4868ce30a621934674847f1aee1c5448e898511fe254427684eb0326344472789491bc2393472185eb09c2118c257879900b238742524e4d8c7e19a472687989c87266c4b6828106ae33124a4c53f19ce246c4ca89490d16198c10d8631123e259446489191326254447780411c9e37843cd80691c85393e1368069013d393602c84a49c87042c01a809f013a09b40bf81931a22069c6f08147061a0b1c166880d1c860e5a708c6f50d9135de29b8495122a339c48d89951292198c7084ab78e1e150c1888760922b138c48a495d85ce0bac1768355072d245629b868b156e125427784dd09b2245426c84dd09da13ac55b8e4d0f36257443f88050e2e36d417d85270a6a35dc2da4e4d92ba14c426484950cc614f424589191326243429b84950c9a338c277806519d202740cf818d0e2e36d417d82e909b2137429383730b69392e68685949c930c2c17682e69c8f046c0aa4e459a1a056a721c7d310fd3906000848e904f209c2084e3f86e638f6349826a9ba7374c3184e3982fe027244ec89d0029254e4ca89529bbb2d4c2474d7786e20ba25a9c03d00860cac5a94369864a0da41754d0192c2252e4a5863091cb3404472495d956e136426e84ef09c6125429b868b12ba24563e987e10fca185403285271c6118563268ce3096e09bc48a86150d6d257655b84950992198c29884e309de13b426e84d90d1614dc3268d750f3613ac43f87f7100a149c29a85b500da38c4671802f121a37fc6f989930a7e00f44ae81c31c061b4a6bac53d1bba35d42454ab78a6213b427784e309d6198c34586f5156d31ae0c8809c97132e24635807f14f531c66388a8500fe2e4a55bc4c9092a14dc127864d1aee38e43ed8607005e12dc6fc8c6b0ace2ada303c065006a181a6bbc7d31c76019401a88db013a35dc1dc4e3b8c9a338c25b89150c2a1aba6bbc03511b635dc1bb85fb086630b271ccc71192612dc2fd8e37806a35da71ac1b708ba0722719c1c302a9093e1278251094938c601a8e2f995a0272716c24b049a1292715c21b06ae0c341694e29865e1e02713cd0d038604640ab4e258992388e3fc868b0c9a1bd46ee8dd39ba61b22710cc951936210c64e4e1f952a254270ec67f0cd2191a70dc1c902a9386613c835d04d219041744e1786ba342a70ac3671a15347668e8e1382360c8c1b382ea9c231a2c3268ddc91db19544764e0f86ce098a5f3c78d0a820bc43dd8ab9167604cc5f34e0d8326) (q (ReplayFast.packedGroup 6 0x36d46c5875d0fee376c18586f105ce0bac2098be69d3316ac2d785569c930a1c1334ab988c200d46da8065105a011455c8d4d0e46130c04f809d0902143c15b81250ca619646ee4ab99b6a2d7c297853f08c20194416804b008a14dc01a878d0e46130c04f8e37013a12042878161024a149431b82b705ce156c6aa834b15713816385875d1c921cba6eec31905cd260e37986ea8f0f1c341778caf05b1039e073802f0052193c24a84c913063a6470284711bfe1e1c486853b0cc635cc6ee4e99930636d40738029092a132425b8ce3121a1aac6b989551d323aa4020848f1d4e19941378d4d1d57359c3934ea98992125401480e713063a642224ea7891e123432e866519c214ec6a687d7129d3a66671890d1ae6193c331848f001a2d4c385874c9d0710bc49c4deb80c603946f54cb780c6039465b4b538086153c5a94e2984ce09b4043498381ce00bc014864f092a132410d870d1c5213bc27184ed09d6381423889170d5613f4455895512f212dc4c18e97088a136c0208df30c4e1a441b48e8304da331c74c8ea581ca07540d58a1e9d3336946bc8d3319e93a0e03186b7010e1f5c07288be9c53039c0148495099238a474c866b1d06010425b8ce3121a1aac6b988ad12aa123c31384ef09da13ac26d84d70d223a8c74f827f0dd21efc40487d719c209b4663874a9d471f7430a4ea18cd609546748331009a08b274fc063016e02f407281a51b4a084274cc0e7005e00a432784950992199474180411be53a2e38682ef1d153a4e13682668e9b338c34584351125146e48d890b08e11266085831105ad05166d988ef071d039e3a684e309de093c0148495099200d40a28e93088a010428d80e7123623c424c8e91806a1f747278e909d27051401a874d09c613bc01484950992198c74f8e990002123c48d88f11d423a4c24c4ea1806a019446d8607013a09b43ee8e8c9d3f00a4327849509921c2c702800713053a76020853f1bdf05846f740e79a9a19ac22280410052125426480e909be0cac29d80e68f0f35343358445008200a4127864f092a13246ff84710a7614fc486832b1ae6039e3c3878301ce202228dcdb50c9e1994385853d0f1a123c48d8d05121e261c3988d1305da0c2c094851b0b9e14e274cc1450052193c24a84c91bfe37cc29d8b52828b00a432784950992086c38689831d32051474dccaf1d2e354468a4e99892a00a4327847109fa25e40a28e978e1a3672747c72d0fa6221271cc53f0cca0c44689494f90121e943be474d929e38e46a68db516d61d34195854f014a0b9c02c8d0d009a0bc4749866b1ab21e0c37286df0d0a177a3a6ce3916d6253c01a8e8f1d2613bc27184a30942136c26b874d013a007c01389108e9b00d4034809f04ee09cc3a683191d2b0dcc6924e9380521f7401a849519ce13bc271891b1c9e23c4748c47f1d1b36d46a6817f1d1a064a747c0431c722dac6da894f1a9a00d401484950992019427784e3088a027404f8e370cc605fc136848f123623c43ee8e8d92ba24e421683249d171f643974e8789ae39a271cce39028b344413c81449c73132424a80290c9e086c3868e8300823a2401a894f05de1f746578e390a9e13bc27184db09ae393c743817f0e9a0e5c74088f30f1222dc3974e878a9e00d404e80671d0d38e626484950052193c10d870d00823a2465787dd05de042c16c84ef09c636cc72788ef072e01a471c4e898cc61a2c7424e878b1a3a043a54e859136123a741ce2908893a0633587190f7e1df2714c0290e1a086c32784950992260e331868b1305264e1ae826a929f253c0148665092a132401a8b6b0fba13bc27184a30942393c7408041091e246c4788e8309b6135c5b78069013a027c0bf827304ee3a144c98e289d0b1994020848f12462334327891d000a37ca741c4c9092a1994014864f129e3a04020848f12361c2c3458891000e37ca740c4a10946138c27780351b6a00a438584c900ca137426c844511b63a04024864508ca09cc13b8e3103b60dcc1754e818cca150c6548d05130e09cc13b8e7d1cff1ffc4c24e7d99f20d9c18a8e798c820baa6f5c1ab016924760208543123926764908958933336d41b5874a932b12d423549938e421c7c656498586261d824a7c035129e344413c806909c637324c1c8911126246c21a848f12eb0004238494f806a1994014864f092a132417787dd129e1a2c657806909de1114271809d1c9e01040bf848f072e23e4491494f84361c2c3328891045618c448d897311d2123c245872f00161d4c16b4905861e25aa0a2c4ef09c60282014c029028a1c5c4a7866b120a263a4b7c26f19f924162648029120a253c29884951a360cac07489659236242c6714963921a338a4a7c537099212546f580410cca123c48d890b19c624124a6cce3093524e61ca839906aa0bb417449058052051427784db09ae138c17d87171b6a0ba4293853506e639a2481c905120523e648288f891c324e4470492192722482318c9650c6115764b2855c928725944b14015930a00524a0c9851305243e4ca89749217265448748f1932a23c2445c9931115235648588d4925f250c497493792862502496c96f1259249e4cc892691b3266446c4631929a18c2449c94f0c61005644980149117222c00a459b933a24dc2cd408d850202321e1c6f50785) (ReplayFast.packedGroup 6 0x24462698be70a4214ac4cf810113ee0a040d5842d08aa275c5cf8b1512220a740e7804c93ef1e946a68325140a203425e806b0efe18ec259499f903e1a2c26986630a4214ac2868513096a12f437986af140a25441408a950d990c866b383209293250c4d341d78a9e35da075c08f17ce399c075819316d603fc76940eb811e399c5f381bf01d6073c5b581ab03ae1e9440486fd166a207c443810108a9075e3ee842d0fe6116458f41cf83ae16b40e740f180d612ca075c66b1a9a0cac2a78d251ab22eec0bd881903a9023e11a864f0e16023c33080eb01fe185c6bc868b01e103ae0758b6a906712d4239432180d23862075cdb5046a193c29581bf01d6023a0dac2f105f20952078c5130a1a1bcc25a86af12a2255411586ab000e11ca075c7dd0d161984385804109a603ac0da87ff01e20a04369832112c2162c40f894b0f1627da0dac7dd0e160c8c1b584c7157227e45f1897911221cb448d87530925023e290852b006a36d4047819301fe185c2558b6b0252144c70682190a1a0bc43808457097a070420181b506d616d2047c08f16d50c56348809980d2267a047c6650e1608d432787dd062a0404047878b0fe610cc396897312fe2dbc22d87fb1846305c2418756811f03ec3ee870b037e08d432780351b6a1bf404b881f0a1604a4047809905da0bc417c87330d222dbc133826912e610b40d58b6319d20d5447d83f30cce1ec46ed8686862b1f7438581bf046a193c01a8db5166a1e2c219872d12e625f447d88f9062a20cc178831702520b9c685817f0c820d541ca826d16de06ac3fd8b6307e520ce59a87f30f161f747578c8d0b16144a18ac97f0cca150c3ab87fb16dd06fe290852b006a019418a8d4d17ce25246c98e3703262dac04d8617097a20cc10c85131c1a0acc0df81b308ae16d443b886d0d260dcc3e8494996d608d43278949062a39143918be700ca1f743458b5308661fcc6d781a90ffa116458f8c3f0bea074c2d988209b5f0c941b38d2496a72d4c290852b046a00d43d2881f0a26143437984b5097a1abc4a8895512b6365435588f91b5e001450281a9085a164429d81470616370469282ed024a3b0a502c32502d6152c6cd431580ca28146618db5006a28140c9812905e2364c032809b16d61c2c4a48663046a193c2a18617106608643ee83151d5b0acc22b4a059292019411a864f006a36d475680491a1a2dac39180d901ae09fc0e487dd0642162c40f878b0fe62812190c68b0a26143437984b50d5e387c1904ead9d5a2daa76ac9550d653ab611a864f12921c8c03289a4929325245f38e671d5a364c0c98b6b1da72cd430b82190a260aec22b4ed188ae305a767c4fd12f21aac4aa87dd19be1cca722cdb50656153c7224ead96d625247338723166a10c45f387d91bda11643f98a631846120c5568c2903ee15f46184e678cd63534192881b1cce16046ac4ded8fb21fcc7564be79a9a36d41788ded05cd252603289491b262f9c68681b701ad3b362358ecb9be212424a4c065006a36d45f380491a1a2dac2318723166a252406c80d70fb210cc3fd82890396070c22d874b13c21f0c4f14be78cca1c2c11a864f0a861c8c59a878b17ce25cc764c7d70e592f9e4bf8be69d8f0c4c0d481468957186c2554ec5896a363a75dc7c70b8e1fba62bc433182e3aec62b4ec386aa026c13683909d8335946734ead88663ab460b4ebf88aa2c4275ec7ef163d3aee15d845e9d7309b425a86b69d6f25cc48788ad134602cc42c827f0fee1bc275ac06501ad3ace13f81a501b52cfe6f389f5896a393a4dfcd070921157e4bd849281d71f7438586650a86069c249891b112227e44fa89bf167e17bc075855e934b1f7438586650a860c543c586f50ff210cc3ab88571282269218ac68b1b6a207c2868513096a1bcc38187050d5e25444bf8e7f19f20d9c148864105d20bac06c82f9008a0c52758c29b01b53abe2198c3b1d5b11645b74c8d88661e2c38086fb08be1edc61d4b3f8b5616bc2af497b924225ea04bc6fd103e2cd404b850a8fe71fcc2d187ec966f10cc5cb837718752cd637e881f0a2508d62308235007a20b40208064957327e431844bf8f1a1984702423596d614dc59f8ab909a614bc01a84c3090218dc6468635097e18cc2928533166e2cd41958d251ab205643e6823517752cd63ee853f18fa131c2d585b31b3607640d68b34966f14dc59f8ab909a614bc01a84c3090218dc6468635097e149429986631b6a14ec249892311662cdc195855305ce366c092806919a52cde3ee8e990aae131c2f185ef0a1a2cdc0d380fe991b198c325870b0a7a1e34249891b1a0a243c4c3872d1b161f743ff886297cf1d741898b6e967f14bc55c8537006a36d459f84c3090214cc29286330c6a18dc32984bf17ce3a9c19587910fae3aa417a82e71cce1e0c3bf87f305e210bc2a987bf187639a422c80fe97cf00d426184810a6e14f43328b6b0f1a1c2c32587dd0e5a25cc4bf8d8b1bb62dba59fc537006a14fc26184810a66149431986350c6e194c5f38b3f1d4e1e443eb8ea9191a3a043f54ea99b6a1c941a582f105cd3a9e40486e6967f3a642ab88190bc617bc373850d0fae1fac07f81a70bf62cfa5f3c6370a7e192c6da870b0f1a19942ad8be71302243c398872d05da1f743934be78f1a1c2c31b86350c66))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c3328db50086150c4c180630c2e39e40bf87dd04de12dc1c68019133a3b6c18983870de61bf435c878b12a225fc3ae4edb86ce3b624cec4d30d16124c4ce86b69db31a44149826a871b04a41768db6870f193c017850b0a2612d407089a50e160e1c1c68db69daf243c4c04db78c9e11cc6db87329cf315ec04789830c2e018c327802f0fba09bc25b808b1152256435c86f3005e142c28984b501c239166c380849c331fe43ab4d4181c226966c380869307185c07a850d096a144c379864f005e1f7413786b9126b335c4aa457b8e1619940478db5030626944c1853d0f1a15ec230803b1c96039449a842d0fba09bc3258d41096a022445088a712fe23d46898d8b07be0e526a0c4810c6e1cb449c8b3791f225f249ac03b011e384c31b8481096a1f74137864b0e5a0224455897c8af7060c017864f092e15ec07587310e5a11c41c4890d122e242c6b988ab126a12442bb800903ee020a4c1c9a5011e14bc4c1853b166e3504072804100c600bc0c1826f19fa020c24188a1115a37aa6a0c0e50082018c0178183064602945dd801f034a350426980b51c260d9c457864104d2228c1368082966f023c332870b134a14bc327802f030636d470d842d1c322cda6c3c8a519af1aac2394b379a1a023c03787dd096e3334348811701b209ac070835501120e5445488f69307023c59b80e50082018c0c186651b6a00bc3278cd7085a06ac6b284d30d221f7413784b70106228445388a9115a23d44ac80b312721ae413f863d1305335e047802f166e03940208063134a060c3328db50646361c26984931aca246c0d288a302aa020c7098367003e09b466b4d87934a0c8c6c38b37934a023c0c1870b0cca36d470d842d0a5e00bc3278b371c331f7413784b70d161adc4a88959045622a4008808a9afb3344134835507dd2cde6da8d0d0a5e386c0478b37014a15343488ccd022e09ac06c837301e603dc75786f10dd6209437e4b379a1a0c2c03784b70d22333408b826b01b20d5407080890e162284453897f11ea1d741ca872b071d269604781830cca36d40218543134a1e340b088cb0fba09bc6be806301ca069c7228d650616134c14983671222342c3da87f305e22cda6bec64b04de19942a188cb02c2060c6da8d7d1c320c2c67c83671cf138662a180430e1619946898987052218c40088e189197058418981a91a26232c0a04e678fee1bcc3764e199a26261c4c488a71a5205040a181a5000a036c07080828af700bc327849708e2355c2bd49a58a86010c332808f1c32269403180e5034e35942698d870626399a6c3c08f0a5e350607280630e1636d4017864f052624443c587d904de12dc0438367114a342c45b82ed0e5d269670c85430e1619946da89a5062610b40d48d871cfe1ffc4c5890307ea0fc4666827f06aa35041754d878a5e26941898e190a8619946c386fd166a03cc07b8eaf1da71a44761c1170dd53abe6da863d0cce19b40da82e6934b14bc327808f134a3aa63488cf89c33023c1858e191ccf14bc33280430a86018c07281a71aca134c0c1870b005e361c37e881f0a1612d404288a112fe22b43b080b30fee09fc3764d658926359405a4e45834e010c0a088c91b2a341444c88df092602cc0fd84d304fe10cc4884e198616150c021870b0cca023c70c842d035214bc3278e451cfe1ffc4c3898913163414694890309263b1c1fa80130d8a18c2722c30b035210b42a181830cca361c37e8b35103e32fc070806f01121a44666811704d62284376835511f61fdc1f84d878c9e1c2c6c34e19811e14bc32789a50c9e150c3858665053624446c3c78b0fb235ac3ae49a5999a26946be84b701c2361a488c8111bd9023e0478b6a846b195c3288ce8811f023c17d80351b6a390c70c8663011e14c411a84971a360c2c488832b064a14fc0218161035212446b88140922338640478531046a125c2938d1b1b6a14f448884d313ce311c2ad81530c0538660478db505f600d470c8e43832604a270cc08f0a6208d424b8db50e2e0bec17483551a360c2c70c832b064a14fc0b0842d035205046ca88c7126623fc2bd857907e220dc5a94e19811e14c411a84971b6a1c5c17d82e906aa346c185853d0cca24440208491124623344818a05064610b40d583ed07e209fc3fb87fb1bdb1bf43764a0582c2390a488c08f0a6214f411a84970a4e346c01a8db500ca24440248d0d06460c5c4f4842d02a2275406f82ad08a924460b0855b1561023e5b58911011e08d432784970cc628143ee82311bda125c01a8db51c6e012425a853f00863b32502c08f046a125c48887dd140a37b62698c4b0b9a14e42d784c6991b1c8c04e491196d63234488866b1a9a023c11a84970fba08c407f84ab0f221fcc62d8ea90cfa26326edc43512b132365b5891117ce023c11a84971bda2d4a5f1c32b1ab12d4e3358ab98d223a9a502c497046200d46da804902c214fc55a8ab10b9a145c29c423188ca08c44f749f98c3612d428649f78e62267e176812892eb125c238491196d61c2c047878d046a193c24b8665064314f407581bf8fba1cb2075c97312f235cc27e89750921023e11a864f037e023c5f380eb0642064c5b587dd01fe185c10c8513133e0aec22b8dae864336d419081bf01d6023c2698be7046a193c3ee89110fe610cc61184591b5d) (ReplayFast.packedGroup 6 0x1bac3b0827f022e261c03181ad113202ca5bcc70b16eb1e2c3ae8abb930e13f42394a9984fe09aa4a7c1c10f73359c6da8d4d0e4d171601980f30a1f011402f43f79b7a1bac3fb827f07ed0f463328d2b00862fb20fec3230f7107ee0d4843107e1070604781c103f6346c29b832b008609bc25b85310a7e125c671890d0d5635cc4aa84910cba198c67086910fb63a9a0fdc1c11a9a023c6da81fb06563494173835505da07f43ee826f0c96384c1e88791085e0e4447988b70e690f460fe87dd1b6a023c0e08d4d03f60cac17382ed15aa34941b988e106e209bc17c83d10a4a2aec13e82b7056a144c28785c50c1612ec2da43d19b6a118401d8e4b065634941b88d4d1c26023c1378be70aa60f445ae861b129e2a625aec42d03aa06ac58f8d4115d90f46047826f16f20f444a7842d0c352b763c8873495ab192c137802f092e12dc767847095772de45c28483170107f60e081fb0656153c5dd8d2517ce353476587d91c260dcc21787ed03fa10e656a8c1683fb11641058ede83f707045f3808f1b5e10e429f87dd04de07f421787f303f62e147568c2883f7070421c808f008614fc30c81fd0fe636bc6da87dd03f62aec3068a96957736bc217808f04de2f9c76f894f16e10f461378b79182e0acc77241fd9b6a023c0e080431b5e10e429f87dd03f6186c0fe8add16ea0f444708aba87a3023c1378daf1a9a36d41b9880505d20be45ae83d104f92d765ae83cf170d2dd630d87dd16ea2aee642857115752dd6047826f1b5e35346da88e106e6201417482f916ea114c43b887504fa2e0c7408b7f0d7a2e1a5bac26f01522fc4615827d07c20aac5d04add83fa36d404781c1008636bc21c853f0c321f740fd861b04de3a644a788e115332e342b88a98929f023c77283d1856e0ad428941fd9b6a023c0e080431b5e10e429f86190fba07ec30d826f1a9a07f456e83d1188e313c4a78c1306f62ff41b98ee1181d253e43b887510ca3134628877d0d7a19aa1e8c1c10872023c021853f0c3209bc6da8daf0fba07ec30d81fd15ba3a6460784b509822dd4263842b06f62de44a78bff17be095c1e88bae981f186c3ee850b0a1a14cc37e80f5098e134c6254b7584de1f7460784531dca2de47708b749dcb11846a68db504fa196417c82e705d21dec6e74c0f8fba305c6078ee18982131a56ec7dd0a7e36bc6a68db512722574215894f15ba313c0cb84c706e620145fe83cf18a107f647781fd1ae612d4248850b0cc61bf2761c1170de1253e74c87790ee2220c470c5cd098d07f647788f51ae636ac670849083f709bc6a6818302c210b40d4893911de23d447b8d95114e23846c281fd0bf207ea30cc02f0c9e125c238890d1ae612443138ea2887310e429744bf8c2e144a21cc1c11a9a023c6da802f0c9e12fc0c184390c321f7413784b708e61aac767895505da1adc17386890d161dec7534439929e023c25f81830c2e05fc0e08daf17ce1f642178edf0426086408180f5087216742d5854b0fde2b566148483184510e66d7842f0fb235346da81d91b8e16cc2d2807302f60ca43f782e9009e278421c44bf929e07046d78be71a9a023c6da84bf0a76120c76186170c321f642178edf0a56308c56a87ef024a3b82761c64f0fba12dc77244bf8c9e07046d78be71a9a023c6da87dd04de12dc77286171dce1fcc21784bf1dbe2b646148c1d11ea3b8c0c581970a9601dc6d58b1f0d2a1ae46f081d91d853b9e25b802f08e6245c35588ab12aa022435b80e10d1612aa772c26f1a9a10b449c88f5114e36ac04486b70d720394344868b1d871bcc3358ec29dc706940d680f5042d3b861b982e89dbf115c15d82b90a2507ee0fd813f01c2003c28684b501153a0e0d18ac4929f07046d78be71a9a023c741853b0fba09bc751868b0cd6253c3f9842f16f23ab460b4ecb8f4a207c2c84ccf822e333a30cc7a50c321642741c043011e3a8c67186271d9539f607080b2897f1f6474141c1811e19940e08537097e14c429e849704de338c4868d73092200240208cfd0306260a73cc5cf034535061598454897f070404785370cca010c2a184bf092e15ee4b28490897f070429843879316240c1f841c18cca023c6da870b0af60e1c29e878d1a82118401d81c10fba192c725806300821cb44b9897f115a344c6c58e791dba0f9c1f487fb0166038425542518076118472541c19b6a023c2bd83870a7a35043c6870b0cca09443ee864b0a66149439689731ae625fc6548d131b160c2c18987f706d6134c1b382931db610a40398075038216d2128c08f070e36d42bd853d1a8200ec230878d0e1619942ca80450fba09bc32584bf049209441218e7d062635ac6894bed892227e66838d12897f192c3ee853d0cca03d45f6868b097e37844fc86b6897f1c2c4a8895512fe22dc73f84bf0c8233e25f6c0f50fba1e3475484ab062608a43da87f317d93506332802f0c9e125c238890d1ae625fc2488d13007a0104021830b071306dc0aa43878a5e15ec047802f0c9e0e1c4c180630fba09bc25b83890d1624d649a86b68713023c38584b704de0e24327802f0f1635042554edd83720c8c76d801f02a90e26327802f08e6245c27e88ab12f21cc439683890716022a73cc75d0eae0c2c3fb87f90ffe32ec0dc83670845260e6668cc2870f193c047802f0af6)) (q (ReplayFast.packedGroup 6 0x240c24984bb17421bf437386eb100e1cb43e9869d0d2e0b0419e869f06aa34c45ff83f6867b1a44134827519d20bf46d042c1861e1184329833d131a2f9428e82c0897735241288665011e219c76c830f1576261c4c0890f1a5a192c386821b0c62229c01d8461022200ac02380630f1a18cc3338481096a130425d852517421cb439886fd0fa61a7c1768da106aa35fc698860b010e03842894da18d2209a4135827519d23ab42248da501ca36826a4c867008614fc047870d00763c746a48eff1c122d4c6ca8d698c9635a26a4c6651a913c760858691199a045c76c826b04ce0c341aa83a3074e0b6c4758d29028e069406f802102513c6e085869104363b6470488c9118a34b416d835504d209e40318f19805e157266ac70d061a38244628d29121e26245d08ea70dce1fdc66a4d2f9c5634bc7044f1786aa0b6a76cc35b1db135a63eb8d689dff1a441498d209c13042c77f4d698f2235a2433c64b011e1c3410d868b0cc608ac448890d12e6246c70488670a5e3c4c74b8069006a198c13c8d1101362d446e682ed096a11cc39880010f12370c27f84d30b223c5629d84929e271a2c386821b0c96198c448891b0c6223a44a58961116208ac4b989510216010c71c82ef0fba38ac24c82d705b21cbc18583550f123c4c13f829109a6124c369853b0fee1e02789c0691a76098c31d864104da1dfc6f0880c9c7301a401a82791a22026c0708dc301fe134c0d380bb0172367613f8cf690cf382401a868b011e1c3410d864b0cc6224448d822b12e6243443384971d2e339c3af8cf59a22370a433ce0900d200d4345808f0e1a086c32586631122246c115897319ea094402084d319ce124c26185691d2e18744334cf5811e1c3410d868b0c96198c1158973174238e46ce8cf49c13192c345808f0e1a086c331822b121a3824788c4b71e1f00bc2394e098d16023c386821b0c96198c115897306c214bc047870d04361a2c3258663045625cc5d08e39129622c467a82510082134c0318f0f05023822787c32f101a1a8e65586a299eb1a2c047870d0436192c3318891123618c446480430a7e124c269810b19ea0d6c148880d087a10962108425061606940a34cf582160c340a381a91b4a03d467a4e398d16023c386821b0c96198c448891b0c62261c29e8e3904a20104269849291c720bc4718ba09a931e3429e864b011e1c34085803f06223bd455d82ed131226046948d2d121e051c50282db035a36941aa8d490e593c361a684569e17042c48e491185262442784c665061e36c2783c66b1a952d9e1ad8b669ddf06b47774f059a5e051a781c0e101fe069c05c4f018e46236a472cef711ca38aa77fc1ad061a051a6c0cd8107e53bf629d8eca9cd71ff47354efb9a1a33341488ef98392037a77bc0430a7e124277ac70d0a7a1e3424c83111a5a26043ae4e9f80c602dc07080e50c2e3a7a779c64f092e37ca778c64f12e936c63278497157636c4238425182220942777c1471a5e0b6a776c5cb0a713bae26184809dd312dc0178ee7913a245c239413f82c204fa772c02f00293b8639180651a1a072406b4ed7887a3b5a5b9cb7316a1370e3918dc29dbf153c0ad4ed78f4a220a756c11105fa04a2755c7230c0d39464b98e969c13255c05b8da501c233d26a0c78b1d15328629d8bba990b06ac059499f8222267a628c8e9189b341424844bf8de612fa0c7c18f034216d225fc0e101ca12fa053cca11262029405384190dd9312e3c58e50988f0c3c386878b0ff61d644c0898b1a5a240c16a83ef05da10c44694c13900e1d2a1c3c78b0ff610c41c38758981f14ec70441c18cd636f42a7811102ae02940d2830b0ed60fdc2c889010c2e22640e04bff815a021a5fec28501bd2fc66da871705f60ba41b983710a6a00ac03a85b497db36d4393c71705f61c9a4a7c78d0e160ba417582ed0616253c397493584de1f74325802f096e24d25bccdb51d55253e76b8d12919722b4450481d99ae22c22a2c1a703830394059408f838236d46b3808f0e2e1c9a047c1c11ace023c6da864b103a2de4486897316fe118401d894f0cca1c2c29e878d06ba342c174830b0c7a190431b87210e3e344c24089870a66341439687d71196392c020849309a6151437384bb101e16d2465cdb51ace0d74685830b1a26262469482e90c82232c67c8d49140a3692465c8cb16d12f7e1858d0a975f18a45d0c64b0f223b225c6c64b0fae1bd43584b7f892e338a5bcc97f06ba342c174830b1a9a199455dc53d1a2520762978db50382359c047894f0cca1c2c1ae8d0b061612dc017864b103a07f45bc87ff16fe14ec5c6881f0b221e2455d4b7f86161c2c332864b16fd2de60e0881d03fa36d46b3808f129e19941ae82e90c8218f4685830b096e00bc3258b790a762e3440f86e7166a1644070886b10be361c6d04b8d896e00bc3858b838cca192c3c587fb15772aec3ac4b799b6a342c17486410c7a0c2c047802f0e162de437387f716ff2aec3b0481d9b6a07046b3808f129e19941ae82e90c8212dc017864b0a862dfc67c881d09a632a448d890b08e520766da8d6706ba0ba438f86410c7a0a4c76d86f100e601d440e874a96ff253c2a180431b6a07046b3808f0cca1c2c1ae82e90c8218f4685830b096e00bc3258b7916fe2aec73f4b7f8dce2cd437e87f701c2) (ReplayFast.packedGroup 6 0x333408b8efb1a1a357c135835701be06dc2ee842d0f9a0e4437888ef0cd636cc482412785de192c09381c11dfe0c3446041c180860bbc3868543093234bc6d9891112e63502093c10b05de1a44325870d199a045c135835505b236cc72840a78146219c34880a70cd6049c01a806904f2344466382691b9a026c1b28501097a1d2c40c8dbc824f219c34880a70cd63a9c3eb82c1011e028c25f854f06c60444325870d00c612dc017812700320e340bf8da501ca3912093c2c1005e12dc433808f014612fc053854f06c6018c348866b1d4e1f5c0208eff02221c3428e833d071a005c0198039014a0c7c75086fb0f52352c0e085911d020d5429581270c2e1fac22e83be867b219c34880a70cd6192c16080a3011e12fc2a783631d4e1f5c01784b700c6010477f817f1b4a03940d58085114222a4456895901660cf413f83a704cd0d8e3358691199a045c686851d04ce1bac06c80a504ea1bec07982fd863e0cc412a40a78146023c43382c1097e1a44325870d0cca0d8c02082fd0a76029c01a806904f2344476c826904ce026c6e68b511d5a0c3c5b18355051e038425a82ed066a0b545dd88e9034a226427e80b3000611ca053c2fd0a76023c43380a3058212fc33283630c961c3410d8063096e00bc053830f070e2cd440f80e10b221e24239890d122e13f411588ab12f2021c34f872c870f00bc25b8b82814f00bc25b81110d223b645b38911003e006403a87d70f16029c052838d0df60c6c0d083b90f6e01dc63a42fd811e219c05182c1097e1994088869105fa00d403482791a222d447568ed90a3a09a4133809b06062d8c1aa83a507360a3c623881f0dfa03ec44487b104a90bf6047886701460b0425f866506c6010408886910e1a0e1c18784ff166a207c37e80e10a160e8c17e80750a5601da1d1c6fd00c61b9c6a587f70ec2261c44c869d016606940ca42fd90ce1474047870d0582028c25f81110cca0d8c1c3866d0cce0e8c019803904aa0bf427f8b35103e1ecc22481070b220d4c0a8819489ff0c3c3258665005e12dc3868b748747219c333866d0c7e1474047870d0582028c25f81110cca0d8c1c3830f0056011c1d18b35020e0ea66d286971d5a0c0c12a43a3805e12dc03187d70f160e343ae817f1b4a261c07288a701090e1e01784b70d223b645b38911003201d43eb878b071a06841dc807718ce160463a43638d221c3466681171df6343428e826704d60c3c06f80d904ea0e741aa836506c60ea41d183a7034a06dc0e58b51070e00cc3a584b30a0213fc37588890cda199c3d98254897f1a44325870d021612fc3358eff061a19cc0d6875f006a01a413c8d1104d2026c6e6835505b634b447e850107ed1d7e021810b0436018c77446b9861a042c10d8f1b1c1201840348f19119119ce33586910c961c34666811704ce09ac37886eb04da09e41aa88090de612dc16d87d71b5a23a225fc0430216086c2a1831109763c6c0308ee900d112ee0858691199a045c78e826b002e0d5406f82db034a3c12051c2c110ce192c04780a305de2b5474b8e9b07a325e427e8ef081470b044338691011e1c341e884bb0cd6028c27e897917423a9a051c4970c962dfc778875f08d601a425a80a28977125c325870d0cca14f43c680eb0e5a2e8425d80411d9a12dc35686a504f21bf45bb44bb8d22333408b8efb04ce3c24017827887a3125c348870d0216010c29f83d10cd63bfc1868cd5199a045c133826b0ebe0d544868db305b50b06160852e867b018c134826b04da09fc35c84bf01650b0601d88670d22023c16082ef0fba12ec12886730cd63bfc1ab8ea717ca10bc4be88f919fe0e4c136826f02fe01a419e467380821f7417786910c961c34332853d0f1a1cbc4b98d7312fe36cc2498757120a24443fb82930fe61ed437686f1179618cc05784810a022a2225dc2ef008614fc25d8eff06ae38ac6978db31abe23bc67f8b528977199477a42c1807612ec43382c10a7a19ac6a4803b0d223a9c5f287d70f2225cc48788ad1346321437586f10de61bec3fb88550ac617ec2b386970ce62aca160c03b0976219c160866b1a921a445aa801f1d4e1f5c3c88be512e6243c45689a3190a1bac37886f30e021fdc42a85fb11a6336e1988cda990b219c77f8251008209fc14782870d3a234e4698bff820636ea5f2c8670d2219ac753808f0e1a2e825aacd4904a2018c43382c11dfe19ac020811100761184348864b011e1c34015804d008e14745a987d70f221cb446980e5035617ec2188eb691a7219c335803b08c21a446d286971d5a0c0c7508d550df6263434387631b791a7603180e519091a5e08888d28a3b1a441388e48858300ec16084bb80d209e4688833d89863732160c78d0cca00ec43386910c96023c386821b05820cf41878abb130e2604318890f17421bf428e86eb051e096439686970d3e12ea28ec8670dfa01d4039803b0c96023c38686330cda120426085250e5a1a5c34f84bb04b21bb440788070b6912ee1878b5517220d2c19a433d8f1a1994348829316ce09b4488833d0c661bc43fb87571302243c5d0433d8fae192c24084b5174225cc4bc897f1b56362c73386b88583352412880630f1a199402081110076118443386910c96023c386821b1db200ac18780471576261c4c0898b1a0a229c3188d2d121e))) (q (q (ReplayFast.packedGroup 6 0x23c08680970a6e14f41d18357061e134424b80410cca124448d87119a5a242c698864d08e11ae6085803f1ddd134604783a3061e04341ab853d0e1e061401a80970a6e199426887610fee1ffc24b84bf0222166c339c6911d85166e31f804889a3025c29b808f092e0e321d1c53d011e1c3c0c28035012e14dc2cd84d10ce6044424b80410cca12446b98d051266261c348829312221e3c3ab87f70dda1bc437d863f0cda180c02385df060204a41d181928ce71344086808f030a166c657853d0e1e042c188803f05b623ac6968d29130237bc07f84ab0f1e19943ae44d18b36025c29b849709a1166e047870f012e14dc10d859b092e170602084d30c9a3a222cdc661011e1c3c0c280970a6e086c77084971dee246c32685098d162242268c10d011e061465780650cca0a6c25f8d0d1df112fe18884be830b025c0c28530899f01cc0e2836d1ba113362498d070ead132e6848492897f1c3c08580430a86314416d42fd8e1e12fa0c2c0970a6e00bc086808f0436125c0c282fd00c60104265866b1dfe1a441ab84b704de338c48689170d5635cc47d888b115623e44aa80871d4e1f6c2178ce10722123c16280ad015e0fb2265c2fd012e12ee29b8497078b0a5467342fd830a025c086808f05fa0f12224cd0d1c990f163358715199a3bfc348811704d6099c37586f1056e1efc2ee80df0046263432b827c85fb025c29b8497021a023c10d866305fa3bec1ab864d096e09bc3458ce30e9a260c48689170d56060c2168d7311f623e44aa8cfd071e1acc00482c7091e1af436083ee874f179c2b042fd8cc6025c29b8497052a3bda09fc1a5027e06f214ac91b12162dfa0c2c53d011e025c33985368303018c0c18e5a821f1e3c70c410d812e14c404b83050a6e023c3af810d006a34440878b510082125c29f81811dfe1ae47048629189a23220c0c49719ce248c4598e38821f1b5c086c0970ebe1c5429b8497060a023c25b802f16fe243448b8d7311f622ac0c0806319ce14043358eff02220214086853b021e09b413a8271010e03840728dbb0d2e005c00e815b131a0c7c224410f821e1a441828cc7052a0f141aa8365085619ac34887150a6e149c29a88a9131a1cfc3c1877d06161fdc40c83ef0b6a09fc03a8266821f19ac38a81850a6d0216031817f1b4a0394042410d812e14dc24b8b7f122e22ac35589550302023c10d8041005e018c44e810f021a24346b9849119ce1d7c5a9848d099a134425d826d1dfe140445682fd074d12ee031802f096e33f40438ce10b8203943ea859b11ae06221d3c305052a0e9c1e244498ca23a821d3c66b0d221c5418285370a4e14d422488a900ea263413386570ca209fc34e8697088e00cc67442fd8ebe025c29b8b7f121a35cc24b818119ce19ac38a81858fd222a43a1898c8303025c29b8b7f121a35cc3af8497060a023c66684bb1df634340c0853b030a1a44335811712ee099c13580d901be1bac1d3839d036e10c42848c14830b060429d808f012e14dc24b875f16fe24346b984bb1a1a3bec08886ab12aa230429b864d096e215434587150f6600cc01c818504da09c435986f51af61e6c319865105fa1e0a0c2c8fb060a0a540c283c4851b1bd43654185807200cc68681110a4e14d40ad81570616072c14686951afd060604780970a6e125c3af8b7f121a35cc25d8d0d199a1aac4aa8917115600bc25b864d03021a44335811700de036437580e10de6021c35980090c4e12420c0c08f012e14dc24b875f16fe24346b984bb0d56255425b864d04361a2c331874d0922122c4c187110e26002426584cf11a6219c1368cfd19be1acc0c081850dea166c4cb87de91a7023c04b8537092e1d7c5bf890d1ae612ec68681111183068445481230b2922a625b846300ee2792433c0970a6e193425b8b7f0d56255442a8663092e023c10d874d0ebe24346b984bb1df623ec1828295078a0c143d98039006634340888ccd0a6e149c29a84490d2a099c146830b058e05545688b4f018a01ec5284449896e01dc6bf855318810a362158ccd04ce35f4142828d0ffa35ec224865104a921563e98de70fc91ece0888537096e392c23189e50a6a01da25dcef7008614fc31486631dfe0c3425d475f812e14dc24b864d011e14f43328673006a01a413c8d111b9a12d43af80411d991d7e04780970a6e14f433986d79a2209e401a8dc28ce7199438784970c9a086c5bf874d121a1a446b98db309223bdc00580411df6333408b830f1e2e09aa280c21b021600fc44e44ff8436042c01f8ee6897f1d841c6c98713023414696838c877319ac1978e64867b0cf423543a78bf6330c00c8696874b343419786d6874717ec2bb438d85b6002c2484387803204a219ec4b51d550b0603280350286051c0b081a50252364c01080d6824f20ec35740a7901a367a051c03f021638246f7843a812f023c38688670d220b0405382ef012e19ac77f8ea7014600d4034842f06ae1f74177864b0e1a3a5c74d897d1b6e23e425a8cff072609b446e40a38fba0cf204bc0a7011e219c05181270fba0bbc325870d070e00d41c689051b6625cc3978b730f16025a1c6ccaf00d20bbc34882931222099c3c5826d1d1625f447c8391085610cc07f86171a050e1e05382c1011e0d8e3ee82ef0e1a0cf625b802f1b6d07063ee82ef0d22) (ReplayFast.packedGroup 6 0x35cc782cdf5011e12547774efb8d22099277cc31105b53bd61fa83f104fe0d5469e4eef8cca150c2484eeb86160c3417a4ebd88620b3475e4ee58436042c7724ee9855a1172743c08f09ca13cc743433989d6140c6de412f8f3e0ce200ac0b5025e0052773c36f0fa13b663198ed8812f192c04b4ed98c6a1ba20ebc7a503ad045638b81149da316240474b1191fa0fc2416c66b0dd1033e6da8065006a27544168049019e06a4588499384fe264a761c6c907ce1b3275bc30b061a0c3c686854f01493ac601a864b0d5e1acc3ee826d1a22026a733c03f1c11399634889cf86ba0262033c0670322273a72dca950d9139463328d389c9b18cc31b877c9c9336d40da82e8938709fc03486911385375633280430a860c4c4df876099e309fc37447cf8f9e33c26abc1b91ba915de2aa876c8ab70bb424c82fa846708cc2ad446d8aee355c2364e4584be00aa0dfc64b037d38f63f18e3986ca1f42715c075096527d635889f50d5d387e14986ec9c3311942ab4b5f82222d7a708c30d12d537f6332804306261244683875a9ba317543f547578e161ffc3ab4d95892e14da6a8c59d0aad323633284ca96a732345a9849a862b0d541ab83149a9317cc0ec4b53804a00dc5a9812101392d4e08887230212323424a84ef01fe14fc0b08e9d11923654682893319ce33942bc85fb16a532366a48025004200dc23084810caa04446a881211b9a02740708c8d09a606b414080b904f222c466588e71c5633ca646c025006e04846464d51806e120432a8025021200842308cf3024235426e5c445011d36b61aa80989aa31e1c4e74d499a9214dc01281091aa23b626d3c70b0fae1e2c6b582829aa33b6c3c3c64b1d2e35443c34da186221c3c3ae4d499a9214da6bec72301ad3526297868b02220094010803708c2192c6be808f19e6086c3868d489afb0094010803708c21324679821b0e1a198c29f889b1951352624a866311363bda6a0c31b0882109a68ec53d1a3934be07f82169a3b198c673848b1a2f13247704d098cca08aa681c68b0b2d337e6b1896119ab1a2c7084c858cc6339c6a786d298af134c6738d4f0d9d31466f88ce6989b1c5c7094c498c6225e2623c70d12951fa610d87e8823f353408f4c41988e066c6204c4787821744620cda700ed24261518937121130464a1855d0c561b32607c19917f701a46fe46258c4a222a00ac01511612fbe1608e1f05192f9632a88a897bb11540544bd387ea0fcc185835505d52f2e15a827c89331c3c24c4bad8a7a1d6a5c1c11b05cd2dde32584b704de3b3c2394397872e0f2c1cc4b7584de00dc39184c31c9d0a3634587fd05192d8e24b8ef696ab03cc07b81da969f150c686811b036e0e8a414c8290b56208a568c64d096e33341ae826904d609b413f8ad0967f019468b4b35834a06a468680d695bb153c7654ad18d161bd43fe86b31c3e1b2a17fc2ff0e912ae625b847295671fec3c7875a9513192c3eb8adc94a334340db899693cf046c5af49e586ba26724e8c70f061e0b6a28cc5170a3127361aa899d999a34724cbcccd022e037a46ec805101616d246bc85712a6268a469cc0f0eb1230e44e8968918309b413448a9806e3baa433c5b51afe38f2401c30b061e046c17b82e68fd31c3c11547df82fe022a3eac32f02a912ae6668ed886b30c941ac84aa8f670a4467b4083911622840414743865e153c6a14185892e0612389c54f177512ae6a682ea874714ec0ab42838f161c2c3ab41858c2e085a086c1c91775025e326852c811f025c0c287130a62023c14180ff0955023e0c28069021a1d0c21787db0746025c38982d30326023c1418caf006a03fc04e809b096a09b4139875f022204a418087471da11d7e020853f061a1ae470488c319bd0e8e1d18713021a023c0c282831b2617743af42d385a614da2eec66b022e19cc69e80db0f7e17723afc1bd1d611c4e1d182830cd62ae404b85310e2604323a1c28307463bfa389c7db08660e8c0478185050632bc04b85370bf6125c77f82cd182e2fbc3898c1488b3171c3f842d3892e14c2166c4590492116a141c097050614c2160c7db167e3782141c185006a043404b8537011e0b04088849705060d5c166828109a62eb44f38bfb00d235bc12b804d053a0abc156809b182210b40c942cd821a023c1418357012e14dc1d182c1092e04440c2803500ca34342cd8cc30e46036406b81cb059a0b4c1858049085a118c23289d113aa32b415687cd08b6367a169c42d009227544e682ad063e1152166cdc304ae27446b74283812e14dc1d182c1092e04440c28035021a023c10d832f05a601042698ce713ce2f7448d89530c9a3a240348d6f059a0b1c026804717f62f4c18383010506029c3ed8de10e86379c136819310050a0e31d86690bbe0a0c12a47438fb61bd42fd8c5718921c4e2e38e5485a70b040c28ee08583061408680970a6e023c1698357061a125c331853f00863bdc48d89231a5a233470482c085a7023c08583a3030a00d408680970a6e0b4c01f84970cc614fc673891b1246254c4668e9d0326193403480ff013a026c25a826d133a37843e9879b101a186c6e542d3811e042c0c280970a6e125c331853f00863bdc49188cd027e1c8c14880da8583042c169814305da05840c982c08747025c1d1853089a30d541488d3a8747)) (q (ReplayFast.packedGroup 6 0x1b430b860f0c12217440f80e5015a078405083b50fde16c42708a9c8b131bd457b4583869210a211dc06d0c12185c42e881f050206ac298858310421f342d987cb0f8607542c482cd04762bbc2c78a1501ca36b22c7c4f309a62bca2c4c1d5035610c43eb8b1e8b07207c42e87fd0c2e10c4036858f0476160c27984d31849160e40f885d0c2e01b42c7823b0c12160c0ea81730ffa10c42c4458f80da182430b881f10ba160c0ea81730ffa0a04567858f149e07b4550458f80da207c42e87fd050213cc2698bbe8b0706ac3fe843105022c8457e823b9dd20ab411d829c8a1322e43c242439afe0262036c06d0a61047e0bf80350d161f6c32682c112a2256c47c83991d1a0e5410d82cb0b2d047637a826f096e04745bd8249048609f208ec4330dea09bc25b8c1b06ee2dea086c26f1bc101b642e810d0cc6207c08f806d064a086c386811d0a5e193c345894b12aa12dc417411d823a047c086806d064a042c1858a0306d6185c40f80650e1a3aac01a84330fb20bbc46d809d05ae09b40bf8db311de0e62036c36b140601b21b5c4f709ca023a036c81f0c12217430b811d0a12074c2d9882102f601b43fe8431023e151c1b584eb01a6160c6fb8c388b070d2422e82b304c50dae40f860910ba185c08e850903a616cc410806d02e61ff4218811f021a198c04785830b1e126c3c2858906920b341b5845d01b224941598ad116ad16265578a6503da2b6a2a3c50309e2023a284c11f023a0434304861710ba207c2c4808f09e613c43fe84310352142458d8b210ed6208458e87c310822c7a284c1a906920b341b5845d0dde24946a683ff0fae1bd45a043ff87620e84174436b86923ba208fced1103e217408f87fd0c2e04740d4860906d60ffc54781d30b66208455243ff86d613cc272881f023e185c08e810d0c120c3421881a91dd63494166835515a6019401a809d02ee074c548436b89e61394264811f023a217408686630c2e207c1b5830d1dd6370409d8d2505da32a41aa891b15a623c401a8f2f11b50dae30b811d0992047c0d4810d008621743318609103e0ffc085836b1cf632a21ffc7fd0862349417a82cd17b60e963e6882086d7047429d852f09ca13c4264881f10ba0dac75586f5096e234a1b5c81f10ba047c3fe8663074a38fa08fc11d10ba198c40f8be1153614bc327811f0e1a042c284891b1da213246548aa702761f64177888d05ad047e30b8547021a183c304885d103e047c6da8da31a4a0dac21987d90fde266426c808f0b1e140c37a878107fe30da54dc10d0c1e182454d808f09b22a8c2908d9a9547207c5f0852f1536023c264885d0cc62a8a553c10d10ba198c40f8da3154714244af8cd49537151c501852f0c9e047442e810d0cc6185c40f84950b1e13dc28184eb0f022a6c2198da31d56086c386874c95372a6c06d840915222aa409e8aa2953710742058a9b154e1b045554de3952a33525f0c57d17c1151e08e885d021a198c29d8583011e1324654891b09b2151c30786091b3614bc284c70d0436198c327850897c304343fb858b0f01234e5f0813b18c91bbe0108de2823b043442e881f0a9e04743fe8e74823b04342a78d0d10ba185c40f811d0992023c282849b0c9e02942648d0d0cc60c2c197832b08621bbc10d870d199a036413f83f511fe1a2c4a5411d9da204342a78d0d10ba183c304881f09b2234c3c4811d02223c843c0815f10421f2c3e680cb01a609aa790c10d0a9e389c26c86090e960434195881f0c12183c2a784d911a61e2408e8d0d10ba198c2d783a51c7e24c406580d310cd0e9679088e8823b0e941978119023a1e040ce85b491a704342a7861711a639d60e4829e91a72174331881f0bf210c44694e3f9d6e25aa469c7d719aa252442c410d90ba207c33087f90b12023c264810d1c7e1e2c3858e751a1a046c79a88d3050539d60218543099938fe42e8661103e1fe42c4808f1c7e3aec6b189610992335271fcf3712021624047810d09e6136442e881f0ff2183c30486171a1a046c28f8e1b1cea333406a81c31c7e16d273ac4310e2e09fc17d8e749e6f162404784c910ba207c3fc86611e4104362c4808f0992217440f8661021a388c296410d90ba207c3fc8ab70e1e19843c58f3705061d6429d830b061e043279bc85d103e1fe42c4808f0992198479ac9871e43250c66a4ab79d76341c55b485d90ba3c82799c117199a0362798c10b0e1e0c4475ec9cd05b53aee2a180430cca3bbc7948ca895a710bc3ec81a903060b3456985c9034616cc0b98ebc95a71f6456c8ebb15a50d7e290835e9e5f09b467f4f2d8cca150c6548d071b411bbe68681a50dde2cd2795c691022e177a794c4951e4f13240474f2585de33fa791c64500553c862228ed09e3f1fbc61f4b678d222d9a078c4bd09ae1a3c0784b0f817a2a663488a98832316d40b9819102ee1f6c3f88b0e9e3b086c332870f11253c6e24d8be49d0f1c246a687331a1225ca537c66514db1c2c6254a038a0a13cc047485d8c2e14bc40f85c30b12162c2be85310a42023c327860909ca13cc42e8a031d021f5c3f580e5096e29ba501c0e50f1612dc536485d811e13cc27285f9006a1f5c7438e810cca1e2c385872d12e6243c4d18069013e09e421987f310ba280c115869918e93c66191836a9e2f042c18881469e13) (q (ReplayFast.packedGroup 6 0x13c122824b04fa08d408b827f0c92094c6d78db50fba196c29985250b120bb41748371063118260198db50656011c7228d248b131324031866b007e06b405e88b1116e1cd43c486090ef90c663ee8d4d05d20b9c1b9832b098e06b46a48aec846b013c0f7c253048a14bc32d8530809f19ec11a831903de35343358319131a08d433d8117051e0a1c3488db5006a064c6b78129036a1624027854e83df2f9c33582870d220a3c25684b7022e018c0178d4d131a01040f7864f04fe36bc37c84a10b12023c2a784c9035a207405e46f9822e0a3c1438d4d17ce36d46748593036a00e412f82e70056013c1954319846a2f9c33d8287051e18e400e831919d2164c0da861784ae089218cc66b0f521bec2508686846b2f9c335867b050e1a4414784ad03de35345bc823505da0c644c6801d004e1194469819301fe3bb404e43198cf60a1c1478235036a19ac3488d4d0c7219fc33e8589011e1b9472e85170efe155c19542358cf607bc5f3866b050e1a4414784ad022e35345bc8db505ce0cac01f82350c2e00b401a80390632387449a808f0c4e132477946179a9a19ac6da8be70cf60a1c348828f095a07bc11a811705ce0cac174825f009e00aa2c4ce1d0c2e161211ac01d08ca04a40cb853883df0a1c6a68be70cd61a441fd8d1b05f60dcc1b88257065608d44c68531003a118c29f82250df2365418c881903de162233dc67b0a6a19ac348881f0de2136c3358691103e1bc41fd837106e6135c37f481f9a360ca41fd837106e619ac34888ed05f635345bc8daf17ce202440c876b085e1f6c72a86ff0e9201d4328865704ce177c18c82b7056612dc37584a918391bfe29385b48df31194658467b9a9a2de46d78be70cd61a4440f867b0472093437f85df085e1f6412682410cb61fcc137898d138e0acc4f0467b903e35345bc8daf17ce19ac34886f90cf61fcc492c8090dfa1ba233dc06d0cf61e94404888d8dfa21fa33dc7dd00da19ac348842f08ae27844c6888d0f5219ec736488d8fba196c11b821f0bbe09bc5b8485d8f22278461d898d0cfa1c9237ccd4d16f219ac3488db5117221743f988090dd21be443885930efe0dcc16e84c7032e04a242ec6911a9a2de445c87dd103e36bc5f3866b111a0cac5c182f91d42125c42e898d13de039c34186ea91a700bc5bb48b9803200d401c827d04cd22363278d4d16f222340c984b7126a00bc3138473121a35cc5b1488d9a9a2de43ee8daf17ce19ac3488db502520be442e898d08ca14fc29c8d5113f921763ee866b0cb6119c33d86e9101210bc22b87911875207e6a68b7917ce19ac3488461131a1964329881f095a0c64116801f04ce09f40c98d34903f35343358461131a194c5bc87dd1b5e2f9c34882390dfe177c3f9842f04de14bc40bc7910e4a30ec1598b968dff19ac40486ff0dd1185e372808e8c1f129429b460989b6155a2c9cd4d1a4a0ca4724458f9a9a0ba22c5ce9911c1162604786831b79161633e8e4c8b07365477b457d892a372a2adc5330b6912b62308d5519d90fee6da871705f60ba21dbc90f1a5a0bb42ad84990c961e343858d670fba1cba1bbcda5089e1f941df423b8a820c4c55941f580863bba0f7c02913d217ac70c41e78cc21ffc140881683c719bc334825483c3016402e80d8823b09e4256409986b60262036c37710ba207c37a885d0476280c08e854700da182430b881f0b1615f40f081e714162a0c0f181ef107221145128a0f150e2a140b9841b082e0edc0e88a5914ba0b8c1618a5483cf03940fa81e71b3a2a4c54f8abf083a20e456141e194c22aac07281e11b3a2c6c5d2841d083230e43fc878086ef2174501811d0a8e185c40f84330dea1f6c61b87f30a610a7e2a7829e823b217411d836b0a8e01b430b881f0dea160c08e8d9d0b1214ba08ec85d00da207c37a823b07f60ff4201840b080e151c30b87db06ee1fcc08e4377993a2a143fc80e500d234ec131863b0c820ddc1a8877e8b07217440f86f504760fec201840b080e151c03686090c2e292c5e487f9153e07b4566817303a2153c3c0879f0b1e1fcc1da43fb90ba151c30b881f111a1bd41fd87d70fe62d0454281e115810fee11d85830802217440f86f50b0a22341fd84090b2516162a3806d0c2e16145dd81a7160a2a4c09d8b388b27207c3eb860f10ba164c04c863b0c821a4c3bf87eb0ff21e2c64f459390ba207c37a854700da185c0728a870ff2164a446c85d047614b42c184090a8e01b430b881f0dea223433087f9150e2d0c05681a71c463132446c23b080210243cf85938afa1e022c1c85d0476151c036860f103e160c1ad86f50fb639544468bc68b07160c42e823b06d614b42a3806d0c2e207c08e85930dea16246ce87db1119164e42e854700da185c40f85931a76039437a8a4a8b2721742a3806d0c12207c34a86f515ee1384526411d90ba08ec1b5852d0a8e01b43078617103e04743e285930dea1fc45da84b719ed047642e836b0a5a151c30b881f1a76099408e83b28b271f1437a87f11b3a162625b80e514d5160e42e823b0a8e01b43078617103e162445c88d30b26160a469c35b06de1fba2c1c26507661fbc1bb87c30b050db61b68e7291731f5c37a888d950a02ac5a0458f8fae1bd45e34589903e21742a3858906d61f5c37a8a4b178e163c3f983b28b1f) (ReplayFast.packedGroup 6 0x2b640f88aac843b1b8427d8477056a13bc6118a0301fe087456c8da504020f7458f4477983a30dc3548b7087bb02c45d48e6d0d0a134c12b8bf705260f741ab8ee317b20fec07c831700be1eec297421d89de308c3708c37140611dc5d486c109f6307407f808116e20414277805d0d761a445e7821d0db511de04784fb183a03fc0408b7114061b84736868500ba308c12b8477179e08741a784d319d11b8627a8507011d03165018c3101ea03144b146db8a0e39b43758685069e247a35dcc230d2211dc12b8ba9015e02c45318b1f056a1aec3b486e10db638ac27d808e8ed3041c02e808e8dc3040c104808f0a0e39b4376858d0d0a1dac5b2860e8db711dc6118ba901622c7c0bd80af14c60bb40bf8bd907ce30fc2fa87cd03b207541048111011e04a4283874b002e39b437580a50a2e15da35dc40f06b60d9c77f8bd903061aea23bc2ed02fe2fdc1bf83be88d7031c047846b0bf61414618446b811e01b424d84fb0a0e32fc60e443983ee07b46188ad900da17242b043e587ca308c41184d3103210e40d58d6d163d10e61f280410f9a1da4411876708721dac5ec8c290fee0d5423580e101fe141c0318d4b08ee069409e8bba88ef360405943e590461dac5ec87cd0ed217c441086e517520f9458f817b03aa11ac1048c3109de135c4eb446b94c6208c3b58bd90f9a271c23583e5015a2ea44cc8c2288d71f3441189c714c61d8c3b3876918521fdc1aa878913c22c7c0bd85f5104227746118483015e305c5d483f30dc21b6c47f88fb0c8e1aac4d0864910b217e428884b508d611da4eec76313c203044ee80e708f127762fa8c29182e135c4eb8c3100da15ac55649d7982e30a42b1874a938f1dac5ec87691852271c58f81b702762ab24e3cbd9185206941f2813d175234340af802501ae26662f888210dc9208e3e688250bce17d46188963042e1f3441285f50bce30c44118963963e079455648238f9a20942f88c230bce17d458f88230ed230a407a80ff020a06b40588ba90a7a120c5dd8c1704260d2c11386850936369419a805e8ed317b44128768924b249452f8a61108e298a492c92510a6212c542492594f6212453f48b59502214c543485d9a1a3ad240fc1ab0352012240ec0351c851f7e3268ecf08d51bfe04d84fb1b9919ee0348e65006a36d40c98d3501fe04a404e809b05da0bec25a826d0c9e0e8c767808f092a11aa1d1c0f91b6a13243328245074614f424b84931236242c6718035032601a407f8129013a3b1417d43a3848a111426480f90c9a36d403683a3006a064c732806901fe38342988129013a026c10c8d79034a1c2c17684b504da10ac3998db712e625f400188ad11f239dc58743a3888a193401784b700ea018c00b80191bf6091407c866509ae111426d84c91b6a35cc4568df509260e8c0d281b11c022c3a30cc6650a7a2dfc6f8849280bf12dc32680750072005c02f80f90d2236d445c827f022e018c12f8d73115a18640ed8d1b02b605540d2867b0992091405e467b8c9a12dc017808f092a11bc27e8979046a15fa30cc03f1e09097e0178dfa83df01b40ed815b02aa14ec0d284931aca246c070890b106622d203ac07509ae136c07c8b69048a07bc2988db50c32097c0944619831618266da81250e960dcc2bdc71f05d101d607c8b69048a07bc298864f005e36d4047849500ea008c238890d1ae607d4725806304be04a40bf896e84bf0bb4469407581f2017c5b482450af600bc0f7808f04be01cc03a849512c603e4385808f092a09143328db51ae625fc0fa84911dba14ec1d1815b03760c2c62586fd18261bb212fc4a1092a36d4143828f04be09640da83fb1c92342c327863708e208944868f0903b515ee0f7808f094212540178db519e63c8c31c857b050e0a3c72481b504ae0b9c298822503b6193c28d8f048af718fc76d869104d61bc437583730dfa13e425b88250fb627cc2ce8e5488fb03d47994245807a010407a84451e6508d63c6870b037d017e6da803300be011403180f9008207bc12284a3003e011c0478edb035a3c1426484db09ae248c4598e07161d07be33284970a7a15ea02fc103006603e40118027048a017c29e8665092e039c14a81f50922010466140f98d2219ac5f38d4d1b5e2de4027824b006607bc011802708ca118411a8117008203e4081824500be039c753842f08ae26c44d789d7015a26e418c820513b615cc2b389dd0c3227643b88d1a863336d4094821905f6184c29c42458206128c02f40f9806636d407c423583de118423280270046013c0198245049635345bc86911b6a099c13e80f9832603e4094809d00be0bec77684a283df013c6a6866b131a07bc6da804f006608d46a6866b131a1924348847d1a360bec476832b0252149c39f819306322fc440c8e5d0de111f66a68b79009e092c11a866b1b5e2f9c348847d12491626348826504fa34f223ec7dd085e115c3f9885c808b01142ca4319805e016429f84971bfe023a11acd4d0cd62634027803304a609146da8235032601a407c8129013a0bec32d847c846b013c3048d4d0cd626340198253048a36d411a808f00b2127c015865b04be0fea11acd4d16f209bc08b80631b5e06b401f827f009e00cc33586911b6a132405e88af114608d417d88ed025200bc25b87de846b1b946a68b7904de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x316415d8c188ae31ff437a82b7056630e4286c42f04e1020628686f50ffa16e43e78281199a098c36d8a450d5a020413785708db71ff437a807f00fa2e5456582bb0a8e1b6c5c7842f10960eac5cd47cf969601fc52745b981ee0af41408bc88ae32a345278a1105020eac02a450d83e61ff437a8bb718e60a0415d82b7057a151c6668c1f16fa29c46378263085e212c03d8c7907562b820c8c1f30ffa1bd4036857105760adc15e81910a1a2df46378bb7183e29c403d826f0796212c5708c05075631e2286c1910dea1ff40f98571057a0adc036868b096e126c296850d099216e45c689510cc6396a2dcc7d70ffa01fc04085b9151a284466886931ba11b6e00d807f14c906460c886f50ffa07cc2b882bd056e0aec126824b049208e40508769183e006c2ef86ad0d2630fc357cdd10e75064637a87fd03e615c415e82b7057601b435786db0f9e01fc050876917560a040c881648f9f006c5c7885117311b6e5408a6510a22a2a0c8c1f30dea1ff42b882bd00da0adc15d86af0db6143426c84dd049a092c1248239096e028403288db002e03540d28769187a177c131869306aa06446198843187d06462ea8dd10a3e06423b4c431085e066236dc4ed093612dc03288db002e0362357cc7718de214460f457180da2f2414080f70a2a176428841f38ffa1bd434586db04fe0a0466680f706d607cc24a84e309f203642b8849b0b1a388453a87d30ba230e471d82b316ae098c72a83b48ae338b423a41f38db60a0407b827f0cc60dac25a87fd0dea1a2c04784c909ce1b2464a8c5912be254c35781f30ae22b0a357cccd1c4229d43e98c390d6a1abc159864d04c62dd41d041f3896a3334331868b0ffa1bd426486c912be254c4178a95134225846b1836b09ce325454384a909ba1e243cf8ebb1a1a147c06a81b7038610c40f9885715ca1f6c2e988668db71ff437a86db17921cfe27c84e7011d1b6e1b587fd0e7e0ac436d82848e7f1ff437a82b1055a30e464a884b193a29d425a84c90d9e257c4a9882f0e751b6e37a84d319051b06360883b107a297a360ca7b107e298235dce5f0d7630d441d8c2e8d7720dc41a8c2c8d331a645d1884d17491a66428884f1785197e19a815e8bff041422582be8bfb092411c854306760c4c0d68b028bb3039c24d45cf895213822dfcc5108dd16e62dc82af055a0ac445a8a648b732f1452782bd05722f244298baa8b3317d42f986ec8af333045f9456f8d2208e4124824b0add15de3c385308adf093467d44b9804639940348edb01f210b45f38d4d0d22012c795824d1c3a1154067808e88ef1a44335846119da194c6da88cf17ce013402386f90bbd11ae126824b049209bc21cc6910bbd104e3e187f10b3a2092208ce5112350c666ac877f0aae1e92171c1790be635b413542a984da09bc5ad42a5999a035210ec37304d10826142826a840312bc258826a83db1fa46fd419785021934345866103ce1c2c4b3895f1122348c00880bc8317382c4b04187999a0a44707416d999a09ac67c83550e1e042c77c4165806e236a09cc2811b39048632587dd13e903b60b08578818b09b4137835b00ab33341314051801a124a00acb1f00aa01b42988c31155a024400a8a6307760864028818b024204945e7834105de05b446a8945054603142c68581011e30a42f985d70bfe16e460e84a90c1103160368c31187620dc61f85f50a621e2c736852f179e0bbc6a682e705d210443bc87cd0b221d2c41080e709f21a3c715409180da01c661880ed012a298a02acb1f13c2015404a8a6301da30c42f485c30ac22ab4062816103da30ec0888ad90aea15b40b98123182e30a427b850309d6145c0a78c3708ee2204611802b012203940d180c900e2063c5d486c1100d03b60fb8aac80ab2c7c02a8209002a30c202aca63155a014402a8c3b068a15cc2ba856d1862305c61484f7040a186c28184eb0a2e307456c87910f1e30dc611807d0a6e0aa441a8e37006a03b418c8c3f015e22f43bc8ba90ade2f6420e830d02c501565318aad00a2015460b808f0ae215ac6188c290b86081427884e50a2e2b6461b8c1d00fa16fc154803501da027445d802511b2249c3a081870a72166425c40c5955a27840b08111012a298c0f68ad90246392c09185cf155a058408889e114c607dc0728c3100aa17a42b08c17011e21ec2b584e5185211dc0a78091005501565318aad13c201540f681f702c22b64618811102e6049409185e90a0613ac21c8c37184621a461f86bd0dda03240ea80e5082634445fb8caf05c5015653180551862081427b8ad9183a01f44a34055955a17e42b383bb043230a40c58197024204942f785170aee15545e785ef13c21d943b882e717b20bbc161873f17ee1f3c3234015955a00542b8805d182d00562fc80150dc239b200ac52f163e080456c85bd155a277c2c68581182e023c61480550992031c2eb80e101fe17fc031802f127a15bc0b2813900290256370805d011e13a423b8c1d182e280c6188aad0ae207c42978ad9096e025202eca031862017407a896300ba13bc61184fb183a129c5018c310bb21b8461b80c517521b0426a892f12e224b449f86ed0fee0a9439180f50b72277c23585fd10121bdc34c84b70a7a197c29b8d8b1ca2260202ec6e109f611dc15a805d140630c410e8107012a) (ReplayFast.packedGroup 6 0x2ac38080c105720abc15a8101020a1bb476c81ab09de1a442d082e3090212dc07e40c1804e1c04027824d049202fc060851501ce00a424d87910e4a07cc1028e5f14ea214c64b4205840a08341448c3d05662e62144cc6d05661aea106c26d0d5231b463b4205992230d42fd844a83e7092412687250f221f5c21787f3102e31d43548c98818302fc060842f09d601b4013804f015601042648701040a09bc0f9801b055a3b6434885a10dd2120430c866a83e701b40278027049a092415982ab0d221ba433587fb0f7a1e3c61e40c18182009c0b2c271050e0e0207ecb33165a20f458940c180da009c05f84db009e02ac38081ab0ac216942e485c703aa03040728ea5057a1a9451340c184f6028205fc027009e1c04126824b0492090467486ec81571c041448081888a1bb2027c081040a02fc13f804f0156009c12482390d2209941338ccd06aa1f3400f802501fa07cc21887010182352c28582b90cba19ac24a8165104a0aa42fa85ed097e197a0f9c0fd004e02040278105018103f605f827f0156009c34882650f9a099c666804f0bce20943808f0681831c042884081804e1c0406080810862081405f827f009e02ac12482390d2209941338ccd0dd6007c012866b104a17d42f685fd02be0cd41ae82a9059a0592060c0bf04fe02ac01380c0810302fc13f80ab004e041404080c18d1a1f341324081817e09fc0558027010217443f883808103020405f827f0156009c0608701057d030610280bf009e02ac013844b0fb609bc5c08a43015e11f2040c205017e09fc02780ab004e007c06080fd057e112c3ed826f1702290c05780db036602044e6882516c20dd407c40fd803e02fc13f80ab004e1b5413340c1804e17443f8851c817f009c2b780270156013c05f82b7041a03f41c087db04de03045a440fd81fa1c040828511070207cc3ed826f169103f607e80a0841b0adc05f80ab004e08e43488265074e0834235844b07560e9435686a70e022ed21d2c3a517510e9e34882650ade174c38085ff0fb609bc72a8b48841b0adc05f804f01560e945a282b90576083428843a5804e10bc1c0c7010bfd0ade0138286817f009c126824b0492090467480be85632c6450d81f7152105960d58079039e2b9a05fc4310156009c11c80bf168a11ac38082bf01ee06ac3488cc715e216640ea40bf809e009c15d80bf1b8a1a4437540bf840a0aec15c804f0156009c02985110a2602fc1588077093617ec5a38a4901ca01ba05fc0530b5217d403b81650bf6126a029c3a700d9013e055804f0572009c36f85f10dca1b6413380bf00e6014c15b810509d206ac0ea8b130d522c6a15bc2b7009d014e15c8053056f10c4082404f804e1b7c2f886e50db202ac15f84450ade099413387cd00e6209415b8381009e17fa1c0c1ab01ca3a940ea82bd0d52284a15bc0270ade0afc15b804f0bfe0e840d580e503aa284c3538a26809f009c12582cd06ea013a15bc2bd0bfe394c15b42bd835603940ea8a24856f1f6c1378b92840b009c2b740ab804e02ac102856e81831f0c72940ab8156143415582b3056e0ad4013824d049209045d289c917461a644238ba717521f0c15e80c10a2217443f5873a8183136c06088250ec50af639c865b0e4a1fac24d85d10a2908161028270856316c43478215904a19ac375420581560aac15b82b5004e1a4410287c30fe61fc46e285d10dd600a428a4205804e1a443ed80ab0a1a0aac15982b7056a09341248e6d124a081426d86e3088a135c1f28bf707b60d5c5ec876b0f6e209401488ed0b4601dc28a42058d221bac611866b015e208c4ce40ab8a1a0aac15982b7056a009c2f3827104e61a443ed81f31752298c05586eb184619ac05788250f9a2672055c44509ca02ac0728c1d163e01f41028ad883e71f0c22c41919b6a359c174415d8a4a16d2040c5f50be2036a013c0270a1a009c15982b701021bd413887db186e1f0c3f8859d1041009e04086f5004e05740c885f50be207cc14080f701b507ce0f982b90576293457b41f3974a2bc45cf82bd01b602b45234191804e0644040415d804e0204218810502ba06461d28ca710410576218842b105216ac2fa85e70be2085406d828102ca2144425815d15f61abc57c415d85020f4c0ae876b09a62e720b2c0db14922bd40568bb8804f020415782ad03e610c4217819103e610bc2188081055e0ab4158816510521ff437a8381074a20842d887cb0f921f0c1428269004e15c41e4884b0b7231046018b89079a081459643c98862302c1e683c916822fa41028aeb1926214464c45b98dea1f5c42286550c8e1d9c27084d3190115c625a84b718e21f5c35688450caa2e443b3864687030ac4157827f0bce17c4289849518ae0a120f9c081055e0ab415881650dea2db4530807b04de0a1456b80e51b4907a614680411185059637a81f314c205941c0819903d20e944108bf50f9636b20f4c5f50bce2c6c0f48c2c87031f6c61b87c30baa1fc20b2c1f316da2b5c5ab8571074a05941c08bf48ae317d42f385f1163608540d58eb483e710c42178769032305942fa85e7042905961d288210f860f02040c7fd0dea07cc04082af055a0aac1588c73150e2e5461c807f0ed20282040c1f30ffa1bd40c885b90ae20204050876902ca0a045e482bb175505960b284971c5a)) (q (ReplayFast.packedGroup 6 0x9e4171cb3d16561aa457442898fae009c21787f3051217ec22d8c30851300dc727842f16a60b8c14480691a690a263eb817f073223cc45b8a88817f176403683db088a0084013828901fe13d421881ab079a1f6c05f845b0a9e073c58c8b1f163621343f9879f16390f361ed8445051203fc0d5843101c2008426d84c9138609e405c889912021a447328cc7062a07541f6830b061a1c4a158c62719c21ac425a86f30a290a261e6862900420f6c22283f5017e14ec2a78289062a0c3435c428987b610bc03682890042009c07c8be7039e117415843cd88960fd405fc02107b6111421780bf079a1f6c03685910f3e1fcc00a40bf80da009c05f8456889701b401083db088a0104264866b004e14ec2a78493035a248c4668e670d223534732842f0fb619ec5f381cf08ba2c644dc8a1b163e191c0fb87f30e8a37040a044138f7e1dfa1edc41309a60f6c29b864d006a198c2098281051a259c69180bb08d5104e1ed844b0052104a225c3db0a6e193401a844b1a1a0194391866301b209fc235cbef07e9104e1ed85370c9a1c8c01a86630316104c4af44598a9e1642225c7230cc60f6c29b844b16c614c21fac03507e9112e1ed85370c9a00d448d841392a60b041facd1117f50f6e331841312ce348c22c83db09a602ea1edc3f507b6192c225445987ea0f6c3258723089700d45f743f587b6104c4af895300d220bc25a88f107ea10bc32587d704fe0a0466882630e46190c1aa82c10142005c0bf8ccb0725104e1fa83db0c961ff4331828d0316335413f8281092a1324391806501b2005c16088db12aa12d439b84c287eb198c1ed842f0dea1ff43eb864b04da37846d589a710ae1e444a880691b662a540108027051a062c66a827f0502128425184c90e46036471f859300962f9c12e85de87b709e4331803507b60fd4146828119e90fd64af8953105e12d42698f0087b7198c01a87fd19aa259c4af8d2312a602ec034882f096a027a166c66305190ace10d8c4683171ff47938cd480430084218842f012303fc1594021804e00840c5878b0e161f5c32582cd012209fc4e18d3d00d21a443f9835504ce09b41d283a705de116c33d43a78ff630fc4118c3a874b1cbc59b8cfe8123062c32587fb074a0c2c1898091034a2eec332853b1b4d02463fd802103161e2c38582cd074a0c2c189830f074e046c32587d707e60d5468582ed0e5e243c4d18859012217ec33d40918042062c16687d7061e39943f9867b004e116c04843a78c961f5c6d488fe874b062c32587d70e161e2c6b58a6e85c70bb440e42cd85020b8a0c5c0210ff606640c58717059a0fd414086f5074a0e9c0d68a950236268469f8726859b1c5c3fd802706160c4c1668b8302360bcc3ed845705d60f6c61e841318750fd60c58531033200843fd802707de262c4bf890313423bd40d281ab035a03fc1798e650fb6115c42c85f9042d0fbe3fd8bac831714c40cc80210ff60c3c0c58bad062a1c3c1878981131634b448189d105aa3bd408482ed035620720c5c70f061e1fec140866103160e9a1f2c0ff04310f6e39e83e5187d0f3603681a5035634ba179c71705e60c5c5c143c980da16421d2c7fb05020e9c4b4890307ea2f4c189811a83331e3c29840218ff601940cc835500420e94187870f139a0d5c330827904c609fc17183a712c225a44a089030eb20fd43c781a51e3638946be43a580ca1c8c3fd83a50f161c2c3eb864b07921cb2171c7d70f161fec37a82e3074d0f2648789a30792045c37a8856874b06641aa83fa80431fec0108d0d0cca3aec55b85431a0a261c141871705d60ba41a382288333019439187fb033224044a183a504fe045c1d3c66105190e96480894311fe358c33283a683331c8c3fd83db04fe19940cc8d0d06263aec1f88d63034a25841d280da83331fec391806507b609fc1e489530332036406a83cd088a06941f8827906260c3c6f0864d13cd0f6e3fd83ef07e60c2c189830f034a3434723419984da019439187fb04fe0f244a983cd002e34345ab88db062607ec26181990c9a0b046af43cd8ff61c8c032827f01b2035422281a519a20fc4321831301990f26332891b12be0e9e75d8d0d01b20e962648cd508890e260d28e0307dd0e062a18dfc85c7252442b42cd861e0c4c38b8802857335345c142b79d8202f2159c035181d0abe68683888557023c08b8ccd03c10a260d281ab1c1908360268cda82cb168c41240fd804e115c1d940c19a9a2f8a05fc7ab0b2102ae730858c809f3534195811b05d5009e013856f004e013c05580c101fa02fc272820d051210c438081650cd6039415582ad12510aae3608a648513112c1dd4165804e013c05580bf0082030427184c9049a09243fd82890a621fec10680c1004e013c07e80ab049a09243db878b151603940b242898cca14f43de878f18ba13343858d94841b009c02780ab017e010406084c9096a1c041268249047210bc3ed82870ade1a4423586e90cba19ac3fd8205041a24341448923116637ac155852f0a6e1fcc40b42ab89ae01dc1d185a30b4a17441ab837518190a2626484930a7a3c3c297420d804e030405f804f0156010427182870e021a44374866b0cba1394264824d049235cc249853b0a7a16443db8530840b192c0f9c64d0a6d03f638082af09d21bb2060c027009e) (ReplayFast.packedGroup 6 0x34dc230898d0cb21f5c32584f509e2132437d87bf0082009c01d81111b7614bc750831f174204746ac897312f20d3c29d8d73115a36ac09484931bd6369413782b087db19ac4c7438786721a3433584610e32191c23c808e8673134c2d585b109c20a043fe868b190a049e24a808e81fb02fc09380fc847b0dcc02740fd8b62168c2d58021004e12dc03b80fd0502138426986f51762318414e823f0e0d03f63268021096e00bc33587bf01fa125c2a7812f1d0203043eb870d043b1e246dc847281fb1efc346866b0c9a008425b802f00c6010438c8ce3121a1aac6b988ad12aa123c24884c90a7636f43788d5901821bcc13f831f04361a744458109011e1b8419c821d06ca0eec6d287d101fa0ec41c38268843b09bc72c4127804200bc0318041017e1c642d885a3004e1974313862b0cc61a343df821d024e06940d584b700ee0fb46ac831f066208f4671890d111604240ab80170046011c323858504aa088c32b8ea30d2d08f63318485092e121c0368c5f176631a463186dd10763192093c21d0042198c3df868d0c4e187c03180410b62168c25b807707da3a0411e8485092e121c05e806d0f3e31a44578c630fae254c093423d896e198c313865d00c6338c48688ad017a1324244808f1b7a31a419c86f3047a318a1f6c6630f7e1a34313865d0e3214ec2a7849716fe24346b984df1b7a1bcc71d87d30fb638e210ec6630f7e1a34313865d004209fc6c886f10dd2039c37984f107da125c2a7821c87db12dc6228c43047b20c471d421d8cc63a0401087bf0cba1a3413f84b71b22125c243879f18d21f5c1f08c670f8e300205fc5ab004208740ec81ad047a19741ff83ed0fee1ff4346846b04fe364425b8413017d11ae10e85ab03b208f41ff83ed0ffa06b40108063008216c42d785a3004e11ac26480bd11623b9438e8be7085e115c07c81a303062b12235c68d0fee189c32e85b10b4636f425b80770de62c9c2428b231c760ce44188b2a87db06b42d885a30042198c3df84b700ee2cca11ec21d035a16ac0ec802100c601042d8802707fe11ac3fe84e109a60a041f68af3017a0d9414e88b1047a08fc772859288d700841ff802f043a06b42d581d900c6010423584c908f614ec2498d651246039428080f888f708742d581d907fe02fe33587bf0e32356401081ad08d6039c34685b10b4612dc03b89bd16462ccc32384970b0a04bc3eb865b1662087c3f980be88d71efc346866b00421c642d885a31b7a1bc425b80770df60a3c4de8b271666104c7408d5916520d2c29f848306662c8c25186f888273a640368b2b106220dc5988b2f0f8e1dc458483df15fd0ffe10e81ad0b5607642d8802708260ffc27084d305022bcc14e82271dd62c021ffc66b0e3211844c686550ca608740d685ab03b216bc1ff852f0aae14fc3c8889716750ffe3df866b0e3204746ac8e990b0102fe0d683650d2609941478269004a02fc1e78839107e2c34585834b0e4a01b205fc7190d260d943df87d107fe06b45bc833306963a0405f8e9900d90ffe1a4833307fd104e230821d035a16ac0ec87190042009c1f687fd0cd6263432c865504de1f6c13e87f315d90fb610e81ad0b5607642d883ed08261efc27084d308d5104e21780271642104c583446b885e009c58a84131601112e2698d9685331e7c2c8421d8532111433180430ffa1324010868b19aa1a4c666896112be358c4a98493012214fc296864b171a0acc136821c88270d2422b4299811e12542d785ab004e104c24d849f0aae0a643318ef71236112c4a98b750d161bd43ed8d4485331c64335868d0f7e3a043788d5906960a6419984ac889716c42d785a30b5633341b28867133a09fc331828d1a9e3bda209c34d00410fb6185830d1d290f6e3fe842f1cd63acc1f8434d811e125467186ab12aa024433587bf0ce5024632684b70d161bd408686b306ca1a4c66688c080e3070c42e40678fe60fec29a8e548043019c034805d004201b4013842f0fb6024422d834d0fe601c21a6c0210a610b8e2ea8e54804301a4033802100bb09e401a8d110dfe023a010c3db00d2019c010805d0e46045c04782ab0bba036424a84b8823b19ac38c8412817f2c645908837163901761ed869100ce0084335808f012217ec02e819f031a02fc0298338817f009c22d81ab0fb610bc6188b190fe216ac0ea405d80420f6c0338691085e023c013809108b602fc0d580350fb601a433586ff013a280c283805d16321bac3f981cf04ae1c542bc40bf8fb619ac26284f709f230c46de87bf0fe10246033808f006a0f6c348806901e20084335802701fe064c04e84c509ee13e410c8dbd08ae0d3440c87bf022604a2033c3db0042009c22280bf00ce1f6c04880ff006a064c03480f90136027418a826d096a13943af821902223c3440e409180ce10bc08e80bf07b6136c22280270356116c2fd87db002a1fcc6ca8c150b8e1582033c0bf07b6111426d8091035617ec13c83ed098600dc03381d507ea280c27a82e287db02fc04885fb07b6111408e849707da06ac13c803507ea34446e68a0302f22c921f6c4e907e90f3624b864d0fae1e446c7890d09fa35cc4bc847b091d0a2619582b8823b02fc01480e709de138c2758289023a13bc27180e7006e02fc01484eb051231ac27683db088a136c0d585fb03aa))) (q (q (ReplayFast.packedGroup 6 0x49c1ca86b5099201f405b420185ca1f6c0108435085e0d94100871506ea0fb21b2c26f0722347c17fc64d1e210b9617288e9113e13f44c5802103360fba172c2e50d220bfc16580410042018c10d83650a6e00bc302837486cb0b9417f866b05960104182802106720d9448683ef8a6e0dd66718b7f092a01b43cf845886cb06ac01080e5086222b447d869d1bd609fc26486eb0de2023c37084f90fee14dc1f884b7058a294a19cc66b0e2a009c34b801d006600e401d86470ca2119c7508447063e0d4a17fc2cb00820c14010830f1a620bfc17b8185921a14c44bf818485ff1fec010843103560fc447f89010d56358c44c8deb0992023c24a8ce319c90bde34b803b0c9a2ae2172c2cb0ffa1a2c16980be824f0b2c3fe868b024e02fa168cce3121a193468142cb84a202b410d80210c9a0b3c047849519c624346818215804219341678d0d022e33344c182cb133a265c34880d903060d940e586e1042a1bb2165cccd1a1a02b410d80210c9a12dc167808f092a338c4868917152a22ac16580d901c20224681806e859f02b410d84c9088a1ff434586f50cc6374a165c27f059a045a14ec69d05da1a5a146c64f0f2236e4778423f8b4e145c65240bf8502134c64240ad8e1a18b401080ad047e0084056870d0e1e1c24314862308c2195453482e5021902b614e80bf0e1e18a431686230436008401784b7051a2dfc24b890d122e1aac6b988fb1156255435986f30dea19ac16580630082021c445848f0d220b3c16884c9015a0fda165c4451da50a3601084b7017e188c14682ff12a90a36387870d0f3e01b431686230d6e1acc4208847109230bc5c5839d075a30241658bd683d3018c27f41e18e1a14c205fc70d0a621c341828021053a12dc136870f0e1218a43168623043602fc005810b16fe36544868d73115a123c24884c90a76023c12781e10d2219ac0378cc703d2099c37586f1003213e437088191d4a1a5a0f4c69104fe1a7434b801d006600e470e8ce883c300845bf890d152a35cc673828d199a343413f81e105ee1e7425240bf804200bc13683750ffa07a419c8ccd16fe36544868d73152a3bdc66a828d1a1a132413f8cd101be18d40e181cb017d0dd6017806f00c60104445834d921a2dfa19cc7d3004212dc37a88551c76254424a8a9503150bfe25b802f19ad0bde3fe8cd5051a132413f8cd101be072c28441e98042018c14081e885cb25446b98a95051a062c140849509363bdc128429d8e1a14da048c5b3012108fe3ed82d30c290806477897f03370c3c29881858f1e0fba079c42f0fb61c541a6866b1cdd02fe04888210ffa02fc38a802701e60614217834d0fb630fa0c2c71505ee1bd41ae8cb505ca1e7c3ce87710a7e1c1c64540f3812220843fe80f30e2a0244217834d06ae0dd45fc40f3817e024441087fd0e2a0bfc0c280f303360804323866908f50806231846113e2125c294419b804e18ec383823f0d020ccc3bf41858dea0bfc05f830d012220843fe871514022fac199866f0c8e1a54294853f152e322a05fc09108261ff4410846b040202fc264808f199a330c21880f30dea30e2079c0270d061c1a05fc4130dea024410080bf08262084235829d09b214a407980290ffa00840c284310bf630e42a38c32830b33346868715036e03d406a827f0d9e258435581850c8e0ce4130825b0b6a066c1e0418588c206144f8429d8ffa3094218898281e719a4337863b1a1a1ff417f802708f60a7413f8cd1199a09d437a8255187203cc2188d98853b19a43fe8027053a034c23c447b804e1c1a23cc7fd0dea2d0c61c8c9d07a621145f5876f19350a7637a8707179108062358091082620843fe8715004e0a04269820108f211ec323866f053a2efc5e68bab109621245e284f1179111ee269869504c213845df447989a6118c27089fa8403134c14080410cc61ff438a802704020a7433783311ab214ec66f84928403134c5df820109c111ae20980bf08d6134c14080410cc61ff438a8021060a1d243cf85371b2a00bc6f98621190911ae01380bf05fe1174048841310421c5471a80f508d61d241d6839b075e3334661826909b218ec28c85b50c260842235c027017e0bfc22e842b08261e743cf878901ea024441086630ffa008401386f50e0e333466184c909b200a466a8c5912c22a5424b86ab13420ce442d85b50bf2130428a44138e2a0244335841308d632c217fc7150f420bfa235c66b0e2a11944c6441388c61a3c32343398a3e2dfc29140bf8e2a0084217834d017e19ac66080fd84de1f6c5b88bf713c2373a05fc42f0e2a02443fe882119822fe41ba832b05f60ae2048c02101fa0ce43fe8663012202fa1ffc7a106021d221a6c02708ae0d3c3d0874881230d3404884c91bc6254205fc0bf01fa09421c3cc3f0f8e2fe21a7c0271e190ce633587bf023b111433940fd817e1c6407e8461067219ac34686470ca619541c387bf0cd60cac15c80c1023a0d3c392854e870f03f405f871906721a34230866b0f7e0e1c3748647051e11e401d83390cd6009c3df868d070e34dc38c84610c8e19543298dbd099214bc3c883ff1d02047418f81511aaa36ec08184310356117458e43ff80821c640108725069e2e844b9897d115a23e46f5869704de33047924387867219ac01087190d1a0e1c27683ed047a) (ReplayFast.packedGroup 6 0x5fc2988091015a019c03782890ff636d43ec82cf187e0ba438f83a481fb2f4456d837f071614c41c38f1e8123019c04a85ed0bea0244055cd0d12610246056806700de0a24414809509b6023c0ac83170156062c056806700de0a2404a85ed0bea179c41484db011e008404885ad01fa085c3708127042605fc2d580f300f2009c61a8c21185e309c42383dd0a7a0e942984127962e2c6458d853d109a163458e40fd830606ac74140f384de008204ac0ad00ce01bc1448db5104a39c42bd4091815a019c03782890b3a0592037c067015a00840138d6705f20d3c217826f04fa01e2033c0ad012a0e0404889cd00de019c17682fb19fe23bc6b98ebb1a9a19ac10a406780420e0404a809100de273421780ad004e049c6a68be70cd6115c03387d90fe62dc407e821f04f9019e01380ad024e36d46a680950122111403386570ca20aac6ee4067815a0e04048812700ce03ca0c5c78b0331024604881279d7634144c38127047614c2048c7fd070210bc056802701222f9c22b818b05f60f6c0fd882087b71f643f68c3e83f70e043ec8027015a2f9c22b8091085e16743f78c3f0bea179c58f81a91dc5062e0568d4d0cc636d40108d1905d20d541f6808f092a07ec47f86ab1ac6062a0fdc7fd070202541ed81fb01e90fb60568d4d1b6a0ba404886630ffa025426484dd09b20dc43a5853f19be32a21c0c0ad1b6a2de43938d4d024e05d66838eba812b010c0568db5012a2de439387091a9a1e2c3fd85430cca0e0479484cc812b0fb4209869104fe06b40108027085e111c22d8183039e03945628a1b02ea280c37081a316322c6c2ea88470129111e1f684130d2209fc02180ad0042009c07c87fb0626150c33288b900ea14dc3858dd51e52132a209c027015a104c3fd8be7088e115c21783ed035a1f6c07c8067039e2c7a223c4130ff602b43dc4413815a0fb401080630086104c2a281ad017a132404780f9092a00840fa838112361e3c48582c4882706b402188b11ac63c1444c8901015a36d46a6841287db06b40108063008602b46da87fd0502134c05e83ed11323534480841397a610bc5bc43ed835a00fc0108063062602b414080bd116222644a08901024e33ac5f643cd871e0e5417687d30e910e9e1858e16874b10bc3fd87ef0b3a17544128ada859f1f64217878b0ff60e9c3e387ef0b3a17547388ada859b24746e5428f8d560bfa146c4b70a59088e162849b0d5612dc76a42158fae0084013842f04de1fcc1a780fd16e2088c13e418b9dee0b120bec68b1719049e3fd878b0626150c3ad40ad815a05f409380210fae1a2c37a84b71c7620bc24a8951011e2a5410a40ad824e02b40c5808f042a07a42974215899205f437a81270c961ff43678281059d07a61f68960831705f4331849b092a1ff409380ad0436192c34580bf112609444908ef682fb062c348817c8317049c32580ad004200bc25b818b02160c3402182cb092a023c0f484448317049c01084b7005e1f5c32580ad004e0854031828f092a338c486891709fa25fc455897903160a34166817f12de0212166c4a30942153c5b980170072029418f8ea08317062c093428f824e008425b8215005e1f5c32580ad011e132402083cd043a14ec2a787fb061e323210ec06d043a16420bec1270fae192c056828f059a05f44b98d330a5d05f604784450082135c26d84c9024e00844bf88ad1bd6062c0888127012214bc3c883a51b4a14cc2928d7f0b6a01cc0d8817c859b0a3c04782cd08890fde73383398a7e14ba166c08f099214bc093853f1cce23244628d05121e2ebc654428f89360ce4147853f1cce231448782cc851f049c24d8791074a008419c80410076127c24e802707ee104c3358899041a0ea421880e50d3a37ac08385fb04fe1324375850314be29f41a8845c841b0a3c10643a5824e1f5c32580ad00420d5c177826f0749104e09387910fae192c05689790e590fde093830f19ca341c53743ef861a14fc35c4339893612544e684450672045c1b243ed916e2e821b2c6eb0dda197433587f7061e14f417e4339822e1bcc22283390fee1fec33586f086731114037812709361e4424a87d70c960b344b98979121e35cc6d589a30d62215c31384311dee260a166c127015a2e820c5c30f14dd049e093810b015a0c34010818b008614dc16982cb843600bc671890d1b66222c16d80631399062e01080ad024e08044b0821b0cc6062c24a819b0a6d08066b186630b0614c20cdc64d0e990616031803f035a112a093c0ad04360084165812705020b344b085370d561a2c32683750cc2252a093c12706ae0b2c01086910402066c13683050a6e00bc32684b705ca0ce417b830f03090b96017806301ca021c45088a5115a1aac6f58f2908dd0b1624a894c84bf01b41098219034a39f20cdc2c50336049c348835504ca09fc134801904020d5c165802107de097c48688ad0d390b16093869106aa099413f8269003208041ab80210596348c34e825f860a1a5a100c0410595066e4c4819a824f0b940938111059601044ac88f7085e0084031821b004e09bc3ed8391072a0bb40bf85350252347c01680190072193425b827d021a097c03c86911116115c13482c5069239545ac412785ca10bc01082cb00c6348c13787db04020a0434586f5059a257c47889530082)) (q (ReplayFast.packedGroup 6 0x342c31e8355015a339c3ff82811246240c662412781e6023c05584a1094601b468d811b0afe02945dd801f009a00840878125195a0b9c25e86410965043e01a8b6b09361284251849516a21bfc17681b504da0ad404e84b50fbd008608d85b31e321c7c01081d5170603fc0c9821908a606d2079c08f015634342bf80a4818f0a1406c40ab9a36023c24a80ab01e6031c15c82f505da03ac46980fd819a119403280fd0b4614e207ecd0d019a1c8c6be846308ca072c7768e3081d7198c0208ce709a6246c4918ef3121622cc001802d005e363c03484b51b5e0a0405d80bd013a06ac0c940c78cc6346c327811b0a7a1c2c3c680eb0e620bb41738d0b0e42031c02084d3099a1ffc1b340f39a3602ac327808f092a046c07186650a7a1c2c3c680eb0e620bb41738721018e0104248891b12163bc411a802f16d5031e08d8d0d02b605540e585548157046c12880ab018e038e33586911dfe009c75340c79a36023c332853d0f1a339448d8d05121e261c6c587f70c9602b431e8e050fba2de2056c6910dce1bc401382928157023c24a825119ce34144c386631a36127424f804109a6248c459807b0a7a362c3fb870b021e1e343ab811b1c260d9c3908d0b05e21eec63d8555039a108c2148443051606d203dc03b02360ae46d7828100f6130c46780690176013404f8273036901ee01380631bd602f405b861b034a0384092821080f30c2c195866513f2122a03bc53b0a7a19ac40480c080df09f45e584530431014e3278530807b15fc2a7866500a600f429d808f0992124c6b189611236243c00b85310e16054c0268d0d0236153401381e709ae1bf4757806f036a04a468581770c1101be298864b02361ec4343863716f20b9c3ee812516e5014e036802700a603842bf808f00de0c5c0a881db0e061ec428a84a90a5e14ac298807716d6383422a888711121f0c263406f81c2046c68d81550a9e1c2c04784c90cca14ec325807b1b961ffc345825100f2124c265891b1ac6242c4488961000e01bc761407b8a9e1c2c04784c90cca153429d80410926246c4918d63121e22cc4b081e700f60e8c297407b8c9607546f5818d16d600d4033c7dd16e5014e2bf811b0a9e199429d808f0992014c6e584d90ffe019c68d81550e16031c325868b04a201e4249891b1ac622444b089a90d9214ac06680771bed01e6345864b0e161ffc000800d112208ac4af890d0d9201be4198df680cf153c6e587ff011e1324332853b061614bc298870b0c9e1d842658987001a1a2c3184053811e132408d854f0cca14ec02084931a0a261c02981a503560554185852f0a621c2c3b087ff0745014e2a78665011e132429d80410926248c459891b121e15242a68d650172018c13f8281012e2dac29880350b1203c43ee870b16e60dcc6564027804202b4033806f05121fec029842b086210bc6d2869701fa00b401d81a5036e06ec031809500f20eec07086e100f6009c29d857f0cca0104047809189923592013c06f00a610bc2188da500ce009c05682890ff603f434b8017006600e401d81bb012a0084016807908560eec370807b0a6203840db8063034a029418581db09421994020808f14da1324368898680f729cc03d853d190e214c645407b82a2145c68d85390f6a173464b884b193d01e62fc806d0c26280c3c7807902a2145c29c8d1a80f314f424b8a7908da01f45714053815a019c03782890ff601e403d80531b4a03f409381bb012a2f4456d8aaf18560d040488c330a7a01b2048c5670bae16f4659816680a701ec056806700de0a243fd8db50042009c05583fb1a161e2c18b8053187a1ed43db806d04a612846198aaf011e07940fb8b2114ca041c063405380ce02b46da806f0156342c18b830b00f20fec04881a100f60a240108829012a014c26d8a6f011e261c07184fd058902ae03c80ad06b9024603d80ad00ce01bc14487fb004202ac0798adb0122299403e836b183d03ce033806f012a17b42fa8b51002e24c2055c07b015a019c03782890ff636d4010802714060244414809509b617b42fa808f1912041c05540e38f1e17ec7308c2e81232b6c61981f1155d01ee03c80ad00ce01bc14487fb1b6a009c048807b08ba0bcc18b83510f16342c1d087d7193d01ee03c8091015a019c03782890ff636d401080271b4a1a5c00b8033007200ec07980fd034a06dc0d882070416049c0ad81db00f60d74056806700de0a241fd81910e3e010429e84a10e96023c26b84c9032d01ee6d28ae314f22af46438bd50b7a038c03d834102c62e1c468839d11b2301c0b88188824f019c03c80fd015a01bc6da81511c2d03f603780670d2e00e401980171b4a02b414487fb1b6a009c0ab81550a760c2c0ed80fd00da12842988211011e1c2c07a86650992010426540fd80de019c34b80ad002e36d46d281570a2e00ec0798555051103ce03380ad00de0a246da81bb0c1a055c0aa82110a76153418580f51566199424b8041137d02460378067015a36d401380950bda17d4048845d0d2e005c0ab4091862e056203cc0ad00ce01bc14487fb1b6a009c03c845705e60c5c1a887d90f160b9c38f87ed193e056404a4079815a019c03782890ff603cc03c809113c603f43c78c3d0f6a1c5c17983fb0f7a194433b8dce81fb019c04880ad00de0a243fd852b01fa) (q (ReplayFast.packedGroup 6 0x1c6b3828900be199426484450082005c24989231166246c48581fd0a5e2dac0178deb05ed005e0038d670512017c3328445008207f401386fd09b6135c264811b0a7601dc03685210a5e2dac073802f00a6018c2c8852b06be1ec438f818f16a2005c00c8033007214740f74051977607143a5404f80da1452010c04d052e08b2003c04f000e14dc3ee89e7098600d402f84c90042125427780ab1c9e0cac028806709c211da033c03509ae12c4673809d123623c4746405180be17ac2f98bba8043013c00389e70082130c29b803500be132445480c70c6618d4037832b0572049423f8be7009e001c08d8101095a01344674007800e008424b832b1a36013c02f80e70fba08c406680eb0cd6136c15c812500a216bc2cf8517098e313c0608077012a206a028c7dd01ce14e42e185cd15be315455a81f107450086003805f01ce153c765800d804e36ba003c64d00be039c02780350992199403387dd0e1600f429080210d1601e4028895112e62dcc03d896112ce358c69180bb02420f0c4a584b5001a001c78a821c80f71ffc345805f0992079c36984d909ba033413f8cad0c860dcc69d40518ffe1a2c38586650c9a2a5445685970d92001c1e184b500a101e6010868b00ce00f4036870b0fba193402f804f0992046c1918f191c3601041e384c71c260d9c3208d3b1a1609fc17681251d0e1ccc0098011000e274c4db89b513fe25e4608837b03e21bd465d89de8043019c01e804f00422dba01ec70b0cca193424b878d06410086027806700be039c6e580790cf610b40d5856f004e136c3ee80c7023601b403d82f905e200f422a852b002a16440ad8bbb098e1ec4026802080f3017c07380c7099201e40368317064e009c37e805f0ade1a4433d845500f60b7c16e8d3b1c921b943d88886818f03ec6dd407b80be136c26b803516a206343044079892e14f403c406780be039c027811b0a621c5c1798d1b05f60fec24b853d0646137c6b1896100ce372c26d881d035610b41b8856f03aa3afa033c05f0992046c3ff81e709ba03341b9882713e1013e02f811b009e0c8c70983671b5e346c3208d0b19f20bb402088d3099201ba027c05f0992009c03382510082013c24a80290936127424f80ab00f61234673807680f70cac128805f0992248c4598deb00f603e2055c04100dd013e03382510082017c2648537009e01be38586650a5e1e3429e855f037d013e03385370fba0944137805f009e2f9c11e837111c201bc26d8b5d01f101be19582b905da353466085370fba192c03180410076009c137805f0992046c331868b00de1adc35884b50de6120432980ab11de25cc4ae83910e6a060c21587890c362222055c2810656017c26488ad00f6255c5ff406f850225444ad8a95115a23e436980bd07b20e42033c02704de017c26480e7005e12dc037868b015624d424b8d1b00ce0caa055c64d0a621f7435b895115ba01466b986650e16087429d80511a1101be25b864d01ce372c0ab83a280cf199413784c919c624346b984df091e00240208cfd03062d3a02fc08f092a02ac185832b00ce058c02f853119c624346b98665023614f40b884910082260a02fc06702c600bc06380ab06560c2c04781590946128402f827504e2076a02fc08f01560c2c195816300ce00bc0ac84a100da193c063826d0646125467187dd1d46245c345805f1a1a11f42168183139a23e41ca405f896e09b4013804100c633f4172817f00de090402f416381560cac047849b0a7a1994185825102ca3392063c06701560cac3328317011e046c06382ed05f6359c17c82dd05be192c3ee8163093614f44a74163892a2b5475184a309421a243458ce904c9031e03380ab0646023c24a811b018e09041238039044a192431b86390cae19645bc8e4b096e09bc751804105ca1a2c02f40c780ce02ac19583230616023c24a811b02c61ffc34580bf1a1a0944666898302e2128c2508b55018e076a0b8cce3121a35cc01786650a7a056424887270012059e137818319f9058e055832b0cca0c2c047816309360944672853d02cb34144c38d130a6d058e03380ab065619941918027062e0c2c04784950236338c4868d7312fe058c29e8e2d1a261244393824504de10b45ee416380ce023c24a8ce3122e22ac017869101560c5c25184a103b633a42d0826704ca0aa41ae8075030233320acc6651b61055e02082e4821f2dfc29b406781560c8c013810f0dfa03c401a832b0616023c034867b0d22399421681570c7e11942308dbd0dd61fdc4078807022e32b40d586ff1dea095c47f864d07f622dc385806682af043c33d80ab062e3994191856f08aa10b401386fd01e200d41958327011e046c301881f008e054c0a68b170a7a12840ed81b504ee08945a881af031a203c304410f81560cac191808f092a1ffc08781270199043e191832b0ffe0c5c32189cf021e049e34580be821f008c0348d7d13061c8c0a8842d01b20a1422a89af136227640fb853d00da276a079c61b015b03fc70640ab811e02ac07980ad093600bc0208053092a15fc23880a51776243400b801f1ae622b4673810f1db601d40ea869d02f62a62087c1cd0376009c34e86fd04fe1662056c0ab0a4203cc0478d1b092a046c5b581270a9a05640528bbb003e01340e681bb0b1a043c3c0812505ce) (ReplayFast.packedGroup 6 0x194391859b0b0e25b40a140318c9a0444331802712162dfc01a80cd0b3611943be880b100a012425a80311c8211ba0a5c0b900de03ac22481111a1a365403b802712ee246c491890b120609445bf803500ca1c8c2cd858712da055c1ab842d02870c2c07ac38907e103ae03b8027017225dc085830d0a7e010c03d891b1246242c46681470352186c08780ee817314c429d806f004e01dc3cd87150172042c186804301d600a4071807b1236248c48588f1119a050c0a38161034a03cc30d80f5032a2dfc10b821106ae2dd432a842b02fe0f32075c08f0bd6035e2938556817301bc6668d950a76009c03b879b1a1a01e4128877902a20c7c05c8b7f121a35cc26f808f17fa035c07a85050a0e221c43f84550fc902e66868d95004e1e6c06686430c7204946bd80eb005202e2075c02713da26cc4dd89f10ae60f644f589d508aa186a037c077004e0104075891b1246242c466806f0a7638242a780790296054c0a8815b0a6e36546718603137606ac079415b80ee01040758923119a01bc29d8e090052009c2a7807902a2054c0a580e309a601c430180f303562702037c0eb1236358c4b0890b00ee009c3cd89770d16198c26982810da61fdc4b687810c7e19a4337806f0a62043c01a8537094a093c02c83330f3101be03b802712ee198c0758d6312c2134c34582810da625b433786690f361fdc3c28e4d0f021b34379891b1246233448585370a622dfc037815b0a7e399a0adc5370f36031c18f85df04aa056c156860b110d03ae07582d319cd03ae348802700ee14c44bb853b0cd6365426f8ea680ef01dc0758d051d7503ae075866100ee1c3c4c38e7f0a8214c20abcce30c9a0cf2075c0770a6e010c08580eb092a3c146b882cc81d7010c332810b061e1c3c25f82cb062901de07580770a6103ae187870f04361a2c3ff866102ae03aa059c64d0c6101de332830f0e1e009c0b2816306aa0c544e6835700c60ddc0d580e51b2a14f403b804112463414459898701660f843b04165861e1c3c01382ed060a0d5c16a88e91a0a365429e848b00ee0bf426487f7022e37b20b1c163061e1c3c0138d950a7a0e340b2875d0c6618fc3c487490a6e1f94326817102de246a0b8c491091601dc00484c9019a059c5284165861e1c3c0b287610fee36540b8891b091601dc0bbc4c90ce505c6388853682df242c6968d3108e105966ca838c82c7058c4e888e90cca13f429e81651a0a191406680411b2a12420b2c2ff0a6d058e33285370c9a002c002853d02b3365428d849082af261c0f9863081d71d8429e8530817706940d68d930421029e2a1898481273434222899680f7198c29f8043012901e638a853b0f36046c00e80710a6e1c543cd811b0cc6125c5bf890d1ae6124426f8009011e125c6868111055e059c6bd86390ca2165402d84a480e3198c29d804109a614dc249891b12160dd200ec7150f36046c29b801d00e2125c6738d6312c2248c45981570aa2154c04984e101ce118c0358cb9009a05bc34580790eea19a431980c70e2a1e6c08d84d30cc6029c037807b04aa145444380bb088101be01a830700dd029e063803514062d3407540798e2a1e6c08d877f00f2029a075c79b0e2a18cc334825506020d4c43c83fe80f71bcc381807b0d92095413f82810fee3502049c4970e2a1e6c08d808f012632e431f877f014e1fdc0934093892e1c543cd811b0046011c25286791c3a1dfc053868900f31fdc05f4071892e339c48d890b096a372200ec5370e2a1e6c08d85510aa614ec6868079003a04442cd877f0c06118c2e58e3311b900c668684c9017212f426281c30b69007624b8663005a00740188093015624346b9848b0992023c03884bd098a12942da86931c3901e668687150f36046c3318159005a007401880eb0992023c05c8723094a070c3418e1d00f21a4c34a86110b6903ae24b80ea82b3343438a879b0222166c3bf880502b1012608880650e4638c4231804882b3019430184630e4638c20abc7150f36046c2a9853b02ae056429b815b9c5a00d404784e1020212a40358273013d056633184d30a760104249891b1216043a0abc7150f36046c0ab85370cc6125c716808f099225942454157824a190c0664125849a092c1248239050a177a08dc66b10121dfa075c64d1bf103062648445092e358205bc027016d02e60328d7c816f220c43f82bb08a902ae25a864d08e502562498f290921008633680208123010424a8497009e01b407085910a1614ec048404f892a125c027407b8d9e1b343fb865d0cc2367a03cc5150052144203bc66500821242037c2770449019e17586411a75017e07080b9016e06ac03180fe80731c2c48d8d05121e261c398875d05da2f7a00bc43b0372107a003c05f000e359c14480670a76005c68684d909ba14f429089311c4e032c069852b10cd005e003835d00be132400381fd1ace0a2400b81e712ce348c4b08941050200e418586610ffe0fec38587590f1a010474f8b6a80cf00e418580071ace0a2400b866103fa1ffc02f84c900ce079c4b089410ec21c245bc40678cc21ffc264806712c22de466686410d16264c36940679ac6250426f87610e160b4a01cc0071ace046c70b4017800e359c08d83a7000e359c144805f0cca13242228041002e124c6828987023600e468987268073))))) (q (q (q (ReplayFast.packedGroup 6 0x54047864d096a02fc1fd83710a4e375a05fc6630d16023c26487dd0d6e25446b9807b1dfa32a2059cf130011000604784c90cc61a2c36989610d56358c0598001015502ce047809501823bf2046c08f01821d2a02cc031002a202440687f70d16010433180bf0296125c4b08d631dfa0252018c015011e01f44048805101620343fb8537098614bc454868b0c9618d4299852500b2198c0a589611ac60acc018405996a6118401a80c3194639a200ac07d101220343fb8495002a14dc2978059011a0bbc33188e5024e2d7a046c4c300d209e40804059901201f400a880d0fee2dac003852f098614dc24a803500f6246c478868b0fba02fc0328b750e463a3404e401580fa2024405880d0fee005400487151a360fec3bc87770a62193434580e7092a02cc04680fb00b202fc034825701b1023600380e70a7e129433f8dcf04ba095c011808d139502ce0038495006a02fc03d853f00ca1c8c6e1891b1246027c0c9890b119a12d46c2846e802b125403e8809101a1fdc00a81270dad005624a807d1012203400a80b301fa01043318ce709a6246c7798d2d1b0503f617780e7092a198c47280fc81671254386821b0c9e198c059804109a63a22059c70d043638fc34580b311d100563fb880d10162014404807d0fba1a2c5f3800701ce125405f872302ae01b43d28015097a131427c84c71112057c70681b30e95057e032800708aa09cc142826301b60dc40e9401580da38dc65e81a9085a2184436801482af001c02186630c9e01ec29f891b1d9a23c425a8e9080fb2024406815f00fa0a040208063035a065c3fb880d1012057c03e81ad00c60104140808f0992055c05e4197892a059626982b680fb01f40b2852e82df128c2e24165901205940b7819185fe376c0c7c64f0d1612dc3ee826f0d6d01f60af81651012202c03e8ac90c9e00bc24b8471121a35cc03d407d82be05bc0b28809100a202c406807b1236242c6968e111b6a35340c5852500fa18ec3bb82eb06e2328c2ad407d901a05940b7815f101201ec48d8d2d1c22242c0c5895311e214fc402880b02f60bb417c818f0d1214cc3258b75098e1f7435b8b851796096c53b8bc100fa0e5a0c7cdb508c200ec2ca804b008a35345f3815f02de0594404880d095a33b40c7864902561a2c66c87dd0d6e1e0c07b895d10be01f453b418f999a0824256418b805e3bc20bdcdb50b1e0dc4292855b0d2a328a0afc16f02ca202440687f702f6062c1288d0d0cc6001c17783570e1a086c088864f005e125c778890d1ae636cc47d859705aa0b64185800b055e3bcc248842d0d8a14ec1f981a502bd062e686800706ae153c75b8e3f1262112469681a5085a2c420bdc80909a6010440682810cc605940b7800705de1c343fb815700c6001c1ab869d017a186c02f81a5042e0844215817f02f623cc137838e82f7001c4738d6305aa02541858ca082df202440687f702f605bc12882810082134c0ab869d0c36017c45f4157916625a4331815682df2034404817b0a5e0594775816f105621bc021807b0a7e246c4918d2d119a1ee4386810b05ae0b6c0a382ed06aa06a46d283be82df2034404817b0a5e3bac021807b0a7e248c466816f0313042c3dc416f82de051a0bdc16510121ee4386821b0c9e05c601784b71a0637ea0b7c1a5035206520b2c80d001214dc003880902c714c40adc29500f5055e345814b8502134c369414380da1e9443f41098536111439180d88203344401a8dcc81eb01b421d8da5042503ae084810b06b102e603687d30fae203476b40ad80da06940d380ac814b01b43e987d70f4a223204cc495002e01346d74051996e232c0c0404d8a5e018c04784c900da010477288b1196e0d8c01bc43b1b4a0eec10980e11a1d005e01b8007002e0bbc386821b065e010424a808f0992192c3ee826f0e6625cc4be88ad1a0623e41498cab103610a421383551aa500de003801705de1c3410d832f092a013401b864b0fba1ccc26188a912e6340c40d80f106d21e4c0718069009213d41b785eb0aa238ba026c007002e1c3410d832f092a193c24b806d0a9e05ac2c88bbb0f12073474589731a0619ac078867500a1005e1978495002e02642a7806d092a029401a8d110172007c023804d0b222d443d4830304aa09ec080809a81330cbc2a7816b000e1c3432587d70a5e12dc017821c80ef248c4598cab1775005e24a849700ee14ec04c80070e1a086c020864b002e134c331868b1136124a00bc32f10363bfc149835b06d22d9c21080170dfa13c427a83b30bf603943eb8a7e817334447564077817201da04cc8a90c6a026205cc497000e1c341978495011e00ec264808900921fdc40d866303d23352044c481096a139c471836880ef125c1978041092a20346bb8789009210f4003864b00de22bc454808f09921a8a037c70d121e023c01d848109ca139c74740498c6616da019c00917d900c603d8006801314c403b8027017201bc0758d0d022200246bd86330c72195c328858706620c7c2ca803304aa113407b8705050a09c415f40098a6e02e403780eb089210b41ab814b1a1a365403b802712ee198c345879b0e2a086c326803111fa01245bf84b70336059c1378183122e1aac00488ab11f225542478089071e1acc07082c70d7a018407a4049822234340138977006a) (ReplayFast.packedGroup 6 0x28d45228503106a28fa104c56d03f5081e0b082050c3628f2102c57303f71cec52041bb80da21cc3c68a40807b00f40f680350c9a1a2c33081bb03f6082410241bb83da19343458661092e06ec345864d03da125c10585410e4600d41fd8d1b1d7608cc207840d1ae6036c0148215040a081a10ac1611561082e0038ee1099235d2102c9a112a21bd43fc878f05821f6c42b843301fd07ee0f6864d092e08140fd8206840b1a2c33080070377086c3878891123606ea0fdc54102c2069c10241ed8c9a1a2c33081ed126a08241a641ed896e00bc326868b0cc207b4239890d12fe1fa40038d2b03f507b625b802f0c9a1a2c33081ed1a8d08263f48114840f186c65d819307c90816345866119ba0504464811504361c3c31840398d1614dc385878d0cc200e429b864b0c36001c0dc821b032a0bbc3ee8c490e5d00e601c8536840315043c6891b1a0a0edc4c38d131b4202261858db51c2900e62a0864b0f1a023c264866100f63cb41b38db5007100b61008663011e00bc332852f09b614dc314865d005a009c04486370ca614942ab8077112e0122100c02f1ae600fc10041f59ae600fc67081f5005e080619c809483eb07d410286b683eb018c01f82011ae61a2c103808f092a07d40714207821622b46b9803f099205546fa80f88403189435b862f111507f6386800882d306e40b441fb8a82344a0fbc8110b7507be24a8dd483d3198c03d8ca90f4a14ec01841db803e395a0e3c9171156243445680270082018c34e8085089e097a053c7f700021c2c053409188e211cc24a84b50122372a0bac6650626150c0ba875c838714ec1e440718f3601c46bb41c18c3e0ac20dfc0010631014601f805080eb01d433d41bb83ea34720dbc665099906ce0e080068363192c74d41af9d1a34420b2c04102c902ee0d480ba814f1994053416d852205b2042c0851a21068601f8dee833f198473f419d9b8e001a03cc0790a9d066e00482fa8333261c6828094832f1a4c71e415f83562cd208cc119099d033e06784d082ab00fc65b414b80da38320a1c66b1d4d04be0368210824f3844004411f8002050a07ec2e3075503ee6f4800081ab000409740cf86ae36b2066c9050011030e4b58008818335345de40bf8002356204dc0011b3d0236000877e80fb2054000407780021df2024c00100910086196802080d7000472640598d2a38aa018c0010f01008e0008784802b134c19780410002153c03b878119ce005c3cf400d805e222a000c0230a6e0004013881b0cc600543fb868b0dea192c00682b312aa25840be8cd50d96134c13f80c4801b0034000402380460004013881b092a023c2648663002a1fdc66a828f12c1008e00a8001004e206c01183c50046005400080271036056c0008027065e0724686811102a9008e01180310a9e0004013832f002a206c0208ce709a601da018c0230002009c0184023802a0004013881b0cc6010c0118001004e206c3458001004e206c264808f09a6005414880270dea19340628222804725942474015802a1cfc01184fb09d2023a011c05900d60004013881b011e125400a86f50d1612d440987f70cc6008c032807d0d9625844af8d6312a601ec758853080fb000401380591036005437a84c506d612f4409819d04fe036c0e381bd081601f44928a7b0fd617ec294407d80fa30b40fb8aaa80fb009c21987b280471bd4011406b8002009c40d808f092a1bd440987f71dc2008e0118c5680b30004013881b002a130c32686f50d1612d43fb84c900b201943318cd512be254c4178de70d661f4c3ed826d00d6072468680d5082a102418283bc80d70004013881b002a12d43fb84c90cc633544af8953105e08044b040598002009c40d80151026173a027c51501ce1442018c1c9053d0056000802710361bd434587f70cc600c4365895f12a6013c3268ac70002009c40d80310dea1fdc00a8c57009e125c036849509a6198c34586cb12c2358c02084930a760a6400080271036005440980310dea1fdc62b8495011e138403584d30cc61a2c36589671a46005c7818035013d013e00080271036005401886f50fee315c24a86630d161b2c4b08d6317ca005c03d852e804709fc33186f50d16009c011403184fe0004013881b0cc61bd434588130fee0054011c4d31b3a33543ed806912c2257c6b1895319ce125404784e1095e099c136817d0d6a1ac42348536802b00d4000802710361bd434587f700ca38dc3918eab013a1f6c2198e4f023e14bc29b879111ae0482000c80d10162014404807d006a0054047803100b201940008e370e46181c46d809d085a067c26c8e310226119413b82731c96165402280b300962f9c12a84550e06013c067400180b201f439188090062005404784c9101a1fdc0118001000e086c00486630c9e1c343458d010da5000603e803500b2019440680010352064c04d826d0181008e00081a500fa01640328035101a09fc06a86ef07ea008c686881f0326026c13680be8003202403e84bd00b201940188015011e132401a8805101620343fb800104fe1a2c1fa84c50cc6033402180c304da026c131817f032606341aa842d011a246c4918d6311e2240c4b083f10d92370435382ed0725033603280cd1a1a119406a81c31bad030e03e80c187ea02fe406880900fa00c40598805098a)) (q (ReplayFast.packedGroup 6 0x2a650480550406283403e8027089e1144050801b147a02a451882dd145a0e2c52185cd10ea1f1c5208573098e14c2054c01b147a16f45048055004e1144227807d0706290c43a887710ca290451f8a45068a15cc33885db07c21804515893d044e1dcc19d87968143002418682ef145e28b4050833280fb282402a801b147a001c03e80a9037205440138009145e0c3c000854f148a15cc1ea8a41146621d422787dd148502a60038a0900aa006c5098211042e05fc21580a9004e113c0a283e9061e082a054c01b1412015410b82111aae10ec05481db0fb6290c2ea87f101fa1f1413440a9880a10041fc80a9065d01f65048055003628f451d856700fa355c3a181b91a86085c202840107f202a652287f91df5028611b830880fb001c504801b147a28ec2b3807d0616009c02a88bf011b244c004407d804e28bc18787a50061015600d8a3d00aa07e40f28a331426023403e84030141023600d8a3d03e228340f28a1302e6030402a8007135a05240a88a2f014207541878001148a0f9c51581230191015600d8a3d00aa28240fc81e503e228cc5098a0d018205cc0e98403081602a45224055803628f451d808d00aa02c40af81d080ab006c51e8a1303d604f40d381a9146628bc20083f900a902c603e80b11472032c20d840f0832291405b8a2a819728ec517813b141103062f7808c815317bc050801b147a07e40f88a33141a101c1fe8173145607440548a39016f1b1c4ce40a98196098a050ca2f003628f400381c5141207e40f88a33141a101c1fe8a31058628b41d782631cf201a203ec07d1476006c51e80c1148a02a45178755014200c2054c07d011a030452280b7015228ec00d8a3d061605ac0678007001228242b381f1141a05141cf81a3146229044e687ff0f49051600480c305de0d5c0a241a3875e0ed4516872b1485033e046801b147a057c0e940c1803628f40d1800100fa28ec00d8a3d10ca21ac5218a410ea628bc1a48543000e002419a8a090e5608e40f88a2d08aa0ebc50640b180fa28ec00d8a3d016e02a4058886510d621b452082070aca0f240738474816f006c0678a3c8163291403e808d147602c405b887510ee29043a7802302d6034c5158cd1105902de52280b100fa023451d801b1486030443e8a410e9e00c41a4816b016e034c0198a2b0e560f84516839b14610306522807d011a28ec00d887f040e03043d287ff088a05ae00d8a3d03aa057e0b98a0d03e22822060c01b147a158c2718a34816301f451d801b147a100c517875502d600c42b1887510fa28d4271820680fb023451d801b147a009c058807d148a20c441b883b107e290c5208a3f14660d4415d840307fa117c5178a3107621d5451682c3018101f6013801b147a102c519884b10a6290c51f87c300fa1b62058c01b147a009c0588a450816068a067c1f9141102c651c80271476006c0678a3c811b28ec00d8a3d011a009c05885f50be6291451c80cf907e28cc2018407145e28ac3aa86c71a4d02c600d8a3d011a17ec0138a1303d628cc05885f109ba136c52281a70ff20a7a058ca13003628e42fb8409145602c406d408d811a17c42fa87f5142606ac666815e811b28ec522808d019e284c00d8a3d03ca2822067c74f14821d54517834b019d068e50481f91465033e2a18007039a1ffc19a86fd044e1662046ca3b003628f404680a181421e92046c08d1476006c51e8a410062008c2b280cf0346284c2f98a390376073c04781cb0d7a1b0c51f849b09f2193c111803511b5072e50985f30046050a0ddc5f30396134c0a141a3803628f40f581df07c60fac0d480a9141a28c4515831f055a2712067c023006216b42ce801b147a35dc19281bb142607ac0ef81a70152283421e83f90346033c51841bb8be6106451c8a2b0d8e3482046ca3b003628f404681bb0f3629042b28530840b1e6c00380091aed06ee5228a3b003628f43a78a410f5a02862b38a08811b17d43fa8a1303520024003401b840a023428184eb147e28e400d86bd148a1f0c41585e700f9006e04684eb147213dc51b84a70a0628fc1028209148a1bb42f0801b05361354013892f10e621e44b88a41146619c415386f6803702342818a3f040a171c03680a10bc617a4306860b142608540d38a4102223224342801b0c1d02860dd80a08413081403680011056085452087b503f506ee1028027105621e430d8a45146606ac1e78a131ada28c2050c08d09ee28dc2758503040a171c0368209014214f40dd851714750286000866b1b7a12dc34787c5014239a468884c70a4d082604684eb0a0601b429281bb0002387a046c06d146a023c2f284f109ca08246e58d95092e00ec2408525011a0da40ddc53d0aaa28ea046c6370c660814036802710e6186c0dd806b035602342ab8151142508260368a35011e13c451f82050dea21cc520857514110816102808f09e21394103ca3f14861a9451b401b80da1ed40008a450a8e28fc41e801b06a21c9433e8685141228d4036856b1476145c29c808f09ca3322102ca4309ee140c51b86a5147d07ee5048207000e07ec1028a3d041228ec2f18575146a145c3a38a2d005228e42e384f70a0628dc51f82150fca1f844158d1f148a12dc35e80f11cd108563c788350417000452242079412081451e82070e7629043c785750002) (ReplayFast.packedGroup 6 0x5340a78a5b14ae0f7c53c40739452288450c815307be285a02bc03b08c2041c2748057090200ac29285330c6e01cc1b080a0811b02142648059008201f46f588b1116e009401386fd000e002c00f80010cd61a4437482870106137c24b803b092a135c26d811100aa07f4004826d04de331c046810709d2015c240823f0a6618dc050c1970b6902360ea80e503560af450386a71b7d01f6041807d010a137c02a800703fa0024013861b014222fc137808c8143009401386fd000e002c02c8041003e000433586910dd20a1c13f820d0106021426f84970076125426480090206017c27488b1090222dc04dc65306c20ea2046c61b092a22fc6bc82ef112a0702042c025000e002c02c8041003e038a041c00700160164020801f004a020c26480e28107248c459891b004a001c00580590082007c3358001004e1bf40318deb0c36020c05e869119e1020e4788d2d0012009c0d2819505de0d5c06183d30fba09bc1c8407d804a001c00580590082007c3358001004e1bf4031805503fa002410d80951236248c478889111661a240a186e9099209fc02f8deb017a186c0d28211117e085c0bf82ef06ae10ac3ee8392803f199429e8199003d018633580010239016600580250afa001c4e680270d22045c37e844506c90096331800b000e07f410d8059092e170401240598076198c02a800b000e07f4004821b04a21a2c68182810082134c159889312e63a24458892100be02542b483610e620a741fa4055800e192c004401f80120c3c55d400b8016001c0fe80270436007c2a787a5006214bc1e4830b092a039c046805505a2038a02ac0e700b9007e00580070012192c10d830f0a5e007c02a808d00b2242c6968f11062a09e40808d3101550166003830f011a086c004801f00aa1484295800b123622bc02c8007061e023410d8009003e14bc02a869100161324047805d00c600bc25b82c5122e071c455827f015e38a202cc6910082377c24a808f09b6135c6bf824304d609fc74f405589a61a2c0f38e5112bd007e290852b0a5e1994003830f001600240fe821b003e00944ce81171a1a001c00480271b96111437e80df01b206cc2cc84fb00b235fa012c0090c9607f410d8d030e9a25cc391836107e9007e24a8dcb0d161ffc72889810eb21d843c481c28017007c012806900c2002c0bf80dd00a90186003830b061e3b7a02ac00b0a5e01a46668061096e015402dccef0109015603484b7000e00243258d86801701a46668019004a001c004864b03fa009c10d852f025200bc25b82ed1b6e11cc46987d3121a245c21a8db3115a22ac16b82d500160d5402a826d0d3e0f04449844f0cca1a7400082810149015603484b7005e3334030864b010e0b940708d788037006c51e8a0900aa016c041809b1482028452285db00fa32ec519821707760d0c2078419146228ac1be87c10542290c21b8871120e28fc11786bf100101f600d8a0900aa016c04180a1148a026c520834b00fa28f4418883b107e290c51f8a330d02100c509813514761dc43db873a8143106c20282168137020c02d801b147a026c428883714661014522409b803628f45048573068a020c02d8055197628cc10b84190161020e02d807d1412015400d8a3d145e0cfc0998a130106026c5198219077602840548a410ae61d44522841d016328ac1508909086d02a60418a0900fa28bc0998a13027628ec2f785170ab21602050c01b147a20fc428884b148a290452184170baa1f0c51887ef06f21cf4516409b8106282403e8a2f0266284c02d8055003628f465d843f0876102c1fe8203148a28c45068751106220ec1bf8a41148628fc51686810f6e1cf2041ca0900fa28bc0998a1300b6015400d8a3d000229140418cbb08760ff41018837106228c45068a4114860dfc51687f30e79020e02d8a0900aa01f45178133142606f40968137003626ac10c817f0326018c0418a09003628f40008a45146620fc03e8a2f0266284c09d8a3b0bde026c2b98a410eda1d9428b81be8137282402a801b043203740c9405b80fa016c519809b145e0c4c1ea820a8137006c504805500b6085c10c817300fa026c19b80a106ba28cc51883cb079e28ac52285f503b200cc069870b03de023a050c09b00b628cc03e80a114620f2c1bc8a2b145a089c1a3833a814301f404d83370036282402a805b042e08640b98a33004e0b745168385148617543e384c703f61eb452080a1148a17d407d81d90d22333a050c3d70ffe1d3c5158117147617bc0ec409b80b6282402a801b077601f402d8a33000229141e78a3107ae28ac113812b145a28241a18055003608640138a3d070a290c2ea87c7098e1e6c0fd8a410f2a264449b82a280b7009c03e8a0900aa006c51e89ad135610ac22784510142016c5098211026a04cc09881ad02fe28ec517809b14820d142b980a900021dec52283e307d628c451582dd145a098408b8ced0d16198c1518649012a24f448d877311e222443ca8729072902a650981ad067608a411382a48137009c4358771148a0cec1f582271455016e03e8a0900aa009c22784510142114c4d68203141a02a4517813b062628ec0008d4d0bde29140ce83df07ce28c451580d31472023c0588a43071628b417080c900b608840f187dd013502c60008a4510ea21dc08d86bd147d))) (q (q (ReplayFast.packedGroup 6 0xd844bd84de803b002c00a8009001a001c015871507721e743d0801d002a002c00480e71dfd007600680090016008406382930871005600d80150a5e002c00a8009003a007c24a80e70a6224443ee800705de1934005800d195e1c3c10d84330f163a2c4b9897912fa36cc68484fd11f2345423786a10721007e006800b01e20054004808f09b61e4c149869102320dbc3a5401d801a002407f81b90295005600a801b801a002c0048e62802b005402086650a7a025448d890f0a6e0034034800b0d2200241498267000e1e3430e40158016001c0068caf006a044400480210082199429e802b092e025448d88f105261a44034826704da007400d86fd122207dc0738667018e177c1808441002900760068035022200240c9881d01fe06e407987410e8e084404e878f0fb613dc62d401b8fb610cc1c8839505da05fc094400d80160024014801f00c6009400680e5003a14ba006c01f0082018c012806d0012001c10d81b9003614bc01784b7003a03840978d57042e05fc02d87db08562284453800d11ea0e541648398803b193425b801c804b09bc00580090049007e0058009003e00a2023c53302b9007e029801f008e03940048071003e011c0728053092e01ba00fc0530012015c00f80e500e314dc00b806f801600241b480e309e213d437e84ed0bf6299a00fc05700a60024197800b000e06e429b8bbb002e1f74177853b003e246c26f8efe803f192c003870d00120cbc000890f003e1cbc3c8816880af014c004832f00c6002c24b8b7f02ce24340dc8d73177614ec26f80e280a70024003870f0cca14f4020809512363414485890f130e2dfc00f80530a6e1e343258d8b1a261fdc185835b08423b2421e40479b4a011a029c0410a7a199404a891b12162dfc48780070e1e14dc3ee878d0c963572023c009037210ec02b8a03042500a60e48092804b09b45b3401f80160024149401d805e269200dc009037203d2005c0090016072400e829f0016343400481c900360074003870f0d16086c00f864b1a12009200fc01d0a61006e032801a803b002c6868009039204443ea801d0d16007c0038029092e19346ba4029803a002c5af401f8016002468b401d8222002c686800903921f54004800b03da094200dc7231255005600487af06360d4a005c015092a001c10d800b09360104269805303c23a22005c015092a0024003868b0cc601042698ce71236358c4a989610016007c197801b0a6e00a4326801d006a1a2c37a86cd02720b0407f8a030dc217ec63f400b89a6198c34580090016011c00a849519ce246c4858b7f0d16001c10d8e510a6d002e269800a80af0024107401d803a081202ac041111e339a00ac08f0992198c3458055002a006c2984015802a015404b868b0082198c01a800704361c3c78e8d090a6224844b980950a760f2474b87891a22267c39840558d1601043318015006a002404784c9000e007c197801b0a6e36543268ce71236358c4a9896100aa01e410240558d16132437a86cd02720b0407f84f309ea17ec629401f84361c3c29e8493123639440f98890802b007c004800704360054387868b0a62192c2cb8025921a3c44297401f8012023c264801f0cc601043458025008f006c03840258d16198c004808f0992001c10d853d03da124c2088536803f023c264800b800e198c020800b0d1612ec00dc0410012001c10d80170e1a192c742400b8e1e1fe43c7853d036d0026012801b003e2cfc00f801b004a002c00380090056094200fc01b006a01a402b801f04f2344437f401f804a001c0058041003e038c00d80070012002c012802b00360444467804700ae00942b78069000e002c020801f006a009c07884db09861274277809f013a09dc0c68ea10e36015202bc01b00d2023c02b827907ea0166274810080af001c012801b001600240158025003615bc003800b0082007c1068027018e22a431b8d5500ab1e9c18f811a805706c41e8836080370094003800b00b2010400f866b0002009c37e806300120214264801b0c3600ac45f8d7905de0d5c13786910dd209fc1b0897312fa36cc45688f9018602f41e983908057021427784e90036040c08284c9004a001c00580590082007c3358001004e1bf40048691041a1ba413f805f11621aac45b818b0076026c240401b804a021426b84db0992001c00580590082007c3358001004e1bf40888009003637ac27788b10d5622dc0c586911276015a00dc05901ca06ac0398027004a1bf4020811100aa002c00381fd0012132426d8deb11621aac45b818b08c200ec00d84e309d601f40bc806f005501f65128a1f14461a942b2872c80df01cc29d800700160164020801f022201540fe8009029a075401881730f1227da00dc00700b201042648deb115e009401386fd0016007c000866b0d221ba4143800911621aac0c5803b08c222b446f84db01ca06ac039853b0222015400d825704b200ac03e814d03aa00c402481730f121e9c037812908aa0eb203eca29143a28642b1856b079e07fa00dc0e50356002400d826f198e075415e8a1d0d36121c159407381060094003800b00b2010400f866b0002009c37e81110012021426484db09ae137c24a849708c200ec34886e9050e01f46f581ab01ca22c445b805700e6023400d40738222095c12c802b00e6) (ReplayFast.packedGroup 6 0x323a015c0090f1236d46a6873505da0ba41b9817a8053002400380010a7e36d43ee826f1a9a004401380290056162c440887f0856186c0c1893880570024003849d092a00ec2308db50b2a012c0228011004e008c299802b007217e4076861a807300240008d4d0022009c43f8511098e03dc1b98e48805700046668011004e13ac068887f03ba09aa014c009000e00ec047848109ba14942ab806a803f061400340118012001c008801f1b5e042c2bb8009000e004400f8daf02161e1c00480071dfe13241b48daf021601a401a8d950a7e03a449188cd088a00a40d081928053139c27a809c802300246d780070022007c78940218d16005e00b80068023001c08580210a62001c021801f0e4614dc32680350a7e01ec48d892312a62334160801109ba039c06b80090f360a444cd8031004619bc334831d0a1e177a010c0210a6100960a3861b01dd00860048007003e14dc326810b006a00843cd807b1236248c4a988cd05823a7407f4021800e000400f80690a6e193401a853f00f6246c4918953119a06840c980ff013a0b0439f836b1bb1007e0048daf003e0bbc469801900120004348829306da3bfc1b4803b0cd6364437e84d709da136c24087f3008e18dc773401f8a62001c00c810b0436365429b801d8012001c00080430cd62dfc017890d1ae6222c074806302ed006610d80130e1a192c00c8d0312a2063c2974019800e004c386868b0c96086c00bc663113601ea009c00904de1a2c009806d051a1e7c29b864d002e043400a4017851e255200ac0010d6e1acc3e989188027001c0ad85368023001c148813f01b500060008009800e010c2a18665012a248c46680090022004c00a8b3f1e16399200ac0070026004402185430cca02546828987033e1c2c01940138012004473180070022002402185430cca025448d868b003234e410d8b6a8023001c00880270026010c2a18665012a34144c38015014e005c00dc1170dfa020200bc0070086150c332809512462334008891d001e00140d680150e1605d43c483131a0a261c68980131236192c013890b0dfa02442974015800e010c2a18665012a246c6968011019a36d41898009124623340cd881d0352005c0a04013800e010c2a18665012a00446828987033e188c38585370026001429880070086150c33281588027001c18980270012010c2a18665012a248c4668ec7028e064c30d80ba8023001c00480430a86199404a891b1a5a004400a870b16de042c1888012802b001c0088cdd002a045200bc1610a61005600380090086150c3328095123634b4085870f002732bc16d4011800e002401a80430a86199404a891b12a6248434580110e46004c32587dd0402048478e806d0a5e1bcc0c38eb9009d004e29b803d0a610046003868b0012010c2a18665012a248c46688b31236248426980150c96080469c8f1d015a004c0088db506ce02f40a3827f0616019a00ac0070d16010c2a18665012a248429b81150c9a3c72004c0070086150c3328095123634b40048d2b002a005c00d80330e1627940858ebc8037001c00b8015001234ac02185430cca025449188cd1166246c4858f0b003a0b14047852f099205541d14017802a002425580070086150c3328095002a00246958d05130e005c43181150c7a1904384875d0f161bf40fb4017800e010c2a18665012a005414980091246233455b8f1706b61fdc0d281a71bc9005600380090086150c3328095123634b4490868b002e005400c864b1e3a05b432088628033001c34580430a86199404a89211a8e07cc78e4015800e005c00480430a86199404a8d6312c2248c459806309a6055448a861b006d002600380430a86199404a891b002a005c3488009022e009c6828987121611146e586fd0dd60aac16286ed0cce12943fb8d8c802f001c02185430cca02546828987033e1c2c0b18536802b002400a8ea9000e010c2a18665012a246c6968f30802b001c02185430cca025448d8953002a04540c782010a5d0056003868b00290026003826f0086150c33280951246233448d88a31216002400b8019062624740028181003a0b1404783a30076006a00ec0070086150c33280951a0a261c48d890b1a26043a00cc007002e002402185430cca02541b383fb04023b6c00c801b800e19940218543012a246c49188b312160b1404784c902aa01d42974017800e018c02185430cca0254491891b1a5a140424c802f1a3d002600380430a86199404a8d6312c2246c485868b09a6079c00b8115001208041624017800e005602185430cca0254490891b04363c7472881f2801701a402e4009811e132400480150a5e001c137806d00c612dc017800b00a2021c0458cbb01c205fc10c4015800e023c264803f0a8207b401c81a702aa22c445788c7076e3c5c0448a04801b001c0d6803f0386051a005c0071156256c45087dd04de07d2004c00700c61984385803f0f1624543fc896112ce257c4a08d2312a60a0c3ac882f02fa04f403f80b4800f00340058009000e34340328108800f006c00580150cd60024197800d000e32bc00b87430a9e075c219803101aa02fc3ed87890e1a192c17786410e5e25f447c8391052601a47494017803a00540048537002e007c005800906d213b477f401f801a14dc004832f000e023c45480490a76)) (q (ReplayFast.packedGroup 5 0x18c6d1821b01d600fc0178ee51dfe227445884c91246055401b806d092e03a2002c0030012001c6d18005001e004624d804d0a6d003e0048003000a00366d1821b0a6e1c343258020800b000c004800700c6368c10d80eb007e00bc002805501320b4a002c007111e01ea001c009000600440028027022e3622002c00d0a5e000400480070022009c00186fd035a19ac34886e9050e14fc0028d950fba003c5f380f9085a073c22a8b170b162c7a007c00700220d5c38683ee801b0024001806100020024007806d0022009c3d280030dfa221c335869101c61ba40738287001a2f9c22a80f8801b00240038011004e1e940858127061a23ac694800c801f125c002c0010012001c008802700061bf429f81ad007e19ac34880e30dd2132426f827f1236248c69688b3119a049c05e80f9001e3a72001c007001200440098035000614bc26185370fba00140328b750e46027403d891b1a5a23c409381ae800b001c00480030026130c29b87dd0a5e00d4008803f050201ec269891b124634b447888b300d2049c02f8cd31c9e06ba001c0070012001400a84a100523534001816f0cc6004401387a50086004c0188009002a125401480250006004c391864d121623c44ca8e90802b023c0038009099200a40128005000605bc00987230c9a1a2c00880270f4a010c03680650046246c47889531d221314273811f098e0dcc3498269096a09b400a4023800e00246a68663012a07a429d832900ee01ac0118669005500c648d80950a7600c403b806b00460ca4015c00917ce00d409285df036a164c30b81e28053001c00880130165009629880058012000c0098011092e193439180050056055a002c007004e066c6e080430a7e01ec48d8923121623344ba80051b0a0092001c0070026004401f8281035a1a2c326803900da198c2698029092a039c67381651246358c00188b312c216fc02f86cd096a1bcc2884029800e00242698663004e1e943458281007e023c1e4853b0a9602542e789231ac622cc4b080288073001c3268011035a0a04331853f092e134c6fc800302c900ae0038011061a244a014c3c30d990066003800909a6009c4638d6319ce07a424a830b0019004e00c852f0322004a00cc0070012000400c8db500261f74325868b04de35340088027126a01ec230803b1236248c6b988f112a622cc49986b70d6212d4379801f008a165402580290f4600ac2c5877112ba0b9c0c181b50c36114c442402b800e000400c80130d1624d403d891b11e235cc499864b04de1f744a986b7096a1ac43798011124622cc00f8029121e14fc015859d0b5613742638c7d0d7a) (q (ReplayFast.packedGroup 4 0x4c292871c801f023c0078015800e193c008821b0e1a05c2003c007000600ca006c027000f001400187b30006001425580070a5e000c0048005000e198c3458da3096e193400680b90566255414880c50d6d00362988007800a000c36b8003000a12ac0018009000e0032009c68b0436192c3868016800f002400180071b46086c075849702b60072002c003002a00040018009000e001400980270f4a01b403180190dfa047c443844d0742007c25084a309360b142c9802f0a02245a00fc001000600240038013000a009c00c86fd023e1e94036888707420ec422787e70fc6018c01f808f0992136c26b8deb022622c42c788c71dca0fda00cc0070012000c002802700261e9400f88b103120062009c00300260056007800a80270024002802700c6004c37e80e3000e132429f80090002001c33581ad007e1a4400886e91cce09fc6ad4013800e018c00281ad0502004c24a81648027001c002828100c606b401f808f099202f44588d6300f5004600480030f710016001800500160014007c00307ea09e40348058800b000c00480071b46003c00880030012001c00280151b46004c38680e306d21bf4276802d1ad1005600480030002001c29f80631b46086c075803f0aba2324051835b05261092009c537001f00240018007000a) (ReplayFast.packedGroup 1 0x60014000800d0035000e0018009000e126c07380150015001e0088013000d0026007852f000a001c0018009001e023c29984dd09b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529932 : (runProg 6 (evenMask 217) (s529932,get4 s529932 0) p529932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h10 h21 h35 h40 h54 h76 h106
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u118 := (R u54 Z2734 54)
  have u74 := (R Z5875 u10 10)
  have u85 := (R Z5878 u21 21)
  have u104 := (R Z5884 u40 40)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3235,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z805,Z4720,Z805,Z805⟩,⟨Z1584,Z5674,Z1584,Z1584⟩,Z2458⟩,⟨⟨Z267,Z3312,Z267,Z267⟩,⟨Z1149,Z4897,Z1149,Z1149⟩,⟨Z1761,Z5832,Z1761,Z1761⟩,(R u84 Z2672 84)⟩,⟨⟨(R u104 Z395 104),Z3610,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u74 Z1330 74),Z5239,(R u74 Z1330 74),(R u74 Z1330 74)⟩,(R u104 Z2072 104),(R u104 Z2876 104)⟩,⟨⟨Z673,Z3852,Z673,Z673⟩,⟨Z1508,Z5395,Z1508,Z1508⟩,(R u106 Z2271 106),Z3048⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),Z4778,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1601,Z5729,Z1601,Z1601⟩,(R u49 Z2491 49)⟩,⟨⟨Z297,Z3372,Z297,Z297⟩,⟨(R u20 Z1187 20),(R Z4965 u76 76),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u104 Z1861 104),Z5873,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u54 Z2744 54)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z3649,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1378,Z5267,Z1378,Z1378⟩,(R u106 (R u74 Z2166 74) 106),(R u113 Z2939 113)⟩,⟨⟨(R u74 Z716 74),Z3887,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1530,Z5458,Z1530,Z1530⟩,(R u109 Z2315 109),Z3082⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3275,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1012 84),Z4796,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1639,Z5755,Z1639,Z1639⟩,(R u113 Z2515 113)⟩,⟨⟨Z331,Z3399,Z331,Z331⟩,⟨Z1235,(R Z5052 u76 76),Z1235,Z1235⟩,(R u104 Z1961 104),Z2797⟩,⟨⟨Z535,Z3762,Z535,Z535⟩,⟨(R u20 Z1408 20),Z5308,(R u20 Z1408 20),(R u20 Z1408 20)⟩,Z2199,(R u106 Z2988 106)⟩,⟨⟨Z760,Z4224,Z760,Z760⟩,⟨Z1550,Z5497,Z1550,Z1550⟩,(R u45 Z2339 45),(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z194,Z3292,Z194,Z194⟩,⟨(R u85 Z1064 85),Z4855,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5792,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2586 49)⟩,⟨⟨Z353,Z3473,Z353,Z353⟩,⟨Z1267,Z5164,Z1267,Z1267⟩,(R Z2029 u99 99),Z2828⟩,⟨⟨Z572,Z3821,Z572,Z572⟩,⟨Z1480,Z5361,Z1480,Z1480⟩,Z2242,Z3025⟩,⟨⟨Z782,Z4548,Z782,Z782⟩,⟨Z1568,Z5621,Z1568,Z1568⟩,(R u45 Z2396 45),Z3185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3242,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z812,(R Z4735 u76 76),Z812,Z812⟩,⟨Z1588,Z5699,Z1588,Z1588⟩,(R u104 Z2466 104)⟩,⟨⟨Z271,Z3316,Z271,Z271⟩,⟨Z1165,Z4901,Z1165,Z1165⟩,⟨(R u35 Z1782 35),Z5858,(R u35 Z1782 35),(R u35 Z1782 35)⟩,Z2681⟩,⟨⟨Z406,Z3618,Z406,Z406⟩,⟨Z1336,Z5249,Z1336,Z1336⟩,(R u104 Z2076 104),Z2893⟩,⟨⟨(R Z694 u10 10),Z3856,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1518,Z5408,Z1518,Z1518⟩,(R u106 Z2279 106),Z3052⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3262,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z968 84),Z4783,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1605,Z5741,Z1605,Z1605⟩,(R u49 Z2496 49)⟩,⟨⟨Z304,Z3378,Z304,Z304⟩,⟨(R u20 Z1201 20),(R Z5006 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u109 Z1899 109),Z5879,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u54 Z2750 54)⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z3677,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,(R u106 Z2174 106),Z2953⟩,⟨⟨Z730,Z3894,Z730,Z730⟩,⟨Z1535,Z5462,Z1535,Z1535⟩,(R u109 Z2319 109),Z3086⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3279,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1016 84),Z4808,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1645,Z5763,Z1645,Z1645⟩,Z2522⟩,⟨⟨Z340,Z3427,Z340,Z340⟩,⟨Z1241,Z5085,Z1241,Z1241⟩,Z1977,Z2808⟩,⟨⟨Z551,Z3767,Z551,Z551⟩,⟨(R u84 Z1425 84),Z5325,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2219,Z2994⟩,⟨⟨Z767,Z4328,Z767,Z767⟩,⟨Z1554,Z5505,Z1554,Z1554⟩,(R u109 Z2359 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3296,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4871,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1724,Z5806,Z1724,Z1724⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z377 u40 40),Z3559,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1286 u81 81),Z5203,(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u104 Z2060 104),Z2835⟩,⟨⟨(R Z589 u10 10),Z3825,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1485,Z5367,Z1485,Z1485⟩,Z2250,Z3031⟩,⟨⟨Z786,Z4568,Z786,Z786⟩,⟨Z1572,Z5648,Z1572,Z1572⟩,(R u109 Z2412 109),Z3203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3246,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z825 u76 76),Z4767,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1592,Z5709,Z1592,Z1592⟩,(R u104 Z2475 104)⟩,⟨⟨Z281,Z3320,Z281,Z281⟩,⟨(R u85 Z1169 85),(R Z4926 u76 76),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5863,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3635,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1357,Z5258,Z1357,Z1357⟩,(R u104 Z2080 104),(R u49 Z2911 49)⟩,⟨⟨Z705,Z3863,Z705,Z705⟩,⟨Z1522,Z5412,Z1522,Z1522⟩,(R Z2293 u76 76),Z3064⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3267,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1001 20),Z4787,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1616,Z5745,Z1616,Z1616⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨Z320,Z3385,Z320,Z320⟩,⟨(R u84 Z1215 84),(R Z5015 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u109 Z1912 109),Z5885,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u54 Z2756 54)⟩,⟨⟨Z517,Z3716,Z517,Z517⟩,⟨Z1387,Z5283,Z1387,Z1387⟩,(R u106 (R u74 Z2178 74) 106),(R Z2970 u42 42)⟩,⟨⟨Z751,(R Z4080 u76 76),Z751,Z751⟩,⟨Z1539,Z5473,Z1539,Z1539⟩,(R u109 Z2325 109),Z3095⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3283,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1020 84),Z4816,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1651,Z5778,Z1651,Z1651⟩,(R u113 Z2550 113)⟩,⟨⟨Z345,Z3433,Z345,Z345⟩,⟨Z1254,Z5105,Z1254,Z1254⟩,(R u35 Z1995 35),Z2812⟩,⟨⟨Z557,Z3810,Z557,Z557⟩,⟨(R u84 Z1438 84),Z5337,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2231,Z3006⟩,⟨⟨Z772,Z4476,Z772,Z772⟩,⟨Z1558,Z5541,Z1558,Z1558⟩,(R u109 Z2363 109),Z3153⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3301,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1104 85),Z4875,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1736 u33 33) u42 42),Z5812,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u20 Z2646 20)⟩,⟨⟨(R u104 Z383 104),Z3599,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u74 Z1317 74),Z5211,(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R u104 Z2064 104),Z2839⟩,⟨⟨(R u45 Z628 45),Z3831,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u85 Z1490 85),Z5371,(R u85 Z1490 85),(R u85 Z1490 85)⟩,Z2260,Z3035⟩,⟨⟨Z790,Z4588,Z790,Z790⟩,⟨Z1576,Z5657,Z1576,Z1576⟩,(R u109 Z2422 109),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z829 u76 76),Z4772,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1596,Z5716,Z1596,Z1596⟩,Z2480⟩,⟨⟨Z289,Z3324,Z289,Z289⟩,⟨Z1174,(R Z4950 u76 76),Z1174,Z1174⟩,⟨(R Z1844 u40 40),Z5869,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u54 Z2737 54)⟩,⟨⟨(R u65 Z443 65),Z3642,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1371,Z5263,Z1371,Z1371⟩,(R u109 (R u106 Z2115 106) 109),(R u113 Z2930 113)⟩,⟨⟨Z711,Z3875,Z711,Z711⟩,⟨Z1526,Z5416,Z1526,Z1526⟩,(R u45 Z2310 45),Z3078⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3271,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1008 84),Z4791,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1634,Z5749,Z1634,Z1634⟩,(R u113 Z2509 113)⟩,⟨⟨Z324,Z3392,Z324,Z324⟩,⟨(R u84 Z1225 84),(R Z5044 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1946 u40 40),Z5890,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u54 Z2760 54)⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,(R u106 Z2183 106),Z2983⟩,⟨⟨Z756,Z4212,Z756,Z756⟩,⟨Z1546,Z5483,Z1546,Z1546⟩,(R u45 Z2331 45),Z3101⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3287,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u85 Z1052 85),Z4834,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1655,Z5785,Z1655,Z1655⟩,(R u113 Z2558 113)⟩,⟨⟨Z349,Z3452,Z349,Z349⟩,⟨Z1260,Z5146,Z1260,Z1260⟩,(R u104 Z2007 104),Z2821⟩,⟨⟨(R Z561 u76 76),Z3816,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1474,Z5350,Z1474,Z1474⟩,Z2238,Z3021⟩,⟨⟨Z776,Z4532,Z776,Z776⟩,⟨Z1563,Z5606,Z1563,Z1563⟩,(R u45 Z2384 45),Z3171⟩⟩,⟨⟨⟨Z260,Z3306,Z260,Z260⟩,⟨(R u85 Z1110 85),Z4893,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u106 Z1752 106),Z5816,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u84 Z2664 84)⟩,⟨⟨Z390,Z3604,Z390,Z390⟩,⟨(R u74 Z1322 74),Z5219,(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R u104 Z2068 104),Z2871⟩,⟨⟨(R u109 Z659 109),Z3847,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1501,Z5380,Z1501,Z1501⟩,(R Z2264 u42 42),Z3044⟩,⟨⟨Z796,Z4641,Z796,Z796⟩,⟨Z1580,Z5662,Z1580,Z1580⟩,Z2435,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z806,Z4721,Z806,Z806⟩,⟨Z1585,Z5676,Z1585,Z1585⟩,(R Z2459 u40 40)⟩,⟨⟨Z268,Z3313,Z268,Z268⟩,⟨(R u85 Z1157 85),Z4898,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u35 Z1770 35),Z5834,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u104 Z397 104),Z3612,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u74 Z1331 74),Z5241,(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R u104 Z2073 104),(R u104 Z2883 104)⟩,⟨⟨Z685,Z3853,Z685,Z685⟩,⟨Z1510,Z5404,Z1510,Z1510⟩,Z2273,Z3049⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3259,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z924 84),Z4779,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1602,Z5730,Z1602,Z1602⟩,(R u49 Z2492 49)⟩,⟨⟨Z298,Z3373,Z298,Z298⟩,⟨(R u20 Z1188 20),(R Z4980 u76 76),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u104 Z1862 104),Z5874,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u54 Z2746 54)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z3651,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1379,Z5268,Z1379,Z1379⟩,(R u106 Z2170 106),Z2942⟩,⟨⟨Z721,Z3888,Z721,Z721⟩,⟨Z1531,Z5459,Z1531,Z1531⟩,(R u109 Z2316 109),Z3083⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3276,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z1013 84),Z4797,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1641,Z5756,Z1641,Z1641⟩,(R u113 Z2516 113)⟩,⟨⟨Z333,Z3422,Z333,Z333⟩,⟨Z1236,(R Z5053 u76 76),Z1236,Z1236⟩,(R u104 Z1963 104),Z2801⟩,⟨⟨Z536,Z3763,Z536,Z536⟩,⟨(R u20 Z1411 20),Z5309,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u35 Z2209 35),(R u106 Z2989 106)⟩,⟨⟨Z761,Z4269,Z761,Z761⟩,⟨Z1551,Z5499,Z1551,Z1551⟩,(R u109 (R u106 Z2356 106) 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3293,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4857,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5802,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨Z354,Z3553,Z354,Z354⟩,⟨(R Z1282 u81 81),Z5182,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u104 Z2057 104),Z2830⟩,⟨⟨(R Z586 u10 10),Z3822,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u85 Z1481 85),Z5363,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2247,Z3026⟩,⟨⟨Z783,Z4552,Z783,Z783⟩,⟨Z1569,Z5630,Z1569,Z1569⟩,(R u109 Z2409 109),Z3188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3243,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,(R Z4747 u76 76),Z813,Z813⟩,⟨Z1589,Z5703,Z1589,Z1589⟩,(R u104 Z2469 104)⟩,⟨⟨Z272,Z3317,Z272,Z272⟩,⟨(R u85 Z1166 85),Z4902,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5859,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u54 (R u49 Z2682 49) 54)⟩,⟨⟨(R u1 Z420 1),Z3620,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,Z5253,Z1341,Z1341⟩,(R u104 Z2077 104),(R u49 Z2895 49)⟩,⟨⟨(R u74 Z698 74),Z3857,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1519,Z5409,Z1519,Z1519⟩,(R u106 Z2280 106),Z3053⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3263,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z970 84),Z4784,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1606,Z5742,Z1606,Z1606⟩,(R u49 Z2498 49)⟩,⟨⟨Z308,Z3380,Z308,Z308⟩,⟨(R u84 Z1209 84),(R Z5008 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u109 Z1905 109),Z5880,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u54 Z2751 54)⟩,⟨⟨Z512,Z3680,Z512,Z512⟩,⟨Z1383,Z5280,Z1383,Z1383⟩,(R u106 (R u74 Z2175 74) 106),Z2959⟩,⟨⟨Z732,Z3985,Z732,Z732⟩,⟨Z1536,Z5463,Z1536,Z1536⟩,(R u109 Z2320 109),Z3088⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1017 84),Z4809,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1646,Z5766,Z1646,Z1646⟩,(R u54 (R u49 Z2527 49) 54)⟩,⟨⟨Z341,Z3428,Z341,Z341⟩,⟨Z1242,Z5087,Z1242,Z1242⟩,(R u35 Z1989 35),Z2809⟩,⟨⟨Z554,Z3769,Z554,Z554⟩,⟨(R u84 Z1429 84),Z5326,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2221,Z2999⟩,⟨⟨Z768,Z4348,Z768,Z768⟩,⟨Z1555,Z5506,Z1555,Z1555⟩,(R u109 (R u106 Z2360 106) 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3297,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4872,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨(R (R Z1733 u33 33) u42 42),Z5807,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z378 u40 40),Z3560,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1287 u81 81),Z5205,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u104 Z2061 104),Z2836⟩,⟨⟨Z590,Z3826,Z590,Z590⟩,⟨Z1486,Z5368,Z1486,Z1486⟩,Z2251,Z3032⟩,⟨⟨Z787,Z4572,Z787,Z787⟩,⟨Z1573,Z5649,Z1573,Z1573⟩,(R u109 Z2419 109),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3247,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z826 u76 76),Z4768,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1593,Z5711,Z1593,Z1593⟩,(R u104 Z2476 104)⟩,⟨⟨Z286,Z3321,Z286,Z286⟩,⟨(R u85 Z1170 85),(R Z4933 u76 76),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5864,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3637,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,(R u104 Z2081 104),(R u49 Z2913 49)⟩,⟨⟨(R u74 Z708 74),Z3866,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1523,Z5413,Z1523,Z1523⟩,(R u45 Z2297 45),Z3073⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3268,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z1002 20),Z4788,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1622,Z5746,Z1622,Z1622⟩,(R u113 Z2506 113)⟩,⟨⟨Z321,Z3386,Z321,Z321⟩,⟨(R u84 Z1219 84),(R Z5018 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1920,Z5887,Z1920,Z1920⟩,(R u54 Z2757 54)⟩,⟨⟨Z518,Z3725,Z518,Z518⟩,⟨Z1388,Z5284,Z1388,Z1388⟩,(R u106 (R u74 Z2180 74) 106),(R Z2971 u42 42)⟩,⟨⟨Z752,(R Z4084 u76 76),Z752,Z752⟩,⟨Z1541,Z5475,Z1541,Z1541⟩,(R u109 Z2327 109),Z3097⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3284,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z1021 84),Z4817,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1652,Z5779,Z1652,Z1652⟩,(R u113 Z2551 113)⟩,⟨⟨Z346,Z3434,Z346,Z346⟩,⟨Z1256,Z5127,Z1256,Z1256⟩,(R u35 Z1996 35),Z2813⟩,⟨⟨Z558,Z3811,Z558,Z558⟩,⟨(R Z1443 u76 76),Z5341,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2234,Z3009⟩,⟨⟨Z773,Z4505,Z773,Z773⟩,⟨Z1559,Z5543,Z1559,Z1559⟩,(R u109 Z2364 109),Z3158⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3302,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1105 85),Z4879,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5813,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u20 Z2647 20)⟩,⟨⟨(R u104 Z386 104),Z3601,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1318,Z5214,Z1318,Z1318⟩,(R u104 Z2065 104),Z2840⟩,⟨⟨(R u109 Z648 109),Z3842,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u85 Z1491 85),Z5372,(R u85 Z1491 85),(R u85 Z1491 85)⟩,Z2261,Z3037⟩,⟨⟨Z792,Z4616,Z792,Z792⟩,⟨Z1577,Z5658,Z1577,Z1577⟩,(R u109 Z2423 109),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3255,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4773,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1598,Z5721,Z1598,Z1598⟩,(R u104 Z2481 104)⟩,⟨⟨Z294,Z3326,Z294,Z294⟩,⟨Z1175,(R Z4955 u76 76),Z1175,Z1175⟩,⟨(R u104 Z1855 104),Z5870,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u54 Z2738 54)⟩,⟨⟨(R u65 Z446 65),Z3644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1373,Z5264,Z1373,Z1373⟩,(R u109 (R u106 Z2116 106) 109),(R u113 Z2933 113)⟩,⟨⟨Z713,Z3880,Z713,Z713⟩,⟨Z1527,Z5417,Z1527,Z1527⟩,(R u45 Z2312 45),Z3079⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3272,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1009 84),Z4793,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1635,Z5750,Z1635,Z1635⟩,(R u113 Z2511 113)⟩,⟨⟨Z325,Z3393,Z325,Z325⟩,⟨(R u84 Z1226 84),(R Z5045 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u104 Z1951 104),Z2787⟩,⟨⟨Z522,Z3758,Z522,Z522⟩,⟨Z1392,Z5300,Z1392,Z1392⟩,Z2189,(R u106 Z2984 106)⟩,⟨⟨Z757,Z4216,Z757,Z757⟩,⟨Z1547,Z5484,Z1547,Z1547⟩,(R u45 Z2332 45),Z3102⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3289,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u85 Z1053 85),Z4843,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1656,Z5786,Z1656,Z1656⟩,(R Z2574 u118 118)⟩,⟨⟨Z350,Z3456,Z350,Z350⟩,⟨Z1261,Z5147,Z1261,Z1261⟩,(R u104 Z2011 104),Z2822⟩,⟨⟨(R Z562 u76 76),Z3817,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u85 Z1475 85),Z5352,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R Z2239 u99 99),Z3022⟩,⟨⟨Z777,Z4536,Z777,Z777⟩,⟨Z1564,Z5607,Z1564,Z1564⟩,(R u45 Z2385 45),(R u54 Z3173 54)⟩⟩,⟨⟨⟨Z261,Z3307,Z261,Z261⟩,⟨Z1116,Z4894,Z1116,Z1116⟩,⟨(R u106 Z1753 106),Z5825,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u104 Z392 104),Z3606,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u74 Z1324 74),Z5220,(R u74 Z1324 74),(R u74 Z1324 74)⟩,(R u104 Z2069 104),(R u104 Z2872 104)⟩,⟨⟨(R u109 Z660 109),Z3848,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,Z5386,Z1503,Z1503⟩,(R Z2266 u42 42),Z3045⟩,⟨⟨Z798,Z4648,Z798,Z798⟩,⟨Z1581,Z5664,Z1581,Z1581⟩,Z2454,Z3218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3238,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z4724,Z807,Z807⟩,⟨Z1586,Z5679,Z1586,Z1586⟩,(R Z2460 u40 40)⟩,⟨⟨Z269,Z3314,Z269,Z269⟩,⟨(R u85 Z1158 85),Z4899,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u35 Z1771 35),Z5855,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u104 Z399 104),Z3613,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u74 Z1333 74),Z5243,(R u74 Z1333 74),(R u74 Z1333 74)⟩,(R u104 Z2074 104),(R u104 Z2886 104)⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,⟨Z1513,Z5406,Z1513,Z1513⟩,Z2274,Z3050⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z934 u81 81),Z4780,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1603,Z5731,Z1603,Z1603⟩,(R u49 Z2494 49)⟩,⟨⟨Z299,Z3375,Z299,Z299⟩,⟨(R u20 Z1189 20),(R Z4990 u76 76),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z1868 u99 99),Z5876,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u54 Z2748 54)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z3654,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,(R u106 (R u74 Z2171 74) 106),Z2946⟩,⟨⟨Z724,Z3889,Z724,Z724⟩,⟨Z1533,Z5460,Z1533,Z1533⟩,(R u109 Z2317 109),Z3084⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3277,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1014 84),Z4798,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1642,Z5760,Z1642,Z1642⟩,(R u113 Z2518 113)⟩,⟨⟨Z334,Z3424,Z334,Z334⟩,⟨Z1238,Z5062,Z1238,Z1238⟩,(R u104 Z1965 104),Z2803⟩,⟨⟨Z537,Z3764,Z537,Z537⟩,⟨(R u20 Z1414 20),Z5316,(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2212,Z2990⟩,⟨⟨Z762,Z4272,Z762,Z762⟩,⟨Z1552,Z5502,Z1552,Z1552⟩,(R u109 Z2357 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3294,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4858,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5803,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨Z355,Z3555,Z355,Z355⟩,⟨(R Z1283 u81 81),Z5189,(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u104 Z2058 104),Z2833⟩,⟨⟨(R Z587 u10 10),Z3823,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u85 Z1482 85),Z5364,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2248,Z3028⟩,⟨⟨Z784,Z4556,Z784,Z784⟩,⟨Z1570,Z5639,Z1570,Z1570⟩,(R u109 Z2410 109),Z3197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3244,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z819,Z4752,Z819,Z819⟩,⟨Z1590,Z5707,Z1590,Z1590⟩,(R u104 Z2470 104)⟩,⟨⟨Z273,Z3318,Z273,Z273⟩,⟨(R u85 Z1167 85),Z4903,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5860,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z423 1),Z3632,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1353,Z5255,Z1353,Z1353⟩,(R u104 Z2078 104),(R u49 Z2902 49)⟩,⟨⟨(R u74 Z702 74),Z3860,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1520,Z5410,Z1520,Z1520⟩,(R u106 Z2282 106),Z3055⟩⟩,⟨⟨⟨Z35,Z3264,Z35,Z35⟩,⟨(R Z988 u81 81),Z4785,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1609,Z5743,Z1609,Z1609⟩,(R u49 Z2499 49)⟩,⟨⟨Z309,Z3382,Z309,Z309⟩,⟨(R u84 Z1213 84),(R Z5010 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u109 Z1906 109),Z5881,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u54 Z2754 54)⟩,⟨⟨Z515,Z3684,Z515,Z515⟩,⟨Z1384,Z5281,Z1384,Z1384⟩,(R u106 Z2176 106),(R Z2967 u42 42)⟩,⟨⟨Z741,Z3988,Z741,Z741⟩,⟨Z1537,Z5465,Z1537,Z1537⟩,(R u109 Z2321 109),Z3090⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3281,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),Z4810,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1647,Z5775,Z1647,Z1647⟩,(R u54 (R u49 Z2528 49) 54)⟩,⟨⟨Z343,Z3430,Z343,Z343⟩,⟨Z1248,Z5098,Z1248,Z1248⟩,(R u35 Z1990 35),Z2810⟩,⟨⟨Z555,Z3771,Z555,Z555⟩,⟨(R u84 Z1431 84),Z5329,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2222,Z3003⟩,⟨⟨Z769,Z4432,Z769,Z769⟩,⟨Z1556,Z5508,Z1556,Z1556⟩,(R u109 (R u106 Z2361 106) 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3299,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,Z4873,Z1076,Z1076⟩,⟨(R (R Z1734 u33 33) u42 42),Z5808,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z379 u40 40),Z3561,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1288,Z5206,Z1288,Z1288⟩,(R u104 Z2062 104),Z2837⟩,⟨⟨(R Z591 u10 10),Z3829,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1487 85),Z5369,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2252,Z3033⟩,⟨⟨Z788,Z4580,Z788,Z788⟩,⟨Z1574,Z5650,Z1574,Z1574⟩,(R u109 Z2420 109),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3248,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z827,Z4769,Z827,Z827⟩,⟨Z1594,Z5712,Z1594,Z1594⟩,(R u104 Z2478 104)⟩,⟨⟨Z287,Z3322,Z287,Z287⟩,⟨(R u85 Z1171 85),(R Z4941 u76 76),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1818,Z5865,Z1818,Z1818⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3639,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1368,Z5260,Z1368,Z1368⟩,(R u104 Z2082 104),(R u113 Z2921 113)⟩,⟨⟨(R u74 Z709 74),Z3868,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1524,Z5414,Z1524,Z1524⟩,(R u45 Z2298 45),Z3075⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3269,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u20 Z1004 20),Z4789,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1627,Z5747,Z1627,Z1627⟩,(R u113 Z2507 113)⟩,⟨⟨Z322,Z3388,Z322,Z322⟩,⟨(R u84 Z1220 84),(R Z5019 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1924,Z5888,Z1924,Z1924⟩,(R u54 Z2758 54)⟩,⟨⟨Z519,Z3726,Z519,Z519⟩,⟨Z1389,Z5286,Z1389,Z1389⟩,(R u106 (R u74 Z2181 74) 106),(R Z2972 u42 42)⟩,⟨⟨Z753,(R Z4113 u76 76),Z753,Z753⟩,⟨Z1542,Z5477,Z1542,Z1542⟩,(R u109 Z2328 109),Z3099⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3285,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z1022 84),Z4822,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1653,Z5781,Z1653,Z1653⟩,(R u113 Z2556 113)⟩,⟨⟨Z347,Z3439,Z347,Z347⟩,⟨Z1257,Z5140,Z1257,Z1257⟩,(R Z2001 u40 40),Z2815⟩,⟨⟨(R Z559 u76 76),Z3813,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1447,Z5348,Z1447,Z1447⟩,(R Z2236 u99 99),Z3018⟩,⟨⟨Z774,Z4516,Z774,Z774⟩,⟨Z1560,Z5576,Z1560,Z1560⟩,(R u109 Z2365 109),(R u54 Z3160 54)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3303,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1107 85),Z4880,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u106 Z1749 106),Z5814,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u20 Z2648 20)⟩,⟨⟨(R u104 Z388 104),Z3602,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u74 Z1320 74),Z5217,(R u74 Z1320 74),(R u74 Z1320 74)⟩,(R u104 Z2066 104),(R u54 Z2842 54)⟩,⟨⟨(R u109 Z653 109),Z3843,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1496,Z5373,Z1496,Z1496⟩,Z2262,Z3042⟩,⟨⟨Z794,Z4625,Z794,Z794⟩,⟨Z1578,Z5659,Z1578,Z1578⟩,(R u109 Z2424 109),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3256,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z920 84),Z4774,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1599,Z5723,Z1599,Z1599⟩,Z2484⟩,⟨⟨Z295,Z3327,Z295,Z295⟩,⟨Z1180,(R Z4958 u76 76),Z1180,Z1180⟩,⟨(R u104 Z1856 104),Z5871,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u54 Z2742 54)⟩,⟨⟨(R u65 Z447 65),Z3645,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z5265,Z1374,Z1374⟩,(R u109 Z2121 109),(R u113 Z2934 113)⟩,⟨⟨(R u74 Z714 74),Z3881,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1528,Z5435,Z1528,Z1528⟩,(R u109 Z2313 109),Z3080⟩⟩,⟨⟨⟨Z88,Z3273,Z88,Z88⟩,⟨(R u84 Z1010 84),Z4794,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1636,Z5751,Z1636,Z1636⟩,(R u113 Z2512 113)⟩,⟨⟨Z326,Z3394,Z326,Z326⟩,⟨(R u84 Z1227 84),(R Z5046 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u104 Z1954 104),Z2795⟩,⟨⟨Z531,Z3760,Z531,Z531⟩,⟨Z1393,Z5303,Z1393,Z1393⟩,(R u35 Z2197 35),Z2985⟩,⟨⟨Z758,Z4220,Z758,Z758⟩,⟨Z1548,Z5485,Z1548,Z1548⟩,(R u45 Z2333 45),Z3103⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3290,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u85 Z1058 85),Z4845,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1657,Z5787,Z1657,Z1657⟩,Z2575⟩,⟨⟨Z351,Z3460,Z351,Z351⟩,⟨Z1262,Z5151,Z1262,Z1262⟩,(R u104 Z2012 104),Z2823⟩,⟨⟨(R Z563 u76 76),Z3818,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u85 Z1478 85),Z5357,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R Z2240 u99 99),Z3023⟩,⟨⟨Z778,Z4544,Z778,Z778⟩,⟨Z1565,Z5609,Z1565,Z1565⟩,(R u45 Z2386 45),(R u54 Z3176 54)⟩⟩,⟨⟨⟨Z262,Z3308,Z262,Z262⟩,⟨(R Z1128 u118 118),Z4895,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u106 Z1755 106),Z5826,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u84 Z2669 84)⟩,⟨⟨Z393,Z3608,Z393,Z393⟩,⟨(R u74 Z1326 74),Z5221,(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R u104 Z2070 104),(R u104 Z2874 104)⟩,⟨⟨Z665,Z3849,Z665,Z665⟩,⟨Z1504,Z5389,Z1504,Z1504⟩,(R u106 Z2269 106),Z3046⟩,⟨⟨Z800,Z4688,Z800,Z800⟩,⟨Z1582,Z5666,Z1582,Z1582⟩,(R Z2456 u40 40),Z3220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z4734 u76 76),Z811,Z811⟩,⟨Z1587,Z5697,Z1587,Z1587⟩,(R Z2461 u40 40)⟩,⟨⟨Z270,Z3315,Z270,Z270⟩,⟨(R u85 Z1159 85),Z4900,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u35 Z1773 35),Z5856,(R u35 Z1773 35),(R u35 Z1773 35)⟩,Z2675⟩,⟨⟨Z400,Z3614,Z400,Z400⟩,⟨(R u74 Z1334 74),Z5246,(R u74 Z1334 74),(R u74 Z1334 74)⟩,(R u104 Z2075 104),(R Z2888 u118 118)⟩,⟨⟨(R Z693 u10 10),Z3855,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1517,Z5407,Z1517,Z1517⟩,Z2276,Z3051⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3261,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z967 84),Z4782,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1604,Z5740,Z1604,Z1604⟩,(R u49 Z2495 49)⟩,⟨⟨Z300,Z3376,Z300,Z300⟩,⟨(R u20 Z1200 20),(R Z5004 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u45 Z1873 45),Z5877,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u54 Z2749 54)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z3672,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,⟨Z1381,Z5277,Z1381,Z1381⟩,(R u106 (R u74 Z2172 74) 106),Z2950⟩,⟨⟨Z729,Z3890,Z729,Z729⟩,⟨Z1534,Z5461,Z1534,Z1534⟩,(R u109 Z2318 109),Z3085⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3278,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1015 84),Z4802,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1644,Z5762,Z1644,Z1644⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨Z335,Z3425,Z335,Z335⟩,⟨Z1239,Z5077,Z1239,Z1239⟩,(R Z1975 u118 118),Z2807⟩,⟨⟨Z538,Z3765,Z538,Z538⟩,⟨(R u84 Z1422 84),Z5322,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2218,(R u106 Z2991 106)⟩,⟨⟨Z764,Z4308,Z764,Z764⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,(R u109 Z2358 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3295,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4863,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z375 u40 40),Z3557,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1285 u81 81),Z5197,(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u104 Z2059 104),Z2834⟩,⟨⟨(R Z588 u10 10),Z3824,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1484 85),Z5365,(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2249,Z3030⟩,⟨⟨Z785,Z4560,Z785,Z785⟩,⟨Z1571,Z5640,Z1571,Z1571⟩,(R u109 Z2411 109),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3245,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z824 u76 76),Z4764,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1591,Z5708,Z1591,Z1591⟩,(R u104 Z2472 104)⟩,⟨⟨Z277,Z3319,Z277,Z277⟩,⟨(R u85 Z1168 85),(R Z4924 u76 76),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5862,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z426 1),Z3633,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1354,Z5256,Z1354,Z1354⟩,(R u104 Z2079 104),(R u49 Z2908 49)⟩,⟨⟨(R u74 Z703 74),Z3861,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1521,Z5411,Z1521,Z1521⟩,Z2285,Z3058⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3266,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1000 20),Z4786,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1610,Z5744,Z1610,Z1610⟩,(R u49 Z2501 49)⟩,⟨⟨Z310,Z3384,Z310,Z310⟩,⟨(R u84 Z1214 84),(R Z5011 u76 76),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u109 Z1911 109),Z5882,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u54 Z2755 54)⟩,⟨⟨Z516,Z3686,Z516,Z516⟩,⟨Z1386,Z5282,Z1386,Z1386⟩,(R u106 (R u74 Z2177 74) 106),Z2968⟩,⟨⟨Z747,Z4008,Z747,Z747⟩,⟨Z1538,Z5471,Z1538,Z1538⟩,(R u109 Z2323 109),Z3091⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3282,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z1019 84),Z4812,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1648,Z5777,Z1648,Z1648⟩,(R u49 Z2530 49)⟩,⟨⟨Z344,Z3432,Z344,Z344⟩,⟨Z1251,Z5101,Z1251,Z1251⟩,(R u35 Z1994 35),Z2811⟩,⟨⟨Z556,Z3773,Z556,Z556⟩,⟨(R u84 Z1435 84),Z5330,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2225,Z3005⟩,⟨⟨Z771,Z4472,Z771,Z771⟩,⟨Z1557,Z5540,Z1557,Z1557⟩,(R u109 (R u106 Z2362 106) 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3300,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u54 Z1096 54),Z4874,(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R Z1735 u33 33),Z5810,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2616 113)⟩,⟨⟨Z381,Z3598,Z381,Z381⟩,⟨Z1295,Z5210,Z1295,Z1295⟩,(R u104 Z2063 104),Z2838⟩,⟨⟨(R u45 Z622 45),Z3830,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u85 Z1488 85),Z5370,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2259,Z3034⟩,⟨⟨Z789,Z4584,Z789,Z789⟩,⟨Z1575,Z5653,Z1575,Z1575⟩,(R u109 Z2421 109),Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3250,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z828 u76 76),Z4771,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1595,Z5715,Z1595,Z1595⟩,(R u104 Z2479 104)⟩,⟨⟨Z288,Z3323,Z288,Z288⟩,⟨Z1173,(R Z4949 u76 76),Z1173,Z1173⟩,⟨(R u35 Z1820 35),Z5867,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u54 Z2736 54)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3641,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1370,Z5262,Z1370,Z1370⟩,(R u109 (R u106 Z2110 106) 109),(R u113 Z2928 113)⟩,⟨⟨(R u74 Z710 74),Z3873,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1525,Z5415,Z1525,Z1525⟩,(R u45 Z2299 45),Z3077⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3270,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z4790,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1631,Z5748,Z1631,Z1631⟩,(R u113 Z2508 113)⟩,⟨⟨Z323,Z3390,Z323,Z323⟩,⟨(R u84 Z1221 84),(R Z5025 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u54 Z1943 54),Z5889,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u54 Z2759 54)⟩,⟨⟨Z520,Z3733,Z520,Z520⟩,⟨Z1390,Z5290,Z1390,Z1390⟩,(R u106 (R u74 Z2182 74) 106),(R u106 Z2978 106)⟩,⟨⟨Z755,Z4181,Z755,Z755⟩,⟨Z1545,Z5480,Z1545,Z1545⟩,Z2329,Z3100⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3286,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u85 Z1051 85),Z4832,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1654,Z5784,Z1654,Z1654⟩,(R u113 Z2557 113)⟩,⟨⟨Z348,Z3451,Z348,Z348⟩,⟨Z1259,Z5144,Z1259,Z1259⟩,(R u104 Z2006 104),Z2818⟩,⟨⟨(R Z560 u76 76),Z3814,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1448,Z5349,Z1448,Z1448⟩,(R Z2237 u99 99),Z3020⟩,⟨⟨Z775,Z4524,Z775,Z775⟩,⟨Z1562,Z5578,Z1562,Z1562⟩,(R u45 Z2383 45),(R u54 Z3169 54)⟩⟩,⟨⟨⟨Z247,Z3305,Z247,Z247⟩,⟨(R u85 Z1108 85),Z4892,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1750,Z5815,Z1750,Z1750⟩,(R u84 Z2663 84)⟩,⟨⟨(R u104 Z389 104),Z3603,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1321,Z5218,Z1321,Z1321⟩,(R u104 Z2067 104),(R Z2865 u40 40)⟩,⟨⟨(R u109 Z654 109),Z3845,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1500,Z5378,Z1500,Z1500⟩,(R Z2263 u42 42),Z3043⟩,⟨⟨Z795,Z4637,Z795,Z795⟩,⟨Z1579,Z5661,Z1579,Z1579⟩,Z2433,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3257,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),Z4775,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1600,Z5724,Z1600,Z1600⟩,(R u49 Z2490 49)⟩,⟨⟨Z296,Z3328,Z296,Z296⟩,⟨Z1182,(R Z4962 u76 76),Z1182,Z1182⟩,⟨(R u104 Z1857 104),Z5872,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u54 Z2743 54)⟩,⟨⟨(R u65 Z449 65),Z3647,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,Z5266,Z1377,Z1377⟩,(R u106 Z2165 106),(R u113 Z2937 113)⟩,⟨⟨(R u74 Z715 74),Z3885,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1529,Z5456,Z1529,Z1529⟩,(R u109 Z2314 109),Z3081⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3274,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1011 84),Z4795,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1638,Z5752,Z1638,Z1638⟩,(R u113 Z2513 113)⟩,⟨⟨Z330,Z3395,Z330,Z330⟩,⟨Z1232,(R Z5051 u76 76),Z1232,Z1232⟩,Z1957,Z2796⟩,⟨⟨Z534,Z3761,Z534,Z534⟩,⟨(R u20 Z1402 20),Z5305,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u35 Z2198 35),(R u106 Z2986 106)⟩,⟨⟨Z759,Z4221,Z759,Z759⟩,⟨Z1549,Z5487,Z1549,Z1549⟩,(R u45 Z2338 45),Z3104⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3291,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u85 Z1063 85),Z4854,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1658,Z5790,Z1658,Z1658⟩,(R u49 Z2577 49)⟩,⟨⟨Z352,Z3469,Z352,Z352⟩,⟨Z1265,Z5155,Z1265,Z1265⟩,(R u104 Z2013 104),Z2827⟩,⟨⟨Z564,Z3820,Z564,Z564⟩,⟨Z1479,Z5360,Z1479,Z1479⟩,(R Z2241 u99 99),Z3024⟩,⟨⟨Z781,Z4545,Z781,Z781⟩,⟨Z1566,Z5615,Z1566,Z1566⟩,(R u45 Z2393 45),Z3181⟩⟩,⟨⟨⟨Z263,Z3311,Z263,Z263⟩,⟨Z1129,Z4896,Z1129,Z1129⟩,⟨(R u106 Z1756 106),Z5828,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u104 Z394 104),Z3609,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1327,Z5238,Z1327,Z1327⟩,(R u104 Z2071 104),Z2875⟩,⟨⟨Z671,Z3850,Z671,Z671⟩,⟨Z1506,Z5391,Z1506,Z1506⟩,(R u106 Z2270 106),Z3047⟩,⟨⟨Z802,Z4701,Z802,Z802⟩,⟨Z1583,Z5670,Z1583,Z1583⟩,(R Z2457 u40 40),Z3229⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
