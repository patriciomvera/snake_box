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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956299993) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 7527091324072197799966) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056395)) (node (node (lf 24740152582155) (lf 140204310257855) (lf 24740152582155) (lf 24740152582155)) (node (lf 1515657) (lf 5829873768000938803216) (lf 1515657) (lf 1515657)) (node (lf 106115691389089) (lf 6715425586424339398702) (lf 106115691389089) (lf 106115691389089)) (lf 942115)) (node (node (lf 7600842271574581174406) (lf 3326211) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 100617462112403) (lf 1134992876326060056) (lf 100617462112403) (lf 100617462112403)) (node (lf 13758980293) (lf 7896134310629814681664) (lf 13758980293) (lf 13758980293)) (lf 13429788193594113032236)) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (node (lf 1116998273120780468) (lf 7084333436405832597532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7986683991) (lf 1310752) (lf 7986683991) (lf 7986683991)) (lf 13724936103172250681444))) (node (node (node (lf 1204359) (lf 16980599019) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 3342721) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823216705583) (lf 7527172388865490616350) (lf 69823216705583) (lf 69823216705583)) (lf 14832738461)) (node (node (lf 81000834017453136398098436) (lf 70927023743073) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12685025453) (lf 9297933711458680799248) (lf 12685025453) (lf 12685025453)) (node (lf 1614019) (lf 8265069182209072152622) (lf 1614019) (lf 1614019)) (lf 15638241477)) (node (node (lf 10805715085) (lf 3440913) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 1116987273641295896) (lf 103915996995749) (lf 103915996995749)) (node (lf 14966972559) (lf 9372062987713613070400) (lf 14966972559) (lf 14966972559)) (lf 110621361574202983892762670)) (node (node (lf 1946378253) (lf 3359063) (lf 1946378253) (lf 1946378253)) (node (lf 16845889723) (lf 9150449837458353291292) (lf 16845889723) (lf 16845889723)) (lf 999917878962176150) (lf 16443547829))) (node (node (node (lf 1543626759) (lf 139105067245757) (lf 1543626759) (lf 1543626759)) (node (lf 1008911880453079196) (lf 1144001175226703902) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691372703) (lf 7084333445201925619756) (lf 106115691372703) (lf 106115691372703)) (lf 17114587343)) (node (node (lf 7527046286980976582788) (lf 116061638510497148122693696) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16040452263) (lf 9150449830861283524624) (lf 16040452263) (lf 16040452263)) (node (lf 5839118409) (lf 8855364995867386429492) (lf 5839118409) (lf 5839118409)) (lf 8121032777)) (node (node (lf 3557007385) (lf 3424537) (lf 3557007385) (lf 3557007385)) (node (lf 65425170161687) (lf 963880277192015896) (lf 65425170161687) (lf 65425170161687)) (node (lf 16175079629) (lf 8855446073854818779212) (lf 16175079629) (lf 16175079629)) (lf 9372026984762365821102)) (node (node (lf 990879889489084556) (lf 3195235) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570745373) (lf 9150512887853136592924) (lf 68723570745373) (lf 68723570745373)) (lf 12691792317210438467608) (lf 140204444672243))) (node (node (node (lf 13490069641) (lf 115457138711704186097745982) (lf 13490069641) (lf 13490069641)) (node (lf 12282290311) (lf 927853678659469347) (lf 12282290311) (lf 12282290311)) (node (lf 9371810785588751548574) (lf 9150449846254446313516) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101304993)) (node (node (lf 81605370723245044522893318) (lf 9482770506747171700960) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16174686381) (lf 9150666003643397701648) (lf 16174686381) (lf 16174686381)) (node (lf 15638012101) (lf 9372026953419035902006) (lf 15638012101) (lf 15638012101)) (lf 2056427)) (node (node (lf 84023517546404981246148614) (lf 3326259) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 1144050653250650136) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728659) (lf 8855446079352376918102) (lf 1728659) (lf 1728659)) (lf 7986913395)) (node (node (lf 105014166282383) (lf 3285391) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 7084324430306089467934) (lf 139100906021021) (lf 139100906021021)) (lf 778333) (lf 9150697582724241866934)))) (node (node (node (node (lf 90119) (lf 141303956283609) (lf 90119) (lf 90119)) (node (lf 18144022437905) (lf 3424633) (lf 18144022437905) (lf 18144022437905)) (node (lf 35738356244511) (lf 9371765731446508404766) (lf 35738356244511) (lf 35738356244511)) (lf 1810525)) (node (node (lf 42334217674763) (lf 9445881521099733975230) (lf 42334217674763) (lf 42334217674763)) (node (lf 15772016813) (lf 7600761199080276983824) (lf 15772016813) (lf 15772016813)) (node (lf 141300197728441) (lf 9371765740242601426990) (lf 141300197728441) (lf 141300197728441)) (lf 1990885)) (node (node (lf 18143082831885) (lf 3195149) (lf 18143082831885) (lf 18143082831885)) (node (lf 837769598330101906) (lf 810734797835190296) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 13758931085) (lf 9298086860234290741312) (lf 13758931085) (lf 13758931085)) (lf 13429788193593710182444)) (node (node (lf 5973155865) (lf 3260741) (lf 5973155865) (lf 5973155865)) (node (lf 12819341499) (lf 9297942725255005323292) (lf 12819341499) (lf 12819341499)) (node (lf 5839151127) (lf 1605700) (lf 5839151127) (lf 5839151127)) (lf 13724936101522781798452))) (node (node (node (lf 873778601320824964) (lf 17114816699) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 87046201075363972919820304) (lf 711654505380560924) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216672799) (lf 8855355976573503766558) (lf 69823216672799) (lf 69823216672799)) (lf 8523620447)) (node (node (lf 95118293082253) (lf 70926889590881) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992653) (lf 8855220860888101011472) (lf 12684992653) (lf 12684992653)) (node (lf 55530505183301) (lf 9298122879135705120814) (lf 55530505183301) (lf 55530505183301)) (lf 1099005867796758692)) (node (node (lf 6493974569610265067656) (lf 3195157) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702859460773) (lf 1144009971319816216) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101190349) (lf 8855401035659521736776) (lf 15101190349) (lf 15101190349)) (lf 140203907735759)) (node (node (lf 33537319477261) (lf 3293529) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (lf 1777753) (lf 66528440377399))) (node (node (node (lf 9597689991) (lf 139104664395965) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 1144009971319816227) (lf 303139) (lf 303139)) (node (lf 140200686117023) (lf 7084360466799689891884) (lf 140200686117023) (lf 140200686117023)) (lf 1843297)) (node (node (lf 25840603766799) (lf 141304359002353) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746023) (lf 9298059812248247402512) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839118343) (lf 9298167918430513791028) (lf 5839118343) (lf 5839118343)) (lf 15638241481)) (node (node (lf 1243022086067339268) (lf 3178785) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 135802102669491) (lf 1080976068271767576) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101141137) (lf 9298239989218691383372) (lf 15101141137) (lf 15101141137)) (lf 8657969263)) (node (node (lf 1302559) (lf 3342691) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 9298122869240100470812) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12691900407449987383320) (lf 140204444672215))) (node (node (node (lf 1812045835) (lf 141304358985919) (lf 1812045835) (lf 1812045835)) (node (lf 860217) (lf 1008919572671741987) (lf 860217) (lf 860217)) (node (lf 1581121) (lf 9371864818334892130348) (lf 1581121) (lf 1581121)) (lf 141302345441441)) (node (node (lf 113810124972175) (lf 9482770504547611443392) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855301943827497320592) (lf 9372080975723843518480) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564270217) (lf 7896125300132025040954) (lf 14564270217) (lf 14564270217)) (lf 8389484621)) (node (node (lf 118208171532435) (lf 3244349) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 7084261378811794538524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443400389) (lf 9372062999808240975958) (lf 16443400389) (lf 16443400389)) (lf 111830139851395719213236274)) (node (node (lf 105014032031895) (lf 3457393) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115557073053) (lf 6862972508620426952734) (lf 106115557073053) (lf 106115557073053)) (lf 1827037) (lf 70926621139061)))) (node (node (node (node (lf 286731) (lf 9445854497302812360888) (lf 286731) (lf 286731)) (node (lf 53328528793617) (lf 3359103) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823350956087) (lf 9150422816960100646942) (lf 69823350956087) (lf 69823350956087)) (lf 8389369885)) (node (node (lf 42333143965709) (lf 2105473) (lf 42333143965709) (lf 42333143965709)) (node (lf 128655344124076) (lf 6346391609265000529936) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197695649) (lf 9150449847353957941294) (lf 141300197695649) (lf 141300197695649)) (lf 1990891)) (node (node (lf 10035244966473436856328) (lf 3326221) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1089973376620322962) (lf 918821190502694936) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (lf 69826438324303)) (node (node (lf 10537361547) (lf 3211591) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 8855247889082935050268) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415315) (lf 2015350) (lf 135804250415315) (lf 135804250415315)) (lf 16980582645))) (node (node (node (lf 565253) (lf 8389615677) (lf 565253) (lf 565253)) (node (lf 106113677910173) (lf 1144000075715076124) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608856891422) (lf 8855401012569777553438) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6375989279)) (node (node (lf 112710479093893) (lf 70926889394241) (lf 112710479093893) (lf 112710479093893)) (node (lf 61027123585039) (lf 8855247882485865283600) (lf 61027123585039) (lf 61027123585039)) (node (lf 1459221259681832964) (lf 9372026949020989390894) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 974951)) (node (node (lf 3422740499) (lf 3326229) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319574692) (lf 1080963973643681816) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16174932169) (lf 9372026963314640552008) (lf 16174932169) (lf 16174932169)) (lf 140203773485231)) (node (node (lf 88521223397517) (lf 3318163) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064438813) (lf 9371846795140289593372) (lf 33539064438813) (lf 33539064438813)) (lf 66526426882121) (lf 65428660084791))) (node (node (node (lf 747680011046158471) (lf 1153060609606779068) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11611185285) (lf 918841539252813888) (lf 11611185285) (lf 11611185285)) (node (lf 140200551866543) (lf 7084369473998944649260) (lf 140200551866543) (lf 140200551866543)) (lf 12987084341976450695200)) (node (node (lf 43432789794827) (lf 141304358969569) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719377) (lf 7896134284241535614992) (lf 3288719377) (lf 3288719377)) (node (lf 1468229559387750406) (lf 9298276004821570879540) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 9150666052579048063176)) (node (node (lf 30238247673875) (lf 3293473) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642841255) (lf 1144027563506122776) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008919579920498832) (lf 9372081008709192351820) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 141303419363561)) (node (node (lf 34636696838159) (lf 3244397) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557187757) (lf 9371954881531346681884) (lf 106115557187757) (lf 106115557187757)) (lf 123709622509769) (lf 136905775308983))) (node (node (node (lf 1155211) (lf 141304358887647) (lf 1155211) (lf 1155211)) (node (lf 1908903) (lf 1008923970718318627) (lf 1908903) (lf 1908903)) (node (lf 70922862583841) (lf 9150593961442522431532) (lf 70922862583841) (lf 70922862583841)) (lf 876645)) (node (node (lf 96217938911367) (lf 3195139) (lf 96217938911367) (lf 96217938911367)) (node (lf 63225878454323) (lf 810733698323546136) (lf 63225878454323) (lf 63225878454323)) (node (lf 15772262603) (lf 9150593969139103825978) (lf 15772262603) (lf 15772262603)) (lf 7584129101)) (node (node (lf 118209782210711) (lf 3162431) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 7379472334386467536924) (lf 8120639541) (lf 8120639541)) (node (lf 16443482309) (lf 9372063005305799114848) (lf 16443482309) (lf 16443482309)) (lf 16443662515)) (node (node (lf 122608365592727) (lf 3195253) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971885) (lf 8855220868584682405918) (lf 139100905971885) (lf 139100905971885)) (lf 1810587) (lf 113643749955258445950943320)))) (node (node (node (node (lf 1138821) (lf 9445854496202495295672) (lf 1138821) (lf 1138821)) (node (lf 35736342732817) (lf 3211649) (lf 35736342732817) (lf 35736342732817)) (node (lf 34638576148527) (lf 8855301933377975222302) (lf 34638576148527) (lf 34638576148527)) (lf 1810637)) (node (node (lf 81000833945388945089052676) (lf 70927023841345) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 7600770206279531741200) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595545760) (lf 7600977388355065577518) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 958565)) (node (node (lf 10805715087) (lf 3260687) (lf 10805715087) (lf 10805715087)) (node (lf 7852171315) (lf 1134993975837704216) (lf 7852171315) (lf 7852171315)) (node (lf 12322920488879339945998) (lf 9150666030031676768320) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 110621361578709332567834670)) (node (node (lf 12550660251) (lf 3342663) (lf 12550660251) (lf 12550660251)) (node (lf 12819325107) (lf 7084387479601361141788) (lf 12819325107) (lf 12819325107)) (lf 135804250415255) (lf 16712114357))) (node (node (node (lf 13221601413) (lf 8389566525) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938193) (lf 918841536971112478) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691405487) (lf 9371954882630858309662) (lf 106115691405487) (lf 106115691405487)) (lf 15101321375)) (node (node (lf 7526974222789667537028) (lf 70926084087873) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015240155279) (lf 8855274904083629555728) (lf 105015240155279) (lf 105015240155279)) (node (lf 15369576645) (lf 9298023803242437673012) (lf 15369576645) (lf 15369576645)) (lf 16040911015)) (node (node (lf 12013756563) (lf 3277079) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 918839882200645656) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174932113) (lf 8265105227498765598796) (lf 16174932113) (lf 16174932113)) (lf 140203773255855)) (node (node (lf 121506840682637) (lf 3490145) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 9298077833243826683932) (lf 68723839311925) (lf 68723839311925)) (lf 53332287234073) (lf 113039213253971786519461942))) (node (node (node (lf 4899151881) (lf 70927023792239) (lf 4899151881) (lf 4899151881)) (node (lf 1026919682631049348) (lf 1080971125838446656) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140200551833759) (lf 7600923344060025405484) (lf 140200551833759) (lf 140200551833759)) (lf 17248821471)) (node (node (lf 81605370651179753903570950) (lf 141304224751857) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702673) (lf 9298122862643030704144) (lf 11879702673) (lf 11879702673)) (node (lf 7047028805) (lf 9298023804341949300790) (lf 7047028805) (lf 7047028805)) (lf 876619)) (node (node (lf 47832447049751) (lf 3195187) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 1117024657037197336) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069563076752) (lf 9298167932724164952142) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 17248952553)) (node (node (lf 105014166282395) (lf 3162479) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 9372062967922403770396) (lf 103916399665309) (lf 103916399665309)) (lf 16711950553) (lf 135805189939383))) (node (node (node (lf 13624270987) (lf 140204578889919) (lf 13624270987) (lf 13624270987)) (node (lf 1908901) (lf 1144050653250650147) (lf 1908901) (lf 1908901)) (node (lf 96718788228421268019740704) (lf 9372026947921477763116) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 942183)) (node (node (lf 6420178585566483398790) (lf 3260675) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031319406406334308386) (lf 927827290380009496) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8634004080183119200394) (lf 9371846814931498893376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8389435469)) (node (node (lf 963870386419851410) (lf 3326271) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 134154915823812) (lf 9372081032898448162936) (lf 134154915823812) (lf 134154915823812)) (lf 16846315699)) (node (node (lf 8191210140627843104918) (lf 3342709) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697964) (lf 7084360459103108497438) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1826971) (lf 141303956300021))))) (node (node (node (node (node (lf 90117) (lf 141303956299961) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 3277175) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 7896026205547059920926) (lf 1564735) (lf 1564735)) (lf 1663131)) (node (node (lf 42332338626571) (lf 140203773386943) (lf 42332338626571) (lf 42332338626571)) (node (lf 1908921) (lf 6420169578360718196752) (lf 1908921) (lf 1908921)) (node (lf 141300197744825) (lf 9297969756748374245422) (lf 141300197744825) (lf 141300197744825)) (lf 13060808272824844976162)) (node (node (lf 7600842271574514024582) (lf 3350935) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 102816485367955) (lf 1144000075715018776) (lf 102816485367955) (lf 102816485367955)) (node (lf 13758980237) (lf 8265069192104676802624) (lf 13758980237) (lf 13758980237)) (lf 13429734147099646853164)) (node (node (lf 5972893719) (lf 3178821) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 8264925057125391384604) (lf 1531963) (lf 1531963)) (node (lf 5973401623) (lf 1458226) (lf 5973401623) (lf 5973401623)) (lf 112434676557187077582389300))) (node (node (node (lf 1597575) (lf 16980598971) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 927820693310300176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 69823216705567) (lf 7600977379558972555294) (lf 69823216705567) (lf 69823216705567)) (lf 16980353181)) (node (node (lf 86321394720901) (lf 70927023743041) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686285) (lf 9371720687753653223440) (lf 11879686285) (lf 11879686285)) (node (lf 1663171) (lf 8855364992568851546158) (lf 1663171) (lf 1663171)) (lf 16443547845)) (node (node (lf 11879456909) (lf 3457297) (lf 11879456909) (lf 11879456909)) (node (lf 134702859460787) (lf 927837185984806936) (lf 134702859460787) (lf 134702859460787)) (node (lf 16040714383) (lf 9372081002112122585152) (lf 16040714383) (lf 16040714383)) (lf 140203907735787)) (node (node (lf 4093878299) (lf 3178841) (lf 4093878299) (lf 4093878299)) (node (lf 12550824091) (lf 9298023790048298139676) (lf 12550824091) (lf 12550824091)) (lf 1108004270019068054) (lf 9298276040563618513076))) (node (node (node (lf 122887) (lf 141304224719069) (lf 122887) (lf 122887)) (node (lf 8265006124671624773776) (lf 864785690750451747) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200686117047) (lf 8264925065921484406828) (lf 140200686117047) (lf 140200686117047)) (lf 14966972575)) (node (node (lf 1171471) (lf 116061638510494949099438144) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 9298023783451228373008) (lf 12819226767) (lf 12819226767)) (node (lf 6912860233) (lf 9298086853637220974644) (lf 6912860233) (lf 6912860233)) (lf 108807751488355205487820872)) (node (node (lf 10182836931263069306884) (lf 3473689) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 93696104703966975552176150) (lf 1008916274136809496) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101173905) (lf 9150593979034708475980) (lf 15101173905) (lf 15101173905)) (lf 9372026984762097385646)) (node (node (lf 990895282853224602) (lf 3228003) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 95507501207548606221221916) (lf 9298086840443081441308) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12691900407449987498008) (lf 136905775538391))) (node (node (node (lf 900799099506311300) (lf 115457138711701987074490430) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 1008918479804039244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9371810785588751483038) (lf 9298023798844391161900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141302345474209)) (node (node (lf 113809185431691) (lf 9482770506747171700928) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460881) (lf 9298239956233342550032) (lf 12953460881) (lf 12953460881)) (node (lf 13490495625) (lf 8855301948771138011194) (lf 13490495625) (lf 13490495625)) (lf 1925323)) (node (node (lf 84023517546408279848181766) (lf 3359031) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 1144052852273938456) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (lf 8255348851)) (node (node (lf 122606352326799) (lf 3309935) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 8264916051025648255006) (lf 106115557138605) (lf 106115557138605)) (lf 761939) (lf 9372063017957162926262)))) (node (node (node (node (lf 155655) (lf 141303956185305) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823350956091) (lf 7084387480700872769566) (lf 69823350956091) (lf 69823350956091)) (lf 6510321741)) (node (node (lf 24740152582149) (lf 9445881521099197104318) (lf 24740152582149) (lf 24740152582149)) (node (lf 15772115117) (lf 8855139796094808195088) (lf 15772115117) (lf 15772115117)) (node (lf 106115557105825) (lf 7600923345159537033262) (lf 106115557105825) (lf 106115557105825)) (lf 1876163)) (node (node (lf 10035172900632860393480) (lf 3244301) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376620331187) (lf 819741997224149016) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14832738445) (lf 9371873836529263165504) (lf 14832738445) (lf 14832738445)) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 3293509) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105016045559963) (lf 9371729701549977747484) (lf 105016045559963) (lf 105016045559963)) (node (lf 7986733143) (lf 1769560) (lf 7986733143) (lf 7986733143)) (lf 13724936103172250566708))) (node (node (node (lf 1089541) (lf 16846250171) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 878307490923020316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216607263) (lf 9150503881753393463326) (lf 69823216607263) (lf 69823216607263)) (lf 6510338079)) (node (node (lf 112710479126669) (lf 70926889590849) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 9150368766067990708240) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336097181701) (lf 8855446057362144362542) (lf 42336097181701) (lf 42336097181701)) (lf 1892455)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 927840484519739416) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16174932173) (lf 9298122893429356281928) (lf 16174932173) (lf 16174932173)) (lf 140203907735727)) (node (node (lf 4093878285) (lf 3342681) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 8265042150715703230492) (lf 68723839311931) (lf 68723839311931)) (lf 53332287348809) (lf 69827109511255))) (node (node (node (lf 10134610055) (lf 1153060609606975708) (lf 10134610055) (lf 10134610055)) (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 105015911309487) (lf 7527082324569524437036) (lf 105015911309487) (lf 105015911309487)) (lf 70925010280481)) (node (node (lf 43432789811215) (lf 141304359002337) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384938639) (lf 9371846788543219826704) (lf 131403384938639) (lf 131403384938639)) (node (lf 1468229559387799624) (lf 9150666023434607001652) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 16712081641)) (node (node (lf 1243022086335774724) (lf 3211553) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 105015777091735) (lf 1117004865827602456) (lf 105015777091735) (lf 105015777091735)) (node (lf 16174882961) (lf 9372026965513663807564) (lf 16174882961) (lf 16174882961)) (lf 8657969257)) (node (node (lf 18144022421519) (lf 3178857) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714816837451367415836) (lf 9371909845535072895004) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15101272279) (lf 140204444672183))) (node (node (node (lf 9814001127880497659915) (lf 141304358953199) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 89464347826477860477239304) (lf 1117005965339246627) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 35738356260913) (lf 8855364991469339918380) (lf 35738356260913) (lf 35738356260913)) (lf 17248821409)) (node (node (lf 113811198713999) (lf 9482761497348356702400) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 711654505045000216) (lf 1466419) (lf 1466419)) (node (lf 1044953874296242312) (lf 8855355991966666555450) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 8389484589)) (node (node (lf 118209782145171) (lf 3277117) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 9297870667660967264284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832836805) (lf 9150666047623862812768) (lf 14832836805) (lf 14832836805)) (lf 16577896691)) (node (node (lf 105014032031887) (lf 3482023) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 7084333437505344225310) (lf 139101174472877) (lf 139101174472877)) (lf 1810643) (lf 66528440393817)))) (node (node (node (node (lf 286739) (lf 9445854497302812229816) (lf 286739) (lf 286739)) (node (lf 18143888220177) (lf 3383707) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356146207) (lf 9297996769550045495326) (lf 35738356146207) (lf 35738356146207)) (lf 1843421)) (node (node (lf 42334217707533) (lf 70927023841401) (lf 42334217707533) (lf 42334217707533)) (node (lf 128654538801290) (lf 6420178585559972954128) (lf 128654538801290) (lf 128654538801290)) (node (lf 141300197630113) (lf 9298023799943902789678) (lf 141300197630113) (lf 141300197630113)) (lf 1990851)) (node (node (lf 88520417992845) (lf 3162383) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 1008893184392282136) (lf 1482805) (lf 1482805)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (lf 61030076637231)) (node (node (lf 12550643867) (lf 3227975) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 9297969746852769595420) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748119) (lf 2097280) (lf 119311441748119) (lf 119311441748119)) (lf 139104933028021))) (node (node (node (lf 9463472261) (lf 8658067573) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 837756396002107422) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608856825886) (lf 9150548917749667250206) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15101321431)) (node (node (lf 112711552835717) (lf 70926621089889) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 9297969740255699828752) (lf 12819243183) (lf 12819243183)) (node (lf 1459221259950268420) (lf 9372080992216517935150) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 16040927463)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925860) (lf 1144014369366392856) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 13893181585) (lf 7896134317226884448332) (lf 13893181585) (lf 13893181585)) (lf 140203773452495)) (node (node (lf 103914654638235) (lf 3375457) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860077) (lf 7600977378459460927516) (lf 68723570860077) (lf 68723570860077)) (lf 48934106505241) (lf 69826975031351))) (node (node (node (lf 1140924423) (lf 1139548161054572732) (lf 1140924423) (lf 1140924423)) (node (lf 15369347237) (lf 927847081589604387) (lf 15369347237) (lf 15369347237)) (node (lf 140200551866527) (lf 7084387488397454164012) (lf 140200551866527) (lf 140200551866527)) (lf 12987084341976450662432)) (node (node (lf 43433863536651) (lf 141304358969537) (lf 43433863536651) (lf 43433863536651)) (node (lf 7583703057) (lf 8855364976076177129488) (lf 7583703057) (lf 7583703057)) (node (lf 1468229559387799558) (lf 7379535399074901999670) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 1925227)) (node (node (lf 30238650343447) (lf 3326245) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 1135024762163740696) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080977173958426768) (lf 8855401038958056620110) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 16175194345)) (node (node (lf 86441664369572614550765582) (lf 3260781) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187741) (lf 9298239962830412316700) (lf 106115557187741) (lf 106115557187741)) (lf 136904298930391) (lf 140204310421719))) (node (node (node (lf 13624254603) (lf 141304358887615) (lf 13624254603) (lf 13624254603)) (node (lf 1450149) (lf 1135039055815114787) (lf 1450149) (lf 1450149)) (node (lf 70922862567457) (lf 9371954890327439704108) (lf 70922862567457) (lf 70922862567457)) (lf 942181)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610002451) (lf 864776894657298456) (lf 63225610002451) (lf 63225610002451)) (node (lf 13758980235) (lf 9298239979323086733370) (lf 13758980235) (lf 13758980235)) (lf 8389533773)) (node (node (lf 118209782145159) (lf 3211583) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120705081) (lf 7527046286976412385308) (lf 8120705081) (lf 8120705081)) (node (lf 1098999269854691524) (lf 9298276037806919712880) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16846348531)) (node (node (lf 122608365592719) (lf 3228021) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971869) (lf 9150368773764572102686) (lf 139100905971869) (lf 139100905971869)) (lf 1827027) (lf 113643491687329514818043960)))) (node (node (node (node (lf 1204357) (lf 8523833403) (lf 1204357) (lf 1204357)) (node (lf 53328528777233) (lf 3244417) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638576148511) (lf 9150449838557864919070) (lf 34638576148511) (lf 34638576148511)) (lf 2072797)) (node (node (lf 81000834017446539126980612) (lf 70927023808625) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702989) (lf 8855148803294062952464) (lf 3288702989) (lf 3288702989)) (node (lf 9445602264933595480224) (lf 7896125293534955274286) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 827461)) (node (node (lf 11879456911) (lf 3293455) (lf 11879456911) (lf 11879456911)) (node (lf 7852236853) (lf 1144001175226662936) (lf 7852236853) (lf 7852236853)) (node (lf 16040714443) (lf 9298239982621621616704) (lf 16040714443) (lf 16040714443)) (lf 110620845065368920025317422)) (node (node (lf 12550627467) (lf 3424585) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 7527136358968959959068) (lf 105015911276699) (lf 105015911276699)) (lf 135804116164759) (lf 16980549861))) (node (node (node (lf 13221798021) (lf 8389369917) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454621) (lf 927828389891694622) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405471) (lf 9298239963929923944478) (lf 106115691405471) (lf 106115691405471)) (lf 14967038159)) (node (node (lf 7527046280383705464964) (lf 116061638510497148659695712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 7600923328666862616592) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490495621) (lf 9371810779537410097204) (lf 13490495621) (lf 13490495621)) (lf 16577781927)) (node (node (lf 14161436819) (lf 3293463) (lf 14161436819) (lf 14161436819)) (node (lf 65425170161715) (lf 1080969471201902616) (lf 65425170161715) (lf 65425170161715)) (node (lf 15101173961) (lf 8855401037858544992332) (lf 15101173961) (lf 15101173961)) (lf 9372026984762366017742)) (node (node (lf 121508719763613) (lf 3514795) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221912093) (lf 9371864809538799108124) (lf 35738221912093) (lf 35738221912093)) (lf 66526963769369) (lf 113038991888536552793096246))) (node (node (node (lf 9731907719) (lf 70927023792191) (lf 9731907719) (lf 9731907719)) (node (lf 3691372583) (lf 1135012667535654947) (lf 3691372583) (lf 3691372583)) (node (lf 140200551768223) (lf 7896071249239915102252) (lf 140200551768223) (lf 140200551768223)) (lf 15101321377)) (node (node (lf 81605370723237347941498886) (lf 141304224751841) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 8855446040869469945872) (lf 16174686383) (lf 16174686383)) (node (lf 7047159881) (lf 9371810780636921724982) (lf 7047159881) (lf 7047159881)) (lf 16846282987)) (node (node (lf 84022336846697872777953286) (lf 3227955) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 1135039055815114776) (lf 135801968418967) (lf 135801968418967)) (node (lf 7718232147) (lf 9150666037728258162766) (lf 7718232147) (lf 7718232147)) (lf 17248952497)) (node (node (lf 88521357582479) (lf 3211631) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 9372080982320913285148) (lf 139100906021045) (lf 139100906021045)) (lf 16711885001) (lf 9372063017957968363734))) (node (node (node (lf 1269899) (lf 140204578824383) (lf 1269899) (lf 1269899)) (node (lf 1515697) (lf 864770297587499024) (lf 1515697) (lf 1515697)) (node (lf 106115691421881) (lf 9298276000423524368428) (lf 106115691421881) (lf 106115691421881)) (lf 843811)) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 963856087935844376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (lf 6778626093)) (node (node (lf 963870385950048390) (lf 3350935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622839) (lf 9150359765465805717532) (lf 16711622839) (lf 16711622839)) (node (lf 134155184259268) (lf 1146892) (lf 134155184259268) (lf 134155184259268)) (lf 16309182643)) (node (node (lf 8191210140627843104910) (lf 3162487) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401697948) (lf 7527082316872943042590) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1728715) (lf 136905775554793))))) (node (node (node (node (node (lf 155653) (lf 136905775325369) (lf 155653) (lf 155653)) (node (lf 18144022470673) (lf 3309943) (lf 18144022470673) (lf 18144022470673)) (node (lf 35738356244535) (lf 8855256897381701435422) (lf 35738356244535) (lf 35738356244535)) (lf 2056347)) (node (node (lf 24740957888523) (lf 9445881521099734106334) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560118009300832780424) (lf 6641530507245635469328) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197744801) (lf 9371756733043346669614) (lf 141300197744801) (lf 141300197744801)) (lf 1892581)) (node (node (lf 1187857) (lf 3522827) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 774706000279355416) (lf 133603213615283) (lf 133603213615283)) (node (lf 112713566560397) (lf 8855365002464456196160) (lf 112713566560397) (lf 112713566560397)) (lf 13429788193594112835628)) (node (node (lf 48930482233367) (lf 3195205) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638710399027) (lf 8855220867485170778140) (lf 34638710399027) (lf 34638710399027)) (node (lf 65426915254295) (lf 1540156) (lf 65426915254295) (lf 65426915254295)) (lf 13724936103172250681396))) (node (node (node (lf 1204363) (lf 17114816755) (lf 1204363) (lf 1204363)) (node (lf 87046200935750735069642768) (lf 85764256006168) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638307647519) (lf 7896125284738862252062) (lf 34638307647519) (lf 34638307647519)) (lf 6510338135)) (node (node (lf 95117487743109) (lf 70927023611969) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 7084333429808762830864) (lf 12684992677) (lf 12684992677)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (lf 16443547813)) (node (node (lf 10805715081) (lf 3522833) (lf 10805715081) (lf 10805715081)) (node (lf 134702322573477) (lf 1080959575597105176) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978770998050958) (lf 8265060189303468556360) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140203907735783)) (node (node (lf 2214830093) (lf 3211609) (lf 2214830093) (lf 2214830093)) (node (lf 16845856947) (lf 9371810766343270563868) (lf 16845856947) (lf 16845856947)) (lf 1108007568621101206) (lf 2023543))) (node (node (node (lf 188423) (lf 141304224719037) (lf 188423) (lf 188423)) (node (lf 1008911880453079184) (lf 878307491996762156) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691307167) (lf 9297942734051098345516) (lf 106115691307167) (lf 106115691307167)) (lf 17114587295)) (node (node (lf 25839664226315) (lf 116061638501487749844697152) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040583343) (lf 9371810759746200797200) (lf 16040583343) (lf 16040583343)) (node (lf 5302198279) (lf 8855446060660679245876) (lf 5302198279) (lf 5302198279)) (lf 16175145189)) (node (node (lf 1243008891927805956) (lf 3522841) (lf 1243008891927805956) (lf 1243008891927805956)) (node (lf 105015777091763) (lf 1135017065582231576) (lf 105015777091763) (lf 105015777091763)) (node (lf 16174915729) (lf 9371954907919625748556) (lf 16174915729) (lf 16174915729)) (lf 9372022478413690945710)) (node (node (lf 990895282651873420) (lf 3260771) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899919687724) (lf 9371873816738053865500) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 12691900403601495359512) (lf 136905775538359))) (node (node (node (lf 1138699) (lf 141304358985975) (lf 1138699) (lf 1138699)) (node (lf 466993) (lf 1135019269370642508) (lf 466993) (lf 466993)) (node (lf 9371810785588483047582) (lf 9371810775139363586092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17248821465)) (node (node (lf 87420906365063) (lf 9482770506747171569856) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174817457) (lf 9372026932528314974224) (lf 16174817457) (lf 16174817457)) (node (lf 128107668906181) (lf 9298023806540972556346) (lf 128107668906181) (lf 128107668906181)) (lf 8389533803)) (node (node (lf 84023517546408279781031942) (lf 3178813) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 6420178592157042720796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564352197) (lf 9298239994716249522262) (lf 14564352197) (lf 14564352197)) (lf 7852679219)) (node (node (lf 122608365609119) (lf 3342703) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 9297933719155262193694) (lf 106115557138589) (lf 106115557138589)) (lf 761931) (lf 9372058511608756486326)))) (node (node (node (node (lf 286727) (lf 141303956054201) (lf 286727) (lf 286727)) (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356211759) (lf 7527109338470707314718) (lf 35738356211759) (lf 35738356211759)) (lf 8389402717)) (node (node (lf 42332338626565) (lf 9445881518900173848766) (lf 42332338626565) (lf 42332338626565)) (node (lf 15772115119) (lf 9297861653864642740240) (lf 15772115119) (lf 15772115119)) (node (lf 141300197728433) (lf 8265006131814288850990) (lf 141300197728433) (lf 141300197728433)) (lf 1925351)) (node (node (lf 10035244966473436872716) (lf 3260685) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1089971177462849682) (lf 864777994168942616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121509793800333) (lf 8855401031261475225664) (lf 121509793800333) (lf 121509793800333)) (lf 69826572574799)) (node (node (lf 10671595675) (lf 3342661) (lf 10671595675) (lf 10671595675)) (node (lf 138001528627387) (lf 7084360458003596869660) (lf 138001528627387) (lf 138001528627387)) (node (lf 7986667543) (lf 1949806) (lf 7986667543) (lf 7986667543)) (lf 16980549875))) (node (node (node (lf 106501) (lf 9372081034555501134010) (lf 106501) (lf 106501)) (node (lf 87046201075363972785569808) (lf 927827290380066844) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96111964126363120197550110) (lf 9298077834343338311710) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6376054863)) (node (node (lf 112711552868493) (lf 70926889525345) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580074636) (lf 9371729694952907980816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1459221259950293061) (lf 9371954891426951331886) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7986864231)) (node (node (lf 188435) (lf 3277077) (lf 188435) (lf 188435)) (node (lf 1098981675520925874) (lf 1080962874132037656) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 13893214353) (lf 9150593976835685220424) (lf 13893214353) (lf 13893214353)) (lf 132507191861423)) (node (node (lf 6241361933) (lf 3440987) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504365) (lf 8855337961075482624028) (lf 33539064504365) (lf 33539064504365)) (lf 66526963769431) (lf 69827109511223))) (node (node (node (lf 11208351879) (lf 1153060609606975676) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 1080966172666970147) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911309471) (lf 8855247897879028072492) (lf 105015911309471) (lf 105015911309471)) (lf 12987084341976450695256)) (node (node (lf 43433863553039) (lf 141304359002305) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458745999) (lf 8855355968876922372112) (lf 131404458745999) (lf 131404458745999)) (node (lf 1468220762757857286) (lf 9298239976024551850036) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 16175145161)) (node (node (lf 1243022086335823876) (lf 3244321) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 135802505339063) (lf 1117005965339246616) (lf 135802505339063) (lf 135802505339063)) (node (lf 16175079569) (lf 9298276018015710412876) (lf 16175079569) (lf 16175079569)) (lf 8657969201)) (node (node (lf 34636831121431) (lf 3178861) (lf 34636831121431) (lf 34636831121431)) (node (lf 95509714830349899516968988) (lf 8855446047466539712540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 14564384969) (lf 136905775440087))) (node (node (node (lf 9597722763) (lf 141304358953183) (lf 9597722763) (lf 9597722763)) (node (lf 1450151) (lf 1135020364117164067) (lf 1450151) (lf 1450151)) (node (lf 35738356260897) (lf 9298086849239174463532) (lf 35738356260897) (lf 35738356260897)) (lf 9445746397716005191840)) (node (node (lf 96217938911371) (lf 3162371) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439284441139) (lf 774704900767711256) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (lf 7181279277)) (node (node (lf 100615985488007) (lf 3309885) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 9371657643955939688476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443482329) (lf 9298240000213807661152) (lf 16443482329) (lf 16443482329)) (lf 16846332147)) (node (node (lf 105014031999119) (lf 3424627) (lf 105014031999119) (lf 105014031999119)) (node (lf 139101174472861) (lf 7600842271570151194654) (lf 139101174472861) (lf 139101174472861)) (lf 1810635) (lf 70926621139033)))) (node (node (node (node (lf 9518673074317735018500) (lf 9187586568371679461560) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 35736342732825) (lf 3506559) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956079) (lf 7527136360068471586846) (lf 69823350956079) (lf 69823350956079)) (lf 16980386013)) (node (node (lf 42334217805837) (lf 70927023841393) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344107658) (lf 6641539514444890226704) (lf 128655344107658) (lf 128655344107658)) (node (lf 7121298999747529801888) (lf 9371810776238875213870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1089999768121016514)) (node (node (lf 9731956877) (lf 3211535) (lf 9731956877) (lf 9731956877)) (node (lf 4094074931) (lf 1080950779503951896) (lf 4094074931) (lf 4094074931)) (node (lf 7449862223) (lf 9298167925027583557696) (lf 7449862223) (lf 7449862223)) (lf 69826438094895)) (node (node (lf 10671579283) (lf 3260743) (lf 10671579283) (lf 10671579283)) (node (lf 12685107355) (lf 9371756723147742019612) (lf 12685107355) (lf 12685107355)) (lf 135804653084887) (lf 16712114405))) (node (node (node (lf 13221568645) (lf 70926889558077) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954577) (lf 864777994168983582) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251527134608588390430) (lf 9371909846634584522782) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101321423)) (node (node (lf 112711552966797) (lf 70926621089857) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702671) (lf 8855256889685120040976) (lf 11879702671) (lf 11879702671)) (node (lf 13758963909) (lf 9297978767246163886132) (lf 13758963909) (lf 13758963909)) (lf 16577798375)) (node (node (lf 12013723795) (lf 3211543) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1080966172666970136) (lf 1499191) (lf 1499191)) (node (lf 16175079631) (lf 8855365009061525962828) (lf 16175079631) (lf 16175079631)) (lf 140203773452463)) (node (node (lf 103914386186381) (lf 3440993) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 8265060165114212745244) (lf 35738221977645) (lf 35738221977645)) (lf 66526426882073) (lf 113039213253971786519593046))) (node (node (node (lf 1677860873) (lf 1153060609204125884) (lf 1677860873) (lf 1677860873)) (node (lf 12148056197) (lf 963875879145439267) (lf 12148056197) (lf 12148056197)) (node (lf 105015642808479) (lf 7379562415175108132908) (lf 105015642808479) (lf 105015642808479)) (lf 12987084341976316444704)) (node (node (lf 43433863667727) (lf 141304358904033) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 9150512881256066826256) (lf 11879702701) (lf 11879702701)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (lf 909419)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322675) (lf 1080987063388209176) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069697327248) (lf 8855446074954330406990) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 17248952559)) (node (node (lf 88521357615255) (lf 3309933) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472891) (lf 9372026939125384740892) (lf 139101174472891) (lf 139101174472891)) (lf 136903762043081) (lf 140204310323415))) (node (node (node (lf 10403045515) (lf 141304358756543) (lf 10403045515) (lf 10403045515)) (node (lf 1515685) (lf 1144046255204073507) (lf 1515685) (lf 1515685)) (node (lf 96718788228421268288241696) (lf 9150666019036560490540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 827427)) (node (node (lf 113811198697607) (lf 3227907) (lf 113811198697607) (lf 113811198697607)) (node (lf 63225878437907) (lf 900805692213133336) (lf 63225878437907) (lf 63225878437907)) (node (lf 15772278987) (lf 8265042170506912530496) (lf 15772278987) (lf 15772278987)) (lf 8389533741)) (node (node (lf 819742003734659206) (lf 3244351) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639513) (lf 7600833263271384809500) (lf 8120639513) (lf 8120639513)) (node (lf 120960776290500) (lf 9372063014101892137072) (lf 120960776290500) (lf 120960776290500)) (lf 16577880275)) (node (node (lf 7010483411371519295630) (lf 3277173) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 9297942726354516951070) (lf 139100905906333) (lf 139100905906333)) (lf 1827019) (lf 113643749955258445145505848)))) (node (node (node (node (lf 1597573) (lf 17114833147) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 3277185) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823216705591) (lf 9298023791147809767454) (lf 69823216705591) (lf 69823216705591)) (lf 1810589)) (node (node (lf 81000834017453136398098442) (lf 70927023808609) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3020201997) (lf 9297870661063897497616) (lf 3020201997) (lf 3020201997)) (node (lf 9445602264933327044768) (lf 8855355985369596788782) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7852564549)) (node (node (lf 9731940489) (lf 3326223) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447603) (lf 864785690750451736) (lf 103916265447603) (lf 103916265447603)) (node (lf 13893197967) (lf 9372026958916594040896) (lf 13893197967) (lf 13893197967)) (lf 110621361578709332567638062)) (node (node (lf 6862900449933387776138) (lf 3490125) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610995) (lf 8265006121918684200988) (lf 138001528610995) (lf 138001528610995)) (lf 135804653068439) (lf 139104664461493))) (node (node (node (lf 882795696314450053) (lf 141304224768245) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 864779649745649808) (lf 1080950779503992862) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200686117051) (lf 9372026940224896368670) (lf 140200686117051) (lf 140200686117051)) (lf 17114587351)) (node (node (lf 7527046286980976582794) (lf 116061638510497148659695680) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 8265006115321614434320) (lf 12819226791) (lf 12819226791)) (node (lf 13758931077) (lf 7896107282434980642868) (lf 13758931077) (lf 13758931077)) (lf 8121098345)) (node (node (lf 945853788618670227) (lf 3326231) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 65424633258007) (lf 1135012667535654936) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174915785) (lf 9298122895628379537484) (lf 16174915785) (lf 16174915785)) (lf 9372026984762366017710)) (node (node (lf 121508719730829) (lf 3539297) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 7896134290838605381660) (lf 68723839311901) (lf 68723839311901)) (lf 66526426767385) (lf 113039213253971785714155574))) (node (node (node (lf 13490004103) (lf 70927023726655) (lf 13490004103) (lf 13490004103)) (node (lf 12282355879) (lf 1135014321366990912) (lf 12282355879) (lf 12282355879)) (node (lf 7084410014100092207262) (lf 8265006130714777223212) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101305049)) (node (node (lf 81605370723245044590043146) (lf 141303956250849) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12953460909) (lf 9298167898639304491024) (lf 12953460909) (lf 12953460909)) (node (lf 12101532535098123517960) (lf 8855446061760190873654) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16040943819)) (node (node (lf 84023517438318590189256710) (lf 3277107) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 1144046255204073496) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761491) (lf 9298239990318203011150) (lf 1761491) (lf 1761491)) (lf 1153054011731804336)) (node (node (lf 105014166282391) (lf 3244399) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399599773) (lf 6715389548831227346974) (lf 103916399599773) (lf 103916399599773)) (lf 136904298930377) (lf 9372063017957968363702))) (node (node (node (lf 1663115) (lf 140204310388959) (lf 1663115) (lf 1663115)) (node (lf 1450121) (lf 1080943082922508304) (lf 1450121) (lf 1450121)) (node (lf 106115691421857) (lf 9372062976718496792620) (lf 106115691421857) (lf 106115691421857)) (lf 942187)) (node (node (lf 7600842263877932630150) (lf 3293443) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 1008892084880637976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5167947789) (lf 9298077853035035983936) (lf 5167947789) (lf 5167947789)) (lf 8389238829)) (node (node (lf 963870386419851398) (lf 3506497) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526453) (lf 9297933718055750565916) (lf 12953526453) (lf 12953526453)) (node (lf 134155184308420) (lf 1163278) (lf 134155184308420) (lf 134155184308420)) (lf 2007157)) (node (node (lf 8191210140627843072142) (lf 3211639) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401632412) (lf 8855247890182446678046) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2056403) (lf 136905775554777))))) (node (node (node (node (node (lf 286725) (lf 141303956283625) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 3342711) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356244527) (lf 9297978755151535980574) (lf 35738356244527) (lf 35738356244527)) (lf 9224371956932425629850)) (node (node (lf 42333143932939) (lf 9445881521099734106302) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550791341) (lf 7084252365015470014480) (lf 12550791341) (lf 12550791341)) (node (lf 106115557171361) (lf 7600878309163263246382) (lf 106115557171361) (lf 106115557171361)) (lf 1925349)) (node (node (lf 9346855575561) (lf 3178765) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 783713199668314136) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832738501) (lf 9150512907644345892928) (lf 14832738501) (lf 14832738501)) (lf 13429788190295175299116)) (node (node (lf 5972959257) (lf 3227973) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559987) (lf 9150368772665060474908) (lf 105016045559987) (lf 105016045559987)) (node (lf 7986667603) (lf 1556542) (lf 7986667603) (lf 7986667603)) (lf 13724918087124272316468))) (node (node (node (lf 1597579) (lf 17114816747) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972919820312) (lf 117653515821080) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 69823216672815) (lf 8265060166213724373022) (lf 69823216672815) (lf 69823216672815)) (lf 6510338127)) (node (node (lf 112709673787525) (lf 70926889590897) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185293) (lf 8264925050528321617936) (lf 11611185293) (lf 11611185293)) (node (lf 1613893) (lf 9371873826633658515502) (lf 1613893) (lf 1613893)) (lf 15369543845)) (node (node (lf 11879587985) (lf 3178773) (lf 11879587985) (lf 11879587985)) (node (lf 134702859493557) (lf 1135002771930857496) (lf 134702859493557) (lf 134702859493557)) (node (lf 13893214409) (lf 9371864833728054919240) (lf 13893214409) (lf 13893214409)) (lf 132507192058063)) (node (node (lf 4093911069) (lf 3277145) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029082) (lf 7600959364060951412764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108007568553951382) (lf 66528440377431))) (node (node (node (lf 319495) (lf 141304224522429) (lf 319495) (lf 319495)) (node (lf 1008911880453062800) (lf 878307492130979886) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200686117039) (lf 9371729710346070769708) (lf 140200686117039) (lf 140200686117039)) (lf 9371954918370892693662)) (node (node (lf 43431850270731) (lf 141304359002361) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040452239) (lf 7600959357463881646096) (lf 16040452239) (lf 16040452239)) (node (lf 6912925769) (lf 9150593965840568942644) (lf 6912925769) (lf 6912925769)) (lf 16712016101)) (node (node (lf 1243022086335823890) (lf 3359007) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 101717107957911) (lf 1144024264971190296) (lf 101717107957911) (lf 101717107957911)) (node (lf 16175079625) (lf 9150666036628746534988) (lf 16175079625) (lf 16175079625)) (lf 1974385)) (node (node (lf 990895282853224588) (lf 3309923) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95509714830349899919687708) (lf 8855401011470265925660) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 103972048137830297584074776) (lf 140204444672231))) (node (node (node (lf 1006739467) (lf 141304358985967) (lf 1006739467) (lf 1006739467)) (node (lf 860209) (lf 963883575726948387) (lf 860209) (lf 860209)) (node (lf 9371806279240076607646) (lf 8855355984270085161004) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15101272225)) (node (node (lf 96217938927759) (lf 9482770506746634698944) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 9372062961325334003728) (lf 16174686353) (lf 16174686353)) (node (lf 15638143177) (lf 9371810782835944980538) (lf 15638143177) (lf 15638143177)) (lf 7584178253)) (node (node (lf 100615985488019) (lf 3195197) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 6862900449926877265948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449555) (lf 9372026971011221946454) (lf 16443449555) (lf 16443449555)) (lf 7986896947)) (node (node (lf 87421577519247) (lf 3375473) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 9371720695450234617886) (lf 139101174472885) (lf 139101174472885)) (lf 104576584825608356753915930) (lf 2039929)))) (node (node (node (node (lf 155659) (lf 9445854497302812360920) (lf 155659) (lf 155659)) (node (lf 35736342749201) (lf 3219847) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356211743) (lf 8264979101420431556638) (lf 35738356211743) (lf 35738356211743)) (lf 6510321693)) (node (node (lf 24740957921293) (lf 9408965512754617893054) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266259734666) (lf 9371648630159615164432) (lf 102266259734666) (lf 102266259734666)) (node (lf 141300197728417) (lf 8855301942174068244526) (lf 141300197728417) (lf 141300197728417)) (lf 1990887)) (node (node (lf 10035244966473436872712) (lf 3293453) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1089973376486105234) (lf 900806791724777496) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 990904631520952460) (lf 9298122889031309770816) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856700463)) (node (node (lf 10537361555) (lf 3162439) (lf 10537361555) (lf 10537361555)) (node (lf 12685107379) (lf 8264952078723155656732) (lf 12685107379) (lf 12685107379)) (node (lf 103367511432038939215151126) (lf 1998964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104933028069))) (node (node (node (lf 4630618117) (lf 2072701) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631633) (lf 1135014318951071772) (lf 88521357631633) (lf 88521357631633)) (node (lf 96114251527134608856891438) (lf 9371864810638310735902) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 8523604047)) (node (node (lf 95118293049477) (lf 70926889525313) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 11953940561512800755716) (lf 9298239972726016966702) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 909415)) (node (node (lf 417811) (lf 3293461) (lf 417811) (lf 417811)) (node (lf 1098979476296319140) (lf 927841584031383576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101190345) (lf 9298167929425630068808) (lf 15101190345) (lf 15101190345)) (lf 140203773485263)) (node (node (lf 6241624093) (lf 3539291) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860085) (lf 9298059818845317169180) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348761) (lf 66528440148023))) (node (node (node (lf 11208417415) (lf 9445872513900345000124) (lf 11208417415) (lf 11208417415)) (node (lf 12148121765) (lf 1144016568389681187) (lf 12148121765) (lf 12148121765)) (node (lf 105015911243935) (lf 9297969755648862617644) (lf 105015911243935) (lf 105015911243935)) (lf 12986944728738600517664)) (node (node (lf 25840603750411) (lf 141304358969585) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715618958) (lf 9371864802941729341456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1468229558850879494) (lf 9372026952319524274228) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 16712016073)) (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1135020364117164056) (lf 135802102669463) (lf 135802102669463)) (node (lf 1080987069697327304) (lf 9372062994310682837068) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 13577380161132323209264)) (node (node (lf 34636831121423) (lf 3195245) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 9298167905236374257692) (lf 106115557187765) (lf 106115557187765)) (lf 16711885015) (lf 136905775440055))) (node (node (node (lf 10403029131) (lf 141304358953151) (lf 10403029131) (lf 10403029131)) (node (lf 1515687) (lf 1144027568137027662) (lf 1515687) (lf 1515687)) (node (lf 70922862583869) (lf 8855446056262632734764) (lf 70922862583869) (lf 70922862583869)) (lf 843877)) (node (node (lf 113810124955787) (lf 3187075) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225610018867) (lf 783712100156669976) (lf 63225610018867) (lf 63225610018867)) (node (lf 13893214411) (lf 8855446063959214129210) (lf 13893214411) (lf 13893214411)) (lf 8389533797)) (node (node (lf 118208171532423) (lf 3326269) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 7084324429206577840156) (lf 3825655833) (lf 3825655833)) (node (lf 16443449541) (lf 9372026976508780085344) (lf 16443449541) (lf 16443449541)) (lf 16443662547)) (node (node (lf 122606218043535) (lf 3178869) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 8264925058224903012382) (lf 103915996946589) (lf 103915996946589)) (lf 2056413) (lf 70926621122649)))) (node (node (node (node (lf 1106053) (lf 9445854497302006923448) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 3178881) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956063) (lf 8265006123018195828766) (lf 69823350956063) (lf 69823350956063)) (lf 15101304989)) (node (node (lf 80999653353768227677749252) (lf 70927023841377) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128655344124042) (lf 7526983229984559317008) (lf 128655344124042) (lf 128655344124042)) (node (lf 9445602264933595545776) (lf 9371846805035894243374) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1876069)) (node (node (lf 9731956873) (lf 3244303) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299827) (lf 1116979577059786776) (lf 64325524299827) (lf 64325524299827)) (node (lf 7449731087) (lf 9371954901322555981888) (lf 7449731087) (lf 7449731087)) (lf 110621361578709332567834702)) (node (node (lf 10671579275) (lf 3293511) (lf 10671579275) (lf 10671579275)) (node (lf 16845873339) (lf 9297978754052024352796) (lf 16845873339) (lf 16845873339)) (lf 122610110881943) (lf 136905641205941))) (node (node (node (lf 11074117765) (lf 8658067517) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454623) (lf 918821190502735902) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 8855446048566051340318) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 17114603743)) (node (node (lf 6346382602072256233604) (lf 70926620958785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 7600896307069098344464) (lf 16040468655) (lf 16040468655)) (node (lf 125907840344261) (lf 7084387492795500675124) (lf 125907840344261) (lf 125907840344261)) (lf 16577847527)) (node (node (lf 14161207443) (lf 3227927) (lf 14161207443) (lf 14161207443)) (node (lf 65425170178103) (lf 900825483422728216) (lf 65425170178103) (lf 65425170178103)) (node (lf 15101190289) (lf 9298086866831360507980) (lf 15101190289) (lf 15101190289)) (lf 131407143362735)) (node (node (lf 103914654638221) (lf 3473761) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 9150503880653881835548) (lf 35738221977629) (lf 35738221977629)) (lf 66526963769417) (lf 113039213253971786519593014))) (node (node (node (lf 4899086345) (lf 2089087) (lf 4899086345) (lf 4899086345)) (node (lf 15369412773) (lf 1080969471201902627) (lf 15369412773) (lf 15369412773)) (node (lf 140200551833775) (lf 7527136367765052981292) (lf 140200551833775) (lf 140200551833775)) (lf 15101321433)) (node (node (lf 81604190059559036492267526) (lf 141304358772929) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460911) (lf 9298086833846011674640) (lf 12953460911) (lf 12953460911)) (node (lf 5973286981) (lf 9150449851752004452406) (lf 5973286981) (lf 5973286981)) (lf 1007723)) (node (node (lf 47832447000599) (lf 3162419) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 1135030259721961496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069697294480) (lf 9150593980134220103758) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16175194289)) (node (node (lf 88521357615247) (lf 3342701) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399665325) (lf 9298275991627431346204) (lf 103916399665325) (lf 103916399665325)) (lf 15101272265) (lf 140204310192311))) (node (node (node (lf 1171595) (lf 140204578889967) (lf 1171595) (lf 1171595)) (node (lf 1351817) (lf 1144046259834699888) (lf 1351817) (lf 1351817)) (node (lf 96718788228421268288176160) (lf 9298239971626505338924) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 876647)) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (node (lf 92484965266054652776169490) (lf 918820090991050776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893197963) (lf 9298059838636526469184) (lf 13893197963) (lf 13893197963)) (lf 7583932461)) (node (node (lf 963857191810515078) (lf 3277119) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 134155184308434) (lf 9372081028500401651824) (lf 134155184308434) (lf 134155184308434)) (lf 16577880243)) (node (node (lf 8191075032088930599054) (lf 3309941) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7084401006900703232156) (lf 9371729702649489375262) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2056415) (lf 113643749955257345633878072)))) (node (node (node (node (lf 1138823) (lf 16980599027) (lf 1138823) (lf 1138823)) (node (lf 53328528744465) (lf 3309953) (lf 53328528744465) (lf 53328528744465)) (node (lf 34638576082975) (lf 9371810767442782191646) (lf 34638576082975) (lf 34638576082975)) (lf 16980353229)) (node (node (lf 81000834017453136196747268) (lf 70927023808577) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094009357) (lf 7084324422609508073488) (lf 4094009357) (lf 4094009357)) (node (lf 9445602263833815416992) (lf 9371864819434403758126) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16443580645)) (node (node (lf 97317584773261) (lf 3375377) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702591025331) (lf 1080958476085461016) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040845519) (lf 9298276011418640646208) (lf 16040845519) (lf 16040845519)) (lf 110621361578709332299202606)) (node (node (lf 1286173) (lf 3359055) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 8855301932278463594524) (lf 12819325083) (lf 12819325083)) (lf 1108007568621101266) (lf 16980549813))) (node (node (node (lf 1105927) (lf 141304224768189) (lf 1105927) (lf 1105927)) (node (lf 1008894837821505680) (lf 1135014319085289502) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691372719) (lf 9372062969021915398174) (lf 106115691372719) (lf 106115691372719)) (lf 14967038111)) (node (node (lf 7527046286980775231620) (lf 116061638510497148659564608) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745419407) (lf 8855301925681393827856) (lf 11745419407) (lf 11745419407)) (node (lf 8412634141899923931268) (lf 9298059832039456702516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584161865)) (node (node (lf 3556974611) (lf 3375385) (lf 3556974611) (lf 3556974611)) (node (lf 65425170161703) (lf 1144019866924613656) (lf 65425170161703) (lf 65425170161703)) (node (lf 13758963857) (lf 9371909871923351961676) (lf 13758963857) (lf 13758963857)) (lf 8855513644349823500462)) (node (node (lf 846764701413228684) (lf 3162467) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570810909) (lf 8855364982673246896156) (lf 68723570810909) (lf 68723570810909)) (lf 12691900407449987498056) (lf 113039213249465437307715638))) (node (node (node (lf 13490004101) (lf 69826975227967) (lf 13490004101) (lf 13490004101)) (node (lf 11745419399) (lf 1144024269602144328) (lf 11745419399) (lf 11745419399)) (node (lf 9371810785588751548590) (lf 8855301941074556616748) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 17248821469)) (node (node (lf 81605370723245044590043142) (lf 141303419248833) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879686289) (lf 9371954874934276915216) (lf 11879686289) (lf 11879686289)) (node (lf 14564270277) (lf 9298239977124063477814) (lf 14564270277) (lf 14564270277)) (lf 1958123)) (node (node (lf 84023517546408279848181778) (lf 3309875) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135802505322663) (lf 1135043453861691416) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 9372026966613175435342) (lf 1990867) (lf 1990867)) (lf 1990771)) (node (node (lf 122606352326807) (lf 3260783) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 6862963501421172195358) (lf 139100906021037) (lf 139100906021037)) (lf 1117015867454570696) (lf 9372063017957968232630))) (node (node (node (lf 1155085) (lf 140204310388927) (lf 1155085) (lf 1155085)) (node (lf 1908913) (lf 1134986279256260624) (lf 1908913) (lf 1908913)) (node (lf 141300197744829) (lf 9372080991117006307372) (lf 141300197744829) (lf 141300197744829)) (lf 876579)) (node (node (lf 7600842271574581174410) (lf 3318163) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 92487031319406406267060242) (lf 1080949679992307736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12249052438445024641036) (lf 9371864829330008408128) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 13429788193594113032268)) (node (node (lf 7896026205551422750854) (lf 3522881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 9371720694350722990108) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 1228822) (lf 1761367) (lf 1761367)) (lf 66528306159669)) (node (node (lf 8191210140077751713934) (lf 3228023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298010295745849426076) (lf 9297969747952281223198) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1728667) (lf 136905775554745))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3628884cb099a1abc0218f079b1a148c6be4e0586720d047028d828cd319a431b8f0682f3191431e81789e1713bc32086069e1317bc2f48f0791161adc4444b8186fe234c24b4b658ee21e8a20acb81082a2e2c2098b6c882b105420b8b6497032e945c0842b16d13c1625085010a3a13e2145c28b0d2906460c88193052d32961aa830a994704e40c9830e95ab05e46bf4ad395a635d44528d6a95a722dc44f8d6e9557072407f8d7d15562aa406a8ad29557032c0648ca282fb072407f8d7d02fa2b5406a8aaa82fb03240658ca482f305e4010817c817f02fc6bd4f03878a3c064ab8a0d12c93ac60208eb09dff0b0c6be4efd839207b40ee8d7d1b02019c08480d89df70cec6c34ef985ba127a221c449088605d277bc43b1b0d3bd609c813b0c0d3bce3b886949de3240c4b04eef941e2692776c47f1b0d21ce4398d8c9dd739544c149f391ee27cc3c44ee993a23b9e50089f2923b240c48e47518ea23632772cecd0f0d392e4ab88ef1c95246647d89189dc70e5c1ca86068a0b14146bd4ee19af635f403680b69dbf07446be4edd926e089447b894c9db71cec6c64e459c8a255a76cc9d11daf23dc4f987809dab255c4778ed393de1e1a66eccdd0f9635aa409ca0f12e5203e407828310253b4607d8d7c9d9f1e04766c98913c227d272ac8ef12ad1dde3bb8e549d9725843c1890313f107660ec8d809d9327ec763ca0d1305256e500895a9d8b2464761c9e112ed39b673689fa9d8323ec4e94ebf9c3e27f275ec7e70f013ad641c86990eca3ad2279c4f109e60a5275dc2af05253ae63b587f90fb93ade41c8eb5862e1e22759c38d10593ac60e5815a9d5f0ac40704ead85523612755ca0d1265044e0898d7c9d531d14295873c8b8f061432585c69d4f1a742564ea58ec21fac3da4ea39b1a3a861628d869bff1d846ff4e958d5e000474684d280ef0a6403b8e949d3f148c3aa8100800b1c5c38d8005000210ac213816482031adc3a140ff81fe007c0804e9d813a3a6e4ea890f9362243a74cc1cd02b93a5e1638299053e35ec0368e958dbe0a4a749c2af0dbe1cfa729c005000600040ae8e5301c13a4672980d8935323fc4d4493b927626c450248e791ce364a747c8e91b253a3638b8e419c82264a745cde913813a26506898e943f23044a889b1143d3a1e1158933141a2522742c2c71af93a0e17282849d030b1c07e4e7f886239f649b8a0112e939ee6f689388ffb1ff46c54e7987060b1c7164e77941e24d2489ca0d122539d603880289ce71a643414e718b8a263c50689a290e721cc6c34e6f932e1a0c47f89c69cdb23bc735c9ef0f0139a6250850500e613e2733c9171ccb28044c94e63923626c44f14e618eee360a72fc6990e061bfc14c882f0801397632585c88e3b1b5438e4e3b894238ea72dc7771c4a1f9272ccdd91b09395e7158d7a9cab0d543f24e3b8ebe1d9471d4e53922e39465008936927b240c49e4e3b9c76363a727c7e51b21380600380051c01393649988ef13461712725c9ef0f1139267168d7a9c8f1a8435382849c8b28344f74e4393fe390650089dc9bb301c41548dd89c031d947004e3f8552364c71ec8371b0938ee35186949c731d843c44e37905e20cc1fd847f1b2538d627d86fe9c331adc70c4e33873238b2718c7e70afe128425f85d50b8a362a717c837117938b603886df052d38ae03882969c531d8434c8e2791e627043414e258d56133a711c1210a1202e2710c9351c3f283c4ac4e1d91fe24ea70dc8ff1235386643f87449c2f04c418a8e1583060522709c38505f93846338866f1c1f217c15887209b63060c0968db09c1b0e1417c4e0b830604b42c181609c1319cc33785810f7d381e01083350682381618687771b21380e1a081649c030c5c17e4dff8fd61eea6fdcdfb1afd05360a68005028d37f60968181028d12162428d80900320046c84dfb809635f26fcc1570291240648189009783263c5068906977f2efc5e088a7178537de2698d578afe177a6aacd551a0e355c45a8d029a0f22cc45c8d069aab356c6aa88b71a0937d61848d829be704b40a54df18f7e37be5018ded93c22652232c4651b0d013e0278d7e9bd719a46c04de9941e26426f3cd83071e36126f2c0230d6e373a6f1c31f064a0a126f0c02d0029377e2378835078937760178dbd09fa263404f8911920624426edc07705860e6414b4dd987120a3a6ebc1a502893756335848f048d374e37186069ba30a7c04f4dcf8eee1a526e6c19f030600c40a24dcb805612c26e4c5cb1b15371e0d48131005a06040b1c3150285057e0af800b02c5371601c81a51af51ee63dc86790f79370e41786990f01370602184ce9b7f135426f8d8b0d62010c2c084d09b7b00bc27e869b095d36ee2b781450306362a6dcc66f0cee1c1a6dbc6730cfa1c1a6dac353026a05fa6d9c29900ee0e3c1888691052936be3bb831106b236ba6d8c58302b936be3bb8311061e0d2419082849b5b0a6403f850f09e201f41c782949b5704542aa4da98072037c05c4da7855e0ac41498da580ee35f26d1c24b0eca1a0a6d0c39500f60a526cfc46d039e10ca6cec04b0232076c07d4d9b87060e146c1835b026a0c42050c29f0356027604e80030141037e0828115024235f46c082b1039e037606e800901bd366627d84fd1b2f15546cac1151af5) (ReplayFast.packedGroup 6 0x69c41b8bc8964f36347408d7c8897157422585cb0aa1112e2ba86130aa103ae01c80330d923c5c075430f83923b42075c0eb0166029401c8d9f1b121a5c01584d50962260c47789d9131e1b243448685006e00cc00c8017061e3634593844b0aaa1d1c17086a90eba0b2435786d50f3635f407e80fb055e1c6442b87db11ca36442228f291b0d2c9e18780eb0072367c6c4869700561354258898711ee27444c188ef13b2255c36480370d521e6c298852f05522c9a76fc7db1b212c9e6c682990d2e36145938cd11b252c9e6c286890d0e1a1401b803311d62c9c16e8d910fc20cd41bc828504ba0d8c1ac8e2b1afe360c1c1812d04960c5417b4cd18daa1d2441b8700964f363435687a50daa144447588e110ae190439082af1c5620a421e888e94ff1f846c8430f94fe2c9c3968739006600e436484eb0bae03ac05780a51b3e362434b802b09aa12c44c388f712d21a2401b801b0d521e6c3d082a911c236141878d92990717c42ff857a964f03ac75680390d9200dc3548a7f0f421e6c07580af014a367c6c4869700561354258898711ee25a44c188ef131e1a2400d830f164e364a5c4c31505f92c9e28884d50d0e1a1429885230e7a35f44358f1e876f1ac4267430f906e14bc1878cc919a222cc2988ccc861f22441d48299062a360c186830f07062c9c0d38141076e360459e823f05ba10ec1bc8496964f2f3c5eb88b7079129fe07580af0166029414c80391b121a5c01584d50962261c47b89d1130623bc4c786c9006e00cc00c8017089615543a387550d52364c3cd87a11dbe03f46be80430552361441b87010cee133c59380cd151a29fc0a08ab2964f2c9c641814117113b7e07582870072367c344868501d602cc05280330d92112c2aa872b0fb6364415780370d521e843aa8d931b121a5c01584d50962260c477897100360c3c6c182c50552361c6c2885b070a3b7a075c0391b3e362434b802b09aa12c44c188ef12e21b243438685006e00cc00c80eb0c32029c05885030a76149c29e86a91b8213ac2b38f1d0e761cfc14a82af10ae1a243428383105211446c38edf1b2221f443587e10c0e364c19a8199085e08fc2388d809e3b03ac2938017007218646e086c9006e1aa43cd853d0a76029c6cf8d890d2e00ac26a84b1130623bc4c789710d0e00646c682c9052a0a4c6be80fb1e3a19144148f209e3b1a1c00c803901d618646e08293052a1b2401b86a90f3614f4293853b1b3e362434b802b09aa12c44c188ef131e25c434486850fb623846c88d9310b23caa6e0c55d0b9a15d26d5c30f1b0503ae01c80eb1b3f176c3ca857881d700e4364803701d61aa2164c6af1b8103ae1648857006600e436480eb08963c741578d890d2e00ac26a84b1130623bc4ec89710d0e00643cd87a1052a0e0c2288d871b5635f46cf8f310aa9367e05181211b02073c6cf84331b0a11a42004f3190ae0abc3a3872b1b1a145c38e4dab806600e422582af058e36ac6c687470daa3cbe3578718859300cc01c86c908961a1c00c82c905293cb60c385c09e2b360c788c7670d05112e2eb84ea859303ac78e86890d0e1a141648d910fb61f74788825d08961cec2aa8dab05b20b3a164c2c901d63c7401c8d890d2e00ac26a84b1130623bc4c786870d0a006c00b8f2d1e2a3c443cd873b11c2363442c8d929e5b13543588f291b0e112c0bd8d7f0b1a01142684f298d0e1a1442f885b1e1f36347878d9285930e0c0758f1d055e00e46c4869700561354258898311de25c436486890d0e1a1401b80331e5a1cec16d8f110fb636442a586a90f423b7c6c382c9089610e41c082849dbf006c00c80171e5207240bb80fb1dbe35fa788c039003215742e685750c3a3c42796cf1d0d121a1401c80191b1a3cb46c887db0fba15742e6825d089615d430e80bd05b204541674f2d81d63c7415780391b121a5c01584d50962260c47789d9131e25c400c86ad1e5615742e68f150aea1e6c30e80bd0daa152c38c88e10e92364a795c6ad07060abc26a8019002e37046be811501f60724794844f889e361a794c01b002e10dc19a83411e4b05ec6bf4dc18a2e3702075c0390d9200cc07584ea9e430e0c15786890d0a215c2288d87111e222c3f088eb066a11a421740eb8d0e006414a8383006600e43648f171e3a0abc6c4869700561354258898311de263c4b886890d0a006c00b85db0bae3c8479288570c8220a42288d87111e1f8419a8437085e072423481771afe07440e68d7d1b0203ac1224f258a623c92793c4391b0d3c9601980390d923c5c2ed86890d0a1f6c6c885d70d0e006414a8d890d2e00ac26a84b1131223ec4fa8f2511c223a4417879b07aa363c6c2876106361e22792c033007213543648d890d2e00ac258898311de263c78e8f170bb63c846c686890d0a1f6c6c886ad0a220abc4ec8d9310b23c8e36a87209e43144434486850e720b1c3ed8d7d1e3f36443588dc09e3b1a1c00c82929e370d1c1ab82849e330ffc6c24f178b9a13aa43ccd9110f2361a2bec12d008200522bcc57d0bd615e278ac55d0b9a15e2789c35b0fc13c462a580bc80ef0b1c03b41c780f6064c14a41bf838e17c40df44778036009405b447588ea099423b40ed81e203b4014404b809601b4014430986a60c223f1c68d0d221f6a3efc7df0d1e1f8a787c7550e75)) (q (ReplayFast.packedGroup 6 0x155c30c80b10c9219943358d8b0aea360426b85fd0bfe15740c3873b0b8235fc2c08d910fc20d6c1b087db074e235c20044399d7236421ffc4b3096213ec26b8551059719946c5423786ba1e8434f8207014e2b4422580eb002e1a5c34380391b1200dc019802b003600646c982370aae15443a384fb0162140c2598983130e23bc47b893312e227445da875d059635fc3f28d8508020ffc21c8d87168a3604243828500320b0414947e58d2e1a1c00d8019106e1c2474b8d7d052a0a4c1c182af058a361c23781d1164210b2165c6970f42364c2ab855109f63624259898711ee27445da898311de263c4b886190d3e1a2434386850596159c3f28b531b261a7c1a58bb71b0a10041ff8379033208fc24e47e58d3e1a5c6c984fb176a25c434387e5176e361456b8400976f1a7c1a58d87066a1a1c237829505260e0c157825d085e0a1442d834f1b212ed61728757080236346c28bad906e0f6a3f2c689061a360c09786850eba2eb43038bb51b2221dc2cc87e4976b092c4ab86870ece0a541c183a11df60bfa5a9cb5302e92eb62cb85de95b310046c242cb8aa218642ab8d931b12362c2ba84d70aba0b2c3258d811b3a35f41648d8d0eae05ec1238ad786f20a1412e8292859734b469787ed1156364467a87e1069e0d8c74142379b260d743d08207014e112c00b86970072362400d86490c260b2c6c5857509ae372c2f9855d130a19b447989a50e7635fc11b8d8703ba05da39dc5830306170211bc6970072362426b8dcb130623bc4c78971003236746be82c91b1a006434386850036005c0bd8177066a07241198237017a10042a08d850e763a4c237885708690b2e3098d9306ba1e8434f8207014e2b4422580eb002e1a5c34380391b1200dc019802b003600642b386670b96195c6c082cb0aa613ec05885030966260c4c488ef11f624cc4b8892d15ae181c56c8d87168a35fc0bb8b5383320a525a2c12d008a06040e6815b16430cd47024ad980562b646bf812d030205140d38d8507160ffa56cc01b002e07a40bb4ad78056006c00b8ad71afe05ec0bb833515b20d2c220845505d12b660e486051b021a243438019002e361c0fd847101fa0abc21a842d10ae0e0c4164ad78c0a36043438685029e04b40c08145034e36141ff8829071a1cec6c381f91b1a21740e68b1a859736043248d930d0e00dc019802b003a00642a084f9017a067c1658d7f025a06040a2892911e6252c5648d87038e181c0e18ad7071a1d7417283f895af1a243438605038621ec7594ac988e2073411342cb8032007434384f91b02364c34486850036005c0bd8177031a181c0e18ac90eba0d2c6c381fb08e203f4165872b050a1f6c1bc8d911e52348c67f86fd18c92b2600c801705ca0b6c1fc80fd071a07ea1aec0a701d600e42bc835d0cca2b221aec039006e0d742ab4ac99b2600e42bc8d8f040e029c56880eb006e199c2e58d8115920d7636286a886970d741a582849593154c058883315b22b5c2608baf1592084c5a24ad795ae2efc1098b4e95b32b645e4821316a50f6e36a87490dfd081e05380eb007200dc30d879b177a15e42bd85570cca17f442540a795a2112c0758687007200dc00c80a3014e048c08a8121040e184c2a68b210f3615e42bd86570cca17f42ff8d93109e2d8c5d683db05292eb61fb8389174f36046be8d8703f611c40e78b0d17f205045b44b798eca04bc18c87891c8a0bf25b1c68707aa0a525afc12f06321e245abc01513de2d2e50688ec9643184c6c08d7d0d0e1a146c48b21169636145ab86590cca11fc6c585751b0e135c0c385ff039e07ec5874b579afa364c5ab8d8d0a2e1d2469a8c6b0dfa35725abc6130d121a1c342873b0e7e18dc223866d093a172c1bc837d0fc20ffc1cb88889697069c5a58d93106e2f4c5be86f717712d2e33288d71b161cec26b8d8d0a2e2e9a590cd89164210046c281a71686364c3328d8b09ae2dc45d786f517592d0e41b847317452c863d086a905060ccc197838f07f910f63ee8d90840f04846c08019006e00e4075801d08962b4405180a7022a35f45bc81a71b0a153c5de86c50d0e13e40918d890d521e841ff8401176a364c3ae8207087212741bc843d042e22a459086fd169510f66be8d87039e10f46c584d7030e2d0a21ec56d0ace177c21e863d1dc510f66c386890d0a1f746c88ee31e5218fc61c44398d0e1a1421c843d0e89081e1038cc902822d5a103cd81040e085c5b18b5e976b1d1c08a8d7d0eaa11fc6c68d870daa1abc28b82b101be398c38d4b639b02192c44e8b631b152ece21d817e96c7177c58c8b630c7e11240cc81fa96f3153c5de86871766145c6c687551b262de45eb8bcf113a2f6c395829296f32edc4548b790dfa2ed25dbcb7b0dfa2eda5d9cbb316ea1bf45e14bbd8d8a1e6c3544ad1807200dc46ac7950d8e1aa2225c0eb007200dc05280b30aa61b143548795007203ac01b80a50166154c36286a90f421e6c2a8844b015e32fc6cf8e3f11be19ac46a8d011b022ef410c8ad08887361c2218d7e9b3f2f0c6618141169d32fe01c80eb006e02940598d890aa61b1435487a10f36154422580af055236146cf84c111aa364c41b8baf197e05045a248d58d121a1446a86650fb6362c2c08d909b3f367c6c584d7197a2ea41df8d2a9b3f199c3328d811b26) (q (ReplayFast.packedGroup 6 0x177c0bb86670cca07246c08d93111611c44148435055e38aa53ac8d5168205ec1ad85df0cca2232225cab30daa235434b86890d0a1f6c6c8891b1b062d046c3885f0bbe14d453a8d750896359a5a0c35302f5246e1258f108877028c6c68685002e03ac35782051afe1b5401b803911aa029c28886890d0e006c21d8d7d0a42246c39088570fb6364442f8d8703da05da48dc0171b1a00e46c48019055e03e40f681e703b6361c6c0829305520a5c05980af1b0a069c48d8829111e3c4c1d3491b8d5e1b543ed8d9110be2ec438b84d708ff2acc6c5443b81463634342801701d61abc1028d7f0daa00dc01c88d5014e144434b86890d0e3624019802b003600640218aaf09ae362c21d82af16a60ac40598d8715660aa415182970e2e36141c1839910ae360c3ed85eb1b22363c42c869f0f36364c1a586651766239221dc0391b1203ac0158697014e14446c686af00862abc26b8d8b018617b405186d5006e235438d87210e8e1d2455988571b26140c29488e10a4a1e6c1ae40a39b1a1a1435782051afe1b5401b803911aa029c28886970d121a1c29680a50a72045429b8d7d0bda010c5a9843b0fb63644051871b0e421d2442f8d931b0e2384474879b08fe15ec47fc5fd10a5028e05281151afa2d4c0518105002e276c4f188f311fe270448d80df176a036c6c381c9002236d478a443b8d0e363405281151afa2d4c05380170bda048c051852d0d5e144401c80370066006c42b86410e4214944f185fb11fe15ec48d869f01be2ed46c381c9069605fa102cd8d0daa00dc01c88d5014e144407586970d121a1c3428d8900561abc0228aaf09ae362c21d88ef1306081425988f109f623cc4c889db09a615fc2c68d910fb6215c38b8721156602945a9443b808a1abc36a898f13b2134c2bf858d1b221f6c42b87170e92364c33285de840b2f6c01c8d8900561a5c05385111b1a1abc0228aaf09ae362c09686d5006e235407586890d0e1a144938983096613ec21d84d30afe16346c88b4115661f6c3f08857066a1c5c4ee88f7126e2ea429a86671b0206040a2815b040a29f25d4c037007203ac6c686af1b1200ac34b80a70a22011455784d71b1610ec269857f11aa177a5a0c12d0056006c00c80a5022a04846be8d81039606045da814502920a5448b81a7062623dc6c2893707122d146c3443b805600e46c48697130612cc27d8bdb014e1444343899311ee245c21d80a5022a04846be8d8103962ed221dc99311ee277401580391b121a5c4c184b309f6249c5ed80a70a2236343578045155e135c6c5812d0daa03ac00c80bd15661c6c157843b1b0206040a281a71d592ace3a387490ab219946c94aaf8962133c4b0ce89130510ee01b803901d62a540228d8d0daa029c288843b177a14444b04a958af21aa433386c50ab1258602286af0daa1e6c3ca89611936134c65489930de62ee24b0c5831b16199c2ef45eb8496258221dc01917b602f46c686970d0e00ac2f58d7d0562361c15482971b0a0e0c1cc8d8304960c542be80c5019e10ec6c7896190722de221dc79b0f422acc5428a95077a10ec55745ed8bd217b429245eb803202f40a780a70a2203ac34380391b1200dc01580170a42147407c81d703c2361c15482971b0a25842f586130ab21b14354856d1b16168426b858303062d024b0cd89175225846c585790aea135c2c1879b0f42157469583bf197925861c180451b1a1abc09686670ab21b1435487950ace181c1d28d8304960c5419c85df05ee15fc4b084d3120626625d4c383025a2ea433385590d8a1aa42b38607074a360c12583150672052c17b8bf99caa249a5d4cd891b1615d426b85830aba2ea25edcd8d014e14440758687007200dc015801b0032005c0cf861d015e028c0588bf90a4231ac6c08ebb0162028c02286af0daa029c28880eb007236245de8bdb0a6a19ac3338d931b161d2426b85831a5131ae0228d8d0d5e04b434486851b1206040a2892711de24cc4c789bf099e134c26b857f0b1a362c6c88c6b0f421e545a287db0fc2361c22b845901f131ae6c686d50d2e1a243428d8f0d5215ec6d186c50d8e17f46c185590fb61f84332835511152fe6057861d033e04b4343802b0036006414a81c717f236040e1818107120f640a28d87125239dc5a24bf9807203ac05385111b1a1b5402280a301621a1c0578b53177a18743578bdb0c6a199c29285fb0ae92f6e05880a3025a1b54053851101d600e46c480370ab21d1c362871b0d5227643ca88ef124e37345dfc5df1b152ef6357857f0b96134c2ac89930e8e2ee647b89dd0e352ede4148294976b006405e8b53020a03721cecd83073a361a5a9c0191d752b5e096814502c22b46755892691af0c346c147e5808204b40c0873b839605722e5c6130aba172c2ba444b8f4e1a0a200c3491b050d762f9857a858704b4022858d046f060474c4207869e0d8c14240fb8c3a186405e40a7889603ac34280170d2e1a2434380391b1200dc019802b00322b44053835d0d3e08dc1ff898311de24cc4ec8293055e081c3a387550eb6363436a86af0e361c6428b88571afa03ec15f82c303920a146c38f291b221f741a787db066a35fc2bf812d008a0592103c6870896006414a802b0072362434b80eb0d0a029c11b83ff130a23cc4d2835d0f42081c56886890aa6) (ReplayFast.packedGroup 6 0xd161a883450509120615780f981f235f21a4c34906b20a1220ac12f06320b141afcbf902950d76506892686b70ddc199434d856e0a4a1a5c5e906b90b16125812f0eca0c6417d40eb829202ce4818930814f0c4c18c88d6814b011479240a3814e03ac34486870d0a00e401b801911aa028c05986b11b220b143f087dd0b961ca439c80a505250b1605380a301661ac46c8867b0cf219dc2918d7d008603ac34b86870072362401b803300560cd41a5857f0b9605ec26b8d8b0b3235fc096835b1b0e0d541af834d1b060b1447989350fca05946c081c90242091411f80b1152a1564172869f05090b164ac82fb062a0b1472c435b8a4635f40218511007236240158019025a07440b28933126e23bc47b8983139a245c25984fb11c21d1c3aa872d1b260a4c14c82a91c7a1c021a5c0a7014602cc3588d910a4635f428f80370072235407586890d0a1f6c43b87290e7221ac43f8d8706b6362c2ef85290cce0d2c6c0435b866a010c34b868700723624015801b0032005c26b84b1130623bc4998e0b1afe0a4c14b817706b60aa40cc83a682f712c44b08f0c81f735fc1ad8d82816702cc6c880fb0072362405380a300561a5c28885231afa010c55784d71b16147c01b88d501d61a24342817b0a5214d433385cb0cca36043ed873910fe361c1a5c1cf069607ec0cc8e2c869736046c98d8708e2006c00b81771afe060458a8b11161a1bdc1bc8499160a0aac24e417b866a00e46c4802b0d2e010c55784d71b161a1c01b80330bbe15fc2cc84d31afe263c4c98995025a23bc47b88fb1306245c49c84b30fca059427d8d81039207444708121048a361c362875709020d7c14240b381f600e46c480a7014600ac34b85110a4635f4021851f01d61e940bd80b30afe15742d3817109a6263c4c988ef11ee260c48b84b309f6148c6be85110d0e00dc019801911c21b143aa87290e5a14e43ab87a105260d2c05782a91b0e105411f849a91c3006405285590526041409082af058a03746c081cf1b0d1e860cf80190e5a14e4149823f055236040d38d84816705ec01c8d89014e028c01586970a22148c6be8043155e135c6c5803711aa03ac2ef40a5814a02cc2ac417b8f4a03ec01c8d89014e028c01586970a22148c6be8043155e135c6c5851f0d0e1a1400d8019002e184c29b85290a6a199c2e586651b02364c0bd84d30b1a35fc0bb830d0e7a11540fd85ff031a15ec05e82a9056e1e6c6c2849b034e2d0a186c459111218140fd417b9b0235f44c9899511ee23ec4ba893902f605dc6bf858d0fc905ee19a86870d0a05ec22a84590e7905ee0e48d931b021e9434386851b0e07ec42d84710c0a10d444482af0e7903ee01c8d89014e028c01586970a22148c6be8043155e135c6c5803711aa03ac34486850036005c07d88e11b220c3433385cb1b0205ec6bf858d0fca39ec269430d805600e434286890d2e03ac053803711aa028c07d88e11b22362428885231afa010c55784d71b161a1c00d801911d21564362872d0d521e841868d83049604bc3b38d5709a62644479895905260aa414b8d8507062e22474c02b00721a5c07580a7006e23540518d890a22148c6be8043155e135c6c584fb0966260c477898f1bed23862918d7d008614446c487e10fba15fc2e5872909a615644c784fb11de10ee4c184b281f700e405380a30056148c6be803711aa1a2434386850036006400b8105014a14e409085371b0203ec6c887dd0e720a4a07dc5110d0e362421d82930e7203ec6c986970d0e1a1439e82af11d223cc4c289c10966238437686e718f123a602189151322037426981c9039615fc0bfc17f1afd238634b86891236360c18687a11b1e1d843f48a790d0510ee343868510ae1cf407d8d9310b63a82102c8a11136350c37b8c7081f72384474861b0f3615ec5b188fe814703ec01c80a30b9615fc1028d7f1b1a029c28880eb0d2e1a1c6c480370056006c00c80170d5e081c26b8d8b0b3236440ba843b09a6010c6be811503da03dc6c3885f14ea02cc1494a758daa1a5c344855915661b1438b86a913b61e84479830d1382246c6c1443b814608146bf80391b1200ac34b80a70a2215fc6c686af040e135c6c585991b2203ec2e5855d0daa03ac34480370036263c4c888ef11e6260c4e084b3123613ec6c1830d0f421aa42bd86c50bda04542ac42078962258426540fb8072028c2e580a70c7615741028d7f01d600dc0198019087615e42ba869f0a1629d407d855905c2081c2cf4a75822a17b221dc0a30aba15fc1028d7f1b1a029c2888039006e00cc357843b024604546be85ed008615ec269869f13260d2c47b8d87122e037a21dcd8d014608146bf86af0b3236440b880390b96029c31d855d0afe1b5401b88d50a2203ac34b8d89006600ac00c8017087613ec30c85030a5612cc2bd852513061e6c07c88ef055e276438d87210e92215c225c8e11b2510ee35786d50d2e156455986c508761c5c42f88591b0e364c3ad834a8877276c4ee88f311ee27044c9891b09a6360c0218357068e35f414282db01f1028e1028d7f1b1a1b5401b803911aa029c07586970d121a1c3428d890056006c00b86af014610ec4ec89db13be23bc47988fb130627044bb84b3096213ec26b8d8b0896190453a8d83123636443f0833506c2361c42b801b002e)))) (q (q (ReplayFast.packedGroup 6 0x360223ecd851b0211f46c344899b2612246c243d387a63612222c4451b0d23364668d928923364c2488d8091bf237c6c94447888e361a120c2411b0109161228d808487090c6c04247848e360211fc23f1b0123ae4758d9290d7364c6c6886b1b21211e6c988471b091d463a88d92919f233c6c94bb39b2637ac6c548d991b2364a247cd931b02123c6c247598eb2364a3fccd931b221fe46c748099b26362c4048d8e9087364c4218d8e9017364c4058d8a90df361c6c9886f1b2120066c988011b1512166c984851b0d2ec66c98eed1b091d566c987551b190b2e1658d9288bb11746c34103820635f22cacd910b2a362a436cd9310da3642438cd9310e2363243ecd8d10fa36422cbcd8b0b2e35fa0f8cd8703e235fa0efcd8103be35fa0f7cd7f03de35f22cecd7f0b3a3642441cd8d1106361a440cd87110236420f9cd8703e635f243acd8710ea364a32dc65b1b01078e6c081e31af9147e28f8d8c8cb319646c946578cae362a2d1c14f0f4a16a42d1485591221df41d4885490a322441d4885090a70ea43be88528a1f129c03f850e847308e46c040e781ce35f2072c0e51af904a6061807f040204a2092c1251b0102b60568d7a824336040908d7a975336546be411d823a35ea071c0e31af9045e08b8d7c88c311846c3446788ce361a0e2c07f075207120e1c3a90402070a1d3c40307520bac1d347338e663632394c7291b191c9e3938d8c8e731ce46c640f781ee35f2396c72d1b191cde39b8d8c8a4b1c2c061852481e703cc6be40e981d235f2077c0ef1af903d607a8d7c8a3b14746be45218a4235f207ec0fd1af90c461888d8286170c2c6c1446388c6361a39ec73d1b191d063a08d8c8e8b1d146c647438e86363207fc0ff1af9037e06f8d7a8bb7176c6c547918f22363a2b4cd8f0ad236222bac5a9094e15d23c6c78d1b1d1e6e3cd8d8e8f2b1e546c7456d9b1e15b46c545719b1e15c46c445659b1615946c4456b9b1615ac6c445798b521df425385788af71df4253857a8ae71df425385a90ae512ee25d8d888acf363c2b38d8a8f3f1e7c6c744b9897236222b7cd8f1b1615bc6c447df8fbe36423ebc7d71b211f663ec8d908f8b1f146c847cb8f9636421a7cd91069e35fa3e7c7cf1b210da63d2814f05d6100c1b4445988b2361a200c4011b2105b60b68d7e82e705cc6bf43678f4a100c175836686db053c20187a505d60db21a9cd871afe0d4c6c1444d889a361a1accd9106b2360a22ac4551b0d115e22b8d8682d705ac6bf443f887e361a471c8e31b2507866c38d8103c235f2166cd871b1a0b346be404d809a35f2024c0491af90dae20187a5029e0daa1b2c14f08060bac1b2432b85d60ea4195432f8efa0bac197432d85d60ea43be832c807b129c03f803c8927364c2498d808eb71d6c6c9448b9b0a122c6c042bb9b1a0aec6be42b38566361a3abc7571b19047e6c0811f1af5049e0938d808237046c6be448d9b2612346c24123824635ea15ccd87057235f215ac2b51af92e266bd8da91b1123964728d928f471e8c6c743fd87fa36121fdc3fb1b090fe61fc8d84815302a46bd42a5854a3612155cd85055635ea150c2a11b090a8e1518d7a854f0a9c6bd43219b060c846c243239b0a363c1918d8296c7363c6f18d82860b0c146c1433185d60ea43be83308f331e646c743f187e236121f9c3f31b090f961f28d8486670ea43be833287b30f646c243ef87de36121f1c3e31b090f5e1eb8d8486030c046c143038606360a0f2cd8703ca36020ecc1d91b0d121e6c084871b09044e6c081131af508be1178d80836f36146bd81b71b0119863308d808cd7364c3358d808ccf36043338d8a8233360408c8d7c96a736046bf8d9d1af92d066c28d931baa36020bac1751afd05de0bb8d7e902b16a43be87a510292c166c88d851b5e360a354c77d094e1aa2275c5a9094e13aa559cd8f1b7636222bbc77d0b5215da25fc4bf1b111ad635a8d908d6f363435b8d908d771aec6c846b98d7236323b5cd8f0ed6364207dc0fb1b212a567308d9090ff36446c3887f1b1929e66c68d911bca360a2cccd7f1b2216646c543619afe361c1b08d908ffb363c3fe8d90872336141c88d82863b361418e8d82868f35fc1a38d8286ab36446c383551b050e1e6c28d83070e361a183c3071b0529d66c38d7f1b6a360a39fc73f1b1924de6cb8d7c926736646be44b5896a3622286cd890a1a35ea283c5071b1114162828d888a0314046c449319b0a129c6d68d82816b02d46bd45038a0635ea25bc4b71b1114266c485091af50ab603f83a905592236448870b0f4a100c4464051829e030c02849039b4236121cccd830732361a47fcd871b06376c6be43899b0a0e246c348fb9dfe361a47bcead1af51b7e36f8d8c806b00d46c444bd897a3622479cdc51b111a8e6c786a31b1112862508d888a4736446cd8d7e89bf362426f8d8a858f006400b82c70a4603f2477c8391c7123a61bc824491c3011426b8db1071f12c4763893285530064154838f051d235626b858102f50d3600c86df06991f862ac855509aa144455747dd825a056c56881448fb704b40c086c515a2052208ac85f022a35f415886b10a2e1c8473180de8f4304b40e6818102b51b1609681811d61199628886b10b1a134a2efc7470cca2acc2a7851101bd0d46356885f0e31) (q (ReplayFast.packedGroup 6 0x315426b85b3097e316c2ae85770d450efe1df8ad89af716e458e4ca598be1d244374c8389823162474c3f316dd22464d8898a8f4b1dac76f477d86c22b52385c1ed03e23194229845b10e6145c1478c5909ee14922efc2e105ba23aa253c77d094e320a163cd8d058e35f21d4c8e91b010aa66c28d83055235ea1a6c34d1b19045608a8d7a869336441a48d8286b7364c6c585df1af50d166c383451b050d2e1d4877d06b5028e0518d7a861b360c78d8d7e84031df4253834a8187224410087a501860c322f6c70b018617b2651cca31b050c266c38d7f0612360a5d3cd911b0e32946c1417982f235fa201c2010186100c5d347e38fc636426c4cd7d1e0a36226d4c89108063c22334c4031b0219a46c54da39afe3bf46c34d8f912208041d48ef881db03b46be404b9afe35f40258d7a96cb363c5b28d8288ef11dc6bd43ff87fe364a03bcd8d00ee35f22e5c4a70b9536862538dc09b3f129c78b4b818752100c5c04cdd99ba36426cecd831de6363a6cdcd831b9e364221ccd8f0872364a080cd91020236326cccea91b19365e6c98d911b1a3a7c6be4d959dea360a3bbcd911b0e1ddc6c14d579dc636126a1cd7b1b1a39e46be4d2f9b1239a46bd4d2d9c623622695cd811b12388c6bd4d299cea35ea680ce471b1133d66be8e971b1933266c38d911c32363265fce931b1932f66c38d831b1a38cc6bd4ca99c923632635cd851af637646c34bdb9c76362246ece5f1b0922266c38e371b0919b66c18e5b1b2108ce1198d80846b08d46c041dd9b02361c0ee8d7e83db35fc6c381ed1af9059e0b38d7e83b736046bf81db1af916a644882010b5219b20fcc8910f4a100c444414f8402053c20181f883ff053c20180c303fd07de100814f018607da0fec201029e100c06181fc8cbf197c6c946639b26198c6c0465d8cba362a11ec23d1b01232e4658d92910f224438584030f4a221a447c70b08061e94447488b91221c2c201888a910b224438587a51109114e2298d8683cf35fc0f38d7c83d3361c0f48d7e83d7361c0f58d7c83ab36040ea8d7e83af36040eb8d7c90d3364c4348d8690cb36444328d9290cf364c4338d8c90ef363443b8d9090f7363443d8d8680df01bc6bd407980f235f203ac0751af901ce0398d7a872736141c98d82874b0e946c143a38746360a1cac3951b090e6e6c3839b1b050e861d08d86873f0e7c6c3438b9b0e0e2c6c2438d9b0e0e346c24397872e3612395c72b1b191cd639a8d8c81e303c46be445b88b6361a228c4511b0d166e6c8859b1afd05c60b88d7e8fab1f546c845919b1616446c847d38fa636423e4c7c91b21169e3d2814f0b4d174e2e98d8a8ba317446c545939b16164c6bf416f82de35fa2cfc5a90f4a167a2d0c14f0b5216822d2c5a9029e1e942d2445f88be361a40cc5a90efa224440c481191221e943be8810902f22443d285a9102d23464688d9291b7236c6c948c991ba364a3e6c7cd1b211f463e88d908f8f1f1c6c8480f8b521df43d28891101d1f0e3e18d908f831f046c845d98bb2362a2eec5dd1b15173e2e78d8a8bab17546c5476d8eda363a3b7c76f1b1d1e4e3c98d8e901b364c4068d8a900b362c4028d90900736444018d92864f36141938d8e863f363c18f8d828fff36443ff8d8e8653363c1948d84864b360c1928d8e806f00dc6bd403b80763622167c70b0186100c16741b19b0206c46bd41b39b0a06cc6c043dd87ba36120ddcd85037636020dccd81037235ea0decd85037a35ea0dacd85036a35ea463c8c71b25213e4648d92907f361441f8d92909322443be83a9109d21066c288411b1d20f66c9883d1b1d0f861f08d84908b36146c988451b1d0fde6c788491b090fd61fa8d8487bf0f7c6c240c1818235ea05ec0bd1af502de05b8d7a817702ec6bd413b8276360a09cc1391b0505a60b48d7e826f04dc6bf4133826635fa09acd7f026a360a0fdc3f71b0907d610080c3080607ea0e0c201029e030c20181f480ff01fc10081c0837f01fc1d48201037d0d5e6bf83571b050b061608d8c857f0afc6be43639b220d8c6bf48079b26201c6c747fb9b1e1fec6c84033806635ea2ebc5d71b1517362e68d8a89d313a46c544e789ce362a272cd8b09ca3622271c4e31b112ef66df8d888eeb1dd46c847738ee636423bcc7791b051dee3bd8d828ee3363c3b88d828e4b1c946c6475d91221c2c3ae47538ea636323c7c78f1b1d1e763ce8d8e8f2f1e5c6c7469f8d3e363a352c6a51b1d1a9e3538d888d431a846c440b9817235ea055c0ab1af5142e2858d7a816302c46bd40af815e35ea038c0711af500e66c480391af501b66be806d1af51ace3598d8c856f0adc6c64bb99d0a3632439c8731b25146e28d8d8c8e471c8c6c642bd857a361a175ce071b0504f60a782eb02792ed66c18d851b6635f2270c4e11b11212e448877d1095213644883a90efa2132398c7311b191cbe3978d8c8dbb1b746c646db8db6363224fc8910752080424f44418882361a1f4c3e91b090fae1f58d8487a30f446c2449d91220804201849c87cf0f9c6c243cf879e3612224c4491b0d125e44884030752125a118c2311b01120e6c384831b2511ee6c2847b1b0d234e4698d9287ab0f546c244958402100c1d484948933224410084030752126224dc89108060ea4100849a87db0fb46c2423b8476) (ReplayFast.packedGroup 6 0x277431487169b5b15fc44e88a918ca318c40e88850b32011435784d3132628044ee86d50e2d361629a8c5d0a62315463085b7177d360e2f985f9027926864848a0f12950efe63183bf16dd178e3b785e2809700e40254947802e007c05b43bf877e3122464c8c9128731842de8b1c924b22743948c64923f00940bb476d9362275238acc59163a150c07887150a86151462f811918b2317458e80f10b72145c0a888b31b0918c662a871518b118ae3a387550daa1c0c4e685e5941a26fc35786828bc71db4303457d8f460986189814a81e3315462e85270a7e14f462c8a9f18be087c02a8247033e074c3138c5509be09844f589b70ca622cc078426185a6248c13042398e461a520e9c58f0312060c2be892313d6250c1328c5d0c66247c509899f128e317c2ae85cb03a612d462a85bd18c2054c631866b112a167c3e48c6483a7184c2c7855d0aee18cc0c18c5f18ae320c0a9879f18c231242de814118aa2dbc11c8233153e2f84335852f113631646328631019613b440e81d3111614622c7c18300a2316c2d785b30b6a317462a8c610d9e163c641815311b61e442b0880f10320d3c792458f98b616bc62e85b30a7631522becc5f0aba163c641861b02a615dc630879f0b7a16ec6248c5518ba05045b7823904662a7c5f082d3021e14bc2be458f8c3215d42bb84b518aa16e42de8c5d18c21e64624814116de08e41198a9f17c20b4c294810f0afb032c62c4265831616e42dd85af18aa318462d855d02a6320c30c8da10969054e30d8d8082a3144462e8627163a054c26f815118ba189c32989b713d6248c2888b1d02a6137c26a875518be2a7c12382d300aa067c130c10f0222031c6ee41538eaa317c62e8a4318aa155c2a786bf00b216e40828119024213ec3298067136a26dc50589eb1282266c4f484dd0e9e00bc132809b0316242c2be8a0111e904062ae859e81e737ec026836a81cb176c62a4051820231740728d8302a601440b7816d03be077462d8c510c4a0dbc0798c5500b2062c49f8945142626044d089bd0ca6193c2f1860d0b1e318c42d8c65103a07e2079c15300a205b4628836f02de316c6c180e50202317426f80f30316015454f8151824214fc27e8c5681e7189449f8945142626044d089bd0c9e178c2c787af01e3176c630405182a6360c072810118ba054462a8051023203cc0788a9f18b2310402a8dad0c4e247c4928a131302267c4de864f0bca182c28c8c570e1e14f462f40519b06054462a84e900a2098462881570b9a316a226c8f1002905460a980e50202007c0a88c5b02ae13046288c5904c203cc3218051024a091c0c681ff08aa113414741518c5605426d6c0f1021e0b4462047f38eaa155a0a8c4d502a6360c072810118ba00fc00f8017148631845df83750d8215fc31f855d0b4e1fcc2f086290c4e319462c87d701e631440a88d931166317c29585390e52315c54f80bb0d5e023403384d31b0f361c00a4d939b2219523f9c6c106ea1fcc3298d918fea26d46c5ca0b14111fce2ae863f0d820dd402c88a9113a318c632881d0c361f4c3ea8d8b0c9e26d4505899b141213742bd87f29b17186c522860f0c162dbc62b818d0c0e212c278879b0d2918ae6c185ce82a703940808be1048a016c08c862b02a6314413080509b0b173c630462b82020394120819f048a048462e8be10c56360c6c28c5b1b1601642608c590a5a14e462b8c5f0c161afc32789b51416266c27e84dc9b1b17ec2924d8b823204840338c551bba137a6c2c0e50202091462e8be10c56360c0b98c5106de36126c3cde911e136162e785cd18c2315402c818b128a26044de86530c9e22cc3058c5f0a8a315a6c1c0e5020231742dc85bb0b5e31546308c5b00ba1b3c2ae84eb096a1d0c12282410a9618746418d818aee1e423a1c63f0b4205ba072c10118ba08345f080e5030a16bc0b78c5a81cb040462e820d17c2085c5b7818d043e2a7c07286210e8301fc05545d58e861a343a040e5820231741068be1042e2dbc0c6821f153e039401085d518b214cc29c864318be07dc0fa861d02de05b462d8bbf18a2320c3c88d8111423194229881d18a621241f98c4905da0c226c0c801118e1ecc6324c8398be315c3798c628bab040462e820d17c2085c5b7818d043e2a7c0728511190617542a785170ea91756072854b0a2e35f46328e8f1002175462d858d0f6605b46284d7d90e207d44394c838202317410f8a9f1906152c2ed8c5f11663182641c10118ba08345f08c55030205bc38ac4c118b504066c08c5b020214dc2a48c82820335f454f821316de08245f0818d0c72360462d801f002e360c05d81091bf603cc078858d02ae053c62c8c4118a2130422c8c5518ca151c38a81009b0714ec2948c83990631526c0cdc90c6635f400b8a45030a37ec0b78be1039e08241018a9f16de185c2d485370a92150c62c8c550a2e135c43984bf0d0a1a1c7874d7d9b0235f46fd8d8318b618cc6bf8d831b92316a6c1cd811afa37ec2c186669b03360462d85490cce16cc62a4d81802e29143198dc90aba16842cf8dfb0a6e15242a1854d18b2315428b84d70b7a1adc25f8c610d0e1f2476d4d7d953e007c00b865b0cce35f462c80cb17c208cc5b780b70122315c29d8c550b66316c0b78d7f8aba16826bec6670cc2005c52285290a5e))) (q (ReplayFast.packedGroup 6 0x182c2a580c1153e18bc58e821f0ca209144db89eb124618d442f86bf18c216ec1ba84df0fe213f428b826702191afe46c8c63153e2c7410f88010ff216bc41c8c5b0376189232cc08d18b23194227870d18be152c54f82d318ba21746d782450c6b145c0f0444f85a63174632844f1142225c44e8c5f18c6318429e854b01822c7431185db0b5e316c2ae8d80889f1354169844f0ae703c458e44ff8cf21e02227c08d0eaa0b4c2aa844f0242315c62e84fd09be3a3c4738b1d0b5e316c2ae8152889f0b4c62e857316de113c0c684fe8ae70b4c62e82171639113e1698c5d089e13fe5f0820d1639113e046875505a6155403085d505b2315c74786cf11ce317462c8c650c5e039c09484ff1376285422781f50be6054c2ed444f811a3164317844f10c2206c62944ff89da182c4dc899d0c9a13ac27f42d3811a3164632862f0c6a19ac32c85730a76151c2a48c571906317c54f80c109da236c38682d318c2175435e874f13ce284c4cf8a110a32032c5f0818d03ea11546dd88628ae718d41658c65011a316462a85730e1a232462f457398aa18d432f86590cd60b2c0468a450eaa17542b9863109ae15742cf85a10d6e3b6c36e86db0c0e1afc64184bf0aee211401c88f3037e2dba35fc133011a29142a18509097a2a7c08480ed1bf601d476846358c6a317c2a386bf1b9218c2060ca9f0182315a35fc63518be151c62a85411286315426b86310c66291435f86a30f2212fc309855d0f32005c00d85a90b3e16841df87d1046605d235fc83318c6185442585fd02a518c604686308c6b319444a8c63113631843c8808d0e8e3164632870d112a318c30a889b18c218d42ee880f0d6e3b6c329c821109518d604685d90c6218962ae85768ae71a143438eda81cb1ccc3978694811b03940468c5f0ae6189462e86670a5214dc31a8dc90bb2320c54f8c5b163a318402882130412226c5b78be118ca063440e865308b231440ab86bf08a63c943cf8c53026a0bb462446bf81ca023462f85730c4a31742ec8c611136319429b8a9f0cce2c741048be10c6a084c5b7818d0a52320c40e86530fd2329443f4653911607d4783462581ca023462f88b318c222b4631861b0f222284632881d109515ce3128c610ca615cc62e46538c4a318404685290a5e320c62a81530aba316c2d98b1c81832dbc04880bd817a006406046258c4a2c72132c9c90d0503960468c5f163a039463086250596317474786410d7e315402c82650a5a13bc54f821f0ca5099658e80e518c2189416586bf177e157462a808d1d1e190442b8c5d18ae15643058265041a085c5f08b6f01d206340fa81f70e15099602c82cb18ba0dd462f86bd1b2617844da8a0b1282169c13246bf963a03946308625059631740468c5f0a4e14cc26f8c57153e0b4c10f80550bc226dc4f58923124918962dd85bd18ba14bc62a40e5811a03942b98c5d0a52236c6414573963a023452286490b7216bc62a80f118b614cc641863b0aba186c54f87910b3e15cc10f87c30f9a12e412282470d2a063427a88210c0d039631280e48cab282c4a046258596317458e808d18be0164312852d09de2a7c10f82450c86194e35f85e18caa178432946bf85a61afc4db89eb124627a408785250e9d189662f86bf100220243b082cb18ba1f9c5218c571906182c41788c718ca18a432689b51416266c26e84a90d621e044f78a0d137e1b9c341408d8a22290c29c852b0a6214d454f8c5718aa317438f808d0eaa233c46c86d518ca318c37c8b1d043e16e4122880910021d84356885f0d0607744e08a0f04d316344c88db2811b1c7c2958c570a6a31743058539153e14c462a805704d235ec046864118ba2a7c58e821f048a1c9c628881f0f92316c31282d10c9e25164a289811379207e446888508a6116c3e2c82705211c9e22c888d0f950b460ab836f031502362988c550a6a317438f8d7b04d214e454f852b18ca217442c8b1d043e09140ee81e10c86173c62d815718a21f3c22a808c84d31c7c29a8c5d0a62315429585390a3e3c1c393872d0e5235ec046ca9f18ae02342e78c5a811b31040648be118ca31742bf808d10b616346d781dc811b3174632889718c631040648be10c520b443058c5500ae1ff440f8c510f8a36bc3278d91136a26dc1348a0b13d625044918111012202345b7818d0c462c7442a818b07c20fcc20a81ff174d36be10f8b1c9b23182c02b864f136a26dc50589eb1336248c26e892589fa044240fc7fd18ba319444b8c63066a393c40f861b10951c7e29a8c5d18c21c7c49287548e3f14c462a8c610a6a31742db871f177d1fc66c8864c8e3f31843f88daf0c7615fc28886af0e3e36ca6d7c53518ba14c462a85b70a7216646d787e91b6a36ee3d68c508e3f1abc3f885350e8e14444c78993141a28044e689dd1b5a215c38b871f0da60abc149807d0a4a36926d6cc6118ba1d1c632889d11ca1b5434c882f0e0136163b086d51ce51fc62988c5518c21b0429a8c5d0b6e14ac62b860b0a721d1c2888d850c7636b436a87f11b6a1eb46288daf0aba169a6dac6ad0daa15fc29a852b18ae14e43a385111486319438b884f13ba318c50086f91326270c34187a918a236bc6d9c04509a536be62e8a9f02e22c7410f82448fe315fc2cc87f1008a1abc50484d31416264c4da8a010c9a) (q (ReplayFast.packedGroup 6 0x6ac0a54e9183da05d2742c2af0e353a0e47b8de7052a1a446d54e0f9c1e3a0609a83531cf30e641884e778daa1a6c48d4e758d463672739c1c908c139a61cc828e9cc728044ff87b69cc30cd47924a7583da29d272fc1830b89396e3b88d950ad20c441cd86069cb300e42b88d950051392e1898b6493f728344fd4e49839210c2723c12d034a38fe0c081449c7b3b0c4ef4e3b91ee02da71cc47d0479248e0e581851245189e125862705f538de18a8e338356050a62dc74718b538c62188971941a25c2716c1e1128538ae03681eb036a0e2c0ce4e2384960c540d382fb1c332fe40a14e0d90b21c5a703c829111d381623e84629bef009407c4deb805a37960c38dd69bc72ec44734ddb83b605da497c9b1125e05126ecc4851d1d375624282449b9f27744e1ca011385373677389dc9b8b1d9c356885f06761edc75f82c49b8306440ce4dbf80ce0262484ca0f121136ee22e873908c136d63b8834706ae1b7c4e4864f0d4a0adc1864daf8dbe36426d6c1ff027206641884d93833207d26c8c071025e092c17d82ff062a0e0c4f44d8583ba2b526c0c1a7044535f66f382949af70adc3274cbd83960362652c5710c0d0db630e80b886d30da4137836c99070c4c0fd4c6587062322630c3130f1131767518cbc98b712145d988ea98b30c4c18d83871be9315e1cc8c559d460a421cec39d0ef20c42629c2af00e20a4a628cde70521312609a8f2496df069c0a54b4b908a123c4754b1d8532334447b4afd897618b254fc76b139129166f3828e933f1dac42b885d133d290e50689d8942b01b408981b10171284647b8292941315b44f5c5670c0d27a647b829493cf13d472b49d38d46272636f8694936f1dac3fc89b390d63b7a4cfc7f91dbd267616a82ce8abf157c76f481392b2204c216499b8eca092c18b8e0c930f073c08480dc92ff01040e8815a928b0c6c0a4494391f603e24a0c485048d2496136827b06c9248e02080671d223ac247cc06d017523a630e857691bb00e469442f98d321d9412583851072392c17c48db904e222a46cc37b1031234641983da919f0ad414248cb81de00a2327c07105260a8c32748c99d4632a2463ca01130e12b2431c1e1048921866f38daa909f07b40bf481f86322a54053481b8eca0c643c347f59002137453f833915291e366f3830a8eff26044bf474f9dde24a23a0c0310d3a3b942584725834a2bf238fca01130d17ae34c85ea8e2b00c434e81490e2312c4386c57312591c2e0008148832f190c077819703e91be618988dc8dcf2ec41c484608d831dcc43c8e4e8d7f11f412346bd802a19665a589828ca3092c3f387fd0eca0c5c41a869d1d960bf215ec2bd0509193e15382848c9b06641d346319d461cf2317c6891c9d18b66d280288c571dac3fc8a7e8c4f257c0a4860f936224ba306c8f900290cbe127832e8c1721943b98e4e8c130e0c230458f8d3a00c41628eeb096115ce4f089888a3306dc05e44ed80e202e226ec801077f21bc3ef42d38b06011426642399bf6247c5a941d38d9e2062085c1db048903c602880c1148a2c74078863d0216074c2cc8dc90b9e317463088b311521fa462f8c630f361e3440e88850e4a08e20e9cc550aba030431e85bd03a5042e078855d018218f458e85cd021631742dd81d398c2167c3e4410b81e2173408580c10c7a2c7402885a90a8e152454f805503a503c658e8c5b0c6203c42d78c5d0a8e163a078cb1d0c6213540468c5918b618b402885db0bae03c46308c5d18ae22cc1ba860b18be152c54f821f00aa193c10bc94503150546012817e8217014406086130c3a186c62e8c63077e22a463087c9101e1e62028c0c10216232c4638c5d18c201442dd8b1c80a30304085884f11960234169854f09be316462b84ed118e318458e837518be1af410b89b5141628243fa87f71366284c4cf805118ba189c40e861b0b9a316c3d7858d18a2129c2bd82010ac205dc22c888f02a235f428c42d38182042c4638c61163a0dd44278c5f0d7a085c4da8a0b14121fdc4cd88cb01e2187c26a8059177e13742ae857a842f2c740468c590182042c4658c5d0c4e1784326821f041a085c304860b153e2f845b78c57031a1d02085cb1d0ae60b2c62e808d18b2189c631860d0c9a26dc4f58923136a282c504899b05a623ac3aa8c6114860dd408584d50d8201643fb87f509ba1d8434c85170c5613ec27e8ba90aa1042e62e808d18b2315407884df0a96315c27e8517153e087c02a810a8ae70b4c6308b1d0b7a16ec62a8c5d0a76151c64142d38182233c4688c830ae603044678c8309f6234462e87e710ae023462c84d50aae041426084c318b618f43e4810110121d8458e87150f6a085c5018b6f13c202ac486809c8183030462a808d18b2130c32c865105a631740608c55163a16e40468c5918ca18bc52185cf18c23a3c47286c106ea1d5441787110d7e36b434c89cd13a628344f089bf12d6361434187f10efe183c62483cd11d11afe16986590ca231740608c55163a16e42e788e50c3631841ba86c1108a1e343cf87f7189228240a0831514162dbc65189b50386178232cc0c10c61194663282d318ba227463080c118aa2c742dc85ce8c6b046407f45a58ff22392227c5f30b49043650689bf0d0503060468c5918ca113c3868c5f0cb20b4c62e853d18ae) (ReplayFast.packedGroup 6 0x20c3b889c310d2210c41e85690f3e148428e8c4894eb2bdc303486981063824080851109aa1abc2c084cb131e28344e184a1132a278449c8993140227744d186d50ae212ec53a87210a5e14c4290851d1dea01140c18db11c16171421283350fce396c434844a94eb160442f8a75008a060c70587ad0b89270e34d88d482a3044c05c41019c12020c3b886af0a22135408085330a4214744e1857f0996264c50089dd0daa1d2438b815110ba0d542b885690b4204d41ce89bf0c0d3bd609a8ef39bf618b26b2c99513c224e44c78a0d124e01140c1812d1c16050c6b0c3350626235a6a3c13502e9270e0418e09020214c429786af0a22135477984a10daa1d2425d88cb0b060b4c6a389930f2228044e18146919703ec09a8dfb119605fa6a3c7490daa1dc43578d651ac220dc44b83231a8e1c5a779ce09020214cc28884d502a13bb607d8eec8203382404186af0a2213543f688590b02132c4c78995141a27844d18a030f720cd429081010fda17140c18eed826a37ec79248d580622352704c5cd1c113b9619a87a09c13020c70486af0a5e149c299853109be1a6c50a8e9580621f82745c35509b929d66fd8a749c13173426f869b0a3a148404186af0a2213542b685670062081c557858d007e04d475881770c0e03bc07b8de9874a378e37082969b9f1e9c3d58d499b9e1a0a6a3c6af13ba28044c984cf008a350609a88609203240400a4cef8c0a21424e7ca0f139d333e34d8aae9893181c6ca8af7874636aa50ac03f008a276607d8c48931304d44c449c390ae21741aa87de937f0d541cd83108edf2774240c9c30d05051e4ee87168107020c2408845062a20f442184d50a22149c4df812f0a3a148429986af0ede12842b484bb0c0e3bb403a8315025e144450a80b9030e069c0c6818f028e249c506898f1e1a0b4c2bf89899bf605da3b7c51109aa00c434d85751b42081c55784b10ac2160c01f898913c224b40a481871bb5120626a85110a5e14c44df80830daa04bc28e85210a661abc240876b0ede0fdc66e869b062a15c44ec448189aa144429785270a6226fc04186d50a66120466786a319ba1fe44758b4b0f46061c1f283e3017a069457b8aff0de62c0266ec6af0ece16041fb84cb132a27845018cdd0fce1ed442b885f1bc5337622588eb10ae2ec419d8e08999f1b5409786af00621a6c1fb84b10ff226245a589e1030e24b40a2819f034a332e47b80bc89031354288852f0a4e14c44df8083025e147429085330d5e0c5424086a30ad215c44ec87f9089623ac3d1886f08d20df475c8385005a06ac14f814b078633164958a0112d1276612587670b0233142658383070a26446d288fb141e0a5c4ac86e105f6181c19e81e71bf603e2240c4d50a2214bc29889bf01061b5429986af00623b1c765869b07ee081c55784b10ff2160c01f8983089623ac506885710de276424a872103b636942404cc584961d9c2c082fd0996262e6f489588edb1a6c6de84fd053e262c3b68706979b120439043f78b02246c74584ca810726fc28e85210a6214cc293852f0a221354756874902a2332c04183f7108212ec2b4860700ea1c945e68c6f0c96075c0d9823e97a704cc0ce4bcd87d60fd444c864b034a2f3244cc1d704851c960da80b88107135429785270a6614c44df86af0a223ab43b586d50e92332c0a886a309c61384097851d0a4212ec2b485711d2a00b439287a30fce1ffc0418ccd18de225c38b89dd1402264c4958f0d0b5e05140cf8d571e31020e288824b025e00b40418dfb1d5a147429086af1132192c0ed8bd3112e1c5c4ee8a01132624ac78685af028a067c121848b1b4a0a9466780f897a735245718c3b01222f4c1f483dd0366346c6798607114a102443c8d76913335b46628d4115b602445e683e907ba3444677889905da33746b747258f321c946668c6f11522b846a3809318e93a5603680b9036e061c5aac64b16a9333e15f828498df31bc6a0809315b533366a48ae3012631da041c1831dca29f40418b489997144475681510e921b5441b83150b5a15c43c8879f10a2332c662881d113a333a2d6c315025e1abc6b68ccd0f3235cc2d685bb113a132c74a814906bb0d744c741518e921b5435780310d3612c41038aaf130615fc2c1803f141a276438b871b10ba0abc0f6836102a203e2777c69b1b7a13f44c5876d0dfd3bb601681ab0296249c506898f05a637ec099862c9dd7076c24e81ec9dcb01146c382d28e4b0f8c1f787249dc7079c0ba4ecb85020a0c2754ec784fa09fc2754ec383b6090a392c247030e192c3924e178062385a756c6af0ece1fb442c85810f6a37bc26549bf8a3a148429885330a4e14bc35784df1d5a1a6c4df8843107a17342b380310c0e1f840228eb09d77092c1c2833905ed3ae6195824f04aa23e20b1c1a702c526fe26f852f0a4e14c4756869b0daa202428e85210a661abc26a844b0b9a15b42b3803109621f844c18045141a3ac44df860712362192756c5db09be14c429985270a5e144426a8ead0b9a1d2434d86d50d5e00c425887e11306011450689d90e2e215c42e8eb386c21f7a758cdfb03ce04cc0bb4ead89be1abc754c5111d43216436a869b0e92246c6e7cdcf0e2d3a7e6b78d75115235da711c12f1c453a660db823c9d2f290c4e646c98d921ad434a4e93862a))))) (q (q (q (ReplayFast.packedGroup 6 0x9aa124c953049101ae482806a802b23f400a48f591ea0052476c8ed00290d6e3a4835a971314245c443f78d620fda491c1091245189e09786268ca3194440048e180622382559c12d156539d678f88ea9c1b38340f647bd8d5a1ef2723c02d1c8d1fd619a87f4976b0a7c5da423983b608e2498c29f1261030e32280c296f3092c5bc48899072222272dc0451e55232e35688ca9bc30a7c72d41018d620402392c06f0e49372e0988eba98b30c6462c48d18d3223424cfc85f133d0c2609a83089a5700e46954d9790d6365a393c6450e4d36c642b8f289b3f01146d84cbf856232fa126cdcb00710926124824c85fb092c17e42f784960bda17dc24b05f50bfe12582fe931f2a544c746318dbe18c24dfc139137d36262508e74936f1adc4db48dd89422372686c0791b110bae19c82ea897f128425f44f9894613e254fc3230ee21e8c2b685671082181c6ca83911b55265627484e70106017c3b889590ffa367c36f86b71dbe29fc39c83590802193a4c7c6b706aa3c4a4acce0b00861ac429785270a6614c426f869b1d29246e6d588d707060cd421748f185820adc14247378dbe1ae439b864e80bf382c02180830a22135402f84a10d4637844ac891b11e2283c4c884cd099e16043558a9e92b3378402f86a30942382c041852f0a62147c2b48f3709aa1ac43b38581177a167c4c78991132a283450789e11346256450186cf1a1a211479c885710e60cec3df4f398ece239c2258bb10fce0cec3dd4d0d8fda16fc3da864b114a216c450847d1a193cde3b58f358d6e2722799c8f7017d3cc63a3844a9e5704c419e8f058b1a05826f0c05f0add246e125812f1bc11b3e09783150cb31d9c1258f0505f5017e1258e0b00861354795869b1e62149c299891b0d9e13ac02f812f006219642588983141a23b400a806512af23dc05d491b92361a6c04186b70ed6092c70580430a22135409780310cb22abc258817b0cf2260c2bf8a0d14fe3b7c4ab83350e5e3642798c91b1e56020c35b876b0496382c02184d50ffa3c4428d86df025e196447b807112060a541cb8a088cb336f432c8de09e57246c1258e0b0086020c28884d50a621a6c0978031062a2abc2588679130628344ab82fd0dbe0e143184f2194ba272278fcd1b1a2a22cc68f4f1d8532067c05e4f1b8d6e0cd478a8f178b3229fa318c6b710fe18c278ac6b7066a0ce4789c87f08793c4631d86411dbd3c267518c6a9383215c4518ad2923713542888e0b00861ac42678991141e27044ac898f141a260c3b380830d3636f448d86d300e23c2447b82931d460cec6c84f0989aa260c6de83151e1131961c28c649e131d9c125812f1b223c1617e833b18c93bfe08480969dfb01c414a4efb99ea20dc3844ef98942274a77ac02502e93ab641188509d23187c428404b8942012a73bc85b0f6d38ce09a8e0f9bf60d4c7484e0d825a07240f0818102b9382e0418f0699bb0e0c4c88a0f11e2005403289ed8dbe27b25aac1db01f124364f0890c93db2ee414b49e78dbe2ee45084993867a16b60228e0a8107144426a86af01060b24021852f0a4e14cc298898f132626545068a0113c2249c4b2891713ba24e42d6877119ba137c27084e313da279c03386d516aa04d407d831111ae3a046f3838306260ac414f81ab1c070384390841707852d560168771008636c40c1812d03a20e645d383131c660c8a4f3c9ed09421dc401c89e7026a03ec46b88dd00e2013c05d82a316c5279e36a82c9132a278449c8993140227744c78a0d1346010c35785111b62060c2c187e503a217042e287e713ce1d2444e871693db1dc4164899513c224e44c98a0113ba1abc28886d51196383c2c080431c1636c43f28341039237523b4c5e70ed226b450589ec95fb074470149e78d5e14441cc84851d1e215c32087210a4a0abc4f348cb8daa1d2470647bd8fda21643de45ad89aa020c1648991141e23c44c78a0d124e14c429985270a5e010c288824b11961dac66e86a309be04bc57e8de109da067c2d681b7030e05341898b550ff2384642287a296ab061c3a48b548b5b0b244c88a0f0496010c478812f15fa378436a84ed033e264c50089dd122e25644c78a0d12ca249c35783151cb6052c0a68003030e16b43fc8e1104960ac41c280e10e4210a417b4e1390de3aca704c315025e092c3398e131c1116b618a86d50d5e1d2441b87170b5a0f3442b879115a5337604180430d5e144426a869b19b9396e14c8071017538464378dd899bb00c45574163825e058a624c7490e2d232e12584d501060b244ca89e11272264c50089dd1322283c4ac88f1131e283449385310a66149c29780430d5e14443b388cb09be04bc36a83f71c222bf42b48c4919ba3784704863b0b3d37860338de099bb3ab44228cdc9c1304bc125831505f60cd403880b9033e05340c38d8498930cf47054afd805600e403380149197135404182c91322283c4e086af1ced04063b3858d067a1efa041ce0901061abc080863b119612846bf81351bf62bf2465c51109aa15fc34d8031040d21a646b831106260e0c1e541018daa040470480830d5e144426a88690ff2312425084bb119601141698993132a28044f089dd127236c470583350fbe215c43784250e41312634d886901061abc28884d5006228545574af78746181a434c1011c12) (q (ReplayFast.packedGroup 6 0x23c27bfc7550ba93df65d480b89ef703ec7274f798d6e1b7c6b04f7789f615427bac12101793dce26b84b0933716044cd8f7190721e024cdc9ef13ea3a242b9899b09a13dbe4d68a1c9edb16647094f6b82423da6333855083fb07f42fc81c09ecf01cc27c4f6589f612ca741c0711d053d8e40586d09ec3155c2a8874709f61bfc4e689d1021a1c7c00384b29ebf1d1c324854e9ebb1b7c4f4c07113d13d6e24089d09eb325bc4eb4f5793a21c0a7aac57313ea1c7c4e888391b6e1e227a9c6b7152a0d5443f898f0b9e393a7a8c96109a13d3e41987809e9b0d040e681649e9718140ff47f38cd61fca7a4c84918393d1e34387449e8b01b47684f4387b63d0627d8de09e7f37bc2684a1b917a261450d4f3d8596153a79dc2cd01fd3bf636f8efc90ab13444cb89f6909b21542f7884c9e731d5416585569e3f14146978687097d359616c82ce9ac321ac7874afd8bee17f42d049b9856e0a4a4d9c7610f7635843c147418eca0c5c052cc6505f9020e6b2851109aa017c041874100863c1c3a08045026a003401f869d005e12c44c18e890d5e132c2bf89b301f602924d9c69d1e3d1d0634e802f0962260c74484cf099a1aac33c86af0d6215fc54a89b30e821b7c0338afc8e831a7425889831d12133c3588a950cf619e4355898d120226e4095812d0fce03ec40f874095fb019457e4d6589aa017c34e8083005e12c42b989f5131a02cc2888d650b6a05ea6b2c69d005e12c44c680b3025e0c640a581a50b1e0cd44c18e891aca010c02281db15aa15fc2cc8f2b8d62132a6b2c69d005e12c44c680b3025e0c640a581a50b1e0cd412589831d121334476857f1aca019c794c1db15a93c7e3b08e009d6f166407d8ad493ff019c08489fe997b019c0848cbc952f04240fa81cf152d3a5641c876c9c4b1adc14288f106c6013c1314e0b85320a4a700cdbd0daa22444824df991f60a5a0e9c131067a0bea041c05f0d3a13542888083006223540bd84b10afe160c4c1898d0ae63a2405989f50b6a04d40e980fb1c1516d60978319103616d40a4473b8086160c336c1850e75074e54a86b71e0e010c02f8ecb0d3a1354288817b096215fc2c1898301f63a243368a7f03a621aa50ac57f1429271663280a71c8a3802053c7651d6d020e02f869d09aa14444e280310962260c2b98e8913ea020c2cc8df9152a04d407d80a71c161adc6ed8a7f10661f9c3c54e0b8d5e0b242678dfb014937e634e8031096215cc4fa89831caa290c3b2812f0632163c40d82fd0f120cd43f388330fbe384c42b886b08321abc791408389aa017c34e80310962263405989831d1227142888045155e133471286790d5e15fc6b28a95136635a40414ddb90d6200476f4db58d5e3c1a6b4c12d033e38fc0db49b38d3a00c4258857313ea0c6c3a087890fce20d44d94d65825a1a7401884b1131a02cc18c8df90b1d358e4cc891d01c1020e47b80829a8325bc4c64bc79cde133a509c6b70ee621dc76f4a0f8d0625724e2c05f0d3a135428886b10ec2271401884b1155e081c448803f0016003402180450afe241403681350da6283c5098afd9772379c14b4a138d3a00c4258898d01660c6c0a581a71bb5283e02f869d0ec21ac426a8031096222442888aaf001a1b544824a0d874a0c42505c85f13c12806348831093ff073c06c49f18086163457e49e186821efa4e2c05f0ec21ac434e84d50a220c642c780310e821ebc103499b800212c24acc33b1335020e29985270179017e02f80830ee2256435b8ef912b2066c02f87711c16020c26a8511005e27144f083230d3605ec2c18d4093c3382c0cd806709aa277e0d5829f1bb9272e4c889671b79271601786b700ce010c3b884d50ffa26e44c18dbc93733a2426784cd0cf615fc4768a7f025a03ea4acc19b1c16010c02f87710106135428886b1099e266449e89590a66147c298852f1372128435184e309c203944e283231bce36ac1858135138f0cd42d649c5805a1a8c25085811322258c494890900ce1dc414f81ab012e027c08489c31aca26ec4e288e708d2124c4e4897b0d721bcc5b185690ae236ac2cf83a3038a2f1a4e2c1ab0ee220bc421897b08d23a3c1238793194607124ddc837137621a24e1cab3026926ee4bd846f06a526e628884d51c16010c35884cf1322259c6de819a932b36f426f497b87920f341c18797862636aa39bc6810f7d066e02f87710106066c35b8ef90106066c35b897b00be1dc426a869b006205ec2bf8583026a03ec53f8e4f11ae1cbc3cb8a791e49066e4bd8e0b0086017c3b8808309aa14442c084cd1d12268c4ca84a10d4600e42b880e50a661424271851f0a3614c429784e10ad2167c0cd87e70f3217140c1813511ae0dec39b8db483371dc44dc844b0f3e20f46ca86071b56064c0cd80b893731fb42df8d63114235a24d8c48f1bce0fea4d7c1d11b3d26564e1897b932a15ba124c97b049125e64bd897892df25ec4b74015936200524a8c9b112a1265e4d889968d072784341460d93c218324d6c9e113bd23d650088f4925728044954985940227fa226ca0f0899260650789f092cf283c4c24963941e259a494ca0f125123b650688ec80d726040354955937626e2135ca0b04d5254e50989628d87272c3614683938a1a0a482c9c70d05179e4d785e691fb26b42f3426b92aa) (ReplayFast.packedGroup 6 0x6cc0ce50cf870e3f72865d0c7005a07cc0d2818111f6432c86690c2a19704b401688fb03e6432c08280ff219b0724022812d028a1f7449383351d5638346cf857f0b1a1372865c8fb1b4a37e41c4828f0d0e0a6484a50c9925605120f9c1f3218f078447d8634a18b369482450c3802e006408141f383e642c2860c70d0965428e1aa8387214542fe018881f0eca052485ec0b304c942ee1c38310a1730aac47c50b3807242ca85bc8570e3142d60188414a16714242a984bf0d421d72858c8fb18d542861c38ff1864628963b88daa83e7409451281a5005a04b40c088fb1fe207240f981eb1b4a37e48508cc8a15f1ff453f50a187120a3c37186e105321b540968145124e24b47558ec11b3e3f545044ff191f63fc46d28df911f633241c4828f02061a1c36987490532005c84a8e9d8d3613f474e8702a12b00b425f84fb013a0514495890a944b2894812508b830e0512512c58d0302011409686b1034a00b485081a51b4a412442c909511f60e241478df90da61a442c68181020600846d5832307de289484550ad86c216646c250ab802e0064768509789ae425a854c387152a3f72853c187214b166456a50a3952a0c42850c14515a2383284fc387152a0c2a84ec38706a6117284dc57f02ed42663f487610f69425e33382449d7f1d9c0808ebf03a542560c081011276396a849c12d008a1832848c1ed15a9423e01681a502954236191830aa107420c752508b8fd21d8434c87b521131a0c50150878d3615ba7eec1351fb9421603681131da1375e0168dd6a10728144d485c2a10319e417f464d8d6e2ee47df8ca901fe21dc3264f3b83c23cea83fc61510a1126624c827b09353d0e41b8f4319a141f63578e891486134c38b871b0afe215c15787e31cad41ee34686b50c9e0acc1425079975241de47d80fea0eb1a6c25850178262010480b4fbf8dbe3efa7f5c33d1fd541ce21880d5085d370603d81e9073e3702838c4d31bde1ed26f8cdf109a541be19d8767026201142c682ff12be387c70e89fd1e9a040408c885b0fe53fae3b38131008a16347f582fe93ab0a7c41b8cd113aa275c487896f013a0f24082847303c203fa836c6d5053e241c4e6809d19a21c0c08282cb200541ae75f87bea0d3419416440238d6e1dac6d28cc90dbe2ee414b82930e7e1d1417088770c9a040c01189c90d4a0ab2833c6370b5141964c889671fa5418e0328383070a3e8282bc6b10ece0e1419d9056a0c304148014eff8ece010480f41a980ce06a477f4f9b8fda3e6a6fccda5071237e27f4cfe91271417e4e4834f1c4b1a7c712505d8e921c6282dc82f07b6211282cc24b02620104480505790be1efc50189fd1bda387c82b4f138d6e0d84789484f9bf60d84427505785fe415600584d0a0a721bc21c5051808204c4817866d08f911ee23d837b08c1256641c83170dbe36945dc90251bf633d414b83850206076c326846d10520f143a289650d6e39544ac504f921a0262826c9f50ae640627f6c06702123fb24dcc6df054226e2825c509017d39ae34c8e6a91fb09ac47e504987123e82735c8331cd5332636f8ea3199140be098902e9cd71fbc7355047977e41162bf84d2a087215c3ef5041855e31aa81fc4fd005e12ca81ec45f08c60cd40e48164a0771a1c14a488991121e0281cc37d092d40de7518f7ea03f092c098901ea06b1adc65f4c558712315280bc1d1202d40ce082812103960372818cba911f140be0e8833902c940b6070902b9d8a10ca814c57f1f61409e2c885950c0d40966fd8da511f6408e0f68102a04301142c184d0a03f074c00a895ea03b387c4fe8dfea037135c55750198d3a3dca80bc1651c420bfa80ac2af05620e241484c8385fe0bec1c18c82a027043421d50118a1212fa807c12109d9403614c8121016d402e480898d0965402601788f4a00f0b340814f478d0a3d1a802cba900da37ec0f68ed0a0071d1c2ab4ff997623fe2800c7470e013ffe2bf8f249dc32ea47704ffd8b323c927fdc1050242072c06b4ff9900223927fbc74711c53fd641987889fe737ec07e4ff1820a03fa7f7c57f15a93fb60e780d69fd725747f4cded09a13f9e3a38fbb820a04247dd4fe58f6e27f44c087869cef1fa473b4e618afe39827f1c66b0aad3b6634c84bf09f63b643834fe1824e19ac3ad85569fbf1f9c3d14fdd86a60c427cfc7eb0ec236ac1888313066a1e1c7cf8dfe9fb7244c4834fd98396042406b4fd7866a37d27a7c6990fde3d3a7eac69910661d243804fd389ae36f27e8c5811bfd3f3e6d9899112ce12ca7e6c57309653f2e15782969f9301240314fc79db61cfc42b82af086d2b6656c846908593f160e6847108693f0e0e6847108613f063f7878a9f733ee467b4fbf97721d127dec61b10a53eee33385569f73343c2608d089f6f07240e8811904893ed60e6846f106a2da45d1814f0c0a21227d9c4fb013d3ec640082cb177d3ebe4008bb3177d3eb608280d69f57074406b4fa9823208fa7d3c4a11de53e966d28b529f470e647d0c6df1d460a5a7cfc98113f93e7634e84b31d9a1e227cdc8590f693e667c7809e9f2f1c247cacf8d13a13e4e4b789f89f2324444fc4f8f92163e3638f84b29f170f24487896c9f13369c14a8383085d3e1e08280969f0b1b7c5dc873e9f071b7c47f4f7f90e63dfa7c0c6a50d3e))) (q (ReplayFast.packedGroup 6 0x11c43258da50c1608b41138105061d182e864894c81db039c2d28dfb09422dc403680391e3e2ea428490110e4a03f476885510aa602e434281ef01da185c16d90e3026e059c859860b0c0d2dc636a86af03e606947f18599210603ec54a81350622235c5da83d907ae2dd45bb84c116e1420e34c86d5049604bc3b2831904ca120477889dd1f620b1417e885d0e92106438c4fe3834a00b434c81871cc2092c09787650632099405981429cc303ec54a813521e9286e07d88d6882b08b41138105039242aa073c5a501ce3e9208ac7470e923f8a073c1f30daa39840738039022a142480888f90aa2154c35082ab0eba0b2a073ce610ade286c2bf8e610daa07cc2d286af0d321d8420a9083059615442a7811702361d64073824b06764236341895d0589039e6d28dfb094204d46f38ef300760c34188817f0d22039c14b50838ec21b5442f874908e21fa44198dc5117a04d450b8a1d13f63b043db8fd5066a2ed220ac1a5005a105250dce61211a15bc6d28e610daa07cc42f85a50d5e128484181351bce3bcc01a803b14360b2c2a8854f02361d641868df506220c743488285057e0a5a50dc85f0e9211c43f4883314364262846ce610ade07cc01681a50b4a1052841c76104960cec71489fd0f7d105625084bd1de604d419d84149cc31b540f9885f0d5e061c2c08e61022a142480885510d4619248414e618b02061c36a81f310be1694357802d034a3984351908d097e006c87088618ee22182846c6af10be061c01681a5094212f4779812b21be04d2730c6990ec23a945018a050d06183c00981448fbb39843db47bd922227922d2c7bd0b4a15fc2c18fb10b4a160c3ee86670232155c3a385510a02141c27d86d50d5e07cc42e90fd1b4a03fc0f181d70aca378a3eec5a50b0615fc3de81f321ce0b2c2b587dd175214242a847dd900206040e68045005a069484687dd066a0ce43fa87df0d1a21944368d0d1b29439e0f981cd0b4a160c23890e700da00e45d490b30a120aac05d50e78ade431e0d281810daa439c4688fd50126088c863894ca1cf2744863c92b1c8d42360168045039a06040d290f70fb90e461c883108df324044f245a58f7a011409686af03e61b5484685a50df21a5c34390c7023219ac24785510aae13ec3a390e7127226b476090e9a1d21c62873cda502321b5487f90f906720abc6f38719052a276c14c89cf0e05431e87d81f28df342340f987bd2022439c08c866b091e154428385010df221143fc88e50ad2219443686071fc306cc44c46f983e61abc2d287bd2022423487381190cd6155c3a38da50eb2154427d848f1fc21b5434c86f9127224d44d68ec11c3e1c6438182af05320a3c6f3833905891be608c8045025a07cc87f90f9066a0ce415f8a951bce0c44185802100360c7419090c68b4b42340f987bd0b4a1a1c3518d0d21f6046433585510aae13ec28485070e8e1be287dd0e700722ea428488f711f143ce14c82948b4b215c84681f30f7a404487981190cd6123c2a8855709f6141c28087470df221142d246f9891e19ac01688570daa04b434c90fb127224d476089290dfe20bc4728801030605140a4819f0df143ee247866b10ae01140968fdf21e2200441f90ff066a0ce420e841108521f7c6f390fb181543fe7db8164a1e74044873c04515a1404601c9010a11b07cc3de8045025a1abc42e8749211a1a1c35186a11066439c49c8a1d046e046487586670aae1d7415a90f8a1d716b46cf87ef081e22f2873c74910ba1b544d68ec10e32439c7ea508d83e61ef43a4885d0daa011409686af21d604648798939211a199c2a884fb21f243f6157871913b6273c468856ea1f7075c81350f99b4a03fc07e81c90042059487bc33506722a5487acde7062143ce08c874903e6217436a86af135a3b0438c82af01fe36940f181d701fa005c25f84fb0a0e140446885691bc7181c6ab8de2a11b07cc3de86af008a43ac08c874910ba1b542d68d9f066a0ce40e48425152a42ac38c84bf13b613ec4e788d11bce4232875c237127224d47558ec1125225246d290f30c9615bc46884fb1c8e43aa879c47103020734564822b033e069447981050a1202e2568c02d034a43545688236a1e3215c7ef88011766239211bc12d046d3f7e2d684291b3d1ef6022812d0d5e07cc2c683410f7a1a8c3b084131416281470e8f4d0b5a199c87847bd83e61634022812d0d5e1ef47ef82cb21e238745028a0b0ec215ba878c3411e9a059408c90ef891e07241224fdf83e61ef42c68045025a1abc209856e9fa30d0476880fd03920abc0b28351135a24e2209c7490daa0d0442f883321321fa45018a0513f626b470e8a170e32059420988bc8f7b0d042c6885f0d5e16b470e8a05141604043de8fd10f721d7c19188451fbd43b619a833b21b943ae01c84bea1d31c0c873c2991b4d43966d28ed0a1c701b402581691da121861918860a1c304bc86fc767067605143df89fb124d420e3f59082a1bb04d419188d6a19b01140968d9f02ba056c2bf858d066a1372865c5830add431e031828483e742c486390cb005a07cc5d881a509fa369481288fb07120a3c09681810532433402280ff08ba118c082833510de02742c689071d56058286dd0bd029543663b3810ca1af04bc0a250d5825a38fa869c299013d432e8659024a1a3) (q (ReplayFast.packedGroup 6 0x2b661ef81f301ce350c7f98e3d1752211436a86af00da1a6c47b8ad905961544281850b221a0e541cb90271f61443671e81f301ce350c7f983df17521a6c03686af0daa211447b8ad90596155c3ac875b0ff21dac14a828f0d0e0afc3d18329064e0a147e4c0331f912b66278812f049600c426b818711c212c46fd8983131a03f44b8810d01660abc0a28149033e0c4c1788ad8a20f1c7c1ff50e9808a0ce43d08e7d9cfa10b256cc2ef15b138f636a8ff30d5e0f7c03680e70d36350c01881f30e9221745d48e3d036e23dc77080bd002e13ec07e82af0e3241867c689dc9c7b2174357806d0ed611c427888f720c21ff471e838317360abc6d380fd0d1a00fc6fd91051f8639f43d04e3d852a0a3c34682af220a1c6471e8434a0c31abc01884d711c212c46fd898301fa290c15787189737441c21944f1839207346fd8ed087bf3fcc6a1812f01ce07cc27883df0d3604646d28bb913da1b7c5a9829301fe0f441ee81c911c21506333824687bf1adc27e81a522061ff46d28bb913da1b7c7df873f05260f441ee886b07be11c45d08b9b174622a42a08b9c89e3039c27e869b1a863fcc3b5812f049600c40f986af0daa41846d284f1108a1fe4247866b16a62d2c47280450e8e215c88686871f1a27444ee90e8a21b13f434d80310f460c4c2598983131a1c7c47680b313a2052c042870289e3039c7f990611b4a350c88681190cce155c2a884f10d0e1a7c88744f19b4a1dac30c850f094613c434a86b5221f1d7415a82a10525443635784d71fa6260c744902116a544263358ec2a0c33fcc35780e709fa1a6c6a1876b025e00c40f981a51b4a43ec87e86850d0e1a7c88187fd20c2441488484b3131a02cc86a910b8b323ec2884c6d509fa1a6c3a4885d08e2442414c82a121fe1c0c74e875d055e27340828aab1c6144266d38f89220f38f438c5105866a0ce478b5061825e440c27e86af0d360e0c14a829705320abc87f9060a2070694018818722033f4c860c70d028941860d286d50d5e13f434d812f049600c4165906105e243040a55061920a120448789d1013a418438150ff8daa1d2442e87031d2e1c6287ec4fd0d3600c4860857ca1f713f434d80311f2a416a87bc3270f45438e0ed81028afb1dac0d28145030e1ff42be4ff39a86039c0f986b11fe601b434d88f721c62ee4873c6df0525438e09788f706761d9c125885f0daa1a0c713895d1406276c5bb82fb1b221edc1c183130d0e1a443f3828f0f460abc422874906a141be5078b769fe707cc3b386b10496039c6d28ff321c62bd48378b52a1c71a6c36a868316a6280c2c68a0a9fe704bc6d284fd034a438c57a807717722ddc4ae895f121a387404e82c3020a3fca871c69b0ece092c01886d52025350e073803103e61a743b2831921c6350c0898c8106720b144ae8e550ae627bc7fa83fe9a8707cc073869d0eca0c6487190e700da04bc125803115f237ec87b859911ee43e416282fd066a0e0c6a182950d5e1b5434686910dc204345d48e4f13063b441ff8645111543e6018895d12be15cc30784b3029613ec0cf8ba9017943de26b81870e29439e18c876501ce1a74125803103e61ac419d82c512ba39542b9868313de12cc3748788a1c7039c0f990e721c6069487b85790b3208e287bc69d049600c419c82c512ba15cc84980870965438e18c869d025e00c40a590e31259439e073869d006207cc19d82c512ba438e2b9836989fa12ca073c0e706d23e9a870c6b10682437e81090dd9cf616b2864cbb3048d42ce2b28606a11f367c2b7508390b61fb43dc4fc1927216b279bc69910663f025b8c9fb13450da65b8836900da00e40db81131c7532066fd81db21090da607384a106d21a8c6408f369ebf128475fc6a31e6d32067af836983e6039c5b8836907af37ec0ed85a486d31d9457a812f06320bf44af8e1d12ba3b04016824b212636945dc86df13da0a4c1eb829907ba0f7c34c83690d6e3efc39f886b0e8e20cc384808717250da619c80450b1a0da475f8165085632025b8c0e716e23e9a7f1c13500953e9e6f389ec96e32dc435180e709423cdc7afc0e703e62bd48378dfb1b4a2ee436f8103052e34340f785690ae2355a5bbc76706760bfa5b8c1f301ce2be46fd8b7100da2c9e5d48b2696e30c643b2812f01ce2bd417e895f0c1e423a5b0c5991bb52d1e0c381488abf15742af4af9808a108a57ac38313db36944f645a59b4a2ee4081442386721e84076ce210589039e07385a51f49039e07385a501da16dc211856e8b6f1dac07d90dc8847061c07686a32022069401680e70ed616946fd81f3025e2dc442287f9028a1e8c49389290ad215c41898329064e39544a585b7003604cc25f807f0a02108c5818aeb90ca21b430344238266215c57a833502ce0bdc2118aea95eb1fe4422876b08721f7c346859d0c0e355c41645b78ae215a46fd86a30ed640440978b710ff2061c0d284a11f4e00d425e8b771ebe0cd417b85b71d6201fc57d8af509822be22dbc18702e21f5c8558b1b168e2d8408284090b6e08b27afc1a51bf605d479281e703de01fc58188650faa181c371869496ef04bc0d288571fc60bdc19a842908222ddc7af82269fc7108c2058bb5844e088c32481050aa12dde0d28dfb087205d435a86bb03ce0a1403f875b15fd2dc60c381a5005a) (ReplayFast.packedGroup 6 0x256634c84fd053e3d5425948c581ce20e41ff831b023238f47978f3b15ea1fcc2378ddf12c628644ac85090aa615443a386490cce1fbc462495981ce0ffc08c8f2f1e762bd471e831b0fe6377c4b4892b005a06ac6f989589e5f0ffc08c8f2f00da00e480885090d42154c2a880bb05c21d743354f2f81ce20e436a86991c7a0ffc08c81150e02275c4b789cd14860c6c0d583cb079a438483c840b1e5d438607381ab005a2744495831b0829432602680fca16f060c86450798796101c1e64ad182262b4280cc92b02953dce05989f8998b33140a54ad183c241da0e3c1c7038921a61be8332882b052c096841487ff039c18d81a707fe21a42368ad100621a7441c8f73176a2bd42f58f169ee7039c41c8ad1006221a423683ff1bf6069c18d8299053e01b45d48ed103ce3dcc27d80bd0aa23dde30b81c29ee71a747ce84b30ebe1d844c6852312de0f1a78bc69d078e25a438f8ee720321e243c5875f0ec21f9c35b80fb1e2d2b46073886908da0ffc0d3831b10721a6471e83cd176a259472a8ad112b312846fd8da517721b7c4ac80fd052604d408d82ad007600a271ec29f00722ea42848de0976b1b540d383cd12d625b4760895119a21c1c38084fb0e8e154c2a781050c920b2c0c3822c95a33f8c097874090d30ffc8124415829604ac0978e0e87ff039c0d3831b025a060443480310d3a050c49689290ae6252c25984fb07fe11b40e68bb487ff0ffc5688f8287ff21a4018869d01ce0c6c0968181034e050c49685731252252c7608031096613ec07381a709fa2ea41ff85511e8611cc324841490d32b4407381a7063620e44348cf51f0611b41e68f7712d121a6073831b0d3220e40c081a70daa21a423681cd1bfa388e49689291d82252c11382230c920414522486995a221a40168f73202121a6073831b15a238f41aa8a95008a060409681a70286249c49689291d563b044a5886903924334468847309f62ed2434c92b12d2249c07388391c461a04476806520f223ec14f8103004221a27bbc92b1bf93dce34388fe9c7b039c0d3831b0ec237f4711c69901ce20e418d860f13ee1e22568c0e706361d9457c8ad119921d9412580e7034e0c6c35786990daa1a0c4968dfc95a316341efc181025a074c19e895f1c463874000816081cf0f7c0738fa6861f226447082eb061d129e0188f7283e73aac11b40e79c7a0f7c25385b701ce07cc35786d515a204648868f7720ba21143fc848f0cd62d2c4728747216d417636a885d20b93dde4ee871f0d3600c44ee8e651c6a3dda772cf650aa138d626b902095a338f41ef84a70b6e011419180e70d3607cc0e688e10ffa2b444228b650d0a44544c18eab1d921e842bf87f495a31b543578e3d07be129c2db804506462a5407381f310ba1d242388ad100da2ea487081cd17361c641c189dd061639447724ad18b6e1a6c0e688e10ffa1abc19190fb17561a1c5b244a787be38f454a84a7026a03ec87a44a787be129c7d34a458aae15443a38e34894f039c34d8e3d07be07cc35786d5094e0464863898312ce1c7c5218eab14322744568848f0cd6155c2a8874709f61c0c37f8299105e43c438c82af1b4a2912568c85d0e9220cc8758ad111a1431e01890191eef12cc568c6671eed129e022812d01ce00c40f9818115a2129c100814f222a260c4c68eab01661e8486a8149034a0c4c0368ba905d63b42568cad103e6073436a86af07be21743a4883308e2431c0368ba9223a260c38f8a4313a21c647ea82af223f0a64522511d8e9207cc42e86d50d5e039c34d8031096212cc26084fb0e2e15445218649142e2302568c6d5008a039c34d803103e608dc5688939126a2ea42b98ec1125212cc1ff8fd51ad213ec88dc299017944666b480bca1a704b402288ec9d93011411b4a1580621a745578a15040d38f61ef8fa71c7a3b242bf85810596434c88bc809177d434e0738e3d1d92160416583df0b1a04d46a1857f0daa1a6c35880310ec2445c6d28de7130626342b9810d122227d4008910f062636ac741869109fa06948698294a21f1e1c3f38bbe9d9307cc71e885f0daa1ac41ef91190cd604642ab87471d92443c4ee871f222d3b2688c81f30d621d847d291171d92282a88cc3df22323fcc0f982c3127215cc88b511983e6039c42f86d50d361ac41ef80310ec2444c09a8da51bce445c4c1898d13f6043405987bf00260cd46fa831106261a440a58295034a23da88bce3d222b039c34d803107fe12cc27e8ba8a2270b0c49d8a0a9c7b0f7c71e8fa69fa3045c08d830c9c7b039c1ef86b103e6216c71e8fd10b1a3fce09a88609fa3039c3a486d503e60f7c358885b1c7a3fcc34d80311fa20464333910f0aa244464ee84fb1f19443e38c910d9b4a438643082af004203f27e8c7490daa218409a812d008a2b440368ba91fa200844304ff387be039c35881f310b638f43b8869b0062135c2c090e1096243b44c189fb210538f634d80310ec220cc3f4878113de27d452189fb0ae642647d384b10982232a6a1c58d1bf604d40ed909a911b22342fb888697571a6c27e8da51bce0a5414b8299055e43fa56cc61d1755226601884d7071e16b21efc3df1132279e03689e691330f7c073869b1fe6350c71e88450ff22ea456c866b036e320424785510486226447285030392078c43288e11411)))) (q (q (ReplayFast.packedGroup 6 0x3c120f1c1d703c601b414986e113d50b0e07382c307fe008c028869b17520bac08a806d11be072447086670aa2140c285855703ae078c01886af0daa0abc16d82bf143e1d64058855d05321c0c88389d0816300dc01980b1050a12441234a1f906e417474b83da8abb1e5c05b880904622efc2ae8a090b4e2bac41e88e491bf0bac1ff802300a21a6c5d482c30d5e039c84290ab01fe012402682af056a1e5c33585570eb2237c2a882a7016a0a14248824291bf039c35782c300462ea41ff80510d3642ac07f82af0f2e0bac33585570eb242140268049004204b446f831521f23aea46fc77116c6235c1d482850d4a09623cbcf431d2e4172175c02305862ea41ff80510d36039c2368181039a238417584fb0aa211fc32482cb044e20dc42e8a1e85d70b0c0e6818101ce11b4011806d17520ffc028869b00621b5417588df01fa005c0108797164225344e882270e0619248014b21830204b4728892b168a0c4c0a148df81ce0ffc011806d0d5e0b0c5d480510d360bac0e688e100621b5415782b511be1e5c87f82cb0aae1d1c38189cd13a2290c755871f0e363b2426084ae91bf237c3b881cd08da006c59c831f168a2c846e34b39830211b424a8b3901622bca175c1cd08da03fc76882af00420ad446f8b730ee20c7c5a282eb1b8f36ac728838312ea10b25b9c1cd030211b424a8b0c91bf0734236838521d11e5e14c8de1016e1884334c18d03850b0e096802300da0ffc0738ba900a200c434d82c311f603f407f8021039207840c0843b21c2050c3b883990f2d10ee493892d1d563b0466890cc87bf0c543b383de85872ea4036829911f603f414780ff002e0e7c0f08ee11bc218840e140518d464042011c3ff01ce014416180231bf610ec27d84fd0d4612fc00c803b0ae215bc5a98187037e15f476885530aa207bc2d48754887737ec0168da517720f5c07e81051b8e028434d8f8e8047008c27e843a8047039c02882c315ea0a7c1ff8bb913da1b7c21d869b11be03fc0e488e11e7220dc23783c912ca25ac72a8ec100463bec1d287470baa155c39f88570cd239fc35b48df805a041408c846d21f510ee6d2805117721b7c149802d07fe039c21d906d126a24a4559443b8d460a7c08290c304a23e22161d02501ce01441668f7f106e0a7c111c9ed1f0633241c1831507963c040e9405181ce0a7c1ff82231bf60b0c21d84fb09fa1a8c25f8019007615c42b78b53030e11b40df857d01fa3b442a9855105b607bc2d482ad11be01422bec29f21d510ee16182231bf61abc073829f07fe36945a9846d16e61a6c84780fd09e20abc15a90ff087625c42be8771026a440c42f80fb11ae0c4418f8287092a0142881c43508660cd487ec383062115f621d89711caa039c14f8b730d360b0c3578da5044637ec1ff8b53211e03f415790ff09e211b40978315070a448c17b857d08661dac3fc83350d0a215c21e443b96e61a6c016843aa11f1a6c01681051f1e02825b9c2c301ce088c6d28b5308da37ec357829f07fe12843518dc701fa0abc15a8b731486395482e857d0ee204d4779803b055a014424a837906fa235a2bec2c301ce11b414f802d07fe04bc18a91231d3a1d0c3398969176a24ac417857c96e712840df846d053e25943a181351de600ec1568b729b8f12840df846d053e0414050890d12d61d0c09a8ef30076430c5b9c4bd16e51d0e18a838507850b0e8128223805a0ffc073874304460b0c27d84fd0d4612fc855856f156607244938eab1b3d0b0e07383ff0e86088c36a829f005a0b0c08a8dc70d363c167ca87029d7704b418a8eba9b8f039c1ff874304460b0c6e38a431d563c14836c3ff01fe07248474f0587fe045435786d5055e1c647ef856e9c7f01141a08f049b8f00b44938ab28587039c1ff8743008a04b436a802d08da06040e68dc70d36440c8368eab1d920b0c0ad857f0ed61ff419a8a7f0d0a43f44178e2321a9371e3a181cd03020ffc096802d13aa3aac84749d5924e0512111c12d053e00b4082811908da06040e68223129225344a78eab125624346e38143013a0c4c27e89c316891d0e1ff80e71b4a23ec71f80fd01fe07840df874309fa23ec71f80ff03c204b41ff8da501fa039c0df874322061a6c0c081c90042011414f906d1d5643340ae883708e627542c68bb507061dac18983151b551d0e0c085690ade1d0c2c18afa9c7f039c14f83ff023206040df8e3f09f613f435184bf007643ae8618aec9c7f04640c0810511f6369409686d5005a0ffc07380a11c7e241c48587491d5624ac8668dc7028607243b88399062643ac08150c385be0ab274ec12f062a0e1417e4023a246008a0e9c76703a538fe09680e7053e00b41ff8e9d01421a8c7c4890b218624ac71f81e0a24b2d8c46b4e7f868211b40e68e7f0585448e097838516ed448642f846d093622345d2511d86ba051288ac1ab034e32027c4c12d1f11443630e81c2a1f706040e6822321eb2534878c92b21a943ae0108daaa1c306040b14ca58ad23292863c035050942562c087b89f1315bc0c190949e5f04d446b48c5825e0a541c1885f16ee0cec70f89731f110ffe073831b07fe1a6446281191e5e33d479d8af50fe6431c6a08dde9e5f0ffc073831b118a00c44ac8c81023220e436a86990d5e431c4c1871f1d12274471a86671489) (q (ReplayFast.packedGroup 6 0x2a64854824b025e23b40ec4a99804600b45368389055e019c36a851700861abc2c084d31322399448489dd012e026446586f717623b82536c0670daa145c02186af01b6245470d890913c6025c04c86f70e351ec6125812f089913ce481861d00fd0f0612590d883cb19ac12241d9924e37aa067c023025a01041e0803109e61b5434d86af0a2e0b0c3d881210cce04542a88efb0a063a2452184d30e361c5c2bf858d055e215c536824b11da043406780c50eca2a643fe81e503b241f41d08a0894db0e6465e87768f630f0434d86af164e1b540188a6d00223bfc01181cb0302069c0968eab021a1ec4866875f106e11cc71190e102860e641898ba694db008c0e5818107821a6c35782c30a2e2c9c36a84f30062010477f8e891d56434c26990cd0496163441b8749073241f4536884d0ff93bfe0c081a7006204b44ea47b19d5604343f287b10d893bee2a884fb1df532f63468e56964f0f0436a84f30046410447b86af0a2e2c9c0db8121022a02f438d84fb14863bea593c0230a2e0f0427988f7208206040e58cbd01ba0414593892700623bec27d91189df7260c70ac69b1b8f00c42594b278d5e1b545218eab164d32f635786d5122e386c72889e3164f43343a4871a94c31abc16144f3878200c4011806709e606ac50dc69b09fa0a7c7cc49bf952a26fa4aac3151dfd13ce0118067078200c4020812d1b8e1b5427e8e97071211f459386670d5e13cc21d8a611cfe154450d9009020a0abc77044f38d5e008c6e383c109fa3a5c0208067071211f459386670d361b54018812d053232f474488ed12aa134c1258a5314d22a542bf8ba71d160fc44588a6c887713cc0dd843a997b2734483802300ce026c7f3870292ab199c23e8a4311da232c4aa4b278d3600c409681830966263438f80b313a215740a48579033e0c4c82d83fa89e70ff430f843b89e6143a1e0c3c1197a14246e38e151ed632f428483c100a21a6401c831b0046069c0c081cb1bfa10ec0388299164d385601c850900a20c6c01181830d5e160c6d98991133224a449e814d0fca067c8074b018306189430e861b1a56069c5804cbd878200b40d58dc7118a06ac14f802300ce00b4020812d124e24b4489890d1d8232f404f809709f604142a8866b143e33426acc92b118925f61cc8a2487830e241e0901100e223dc81d43c187121b540118041025a00b40338dc71c2a1abc4be8e7f1ab211f43338551143604141578ee10782006c01284bf0d0e0a5a770c91713ba036438b81c910ae118a6acc023005a01040d28cbd21e2245a4bec4fb1c2a008c6e38e970cce11f428386af00ce00b4020812d0ade25f4770899113b61b84269857f0b1a3ebc36a88330e92212c6ac8d09114a1c5a770c6af07121b540118041025a1a644be899109a6163471d82af052e0094851824b0eca00544824e3b922a276c36a8e3b004525f6333847d139e1134468895594a629a423ac4750bc225544be4e9780ce00b402081a502123a5c65e4e159b8e008c033802d0712010409686af0b0636cc70a8991133237b423e844d127a416453385ad1b3e2d1419a81c9027611842d188810b4138560208e1519793a5e7ed80989cff1d1c3a48f3c9c77036c6ed871a9c2b245c72887e49bb7041408a4dc78a2e008a5b9c335067a39e2462c12d1189286e01185510a9e04143a38a1a941f092c3568767141e074a512c313063628925a2c183025a24b449c8161066a37d41898162967323b44934b27897e1a5c34386a3052a20e41c18b7907312c860db8ad180e238ea50fc67511d9286e06d88df1c3619ec4f1871a91bf036c47a8916918b2acc2f1c31b02950f0673288f51b66092c2c690a282c704b470a40e786260c641c381fa8047039c1ff80230356069c0368c810226058c67a8f3b00a21fcc018869b106e078c33385510aae13ec187c7471f2d078e018812d0306129c187898d01d70c4c075416381ce008c0d581a71902044c36a86af03c600c434d81150586199c2a884fb1e0a039c0b180230356069c08981e30d363204357806d0586199c2a885570daa067c14c83c1016e291400b89cd01fa290c15782b5057e41743ac80b083c7039c01181ab07fe01420b1c0e7004606ac0d38ad08047008c036816303c637ec59342eb9bf60b3481141e381ce058c67a802307fe078c57a8ba905d601443f9869b106e11bc1e4896912d624ac760855d0cce15442ab84fb0e8e3bea2aec031025a060c0a242eb81ce0ffc011816319ea078c5d48af508da073402880310d36238479c8837079243c44b442238d6e376a0f1c0e702c633d41668f7f106e088a0b1c02300da0ffc07386d50d5e078c6fd8c8105d611b45d4805101fa3b44278869b055e07bc0f3855d09f6154c2a8874705b63ddc05e828902c613e4165865d0bc621748908523173515760f1802300da37ec5d48ed103ce07bc07e82af07fe014434d803119020bac27886af0daa039c50f8163059620242a885570a16140c3a38f0508da0a642b386070dc22efc14a8599118a0e920b1c03108da061c2538983131a25c40598163029a1dc409a91030626217c50d42eba04a078e357802307fe2ea4028869b05d6078c27d85510cce0b0e71a8961094d078e0118ba905d604541ff80510d3600c436a88df0392238433385510a16140c16181e30532) (ReplayFast.packedGroup 6 0x144424085e513ba27bc46587870fd60b2c8874815826a0c64012812b0cb227bc05390488cb3395432c480f826a00e425f86a306321a143438bdb0d421a5c125812b0fce206c4f78e5505fa0e0c23d85c90d62043436a88c888f704ac09a83190fce206c4f78e5505f60cd417e8383049605a42e78c490e82203c3e4846108f620645d8480f901e2054439847a98931b542f245c9826a092c1b080390b9212fc34b86850d0e1a243518bdb14fe393c18c87e710fe1e1c563c6af0daa25f22e4c137026a00940958361007213543be81c903da077456385c90d6e21fc72786910ed6176c5dac5770c3a02e42a585331db517263f3804309aa145c164899113323a24494891d13462ed426e87f9030e0c645a3814d0b92000c10d80d8976b135426f8b75830e3972563c3611c261f7c42b887f1533145c536c6af059228b673289dd14471b5462445058a1a141430348df8d5e0b2472087208df7145c1648e410e39080e0118067005a145c02181290562092c09787b111be276c1018fba8a83448c19d876720d5080e3a3871c8253008c06786af0086145c2a9812904061b5434d84430a8204d437d80711d020e64348875f0ee2289414a883905323d8451186668df704d434d86d50242069c0388e8107321a443af8771144a0a5441c80a90f1228b44be45418046154c35780430a2e1a6c22186d5040604a4067824b0a82048485686670ece043477d45418d5e1a6c22186d50062069c23185411322276c269857f0df61ef616591168df71b543a48ea10e2e0d843fe90428a83069c18a812f1252052a130c9610591080e09485530046033c3de82030df61abc02185170d36110c820803114da01941c488f7052a09840cf8477153211f42a04a99825e092c34d86d50432086c1098a991d420d8485f85fe95332ec41658d0294db04bc12586d50d5e1ec400a899113b62414269871b0ece15fc3a4836109b9110e018901a84071ef409485530046145c02186af019e2b1c22186fb0406077423e90968f7b008c09485530a2e010c35780cf020a110c37d820302411bee86783870d2227a2101c69b0daa4104018824b025e237c032838911ee0a54130819f040617fc7508bb1108a0ff2101c12f049600c418c876504ca247405980dd04060522130c69b0daa118c13085ff8d221a341b08599215d098636a869b08c604bc12580310ece3a841328bb1108a02cc13083f888c704bc125803106321d9486d44438aa600c4011851700861abc26b8cce8253154c067812903ba17fc23184430cce154411f8621038a180c28744438886118e23185ff819e008c37d8a9883b31dc474041298046145c0d2810902522a240df81d88253008c28b812903b3008c08481d88b6317fc2ba455394da1ef42d8855316ea14247b44b758aa61b5401c901100a2142408a8697063620e42a88de10cd61c047748f368aa71b5401c85530ade0c6c41c86990a1215446f08a23859611cc5da4553834e00e40c3901100a2142434b831b1072154c6f0814d0e8e1c04760892c8b631ef409087bd0daa29b435780cf0b6215bc34c90110d123a041258765014e25f634189f48b6329b40d387bd0046145c02186af030e40440288697063620e40a689270c1e3a244fb84d3099e16c43c547bd94da008c28b80cf005a019c0d5829f0df6288c08481dd088642b43338551048a13ec242809f0f7a232a221c0cf00460a7c37d8a23021207745ba813506a625f41578e8107321a4414b845d08ce007c221497d80460a7c06786fb1446042408a86d500ce145c02186af1c761c6c49489dd1cca25f25bac067005a145c02186af049604bc3d888ed1322249c4bec4d312fa133a511c1ab0046019c016851700861abc0678a231512025c0df890703ba3a2447684d3025e15fc1a98ad48df70a7c36a81ab00ce00b428b80430d5e041404b890712163a24489892b09a6133c6d1857f025225f48568ad50df60d4a4bec1ab005a16cc0a2814d025604bc4be4129853e06ac0df8b7505be430c13b812894db008c28b86af019e1b5465e8a6d2082404402885090d2e1a242a990cf0e8e1d9438d89db0496389a74cc47d03ba3a62536ccbd08c71b54011851700861abc067802d00ce29b4084811508fa077477082af213a0e243d8846313b62c9a770c6d50046145c02186af019e38ec38d89dd1cca134c2bf87b106a6361265ec6d50046145c02186af019e041454c90411dc2036c65e89172022001c34b86850d0e1a242408bdb219d3b86032838911ee0a5434390109c471d942404cbd80462a6482081050daa145c02186af019e036c48b8e1b202201442848e6512563b9c4f186970d12134c38d90cf0b6a39fa54cc10514db1b54011851700861abc067802d00ce32f423e81dd1dc2388c3338241033e29b437d8a989dc30d84854824b025e237c157838908b9388e01180670a2e010c35780cf0b02134c4cc8ded123a280c06d8389055e118c22e909d10ae0cd43b387be997b008c0ecc067005a1b5428b80430d5e033c0d28a6d055e0e240ec8a99049604bc37d88f506c2166448b89dd09ba368c3a48467164f215c38b4a998712019c36a90cf026a0d4c8508df50d221d7c34c901505320fbc04b8a2d021a241a37dc02d049604bc3b388f51202099448580970df602620ecc1a50046019c0168043019e))) (q (ReplayFast.packedGroup 6 0x11ec82447a98d62051c2c680cf0072215c439887b11061ea425f86970d461f4e3b088330fd239b484c47a98d62163402280250042128426a84d11bda280c08090991cb2017c36e8d2e8c671ea42e687a90ac6033c0a38025007212fc2b786970d0a1a1c3448dc90b9e1f4c31985a68fa73d4c5ed83191e2a203c72282c48f53033c2b181470b46168431d8cc88c67360c7d14609804a0084803447b9f460efe34c80a71c8a1d021b6c0a904810bae6f68bbc827b15840c7813c83370cf43b387ba819f051c012802100720bac06783bf00a2017c0c184d509c2138c2c186af008a158426889991d1224f44d185ad1b3e17142e0833503921f9c324847b03361ea43d6836d0a2e17265d48ed086db011426a86af09a239944ee86d514ce34cc38b86f106d9066e3b8819b0d7629fa23dc5ad066a00944c9813d0fbe063c437864b1a550efe06782eb0daa051c34c847b0252160c26a86af008a13444cc8e89127a268c2d68e5f066a1f9c3f587ef077d11ee288847b0276009401c85770c3a17b47be447b84961d9435785831cde36ca1b6c4d50d5e39bc81040cf8ac615fc17581470072060c06784d509c2138c35790210b4616844cc8e890bd22204319863b1b0624f44d18a9506aa17143f3843d0d7615dc0cdc19b02421f945d4419b952a009405d855505c22d8c1cc8ba6819f00e417585630afe051c01280cf00a214442bb819b06d90bae0a38025004200e426f80cf097e15bc28886850d121a9c350856505d611ec2bf8dc90b9e18ec0cd8063017202ec2ac818f05c204f41a285a7087911ee175803909be12fc34486850d2e051c06785110ade1b5401286af08f616340cd8db3017611fc4c88299139e1c0441c88f688f7393c3bb833504961d9484642eb8072137c2b28147019e14442b7856b0daa215c17586af08f617240cd8db308fe3a322e4c4bf0d5e215c34b80cf0a221b542c6886f10f21d24419884b144629cc4ee84810eca0d5466f815716b511ee02286af0a221b5401287470a721c5c05c80bb13ba276c0c782991cca273c09e8fd509a6163474542eb828e137c06786410072159425f86a10a2215bc012857f1b92066c05d855905c21d742d3886e833704ac08281211752060402087e5039624e449a89191252037406c9041000625120a9cd5510de3a3a0a3c14709aa054c2e4847b0ade0bac0cd895d1bda1604304419b82a61724175847b0ade051c0cd87d3026920561898e108fa71b54356876709aa092c2c08609132239944948e2713ba1b5401c90050a2e34cc3788d530e36152c704904085d711ec2b78147026a054c2e48767004a04ac2c082eb1322387c052904888f7051c26f813502a617240a380250fd61f4c2c082eb1322260423d42eb89aa3c345de82ea8fab407416247d382a617243f581350ece1ab412586d50d3225f440d447b8d32206a0a9c47b02a61ab409a876702d605a42bf814709aa04dc01c86091d1237b44d18a03097217342cf86331f3618f431d90050a2e1f4c0c38d2d16a22cbc3d68b4c8fa712142a9c1210489054e23d816b02d215fc0a384d5026e166435787d30aa61a343698153087a215c43786091cca277454c802500422ea480280f90a221f3615787208c131abc16484cb0a2240120a9c5530d0e1a3423d859902d605a42bf814709aa04dc09a80250fce054c304861d0aee066c82987990f9a268c74482c920091f3601280210b7e2dd432c9085062a145c661889714d9182626a803901722ea469582c9030e3a244d18d2c8aa704d409b814708f616643e9816b0496154c34b86850d462f6c36a85e513de206c7a787e710de10f22a9c135026e051c23d85990b3a1f4c25086c902d605a409986950faa1f3430485530ae118262bb819b200a34bc28b860707421184233882d05ae21043cf883d0eba0c5430447d38fa61f0c3b585770aa71874309861b0aa518263a48cc08aa7009401c80b91a56152c2998ba9030e112c28b8833169d11ee0a38137004a00e42a9859910fe1adc23d8691176a1daa23dc5530d6e16742cc814709aa04cc09b8135004a00e42508f1308f626447448981134620546968695030e1b7436d8d2b0c3a181a23dc5531e26051c27086b710fe16640b581690afe135409a802509423c34175804309a219bc23d86951e1e1a8c419881916f20dfc304447b8afe154c0a384d5004a3c34175804309a219e433784e10b3a04cc09b86dd0db6181c23d8570902b1a5c34486a31e261f9c40d4553828e154c2e6480f8f12029c4178833176221cc4724553828e154c4d181350ece15fc26a8137004a04ac2cf85e9110618cc31d857705d62ef44c88e1f014a19640c385c50fda2ec4422875511cd19660db8d2a814b0c5405245539d1205a42bf814709aa04dc01084df0aa61aac2cf84d10c76010c2d24553828e137c26a81371d1215fc2cf86b109a2220c31d80431f7d051e09a812b007212fc34b86850d0e1a243518bdb0632203c40a816b028e3c4c2a9865913dd32f6358810c8aa71e1c05387890fd21fac5d8882f10e6372447241478496154c36a8511028e166421e85e51cd621ba0a3c6d50632092c356897d0d5a1b541258787014e1e243f487eb105e2ec46e488e511d6120442b8747028d205609a8039097e1a8c18c86850d0e2f6c34b824b0b921ac440a85530daa) (q (ReplayFast.packedGroup 6 0x24ac3628143066a0c6454a8e4e9b5f04240e58181034a3b743f24d539b92354a6cecb071b062c326a9c5d91aa5360e16b849c9aa7197435b8b890fc636046a990109b0314bc2a38eda8f4b1ff43d24d55831e2de26a9cedf0eea15ea697c3390b1d1ba621983350dd1340e3428d029a5b1a648434d038d0e1cf266bc1a5005a36fa266c57f0996133435880450b3133567518292999f20047b64cc38bae008a5bac12d16e9330670f8973086120fe36d8867107e1de41c9882c884f1c5c213871a8e830c5c7818740996b01048174c4b8dbe301e6f389e88bf717ec2bd4bff94861c5a5fecdc91dbd2fee3b28bb386322eca5fcc6b11c512ed63b2818f176704bc17e4b898d0a1a2476f4b758d6201142c684d11cf63d32508c2af00e21b7c5084b718d6201142c683411e7e1efa5b0c46d034e1d0a3d5c7df19b6335c3d58cd496a300c42584b1f96b62d2437e8b1e969f36ac6fa8a95066a1fac2c086b11bfe2dc42e24b4d828a05340978e4a965f07540d9823c905720ac6e94b1180760962580c3531a8d168e0ee8dd4889f113c2d14a998d323dc2539c83f14db0e5c4164a6780fa13e24c9c7011e821bfa4bec06712af00b43d84945849e0ab2474c6b1008a0d042688def0f7121ee751887a9107188c425487b8732117a434c76110be1ed2407c6ab0d5a27223d4c47d08c111ee324855488272fe40a643318fd61dc2197c00511b905460db8150827b067c0d38150800b001409e84de831f0e0c1c28f5c830b1adc53f4147849e21a209ec005097213540678025025600e42508147017202ec0cf847b031e160c09e81830ee20cbc0c28939126a37b449481450662272435590208663074428b82b11ca50cbe0128039028e02e406780050176063c09e80210b0611ec02f84b909aa128407e8ed103920a246ce86ab008a3fa46cf418f88f6017c30e818f065e32040e188f6865f04d423d819f0972135409584a1065e1dac79a82990a2e0ac416489911c3e258c47b8523062a1d0c36a82f70822237a197c1350ece0bac4ae8e9d11ed051e2b081471752104c23d85770bd2186c01c8025017e04cc09a8005019e0c642a58121039e061c0fa8331065e2c22198c1cf06320cc45ff8bfd0de62fea198c275066223da209c4130241184e3b3833b1d3a184a209cba9000a12e406787a9028e04d43b380cf06762ea40e78105000a13542c086b10086104c26889911c3e36ba3d4c1cf020a1354250876b1e6a104e1648e67082518ce16287650632106c17e4147975204ac0a380048c270c0c17f44138a2e0ac406e418583a201040c1815c828f135429981210b06061439d89391d5637b44d182c9177a17043258f78800b033c0128039097e1a5c34286890d461a9c3508005028e104c36a847b017e02e408286130a2e074415880dd11ee245c41c831b12b63b9c6e587890cf21d8458087a88c27009401c84bf0d4600147be847b8ac223a2209c147000a00e42b084bf0d46033c01285770bd217c430e86130c360ffc0e881ff1a56060c5898b111632192c379875516290ffe7838022828f001401c8561097e1a8c34386850d2e033c012812b026a2f6c2bb861d017e02e40a383bf11ed051e36a824b0d5e24145d48e1b0a2e2e22002c039097e1a8c34386850d2e033c09581470daa001409a824b17b60c6435782651de23a7418182fc800b051c36a8039097e1a8c06780250d5e011400283ff0a2e07441588e7f0e3627744f18e651256386c6d98b8901c215fc0cf800321aa11ea002c0050afe144409580cf007212fc34286a3028e104c35786d50ad61a843538689004a11ec57c81390c66255c3d4c0df1752048c08e891d05620d244f287210dd3215c72746338636070c0d38b891bfa24ac48b447b804204ac0678039097e1a14351814708261a843538689004a199c6958121027a02ec2ac806305460d243ae880114fd001628880cf028e011435786d5004a134c4c889991cca24a448e893d13ba3b241ad8005171219640cf88c488270d04356885f0ec201142c69113082637c40908bb30a221542183c35b0e2d051e01c84bf0d461a1c3428697004a04ac0a3813504962f6c18c83bf06060bf45bc8ef110660c1c35882650dd61ba447b89e918960f6405f43078d121a145b04303870627a20a3c0390ad6158425f86890d0a033c0a3813906060cd41a0847b0b9e10f443b8307204d11ee2b580391c9e21dc43e8607060f146c78f4303828e11ec0128039017602e409c856b097e1a8435386a30d12033c01088f710720c6c0e183031f7a213441185f7176627b465481ff00c623c42488244860704e418189ed03a218cc1808bff04660c1c0ff463383a2301c1198dad060f190c2a8430386060c1c65a447b8072051c25f86a30d0e009423d80a9052a0c0c18383a51bce3ef441c831b196911ee0828039008a033c01280bf08f606040e687a11d56252447b860988da360223dc0251a55051e01c84bf0d460094095813d077e3cca067c039028e1824067887f0c661adc23d86a30ed612fc7278edf09aa15bc19a87e70b06060c72685ac8c13051c02280cf0b1a1ac43d4880f09aa13444c889991d1224f44d1887b00be15bc6cf8183039217142e086090fce1fb432487e50eaa376243dce1f004a04ac82487411f45203e0678039097e1a8c23dc0250256) (ReplayFast.packedGroup 6 0x4064d68a2280ff2f246f7810080df01bc03f4c139772369407e4bc98b1a01143588bfd129636ca5e1c4d500452ed6016812d08992ebe0f08e04960318140c68d52951b00b4096831b035633146ef491f9bf6072448f84f095031ac4125804502623fac66e8bfc93d7060472d41d783ae27aa51fc27505060a0413d8a9506920612517c6df1772193a4a8c1131f91252e26a86938a22008a1cdc83307271a643c442258d2600a20dac33b10b633045bb407f9e0e330a037c2cb0c92010c333806f003e01fc1c98471039e0894125812f031e1b7c3458e7d036a00c414c8e2511ee00544a881a716c20e6c4b280c512e2204c21686b70ed61ff4882468b90661a645bc454d86322ed2112c66705960e4c03f806f0042197432b82250a9a0a642c9cefd18960e8c75681a70932070c5a1454d839e11c462581a7093220dc2c9854d055e38246c98ca88b272a543b8877910b607e44248d228a9b26ec4b289712206216c35b8e76872701fc0378021003e1974333822505961b7c7518c5d1b821a2c149407f80de007c333804305961924033802d034a01fc1c984730dbe3a8c7d18fa10526092c097831507060a6400a8c1280ff0424033839b1292253c489890d1fda025c157829921cd01be32e86570cce010c165864900de019c0168109034a15340e7839b1292253c4a58913121a1ec47f68097055e0a6436f8293052201ec6f3807f03ea2d9a2a6c66700de0694084802d00ce089402182cb0c920e4c2a6894f129624343d8809705321b7c62b43938c920b2c02182250cce195c32e8393034a0424824807b00fa01fc30385670b2620cc4258bc9151a152429b8baf09822f0a328c6df18a915360d2802d08e608a40e48b01049604bc47a890b053e025a1c9c1a5021200b403386050db601fc1c9824b025e1ec447a894b1216025c14c839b1d460e84148439b88e2073c11443938c0a069408481350ef20e7423881cf03ea2d9c5b48a8107260b8c6d5831106ee1272037c65d0cae199c11282cb0a9a194409a8e8d00de073c47b81a709320e6c30281f503862d9a1cdc8f7106e21445178b43015f02bc694406f826a0d4c1ce8a3f0c0e01bc0f4839b1c2202bc0ce4e8d8a06146c36e8f669c2304d4037839b00521a4c7ee4a3f826a164c7924a2f894612945178a3f031a181a5c9cf8d12e92d9e23881a709322da23a0c0e10dbe3f2a328c54d0cce010c165824b025e2e4c0c78e250ca22b2473e8d2d10662de2328c2cb044a199c32b865d0a9a2e4c7128b6712a2063c0e78471025e0a6432486df11ba23dc0d38315106e2d84114874112ca031472a881305ee19443b58f1a96cf063c0e7813303ea382436f88f71c22069c0e1828716cd389614c896d16c223da6d7c50900092e4e2a6865d0cce08941658b93004a04cc345c6df0d152e4e1128b930dbe3a8c6e04c1392da0f0a5c9c54d0cba199c16586df00e21a2e47b8ea3052e11cc0d38315106e3ab40e18ba317260df46c7454d80e21a2c0da8c5d044a1a2c0da85430ee204d432e86570cce0b2c2a683111b2605d22a6c85b08e204d41a386df0526218477e8d83106e3ab41d281f91a45150e3b885990ffa03ec0c241b59cfa1a6c11285670cba195c33382cb19aa11c40e7818f1b5e15342818543016e064c30286db0386284440985990ffa284a0c9c607031a06d40c9883710a2304a2a6c2251cfa1a6c66a8667059611c40e78daf031e04bc32480bf0176067c082854d0a6e08a44a48e5512e22ddc36f86b70ffa1dac8828fc69b5f063c097824b1c4a36bc358876720dd36be0198037003a1adc2cc87fd0ed606141a786df05260adc6d74e25806600dc00e818f0da6314c14982b710261adc2cc87fd0ed6417c0c24daf9c4a2722409c12f0c260cec4094cd59b5e3a343698cd49d1b1d9c358824b0d361a0c4ae86cf1e1136be2cc87fd1b5d3a2e12586b10ece241273ec4df00a11a2e16588330d3239f43454e87807200140144e7d9cfa2de2345c2cb1066199c112868b1cfe00c46258473034e0c6c73e8f169cff137c8084e7d87063bf2345c1350d16028c0144e7790ae216c2cc8f7a814b04bc0524e6b8d62399e3b08e769cbb03ec54a81849bab00c46ea445788ae116c56a4daf90fe3aca1cec35307390f7e098833d02c908961ef8daf0449396619e82fe9b5f19242c68daf0ccd39361c18b771bcd0f7e096822507be393472889f09c9b08941a081d10596216c4ba8e3b08de284421b8e4b831e312a71dc43508620abc1c18ca887bf08942c68071209231741ef86669bab1a742584bfd8d6216342684ac980620052112c6b7044a1ff43b58ac910fe2ff26cec06520912b2633381fd059611c46ea82250ed61ff40e5865d0d6e19240c08e091c76392c7558e51129225d456481a71c9a10d442b843d08023672726c3230ed61e3619a878c9c971f94362857f066a061271dc1cb0d6e44140c78e7d0d893846038847117d6395c149849907a1382623882af142212640d386df16d206440e14dd5844a1dac3fe866703961adc16586490212372476f818510fe0cd423881811d0e1b126e9cfed1d8a3f126dfc02d0302069487a822a844b199c112887f03fa21dc0e5865d059620cc42581811631354e23884991e9108966a986670d6e19246e48109039604b40168181034a08944a4894d1d56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c42683ea8fbb14ec29481288baf03bc333865d0cae01bc16581090196082405e83ed109218042928b228ba31d245f8425f86f2119a10cc5470a6a04a20a0c0ef0cae199c03782cb0562073c0a0825f111620a43028827103a07d42e8849904322fa42eb8a9302120c0a2ebc5370a2e2fb22e8c1f5039e11c44198c1c84bf0b2c037885d0cce11c4077825f0432174429b85171a151746165806f0cce03bc12f82190cae17440fa818d10ba11c459f425f81de195c33382cb00de17440fa818d10ba0ac45c5825f155a084c594425f81de0b2c037885d056214dc101c517194d0506165806f10ba199c23880ef0562195c6e482030ba207f40fa818d032a097c10c8b291716084c0a08aad190a0b8c1be849c84bf0ac464a8b3f1aca097412f8f24840737242ec85d701de199c0e782cb00de21742388657111a222c414876b0bfe181440e81f50fba306c60e8c0b161a229c0c08c1915aa148c29a80fb040627a23eec1cf056208645838bf317ea06044538ad517e20d3c172849c8ba3073c42e84710562307c5fb82199b060b5c13782ce81df199c10c80ef039a17744928c550cae01bc16585d7030217444458605029e1d2458a45d1859601bc42e847f16b903be10c87dd01de1ff40378657059616642ff8da50ba117fe46d87e28ba3330c28e851101de159c165806f0432199c23889250ade3154357865d0cae192442e86d50e921a6c51189db1486273c50b88c1106e17443818d4b05322edc44545d189fa127e6ab89e884331f7407787fd124a197432b82190b32213c2ff8cdd004a147427c43e985e2179210cc6670596086423985d1124a177462a865d00de06043a48b3b07d20b7405e8b1f19de070a1f4c667034e0b2c2398c550fba197459d849f06fa2cb457f8315137e070a10cc5d1124a03bc2ee8c550fba199c0c0806d0ffa1dac03782cb0e920fa40cf80b9017a29f410c8b3b07c60fac05187a287d301bc165874903021ff43b583e915fe2d6453e889f1156083c5ae8b5b162a0fcc1f0845906162cb459a82ed16610fa60c08b3b15fe0fb41f48b1e8ba32494077856f18aa199c03782cb03021d2427e8b4884eb1d2414f84fd0ba2319c13d8275055917462398749053e13f467d8d8f18cd0e4614f8cd081df1f7433380ef07220cd42e88355106a04c40c082c5034a0c640168e18906b0e443ee85d106aa0cd433382cb21620b1472a8965063211cc41a81a7216a38f41e645dd8a9214dc01145d181de249433382cb039a11c42ee85d0924b14ec29480228bbb19240828dbf17511746165865700de199c0778b33029e1814445819900ea2174238839118aa174429780f70bba11fc68e45dd86f2127416e828e8ba30b2c32b806f0cce03bc599814f0c0a222c03a818d10ba11c41c887dd0d5e008c2e885dd09be1f8c59f837909322c0424e80fd124a0b745d58946967f2cfc5628213174931562a3853500452cce1c880ef0fba195c333806f0596175c01185370a6a217423881cd1666306460f87cb1116306c40e88a718392cce0e6837909322c0424e8101124a2a5458588330e9230ea585c3e707aa36aa580c3791b050e4666182cb00de315442e866701de073432b8df707222c2c0a7860511162cca1c8cdf70a5e14dc2948535059601bc62a866701de07343ee865d0cae0ce454a8b010722053c23f8b14872304e41c84b01839a20d424c81a71f6a2c040e14df781de06043334de99052222a62ac0ef0cce060462a4cc193b6288a62accc118aa03bc3ee812d006237bc38a84d51bd137be189831b0632427a6f4c0230a2203bc096806f0d5e0b2c6f481489983315403786af0596137c0118511198237a64938d299486288a660c4df004614a428e80ef025a1f7432e86570cce17646e485650fbe21e430389bf063205246fe802d034e00147154c559b921f7442b85d90fbd04060108df681df1f7403782cb0b3203bc42e8cc081df1f742cc8dfb00de1abc33382cb01de144401184d50a92137c34e81011e4a2b546ea802503da260c07e8a43055e4172080c5111bf61abc19a836101f611c448f824b0eca369407e82af086a25d436a848081df330c3ee85991bf601bc32e86570596147429485370a5e31543f38cdd1a5204043ef817f1116209c41480ef01ee0a5a080c7dd01f60cd4165806f0d5e04041624d5381ee378a080c10112b934a632b865d0fba166466e8dfb00de1abc165801b004a04cc09b81350c0e34a419a8167058a03e44ae82af135a4172694c77314fe1a142bd84be99bb213c1b08133026e1f7c43c860698ab1f742cc866718aa33060f6877c98ab01bc35782cb0c9211c462a4c578eca3a72319c12f0c6531564198a231ede22fa3eec06f05961ab442c85d70046144462b8cc10fd21d846628dfb026a31543ee9098998b01142c69070998301bc35682cb10b2175c0118cc1179239944ee8511144533066608977125a175c0118c570a6e147403782cb10b2197432b86671bf604d42b38e0f111a33146d280f903ce37a43034cc588e21dc4157910312360c4c18f83231b06069c5628209029933062eb80230a2201bc16588590d5a040262bc5d70046144403782cb0d5a315c750856e98af01bc165885900fe1d9c35687e918ae42643db857f066a0cec8484c5780de0b2c42c85d7004614443568c559406) (q (ReplayFast.packedGroup 6 0x8cc5ea8b5d011e16cc28485cb1acd2a2e42e8a9305b62a2c15a4a9390ba1d2416d82d71a3a35bc4588d7715a613ec288871d13b6273c468879095171d2428b8d5e94fb325c16d8d309137270444d8d191142344a44dc89d1136344253dd105058922d645a8c8d1166323a45ac8b7116a32aa52dc36702fd26fe093848b05d10dae13d826d0b1a0dac1a081d11805264e04184de92a713bc292426184c212ba2a4c95305b20b5c16d85491589254e6568aad05ce0b8c65888b91929190e32286430ba924fe36f826d04f609f413f8d7a91b701047d5488784fe09f413d829f0dbe193a442c81d10a217a40fc484997f2264241ac1970c86364c14b436d86da0912415c299053e3142410c18302151f0e2dc81448efb04b40a24731874a0a52363c31b02c5199e27a84f7052d197601883190eca20cc7ce46579cc62772329cda511f639a22fdcda5052e23fc1c18767026239622ecc03911f1175e34c856e8ba70ac482044b780de202425b45ab8d3220e44c944b98d321d942f244b7976223aa1b7c29906dd12b66fd90e286df0a7c1c483439b4a0a3a168c1db1d6d096e0168e36846b32e431f8a5d0f861f4446b8cd9062e0bb43ca8ce510561a5209fc9ad1259016629285ed0bf5015e02c8d0901aa145c43e8057039e364c60e405780b2010c41485d701aa1f1c7dc87cb19b2343c42b838300ae0414090854b00ce32fc09f81c902b22b5209fd02b01ad016606a87cb19b21f0441485d707062974320888b0e7203946498697084a096c60e819903fe07d402b82351a2a2cf42998cf700b20b4202bcac301aa1f2c66c88290ba6015c21280cb192604fc6844057905203542e98ac30f821f1c2eb8d0f10ae0e0c3f38a5d183a066432281ff1116015c68484c1019a33dc64984330e621cac4ba89710d2a1c7c50b8697117e19242aa84fb095a12da02bc7c114ba039402b80830971015e3e58cd90e72324c12d87c114ba039434b8d0f19ee015c1688d1500de16cc59e42d199ee1f2c66c8d0f0b561ff459e836f05a224fc5bc89530685174e3e58cd90bae343c2e98c1d03b6055c59e45d399b2343c0e4842502b2324c6fd817f004a3b4409fc64111161ce206ac82903f218dc3228d150ba6091441481f90c82191431b8d150ba630746848887027e346c3958c9301aa04622e9cc1d041a2cf209fc82903f218dc68a86450bf217a40908241038a22b460e88b31a3e228469188290bae343c52d83d9036e2cf465c802d027e3edc08c80670b5e174a2ebc63d03f21f222e9c0430b9e005456a895f1c9a1f2a2e8c5d1157a2afc4568ac28ba3174445c88b115c5174656d88af15b9152656f88b915c914de05b853f017d146635885811fa62584269445b8232304a222c12509d2018a220c3a50746409a21fc4e70da10b2e017895884bf1fbc40c8d1f05ba31ea10eca951b5508663638b88842b14f405c4213894234046cd420f908a0fea105c5850682420a104c04517f907de018860c80c31ab442f82b11e45017602e806101f907666d28e2c839701145da414191ee1462077c38913d101be109806f05961d24037814103b2072c10c80ef0cae199c16585d91b9208241078a7d15c2082c10a889f11562a6c5458ae515c6063422c845307e607dc55a8ab906120bb4558420f821208741079041162a2c945ac845b113e2d72104cabf1676042410490411832323c22d84551a3a21643ef421380de05040ec81cb0432197433382cb08e6097c3a488371a3621443028b3b04263ddc5cf42758b321df212fc667059611cc037814103b2072c10c8657157e176453d8ac11136229c5628ac3103a22140d38181150e0d84853818d1eed07662a485370251072e03781410fba0864077866705961d240ec81cb208204242e8856f034a20cc54583ed15c5072e03780ef05961d240a081cb1dee110422484450432199c41b825f109a09d212fcd7715c6216408480711cae0a3c34686911b1e0dfc21e41d980de0b2c3a48141039611042248445043203bc32b8667155232c442c8b2504262e140c681f70b321f7c3fe85d7109a0fb20e5c06f0282086433382cb03b21d240e58833109a30ec571820916b5072e0a0825f087e01bc16587490396076479384470ca5072e0378141043203bc33385d315aa072c6028b1502ae30c2329c2cb10661974037865313d21a3434886e1087a212c42c87e91af1194e03782cb0e92050410c80ef0cce042457288590ca5076603781410ade097c223821901de199c165874910421ab442c8ae5187a032c0e58ea103b120860a0843f088e1ff4329cdc90fbd097e0378141043203bc32e82cb04be0e243a488371d5a20d4657425f84be01bc0a087dd0ade08640778667059609d432987490ba2410441b88348ca701bc0a0821901de199c16586531cae04243a48aa88ca701bc0a0821901de195c16586e30e922fc42928aaa84eb01bc0a087dd0ade0864077865d0cce0b2c13a88210ca61d244288c9d09fa31aa13ac06f02821f742b782190cce0b2c72b829104ea0faa329c8210e92214482085d189fa0424566425f80de050410c80ef0cba199c16585d111b62124329825e90930e241d0884884bf0a441f588491b1e207412f48db90661d2441acae3019230ea2ebc8330e9232ba2e8c2cb00de050410c85d10fba20cc3a48aa9195e) (ReplayFast.packedGroup 6 0x2f82045c4710122009c136808b1882221c3ab82e90236073c36f890317d6190c0fa408b811a009c172808b1b521b7c39f408b81aa0b94171808d0122009c10185550aae022c0c9850f09be192c6218aa7021201da045c2030bea1914287808b0c96137a101d06700dd038e28581bd01790236048820305c6009c39786410e721ca414980e300f6023417381270a5a073c0fa8c150dee3062173c2e704050236171808d05cf11c40934203804e1cbc39986410e721ca4048827b04e60ba4783893f05220a4c033882900f6080c1a189bf106e0a7c1d382e709fa3624426831b0666313a1a1c1cf02122a5c0fa821b0dee2a42101c027127e019c17484fb04060b9c4df83d5039e04240fa8a910dea2a72173c383004e24fc2348837053e00b40d58f8b013d080e10d89bf1d22080a10dc1cf021207d454d4203906e0a7c63b40d5804e24fa048c0270122035449f40e5903a3a42048c09106860b5416e82e105be009c13f827b04e6323c5238c8d116a22b46488c93103a080c07285550c3e212c3c840e58a3e03940fc87c084071e3c35488191096137c30f855881ab035415041938c021b740fc86b70e7d035604882d505c20b7c01386df01aa207442688511b52187c39f805f0ab1035601386df106e02441a182d505ba0b8416f827f04f639d42e880d50a3e1ccc783851b00ae339420c838519b21f2c40881f900be36242f7850f0ab1035636f873f1a121adc06680d513d902461a182d505ba0b8416f80270c6e0a8415186df106e05f46498ac301221cfc68486b7019a07e441489ec81233c1c29480c9021233f460e809104662e8a0bec81d20fd009e0138343004e0b7417081930e920a8441b8d1b103a21442f4888a804f064c3a4802702fa080c322864104360ac408d80fe8437086c17182e515562fc210dcc8f17d6322c17380ff01962a92101c0270406064a0bec027032611c4093817d040737a43e2888a82fb11c4234888d0bee191431b8641048603fc158808b116e22c40be8bf509de2fca0bec2b1081e05f43e58517190d022e07f8aa717de032c650402783260b6416b808b08e211bc10d808b08de11c40c982d905ae0b6c101888d10ba1d242a48de9111618044138825103a0ad414a80270df21c9c45888a9087633ac6378409046630a2393c47119e610242028c3b19be08cc3938d6d116e35ca454c749106622ac35186950f8e149428b8d5a8df313ec27e8ccd10661bf445586a318ea1f1c34a454985b60b6415786370c82155c26a86fb0569022e0c982d905ae0b6c10182af0e92317c55f808f0102022c04982b5173e33ec3108549111619143208c19019634122a4c74918be0a7c52c8a570c02209c4148825103a143c14a8d1b004a20cc43086a3025e1a54355853ba0ba010c37c42038e9214ec55f82030a9206dc4548de91116338c41383029153191431b8c19042234422a4c8371a3620743118850840714ec62f8b9f128e15246f482030762338a2a4c6450c6e190460c8243039e3d1229dc47108de176c10dc2030c8a18dc12142039bd2222c40e83fc832721743a4820303260b6416b82d505b6352c5728c791a3a024c2ed80bc8327080c42e87490326152429d821b017a176c45482b119620b9464a48a98bb2135c7638d3105ca33e229dc85d0e920b8416e8d1d068711bc150421b84361d2442e854911060ac46d2828f0a762a8c37e8095053e0d0a29dc85d0e92024c0488c7916fe0b9462a853b18e611bc45883e118fd220e62380931559152608d82e7056232c21a1cae9155a2a3c15883e10685086e101885d0e92327c6a582b105ca0b841738c551b4a33fc6348acf1a8a0a3c23788b1011e35441f08bba8327080c42e874900de086c17282e105ce064c2a48c691a8a327c67f8acf011e0a7c20388b1177633b41f08d508a93064c3a4885d0406086c17382e100de1b5427e84df0ade154428885491faa27343578bfe8a9320cc42e8093012a15245748a8f1b4e1b84441453b8182024c562419383261d2442e820304360b9c17082e504fe09f413d826d017a176c67f80c10c9e1bf43708d2309df220c3c841938e922174101821b05ce0b84172806f09de14ec4548093017a176c64a82b103261762454c0c118e622dc63e453b95be2b1445b8ae68327080c3a4885d04360b9c03782e105ca13bc29d85510a3a148413f827d04f609b427e80bd00da23e400b80f90392176c690864f051e1b841c181931a2e22a469141938c46220c2b381928bb711c423781b68a7714c426f84fd00da23e400b80fc89df353c6a288b719fd086e0378cb10562046c2ac89930aa9080e42e87490daa080c15782b11b4a046c492821b09aa149c29e80fd09de137c2ed8e9f15a620bc30f8d1d1dde0b744a3828f1d5a0fb2277cec70969086e10182b102360abc357892509f621743a486d50046144429587171ade34c44ed89cf09de086c2dc8b5c89df369474f8ad3105e347438286ff05ba1a6c1478e3d07a9086e27d8da50d5e1b5442e87490a221c5c4ed89cf11a2290c50b89dd1cca24942958d6f15ca13bc29087e70ffa2f246fd856701f2076c0f38471043622f45ea88370c42378a101c85d0e9214ec658853d0a56080c011453b90ba1d2416c82d705aa0b6c5728c791a3a11c454589250a7614a453e8d5f1526032c61e4a9380de))) (q (ReplayFast.packedGroup 6 0xe941a181791a410d0e3c980571a450b6603f885b004e1f9c3f682d90ee2010c3588343066a0d0415b87af1e5e04d41bb849706260c441d482e71d1a0e0c41b856700de0d340d383c712ca3a2426883a5074613545df859714110d3641b8121048e09140c681b903be3ab430388291a450d0e3f682d90ee201bc03f802706860ddc1a681c9039e0ea40908090869b0b643b8807f10b60b9c1a68e3a875301bc0e481cf0aa50dde3b8831f068e3cba1a6c2d90fda39f43b887e7068601fc4bb897312c63b044ba89851cca1c7c01880430d360b9c1a6857f06d61354258436b80de2efa1a6c13510c220dc35887711cfa1a6c037885b09a613443df851109aa19f45228121034e26ec14c856d0b250d0e03f804310b607442c682e71c7625d4728812d02c90b9e42d82b105d227944bc843522060d0409a42df85621ab436a876f05d10b663b3833b0fda39f403f885b05b2063c1a182e705be41ca1a1c18f142210bc4ba895b025e0bfa173c7670d62216c03f8043067637c42c6857f0fda39f416c818f00de009c16f84310392073c0908ad5048a0ea424b42df92ea256c36742d98d62145c750407f90b601b416c838300fe0b7c19d876715ea0e1435688f7051e0abc16a82e913ba27944c289790f6e10d43f681c91cfa3aa42e442df80da2ea442d82df0fd21d84419869905ce1e0216ac8330fd2216c3a482d505d10b9e4c08a1905ce2ee43a488bc85bf0b6416f87710706216c0138135062236ac1a3832315ea20dc24b888d0f3e348a16fc38300fe01b41a08bc9008a163409689991cca24f44ee81650392107c2e482e91e0d01fe42d80211bf61ac45e4807f0b1a37b450190990ee20c446d5837701e50b660368ba910b60b644bb89ad05be0abc5dc82e98d5a417216fc977135a25d473286b105bd0b665d4885b069a0abc35882e91bf60d045e484311cca07244ee82d901fd0ba642d8ba900da0d3415782e7139e0d0c07e80f905d23c1c0e4843111ee0d0419d8cd10d363f8a1a6c85b085e10cc19a8341067607246fd8d4686870a640368ba910b60abc17389cf05d2005c6fd894711f20d047e18509036e1a6c7a18cf485d3216c5d4806d055e0b9c4b180fd01f23c1c0e48da708621a44147833506820cec79781db1bce0c4c0d38837078d0b9e358899113b60b7e5e48dfb01fa0b662888a231e0d0b567b788bc85771a4460342b786760d043b890ec85572a54797425f80de192441987ef117d08ee2c18c34843702cc0a5420587462822048c091047d07e61208245033e3e1a02ec0231772369402e41938afe2efa0bcc17903f105f632282e6823f2a547bd40e586ca03564028bbe8123125c0db408b952a03ec09a8310804f022c01387570122035408f80e50a3e05f449f82a1056e1b7c4818193106a0a44174821b039e06940848a9107aa0f4c37a8b6a82fb009c045809101ca010c06a84fb0eae09b42378837056e24fc36f888700ce1cf434786b7005a06ac04f8907121a3a2472a896b0cca448c09a897a823f1d5c16c852d0ba90356013808b01221d5c06a82e305b20b7c09181270baa340c0e785330dbe0d3441a84bf09fa05f206ac0270eae022c13f827b01ca03542ac808300be137c3f78819023e08144e08ad3117235c2102c23b04be081469082dd18f9081610282dd1135097e14c86f7040a353a11dcd6b1a32192c245411f84f609fc40c87ef106611bc426825f1a9a1bdc6b940d581ca047c237852f00de009c0458091008614443ab80d5053e08ec06082d71a061b7c1a6873d097e146435b423b80de022c013827f04f60b7416a86df0e7a1adc42d88170fda348208fc11f004e064e15082b7081105f66178c291146305208fc06f004e039428f808b01221d5c0e785a90be2185c30a81f5023e042454b821b0de62a7208fc2ab01790396013808b0eae09fc13e827b04e623c42ea40918eae0aec046cf070ba9022e07280d501160abc0468091004e09ec13686df05220a4c6d283831052007c012817d047611c43ab811f197e153c17186ab0d6e13540c981f91056191431e8feb14b508ee0be802701ca0234093811e82fb022c1578091004e1b7c148882905263694046863703f21d5c81a411f8eae1552072c0270eae047c072847101aa022c157808d012209ec13686df05220a4c6d2873f003e009435b81f90c8a18f41b5817f06ce379c41584990325047e04582af0122009c08f40e581160abc0488027024e039408fc6db10520a42072c08b055e024401380e50c3e214420440e581ca022c1578091004e047c3ab82e8823f0354045808d0122009c2458837053e31b455080cd08b5039606a808b055e0234048801f01ca047c174848b106e0a7c6368aa1019a03fc11881ab16f9047e00f808b055e0244013872305250396013861f10a226e2045c027127e009c048808d01160d0c11d811f081220dc14f80e51889047e08f8757024e1554204817d106e0a7c622411f823e02f211dc34301160244013826d0dbe0a44277823b110e122c1f0843b0dfa1bd43ab8c9c887710ec64944ef8dbe0a4449f86210eae26fc41b829f1d5a311211dc34301160234048843b18820b8c172823b0aa910ee013846f08131d5c4df4343804e0ada173cf4b03f1080e27d8e150a11022e013827f04fa09ec13988f10115064e0e780f103fa) (q (ReplayFast.packedGroup 6 0x10fc49c8ec109320a6477e8293074a0e8c39690270a16156224cc6771b721c0427d87470ab1107e20f832d81aa34b402b817d11ee038c19687fd1066122e6aa8c4a865b147c74686b700e21b7c24f82930e72157a06ac06f00ae05f435b846f01aa1b7c5df8837100a1ff4426831b14ba32e4196833304ae366a21fc1d1031e0ce475d83151caa387c4b28973078a10b414c8c528877201451f40d580de009c06a8496883f015c0be8f07008614442bf859909a6266449e8cb518960d3602b817d1e0e15fc2cc8cb5152a074403780430a3e3a3435b8027046e04b40b283351b5a091411f8497037206c4402902704bf21dc21e417d80ae05f4357825f056241744ee871f1cca0d34288805f00a20f4c20f857f1b66166220fc25f0d5e0ac482e805702fa277438f834d00be01441e984098ffa0daa1a6c6af04be0ac482e89e31c362774732871f02fa145c16480df09aa014434d803109ae01bc772425f8d5e05f442e825f069a144402f8a2300a227741f0c69b0e3e129a1a6c25f069a37ec0368ba90d5e03f4157905d13ba1c7c101832f07a71a6c253425f87a60d346fd806d17521abc0be806f1cfa00c41f0805f0aaa03f410182af04be260a1f0c69b00de059c8888558871f1ff41c743d3869a1abc02b817d004e31543ae87fb0d9a01440b3869b13ba1c7c25383a98b322efa1a6c6af00ae05f4013834d18aa1d743fd86cd00a2059c01189dd0a2239946d98e3503250e3e35a869f087d0d36022806d17521abc0be874910ba0b9c01184d505d227444ee905d055e2aac07e801700420d348108e7b1b3d0d360be806f1cfa155434d82031e86260c59088611d560ce43d042e98e3e3994101902100de1552173c51100be288c02889dd0d360b0c018871f00de3d942ac42df830600c4096838f02b905f635782e713c6386c1a6817d0a2e037a0bec2e902fa1b5417389db139e234427d896313ba24ac16f846f0d3220cc02b8797017a00ac01c819f0636118c0a583c7152a04b4291434d85d205f417389db139e11bc42e883311a213ec4f2897912c627744ad82df0d32015c5d48c570f2e02f454a801b006e067c48d831b069643f41e342e982fa0b9c4ed89cf00e2234427d896305be11bc41982af05620a3c5d48383017a067c18d83c685cf0b7c0be869910ba1abc82e816714460abc15884d50a222ea403680fd002e3d0c47c89d109f6231c28442df8d5e05f4237874910ba20cc34c829919a23b0450e88bd0fde27344e8871f1486059c16cc4d505ab375426f417d91ee05f212fca4320b905f6357817d04be144416a905d055e0ac45d4806d01fa2c841478dfb15f2379a16ac9db139e234427d85172061097e357817d10ba288c4f189db1c36273c06f807111a213ec05d417d805600e403f84fb10661d2442e805711ee024412f898312ce290c72a8a19117a1f9c3f7817d05531abc82e425f8072375426a86af11ee00ac01c807f09f6006c34c86d500ae009c0b389dd125606d454a8de70552022c188825d1ad202f41678ba8836b092c711417d91ee0abc6d382a90d1a1a4453d416790ba417451182b10d25024623885db1ee901fe34c8f9511a1015e42d805708d211c423785db00fe1ab444686d5012205f401c81670d361fa43b088331b8a1e044f7810d1bce293a0bec1211641059e15b86d50d5a006c01c869b10c223dc1258767025e1a0c4ae8c82812301fc35680570bb611bc2348407080a0ba44ee895b130a399c048801b10c223dc3b3812f1905024602b8471024211bc590407f80ae11bc03f82b70bb611c4090807118961b7c59088f70cb21d9c6c8802b017a1a6c4ae84fb1f9901fe02b846f1c96015c23788330d322de4625405780fe015c3f4876110661a640488167055e284465480710dbe0e0c1498299063605e63c18f931bbd059e02b869910b6059c19a834102f2072456a86b10afe1f4a0bcc85b00ae1fa43b0816702f210cc1c1807f00ae024442d87e90ec21a644198341067604d419a8df506261e0c4c08a1904be27e44b78c4b1dfa0a641e6819f034e04840a3824682f31a644198ed712e9059e02b869910661d843f480c39cda39aa048c2b105a9015e03f885b05b202443b880c300ae0ac43a482e705d207445218135142e38bc43040c38ee2216c013833506820adc797813506ee20dc24b8311068634844428d1e80af024402b82d900fe216c01380af140e27ec4bc8a171c7607240e781d102420ddc6258837092e22fc3248244815f216c84a409180ae0b6403f885b0676024484a818f13fa387c0978b7681231d9c19d885b05621ab432b82e880af01fc73e869b00ae092c3b3809105be063a048c07f00ae1d9c048812f0369024603781c9039e048411f819f036e0e1441b8e9d062a3c041e3405780de01fc0138057015e07240e781d102420ddc04840af80ae1dc40bc82d900fe216c01382e71c7625d44c287b91896125c2c6837680af1dc403f83a905ce312c03f81790ee20ea4173885b00de0b6441b834d00ae221460f8d210f2632ec05788511d5a17dc3028a2503fe04d2057c06f0bd217c431181f50242091a02bc2d900fe216c52e8d23183a347c061817d02ce015c090824702da02bc77e434d906e216c66d888519b105e616c807f10b6009c19a834106760adc09a83770ee220dc24b831111ae) (ReplayFast.packedGroup 6 0x40820a0c05701ab008c26a8dbd0e3e274405b86b710ee3efa05bc69b09fa1b543a483910e060e5c3708da521e502d61898714812300dc1a4405d866a03ec0e8842c80af05f436f814100ba02d402b8090816b00e434d801d106e015c0be86b71aaa028c6cd405d828220dc237805d00de03540be81690d320c6c05b819f029e061414c80b5079a15444b4819589aa137c38f8dd4830b01c477e80bb070613ec28483c700623e344b4414f816e053c0be8121015218742c940b7828205a4426883708de01c401380b7053205b405c81210936069c5d1416d86361a6427d85091eaa371a0b4c057029e2a540a0883700ba01bc0be86df00e2035474686b7004e150c73e87fd006205a414c82a702da061409080b90a16065439f85571db60e3c16084e910fa21dc5b183491b2a235a0cac4fb0d360c3a0c2c14f00ba05f402b85430ffa05a40b6814108de01bc03880d5004e073424d81a716ce2e745d081fd11662ea40118215173d05b6153829900ae035402e8045152a050441b846f00de05f436f8e8d0d6e009c0cf80a9016a15442aa84e709d20d2411a8a7f087a15fc3958ca903220e0c81383c9037207cc4b2416980ae01743fe817d029e150c0a0883708de01bc36f80711d1a1adc0138efd05260e8c1d28bb9016e05a40dc8ead204e10ec3d284970e5639d20b4c1d108de009c24d81fd03022c3205bc14f00e205f405f80b70a16164c090414f828220dc237805d00e2015c0be86b7031e04bc18a868b0ed61ff488282f71caa25941e383c5033e069c806414180ba05f436f80d51d1a015c35b8c4b11ee27a40c78903072e05043458169037a409c0a787a482d31b7c4f4839711ee240c0388e8d0d6e02fc56885451db6053e43e8a08828305f462580570d6e007401c869b02d205f44198d548123007435b816880bb01c402e817d13ce312c47b809100ae1adc0a08121036e05b20a0c05702fa01744f38c4b00e223dc048814f006204bc35b8471039e192c0c38141033e08ac082816d95a202f400e84fb0cba05a63b584ee829f0f844a641418c16089a048c17d1422010c28480390cb202fc05d8091039e192c0cf8105025e061c1148949129a244c49580d70006051202ec17d0dbe01c406a80570d6e009c0a08ba9058e2ee44f68fbf0046017432680fd01fe0a4c39f819910fa14f453c804d1bf60a9c3a980b90d2e28bc0f1814f065a0d2411887ff063e0e020a0c17d00ae009c0a081690cc206140b6849706fe0de42ba86b70eea172c53f416d830a097c0b64185828205f436f80570d6e1284284800511ba061453c89c9031e17ac3b541858a12048419686a282db05040b486610aea05040b4865b0cc2048441b846f00e2035402b817d0d6e12942fe877510a227246848ac3019615e42e580a30f2a158460e8029030a07fc0b64169828204840b48195048d097e2f885b0832b01c40a081691a56048441b846f02fa1b7c06a8057004e125c1be837f06f20a04141823f04be07540ca8199087e37d212fc343046a3a3412f86070a1613ac2a8434390fa18fc3ef425f8be61dd40ff859b030905a60a0883708de05f436f80d51d1a015c01381b9036205a424b823106fa0dfc1bc823504be181c3ba81850b36158c21f88d684bf1b7c35b887d0c8e10f42ce843f152908d635b877304bd05a60a081b10372048441b846f01aa015c0be86b70686342468a8ac30196307459e81830b5e16ec6878d1f0b3618940b4879904690d0e0a081b1037211bc0be8057109a3ab44288efd0bee0d0c0ff836c883f305c60f889d18350d0e3b586b70116148c18a8a4b196e1e744e44141906e11bc01381cf0c96126c0d381411a2a2e7460b86230cd105060d38027093605045b38b430c72122a0a0cf770c2e17e42d440d5893e05f478384ff03a2107c41b846f0282035402b80430a221adc01380510d36135c1a144ff883e20dc237814101aa015c0be8f070086144435b8027093e014434d84d711c20d0e1e980310886260c0bd86791caa15fc74e811f1cba022c07d885717020d0c155449f893e048420f80d506363cdc4fa857307a61424196449f883e11bc0a080d502fa3c1c0e7864b030e069c113894d0e3e24ac1e9805106360532245c6150b51107e0be841f10661a64245441f82fa3c1c02b841f039e0354238814100a2135c34d876b1e0e284402185110d6e23841e98031088616dc4c1817b0cf2063c0978e5512e215fc37482fe883f035402b817d1e0e010c288841f09f6142424f876b0d6e0484590801d09df028c4e4449f89ae1a6c41987ef1d4e260c2b98e8913ea13fc267441f836e0484665434d81f60aaa0a0c0d500be020c29985270a5e0d340a085330a4e020c01c80d500be14bc1a687250a6205f4783851f039e192c0fa88f7186e309c37b8be2869b20cc013846f109a0cb4325849b1a290cb601c8de108de0c6c19680711a550cb6419819f079a25a47738f3681ab264c037817d1e0e015c013832d024214e423881cf069a20dc06a849b0b3207f460b8c1d183222cc42687fd18350d360be8f07065a04840e78471020a015c28f8511142223dc06e891912ee1b7c6258903031e07d4216833506724292196c17d00ae0cb42c8851f1d1a1b7c1a688f701c6127a1a6c17d0dbe01c47838057065a166420f8d2d00de3a342378837069a)))) (q (q (ReplayFast.packedGroup 6 0x10c42e85b700ae145c03386af005a1ec46604215804e02dc131849d00c60664445876b1dd6046410a87a307c60f3c1f28da516a60a5428e868d0abe181c330823e842b009c05b8263093a11a40cc87fb0ffa1f9c08c806311161abc42e8057004e1d243ae8da516a6144428e805f144634c44ee8a4309ae1c7c50b82351186181c32485070ab1066605b82630ed6018c02b80270d6e085424e823b04a6181c33081bb03323bac7d441998b6e092c02180670ae200bc0cc825e84c71dac3ff90f6842b1adc3b5806300ae0854238823b04a6181c33089c9094213f430c8a651162298a12fcfd31411094e35b876b094a272211dc4a30dba1a5211ac5671fa615a210ac0630d6e1dac02b89c909461294250860709fa186452840b78ed6015c237817d016e1adc2918141853e20dc6318ce514ba0a2a05bc46f0ed6018c02b885d1116148c0d582350c3a2e92031c0570282085442e86af016e018a11ac85d08de015c0d581c5174a37a45cc422b80de0ea20bec027092e08643ff87a281ab37ec35d8363057e098a060c1ab0e8502de06a80b70a2234a44e64063818205040be8063042a11bc3b985ef00ae009c25086a30dc2061434a8523062a06ac0e286b50e9220dc3ae822b04322e42031c141042a05f442080c1028237ec3b98027046a128435186e11b4a0e5c34a8295105a1aec35a87c7054a1e8c1938285022e138c01a8062846b21740a080570c0217f42f785f71b4a378c06a80b70e920abc28889cd14861c720bec14102fa0852115c85d0bee08ac6f4881d19c908ae691882319cd08660139038842b1adc43b81ff9e0e3efa0bec141018218042fe85ef0bee015c3578da5030a092c3b286d50d32389c08689db139a41741c882af1bc505060a080c102fa1b6c35b805700ce010c3b981f30d3220cc0c28bdb005a092c5af41f38d6e3be20dcc9f90f1105f602b806700862174158851702fa1d1c38e89db005a1ec40c2417d8a2e17dc30085250d5e0ac442e805700ce010c3a4905d1abe276c6f4895701150506060814102f906161d2808a82fb18042f785f700ae009c27e850f02fa0ac429285170e92326469a82cf04e21d720bec69b00ae13f401786b710ee05f426b85990f4a284c08f88330eca1f9c76784b282fb21dc35b8057005e019c0218dbd13063a24268857f023e092c0c2414180ae00bc0338043018218042f786ab0cf61abc43b814109fa143c0be811f03721abc26184d7098e01bc6998c9b1a7e34e439688a11a7506f626b8f0c837336f40ccc983030b04bc476417d8d5e21dc36d86770d561dcc2bf859909ae3f4c4c18e891e1a3b6c3a38eef105e20dc53641418d5e21dc36d86770d56015c1578d990e8a1cf404187470a6a05f426b8599028105f627e8d271a4a225c77741418d5e284c02b88770d561b6c15784fd1b32135c26387fd1a7e20cc2108d3d104633a2060c5f700ae05040ff81d103321aac0be81bd10ae217436d8185055e366427e81b9018106160a085f703fe06640be81bd10ba19ec0e8805700ce010c0f98511030907ce36d88570cee1aac30085ef1db613f428787471846130c6108eef1b02225c61341bd83a218042f780570d5e21dc27e850f185d06660a081d10bee07fc02b8067008618040cc805702fa00bc0a081d10bee07fc033804310ee06f428881f30afe134c4c88999127a41641d2812d03960594520841d146507ce0a085f703fe05f4060c6b710ee1dcc727805700ce07440de80830db618042f784fd0a1e28e46108c2f0d2a135c10c87a510661aa46168253109a03020dec87700ae00bc30085ef09fa143c51b8c23185e06e461284c11b7a434c4c141b995fa01bc6138897113a30b461588230fa2303420e8c0082fb05040e885f703fe015c03380430c0205f40ccc5250a2e0ac451d818581c22ed448a417d82fa0e5c37084a1028207442fb81ff0ee61adc43b89c90d4e1a8435181b905220a540cc82af0582007c012801917ce06f40f9818518120ce4188418590ee07440de806f187206143e888b7187d07ce26f806f10ee1adc021877300ae009c5098e4f01ca0dec19a82131ba6049403141bd8bfa17dc2d0823a83731adc3b984a113921a8c35086e102fa0e5c43b882d028207442fb81ff0bfa0fc41fa83eb037206f42d085830fde236461941bd80de100c12041b990ee1adc3b982351c9e2bf42e7419990ee1adc1cb86e100861dcc02b8291052a0abc00f80250032030411a8e4f062215fc57e8cb5100a24e4478844512323fb2060c77303a20e5c43b86e1105a0a441608295004a030415781850816227c4528c11181e0dec40c806e830b1dcc370839710ee20b40c281d10086015c0cc836506f6284c20f8afd00dd066651a80671b56072c1f9891516d2023c06b40c197be10742058bdd018206161bc8365161505f6250814103a217dc0ff877300ae009c0be885d0d6e272435386a3053e20dc156884d17c905f60a0805703a217dc0ff8067008617bc0d581c514522db40e58877122a05a628b8eae829f1ff45df414182823c1c357804510ba144402b86d514461b846d289dd13b639944e784d3016e160c2b786991faa06d414c87308283008c26a85fd0bde17dc02b814109be16842c1814f030606ac0e28afa829f18042fe85ef0bee36941cb8de313da0abc357905d1c82) (q (ReplayFast.packedGroup 6 0xabc15884d500be137c6d290211bf6021429f80fc810f015c029876509f615bc0168085067208b40c18583008a021c56b40858cf2015c087824b0ece014c3b2802d025e045c6d2856f03121d2435180470cfa19cc042808f02ce008c25f89dd0a42147400d85710ad224ac05b8d5703ce06740cf908b036502166d28749105e1c044e689d1148624ac82e8167055e017c04284ac83131a8c15283291621043e3b280530d4612843b3875f1e69021602b802d0046379426f4053808e1d9c33c867d0ce6092c02b802f09fa014c7e984d71306263438f8e8912e224444e887030e8e1d2435b808500ce010c04d88ed099e1b7c17982f50a22032c7e340859e0e3e12029c05709fa011c339805303c62742029c7670eca1ff4037867d0ce61c1c38188a7115a22bc6898c7107a20f8c67882f1198d011e02b80470eca19e433e8673025e014c087882f00ae13f43a4905b1dde273426a8a4302cd014e0978057008e00bc14c87650ece1d7c33c86730496014c3fe810f022e36940cc8189010a078c4ee905d02ce369c26a86871b7a1e8c4c683130435078e27e802f1f19066602b84fd005e00fc022859920c22174511905d0a220abc6d3810303de17fa0c4c057005e19e456488ed13c6260c0b384d51b79045e02b8067056214ea087c4fd005e19cc125807700ce010c805405380ae13f4017829909662634029807700ce010c480405380ae00bc27e84b31306290c42e8749144641740b385110562369c6d2868704c6045c040811903c63e92023c0570eca1d9c3af867909421a8c79a8749050220bc016812f008e0c4c1948053011e059c066d01913b9023e02b875f0eca00b43b386a304c615bc2508f3510ba009c26a805f09c2138c08b8285010209c4032806702320afc8644081804e11c40c3849d1675014e02b875f0eca0a04417802d0ece15bc25086a31e6a1d2442e819f010a069402984d504e1014e0978057005a1d943b386790496059c4ee88f5008636940118521033208b41ca81d517a5011e3af8765050220bc0978057005a1d9c2b786fd09421a8c79a8749053219e412580270f461fec3ae8047033e021404781a51e320a241ca81670332277447a80430a42008a023c0270ebe1d9c02b84a10eca1a8c79a87a30ff61d74097802d0ade1d2442e829d053619e4339824b047604140408047144641740b38511019a0abc25d8da501fa08b40108ef2808f1a8c3d187e70ade2774521892b11ea05140298043030e06240878047124209ac26d86c2847704bc02b802d0ebe1d9c25087650d463cd43a4885d00c619e411d828902ce27744f1892b121e2acc04c806500ce2d4c08c852111162b92144c057005a217426a84b504e22b34033811885031d7c3b3805709421d943518f3505120a2c016828085171d2442e80570cf219f433980950dfe27347448a43144641740b385110562135426f8da5204206945a942898e92217402b86790cfa19cc08280930dfe27347448a43144641740b38511019a0abc26a84df1b4a03f48108dfa85031d7c3b3805709421d943518f350e92217433c867d0ce60a04007806500ce022437f89cd1d12290c51181670a22135426f902104762d4a140c75f0ece12843b286a31e6a1d2433e867300ae0a0427d86ff1d360262140c75f0ece12843b286a31e6a018c33c856f050204bc14440638c0a018a144c74910ba13540b389dd148624ac50b81450f8616f445d42818ebe1d94351876709423cd442e87490ade04bc11d8679049609c40b384bf13ba006449588f51566010c5a981190a42222c565427180be08b47d282b10df508ee2388214845b092c19c90931f81085632581870c1608b2057c7ed015d05f642d833b0fda1eda05bc76b00c6015c05b81990d6e085411d827108de20dc3b5817d0d6e3c82138ca090ed60c8c652802f09fa1a6c25989831d56379c12fc9c7061508560cc86b70ed608ec0cc86b70ed627240318a09016e0ce4250869b11310666031888b10ba02dc3b5802703320854237817d106e348a10ac76b06461d246f38b6506161ff43fd87d10b061d746b3419980c6222c42e81990ed6018c237817d070a0e9c6734199816e018c445885d0ed6098c0cc8117042a097c34a86b50581097e25184a114be135c5044215804e1a343ae82710d960d9421e41998e92098c05b833900c6222c42e876b14ee33841b286bb0d2a1b8c50485831afe359a05bc06303322174445821504be02dc28880231b4a2d4c23881170e92347208bc0270d9a1d7205bc1990e92018c12f80b70332222c10a82810a3a282408b805f10ba015c14484710c96347462a8d16851336946fd876b03b6046407c82af0e3a277438f828b0d2a08d414682890c0e06ec1fe428b8942425c52f428190ba342c2388fa4822f1ad435d868d1bf62174131802705820a041578da71b4a0a943a482851a3a045c2388b5485031ad442e8027050203dc14542c1804e1d72145c85d0e9230f468e8d77081e22ac67087cf1ae90a063a4875d1961097e10a80630332222c42e876b004e0ac428b825f05020a2c34a86bb059e329c6598c95116222bc656853519610a2e28b86e3051a149465342818a2e128c2928a6e84bf145c15880430d5e21743b5802704a60b3c35d83631c9e15fc51684d284a7145c65386670a4908560cc80b7042a) (ReplayFast.packedGroup 6 0x1564288810501b101fe02b81171b4a011403f8213139a2744061ce8914861c7c0b384d5204202ba03fc04700ae0a7c88f82af20ba27744ed88f5139e0224468405b90661a640238057004e016c26a80c300fe06b426f84e11e9e27bc4c08e8914863aac50c81c113da217436a87490d5e1d742f288bd0e32101c52642138daa3f520e0c4df008e26bc5de808a835b3b3c6ea407f90661a6401687ef0fd202bc26f84e909ce2a5438f84fd13a201fc7ce8313063636ac1858025069205e438386d3054a0a520bcc2990dbe0a52061c05b1066011c02b83831bce11bc0d5829f01860f243f789690e3e02ba02dc17900b606861c180471bce015c14f8a8c82f305e43f387ef0fd208aa0bcc05b0706011c6f380c390661a6402b831b02f1016e023805b13ea280c061813501160e6c1898df5066a39aa061c05b13ea20cc34c8ebd00b624e44fa8f4f025a280c06186991066068402381ad066a0dac022857f02ca1abc0e88167004627742888e651b6506b654a81ac834301140238a9507fe068419a81ad98c20c2a0d0c1d102ca15fc75e836a8187216c3f483410b1a1ee202dc271018604b40d0805b07fe0d0435889f11276399a02dc06f04e23b0448c88330d32015c0168047152a01144f686df00ce074402d9093062219fc0128741052e14441578a45020a236a02dc1d100ae019c02382710ae6018c0d6830106b2100435b804500de12847608919005a009c84986df0cfe084c01a805b003e01ec22284710382127451a405b80ae019c419869900521d0402d8511148906b635b8045008e2a5448c8057004e36ac185802100360094200835913da1b7c1098297035a11120d0c0c300ae00b40238f4f13de27dc75589fb0c1e082c0b18a950626097a061c047026a022c13888330fd21a64061878313de27ec735833506221a24348833f066e27e442d80570ae6018c01686b10f6a27b42bf85870b160a0425f84fb1e4a007c14a829904920682141c1a502990a0600b8f24835b0abc7f641a180ce3b0448688330d3200b404f87090e0e026c0d681a10e9a1d2c36b86d9020e23f2061c04701161fa409a88330d320c4c6fa8335018509c64d6819880c71a6481f404780ae018c138802d025e0c6436a828111a23f5404a835f050627741388063008e2ecc162841905510a0e03182710502234402b86d51faa025418c812f005a4062140c0630632011c4e88ee7073509c603180470496015c016812f06320e6c4f789f71caa2ecc57a826b80ce005212dc57f02c105e614f8178845b27d43c4413fa0423e92031c057005a04fc03183390262011c022826b09aa096c26f822d00ce2a047af426b827e018c02b83ff005a04c41258067039608b449a8cb513e215fc204425b849600bc6de89831caa23b417f806715e904fe0318339008e092c02b813f13ba1abc0b384d503c6437c26f41e38d3638020b4c067008207440b4413f80c6011c19c8e510daa092c35785ad013b421c24040638496015c0318067013a0ac4154813f13c502760978057005a078c0318067049602743b58901131a08ee0be81f2815f13544ca409d825e015c0168067008e092c42d833b044e02bc03786b10f6224043df87b7132226342bf87e7013a2efa113c015140908460378241048e07247d641e38086018a0bec69b207d00560218014827f010c016812f0029042e3b587fd1e35027626a8dbd1779021e34d836880ef36f44c1869b1891018e02b8063010e06946d28dfb008e092c02b869b09fa042c01184d51b7a260c4c68a43122205f407e8105013a312403b410b808e092c2888f0710ba1b543a486af1a91021e0318dfb008e092c0ed81191b4a3e9407c8f070d5e1a6c0be86d50edd018e09f8087124a086c031846908e2042a031c13f010e141c280821b03c605f44f2897913ba24ac5dc885d055e04bc02b802d1b4a018c0118fa509e2137c0d28433086a061c176814280c7086c0f1817d13ca25e44ee871f17721d2442e82bf055e24946d280570a4203dc295822700c608d44458d570c0e35bc5728c3d0266067410881b2844f217419d888d086a35bc5728d1d19c20844243836683c736946fd805701fa03e40f1852103ce27746f1871f0469086e296853f0045078e07e8f0700be0666357816682fb0abc1548bb8827f011c02b846f053e3a7478080c0810f15bc0978057005a36946fd808710ba1d240be819908e206940c3864b042a182c1138105039213c407c8511055e1c7409f814483331b8c3708da50d4637ec0ed8fa50232017c29080f9097e3294146801b21a105f66fd856f010e1d2436a885d1b4a1a8c0238d0d0332076c7d2811900be148407c84bf0d5e0abc00d85710ad21c646ab89dd130a05f403190d1194906666fd80870e921b5442e812f00ae00b46d281a5030e192c0cc84f307ba0a5c15786af028a04fc38c419988e21d240138199093a0a0c3ae8afe83332e7c62a8b9c810f369402b8f07177227b422d86df052603f41ee83d108e206943258086821f15cc25840b7805a04bc749408f825e096a043c5dd1739021615880538a2e237a023c057008e11bc14f8837010a13f40298db6810b015c023829f08de1d943b3875f0ce612843518f350722014e4eb896f0181011e3b286790cfa19cc0238053021e1d240438703139a3a24521905d02ce))) (q (ReplayFast.packedGroup 6 0x147c27d850705820b1e0848cd68583123c59790b28553137c013806f01ba15642848067130e43bc07040dd820a037406d81cf00ce0482146c06318950a2636a803d0562217c0138ff304e21ac403785170e42278c4ed8e1b00862fe400880e101b607240e78105091e0912138cde704e10a06018907484e31ac41408027007a04d47f887eb0d320a242c0828d05521d5401680670ec23e7c34880430582134426985111e1e32fc42b8ea5140627f448c89811fda370c3c3848f0cd60c4c1fd819f04e10b063b089911bda260450187870f760c4c7eb42a98d5a21a414eca03135a0a6e28b8060851b04d47f886990b0227a462586910d5a3e7a144c68f0d5616047cf4281807a04d41a983872142316486787610fd61a643c3868913de27dc2c08e8913f6183c1408288851711f40ee8dba85132ef4808828308fa077423088570d623a92141c18705050a0609a90a10fd61d8434c835318b21e1c4fa8573219e1a440318c0684e3144426a84c10a9e1fcc3da84fb020a413c50142498ee20c8c40487a2844b01d407bc1e7033900f609a8e0f007a03dc288802309aa04d401382210b0208947f186b104be09c40a683131bce09245a7877084e302cc4d58de70b8a0cc4124425f833e06942478119221109460168221028a17040cf81a50c92123c08c8ec2849336ac19186991f3d089609a80f70a2200f42c080270442008c26a80310d3612c44b389a50b8a1fac4304221830e089201ec0f70a22008c7198027044a137c26a8ff31baa260c744869d0ec21ac427384e900de37ec09a8da51f4e1b54086800d09a215fc792898906ae0d1c01e81ef0642233c11040f781ee3e9a112c48f0232076c0f240f7826a03dc70741958eb21b4207bc6d5026a218434c876110be1ab407b85810fd63a940ca9070807b36946f38dfb026a3a0c6d5868f0d221a241128297052a094401e82b509be0c343ac8f6281ef1b5409a88610d321d8442f86ad1bf603dc4c481750afe0cd46f887bf032b003484440f780de1b546d2813510c2217c35681ef03b6088415780f70e42008c0ca89dc8443379c42f828f052e23dc34886e1034a36ac44783e307de2e94581822117a108ae1d18310843301bc2ac420b8ec21ac434d84d70fd6266a087c4d5021d070636a8084834307c40ef80271fda1d54157864283330ad407e411f8d6e1b7c66480271ac1045e2bf85810d6e21ac08f40f1866a1efa040c779141901fe36a868280b707347db405787860f24189882f0f45011e34e814b124e02cc47689f90d021e22013c04700ae016c3b8802713ae25bc03f813510c20a7c040407f804e274438f89cd1d5601fc02d8057005a04b407881670dbe045a0b3c9f107fd045e02380570d6e021c6c440f1804e274438f89cd13f601fc023805b0ee2015c26a80af1b7a082c0f9402780fe011c02d877100ae00b408b84a10d463cd4407885b004e04b42c680f107fe135426f87ed11d103c6022858d0682019c4f88939127a18345038736804f01fc02d81170d46011c3b884a11e6a015c0168027026a0ddc430849708de06ac14f808101e225944b582ad04a23a244868ef3177a019c7d984be822f011c02d877100ae045c09a8861053e02044b4813f8e3e05f208bc05709fa1a6c03f802d025a045c23781ab053e20dc383867f027e0ffc57a84d5079235046de413f80ce010404f90091215045e02b84fd0d3601fc36f804700b61dc401683231bce3e9c430830b03a2009419a8179052e0abc08b867f0e061c1c44a88af172610d208bc04100ce04b401680c391da260c0be4081826a06ac4dd407f8e92016c0238057004e01fc0cc84d500be030c4e689d11d123aac38f80af1b7a13840e086af0eba3694810837701022d4a061c19909aa01fc023805b0ee2015c09f81ad01860c8c430830b026a0cd40b340c38332015c09f84fd09c613840d0807f00b600b402381ab0722030c09a89c3022e249a061c83708de011c3b88027062236ac4bd832501860c320ccc1a100fe011c02d877100ae009c0cc813f09f613f435184bf003600ec4308dab055a11bc41b879f0432318a0ccc9cd1486066209fc1a10e921b543818705106e04fa0d6c4fd0add068603f804700b61dc402b802705320a7c19188610616009409a8335223e0a54157825d0d1a1a1c37182cf0d5e41744ee871f1ca239942d68bc90ffa02bc54f8f110045059e35790de828302bc26f871f09fa3d5a09fc04700b61dc403f832306160cd4430813510ba19bc339869b031204fc0b385d713ba39442d6413f808e009c26a84e109c62dc41a441178d3619bc7448a4302ce135481084de818719bc02b8965018625a203fc74910ba016c02380570706379c23781ab053e20dc1e4896512d625bc7448a431d8228841c888c10cde1a6c0b3905d0ade135402f82b10c9604fa02dc04700ae1a6403f838300b6379c18d829f1bbe3d641c8405b80fe0e0c02d87610ebe011c35b811701f60aac6f3883300ae009c237829f109a08640a08c6304ae0ab208bc1a100ff011c02d8761011604b4340875f0cf220cc34c8057005a009c03f89ed00ce010c0e8844d11ea23b44c88935122a27444c180630942070479a86a11b3e27b402180670dbe022c0378117053e05e4415801f004a00641578b051fb2111208bc67d0e0236dc3a384fb0a9e) (q (ReplayFast.packedGroup 6 0xf4c2cc88010fbe442c42b84d5010901f636a808100e2015428b803d152a148c02180fb0562009c04d896700fa067c0d38d2b024219ac1e9859910023adc3ef81c9048e215c234902c8137020402a85170d5e010c07d8a95056226444ed891509a60b2439080e10afe135442b81c91c9e3adc342809989ae404203ec0990daa020402a80fb05560c4c28b86af007a2a5429180430562009c4b1807d059202144cc8e65123a2774070871b082e1bd41e3407d930224a407d82ab062600f426a807d10721a640a6878b0b7a442a03ec4d500f9026636a808100aa03ec15583130a2e1abc01e8a950a46010c013809901361354269857f0196258c1e5883900fb01f402840cb8daa010c158802713b62454390871b01be038442b8747039e1f7c33587f902da1562040c05501f60aac18985170d5e022c1d18185007a2a5429180430562009c03381ab0daa0a7c040809909aa026c269857f0196276c48a87210e36261c06e80e110ae045421487df0bda1fe40e2883910a62e5a065c29f035600b44948963079620bc41c87f90ade1a8c2d98b4c81370ac44c889991cca258c48e89dd1c05026628b82b1059202144c8899912c624741e1841701c1020614f80671bba009c26a807d89ae442a02ac09900aa0cd442f82b1007a01f423681cf086a25dc48c8517130d01f6013809b00fa05e4040807d013601541ab885f004e00f406581c503aa0792065c2b1004e198c311862111ce032c64a8cb3193e0ee4441875b128a3212065c2db059d020603e809b007a062c04081c50bd217bc44740818bf21814447407d813600f40d5805506ae217c158802709260b3c03e806f0196234c0408a8317062e1c57781070bc20dd410b4081804e0ac442f809b00aa0d5c24982cf00fa032c469806f007a08c40408173177e187426a81c5010a1b4c0c840cb807a06ac5c58aad04622fdc0658ca70bda07142fc83a304a5020601e813502ee18f4040409b820a019c15880430a2e036c48e89e500c1020644785ef0c0a071202ac6ad056204d404c806700aa010c28b8f2502ea15fc0e48d6309a501f628b807c80ab020401e809900aa009c09a804f059e26746b282d705b6026c0c5818d0cc6188c473418d838a071c1d18a008317009c0bcc66b048d026e0d5846d021206fc5434081807a02640d58055026a020444785e90bf2191431b86410c7a07140bf804f059e359428b82d715120424121409981361d8401e831b10721a643c4809913dd026e36a885f0d5a009c0218517010a018426a89dd00a2399434d844309a601bc40481928133290c14d405590be1ab41588027007a04d404c81c90136077c03d8a4900aa067c0d580710daa19ac695869b02220e0c0bc88d70626062c42f86ad004e1e643cf8cb308960ef43a38b9a83171d8441c8683045905e63b8830506363212088c3110d22395a03dce0700f5015604c803d0136075442f82b119122e2c19b8233046208bc6568c95155a2ca4235861d00aa00f40e286d50222248432a818b0b72021204dc85f0562069c04d85f90c0a06344478b8a8137069c0fa85e90c8a070c5c5407d8d5a010c2c0807c81331ab456a857f0086145c03ec4d31cca2774030407b86221de4447403d9cc200f403e89831486065c14d8197004e00f403e8de70ae627d44c689111fe61a643b082710d6201bc02187551896019c016807b09fa06cc18982c7091e02640828b41033e06ec3f08931013d026604d80990532067c0fd407b80fa260c1388c4b005a065c0138755007a010c41f8de7122601bc26f85650ad605e4288854f0aae041403d859710e2068432341b38d3213f43c48787105e1f9c47582c7091d065e03e857313ea260c7f986990ec204d41a98c59032e3fd40d94197a19e1a4435880ef007a010c1a98de71226290c36a85171196368c5d88461213a215c3e6407d9fe6065c1a9813518b201f401e8271219e145c10882a90d1239fc1c38df5063a0c843488761051a0a22154c76107363734465428989be04a45d882890eb214ac3ad84bf003200d415e8296851b00f486780430d2204d41c383531bea3fcc62c86990ec220bc1f88789052a27bc00f89131b4605d2144c4df0252145c02186b100de239c475885710ea1f9c292907109ee15fc22b82968423433c3488ff300c603ba03ec1971fe601f40318c5c80fb09c4867877b0d2204d41c383531bea0e747d186511d46370403e83e3213a07c42b5860683670d4c5d8887310f501ee02184fb0a02181c36f807a832f379c0138ff304e201bc01e8289107e010c3aa828d09be05e4288854f0aae13ec28485070a02041401686df0aca01ec303859710e2191c0d081df122a242466b407b80ce009c481807b05320a5c04d82af120e244c7f6848f036608420bcc27109be009c3aa803d008620fc6f38ff30ec21ac4037813502f20aa41578a110dbe019c4ff8291052e007c03e807b032e03640828f390ab22d0428f850707de181c3bd8daa832f07242158425213637c20bcc27109be00f40218027107e379c7f986990ec21ac40378135122e24547328ee71212134c625857f058204140bc848f024a049c5df87e710161e1c3c08313105e37d41fc82a5061905e60168067004e1d540e78cd7034a13ec04b854f0dda05e437b8481032e28f2160c4df0eaa01bc79c85590a36) (ReplayFast.packedGroup 6 0x9c041910b0026020c34e8117022a1abc0068dfb026a217c3b0812703161f9c3c389ef13f63ffc3da418b81061a74018803d034e00340c5819380de065a093c7610d3a00c401e81a700de003419a81270fce064c0cbc14b00162efc2bf818c83271a740c5c0b313f220e43c441278ec23f92009c03d022a11b40d381170d5e00346fd813500461354093817900621a746ea8983131a25c4059814b0016004c0c684cf0afe3c944ec8177066a217c3b081c90bca1c4c21a4179801a137c0114127801a008c08a81270f3e0c9408a80271012135401e846d034e045c357806f001a37ec09a86d509be13a427380310d3612c44c1898d12e202cc0a5800b002606342f2857f1e4a27647588177066a0c3442f87a70ada07242ef81c308622dec1d98bd6824f1dc4006802309aa00f42368dfb026a0d346d588d710be0e0c19a84df00621a6c25889830b9a25c47248176822f045401386af00de003401e813506260c6c512834d0ee2159c404838310be235c19a86d50316069c2368127031a15fc0c987a30ade15b434b86a50d3e00c40bc8fd1022e008c26a84b1123e38c44c1411790be009c3578511022e28c45ec844b0e8e373a0c9c6d510be0e0c013882f107a210c0c9851d0a422bda0c9c46d0046135426f80310d361db4258806d1752260c2788e30831b134c4a584d08317009c40485670ee201bc00681db1312165c08c823f048a328c249818b107a210c303851d1f49062e3b88ca3001a076c4c4813511ae00f43d1856d0b9a1a9434f81c512a20c32093c313026a00f418d877111ae0d3442f8a2500de069c093859702e2381c2b6817916062f441068b6c82f30c6c3b883131946070a093c03d034e0c4c1a6885f004e0c6c4048135144a01bc0068dfb1d622efc0bb856d00be07bc0e18e07178a13245e541178c82381a08ac00d1c6502ae356871b0e421d1c42c80aa820f3994822407d813225846ea403f89aa135c10c400d807e00f409a807d0daa041c1cc8e810116289418486910ebe1dc435688390d320454018810d12b2004c006801100e2011c14a819f034e051c0ee81210479045601f803d020e3a043b8875f0d121a441cc8309026a28940458e89177a4044033802d0356045425f801904aa0a5414b82b30559041e01e89ef020e1d7c3b8831b10720e4a083c03f1d0102c638e871b10ae1aac3568438815b1b5433786ef0a2e1c6a03ec03f007a0e6462e86df1d463a0418482910ee2093c156827b066501562348485034e0f0a01fc03d00aa02b403e86b10ec200fc08381250086009c08b84df0161045e34c803d10720c6c08b88550f11049626a87610161047604f809709f604142ac40b1805a06ac18d869900ce04540138755053e20e43c480b113ea15644868f86822b13ec14f88390d32027c7c88788815b02b4083c03d007e032e0d5802d00ce286a056c02700aa15bc08b8377007a00fc09a829f00861a8c2508771035600b403380270eaa272479a880f0d661ae405880ad09f6140404f8907121a3a244a78bbd09a614442ab8105019604940938b63050a36ac01d83a3074a0964652828710e21752065c1cf030e1822058c0270c9219ac23681cf021206a44d08228815b010c03380a9020a025c4838e89177a134c288854e815719ac054c55900be1552042c6b30ea21a847b1403f80fa00f401f808509aa137c34d80a901363b346ea40a9807a00fc04284df010601bc02a80270eaa02a42aa81210246139c2748e8d0ee20ddc4048567092a23ac747883d108621c4303813507460c4477e82a7061902a601f808509be1a6c01884e7010613a426a805500fa3a340138755007a13ec285853f095e15cc4fa809b0ace009c4048377127e01c4037803d026a02a424a80ab089621c44338607074607540d8819c81571dc449f806f026a1e7c466879b1e5e36ac2ea8357061a0a1c058825881531dc44758e8f107a1e7c4388a74810b01f401e80ab06361d8441c808509f614240188f9c810b015403e80ab007e1ac4696803d013627bc49f86df12260214021806f004e1d542a780a90a22203482340ab80aa00fc0378e8d004e1d5401e81350ee20ddc40485670156153c2ac851f0242048c24a88eb0c3620f43cf8a74815700fc013880906ee1dc40428055008601f4358806f007a02ac79c8511208d02ae49f80710dbe009c3aa8121023a02b405581a708da12541498a2b1d1e1cd47c089c8810b00fc6968055008601bc013875500fa00f44c8899912ce260448e86df127e026c1bb808500623d94054c54f0ab2144409080dd034e11b40e78495055e314c41a80a916d1026e18d88ee807f01f402a8027007e021434d86b10086129c26b81171ea10266358804309a102161bb8055026a00e402886a309c6138449f88dd009e0a145b18081854e096201fc07d00aa009c01e813506361d8441c86990f1227bc74489fb0d62020446e8bbd007e404408b84d31d4a14446d84081841600f203ec055004e00f454a80fb05561adc4358313087210f43f3880310020ccc12b88390d321e2c4fa857307a6128479a40558102015428b86af008603ec54a82b1004e1b5403e899113b6134c16487210afe135442b8e4f0fbe1a1404c880080fb01f4001800f00aa03ec155831312ce24a40a586d5010201c402a80fb004e00f40cf81a71a56))))) (q (q (q (ReplayFast.packedGroup 6 0x41040cf8315029900f60c387f90152037c437815308962ec43cf83151655004e3b587f9010e1abc2cd859d0afe00f4021851709a6264474489a30096004c091875b00a2142426a80a90c923cb4335404b801a010c35785170afe134c4be8990807b09ec139876b0ff2021c006803d00961a8c08d875b00ae135403a87a3062612d4097802d065602a4110864902921d3c2e040758ed61fe4043811b001a00f4025884509aa1d6c097802d062a06ac25a814b015202cc324866b13563cb202bc11b1bf6008c28e8057107a210c303807503ce0ad407c4057804614743ad86a31bf609ec13987f90ed600343d1832b0ae212344718aeb02663b8a025c6af09ae3b1c01185111396132a01ec76b0ff2021c357800f09ae3b1c0118511099600ee4c8801392ce0f4a007cdaf0095003601e800d01d2004c0078fe309ae0454013803b04e609ec76380230a22015c54a80fb05560ccc3fc80870d5e03c4006800f007603a47f1801300ae3bb2093c27f04fa09ec13682b50c9d021e35b886b0879015e76380230a22135c3588581011500ee006800f00ae044c6fd806d03b603e41578fe30076144400984d7022a03a409a8bb90d5e021c07d817f01e315fc045c69b040d021e357858110be3cac1038e650ce227743904057801a003c7f1803b0106004c26b8115007a061c2368b370af20ddc24a403b801a004c0078fe3022a37ec01e802303163204765818708da05e424a81e7221a2bca007c03d0356049c02b800f007600f418d80e9029602cc49589f912d200f418d801310721a641e5878b07061fac045403b8ee2021c2508185001a343409380571d0204d4779803b00ca004c6fd803d01e2076c5a981190a4203e415a82ad052a0e941d18ca4830b049c02b87711d02009c04386a306ee003409a84a11de600ec01a8065002637ec01e868d01e2076c5a9811900be03e415a82bf050a1d6440386d0810f049c02b80650012003c01e81ab01d2021c00980e9001a260c4c68e89016605140a581870626076c5a9834d1312144478386ad2089049e14f803c80af003409a80571c1d01ee0f68dfb1285015e01e81ab0026003409a805706260d3403d84a1024e00ec7794127801a004c01e81ab00ae0c4c1a6807b063604d45128da5074a0e8c0788b530a3a148465240f18356061c23681bf15da2bcc16e82ac80f71a6c6ee88d51785015e01e8013001a015c07d82ab024e01ec2888f070d5e061419980f109ae28520c2c00d00f6148428e803d00ae022c0d58013030a0e8c65284d71bb901ee02b800d004601ec26a803d01f60aac0d580131bba13842718fa501aa061c23681bf16c62bcc16e8aec80f7049c01e80fb0556004c03d80f10665049e07d82ab007a06ac009800d1bf604d41be817503b6061c23681bf15e503c625080fb0556003409a82551de501ee765833304ee09e427540578d62004c00680571e0e160442f800d0a223c1c01e8da50356004c0748dfb0daa01ec0ed811901f20abc39089dd1cca24ac078818c80f71b540d5818708da049c0c6800b0286249c496892b148624344b4807a824f1b544c88e651212258c4ee807b813e0f34379871680af00f40d58013001a37ec09a802309aa015c42f8ddd094213842718da51f4a18b40c381bf007615f409380fd03de0ad4156830d00f62dfa078c00b0295015e0098581001a00f40d580e91bf603c4006802309aa00f40d580e900ae052c4cc905481e324b44868097020a304a02bc013001a02cc14183d6802703a4006803d0026015c18d80f107fe256426f40f1802600340788f07190103c602b800d1fc600f400980e9022a2bd418d81a708da20e478b40e9801a00b40188fe280af003409a8e0f01d2062c006802309aa00f40098cf5004e202457a877100de1d5426f80310d3624cc257898d12de2ee4078805708da076c31a418b801a445401e40f18d0a1a1c39f40e9802600347834013801a37ec09a86af002637b4501818b022a064c07481db05a2350c0ba885f0ec203c20c9c18b002626444b38dd509aa1a7408a8027007a0c6c4c088ef2215062e00681351c1e004c73289dd1bda280c4c889670d5e01bc0068dfb026a15bc018819303b60b446a1817510be0cd40c587bf0ce619f4259871709f61d1c08c80a8832715bc0188771002639944ee899112c6259c357800d007a04d40d3846d032616642e6885f0046144436a869b0e2e12cc37986f712f5064e0188027101226444b3806f177e135483a4117804e045a0bcc06d0b91049e0068dfb21c9045e472844b05ca1252074c00d1bf604d40bc80e901f63ff2074c03d0ade0c6c074401380de00346fd8135022a045c00981db05a2350c0ba8335024e062e2888fa4824f1abc0c680010016217c08c823f033e052c4938a4313f61efc6d2867d1799004e08b8115004e1abc006803d034e004c28881271012017c2b780310326249c4968a43122615cc0c58197004e20241bb803d08da01bc00686d517520d6c0548717084e1d6c42b885f092a03ec2cc87aa831700c40d6818a832f13ec0c5c69b0965049e0098117022a00346fd812701d216644ec40e9807a00347f181bf094211b40d3806f1bf604d442f862d0076062c1a38f2502ea165c074807b167e0df45ca418b88da069c1998b8f171a2bc410f849505c62a12093c013022a) (q (ReplayFast.packedGroup 6 0x1b54357851705621c6c06e87210e8e215c3ef87e3066a034c26a8e1f12ce010c013897d00e236441018673015219ac1268e250175034e04c899112ce010c4be805107a603da04cc0990d5e01dc021851709a615fc16484d5004e034c09780990d5e01dc021851709a615fc16484d505621b5401387f90496245c4ee80f709ae014401680671fda1834045892d016d03de01380771f61034e097804304961c7c04e80510d36129c7d8409d805a019c47a40998dbe009c03b876b0ff2021c19a89b70afe1adc0218099031e027480b867909a614446b0409d8afe16640b581731ef206f446e4099825e01dc01389b70afe010c3b5824b005a019c47687b1130624d4817859907a607ca03bc077013a1b7c021809901ee2644069856e81ef04bc70f897d0c25034e2c08099013a010c3588077025e1b7c19d87670496009c5de84d30eaa0144288802d00ce0054113895f0f7e1eec42b87e703523b6a04cc09d01a616041e984d713063a2404c40d3806202740218077025e092c013806f1012034c03384fd20120054485875512be0b1c8918b4a81a7009c404806f006202740218077025e1b7c19d87670496063c6c8895d1de2387c6f6860d140e25cc3aa81a10afe1ef426a83b701a6034407b84368343010c358833b0ece009c26987bf01a6034407bc857102611a4747409d80ee04bc57a8b7712ba37b42b983ff09aa0a045e480f680ef0cec3b3824b0daa217c35681a100ee1efc5018199013a03de07b800e813b1d9c356885f067601dc14e87be80ef1ab442f86d50ece092c2c080770562145c390809d13b901de0138581101201bc2bf8bbf034237ec2c0806f0d5a1b543b3824b09aa017c26f80770d3600c40368ba91c4e0f0407e89db13060abc1a884af03631d1c49941a98d1e1a14097833b0ece009c17d912310290686356885f0b1a0cec3b387bf140628146f68e1d196a2f220cec983207d066634d8682832705f44e9418b88d209020c4c3130f4506162c689e082ff37ec78385a482ef04b470e860f0e1605820a9c6af0b0601146d98517031904d60c38f28824724b42b9860f124e003412586d507a612e408ac0c1001d03de01380df0ade088412f800d025e00b42c086b113aa0cec3b389fb1caa1efc5bb885f15e9037e2b7800d03560c54097802d029600341c28315025e009c493860f1caa2ddc17b876b0ff20cd404380c1804e00b4006812f12da00ec091825f108a030486081348183009c01d825f12da048c00689e3025e0354351811501810356016910081831fe43b586af0a42147402f85111b4a211412f802d001a04bc36a8263028a1e8c49683290ae63f4c11a85711aae03041478de307de04cc07b40c181aa369415782b50e3603043a383e301be0a54492868d097e1b4486341359b4a37ec01184d51b7a1a8c0c484e109c6040c06a8263050a046c0cc40c18e421c6c42b8ff68077278c4b6895f001a04bc36a829f062a00ec1c28e9d0182144417b8679082210343904123804e00341108187053e030408c866b08d2208208ac0270d5e00b4006812f0ece160419d885f0f7e1504502825f044224ba081c581001a1d9c356812f0daa135407d9025004e0cec42f90570f7e281430789a904a103ee26a851100be1a641fb40f18356097a074c02d020a0464058c1a5012d01ee011852111f601ec2b4859e80f707b46fd804b02ed01d635688cb1c863e6a025c6a30036009408081030436017c25f403d9e0e0ffc166887f01fe152c2ea400b8d461abc01387a30ae20c4c005892701663a2452189ab031a004c0d285a90c96061c2e085c3098a288c47d88571126119c1ec8bce802704640ec400b805a052c141819f023238e2004c59b0b3a1dac2bf87f9010e004c00e804b00161dac3fc80870d5e003436a812f005a00f426a80230a2201d4493892d12563a245218e55121a25a40c6800901620a7c18a81ab012e027c6d2810500f60e1417b83cb0de6109a058c0230a3a1a8c6fd876b0ff2021c35788450f4615c405880df124a12fc00d801902ea079c6a940df889623ac57583cf07ca04cc11240b18ed61fe435188450f460ca41318511010e1d1c3ac852b0e2e12fc42b803508721aec142408b908a19ac5a5848f0e8e2c9c4724075805a003409780b70442015e12f8144807b00f435187f9005a00cc4d189a51d12258c786803b108a088412f8b4c807b1dac3fc86a3124e24ac74489691e1a008c27084e30076211413187a306520354142403b801a0a7c8128b611f4900ce016800d025e3a4c128400b8ed61fe404386af09ae3f4c4c1898d12ce3a2405989a509a2002c00489df04a100763b587f9010e00f400e84d700760b2200ec03d0b3616742bf801d0b36142c2ba401d9bf61dac3fc80870d5e015c015801d006601d4288802302f22ea427581e70d9a1b2405486e10dc6197c303407589ae022a02bc06d09ae1dac3fc80870d5e0034097803100ae32040a88511062a04f4265835d0295015e0c38031001a04bc0368ba90172067c0a2892d0ae60f4a01ec509007a37ec197403d8d4600e425f805f0ed61fe404386af0a2e15fc02184d31cca277474489a3133224744c88929001a00f4090866b0aaa1b543a380b10562168a01ec6a3007212fc02f84d50ed61fe40438f2d030e192401e87470a961b5405884ed0562) (ReplayFast.packedGroup 6 0x646096869d09ae22640c188e1066a1c540e88dee831f01bc400844a83130b347838ba901f905c618c83551bdd04ae0958131214505ae037882f106621bc7fc410f80de13543838701093213ec25587470fc10306087806701820034125815f808604bc0168b39016d043e00680c1062e1d94125869910721e244f78e55189231945d940c189aa03040068319021e0d842cc84dd00de1d941258043177e2b543f381f103d204d401c85650d320e6c4f78c490d6e21fc36080990a0a12fa09ac319025e1d94125869d00621e1c4f788ed00ca3124824410f86c2166426e804300ce00343b2824b025e0c640168b570735037e4cc891d1b462b52060c4d509ae03042bf80f7001a1d9412580430d32037c28b86af0daa39bc26940df86c221fc6648ea3071218c4328845f05161d5429a853907d6192c084883315b9030626b84d50182037c07bd01101cb1a1c07740df801a010c0338765049604bc7a7802d16ad030626b8361008613544378e130fce02648088067001a1d941258699025e0c6401688ed1da50266342862e80af00cc0068027108a015c12486970d4602645a889831d122f24404884504921a5c3518b5113063a2434f86850ee20304037800d008a034c28880230b9a18ac27480a30691034e26684cf0d5e26da04cc033004e015c42282490d4600c43428697001a13540118511008a3c1c36a86af013224e42b98ded135a2464259818d09f606b42bf835b133e1c5a04cc6d5004e2024019800d008a02642bf8ec909a639040454099804e1ef202bc033001a015c15b90dd00662f240064079930601de7448bc880af009c3fc8033064621145b286970d46135c5a889831d561dc4006818300ae21ac4db80870afe172c19a88e502be07342474057804e1fe40198323108a2d9434b86a309ae2d444c18e890077054c006403380ee009c0198057007601e475d895d0ae615bc34d8031096213547d8407980ae01dc013856f0d3600ec022833900de00cc3fc803100f21e8449c810f177d01e603b80270ff21dac01980d30d763b7c432886d0c56097404c804d00ae01bc24781191fc2282428e807901f9034e069802700ee1fe4019805700de2114051816b02260a142748fb081a7015c03b8027108a15bc34d803b008a0ce40378033136e1abc36a87f9049609bc244826311d6239434286870ada159c3a3885710da18ac01880e509aa017c29e854b0962260c5218eab21a61c643d08065055e091c27c81911bc500ee02b806f00ee009c01989b701321fe43b58dfb0ace037c069834f0fbe29fc5df8eb11e4a1a342b6856f09aa017c57580250d3600c427c84b10a06224401d848901ed034e01380770066037c02b80d3022601bc3fc8135108a05ac0518284826b009c03b87f9013200cc02b8171025e1dac1c28315034e11b40bc8927125a24ac72a857312d20bdc1e39105105e1a1409a4179834e0c5409781738ade00c40a5417180de08e402f8bbe82d71fe43b58845018104d63fc876b0ade1e8c34d8031096640fc27d8ba91d71044e3ac838e81ef1dac3fc8845018201bc05180d311d61d64142834f064e0e0206fc6bb06c618aa069c4e92215030635283290f45028e246875b11d5015e03b8027006626dc04c8057067204540a94057825e01dc0138033136e0264091805701a600c41e989831122395406080a3062a0bdc0a483350269028e5d480270ff21dac4228221028a05240cf83130f46028c56840d3813201dc0138033136e048c007802d01be088412f90d680af026403b8027006626dc091812f070a0884069800f005a015a069c12f0daa092c34d803107a6260c1f4814880670264013857f025e034c07b8113066a00cc57a8da50d5e04540a9818d1bf605ac0b88123044200040b983d309ae224478680c10b9105ce6fd805711b904564c88999132e259c49e83d30b5a0452019c113066a009c07b884501a604bc03b87f90ed600cc4c889671c3e0f4c17b86a3031100ce08980990afe034c19a817302e237ec01380f7108a04bc03b87f90ed6063c496895d134e0bdc18987a30d46135c786803302f1063e08980990afe034c19a817300ee009c07b8845025e1fe43b5857307a61a8c3d1831305ee257c307818f000208840a4418f80ee1dac35184a102261f642bf8099031a1abc4e44173825e01142d68939126a37b470f90810319044e069802700ee1fe43b5808700120ce42d68e7b02a503de069812f0afe026403b8027070a0c5407b8113031a264470f82f71b960cd40044113862a0e14069812f013201dc013804500120cd417b895d0ae60f4c06f800e81ef0c541c280d3025e026401380770ff21dac35586790d5e0bf40438cf512ba257c72a83350ae638744b283d3177216b45b084a11bf605c40c9806d022603e2069c57f013201dc2cc85cd004614440698ebb12ba37b46d986af07fd034e06980990b9a008c28880770b3201142bf80f71b6a36ca07bc511067204bc04c802700ee1fe44c889991cca387c49e89dd05fe1e84783867d0cf2022a069c0990b9a008c28880770b32011419c857f004e1fe457a83850daa1abc0c689991cca24f44ee87a10115026603b8027008602644c88999127a034c2bf902f0b3200240b5817312ce25f41e988dc81a702644c88e6513ba266448e899700ee010c01387f9136e))) (q (ReplayFast.packedGroup 6 0x2a4013812901fa139c15c875c802f0004013887f0d5e1b5442b874901721c644ee871f07a62ea4036892b053202ec05e80170036056c2cc884e82b7067c01890d503b102e6000802710fe220442b82af02ae01b45d480b9053202ec00b80f908a60a3a05cc001004e21fc42b888102ae2ea415787490daa02e40ad89cd04260144007856f00be01140a9858301fe266449e8e0c82b71abc7448a430e2e1444802812902a6137a05cc8570002009c43f888102ae0abc357815b02da084c000802710fe215c4408157175201b415786af10f203f4288851d1446277438f892b07a602e407c81eb141102e6018806d002e37ec6b480b881fb1a6c5d4806d0d5e009c802812901fa0b0c273801700de23e405482e10eb905b65d4806d0d5e1d2436a8027139a2744521871f0e2e0f4c288806f025203f449b84e7002e42e43ae415b8d3600c4000802710fe2ea403687490daa215c66889cd13a2290c38f892b0e2e1444802812901fa03fc26a802103c211642298dd521c21dac1884157855e1abc3a486d5004e145c8208a23106e01c44ee89db1cca273c16484d50252149427a82930532084c382870109520142051ce8902a501a68328152800321ac43781a10002028c02b806901a600b40d5856f022b04b40a981832239034e25080570ed601b473e850900723a1c0a98183027a264408a8929066a06ec0a6406990de028c019886b0342015c00080450d5e2194436885700621a6c16180d30a22144c28a802309aa13a403484b10d5e1a6c161811300ae1fe401980451306263438f8e8912e202cc4e8818d0afe055c0cf81a702b60a8c15383490c561aec1428b6309220e020adcba900da008c05e85370a06142c0eb90aa82af01bc0188057025a056c3be815502ae05cc1da83ad0861056e34d86d502b61c040d8870682b700c402b812d028a052c0ab83b902aa0ebc21840698daa1abc14f81ab1b7a1db46ee8983107620c400880691d12078c0c6855b0ed1034e43586af0002028c34d82c300620684022885701a613540ad81ad1f6215fc7e7415b90d6028c0d088570002011401886af0d360b0c06984d502b640a40c6415b90d621bc05181a110ae000402280310d5e1a6c16180d309aa1b544c889991cca259c48e89dd0e2e065c1ad40d380de1a6c36a86af01a62644732896713ba36f42578717175213ec3a380a882473ec408dc4d50b1e137a05ac153132224a40b140a3800204b402281a110d61abc432886d10de215c36a8699024601bc40081c7152a06a401881bf039a135404184e909ce37544c18e891d5606340b68e951bce028c01080250276046c19a8157016a0c2a08dc12d0f4204642478ed10392056c85b861d0af5028e54a812d1b560c445828313066a046c051848d02921e841f990b682db21ac3578001008a06840d4885710de21b44328123039a13546ea89831d12063438f89d112e2290c36a8699038e285427384e9010606fc018880100de04b40e784fb0a06142c6ca81d50e1e076c18d85e302da05241d883bb02ae10ba0edc86b0d5e21bc00086d50d32071c0d48857034221b44328123039a135403784e909ce37544c18a430e3e274404181cf0a06142c6ca806d1bce23dc58282b5051d075634c86d50dfe20bc41c80a31bce2c120e7cba900da1b542aa87470e320abc07e8017004216ac05c80bb07de3a0a0e6c0310d5e1b5434c80230a223ec42bf8db3132226647328967123a277425980630e2e13ec1ad41bf80621a6436a86af124e24b47448a43122615cc0c684b31baa018c27d84d509820c1a0d4c86f10d61abc00086d50d32071c54a885710da21940d0812300de011426f80230a2214740df89271d12290c7558e551b661c842bf82af1b4a06a42b2856b051e0a5c6ca86070d1a087418887f5049e1e841a58119091e3f820e3c24b0eca0ce484641bf90d6068442b886f10da2194000812309be008c28e85110daa1abc54a81bf038a04647d8857f0b221f5c6d98e6513ba1c5c23f85071b2a08ac78541c5830205340cf88f3034a01b42848f7c837f2a5443581a110ae21bc43688650002048c26f80230a3a144409686af06260c6c0e28181038e06fc6eb8ba8838f01144ee8e510f1a1e820e2c1a109be008c28e806f0232123c7f085650ad62baa0dfc4df0daa1c5c6f3847f1b56141c6ca41238d321b5409680450d5e054c0c18583058626444cc8e65125224f44ee85ad02ba3b2419a8339084a19ac08c87210e3214443a385550a121404283802d1b2a207c0b14001834221ac357886f10ae003412580330eca04bc18c812300021b5434c8e270bca09944ed892713063bc41628bb308321c8428884c500463e946ea8b4709bd048e43586d510de003401987650496068443586af10ae00ac34c8e270bca09944c889db13063bc40c682c517661064390851109820b54011402b801a00cc3b2824b0d5e1a640918e270bca26444c189ef031a0f4c2da84a1005600b46d78ef2834321ac357886f10ae06fc0e0800d00661b540d089dd0d3206d20e0c1531cf626ba0dfc86b0a2e010c357886f10ae06fc2bf84d31cca277436a81a0837f200442b886f10d601bc5df84d5038106f6096803306720b14710897e83770084189881f0066235a0d9c033040906a62b583830ade15945fd8af683430ac40c9c5170e41) (q (ReplayFast.packedGroup 6 0x3ad41628bfb083a106405e81e10e1600aa117c22f0589095e18c8ed517f5095600686990065048e006803302460cec1628e5513de257435883190d3201bc11e802704961a0c12a86d50da61a643aa809b0f0e1e2447b89e90fce20bc37586e511d60f3c6264255801a08f401986990496048c19d82c512ba1ac434186d512be04bc016826b02360ffa091c00d0b3200cc0138801016a0cd4091402f805e13f4809425397f60c64209425186e626d44de8d8b0efe1fdc1338478849f3ce442f8128849b1fe400680331c25076e380874703b61cf2124c02d0082019c0968a1f0e0e19fc4764247804614448658db2848b1ac40e58268847f067c0d5838707f508f63b28032847300cc3b84235825a010404e41db8e7e215c28881da846719046ec4231825e092c59c422f9c8a206a116c2d30b0639c2115c6af02a636cc400857f016908a60bb895e844b0cd4233422193162f2210fc297003e3bd210dc0b313f21e1a10cc04311d9085e4b289691caa24ac5fd808f0ade060c0c38dfb0025085642b80010ec20612108c12d006202e40f181ab0241083635883410b1a1eec5018a051bda38745e4812d13e1082e14a899d052d08162bf836a83b316048128f0d1e0e37b450181d8840700cc66a42018cde1262023c031008d07ee5a2800c80e70c64039405d80ba0d5204dc69901350166100805883eb1ac483841ef8ece407a0f5cffb1751079e35d907a83cb1a644e241858d620612074c0e91751012e010804a83c700c42f141e1830608820efc8fb0bf5076e3588cc481cf0c6c073413d835604f20ecc6ad1f35075e020866c83ab1ab450541cf85f200ca004c0090b31070e4228248837f211425b41bb8dc229ca0d8c54d006506a6697803282a301b40a841a786822dca0d0c4230065063e000818e810b1394042419380021e920bac5d31421051e0a383e282db18cc019415b870a0c0a0abca95174d05060008776827f00047274137800210e2099c001087903fe0008ede8133000404c40df80022e22067c6e314cd02d600087de811300043f140698a2e0d8402180010b32037c3ef82c901821ff201dc9271189003e01788ec80170d847328fef0995000603480890ade003c000802710fe00b401d8da511f603fc1c4800b02a604544cc81a5127a078423e85ad066a1172005c03b1b4a000401388fb10fe003c044876b00d202d407f8389051e2204006836103da37ec067812f08ba15fc1f5800a81ff00b401381ab022a00340f68dfb025e03e4082811908e6085205ac001004e00ec47d887f011201a442b87e70ffa1f2405a80cf83da37ec025884e816b1abc013804502a6160c4cc8e891cca24f44d189dd1c1a288c288812901fe13542e38118807702240348001004e21fc357800f10ae010c0338517144627744ed8e6512ae00ec2b740898002009c43f86af001e215c36a87490d3202240da89d113ba084c51187190a2e0abc1b7408980d2003c000802710fe215c006802d02e202d402288330d321abc01384df0252144451189dd13b627cc4e7868111a2084c0448bb480e71d9409787851ee6052a034c0690002009c43f84d502521444357800f10ae288c09f89dc80d3003c000802710fe01cc8348073001e0004013887f00d201cc0078001004e220443c836103da37ec0ba8133026e009c0f688fb204a0404041851d0bba0464303864b034a2b62039c0cf00e61664000802706c2003c43f80430592145c06f4073819e00040138072819f003c000802710fe1abc02280cf0002009c43f86d50002009c43f85110252145c00788fb004e1d2434d836f0281033e4e584ce801f003c000802710fe053c067853f0a5a04a20a7c52b0a7a04a2067c0cf02ae0004013887f025213543a486d51102215c357814f02b61c6417489dc82b7000401380cf10fe003c3a4850b0fba140c4408879055e03fc0f581e10892056c2e88adb1096192c504415b82b6344410f8b3a82b7009c23990b0829f1d240a741578002009c43f812909aa1d244408857200a053e0ab86fa819f0004013887f001e142434d87490daa13ec42b8511019e01b43578a2313ba276c49589cf07b61c0c41788370532053c00681ed06c237ec07c8451088e0fe41fe8313033e06dc0978031214e050a0a7c001004e21fc00784fb10ae14443578a2313b6273c46882e6819f0004013887f001e22044a940bf8ab2020c2aa40bd8d5e064a05dc03100de178c0a740b9834e4352039c1ed04e9005e36980ee801f0004013887f0e921b5442b86af01721c644ed89cf002e1a6c58e8001004e21fc05c874910ae003c37d801709ae01bc26a85170d5e1b5438c89dd1cca010c269857f029e005c34d8001004e21fc007888101721d2442b86fb09aa04a429280730a2e1abc36a871913b6273c4f18e1b13ba24ac06081b511a20d542559033017602f400d819f18b237ca00bc001004e21fc007888101721d2442b86fb09aa04a429280730c0617b435786d50e32276c4e789dd0072033c0288699042606d414c90a3017602fc0e18120801f0004013887f0d5e1b5442b874901721c644ed89cf13ba39945d480170bb20a64109800f02a615ba00bc001004e21fc5d486af0daa215c3a480b90e32276c4e789dd0e3e220443c869b07a6005c1098cd101fa14745048e2b00361c9207ec06f1752) (ReplayFast.packedGroup 6 0xf1475180711c15010e005804309420034097800900060efc75f4043801a002400186b700560d84005869b0062135c0ad876b027e15fc0bd8cc8802b002c001802b1e11002600a80090086002c01580e51cfd010e03980098006010c006812f001600ac125869b0012367456480171d1500260188003002a010c006812f0ece002c1258315014a25744af8e5503ee183c4b289ef00ca026c101829916de000c006800b18ca01bc015812103ba168c41b8008802b000c01580690b0201cc00a818700f613545de8e89134617042e2864b0fce1fac027407b801600ac07b4073801a04bc3b3800b00060efc052805105d62572034c00d025e002c001802b049600c41e989831caa1b3c6ce8218809f21cc3aa88451762238a00ac00b0056048474c400b800600ac039804f00860054015800d049604bc04e890b00a642b43b3800a80a700b403381090161005614f80528017013c006824b005a019c09780150016010c04e890b12be01bc01581dd00d2014c23e81f880d300340978003062a0bf417d86df07060cd410f4053800600ac029404f800600ac006824b025e00b403d806700d200041b08043013a242c005804f001a092c03d806702bd01ee001802b00e707b40bf406980ce00343b3802d025e000c015824b0d621604021897d013a23b411389911216249c26980b70a22002c7bf87ed0f6a1eec42b8335009f013c08481a5012e014e14c8650809f00ac0ee847d08c9002e001802b1d4500261e583c5033e062a001c02b000607b40048275000637ec01581ed009e01b4005404f801a1d9c36a80030056092c016804f06321a6465e892713de0e6c0788414809f00242b7800d0ece1b54125869b197a067200ec6d504961d9434c8f5b04250026001800900da37ec01581ed00172ea44a14009801600b4357802b001a092c36a801d001205c43b28699217a0792004c02b06c2002200ec01d0006040a005c01d009e014c3a486d509aa1abc001802b03da144402f800b11f620cc34c89d106de1c02029c02b00064092027c01d09aa000c015800d0ece076200ec02b000607b4006804f01e2014c5d881e1003a00041b084610706094c004401d809e007436a8003005a00ac006807b06321a640f2860f1d15014e001804f01e20074015805300020d84015829f001a0c540f688fb08ca119c2348383042e0f0a029c003009e03c400e802d0056003403d87eb107201ca027c01d0006008c290851d0a2200ac0f6800d11f6013c029800106c21194233847d07060e341c58187034a094c65240538ece160403a404f800600ac00688fb06de00b40f683150356033420a800106c224ac232846712d211a41c183c2803b1b5400180230a2200b4357802b001a092c26b81b51fa61a6c3b3898d040e0d84059857f03fe0c5417882ef0712334a001c06909aa00ac006800309be0b244c8899712ce375436a869b1d160d840bc4003814e01a426a802b0daa1abc28b82c9132239944b389dd07a6000c1b080c1009e0074126404f8a1215c4034805f0ed600046d786d500561d2438d82af0ba620dc46e80cf009e3ab41d0839f1aba32942a381f10b3a191a027c02b06c2000472b84670d1a05bc09f4003814e01a426a82c91322259c1e985091cca277428b80430d5e1b54006824b01f607d41fb8bf90006174c422871b015a1bc469b4003814e01a426a82c91322259c1e98509001a1b5428b824b17f2010c0fa858101f61d9c6d784e309c239944ee8e891346266448e89291c3e1abc097831503ca0bf417d88dd019e000c1c18335009e02f4157805301b61c6c3d681050e8e11ec2df40bd80e200ac72b828f0dc20a9c1518285090611740f881e91949029e006812f00d213541258067005a010c6c382c880130024126406980d200ac0948511001a092c35780430daa09543b38241033234b47458cbd04ca1204307899713de3bc44ee84d30afe029c2e9871b017a1d1c3d982c5037d066601581290a2201a4357800d04961b5412a80430b020664269884900a10956021802b06c20304028869b088605e62cc87fd0169029e006812f00560c5405382fb066a05e46c2419980d2090436a86ad001a1d9c015824b0062066449681e506260c545d888f707120fe418c884483cb0034097802b0292052c0c3819f03ba12140f242418d5a00ac0948511001a3a84028831905510306021802b001a092c06087650d322f1a0fac76710b21fb42c081f480d300b4006812f005604a4288824b0d5e010c135897d13c6264448a84cf09a6368c2bf824100d21d9c36a88cb120a1a643de4241801a092c097802d00ce010c306892d005602dc2d98581071205140008361034a1ea2017c699005d08f60338927125a290c486809f012e13ec0828109015507fe01582831b0907963358240819b06ac18a802d025e033446541b58d3600ba0adc1e5209a3ad2091c6b7000207fa015c02b04aa048c006823d0066009c0ad81b515ea2ee412b87eb1b2d06d60168033063204bc11e80270496010c135806711da257c4fb89271d3a0b145fd881b1bd6052419d8405083a19ac24785bb0002345a0adc6df006604bc038815b077e06c447b895d0ae6129c0da819f036e061c12941b58072412a015c00d0066048c18c812f0d5e095411e802704961b5462481b50d06249c4f789dd12ba)))) (q (q (ReplayFast.packedGroup 6 0x24021831b0d5a1d84004806f0d321b5404d89ef13ee290c30788cb008e001c0864047800604b40a580b9033e04844a0404380060104033800f800606ac016831b00de04b434c86d510720a7c023800f125a2312007c90d1d82400408e400b80060104004806f025a002c73e80310b1a003c02580431b3a113449a87e5009f04840db86be8097003c005804b00061ac42c6804118ba1b3c4ae895f1bda387426980d107bd012e0078009001639f40278c5c801f000c358858d0012002c73e869b00620104037812d0daa145c2698991133239944cb8967139e24f44ee8e8b0fca232c090800f090a01c41cc806509aa017c25784fb009601dc05480ab089a1d1c062870115760eac55b4077901212140378a6b14d2294c12885e080cb000c36a8009001639f434d858d0d62010428b84d3132e3a2c73289dd133224f43f2839911962024037812900ca053c119895280eb000c01884b30e1a02e2032c0030252144446586d50d5a002c0208009025a1f940908485015611fc157871710ae40f2027c00300622552025c6d505321bdc742828e8017000c004802d00ce06b400580130086434c4c1817d0add010e125804e8027000c033802d008206ac14f8013013e2f04332400b80061ac42c68009035a019c020851709a63a5c732800b13ba003a009c00300ce00b40d5829f013e241c48889d71d46092441b8f7e801f1b5435688cb1012022a005c0030daa00240d6802d025a06ac14f809f120e24445218a1f13ae232c3838703101220bc62d40098006010c3f58761041a002c02180091752003c26a84d70a12176403288f6801f000c02187eb0012161472f80771345002e001802d0086002c3f58761001216140c1812d008a2f2400789911bda0e1c49481fb1bd600840094043800600240c1812d0086012c71f40438006010c00480750ee20e1c191830b066a43745e44075800600240c18e5b009739ec5e44043800600242c280430ee201d40228bc9133224f42d68e0d000623ec02581a680eb000c004803109ae1a6c03c84b080e7009418840438006002418a822103a5002e001858503060cf418c82290589002600180410b0a060c096800b09aa010c004834103a225fc49c8ded177a1a6c16f40438006002c26a85850fd6397c4d189a71d1215cc6ea8bbc8013000c00584d5008216140c1812d0012058449c85731bda0a045de400980060cf43b88003067a0cd4004800b09aa00546d781a6802b000c0c1812d00621a6c2588399131a03ac18540098006002c02085850306019c0048bbd089e26445138bb48017000c2c28183025a002c00a8341037a25fc49a893d1302281c0218761013601a60ea8c4a8087000c00580150682060c096897f127224d44948ded0ae606f4013804100a200c434d855d029212cc0cf831309f6010c6f3884511ee3c62021c003004e02e4090866b0cca154200ac003008216140c1812d002a010c19a8161127a281c3588dfe8087005434c8069001601940218daf20221a2485d40438006002c00a80650d3201a41c387eb0ec2060c018804306260aec185406980061fac19e822e80cb000c34c87eb0ec216140c1831b0136010c4f789f7006239540bb8daf2022074c19a86891cf10056001800b008216140c1812d00a200c434d801500ca1dc4191838721420c2c00d8025066a058456b8939033e15cc25984fb1e65019600180410b0a060c096824b067a1d9c0b0893903ee3674356807e802b000c00580510062060c00a8c5d0006002c028869b0d5a0b0a00ac003067a1d9c18a86268017000c0208585030604b4016800b004e0d040de897f126a24a44c08ad7029200540cf81a503560c4c3b087eb091e379c6e183fa805706ac6e84015800600b4020812d15ae05240cf81a503560c4c42289b08017000c0048067005a01042c28183025a002c00a87610fd61a64007804307120c4c015833502c22b5c49a819f13022222015c31906263164185801b02761a2425f85070aed005600a802b009f42840128fa28057000c0168585030604b4125833d02c2183449c401580061a8c0168585030604b40d5829f028a2b5c4968335067a24343b88399013e0c4427d801b097d002e001802d008216140c186ad0a2e002c3b087eb0d3201d40078bb1002a010c189804f047e00aa027c0031b86028c4f74043800604b410d81488057000c2c28183025a051456b8927066a3aac4fd815d1d4a072442b86e6802b000c2c2833d0fa9003e001802d025a06ac54c8f730289002e00583890006145c01680410b0a060c096800f0ee20c8c185833502c22b5c4918939033e11f44d683fb11962112007c0030a2e00b40208585030604b419e87670c4e2b5c49180750626067c23e820e8017000c00485170daa00b42c28183025a06ac14f88c50006019c0208927125a08f4755890d02ba032404b40098006019c0208183025a00241a0897f127215cc0fb8675207d00260018067005a01042c28183025a1a6c81f8983131a3aac4fd800f016641643f2816102ba19ec2ae814907320cd40e481ab06260c2c23e877108c2215c75240038016000c01580091bf601b40c4400980120052006c4bf0eea14342bb40098006002435b802b06c2002c0068c65008642b42cc8ccf08e602d40c9813f106e1f9c3b28699062e1a443c189f912de) (q (ReplayFast.packedGroup 6 0x5400780611cf90086003802100e61abc28b8a1509aa016409440738d361b5412587651d6a17944f74021800e000c00a8045001e1dac3fe86af0a2e01cc1aa8399026602d418583110afe0c7c19280210036134c0f38999088a24f43f24073800e00543fe80310d36003c03984fb0a06098426a81290a4a16541b54073800e005428b87fd00d3000c18a86af00621a6c00a804500de04b40078aaf09aa0dac2bf84d3132224a44e780b90296011c090819f22363342017c0030d36298200ac007005e2a541aa800f002a14240028e78802b001c0178a9506aa135c00a402f8006060c007831500c200bc0368065007700e4284803a80cb000c34d8e1709ae00c4388406184961d9434c8ac71d6900be0018315030604b4007802f0d46404426a82c913222664494893d029a1cec038819f1a5500be001802f1c2d016e0038003026603fc19a825a809b000c003812d17f6042c17b403b827a0534017c35d02a500963578e6f02a5004600087070e0620bc798400f801e00440038a9506aa0e640398fa28023000c008800f005a06ac0968025124e0132012c003049600b472a90d320c62fea008c007001e06ac3b58011131e1ff4012892d0ae608ea012c003030600b4096814306260062008c007001e092c01281ad00223c1c6644025800e000c3b581ab025a060c06a81f2801f000c003829f005a06ac096800f02e200bc1aa8025007601360f188c48077000c0038927125a3a242b98ec1015e084c0948511045500be00186990daa00b40d5824b0eca1abc2f2802f0075003e0018007005a06ac096800f06aa006418980250ffa02d42bf817300061abc49380131d12145c6d94025800604b40c1815306ba050a00cc0070732055a007c003035604b412583150d5e003c0d6801102e6004e0018927125a3a242b980af02fa091a008c00300ce08d44858018801f000c0c1815306ba023a000c007000100265dc87550119001e0018011000e2f244c88e1f068216340968045133224f40b2816d0392259c00784d516ea009c004806f09d2137c27380af1752016c0418dd51e8a124424982390042013407991248023000c00380110b1a01145e48999127a3834007800909be2ea404190768023000c0038bc91322259c0078009015d003e00180070046003c2c68bc91bda280c008876103aa3c1a008c003001e001c0138023001220241b585670a42169a007c0030012001c011851107fe2f2473289dd001e16340228999127a383446586d5132e34b47458991002620240018ba900da2f244c88e1f11f6077c32983990021004e4c08007013642c2008c0f902021a3434382a70546012408881950689003e00180070b1a01145e48999127a383473289dd1322387c74483ff00461444358800900de077c36a88cb0d0e1a4400780111c5220240d68013038627ac0454013800600b44948909025a06ac0508145020a06042428862801f000c02288fb06de00b4494890912ce0ffc03787b101d20e640128653020236ac031800f0626051c1f781c50485001e03080030026019c00381d1004e0104004812d0b1a1ac44f88939126a3aac6f68e1f1292134c2888517018e3ce436f81b10242301c0c086088027004c030c00309aa001c0e88341008204b42c681651cf60822009c00300ca1d840308007068204b400989ef013616344f88935127a387c50382c500d101de00181d1008208140b2406580060184004856f000e009c020812d0b1a1ac44f88939127a37b448c81f7140e134c34081d5030a14443aa8857049e175415781ea80c3000c0038027001201bc0968013124e00ac2c689f10ec224e449e820d1bda281c3f38e470412075410a812500ab1d542478e8e8057009c01980248027000c0038341025a3aac362801302cd00960d68907130600640e1817d0d450066016802a8027000c36a82b103a20104521891300c20d4406b85111bb5002e037882f106e2024439805511c9001e001812d0016001c00c8013003f317446483bf07110066001800909aa163403e84de8027000c358800700161d8434c8ea300264124328802500320a6400f903710661fa402980770cfe3b6434286891e8e01940d388571cc501de00186b10b1a019c0168761025a434c13589ef140a1e0c3dd833518b1014e001806309fa260c38f89d10491007e0018013000e194415082a50532412400c8025003e0e2475186b10b1a019c0058041001214443328245132237b433f824b12ce24244c08a0300c6014c03b847d088a21cc042834508bd004e0018067005a001c00580410636004c0f784fb09fa3e8c1cc8025003212fc34486a71b560d2c188407780061a643b088330fd23b640cd86891365019600186990ec227447518f7f10661fa40ed86871db1010e001802d025a1af403140078006002c02080090d5a163428b84d3132226644b3893d0fca010c03282d9000d010e001858d0d5a010428b84d3133224f43f2899112ce002c00480670396010c0578129000e01dc31d8d8d0b4d01de242806f14e211d452a406580060024077869111ee31ac34c801700de04840db847d01ce090c23b8a0f08aa42ea025c00300ce0104049809501b205540a640438006019c356876100821fa4465885913ba278c4ed89851c36273c84c87b711a2084c0ac809301b1001e09485110016) (ReplayFast.packedGroup 6 0x1040eb815d08fa39ca006c005000e000c0058a950646006401381d1108a1fe43d1869711c21a8a005c003000e00140c18041049606f400586990eca0054015800f0d6e00dc3f387ef005e2ec4348800d000e000435b87551b023a3a01bc005000600042c1800b0eca1a640c181bd04ae206c117838313de0cd47558d9f20a239ca006c00700721a24006402f8006001c096813300b60cd4076402b8006001c0c8800a802b000c005804100ce00b400a400b800600ac0c181bd00160014784402b800e1dac00581f30053000c016824b025a00a2005c003000a060c09686d5005e145c00580510ba6135402f86af02a6160c11689991d1239943f3893d1346277439d90510b821c6c683808a8017000c020812d0496019c016800b000500a6001804100ce030a00ac003063208c40b1400b9b0e054a002c007000a002c00a80271772365a00ac0070006002c00a8005004e00ac40084df00522a540438335006e24e40968076806f000c0038001002a00ac26f806f0016009c002875503a2010435b89190dbe047c39e8511055e0374070855900ce1422015c001000e002c01380050eaa1adc36f811f0e7a144415780070006160c00581d1002a001435b81831b3e06f472989351b1224a43634015800e001400a81228053001c001800b004e20040988ebb067200864af8e1d00ed00560038003001607440208005004e04b401880151002008418d803b152a088c043857f066a059449c89350ae624a46ea81970eaa084401f40218006000400380cb002a002c013880100de04b40e88041000a1adc01989b7026e15fc19a840102ca24e46f68ec11d1a1d5408f893f031e3a3c288805f105e210c24a84d30882048410082991df90056001800b03a21a6c4704005800e0054005802700420c6c015806f100200dc036804d094200e42848005175239fc26f803b0bb2156434286890d4e1a841708133005201241a4404d800e000c01b86af008a008418d812d002a00c434e88390076013426a8dd5142a260c4c685730a26145474480b313ea06340f187890b1206bc0d186810ec6179c03590d2809b000c010800b002a00dc01580310d3a20e436a8ba90d5e011409680230a222abc01e857f031a26444b38929139e065c0f18f1d021d00f600380271f6100ee001800b0672073a01bc003000e002c013802b10020114010812d002a0ac401b80390a121b5426f8517004a245c4e880dd06b616aa01bc003000e002c158802700562004022806f004204b400a80310d3a1b5441c86af0a2e0094557891713a2277426a80dd0e3629143a3835b0bda063c4a985f710a500ae0018021063600540c1802b00da00ec0018183025a135c38a402b800607040054021800604b400a8021008a39f4357869b006200ac01e84d5006e15fc0c6899112ce013425740378006001c0058021007a13a400a812d1cfa00c4015802702261fe401980070112049c01b403d800604b401080151cfa00c401e80030d5e00ac022857f031a26444b380151cfa1a6c02684b2807b000c003812d0042002c00a8e7d006200ac011851d0a42009c08980070016009c3fc8089024e00f2026c007001600545d48e7d0066009c089806f0ff213ec05f875b009a13a42e68037800e064c05a80df0d760d245b180370101013600380030016009c3ad87470d5e044c02286d5002a008c28885210a3a00f42bf84d31332399449e89dd0e36109c38b80478856059201ec0070016009c019876b0ada00f441e879f036636546d5403d800e00040058033004e1fe405a840103261aec06f806f16ca045c4a88b628057000c00080070016005473e869b00661abc022806f0daa009c3fc876b0562145c0388025122e25d44ee80dd0e361d1c74780a908d213ec13084d50aae254c2ca8f11016a022435d805d0706082a012c003000e145c0138e511cca0b2411584d5066a01da010c0070006002c00a802f0382034a00fc169000500560018007003e002c0138015008a1abc010802509be008c288802b1cca40a4269402b8042005400f802509be008c28886af063606ac41c86d5053e002c4b489dd07960f3483c840b0e41009618d82ca8043000c022801f005a06ac41c829f0016019c15881d10a2e014c0708d59122d007e003800b0daa0a7c01387f9002a01bc0d686af003e008484380108043001c0018013008a06ac09689cd13a23a2438f818d015e15fc05d8246803f000c02280670562074428b802b1226038200ac1ab000600b408a400f8daa0094001400b801e005462e800300160054096800f077d002e003800b0942005475f400b80060054096800f003e00540078c5d0006001c00a86b7001e319418a800b00ca01140c9804d0afe257c70e8e0d0079002e0018007062a00540078c6500ca01344ae8e5512ca3b046f686b7032615fc03780410c62332403886df1d46144404182930532134c00585390401005600780150042011c73e805900c1011e010804700e60186003800106aa194c47d839902ae051c22f4047800e0054010876b0ffa011c1aa81330d1a23fa023c007000200543fe80310d3601bc02384fb029e065c03a8dd90e3e27445d64047800e0c5400a87fd00621a6c010806f001e01a4288802301fa135438880468043001c00a800f0042142473f80050d1201641aa8e7880b3))) (q (ReplayFast.packedGroup 5 0x1c002800b005a003c0d28181001a1abc09580130289003e0058001000a0e245d7400d8006002c002800d02a64312006c0050006002c0008583008a266449e838911f616b47068224801700140058017001e003400a8e7e801b000400380050006002c00784df002e2a54006802710020744037812d0082019c0168019010e1d5419a8e8f031e01dc24783ed127207f40d28a290c1900660018007001600340138801025a007c0128916801f001400b800f00320084189801b09aa37544c18e890592312a010c0050032005c625800300020014003800d02ea005c54a800b004e200409680410a2e009447b8de7122e36ac06e813913d206ec07186e3204e022200dc0070002000c0028031002e2a54005800d004e2004037801b010e1d5419a8e8f0fb6123a00dc003000a001c006801902ea002c013880100de04b402086af0a2e009436a891713ba037438d803d0e8e0d6c2ca89530aad006600380050002003c005800d004e2004037806309fa260c4c689131222007c1638054802f001c001800f001600340138801025a0c643b2833905f6046c010400f800a000c000800700160034013880103a201bc0208033108a070c191856f11ca1a1406f80310ada123c09b857f1b4206040fe833515ae2c3c5848b1716362c4c58c861109b20dc431487f0801b0014003800f02e2003400584df002e40446d78d2d02d61a14343868921462f6c125878913de395462482c51e360cd42e78098802f0014003800b001e1a640b580171ea60014003800b001a137c007869902d6005c851801b06aa2a540b8812900321f9c3c58003000a001c005800d09be003c34c816b002e2a541aa90a3003604a400c88010e921b5428b86af02e201044f789f513ee3a244898ec10c1e134c468804b0e010066003800b016a04cc2ca868512a612fa00bc007000600b4033800f02e21d9482c81b8801f0034005856e801b000c0038005001e003434e80310016010478480ef0d5e145c34686910dc62abc26a81290a4a165478881410fce04d2007c003001a002c0208067000a001c0b88031008605ac27e86811f390036018800f00060014003800d00161ff402080190f6236743578517002e03bc4ee8107011100660038003000a0034005806f13b624d400b810b0d8a013a00bc0050016005c2e986af0a2e1c6c3a38749037d003e014800d800a0c8c00c400b800a000c005800d0382312c00180070b0600344d789391bda24d40e0804100ce072c33d811f0a22134a006c005000e000c00681910b06002c0c1812d21460d541c38171001e24d44948163005a36ba00ac687180d003e00180050002) (q (ReplayFast.packedGroup 4 0x6342bf80b5066a1e8424788e51d1e20bc3a3853d0eb63bbc04881508023004c00a86af00221a6436a8017000a003c000800700162a54011851d0a4220042508da51bce06ec00d808900320a5c2b584bd01ea3654316401b801a000c0058001000e003c0028801008a01bc2bf818d133224f411b848f02323f844728847204d00660058005000e379c6d28a95011202d406f80ff052a12fc35a82a5054200d41a44017801a000c0e38012802b000c006800f000a0004022858302a626444cc8e1f127a367c2d68fdf046e05b420d840f091e379c67340118016000400780050006003400380150d5e2004022806f004614440088ba9002e1d1c747818f091e0f541f683eb07ce068423b821c802f001c009800f0016000c0068015039a1b5409686af008a008c28880170afe06344cc8e65127a277421380470e35005e003800f002a3ec2008c003001e004c003800b000a1a7436a806309fa260c38f8e891caa2744115818d00220cd42bf8299058a02246d28d7c802b15e4009c00d000a002c02b400f804e003600580052162001400590c5001623ec005800f00260dbc00580050002000c003800d0d5e01141c48df900c22ebc3468691003a0604400802e802700342b7400f801623ec005869b0d5e1b5400781a50026118c03040138006) (ReplayFast.packedGroup 1 0xc0058001001e0022001c011002a137c009800d0006000400780050016001c00a86af10020114037801109aa06a46ea898309ce13a47448eab0daa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u54 Z2734 54)
  have u85 := (R Z5878 u21 21)
  have u104 := (R Z5884 u40 40)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3084,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,Z3854,Z777,Z777⟩,⟨Z1552,Z5238,Z1552,Z1552⟩,(R u109 Z2325 109)⟩,⟨⟨Z250,Z3256,Z250,Z250⟩,⟨(R u84 Z1019 84),Z4751,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1638,Z5418,Z1638,Z1638⟩,(R u49 Z2503 49)⟩,⟨⟨Z351,Z3327,Z351,Z351⟩,⟨Z1264,(R Z4919 u76 76),Z1264,Z1264⟩,⟨(R u104 Z1951 104),Z5726,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u54 Z2756 54)⟩,⟨⟨(R u10 Z566 10),Z3620,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R Z1443 u76 76),Z5091,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u35 Z2197 35),Z5877,(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R Z2967 u42 42)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u109 Z3139 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z3892,Z796,Z796⟩,⟨Z1568,Z5268,Z1568,Z1568⟩,(R u109 Z2364 109)⟩,⟨⟨Z273,Z3272,Z273,Z273⟩,⟨(R u85 Z1104 85),Z4797,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5483,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u104 Z394 104),Z3394,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1319,(R Z4949 u76 76),Z1319,Z1319⟩,⟨(R u104 Z2012 104),Z5751,(R u104 Z2012 104),(R u104 Z2012 104)⟩,Z2813⟩,⟨⟨(R u10 Z676 10),Z3716,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u85 Z1488 85),Z5145,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R Z2237 u99 99),(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3191,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z826 u76 76),Z4249,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1585,Z5316,Z1585,Z1585⟩,(R u109 Z2422 109)⟩,⟨⟨Z299,Z3288,Z299,Z299⟩,⟨(R u85 Z1168 85),Z4856,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u35 Z1770 35),Z5562,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u20 Z2648 20)⟩,⟨⟨(R u10 Z471 10),Z3434,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1360,(R Z5015 u76 76),Z1360,Z1360⟩,⟨(R u104 Z2070 104),Z5807,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2837⟩,⟨⟨(R Z719 u74 74),Z3767,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1520,Z5169,Z1520,Z1520⟩,(R Z2264 u42 42),Z3026⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3235,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z970 84),Z4589,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1602,Z5370,Z1602,Z1602⟩,(R u104 Z2476 104)⟩,⟨⟨Z326,Z3311,Z326,Z326⟩,⟨(R u84 Z1221 84),Z4898,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z1856 104),Z5649,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z536,Z3561,Z536,Z536⟩,⟨Z1386,(R Z5055 u76 76),Z1386,Z1386⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5853,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z758,Z3823,Z758,Z758⟩,⟨Z1536,Z5197,Z1536,Z1536⟩,(R u45 Z2297 45),Z3049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3090,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z782,Z3860,Z782,Z782⟩,⟨Z1556,Z5246,Z1556,Z1556⟩,Z2329⟩,⟨⟨Z257,Z3260,Z257,Z257⟩,⟨(R u85 Z1053 85),Z4760,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1645,Z5442,Z1645,Z1645⟩,(R u113 Z2508 113)⟩,⟨⟨Z355,Z3373,Z355,Z355⟩,⟨(R Z1282 u81 81),(R Z4923 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u104 Z1963 104),Z5730,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u54 Z2760 54)⟩,⟨⟨(R u10 Z581 10),Z3637,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u85 Z1475 85),Z5100,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u35 Z2204 35),Z5882,(R u35 Z2204 35),(R u35 Z2204 35)⟩,(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u109 Z3147 109),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z801,Z4121,Z801,Z801⟩,⟨Z1572,Z5281,Z1572,Z1572⟩,(R u45 Z2385 45)⟩,⟨⟨Z287,Z3276,Z287,Z287⟩,⟨(R u85 Z1110 85),Z4809,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1724,Z5497,Z1724,Z1724⟩,(R Z2574 u118 118)⟩,⟨⟨Z400,Z3413,Z400,Z400⟩,⟨Z1332,(R Z4965 u76 76),Z1332,Z1332⟩,⟨(R u104 Z2058 104),Z5775,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2821⟩,⟨⟨Z685,Z3730,Z685,Z685⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,Z2242,Z3003⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3203,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4365,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,Z5329,Z1589,Z1589⟩,Z2435⟩,⟨⟨Z308,Z3292,Z308,Z308⟩,⟨Z1173,Z4866,Z1173,Z1173⟩,⟨(R u35 Z1783 35),Z5579,(R u35 Z1783 35),(R u35 Z1783 35)⟩,(R u84 Z2670 84)⟩,⟨⟨(R (R u10 Z483 10) u42 42),Z3469,(R (R u10 Z483 10) u42 42),(R (R u10 Z483 10) u42 42)⟩,⟨Z1371,(R Z5025 u76 76),Z1371,Z1371⟩,⟨(R u104 Z2074 104),Z5812,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u54 Z2842 54)⟩,⟨⟨Z724,Z3774,Z724,Z724⟩,⟨Z1524,Z5181,Z1524,Z1524⟩,(R Z2268 u42 42),Z3031⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3241,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u20 Z1004 20),Z4629,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1606,Z5389,Z1606,Z1606⟩,Z2480⟩,⟨⟨Z335,Z3315,Z335,Z335⟩,⟨Z1232,Z4903,Z1232,Z1232⟩,⟨(R u104 Z1862 104),Z5674,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u54 Z2742 54)⟩,⟨⟨Z551,Z3601,Z551,Z551⟩,⟨Z1390,Z5062,Z1390,Z1390⟩,⟨(R u106 Z2170 106),Z5861,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2916⟩,⟨⟨Z762,Z3829,Z762,Z762⟩,⟨Z1540,Z5210,Z1540,Z1540⟩,(R u109 Z2313 109),Z3053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3100,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z786,Z3880,Z786,Z786⟩,⟨Z1560,Z5255,Z1560,Z1560⟩,(R u45 Z2339 45)⟩,⟨⟨Z262,Z3264,Z262,Z262⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4768,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1651,Z5461,Z1651,Z1651⟩,(R u113 Z2515 113)⟩,⟨⟨(R Z379 u40 40),Z3380,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1287 u81 81),(R Z4928 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,Z2801⟩,⟨⟨(R u109 Z653 109),Z3644,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1479,Z5111,Z1479,Z1479⟩,⟨Z2218,Z5889,Z2218,Z2218⟩,(R u106 Z2984 106)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u54 Z3167 54),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z806,Z4185,Z806,Z806⟩,⟨Z1576,Z5299,Z1576,Z1576⟩,(R u45 Z2397 45)⟩,⟨⟨Z291,Z3280,Z291,Z291⟩,⟨Z1149,Z4822,Z1149,Z1149⟩,⟨(R (R Z1736 u33 33) u42 42),Z5505,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨(R u1 Z420 1),Z3420,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1339 u74 74),(R Z4987 u76 76),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u104 Z2062 104),Z5785,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2828⟩,⟨⟨Z699,Z3756,Z699,Z699⟩,⟨Z1508,Z5156,Z1508,Z1508⟩,Z2250,Z3015⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z3208 u118 118),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u84 Z921 84),Z4520,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1594,Z5341,Z1594,Z1594⟩,(R Z2459 u40 40)⟩,⟨⟨Z315,Z3296,Z315,Z315⟩,⟨(R u20 Z1188 20),Z4877,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5584,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,Z2675⟩,⟨⟨Z515,Z3473,Z515,Z515⟩,⟨Z1378,(R Z5035 u76 76),Z1378,Z1378⟩,⟨(R u104 Z2078 104),Z5816,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2871⟩,⟨⟨Z741,Z3813,Z741,Z741⟩,⟨Z1528,Z5186,Z1528,Z1528⟩,Z2273,Z3035⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3245,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z1011 84),Z4673,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1616,Z5409,Z1616,Z1616⟩,(R u49 Z2491 49)⟩,⟨⟨Z343,Z3319,Z343,Z343⟩,⟨Z1242,(R Z4907 u76 76),Z1242,Z1242⟩,⟨(R u109 Z1905 109),Z5699,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u54 Z2746 54)⟩,⟨⟨Z557,Z3606,Z557,Z557⟩,⟨(R u20 Z1409 20),Z5078,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u106 Z2179 106),Z5867,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u113 Z2928 113)⟩,⟨⟨Z769,Z3843,Z769,Z769⟩,⟨Z1544,Z5218,Z1544,Z1544⟩,(R u109 Z2317 109),Z3073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z791,Z3888,Z791,Z791⟩,⟨Z1564,Z5264,Z1564,Z1564⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z269,Z3268,Z269,Z269⟩,⟨Z1076,Z4776,Z1076,Z1076⟩,⟨Z1655,Z5473,Z1655,Z1655⟩,(R u54 (R u49 Z2527 49) 54)⟩,⟨⟨(R u104 Z388 104),Z3386,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u10 Z1298 10),(R Z4935 u76 76),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨(R Z2001 u40 40),Z5747,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2809⟩,⟨⟨(R u109 Z660 109),Z3651,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1484 85),Z5127,(R u85 Z1484 85),(R u85 Z1484 85)⟩,Z2225,(R u106 Z2988 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u54 Z3176 54),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z818,Z4220,Z818,Z818⟩,⟨Z1581,Z5306,Z1581,Z1581⟩,(R u109 Z2412 109)⟩,⟨⟨Z295,Z3284,Z295,Z295⟩,⟨Z1163,Z4845,Z1163,Z1163⟩,⟨(R u106 Z1752 106),Z5540,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z449 65),Z3427,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,(R Z5003 u76 76),Z1353,Z1353⟩,⟨(R u104 Z2066 104),Z5802,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2833⟩,⟨⟨Z712,Z3762,Z712,Z712⟩,⟨Z1513,Z5163,Z1513,Z1513⟩,Z2260,Z3022⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3216,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z934 u81 81),Z4540,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1598,Z5365,Z1598,Z1598⟩,(R u104 Z2469 104)⟩,⟨⟨Z322,Z3301,Z322,Z322⟩,⟨(R u84 Z1214 84),Z4892,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u35 Z1821 35),Z5606,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u54 (R u49 Z2687 49) 54)⟩,⟨⟨Z531,Z3555,Z531,Z531⟩,⟨Z1382,(R Z5051 u76 76),Z1382,Z1382⟩,⟨(R u104 Z2082 104),Z5830,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u104 Z2883 104)⟩,⟨⟨Z753,Z3818,Z753,Z753⟩,⟨Z1532,Z5191,Z1532,Z1532⟩,(R u106 Z2280 106),Z3045⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1015 84),Z4725,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1631,Z5414,Z1631,Z1631⟩,(R u49 Z2496 49)⟩,⟨⟨Z347,Z3323,Z347,Z347⟩,⟨Z1257,(R Z4913 u76 76),Z1257,Z1257⟩,⟨Z1920,Z5716,Z1920,Z1920⟩,(R u54 Z2751 54)⟩,⟨⟨(R Z561 u76 76),Z3612,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1425 84),Z5083,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5872,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,(R u113 Z2937 113)⟩,⟨⟨Z773,Z3849,Z773,Z773⟩,⟨Z1548,Z5224,Z1548,Z1548⟩,(R u109 Z2321 109),Z3079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3085,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,Z3855,Z778,Z778⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,(R u109 Z2326 109)⟩,⟨⟨Z251,Z3257,Z251,Z251⟩,⟨(R u84 Z1020 84),Z4753,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1639,Z5429,Z1639,Z1639⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨Z352,Z3328,Z352,Z352⟩,⟨Z1267,(R Z4920 u76 76),Z1267,Z1267⟩,⟨(R u104 Z1954 104),Z5727,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u54 Z2757 54)⟩,⟨⟨(R u10 Z569 10),Z3632,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1447,Z5097,Z1447,Z1447⟩,⟨(R u35 Z2198 35),Z5879,(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3141 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,Z4017,Z798,Z798⟩,⟨Z1569,Z5277,Z1569,Z1569⟩,(R u109 Z2365 109)⟩,⟨⟨Z284,Z3273,Z284,Z284⟩,⟨(R u85 Z1105 85),Z4798,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5484,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u104 Z395 104),Z3395,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1321,(R Z4958 u76 76),Z1321,Z1321⟩,⟨(R u104 Z2013 104),Z5752,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2815⟩,⟨⟨(R u10 Z677 10),Z3725,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u85 Z1490 85),Z5146,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R Z2239 u99 99),Z2994⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3196,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z827,Z4269,Z827,Z827⟩,⟨Z1586,Z5322,Z1586,Z1586⟩,(R u109 Z2423 109)⟩,⟨⟨Z300,Z3289,Z300,Z300⟩,⟨(R u85 Z1169 85),Z4857,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u35 Z1771 35),Z5564,(R u35 Z1771 35),(R u35 Z1771 35)⟩,Z2649⟩,⟨⟨(R u10 Z480 10),Z3436,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1365,(R Z5016 u76 76),Z1365,Z1365⟩,⟨(R u104 Z2071 104),Z5808,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2838⟩,⟨⟨(R Z720 u74 74),Z3769,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1521,Z5170,Z1521,Z1521⟩,(R Z2265 u42 42),Z3028⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3236,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z988 u81 81),Z4604,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1603,Z5371,Z1603,Z1603⟩,Z2477⟩,⟨⟨Z330,Z3312,Z330,Z330⟩,⟨(R u84 Z1225 84),Z4899,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z1857 104),Z5659,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z537,Z3572,Z537,Z537⟩,⟨Z1387,(R Z5056 u76 76),Z1387,Z1387⟩,⟨(R u109 Z2122 109),Z5857,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2898 49)⟩,⟨⟨Z759,Z3824,Z759,Z759⟩,⟨Z1537,Z5203,Z1537,Z1537⟩,(R u45 Z2298 45),Z3050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3095,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,Z3861,Z783,Z783⟩,⟨Z1557,Z5247,Z1557,Z1557⟩,(R u45 Z2331 45)⟩,⟨⟨Z259,Z3261,Z259,Z259⟩,⟨(R u85 Z1058 85),Z4764,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1646,Z5456,Z1646,Z1646⟩,(R u113 Z2509 113)⟩,⟨⟨(R Z375 u40 40),Z3375,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1283 u81 81),(R Z4924 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u104 Z1965 104),Z5731,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2787⟩,⟨⟨Z590,Z3639,Z590,Z590⟩,⟨Z1476,Z5101,Z1476,Z1476⟩,⟨(R u35 Z2206 35),Z5885,(R u35 Z2206 35),(R u35 Z2206 35)⟩,(R Z2972 u42 42)⟩⟩,⟨⟨⟨Z35,(R u109 Z3151 109),Z35,Z35⟩,⟨Z802,Z4148,Z802,Z802⟩,⟨Z1573,Z5282,Z1573,Z1573⟩,(R u45 Z2386 45)⟩,⟨⟨Z288,Z3277,Z288,Z288⟩,⟨Z1116,Z4810,Z1116,Z1116⟩,⟨Z1725,Z5499,Z1725,Z1725⟩,Z2575⟩,⟨⟨Z406,Z3415,Z406,Z406⟩,⟨(R Z1335 u74 74),(R Z4971 u76 76),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u104 Z2059 104),Z5777,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2822⟩,⟨⟨(R u10 Z688 10),Z3732,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1504,Z5152,Z1504,Z1504⟩,Z2247,Z3005⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3205 u118 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4472,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,Z5331,Z1590,Z1590⟩,Z2454⟩,⟨⟨Z309,Z3293,Z309,Z309⟩,⟨Z1174,Z4867,Z1174,Z1174⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5581,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u84 Z2672 84)⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z3470,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,⟨Z1373,(R Z5026 u76 76),Z1373,Z1373⟩,⟨(R u104 Z2075 104),Z5813,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u54 Z2851 54)⟩,⟨⟨Z729,Z3793,Z729,Z729⟩,⟨Z1525,Z5182,Z1525,Z1525⟩,(R u106 Z2269 106),Z3032⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3242,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u20 Z1006 20),Z4637,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1608,Z5393,Z1608,Z1608⟩,(R u104 Z2481 104)⟩,⟨⟨Z336,Z3316,Z336,Z336⟩,⟨Z1235,(R Z4904 u76 76),Z1235,Z1235⟩,⟨(R Z1868 u99 99),Z5676,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u54 Z2743 54)⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨Z1392,Z5071,Z1392,Z1392⟩,⟨(R u106 Z2173 106),Z5863,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z764,Z3830,Z764,Z764⟩,⟨Z1541,Z5211,Z1541,Z1541⟩,(R u109 Z2314 109),Z3055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3101,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,Z3881,Z788,Z788⟩,⟨Z1561,Z5256,Z1561,Z1561⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z263,Z3265,Z263,Z263⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4769,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1652,Z5462,Z1652,Z1652⟩,(R u113 Z2518 113)⟩,⟨⟨Z381,Z3382,Z381,Z381⟩,⟨Z1288,(R Z4932 u76 76),Z1288,Z1288⟩,⟨(R u35 Z1989 35),Z5744,(R u35 Z1989 35),(R u35 Z1989 35)⟩,Z2803⟩,⟨⟨(R u109 Z654 109),Z3645,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1480,Z5113,Z1480,Z1480⟩,⟨Z2219,Z5890,Z2219,Z2219⟩,Z2985⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u54 Z3169 54),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z807,Z4205,Z807,Z807⟩,⟨Z1577,Z5300,Z1577,Z1577⟩,(R u109 Z2409 109)⟩,⟨⟨Z292,Z3281,Z292,Z292⟩,⟨(R u85 Z1157 85),Z4824,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5508,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z443 65),Z3422,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1340 u74 74),(R Z4990 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u104 Z2063 104),Z5790,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2830⟩,⟨⟨Z700,Z3758,Z700,Z700⟩,⟨Z1509,Z5157,Z1509,Z1509⟩,Z2251,Z3018⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z3209 u118 118),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u84 Z922 84),Z4521,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1595,Z5352,Z1595,Z1595⟩,(R Z2460 u40 40)⟩,⟨⟨Z316,Z3297,Z316,Z316⟩,⟨(R u20 Z1201 20),Z4879,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5588,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,Z2681⟩,⟨⟨Z518,Z3496,Z518,Z518⟩,⟨Z1379,(R Z5045 u76 76),Z1379,Z1379⟩,⟨(R u104 Z2079 104),Z5824,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z749,Z3814,Z749,Z749⟩,⟨Z1529,Z5188,Z1529,Z1529⟩,Z2274,Z3037⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3246,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1012 84),Z4713,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1622,Z5411,Z1622,Z1622⟩,(R u49 Z2492 49)⟩,⟨⟨Z344,Z3320,Z344,Z344⟩,⟨Z1251,(R Z4910 u76 76),Z1251,Z1251⟩,⟨(R u109 Z1906 109),Z5703,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u54 Z2748 54)⟩,⟨⟨Z558,Z3608,Z558,Z558⟩,⟨(R u20 Z1412 20),Z5079,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u106 Z2183 106),Z5869,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u113 Z2930 113)⟩,⟨⟨Z770,Z3845,Z770,Z770⟩,⟨Z1545,Z5219,Z1545,Z1545⟩,(R u109 Z2318 109),Z3076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3121 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z792,Z3889,Z792,Z792⟩,⟨Z1565,Z5265,Z1565,Z1565⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z270,Z3269,Z270,Z270⟩,⟨(R u54 Z1092 54),Z4780,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1656,Z5475,Z1656,Z1656⟩,(R u54 (R u49 Z2528 49) 54)⟩,⟨⟨(R u104 Z389 104),Z3388,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u10 Z1307 10),(R Z4936 u76 76),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u104 Z2006 104),Z5748,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2810⟩,⟨⟨(R u109 Z664 109),Z3654,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1485,Z5139,Z1485,Z1485⟩,Z2231,(R u106 Z2989 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u54 Z3178 54),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z819,Z4221,Z819,Z819⟩,⟨Z1582,Z5308,Z1582,Z1582⟩,(R u109 Z2419 109)⟩,⟨⟨Z296,Z3285,Z296,Z296⟩,⟨Z1165,Z4851,Z1165,Z1165⟩,⟨(R u106 Z1753 106),Z5541,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z452 65),Z3428,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,(R Z5008 u76 76),Z1354,Z1354⟩,⟨(R u104 Z2067 104),Z5803,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2834⟩,⟨⟨Z713,Z3763,Z713,Z713⟩,⟨Z1514,Z5164,Z1514,Z1514⟩,Z2261,Z3023⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3218,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u20 Z941 20),Z4545,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1599,Z5367,Z1599,Z1599⟩,(R u104 Z2470 104)⟩,⟨⟨Z323,Z3302,Z323,Z323⟩,⟨(R u84 Z1215 84),Z4894,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u35 Z1826 35),Z5607,(R u35 Z1826 35),(R u35 Z1826 35)⟩,(R u113 Z2718 113)⟩,⟨⟨Z533,Z3557,Z533,Z533⟩,⟨Z1383,(R Z5052 u76 76),Z1383,Z1383⟩,⟨(R u45 Z2095 45),Z5832,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u104 Z2886 104)⟩,⟨⟨Z755,Z3820,Z755,Z755⟩,⟨Z1533,Z5192,Z1533,Z1533⟩,(R u106 Z2282 106),Z3046⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3252,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z1016 84),(R Z4740 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1633,Z5415,Z1633,Z1633⟩,(R u49 Z2498 49)⟩,⟨⟨Z348,Z3324,Z348,Z348⟩,⟨Z1259,(R Z4915 u76 76),Z1259,Z1259⟩,⟨Z1924,Z5721,Z1924,Z1924⟩,(R u54 Z2753 54)⟩,⟨⟨(R Z562 u76 76),Z3613,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1429 84),Z5085,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5873,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,(R u113 Z2939 113)⟩,⟨⟨Z774,Z3850,Z774,Z774⟩,⟨Z1549,Z5226,Z1549,Z1549⟩,(R u109 Z2322 109),Z3080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3088,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,Z3856,Z779,Z779⟩,⟨Z1554,Z5243,Z1554,Z1554⟩,(R u109 Z2327 109)⟩,⟨⟨Z255,Z3258,Z255,Z255⟩,⟨(R u84 Z1022 84),Z4754,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1642,Z5430,Z1642,Z1642⟩,(R u113 Z2506 113)⟩,⟨⟨Z353,Z3370,Z353,Z353⟩,⟨Z1268,(R Z4921 u76 76),Z1268,Z1268⟩,⟨Z1957,Z5728,Z1957,Z1957⟩,(R u54 Z2758 54)⟩,⟨⟨Z572,Z3633,Z572,Z572⟩,⟨Z1448,Z5098,Z1448,Z1448⟩,⟨Z2199,Z5880,Z2199,Z2199⟩,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3143 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z799,(R Z4049 u76 76),Z799,Z799⟩,⟨Z1570,Z5279,Z1570,Z1570⟩,(R u45 Z2383 45)⟩,⟨⟨Z285,Z3274,Z285,Z285⟩,⟨(R u85 Z1107 85),Z4802,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5485,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u104 Z397 104),Z3399,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1323,(R Z4962 u76 76),Z1323,Z1323⟩,⟨(R Z2029 u99 99),Z5756,(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2818⟩,⟨⟨(R u10 Z682 10),Z3726,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u85 Z1491 85),Z5147,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R Z2240 u99 99),Z2999⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3197,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z828 u76 76),Z4272,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1587,Z5325,Z1587,Z1587⟩,(R u109 Z2424 109)⟩,⟨⟨Z303,Z3290,Z303,Z303⟩,⟨(R u85 Z1170 85),Z4858,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u35 Z1772 35),Z5577,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u84 Z2667 84)⟩,⟨⟨(R (R u10 Z481 10) u42 42),Z3439,(R (R u10 Z481 10) u42 42),(R (R u10 Z481 10) u42 42)⟩,⟨Z1368,(R Z5019 u76 76),Z1368,Z1368⟩,⟨(R u104 Z2072 104),Z5810,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2839⟩,⟨⟨(R Z722 u74 74),Z3771,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1522,Z5171,Z1522,Z1522⟩,(R Z2266 u42 42),Z3029⟩⟩,⟨⟨⟨Z194,Z3238,Z194,Z194⟩,⟨(R u20 Z1000 20),Z4616,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1604,Z5372,Z1604,Z1604⟩,(R u104 Z2478 104)⟩,⟨⟨Z331,Z3313,Z331,Z331⟩,⟨(R u84 Z1226 84),Z4900,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,(R u54 Z2736 54)⟩,⟨⟨Z538,Z3598,Z538,Z538⟩,⟨Z1388,Z5058,Z1388,Z1388⟩,⟨(R u106 Z2164 106),Z5858,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u49 Z2902 49)⟩,⟨⟨Z760,Z3825,Z760,Z760⟩,⟨Z1538,Z5206,Z1538,Z1538⟩,(R u45 Z2299 45),Z3051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3097,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z784,Z3866,Z784,Z784⟩,⟨Z1558,Z5249,Z1558,Z1558⟩,(R u45 Z2332 45)⟩,⟨⟨Z260,Z3262,Z260,Z260⟩,⟨(R u85 Z1064 85),Z4766,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1647,Z5459,Z1647,Z1647⟩,(R u113 Z2511 113)⟩,⟨⟨(R Z377 u40 40),Z3376,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1285 u81 81),(R Z4926 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1968,Z5739,Z1968,Z1968⟩,Z2795⟩,⟨⟨(R u109 Z648 109),Z3641,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1477,Z5104,Z1477,Z1477⟩,⟨(R u35 Z2209 35),Z5887,(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3153,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z803,Z4157,Z803,Z803⟩,⟨Z1574,Z5283,Z1574,Z1574⟩,(R u45 Z2393 45)⟩,⟨⟨Z289,Z3278,Z289,Z289⟩,⟨(R Z1128 u118 118),Z4812,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z1733 u33 33) u42 42),Z5502,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3417,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R Z1337 u74 74),(R Z4975 u76 76),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u104 Z2060 104),Z5780,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z2823⟩,⟨⟨(R u10 Z689 10),Z3737,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1505,Z5153,Z1505,Z1505⟩,Z2248,Z3006⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3206 u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z908,Z4497,Z908,Z908⟩,⟨Z1591,Z5336,Z1591,Z1591⟩,(R Z2456 u40 40)⟩,⟨⟨Z310,Z3294,Z310,Z310⟩,⟨Z1175,Z4872,Z1175,Z1175⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5582,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R u10 Z485 10) u42 42),Z3471,(R (R u10 Z485 10) u42 42),(R (R u10 Z485 10) u42 42)⟩,⟨Z1374,(R Z5033 u76 76),Z1374,Z1374⟩,⟨(R u104 Z2076 104),Z5814,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u54 Z2855 54)⟩,⟨⟨Z730,Z3810,Z730,Z730⟩,⟨Z1526,Z5183,Z1526,Z1526⟩,(R u106 Z2270 106),Z3033⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3243,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1008 84),Z4641,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1609,Z5395,Z1609,Z1609⟩,Z2484⟩,⟨⟨Z340,Z3317,Z340,Z340⟩,⟨Z1236,(R Z4905 u76 76),Z1236,Z1236⟩,⟨(R u45 Z1873 45),Z5679,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u54 Z2744 54)⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,⟨Z1393,Z5072,Z1393,Z1393⟩,⟨(R u106 Z2174 106),Z5864,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2924 113)⟩,⟨⟨Z767,Z3837,Z767,Z767⟩,⟨Z1542,Z5214,Z1542,Z1542⟩,(R u109 Z2315 109),Z3058⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3102,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z789,Z3885,Z789,Z789⟩,⟨Z1562,Z5259,Z1562,Z1562⟩,(R u109 Z2358 109)⟩,⟨⟨Z267,Z3266,Z267,Z267⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4770,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1653,Z5463,Z1653,Z1653⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨(R u104 Z383 104),Z3384,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u10 Z1294 10),(R Z4933 u76 76),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u35 Z1994 35),Z5745,(R u35 Z1994 35),(R u35 Z1994 35)⟩,Z2807⟩,⟨⟨(R u109 Z657 109),Z3647,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u85 Z1481 85),Z5114,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2221,(R u106 Z2986 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3171,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z812,Z4209,Z812,Z812⟩,⟨Z1578,Z5302,Z1578,Z1578⟩,(R u109 Z2410 109)⟩,⟨⟨Z293,Z3282,Z293,Z293⟩,⟨(R u85 Z1158 85),Z4834,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u106 Z1749 106),Z5519,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z446 65),Z3424,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z4998 u76 76),Z1341,Z1341⟩,⟨(R u104 Z2064 104),Z5792,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2831⟩,⟨⟨Z705,Z3760,Z705,Z705⟩,⟨Z1511,Z5160,Z1511,Z1511⟩,Z2252,Z3020⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3210 u118 118),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z923 84),Z4529,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1596,Z5363,Z1596,Z1596⟩,(R Z2461 u40 40)⟩,⟨⟨Z320,Z3298,Z320,Z320⟩,⟨(R u84 Z1209 84),Z4880,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,(R u54 (R u49 Z2682 49) 54)⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,⟨Z1380,(R Z5047 u76 76),Z1380,Z1380⟩,⟨(R u104 Z2080 104),Z5828,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u104 Z2874 104)⟩,⟨⟨Z751,Z3816,Z751,Z751⟩,⟨Z1530,Z5189,Z1530,Z1530⟩,Z2276,Z3042⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3247,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1013 84),Z4717,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1629,Z5412,Z1629,Z1629⟩,(R u49 Z2494 49)⟩,⟨⟨Z345,Z3321,Z345,Z345⟩,⟨Z1254,(R Z4911 u76 76),Z1254,Z1254⟩,⟨(R u109 Z1911 109),Z5712,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u54 Z2749 54)⟩,⟨⟨(R Z559 u76 76),Z3609,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1414 20),Z5080,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5870,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,(R u113 Z2933 113)⟩,⟨⟨Z771,Z3847,Z771,Z771⟩,⟨Z1546,Z5220,Z1546,Z1546⟩,(R u109 Z2319 109),Z3077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3134 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z794,Z3890,Z794,Z794⟩,⟨Z1566,Z5266,Z1566,Z1566⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z271,Z3270,Z271,Z271⟩,⟨(R u54 Z1095 54),Z4782,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1657,Z5477,Z1657,Z1657⟩,(R u49 Z2530 49)⟩,⟨⟨(R u104 Z392 104),Z3390,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1315,(R Z4941 u76 76),Z1315,Z1315⟩,⟨(R u104 Z2007 104),Z5749,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2811⟩,⟨⟨Z665,Z3677,Z665,Z665⟩,⟨Z1486,Z5143,Z1486,Z1486⟩,Z2234,Z2990⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3185,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z824 u76 76),Z4237,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1583,Z5309,Z1583,Z1583⟩,(R u109 Z2420 109)⟩,⟨⟨Z297,Z3286,Z297,Z297⟩,⟨(R u85 Z1166 85),Z4854,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u106 Z1756 106),Z5545,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u20 Z2646 20)⟩,⟨⟨(R Z455 u74 74),Z3430,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1357,(R Z5010 u76 76),Z1357,Z1357⟩,⟨(R u104 Z2068 104),Z5805,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2835⟩,⟨⟨Z717,Z3764,Z717,Z717⟩,⟨Z1516,Z5166,Z1516,Z1516⟩,Z2262,Z3024⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3220,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z967 84),Z4548,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1600,Z5368,Z1600,Z1600⟩,(R u104 Z2472 104)⟩,⟨⟨Z324,Z3307,Z324,Z324⟩,⟨(R u84 Z1219 84),Z4896,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1844 u40 40),Z5643,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u113 Z2719 113)⟩,⟨⟨Z534,Z3559,Z534,Z534⟩,⟨Z1384,(R Z5053 u76 76),Z1384,Z1384⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5833,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R Z2888 u118 118)⟩,⟨⟨Z756,Z3821,Z756,Z756⟩,⟨Z1534,Z5195,Z1534,Z1534⟩,Z2285,Z3047⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3254,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u84 Z1017 84),(R Z4747 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1635,Z5416,Z1635,Z1635⟩,(R u49 Z2499 49)⟩,⟨⟨Z349,Z3325,Z349,Z349⟩,⟨Z1260,(R Z4916 u76 76),Z1260,Z1260⟩,⟨(R u54 Z1943 54),Z5723,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u54 Z2754 54)⟩,⟨⟨(R Z563 u76 76),Z3618,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1431 84),Z5086,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5874,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,Z2946⟩,⟨⟨Z775,Z3852,Z775,Z775⟩,⟨Z1550,Z5231,Z1550,Z1550⟩,(R u109 Z2323 109),Z3081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3089,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z781,Z3857,Z781,Z781⟩,⟨Z1555,Z5245,Z1555,Z1555⟩,(R u109 Z2328 109)⟩,⟨⟨Z256,Z3259,Z256,Z256⟩,⟨(R u85 Z1051 85),Z4757,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1644,Z5435,Z1644,Z1644⟩,(R u113 Z2507 113)⟩,⟨⟨Z354,Z3372,Z354,Z354⟩,⟨Z1273,(R Z4922 u76 76),Z1273,Z1273⟩,⟨(R u104 Z1961 104),Z5729,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u54 Z2759 54)⟩,⟨⟨(R u10 Z578 10),Z3635,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1474,Z5099,Z1474,Z1474⟩,⟨(R u35 Z2203 35),Z5881,(R u35 Z2203 35),(R u35 Z2203 35)⟩,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3145 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,(R Z4097 u76 76),Z800,Z800⟩,⟨Z1571,Z5280,Z1571,Z1571⟩,(R u45 Z2384 45)⟩,⟨⟨Z286,Z3275,Z286,Z286⟩,⟨(R u85 Z1108 85),Z4808,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1712,Z5487,Z1712,Z1712⟩,(R u113 Z2558 113)⟩,⟨⟨(R u104 Z399 104),Z3412,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1327,(R Z4964 u76 76),Z1327,Z1327⟩,⟨(R u104 Z2057 104),Z5760,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z2819⟩,⟨⟨(R u10 Z683 10),Z3729,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1496,Z5149,Z1496,Z1496⟩,(R Z2241 u99 99),Z3002⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3200,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z829 u76 76),Z4328,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1588,Z5326,Z1588,Z1588⟩,Z2433⟩,⟨⟨Z304,Z3291,Z304,Z304⟩,⟨(R u85 Z1171 85),Z4860,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u35 Z1773 35),Z5578,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u84 Z2669 84)⟩,⟨⟨(R (R u10 Z482 10) u42 42),Z3460,(R (R u10 Z482 10) u42 42),(R (R u10 Z482 10) u42 42)⟩,⟨Z1370,(R Z5020 u76 76),Z1370,Z1370⟩,⟨(R u104 Z2073 104),Z5811,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2840⟩,⟨⟨(R Z723 u74 74),Z3773,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1523,Z5179,Z1523,Z1523⟩,Z2267,Z3030⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3239,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1002 20),Z4625,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1605,Z5386,Z1605,Z1605⟩,(R u104 Z2479 104)⟩,⟨⟨Z334,Z3314,Z334,Z334⟩,⟨(R u84 Z1227 84),Z4902,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z1861 104),Z5662,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u54 Z2737 54)⟩,⟨⟨Z550,Z3599,Z550,Z550⟩,⟨Z1389,Z5061,Z1389,Z1389⟩,⟨(R u106 Z2165 106),Z5859,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u49 Z2908 49)⟩,⟨⟨Z761,Z3826,Z761,Z761⟩,⟨Z1539,Z5207,Z1539,Z1539⟩,(R u45 Z2312 45),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3099,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z785,Z3868,Z785,Z785⟩,⟨Z1559,Z5253,Z1559,Z1559⟩,(R u45 Z2333 45)⟩,⟨⟨Z261,Z3263,Z261,Z261⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4767,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1648,Z5460,Z1648,Z1648⟩,(R u113 Z2512 113)⟩,⟨⟨(R Z378 u40 40),Z3378,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1286 u81 81),(R Z4927 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z1975 u118 118),Z5741,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2797⟩,⟨⟨(R u109 Z651 109),Z3642,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u85 Z1478 85),Z5110,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2212,Z5888,Z2212,Z2212⟩,Z2983⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3158,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z805,Z4184,Z805,Z805⟩,⟨Z1575,Z5284,Z1575,Z1575⟩,(R u45 Z2396 45)⟩,⟨⟨Z290,Z3279,Z290,Z290⟩,⟨Z1129,Z4815,Z1129,Z1129⟩,⟨(R Z1735 u33 33),Z5504,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z3418,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R Z1338 u74 74),(R Z4983 u76 76),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u104 Z2061 104),Z5781,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2827⟩,⟨⟨(R u10 Z690 10),Z3741,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1507,Z5155,Z1507,Z1507⟩,Z2249,Z3009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3207,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z920 84),Z4509,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1593,Z5338,Z1593,Z1593⟩,(R Z2457 u40 40)⟩,⟨⟨Z314,Z3295,Z314,Z314⟩,⟨Z1180,Z4875,Z1180,Z1180⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5583,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u84 Z2674 84)⟩,⟨⟨Z512,Z3472,Z512,Z512⟩,⟨Z1377,(R Z5034 u76 76),Z1377,Z1377⟩,⟨(R u104 Z2077 104),Z5815,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R Z2865 u40 40)⟩,⟨⟨Z732,Z3811,Z732,Z732⟩,⟨Z1527,Z5185,Z1527,Z1527⟩,(R u106 Z2271 106),Z3034⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3244,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1009 84),Z4648,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1610,Z5408,Z1610,Z1610⟩,(R u49 Z2490 49)⟩,⟨⟨Z341,Z3318,Z341,Z341⟩,⟨Z1239,(R Z4906 u76 76),Z1239,Z1239⟩,⟨(R u109 Z1899 109),Z5698,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u54 Z2745 54)⟩,⟨⟨Z556,Z3604,Z556,Z556⟩,⟨(R u20 Z1402 20),Z5077,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u106 Z2176 106),Z5865,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u113 Z2927 113)⟩,⟨⟨Z768,Z3842,Z768,Z768⟩,⟨Z1543,Z5217,Z1543,Z1543⟩,(R u109 Z2316 109),Z3064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3103,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,Z3887,Z790,Z790⟩,⟨Z1563,Z5263,Z1563,Z1563⟩,(R u109 Z2359 109)⟩,⟨⟨Z268,Z3267,Z268,Z268⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4775,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1654,Z5472,Z1654,Z1654⟩,Z2522⟩,⟨⟨(R u104 Z386 104),Z3385,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1295,(R Z4934 u76 76),Z1295,Z1295⟩,⟨(R u35 Z1996 35),Z5746,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2808⟩,⟨⟨(R u109 Z659 109),Z3649,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u85 Z1482 85),Z5125,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2222,Z2987⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u54 Z3173 54),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z813,Z4217,Z813,Z813⟩,⟨Z1579,Z5303,Z1579,Z1579⟩,(R u109 Z2411 109)⟩,⟨⟨Z294,Z3283,Z294,Z294⟩,⟨(R u85 Z1159 85),Z4841,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1750,Z5521,Z1750,Z1750⟩,(R u113 Z2612 113)⟩,⟨⟨(R u65 Z447 65),Z3425,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z5002 u76 76),Z1348,Z1348⟩,⟨(R u104 Z2065 104),Z5794,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2832⟩,⟨⟨Z711,Z3761,Z711,Z711⟩,⟨Z1512,Z5162,Z1512,Z1512⟩,Z2259,Z3021⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3211,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z924 84),Z4537,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1597,Z5364,Z1597,Z1597⟩,(R u104 Z2466 104)⟩,⟨⟨Z321,Z3300,Z321,Z321⟩,⟨(R u84 Z1213 84),Z4881,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u35 Z1820 35),Z5605,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u54 (R u49 Z2686 49) 54)⟩,⟨⟨Z522,Z3553,Z522,Z522⟩,⟨Z1381,(R Z5049 u76 76),Z1381,Z1381⟩,⟨(R u104 Z2081 104),Z5829,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z752,Z3817,Z752,Z752⟩,⟨Z1531,Z5190,Z1531,Z1531⟩,(R u106 Z2279 106),Z3044⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3248,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z1014 84),Z4720,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1630,Z5413,Z1630,Z1630⟩,(R u49 Z2495 49)⟩,⟨⟨Z346,Z3322,Z346,Z346⟩,⟨Z1256,(R Z4912 u76 76),Z1256,Z1256⟩,⟨(R u109 Z1912 109),Z5715,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u54 Z2750 54)⟩,⟨⟨(R Z560 u76 76),Z3610,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1422 84),Z5082,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5871,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z772,Z3848,Z772,Z772⟩,⟨Z1547,Z5221,Z1547,Z1547⟩,(R u109 Z2320 109),Z3078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3137 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z795,Z3891,Z795,Z795⟩,⟨Z1567,Z5267,Z1567,Z1567⟩,(R u109 Z2363 109)⟩,⟨⟨Z272,Z3271,Z272,Z272⟩,⟨(R u54 Z1096 54),Z4788,(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨Z1658,Z5480,Z1658,Z1658⟩,(R u113 Z2550 113)⟩,⟨⟨Z393,Z3392,Z393,Z393⟩,⟨Z1318,(R Z4948 u76 76),Z1318,Z1318⟩,⟨(R u104 Z2011 104),Z5750,(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2812⟩,⟨⟨Z671,Z3680,Z671,Z671⟩,⟨(R u85 Z1487 85),Z5144,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2236 u99 99),(R u106 Z2991 106)⟩⟩,⟨⟨⟨Z88,Z3188,Z88,Z88⟩,⟨(R Z825 u76 76),Z4248,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1584,Z5311,Z1584,Z1584⟩,(R u109 Z2421 109)⟩,⟨⟨Z298,Z3287,Z298,Z298⟩,⟨(R u85 Z1167 85),Z4855,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,(R u20 Z2647 20)⟩,⟨⟨(R u10 Z462 10),Z3432,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1359,(R Z5011 u76 76),Z1359,Z1359⟩,⟨(R u104 Z2069 104),Z5806,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2836⟩,⟨⟨(R Z718 u74 74),Z3765,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,(R Z2263 u42 42),Z3025⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3229,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z968 84),Z4588,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1601,Z5369,Z1601,Z1601⟩,(R u104 Z2475 104)⟩,⟨⟨Z325,Z3310,Z325,Z325⟩,⟨(R u84 Z1220 84),Z4897,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z1855 104),Z5648,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z535,Z3560,Z535,Z535⟩,⟨Z1385,(R Z5054 u76 76),Z1385,Z1385⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5834,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2893⟩,⟨⟨Z757,Z3822,Z757,Z757⟩,⟨Z1535,Z5196,Z1535,Z1535⟩,(R Z2293 u76 76),Z3048⟩⟩,⟨⟨⟨Z247,Z3255,Z247,Z247⟩,⟨(R u84 Z1018 84),(R Z4749 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1636,Z5417,Z1636,Z1636⟩,(R u49 Z2501 49)⟩,⟨⟨Z350,Z3326,Z350,Z350⟩,⟨Z1261,(R Z4917 u76 76),Z1261,Z1261⟩,⟨(R Z1946 u40 40),Z5724,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u54 Z2755 54)⟩,⟨⟨Z564,Z3619,Z564,Z564⟩,⟨(R u84 Z1438 84),Z5087,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2189,Z5876,Z2189,Z2189⟩,Z2950⟩,⟨⟨Z776,Z3853,Z776,Z776⟩,⟨Z1551,Z5233,Z1551,Z1551⟩,(R u109 Z2324 109),Z3082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
