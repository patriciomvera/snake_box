import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s486078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 57349) (lf 57349)) (node (lf 1908873) (lf 8264925065921484406828) (lf 1908873) (lf 1908873)) (lf 15772278987) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 3244397) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 9298239972726016966702) (lf 1482805) (lf 1482805)) (lf 101553310987325458780586000) (lf 16577880243)) (node (node (lf 1220629) (lf 1080976071694614604) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 9371864833728054919240) (lf 68723570745373) (lf 68723570745373)) (lf 12691900407449987498056) (lf 9187586568371679461560)) (node (node (lf 10551960966121102983182) (lf 819740897712504856) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 9371806279240076607646) (lf 106390194929471084095537232) (lf 70927023611969))) (node (node (node (lf 1089541) (lf 3195197) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (lf 130306960662733) (lf 9298240007368016167116)) (node (node (lf 81605370723237347941498886) (lf 3228023) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702859460757) (lf 8855301946572114755638) (lf 134702859460757) (lf 134702859460757)) (lf 132506252353737) (lf 139104933028069)) (node (node (lf 14429905043) (lf 1134986279256260624) (lf 14429905043) (lf 14429905043)) (node (lf 139101174472877) (lf 9372062995410194464846) (lf 139101174472877) (lf 139101174472877)) (lf 1810643) (lf 70926889558077)) (node (node (lf 18144022437905) (lf 963870381587218456) (lf 18144022437905) (lf 18144022437905)) (lf 141300197728417) (lf 9445746397716005126304) (lf 141304358969585))) (node (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 12819226767) (lf 8264961095818015064110) (lf 12819226767) (lf 12819226767)) (lf 14027448523) (lf 139654084772046)) (node (node (lf 18143082831885) (lf 837759150552727568) (lf 18143082831885) (lf 18143082831885)) (node (lf 12819292327) (lf 9150503897146556252218) (lf 12819292327) (lf 12819292327)) (lf 14832836757) (lf 69826975031351)) (node (node (lf 10671579275) (lf 8855220860888101011472) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211743) (lf 1704016) (lf 35738356211743) (lf 35738356211743)) (lf 1843421) (lf 9445872513900345131228)) (node (node (lf 123705863938193) (lf 1144052852273938456) (lf 123705863938193) (lf 123705863938193)) (lf 15369576645) (lf 133056612303010) (lf 3162371))) (node (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 9371810776238875213870) (lf 1466419) (lf 1466419)) (lf 62127843434569) (lf 17248952529)) (node (node (lf 114910844690577) (lf 1008901984982138926) (lf 114910844690577) (lf 114910844690577)) (node (lf 4228341811) (lf 9150512907644345892928) (lf 4228341811) (lf 4228341811)) (lf 14564384979) (lf 1144050111280234678)) (node (node (lf 88521223348365) (lf 8265042144118633463824) (lf 88521223348365) (lf 88521223348365)) (lf 96114251522628260181950494) (lf 15101321423) (lf 17249067199)) (node (node (lf 466993) (lf 8855220868584682405918) (lf 466993) (lf 466993)) (lf 14564270277) (lf 16175145189) (lf 3244303)))) (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 1342130966965370924) (lf 8264952087519248678956) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325524299797) (lf 7896026217641687826484) (lf 64325524299797) (lf 64325524299797)) (lf 101553901350691461164236816) (lf 2007157)) (node (node (lf 10182728842672787832836) (lf 1008923975214694486) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 95509714816837451367415836) (lf 9298167929425630068808) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 103972048137830297584074776) (lf 8523833403)) (node (node (lf 12819112095) (lf 927828389891653656) (lf 12819112095) (lf 12819112095)) (lf 70922862583841) (lf 106390194929469984315408416) (lf 70926889525345))) (node (node (node (lf 9463472261) (lf 3326269) (lf 9463472261) (lf 9463472261)) (node (lf 846773498580074636) (lf 8265060173910305767468) (lf 846773498580074636) (lf 846773498580074636)) (lf 121509793800333) (lf 9298226494919463764140)) (node (node (lf 113809185431691) (lf 3342711) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857884217955877012) (lf 8855401025763917086774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8855378520966094717072) (lf 16712114357)) (node (node (lf 14362787986) (lf 6420178585559972954128) (lf 14362787986) (lf 14362787986)) (node (lf 139100905906333) (lf 9298276029010826690656) (lf 139100905906333) (lf 139100905906333)) (lf 1827019) (lf 139105067245805)) (node (node (lf 53328528777241) (lf 1008911876090232856) (lf 53328528777241) (lf 53328528777241)) (lf 9445602264933595545760) (lf 876645) (lf 141304224751841))) (node (node (node (lf 9597722763) (lf 3539273) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 7527109347266800336942) (lf 7583703057) (lf 7583703057)) (lf 14027448463) (lf 139653681889454)) (node (node (lf 82209907429036952849072136) (lf 98966985670680) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4362543129) (lf 9298276008120105762874) (lf 4362543129) (lf 4362543129)) (lf 16443482309) (lf 113038991888536552793096246)) (node (node (lf 6862900449933387776138) (lf 7527091316375616405520) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 2015350) (lf 34638576148527) (lf 34638576148527)) (lf 1810637) (lf 9335178535360133824700)) (node (node (lf 1008911880453079196) (lf 8855220867485170778140) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14430101705) (lf 7852564549) (lf 3260675))) (node (node (node (lf 86321394720907) (lf 3342681) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357093109778) (lf 8855355985369596788782) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 62127843434513) (lf 141303419117745)) (node (node (lf 7674638256168252850316) (lf 837768497676632116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916399648923) (lf 9298167925027583557696) (lf 103916399648923) (lf 103916399648923)) (lf 1761491) (lf 70926621139033)) (node (node (lf 121508719763613) (lf 8265069165716397735952) (lf 121508719763613) (lf 121508719763613)) (lf 105015911309471) (lf 17114587351) (lf 17114783935)) (node (node (lf 1515687) (lf 8264961087021922041886) (lf 1515687) (lf 1515687)) (lf 15638077641) (lf 16712016073) (lf 3457297)))) (node (node (node (node (lf 9518817189505810874372) (lf 3326251) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1417261) (lf 7084387488397454164012) (lf 1417261) (lf 1417261)) (lf 59928820162573) (lf 139104396091621)) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 103915996995749) (lf 9150422829054728552500) (lf 103915996995749) (lf 103915996995749)) (lf 123709085573321) (lf 13724936103172250681396)) (node (node (lf 10182836931263069331460) (lf 1135030262339436640) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106115557187741) (lf 8855446073854818779212) (lf 106115557187741) (lf 106115557187741)) (lf 16711885015) (lf 16980598971)) (node (node (lf 12819095707) (lf 927836086473162776) (lf 12819095707) (lf 12819095707)) (lf 96718788228421268019740704) (lf 123709890896033) (lf 70926621089857))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 8855446056262632734764) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8117504253868195217548) (lf 16175161519)) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639155) (lf 9298167919530025418806) (lf 12416639155) (lf 12416639155)) (lf 1761491) (lf 9298276040563618513076)) (node (node (lf 48932092846101) (lf 6420241635954756255760) (lf 48932092846101) (lf 48932092846101)) (node (lf 9298023808194401632412) (lf 1146892) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2056403) (lf 141304224719069)) (node (node (lf 53330676293649) (lf 963883575726948376) (lf 53330676293649) (lf 53330676293649)) (lf 1613893) (lf 942187) (lf 141303956250817))) (node (node (node (lf 13624270987) (lf 3178833) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9150422825756193669166) (lf 16174686383) (lf 16174686383)) (lf 14966972559) (lf 13577380161132188991536)) (node (node (lf 88520417992841) (lf 1008895937198424092) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711622839) (lf 8855337980866691924032) (lf 16711622839) (lf 16711622839)) (lf 1098999269854691524) (lf 136905775538359)) (node (node (lf 33537319477261) (lf 9150422809263519252496) (lf 33537319477261) (lf 33537319477261)) (lf 69823216705567) (lf 14832738461) (lf 14093889002893577470046)) (node (node (lf 1351843) (lf 9371810766343270563868) (lf 1351843) (lf 1351843)) (lf 1753288) (lf 15906676933) (lf 3178765))) (node (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816485367955) (lf 8855364992568851546158) (lf 102816485367955) (lf 102816485367955)) (lf 62128917192781) (lf 7852679219)) (node (node (lf 3422724115) (lf 1008906383028650038) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 9372026958916594040896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1777753) (lf 136905775554777)) (node (node (lf 121508719730829) (lf 9150593946049359642640) (lf 121508719730829) (lf 121508719730829)) (lf 105015642808479) (lf 1843297) (lf 70927023841393)) (node (node (lf 1515685) (lf 7527172388865490616350) (lf 1515685) (lf 1515685)) (lf 119311039013061) (lf 1941739) (lf 3227925)))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 7600923344060025405484) (lf 59927477723149) (lf 59927477723149)) (lf 130305886871749) (lf 139104127590605)) (node (node (lf 25840603750407) (lf 3309941) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322573461) (lf 9372062981116543303732) (lf 134702322573461) (lf 134702322573461)) (lf 123709085556937) (lf 16712114419)) (node (node (lf 12147990677) (lf 918813493921251344) (lf 12147990677) (lf 12147990677)) (node (lf 103916399599773) (lf 9372062994310682837068) (lf 103916399599773) (lf 103916399599773)) (lf 16711885001) (lf 16846250171)) (node (node (lf 8191210140627843104910) (lf 1135002771930857496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691323553) (lf 141302345375905) (lf 116061638510497148659564608))) (node (node (node (lf 4899151881) (lf 3547567) (lf 4899151881) (lf 4899151881)) (node (lf 12819243183) (lf 9298239971626505338924) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 17114685647)) (node (node (lf 927837190414786698) (lf 3178881) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819292339) (lf 8855301948771138011194) (lf 12819292339) (lf 12819292339)) (lf 16443400389) (lf 69827109511255)) (node (node (lf 3959660571) (lf 9371720687753653223440) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244535) (lf 1458226) (lf 35738356244535) (lf 35738356244535)) (lf 9224371956932425629850) (lf 141304224522429)) (node (node (lf 123705863954589) (lf 1144027563506122776) (lf 123705863954589) (lf 123705863954589)) (lf 11953940559313576148996) (lf 1876131) (lf 9482770506747171569856))) (node (node (node (lf 42333143965709) (lf 3293521) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953460881) (lf 8265006131814288850990) (lf 12953460881) (lf 12953460881)) (lf 53331750412365) (lf 17248952557)) (node (node (lf 88520417976457) (lf 1008900885470511148) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 9150503900445091135552) (lf 1531963) (lf 1531963)) (lf 1098999269451923604) (lf 1144050661371822294)) (node (node (lf 88521223397517) (lf 8855301925681393827856) (lf 88521223397517) (lf 88521223397517)) (lf 96114251527134608856891438) (lf 8523604055) (lf 17249067259)) (node (node (lf 15369412773) (lf 6420241643651337650206) (lf 15369412773) (lf 15369412773)) (lf 48933703852041) (lf 9003074085041038983332) (lf 3293453))) (node (node (node (lf 95118293082253) (lf 3228003) (lf 95118293082253) (lf 95118293082253)) (node (lf 6863008549520194945170) (lf 9150593962542034059310) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53331750363153) (lf 16443662547)) (node (node (lf 14161191059) (lf 918844286085726280) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 7896125307828606435400) (lf 1548349) (lf 1548349)) (lf 66526426882073) (lf 141303956283609)) (node (node (lf 8117414155484147122316) (lf 9298239956233342550032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084410014100092207262) (lf 70925010280529) (lf 70927023808609)) (node (node (lf 1450121) (lf 6862972516317008347180) (lf 1450121) (lf 1450121)) (lf 5302231115) (lf 1925323) (lf 3473689))))) (node (node (node (node (node (lf 90117) (lf 3277089) (lf 90117) (lf 90117)) (node (lf 8560118009300832780424) (lf 8855220876281263800364) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 13893197963) (lf 68726792233005)) (node (node (lf 112711552835717) (lf 3260781) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538661834773) (lf 9372026949020989390894) (lf 33538661834773) (lf 33538661834773)) (lf 101553901283135817486237712) (lf 16846315699)) (node (node (lf 29139004497941) (lf 1117004868713644108) (lf 29139004497941) (lf 29139004497941)) (node (lf 95507501207548606221221916) (lf 8265069196502723313736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12691792317210438467608) (lf 9445854497302006923448)) (node (node (lf 10805829787) (lf 927827290380009496) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 106389051217826615441096736) (lf 70926889590897))) (node (node (node (lf 1409392645) (lf 3244349) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 9298023798844391161900) (lf 130304812884133) (lf 130304812884133)) (lf 121510062301325) (lf 9298240007368016167084)) (node (node (lf 81605370723245044590043146) (lf 3252619) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 9002857885867424759972) (lf 7896125297933001785398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709085524113) (lf 16980582645)) (node (node (lf 14429905055) (lf 6862891436130552741904) (lf 14429905055) (lf 14429905055)) (node (lf 139101174472861) (lf 9150593984532266614870) (lf 139101174472861) (lf 139101174472861)) (lf 2056413) (lf 70926889492541)) (node (node (lf 35736342749209) (lf 1008906378532012056) (lf 35736342749209) (lf 35736342749209)) (lf 141300197630113) (lf 9445746397715736690848) (lf 141304358969569))) (node (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 8855256906177794457646) (lf 855780697969049742) (lf 855780697969049742)) (lf 1712335) (lf 139654084772014)) (node (node (lf 44531361898509) (lf 1008895936393117712) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577454263) (lf 8265069188806141919290) (lf 16577454263) (lf 16577454263)) (lf 16443449541) (lf 113039213253971786519593046)) (node (node (lf 12550660251) (lf 9150368766067990708240) (lf 12550660251) (lf 12550660251)) (node (lf 35738356146207) (lf 1769560) (lf 35738356146207) (lf 35738356146207)) (lf 15101305037) (lf 9445872513900345131196)) (node (node (lf 123708011454621) (lf 7084324429206577840156) (lf 123708011454621) (lf 123708011454621)) (lf 13490495621) (lf 1876069) (lf 3187075))) (node (node (node (lf 81000834017453136398098442) (lf 3227993) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439284441139) (lf 8265042160611307880494) (lf 32439284441139) (lf 32439284441139)) (lf 44535523123217) (lf 17248952497)) (node (node (lf 6493974569610265067656) (lf 1080959579020197934) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105016045559987) (lf 9298086860234290741312) (lf 105016045559987) (lf 105016045559987)) (lf 16577667287) (lf 2039929)) (node (node (lf 103914654638229) (lf 8265060158517142978576) (lf 103914654638229) (lf 103914654638229)) (lf 106115691405487) (lf 17114603743) (lf 17114816759)) (node (node (lf 860209) (lf 9150368773764572102686) (lf 860209) (lf 860209)) (lf 15638012101) (lf 15638241481) (lf 3260687)))) (node (node (node (node (lf 548871) (lf 3244331) (lf 548871) (lf 548871)) (node (lf 1342130966160048138) (lf 7084369473998944649260) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 44535388921869) (lf 110016824881924623630434348)) (node (node (lf 7527046286980976582794) (lf 3375473) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103916265447603) (lf 8264961099116549947444) (lf 103916265447603) (lf 103916265447603)) (lf 114912858317001) (lf 68727597867061)) (node (node (lf 10182836931263069331474) (lf 1080987066810892384) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 95509714830349899516968988) (lf 9371954905720602493000) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 12691900407449987383320) (lf 17114833147)) (node (node (lf 14966595743) (lf 1008893184392282136) (lf 14966595743) (lf 14966595743)) (lf 70922862567457) (lf 141302345490641) (lf 70926889525313))) (node (node (node (lf 10000343173) (lf 3162431) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877965025444) (lf 8855355984270085161004) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 130305886822541) (lf 9298240007367613317292)) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 9298122883533751631926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8855446076609906966672) (lf 16980549861)) (node (node (lf 14362787998) (lf 7084261372214724771856) (lf 14362787998) (lf 14362787998)) (node (lf 7084401006900703232156) (lf 9372063005305799114848) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 2056415) (lf 139105067245757)) (node (node (lf 53328528777233) (lf 1135012667535654936) (lf 53328528777233) (lf 53328528777233)) (lf 9445602264933595480224) (lf 942181) (lf 141304224751809))) (node (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 11879702701) (lf 7600896323561772761134) (lf 11879702701) (lf 11879702701)) (lf 1695947) (lf 1974385)) (node (node (lf 88520417992845) (lf 100066497314840) (lf 88520417992845) (lf 88520417992845)) (node (lf 8120639513) (lf 9372062984415078187066) (lf 8120639513) (lf 8120639513)) (lf 14832672917) (lf 113039213253971785714155574)) (node (node (lf 1286173) (lf 8264961079325340647440) (lf 1286173) (lf 1286173)) (node (lf 34638576148511) (lf 2097280) (lf 34638576148511) (lf 34638576148511)) (lf 2072797) (lf 9445872510601273245884)) (node (node (lf 8265006124671624773776) (lf 9297942725255005323292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14362984648) (lf 15906709733) (lf 3285391))) (node (node (node (lf 95117487743115) (lf 3318163) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289920815357227327506) (lf 9150503890549486485550) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 53331750395977) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850312) (lf 1008905283517022260) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001394393267) (lf 9371954901322555981888) (lf 138001394393267) (lf 138001394393267)) (lf 16577716439) (lf 70926621122649)) (node (node (lf 103914386137229) (lf 8855364976076177129488) (lf 103914386137229) (lf 103914386137229)) (lf 140200551866551) (lf 17114587343) (lf 17114587327)) (node (node (lf 1368201) (lf 8265006123018195828766) (lf 1368201) (lf 1368201)) (lf 14027399305) (lf 1117024664621449416) (lf 3522833)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 4094009357) (lf 8855274919476792344620) (lf 4094009357) (lf 4094009357)) (lf 59928551661581) (lf 132507057823949)) (node (node (lf 43431850270727) (lf 3195253) (lf 43431850270727) (lf 43431850270727)) (node (lf 103915996995733) (lf 9298023803242437673012) (lf 103915996995733) (lf 103915996995733)) (lf 132505178595529) (lf 13724918087124272316468)) (node (node (lf 10537312403) (lf 1144037461594194016) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472891) (lf 9150593979034708475980) (lf 139101174472891) (lf 139101174472891)) (lf 123709622509769) (lf 17114816755)) (node (node (lf 12819095695) (lf 1008900880973791256) (lf 12819095695) (lf 12819095695)) (lf 106115691421881) (lf 141302345474209) (lf 70926620958785))) (node (node (node (lf 13221666949) (lf 3326271) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8707854109071898132620) (lf 17114734799)) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819308727) (lf 9372062982216054931510) (lf 12819308727) (lf 12819308727)) (lf 1990867) (lf 2023543)) (node (node (lf 10330428900450345582600) (lf 7084324422609508073488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9298010295745849426076) (lf 1163278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1728667) (lf 141304224719037)) (node (node (lf 87046200935750735069642768) (lf 1008919572671741976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11953940561512800755778) (lf 13060808272824844976194) (lf 141303956119745))) (node (node (node (lf 909811796654784651) (lf 3211601) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12953460909) (lf 9297996778346138517550) (lf 12953460909) (lf 12953460909)) (lf 1695887) (lf 13577380161132188794928)) (node (node (lf 97317584773263) (lf 837764099630121004) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953526453) (lf 7600977398250670227520) (lf 12953526453) (lf 12953526453)) (lf 990910679371776148) (lf 140204444672215)) (node (node (lf 33537050976269) (lf 7527136352371890192400) (lf 33537050976269) (lf 33537050976269)) (lf 69823216672815) (lf 16980353181) (lf 14093889002893577470014)) (node (node (lf 1368227) (lf 7527172387765978988572) (lf 1368227) (lf 1368227)) (lf 1753294) (lf 15906676901) (lf 3195149))) (node (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 9298086850338686091310) (lf 133603213631667) (lf 133603213631667)) (lf 53331750395921) (lf 7986896947)) (node (node (lf 1220755) (lf 900822190994817082) (lf 1220755) (lf 1220755)) (node (lf 1126004373065261210) (lf 9298276011418640646208) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 66526963769431) (lf 141303956299993)) (node (node (lf 6936696433977169445004) (lf 9298167898639304491024) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551833775) (lf 53332690018385) (lf 70927023841377)) (node (node (lf 1351817) (lf 8265042151815214858270) (lf 1351817) (lf 1351817)) (lf 128107132035269) (lf 16846266603) (lf 3277077)))) (node (node (node (node (lf 1335435) (lf 3309875) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 7896071249239915102252) (lf 103915728511117) (lf 103915728511117)) (lf 112713566560397) (lf 139104127590573)) (node (node (lf 43433863667727) (lf 3342709) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 9372080995515052818484) (lf 103916265447573) (lf 103916265447573)) (lf 132505178579145) (lf 16980549875)) (node (node (lf 810733704834072708) (lf 1008885487810838544) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 139100906021037) (lf 8855446074954330406990) (lf 139100906021037) (lf 139100906021037)) (lf 136904298930377) (lf 9372081034555501134010)) (node (node (lf 1318945) (lf 819754091852234776) (lf 1318945) (lf 1318945)) (lf 141300197744801) (lf 9445746397716005191888) (lf 141304359002361))) (node (node (node (lf 9731907717) (lf 3178821) (lf 9731907717) (lf 9731907717)) (node (lf 11879702671) (lf 9372062976718496792620) (lf 11879702671) (lf 11879702671)) (lf 1504253957957607498) (lf 17114685615)) (node (node (lf 927837191354318991) (lf 3211649) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322675) (lf 9150449853951027707962) (lf 135802505322675) (lf 135802505322675)) (lf 14161584277) (lf 69827109511223)) (node (node (lf 10671595675) (lf 6862972500923845558288) (lf 10671595675) (lf 10671595675)) (node (lf 35738356244527) (lf 1540156) (lf 35738356244527) (lf 35738356244527)) (lf 1810525) (lf 139104664527069)) (node (node (lf 106113677910161) (lf 1080987063388209176) (lf 106113677910161) (lf 106113677910161)) (lf 11953940561512599404548) (lf 1990891) (lf 9482770506746634698944))) (node (node (node (lf 42334217707533) (lf 3342673) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174817457) (lf 8855301942174068244526) (lf 16174817457) (lf 16174817457)) (lf 62127843434573) (lf 16175177937)) (node (node (lf 97317584773261) (lf 837765199141748782) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638710399027) (lf 9371864829330008408128) (lf 34638710399027) (lf 34638710399027)) (lf 1098999269854576788) (lf 1144050661371822262)) (node (node (lf 103914654638235) (lf 9150449830861283524624) (lf 103914654638235) (lf 103914654638235)) (lf 96114251527134608856891422) (lf 8523604047) (lf 141304358985919)) (node (node (lf 8412526040113556504708) (lf 7084324430306089467934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12101532530700077006856) (lf 8121098345) (lf 3326221))) (node (node (node (lf 112710479126669) (lf 3260771) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 9298167915131978907694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 62127843385361) (lf 16443662515)) (node (node (lf 1269907) (lf 1008916278633300040) (lf 1269907) (lf 1269907)) (node (lf 33539064504349) (lf 8265060189303468556360) (lf 33539064504349) (lf 33539064504349)) (lf 53332287234073) (lf 9445854497302812360920)) (node (node (lf 8117414157133615890572) (lf 9372026932528314974224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9371810785588751548574) (lf 53332287299617) (lf 70927023808577)) (node (node (lf 1908913) (lf 7084333445201925619756) (lf 1908913) (lf 1908913)) (lf 13893214411) (lf 1941613) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 3959808045) (lf 9297942734051098345516) (lf 3959808045) (lf 3959808045)) (lf 15772246155) (lf 110016824881924623630630988)) (node (node (lf 6346382602072256233604) (lf 3309933) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325524299827) (lf 9298276001523035996206) (lf 64325524299827) (lf 64325524299827)) (lf 101553901350691461298487312) (lf 16309182643)) (node (node (lf 29138736029701) (lf 1117004865827602499) (lf 29138736029701) (lf 29138736029701)) (node (lf 95509714830349899919687724) (lf 8855446071655795523656) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 12691900407449987498008) (lf 9445854496202495295672)) (node (node (lf 105014166282395) (lf 1008892084880637976) (lf 105014166282395) (lf 105014166282395)) (lf 35738356260897) (lf 106390194929471084095471648) (lf 70926889590881))) (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 9371810775139363586092) (lf 130303739076749) (lf 130303739076749)) (lf 130306155323533) (lf 8855504637150434525356)) (node (node (lf 81605370723245044590043142) (lf 3277175) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9002857885867424759956) (lf 8265060179407863906358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 132505178546321) (lf 139104933028021)) (node (node (lf 12215107730) (lf 7526974222785304559632) (lf 12215107730) (lf 12215107730)) (node (lf 139100905971885) (lf 9150666047623862812768) (lf 139100905971885) (lf 139100905971885)) (lf 1810587) (lf 68727329366077)) (node (node (lf 53328528793625) (lf 1008908577555300376) (lf 53328528793625) (lf 53328528793625)) (lf 7121298999747529801888) (lf 9445746396616225063072) (lf 141304358904033))) (node (node (node (lf 106507) (lf 3342661) (lf 106507) (lf 106507)) (node (lf 4362477613) (lf 9297978763947629002798) (lf 4362477613) (lf 4362477613)) (lf 14027448463) (lf 131957100495022)) (node (node (lf 44532435656719) (lf 1080953530431176720) (lf 44532435656719) (lf 44532435656719)) (node (lf 16577388711) (lf 9150512904345811009594) (lf 16577388711) (lf 16577388711)) (lf 14564237461) (lf 113039213253971786519593014)) (node (node (lf 12550627475) (lf 9297942718657935556624) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956079) (lf 1933420) (lf 69823350956079) (lf 69823350956079)) (lf 16980386013) (lf 9445872513900345000124)) (node (node (lf 864779649745649808) (lf 6862972507520915324956) (lf 864779649745649808) (lf 864779649745649808)) (lf 15369609413) (lf 7852630117) (lf 3219847))) (node (node (node (lf 81000834017453136196747268) (lf 3277145) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11289920815357227335731) (lf 9371846805035894243374) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 62128917192783) (lf 16174948529)) (node (node (lf 7674566190327676371080) (lf 1116988376039227438) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105016045559963) (lf 8855446067257749012544) (lf 105016045559963) (lf 105016045559963)) (lf 1777879) (lf 70926621139061)) (node (node (lf 121506840682645) (lf 8855355968876922372112) (lf 121506840682645) (lf 121506840682645)) (lf 106115691372719) (lf 15101321375) (lf 17114816703)) (node (node (lf 860217) (lf 9297942726354516951070) (lf 860217) (lf 860217)) (lf 13490495625) (lf 16712081641) (lf 3293455)))) (node (node (node (node (lf 155659) (lf 3260715) (lf 155659) (lf 155659)) (node (lf 1342130966965354506) (lf 7896026213243641315372) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 59928820162629) (lf 110016824868412175078228012)) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 7896044232040197341236) (lf 101716973740181) (lf 101716973740181)) (lf 123709085573325) (lf 13724936103172250681444)) (node (node (lf 10182836929063844724740) (lf 1117015863829921888) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115557187765) (lf 9150548943038434689100) (lf 106115557187765) (lf 106115557187765)) (lf 15101272279) (lf 16980599027)) (node (node (lf 105014166282383) (lf 819749693805658136) (lf 105014166282383) (lf 105014166282383)) (lf 96718788228421268288241696) (lf 123710025113761) (lf 70926889394241))) (node (node (node (lf 10000375941) (lf 3211583) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 9150503889449974857772) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 130306960629901) (lf 17114734827)) (node (node (lf 113810124972175) (lf 3449251) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9371909859828724056118) (lf 1499191) (lf 1499191)) (lf 8855446076609906933904) (lf 16980549813)) (node (node (lf 117659959279762) (lf 8264852992934283558928) (lf 117659959279762) (lf 117659959279762)) (node (lf 9298023808194401697964) (lf 9372063014101892137072) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1826971) (lf 139105067180221)) (node (node (lf 35736342700049) (lf 1144019866924613656) (lf 35736342700049) (lf 35736342700049)) (lf 9445602264933327044768) (lf 876647) (lf 141304224686305))) (node (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 12953460911) (lf 8264979110216524578862) (lf 12953460911) (lf 12953460911)) (lf 13893197967) (lf 70926084186193)) (node (node (lf 97316511015053) (lf 102265520603160) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 7527172407557188288576) (lf 12416639157) (lf 12416639157)) (lf 16443482261) (lf 113039213249465437307715638)) (node (node (lf 18143888187405) (lf 7084387473004291375120) (lf 18143888187405) (lf 18143888187405)) (lf 34638576082975) (lf 1810589) (lf 2089087)) (node (node (lf 1008911880453079184) (lf 8264961085922410414108) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14362984648) (lf 15638241477) (lf 3318163))) (node (node (node (lf 112709673787531) (lf 3375457) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 9371864819434403758126) (lf 102816619602099) (lf 102816619602099)) (lf 62127843418185) (lf 1990771)) (node (node (lf 7674638256168252833928) (lf 1116991674574110772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855787295844221082) (lf 9150666030031676768320) (lf 855787295844221082) (lf 855787295844221082)) (lf 1827031) (lf 113643749955258445145505848)) (node (node (lf 121506572181645) (lf 9150512881256066826256) (lf 121506572181645) (lf 121506572181645)) (lf 105015911243935) (lf 14966972575) (lf 9445881521099733975230)) (node (node (lf 1908903) (lf 8855301933377975222302) (lf 1908903) (lf 1908903)) (lf 15638143177) (lf 1925227) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 7379562415175108132908) (lf 7315365933) (lf 7315365933)) (lf 130306155323595) (lf 132507057823917)) (node (node (lf 25840603766799) (lf 3228021) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460787) (lf 9371810779537410097204) (lf 134702859460787) (lf 134702859460787)) (lf 123709085573265) (lf 13724936101522781798452)) (node (node (lf 12147925139) (lf 1135043456478969976) (lf 12147925139) (lf 12147925139)) (node (lf 103916399665325) (lf 9150666036628746534988) (lf 103916399665325) (lf 103916399665325)) (lf 15101272265) (lf 17114816747)) (node (node (lf 14966579343) (lf 927837185984806936) (lf 14966579343) (lf 14966579343)) (lf 106115691421857) (lf 141302345441489) (lf 70926084087873))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (lf 8707854107422429315212) (lf 17114734767)) (node (node (lf 783713206245908618) (lf 3383707) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802505339063) (lf 7379562422871689527354) (lf 135802505339063) (lf 135802505339063)) (lf 1728659) (lf 69827109511283)) (node (node (lf 10330573028833030774792) (lf 7527046280379342618640) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 9298023808193998979228) (lf 1212436) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056395) (lf 141304224653533)) (node (node (lf 87046201075363972785569808) (lf 1080977167783411736) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 11953832472922519257092) (lf 1925349) (lf 9482770506747171700960))) (node (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 7527136368864564609070) (lf 11879686289) (lf 11879686289)) (lf 1712209) (lf 13577380161131920359472)) (node (node (lf 114909770817679) (lf 864785697394393132) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711622837) (lf 8265060184905422045248) (lf 16711622837) (lf 16711622837)) (lf 1098999269854691476) (lf 140204444672183)) (node (node (lf 85837127663781805736280084) (lf 7600923328666862616592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216607263) (lf 6510338127) (lf 14093889002893577273406)) (node (node (lf 1466531) (lf 9372062967922403770396) (lf 1466531) (lf 1466531)) (lf 1646665) (lf 16443547845) (lf 3244301))) (node (node (node (lf 95117487743109) (lf 3162467) (lf 95117487743109) (lf 95117487743109)) (node (lf 133602945163411) (lf 9150548926545760272430) (lf 133602945163411) (lf 133602945163411)) (lf 62127843418129) (lf 16577896691)) (node (node (lf 10403094675) (lf 1008908582051905594) (lf 10403094675) (lf 10403094675)) (node (lf 1126003273486450842) (lf 9372062987713613070400) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 53332287348761) (lf 141303956299961)) (node (node (lf 8117288054694580748428) (lf 9371954874934276915216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551833759) (lf 70925010329681) (lf 70927023841345)) (node (node (lf 1908901) (lf 9150593953745941037086) (lf 1908901) (lf 1908901)) (lf 114912455598217) (lf 15906726091) (lf 3293461)))) (node (node (node (node (lf 1335443) (lf 3326259) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 8265006130714777223212) (lf 130304812916909) (lf 130304812916909)) (lf 130306155323589) (lf 130307497500845)) (node (node (lf 81604190059559036492267526) (lf 3162487) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 7896044233139708969014) (lf 134702591025301) (lf 134702591025301)) (lf 114912724066449) (lf 139104664576181)) (node (node (lf 12282224787) (lf 1080943082922508304) (lf 12282224787) (lf 12282224787)) (node (lf 139100906021021) (lf 9150593980134220103758) (lf 139100906021021) (lf 139100906021021)) (lf 778333) (lf 2072701)) (node (node (lf 18144022470681) (lf 963869282075574296) (lf 18144022470681) (lf 18144022470681)) (lf 106115557105825) (lf 8302034753247350751392) (lf 141304359002353))) (node (node (node (lf 13490004101) (lf 3195205) (lf 13490004101) (lf 13490004101)) (node (lf 12819226791) (lf 9297969756748374245422) (lf 12819226791) (lf 12819226791)) (lf 12322848423588720623630) (lf 15772278959)) (node (node (lf 927837191354310794) (lf 3244417) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12282388647) (lf 9371810782835944980538) (lf 12282388647) (lf 12282388647)) (lf 16443400341) (lf 66528440148023)) (node (node (lf 10537361547) (lf 7084333429808762830864) (lf 10537361547) (lf 10537361547)) (node (lf 35738356244511) (lf 1556542) (lf 35738356244511) (lf 35738356244511)) (lf 6510321741) (lf 139104664527037)) (node (node (lf 123705863954577) (lf 1117015860944044056) (lf 123705863954577) (lf 123705863954577)) (lf 11953940561512800755716) (lf 1925283) (lf 9482770504547611443392))) (node (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686353) (lf 9150449847353957941294) (lf 16174686353) (lf 16174686353)) (lf 44535523155985) (lf 16175177905)) (node (node (lf 114909770817677) (lf 864786796906020910) (lf 114909770817677) (lf 114909770817677)) (node (lf 4228358203) (lf 8265069192104676802624) (lf 4228358203) (lf 4228358203)) (lf 1761367) (lf 1117028513516011702)) (node (node (lf 86322065875085) (lf 9298023783451228373008) (lf 86322065875085) (lf 86322065875085)) (lf 96114251527134608856825886) (lf 6375989279) (lf 17249067255)) (node (node (lf 12282355879) (lf 8855211861385427648542) (lf 12282355879) (lf 12282355879)) (lf 12101532535098593320968) (lf 7584161865) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061900174174208146) (lf 9371954891426951331886) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 62128917192721) (lf 16846348531)) (node (node (lf 1466515) (lf 1117002669690388552) (lf 1466515) (lf 1466515)) (node (lf 68723570810925) (lf 9150503904843137646664) (lf 68723570810925) (lf 68723570810925)) (lf 66526963769369) (lf 9445854497302812360888)) (node (node (lf 1302559) (lf 9372062961325334003728) (lf 1302559) (lf 1302559)) (lf 9371810785588751483038) (lf 70925010280481) (lf 70927023743073)) (node (node (lf 1515657) (lf 7527055302971760164908) (lf 1515657) (lf 1515657)) (lf 15772262603) (lf 68727060930637) (lf 3375389))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 90119) (lf 90119)) (node (lf 1342104577880981514) (lf 7084360466799689891884) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 1053955576194228362) (lf 110016824881924623630630956)) (node (node (lf 7526974222789667537028) (lf 3342701) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 9372062977818008420398) (lf 64324987412501) (lf 64324987412501)) (lf 101553901350691461298454544) (lf 9224480056519836713138)) (node (node (lf 83417800140907063963435012) (lf 1008919577168183374) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95509714830349899919622172) (lf 9150593976835685220424) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12691900403601495359512) (lf 8523849851)) (node (node (lf 10805829775) (lf 864777994168942616) (lf 10805829775) (lf 10805829775)) (lf 70922862583869) (lf 106390194929471083827036192) (lf 70926889590849))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884109) (lf 7600977387255553949740) (lf 130304812884109) (lf 130304812884109)) (lf 130306960629957) (lf 9298240007368015970476)) (node (node (lf 81605370723245044522893318) (lf 3309943) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002839869819446395028) (lf 8265105215404137693238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8855446076609906966728) (lf 16712114405)) (node (node (lf 14362591378) (lf 8264843985735028801552) (lf 14362591378) (lf 14362591378)) (node (lf 139100905971869) (lf 9372026976508780085344) (lf 139100905971869) (lf 139100905971869)) (lf 1827027) (lf 141304224768189)) (node (node (lf 18143888220177) (lf 927847081589604376) (lf 18143888220177) (lf 18143888220177)) (lf 9445602264933595545776) (lf 843877) (lf 141304224751857))) (node (node (node (lf 122891) (lf 3424585) (lf 122891) (lf 122891)) (node (lf 7583834161) (lf 7084387489496965791790) (lf 7583834161) (lf 7583834161)) (lf 14966989007) (lf 139654084542638)) (node (node (lf 44532435656717) (lf 1116982327450206224) (lf 44532435656717) (lf 44532435656717)) (node (lf 9076653869361651925158) (lf 9150593969139103825978) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443449493) (lf 113039213253971786519461942)) (node (node (lf 12550627467) (lf 9371729694952907980816) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956063) (lf 1998964) (lf 69823350956063) (lf 69823350956063)) (lf 15101304989) (lf 9445872513899808129212)) (node (node (lf 1008894837821505680) (lf 7084333436405832597532) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1026932878649892996) (lf 7315693637) (lf 3252619))) (node (node (node (lf 81000834017453136398098436) (lf 3293529) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11289920813158069854226) (lf 8265060175009817395246) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 53331750412305) (lf 141303419347153)) (node (node (lf 7674638247921714299016) (lf 1116988373153112110) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 138001528627387) (lf 9150593972437638709312) (lf 138001528627387) (lf 138001528627387)) (lf 16577650899) (lf 66528440393817)) (node (node (lf 103914654638221) (lf 9150503874056812068880) (lf 103914654638221) (lf 103914654638221)) (lf 105015911309487) (lf 14967038159) (lf 17114783967)) (node (node (lf 1450151) (lf 7896026205547059920926) (lf 1450151) (lf 1450151)) (lf 14564335817) (lf 16175145161) (lf 3375377)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 1342130966965370890) (lf 8264961094718503436332) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 44535388872717) (lf 110016824881924623227781164)) (node (node (lf 7527046286980976582788) (lf 3506545) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 8264979113515059462196) (lf 134702591025331) (lf 134702591025331)) (lf 114912858316945) (lf 112434676557187077582389300)) (node (node (lf 10182836931262867980292) (lf 1117015860944044099) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557187757) (lf 9371909871923351961676) (lf 106115557187757) (lf 106115557187757)) (lf 14564384969) (lf 16980599019)) (node (node (lf 10671579279) (lf 864785690750451736) (lf 10671579279) (lf 10671579279)) (lf 96718788228421268288176160) (lf 141302345474257) (lf 70926621089889))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965025420) (lf 9371864818334892130348) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8707854109071898132676) (lf 16175161551)) (node (node (lf 113811198713999) (lf 3187075) (lf 113811198713999) (lf 113811198713999)) (node (lf 65425170161715) (lf 9150593966940080570422) (lf 65425170161715) (lf 65425170161715)) (lf 8855446076609772716176) (lf 16443547829)) (node (node (lf 48930482233365) (lf 9150296708473952649232) (lf 48930482233365) (lf 48930482233365)) (node (lf 9298023808194401697948) (lf 9372081032898448162936) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1728715) (lf 141304224719085)) (node (node (lf 53328528744465) (lf 1117004865827602456) (lf 53328528744465) (lf 53328528744465)) (lf 565315) (lf 942183) (lf 141303956250849))) (node (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 8855274920576303972398) (lf 11879702673) (lf 11879702673)) (lf 1827023) (lf 13577380161132188991568)) (node (node (lf 114908697059469) (lf 123156241842200) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526455) (lf 8265042170506912530496) (lf 12953526455) (lf 12953526455)) (lf 16443285653) (lf 140204444672243)) (node (node (lf 33537319477269) (lf 8264979093723850162192) (lf 33537319477269) (lf 33537319477269)) (lf 69823216705583) (lf 16980353229) (lf 70927023792191)) (node (node (lf 1008911880453062800) (lf 9150404801462079504412) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1687752) (lf 16443613413) (lf 3350935))) (node (node (node (lf 112710479093899) (lf 3440993) (lf 112710479093899) (lf 112710479093899)) (node (lf 133602945179827) (lf 8265069182209072152622) (lf 133602945179827) (lf 133602945179827)) (lf 44535388905489) (lf 7986913395)) (node (node (lf 1204243) (lf 837769597188259894) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261234) (lf 9298239982621621616704) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 2023639) (lf 141303956300021)) (node (node (lf 121508719730837) (lf 8855446040869469945872) (lf 121508719730837) (lf 121508719730837)) (lf 140200551866543) (lf 17114587295) (lf 2105473)) (node (node (lf 1450149) (lf 9298023791147809767454) (lf 1450149) (lf 1450149)) (lf 14564270217) (lf 893035) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 7527136367765052981292) (lf 7315234829) (lf 7315234829)) (lf 114912724082829) (lf 139104396091597)) (node (node (lf 43432789811215) (lf 3277173) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517816152213) (lf 7527172400960118521908) (lf 99517816152213) (lf 99517816152213)) (lf 132505178595473) (lf 13724936103172250566708)) (node (node (lf 10537312389) (lf 702640708586242064) (lf 10537312389) (lf 10537312389)) (node (lf 139100906021045) (lf 9298239989218691383372) (lf 139100906021045) (lf 139100906021045)) (lf 16711950553) (lf 17114816699)) (node (node (lf 14966841503) (lf 1008901980485435416) (lf 14966841503) (lf 14966841503)) (lf 141300197744829) (lf 141302345441441) (lf 116061638510497148659695680))) (node (node (node (lf 1677860873) (lf 3375425) (lf 1677860873) (lf 1677860873)) (node (lf 4228243471) (lf 9371954890327439704108) (lf 4228243471) (lf 4228243471)) (lf 8707854109071898083468) (lf 16174932143)) (node (node (lf 927828394321764490) (lf 3506559) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577405111) (lf 7527136375461634375738) (lf 16577405111) (lf 16577405111)) (lf 14564352149) (lf 69827109511271)) (node (node (lf 2080612379) (lf 8264916043329066860560) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 1310752) (lf 1564735) (lf 1564735)) (lf 2056347) (lf 141304224653501)) (node (node (lf 88521357631633) (lf 1135020364117164056) (lf 88521357631633) (lf 88521357631633)) (lf 97926681079912863791333380) (lf 1990885) (lf 9482770506747171700928))) (node (node (node (lf 24740957921293) (lf 3260753) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 7600923345159537033262) (lf 16174686381) (lf 16174686381)) (lf 44535523156041) (lf 16175177961)) (node (node (lf 114910844559503) (lf 864785690951942188) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711688377) (lf 8855355995265201438784) (lf 16711688377) (lf 16711688377)) (lf 1098997070428668052) (lf 140204310421687)) (node (node (lf 88521223397525) (lf 8265006115321614434320) (lf 88521223397525) (lf 88521223397525)) (lf 96111964126363120197550110) (lf 6376054863) (lf 14093889002893308837950)) (node (node (lf 12148121765) (lf 9372080982320913285148) (lf 12148121765) (lf 12148121765)) (lf 48933703852101) (lf 15369543845) (lf 3260685))) (node (node (node (lf 112709673787525) (lf 3195235) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213598867) (lf 8855446057362144362542) (lf 133603213598867) (lf 133603213598867)) (lf 62128917192777) (lf 16846332147)) (node (node (lf 12013707411) (lf 1008911880586788928) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 9372081002112122585152) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 48934106505241) (lf 141303956283625)) (node (node (lf 8117414157133615939724) (lf 9150666003643397701648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551768223) (lf 70925010313297) (lf 70927023808625)) (node (node (lf 1515697) (lf 9372062969021915398174) (lf 1515697) (lf 1515697)) (lf 8560262142083443753096) (lf 2056427) (lf 3326229)))) (node (node (node (node (lf 89070240874628) (lf 3178813) (lf 89070240874628) (lf 89070240874628)) (node (lf 130304007577741) (lf 8855301941074556616748) (lf 130304007577741) (lf 130304007577741)) (lf 114912724033677) (lf 139104127393965)) (node (node (lf 81605370651179753903570950) (lf 3211639) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915996881045) (lf 7896071254737473241142) (lf 103915996881045) (lf 103915996881045)) (lf 132505178579089) (lf 16443662517)) (node (node (lf 14429708435) (lf 1116971880478343184) (lf 14429708435) (lf 14429708435)) (node (lf 139101174472885) (lf 9150666037728258162766) (lf 139101174472885) (lf 139101174472885)) (lf 1827037) (lf 70926889558125)) (node (node (lf 35736342749213) (lf 918834384642424856) (lf 35736342749213) (lf 35736342749213)) (lf 141300197728433) (lf 9445746397716005191840) (lf 141304359002337))) (node (node (node (lf 13490069641) (lf 3227973) (lf 13490069641) (lf 13490069641)) (node (lf 11745419407) (lf 7896026214343152943150) (lf 11745419407) (lf 11745419407)) (lf 1504253957890457614) (lf 17114456239)) (node (node (lf 1187857) (lf 783715955024183312) (lf 1187857) (lf 1187857)) (node (lf 16577388723) (lf 8265042167208377647162) (lf 16577388723) (lf 16577388723)) (lf 16443482329) (lf 69826975162455)) (node (node (lf 12550643867) (lf 8264925050528321617936) (lf 12550643867) (lf 12550643867)) (node (lf 69823350956091) (lf 1605700) (lf 69823350956091) (lf 69823350956091)) (lf 8389402717) (lf 139104127525053)) (node (node (lf 123708011454623) (lf 1135043453861691416) (lf 123708011454623) (lf 123708011454623)) (lf 13758963909) (lf 1990819) (lf 9482761497348356702400))) (node (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855301943827497320592) (lf 9298023799943902789678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53331750412361) (lf 17248952553)) (node (node (lf 114910844559501) (lf 918829992434565166) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094124083) (lf 8855365002464456196160) (lf 4094124083) (lf 4094124083)) (lf 1540295950055702615) (lf 1144050661371592886)) (node (node (lf 103914386186389) (lf 9371810759746200797200) (lf 103914386186389) (lf 103914386186389)) (lf 96114251527134608588390430) (lf 15101321431) (lf 141304358953151)) (node (node (lf 100067236438178) (lf 7084333437505344225310) (lf 100067236438178) (lf 100067236438178)) (lf 14027399365) (lf 8121032777) (lf 3211535))) (node (node (node (lf 95118293049477) (lf 3195245) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929061901273685835922) (lf 9150666020136072118318) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 101553901350691461298487368) (lf 16577880275)) (node (node (lf 1728659) (lf 1008918477656555596) (lf 1728659) (lf 1728659)) (node (lf 68723570810909) (lf 9298077857433082495048) (lf 68723570810909) (lf 68723570810909)) (lf 66526426767385) (lf 9445854497302812229816)) (node (node (lf 34636831121423) (lf 774704900767711256) (lf 34636831121423) (lf 34636831121423)) (lf 9371810785588483047582) (lf 70925010214945) (lf 70927023743041)) (node (node (lf 1908921) (lf 7600842279266732589100) (lf 1908921) (lf 1908921)) (lf 13758980235) (lf 68727060930605) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p486078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc20686430c96120c30480bf018a08545e1808a98f7178c63cc44307ed148622285b50c91111622283d3088a00c42f185b5002600b401484b10a1e134c1fb854d0116129432244db86662cea222c3c900622cfc2e183af00420f541dc883b0f8615ac21c802d0062136c1f384450a42149429984d289b71f745a084db08a6004c05f808b0ad610e45998521018a056459b44db8872114c26d8b3297872cdc0b38b3a8a431d3441587dd002a004c59981270252136c0be82ad06ea02fc59e8199011608dc1b0816705ba2cea26dc015024e04a40be83751786028a26bc4db0a42135a5f9c4b10a1e135a0b5c4b517e61362046c021004e02340b58b348c57178c2f386248ba300c42e883c682f72cec1138b3081d303a40fc80e482e705ec29281728c4f18ac2da8626871b005400c808483c30e340f0838e98ef012400f4279857209e263ac6610c8130862e38413184131ce2b78569025531c61fd856b0a7131be33d86b094e31dec596878116491dee3c9877b164d02560be80bb166602544a0809b12d5025604b809514e131b628a84910b3531ae0468b3098d3204c457881e98cf16a4632c045041907560ea867b0b81305e40387c3182d318e3e1881304d131863e7881c98bf074c2e04c5d8a02316e41e8c5991622182267c3d7099d0e5e1cb8b3c98af1a0441d4c5591462252616c819042e30b2629cc450d2531463e587e2985f30bc135441b88362cc25e8cbd11025313e3e388950d19313640987c311221a4a408c7cf1021312e2e7873d05421ac2624c563180d058e1d08163039130360ea8b389777303459c415d82ba2cc237fcb3d17762ce237dc6fb03fe1bfa620c8510502310205bc0b71665311e3468c459082222444b40f781ee2ce2621c1eb07ee0f42294c5430b3614a42194c4184ce1a063e1881285771a0415d4c3f8f9e226a0c2c185166d30f632c85f10c8530ee44e88af107530e64518816986f05ac5984c358fc622244184c33800630c62f7821504192fa65f4889c91071f2c44144cf899e2cfa617cc29041930b61068c2b8f962032614c8171146202a5b3c5c510fa22445b3868e89d72ccc275845107a5309e0b18b3696f707545bd4c2585be0832611c2d90419308610b8608983f17bc60ec2170419306660c832e9837192c2b8848898330cb40a5821100c5305e41d83b2982b19d437786da98271c941428694982306141728be2981f2fcc22783d2852703dc0ea829304fa0ba41758538981b01245be4c0b846e029a604c45307a5032e0658b32980f150c2cd4c058e46300e10a860c980317241d94bff8cde1b9c3614ba18cde2e82442c8850f7721ac3ec47378e6e0e843dd4bfd8bde000c105860917f7201c457887c90cf15e423fc64d08fd1f363e68866898b131459f4bd389c62f4a5d1cba30c112fe63dd8b4a97ef1ef45a54bf59112215a5f9c0f901ea14e25bec1d516f9196e32d8b448de31bc45a14bf1915e1f725f7c5a70d251d865a5876116792fb62e88b4487c30f845f5c4e507a12fa63e188910d192f9e25d8bde97cb2cec1498b3897c7012c0ae814897c3106c0268406979f2f3c1074bdf8bee17e4265853887bf0f7c1e74bdd8d022ce25edc5c50c092f663308b408c0b182430282110e3a0cd25e7c2df16752ea616f8ba88dc319b43388bce85770aec3704bcf979e2d1a5ebc6e116912ea60028ba897ab036c12b808497a70f841e845d78b9a175c1014bd1915e22425d4c67117512f3e2ea85c0979b0a041334bcb87be2d025acc5c516b1125e24b8b409793181c5d1c5c517452f1e2f785b2978b000c1088227041a17bc5a24bc3846e2cf243bc7c510ee16ca5e0c6eb0d192efe002867304d52ef645888148857174421585f10c4a023431486590996133c00d87450e1a17025ddc0f703aa0a4c17182788233046459a4bb9841a2ede3e88bb5915e201a5d9cbb3101d2e5616f8b94976702843f2c7cd0fc92ec6142828316e32dc45a34baf81e20a0c16d8268975b011c0534bab85b609925d4c28504d12e9e12a80e6974b22c43ef4ba3899e2d1a5d0c6e70d912e7e2bc86e90a012e76458880882230b7c134410b82220014085439b87362cda379c6f316912e6e2f886590c452e660be809e963f09740734ae1963e2b8458e879115b92b863c7879515c12c7e58f8b1b0f262b7a5cbc27916712e56109820c86ff0dfc59e45978b2e2cda5c9c7bb0a361eda5c8c0c301412e3e2158b30971b16a41088227041a01145984b8b870e1c841824b8985c209aa5c3c3d5087213741e64b85804a2db42098b83908a01943edc7cf0fb52e06224865b0c892dfe0a6810896fb03dc00f46678cce2d125bdc6810b812de638e860c96ef19d42e785c08d9714345a146c78d8e16bc3654b758e3a1a3434885c505122dce5a2873716752dc62678b34806700cc59a4b6f88a60f3a5b6c025075e104c2e383b696d70f845a14b698b4e16b43064b678b5616c43064b65853203dc13d4b638cde03bc07e80f316722cd414382af04cd2d861d785c916bf103c1d940cf819e12aa5aec28505122ce459a81d501ee00b400f4b5b878e00cc26a4b598ce216ca5abc3d507be0ee459f4b55888a02e25a9c3af07652d461c2817f06b92d3e06a8187016d019e10c815300c7018c0018066814b05fc051c0a3000e02925a6c0cf1661) (q (ReplayFast.packedGroup 6 0xf1e1e38b3e8ceb2d1c33a8b48857f0afc5a44b8197ba2d223b4cb490ed22cf2161cb3d05862d22378cb470de22d22271c4e316850ba659d82e916710a2e59d828b16710ac61588b3885c72cec59c82e316792d765f28b3481ef03dc59a46218c422d12313c627168918963128b44895712ac5a040cf96662cc40678b40895312a45a043bf877e2cfa246c48d1681123e2478b408917122c5a0449f893e2d02214cb3f08522cc2213cb3f084e2d1220dc41b167d106659f84191689107659f8b41083a2d12038c0711661184e3098b44885b2cc42168b4488432d142108b40882b2d0420a8b448c3b18745a243c5878a2cfa30cc6191689127624e8b40886701542fd8455086510de1d880550bf6115421b407780ee2cc220bcb31082e2d02217c5fb076211542174425968a2cc42128b4096032cfc5c78b44883f2cfc5a0841f1661126e24d8b40893312645a042338bf6015417c8232846317ec02a82f9046108be02a85fb05f208ba57fcbed167d00ce0198b3e8bab2d1c2ea8b3e898b2cd42628b4295fb2d145998b81168109f633d8017002a0b6416e827d052a2cea559c5bb096618a42a584d8952f08d405ac0b5166528f607882870f9e1f0e3e1810e8fef0b3415547cf81e219c4143826689c7138c5a446ab8f9e1fda03ac0750d560f423dac281050e09ea355c6ab0062173c01684e509ad1aae3da84430d550afe15f8b388fdb0dd43b6853703311f2e3008a328f8f011c10747c38d021fb235ac047041509ee13d8b388d5701d40188b3f16821aac1eb86af97d62d0a355c0310f6a1f140108b3f168a2d042068075005a0f44258850d15f61f1c35a84e51686135c269857b0af21aac357854d166e2d2c57f8a9713a60bfc59d83a10c661efa35acb3f081a1f1c57e850d09620ebc2e183bb10761f0c43a8b010f96138c5a486b70d6a2f1a3e5cafb16022bf43bc8b4b1686135c269857b0d561abc2a68b3715fe1ee454b89d307420bfc59d47c78d4e144426b450d8a8212c428684d28f8b15241fd842e8f6b01d41e7447f881a11fa36dcc151691198639182150c1d0cd619a8b3a8c2317bc60244ef85820acc10142cf8ce203c4143869517a209a2113c6db1691020e2f086ab0c22176203fc5ef0c1101d62e185b700622cfc1d7802d166a00a40108017002a0f542f183b9107a1f144308bcf059e01d4041807f044e13742878bf3079232045a183f70d5e31d4255851f0a4619845a584ef16921ba4283812f166e071c091818904f62cf43b68b390e9e0abc55946dd89de2d2236cc6d91691186e28a849107ed185636e8b48844f0b3c018802d179e2cfc2e183af00420f541dc88410f96225c2f185b70052004c1e98c790a2a185431f86370db22d243e38b450b9e089c30d8b4716761ed43378b5d16961b9434947c787a6185411a8031059e084459f85c3075e00841ea83b910761f0c4038a3c8c2b00c41e982cf04222cfc2e183af00420f541dc883b0f86201c30a8b450f8e28f62f7820b08a6011c5994615805200c42f183d318f21454167807f00ea00b459f85c3075e00841ea83b910761f0c2da80150b9e1854321856b08a631fc292853309b11f1e01883d3059e084459f85c3075e00841ea83b9107e1f1c44085c30b6a2cfc22185ef1682103422986091666192c326823713971d843214999933228f408189ca866717bc10442cf806200b41998549059e122c1e98c818962143c26947bd84fa2ce2167c333010201dc2a48031005a2f3c59f85c3075e00841ea83b910821f2c44b883b0f86178c014801507ee1ef41e4851507f610bc2e786130c322d1c26c85270a660b3c290845318ff1d344158b330252049c156837502fa066459e81cf046e0e0c1af45218b6a190a167c5c30b6e00b459a802f0052005c00a80130c7e1b643da8b49169619bc372869305020a1c5ae8b39167609ec19a81dd049a0b3c1014333806200b45e785e30052148419987bc979f146435384d68f7b0fdc28783d2866700c4016852106662fcc1e9444582fa049a199c5cf168a31fc018802d0a4231d42228235167e170c1d7802107aa0ee441d87c3100e17bc19982d9041e011c5998635019d0cce2e78b450bde1abc3558031005a178c2908c75088a08d459f85c3075e00841ea83b910761f0c40385b7002e005413e8b3907a600b401884b10a1e1ef426980cf0a9a2ccc1998047179d31fe0148031005a178c2908c75167e170c1d7802107aa0ee441e87c510c22cd41e984dd0a1e2fcc3de8b4307ee1aac25587b501ba2d2c59b857d18f704bc2814c758a82145426984b107a52f0e63a8b4a8f7b00b40188029002612c428784d307ee1534252808a86db0db459e436386c62cf2290c02900620f2421c8445046a2cfc2e183af00420f541dc883b0f8620ac3ee8015002618fc31b8c7b0a42146428a8b4908862d042298b330252049c15681dd02fa0dc40518b3d048602fc062824d01162cdc3de816716962cec3a782dd06c114861e485b718f6146436c44458a42114c0148031005a2cfc2e183af00420f541dc85b5088a148463d83e71682178c1e485b70a321b645a4843910821f2c44b883f0f8e220441e87c510a62cd40178015166604a45e18b450b9e2d1c3378c3d0c862d2c32e86e50d260a1c63ecb3905620af41014bc38b6a004c2e18031167e) (ReplayFast.packedGroup 6 0x2ce233dcb470cf62ce213ac275167109de13b8b388caf195c5a246178c2e2d12335c76f08aa17ec335449389262d02350c6a1168d173e5a385cf1689172e2e58b448ba7174c5a245cd8b9a2cfa043c08716612f2e59a8c37167501ee03d8b3088472d042118b3080e701cc598408181022cc2016cb35005a2cc2018cb3f00622cc2024cb3300922cc2331c6631695197632e8b44888311045a0465b8cb62d02272c4e516850f961f28b3e87df0fbc5a143eb87d62d025abcb5716812dae5b58b3e87cf2f2c59f42f596860f9c5a0426184c20be417a42ef84c20be419b82ee80a70154048805287e72cfc1f98b4087e32d0c5a083f1167d2d565998b55168108b602a85fb04591d063b785fb0d121d023a1c76f05f21a242fd87428beb17d45a245f38be62d122f8c5f116892e3659d8b8d16890c861908b3a861f0c3c59d43ad8ede066c19b83ac8f631ec45a547b38f662d2a18fc31f16750c361868b3a874f1dbc19b82f9074d06fe0df8b3687272cec1c98b3c86270c4c59d43a583360cdc17c83a487531dbc0cd833705f20ea21d5c76f066e0be40cd83aa86470c8c59d41c383862cda1cacb3b166e0e5459e431186222cea3d5c7ab169507260e48b36839b073459b41cb83962cda0e7c1cf166d071e0e38b36895f12bc5a044a7894e2d023dfc7bf16951d765a5875d16911ce65a5873916751cd65a287351695197e32f8b4a8f431e845a545979696165c5a147a78f4e2d2a1d0cb4b166e0e8459d46ef96962d243778b468e5f2d2c5a2872f168d1be65a58b430df22d1a398cb4b0e622d1a3afcb3d16961d7c5a446f396961bcc5a14659969619645a2439b96960e6c59e439796960e5c59d4b7396e62d2a333cb4b0cce2d025eccbd9169516565a58b430b2a2d021bcc379167902f605e8b328ecf1d9c5a44197832e2cf20c5c18b166d06560ca8b328ed71dac59e458d966e16345a04447888e2d022c5cb4b0b162d023a5c76f0d120be42fd874a8e8f1dbc2fd82f90e8d135627881010d1213523a4c5fb05f21a243a44435876201542fd843488630ec402a8455086107060e08b36815702ac59941bb83762cda071c09100aa066c07140eb8336115404880ea81db015422a819b01d903a60cd805508aa024407440e58122115402a819b01c9039e048845500aa039a58fc09100aa115458f4495892a2d0206ccb3701b22cc2068cb3701a22cca03ec07d166101ae0358b30894b12945a040dd966e2d0406e8b30969b2ccc5a68b4080db01b459840a981522cca5c9cb4b17262d0a1bdc37b16790e061c08b3c82ef015417c819b02ed0bce17c833705e50bde19b826105ed0bb6130833705f20bb20bcc10100aa0be40bc46878d660984344868685e30cdc17c826105e102ce0598b32815b02b459940b181622cca057c0af1665110e2218b4088a7114c599445188a22cca05cc0b9166509fe13f8b3886fb0df459e40bb81762cca28cc51916851a8e3518b4689732d1c25c8b3e89a713c41d8810109a51a6e34d8b468d4f1a9c5a344bf968e12fc5a144c9968e132459f44cd966a13345a344cb966a132c59f44d789e21a241d8810109ad12f659a84bd168d12ee59a84bb167d12de59a84b71685130659a84c116851366080868907621362268c689076213c426843c387862cfa263cb35168e131c5a146ad8d5a2d1a1e0c3c1167d130e5a38b4309862cfa36fc6df16911b463688b488dab1b545a446d78dae2d2215bc2b716910dd61ba8b3c858f1acc19b8261058d09b61368b3886d70dac59e427384e62ce215acb49056a2cf2159c2b316790ae659e82b916710da61b48b3c86e30dc459e436786ce2cf21b9c37316790d961b28b3c8f6f1edc5a54b7596ea2d2a5b7cb6f1665063659e8b37031a2cca226c44d1665090659e824116651126599844916810a9e080868904c20a9a152c26105f21a2408082a48453015417c822887472d2c1d18b368cd32d2c3348b4087332cdc1cc8b3c873b2cec1ce8b36847708ec59940d3966e034c599423984722cf2332c6651681036e59b80db1661038659b80e11681035e5a080d71665033659880cd16650e7e5a5839f1675037e59880df1681046e08d8b348f731ee45a546b18d622d1a5cdcb4b17362d12198c33116750cbe1978b3a865b0cb459d46238c462d12314c6291689187e30f8b44974f024422a8055174d01e603c8b3084372cec10d8b3084472cec1118b44843b2d1410e8b3a843f2d1410f8b3084432cec1108b30844b2cc41128b4482f705ec5a2422b8bf60be4115469f8d3e2d1a34ec69d168d0a4659c829116750a5e59c829716690a6659c8b3505322d1a14acb3b168e0a5459c426f84de2ce2146cb35051a2ce2151c2610d120be415142a984c2040417c868905511aa63548b46862f0c5c59d4325864a2cea193c32716750aae17c81010d120aaa150cb4716760a8459a429b966a0a6c59d429f96760a7c59a4315862a2cea08ac115166909c61388b38830b061459e4161966e2cd40b08b3081972cdc0658b30836f06dc59b416796762cc40b38b36971f2cec6138b348b232d042c88b368b332d2c59b85991681035659b8b3301aa2d025a7cb3716662d3c5a0470189e21a2435987008bb31a242fd83b10bb10fde27883b108aa0fda5b8cb71167d2d6e59f868909e22d6a256c4ad1681))) (q (ReplayFast.packedGroup 6 0x1c1c37688ab116a22cc3a8419d86a624cc07480af007e00ec46a807b00da270c00f819d179e276a1a9c8d5034e06840d780c5018e270c4ed8a1d0092151c2b28bf30b42145450a846f08f6118c50b8a1f143202043d280b3003e28944fd8193023a0d4c50540af967a02bc50e81a50352276c4e180ad143211642328a17143e209403d40af967a23541a6825d01da2cec50b80af1432115c50a8515025e0d56079802d166502be1a68561015a02bc4ed89fb033a270c2a385a10ede1e941aa8a249677150c03d8bf3138614540ce8a1513b602b450c87ed970e2cea1a6ca1f168e150c5f98515142a118450c8561015a0fec05785a113b627ec3f6819d069a270c508807b027e05d421884c497e704bc2ce80f317db157c2b28126968f287c50b8b3f08b611b42a28a19142a15845f94b3d81d203ac12e824f143e27ec5a38a1d167a15945f68a17167e11b42a28a1517e7167428a4bed8aca03a446a854300ee01b42ce801f0a2a2f3e08f83d0968f06a423889c300f6285a5a2c2f514292cfe50f8a17144617f43134b3d93b605fc0ce809b138628642a385610b421fb259dc6cb14352ce63a58b8e966313d44c74ab385fe0cd2421c4fb131d209612e80ec8d731e943d78a250d7228823fbc86b10851dbe4ed8561033a1fb44e18a1f0a8e1e943d7859d144a2884365876f14351fb62b0898f13b606744e185470b3a06843258761144a1fb42368a150a26146c50d876f14411fb63b089c31266285c03d83fb086603a403184310be202bc3eb8aff0c460df4444871d16e60b6441283068edf1ae4161812a8d6713d450d4689881e2bfa1d8c4e502510be60c4812484fb2d1c13e8b3882031a245a2810107622aca0cdc2f90d1204043fb407580ea2cc2048c76f03361acc04887ec84f32cf413c8b3881070ec4041462b8c562d122e8cb3f166217445a2408d9676023459844ef89de2cf20b5c689076205aa30dc3b10c352cce5998c7716611f165a38c6f167117ee3b78c6c871b0e3459844558bf611541d887c48a1b04041d8850c978704041d88c8097471a2408083b117e52dee08083b1179d2d065e18b409697306459d4b35967e2e8c59a41d5967207545a34b4996722dec5a44b37981e2cd236dcb470db62d2a0b1cb3716962cd40b18b3a85272cd459d829316712eee5a28c3d169514a65998b3517762cc2278cc09166513ae2758b4880ab13c402a85fb08aa1dbc2944beb8ede13c422a8c4897cf13c43b78455180d2f9659b8b3b167a2cc46088b3485772d2459e82bb16712f8e59a8b3b168e312c5a24be188aa13c41d88c42899f2cd42678b4696872cd45f18b3087c32d0c1f08b3e97bf2cfc5f08b308e6f2d2c59d8b450e6e2cda5eecb3f17be2cd25edcb3517ce2cfa5e4cb3517922cfa5becb3516fa2ce25eacb3717aa2cc25d8cbb1167d2f4e5a18b4917a62cfa2ebc5d7167d1b863708b3e88572cd45a28b3f16620be421546058c0a2cea5e2cbdb16751bfe59d86ff16691db65988bc516750f7e5a083df167d1696278819b0ede11542d241b983722cda0dec1bd166d062659b81891679064e59e81931665061e59b8187166516863b78455033616822cdc4f10ede11542cd459f8ede066c278859e8b47066c278876f08aa168a19bc76f0d660cdc3b6459d89e2066c22a859c8b1f2d042c78b4a8b272d2c2c98b36838b071459b47a58f4a2d2a3cfc79f1695063e0c78b328323064459e418383062cda3adcb4b0eb62cf23acc75916951d8e3b18b488ecb1d9459e404b80962cc2028c0511665013e0278b32809b013459842eb96760bac59c42e5967a0b9459d42e7967a0b9c59d437786ee2cf21b7c36f16791b4e3698b488a27144c5a144e189c22d0a273c4e716911c1627886890ede1c1237ec76f0d661a2437e47038ede1acc27887028f471e8c5a547a98f522d2a3d7c7af16951bee27886890d661dbc37d46cf8d9e2d2228bc5171685146e28d8b428a2314445a14b6596722cd45b28b468cef19dc5a346798cf22d1a352c6a5168d1a6634c8b468deb2d2437a8b4a853b2cd414e8b46851f2d1c1478b38805f00bc5984035806a2cfa121c3370122090a0b2cb3502ca2cda0accb3702b22cc20abcb3702ae2cd20aec15d1669057e59a815f167505b659a816d1661056e59d815b166d0c6618c8b3a82d32cec0b48b3682e32cec0b88b3082df2cd40b78b3a822f045c59a406f80de2cc2034c06916611e6e3cd8b4a8f5b1eb45a5479d8f3a2d2a393cb3b0e4e2d2a3a2c76f0d120be43a2472b96761cac5a34729968e1ca45a2473b968a1cec5a3431d863a2cea399cb3b16961ccc5a3473f96761cfc5a2432986522cea39ecb3b168a1cf45a3472d96761cb45a2431b86362cea047c08f1661022e0458b30810b0214598408981122cc2089c113166903d607a8b3481f303e459a40f381e62cd207ec0fd16710cae1958b3a8333066c0488337033105d60808055033605d20b9c10100aa0be40cd8172857b0af459c42c185822cf2162c2c5169108fe11f8b32847b08f459e46f796961bdc5a3402980522cc2015c02b16690fa61f48b4087c70f8c59f449189222d0228ac5151685143e2878b428947128c5a043ed87da2d0a250c4a116810fd65a083f5167d2dde5a28b4716ee2d2233fc67f169119f633e8b488d071a0c59c46858d0a) (q (ReplayFast.packedGroup 6 0xf6c28a807708be02be079801e810305ac0398a1d131e02bc1ec81bd01020d3422f855887b306040398a1d02d6150c03f898f01062f0c0e0c45f0a2906061e7811507a105ae03f816b142a0f5c2ae83d082d701fc50b840f00e628744c780af02d628641e9845b08ba144c50f89330bce03641fb416b80e6287421b851480e7263c28b85dd126601cc0b5898e80ff263c03f8181143a145c359418180fe263c205893303020f6450d81150101060603f898f142e060450a84f708ae286c08a8a1883030604018898f015e01fc2058933038231ac2a0804b009a285c0de89db0196235421b8a1907a6116c04d855f143e27ec31884b10782166c29c85c10f5e19dc33e86e71441102e2058a1708ba10dc50c440b87b2286c08a842f14310f6627b840a80ff263c05784c300fe28741ec859680ff15744c785dd126601fc039ca1707a611ac0398a1480ff01fc21f45dd88e6119c50b807f143115763658a1d0a2f045450c845908ce285c0408932869b14541e741818302285c1a6843f877e0f3a217c46308170efc50a4181869a28644c780af08ba116c22b840b1266287c50a803f163e11744998459143a07044e181bd13b604de09b855d03021ffc41c884f087d0d3608a842f142e104457f8517086e01cc49984730699145e50b898f015e28541e3846f08d600544998a1d037a049a217c1151436263c057807f143a0efc50a84f70b2e130c1ecc51714421b945e94083931e020c2078a1707b201fc1fd8a1d0a8610c21ecc40f142e24cc06180af1432119c50e854308620ffc0c380b6810724cc4c780af005a0584042808f039e07141c6804907fe15042b2811b085e020c50c846308d2285450f851517ce1962041c5650a82045450d85f107a214542fd84f907b228842f487a30d520b5430d86430e0213440fc81eb048612cc1b88bd680e7285c21b85dd143e145450e8519144201cc262840d0c6619643bc8a2480e710dc50b85dd143e263c05780830986103c20685cf00e6281c356862f0c5101ce46a81031386059c0348073050603f400f4083931e02bc08a8083140e040c14389c3036e040607e8126810710dc50b8515143a2354041810116d5184e61f86948203103408081d98be21702041c4370a32288450b85dd143e0f040ec840d0106288c3c286588bbb11c41a6455981e6049a21bca17022a286c21b8a1f167e11c450e85610a8a166c4c787a909f2288221bc115143610dc2b08558886f045450d84370ab32cc450e449d9566281a21bc54107b3286c2cd87af144213e44c74115822a24cc1ec8a1708de10da1ecc3d9093a28521ecc3d90ace0454499847908f6287450f8be70f5e288427f898e893b0efc1ec83d7086f0f2450a4115822a02bc4c74115822a0f661e48a150d9628742358a1700fe263a1e2c69d0b8104561e48a150ace23541eb83d9086e07044c784ff144215042cd87af0f5203245118b3f099e00cc1fd83c5173610cc392806d066a045400f4437908628721fec187016a0064093434d8a2a28720b5c07f1432119c49983d3010302041e7803f14320d3450e8465143e179c0b5850e869b02041e7803f11aa150c289855f0b360d341df83f70bc6143425884d101e60f6c00f8077086210dc1fe872f0c450f6e03683ff08610d362f3816b87ee0efa040c49d079d01fe2b8807f126606bc0e781cd0ada04ec1fd847908fa285450f83bf0aa2052c46a842f0862184c30b808102c201bc0b5801e833b19dc29c416b81de009c50a840911ae0ed45e184b51082117c29c84d91112146433b87f30d620a04087407f891e01fc3258477142a05ac1df407f891e02fc21c85710812287c0ce8a15090618cc4298a2507b622c41a68b6b10fe171c03f416b943e119450c847d12660f6c1fd8571015e235428c854908aa2884218878f00f601b403b8bf70f7e072400f856f0e1605ac39743db89ea0f2450d4041942a287420488d711aa127424d8933035e00dc0e7814b168a03240b083bf022e044c012801f076a01045c141338e161d12098c8d50c5a1702064c52f026203243f4888d0ff204cc50e87eb107221243f388b51096287c258850d0a8213542ac83bf142a177427f8a210d52281c08189c3038224cc23d83da8ab3150429784b109aa287c50b8b3f06a61ab45108a0709fe040c50a89c3038206e449989db08ea124450c855d012e0fe421e452f943613d427b84f9143a285451085e908be2cfc1a987a90d4612d437d8705056e04a222fca1b09ea28742a084f9144213dc50a83bf0932134c26b8b7b0a4e14bc3518be7085e2e6a064ca1f0962156450b8b3f0a960d4c26a8a210d5a13fc27e8a07142a287408189c3038206e449989db049211d4064849108bd15662a484d309aa0efc50a84fb09fe287451086a9140e040c4e181c1037224cc4ed847b04921234064845f812e2862099c135026613ec27e84f5142a288450d84b106a62cfc2a48bc3077d0d4e2a584d50d45078e32781e30ca50d3630b86590ee6288a0ceca1d09f60f5435740af86a624cc057803f142a0d3450e81a508d6117c4ed8a1714320674056434d86a624cc2ac8b47033a0d322acc353126602bc01f8a150ab2286422b8a170a862fcc3f6455986a624cc057803f142a15842a08bf30b421b2c28b87a50f5a286c5108a2514461ae42ac82cb0bbe) (ReplayFast.packedGroup 6 0x5563e480108267013c29c408d87aa0e445b582470cea2e0409c867f0cfa19b41c7844307920f6c046813304ce0a04142851909821b7c55783cd0d1600b45e58ab102361d0400c80f502f631c4635413387aa19d45c081390b6e16ec21c83d5102a22c4429847f1032222442085c9075e0ecc28c84c10812103c36f813302f618cc31241398b920ebc01387cf18ae0ee2046c3c9048e2e041ed839116d619d42e4866d0b6e16ec22180c907aa14640468267048a20743c28612811b1b7c2bf83db0b920ebc1408285171e04e43c9878f02aa09ac40c888910820ecc1dc8409081e1034010817b02360064046415582aa0b841ca41558c662a8209cc57f050a2e3c36f85750aee273c1ed83dd04d604e40aa87fd116a217426f43dd8b920ebc40c881d111220d4420889b07661a34204871d05910f6e0778128848f0e441e48246879b103c08a8aa482671c840998ab08723092422183c907222f5c30a85e9079a1c141ecc6a708150f360fe83f707970f042054391888615e41c783c90cfa19d45c0867f0dd62abc2f4870503fa0b541fb8a8b050e0a1401984cb089e112c59b853902be046a1c7c56106ff110c0f28514869b2224420433f82ce022a165c18d03890b263198621081a193438f8b16857705ec314424988860f242df8bd70c2a15ac3ae824911e2079428d42498af21462122c6710b920ebc3498891112e22bc44488131082099c00283b88263173c31040c9888604c41e480c90af22a9c2b081e58a82166a064c0c90792079412242478a321852122c5190dbd0796278863f046e28fa098c3c90262078e3ae86de83c3152421841318eba1bd437786f307922f5c55685bb0b6e19f45c0867f03c203240f185610f661ea43d78a9f02620cfc1a383fb0a862a744f381430a71078e5568aa70af6078c0f287b1153e0d1431b8a3e83cb2aac5fc83a1050a1c94544862303ae0a8a0f1c7ab0f4e2a7c554833f068e11c454e89e7154615b40a183fb0a9e14e20f0c3c90916124c1f381310a961342064c3c9089e1da436f82bb17ae2ab42f4866d0cea03240f186f503ca2a9c2b9857b0eae0e6c4598a9f116a20dc0f0828515120a8c0eb8a0d048a0e4416489a083cb19d43b48aad0dbe1ecc3d487af153e2aac5548707048e1d4c45988b5106e222c09885430b3a0e3c1c8872503ca1942098caa9155616dc2dd81311545078e2bc8705154e0b5c2cd8a9f0a8a1dd455540c98dc62dac064851b0b922a9c2bf87810ee62a7c1ca8285026b1a3c44882df115e204c13241318bfa188208bc3c9032604aa064c6f30ebe1b7a040c39b06fd010616885e90e0900e60798128806f115c09a80ab131e00e403983d50a1e00dc50e804109fa288436986fb0d4e1a8c34c8131167d00de09a850f010212c40558569131e00e40e08a1900e623542cf84990942128c59f893307b61c2c01b81b90192276c079811702ae025c00f80510a7104d64c78039015601cc50d83cb026a13d427c8a1d1442158c2a0859f093212842518b3f0a5e0f6c38586a30e8a2e3a09ac98f07960f540e08a191436155c01c80730a3214540208a21143a285c3c782cb0a7a287c2528933035e00dc2c1834d0269020601c80ab0a8215342a58a1d144602043c28a210da61bec35440398156078c3cf879b143a288401c84fd131d00e603980ab03c61e743cf81c100720bd425340398156078c3cd8a21131e1e7450f85db049221bc45688470f3e01cc01c80408493263c0e08a190156078c3cf8a1d0aaa1c2c03988d507b216040d781a5035214ec29e893313b6270c50b813b0ade01ec0ba8117096e044c00f83ff0a71078e4c780730492165450e81c114321554511853f0b0221bc456884703c628841e685df007300e41ee43cd80e62d12124c1e3144201cc4c784ff09fa285450e849909422cfa0f1c0ab00e61e843d18b3f03c6070405587a307aa28744c784fb0a220f32055c1c101560f3a0c0cb8f039d05ae25884d4815705ac50e8a2500e602ac3be87730ef2287c5118a210936129432d893307b606044c785530a3213d450d84b10d46135459c40ab87aa05ac03980ab03c701044c740ab82d601cc0e08a1d143228942ad8a170a7a0fe4055858510da22d4425843a815705ac50e8249138602ac09d81e2849305ac50e81a9131d02ae0b58a1d0156078e4ed81a5131d02ae0e0807317b205ac255803f0c8e093c50b8bf717f2287c50c8a250ab602ac071824910e2223c45b81e3086e0664293852b0a32154c35183530e922f2a21bc1c11432156c1b687550e122842124c3f9109a10ea0b5c1c1143228942ad8073086e16642c58457093212842518a17167e287c49983db07f21ea41248a210c8e176c32a888b116a212c459843d012e276c09d819906e205ac3ab43db92660f6c50b443780e610dc50f84a108af07041e743cb83820f2a21bca250ee2288c3bb8a210d4607043258a250ee2288c2a286410e1e1d042f8442f8b6a1902205c6390b810f6e4e180590117022c009808e87b3162428e8586869b1fec41c8872838301cc2214181835e263a0b5c6bb141504561fd84308153153c21940838152007a040ca23093a270a03fc679033901de0188b3280e7263c03f8073143a05ac0c08081022a01dc0e0808280ef05ac0398a1d0a8601fc04083fb086204540c0898f11aa)))) (q (q (ReplayFast.packedGroup 6 0x15ec093856d09ee066400f85250286167417088f489e7150c2ce43918f9e2064444880d05c217bc24e84f085e31c4417740f98af60ebc2068c01107a22c44298481018a13c2020c0a709ae0f541e4808d014e010407c81f503fe17a42f38391057e0ab407982c3024e1d7436c8bf70b7e19f41ed818307420a1416d82a305e2091454684f3151d0f6e21c84df09ee007a1c8c56109fa164c3ae86d90cfe134207cc041014e023415683c907aa0fdc01e80f9089e1d741c883db09fb15042ce43db8b2604e407981270372046c26882810966091437186d887230f241ea808d014e01041fb803d007e03e427882ad027207f40f980f30586049c29f839107b60a14151824509e613f44ce43db874206021c8c3f7007a07f40f9839107b6046c15183a08a7f15ec06284f71186007a047c17b011d149e29384d081f30afc0464041811a0afc1ea808d055a029c3758245050a0a0409c80410af214fc07c85e70bc60e3c2bc86eb121a2c9432685f10b8219fc36b84d11656152c3b88b2881f30fdc245803f0236006407c84d10a921504043840f162514fe2bc8bcb0a9a2e3c20785a5022a2c4a053c519014d128641e84a1090504d633882850e4204d228bc02d0a2d14be0168b7c814f023405382be8593152408a40a785922dac17a808d07920f5429780a708a514f60a184f8814f19c415681390b9210e4053840f004a10ec02180c3107620fc07988af1146049c40987d502fa017c22b814b00122f3408d40a78ce20ab421c80f3024e0b84023823702fa14f436c874d06c220bc41888a31112205c3f1826b0012029a29ec0f3024e15b42df867d0cfe007c201804b098214e229dc67d0b8114be161808c84430a7c11081da8a3b02fc0e2451b843e089410144b7896e14e228bcbcb02f631aa1d9c855114620fc1d944fb872e2fda164cb6b0b920bd404683c907aa0b24161802d087620ec45787dd002a10e427880c307fb049c0be83d9846e028a1a4c83b115e204c5c442c996d6023415683d502720afa046c08d002a13ea08bc671050e1a4a056c17b0c4d02360eb808d079210e41ea84fb01fa0b2436f8bd70dc619b433e8675050e0f2c1f38b6b015a00040018349022e0924097857b018a04ac285817d10ca314404f43498dc60f2409583d501fa0a1c1e58b6b01f603fc00c80ef087205f42b68349089a145c29c434987b21a4c44888af10261f741348349014d0f662d482e104d230a424e40ad87920b245eb867503ae0f5436f86e30cda13ec07e828707962dac1f380ef07b21a4c2d480b3049202b409540b3825e15ec086850b18b21fba056c2e104d2206440d888910d620343fa810d093a04bc05680b307f912760238237041d0f664488899115e21ac40987f504d20434097812b05c206221e5c3af004e172462983b8859313ec07e80ff003a03bc0eb83c907aa0f64338828707960bd45b583af004e17241dc883b108222bc4448813112e09a434986950dc61c7430a85bb0b6e13642a482c905c21d7a1e5c4fb03ae00741ec84d709f6007407f83d903ae0f241f383cb0c2a16ec2db84d50eba18cc3758579077e15042a5849d0c41145e2a683e7079202b405983fd025e15ec1df8541010e05344c243cb89f6007436783ca87b30f2433a83d90c29144e451883e89ff0a1c16f8261151a2a4427984d50a822a3a27dc3c9025113e638b82f689ef15b405881410331137e2bd802d0066103c0638b610902129e41e84a19162214a24ec71f1651126e1ca818d0391124e2278538892315842ce448b807a0fdc019447185420a6c382445f9796021a22bc43b0086030c41e8ba5013d10f65da883a88770ebc5af43dd903a20d444d869087b70e441fb803f039d0e460b28161036e030c207811512c5078e2d1849083af0f2401c40c9850a074415188ea815f0314240408d879202341c881e30dc602bc06487a30f5e1ea45eb85bb0b6e19b45c083db03ae0a14133881d106a226c34985c507b9075e1e4808d0722078c37980c90f462f5c2db8b810cda16ec3d487af0ae21b8c1ea81d700721f3c40a88b110c2142c0978249831204aa0ebc3c900720a1c3e78819103a222441a880d11361a4c2e2862305c22e32064c3c90192068607e8128819302340f186f50de61b8c1e48391019219c41ed81a1050a099c40e88351136092415282a303ae10ec4c68691060204644c0443b89ea1a44507811906022732124c99b09ea2a2a0d0c3c9011a0e441ed8671015e078c37a86f30dc6110c06481a104ce207441a889b00722dd434985c30b8a09242bd812f134509261e483db0ce2099c40d886b0fea205445887df08720e8412489a3021604341df814b0002000c011899f0392073c06584731731092627a8a8b054e075c5cd41a1811a0f241c88287007102be04681e30de617a437183c90722092422183d50b920fdc01e803f0eba2f5c2dd85b70cda2e041ed8139048a0a04142843b087a02bc1d0857b1296268c06281a1016627a221ec3af087215c43d787b30f5210f420683b309e220ec41e88af1162204c429826b09020b640618bcb065d10ee21d87af0c8510f631086230a8604540bd443b815e1ec432140af825602bc0c0857b018a252a057c0b1015d078e1e4808d03c510de2a084d087bb0efc31043cd8a8213521c8c6750dde1852123c86b0fe9) (q (ReplayFast.packedGroup 6 0x49c28d8c0d0cde10e430a86e30dca196405782890d2a1c745cd85b70ba6080c15587bd028606642cb83a30f7d02be32c8b731736189c2e9840904060e7c3df8571015e165a30ac17d0a36303433786930d1a0a04144871d0c2a2e6c2db85d30f7a080c174839f0332185e0b383348c2b0ab43a786fd0c2a08d431f863706be1e2c59646158dfa1d3c15682370b120d7c3c58a7e8a2b0af415880fd0a5e00b40258127033208dc0b0811b0a3214541368b5d052e0b7410180db039e0e8c12686e514a1115e0a6805e869304d41e481a0826b17242f883c909e2010421c83d5069204d420780c3087620f442088b11112214c44b84830c96115c156813901e6184e09385dd86ea0dc432144578b92115c3738117007104d61a483c9008204d42ee45fb96e60cd22efc0f3023504d61ea82ad027203cc093813506ea0dc45dd45dd8cde0f5422b86e70072176e14383ca88af17241d7866f07aa00e401380f1050e0ee41e588410dca222409587610cb21fcc0c48457029e043a2cac5e90e0207f41fb4457872e2dcc5c943498b92010433783c909e210e41ea82af027203cc0eb812702fa165422b843b00120d222cac245055e04e433780f3046e0b84093817d026a2eec3a68361105e20c44518889102e1f8c1358009175909160ee824303ee0b1a09ac139005a172437281351796046c14082448b1318cc31b86590dca1d3c54382d10df9010602084428b0f1ccc1d087be811b082c5fd86068083023402082be894317c45bb40418082114a1d9c5490865010604682c3008212845b583b30186010c1e4843907aa16542c3841110ce21444578807042e17bc170820c8b0f2dac1e480410b2a15e422785f116ee08dc0e9837f11c2230c2c2c24f048512861d980c300820f2421c83d5081e12842f486ef0de22f841fb857903f200fc2408855114620fc5b685f116ee08dc12188be894319d436c840f018610e42ca86390c7e16145b6864d094116162078b77046e0b2446f43b388a602341d982c28b031aa408d455d8ac22f9a23fc86b10b10ece2ae80410cea0f2421c83d5089e16542bc858508122f9c1d983e30baa2c04326886710a222bc403847f121617042f682e1093911fe319862f0c6e19ac12d85c111ee23841a28912876710242ca857907aa0ebc2c085c7076611fa2c0c5950af217c42c0823716ee0fdc5f088e103f2090a2c2c55d079201042ca8579089e19d42c283e30baa00c41bf85870c9a162448585c10c7a162e11b8a768b1318bc33585c104ae097400d80888b0f17c411b8b7703a6238431b8243049618922c2c3c900821654227855d0b0a10342c383f703f216242c545958cea1bbc3ae86d88b1715e4326837f1621162633a86330cd61bbc36c4587808219d41e485e90bce178c36c875d0816193448045858aba010433a83c90b9e17c42e082e1046e074c00e8017003616041fb81f9007e090c04481270a7e236c0bd818305d916062f886750b9e17040e981fb0bd2179c12186d90ec616022aec04107922dac33a86f10db21d7431986390c7e1d8c2ae84550b03173c5bb858105c208dc31188db05de1cf22aec55d0b9e18942c0cb7702f60b8411b82ef11b51576206864d046e29a22adc73d0c4d010602084428aaf19c41428baa8aab052c2ad439185b209ac2f78c2c858b0e545c781c4856f01145ca42a583a2080a064c80b187209aa053c43909020314229408f80920222020c041014e023415683c907aa0adc16182bf07222bfc047857b058a0a9417080c901e21f3c143812f102a206440d88b1111221ac430880d0fea142c085810d0dd6053c3b6851796e62e6a064cb010af603cc26581270a7e2ccc2b684f70b3a032428b42a587920a9422980f30a7d0b160198031054b05342ab408f811e114a08ec54d09a9023e020808d014e0adc16182bf058a0e4457f83e307ca0ab40478015003203cc17087cf10322224406811d054a1614101838f1602036c10f8088871f008c2c4411d811a0afc04780f3014e010415b82c3058a0e4408e80ff07c60f9415682a30aaa008c51e814b071e07bc1ce82a703920cd42a284d4871f039c0e281c7071e0e822aac019002a059c5808c6a89ff02fc061816707190a8e10e82230405023e04680a700820adc16182bf07220f8c15683c90872049c2c0817d0306157415187cf102a22c43ef84ff0aaa08dc05180bf01862c0404745558aaa00c227fc2a50b0e13fa2c4c153147913fe1528aff0be21704368867d0cfe13fa2c3c2db05da23a22c2c1d103b6160e108853b808e08dc10342a38792049c2b68041011a029c15b82c3057e0b141c88aff07c60f9424584bb02360efc26585830546074400f84030a7217c429d4583853e080c10e85f10cba18922aec6710aba1f3c13282db171d15760a58439102a22c43ef855d147a00040018c0a8abb10e40b0855581860f621c8c2ad079210e41ea83910aaa049c0c383e30aba16061408287050a122c2bbcb8f023515762ae8819111220342bac2e10ae717bc24e455d8ce20b84132455b8ab62e3a2aac5c50ce20ab4079811d0f9e0a1c40a881d116220d4429889b022e1a543758725074215540a5855b82ce155e0118a3c8aab07240e28571017e121c2fe84808723114c156817f0aaa14fc1c880328aab15ec079811d025e262c2b084fc8a7f) (ReplayFast.packedGroup 6 0x246a1c0c12d055a02bc2f885cf03aa09d407880410ce6112c22783c909e2160c09383c909e2113c22585f1015e01042e781d50ce609d4078812d055a160c08c858907020fdc5f084bf83fa0b1a1c0c5cf03aa00c4580853f0972132411b82e1048a060c29c807f0e52170431488db05da05ea096c11904ea02bc2f885cf03aa112c22783c909e2010425f8639025a03ec0ce8523055219fc319863702f609841c046398b9e17c40c481910af60314097864f0c7200fc094891b0a82067231cc63907ed193e2bd85cf0be212e426485390b3a01fc3b285c1122623c436089088c73173c2f382a9033a04a225fc5cf03aa03c433982af0b0604a208cc0af0be2173c0ea827501e20104339844b089e0f24278843907aa2dac1f783ed004e194420780c30086193c15684bf05660b043298639024e067439d869d04ce09ac14182d9072a0a8c0b481188d3b205440c88b11112214c3eb848300c2192c10886228c7303c40a6805f0fa21f4c45788b11026214c133826b09020a0414182d90afe1cf41cb82a3065912fe2e781d5044212fc31c81268443030c0e98237048a0b1c11088be897f173c0ea85c10cee19e425f80e5818603940a68199028604ec17089228c9f17c432746538086030c0be8189029a017c3e887d3115e22c43ee88530146120c24082350c9615fc4e5465187da0fbc05785f10b9e075413a80f1008219cc225844f079213c421c83d50ca2194c15982c10a3619f433f868b824e067600e80fb01fe06742e0467f8b9e1cec21686288cfb0acc160851b055a17c41ba8371031217745dd80c50c9619742bf84ef090e07440178c4103b5194e15685f10b9e07543398653024e160e2e781d5003a03ec07f82e10b8209ac33b88190a72222439d842d101a160c3144653855a17c42e781d50ce6194c2e081d3046e0b8412282c711b60b44166814305da195639e86b08ca719dc33c8653097f060c25f465382fa10e406282e104d6205445887df07b1194605785f10896113c327c5cf076218e600e80fb01fe170433b84bf897e14e213ac0af04ea2dc2309c07f0b8109d605785f10b9e075422783c909e2010413a80c301e6131c01c81270b120fdc5f081fd007e0b1c31c837506e206245dd857b0dd2078c4b8458983da07fc2f382c70bb90e3e39e862284eb0f2402084f1089e112c0578275007217c42e781d501e60e3c2c485c10c722f8c16f8613007e049c1b48189018a2302309c0f30be20fdc2f386128c730acc2f885e90e061964309458981e600b42df86770cf2007c02584cd0a710e3e079802d03aa01041e4853f02c2046c14e869f18be0b1a154c73b085a04c213ac0af098d0466140832a816705740b68538815f0f242788041015e2dac1f283e304ea046431886e715fe19bc2f883d501e20a1c15480230166092415687cf071e20742aa8395106a226c348871d05820acc0c482a3038a2c7c31142a9850e1b9c57f85f11602162422282a9096617040e888ed059a0a9a2c4c5f10b120aa425a812885530a1c37384d50a46152c34386290b8205ec11282a911d916262f886fb0cb2188409480ff06a50bc6265804b0a71046613a8041015e2dac37383e50896113c1e484f1023200e4222803301e60bc4215c189024d0bc6061857b01ca231c4b8859d0a4a194a110c1f701cd0466057827507c60f941e48039160200cc57f85f105820acc28d86250cba080c0e8822103b604642154275808202bc5b586e715fe0f942f8844b079213c417886390b1230342e0864f088a09d46068651024e060c1e1865380a6007a328c0c301ca04bc48f464f8dce16240d0463985e201040578b6b0dce2bfc1f285f10896113c1e484f107aa18e460680f70b821a0c3428039088a193c09384cb030614e2327c0c302fe03941ed892e8c7302bc01983c909e20bc40208b6b0dce112c0798039088a14fc09381830c7118f60a5805e8c7308dc029824511ca007a178c041015e2dac3738aff0be20f242788b0105e2162460685c10d0a13542a586210c5218cc32c817b0e9e1bec3908b2e8b130abc17087cf103220744448835101a226c24e85a9022d0bc60578aff0be2112c22784bb09960bc4606852f0b82012c341853885e302bc57f83c909e22c0411b804116d61b9c1f185f105c200e42228589048a18943108a5105e205ea09acc0d05020a241718b96815f02bc09a83c90c630ae40d0461b8ec20df230ac02d01ee2f2c25bcb5d02350d2602584c1096d02be020866f079213c421c83d5015e1b9c1a485978b92103c01280c3008610ec41e883f108222c4451888910a61f5444b848100be0184349868d0af215ec0a5821105020bfc38e83fd87420cd21a4c0af069204d42f883c907fa13c2222c5e905a21c021fec0410dce0ab42e483af0cde0f2421c83d501fa0ff401383cb07720a04144883b108205ec45788890fba20ac44b868d0e3a08dc22280a3018a059c19a84db07060b641ab43fd81fa010460683c907aa0ff4016812702360f6c0b043fd846e0af415886e7181a09b45ae826f05ba17042f183f70e0207e41218a50815f04d42e483c909e210e41ea80af018610ec41d88af0fba03f41fe439f9796046a057c3ed07de0d2409a85c9075e113c1e484f100820f5407e82b1057a145401383b9107620f442088af116222244158853112e))) (q (ReplayFast.packedGroup 6 0xf54020803d0b8a091407e8381057219bc373844509ae3034018801f073e13c411b80470bde0af4227812702fa0f041df80a306fe06e40de81bf0b26022c26a82110966082c2e0840b101618bc3db88a3112a2dd2051c237008e17bc2e28439077a0f6c23980a30fc21f7c45188b1112a2024346860304150f6e11b8a790c6e090c592824b0f950ef658989af09ea2c321cfc4f7024d0e061ea83c90082019c057803d0b8a09140d04249877e259a122c6e7022e224444988af1162204c43087cf055a0abc07c824883af0de431f837a81f315ec097850a815f00f41e484f107aa02bc07c8b710b8e10341d78c0d0cf62d9407b82b9182e088207cc041015e019c01e83c909e20f545b880f3081a046407c883d1162214c21580a78af6029a07cc5c716a502be033803d0896113c1e484f1008210e41ea866f0dce02bc07c8411048a075c22282cd00662df407b81270306014a1a4c0f7171e12da040c761010109161e484f1089e019c02086e701f200f42088039088a0b34079824508550b36061857b01d225c42798966848b03cc020806708720f2427883d5007a19bc37380af07ca03e401c844501861044019844b0a7e049c12281b702ca10cc4b3424581e6030c019811b077e0b344b382c703ce039a07cc04100ce0f24278844f007a0f5421c866f0dce02bc07c852f01ee00e4222804b181a00cc15c82bd048a058408d83c104de2f6c2e04245846e03141ed817f13c616144974139976a224207cc3d5079200f4033804103ae111407c412d8a8a166a07cc43909e219bc37380af006603cc07c842b01e604b41b48126825b13c4062857b01e610e4057844f025a121c325864d0ec204e45a18bdb0c860d943db8bf70a8a167209cc19117b61772096c0f30066214445781270fba204c07982ad008e05f404f800904d6099c16f8281073d03e62f7823705c2091447288e70ae629d4528801f1016012c45184f910f22a1c35f8b58815f17141d7840d01f230042cb8161107620f442088af116222244038853112e219c34686930e3a1c9414083a1066a0cbc10882d90bde011c1064067807a0f24278843907aa2dac1d7840d0b8e02bc2638027076e20f441f88b11146214c3ea812d0186010c02f8067090612040a6864b0c9a15c437c8586825b2dac01e840d07aa171c1d783c9008202bc2638027076e20ec457880709e204e4156812d057209d607e82218cf630342f7849d05b20b7414a87bc825b10342e383af004e0edc41f88a3110220f44588853107622bc409867301e209ac13382d905020a0c2e3840d0bde0464096839502ce0cbc302864d0e6504e61ea83c9008200f45b580af098e13c40d0840d0b8e0ebc01383b7107a22c4429883b115e201c20685ef008e0464124812d042a3092096c439018a029c24185710afe192c37c876109f50466157812c81cb303433d8b64815f00f45b585c7081a0ebc1e484f107aa02bc0728027076e20fc45187d50232030c0218106823310342e383af004e0edc41d88af0fba201c15681390c6203f42f78047046e127410582dd0422046409340a5818a029208cc43902fa028c05f80c502ce115404540e5807a2dac20683c909e20f5408c844b089e0f2411085bd0bee0392110c0af007a2dac1f683ef089e0f24278804108720ab42e3840d07aa03cc0938047044204b428a422182fa0ebc2ee81890c960314241885110aa22bc45187dd107e027c00083b6825b171c1d782e10ae6202c4518817107e2efc1db411996da030c0218025107e228c3ea8107842e0182072c4c1005a2cdc1a4801e815f2dac01e83c900820f542e3840d0072009c1de883b108222bc4448813112e02bc3188139022e1b9435e86bb0ec2115458740af96c604a201ec3c909e200f4061811904ea010405785f10b9e0754339843907aa039409582ad020e07ac0fe83e5058e0882083c3c9089e112c2f880af04ea046401e84f10186039409582ad0082173c0ea867308720f54083812d0443008c07883af081e0ed441d883d107e22bc45888a31026214c3ea826704d61204140828305b215ec39e83951695041e1e4844f089617c4057811901ca04ac2e781d50082041c1fb812d825a049a0f1c6e90af2166c3818970825b173c0f1410783da07fc16340e5807a046413a80af0be2173c0ea83c909e2010421c83d5020e04b407281eb097d039602085f1015e173c0ea83d508720f242788275023200f4083812d0b12112c227822107ee170407286770cf2060c164c4c90a71041e0be80230086030c07885f10312194c2bd812f029a10240d988011006228c44487f110ae1f5c083848700ba0a0c32582110ab504b61e484f1007a030c05785f10b9e0754225844f00820abc096803f07ca04a4207819d0a922522096c041015e17c42e781d5055e0f24278803d0232112c227812d0252078e264819c825b030c1fb840f03f6039c1648948807b02bc2f885cf0896113c1e481e3025a00f401f812700320674216854d010d04b60f1812d07020b041598119008202bc2f885cf0896113c1e4858307c62c0428d86290e5e1a8c34d86e90af20dfc48685c08b07173c1fb85e705521a2a1bac73d0261078e1c0812d023202bc2f885cf03aa09d407880410ce6113c1e484f108720f542c4837506e2062433e8bbb0af6031409781e3007e) (q (ReplayFast.packedGroup 6 0xa1433886951122225c340834d17520ee225bc17f0139058e0c3816282df137425b415f82be05bc29c483590760eea328c6e50ca120ce5da887d0f9120ae276853883ab173c2f881d490530184412cbb70415208615c827e8fff1b9c33786d104fe0a0415686930ffe2e823cbc64b0cb21b94390874f070e1e5c363481d902222a21b0c82d06c11e7633785c50bde1e74051889f10162e8440a82ad0db1205e2e286eb0e3e1a3240ac2d9008a307a37fc2b90dfd204e3758696901b152c3a247498a961d22404c415080d201e2f88b488f671ecc405452d840e08d411b86f88a5714ac29682f2900b01142f78bb900c9200e0c381249003172401283bb108a0d343ed88970d261a3417e82ff00c91ffe39d889e8ffb17241dd8c450d291fc63f8805e8ff71da444d47f98fb6226a3fac04305ba084c11b805d176e081a3f8c7d50a260eea3f7cc5b0a0d1fb611a86468fd71d845ec86468fd3058408d47e78e4a1a323f1c04d080d1f7e146829704051d762f886590eba19023eec40d07ae1bb23ecc5f10cb21d8432047d7809202da3cbc7970ea222f23a5c24101751d0e3a585230e851f4e10a86068f971714392868d112e220c3e4c5ef18051f1e331823b0c891f0632482510c811ef658085d0822319c4142811088af031c22b4785808603043c247b38a260ee23d8c54d09a11eb63388c128f4f16b424e47a5903230ac35e479f8b6620623cec5ef10ed1e160bf809e8ef7189431082110e3a0c22185c7230a7e0c2c1c382b886170c1c18582d905021b423b9c2d90ae60b8a3b7c83510651da641a88288eaf20d440245b3911216ca0aac88902a91d5645188628ea7228c3f847519146228239dc8b111251ca6458883c8e1f22c44104011915e00422d9c87b0b6500463e080108e1308440bd80450b52082a383c3d1007a0f4a1c8c39105c518be10b862e8c27014430942f1809a0bc2110c575044102462b780908577173c15d4135850e04d227fc0c509fd09e607e82788df317c457e40f581ea2f92379c5ef18411bc63c8877a8ddb0ebc60043b9875e0ee21dac3af07690ede1d783b687770ebc1dd46df87ae2d8213fcc0d04fd1b666068b9684f7303413d4529805a14a213ec2e104f91b5e5bd83c083b707440ed46d1981a1ef2360c717066d1afe20685c7004e0eda020c65900810aee39e82ba8d7b085402385ef184901062f880408d731da411343758be20dd2359c5e90e051abe3a6877f14e11a76060805c8d3703c40f1468b80320492099c5c1003e17dc099467f8e221d1a33ec54f0e8d19e610b8c648ca7011403246518e9e1b12327c7230c9a182a31cc1870ab118c607e84878572121a317c5ef008a0b84617461b85ce1c6a2eec04505be084c02e85dd04d1184e00d804f0c25181601180f10506054c02282df042609a403285dd9032165e44487d68b13031c03141df83a6077a2c2c57b18f5160e4578875178d14fe606827b04fe0a0416c83088a2b03f4092450b8246071a27dc383039d028e05185b288bf0124016845e89ef061c1d6819289eb059c0e244bf8bc6170225bc2ad0d9112ce1418153021d121e0c98124807b00f422144558baa0752215c24f01cd0fbe07e82b907610fb642287db00c10f6e3ad871a879322bc44e4399872a07121bfc39502b60b941974371915e20aa1b4c39506f908160978b7e83c70a0c08841078baa03fc26480fb020e06720d0c39b17f105d661c826882b303a40ba892682331ba42bc8b24820f17cc29c40af87360732051c8a310f1019e2a1811480831cbc098403d814602bc01e844b089e0f242788041181a19ec07e8067008e068415c8221101e21ac3ec84b9014e10440618106814f175401884c90489019e02080fd014602bc01e83c909e20f541d785c7004e0ee441d88af100e068411082b8808302bc033803d079213c4020843907aa19cc0788119055a0fb405380c30086008c1ed8189082217bc10b80610fa21f4c45788b1100e214c15b820b10ce0e441ca82350c35029e1ea83c9008200f403380af014604642788673055a029c1f283ed0baa0f8c225844f006213241c0820500fe078c05f84b9077e09142de81d100360da4277808902b208e412b85390eca190a1b4c3d50792010401e8067015e028c08c84f10ce60ab405383e507da113c01884c9089617541c0820507c6074427783990472006c2de81e3017e073c5ea837f1395078e01884c90baa0e0403f82b309720efc12285bd03a2006c27780db0112092c12b81e31395091600f85c10096091203fc5bf00fe012c00f42058af60314097859d024e233c48d837106d2007c0358997134a08144c943ed89e203c406440a781e210e41d7840d0b8e009c1dc883b107a20fc45788b11146204c42987d504d6099c053886705b20a04141873307420cbc0a5816701860e7e021805e8233028c225844f079204641cf41078046041a1edc02308220534053805f077b214c45887d2873f17542648129070303ec07f819d048b17dc29c40c98ce60abc17080c90ae504660578067007a0f24278804108720f541d7840d0b8e009c1dc883b107a22bc458880710a6029c433811903121d841cd808106f608d416c85ef0f8d028e1e4804100ce02bc01e86e709e20e0422284d707ca028c20880c3077e259c5d382171459028e1e48067015e) (ReplayFast.packedGroup 6 0x2dc2037c1770bd214643d0817716e21c1c27687070a3200fc0fe879b0af605dc2f4848b007a047407984e90d6616040b68bcb02ba22f441e804d009201bc29c80c512c610343f3483d81e62df400f82df118623d406282ed10791e861fb8b708f3717a428c848b02ee058407985808ebf15e40dbc50118b60ed20bbc5190e0e00f408e85950df617a438084450916132c3af82d503e207dc37183d501e613b4274812502360efc0bb8187036e0584061884f10e61e843cd82290c4d213e1198411042a24d20bbc13b0cde15ec0bb850110c21cec39a85390f921f9e3ac88728f9317143f3475f8bd207f416a81f709160a6c2bb84ed179615ec45e83bf018e03b44b489630822116c32c896e8deb0b7c134881918560adc06586bd10e51b6e2e186928b7f3174376453d8af603144b443e18b921c9443b87c887831b7438342b58f9a2262153c7390a7107460238bb3040d044660681d1056a044436d8287054e2322088cc0d02221d7a15acc0d0b7e1bd415a822702230b8429e88cc810304445b58111003200c4040808702260f02040c081003200c407e80f307c2213c0898671050e31ac10888c716c61b9c40c86811856224434985a90f59231e08e8110909f04441e0c3c1007a1db6264873507021b8627687068b0b032436543e187c212d626e870687c32d3406580f301fa04441ea808101de161442f868111d6047601e89a4822712d408e811282230f8401884b5078e17542da87bd0102007400c80ef01fa03cc370828709aa1534635808702220b841348819103630ac12385730eda231c06547ad846e1ad239ac5f917bd0466326866b023104462e287ad17a2044235cc5f10cba266a288c3e713010f465a680b6856b0ad43af86f5044d078e3b0839716e62392040c0810e0d03fe42787ce81031b741e8850f01fa03cc07f83d1023e144442f87350ce6048426e83d501f6006407783c107ce2e7c2c2876101020e6c11a824106f617bc02382d9041e202c61c81e304d20a1c01e83e509da132435c473589ba0f5457f850f0d962e7c1f346cb8be2196402086210e6a1352288c0fd0ce60f4407f80f3003203bc01886810a2217c428781e302f60aec08e8c6a8d730e0435c8bde8a230f4408f80fd09ca2ed407d80ff00320f9c01e83e509da215c35e85110d7300c42fc85f70a7215042a68c6b010e09540758677872a0722288c3d101f603fc07980fd003a0f042e08511007a132433b8bdf10551446343852309a90f4607e80ff01e6007407780310f7a0f1c2e185b50b6e175437082870a220f4408f81210d721b2c448868104d2044416c83cf09ca075c26a86e7072e0e542a5871f025e26fa365c6930f5a1a5437286e7072e1c743b086cb0f71144607e8031078e175400e85b50dc217342e183d101de03cc07e82870dc6045c448868104ce0ab413482d9023e144408889c30da60dec1c98705072d270e37d87010ec20e4a214c429083614e24d7c5f10c81269636e83d29347010c5c849a181861fd24cfc20318fa0a2c13d499d98aa1a4a27ac395031213d24cdc2550c490cfe0bd833e932716640e6498f8b8e009c1dd498d852a0cba0a4c15b0291222e140828911151386270853893170ab413f49858512043a330c64d0cc1215e1208856866708d41994361973a0d8245ac40d0baa22d24c0c5d51091252614182db060521c605f80c710e124be0228213056e083416c867b1041249e25c82c8924703f413d48df85ba011446f46678cce188248fc10f01de03c424348418c9619344204913861231a41344909840608fe11f81de91570114455490180ea2cca47bc3c90d8d23b60be80b68f3f19cc17085ef0f3e2352455c027115523ae17088d491d3169c30448e78e9e1ba436348138b8a1c7c409487b830e21ea472c6590f6d237e2f7820c8ca717c457f8b730cb2145c31082110812194a46dc5f70e4e1c6a46bcc0d01fa01da46ac673055e09aa463c12f02190b3e2e2871f059d16260a68217082216220b7c12702de0492460c675057e22ba45ec5470b3921260188848916f0ab415788ae916b10242088031078d22ce0248077023e02da458c217105122be07e829504f522b621286670c4d209641280649157103c22b475b872e1d6c173837c91472bfc1e38549083214e2450c411105122760a58064912b165c02e4829808a20a2442c88500c10b0e16181249127009c51e488f85c6223614a888b8cf61b42444c013016d1a263448409081e0f1a361c6e50cde1b0a3e1c7c304cd21fe171882181fa208243dc049019602da43cc5c710ee18423a5c18d0e9521de2e3887d11022ed42898c33076d0eae2a2874687530ea40fb83aa90eb171c1dc48738be219643204871831a02ea437c5630b3d21b638182d102491a7602181510d3921ae021814b171e030402f46b985861ae2433c7cd0a01210e2e384cf10850e4e1c982d106f5218e5c7857705360a7c101485d8a9e1d0225bc043018212da2bbc0f30aed2166209802507750b4e16983a690af064c05e484f977a227c5d0484d98760ee2425c54909a10ece1d983c684c7098c3494185903a2e820a4c1850291212620f83c6908f04e434943db85ce0f6a421c40d16a521063b08646907f2d34024883d832602da094c4dd02510a6e079829b0235117e5a6845e907330a413248378b92))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c36842fd8eb61a3434980bf05fa0bfc02e475b8dce19bc28088010f9215c4204865b09551d5e1ea8025075e2db40ea85c916ad1ad611a85ef0d691d2e1ea840910f2107a38cc4490e951c561ea84cf0deb110c1e742ef85de035220dc4cb0a710bbe0068005017e106c06542ed85da14dc177443d96da10f440a42e385b230c417146dd81ee19ec14c86d08daf210c5b8469f8ec22eea345c69f023505561d7802702a91a265b587bc8c270e0c0e2460f81e223aa2eec6250c4e1d142e744e58b9213922d0c499091a0f3a0d3c9ad12be069c4e8431f863e0c4c368459588920f3a1b4c3d5079d06360c683688b13193410b84110b8a1c7c307439982ce0e622c2c2851715143638f85c50d291016157874f080a2352285c74515ed11060c88538882f105c22085f90fc513de5da857289cb0fc442444a385b20b7441042e5804e0b9224ac4a3092a0f3a271c5470b420582270c025076e2db42e481d489a7054c14185dc88531044344441b882201821afc23706bd10662e785c085cb17241dc40ad8e3a1c7c390865b084a02b20cac03f032905261728148880f011c008439f829a008c1cf4405977a20b41ad409f881a171c062817f0902214442a8bf10a260edc0008003013d0ffe2fb87590e4e1a0c175871a87b70c3c31143c383fa03aa1a9c2e105910b2e33882c9850e0a96078826884c3013402584e10e0d08ce2718706836b10640d9caff0c410656075824f04ba191a0aecaff1735051e2728706823b0e6c16541118b76067403f40ff804e1fbc1da40bd8296054c1d081c880df01bc28c8707007a1b8c1ea80ff0af604bc2848865069a165c05e811d02ee04443eb81950af605742d1814682ef04bc2bd814d018e246c48b855f117905762bd87d7009206540c980b90b460e2412889a905ae13da088c12f0af6044443986590f46051e4dd891b08d226ca088c5890fae048c0c9811f1166235c46582af0221047e1d786be823b02f428c806f01fe04bc2bd803d0e0e031448d84ed0b3a168c3d187a90f5e21cc2a18921123a17f448c40bd8a3201bc07f812f0af600f438385e9007e0fdc08e84ed017a03ac0fb824f04ba1c0435984c90b3a26ec4cb823710821f6205ec7070a3217a401f84e909da0fdc05f806f01fe04bc1ea86e30af614244328bf5007a051c00c80fb023e02f412780ed0102102458084290912192c32687590bee19020a3c5190bd200fc08e83f700de03fc097814703ee0b44076812500ee235c0c982af1195051e28c85e9007e04741fb80bf00de03fc09783d50dc615ec28488690eae21942cb885f079200f4359815d028e05340da81b306820d1c363414780ee03340a3415d8fb2215c2c48048828f074c15241218742072a07fc70701fe1b72089c1870d1602da07fc06f0a3217a438380ff02420fdc0fe803f0d66044c5e185930cf61aa42a6850b1245044e28c85e902420fdc0fe86b30e0e13a401f806f022600f4371850d09a61b5c2a68549039e0e8416d815c824303fc089806f0a3200f438386e307aa17541e184b909921aa434c83bf028e0484170815d855e19cc07888d51032318461588a90d9216b424e86cb0c5e21ea0a3c5d5181a03f4368801f028e05741758267105505760a382f30e3211520adc215014e008c0a9815788222012090c2af11ce229c3e68b9e81ff044c03785190bd21c1c37185950e0211140fb81fd05aa0b5c27480ff024a061c0c18121181a09ec36c868302d60f0c1a985410a9a007c0e780e700d60bcc19a41218df603c436b83bf0b0903fe33780fd16c60a1c157868101fe22445f7411380de14641ea818902f203c43398121050e1bec222839b024a055c08981c882af1b8c2b887a30a020dec42f82d918c504862f485190e0e01bc09083f7007e14340ae41218e0e06240bc815709da056c09081770d320e5407d801d0baa06242e082330bf20b22119c2e70e2a0dea0adc3c30a3217a40c4870710da0e6c0bc815709da00f40bb823302b61e8c39985d50d521a641df837f07fe14e417388da82b706242ea85190bd21c1c436839b046605e40bb8733024a0ab40ab84ed00de00f405781c9017e052c0b3815b0046098414083bf0d320ffc29c82e70eb60f6c19682350bda17cc10888a087ff099c2de801b080d099e00f84050b81098633980f10f8508ce2a681f38b2607220bcc2b90a2905de03785190bd21c1c01e815709da05dc0bc82830ce603c40c486e3024a21b4156826718c222a436386c90e9a16b437a4179817e0a0c33980f102f2008c0a985dc82f317543b64177850603c40c4815d02ca0e6c3d18593038a05dc156812506f603ec0bc808101f6175420d84290e3206720bbc67304ce206461587d90d7a1d2a0b2c4c90b3505760c480af039a0b5c381415789621c1a037c17700de2dc2057c189015d01be0ae85e90a32122c0bb80f30b02055c5c7816500de1c1c01e83f7081e184c0fc81f303fa00fc27684e90d6609841ff823304321e6c4278467144d0ffe39787e684c310c429a83ff16fa007c11482df0426098446947e78b9e20f42fa87e6907b173c29c85f30fcf08a4314479b843208cc4278a27145211a43d78a2a8c271464037840f004a05dc37183d50ebe1bba0b6c051009e184c29c84330be5057603785190af61b8c1ea815d004a103c0db415d82ee) (q (ReplayFast.packedGroup 6 0x8dc2f4824f049a195406180b70e9a1f0422c81470ac2166c5f3873f0c4d116622c877d0efe255a22cc96f0f02256205bc24d049e19742f881fb03ee1c9c2b68129016e18fc30c896f12d623143c9845912ee259437e86cf0da518660fd81f70f221e54461897112d21bf4367845b0b8218644b1456d849e07ec0fb81470dd61c142b689770c7e2fac4b6845b12cd1c9e4af89590c7e2554232845b12ae254c37fcbeb028d195622186548da718642e046af8d5e1b4c576877d15cd1b4e3bc877715c919562f8865d0c8219541e045db8ce2176a35dc41d15fe189232ac5e9049a093c2f8821d0cba0e3c0fd81f70dfa1b9432a86bb066e15bc2b181cc8d770e3c29185310e2e1c2c311833115fe13645c7465581820e244ad45e98be219742f486008c0715bc19b4601888619122f4c5f1043a19741c78237018619142f183c08bcb179452c878f14b517963c9879114ed04b609681468bc707ec0fb874f0dfa1b944a18a7f150e09642b58a5d066e1e2c3858a848b9b03841ce825e8b731674322455d8aba051a1c7c5cf071d167601e84ae816f1674127824d04a202dc4af459d94fa251c12e825915061e54530456d83f607dc38286eb12fa093c543453d8c4e0c7404544f3828e0cfc5f3842489bf15bc2b68646894b109424bc4af007a12aa05ac2dd091611140258143016a08dc49f846908f629bc01e8a628917253c234847b158600f455f44458be20bcc38887170a42188a218c70b0e8e147c19b440397020fee171827e8787268c052879a86cb166c0a341a5882210340d2412182ce048205ec14d0179047e1eb811e860300c404742d182ce073a13cc5c50e4a1f4a0f0c3970f7d06960188081003d068e414802500462ff42e28b70832b085c515416d89e6051a0a0c5cf052a195209dc497094a0f3a095c71702661c1a04dc717066e158c2b78ae90276073438b8133066e15ac2b7856315d204ec4f78ae302562bbc31a8a5f013613c209dc9ef034a26aa095c717066e15ac571856315d211942b789ef02660354070809b14be04ac0ee8242826715a419b86d2825304a44ab89590f122572094c1290f2a1e344bc412992de1e2c4b940b792ea1e544bd40b18b3a051a041c0f300f62fb427e407b81e6020c058803f00f603a407681fb049e09741fb802b0dc21c1c32284e90b6a16ec2de85f9099604ca03dc0b100f600ac0d1407b810603cc59980b1007e15ec03d83c10e0e0fdc26e8b7100de1b9c48640b1810603cc2bd8071018a031c0248b330a5e00ac1e087070fae048c0c982af11e101c6079857b118602c40418071003d02c601583ce80e315ec058803d12d201c40ca840f00a207844b140b181e600ac1e083cf16e215ec373897100de11140944083891601ee1e0802b079e15ec0fd820107c6178c2f4870709da13a403d80c701da103c4b8896912c61ba437381950a9205b405b81230d7501ee1e0802b079e17a42f3820103f603cc2bd802d010601c40758b33120e243448586e708b623fc03d807d11b2234408d82a10d5a0c044884083818a2ccc4838469121501c6016802b01e615ec4b488c3032a2cca015c0f30af600f401581fb040201c447d8083005a2ccc06280eb12c1020e06380ed12c100ae015803d078215ec0a080c70106004c019843107ae2582041c0c701e615ec04184cf06ca1c040fe82d505a203b408d8125118604ec00f840300a602c2041c0c711f625840748082828300ac01e80f3078215ec016814107ae23ec00f8b33018a2584034858106ca0f0c3804141805a03cc2bd8b710f7a0d9438081f105aa0b5c08d8bcb042a1c9411580731412236451a8385050a1d24388827880e30f5c01983c10056133c1b286fb007a15ec10081f50b9a17941e38071086203b403640718e0e159c019803d078e152425d83fb01e60f0403880c70866230c00f8453018e230c2f885c109be050429b805282831a1c29c8141045224b40bf86fe89bf24dc109851680e31c1c2b38033007a0f1c2a484bb07f603cc3de8453018a230c4b7801f048a0bc4038870d126e17fc4b94431805600f407983c10af610c4016801f0b7223ec26783d706ca0f1c3de807b00fa236410a829b0e0208040758452886303a4229436583ee07ec380402b807a10e407983c10af614f41b2801f005a00ac01980c7081e0f5c4b08afb160e137c07683fb08621ba412e82590e621efa1b2c57b078200f429e80f30026100c3008b0707ae1e84062897101d201ac036804b0f7a28cc58983c706ca085430185cd0976132c12e8b290e0e19ac39385670a711e865998083018e25c2300c013007a03cc1e0857b0dd21b9c26786011666020c06389608c0300f4062896101d201b457d88b5008114f648688fb0dce133a1b2cb710f7a1b9c5198b130c022c920d1c3c1096a06541e7803f00de14f20cac3c10af6031421c83cf096a1b84383806f09d2068c074803f01d607ec127825d07ee191401885bd0bee065407982f1003d06562bd812f032a08dc4cb41a392e21ba437381a30d7604bc48d41a38246246c496817f0346026c4ab8365127d1aee4a580e5055e1aec3b08974832b15ec06289bd12361ba43b081948a7b15ec29e8b1d01d61b9c0fd87a08f3700b43f4476d804a20d217ec0250b920ee41a688970e52218442287db0cde12d437382fc8eb7) (ReplayFast.packedGroup 6 0x261a0ccc56f033214dc18f41ab842e030449941338712025404281ab13f60ea4332825f042e04ca1d4c57f03ce29620d5c1ab0a3e148c18fc337078106ae0d5808504b602dc12c80a9012a07dc25584ad0a5610d41f8857d042e28020d5c08504b602dc1d48259015202540e081f7095a0bd4042825b016e09640548095075207040fb857d140229dc2ff864514f616ec189832303560e34170831e83ef21bc0a341c1884605c404540a9812a0214319863f0152070412f81f7073a02dc22141f7815218fc04a80850e46085416e8a0513f21c2c3a3852505e50706054863f0c6602540428133042e09640428a03038219341c480e08267037c06d80b78c9a15fc0f38a76815308dc2294095810a095412b8253012a04cc0fb80a9043608dc39182dd088a1124326895915de02dc23cc70b0cf9111628d84ab0e9612b20fbc133012a092c129825704aa02140fd81f703de296c52c88dd0bca19343c48a5d14be1c2c22284790956153c3a086a288f3111c20583370d9d111635085d90e0a1d041f8854f095d02a6099809504a6095c12a8085046e02a409485270892193457284790889149e12a824b010a04cc04a825304ae146c255852b0a92149a295c5f90c89149e12b813304aa021412980950a3612ac29383ce815309541258237010a04cc04a825304ae02a432283cf0bf2146c255854f0a4f10d41df451b8c9a256456f846715c902a6224844d082219340548ad682670254125825304ae0214099851b04361c8c1d58a5f15de08dc326844887571c2c1d5451b8496094c12b8255010a07bc1188453046e296c49e864d091a146a099c0850bde0254125825304ae0954108874d02661eb411b8b9d14b6295c49e882d0c9a025c1ae89df05ba086c06081b9138e016452a813f89320f3a099c24b04aa04cc02480b882670254125825304ae021409984110c9a04fc56b4133810a17bc2d081328a3729542fe805914be0ca44e34133879e0f5404a824b04a6095c108808509e20f9c32285c708262db42fb8ad70a2604cc4408ad90f06183226cc0f716ba1b4204ac24b04aa0e2404a823708a612ee0c380ba88fb12ec29c43418ade15ac05d4095870e0e24129825506821c2c194809508fa0cda04ac38706820c6c04a87910f2a092c26c8a79149a1b5419c8a4089b30e1c1a0831b0e1602543c88085049615143a084d90d4629421a0c0950f221e2c3ca83870712092c0fd81f714f62a140a387050e061d8c36a8a4506820ce44f28a530372050c17b83151332039204ac085070e17bc108821b008a082c5da887d0496095c12a89410a36149c54080950f1a0cdc2b18a768a4f084438e83290c1601644e440958a3602141c385ef0422086c022820b176a21f437982570496238c12a8a810e3e1e1c33a85d514fe102c36a80951486278419c8a4f02860bdc460451b870e092c12b80850e2e1c4c3858a4f15020b8438f84f3852a03f436844d985c22302252c21702cd0cf61c48a1314720cf43c689dd037228c223ec56f0ac6072a23dc70b066111d60248b5480b702ac02d895e88b30e241c3816683572934527893b0f1206ac529832313891146212853c85a307ec0fb86eb0e0a2b9a0f3c1470b4a147c2d1413f828e02d45f584510c8d0216042823b0cba17c42298644816f02dc56b845d08a62b7a05bc47b08ea11a4566803d15a5021632e85f1016e0e1c16e82d1010a093c126824b00e6084c09f81e709be2adc23a8ab883cf0b741c381fb03f22c0422c81e7028e02d41fb83d70a562ad222cc46708fa11e456f8445807a2b420f3cae508f611a4567803d15b904fe16e83870be21c9c4a684590a56137c05acbe7028d021616880b7070e08dc0fd81f903ee079c042851b04aa094c061893c810b0b4405b82370cba12940428213018624c2042c2dd046e0214527893b08fa11d423480b51492157452540858be20bb422284df0a4a14cc025813f1602021401684d903a9129616880b705ba0e1c11b865d04b227ec52382130a56111429284a485a302dc1c3823705a2096406f824f04aa084c4fd42d1816e0e1c168824d049613cc2128213006d13ce2f8865d05ba0e1c313862509be2844109808b0aa617743858443085d137e313871105e614942ee42d1816e0b741c38237008e19742f881fb03f207dc0f382d104be24f452382110a360bb41038bb5103e137c52a8059060e1c74390813089bf197452d81fb03ee187c30e8a5f100e1e0c52e8703028d0b4605b82dd046e19742f883a904a60b44109893113f2111429b8525028604fc2ee89d9012e27fc24681c685a317c4212808b038616e205bc65d043a15b405b82d1084a037c26f862685a302dc2b685f1043a197411b864505a2189c312873f0a4215ac25284df84be0c8c04544a581b609642bf838909490b462f8865d046e08741c780b70c8a16742b6842d05a202fc06d82590bc615fc1c48a610ece12960588a5885a3097c1ce817f0afe0314494893f09be05b205bc59d0ada17c410e865d071e08dc12782d1028e129405b80c5067e13cc2a18527160112961c784250d76022c26b8bca85a3093c32e84a5049a093c2f8821d0cba0e3c16880b68b3b15b42f8865d0e9a190c3e0824f049a17a422c859d05a30314168459d884a16722f4c1470ac213cc2d184428adb17c410e865d071e))) (q (ReplayFast.packedGroup 6 0x1cc1c480db011a116409980a90706073c04ac0b5010b157c383407380420234039823701520254042809704b6094412e83a914c224f40b3874f026602dc52b84670e0e29642af80b4816f15740e18a58812f193405b8a5b049e256406281670266025c2ae81ce812f19344ac8adf0a36025c05a856513d902de12680b7073902360108073008e08dc04285ef015219341c38723042a0b7404687ad0b8a171c5da84c9103e21f4183864f1792053c204813e80e7008402480cd0476114c05c4021810a035c10b823b0152104432680950bde00840638145176a21f4327860b073a01cc12b84530c8d01ce20880730f1a1dd451b8a2f00aa051a0a2c0450bde237c106820b073a0cec1a7807304ae2bc2070c3d516dd00860228085042e02a4208864d0042009444286f28043008404280d7042e08ec054809501c205143238521089a00f41d94021808a02142f782170152104401080610fa21f6c5da8887041a162413e414584b6095c12e8073068a24e2070c045010a17bc10b80a9082219341058829176a008c43e8b3481af021405484110c9a030c2f78237042e068a055c5ef046e22c2054c4430cca02540428647049a092c0548387042a02aa054c0d7079e12640428665012a191c2f7824b049a038405481450b8e107c10b80ab0f5a0e2440581990301051606b8665012a191c125824d015202140dc80ab042e069c18f883b069a2ed444b85730aea0b6407e81c102ce0cac0a281be83830254054808501ae1994323824d049606e40558217034e0c7c41d8bb5079e126411081bf0afa0b420dfc2f5079d069e06b808503f6199404a8647049a092c0dc80ab042e0f3c24c80e103022f2c1c6802d034e046c35784710a3106e606b83cf0932199404a8647049a03841c48181012a199406b83cf09321bc41c480850c8e17bc125824d01c202a40cc880b0ae61eb416c8217063e11641a6838d06620cac44b82210e3a0a0434b4199893217bc32382350812144c18f82170382073a0cac281054a0a520a2c28110260a52070c665049e123c32340d7810a035c12c825501be03841c48217006d04fe0428723070e17bc11b821505ba1eb45da881f060e052c13882530496291c33f8a5e81af110c06b41338436022a06bc095015219940428647037212a4126824b028e035c04584590a8e02ac10a8167179605fc2cf812f0aca261a06bc095015202142f783d5042e1eb4405851301a72db41f340a98cca08ec2248646812b034c2a08145027e04cc0548095010a035c3268411032a097410b8a27126a119c51440d7837208dc06b40d3828a04fc0998235015202540428237042e066406980bb068206fc2088a27126a119c1b28a28837f19940dc81bf04bd06e633284aa8333021409f8217026608dc0a280a9012a0e240fb81990afe199406b84aa833328a450e841104b2096c2554145827e04cc11a80a9012a02140a28389033215fc0f38549086614ac12d8217143906660998235015219942958549010a04fc21a80a9087d05160a28133046e034a0a2c133015208d411b84ba827f04cc11a80a9046e012406680b8826702a404a8085026604fc0cc81b90756036c0a2864d0dfe0cf410a839d04ee097c0e5862d0ade0cdc0fc8331066a050c11982f70e3e0a52119ca73128a119c53d41f98a9e1d0433a81f9117e24f449f85c10f261a844a141f98cea07ec0fc81c311c229bc2e084630baa298c1fb8232838715e4119414588460514391821503850eae0428095015204cc09f819903720eac0a28723043211e450243ab810a02540548133027e06640dc864d0dfe085c19ec9ff1406280412e8467126106e6138833d0c9a10440dc433d8cca0384255814507561c8c10c8a0484e3036c04541b993fa29a410b825d0115066609f8133012a02142f781b9033210242a881c10e46070e502870b0e8d07060a58167171e01140118824837308542524199827e04cc054809513fe27f40cc89fb04b2096c0e1893108ba12aa0ccc085070e116420881458cca173209fc13301520254042824f04a208ec2f78047027e0e1c0cc8145029611645c782170046082c40787bb00ba019427f81c0828b066409f83870476011c04285ef0c760944126824f015202541c6821704162ed443e827704e206e40a282f701f906e61c38331065606e42e286ac83731c742f78047042e082c5da887d011a183432681b884ef1c5c23d4271881200742f7833d028a0bdc13b82710b820cd42e18b78867b1024198832b0e3a153c30687410b860f120ccc13f070e02142f7823b049a093c04a81990ae608843d682d9042e116404583310e1621720ccc13f070e0934127813301520254042880b0a26066410b8459011607142b7833d079e060405a8498867b0214127824d012a022c18f86ff039d0c7e204898f083d066609f823b04a2093412781330332203c3dd8387008e02a404281c5029611645c7802300ba019406181c1881206e620983e70951066609f838704a2093409980950ade0f0419b87170e160cc40dc833d0f2a1e2c51a413f849a025401b8251049a093c09980a9012a021410a821702ce022c0cc813f039d06ae5da822083331bfc28d41338152025404283890266093c1268251047606ac01b82150332079c28d419982fe0e2404a81c103ee06644f5892b035e) (q (ReplayFast.packedGroup 6 0xb6417082dd02f6023c054808b002a025636883270cb6189a048c055078200642128237012a0b6417082dd02f602a4075817f0e9e008407e827f05620af412183ad14c202444ef40eb884a037419f40a9803216ec2db865b0c490296157867b116d025600c865b0be20f0404a82af01fa0ab421280a50c4e18942db827f1246137c18b40a5808e006432d85f10782025415780fd055a08dc02a874f084a08440bd8207176a2e7440f882d16a20294310871d060a0a04491879b051219ea052c5b70b9e248c1408b8a812b006402a83c10e9e08dc1ac88311856109404a85b10939015600c838901ba015204ac0470032196c2f8882f10621d44615849d040e16b410886510b9e1892046cb81124502160a38571015a1bac3cc40798032112202ac019084a0e241c3833e8033015400c84f10a1e2dba03ac0fd12461b642dd85b701510156010801900ea10e4042808d00aa079c04a811907810156010801900ea10e4042808d0c9a0f3c43d8411042e015433583c10dd201e408c86ff16290156208864d0af207d42f3822d14560154518409580ea10e41e785e703fe0214326857900420e240f383ad15c9023604683ce810b006403a8439079e0214046c06f09ba13c2042c5f10af2023405283c1012a243425a8b230ad20cdc38980850831023604680a58dd20f02046c3c100f301d421c857900321d3c59581e709e2157c2cd80b50a8e2c644ea807907f204da042c5230a6214d438587170e262ca4563872105c21354149407580ea0294042801908a601cc0464075803201d2052c0190dd201d627581e50032114c052857900420f3c48383d500e9021605280190af200843a7845316de13ac1ea81e5120e01d603a80850941029600c85790dd602943a7845300e613ac07540a5814a0f02075c1e51639029637580190df6114c046c579163a02545904089920e00f447d40858c9a19ac582803d163501d633a8579007a179c4838b1b097e19342f84019878208dc3a780750032051c38384ed0af21ba405a808514fa2cac31b8072810b18d4319807314f101d60a38075078101e659089f708ba06f44be40758032023403c86350e9e01d43748579007a01cc59540798042006403c8085011a17c401e8649028e15e41e080950266029404440b78ad21c1a052c5230a621c4c2e085cf09a22bfa04ac5630b36148c19b408d8042006403c808507820f3c3a7844f0c6618dc0a380210af20234061840f007607944ba408d8ba20f5c11b8a64810b1044206866b00620f8c2f083c680f300640108079010a19ac2f383ce810b02141e085f1012a023404bc6e9028d025603c8072811b1d3c58c89030b821c4c044c70709da0cda042c3c10b9e1b9400c874f00f201cc58c8635046e29aa040c6fb028d01e600c86330c6e051411b8a6c803301e405b801880f3051c03ac08503c901a62b089ae803302540108097046e00641c3806900ea0e9c0f4824314de116c533407595ba116c56a4069870e08dc0108a7715ca090c0f483a68033008404a8097033204cc00c817b0c9a2c6c588845d081a0294018808100d6007a00cc021012a025c0cc807500322c44326808d0c4e156c385870700e61cfc2b48079162500660108095012e066403a804d003208dc09980690c9a103453b83cf04861c1c03983e316d6077459281190dd619d4113876709ce029a034c075012a008404b819900d2022c313855b0e7e1cb4044845b08da17c45818625007e18ac57f83f7028d02262f8870700e619042b48b2500f31bac130407580d2008404a8097033204cc6358031005a01d40d286270e7e0f3c5e183d280eb008404a8097033208dc5888a670c9a023431d80750c4901a60108095012e06640b380c5014a03ac03c8069005204fc044419981860294073813f807e0f3a052c96f12d2116c4b14097812e0b740524097812e068c09f864d012a05ec19f862701160e24062832312ad029604b81a3027e193404a848b014a05ec29e40a5808e08dc2f88439012a137c1768211040e203c5da87e5103e02940cc813117160a2414080f70f350666176871105e614943a281d4812f068c09f864d012e00f43de4097827e00f40cc846d034e2c2c31f8096834f00843bf87770ee22b3c5838b0905ae0eb41d381bb062627cc1a88abe833300f404a819915f5068e09f864d012a008406181a312c6039c01f8afb033200ee57f803a8347030c09f864d00420254236840f15fe00ec01e89608077039c01d803f078d04fe1e0874f034e2c9a04ac0950aba02dc09f81a3034f18fc2c541a3827e02dc04a855d164e05163a783c0827f02dc04a855d004219341e0874f027e18fc12181eb028a2c0401e8b0b03330f5c0a341458186039c4ba413f8782193401080950aba02dc09982370e9e29f42b583370e261c2c2058a7b0b9e172c3c5878314b229e416b86fc8267074c11b824311c102a618983da812f08dc5314095878202a432685f1012e02542048021026611942348461028e0f3c25a86e900e61b844868971066e00fc38980e70b822c042df85ce8267051c2bc86e900e62c7206bcb81057e03f413f40b78af2051a054c095028e15e41e086e900e62c9204bc0950042191c38384dd135e19042dd824303da07741e7806f044e04640a3408d8c9a26ba039c707079e137403740218042) (ReplayFast.packedGroup 6 0x196c069813304d609a415686f9050a08fc11a813e8017055400482e1032a034c2e48019002e11241e781550016000440c834d16ad055600c801708920f3c170865b0be2034c00181a510321a0440f8103008a068c078815507cd068e06981a50d02224440c8c2b026600640d18aff083a06ac3968620802f0b84069801718c222a41e082af012106ae57f841d0d760fc431084cb0dd61c743a28199971a1a32069c2e101a5063e22183de828b0a842bb40d3828a034a098c5c710b1005e0cc801681a7034c63088a907820abc04a814681a7034c1e040ef835620ea069c18f0332005c09980ef00060abc46a8bbf01e2034c098883b098e0f2404a40d38e9e000c00c838902fe0d6c41788310a2631443c28439079e0f5406941318aee00cc2e38130802f17c400b418f837200640c784090006009422483cf07aa06ec41d83b4837700640dc80790cb617c40a2838f0422000c02282e1176a081c11a86f8831f06e40c7807985c201e20c7c019028a069a03cc003008a085c2f78079041a0f3c0c7880a8373006403c83de834f196c1ba41a5802e006422483cf05c2196c09982c90346107435d83f303660fc401981450dd60c940d241a38b92000c012801908920f3c1ea83c1055e2134048413f883a1aec1f983f503660fc4108832905461c74375820710163154348828700660a6a00bc1a701e2005c1e08237028a0b84001804302661d3c15786e5012209940d188a5113e22a41408b8f0aee30ac39d876f0066081c1ac85c904220e0c346871d0669005e11b814505c2000c02180190cb604cc1ba838f0542102420e8211040e202c4078bb50ea21f9425b85770eda005c26385a7027e12820d3c2e1032906961948321063615dc14d83890e0a2aea0d1c003071205fc25b8c3506ad066e01180f109650666004819591aa0f020c7c3d50a262db204ac6e90129051616d8003003201141098103103e2ed446f852c8207040c099c6730781040e00183870206084c16d858516e200941d784c7028a0f040c7813f114a0d3409985b2831f1ba415780030b5a0adc40e8094828b000c10982db0b0a0e1c08185a70b56319c4058751098e0f0409fc74f055e1ba43624137845200da099c5a90e2a0ee2081c2130206207c5da8681056e16c45d7413188260eea095c5f90b81046610c8723045e288a081c153129103be0ca82a081d72bdc3888abc819f008416940b996da021441d40a9831e1f5a052c01907cd023e13d831504fd022e2f782150f5902165da8574802b0afc04640038782000c22c8387010a0054043c02d0542177a00ac003070e021422c8383010e1c7400a82d905c2263200ac003003200541c18389070e116404280a5010e1e1c38e80dd01160a5419a8211012a22946158573066611d2045c67301e209ac63088a90129021e0018389002a006404380f1019201242248b4e810f00640018389070e1164042808b010e0bac14a874f011e163419b89c11536040c4eb408f800600641c480dd08b213ea045c003070e116400c838901ba021404383830636022c0e780190b41021e1c3867b09e5021600180150dca19bc38f85c5010e0214346833911220f2404a4087810e005438f86e50032000c1c480dd08b20e1c1c1874f005a0d240e2814705c21bec564808f1595021e00a871f0dca0064001838901ba11641c383830e9e0b64042802d069207140a381430df60bdc27c8711165d021600a80190e3e171433786e5059e1a344488bb50ae60212001c003046e021a04dc74f15ee026c5794087802a000c04380a901720d2c2e2871f0cde1b9434684f7112102e600a874f010e1b9433780a9055a0abc05c80fd0b8a1c7c1ae82d90db20a04347873b11761e640a3857d019e0b745ae40cf8032037404386e5002a1c7c33785c505021a3c44b834d11222ed400182dd02ce17bc3d68211063e022a05cc5c50e3e313c41740a9802a021c2e2871f0cde1b9404bcbe901231b9404a4087802a025c04880a90cf61d3c01082ad014a248c07e80550e460e9c13f808715ea10c457940a98122025c0018015012a22946158274812b1d3c04a4091812e000c3a782af0122025625a86c681230b8433982af113e22a45de876f11aa09941af80ef01e20a040bf879a811f1c2c30140878d4a04ac57b40558cf60a3c15889228007000c1708019002a01543378085889214a41e783d505ea0f9c1728c45102d0156001867b05b203f436882dd0529000e0248019169a005402a882f1062144c61c8c2b16aa08d422485ef041e003446a8003079e0f5443a88d680ab012400c8b4d02321d3c1ac835d055a0abc0be8514802b006421283c10e9e01540488b4d009203ac0428211011e005401682af0c1e03c45de8405105a05f454b8358810b02540758091009200645a6805507821d3c212865b0892033c2b881470dd202a4043814b010a02e408cc23516a902e6476835c810b196c2f88425105a0dc438788b9060e021438e813081530f3c1ea8049111202e425a817d046a14041ae876f10d1005604a801901222d34212808f01520054017802d0be2196c26f862504fe1b440cd85ce812b00642128091169a05ec045814b0602117c1e08095055e224c2f882ba812b00640488b4d084a05ec0478015011602a404a865b08a1025600c809481d700640488b4d084a)))) (q (q (ReplayFast.packedGroup 6 0xf04337801480af002c37083cf028e014e27e807a8043002c1e78147010602fc001800b0782051c25a80210a52061c089804501762224156823506920b7410982071016144c3a88c5500a61b5c0ea40538cde1b9c363874d0f9221ca010c0030e0e13a400580730dc20f040a380fd018614bc025804d0f36185414c82dd0cde1b9c00a88730eb214e4179842d158a1174560400b801600f421c83c1028e03f46068b6f0e0e1b842258043018613a401080570066007c02c811b027a014a02cc021028e0f0421c800b0dc2112c01e8b6f0086030c38384e900ae00cc1a48b7100b2104433786e70f95016638384e90dc203f46068aff0be21704341826f1146060c092405787ae00942078057076a15e442287db00c2017c108814b00b219ec0ea84cd04320a4a02cc66f0dce1344400854b16ba0ff202bc3d7081e120425384e080431b8400c81468017051c370803d0016006627e802a8017185438384e90a5e012c6068355078203f40b0879b05320a5c146866f0dce00640bc800b002a150426887bc803303f40c48123000600543de85f10cb2134442585230a960bcc31085b704fd005616e857302721f22005c0fd024a05e40e481c7057a09b4001823705ba0e8c06c806d00d6080c12189f90cbe294410a87ab0c4d001e11b82dd040d000e00c80070016029400a874f00060e0c1c483870aee0254019818b019e00840c0813b028e1bc438381230962039426886fb0a962cac3c68b2e8043051c2c88707024612c426880e4800703ac0108007014a00543a7800b00061b7437280b701022bd2001c00b012e015c0108007014a00543a780f70006006418e831901362bdc02c8aeb0f122bc44d6813b035e257a02cc49500b6040a02bc021000e029400a874f0006006403a80b713a2015c4af80590207168456d40758042001c05280150e9e002c00c849500ae033c2b4856f0ab1015e4e88aeb035226b2010c097000e029400a874f001603dc0018019004202dc07583ad03fa07fc0f481f100aa0ac416b899f0dca1b642dd85b706260c3c1888b2f1476275438f80570c5201d424f897c81d71c1c04b8095030e05f400380a5002a1d3c00580f709ba048c07286d905b208dc1ae882f10621d4461587a70d85025600580a50aee001c07b8125055a00cc04a80148137033c2b4856f024d025e00380a5002a1d3c00580f70042025c1d3805505620b5c39086e504f61a0c4068b2f18e6033a04bc007014a00543a780030042040c01b80b7012e1ba457a86fb00aa1c0c0fa8228812f002c05b8007014a00543a784c101d6052c26380b7000e029400a874f001603dc390809715ee1b44341809a81d72a544e882fb05fe131c075850a816f02dc06741038426000a067c007014a005400580f7066e1b043ad40a5800e002c5ae8387019e0a5c0018021042604da04ac0070006006422183cf05ea1d5c61d809481230b941f34017884214e2005c0a5002e0f04372866f000e03f40058003004600642f8865b02060a0408c871d064a0c5c35d85c90ffa1a4c20488910c4a0f242db898b0121046608182810032002c32d85f1014a005c1e086e50cde001c07e80030046042c2e486931122225c1e4834d01220eec15684090c4e18842db808e82070064005865b0be202941e08017000e03f400180230206042c2e481190812105421083bb10762ed41e48091055a248c36c85b70d061a1416c82e90c46011429c8211088e081c11a86448233006400581030216196c2f883c1002e001c07e80030c4e188410885b7008a248c36882ad05b20244452834d18560b9410383d5046e1652085c65b0be210740d94103814a002c39f8017028e034e0b587068173172404240a5802e0f043728003070e1c841448153014a034c05c8a9281a71d3c00380fd00420e9c15882d70db22a6463986c081730e1c3a780b9152902960018153002e1c841c383c10dca1d3c06780a515e62bd405cc70b0135029616a82ab03ea1bf204dc3870e9e1d1428f8553066e274204bc721070e1b943a7809b0e221d1428f85530d82274200bc00703aa002e0038003001619ec04b88870ed2005c046c2190119025e00180970b8e104c3088017800e002c14a80970cf6000c07e80170da20f5421e40978006085c00580070032008400b83f107e60fd404b8295019e0e1c1178036812f015407e85d50cf6248c36882bf18fa1acc01a81db0f8a08bc18d408d81fa054c185400b812e002c337866d0b621c7c2e28003000e303407e82bf011a1ed40528815011e0c5c186880b176a085c5118c5510fa181c3c88696814b000c01083870e86033c08c4097801619bc00380d6810b311c172400b80161bac0a3400b8016000c40a880b18aa1c7c2e2868c80171c7c2e2800701fa035c372800b0d1e22441e48091055a09fc3418685028e1bec372874f09aa147c2a58337165d01e60a6810a8017001c06b86e501fa1c7c2e282810db20ab404b40078016001c0018079002e0f5405c401780321bd2005c0d3000e1c7c2e28133014a002c00b88911782131200bc019079e112404280068017001c0698133050e1434448868106a5001e0698133003217c432d801705c211241e7800b083a1aec1f881b30dd61c7400388190d0230ac40f889102060662003c00b0be2006400b8449079e0554003800905c2) (q (ReplayFast.packedGroup 6 0x84410b81670e6a0a9c198409180ea002c07e82b9111e04d433786e70b8a1a4c44c84b50f9a02440c780a5019706240bc40a5825e15ec282409b872a06240eb4079825e01e2048c0fd111e002c373866f00ea171415c81350d26225c1a683af004e047c047cb570de901d602b800b01fa051c0488075004e023c336867b096a026c15c813507960f541eb86f4813716dc2dd800316e6026c0bd80a50812103c33340a58b6e19ec04d82370422000c2e480470776032c41d8897114a2ed43d682070cb216b416c80a48137000c28b408f828e002c03a80270122015c07e8c0d10fe000c2f8809b081212d432c808f0a2e0e3c2e1866f077620ec1a68bb50792225c34982810f6a1b4415682d90f4e1b22047c87f000603f402b814700ea002c01385f10136102425a8659012208740478237055a0af412180cb114a1b1c3a6864281970d3461587090775026e43f8003028e002c03a84d7008101d603a8aff0be230342e040758016051c03a867b0d0a026c02c40a58cf619b42dd809117fe2e843a682ad0c861b6411a82810e121a4a03ac1470122015c00580fd0006223c43f86fb0b761a1403a8579010b026c042873f09a9026e21384d4810b2bfc0d9862904ae05ec01d80c3079a25c203ac10b083a2bfc39f83e716b501665b9805a80af051c318800300ae03f402c88d7010a104410b84b516de01bc01e87070dc20f941f184e9013601d42d385af014a09fc36882ad057a0a04148899f0476198c323874d052a02de373869311ee2242052c8d7001603f460685bb0d061f1c05286d918fa00d400f8051009e14e439c854d065e0e840768176814b0a44145826f121101d62f780750cda19ec37385c5014a1e742d98281112e1a4a052c3bf1209026e022800b00460b6440a8805101e052c0a687bb0742061c28e8060812f140426e8100810b18c40018b7300b2016c040c3bf16dd0166318800300ae002c1eb80590cde1b9c2e4808505ca1c74394886101f20e8404084b50cb214042b887bf00de2dba040c6310006015c02c86e707ae002c172872910c203e41d0866f07960a042e480850e3a0204196832f0422052c0b380451709016602b83d70c62000c07e8c0d0cf61ccc14a86d1012e050402c87c4812f03f433d82950da200e415e86310006015402b83d70016009c37186f70d4e020404b840f008a0ed442287db08ae061c25a8517036e0a8c18c857101a2071a04bc00302f6145a04ac3a10c2d020602b83d70016009c3188003081a10f425a81b70ae215ec0c380cb0241016e2f886590365015e07e848700ae10e41e7805b07cd01d636882950b8a1ffa02dc0fd0016015c21c805b010212d40018075079e0f5460680270b8e0ee439488610a0e1b8c373867b0e660a543e280590da10206005805b000601d402b8439079e0f5404884b500062dcc040810a81231b8c373867b0281020628380ff10ca10241a682e5034d01d6097807480b7015c21c81be80af051c2ca86310006002c25a8075025e015c02d4075874203540c3899280b703f433d82950da200e42ca863100061ccc5ec83d50892002c4d889b5136e048c4c4805b134e0c441d0830f130626440a685ff1159016e07e867b052a1b446068343068e26544dc863b0b8211542e78059887a240202bc3d50dce141c432834d012100e633d88ae800f010c0034013847a077a005c0130016110a00bc4250c49004e00b852f009601346068355079e002c17a80130572000c15f82bd01fa1c1c3708bd909d200e45a086450eb2090c29c80df0846163c25540398c2a14bc026802d181a16d42dd85f1048a1334010c66f0dce005200bc3cf00160f9c00982bf05720ab41ea84b50eae20ec5da80170b7617c410b88df087a136200bc3cf07ce1d5c41d83c900060bd41ea8b410e9a1b1c37386dd087a0752009c3cf07aa002c07e80e507820bd41f3866f0dce172401c84ed09d2049402b802507720d3444b86930d1a0a0438e827b0db201642dd85b70d06050c009843d0cb6008400b862080af03f41e783d500160bd407283e707d200e426e83c10dce015c092817d0a0215c427485c9075e19bc1f58c0d005a0d5430a804700b20a043498891112e2fc41a6888316ae1bb4000840900b612ac05f80df013a1f7c11a81de80db16ec1fd85f080b7192c32d85ef04f101663d8811a80af039400583e70b920ebc17a83c10dce19bc1ea80fd181a217c4328861176a0d3439d8b570dda1a4c346802508120a0438e835504f61b642dd85b7015a2f6431087250ee500fe109869c800f084c00340218bea2022005c14701fa002c1e786e100420ae402982f880431c1c27486e100160f3c1ea80fd181a000c0108057007e14a4022805900662dc400f8349009e0144109805b08221714392883311bd016e4398759083501662948025081e138442287db00c2017c1088213042e052c5ae83a10bf500fe02b802100061c1c274800b079e0f541e0814700b200fc206805b004a02aa02dc0fd0f36185416e83e1053100fe03983cf0be2075432c86e70c8a016c01f842b07ee14bc036806b0c55016e4b6897708b6212c4b340598042000c38384e9001601cc37083cf0782051c07e8c0d00660f945b8801f0dce01642f8865910e619143ac82f1085625b44bb845b049101661e0814700ae00cc5b886e70692) (ReplayFast.packedGroup 6 0x822010c0030e5e173c00380f111aa19d437786b1050209a40998006803f008c05d80bf01aa0534097808d0211002e22483de800f001c02e83cf004203f46068b330052012446b8147001607ec066823b00e9002e00f800b028e001c01088d7006a0f0403c81d5042a015401f805d10f60e1407e8c0d166600bc1d2822b006d01e614486e70cde0f2a03ac3f716a901760038452806b0f541eb85948043025400f800b02a600d4010867b04260174251815680bb0754010c0350016007c0a98147012a017436f840f108a1f6c3558985001a008202ec01f0426051c005801f0512001c02e8079030e03f40a98125055a0afc08084dd012a247c33786e70512054c16e808106121c943cb80748103207c4118bb518aa319c34940758be22bfc16e828902a602043bd405d828e002c01a801f02a6025400387f30d561d4c2cb88691136208c0558aff008a019402e80c708de11cc0c380970dce201a01ac075008a00d2055c00b003e0a240a387250b8a0c2434b82d90dce035a03ac213003d00d600380fd090e002c00f8153000e01d414082890156037c2ea80cb03de00d411781da81bf2e142248368819702ac03a82810016007c144867b124603f444582d90006054c0a38095000e237c1188805101e102420987bb00ba165405f803d07e60fd463e866909561664097817312fd02ae03a800b003e0a240ea40758782001c22483cf07aa000c005801f028e025416e807503aa0f3c1ea800b003e054c5c283e680eb054c373866f05fa01d405587250f921fec18440ab97b217c40858aff16ea1fec3bd4095800e002c011802711ad023644a87f280db01241e8403f800e18c200ac3d507ae1ef2003c007002a0752003c06d00160234011801f0512001c04a87f30b2e00fc00380ca812b002c03c80ca811b0f04337808d0016007c1448015000e1ef4580868907aa0f9c373809510c203e406540958e761a4402dc71d0e42016a046c08d0cde0f02046c3c1011a0f0400382b901fa02541eb83b0812b002c00f828907961b9c0a3408d8016007c144806d0dce012a036c00707dd005600a80fd000e0ae400f800b00da1c8c10a8095103e2244055882104f6023429f82d90502052c0a783050312037430940ab8e4619b433d8b8105121714372868e812b2ed40368015000e0ae400f800b01fa011c171840311162084336867b0dca012a036c0070ec2005415c800b01fa1bd42218b4107aa0f9c02380270b8e1ecc0364015800e002c05580df028e025408f867b107620845da801481bf02ac206800b01a3009c1e0814707ae12d4067c6e90ebd02ae003801f001603f460680cf0782051c38386e10af213a405586e90e461d0c37d8b290a8205aa067c007003e002c07e8c0d0e0e1b842748095015719ec2ea882102560b640ad40958782051c25a80070ec20ae400f800b0e4a171433786e70d1a224444c8bb50f9a02940c4839b06f6005602382e2800f007c00580150046054c4d08007031d01d6204841d04321c942e280650ff21a52010c21300c9001e00a801f0042001c41d402180160054011801f02a600842e4806b01160b92035c0430186103c3f84007976a001a010c00b003e00540a98023000607540558bd90432000c16e87f5100a02fc06084090b32125a00ac147002a0754010801f001601d4035811e80eb005433d80310992175407e8c0d0e0e1b8413384e9048900561e0801f0cde051c37380150782051c373866f0016007c1448021000617c432c870709d201d444b834d01220f5c172409195fe2c0436540758d261b6c5ba85c916021882010c14700ea008428886f50016171c013801f07aa0ee4035c06b1075008603a83c10042007a03ac3c10006007c005842500820a24337807515fe051c37383cb01170f5437a407580061094020866f046e17c45ec8621002e1c74108804705ba081c4058c550d221a5437384e480d72ed404540178be2005a02bc1230391007e1e0801f028d00e6060839e803f01d402b800b003e00e43b9880b0a261bd422183df07aa0136013887480971bd41ea83cb07cd00e607e800b111a007c37a870717460f9a00fc00b012201d402b80fd007201ac00f888d096a17bc001866f0dce171405283a102ce012c39c80d280970cc419782110502211c3d6401f80ea01ac2f780390122000c1ff800b00ae03f4606885f10ca21845da834d0e761eb4110811f0e0e1b84108866f0dce171401884e916ea1a4c00f8281009a012c26d81710a7101ae03a800b0122025402b403980720244001807507fe002c02b80fd181a0ba43b982731016144c3aa811f0e0e1b84274812300d6025601180aa80d712d4018801f009a029c29c86e702e202941d081f28073024400180750016015c07e8c0d007219bc37380cf05021b643b984b510162ed4289875518aa21f43ee80a516ea1c1c1d080d1020a02ac04a803102ce007c0b5806b0b26073a055c411018602aa068c5ef0b8a141c282847708d62f142528608819f01d401c85c50dce19bc048800307fe002c02b80fd0d26224444c8bf10f9a1c1c37084b509d2029406784390896049400183a102fa060c29c859302d2073c05f83d8819f002c048800300721b9c44c87cd00ea015c44884b5014a03f45da87730e0e13a43708897069a1f741ff81250306000c1d085ef0f5a))) (q (q (ReplayFast.packedGroup 6 0x1ba437080c3008a0f3c03a844b0c6e041c436803b081202d424289f514f2243c4288099002100ee061803b013e25c2050c02301e2134a049c0650046000c20783d7076a211439487db10c222ac25a8b9f0ec219641cd80cd0f6e1b8c280406580ca051a045c007050e19cc001881b11320b2c08b869505be1b8c372871d03c10196032804b8dce001c14386730095019632d80450046001c33985f10006173c02b862302161884108840901160ed442287db00c2019405f8093029a1c62049c023008a001c33980570be2196c2e7862304221884204810b01160ed442287db00ca054c030883b082a10841d780f10006101c01c86f508861b841f4809303120e5424c87d915c206744364097856e0b7c5d88838811f00ac0b6805513e22b340cf89d280bf025c1de8480809b000c07d8148806f000c162400f855a0992002c0a90f9d000e00382e1000e0014050814700be0f0437380af096a0abc0018037009a2efc1328281017a204400780d5006615dc029853b0ae608445b9815c80a71b840298b6e801f02f440883c1000e00dc46a800f001a0abc5df8147096a0014373800317b2110c047883b07922e8436385ad0e9a1fb410740d5800e00140a380a100be1b9c05782af00060f5c1dc883b0e520f244308ba10a0216b42b8857b093a058a05ec00701420f04157803704ca0a0446a800f00122efc0268005028e017c37380af096a22a44228ba10b5a02f411b849d101e1f9406a83b907ae023e02f808e81ab03cc0a3818f00660f0c2bb808300e902f600383c1055e00140a386e7096a22a4363874d108a1b8402f800316de114c5ab88730fba00cc0298576806f001c00280a1028e017c1e086e7015e12d437082af000620646308c2b11522e8436385ad0e9a12745b7845310e619e443d8053006d02be1438c4d0595017e02f83cf000e001417085a90b4e051c1e082af08a612d40c2849c80bf001c00282e10b8a16a42d3814700060f0401e82af0cb217c425a8645174208d4452889f18562ef4107800d11a901762a0836480af03c438e873d02a60b7c14182131225007634c801c8043030c2bd812f016203a448d401d80ae008c37180210b9e1aa402f84c30972132425a8007015e02f406a82ad003a209c02e80df06f6035c1c182df0506084c18140df8dc20f3c2258761070221b206bc37b07261c0c1cb405d832606240cb8191018601742bd815881ab02f401080570d52017c26184b9099212d405780070ce603c401186e301ae007440d88a704d61b1c06a82df0e9a1c0c37083cf089617c438d84410725007600380f10042173c12387cd021e02941418189003a0dfc1ca85c106f617d42f98c730a71035e003867301e2008c371802105661c0c06a88a5114e165c123810f0506194a06ac5cf0d921b1c2d68b6f0e9a2e6c5dd80410186084411a8409105102f601080570d52017c26184b9099202bc37180bd05660d9c1b58703177502f601084b50046001c33980d510d202940c485cf0179035616c800701e200842e786ab18c20424135812f055a062405ec1d9003b007409240af8296054c0a6837f072a0cbc17383cf0896124a02fc6e3004201140a3840f004612d41eb83b5036e21142b885790af61f6c0578189017e02f402f40578dc600842e780cb16e20f3c0128699098e12f426684b507ae04541da81b711f22be441d85710af215ec2e08567176a0e6c2f684010be624bc04a815f00ad028633880048003010c3ea87e10142000403040cd8ae215ec0d040cb881e2dc2064c5c90cde1b9c62986de816f02541e7802b00ef132c03b40ab8dca1a1c291870d06ca2ca2054cbd1022d028e33780b680170854005406b804a01aa04fc165028d02764358bca812f008c22b405b8e4a016a00bc65b002d025607982f8811b1ad41204081818621c201ac02d006901e6079880280ef12440a3407588720f3a036c5f50369019e033848c80bb13f40a34055917a051a026c5570009004e1608012807f1574246403597960a6a002c0050781002e2f785c7081a21dc30440058042001407880c9001500be04583b88017008400280f105c2235440c834d001600bc5b784f116d600f42ea82af0ce600d427684c90e6a21ec0588381025e15ec4678076806b03c4317402f875e038435f400b804216541ea804d0015001626380f3055e19cc01080050b5a0b840178281053a0a84132881918560adc11082ed06aa23bc0e982c6805f001417085ad00422dc4017813110762ed434088d5001a3072017c00516e20abc1708715096a03cc010879b005e00dc01a817f0aea032411b80470d6e202c4078b9d00121d543f2882d013a0d5c0d881ad0a1100de221870700060d545a6806d0b7a02a4091802909f223ba01ac2af05c203cc01080350f3605fc2ba823706c100d65b880f3004203bc098400585c200843398b710b8e0ebc38a85ef0f3e160c0518005001a20ec4058131076e15d41068409081a085422f402f8af6020c5b783cf0872027a014c44316810086001872f0b9e2e6c0ea82e107820abc0178819177e051c0108715008210241088b71076a20ec5da8028805f30ac001872f0b9e2e6c0ea8211005317c4001865905c214ec229875d0c8a00a411a800d040d00a6157867305c2235463088a90a76114c25a86410c8a1d3411a86cd0b5a) (ReplayFast.packedGroup 6 0xf3a008c01f00020024023802b008200cc0038673008610442bb814505021b9c2e286931122225c5da83c91106004401c4047803e00240618001082208640208047010603a40388151079e15840b680551249011e079800303122dc4003867300021b9c2e28725050a1a3c5b388970792220c5b4816e8083030c02183d70039007e1e08023000e03c400480c3008600042088673003e00ac03087d10faa1f6c5da83c90ea6221c00882050073001c3398001000606241ca85ef18460df41bc874d0ec20ab432686e911d21b12015c2170001007e0038015800200242088604801300040018009002a064c12084490b2a085c42b80bb07aa01140278051017e04ec323876b0eca0074265847c803b009420983ed16d9005600a83c0802f2e3c00b40158012000400186f50886063c25a83d5004a104c5b6883b108a2ed43ed80110fd61ba400a809d002e15f40db4017800606241ca8037092a072200ac6f507aa00040c78b6d10762ed435e80068013005400483c0802b001c07880010006064c1208449042e011400f4009800e1bd40c7800907aa1b9c2ed40118002000c10b808c8013010c0008003000e1bd40c784b507aa104c09888450fb61aac01c818903360e5400486e30dd22f642cc85868013008c0db8571039a072405f863c80030f040a38001001203cc0018017002a007401580351796010402c879b03120e5401b829f039203642a0801106ca1dac03440418002002401a817b0006078c28b85cb0e0100ae00e8017001217c400180070dc21c1c25a84e900561ef457f803d00b61f62015c007050a1b9c00480150ce6000c2e488370d261c7439088990ec219640668866803b173c00b8001001200b42f886e100820f3c00e817b0576051428b80b50055010625a85cf001200042f88003007a01bc3ec86e90af201040f3807a80831b8401680f302c21a2c2e084cd06ca243200ec00700120b7c38384e90dc2173c00b8015000200b407985f100060f3c03a844b003a0aa403f824511e6011c020869f08120db41b38363011e0252023c57906ca022200ec3cf0dc2173c0048015000200b407985f10cb21ba400e816109c600aa00ec5810d1623f42e04017808e002420b865b000200b42f880030026001c37a8443031e1b8438383e907d6180400e83d509d226bc3ec8239002e1d9405685d3016620dc14d8202808f00242e78017003b002410f82250cb600040254009828e001c33985f1008e002407084b500921b9c02b8aff0039016637385790df6079c03d8b0680af0114001840f0b7e20042b8857b0af21d8432c8736809300045b880470012015c01fc0030482114c04040098002011c02c804900662bfc00186e10e0e002402e80b7078e0acc091803f0ec219645b98517072e078c5fc870102da08045d38036807f1b9c37d803e80bb00cc57f80030026020c1f283e3031200dc43183bf0d7100fe38386e10066000c00383cf016e10a41e382ad02460b3401f85550ced002638384e90dc2011c02c804915fe030c02280070ce617c4001821305be0a1402d869f0fb208d421c820703a2202c004817480b71b9c2bc87210df602ac2e0890d025a2452024c6e70186011400386730006009436f840f07ae03242e48049108a1ca41a6828100d61f6c43088970296018434684b504221c745cf8397066901660008b71008e030c02bc007008e000426780cb00921cf400180570ec2196402083970fb2019c5fc4057896a133c0658025019d0126012804504260b7c03087d10faa2ed42898c670875011e2f880030cb6011c1208600808f063c02485c9004a0ebc373865b000e19cc00186f5088612d45ab89af0fb220ec1a6874d008e0f2444b82630d8d0126000865b0be201241c7821d0446196c025c0f30be2000c37a844307d20fac30089af09de0ddc09240498be2000c02487610051012600382df008f1ba432d800101e617c400186f508860fa41f58601135e08e41b9836f06ee025443680c101c62542000c001028d00ee024845310ad0006000803b002a001c33985f1008e1b9c2ed8aff1602012c0bd86290a96034a025c007050e1a6c02d83dc808f000401d80070ce617c42e780470d3605ec15d8517081203445804047800200ec00a881910360d343e68707096a13a40238b9f0121011e01383b5173e1024020403b8002000c01d8449107d00ee02580470002109432d80070ce617c42e78375002e1a6c16f8211103230ac10382350c01000600081468043031c02f40118006004c32e86570405000603280070be2004414380c915fe000400ec0030482001c229870710ae1924274801b0eca1a1c2e04001800e19cc03280c30142004414380c915fe1b9c01185f100061c1c274801d0a2e016434f87d90422102411a8439105200042d4899c803b1b9c2bc86fb01090046003867300ae024c0088003048217c422986e110ae192402780510eca249a008c0650186000c383801d002206240748176803b001c33980a100ae019400187d903c600f437b801c80231b84003867300ca030c05080570126173c01180f10be2000c37485790022188c310806d043a102421380b5020e00844368b25059a2ca41ca878b15cd0086061820101ce00841ca8128802315e437484b50dc2030c008806f07ca2c7c02e89708023195c32e864b0af2)) (q (ReplayFast.packedGroup 5 0xcc2006c70709d21b840068083001f00641e7400d80122f2c0168003031205141ca84370391001e0058005002e002420b8035005a03cc00386730002000c370870709d21bd422184b507aa0fa400686e70e02003c3b08bd900520e5c21785bb0b7a2fdc2c78244801f15f440b82b50a010036002800900162f2c043400b8016001c00280010d7a202c62a80070ce600045b886e70f91002e00783d7000210342e3800705be001433980030bde1af410a800b10f221dc405880f0c1a192c3b08c3908fe1c7400680cd018a020c03a8480801f002420b80010b8e0ebc00382df000a00b4079867300061bd422186e10e0e13a435e821510162ed42898c39103e0034007876117b200a421785bb0b7a09142668ba916ad003e391838b060a0c1c140814b0235003607980090006001c3cd80950502003a002c1470012000c0068005017e03140c480150731001600e83d50022005400680090002001c370870709d200f425a8735003e12d400386730002000c0c4839500361b9c2e28005022e02bc156889905b21f341bd8b9f0ec100760088015001a000400386e10e0e13a41e784b50896007400fc01f0dce171408b82b50149007e097857b001200c42ea84c902220e0405888cf014d007600386730002000c00d86e70b8a001405782ad05b2026a00dc0090062000c2ea84c902220e0405385bd0036013429c87650e56186a00ac0070ce600043d2869a8023003400386730002000c2e3840d07ae047c41d87290fee03445da88530ec21af41cb8011087201cc00a871d0e661b9c05c40158f6e306c3dc401180061d8424084830ae2192c066808b0e6500360c7800701e200040018027001a20ec4228729176a1aac43086bd096a1bd41ea8011025e140c08685070afa0a1c371876117b21ccc1cb87b68023002400180dd09e9003601380010b8e00ba004c147000600440c9801501e60b0c00a80090022014c0088003001a01140038673002a00240708001042e09040c9841100f218e45c78037003e0ab424d80bf05de157c00e8391099606341b28760801b002400880e10002085c0018241082200342bd80c702a2018c3ed885b00661202006c011000e19cc00a800100f20ab400685ef012d0036008801500f20ab400382df0012038400082170822000c01285c716da20ec42285130d021f6c440826b0cc20034177889d023900561e08023001200440708001042e000c1208411002a011401580610fb6007c42d857b004200ce2448439108100ae0048011007d007e3e887db176a0f244438038802b001c339801480230f0400f80090186000401580410022020c074807100ee) (ReplayFast.packedGroup 2 0x20024001803a80030f040a380070016001400080830dc2003a000c00d096a1c1c27486e100122f2c01a802d01e6000400180130f3606240a28395012a03d401b8281053e17140e482ad17ba036c06c84cb09de028c2eb836507c6197c3a683c70bd6190c03e87a906ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok486078 : (runProg 6 (evenMask 217) (s486078,get4 s486078 0) p486078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h35 h55 h76 h106
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R Z5876 u11 11)
  have u99 := (R Z5883 u35 35)
  have u119 := (R Z5887 u55 55)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u115 := (R u119 (R u113 (R u99 Z2613 99) 113) 119)
  have good : Claims4 f s486078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1021 84),Z5322,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u109 Z1911 109),Z2750⟩,⟨⟨Z291,Z3813,Z291,Z291⟩,⟨Z1288,Z5504,Z1288,Z1288⟩,Z2052,(R u113 Z2934 113)⟩,⟨⟨Z459,Z4606,Z459,Z459⟩,⟨Z1520,Z5760,Z1520,Z1520⟩,(R Z2263 u42 42),Z3102⟩,⟨⟨(R Z746 u11 11),(R Z4908 u76 76),(R Z746 u11 11),(R Z746 u11 11)⟩,Z1605,Z2456,Z3274⟩⟩,⟨⟨⟨Z35,Z3599,Z35,Z35⟩,⟨Z1119,Z5370,Z1119,Z1119⟩,Z1964,Z2781⟩,⟨⟨Z323,Z3853,Z323,Z323⟩,⟨Z1333,Z5604,Z1333,Z1333⟩,Z2073,Z2983⟩,⟨⟨(R u75 Z554 75),(R Z4749 u76 76),(R u75 Z554 75),(R u75 Z554 75)⟩,⟨Z1541,Z5836,Z1541,Z1541⟩,(R u109 Z2314 109),Z3171⟩,⟨⟨Z782,(R Z4985 u76 76),Z782,Z782⟩,Z1648,Z2485,Z3295⟩⟩,⟨⟨⟨Z194,Z3637,Z194,Z194⟩,⟨(R u119 Z1175 119),Z5438,(R u119 Z1175 119),(R u119 Z1175 119)⟩,(R u119 Z2006 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨⟨Z355,Z4002,Z355,Z355⟩,⟨(R u75 Z1384 75),Z5677,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R u106 Z2175 106),Z3018⟩,⟨⟨(R u109 Z659 109),Z4809,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1559,Z5884,Z1559,Z1559⟩,(R u109 (R u106 Z2356 106) 109),Z3205⟩,⟨⟨Z818,(R Z5056 u76 76),Z818,Z818⟩,(R u106 Z1752 106),(R (R u113 (R Z2521 u97 97) 113) u115 115),Z3317⟩⟩,⟨⟨⟨Z270,Z3726,Z270,Z270⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,Z2036,(R u119 Z2874 119)⟩,⟨⟨Z399,Z4350,Z399,Z399⟩,⟨(R u21 Z1458 21),Z5729,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u99 Z2217 99),(R Z3051 u115 115)⟩,⟨⟨Z708,Z4863,Z708,Z708⟩,Z1579,(R u109 Z2410 109),(R u119 Z3246 119)⟩,⟨⟨(R u20 Z1000 20),Z5218,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u99 Z1846 99),(R u84 Z2667 84),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z5335,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,Z1924,Z2757⟩,⟨⟨Z296,Z3823,Z296,Z296⟩,⟨Z1307,Z5515,Z1307,Z1307⟩,Z2056,Z2946⟩,⟨⟨(R Z481 u42 42),Z4674,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1525,Z5781,Z1525,Z1525⟩,Z2267,(R u45 Z3121 45)⟩,⟨⟨(R u75 Z756 75),(R Z4929 u76 76),(R u75 Z756 75),(R u75 Z756 75)⟩,Z1616,Z2461,Z3278⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3604,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u85 85),Z5385,(R Z1123 u85 85),(R Z1123 u85 85)⟩,Z1968,Z2785⟩,⟨⟨Z330,Z3857,Z330,Z330⟩,⟨Z1339,Z5639,Z1339,Z1339⟩,Z2079,(R u106 Z2988 106)⟩,⟨⟨(R (R u75 (R Z562 u67 67) 75) u76 76),Z4769,(R (R u75 (R Z562 u67 67) 75) u76 76),(R (R u75 (R Z562 u67 67) 75) u76 76)⟩,⟨Z1546,Z5866,Z1546,Z1546⟩,(R u109 Z2319 109),Z3189⟩,⟨⟨Z790,(R Z5007 u76 76),Z790,Z790⟩,Z1655,(R u49 Z2491 49),Z3302⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3660,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1201 20),Z5445,(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u119 Z2013 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨⟨Z378,(R Z4066 u76 76),Z378,Z378⟩,⟨(R u20 Z1411 20),Z5705,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u106 Z2179 106),Z3023⟩,⟨⟨Z665,Z4829,Z665,Z665⟩,⟨Z1564,Z5889,Z1564,Z1564⟩,(R u109 (R u106 Z2360 106) 109),Z3209⟩,⟨⟨(R Z826 u76 76),Z5098,(R Z826 u76 76),(R Z826 u76 76)⟩,(R u99 Z1796 99),(R u49 Z2530 49),Z3323⟩⟩,⟨⟨⟨Z275,Z3732,Z275,Z275⟩,⟨(R Z1260 u17 17),Z5477,(R Z1260 u17 17),(R Z1260 u17 17)⟩,Z2040,Z2886⟩,⟨⟨Z403,Z4374,Z403,Z403⟩,⟨Z1479,Z5745,Z1479,Z1479⟩,(R u99 (R u75 Z2230 75) 99),Z3058⟩,⟨⟨Z713,Z4878,Z713,Z713⟩,Z1591,(R u109 Z2420 109),(R u119 Z3255 119)⟩,⟨⟨(R u84 Z1009 84),Z5242,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u99 Z1850 99),(R u84 Z2674 84),Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3525,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1076,Z5352,Z1076,Z1076⟩,Z1940,Z2771⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨Z1319,Z5529,Z1319,Z1319⟩,Z2061,(R Z2969 u42 42)⟩,⟨⟨(R Z485 u42 42),Z4702,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1529,Z5807,Z1529,Z1529⟩,(R u106 Z2271 106),(R u109 Z3141 109)⟩,⟨⟨(R u75 Z762 75),(R Z4944 u76 76),(R u75 Z762 75),(R u75 Z762 75)⟩,Z1631,Z2476,Z3282⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u85 85),Z5408,(R Z1127 u85 85),(R Z1127 u85 85)⟩,Z1972,(R u119 Z2817 119)⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨(R u75 Z1370 75),Z5645,(R u75 Z1370 75),(R u75 Z1370 75)⟩,(R u109 (R u106 Z2110 106) 109),Z2994⟩,⟨⟨Z581,Z4784,Z581,Z581⟩,⟨Z1550,Z5873,Z1550,Z1550⟩,(R u109 Z2323 109),Z3196⟩,⟨⟨Z797,(R Z5030 u76 76),Z797,Z797⟩,Z1712,(R u49 Z2499 49),Z3308⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3689,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1215 84),Z5451,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u99 Z2021 99),(R Z2862 u55 55)⟩,⟨⟨Z384,Z4170,Z384,Z384⟩,⟨(R u84 Z1429 84),Z5713,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u106 Z2183 106),Z3029⟩,⟨⟨Z685,Z4846,Z685,Z685⟩,Z1569,(R u109 Z2364 109),(R Z3232 u55 55)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5147,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R u113 Z2554 113),Z3372⟩⟩,⟨⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1267,Z5484,Z1267,Z1267⟩,Z2044,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z414 1),Z4450,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1496,Z5749,Z1496,Z1496⟩,Z2242,Z3081⟩,⟨⟨Z717,Z4895,Z717,Z717⟩,Z1596,Z2435,Z3266⟩,⟨⟨(R u84 Z1013 84),Z5268,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1855,(R u119 (R u113 Z2708 113) 119),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z5365,Z1096,Z1096⟩,Z1956,Z2777⟩,⟨⟨Z317,Z3848,Z317,Z317⟩,⟨Z1324,Z5585,Z1324,Z1324⟩,Z2067,(R u106 Z2975 106)⟩,⟨⟨(R u106 Z504 106),(R Z4742 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1534,Z5815,Z1534,Z1534⟩,(R u106 Z2282 106),(R u109 Z3151 109)⟩,⟨⟨Z774,(R Z4964 u76 76),Z774,Z774⟩,Z1640,Z2481,Z3287⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3620,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u119 Z1164 119),Z5413,(R u119 Z1164 119),(R u119 Z1164 119)⟩,Z1977,(R u119 Z2827 119)⟩,⟨⟨(R Z349 u67 67),Z3887,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u75 Z1379 75),Z5659,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R u106 Z2170 106),Z3005⟩,⟨⟨(R u45 Z628 45),Z4798,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1554,Z5879,Z1554,Z1554⟩,(R u109 Z2328 109),Z3200⟩,⟨⟨Z807,(R Z5035 u76 76),Z807,Z807⟩,(R Z1736 u42 42),(R u113 Z2510 113),Z3313⟩⟩,⟨⟨⟨Z262,Z3694,Z262,Z262⟩,⟨(R u84 Z1225 84),Z5459,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2032,(R u119 Z2868 119)⟩,⟨⟨Z390,Z4294,Z390,Z390⟩,⟨Z1447,Z5722,Z1447,Z1447⟩,(R u106 Z2187 106),(R Z3046 u115 115)⟩,⟨⟨Z699,Z4855,Z699,Z699⟩,Z1575,(R u45 Z2394 45),(R u119 Z3239 119)⟩,⟨⟨(R u84 Z924 84),Z5193,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1836,Z2574,Z3378⟩⟩,⟨⟨⟨Z287,Z3769,Z287,Z287⟩,⟨Z1282,Z5500,Z1282,Z1282⟩,Z2048,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z441 65),Z4554,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5755,Z1500,Z1500⟩,Z2252,Z3090⟩,⟨⟨Z722,Z4899,Z722,Z722⟩,Z1600,Z2452,Z3270⟩,⟨⟨(R u84 Z1017 84),Z5315,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u45 Z1873 45),(R u119 (R u113 Z2719 113) 119),Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1022 84),Z5323,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u109 Z1912 109),Z2754⟩,⟨⟨Z292,Z3814,Z292,Z292⟩,⟨Z1294,Z5505,Z1294,Z1294⟩,Z2053,(R u113 Z2937 113)⟩,⟨⟨Z471,Z4610,Z471,Z471⟩,⟨Z1521,Z5763,Z1521,Z1521⟩,(R Z2264 u42 42),Z3103⟩,⟨⟨(R u75 Z751 75),(R Z4913 u76 76),(R u75 Z751 75),(R u75 Z751 75)⟩,Z1606,Z2457,Z3275⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,Z5371,Z1120,Z1120⟩,Z1965,Z2782⟩,⟨⟨Z324,Z3854,Z324,Z324⟩,⟨Z1336,Z5619,Z1336,Z1336⟩,Z2074,(R u106 Z2984 106)⟩,⟨⟨(R u75 Z557 75),Z4756,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1542,Z5854,Z1542,Z1542⟩,(R u109 Z2316 109),Z3173⟩,⟨⟨Z783,(R Z4986 u76 76),Z783,Z783⟩,Z1652,Z2486,Z3296⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1176 u85 85),Z5439,(R Z1176 u85 85),(R Z1176 u85 85)⟩,(R u119 (R u99 Z2009 99) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨⟨Z357,Z4030,Z357,Z357⟩,⟨(R u75 Z1386 75),Z5682,(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R u106 Z2176 106),Z3020⟩,⟨⟨(R u109 Z660 109),Z4810,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1561,Z5885,Z1561,Z1561⟩,(R u109 Z2357 109),Z3206⟩,⟨⟨Z819,Z5077,Z819,Z819⟩,(R u106 Z1753 106),Z2522,Z3318⟩⟩,⟨⟨⟨Z271,Z3727,Z271,Z271⟩,⟨Z1236,Z5468,Z1236,Z1236⟩,Z2037,(R u119 Z2875 119)⟩,⟨⟨Z400,Z4354,Z400,Z400⟩,⟨Z1474,Z5730,Z1474,Z1474⟩,(R u99 Z2223 99),Z3052⟩,⟨⟨Z709,Z4871,Z709,Z709⟩,Z1581,(R u109 Z2411 109),(R u119 Z3248 119)⟩,⟨⟨(R u20 Z1002 20),Z5219,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u99 Z1847 99),(R u84 Z2670 84),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5341,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,Z1928,Z2758⟩,⟨⟨Z297,Z3826,Z297,Z297⟩,⟨Z1315,Z5516,Z1315,Z1315⟩,Z2057,Z2959⟩,⟨⟨(R Z482 u42 42),Z4694,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1526,Z5782,Z1526,Z1526⟩,(R Z2268 u42 42),(R u109 Z3134 109)⟩,⟨⟨(R u75 Z757 75),(R Z4932 u76 76),(R u75 Z757 75),(R u75 Z757 75)⟩,Z1622,Z2469,Z3279⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3606,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u85 85),Z5386,(R Z1124 u85 85),(R Z1124 u85 85)⟩,Z1969,Z2786⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨Z1340,Z5641,Z1340,Z1340⟩,Z2080,(R u106 Z2989 106)⟩,⟨⟨(R (R u75 (R Z563 u67 67) 75) u76 76),Z4773,(R (R u75 (R Z563 u67 67) 75) u76 76),(R (R u75 (R Z563 u67 67) 75) u76 76)⟩,⟨Z1547,Z5867,Z1547,Z1547⟩,(R u109 Z2320 109),Z3191⟩,⟨⟨Z792,(R Z5010 u76 76),Z792,Z792⟩,Z1656,(R u49 Z2492 49),Z3303⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3680,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1209 84),Z5446,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u119 (R u99 Z2015 99) 119),Z2840⟩,⟨⟨Z381,(R Z4070 u76 76),Z381,Z381⟩,⟨(R u20 Z1414 20),Z5706,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u106 Z2180 106),Z3024⟩,⟨⟨Z671,Z4833,Z671,Z671⟩,⟨Z1565,Z5890,Z1565,Z1565⟩,(R u109 (R u106 Z2361 106) 109),Z3210⟩,⟨⟨Z827,Z5100,Z827,Z827⟩,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R u113 Z2549 113),Z3324⟩⟩,⟨⟨⟨Z276,Z3756,Z276,Z276⟩,⟨(R Z1261 u17 17),Z5478,(R Z1261 u17 17),(R Z1261 u17 17)⟩,Z2041,Z2892⟩,⟨⟨Z404,Z4402,Z404,Z404⟩,⟨Z1480,Z5746,Z1480,Z1480⟩,(R u99 Z2232 99),Z3064⟩,⟨⟨Z714,Z4879,Z714,Z714⟩,Z1592,(R u109 Z2422 109),(R u119 Z3257 119)⟩,⟨⟨(R u84 Z1010 84),Z5263,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u99 Z1851 99),(R Z2675 u115 115),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1084 21),Z5359,(R u21 Z1084 21),(R u21 Z1084 21)⟩,Z1943,Z2772⟩,⟨⟨Z307,Z3843,Z307,Z307⟩,⟨Z1320,Z5540,Z1320,Z1320⟩,Z2062,(R Z2970 u42 42)⟩,⟨⟨(R u106 Z492 106),Z4706,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1530,Z5808,Z1530,Z1530⟩,Z2273,(R u109 Z3143 109)⟩,⟨⟨(R u75 Z767 75),(R Z4947 u76 76),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1633,Z2477,Z3283⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3612,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5409,Z1128,Z1128⟩,Z1974,(R u119 Z2821 119)⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,⟨(R u75 Z1373 75),Z5651,(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R u109 (R u106 Z2115 106) 109),Z2999⟩,⟨⟨(R Z586 u11 11),Z4788,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1551,Z5874,Z1551,Z1551⟩,(R u109 Z2324 109),Z3197⟩,⟨⟨Z799,(R Z5031 u76 76),Z799,Z799⟩,(R Z1733 u42 42),(R u49 (R Z2505 u17 17) 49),Z3309⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3690,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u84 Z1219 84),Z5452,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u119 (R u99 Z2022 99) 119),(R Z2864 u55 55)⟩,⟨⟨Z387,Z4266,Z387,Z387⟩,⟨(R u84 Z1431 84),Z5717,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u106 Z2184 106),Z3031⟩,⟨⟨Z688,Z4850,Z688,Z688⟩,Z1571,(R u109 Z2365 109),(R Z3233 u55 55)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5148,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R u113 Z2555 113),Z3373⟩⟩,⟨⟨⟨Z284,Z3764,Z284,Z284⟩,⟨Z1274,Z5486,Z1274,Z1274⟩,Z2045,(R u49 Z2908 49)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4474,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R Z1497 u85 85),Z5750,(R Z1497 u85 85),(R Z1497 u85 85)⟩,Z2248,Z3084⟩,⟨⟨Z718,Z4896,Z718,Z718⟩,Z1597,Z2440,Z3267⟩,⟨⟨(R u84 Z1014 84),Z5272,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z1856,(R u113 Z2712 113),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3560,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5367,Z1116,Z1116⟩,Z1957,Z2778⟩,⟨⟨Z320,Z3849,Z320,Z320⟩,⟨Z1326,Z5586,Z1326,Z1326⟩,Z2068,(R u106 Z2978 106)⟩,⟨⟨(R Z506 u76 76),(R Z4746 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1535,Z5828,Z1535,Z1535⟩,Z2285,Z3153⟩,⟨⟨Z777,(R Z4966 u76 76),Z777,Z777⟩,Z1642,Z2482,Z3291⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3632,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u119 Z1165 119),Z5416,(R u119 Z1165 119),(R u119 Z1165 119)⟩,(R (R Z1998 u35 35) u55 55),(R u119 Z2828 119)⟩,⟨⟨(R Z351 u67 67),Z3888,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1380,Z5660,Z1380,Z1380⟩,(R u106 Z2171 106),Z3006⟩,⟨⟨(R u109 Z648 109),Z4801,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1555,Z5880,Z1555,Z1555⟩,Z2329,Z3201⟩,⟨⟨Z811,(R Z5047 u76 76),Z811,Z811⟩,(R Z1737 u42 42),(R u113 Z2515 113),Z3314⟩⟩,⟨⟨⟨Z263,Z3696,Z263,Z263⟩,⟨(R u84 Z1226 84),Z5460,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2033,(R u119 Z2869 119)⟩,⟨⟨Z393,Z4322,Z393,Z393⟩,⟨Z1448,Z5724,Z1448,Z1448⟩,(R u106 Z2188 106),(R Z3047 u115 115)⟩,⟨⟨Z700,Z4856,Z700,Z700⟩,Z1576,(R u45 Z2396 45),Z3241⟩,⟨⟨Z934,Z5197,Z934,Z934⟩,(R Z1841 u35 35),(R u20 Z2646 20),Z3380⟩⟩,⟨⟨⟨Z288,Z3771,Z288,Z288⟩,⟨Z1285,Z5501,Z1285,Z1285⟩,Z2049,(R u113 Z2928 113)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4570,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1506,Z5756,Z1506,Z1506⟩,Z2260,Z3099⟩,⟨⟨Z723,Z4900,Z723,Z723⟩,Z1602,Z2453,Z3271⟩,⟨⟨(R u84 Z1018 84),Z5316,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u109 Z1899 109),Z2734,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1025 21),Z5325,(R u21 Z1025 21),(R u21 Z1025 21)⟩,(R u109 Z1917 109),Z2755⟩,⟨⟨Z294,Z3816,Z294,Z294⟩,⟨Z1295,Z5506,Z1295,Z1295⟩,Z2054,(R u113 Z2939 113)⟩,⟨⟨Z473,Z4611,Z473,Z473⟩,⟨Z1522,Z5779,Z1522,Z1522⟩,(R Z2265 u42 42),Z3104⟩,⟨⟨Z753,(R Z4916 u76 76),Z753,Z753⟩,Z1609,Z2459,Z3276⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,Z5372,Z1121,Z1121⟩,Z1966,Z2783⟩,⟨⟨Z325,Z3855,Z325,Z325⟩,⟨Z1337,Z5620,Z1337,Z1337⟩,Z2075,Z2985⟩,⟨⟨(R (R u75 (R Z559 u67 67) 75) u76 76),Z4759,(R (R u75 (R Z559 u67 67) 75) u76 76),(R (R u75 (R Z559 u67 67) 75) u76 76)⟩,⟨Z1544,Z5863,Z1544,Z1544⟩,(R u109 Z2317 109),Z3176⟩,⟨⟨Z784,(R Z4997 u76 76),Z784,Z784⟩,Z1653,Z2487,Z3298⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3641,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u20 Z1193 20),Z5441,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u99 Z2010 99),(R u119 (R Z2836 u115 115) 119)⟩,⟨⟨Z362,Z4034,Z362,Z362⟩,⟨(R u75 Z1387 75),Z5684,(R u75 Z1387 75),(R u75 Z1387 75)⟩,(R u106 Z2177 106),Z3021⟩,⟨⟨(R u109 Z663 109),Z4811,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1562,Z5886,Z1562,Z1562⟩,(R u109 Z2358 109),Z3207⟩,⟨⟨(R Z824 u76 76),Z5090,(R Z824 u76 76),(R Z824 u76 76)⟩,(R u106 Z1755 106),(R u49 Z2527 49),Z3320⟩⟩,⟨⟨⟨Z272,Z3729,Z272,Z272⟩,⟨(R Z1257 u17 17),Z5472,(R Z1257 u17 17),(R Z1257 u17 17)⟩,Z2038,(R u119 Z2876 119)⟩,⟨⟨Z401,Z4358,Z401,Z401⟩,⟨Z1476,Z5743,Z1476,Z1476⟩,(R u99 (R u75 Z2224 75) 99),Z3053⟩,⟨⟨Z710,Z4872,Z710,Z710⟩,Z1584,(R u109 Z2412 109),(R u119 Z3252 119)⟩,⟨⟨(R u20 Z1004 20),Z5220,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u99 Z1848 99),(R u84 Z2672 84),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5346,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,Z1936,Z2759⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1317,Z5526,Z1317,Z1317⟩,Z2058,(R Z2967 u42 42)⟩,⟨⟨(R Z483 u42 42),Z4698,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1527,Z5804,Z1527,Z1527⟩,(R u106 Z2269 106),(R u109 Z3137 109)⟩,⟨⟨Z758,(R Z4939 u76 76),Z758,Z758⟩,Z1629,Z2470,Z3280⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u85 85),Z5387,(R Z1125 u85 85),(R Z1125 u85 85)⟩,Z1970,(R u119 Z2815 119)⟩,⟨⟨Z335,Z3861,Z335,Z335⟩,⟨Z1341,Z5642,Z1341,Z1341⟩,Z2081,(R u106 Z2991 106)⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4779,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1548,Z5870,Z1548,Z1548⟩,(R u109 Z2321 109),Z3193⟩,⟨⟨Z794,(R Z5011 u76 76),Z794,Z794⟩,Z1657,(R u49 Z2495 49),Z3304⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3686,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1213 84),Z5449,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u99 Z2016 99),Z2854⟩,⟨⟨Z382,(R Z4074 u76 76),Z382,Z382⟩,⟨(R u84 Z1422 84),Z5708,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u106 Z2181 106),Z3025⟩,⟨⟨Z682,Z4838,Z682,Z682⟩,Z1567,(R u109 (R u106 Z2362 106) 109),Z3211⟩,⟨⟨(R Z828 u76 76),Z5122,(R Z828 u76 76),(R Z828 u76 76)⟩,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u113 Z2551 113),Z3326⟩⟩,⟨⟨⟨Z277,Z3758,Z277,Z277⟩,⟨Z1262,Z5480,Z1262,Z1262⟩,Z2042,Z2893⟩,⟨⟨Z405,Z4410,Z405,Z405⟩,⟨(R Z1494 u85 85),Z5747,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u99 (R u75 Z2233 75) 99),Z3077⟩,⟨⟨Z715,Z4880,Z715,Z715⟩,Z1593,(R u109 Z2423 109),Z3260⟩,⟨⟨(R u84 Z1011 84),Z5264,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u99 Z1852 99),Z2681,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1085 21),Z5363,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1953,Z2773⟩,⟨⟨Z308,Z3845,Z308,Z308⟩,⟨Z1321,Z5541,Z1321,Z1321⟩,Z2065,(R Z2971 u42 42)⟩,⟨⟨(R u106 Z495 106),Z4722,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1531,Z5811,Z1531,Z1531⟩,(R u106 Z2279 106),(R u109 Z3145 109)⟩,⟨⟨(R u75 Z768 75),(R Z4958 u76 76),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1635,Z2478,Z3284⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z5410,Z1129,Z1129⟩,Z1975,(R u119 Z2822 119)⟩,⟨⟨(R Z347 u67 67),Z3881,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1374,Z5653,Z1374,Z1374⟩,(R u109 (R u106 Z2116 106) 109),Z3000⟩,⟨⟨(R Z590 u11 11),Z4790,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1552,Z5875,Z1552,Z1552⟩,(R u109 Z2325 109),Z3198⟩,⟨⟨Z803,(R Z5032 u76 76),Z803,Z803⟩,(R Z1734 u42 42),(R u113 Z2507 113),Z3311⟩⟩,⟨⟨⟨Z247,Z3691,Z247,Z247⟩,⟨(R u84 Z1220 84),Z5455,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2030,(R Z2865 u55 55)⟩,⟨⟨Z388,Z4270,Z388,Z388⟩,⟨(R u84 Z1435 84),Z5720,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u106 Z2185 106),Z3032⟩,⟨⟨Z694,Z4851,Z694,Z694⟩,Z1573,(R u45 Z2384 45),(R Z3235 u55 55)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5191,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1818,(R u113 Z2556 113),Z3375⟩⟩,⟨⟨⟨Z285,Z3765,Z285,Z285⟩,⟨Z1277,Z5496,Z1277,Z1277⟩,Z2046,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z437 65),Z4494,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1498 u85 85),Z5751,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2249,Z3085⟩,⟨⟨Z719,Z4897,Z719,Z719⟩,Z1598,Z2443,Z3268⟩,⟨⟨(R u84 Z1015 84),Z5304,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z1857,(R u113 Z2713 113),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3561,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,Z5368,Z1117,Z1117⟩,Z1962,Z2779⟩,⟨⟨Z321,Z3850,Z321,Z321⟩,⟨Z1330,Z5592,Z1330,Z1330⟩,Z2069,Z2979⟩,⟨⟨(R u75 Z550 75),(R Z4747 u76 76),(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1536,Z5829,Z1536,Z1536⟩,(R u45 Z2297 45),Z3158⟩,⟨⟨Z778,(R Z4973 u76 76),Z778,Z778⟩,Z1646,Z2483,Z3292⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3633,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u119 Z1173 119),Z5429,(R u119 Z1173 119),(R u119 Z1173 119)⟩,(R Z2001 u55 55),(R u119 Z2829 119)⟩,⟨⟨(R Z352 u67 67),Z3889,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u75 Z1381 75),Z5662,(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R u106 Z2172 106),Z3009⟩,⟨⟨(R u109 Z653 109),Z4802,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1556,Z5881,Z1556,Z1556⟩,(R u45 Z2331 45),Z3202⟩,⟨⟨Z812,(R Z5048 u76 76),Z812,Z812⟩,(R Z1738 u42 42),(R u113 Z2517 113),Z3315⟩⟩,⟨⟨⟨Z268,Z3716,Z268,Z268⟩,⟨(R u84 Z1227 84),Z5461,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2034,(R u119 Z2870 119)⟩,⟨⟨Z394,Z4326,Z394,Z394⟩,⟨(R u21 Z1449 21),Z5727,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2189,(R Z3049 u115 115)⟩,⟨⟨Z702,Z4857,Z702,Z702⟩,Z1577,(R u45 Z2397 45),(R u119 Z3242 119)⟩,⟨⟨(R u84 Z967 84),Z5204,(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1843 u35 35),(R u20 Z2647 20),Z3382⟩⟩,⟨⟨⟨Z289,Z3810,Z289,Z289⟩,⟨Z1286,Z5502,Z1286,Z1286⟩,Z2050,(R u113 Z2930 113)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4578,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1518,Z5758,Z1518,Z1518⟩,Z2261,Z3100⟩,⟨⟨Z724,Z4902,Z724,Z724⟩,Z1603,Z2454,Z3272⟩,⟨⟨(R u84 Z1019 84),Z5318,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u109 Z1905 109),Z2748,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z5329,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,(R Z1920 u97 97),Z2756⟩,⟨⟨Z295,Z3817,Z295,Z295⟩,⟨Z1298,Z5507,Z1298,Z1298⟩,Z2055,Z2942⟩,⟨⟨Z480,Z4630,Z480,Z480⟩,⟨Z1524,Z5780,Z1524,Z1524⟩,(R Z2266 u42 42),(R u45 Z3108 45)⟩,⟨⟨(R u75 Z755 75),(R Z4926 u76 76),(R u75 Z755 75),(R u75 Z755 75)⟩,Z1610,Z2460,Z3277⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,Z5382,Z1122,Z1122⟩,Z1967,Z2784⟩,⟨⟨Z326,Z3856,Z326,Z326⟩,⟨Z1338,Z5638,Z1338,Z1338⟩,Z2077,(R u106 Z2986 106)⟩,⟨⟨(R (R u75 (R Z560 u67 67) 75) u76 76),Z4763,(R (R u75 (R Z560 u67 67) 75) u76 76),(R (R u75 (R Z560 u67 67) 75) u76 76)⟩,⟨Z1545,Z5865,Z1545,Z1545⟩,(R u109 Z2318 109),Z3188⟩,⟨⟨Z788,(R Z5004 u76 76),Z788,Z788⟩,Z1654,(R u49 Z2490 49),Z3301⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3654,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u20 Z1200 20),Z5443,(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u119 Z2011 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨⟨Z368,Z4038,Z368,Z368⟩,⟨Z1389,Z5699,Z1389,Z1389⟩,(R u106 Z2178 106),Z3022⟩,⟨⟨(R u109 Z664 109),Z4812,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1563,Z5888,Z1563,Z1563⟩,(R u109 Z2359 109),Z3208⟩,⟨⟨(R Z825 u76 76),Z5091,(R Z825 u76 76),(R Z825 u76 76)⟩,(R Z1761 u97 97),(R u49 Z2528 49),Z3322⟩⟩,⟨⟨⟨Z273,Z3730,Z273,Z273⟩,⟨(R Z1259 u17 17),Z5476,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2039,Z2880⟩,⟨⟨Z402,Z4359,Z402,Z402⟩,⟨Z1477,Z5744,Z1477,Z1477⟩,(R u99 Z2229 99),Z3055⟩,⟨⟨Z711,Z4873,Z711,Z711⟩,Z1590,(R u109 Z2419 109),(R u119 Z3254 119)⟩,⟨⟨(R u84 Z1008 84),Z5241,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u99 Z1849 99),(R u84 Z2673 84),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z5347,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,Z1937,Z2760⟩,⟨⟨Z299,Z3831,Z299,Z299⟩,⟨Z1318,Z5527,Z1318,Z1318⟩,Z2060,Z2968⟩,⟨⟨(R Z484 u42 42),Z4699,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1528,Z5806,Z1528,Z1528⟩,(R u106 Z2270 106),(R u109 Z3139 109)⟩,⟨⟨(R u75 Z761 75),(R Z4941 u76 76),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1630,Z2475,Z3281⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u85 85),Z5389,(R Z1126 u85 85),(R Z1126 u85 85)⟩,Z1971,(R u119 Z2816 119)⟩,⟨⟨Z336,Z3866,Z336,Z336⟩,⟨Z1354,Z5644,Z1354,Z1354⟩,Z2082,(R u106 Z2992 106)⟩,⟨⟨Z578,Z4781,Z578,Z578⟩,⟨Z1549,Z5872,Z1549,Z1549⟩,(R u109 Z2322 109),Z3195⟩,⟨⟨Z795,(R Z5026 u76 76),Z795,Z795⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2496 49),Z3307⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1214 84),Z5450,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u119 (R u99 Z2020 99) 119),(R Z2861 u55 55)⟩,⟨⟨Z383,(R Z4102 u76 76),Z383,Z383⟩,⟨(R u84 Z1425 84),Z5712,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u106 Z2182 106),Z3026⟩,⟨⟨Z683,Z4844,Z683,Z683⟩,Z1568,(R u109 Z2363 109),Z3218⟩,⟨⟨(R Z829 u76 76),Z5124,(R Z829 u76 76),(R Z829 u76 76)⟩,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R u113 Z2553 113),Z3328⟩⟩,⟨⟨⟨Z282,Z3760,Z282,Z282⟩,⟨Z1265,Z5483,Z1265,Z1265⟩,Z2043,(R u49 Z2895 49)⟩,⟨⟨Z406,Z4422,Z406,Z406⟩,⟨(R Z1495 u85 85),Z5748,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u99 (R u75 Z2235 75) 99),Z3079⟩,⟨⟨Z716,Z4894,Z716,Z716⟩,Z1594,(R u109 Z2424 109),Z3264⟩,⟨⟨(R u84 Z1012 84),Z5266,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u99 Z1853 99),(R u49 (R u21 Z2688 21) 49),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1086 21),Z5364,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1954,Z2774⟩,⟨⟨Z309,Z3847,Z309,Z309⟩,⟨Z1322,Z5542,Z1322,Z1322⟩,Z2066,(R Z2972 u42 42)⟩,⟨⟨(R u106 Z503 106),(R Z4733 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1533,Z5812,Z1533,Z1533⟩,(R u106 Z2280 106),(R u109 Z3147 109)⟩,⟨⟨(R u75 Z769 75),(R Z4961 u76 76),(R u75 Z769 75),(R u75 Z769 75)⟩,Z1636,Z2480,Z3286⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3614,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u21 Z1143 21),Z5411,(R u21 Z1143 21),(R u21 Z1143 21)⟩,Z1976,(R u119 Z2823 119)⟩,⟨⟨(R Z348 u67 67),Z3885,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u75 Z1377 75),Z5654,(R u75 Z1377 75),(R u75 Z1377 75)⟩,(R u106 Z2166 106),Z3004⟩,⟨⟨(R u45 Z622 45),Z4794,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1553,Z5877,Z1553,Z1553⟩,(R u109 Z2327 109),Z3199⟩,⟨⟨Z805,(R Z5034 u76 76),Z805,Z805⟩,Z1735,(R u113 Z2508 113),Z3312⟩⟩,⟨⟨⟨Z261,Z3692,Z261,Z261⟩,⟨(R u84 Z1221 84),Z5456,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2031,(R u119 Z2867 119)⟩,⟨⟨Z389,Z4271,Z389,Z389⟩,⟨(R u84 Z1438 84),Z5721,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u106 Z2186 106),Z3038⟩,⟨⟨Z698,Z4854,Z698,Z698⟩,Z1574,(R u45 Z2393 45),(R Z3236 u55 55)⟩,⟨⟨(R u84 Z920 84),Z5192,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1829,(R u113 Z2558 113),Z3376⟩⟩,⟨⟨⟨Z286,Z3767,Z286,Z286⟩,⟨Z1280,Z5499,Z1280,Z1280⟩,Z2047,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z440 65),Z4534,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1499 u85 85),Z5752,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2251,Z3089⟩,⟨⟨Z721,Z4898,Z721,Z721⟩,Z1599,Z2449,Z3269⟩,⟨⟨(R u84 Z1016 84),Z5311,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1870,(R u119 (R u113 Z2718 113) 119),Z3420⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3598,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1118,Z5369,Z1118,Z1118⟩,Z1963,Z2780⟩,⟨⟨Z322,Z3852,Z322,Z322⟩,⟨Z1331,Z5602,Z1331,Z1331⟩,Z2072,(R u106 Z2982 106)⟩,⟨⟨(R u75 Z551 75),(R Z4748 u76 76),(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1539,Z5832,Z1539,Z1539⟩,(R u109 Z2313 109),Z3169⟩,⟨⟨Z780,(R Z4982 u76 76),Z780,Z780⟩,Z1647,Z2484,Z3293⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3635,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u119 Z1174 119),Z5437,(R u119 Z1174 119),(R u119 Z1174 119)⟩,(R (R Z2003 u35 35) u55 55),(R u119 Z2833 119)⟩,⟨⟨Z353,Z3990,Z353,Z353⟩,⟨(R u75 Z1383 75),Z5667,(R u75 Z1383 75),(R u75 Z1383 75)⟩,(R u106 Z2174 106),Z3016⟩,⟨⟨(R u109 Z654 109),Z4808,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1557,Z5882,Z1557,Z1557⟩,(R u45 Z2332 45),Z3204⟩,⟨⟨Z813,(R Z5054 u76 76),Z813,Z813⟩,(R u106 Z1749 106),(R u113 Z2519 113),Z3316⟩⟩,⟨⟨⟨Z269,Z3725,Z269,Z269⟩,⟨Z1232,Z5462,Z1232,Z1232⟩,Z2035,(R u119 Z2871 119)⟩,⟨⟨Z395,Z4334,Z395,Z395⟩,⟨(R u21 Z1452 21),Z5728,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R (R Z2214 u11 11) u35 35),(R Z3050 u115 115)⟩,⟨⟨Z703,Z4858,Z703,Z703⟩,Z1578,(R u109 Z2409 109),Z3244⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5211,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R u99 Z1845 99),(R u20 Z2648 20),Z3384⟩⟩,⟨⟨⟨Z290,Z3811,Z290,Z290⟩,⟨Z1287,Z5503,Z1287,Z1287⟩,Z2051,(R u113 Z2933 113)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4602,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1519,Z5759,Z1519,Z1519⟩,Z2262,Z3101⟩,⟨⟨Z732,(R Z4905 u76 76),Z732,Z732⟩,Z1604,Z2455,Z3273⟩,⟨⟨(R u84 Z1020 84),Z5319,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u109 Z1906 109),Z2749,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p486078 ok486078)
