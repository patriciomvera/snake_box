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
private def s474091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310421719) (lf 57349) (lf 57349)) (node (lf 35736342732817) (lf 3285391) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691405495) (lf 9372062967922403770396) (lf 106115691405495) (lf 106115691405495)) (lf 16711885001)) (node (node (lf 112709673787531) (lf 139104664527037) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577741) (lf 918829986596020270) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931077) (lf 9298167914032467279916) (lf 13758931077) (lf 13758931077)) (lf 106390194929471083827036192)) (node (node (lf 114908697043081) (lf 141304224686305) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460787) (lf 8855211853688846254096) (lf 134702859460787) (lf 134702859460787)) (node (lf 8117504253868195217548) (lf 9371783759039157452854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712016103)) (node (node (lf 33537319477269) (lf 3195187) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 918834384642424856) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265082710607389065360) (lf 8855446071655795523656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1153054011597586640))) (node (node (node (lf 1335443) (lf 136905775554777) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 3309943) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551833759) (lf 9371810767442782191646) (lf 140200551833759) (lf 140200551833759)) (lf 1728667)) (node (node (lf 7527046286980976582794) (lf 141304358985919) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 385039) (lf 1008911876090257472) (lf 385039) (lf 385039)) (node (lf 14027399365) (lf 7600923345159537033262) (lf 14027399365) (lf 14027399365)) (lf 141302345441441)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161715) (lf 8855256889685120040976) (lf 65425170161715) (lf 65425170161715)) (node (lf 1712209) (lf 9298122883533751631926) (lf 1712209) (lf 1712209)) (lf 62129722466349)) (node (node (lf 103914654638221) (lf 3408193) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919622172) (lf 1080976068271767576) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14832836757) (lf 9372062994310682837068) (lf 14832836757) (lf 14832836757)) (lf 16577880243))) (node (node (node (lf 1179963994031587335) (lf 8523849851) (lf 1179963994031587335) (lf 1179963994031587335)) (node (lf 466993) (lf 89619861536784) (lf 466993) (lf 466993)) (node (lf 96718788228421268288176160) (lf 9150368781461153497132) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16980353229)) (node (node (lf 87420906365067) (lf 70927023808577) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686383) (lf 1135020364117164099) (lf 16174686383) (lf 16174686383)) (node (lf 1663051) (lf 8855364992568851546158) (lf 1663051) (lf 1663051)) (lf 1990885)) (node (node (lf 10537312389) (lf 3260687) (lf 10537312389) (lf 10537312389)) (node (lf 8120639543) (lf 8265069165716397735952) (lf 8120639543) (lf 8120639543)) (node (lf 62127843418129) (lf 9371864826031473524794) (lf 62127843418129) (lf 62127843418129)) (lf 139104396091597)) (node (node (lf 10551960966121102983182) (lf 3244369) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 139101174472877) (lf 8855211860285916020764) (lf 139101174472877) (lf 139101174472877)) (node (lf 14564384979) (lf 9298240000213807661152) (lf 14564384979) (lf 14564384979)) (lf 16443662517))) (node (node (node (lf 13624270987) (lf 68727329366077) (lf 13624270987) (lf 13624270987)) (node (lf 8560118009300832780424) (lf 1080949679992627228) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 9445602264933595545760) (lf 8265006130714777223212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 17114587343)) (node (node (lf 18143082831885) (lf 116061638510497148659564608) (lf 18143082831885) (lf 18143082831885)) (node (lf 133603213631667) (lf 7379400270195359711248) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724082885) (lf 8264961099116549947444) (lf 114912724082885) (lf 114912724082885)) (lf 15638241477)) (node (node (lf 10330573028833030774792) (lf 3490077) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3959840795) (lf 819740897712504856) (lf 3959840795) (lf 3959840795)) (node (lf 132505178595529) (lf 8855446067257749012544) (lf 132505178595529) (lf 132505178595529)) (lf 1648386740367179822)) (node (node (lf 14966579343) (lf 3162467) (lf 14966579343) (lf 14966579343)) (node (lf 69823350956091) (lf 9150404801462079504412) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287234073) (lf 1704016) (lf 53332287234073) (lf 53332287234073)) (lf 69826975260759)))) (node (node (node (node (lf 90119) (lf 9372063017957968232630) (lf 90119) (lf 90119)) (node (lf 53328528744465) (lf 3482023) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691372703) (lf 6862972508620426952734) (lf 106115691372703) (lf 106115691372703)) (lf 778267)) (node (node (lf 95117487743109) (lf 9445872513900345000124) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 1080959575597277230) (lf 130304812884109) (lf 130304812884109)) (node (lf 15503909065) (lf 9372062976718496792620) (lf 15503909065) (lf 15503909065)) (lf 123710025179297)) (node (node (lf 114909770817673) (lf 141303956119745) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916265447573) (lf 7527055287578597376016) (lf 103916265447573) (lf 103916265447573)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (lf 15638241481)) (node (node (lf 85837127663781805736280084) (lf 3326259) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1116992771199516696) (lf 68723570860061) (lf 68723570860061)) (node (lf 8855446076609772716176) (lf 7896134317226884448332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1153054011328954544))) (node (node (node (lf 4630618117) (lf 136905775325369) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773776) (lf 3449251) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751548574) (lf 7896134291938117009438) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9224371956932425629850)) (node (node (lf 43431850270727) (lf 1153061709118619870) (lf 43431850270727) (lf 43431850270727)) (node (lf 104465417232550) (lf 1008916278633300040) (lf 104465417232550) (lf 104465417232550)) (node (lf 14564335817) (lf 9150449847353957941294) (lf 14564335817) (lf 14564335817)) (lf 9445746397716005191840)) (node (node (lf 1728659) (lf 3350935) (lf 1728659) (lf 1728659)) (node (lf 135802505339063) (lf 9150449830861283524624) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535523155985) (lf 9298167919530025418806) (lf 44535523155985) (lf 44535523155985)) (lf 13429788193594314358860)) (node (node (lf 121506572181645) (lf 3547567) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 1008923970718318616) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443482309) (lf 9371909873022863589454) (lf 16443482309) (lf 16443482309)) (lf 66528306159669))) (node (node (node (lf 9731907717) (lf 16980598971) (lf 9731907717) (lf 9731907717)) (node (lf 1368201) (lf 1080953530431176720) (lf 1368201) (lf 1368201)) (node (lf 106115691421857) (lf 8264952087519248678956) (lf 106115691421857) (lf 106115691421857)) (lf 6510338127)) (node (node (lf 113810124972175) (lf 70926889590897) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460881) (lf 1135030262339436640) (lf 12953460881) (lf 12953460881)) (node (lf 15772278987) (lf 8265105211006091182126) (lf 15772278987) (lf 15772278987)) (lf 1892515)) (node (node (lf 12282224787) (lf 3457297) (lf 12282224787) (lf 12282224787)) (node (lf 12416639157) (lf 9371873810140984098832) (lf 12416639157) (lf 12416639157)) (node (lf 62128917192721) (lf 9372026955618059157562) (lf 62128917192721) (lf 62128917192721)) (lf 9298240007368016167116)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (node (lf 139100905971869) (lf 7600842270470639566876) (lf 139100905971869) (lf 139100905971869)) (node (lf 1761491) (lf 9372081019704308629600) (lf 1761491) (lf 1761491)) (lf 16712114405))) (node (node (node (lf 24740957921293) (lf 141304224768245) (lf 24740957921293) (lf 24740957921293)) (node (lf 163830319906826) (lf 1080950779504255006) (lf 163830319906826) (lf 163830319906826)) (node (lf 565315) (lf 9371810775139363586092) (lf 565315) (lf 565315)) (lf 1843297)) (node (node (lf 44532435656717) (lf 141304359002353) (lf 44532435656717) (lf 44532435656717)) (node (lf 8929061900174174208146) (lf 8264843985735028801552) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 130305886871693) (lf 7896125296833490157620) (lf 130305886871693) (lf 130305886871693)) (lf 16443547813)) (node (node (lf 10671595675) (lf 3522847) (lf 10671595675) (lf 10671595675)) (node (lf 103916399648923) (lf 1144001175226662936) (lf 103916399648923) (lf 103916399648923)) (node (lf 132505178595473) (lf 9298276011418640646208) (lf 132505178595473) (lf 132505178595473)) (lf 1974385)) (node (node (lf 18144022470681) (lf 3309923) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823350956079) (lf 7527172387765978988572) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691792317210438467608) (lf 2015350) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 113039213253971786519593046)))) (node (node (node (node (lf 548875) (lf 2039929) (lf 548875) (lf 548875)) (node (lf 87046201075363972919787536) (lf 3277173) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117023) (lf 9150368773764572102686) (lf 140200686117023) (lf 140200686117023)) (lf 2056413)) (node (node (lf 112711552868493) (lf 2089087) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877965025420) (lf 963870386754863158) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15436726472) (lf 8264961095818015064110) (lf 15436726472) (lf 15436726472)) (lf 123709890961617)) (node (node (lf 7674638247921714299016) (lf 9482770506747171569856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859460773) (lf 9150368766067990708240) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448523) (lf 8265060179407863906358) (lf 14027448523) (lf 14027448523)) (lf 16846266603)) (node (node (lf 88521223397517) (lf 3326269) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311917) (lf 900825483422728216) (lf 68723839311917) (lf 68723839311917)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (lf 7852679219))) (node (node (node (lf 13221568645) (lf 136905641107641) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 3416479) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9371909846634584522782) (lf 1581121) (lf 1581121)) (lf 6510321693)) (node (node (lf 43432789794823) (lf 1153061708849987774) (lf 43432789794823) (lf 43432789794823)) (node (lf 104465350049934) (lf 1080976071694614604) (lf 104465350049934) (lf 104465350049934)) (node (lf 14564270217) (lf 8265042160611307880494) (lf 14564270217) (lf 14564270217)) (lf 843877)) (node (node (lf 29139004497941) (lf 3195149) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388647) (lf 7600959357463881646096) (lf 12282388647) (lf 12282388647)) (node (lf 62128917192783) (lf 9372026953419035902006) (lf 62128917192783) (lf 62128917192783)) (lf 13429788191944442740780)) (node (node (lf 8117288054694580748428) (lf 3260741) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399665309) (lf 1144037459110920216) (lf 103916399665309) (lf 103916399665309)) (node (lf 1098999269854691524) (lf 9372026966613175435342) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 112434676557187077582389300))) (node (node (node (lf 1138699) (lf 16846315707) (lf 1138699) (lf 1138699)) (node (lf 1351817) (lf 123156241842200) (lf 1351817) (lf 1351817)) (node (lf 106115691323553) (lf 8855256905078282829868) (lf 106115691323553) (lf 106115691323553)) (lf 8523604047)) (node (node (lf 113811198697611) (lf 70926889525313) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 927820693310210064) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 9150593962542034059310) (lf 1679437) (lf 1679437)) (lf 1089999768121016482)) (node (node (lf 12215107730) (lf 3227925) (lf 12215107730) (lf 12215107730)) (node (lf 16711622837) (lf 8855446040869469945872) (lf 16711622837) (lf 16711622837)) (node (lf 101553901350691461298487312) (lf 7896125303430559924288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9298226494919463764140)) (node (node (lf 12819112095) (lf 3277145) (lf 12819112095) (lf 12819112095)) (node (lf 9298023808194401697948) (lf 9371729701549977747484) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1777753) (lf 1146892) (lf 1777753) (lf 1777753)) (lf 16443547829))) (node (node (node (lf 80999653353768227677749252) (lf 139105067180221) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 864785690951942188) (lf 1417261) (lf 1417261)) (node (lf 11953832472922519257092) (lf 8855355984270085161004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 70925010313297)) (node (node (lf 88520417992845) (lf 141304358969569) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538661834773) (lf 7526983229984559317008) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306960662733) (lf 8855401024664405458996) (lf 130306960662733) (lf 130306960662733)) (lf 974951)) (node (node (lf 10671579283) (lf 3326241) (lf 10671579283) (lf 10671579283)) (node (lf 855787295844221082) (lf 927837185984806936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 132506252353741) (lf 8265060189303468556360) (lf 132506252353741) (lf 132506252353741)) (lf 70926084186193)) (node (node (lf 18144022437905) (lf 3244397) (lf 18144022437905) (lf 18144022437905)) (node (lf 69823216672815) (lf 9371864809538799108124) (lf 69823216672815) (lf 69823216672815)) (lf 12691900407449987383320) (lf 113039213253971785714155574)))) (node (node (node (node (lf 1204357) (lf 70926621122649) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 3211639) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866543) (lf 8855256897381701435422) (lf 140200551866543) (lf 140200551866543)) (lf 2056415)) (node (node (lf 112711552966797) (lf 8523833463) (lf 112711552966797) (lf 112711552966797)) (node (lf 401455) (lf 1008908582051905594) (lf 401455) (lf 401455)) (node (lf 48933703852101) (lf 8264979110216524578862) (lf 48933703852101) (lf 48933703852101)) (lf 123709890896033)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 8855247882485865283600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609573945487) (lf 8855364996966898057270) (lf 122609573945487) (lf 122609573945487)) (lf 68727060930661)) (node (node (lf 103914386186381) (lf 3277119) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810909) (lf 1144019866924613656) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443400389) (lf 9150666036628746534988) (lf 16443400389) (lf 16443400389)) (lf 16443662547))) (node (node (node (lf 11074183301) (lf 9445854497302812229816) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 3408255) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 7084333445201925619756) (lf 70922862567457) (lf 70922862567457)) (lf 15101304989)) (node (node (lf 81605370723237347941498886) (lf 70927023841377) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703057) (lf 1008919577168183374) (lf 7583703057) (lf 7583703057)) (node (lf 128107668906181) (lf 8855355985369596788782) (lf 128107668906181) (lf 128107668906181)) (lf 843843)) (node (node (lf 10182836929063844724740) (lf 3326221) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577454263) (lf 8265060158517142978576) (lf 16577454263) (lf 16577454263)) (node (lf 62127843418185) (lf 8855301948771138011194) (lf 62127843418185) (lf 62127843418185)) (lf 130307900154029)) (node (node (lf 8117414157133615890572) (lf 3539273) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 7084261378811794538524) (lf 139100906021021) (lf 139100906021021)) (node (lf 1098999269451923604) (lf 9298239994716249522262) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 13724936103172250566708))) (node (node (node (lf 9597722763) (lf 70926889558125) (lf 9597722763) (lf 9597722763)) (node (lf 1908913) (lf 864780749122306076) (lf 1908913) (lf 1908913)) (node (lf 141300197728433) (lf 7379562415175108132908) (lf 141300197728433) (lf 141300197728433)) (lf 17114603743)) (node (node (lf 927837190414786698) (lf 70926620958785) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11289920813158069854226) (lf 6420169578360718196752) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51132727140365) (lf 9372026949020989390894) (lf 51132727140365) (lf 51132727140365)) (lf 7315693637)) (node (node (lf 117659959279762) (lf 3473689) (lf 117659959279762) (lf 117659959279762)) (node (lf 34638710399027) (lf 9298239956233342550032) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709085573325) (lf 8855365002464456196160) (lf 123709085573325) (lf 123709085573325)) (lf 8523751471)) (node (node (lf 10671579279) (lf 3440993) (lf 10671579279) (lf 10671579279)) (node (lf 1564735) (lf 9371756723147742019612) (lf 1564735) (lf 1564735)) (node (lf 66526426882121) (lf 1458226) (lf 66526426882121) (lf 66526426882121)) (lf 66528440377399))) (node (node (node (lf 81000834017453136196747268) (lf 141304224653533) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7315234829) (lf 819750800632234030) (lf 7315234829) (lf 7315234829)) (node (lf 13758963909) (lf 8855364991469339918380) (lf 13758963909) (lf 13758963909)) (lf 70925010214945)) (node (node (lf 97317584773263) (lf 141304358772929) (lf 97317584773263) (lf 97317584773263)) (node (lf 103916265447603) (lf 7084324422609508073488) (lf 103916265447603) (lf 103916265447603)) (node (lf 121509793800333) (lf 9298276004821570879540) (lf 121509793800333) (lf 121509793800333)) (lf 8121098345)) (node (node (lf 6862900449933387776138) (lf 3260715) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 1144009971319816216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709085524113) (lf 7896134315027861192776) (lf 123709085524113) (lf 123709085524113)) (lf 141303419347153)) (node (node (lf 53328528793617) (lf 3162479) (lf 53328528793617) (lf 53328528793617)) (node (lf 96114251527134608856891422) (lf 9371909845535072895004) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 123709622509769) (lf 140204444672231))))) (node (node (node (node (node (lf 90117) (lf 140204310421687) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 3309935) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405471) (lf 7084324430306089467934) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930377)) (node (node (lf 95118293049483) (lf 139104127525053) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460010125) (lf 927837185984978990) (lf 103915460010125) (lf 103915460010125)) (node (lf 1026932878649892996) (lf 9150666019036560490540) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 106390194929469984315408416)) (node (node (lf 97317584773261) (lf 141304224555201) (lf 97317584773261) (lf 97317584773261)) (node (lf 99517816152213) (lf 9150359758868735950864) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 7896071254737473241142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15638257865)) (node (node (lf 33537319477261) (lf 3227955) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 963870381587218456) (lf 33539064504349) (lf 33539064504349)) (node (lf 8855378520966094717072) (lf 9150593976835685220424) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1153054011597586608))) (node (node (node (lf 89070240874628) (lf 136905775554745) (lf 89070240874628) (lf 89070240874628)) (node (lf 864779649745649808) (lf 3342711) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551768223) (lf 7527172388865490616350) (lf 140200551768223) (lf 140200551768223)) (lf 2056395)) (node (node (lf 7527046286980775231620) (lf 141304358953151) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243471) (lf 1116998268757762112) (lf 4228243471) (lf 4228243471)) (node (lf 14564270277) (lf 7896071250339426730030) (lf 14564270277) (lf 14564270277)) (lf 141302345375905)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 7084387473004291375120) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523156041) (lf 9371909859828724056118) (lf 44535523156041) (lf 44535523156041)) (lf 68726792429645)) (node (node (lf 121506840682637) (lf 3440961) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 963883575726948376) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443449541) (lf 8265105228598277226574) (lf 16443449541) (lf 16443449541)) (lf 16846315699))) (node (node (node (lf 1677860873) (lf 17114833147) (lf 1677860873) (lf 1677860873)) (node (lf 1368229) (lf 783715955024183312) (lf 1368229) (lf 1368229)) (node (lf 96718788228421268019740704) (lf 9371729710346070769708) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 14832738461)) (node (node (lf 96216999387275) (lf 70927023743073) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460909) (lf 1080981565829988419) (lf 12953460909) (lf 12953460909)) (node (lf 13893214411) (lf 9150512897748741242926) (lf 13893214411) (lf 13893214411)) (lf 1876131)) (node (node (lf 12147990677) (lf 3293455) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 8855364976076177129488) (lf 4362543157) (lf 4362543157)) (node (lf 62128917192777) (lf 8855364999165921312826) (lf 62128917192777) (lf 62128917192777)) (lf 132507057627309)) (node (node (lf 10551960982613844549658) (lf 3260753) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 139101174472861) (lf 9150359765465805717532) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577667287) (lf 9372026976508780085344) (lf 16577667287) (lf 16577667287)) (lf 139104933028069))) (node (node (node (lf 909811796654784651) (lf 114852675792889672658419804) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3959808045) (lf 1116978477548462108) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595480224) (lf 8855301941074556616748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 14966972575)) (node (node (lf 44531361898509) (lf 116061638510497148122693696) (lf 44531361898509) (lf 44531361898509)) (node (lf 6863008549520194945170) (lf 7526974222785304559632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306155323595) (lf 9298023803242437673012) (lf 130306155323595) (lf 130306155323595)) (lf 16443613413)) (node (node (lf 2080612379) (lf 3359007) (lf 2080612379) (lf 2080612379)) (node (lf 105016045559987) (lf 1008892084880637976) (lf 105016045559987) (lf 105016045559987)) (node (lf 114912858284177) (lf 9371954901322555981888) (lf 114912858284177) (lf 114912858284177)) (lf 1648379043114500142)) (node (node (lf 122608365592719) (lf 3195235) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356211743) (lf 7527109337371195686940) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769369) (lf 1769560) (lf 66526963769369) (lf 66526963769369)) (lf 69826975260727)))) (node (node (node (node (lf 155655) (lf 9150697582724241866934) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 3178869) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200686117047) (lf 7084333437505344225310) (lf 140200686117047) (lf 140200686117047)) (lf 1827037)) (node (node (lf 112709673787525) (lf 9445872513899808129212) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580074636) (lf 1144009973803499566) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15503909071) (lf 9371756733043346669614) (lf 15503909071) (lf 15503909071)) (lf 141302345490641)) (node (node (lf 114910844690577) (lf 141303419248833) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702859493557) (lf 7600842263873569800208) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376005711) (lf 9298023804341949300790) (lf 6376005711) (lf 6376005711)) (lf 16712081641)) (node (node (lf 85837127663781805736280076) (lf 3178813) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 1135007169977434136) (lf 35738221977645) (lf 35738221977645)) (node (lf 1761491) (lf 8855365009061525962828) (lf 1761491) (lf 1761491)) (lf 9445818463007429755056))) (node (node (node (lf 4630683653) (lf 141303956283625) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453079184) (lf 3187075) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751483038) (lf 8855364983772758523934) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1810525)) (node (node (lf 25840603766799) (lf 1153061709118619838) (lf 25840603766799) (lf 25840603766799)) (node (lf 96768768655502) (lf 1080973869248479299) (lf 96768768655502) (lf 96768768655502)) (node (lf 15638077641) (lf 9371810776238875213870) (lf 15638077641) (lf 15638077641)) (lf 9445746397716005126304)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 16577405111) (lf 9298023783451228373008) (lf 16577405111) (lf 16577405111)) (node (lf 53331750412361) (lf 9371954895824997842998) (lf 53331750412361) (lf 53331750412361)) (lf 13429788193594314358828)) (node (node (lf 121508719730837) (lf 3178821) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 1080981565829988376) (lf 106115557187741) (lf 106115557187741)) (node (lf 14832672917) (lf 8855446074954330406990) (lf 14832672917) (lf 14832672917)) (lf 68727597867061))) (node (node (node (lf 13490004101) (lf 17114816755) (lf 13490004101) (lf 13490004101)) (node (lf 1908903) (lf 100066497314840) (lf 1908903) (lf 1908903)) (node (lf 141300197744829) (lf 9150395803058917769260) (lf 141300197744829) (lf 141300197744829)) (lf 8523620447)) (node (node (lf 113811198713999) (lf 70926889590881) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174817457) (lf 702640708586242064) (lf 16174817457) (lf 16174817457)) (node (lf 13893197963) (lf 8855401021365870575662) (lf 13893197963) (lf 13893197963)) (lf 1990891)) (node (node (lf 14429708435) (lf 3522833) (lf 14429708435) (lf 14429708435)) (node (lf 12953526455) (lf 8265105194513416765456) (lf 12953526455) (lf 12953526455)) (node (lf 101553901350691461298487368) (lf 7527172407557188288576) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 9298240007368016167084)) (node (node (lf 88521357615247) (lf 3178841) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905906333) (lf 8264925057125391384604) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577716439) (lf 9372063014101892137072) (lf 16577716439) (lf 16577716439)) (lf 16712114357))) (node (node (node (lf 42333143965709) (lf 141304224768237) (lf 42333143965709) (lf 42333143965709)) (node (lf 1342104577880981514) (lf 810742495423397932) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (lf 53332690018385)) (node (node (lf 44533509398541) (lf 141304359002337) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 8855139796094808195088) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510062301381) (lf 8855355988668131672116) (lf 121510062301381) (lf 121510062301381)) (lf 15369543845)) (node (node (lf 10537361555) (lf 3178785) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 864785690750451736) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709085556937) (lf 9372062987713613070400) (lf 123709085556937) (lf 123709085556937)) (lf 8657969261)) (node (node (lf 18144022470673) (lf 3342691) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823350956063) (lf 7600959364060951412764) (lf 69823350956063) (lf 69823350956063)) (node (lf 12691900407449987498008) (lf 2097280) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 113039213253971786519593014)))) (node (node (node (node (lf 548883) (lf 70926621139061) (lf 548883) (lf 548883)) (node (lf 87046201075363972785569808) (lf 3309941) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015911309487) (lf 9297942726354516951070) (lf 105015911309487) (lf 105015911309487)) (lf 1810587)) (node (node (lf 95118293049477) (lf 8658083959) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 1008906383028650038) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15436792008) (lf 9150404811357684154414) (lf 15436792008) (lf 15436792008)) (lf 141302345474265)) (node (node (lf 7674638256168252850316) (lf 9482770506746634698944) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460757) (lf 9297942718657935556624) (lf 134702859460757) (lf 134702859460757)) (node (lf 114912858300559) (lf 8855355989767643299894) (lf 114912858300559) (lf 114912858300559)) (lf 15906726091)) (node (node (lf 103914654638235) (lf 3162431) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311901) (lf 1008911876090232856) (lf 68723839311901) (lf 68723839311901)) (node (lf 14564352197) (lf 9371909871923351961676) (lf 14564352197) (lf 14564352197)) (lf 7986896947))) (node (node (node (lf 10000375941) (lf 141303956185305) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 3539325) (lf 1466531) (lf 1466531)) (node (lf 35738356260897) (lf 8855446048566051340318) (lf 35738356260897) (lf 35738356260897)) (lf 1843421)) (node (node (lf 43433863667727) (lf 1148555360443547838) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 1080976068271767619) (lf 1450033) (lf 1450033)) (node (lf 119311039013061) (lf 9371846805035894243374) (lf 119311039013061) (lf 119311039013061)) (lf 942181)) (node (node (lf 83417800140907063963435012) (lf 3244301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577388723) (lf 8265042144118633463824) (lf 16577388723) (lf 16577388723)) (node (lf 53331750412305) (lf 9298276005921082507318) (lf 53331750412305) (lf 53331750412305)) (lf 139104396091627)) (node (node (lf 8117414157133615939732) (lf 3293509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021045) (lf 1117024657037197336) (lf 139100906021045) (lf 139100906021045)) (node (lf 990910679371776148) (lf 9372062995410194464846) (lf 990910679371776148) (lf 990910679371776148)) (lf 13724936103172250681396))) (node (node (node (lf 1006739467) (lf 16846250171) (lf 1006739467) (lf 1006739467)) (node (lf 1908901) (lf 131952334995480) (lf 1908901) (lf 1908901)) (node (lf 141300197744817) (lf 9150404810258172526636) (lf 141300197744817) (lf 141300197744817)) (lf 6375989279)) (node (node (lf 113811198828687) (lf 70926889394241) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 1008885487810838544) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928820162629) (lf 9371954891426951331886) (lf 59928820162629) (lf 59928820162629)) (lf 1876069)) (node (node (lf 14362591378) (lf 3277077) (lf 14362591378) (lf 14362591378)) (node (lf 16711688377) (lf 9150593946049359642640) (lf 16711688377) (lf 16711688377)) (node (lf 101553901350691461298454544) (lf 8855355995265201438784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9298240007367613317292)) (node (node (lf 14966595743) (lf 3293529) (lf 14966595743) (lf 14966595743)) (node (lf 9298023808194401632412) (lf 7527082315773431414812) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332287348809) (lf 1163278) (lf 53332287348809) (lf 53332287348809)) (lf 9298276040563618513076))) (node (node (node (lf 81000833945388945089052676) (lf 141304224719085) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7315267629) (lf 1008900885470511148) (lf 7315267629) (lf 7315267629)) (node (lf 97926681079912863791333380) (lf 9150503889449974857772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70925010280529)) (node (node (lf 97316511015053) (lf 141304358969537) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299827) (lf 8855148803294062952464) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510062301325) (lf 9298167918430513791028) (lf 121510062301325) (lf 121510062301325)) (lf 1908967)) (node (node (lf 10671579275) (lf 3162411) (lf 10671579275) (lf 10671579275)) (node (lf 1126004373065261234) (lf 1008901980485435416) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709085556881) (lf 8855355999663247949896) (lf 123709085556881) (lf 123709085556881)) (lf 111225898279994892218925104)) (node (node (lf 35736342749209) (lf 3260781) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216607263) (lf 8855364982673246896156) (lf 69823216607263) (lf 69823216607263)) (lf 15101272279) (lf 113039213249465437307715638)))) (node (node (node (node (lf 1335429) (lf 113643749955258445145505848) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 3228023) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866527) (lf 7084387480700872769566) (lf 140200551866527) (lf 140200551866527)) (lf 1826971)) (node (node (lf 6346382602072256233604) (lf 8523800639) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385063) (lf 1080966176089964602) (lf 385063) (lf 385063)) (node (lf 12101460473106039078920) (lf 8855274920576303972398) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 141302345474209)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 9297969740255699828752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13893197967) (lf 8265105215404137693238) (lf 13893197967) (lf 13893197967)) (lf 62129722662957)) (node (node (lf 88521223348365) (lf 3326271) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 1080973869248479256) (lf 68723570745373) (lf 68723570745373)) (node (lf 14161584277) (lf 9298239989218691383372) (lf 14161584277) (lf 14161584277)) (lf 16443662515))) (node (node (node (lf 13221666949) (lf 9187586568371679461560) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 3178881) (lf 12282355879) (lf 12282355879)) (node (lf 96716463925156082222497824) (lf 7527055302971760164908) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1810637)) (node (node (lf 81605370723245044590043146) (lf 70927023841345) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11879702701) (lf 1080977171206242382) (lf 11879702701) (lf 11879702701)) (node (lf 119310502109321) (lf 9150503890549486485550) (lf 119310502109321) (lf 119310502109321)) (lf 1594336947097862210)) (node (node (lf 10182836931262867980292) (lf 3162383) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16577388711) (lf 8855355968876922372112) (lf 16577388711) (lf 16577388711)) (node (lf 44535388905489) (lf 9298023806540972556346) (lf 44535388905489) (lf 44535388905489)) (lf 139104396091621)) (node (node (lf 1302559) (lf 3375437) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 7526983236581629083676) (lf 106115557138589) (lf 106115557138589)) (node (lf 1098999269854576788) (lf 9372026971011221946454) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16712114419))) (node (node (node (lf 10403029131) (lf 70926889558077) (lf 10403029131) (lf 10403029131)) (node (lf 1515657) (lf 927827290380328988) (lf 1515657) (lf 1515657)) (node (lf 141300197728417) (lf 7527136367765052981292) (lf 141300197728417) (lf 141300197728417)) (lf 15101321375)) (node (node (lf 927837191354318991) (lf 70926084087873) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11289920815357093109778) (lf 6641530507245635469328) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 59928820162573) (lf 9372062977818008420398) (lf 59928820162573) (lf 59928820162573)) (lf 7852564549)) (node (node (lf 48930482233365) (lf 3522841) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228358203) (lf 9372026932528314974224) (lf 4228358203) (lf 4228358203)) (node (lf 132505178595533) (lf 8265105220901695832128) (lf 132505178595533) (lf 132505178595533)) (lf 7583948847)) (node (node (lf 12819095707) (lf 3473761) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 7896026204447548293148) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106505241) (lf 1540156) (lf 48934106505241) (lf 48934106505241)) (lf 69827109511255))) (node (node (node (lf 81000834017453136398098436) (lf 141304224653501) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59927477723149) (lf 837765199141748782) (lf 59927477723149) (lf 59927477723149)) (node (lf 112713432342661) (lf 9150512896649229615148) (lf 112713432342661) (lf 112713432342661)) (lf 106390194929471084095537232)) (node (node (lf 114909770817679) (lf 141304224751857) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702591025331) (lf 7527046280379342618640) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886822541) (lf 9372062981116543303732) (lf 130305886822541) (lf 130305886822541)) (lf 7584161865)) (node (node (lf 1286173) (lf 3309867) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1080962874132037656) (lf 1548349) (lf 1548349)) (node (lf 132505178546321) (lf 8265069196502723313736) (lf 132505178546321) (lf 132505178546321)) (lf 141303419347121)) (node (node (lf 18143888220177) (lf 3211631) (lf 18143888220177) (lf 18143888220177)) (node (lf 96114251527134608856825886) (lf 9298167905236374257692) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136904298930391) (lf 140204444672215))))) (node (node (node (node (node (lf 155653) (lf 9372063017957968363734) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 3342703) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117051) (lf 7527046288075924013086) (lf 140200686117051) (lf 140200686117051)) (lf 1117015867454570696)) (node (node (lf 112710479093899) (lf 9445872513900345131228) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304812884133) (lf 1008901984982138926) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430101705) (lf 9372026947921477763116) (lf 14430101705) (lf 14430101705)) (lf 123710025179345)) (node (node (lf 114909770817677) (lf 141303956250849) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 6862972500923845558288) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 8265006136212335362102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175145189)) (node (node (lf 33537050976269) (lf 3277107) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 1008906378532012056) (lf 68723570860085) (lf 68723570860085)) (node (lf 8855446076609906966672) (lf 9371954905720602493000) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1085497268139327664))) (node (node (node (lf 1089541) (lf 141303956299993) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505680) (lf 3375481) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7084410014100092207262) (lf 8855355976573503766558) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1663131)) (node (node (lf 7527046286980976582788) (lf 141304358756543) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015240155279) (lf 1144019869408149568) (lf 105015240155279) (lf 105015240155279)) (node (lf 15638012101) (lf 8265006131814288850990) (lf 15638012101) (lf 15638012101)) (lf 9445746397716005191888)) (node (node (lf 1269907) (lf 3293443) (lf 1269907) (lf 1269907)) (node (lf 12416639155) (lf 8855274904083629555728) (lf 12416639155) (lf 12416639155)) (node (lf 53331750412365) (lf 8855446061760190873654) (lf 53331750412365) (lf 53331750412365)) (lf 59930162339885)) (node (node (lf 121508719763613) (lf 3473729) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 1008919572671741976) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14564237461) (lf 8855401038958056620110) (lf 14564237461) (lf 14564237461)) (lf 16309182643))) (node (node (node (lf 4899086345) (lf 16980599027) (lf 4899086345) (lf 4899086345)) (node (lf 1450151) (lf 819744752043212816) (lf 1450151) (lf 1450151)) (node (lf 106115691421881) (lf 6715425585324827770924) (lf 106115691421881) (lf 106115691421881)) (lf 16980353181)) (node (node (lf 113809185431691) (lf 70927023743041) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686289) (lf 1080987066810892384) (lf 11879686289) (lf 11879686289)) (node (lf 15772262603) (lf 9298086850338686091310) (lf 15772262603) (lf 15772262603)) (lf 1925351)) (node (node (lf 12147925125) (lf 3326223) (lf 12147925125) (lf 12147925125)) (node (lf 4362543129) (lf 9150512881256066826256) (lf 4362543129) (lf 4362543129)) (node (lf 53331750363153) (lf 9150512904345811009594) (lf 53331750363153) (lf 53331750363153)) (lf 139104127590605)) (node (node (lf 86441664369572614550798350) (lf 3293521) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103915996946589) (lf 6862972507520915324956) (lf 103915996946589) (lf 103915996946589)) (node (lf 1777879) (lf 9298276029010826690656) (lf 1777879) (lf 1777879)) (lf 16980582645))) (node (node (node (lf 1155085) (lf 114852675792889672658419772) (lf 1155085) (lf 1155085)) (node (lf 1342104577880981514) (lf 783713201077731358) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 9445602264933327044768) (lf 9150449846254446313516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17114587295)) (node (node (lf 44532435656719) (lf 116061638510494949099438144) (lf 44532435656719) (lf 44532435656719)) (node (lf 8929061901273753084066) (lf 7600761199080276983824) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130305886871749) (lf 9371810779537410097204) (lf 130305886871749) (lf 130305886871749)) (lf 15906676933)) (node (node (lf 3959660571) (lf 3440927) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559963) (lf 1008893184392282136) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506252353743) (lf 9298239982621621616704) (lf 132506252353743) (lf 132506252353743)) (lf 1648386740366983214)) (node (node (lf 8191210140627843104910) (lf 3228003) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956087) (lf 8855301932278463594524) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426767385) (lf 1933420) (lf 66526426767385) (lf 66526426767385)) (lf 65428660084791)))) (node (node (node (node (lf 548871) (lf 9372063017957162926262) (lf 548871) (lf 548871)) (node (lf 87046200935750735069642768) (lf 3195253) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691307167) (lf 8264925058224903012382) (lf 106115691307167) (lf 106115691307167)) (lf 1810643)) (node (node (lf 95118293082253) (lf 9335178535360133824700) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877965025444) (lf 1144009971319988270) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 126458200178888) (lf 7084369475098456277038) (lf 126458200178888) (lf 126458200178888)) (lf 123710025113761)) (node (node (lf 6493974569610265067656) (lf 9482770506747171700960) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702591025301) (lf 8264925050528321617936) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465167) (lf 9371810780636921724982) (lf 5436465167) (lf 5436465167)) (lf 16175145161)) (node (node (lf 85837127663781805736230924) (lf 3244349) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 864793387331960856) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990867) (lf 8855401037858544992332) (lf 1990867) (lf 1990867)) (lf 1990771))) (node (node (node (lf 9463472261) (lf 141303956283609) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453062800) (lf 3219847) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9371810785588483047582) (lf 8265105202209998159902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6510321741)) (node (node (lf 43432789811215) (lf 9445881521099733975230) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465417232526) (lf 1008918477656555596) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027399305) (lf 7527172397661583638574) (lf 14027399305) (lf 14027399305)) (lf 9445746397715736690848)) (node (node (lf 14161436819) (lf 3424519) (lf 14161436819) (lf 14161436819)) (node (lf 12819292339) (lf 9371810759746200797200) (lf 12819292339) (lf 12819292339)) (node (lf 62127843434569) (lf 9150666024534118629430) (lf 62127843434569) (lf 62127843434569)) (lf 13429734148748914294828)) (node (node (lf 121508719730829) (lf 3195205) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 1144031961552699416) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443482261) (lf 9150593980134220103758) (lf 16443482261) (lf 16443482261)) (lf 68727329300533))) (node (node (node (lf 13490069641) (lf 17114816747) (lf 13490069641) (lf 13490069641)) (node (lf 1450149) (lf 112161125400600) (lf 1450149) (lf 1450149)) (node (lf 106115691389089) (lf 7084369473998944649260) (lf 106115691389089) (lf 106115691389089)) (lf 6376054863)) (node (node (lf 96217938911371) (lf 70926889590849) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686353) (lf 819734300642705424) (lf 16174686353) (lf 16174686353)) (node (lf 15772246155) (lf 9371909855430677545006) (lf 15772246155) (lf 15772246155)) (lf 1925283)) (node (node (lf 14429905043) (lf 3178773) (lf 14429905043) (lf 14429905043)) (node (lf 16711622839) (lf 8855401004873196158992) (lf 16711622839) (lf 16711622839)) (node (lf 101553310987325458780586000) (lf 7600959383852160712768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8855504637150434525356)) (node (node (lf 105014166282395) (lf 3211609) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 8855220867485170778140) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1827031) (lf 9372081028500401651824) (lf 1827031) (lf 1827031)) (lf 16980549861))) (node (node (node (lf 42334217707533) (lf 141304224768189) (lf 42334217707533) (lf 42334217707533)) (node (lf 163831125213194) (lf 837764099630121004) (lf 163831125213194) (lf 163831125213194)) (node (lf 55530505183301) (lf 7600977387255553949740) (lf 55530505183301) (lf 55530505183301)) (lf 70925010329681)) (node (node (lf 82209907429036952849072136) (lf 141304359002305) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1482805) (lf 9150287701274697891856) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 9298077846437966217268) (lf 130306155323589) (lf 130306155323589)) (lf 9003074085041038983332)) (node (node (lf 10537361547) (lf 3211553) (lf 10537361547) (lf 10537361547)) (node (lf 105015911276699) (lf 1116987273641295896) (lf 105015911276699) (lf 105015911276699)) (node (lf 132505178579145) (lf 9372081002112122585152) (lf 132505178579145) (lf 132505178579145)) (lf 7584194641)) (node (node (lf 35736342749213) (lf 3178861) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576148511) (lf 8265042150715703230492) (lf 34638576148511) (lf 34638576148511)) (lf 12691900403601495359512) (lf 113039213253971786519461942)))) (node (node (node (node (lf 9518817189505810874372) (lf 66528440393817) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 88521357631633) (lf 3342709) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200551866551) (lf 9371729702649489375262) (lf 140200551866551) (lf 140200551866551)) (lf 1827027)) (node (node (lf 112710479093893) (lf 70927023792191) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 1080963977066709046) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15436792014) (lf 9297978763947629002798) (lf 15436792014) (lf 15436792014)) (lf 123709890961569)) (node (node (lf 7674638256168252850312) (lf 9482770504547611443392) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 6936804533563976614036) (lf 9371729694952907980816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14966989007) (lf 9150503894947532996662) (lf 14966989007) (lf 14966989007)) (lf 137454793089226)) (node (node (lf 86322065875085) (lf 3211583) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 1080969471201902616) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443449555) (lf 8855446073854818779212) (lf 16443449555) (lf 16443449555)) (lf 16577896691))) (node (node (node (lf 11074117765) (lf 9445854497302812360920) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 3359103) (lf 12148121765) (lf 12148121765)) (node (lf 70922862583869) (lf 9372026940224896368670) (lf 70922862583869) (lf 70922862583869)) (lf 15101305037)) (node (node (lf 81604190059559036492267526) (lf 2105473) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362477585) (lf 1117004865827602499) (lf 4362477585) (lf 4362477585)) (node (lf 128107132035269) (lf 7600977388355065577518) (lf 128107132035269) (lf 128107132035269)) (lf 827459)) (node (node (lf 10182728842672787832836) (lf 3260685) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819292327) (lf 7600977371862391160848) (lf 12819292327) (lf 12819292327)) (node (lf 62127843434513) (lf 9372080996614564446262) (lf 62127843434513) (lf 62127843434513)) (lf 132507057873101)) (node (node (lf 8117414157133615939724) (lf 3342661) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 1144046255204073496) (lf 103916399599773) (lf 103916399599773)) (node (lf 1098999269854691476) (lf 8855446079352376918102) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 13724918087124272316468))) (node (node (node (lf 106507) (lf 9372081034555501134010) (lf 106507) (lf 106507)) (node (lf 1515697) (lf 131948912074776) (lf 1515697) (lf 1515697)) (node (lf 141300197744801) (lf 7084387488397454164012) (lf 141300197744801) (lf 141300197744801)) (lf 15101321431)) (node (node (lf 783713206245908618) (lf 70926621089889) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11289668611578937106450) (lf 1080943082922508304) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 44535388872717) (lf 9150666020136072118318) (lf 44535388872717) (lf 44535388872717)) (lf 7047258181)) (node (node (lf 14362787986) (lf 3293461) (lf 14362787986) (lf 14362787986)) (node (lf 1116998273120780468) (lf 9371954874934276915216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 101553901350691461164236816) (lf 9371864829330008408128) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523751527)) (node (node (lf 105014166282383) (lf 3342681) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298010295745849426076) (lf 7896017197248293535772) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66526963769431) (lf 1212436) (lf 66526963769431) (lf 66526963769431)) (lf 2023543))) (node (node (node (lf 81000834017446539126980612) (lf 141304224719069) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094009357) (lf 1080958479508570156) (lf 4094009357) (lf 4094009357)) (node (lf 11953940559313576148996) (lf 7896134299634698403884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 53332287299617)) (node (node (lf 114908697059469) (lf 141304358904033) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 6420241635954756255760) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 9150666023434607001652) (lf 130306155323533) (lf 130306155323533)) (lf 2023655)) (node (node (lf 12550660251) (lf 3195179) (lf 12550660251) (lf 12550660251)) (node (lf 1126004373065261210) (lf 1080959575597105176) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 132505178579089) (lf 9298077857433082495048) (lf 132505178579089) (lf 132505178579089)) (lf 141303419347177)) (node (node (lf 53328528793625) (lf 3309933) (lf 53328528793625) (lf 53328528793625)) (node (lf 96111964126363120197550110) (lf 9371873816738053865500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14564384969) (lf 140204444672243)))) (node (node (node (node (lf 1204363) (lf 113643749955257345633878072) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 3252619) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015642808479) (lf 7379562407478526738462) (lf 105015642808479) (lf 105015642808479)) (lf 1728715)) (node (node (lf 7526974222789667537028) (lf 115457138711704186634616894) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243471) (lf 1144016570873266234) (lf 4228243471) (lf 4228243471)) (node (lf 12101532530700077006856) (lf 9297996778346138517550) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 141302345441489)) (node (node (lf 1220755) (lf 3219847) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424645268) (lf 7896026197850478526480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14966972559) (lf 8855401025763917086774) (lf 14966972559) (lf 14966972559)) (lf 68727060930637)) (node (node (lf 103914654638229) (lf 3350935) (lf 103914654638229) (lf 103914654638229)) (node (lf 95507501207548606221221916) (lf 927853678659469336) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443400341) (lf 9372026965513663807564) (lf 16443400341) (lf 16443400341)) (lf 16846348531))) (node (node (node (lf 13221798021) (lf 9445854497302006923448) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 3244417) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 7600842279266732589100) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2072797)) (node (node (lf 81605370723245044590043142) (lf 70927023808625) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12953460911) (lf 1080977167783411779) (lf 12953460911) (lf 12953460911)) (node (lf 128107668971721) (lf 9371864819434403758126) (lf 128107668971721) (lf 128107668971721)) (lf 1892581)) (node (node (lf 10182836931263069331460) (lf 3211535) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925158) (lf 9371864802941729341456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62128917192781) (lf 9371810782835944980538) (lf 62128917192781) (lf 62128917192781)) (lf 132507057823949)) (node (node (lf 34636831121423) (lf 3178833) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472885) (lf 9371657643955939688476) (lf 139101174472885) (lf 139101174472885)) (node (lf 1761367) (lf 9372081014206750490710) (lf 1761367) (lf 1761367)) (lf 16980549875))) (node (node (node (lf 13624254603) (lf 70926889492541) (lf 13624254603) (lf 13624254603)) (node (lf 1908921) (lf 1008895937198424092) (lf 1908921) (lf 1908921)) (node (lf 7121298999747529801888) (lf 7600923344060025405484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 14967038159)) (node (node (lf 927837191354310794) (lf 116061638510497148659695712) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11289920815357227327506) (lf 6862891436130552741904) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 59928551661581) (lf 9372080992216517935150) (lf 59928551661581) (lf 59928551661581)) (lf 15906709733)) (node (node (lf 48932092846101) (lf 3375389) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094124083) (lf 9372062961325334003728) (lf 4094124083) (lf 4094124083)) (node (lf 114912858316945) (lf 8855401031261475225664) (lf 114912858316945) (lf 114912858316945)) (lf 8523472943)) (node (node (lf 105014032031887) (lf 3514795) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244527) (lf 8264961085922410414108) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426882073) (lf 1556542) (lf 66526426882073) (lf 66526426882073)) (lf 69827109511223))) (node (node (node (lf 86321394720907) (lf 141304224522429) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915728511117) (lf 900815593925050414) (lf 103915728511117) (lf 103915728511117)) (node (lf 15369576645) (lf 8855446056262632734764) (lf 15369576645) (lf 15369576645)) (lf 106389051217826615441096736)) (node (node (lf 114910844559503) (lf 141304224751841) (lf 114910844559503) (lf 114910844559503)) (node (lf 103915996995749) (lf 7600833256674315042832) (lf 103915996995749) (lf 103915996995749)) (node (lf 130306960629901) (lf 7896044233139708969014) (lf 130306960629901) (lf 130306960629901)) (lf 8121032777)) (node (node (lf 15944730714125) (lf 3326251) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026805) (lf 837769590141796376) (lf 35738222026805) (lf 35738222026805)) (node (lf 132506252353681) (lf 8855365006862502707272) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081)) (node (node (lf 35736342732825) (lf 3244399) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251527134608588390430) (lf 9372026939125384740892) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15101272265) (lf 140204444672183))))) (node (node (node (node (node (lf 548869) (lf 9372063017957968363702) (lf 548869) (lf 548869)) (node (lf 35736342700049) (lf 3457393) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691372719) (lf 9150359766565317345310) (lf 106115691372719) (lf 106115691372719)) (lf 778333)) (node (node (lf 86321394720901) (lf 9445872513900345131196) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 1080959579020197934) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503843529) (lf 9298276000423524368428) (lf 15503843529) (lf 15503843529)) (lf 141302345490649)) (node (node (lf 114910844559501) (lf 141303956250817) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 7379481334988652527632) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 8855301946572114755638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712016101)) (node (node (lf 85835946946058649289785356) (lf 3309875) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 1080963973643681816) (lf 68723570860077) (lf 68723570860077)) (node (lf 8855446076609906933904) (lf 9372026963314640552008) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1153054011597390000))) (node (node (node (lf 1409392645) (lf 141303956299961) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079196) (lf 3424633) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371810785588751548590) (lf 9371864810638310735902) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 2056347)) (node (node (lf 1171471) (lf 140204578889919) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 927851485340483656) (lf 105015105872015) (lf 105015105872015)) (node (lf 13490495625) (lf 8855301942174068244526) (lf 13490495625) (lf 13490495625)) (lf 8302034753247350751392)) (node (node (lf 1466515) (lf 3318163) (lf 1466515) (lf 1466515)) (node (lf 12819308727) (lf 8855301925681393827856) (lf 12819308727) (lf 12819308727)) (node (lf 62127843434573) (lf 9150593966940080570422) (lf 62127843434573) (lf 62127843434573)) (lf 68726792233005)) (node (node (lf 103914386137229) (lf 3506497) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187765) (lf 1080977167783411736) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443449493) (lf 9298122896727891165262) (lf 16443449493) (lf 16443449493)) (lf 2007157))) (node (node (node (lf 4899151881) (lf 16980599019) (lf 4899151881) (lf 4899151881)) (node (lf 1515687) (lf 1008895936393117712) (lf 1515687) (lf 1515687)) (node (lf 106115691421873) (lf 7084360466799689891884) (lf 106115691421873) (lf 106115691421873)) (lf 6510338135)) (node (node (lf 96217938927759) (lf 70927023611969) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686381) (lf 1117015863829921888) (lf 16174686381) (lf 16174686381)) (node (lf 13758980235) (lf 9371873826633658515502) (lf 13758980235) (lf 13758980235)) (lf 1990887)) (node (node (lf 810733704834072708) (lf 3375377) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120639513) (lf 9298086833846011674640) (lf 8120639513) (lf 8120639513)) (node (lf 62127843385361) (lf 9150593969139103825978) (lf 62127843385361) (lf 62127843385361)) (lf 139104127590573)) (node (node (lf 10551960982613844549646) (lf 3342673) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 139100905971885) (lf 7084333436405832597532) (lf 139100905971885) (lf 139100905971885)) (node (lf 16577650899) (lf 9372063005305799114848) (lf 16577650899) (lf 16577650899)) (lf 139104933028021))) (node (node (node (lf 42333143932939) (lf 114852675792889672121417788) (lf 42333143932939) (lf 42333143932939)) (node (lf 163831125229612) (lf 1008893184392585246) (lf 163831125229612) (lf 163831125229612)) (node (lf 9445602263833815416992) (lf 9298023798844391161900) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9371954918370892693662)) (node (node (lf 44531361882121) (lf 141304359002361) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929043885775664726162) (lf 7895909104260166680592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 7527172400960118521908) (lf 112713566560397) (lf 112713566560397)) (lf 16443547845)) (node (node (lf 3959676955) (lf 3490079) (lf 3959676955) (lf 3959676955)) (node (lf 138001528627387) (lf 1080950779503951896) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709085573265) (lf 9372026958916594040896) (lf 123709085573265) (lf 123709085573265)) (lf 1648386739695894574)) (node (node (lf 1318945) (lf 3260771) (lf 1318945) (lf 1318945)) (node (lf 35738356146207) (lf 9371810766343270563868) (lf 35738356146207) (lf 35738356146207)) (node (lf 12691900407449987498056) (lf 1998964) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 69826975031351)))) (node (node (node (node (lf 155659) (lf 9372058511608756486326) (lf 155659) (lf 155659)) (node (lf 87046201075363972919820304) (lf 3228021) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117039) (lf 8855220868584682405918) (lf 140200686117039) (lf 140200686117039)) (lf 1810635)) (node (node (lf 112710479126669) (lf 9445872510601273245884) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 1008905283517022260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14362984648) (lf 7896026214343152943150) (lf 14362984648) (lf 14362984648)) (lf 141302345490593)) (node (node (lf 7674566190327676371080) (lf 9482770506747171700928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103915996881045) (lf 8855220860888101011472) (lf 103915996881045) (lf 103915996881045)) (node (lf 6375989263) (lf 7896125297933001785398) (lf 6375989263) (lf 6375989263)) (lf 16712016073)) (node (node (lf 88521223397525) (lf 3277117) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311925) (lf 1008908577555300376) (lf 68723839311925) (lf 68723839311925)) (node (lf 1728659) (lf 9150548943038434689100) (lf 1728659) (lf 1728659)) (lf 7986913395))) (node (node (node (lf 10000343173) (lf 141303956283577) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 3391869) (lf 1351843) (lf 1351843)) (node (lf 9371806279240076607646) (lf 8855401012569777553438) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8389402717)) (node (node (lf 43433863553039) (lf 1153061709118423230) (lf 43433863553039) (lf 43433863553039)) (node (lf 855780697969049742) (lf 1008918473160097859) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15638143177) (lf 7600959373956556062766) (lf 15638143177) (lf 15638143177)) (lf 9445746396616225063072)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 135802505322675) (lf 7527172381168909221904) (lf 135802505322675) (lf 135802505322675)) (node (lf 44535523123217) (lf 9298239977124063477814) (lf 44535523123217) (lf 44535523123217)) (lf 13429788193594314162220)) (node (node (lf 6936696433977169445004) (lf 3227973) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665325) (lf 1080987063388209176) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443285653) (lf 9150666037728258162766) (lf 16443285653) (lf 16443285653)) (lf 13724936103172250681444))) (node (node (node (lf 109960827576452) (lf 17114816699) (lf 109960827576452) (lf 109960827576452)) (node (lf 1515685) (lf 113260637044760) (lf 1515685) (lf 1515685)) (node (lf 141300197744825) (lf 8264961094718503436332) (lf 141300197744825) (lf 141300197744825)) (lf 8523604055)) (node (node (lf 113810124955787) (lf 70926889525345) (lf 113810124955787) (lf 113810124955787)) (node (lf 8855301943827497320592) (lf 864770297587499024) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1053955576194228362) (lf 8855446057362144362542) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1990819)) (node (node (lf 14429905055) (lf 3195157) (lf 14429905055) (lf 14429905055)) (node (lf 12953526453) (lf 9371909838938003128336) (lf 12953526453) (lf 12953526453)) (node (lf 101553901283135817486237712) (lf 9371846814931498893376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9298240007368015970476)) (node (node (lf 10805829775) (lf 3227993) (lf 10805829775) (lf 10805829775)) (node (lf 9298023808194401697964) (lf 9150368772665060474908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2023639) (lf 9372081032898448162936) (lf 2023639) (lf 2023639)) (lf 16980549813))) (node (node (node (lf 42334217805837) (lf 139105067245805) (lf 42334217805837) (lf 42334217805837)) (node (lf 163831125229578) (lf 864785697394393132) (lf 163831125229578) (lf 163831125229578)) (node (lf 11953940561512800755778) (lf 8265060173910305767468) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 53332555800657)) (node (node (lf 82209907429036952849055752) (lf 141304358969585) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 6420178585559972954128) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724033677) (lf 7896134304032744914996) (lf 114912724033677) (lf 114912724033677)) (lf 1892455)) (node (node (lf 12550643867) (lf 3293473) (lf 12550643867) (lf 12550643867)) (node (lf 138001528610995) (lf 819750793317302296) (lf 138001528610995) (lf 138001528610995)) (node (lf 114912724066449) (lf 7600977402648716738632) (lf 114912724066449) (lf 114912724066449)) (lf 8657969233)) (node (node (lf 53328528793629) (lf 3195245) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576082975) (lf 8855355975473992138780) (lf 34638576082975) (lf 34638576082975)) (lf 103972048137830297584074776) (lf 113038991888536552793096246)))) (node (node (node (node (lf 1138821) (lf 70926621139033) (lf 1138821) (lf 1138821)) (node (lf 123705863954589) (lf 3162487) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911243935) (lf 7896026205547059920926) (lf 105015911243935) (lf 105015911243935)) (lf 1827019)) (node (node (lf 112711552835717) (lf 8658083903) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 900822190994817082) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 7084387489496965791790) (lf 1646665) (lf 1646665)) (lf 141302345474257)) (node (node (lf 7674638256168252833928) (lf 9482761497348356702400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857885867424759972) (lf 7600869285471334072336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448463) (lf 9371864823832450269238) (lf 14027448463) (lf 14027448463)) (lf 1941613)) (node (node (lf 103914386186389) (lf 3244351) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 1135012667535654936) (lf 68723570810925) (lf 68723570810925)) (node (lf 14564352149) (lf 9150593979034708475980) (lf 14564352149) (lf 14564352149)) (lf 16846332147))) (node (node (node (lf 13221601413) (lf 9445854497302812360888) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 3383707) (lf 12148056197) (lf 12148056197)) (node (lf 70922862583841) (lf 6862972516317008347180) (lf 70922862583841) (lf 70922862583841)) (lf 16980386013)) (node (node (lf 81605370651179753903570950) (lf 70927023841393) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583834161) (lf 963883575726948419) (lf 7583834161) (lf 7583834161)) (node (lf 114912455598217) (lf 7896125293534955274286) (lf 114912455598217) (lf 114912455598217)) (lf 942183)) (node (node (lf 10182836931263069331474) (lf 3293453) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802505322663) (lf 7896125277042280857616) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395977) (lf 8265006138411358617658) (lf 53331750395977) (lf 53331750395977)) (lf 139104127639725)) (node (node (lf 8117414155484147122316) (lf 3424585) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 6420178592157042720796) (lf 139100906021037) (lf 139100906021037)) (node (lf 1098997070428668052) (lf 9371954913417183887446) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 13724936101522781798452))) (node (node (node (lf 122891) (lf 2072701) (lf 122891) (lf 122891)) (node (lf 1450121) (lf 783712101566103580) (lf 1450121) (lf 1450121)) (node (lf 106115557105825) (lf 9150422824656682041388) (lf 106115557105825) (lf 106115557105825)) (lf 15101321423)) (node (node (lf 927828394321764490) (lf 70926621089857) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289920815357227335731) (lf 1143993478645219344) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 59929625501773) (lf 9298239972726016966702) (lf 59929625501773) (lf 59929625501773)) (lf 7852630117)) (node (node (lf 14362787998) (lf 3326229) (lf 14362787998) (lf 14362787998)) (node (lf 1531963) (lf 9150666003643397701648) (lf 1531963) (lf 1531963)) (node (lf 114912858317001) (lf 7896134310629814681664) (lf 114912858317001) (lf 114912858317001)) (lf 8523751503)) (node (node (lf 122606352326799) (lf 3318163) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808193998979228) (lf 9150395794262824747036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287348761) (lf 1310752) (lf 53332287348761) (lf 53332287348761)) (lf 69827109511283))) (node (node (node (lf 81000834017453136398098442) (lf 141304224719037) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7315365933) (lf 1116987273641484332) (lf 7315365933) (lf 7315365933)) (node (lf 11953940561512599404548) (lf 8265069181109560524844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 70925010280481)) (node (node (lf 88520417992841) (lf 141304358904001) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325524299797) (lf 6862963493724590800912) (lf 64325524299797) (lf 64325524299797)) (node (lf 130306960629957) (lf 9298239976024551850036) (lf 130306960629957) (lf 130306960629957)) (lf 1892519)) (node (node (lf 12550627467) (lf 3244331) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450842) (lf 1135002771930857496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 132506252353737) (lf 9371864833728054919240) (lf 132506252353737) (lf 132506252353737)) (lf 132507057856721)) (node (node (lf 35736342749201) (lf 3342701) (lf 35736342749201) (lf 35736342749201)) (node (lf 96114251527134608856891438) (lf 8855401011470265925660) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 16711885015) (lf 136905775538391)))) (node (node (node (node (lf 1335435) (lf 141303956300021) (lf 1335435) (lf 1335435)) (node (lf 123708011454621) (lf 3277175) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551833775) (lf 8855301933377975222302) (lf 140200551833775) (lf 140200551833775)) (lf 2056403)) (node (node (lf 7527046280383705464964) (lf 141304358985975) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516143) (lf 927847081589628992) (lf 516143) (lf 516143)) (node (lf 12101532535098593320968) (lf 9371783754641110941742) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 123709622460577)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8264961079325340647440) (lf 1499191) (lf 1499191)) (node (lf 999913480378728590) (lf 9150548930943806783542) (lf 999913480378728590) (lf 999913480378728590)) (lf 68727060930605)) (node (node (lf 121506840682645) (lf 3375425) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919687724) (lf 1008918473160097816) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16443482329) (lf 9298276018015710412876) (lf 16443482329) (lf 16443482329)) (lf 16577880275))) (node (node (node (lf 7231862348606289805445) (lf 9445854496202495295672) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531652258) (lf 3277185) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96718788228421268288241696) (lf 8264925065921484406828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1810589)) (node (node (lf 81605370723245044522893318) (lf 70927023808609) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702673) (lf 1117005968225271886) (lf 11879702673) (lf 11879702673)) (node (lf 8560262142083443753096) (lf 8265069182209072152622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925349)) (node (node (lf 10537312403) (lf 3244303) (lf 10537312403) (lf 10537312403)) (node (lf 3825655833) (lf 7896134284241535614992) (lf 3825655833) (lf 3825655833)) (node (lf 53331750395921) (lf 8855355991966666555450) (lf 53331750395921) (lf 53331750395921)) (lf 132507057823917)) (node (node (lf 10551816850933027127310) (lf 3211601) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 106115557073053) (lf 7084324429206577840156) (lf 106115557073053) (lf 106115557073053)) (node (lf 1540295950055702615) (lf 9150666047623862812768) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 139104664576181))) (node (node (node (lf 10403045515) (lf 68727329366109) (lf 10403045515) (lf 10403045515)) (node (lf 1908873) (lf 1008892084880957468) (lf 1908873) (lf 1908873)) (node (lf 9445602264933595545776) (lf 7896071249239915102252) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17114587351)) (node (node (lf 1187857) (lf 116061638510497148659695680) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 7084252365015470014480) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344827939107644646129676) (lf 7896026217641687826484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443580645)) (node (node (lf 10330428900450345582600) (lf 3391773) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4228341811) (lf 774704900767711256) (lf 4228341811) (lf 4228341811)) (node (lf 123709085573321) (lf 9371909865326282195008) (lf 123709085573321) (lf 123709085573321)) (lf 1648386740367179854)) (node (node (lf 12819095695) (lf 3539297) (lf 12819095695) (lf 12819095695)) (node (lf 35738356244511) (lf 8855256896282189807644) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769417) (lf 1605700) (lf 66526963769417) (lf 66526963769417)) (lf 66528440148023))) (node (node (node (lf 95117487743115) (lf 139104664527069) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812916909) (lf 918829992434565166) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490495621) (lf 9150593961442522431532) (lf 13490495621) (lf 13490495621)) (lf 106390194929471084095471648)) (node (node (lf 88520417976457) (lf 141304224751809) (lf 88520417976457) (lf 88520417976457)) (node (lf 103915996995733) (lf 8264916043329066860560) (lf 103915996995733) (lf 103915996995733)) (node (lf 8707854109071898132676) (lf 8264979114614571089974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175145191)) (node (node (lf 18143888187405) (lf 3162419) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026797) (lf 864791188308672536) (lf 35738222026797) (lf 35738222026797)) (node (lf 8855446076609906966728) (lf 9298086864632337252424) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419117745)) (node (node (lf 53328528777241) (lf 3260783) (lf 53328528777241) (lf 53328528777241)) (node (lf 96114251522628260181950494) (lf 9298275991627431346204) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16711950553) (lf 136905775308983))))))
set_option maxRecDepth 524288 in
private def p474091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c1f98bb89f0b016c1bb4083810605b40db42338da2121c766412b846604ac0b782e89e8737647a182e69f073e046e588c71b7d3e0646c88c11b851bd637a8de89eff17f42af86a49efb28dc4b14f7b814637427bcc97f1456262a7bbc05504d93dd619087ea88cf0b0c2334f73880637727b8c02f009d3dbe095812d0c513db6119879b0da13c1e4b9891b1e0d3dae48d897f05b53da605c893d123a25d41344f67925226227b2c9ad1ec728b44e645af893216ba7b0c44b1bb93d7e40789aa9ebb27c4507ca1d141d3d6e49489449eb33cc43da4f5792462502273c4e71ba13d566e88dd300b2026a7a9c2cd15a53d464f88f4f9242283c3d74f4d925225f27a5c6e311020c4c3e94f499b6a17745d74f479a4a1ff46df4f458cb23bea401c7f51006349a7a1c41505d13d0616387849e7f25d479eca2d13f5067622d819d044d24ae49589609e7708cc6ec4efd9dfa376279cc9751e6f28b44ca4f358bae2e1a747c8931b8506560ca8dd0907337747478dd8906b20d412e88389e67035c6e94f3193622804508412182423762797c249097e124a751c2330f363a8a3c3c78704b21e02407c91b12fd1e863d0880e9e5b24a450a41cd839a375a795ca17145626aa794ca1d13053c9e0d38dd09e4b28044cc4f23924627ca2d7c5af1bbd3c867488a189e3f248c4bc4f199cea3c6478ec983143a25da78cc35d1e313c0e43086d70f223c0a2e5c5cb1ba53c6e13c82689e33000c72b45cb8dea172c28e84949d770a7c75d4f17833a375a78ac35d04d93c4e4f68f1184f21cb2787c0050f220bcc16c4f0d84f209b2785cdd9065e3a3a784c29f04dd3c1e4d5846e85ff08cc09087a105fe0b9a403c795103e201a782c8611e070bcc3db4f01824208cc17f82e906d20dac3144eff865e3a341b6836f0c513bf602c8e3a81e303c46e94efb8c6a1a9277cc2770e613bde36d846e9deb1e3c40a87e89cdf1e3c7374ef38eda1d7a778c00304d124de4eb89369ddf09d41344eed800609a43968eeb92e628ac4f64e3d90b221846f58ddb033a38f2774c6731dcf1dc42a549d39dce3792493c92713a53b9e38886d09dcb21343684ee39bca37843b68a471dc62b122d2c5a51bbd396e72d89e09d6b1bd42e18eb49227244c6f54ee381e61e1248ac9151bd53b8602c80f1033602724e1ca011385048e091811f0c5138ee1198e3a904320846f14edf9d5a1af47624edd945624ea76dc2a101713b6636b86ba9daf20543c785ed1396273448d891d142e28343f48ed58d621ed2769c6e51bc9128e2518ed18b8a124a767cddb05fe3762766c4e700ba133a75fcebf04dd3b2e2b481149d931fa475887669d8f250c4eb8a029d8b14242868de1094312842484ec38f423762760c72d0e5209c442b83d69d7f0d746ed4ebd90ae1eba73ac35d1ce93a3611981211d193abe3c687911d5d3aee001826e9d730d5c137480f865e203a74ec5090a1a3ab46f086bd1d393abe7578de69d6f203c6f44e75800a39d275ac4a309253ace37086eb04c13ac650d8a1d13f939d63c88e749d5b14347564eaf8dce1b42756cde109de12842414eab85da0b62754c4a11bc13a9e42b885907a2112c6f54ea59bb23a8e09082ff06c60ba2750c5691bc13a7e0018e789d3b12842464e9b90ba237a74cc29d1bb93a5e3c786d71d2b24744f186ba9d270414277809c9d2328b44c04e8f824208cc17f836305c5050e0a18dd49d1b1e841754e8b84da3a264978e87945625ca742c2a118713a0e1ae8e569d03261c05c8e7f924e250a73ec2f305e238967128de69cf70a843b14e7984e209b273bc35905ad39d617982da9ce70b140884e71945a24f2737c8150fdd39b613882689cd719cc40b85e69cd328b44ba4e618d660f5c1e982ed06ae0d8c7304e6786ce21c41e94e658d6604f61ae82da826f04f4002813688ab11546eb4825904a37a2731c13b001e01e2730c2db1bb1397e0bf82129cbb0b340884e5b945626f272cc2e31bb1395e13a826c9cab09d4038442d885a3772729c2a11ba51a863508dd689f713ec6e84e5185f60c141304e4f84e20a2413680551ba1393621a885b073d392e1af82dc9c93125c723c5091c8b16f42474e438052388426e8e41936a01e449cc92912711de6371877910e61d2a71fc17f026938f6351845b045938ee09080229c731de46f24e378942377c23484970dea00a47108de51c6a379c36d8e009c6b1e5437186d09c6711a401284749c631ac423a4e2f805611d2716c5f31bc504ce17881329c570bc416c403b806e00ec6e8817f1ba91fb63f686b70fe138a642b87af0f661b5c17b8e279bca21ec6ed4e258b5e3752711c03b1ba93886014846909ba1b642394e1f8946378a70ec6b30e61386e183812105cd3866196812702b1385e3c78119024e04746ec8dd505ea0c8416c4e1588d21b6c709c4d508dd384614f835b04ea099a707c76d1bd9383607a85849c170bcc17b8dd91baa08cc09080330045382614f87669c0f120c01d85b49c0b1e4435d4e03892e11ba700c497094211d46ef4dff8a2e03626fec46908dd37ee21981bd07f537e607d81cf01ad37de1ab83591bb20ccc09382ea9beb09dc6f9c29f06b6099a03dc27b030a01de03b800300f537c606f80f5020a374c6eb82a3017b06f405dc0bb001202f26f7c0f51ba137b636c84d30e51) (ReplayFast.packedGroup 6 0x1e0c3b483d5122222443b086f10897173c6f443d5858e1e0c3b485cf1bd21bc43b0889b1bba112c14642898d7a125406b8271006e00cc2dd8ddf0da611a4012849708ea26bc49089f11356246c4fc89730e121b0401a802d003600641448de50dda1f343e8873f10160f5443d8deb122e0ea422582e91bba376414f835f04cd21ee3698ddf0ed61cb42698de1095221ea402c8051bd121ee2848f910a2e22446e982a10ec90f566f282710da6376c1ea87471bd5202e2fe855f097d0f5601a83d48e8f1dac42e872a8e7f15847a043d5922e0b0c146428981ae024c04b8089006e00cc2dd8ddf0da611a4012849708ea26c44918a11135e24844c689ab123627844c980350036006400b86e305120a0439f87471bce16dc6ed85fd1c160f546f5890d0cc221ec48b890d0d821af4405889f11463e6c1a5822508b90f566ed8de70da61b0435e8dd510b60f543db831d0f1e0d2458dc80b1bd1100e30986210b710f561ea8b1b19da33cc67c853f11aa37842b08cf687ab22d41bd827105e2376417382e906ae0f540c08131071a375c5cb82250586100c1a5845e87ab2fec5ff88d90741035e01b80330d7a035c31d83d50aae12543a2c58b0bea16ca306c2e91bb10f5606b8095011618ec01b80330b76377c3698469004a125c23a89ab123627844c987090d821af40168019002e12fc1ea84850bfa130c27f86e30e7a1d146f385b90c2a187c310860d1d7e3e7406a8f9b101621ea7cdc1bb11220c7c2108ddd115e0a7c7cd89169f3b22444c98dd302aa054c18f8421037607946ee822d053a3e6e21883fc9f1b1bc435d4ebf8da61b0435e880510f737a4378878f0d75183600c851f01a6054a06bc037006616ec38486bd005a183406b83d48b7718043e485b687ab12fc2fa849481af00dc01986bd0c1a035c7c5849481af21ec01b80330d7a1c243068f950b760a5c6ef86d308d2009424b84751356246c4b986c1002e0f541ab884f083209bc02b8dd31c1a03d41608f8d01ae0aa4332823b101622ca1eac7d10f9a00dc01986bd0e1218347ca85bb052e377c3698469004a125c23a89ab123625cc360801b00320ba46ec8495006600dc2c585f51f1a16cc706863f1ba60f5402b8ebe90f700b401b80330d7a1c243068f951bbe1b4c2348025092e11d44d6891d139a375443d85bd0bea3e2c7c68de3097e1f342c2890d020a37ac6eb86771f33056c2f44f978f261aea7cac6330bfa16cc2c584949f1b00cc01b802d002e162c2fa85b3097e18fc2bd80a0882f105c6ee4d8f88620fda306c02d006e1c2424285bb052e377c3698469004a125c23a89ab123627e44f086c10d7a00cc6c78de91f1a18342db84bf0f92145c405841f04760ac2306c0371bbe1b4c2348025092e11d44d5891b13f216ec14b8509005a00cc4f08d8f1bd23e3444887650e1212142548de10eda3794371860c9f1b121436086bd1f2218044024d8f8a121b4c6ef84690de21d9c3b186bb1122224c3b4878f1f2237ac6f386010bfa1f3448645bb805a00dc7c684850b761b0435e80331bbe1b4c2348025092e11d44d5891b13f23e4430088051bd214244f084a91bc21bc435d878f1bce1b8c6f284d31de61f5c3f08d8e9f273764192833104c139ee378876d1cf53e4638484850a121b0435e85b7097e1f343e485170ac2157c4028dd3121a37a41508deb11263e3e37887669f1b16ec00b8709006600dc016887b0b1617d47c585b31bc612fc37187cd0f9218fc3198de5014215ec07a8105121a374c6eb8deb05421dac33b8cce90f71af424a45bb8d7a16ec24a80370e1200d443d86ed0fa21f3400b8de51bbe1b4c2348025092e11d44d5891b12e600cc016858b0bea16cc25f863f014203d46e98057054209bc134835704ee3a661ea8dda8b77121401b8709006a21ec3768de51bbe1b4c2348025092e11d44d6891d137e26ac48d86610a1200cc01b8e990952145c2dd86130c4216ca74cc6610a1222444fc8497006e377c01680171bc212fc269859f0b2a3a6406f80a11f1a146c06a81690eda3bcc31487650de20a7c453cde9114e37727c6c01701be028433085091ba616ec07281911bad3a66284876d0a9d21ee01b8ddf0da611a4012849708ea1c2435e80330dc63e2c24a85b7095218363308509112226ac48d89f9006600dc00b860d0b7218f431f844101421da416687890ebe1d94378829f1bd2228c6ee460d8a1226ac48d89930c1a187c31085bb112200cc01a8019002e054c0aa81bb0192073c0ef831f014206cc6ee88af11660a7c1ff83fd10f60cac199835708620c6c1e745bb9122264c49d8019002e374c0a981550b7606ec18f842101be37740f280a1053a0ffc0d0835b1bb516ee00c815302aa06ec2108e99017516de2dd860d0b6d3e2e2c585f50b6d069e2c781230b71028e012802b0146069c6ea475393c2279448d8921135625dc77884748dcb00dc37284828e9f1d3c306860f0b6e12a428f474f8b7616e4254861d0a3d06e66ed82891ba1044e0898257021d06be0dc8613035d11063a986bf0e9d10fe00c801d0135090621f824108813e260668022901b016401142e3865a0b8a404c8090d8e2032788c6d909ba3c427c3c6650cbe055a5e3c4c30cc218a25dec6110c1622ba5dcc79b0fa52ede5dc8bb717a20f9c5de4bb787d20fac5db4bb997ce)) (q (ReplayFast.packedGroup 6 0xca66f483291bb90c9e1938ddc865b37741968dd8866f37a419b8ddc883b10746ee44138826377220fc41f1bb9101e2038ddc921f243c6f54e299c5237aa0eacddd1bae07546e9451b8a36374a18ac2d106f604bc18a431b825e1e9c168831a86330b441bd87a7025e0c62145c06506f60a2a01fc12f08d6019401f44539bd6114c6ee477f9bd61dfc6f0477b9bd61dec6f244519bae11446ee44579bb6115c6eb40f99bae03e46e944479bb6111c6ee477d9bca1df46f041039bae040c6e8410b9bae042c6f040fd9bc203f46e940f39ba203cc6e944599bd611646ed41079ba2041c6f042a59bba0a946e94147828e3752488c9111bd51f4e3e98de687a70f4c6ed43d187a2376a1e7c3cf1bb51d2e3a58de48ea31d446f24e619bb639846ee47378e6e37923a1c7431bc939ce053852100ca39ca046c08d1ba109f66ed827d1ba10a166ed82851bc909fe6f2827f1bb50a066f282811ba10a0e6ed82831ba10a1e6e882871bc906e60dc8de4851b1c5c1bd828c8f831f046f347bf8f7e379a17ecdd905fa376a181cdd906063752183cdd91baa0c1c6f343019bb6379c1808dd89ca3379c7288dd8862f0b443d3837b062d1f2e3e58de687670ecc6ed43c7878e376a1e4c3c91bb50eee1dd8dda863b0dec09787a706390ec61d88dda8627379c6ed83131ba90f161e28dda861337541848dda861f376c1878dd4875f0ebc6ed41cd839a3772226cdd7089a37720cdcdd71baa066c6e840f19bae03c46e84215842a375a0d0cddb1ba206846eb4e539bb63c5c6ea46999bc21a646eb46a39bd6375c3518de08d3f375c6f0869f1bc503ee6eb8dd301f637826fccdd71ba637e46f0483b8ba21e9c3ea883a8ddb1e9c38b846b0dd912fe2e8846b0a4212fa712ce251bbd381e6ef87a70ba2381a2c3c5871bc1120e2418dde8f2b379c3ca8de886670ccc6f44e239d8637a219ccddd067237a2410cde7104237a21ebc3d71bc50da66ed83691bb10be66ed82f91bb10c961928dd8865f37a46ee832f1bb10d8e6ed8dd906c6377270ccecf1ba904860908dd49c1b377470c8dd88e931d246f24441888237923a6c74d1bc916162c28de09bef374c6e88e0d1bc1160e2c18de08e6b1cd46f2447988f2377a39cc7391bc9156e2ad8de08ab315646f0455d8aba37822abc5571bc115ce2b98de08ae315c46f045758aea378227ccddf09f2374227bcddf09ee3792275cddf09d63782273c4e71bbd13966ef84e51bc913866f084e11bbd13b66ef8de109da379239ec73d1bc913f66e884fd1bc913c66f284f11bc1138e6f084e31bc9026604c8dd08adf15bc6f0450580ca1c5c29085048a0f11ac03287170a42141a04bc0971ba1022e0458dd089d337942748dd089ff1c5c235852109fd13d66f28dd109ea378227dcddf09f63792277cddf1bc213bc6e8456d8ada37822b5c56b1bc10a5638b806506f60a52149c71700ca0dec149429180ca1c5c1bd8290916322d43ea83d9116137c67698dde806300c46ef447b88f6377a240c4811bbd2fee7118dde807700ec6ef46e79bce1b9c6ef45a59baa16946f142e99bee37a200dc79b003600641ab835b05d20c046ed4b698de2255e44d8e0892531bcc249492184760aa248ec6f30921246e25584908fa31da434e8e530afe14246f847cd8de2226c3b04707852e035606a8dd28dbf046c17a844f0b9f35d409d45c386920c722b4c60b1241113e08d879105ea0b621ebc5c31bd103d6494895681af035c35e849301ea00dc37180330b8a16da199c3331bb10b9e21088ad0c4e079207ac035006e1c1c1eb8de517f6142436986c11bbe11a4019801b00323b9c2f980f50a2e173c2e28dd31bd216dc37887cd0fa20b9c6ec8f9713c624744fd844f0ad20a847a0444f806e377c23486d31dce173c6f486f101ea006c3608019006617142db87d105ce37647cb89e3123a27ec1eb858b0b6613cc3e686df0be600d43838bfb0a12035c35e802d002e246c2c482c70ed21e0c3af87631122226c14b89111bba08fc227826081eb00dc0198ee70be62fec2c583d701ae375401a802d002e053c7c88de30b6e16cc36f861109e618fc07a891b0b1208941638dd70b76056c6ee865d0a2e173c5b48dd281eb18440a7865d0066375401a802d020e03d408285bb1ba6375c6ee85cf02b62da60de8de91166226c5b44f918b8a3b9a7a0c7630ece1dac448890d921a37aa773c0d71da31af42494ebf80ae09ba383c7c90e0e1bb2729c7690ed6162434e8dea9aeb203c4a646058c0a378a67cc35d04cd33de02b826886df37641b78ddc99db0b9c6ec43d781ae1af401b8ddf1bc20f5c24c8ce79da2378a1ebc03717f62ffc6ef8de51bc2134c06b86bd0066124c2c585f31ae233b42e28de30b6e16cc33a86730dbe1f343e8863f1bae37ac6ba8ce717d20e646ed845b122e3d041eb4cf38de23bca676c7c90bee16da2f9c6330b1617cc2d94bff8c76130c27f4bfb81ae1af42484b9789a63b9a491c73d0f15248630a85b8923718fc31d80a0900f201c6f4487b87ae376a405c01903b6054a2ddc335064e0982202c76b0e510f562028ddc851314c42928d7281af1b4c35e80371bbe11a4019802d004a125c38484751356246c4fc85bb01ae022404b82890bea3e2c24284bf0dc61f347ca8585011200d400b83d5052e036472943d5858e) (q (ReplayFast.packedGroup 6 0x376c0d28dd68347375c0d18dd0835b376c0d68dd0835737540d58dda8333376c0cc8dd0828305046ea4085810a374203ec07d1ba1239e4738dea91d324046f5488991d237aa436cddb10da37aa435cdeb10d63792441c8b50f4e0dec44448699bd621a46f3486f9bce21bc6f2487f9bca21fc6f343b98772376a43bcddb1bd621dc6f348819bb6220c6f243cb8796376a438cddb1bca22046f347799bb621c46f243b7876e376a052c0a51ba102860508dd08137026c6e8409f813e37421e6cde71bd637943bc8de0825b04b46ec413f827e375208fc11f1ba9047608e8dd4824f049c6ec41e5879a376a0d8c1e7014e0f640f24065825e01940f381b0835f04bc032837b03ce06ba198c3311bb10cd619a8ddc86770cec6f4482b9bd620ac6f3402d805a3742017c02f1ba912ae2558de0894b12946ef455f8abe37822fec5fd1bc517d62fa8de28af315e46f044bb9bc612ec6ef44af895e378a25ecde3097a378225ccde30972377a2bbc5771bc112de6f084b71bbd38d66f28de71c6a37a23cfc79f1bd11e763ce8de88f471e8c6ec47a58f4a37623cdcde70f363762399c7331bc91d063a08de48f0722d438b87828f0f22d438b85210f0d1e2e45a85210e2e1e2a2b0c5611bc115962b28de08eef37943bb8de08f871f0c6f3473b8e763792374c6e91bcd1b8e6f386e31bc91b7636e8de48dd71bac6ef46e18dc2377a04ec09d1ba13b3e6ea8f271bb5023e0478dd089e737842798dd09c17382c6e84087810e374204ac0951ba1024e0498dd0806737540198dd0811302246e840379bbe00dc6e840599ba601646e845c58b8a378a253c4a71bbd12c62588de2895b12b46f04e019c02378270fce1f1bbd3aa67548dde8953378c2548de085630f6405382b086ef0b441bd837686e70b441bd83d906e5018e03280a700c50a9e6ee82a71ba512d66ef84b51bc112ce6f18de10966377a6ffcdd31bfe37823c0c8b50e2e14843c047858e2e14843c2428f80ca1c5c1474885916a1c5c3d38884910f22d41bd87a70e2e221a389c7131bc91c463888de49c9f376c7278de49c6f378471b8de8881310246ee43bf877e376a1e0c3c11bb50ea61d48dda88cb22d40f383d908c9241e4838dea921324246f543bd877a376a1d3c3a71bb510462088ddc88bf22d41ec837b08bd102e2058ddc888b376c2228ddc91f323e46f548f391e637aa1d6c3ad1bb511760f383d906f61172230c8b503ce0f641bd846088c722d41ec837b03ce118a1e1c3c31bb5087e10f8dd68893376c6eb84491bb908861108dd687570eac6ed48f791ee37aa206c40d1bb923b64768dea9217242c6f54903920637aa47fc8ff1bd5103e2078ddc844f089c6eb422b8456375a114c2291bad08b61168dd6844b08946eb45898b1237822bfc57f1bc116062c08de0922f245c6f5487d9bd621f46ed48799bca21e46f548ef91de37aa350cdeb0d42378a47dc8fb1bd5116e6f58dd708b6376a3bacdeb0eea379240fcdeb1bd2207c6f348739bd637944398de6905b37ac6f1882d1bcd21d66f588751bcd20ce6f588331bc5228e6ee8deb114637a2412cdeb104a378a22acdeb08aa3772761cdeb1ec2376a713ce271bd538e66f58e391bc11a766f58de30d3a3782212c4251bb9037606e8dd28d1f37ac3478dd683a7074c6eb41e183c2374a0f1cddd03c6374a452cddd114a37aa346cdd70d1a3782344cde30d12375a0ebcdd703ae374a345cdeb0d163782343cdeb0d0e378a342cde30d0a3782281c46b00ca148438b8502911f22d43d3837b0e2e223a445c8b50e2e0dec44545b58ba204bc3d385b4911b1c5c1bd87a71119140623580650a42140210ec21d1bad031e0638dd2843308646eb410d814e01940f3810c822b079c29080a70229045e032852103ce045a089c1e700ca14840538112821f029c290806503ce043a088c0a70a4201940884e5d814e01942908e5c8acf159c6f040ff9bae03fc6e840f79bae03dc6e941099bc204246eb45638ac63782048c0911ba115f62be8de0818303046e9407f80fe37422bdc57b1bc104166eb8de1020a37426f7cdd31bde3782080cdd102023782040c0811ba103160628dd2885310a46ee442f885e37720dac06506f6079c0da437586f60f641ba437987b20b441bc437185a20f641bd8370836f04bc032837b036d06ce1bd812f03ce06ca38ac7170e29034e0698dd28a3f029c290851e819303246e940cf819e374a065c0cb1ba5144e6e985131bc114462888de08a2f378428b8dd28a2b14546f0451d8a3a374a28ccde10a32374a06cc0d91ba50bae1758dd885cb0b946ec442b8856377206dc0db1ba518063008de28f8b1f146f345999bce16646ef45b38ba211ac09785b28f7b1ef46f347c98f92379a2cfcde70b3e378a2d4cde70b52377a2d6cdd50b5a379a0a2c1451ba9164e6f185931bbd16ae6ea85ab1bbd16de2e887a708d604bc2db459d9baa16746f3459b9baa166c6ef45979baa165c6f145a19baa16846f145b9825e1e9c23585b88b631e9c23585d10b6111fe23f8dde8b4f37546f385a71bc516566f385951bc51f3e3e78de688fb11f46ef45a39bce378c2d18dde901320246f447fd8ffa37a2195c32b1bd110862108ddc867b1f541ec82d106790b7e16f8dd8880310046ee4415882a3772170c2e11bb10c8e6ee83231bb1) (ReplayFast.packedGroup 6 0x31a46328e2d14ee317a3e8c65716d6300c0f48bbf0c721a9c0f88af90eda1f4462c853918b6023c26181130a02032c75a8c390eb231a43d388b48fa32dac60181f115f2195c2fc86030fa2317c6328c6914ef1f6c4b0c33902ad246e26a8c5b0a0218d43218226916b1da46f8874b11ce23ac4398c6518c220542a18e1f18b11f5626a8df08fa31da40f481f5177e318431c88eb0ace1db43538441011e130c2808df11c3e1d2c3d3c6c508d738b424944538b8a0552159c1df18d2070e2118e84821f1e9c159846b116a246c2298c6516da0d1421e899f134e28dc4ee896312c2043c72981d11786301c0b181c2821f114c632825703e6082c10381fd180e31fc5818bc303be0b3415f8ecf021e320c62085670eb631ea3d3c7d10f4e1f523e8c25504b220dc40988b51236111c235879316da1f443ea491b84aa09341798317189522d612a824506420cf462947d197f600cc012814118ca2f0c43d88570fa11f5612a8259106e204c5b6846b023a09343ea8c53064222d418b844718ca246c5e181fd124307440a8491b8792394c643820711a22c0c1668c82916b2db4235814718960bcc16984471ca6315c63281f30772301c643841b117632223eac25504b220dc4098b6d08d60474122833d0faa051c62582f3088e394c63281f3040e301c5818421059a32244628c828fab11ac1598255049a0c5c2238c65068a1f545e181fd03a210ec603899f134e058c51b89dd12c625840e1c1c30c0e06223eac3c91ca6321c0f988bb180e108464447d18db629dc0fe87af142228044d8847709aa01ac0858b028f4f095412c8837102611ac0a245c39256269a235c255049a0c6c17a8c4a88070b1c1618916825f1e9c097846b0805006e6f3801b1bb10f661ec89208ad3246c6f0437b9bd6378c6f087d11ba10b9e1bd87a7025e170a06bc0d71ba1079e3d3812f08d615a2053c8b503ce1f5405382e6825704ac6ec42e39bba0b8c6ec4bbd9e863772491c8b507b22ef2168c2d106f63e146e84467916a079c1bd84668dcb377c6e886e51bc9028e6ed80a31ba1202e4058ddc8e7f3dc46ea45bb8b763772290c8b50a42248a38bc7170e7d069e3d3846b034d374e7c48dd2901b374c4068dd09773379c5dc8dd89e4f22d47bf4083825e0dec041474f8f4e04bc23580a70e9d10fe21f8dd097ff1c5c290846b17fd08ce6ef82331ba117ce097846b0be51d16097846b0e893c5e3d3812f08d63e2a6f4cf471bd1375e6ec8f6d1bcd048e0918dd4900f379c4038dea833b375c6f58dd5033a376a77fcdd51bb237a477f8ddc9e0337546ed8f011bb13c2e6ed8dd51bba3c2c6f442ff9baa37646f482ff1bb53a8e6ea8ddb1bb2379c7518ddc9dfb374c6ea8efd1ba1172e2e58de88ba322d42e885211e893bee7b78dd89dcf174445a85211df5200e4018de88f4337a46ee87a11bb13b8e6ea8ddb1bce3d2c6f24ee18a4217442358f2e8b5f37542d78de69c7b375c6ea8e3d1bc1128e6f184a31bbd3b2e0f380a71d953b366ef8ecd1ba13a766ef8e9d1ba13a366ea8dd91d1a37a276fcddf1dbe3742769cdd30e2e14847718dd09c77375471d8dd89cfb39f46ef4ec59d8a377a756cdd11d5a377a749cde11bae377c7498dd09d83375c6ea8dd11dc2374a75acde31bd23ad46ef4eb39d66377a757ceaf1bbd3a9e7608dda9d4b37747538dda9ccf376c6ea8ea51bb920e66ed88391ba912866f084a11bbd1abe2e881e7116a14843574217842e375a10dc21b1bad07466eb81d11bb9077e6ee81df1ba5073e6eb81cf1ba51aae45a852103ce1aaa352c5d1116a148435246a9916a079c2e886a88d5b079c2e888b50a421ab2456c8b50faa0f6445646a78ba2079c29086a68d2f378434b8dea8d3737ac34d8dd68d2b378c34a8dd68d27378c3498dea8d23378c3488de08447088c6eb48f591ea37aa475c8eb1bd522ae45a83d90faa22aa459c3d90faa22ca457c8b507b222ba454c8b50faa22a220dc41b1bb907660ec8dd283b7076c6ee41dd9bba07746e941c98392375a0e5cdd70396374a450cdeb1142377244fcde9113e37aa70dcde51bba399c6ed405b80b63742030c0611ba5017e02f8dd280bb01746e8436b9bb60dac6ec436d9bba0db46ec43659bba0d946ed43679bba0d9c6ed44238846377220cc4191bb903360668dd281a303446e940c38186374a400c8011bd11fee3fd8de88bf717ec6f145f98bf2378a2e0c5c11bc5171e2e38de8884f109c6ee483f8ba21e9c45a883e906f22d43ea87a7106d20f645a87d50ba220f2478c8f11bd523f647e8dea920b24146f547ff8ffe37a23fcc7f91bd120d62e887a70faa22d441a47f78fee37a23fac7f51bd117fe2ff8de28c07180c6f145f78bee378a480cdd91baa386c6f347978f2e379a3ccc7991bcd1f1e3e38de68f771eec6f348299bc620a46f448279bd2209c6f5430d9baa0c346f3430b9bb60c2c6f342fb9bce0bec6ec482f9bce20bc6f548239bd2208c6f348319bce20c46f143119bce0c446ed43059bb20c146f340398072375201ac0351ba100f601e8dde85530f641544789916a14843c442af814e0f6415742ab814e0aaa156c3d9014e0ab20cfcdd5033e375a0c8cdd7032237420c7cdd7031e37520cac1951ba9065e6ea81971bb506a66ea81a91ba1064e6ed81931bad0ed61da8dda834b)))) (q (q (ReplayFast.packedGroup 6 0x23f42ee8c649373258c62f89b90cae301a4dcc96318be26e4603cc5718c12f0e6298c46937318cc62f86a5120a31942ee8b6a92c7258c57c89b918b614ec5e149b99372301c62c49b9937219744b18af90a8a151c6308c631dce31ee4828c650bca2daa603c479137212645e1c48518b1258e4b189b9890a31647168c610a6e316c0428b6a92c7121462c865d12c62dac2f28c650c661a9448288fd11e2318c6418c690986147c06587591871258e6258c60928f073c06a801d02a5193e24b864f0e7b17f4630464f8cd2021462e853315f20b3405984950a1e03c432781d5018e0a7c61c40b396d602cc290804d18ba251c630853118c61c3439e85f492b3275c4fa494796d602cc290804d14de18d42fc86550d4a251c23c84bf0e1217cc2c585b1023a252c011808b0a02141c26288730e95252e04084c70a01251e386873d897e11e2290cc5d18b214b42958c6318c20b3424886f30f12241435085e518c90fbe3828520816703ec2b784910dee310474240858cd202cc57c8209045a08ac3318169098615142a48c5918c611e4321817b14de13fc280873d0e8202540cd808507de008a2a1c7970c510fbe08c802b18b2134453884710e8a163c4d8891b0c5216e450086010f2e254c3e982ed027502ce2ae80b30ed2150c62c894708f102ce2ae84c30a1219a463180b30a3e0fba059c55d0166037c261866909a2182c32e86630cc2317c1138c690bae05ec047815302ae049c2828077023a0c7c3a0892f18ce28ac45c897f1222113c416494798c614c462e854915f2251c261866903d229bc300863b17fe319428088d5011e02040458915122e089c01186651086069c43949478bae12762428c5e82bf316463084d114e229bc2b7856d15f20824021822d02f63764076819b08f2050409f8029004611c40288e4082bb210c44140ed944a05740768949141225640af8c61129626a44dc8947146e258c631858b0be618cc2da8bc308f2316437d85e518ca1f2c6238131177e087457c854709392f0e3198a250b1616d432a8c6318b6320c40d87cf18ca311c2f2813118b22efc10e821715f2300c2a086a30abe22f462e8c690ca602b442188af038d289662f85d70bb617746308c5918ca1c3c48d8c83103623f43e2858f106a20fc19581549237317c2eb8c610c66177463285db18b211e42b585b30b6e18542c78ee702a623c440f81d1113631a2076cc630b16289462d8c830c7a206c2da8c650f9e17942f18c4718b231840988bbf043a085c57c8c0305721504076855f1235289631d85b30b6a11e462c85e10bca318463287cb188e04c45df821d042e2be4601854705721564076891b815a31720afc16102be17842f185d718b2319462f858b1036320c31d874508f1206e31e85b50f891f4635188f50a4e318a327cc610a62318c62c84d103d2089c0bd8077126628744d7864f18b21c343c284d114e21394014847087df07a407883ef18b2317426180c90c9f246c23c43ef89a2318406f81e90bc214ac2a18c5d09860fbc07880c90196089c48d8c3902f601dc4978a2b00aa27e44b98eb50de20a7c3af826d11220d5c21543ef98c214ac6f041e9980e2be4059c0b3009a31640f48c6103ea14dc2958c0318b6317406486631bbd07a66038af90166013462c81e918c637741f7852d18ba195c6ef41e9980e2be4059804d18b207a462e852318b618d46f387d083d3301c57c80b3009a316412482570cae07a43198de70d5638b42ff88f511d2317c6328c6918ce2f0c32783470dfa210440d8a25146e28d444e82af1d09301e53781fb03e2082407280e9177e300c63080590c72196c6f386ab0bfa316429d85470a5e316c6318c5d012a23d4069802318d230e40ef814907e23132059c0b318f631840fa81ff18062efc0648c5d0a4a14c462d8c63180e023a63dc0b314de0fbc166811718f6316c0f48c5d0a4631642fe815b116b0474019880c83d30fbc32b80c90196300c61c81e9177e18e435588b511ea0fcc6344c7b8c6a023c6f38bbf0bfa07a462c8c03019231743e8ce4918f50fbe6318ddd0c6a379c2fe8c590a5a317432b80c90986032c3558c0318721f440f483ef177e3154047816f00ca14042d24de782b61a9c08e8de58caa378e32d81529bbb318c62d8c830a4e14e431b8c5d18b2195c6f240b38226045416682bf18c630e46ee8c610166196c6f18c5b190614e431b8c591bcb1a9c2fe4de38cb618d435385fd18b214b46f0cc5d1bbf130c28f4ddd83fe14f45df808f18b5376e3008c589bb312a462c4dd5903627645148a26891b1bd42464dd19412281a641cc6318b6319c38e84408167300c0de81e901662efc62e86390cae1aac3e84c7b9c5a317a62bc5d716d5314e1cc887a989717845b547f998c61b1435e88a30ff21dbc3b58c650e9a23542ac8c6098830afc155450f8dee1bd4284850d1882312c57c857b0afa31842878c671112210c454865f091d310628686f70dea31a4449875d0efe0aac61c450f8c5e215c28786f70dfe1b1435e8c4b15f215d4166857b0ea21e0c6208c58989702bc0568c3918060b041578422988323bc63285df0dfa19ec4ec8a29136e127c0238b6a980f0b3408b4bc391ea241463487db18c92db61e48bbe960727a42398a7793ae26ca45acc030cae07a43e88bbf18c618e447a89050d4e) (ReplayFast.packedGroup 6 0x159c32b8e2d0bfe320c57c8b6b18ca07c445e8c0318d2210c4578421189a127420d81550f9e315409382d3188d1276077804518c60acc15c8c610bfe319445e8c69010a159c57c869f16d607c4601865703f62efc2ac8c83108622bc2108c4d0c6638b4409888307720f2462a8c470ff22c6c1698e22857303bc0228c6311aa233c4618c6518ce31a43e282b9093a0d3441b87fc893b0acc077804518c6235463288cf18ce18f43e288c318d2210c44285f70c0205540ab801902e2163c08e8bc70b7237c424142b9856603bc0228c6311aa31942fb86010e02124a159c2b3093a3182159c2b318ca03bc02280850ab2195c2af86330d52320c62c82b90b16317c2ed8b6a867f2efc03580a18142005c05242b98f8a206c2d88e070dc237c441f8885111e0d444248e5303c90ace2918b6a838727ac35d40ef808a318c0428b6b03863194291869d18c203bc62c8047067e2dac0e18c650a46021434e80ef18b2011448a8661112231842c482b903ea07fc6018bbf019205a40d882b28573011c042869d18c2318c37c864f093503be0428b6b03863194291869d18c2011463186f90aae158c2598c5b15f20ae410480430936276c5048949140e03bc26e87728a4702142f185e518c2157c62c41c3808a02140e1849d18c2156447e8c82893b2dac2f085d7093a31620e1cddb010a1a746308b6b008a318c02381c3067f157457c8209067e126e34186070d010cfe37d864e8387318c37d80850d3a318462d8c830c5a239c3298c68808b0214750855b0ac2159457c8c5b18b23184022862d0a46070c71c88ef11f631a4633864b16d608242f0867f045a20b44ec8861145206844db84dd0935070e29180850ab6316c2b28c610c5a3a8457c856118b2011462587990cc2318457c808516d6082411587d1189a070c3fd8c5f0c8e0cfc33e87d992b626a44ef41c39162070c0ea47d1884222c43fe433f867e05823ccc0850aca31847508af918d2225c5b5820903a208aa39ec20916d51a266ea867a8bf331946308769010a31a445f8e3912221b5c42b872a8a5f204c3c78ed91c71148e042856118b2319437e856518c2177c2ad8c5b0c5a3a8457c80450a46197429783d70bf2194e325867b0c9f276451489b7093d17e637880851c7215942ad8c5b1d421da42848a7118d21d7c44489fd18ce287439189e50d761f646268c6115f2053c5b58209045514be45f88cb18d2319c42188a907ad148e042856518c2158462c8c650bbe181223dca2d12d908de2618500807f11ec11b803e89b3031401141e98d8a1d2a0f3cc6717862efa0e0c1290c5103fe3cc8542816700dc406408596d607a40e0808518c203fc0f380b312c6148c26c8de08a4703fc0428c610c6a070405984c30a02258c0f38b6b03d229bc4a585fd0116246c290c11d004502ce07f808518c22dac0f48521043602cc329891b180d14860f3808518c203fc31a81c116d607a46f0874509b3246c2fe41e796d607a462c81e718ba14842978af883cf02146308b6b03d2070462c84990d121a8407f863512c6130c24985010de61bd43b7851f1126318c078805918d21e2445882c103aa035207fc08518c207045b581e918b6135407f8c59093214ec29c86a115f2318c431810309261bcc3c440ff8382316c26a808518c22dac0f481e718ba3cb429385290bf2318c57c870d01fe12fa0f3c08518c226e42fe408596d61cf444c8af903ce2dac39e8c5f0bae226457c81e9010a317429085310c9e318a0e0c7d116d607a42918af90382136462f8963016507060e08b6b03d21f442918af901e226e46f545238a46316c29489b918b9148e26c8c5f12c6148c62e44d98bb613623e8cb6b03d2168c3e88c611d0a1a823e8c86316d6226457c87d103cf316c796853703ce31623e8c89915f207a404287d0913314fc2998c5b010a3172431ce2d18c21cf64b18c5d16d607a4292853318b602cc57c465396d607a42fe85208383070462d873d16d607a432987d188f21482329c1c118b61cf462e8af90a4714bc26cc47918b1070639e8c5d16d607a429485270a46136c26c8af918c631640268e5d1e5a148c62c852915f2149c631870d0a4a31842fc821d177e086c60181630ca60b3422581c112d226a451987890fa223a44828c6918ce319444c881510c53cb65b581e918ba1494630852915f2086c2918c590a4e318c3868c5f0bfa17740ab8c65092a0d34482883d0de91cf64b18f2d18b6136c6f88f2f1372079c57c853f0e793cbe62d8b6b03d23164241853b0a6e006457c8c610436054a796c96318be2dac0f4808518c211e462c85db0d42168c742c5ff18ca204c75a4de196d6378426a8c5b1d0a02142618c610c6a1402742c4d518b62be407181e918ba14cc63086350a02131c0e78f329bc32dac0f480330336026c052822d044601642638de11bd7143462e4de18cb6147a0f3cb6b03d2316c4dc85fd03ce169426a80f10066066c1138f7b0cc63776265851e83cf26e462d8b6b03d217f43008c6518c2079c2d184d509a603c43718ddd188e1f3c63387511196132448886610a3d37765378131177e068403e808705e2049c0114c57824e054a0f3c9b918b62dac0f481e71c3d314e79687b683cf13540f3874f01e1301e08e81529373316c4b18c5f1372318c641853d18c2195c31b86a516d6)) (q (ReplayFast.packedGroup 6 0x21742248d06868f207c1be8e351526015c150834686fb207c408805705420d1c6488de9081e10646828cff11a234a443887c70e6e0dfc1be8c44868f22443e2844104e209a44ba8a2d13f61d9446d88cf1a16103c64a4145890a05141a3855f0ac2145c28a8d1b1a3a230c46d88cf1a46340c6908843115e103c2604347828a12141a386731a36195c1f3c6330d490d1e1a38145090a121c1f483e70937180458d43e98c0220221f3c79d0cc222ba0a2c487090a0fa458d88091a3e1b2c360879d0f2a1e7c45184df0936387c0a283e70bfa346a1f3cd1d0eda19841f3853d0a92340c6878b1d11da130c3a58091034f18ec28041458cc22a4447b88f51112340c68d8d210f56337c29784c30c76140428f81a70b7201640a280228a5f3484687853f09aa134c58e8751011a06e41c98bda8937126c47a852f1a35126e2978d1b11d6126c31a85b108f114be2f18b8289bf137c25443e9890a0fa433088a311e2239c47988ef1a3634846818d1d07ce155c28b8d0f05461c74647844105760ab21f3c53d0a92343c58e84c30a3e032c0648c8f07ce305a1f4c827103e209424384851d6e348c36586c10f3a388c3cf84df068e0fa432b890911fa2414681849b07c20fac261863519fa305c0ba862887d3348c68d86750a5e18bc4838d0307d20fac6478c1705820ab4069462f9a42244c22d82f310c2337c3a58235062d14be47f88fb1a0634741f083eb0a7a33f460b8d0f0cc605d426186410c51137e24285570ac23aa424d849d8c7a16c224dcd1d1a421b04365862f1a1d0d1e3158485068e126c287876f093a347416084c18542323a24dc4850c5614bc1a38487093618c468d866f0cd619cc45184550f423adc3ce84c10a3e186c331842d0852137c68e876d0a7a15246878b1d009a0afc25f811109f5137e4518d2311f60b0469087851082227451c8a31145e0ddc43344c18ce6228c691866b0cde0d1c26084c31a1e14fc29e8b1d1a3a013447d82cd097e397469087851082137c44e89bb146e28d2318c49b0cae147c30784c909861a9468788a311fa241475b8d211a3a1b04317c71d0e9114be29786751a36195c353862d8c1e147a315c4850bf3077c0ab452f868e143c3b7849d1a3a0b2c1668b831a06081c58e450f904a228c404449f88aa10b224ec76f0f12347224dcb1b1012347c3ca881911450d1e387870d101234743b788a2867f0a7c1af826e83cf0d34387883e82c31c44457415f839e08aa076c11d02a9010e02382b916d6057c32f804301da0f5c71685f718c231944658c67108622a2076cc590572197c02385e518ca1fec41a87cb0f8a22a46238c67109e31541c283ce8087057c15c865f16d6011c53785f5008631842f18c650ff620d424487c90f761b44022c84d1151010e0af85f503ce162c15c865f16d6011c0228c5d010a29bc354856b0aee15e46418af9067e210c021821701da300c08e8141031e02b401180610c51057e5b580470572021462f864f02be175c2ee8c6118ca196431986a90ad615dc2bc8c83144a0cfc42187c51106394a0afcb6b0c9e125c0228c5d18be193402380850c0217f40af8c6518c2316c46a83470c5a318c2bd8af90412010c33e87d902c1079e02382b90c6618fc31e8c6118ce079c4658c650ff620d43e540478572127447588e718c2319402385e316d5011e04282b9093a22244758045008e12a42bf4047857212744738c6516d6222463186f90936276451489b711d60214023815e89372dac0228c5d057212744758c610c92210c0428a6f093619ec10481f503fe18ac3168af918062efc62d81690cca023c03281410b2e04fc01184c70c5112765b580850a1e1a74630804518ba1924633862f0cf6276451489b7093a319429786fd008f011c24f452f810a3762287c49d18ca02145b585e50bc63164630856b0aee320a24ec2b9010a23bc4788c83093a011415c88f1092e31845b585e10bee123a15cc0450a1e124437786530c960ae4630850f18b22dac2f0804518ba31a4328808514e217dc632891512221bf41a38e3910ae19fc2fc86d713da27cc5158a0113c2263c29786bb0d121ea43188c47074a2db233fc2b90ca6192c630850f18b22dac2f085f7122218f463283470dfa021443b87bd0b4e1f3c40e8c47144e04c41788a29177e04ac4ec81b30935194e287864f808a123a325cc690572318445f8c650a1e31645b585e10bed191e729822c8c0f3d34134457d9456278435d450f810a011462e8c690eae318c28782b918c215b42bd833f15f22dac104822b03a2226c2be8c650bc612a22bec0851c7223ec6338af916d608240428825103e175c4308e3d18be0694291c58b0b69143e042804518ba31a43ab8c630af62be43ae8c3905821c3415c8c6114de22e445f889711261e0c6338c650e661cec39e822b03aa143c24a87f70da112760af8b6a891b05bc1ba42b9808a31746348085057215dc3ab8c628573021415c869d18d2011462e8c590eae31ec63142b998d2021415c8c630aee12744498e2d0919127604282b918c615c42be833f0c7215dc62c8af918d2011462e8893091a1954354821716d6300c2f280ad1e66319400e87ff02a11236022848c867f2be419f8c5a857331a4022875718b90ace76780a081df080c116404581de0114631808505660ae4630869f0ab2) (q (ReplayFast.packedGroup 6 0x19cc21b864b04ae11945c947f5805619844488509092e1fd43fc813903a2106c169864b0cee2e3a3fcc8af0fef18442d947f588d225344a98a2b140227e44d884750d620a843b347d99aea0b6a3e8c99d14091f2631889528f8f12140aa47ab909e0de23d4c663019e05cc0d847a18cea00cc5fd84d501d238543ccc54d0eab1cec4d6449b8cc6132c24d473d8e7627ba39bc73713591cee51689be8e6f28b44df854a8e6703a456947018cae1a9a37ec04b097e2fea37dcecf01391be61ab8689854209ba341c65300a6038c4d68e71016d1a0674389aa8cff00cc77e8ddd1c7519ee27e809c8ca711a4709464f85961e22325c6ad0abd18b63b48762862f0a5c1ab827104cd051624280ec81df0bcc1178317151d028e2438485014619243258811028a03bc478890511fa3adc36586c10f1a388c327862d05e60b644c4899d142a1ed436b86528c5b121424380a30c92192c41280ef11e23adc3608e230f1a1b2c47e89050cd2204424b862d01da113c4c08a2d139a17c40ad866f83a2055a316c48501da0bd42278985131228044ce8979142a1ed436b874b06be393a1a3c12702a903be242848701461924325882501de03b41a3867502b62e121a3c48502ae05540e781290b6a198c31641458146192c412870f102212142438649068e03bc0a28497097e012c026867f1d6e1b2c3608e2302ca14bc179867b120a23f433787490e9618d411b81b88cf71a0433d8ec28d03055c34086470cea039458f4681819e148233fc825114623c433d467d8492095c15780d28cf7092412b829f05522dbc2eb8c908cdf2ffc335464b890a121c051864901de051424b8b1b10121b2c360878d1c461e7c451864f0c96387c36d866f140219c64c28e4a8cdf11a44bc89b108ea19b6001833e8cd7134c3b68d128ca3130c11b81230066008a325c64b0ca219b42ee866b170919b6693866b8c6616c2328c64b0ca2349c47588f51a5a1db4329c4790e9119462ee8b8511d623d423c8b870eda1d22326c6330b69192e2eb85d5171119263ca881f163516fe4c381390983275c4aa449b8a3e033a0aece270e91047e265851d00be18a2051c4970c96387c24d87951c4605943cf879d0f1a12bc32480ef090a193c051815d05b20bb417986010b422024693864d0f5600cc7678d29028e221400e811f03722f1c7bd415d892e1e5471181650d821b2c2848497130228b44df8b97130a28044d886db08d211bc30085a109a21354404815d03723b3c3a680a103130b343c441658db611a4015844f1ebe11d2051c4850936388c327864b1c3e1e5436d878d0d821b2c25780ef028a125c30080a305b214bc4c488cb18a5028e33c864f0db611a417682f31ca6059446c88d503120b744c28a01136211bc23a84d109aa134c01281b9028e0074051418986ae06241af84488313341c26081e482cb19e41798e530cda19c45f0864f0ca20b740b2818912ba28dc4e485be8ca31b6c2348985131228044ce89b1142a11bc3d784d110ae137a327c11902a9126e3258487090a126a326c4d5046e34420aec85b02ba34a2325c649068e03bc24384850ce6193475b8b1b0e1e192c327883f0c7e16b43e58bdd19c204c45c2464f8e1e198433984870c9620fc3e287c90f9634a43688ce1099221343b788af1a4a13043c48c4f04ae0b2c1cb84bf079e16641b286288c9719cc12a876f0c95193607786730c921e5440c8d2710061c3c41f8d2b04aa0d4c68288c50c971e2469246498cae03bc1f385fc8c6328044d8462f83420282301c1d50445137e26f878709821d4226fc74909a61dc442c8d9a89830b1c3c4449d83721d421bec2cd058203521a3c0ef090e12143678eb7163619841a3837d15260f9c301437d8ce618021a3c2310d861b3445188f111de239c14f8a93152a29e43b6854905521d2c1628a4481df051424384850a12157c2ab85630ac2145c28a84a9068e0df407786cf04620a8475b8a790562228a077cea909520df424e8e231d6e2c6c45188f301de16dc17f40ef8b6e048467684c10bae050c56680ef16c113066828143086608b224ecea909520df42608497093a16dc26f82f30a5e17745c244df963e344436d846909be3b3c050827104fa0a843a98c911c0a0ab43aa88a31a55137e03580e11ca62f7224ec4a91d5212ac25684970bae1754297849d05e6228c15184df1c4e110413f8285055a08fc649882704c1137e26f8b1b11ce2e0438e8b8a89bf1e7c3fa8d150e3a16c443e8d32893b1e4475486db095211a424b8eb70d961b043cf849d09be18bc3aa8e0513d227844eb8a2b1366282c701871d0f5d18be68b85b10e3a21f469a452f8f221b6c23487b5141628445158a0112fe26c416c800508e9137e3c886db08d20bcc43087b3141628445158a0112fe26c4787847486fb12a475484ab10320df475b86cb0d821b3c3c68e23093a1dac260cf351a49127675486db08d2125c3a4874d10ae1ebc5058a11145628044bf89b11c6e11d473a81b886fb0df440c85b7093a349c58f883f06a62e14682820711a208b4694864502ba394a24ec8190bae236c46784c1163634cc3cf849c898320fc1a98b7e86fb206479a8de8868f1e5475b8b1b103e0d1c4578843109a0fa43b5837c87d31b8c3a4437d952a1f243684347903e20441a3876b1bd219dc3e28d2f11a6) (ReplayFast.packedGroup 6 0x4b42da488988f20272077c88901dd256e2248e530445255602a8e82923708bc13048ff880e088a39dc9771e520b72091c02102461e744e9447b88f6253a33ec50911fd0cee06f80e504fb016404f41eb940225e413341e78b561a9a077c27d04c1019e33e820501460c7c242832b06720ccc19d81eb00ce246c0f3835f01de046c22782f502b626144c38a0113ae25e44aa8ebb027103be27d8675023a16ac0a98963101a198c3d486a701de209a0f3c48503ce1cec08e896292372fec0f380368e77121424b80e903ce04740a9829f0192034c521891a83cf05fc4ad40678cfa028c102832b06720ccc19d81eb1be21294253831f090a142424b873b039e054c00c801d00420474094835f089e26044c28a2d140226fc4ca897912da009c4db86df137605ec4ec80df01f2098411c81e7044e19a42a68067067d079e110845b074e206433981e71a8d27660e7894704460a5c218845b112e0fda4b6c4fb01e20274462c63f0b691cee33e80a3040a0cac19c8333067607ac6f884a5094e0c7c39d8019003a04741af844f130a28044bc88c5063225b413089b709f6040c140809e936f009c4db48c581460ccc39d811d040a19f41958339067607ac0a48129094a129c18f89bb13b2009c36f817b118a093422b831b044e21ec31b85b4918b04441118225118a116a4ecc01d0032068427d8f7a9393037c07181a1087d26ee13f828504c11cee05182050cfa0ccc25289bb0e7526de0c286de92db08bc11c827100ae0a74132473b81460ce41998791063e0d7c4db82d683d71294253831f090a142424b81eb0e76054c0e784a512da26ee17682f505e61bf44dcce53028d25b64b689b7930a26a65008979131f0d7c3fa496d8f220d7c16b473b8dae1e4418f811d0292113c17a8981131228b44ce89bf142a02dc3db881910c2116c39d817b0342256e01386de8e77089c111866901be154c38e854c83d70c7c284867513521db439d811d12da113c17a815b1302261c51689d7137e25542a981eb026d1cee4c7895b0e7526a618f81bd12da258c4c7cbfb12b7056c4ad496d8cea04740a4815b16ca25a632b88f692c719d40a986630f5206c4011861302ea1a9c1af8a9892bb18d4353473b8cea142428e876d053e2574074894b0aa61cec4ba495d8cea203411785ab04c21a9c54282c11589256e08d844f05ea26144c38a0113ae25e44aa866d0271252e02a833e929319d423484d31dee25064d68a2d137e23fe3b6854a8cfb08142db8497090a121c05182050cfa1c3c199811d11fe054a48dc5090f421ea401148ff8cc60ce408e850911fe073c3d086ce91ff147c307861d0b6123ce02a8e6c8cfb08140518485092e12fc025867d11e523de31986a68cfb0c7c0b2867d067123b65b28b9303ee2b4a33ec11d02a619f424d802306be0a7c53d817511da0de2479c333014523b6308861f0b61231632b88c38c663c9a102c601040922fe07189ad0e76153a413c033104d101642c840491331b6c2348898914f0a8c3b788970ec922760198e3a9133194c717867e840b028c10283328f3f18ec11b4205840a387c25480a3063e121c242849702ca22643cf811d02a61b3e0ec80cf01a6008c367835f053e20143d5c7ab14f51e7e3c8831f02ca1b6c284879f09aa00a4329805301c626ac4d7811d145628740a9897f126606ec039868302f6002c75581468f3f1e4418f8509023a054c1af8057053a06ec3cf880511220ffc4cb8999143a28044c1894105ba002c05f479f823a054c33186cf0f3a1e7c01184cb00b6168431448998672028a444c30f050608e243ec0df0445219e140828704c1218e2cb8628904f3b3c401c1b91ef51f1e3ce88a7100918ae0ea822a840b387c36d84af096212a40518485092e18ac1998791067200cc01c8019004a194c4d78a1d126626b451689bf09aa0c7c28487c70016003c195833b04c2054c0dd8683039e0324074854f0a9a01cc3b7820503fe060c22c8ace8f8f194c324c9ab145625fc725462b9c3e028c18f849702ca0cca051c0a300321f1a05bc79105ea1ed2051c145090e121428484970f8e049c05188091d6e20443c6879d0f2a0bd43258ea91c3e200c00080030c9218ac337815b0cea03940ab85f1037627447ab80b68c9320442428157092e049c17a864b1c3e0494094801d0232198c413851b0c9218a2413c35f05b63c743fa4803890a121c0518eb70f2a051424b880910221e343e3812705ea192c70f8ea90232208c337880302ad208e0ad8675027217c440ecf63129d200e1af82db130a261c50089d712f2255409c87f502b6032406989468feb015c14e826e8c9711a401586db1eb211d2051c7c7024e04a40108119028a121c242849701461e4417a864b0952387c257846900561b6c23a89ab136228ac500897f14220b6c3da87b71022215c58d86cb0d8216e431d84df06be228a325c7c7024e051408c80210252028c2db87c70232008409381290146051424281570cc2007475485b50c1e147c324c63f1d52121406480d3128e056c33a84790c6602740bf8b62814712140ab8661090e1e5432480a31d521b9c36884c9109a147c45781de8147121c242879516362084411864902ae0514051864b02b61fd40e847f9943a26ba3fac8210cc21fe2325c70f0cc212143fa85170192034c0ef8947097e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2a538c87f09fa0fa2537c79710a906a60ca81a90c5129162d5805b0c51290e0e88152946b1344519c17b00e5274e17687b692db3cec17682f706c63962463c32d068d22ee01981211d9e22e670c814690c7168443147fd9e760dbc3d182ea8f871b6c26a802901c6014c32989ad135e26c45168a1d140226fc4998a110a9a01cc03a87b50f5e19cc33a817b04e20bb41cc885708b621ea35bc70f069a20ea341cecf028d19260d0887a865305fc0394205823a051a091c70f1076096c25f40ef8d06194c00586488147095419e4005890e121428480a3000a03bc2af85570ac6158428b84ad09563aa428884a90666125c091831f146625b41028328866f21dc22d891686530a8c02b835f067e25d44bb8a2d143a27ec4ca8983135e38241fb83ff1c421adc21881bb037a0b74114811b0335048e51989d30ed61b643ca82a106521ff409184dd14690ca6402841f19aa332c2ea8cce82470a8402b8329066e1dac3ca87fd1486048c37487c304c222ec33b88b9118e11446b248bb999e370420388bb1ac1290e6e18dbb0bae2ed2091c76b024619dc45c8a3704e228e613b862e946f09a4775872a82471dac6678ac5080e1b446b087151176048a51acd9d1b2a32e446384071aa5274e3b582a3040a274a519c3330542015c18f8339040a0d7c19f8a3312ea207c4398a2d122e26546c74a33840a0d7c19f897512ee28b450e89fb132a260c3b383f707fe1adc2188435086e06ec16e82290236394a513c2c107b103be0518333014603bc19c437d86fa1e2244fca1d135e11c2077c0ef000a028c18f8487090a142424b82050e6e227a512c63b0a0924ee79f8764913f01541af833f12ea25dc5168a1d13f6260c70486b71c4a046c16e473780aa0cfc4ba8977145a28744fd89af1c121ac432942058f2a224444b82048d9f28ac49d8eda8ca31d941b9c9ab05ab28ac4fc40ef814603bc19c4123908e3702077c0ef02461db402c851d0a3600143ca80a3090e12141b982d5103e201444f8651094a00dc3678479006e16642d48629141219d4353873694130164078819101391cde18f8f491bd11b3e3c282c1059a1b3a328c2d5090a001440f837301de048c3b6851b0a12125c26986d913d619442348d991b1a175439b846e93d71c343c288c384ae12fa16ac37301de048c3b6851d0a3600143ca8487112e1e1c33982d50dce230c6e18ac51dca22ba16ac6730f0e225c3b684d305aa36747738dc286e703bc091851b1c3e0dcc328c63b09fd0dce24280a3000a03bc28d851d00b2048c25788210f2a121c4028e1f05aa227c32884d30eda27ac334829f06be32e469f83d9057a0dcc43b891693d717f46ca46518f0a0b0416680d503b2167c1a4c5950c510b56269876d0f0e22bc308884f09fe0d7c69f412381460ce424380050f2a1b8c07780590a3a146c051831f090a142424b829f06be27ac4f9881f10e620143e9889105da0d2432884fb1c4a048c08d876905aa1d94503cf3d1301194605180050dc6125c284831f01de121c3ca829f06be121428e89eb13e6207c43987d306920bb4402889f00b2146c2348a070246134427e8a0904b20f6451286cd0ca200ac08d84711ebe0b52512c35f0dc638d43a58a7b06e606e2504c0ef00b2028c2438485097e095c025804d07b21b3e06a81490d9d281e386877b140e12fc1ec8675009a251a091c6e307d21104366828703720c5401985ad0246008a503c77b11ea0f646648cd10bba2dca4f9c8970ede19cc3b28a0313f627fc4eb8a2d140227144ba89990a96154c13383ff07ee134406f81f704e210d431749eb8f2a0d7c37184971c3e12bc4108469100a22444f588730fa6169c176802b02360b544c08985145a28044fd89b11c6238224f5c76f02c222bc71a884f153629ec4efc2c10f1103be05180ef067127661508cb892db1e5440f88a3100914be16082aa84671f2c0a340ef800a1e54051831f090e1214284849701de14bc3b6896d0dce27644028233103d276e32b8ee693b30a8c284889113a71d944fd89b7945a25d44c742338eda19cc44b87870466195c3308dc28467147c46184c9158a08ca4b6c76d05461e5428484d30db225b440f880511221d944fe8979943a26bc6fe496d8ce6229c5cb87c7940616364eb89c48a5f1e54371805706be0cfc4ba8977145a28744fd8983114e207c43988050fa622441768e090d6e0b5a102c81f100903be0028795090e121428484971c3e2084234880511221984151851f0c46189426484c3099622bc07784d30db21db43b289fd140627e450e89d7145626bc4e289ed08e6153c396802501be09c404f40ef85461b8c4398e3506be0de43a8823101de29ea033c871088100160518487090a142410280670aae158c28b85150a22001419940ef85760aba002cea90db611a418f849702ca0014297802908ea26ac515897f12760ce415186ed01de394a297c31f02ca3b3c0cd819503520bcc2978811103225b43e388a30c521634402496d85461bb41ac8433037a260479b83f4800b3aa436d8469092e0014014805308ea26ac5158973067e0ce2376c79105e639da077c1bd01c202ea002c791092e0c7c75481650db611a425584ad0066028404e827100a2007c150826912ee28744c189af1c02001478782dd03720a0c1af86ed066e0ca407749638046) (ReplayFast.packedGroup 6 0x251c18f840708260a5c16c805512aa0bb44388e6d079d29c60158469092e135423889ad145a26fc00284850a121c3c38687990cd2152c3b7869b0b66163c0a9443f8a121214243800501de05144f1862d0a36147424b802b12d21e5c18a81df00b203c40a98129087e068c2d9443f8dc6006421f809d09fa1ce42a147998cf6115443989168cf71dbc40b86731b7d0c560158469092e19d418a84d501d21e64238431582b619d40ef8059062a012c02680d502ae101c47686a70c7219ea18ac6e3097e094c12e870f0e1a054c092812914e21b2c388862910fe13f43e9831508811e5e24b802b12d21e5a4c4c7110c5125a623486f109a61b645818f968f2f077c3cb87110b3e16540a981250c511e5e37181df0f2d251637c83d28c5b278c07781450c5a1efc0e88005090a251425f804d02a604a44b4851f0cae198411584550c9e227a4b4c60f0b6525163df80050e1e1c3458e86570cc2227c22a8914913f1dbc3398e8e8f7f19d40ad80e50f7e01344b48ad28f7f03940ad8675097e096438681151312195c569462d93c6051401580ef000a1e4c24384850a12125c25884af0c5a0084092894509aa038c0298bdd17b6227c337831f064e0cd43df851f0c16195c33082370542311c65b8cbd0fb6224c4168cba8f7f1b8c284860f0992130c3688acd10e21efc17881b7030a2f4a566c11b159a1d4416c82f11375227e26a802b08d205fc039889f126525163168125003a006425784b113c605140778005090a142424b8c03128a19bc193833518722be45ed889301be1a84625c455045530e64338c170a3e195c33082a1188e30e44168873171130e63b7889318723362623c4070556311615f822a9873193c3c481030455305e37184c90986027c3a6875102061e244394945892e0014077814513c612c43168019003a049460184af090a14240728bdb0dc62f8428f860b0cc2055c32b8189105a25125f0c6230c1e13242618be09807142433181d10a3e0394311860f0992130c5ed86e317c32b7404f874d059a045256ec0e503720a040c081b306ba0ddc08a8adc8c5b278c0a284850c5a13540a98bdd81c6198c0ed81d10a3e05fc089860f09860194571462d890a18b40a941898ede19e44498dc303122d525edc4690de21db426986d90a9e396c7cb494581ca21cc48689110ef63b0c2038115030206cc1508ad88c5b12bc25889e308d200143c986f1090a14240dd866303a2147c07284c909860554193833505421cdc05d86d30db22514433899d0e9a28143164315862a06e258ec51f0c1e18742d949e3800a278c0a24af988d21bc436c8cf31f2e2a764fe8a15943a27924f1c11b132f14244a1c3210f262da44fe8a1d1306392a367cf29132d028e11d80a3055d0516242811d0d9e250c0a289e2930318d411b4145828a1214521811d1302054a4c4c0e50cea147c30784c909861a9c5a8876d0ede21cc1f4498181ca19d4331849b083a147c30784c30d4e260426a811316712606019802305422a124a1c6cf000a121c24280ed163a2be2367c0ef0b4d17e64eb89430175043e331851f0c4a06c2077c0050f261bc4242849701de387c40a810f05ea2a2c2fc831f0d6e113c4c08989145a267450c89cd142a1fac5b787b31122224c0e8885708aa244434d8153025216d22fcc00501de387c40a810f1516121436785f89047283c4fe46cf800a03bc70f8815021e2a2c2428509092e19bc17a811b16de039441189cb0002000c3674a8b8f261bc444d83210c6f1fac790844e821f00140778e1f102a129c242811d17f603b435b8a8b066a290c33a8a9d0a3a2f6c5ee84d9022e0b3416286cd0d862b1c08786a70c6e09e43a54bdd81d219d40f38b5297b719d45fd811d101a079c5634a43823a290a54ec2a10cea039454e865719a231045a94a9d8cea147c30784cb0d4e2b1c0114a8b800a03bc70f848501da0c7c40a87930de2142444d87eb143e28044ff8e0893c7077c0a9468380661a0a077c49717b60c7c0b2811d0db611a400287930de212142848153037603bc0ef81d10f57039439bc2a10d7602ec73889e281df126c33181bb063e059408e86db0a12226c07780d303b21cdc08e8033101a0a7c1af87ab151503be44d831f0f26142428f86230c4a22cc077803300460d7c1bc8a9c97b7001424284970db611a43c980ed005611d44d58a2b178727847c64bbf832618a25cbc05b00452e3e08d8b7e9717014c0394b65804e2d925c4c45512212e0e4df8b81945a24c25bfc79306420d7c39d87f496df19d40ad85f09363190c28249498db2134c2348f3b0f362404090832d1e0e2db245cc2ed12920c4a33ec6750cf9170e0908e5311710d867438a0a830f0d741b081870b8609024a4c35d05ad1f0e36b846909a6252477b87c3033626ac4d689b1145628b45008973137e284477487af0f6a215c43082ed08b621ec1e8827106ae015c1364b6d8f363cec3fa835706b60c043064b6b9e761e6c48040bd81ca02f25b2c27900e92d861ab82ea963b092c12e833c963716a43144a9184e2019a538c6e3097e1c345388a9095f312fc770825b06792b364c08985145a28044df89350a9e01d454dc76904e21d2a3cbc79702a52a460a985438042049409485430da12a3e43887d28f2f008409281290da21e5c2cf862894f703fc3684a7990e2)) (q (ReplayFast.packedGroup 6 0x135407189c5116632f415f8b3c97b7226c3788f8d153a38225bfc127065a114a5bdc1270dc6375c2648b658a3e198c0a94b03885210b41ab82971d7d167e0cd822481ff028c79d80050de2121c242812713c6226c2cf8e1f01fe2b763c7881508fe226c37885090046033c704815913fa0c7c538ca1d14361faa07fcf3b0a1203fc0118e09053e00dc00d889993f60154516897504dd167e00284850146147428484970b3e22644d58a2b13f22da44f14a178fd627ce18f8154938b03b401c8f928b3f11a400284850146278c44d81270a3a3cec3788509092e167c4e2802b1c120a7c4fe89fb143a28b44d7897508e2134426a880d0096006c25f834704ce1c3418f827113e621cc22049e383be38324e2c79b024e3cec3788509060e19fc480860d00aa0cb41ab889b1c120a7c5028f4d04dd167e05184870a3a146c242859f0dc6375c3888127069207640a94993914221524c4ca2b142d260e49b807892fb15f44d549479e4a27fa135ce7b04ee015c150835d140a3d3413540ff9be2147428d801f00be16a407f49318892064c3e8c36507a116fe2df82d88e7725541ae873a8f3328ac4c9467d80b207740cc864186ca05e218ac6f10ede0626449875e828b06e402b835d05ba3c7434440ef909e22ca051c0050de2121c2428509092e03bc0a28e1f094e1294051851b03121db418a84db0cfa073c3cc8a430f7a24543e885050c8218d4316801d01aa037c07c854f0f0a26f44df8a2b145a27e44988ef300f622444498449122524560e78019087e05623e8ca43039e136c3b6851d0a361b9c28485990b52251c06f80c501f2153c3c289bf156228b40118931024a150c03d8629109a214c224842a8f83007406a47bd852e1d8c02a82790c0f181c50247998eda1e4c378889b064233cc4fe8a03143a275c50d89c50fe61fac2ea854a8cfb062418a84db01de051470f84970cfa270450e89511c4a046c38bc0270677056c71f431583121db405181451c3e03bc00287930de21214284849700b200dc18a81cf01e2035414b876313fa280c4fd8a1d13ae28b450d8983138a25d419d8a4302361c5c268854b1dd219a422a822903421e06178813c8e2f027c04e827119f2068219dc0370f261bc444d83210fe61fac2ea854b09a2389404e811b1c56068218ac0ef028a16a401b80a300b2062428e851b0dce12942538e1f000a121c24286750d4e0cec18a8125023a04a42a1862902b62134423878108f21c5a3c0c76d01e61e145d74717813e027438b81b3113e3b0c489431583be016401181591da6037c18a433b828a387c051851d01de16a43538675006e06243b684a5000a1e4c3788509092e226c1908cf313fa280c50e89d7143627143f987eb0cfa154c2ee84d106761c5c5d741898146147428d80ef028a001424384850a120622316c1cf02a503fe07f85990da21c4408f443f839e005c01e85bb01f20a9406a43158046035411782a50b75029637381290b520292168c97d0fa2255a0c4c6e70b5238942cc811b1286077c0a980a5824a26242a140a3828a03bc00284850a12125c21f86190c36195c33186610312028c3b680a501c6014c26d854f1c4a26fc516893116c902960a28479090a00140a28e1f094a10fc30c861b0cae198c330850901de06240518315006e029444f845512261f1448a40a58f021e1438b8b0308aa040c16080a508560b440d040a3894e387c05183150c5a39743cc462d913e18b23ccc31505421e5c4fd8a2d12ea2554224822a8147015c15080a30f2e27ec516897504d21a24138835706ba21c422481a107a51e5e37887670ec6224c3b4862d90e6115448940a38542226c190835f06f234040518c9e8313051470f80050a12125c33a80e514e2051421f86571c3e19d430d860b01de06243cb8e24831300140a284a5087e195c0728661031203bc4398e1f0cea186c30c860b094e13ec712815b15ba11043bd8ecb15a510fe07781450dce129c70f80050de2142424b8e25087e18b40e887990eda1ef4071805309b6153c4de89bf145628b44fc897312623bcc3b1807b11220a5c22486f908551ef63cc876d087e125c00281451c3e129c07786e70a3e130c712862d03a2132c26484a5090e1214284803716061ef433487c1013a037c4f147c183420bc40a980210da21f043dd8b7b19ea177467847bd83a22dfc08187bd0da200841178bd38b7605623dec7bb0f7a19ec22a891696ff07440ab822b08aa102c44f4b038f0a1c5c081809e8f33125c00281451c3e129c07786e70a3e130c712862d087e132430784a5090e12142848b0301c6014c3cc86690d4a21cc1f487510ed209c42a989bd145625cc58ec2a104d11e660e886e702a6008436887bb0f7a1e643a88e5d058e1e246254b03892e00140a28e1f094e03bc373851f1c4a18b408d84cb094a1e4c01b8c1704e206e402b82a104d20bc457cc35d159b25dc79482da8c5b147c30786250a1219d407286a70f2e18b4538c76d13c7154c4de897f945627e473d479781ca05fc089806515d118b62658625006e2f8221fc14501de389408d8b7f0009101e72e8e730e990c56151889b02ae028c6698b790bae33320a2c0ef000a1e4c24384850a12125c2348145023600ac4f1862d0a3614740ef89690f2e0c5421f84d508e226ac515897312fe29c425f804d02ae) (q (ReplayFast.packedGroup 6 0xd8a4cdc99d133526464ce899092e326744b8401593ae00524b7c9d712dd1aee50086ba93d328044ff491f943a247a4e7ca1d139d254650e895093cf287450d49dd945a28324d6ca2d1359253e516894e923328ac48c496793ba259a020ca290081257e5188a2e925b28c44af46bb93ce1aea492c9e90d7501064968040802b249400a491f923e005248cc919002933e613881b900aa09a267ac6f519db124c002849486f71dac1bd418786be061a53dc06114f516fe08d85be948b017452247f18de21fc24e2c9c5037122e645c830691db23b41154b6d931e2db2053c665014d33862868e7a98cb21847524c598dc631924e4c79b18b10626378818892db0bd44b648a78a1a229a202c6d70809235e07289c885c7049c171404b806e3a4a01fc04b007d14ae46b8f80851314ac1444cdf88d23bda66ac0371d39334601b8ede999300dc7564cbb9c6600da23ac46908e911c6234847088e711a4239447788d211da65bc4991c2915a6379856885d73cec1754c959e763962172cf3b05c9324e79d8cec992300cc77e401b86be006a647cf3b1ccd08e61178238847f08c411f460d9e761832641cf3b0c1a33b41ab831f07ed31ee42788ac98d3134c36c802b08e5319e3c98913121a3b0c40883210fdd3196438849c98c709dc02b8f148fc318a402d87e098c305ec0504c5f8e1e20f262ec0e100e1316e08d878098b30c044b94c53803a0542627c05500f13136218822a988f22543f54c39839e301a43fc86f10fe18a25e9c12717870cb42434a7b803e017c53d4935940224d25dec18301d201da5b0c6751f31279602b82a113ca09a456ec27703412a76093879b1e76015c5b68689065a2d82548c3d7101106263b58188942b0d5c4fcc0570d111fc640b88930fe127be43b87d293cb0274050805104e22c724f0c35d0d1104ce08d8132938b09c478a49b39e7633b417582ed06ae0e8a4d7c12702a1143e197850e92ff3cec4598bbc92eb053c11249738dc621c430087d292b328b44f74957942a1aea37dc05900661bea4a4c6d91c4213744d989590e5124060198ec0918f073c23281de8fc705441ec83388fc300cc0d4809c8f87073c1144133830204ca3cbc33910111d4e0ec812502a51d3e44986d90ed63e5c54e875e8e67068411147238c1e1a9233fc2d513d91756116867502b61cca2b1c2970849158618f87ee8abf36343918db910ee1f3c73e8cf08aaf1f1c679448783be0542242c1df17a50d1e439890c81ff06e403340a3863e055a002c509092e001405185570ac6158428b8ea9095203fc40a83470566049c36d878f08d20a847c68bdb0ea60cb413b883912da192a1a3cea90db612a440a84690de2125c1598e0513d227844f289d7145628744d98a0b12ee388405b828685673aa42548815092e1b6c3c7846905423e344f08753145609c45058ebd088103fe0518ea908d200142548515095612b428b85610ac6155c2af8487090a142424b80ff068e1b64159802b08ea26ac51589f912e62784378805705423e344ab82690ece1d8c19687e10fc61c84687434788d21bc43718dd705421c44159802b068e0c7c19683311136255c45982b113fa33346698a1d0baa286c4d787eb0d6611d2159c1270f363cec378830712021834196835712ae3cfc3fa40ff88d21bc407f86d91f2e27a44f289d7143a26cc4bb8e211c5e0a1e02b82a104de09a41ae8271056503fe16880ff0056046c378805705420a1c4ba8977145a28744fd89510ece2244449879710e6244c0ad8ec305e204e2168c6f100ae0b4419f40ff823a290c07f80e100a61e4c37882a108de25d451689fb127a1d9c05c80bb1122224c00581bb10e605644898ec3063e1cea237c26912aa2a4207fc11d0de2015c15080ff0ece27ec5168975050f09bc134835d152103fe448889310e60fa42208913121a0a0414383530b7609840ac86cd081a08fa051c005090e121405180ff0e9e19fc2378bc3118e1c523dfc03700451c563738dd688df19fc3a780ff000a142424b846f0f1e20542db87c288df125c28480ff0cfe1b6426984690e9e028c00286f1090a25243df846f135628ac4fc8ef311360744706467f8e9e028c09380ff1e76001424384850a12125c28d851d13c6226c67989fd143a26bc33f8add113633cc4fd8a2d12ea1b9c6eb879b1e761c54429860d1bea0c023a7c0a301fe00142428509092e387c25884af0e9e25fc36c84d308d211cc33f802b0cc627147064bc38992147c30c871496f7130c27f860b0a3d25fe4bf89aa917f134c45f8e208e9f147407f80a3000a142424b8e1f095e11a436c867f13561d3c50bca2b0f1e2f0a33fc6d909a611a47108473005619fa3a7c4d30eda1bc44d589ad135e28ac5168a1d13f226fc4f88ef3062a152c7078891105a19a442b890d12220b2c3c240ff81460014243848501fe1d3c5bd88c7942e231a60bc2bf0221285e44d88150f1e049c37885091c1227f450e8a1b142d300e24d815297c31e3c5eec4690db62f6a463c4850146231a5bdc1271e761bc428486e30f36375c26482a10a3e195c33186611c1a056444d8e09066227ec1588a2d199a334c4ba85d50fea336c1ab87cb0c191d3e051812701fe001424384851c3e12c42578b7b16fe27140a986630e9d2716151889b024e054c331849b0a3e19fc71d86230986) (ReplayFast.packedGroup 6 0x44458548398542330c6208b448e87015463282ff0f22124424786bd0d8a1b1c36486ef0dea1bcc2de811d1a5e17242e688390e8611a44bec6db12fa32da3a1cbfb0906008c27b84e500be18a43bc8367132620d4352867b1d461d0c3278143079d20e6190833f107239ba751c77913261a9433d87430c9e386a0e6c1cd02f131967518c6500660bfc68d811d1a5e124472286bd0d92203476c8edf89de120a76cc8150de21b5c3c884690afa3a544ab8a0b143225dc3da8e6f05a627e2751cc6505fe1e4475684690db63a8c1ae8d1b0de2255c0e189771ece27e43768ef69d473ab423484f503721bec24886bd0d8a1bbc37a874d1d2a0a843b48e3913f6224c3b04c6585fe3bf436b8edf1a5e3bf413c86d700aa0bfc3c88d1b1c8a20543788d9b023a124424786bd0d8a1b1c36485c90b9a3c1c5fd8ed909063a8c01184eb10ae264c27081ab0c520d9402f8c6505420bb413483610f69264e1b389929e0f1b5c7834f0b88d200a448f4f0788d213740148f058afa311a77ec05505fe3ab40148d1b1a5e39e636d84690f22391440a86f11d2a1aec2be81c3143228444d58f4d1cde3bd43d787b508ee224c42b82d309a238e473c84409def37bc02c8eeb83be3cca772c5bd02a9274e4e982049dc337bc7aa4edf92aa25dc76dca0f14353b6642c88191d450c2608e8309028d3b4e1388f7a9d970b1c14646fb9bde1bea760c769121d1dc642c877092f325e44f84ebf9e3a0b5a75ec0df01b53ae62de8156816b06f405a4ead97f63782755c979138115862de85608357065c0d586288c83076c3204ea58fd628644ee87b4988f26ac23b49f39026311a4ebc5bd13e50e5e351858685ff04844eb879b060e183417f83971c4a137436c80291cee37f66fe89769d471b5c24184d11ea21cc2702c10b0d461dfc2c34c8f84f6218436b802909ba38124ebc2ff072e015413c8d1b191e39146cd8e671a36323c40a878f05fe0e5c13c80550dae048443084910d7a1b1c4eb8ef909a213745fd84829b371bc444d829f1dea20e41344c8f9a361bc43c782ff072e09e402a86d71d463a9464785a508d2366a752c6c709213a8e378829f04d225dc4ab8de988d216924ebc9ed13e23a1c507826d13ae1ec26eac7691bd10e16318847086df173431442ff870a0bfc3788121060e1e6c3068357072e38940148b6b063e1b8c02a8dd51c8a3a74751836d06de09d4136897713ce1fe43f888730fa620442ce85ad0fde1acc23b84d109aa38e41f4857f0e261a2c3144e9d8dc6226c14f826f12ee279c3f887ed10e620443e94dd585fe169a1c2c2ff06662daa17fc3851be2169468d8e4517f6166c24184e509ee0bfc1cb8e851ba93a4e03a8e8f9d1209a26eacbfb072e048479d8491091e008c3638dd500c60db4746c32d05d53756090805f065a17346ea4e8b88aa08a2742c6f11136384441c8ef49c2b20543c7860d05d60bb418f87b51c2a39ba1c2cd1b0f1e1b6c23482ff072e015413a8d2f102a1bc42be8957141625dc3da87af070a09b2741c4d508ed0bfe17f8bfb1be2120c27b84e50b36124424786c70b9a3c0241ccf4d14450bfe69784690db60bfc722878f0de23a5450c8e6f1dea0c7c44d883885ff0ccc17f4e7b8dae206442c87ae9cef0d5c02a8f0c9ceb3cac3f54e71943e18c423b4e67865a20e272dc7eb0b7a0c7c0764e5990e62ee2725c63d1105223631e888c9c7f138c2674e3d89a201e271bc8250d421812719c9ab08e938c630c861b06e938be02a8e8b00f138ae12d825f107538760e781509c0b38143984e1593ba2862709c8930fd1366e36d8d9a9c07380c03c4e059bfa27c2132c05306b609d414e80711d120992701c9331bfb1fe423b4df59c72161a6f5cf4d038537a626885829bc337c427684829bb73d942f64d9b90c213746cd4397917604841cb8307006634541cb8b6b0666324409083970f360c1c306835716d60c7c196889b086606f44fc8f3907f134560cd8146872f0e5c68d4ac194ee27d21cbcd2f158239141cb86f10f1e1b6c23481211c32345474a8c9514320c7c7374d158de21b6c234878f03863d341ab89f919210e5e3788d2f102a1e3c56086db08d2048464882a11c8a124474a80570d8e15f40e18a1914163d3468a87b5072e09a26ecc2d50ec528fe4f48a3e9bab1ff43144d9b911e3be2699c2a104e2015c6994d8f93e21cb26bac63114221fe44f888611c3a1eda6a3c12106660f5c0aa4d359e3e27e2699c95712ee09a2697c5c5091d34ae74a8a188f5714343d54cdf89a6126466f4d2180b23cca447c57d13d9221e4478611110d347e2738ecd0d7e120a560cac11a371bd42484d17857e0aba560c5a5192234447128e45117620543c786d710c21ebc5088a0b13121bc42d581211dea1fbc44d831f0ffa22346688ac10d75345640a86f10f1e1fbc3d8831f05da324a688c4fb0dc904f673e813c865303a41944d0f8db6342e3c78bda9a03073c0ab4a0d9c46048402a8a0d1e16386414f8eb90c19283602a8275141a09b267ec0e1036206f45784a318b760542517c97d1c4128b64c5839c9457046c17a80b70bba04e2514c63f0b6128762de80ec94371e4478247718ee237b2506c35706b60cbc74646ed86421bb2500ce6913f127fe42e89b313fe10d419649ff87420e944ebc35705da18324cec3570fea)))) (q (q (ReplayFast.packedGroup 6 0x3e766f88027090204d43a88f9b92a609c449a80709d2701547494f61804e3d840394f99822e09fc166874a9ebf015435e82ff02fe009c7a382791ebe3e5e7a58f8b01be0a5c7cace8f00e13d7e013848309a204d47af80789e8f015419182ff1c4e3d1c0188f4b1f223e2c15281169f231b1435e8e3909da1d227a3c17f004e37847b08f469f1b1fe44f88f109f17005c06e4f8981ea070a7c2c02b0dbd3e0614b8f7f91261cc27b8c3631edf0c047b6c79b0c193d8e36b8728802b0a5c13c8055002a25ec1344f61826a3d7e4a889329eb3056c09a4f5784f23d5602a8f369ea30ce41eb866e9e97005c7994f499c46158a7a3c0270faa0ca27a2c15b07ae055a3eac7d509a213542414f4390261e3c3f44a359cc228d43a84f419bf2005c6f04f3d8f8e0c522e7c5cf05b13ce63b48f2f89a2019a2b9c5731de90c8e17f8d1b09221bc444986bd06461dac79781d51442009c02a82791e6e0a5c06e80db002e018406f80fb09b601d449b89f5080a3c4424185a90a093cbe248848f0b7a1b1c68d82ff1e5e34ba79bc6070ec13cd636c85a29e5f224c378867702b63cb45988ef50fe21e4c180831f06c60b92796c8170ae50c8e24886c706463a361b18563824e3a32191cd1b0922123c362832303aa288437986f70d8e1af417f8d2f0f26075422485bd11261bc440b8b310ac6287c50c89e91e3e3a444ee8f2c944301640788f328ac71bc42de8793166228647488a210982287c78f811b03aa112402a85cd0ac60d5c1b382dd04de22a418f82970859158e02a802710e207542248f2f079e1f4c138883d04d20d342b14f2f90e20bb4185813b02f60f4c11180f713753cb608d82f5089e1ecc16d831f10ae0d5c21282970ec23bf667c8d158ed21d2a191c5bd0de61b1c35e82ff154e34bc1b1899b0f1e21c41808bb905ca0c8c41e4aa78b7a0bfc3c98d2f13371bc433b881702b62cc42b9ca21124e17aa243c4f501411186230825508c50bfe68d86ed0b4e09ae17f84870ae639141358efd06420d643c980330de2226c15187f31432288c748899b023a0b5c6fd82ed1a2909ae1358aa7023a1bc472282ff0f26121c01985730dda3894234805706ba124424786890d8a1b242e685c912ee008c4f3895700ba016c59886d910fe38e427a83e89af334d44c24aa784d6121c77b426b8dda167437685af1c8a3bf42868d79023a14345538487006615cc37682ff0b9a0a841358491004632bc37186c50dee017402d82ab10fe0aec160874a9dfb047424380331df93c9e364880c890f1bb424385a69e1b075406d4e4f9e421fca45cce8712a91a0e41e834d02a1121e68d86831172121a709c77b0e9522e617f86ed1c4a00a42b9811d0f2609d44aa897712f63ca449b8e131171121e34182ff0ae61bb408e879312aa25dc794848711711a0e17f87930dda389401484690d061b6426e8f0c8d0715cc13a86ed0dc61a0c72282ff0f26389401486f112aa25dc4bd89e7126e2cc4439811d09221b1c3e988110fde384e18f832112423176029818318b91a0e24886c70d7a1bc472282ff0dda15cc341811d0f2625544bb89e7166221cc3e98811090e1fba598c8171c2515ce37685730b4d1cfe029817b1ca6038403947318ed61d82341c6ed1c4a00a426e82ff0f261b642348f0c8ae7346c2b982ff0f261bb471286d9023a0c4c23482ff09221bbc2be81c3125e27b47a686830db2015413c84dd00523c4419f826d00f21cc43b5835702f6215c79645739a361bb408e83130d06391417f87931c9e1bb4438831309221b1436386ef0dee1bcc77182a110223c9c50f87e91122224c41785730b5e14340718caf18822cc22b9c8711c720f341f48c67137615cc39f4f278542015c78f898f0df233e479383ce9c9f1bb408e83130d06346c02a8e4e9e5b3b0c1e84e4f8de2391417f87930dda21c408e83130922123c36286c70d921bcc2e685c91dc616b44088f2d0fde287c78f833f03be3c9c72781970282008c0a88061064e18a441e89929c9f0f4443d83571c9d3cb608e8487863e0c842434ebd852e3af2793cec3088a20f2792c8a3100d3c56222834d085102d602980e1016926e608e89b89e1f3b0c2144f0d988e15f4783c6ef09213b6e36b8edb13e13a8e1a7845e98cb2244449886b10a92a7e7488a191cdd2a0e076841d180d1d0e43689928ddb319417f87910e861b5c3b686ed06ba218413b8d1b0e561bc44f68e870afa004413646ed8dda346a52dc7631d2a27ea41cc2a1150614bc55e46ed8dda3b3c63287430eda1b5c17f87910de220e402b82a10a1a338416889fd140627ec4ab8e7f1cd2003452d8abd017227e43c380e51d86061c54f48398dda20e23a1c6ed00660bfc3c88d1108d21b6c751835d1a361bc40e18f4d13f21d0a77ec80d0d921242751c6ed1a221b6c63282ff0f22346c0dc8ecf1a2211a417f86f11d2a070c4fd8f4d107214344fc898f062a0d5c7138ec307a520e6019874380b2124436485208ddb1d0c17f835d05e61e444aa8d1b12ee3ca437682d7023a0c7c41c84868e870154632874304f2136c7514ed9944a120a751c6d718ca0bfc3c8876d0e5a27b44f88e871312283c1368491091e1bbc37a85bd0afa11a42d288151cde0b4c3da47438e86346c41ccc650a1a0a840718d2f0922205437b86f3107220ec12a825b0556) (ReplayFast.packedGroup 6 0xbfc2fb8e271bea12747ee83010fe32ee42c5882d0b66126430586110c7622cc6bb449d8d8a1af426884d5093917de2b984910d7a123c68d8fcf0182025417f87f101f6248c18088711772162c2f985f70b662fb62788580924715cc17f809501823f3c68d8491091e1fc407d85bd0de23d746ea8fdc8fe316f435e86f111361dbc7ae830110e22ee42c585f30bee16cc24c8673124636122b9c48f0b7a124435e8d1b0de23f3c060809505fe2fb43f88fa71fb637bc2b9830110ee2ee42c585f3105a16cc27985808ae7226c17f8fdd09a21604334869d02b615ca7edc5bd05fe134c7ee830110ee2ee42c585f3105a16cc24c86750c7635c27d3cfa717d91fc604a8d1b0de2124424785bd0d8e0bfc697889b0fe12fb624785bd09221b1435e8d1b0de23f3c060809505fe3f6c7138bed03721d4426884fd1fba0c045dc858b1ebf16cc4164bed85fe389c36286bd005605fc5f68e39053e01543a58f5f04e23a3a5f6c2ff02fe16f426a8fdd06022ee42c585f3105a126433a85b30c7e2fb27eec89b05fe00ac36d84771356262477a8d2e9fb7123c24886f30d8e1af407b8d1a9f9f3f3c68d4283850609827ecc02d009d3f4e7e983fa9faf06ec7994fd58d461f0a7d3c0c109ba0bfc015809502fe3e9a7e9c9470ec119fe3b588970e5a19fc3b04fd18cb222ba1b9c3730ec53e8e0158fa29f9f025419087930de20bfc08d848f113616f47e6c7f314323a447e5c35f1f813f26358872c9f8f225440b87ec9f8b073c510487d82f621f27e1cf3b024e02ca7e0c79306420b727dfc15b02713ef64c4856182a615840a84fbb8e161e222c8c795066616427dcc76b1e591f663ec813a9f6f1da43b583969f4f0a7c02a82791f593d5e744807893af275c3f54edf8cd219dc71c857e9c0b18e43534a9b806e3b7a060c0951a361244378889b0dee03040e78a21153637e407d801701b6378479682a90ed6381254dc0c1039e288424785cd1a5e16f424886f30d8e1b1435e80951a36226c37882ff15361db4796c29f1ead2a6e0138fa71c4e015454d8fb51f152a6e7968a9b1b353ed618f83210b213cb644d8f2d1de93e9e44d876f1eba205c33988b10b521a9444f8dc70f12095441e4f9989a2136c01b84829f1701547cc8f8b16d214d46f64f99853e01547c58b691bda1da4293874b1f2b09c47494f8b913627f44fd89e71cd21fb419f881106022ee27aec89b1e863cb650f89e91bdb0a7c3e640c1891e124436480951a36226c37882ff0182380c75e802702fe37b414f805504f209a471ecf3712f61da449b8e3d0b053af602c80b302963cca6f6c02709b603a46f64e0385fe1af436385bd1a5e056c379889b1a2203dc013817f1c4e3e4433a85731c06049c180860d192601541ab831f1d39030617f80951a3612442478d2f02b61bcc36480c11d7a02cc6f780f3024e05343b6878506422e1a75ec0df004e05fc14f805504f23e52701c11b0f260c8409a87f3131225326f6c29f111f09e47494573902a15ca3f8c15b0cee205c2b98f2d16621fc43c9831f0b23049c1808c928183123c04a8d1b09221af436385cd1a5e1bcc37b86c90d8a344407b8e271f221644447814b0182008c0188f98911f19d417f8d1102fe124435e80dd1f16017c241829f09ee1a9c0328bca8b230afc15440f79a5e16f417f8aa71336049c3c7887106022ee4649834d1079025607b8059012a3baa191c8151c51069636386c50e85025624886bd1a361bc407b809506463b0c17f8def0eda0694234802b0db2134c2c8847713561fe42be89f10f1e1e4c396830106c6182613883ce8b231b64234885710ee37b43c7888e834b123c76180371a3e120c31d858b09a20244047859106ce06922c8c3d303ca215c43b82ed0dae1e3c3db8f5d0e51077627a81c79c72110204ac0f703720c8c71380591d86124424786bd0d8a1b1c3648751132613f427481c71e6603640f181dd082e18a41e98591012a374a0e3c08b011e008c1e98591034b0d941b740f781ee069426e86d91c06075417f802700aa09e423b89ab136a3a1c49c82691d7a01d20dfc1bf0c12071a0d2c0f70646380c6fa84d500aa389c0ea846905fe009c7618d1b0922123c37886c50d8e264c69785cd0b923a347d3849902361e4c23889ab136a3a1c407857d12723ecc06f80db1e660a5c0308cf90c5206947304fb380ea01cc138817b1cc13eb674780789c0703dc7d684dd0db20bfc0bf802700aa09e47014f899f1204ea7d8c7930af93eb602a83231c4e0bfc0bf80f7004e12443638fad126625446978e8d02b63ebe08d81349f5b05fc0138f5f1c723e8e26a83289ebf1b1435e87490e961344138807881ef03dc7af8fa29f573a240384f5f83be0bfc2488d2f0d8e056c746811b1ebd3d1e76188a106ce10aa07bc3231c4e077c248848f0d8a1b1c37985cd0b92264c7a38fa71f523d2c00c81df01ee10fc0a84fa99be2120c31d84e50c513e9e0ef812500be0d940c981789e8f0bfc24886c71d1a046c69781df02b63d1a7d1c1d505fe009c1918ec309221af413c8fa31f163d2c14b80df01f63e9626d8e929f4709e402a82ff004e120c31d84d11f46036c799829700c209a4282897b0d4624dc114817b00f13e8e268827901be03ec7498505052e131c06e4df58d4603ec6fa4fa185ea168a7cfc2ed079d)) (q (ReplayFast.packedGroup 6 0x3405c4d158de20c543b18e271a2928d637889e71e522cc47138a349c83038c0bf81130cea2b947028b409c5313440504df9805611da6fac2a1001107360c981cc97373a1c52cc05305423bba4c6c2711e6d223e1508277111d24fe0c080e515c9247e17682f71ed924667e48762911f1db4286805704d23a1c73489ed13f61d8c3588a370e5a21841d145c18b8218a235cc00919c2346a35ac6b51231025605c80951cfe1ae450187628cff0a84447447b9cd21be20eccd1101c609c473982a100621f5474940958172247c49f401580a609c403882a11d1d002604a82ff001206140c08fc48013002402c8087012a0bfc7e2847b1bde036479981d9002a13442c1858105823e9c050809d006a0a3200ac00900b211ec6f780d9010e005403d86d91f8a2964783867f012911ee0048fc5012a29642198059010e005417f847b01b20a5c6fa8fc304ee0bc439585a3131a056c4a8813688f700540048fc5012a296421982ff01be03cc23d80870eda0bfc2488d2f0de612640ad8785173537d6043876d05fe346c6978e450f9a12644fe89cf16c111ee7e182f10b46056c33a813708f6084a52cc0091f8a021c02c8015012a0bfc77b81df0eda0e8c13b8f3314b211a436c872d1a5e27c424c87f918d1296637380370906168c048808f02b62d7a33fc297086609dc52c867f048a090c123828d1be9296614b8277055219fc15e82bb008d0e8e26986e71f3101ee3738a9a801301ec04a808704f6005417f800914b2134426e86e70906005c01e85a90b4637e40ad8433035e0e8c06c8f330b06160416081e10d520a544858046874709ec1d14a5994b200226fac45d008d0ff61fe83fb063e0d5c175472b85e20d641ce4009810e025413d82ff004e00540ef872b1c5225ec49b800909a213743738482874735d45af407b812a021c13d82ff004e136c03d83a29aeb0b1414a4a59812a0bfc0138dfc8fc7037c0748f0c8747021c26d809504f60bfc01380151c5e0d5c1ae83a285d339446494087810e005404a82ff1e0e0ba40bd8185030201646f784f51bea160c04e87691e9603640dd81d5052e10d444b801b1fa50ba67838087002a025417f87e300b237bc27a8ef71f8a3ccc7eb85830b020a7c21981d90ed21df471c8fa7112e118c6ba8a590f2a0ba47e94d75913610cc23180c117cd1f8e17f80271e0e021c00a809504ea01545c881df0e5625ec49b807100f2037c26880db1e66160c14b82a5003a1da471c8f3711261f8a395c05504ea2554395826c97230a7c17f802704ea01547088dfd12f6134449b807101be160c3b48e39112e3cda516c7f908e11cae1ab83a38f36158a043ce4100b2021c6ba8fc501b21cac04a843305fe124469786f70932056c15482bd1721021e7208fc51aea005437180f3145a3cec093880d0116022404383a310e61d4436284908747025421982ff03020e8a516ce411f8a1cac04a82ff005628b2720cd7505fe1cac015809509aa06146fe43a388c20e8a6fece1100aa09d47ab4d7597a60bfc395802b012a35d47e28a2d945a2534099815b1a5d28b604a835d05fe0bc408d8a2c9aeb077c04a89551d12025413a8fb8945b203c16d87931a350e8e3b783a317c926462cc8b1a8e571cac7ee809505fe34440c280271c2201544bd89371f7201c44a7c0e9039d1cae39581df1fb51cae00a809505fe0bb4178879b065a0e960938c9287471e2437f8490802b253c04a82ff05ee28b400a802b1f8a1b5c26e827b1aea11da00ac94f002a03ec51683a300b200dc54d84ef0dc2160c2c0809f058e1e0c35143a3812a28b443086d7002a09dc4a780fb1f6e1cac4fb899113da0b5417f82f7030a0e941d187cd1a350e9604a82ff030a009c4f8895105ee3de200ac94f002a3f121d1c3a307ba0e9200aca2d0dae0254430894f05fe009c0c284db04f6005403dc35b1c5d005626d81d5001224dc4fa8ef8801309ec0c2802700f601e406f800f0012004400a80da945b253c7e2894f1bfa3d0404a8df505fe061401580fb05ee390421a8a2c9c8306140ea827501b60a5c02a82691f9e25da6fecfe11c820bfc36d802b129e02547e284d51bfa38427f1c95302753f867ee80951a2239044a78e1112f624dc0e78fb89fbf089c063822c9fbb025413a8d109c83253c0ea8a2105fe3f7436d802b012a13540c2827508ee01547204fdd929e075417f809505ee3f6e04a8d1104ea0bfc0c280271f7224cc7e7c9511ef13ee604a82ff030a009c02a80791c521f527d3c63903653e8e1ad8f769f2f38e43a44a2d9c220d6c13a8e8714593de609d811902362f0a714c0551f2d253e04a82ff03020bdc68d8491091e34bc378878f0b7a20540ad8137129a253c2608989139a284c59885eb0f6a38a433a86d70db63e427afc3a31ef20b6a7aec05500e138fe2f985808e63225c3984dd5905a18126c2c8110c09251e180879b053e37b44a38c8292470a7c6558d6705820aa2458c0551f45035e06b880c8fe301542fbc3571d3915ce38980611c7d03064588619115502567e780c1012a0bfc68d8491091e1bc435e85bd0ae617dc49187f10d4603ec2c084d11fba0c0443b8bb90b1618ec7af47f18b7a226c17f84d31fba0c0443b87f0924717dc2b98d1b0de2025444d8fb91f8917de2b9848f0b7a124435e8d1b0de2025444d8fcf0182) (q (ReplayFast.packedGroup 6 0xc0008429085a0d5c14b8e8105b50ac60938129023a008408c803709061b4c35e86bf0dce3abc158814b1a2202bc284844b05ea1bc41748a0b14260b542be84c10312001c2e28fbf0b6a068c22a83978c66089a174c7b5102a1712158c0371da2120a132c4f909ce18a2043c0af01ee021a0ecc70d11861e22084c6f50896125207bc2b1048a0ab205acd1b1a5e123c2e480b50212099468881d901ed099608480b51a361bc405782ff030a2e42084c0b509221bdc69780b1001202bc15182ff0212009c0c280e304c902d624886f7091e17342e48d2f015e346c44d80b100120a8c17f80b513360ac466387f7116502d617f8009015e02c468d8d2f1c8a124435e86c505a2049c37b86c7091e173415180b50213344424c82b1195d02d616880270562226c1518cc7016a22cc18f8108816b226c37882a305622da466389fd0182279c7138ef51f1502c605880090a1a02d468d8d2f091e172407b80af05fe00ac00480df03b2061413240b5816200242868d2f091e172405a80f682130dac17540f785fe16cc2f98bec816b124437986f70d8e1af424780af1a36226c05a81271a5e0bfc058802b0012143415180df09c2030440b80f70212042c3c182af049e20f466d40b59e0e00240578d1b11360c843c98e450fe626a450f40b18012143405782ff1a2213b46f08019006200f448e848f092216f436386ef0dea1bdc44d86411336061469780b1016a16042c186330efa148c7c982e8816b002405782a305fe037c51881bd016a056c76f8edd12d60832058cd1105fe0614057889b001214346f0803d0062006427682a3001602a405883fd1462160c1cb877d01820abc58a4a318546042c15782611f26324c0a882fb06a2085440a8bce87fb10cc68a879907f9266e17f80af1bc2123c2de84910dde1bd444d86410dee1b1c48e803d006200640048e0305621e0c13f845702161df4167478384c23e4c17c8c928c83046c1af83210f26393c7e04451823600ac17a87911f11041e3c88956820339a468f40af80120bfc68d8d2f09221b1c0578107020200ac22886d90afe25344d58a3b08ee134426e8133020a3edc2c086690d462174449881711b904ce0ad81328aff3a1c275c057054209dc1344133830204d409b813302320bb41968c9288a30bfc6978101020e02bc2478d1b08a213d471f81d989ea0bfc72280df020a06040ad81d91c7217cc2bf445185fe04040158107015e346c378800908a2037c070839711260bfc0c2800900a60a8413a8e3d14b111460c2828380a609d47d58a5883b3205c33b84390bd6084c4b889d48203041c05784910de61b1435e848f0b9a34bc00482ff1536009c029818503b209ec080807100f2317406f84d10b02160c351878308a23a3a080c10709221af40808a9a83b32a6c00484ed1bc20064018803d03b216042c186330efa38e42dd86a91241076601884ed1462043416682c50e99041e057848f0b9234bc00482ff0a1a041c24c85f30b6635ec31e863f0ce619d46bf8beb08aa0e4c6a64107815e00244478009015e0bfc688802700a6038c0c28e55020302bc0048b9b125d02be24886f30dee1b1c35e848f0b9234bc68d8e450de20bfc7468793015e11a401581d909d61b640e189250d7603d453b8a1f08ee2cc426884dd1d8638fc08d81050202041c0ad8135027205ec17682f510ee1f4c43d882f050513ae68d8d2f0922123c2e486c71d1a02bc0ec82ff00561e4c320899b072e13ac27a8aa7837218ba1cbce39072d13ae00480531a3634bc24886c71d1a1e4c057848f0b92076436286bd1c8a1bc4598889309d6287a4cdce4500120bfc4cd8e3909c2160c07084f48c83346c6978491091e17243638e8d015e076417f802b0f261b1435e8e450de2002406f84e1154e2cc44498105143e014c275c9e91e3e0bfc01586f100120a8473c876110e23bf2270c6c50d7a389c71c82a10e921d2c2688f9509e9076617f802b0012143424c89690b6e16cc438863b093a35ba057cd1b09221b1c7468793091e17342e48d2f1c8a00240ec86411c8237d40e88fb709c202bc73944e188921a8c0d28581045213ac2708bbe815f1bc45988893143e27a43b080af03113a3e7db81d10012014c68d86f1054209e479b88931d131a8c1154e739bea390424886bd0c822a6c0ec8d1b1f6e002402982ff004e1bc415082790cfe3cdc26888930d461602720c00909221af43208a9b05fe009c0ec86f301be37d4518848309a219fa518c109003200f45184df58012124435e8641153607643638e8d05fe046c6978d151d0e347e02982a11e3534564a687168c83076468d84910d8e3a343c986bd091e17342e48d2f1c8a1bc400482ff0a1a3e643b68a35006e347c15084830ec613e44fe89e716620694314812500b606643204a3581c6009c33f41d989221b1c74686f30d8a123c6978d1b1c8a002417f8d1100a607642768de1003200c401e8a350b061df471c85bb154e248251ac03d0062006474687930236037c518817f02b6266c7138f9c946307440858a3083b30bfc688802709221bdc004850d01c628d413f81d905420aac5854a3585fe0024697848f0b9a34442868e410892009c68d84910d8e3a343c9811b0d8a1af47228df5146a24bc16a8d14946b3444071850d00a61bc468a89fd140627ec51a8e7f1d2a) (ReplayFast.packedGroup 6 0x1b9c0ec86010e1e33d467686c50a7a317c47e890508f215222f4c5350eae2d3a2a4c7490eda2d342948d8c8a7b095441787890ede224c5a68dbb0a5217446c64525878a076433486010e1e204424b8cf5107620d41a888fd120a179c3c786f1139627444c487e90eae33c46dc8ac30f5a1aea1e2cb3f03b21804387847d120a36942a083c488fb1dbc6d2878904aa20f467a43c588f236220ecc3c5000a18040ec86730cea1c3c2928da511de23ec4838da91aae14f425f84791b1214fc59f82cd0e4a1c3c30084bf08fa11e40028da70bd208bc44d85488bd311fc3878e2510760d443ee8cee8a9307446768c2902ae38340a986c5077e16ec3c9811b028a1d4439d82848a7b013467a822b11360742292c6010e1e14f42a48d89167e11e402684be878b0764300870f0a62149440184bf078a11e46c643c58c020764292870f100612fc33988ef107223ec29983c5059a17a433a850d0f0a1d740788df119da009c36284791f2a1d4241cc4791b25200e0ec85310a6618043398675009a33d45a6850d11de241c315889b169d17a638786010dfa149429886730cea12fc23c8e251b1a23ec4838d911aa217a41a88ce90fbb0e3c4dc45e9907633d21e2c479166d07660028da303b2180440884970bce272c4c48ba902b61c9428685e9039e0f120ecc0051b461f74253804d03b22d2c29a8db48fbb1f741a680ec8fbb1c3c3008671897e389441d87248bd31bc43f687ef113612563c989e283b300146d18ba90c021c3c25f804d19ea2d2c28681d9120e23bc6ad8db7040e226c31543c5985a0efe18f81bb02ad086e3c7821a845f1db43c28da48437226c3f4416b889633d20a4c7691bd904260a48037028a008c3618483149a125c79d811b045e08c43648ea9000a129c2528109092a293c2de85270a5214945298a410bd2294416689cb0436098440781511f960c9a0a4c037028a008c36184830d923aa400284950b9a19d447b8a50828b128c70f813f8946000c00e80370fb2027404f8583000a11f431f813f02d6007409381451f8a3ccc0ad81b302920ed41df83c507960d7c5c68b7d086e0c8440f87950fa50516392812702320c843c98671024e1e4c190811913d23aa4668889b19e605123ecc7d90946000c0028109024e3344168464191361bc432047d9823a049c0018def01e2056c33a87d90b7a1f740f0814911ee2e143fbc32119e91f763ec85bd01e6128c001801d000a037424a86f705511f666f780f1023a049c2518497000604645b089cb101e3f2c39243ed889e1e4417a83ed05b51c9600281088b07163c462813e8947128c01b858f09061b9c35f86bd0006008400e8119024e047475782f50b6a18fc7bd809d06be0b6c4c289871e3e13043fa8e9f1f7e03c2251c03709061af42514581853a33da2afc18116c513e63c987ee87fb3aa403d42b19bde3cca110cea9015d023601b808d04421b8424142218e1a0232052c455044219cc6d5408d8f0a0b1c166809e8007049c08e82b1092e029467a8003000a168c0468985130e3c7c4f484c1124e33b475486c507fa1db467086f1023a00740ef8a2101ba2d845b782970fb61d821fec5a318b20bc41ae89f903be28840ad8181026d02360018127014a33d43c9811d023202343c08c5905d31b14676408d814a33d437880030dce168c1588005024e1e4c24b8ced1d521b1c37b876d05d2023466a8ce113fa0ff441c895687fb27ec73483fd0542015c65a872504d10ff63b6829700ae0aac13482c10e4a362a046c76d024e1e4c08e801d0232077c5108f3301ba02344fe89cf16de204440b87df05ba0b641ae82ed13dd023614b86f10f263e043b087e705ba0b641ab835d05da3b0c43b83d1011a0f3a174c2b1024e04740528cf50006001437385a31d5212943788793092e0ba41fe892512ae249c4fe8b6103a2338451044e1863e10b21fec76d003a2b0c55b878519920b3477542e98eda029467a86f100061b9c2d182b1000a125c08e8127003a0ba466481df14423ccc06e8b6101e6272c3c282d51f02157a174c76d1b1236943928785058e31d2001c2b10006387a0d1ca9f089d000e0528cf5102a049c3c982b102520474378800302b619bc378881505ea1e4c18f86b7089e203c7b38a0b14461ecc3f588910b6a18cc42b88931711000e01b82f5003a046417481a30b6a0b6c31f8985130e3dec78f84c1138a000c09c42e985ea1b5c05b8a0b142615f426080070271068e01b835d0b6a06b440140a58562047409381190b7a052c0a6844b0f261bc470f81a3139626244078b31014a0bd477a82db11220d5c1ae8f0e814b0ac470f844b0de2049c3c985bd023a068c4e5898916623a1c16a84890b9a00142528ea9029a052c00e85a905d2056c33a86a7174a2e7c76285271e662ebc079878507fa0292174c1250252288422a8cd109c22c0a0d1c5cd0562001470f8ea908961bc4093814d029616f424b81250252047400e8119006e39ac5b08a2108aa33440d189fd13f6279c7348b031122228477a85a90c523b34389876d09d60a8402b8f3703423b4a0d1ce6b16c211543c981a30cd21a6c2f385e909c210a41ab8a1512ee3ca416d82dd05e204c43ee81a117e9068e22a8793044e08ac0bd81a30342037c17884e108520ba41ab87d889c322444508cf30c520ff63898ecc85d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e32a822e818f05ec0c2845b044d007e0c78601018e00144088497003e19d40ad85ef13a218c40a5819f052a083469081e10cea09443568212852b056c33a817f01d22b4c56586551c09094633a8d2100b207840ef80d90d5a10dc1608b9306a6231a106c15b0cea083414a8a5315aa295412880e918d23af214ac907120a23bc4768b931762053c0ef83e51709094633a8ad5175e2e9c07485290caa1a9c27e8ba0841b19d410686550d4e23c431a8251173a150456842518a6a1d5c56b4213975e08365698535174907662348c68833f052c300818f003e056c00280e50a1a2b420a5c601031e007c0ad8675000a031c387804d097e1c942e6814b022a095441d85a90d4e14345d2414b818e1804387804d097e037c0c7801f02b6125c40886750bde27444e18005033e00740a580dd057e045c0a284d109f61db42aa419f8c021c3c0268725097e063c00f815b033e09541a6811702a202cc7e181df0642292a0cfc6010e1e013439284bf01be063c00f815b092e204433a85ef13aa25c44e5898903b2067c0bf8213041a0f8c1f587ec833f02cc079819e83b32f0c0ef87930de215820cfc2311235064e22d822882471c4c267401f818e007c2254021839e314c799401f831e180438780c70042048c25f825b009a317c00f87450d361e6c3e5863f12ea0e9200fc6010e1e048c25f825b18be031c2e4804d031e007c40885f30b6618fc116845b06b2064a091c021003e063c063881108fe16642d487cb0f76048c1af819386421e4c08d82951f81048e3738f3b024e1834011817702460dac24484cd06dd048e0bb83750912214c38a4021803e063c300870f018e2044091883b0d6e095412d835106a617240108151039e07240c98f3b192632543d1852308fe206c319863f004608b4088807f06ea21ea0c9c811151500863c781271c2e0bd4190880f0346282c76a401f831e180424b81d1071e046c3c9801f05ea20d435b845502a200842c182268043204433488f10bce10a44e583571ed5007e3878601018e063c00f84bf009a17cc0ec401f818e07441c7818f000a067c24485cd003e05341a287bb0892049401086e703a21b440c98b1b003a1314389814504f2136c0138a351e66037406f82971d25064e1b3884d0851007e23f860103a2054418f838f0f26007c3348811092e179c4e5898904a1007e0e886e70c021c3c063868308aa0f141c7834510ee054418f819f0b9a12240c78005032a089c06f817b0342064c01383f105da11e43dd801f0c520d9c7a38993079e0a5c38882711f49007e26686cd003e133a266c023099a1b421f8c7930236173a1e2c63f0d36089a1c7c32d135d0d160c786010e1e031c0cf84890b9a0e3c178879302360d121c7c2f10236074440881d9045e1154478869b04460e3c18f8151085204940db8145024a1b9c273826510a6150a1c7c79305b20a567b38a2304a31bc43f7422f8b521a920ecc1d1032a08ac1a9883c833f162c063418f83b2063c712419583a2312a0c7c22f0e1e180437e81d9023a08cc0c78e53033e06540638005097e13541c7825704a2096c02685cd0b92317c2838503052a09ec1f883c50a6631b2281c8730a05141e2808623098e38ec011828b06ba09d41bb8a6c8a071b8c28387130a05141e37186290e22140e14587508887141c307850287e309ec14a83c518da31bc29a890518e10e3e300819509aa00a40ec8811092e0efc40f437180c2017c53d86290a0a1c42117c1950c0219d44088497045e00a426a838e845f0764712419583b21c3c3008443018e1734300804d07e219d40ec870f0dfa001408e82331d9e06547028371045e01621b8c11d1c76008c1ae8a47153203941b88eea88fb182c30b84fe888712fc71243f18e1e180437e81d90336047411943bf8ce60e3e2f38f6508e10c3e22d8e530451085613089bb061e08e20ecc601018e00143928123106a1c3c41d86b70dfa076412d8351049e09544088497023a17340a8814708f20e3c0e781d1042a066c07183c5077e23bc473828b08810f1614a84db04ee2bea1dfc50d11362d221c7c2b50cea179c4e589890de2086c0ef8115045f143411741d98e1e096c1a8824704aa1bf408e8309137217340a88ecf0cea381423c80e9022e2d0459c852716a223bc28681d8868b0d7416d89851e3e25544fc80f0856b381410b422f8cea03945a041d9839e077c33a81d900b203340748b1f161a0fc45aa41d985520362063c0050e1e1804117804d097e076424b82b519ea031c3b78c5f112609543c48dbb0cb222a430886a4818f1804387804d0a1a33b437b86c50d7a33d40ec88fd121223c448283451abe36ec5d68dbd0a4e1db43ad8d930e96333431a80c71bce30c410e83bf17f2348c1c9834d13750d16482890911fa013438787570eba226c6dc8d5d1756332c15280c7185e0efc0f98d1d043a0d3435b841317ee09841c9831107a10ad6334847d11fa23c44828da91b4a1d643b68df101be33b436287490e96134427d82710a9a26f47438ef11d2508be0ec86010e1e0f1425f825704b633b467a86bd0d8a048c41e88fd121223c44828525167e2e8c1178da71aae36a44208345040e0ad444d84431342257c3e58865071e33ba292c50d0a9218d42f48d5d1b762d345d58207113607547998a2100c214021e2c3c50a4a) (ReplayFast.packedGroup 6 0x2bc30e851f07c6124c3c786f11e0a00ac36d84690afa25341f28e2709390f9617b81811ef1025e08786870d3a1a843498669105a17f42d18e2d0b4e02bc015850907e2025c4de89c11d0e203c76e87f912a20804371887307ca0a84072851f017613a426481bb0ea2383402b89c487cb00ac100887307ca124c371802b0d8e12743e9818105da3de21f2c02b040221cc371847709261b1c3e982ed1ef205ec0c08ec303720c0408d8e6084031b642698476812f19a434986a10d3a043c2fe85a31c5a169c1f880af0a1200ac41686870a7a025c36c84d30eda0f945ff84770926037c10089b50ff21af436380f513e21f4c39682ed04e231847bc40978cd21a4c350869d021e17f42d18e2d0b4e0fc434380af0a7a01644168873012e21cc37180af0a1200ac41683e309261b1c3e982ed08da3de40fd81810272046c180446d8de2037c4a6895305aa18c40ef80d5052e1d8c2a3854108e1025e37180af0a12124c36280970e961d443b484d10aa1025e0dc818105021b8c02c80af0a1200ac1f184930d8a1b1c36486f70de61f4c1768f79129a254c260880f0c6211b43b483e909a2024404b84770046013c35981190f023942236c6f108d215442a9846d092a249229ec50901ca147c1f284e909921b8c43982a107d21d443b4827100ae09a47a68a050a4b1d8c281c6ef04190fc6057850901d2135411b83f107ca1544439876908fe0fa21f8c9bf170222c2100c76d09a619a442b88e9120614945d082071aa5043e10085a30d3a043c284850d079717f4004410f8d3a043c26986d90796125c35086930cd21db41f1889b07e233cc17f8a0313f616344ac83e50e5a037c07480e504e200cc02c851b09fe027a1f8c4d30db200ac23b89ab05aa150a087c3cb092e08042d385f3021e0c7c3fb812708a5043e3508201105a1b8c439869d016a1a1c34983f11e761e6c5dc83010866043c249851b0d8a049c62b875302aa126c069834905be008c42a801b053e23e464b43f190e620b467a86e30b4e046c3c984c50fa60bb41f844c58d8e08321fcce91132a0fe21e5c2010796169a1f8c2d9130a27a45b443cb87c6226c10083cb10e600ac34e86a10cd217f42f983f116d227f43fc847109a211fc62c83e90866242c47a8d4e88ff1b1424943f189aa0dac3aa847087971a7433484d3128207621b5c0e909aa1532107c3a90e950806100836b08fd08061f886690d421a742fe820106d60f2c2818a0312de0f8c26281810b8a2f8468880e9041e06ec62b45038b4a11a436d8d0b07c50fc633486a10d3a17f4100836b0a7a0f2c36b83e30f1e1bc444d8ef313f625642e284930d7a140c42b83f117b611a47e143cb87961e442ab80130b4a1b6c5ed83e2898b389c1f884c48aaf250c1f1450780661b5c394872d10c209c4767809a87970bd408d83cb0a0e26144c389e90a8625bc26085491a2200ac09c454981d2397a1e5c29f0795150e1f183ed913633ca1e5c3cb023606ec1f68e91132a0d7c2a183f711360f8a2a1c31f06423d121e5c11b05ea1e441af83cb0d9e0b6a29ec36b0bfa1a74350810f054602f44db893c821f34bc09385c5021e054a1fac25b02290f862d286db00523a0a1e5c3f507f60c7c1908891104a2a421b5c5fd06d61a72100c5fd0d3a08041b5c5090a1a0022100c6a108661a741b588571c4e1b5c1e5820107c214f4269802b08ee1fe44f88e0e8a7b21b42fe86870d2600dc0a284830d86164c5cb862900ba008a1f0c4d10d4210cc1b58e2710ae0f821f5c76d0e521cf42a843e18dae1a743b6872907c627b4378889b05aa1d7a100c3cb0d4210cc1b58e2711d617f434e86930cd21bb410084c309fe1692100c4331d9e00cc42b85a509a60f84100852487c310cc5f883eb07c22eec5f187a9076e3dea1e5c6a108660dac71388eb10ae17f4343869d0d26150c29e84db01d210cc21880270a92155c2c185cf0192032c5db83cb04f238bc1ef8c048b9f136c5718b3d07720f2c1f0827915ed160e07481bd02262bc467e816915c5155e074800902262cd22a4c0e90a0a189426180650012044c57245438d4210cc1b58e2710ae05fc29ec5a50d3a1a8407486690a4b383c39e83e48a0f0d7c267c79105ea133608d82da86d71a842fe869d0cd20dac1f8805907c61bc444d84c51de627f43fc8f290b8a124c36484cd099e1b5c7e184d31bf1140e3b68e0f1f321ca2267c78f06be0c8417a82d6899b00cc29044c587c61e3c5ee8d1089131d243a8876904e20a7c7aa43f181d20f8c44d83f108fe280c4fd858d126e39a42e284930d7a1b1424487690aa2134426a87d50ea2009401d82711eb9122614f86bd0d8a23cc3a5447f96d20f8a1f8c76d09b6155c2a843e387ae33d21b5c6a10d3a19a407282a3017a3b744de836b07c61db426d855087c7044c15181bd01ca02d408780f715dd0dae34e86a1054602f47ad8a051dba26f4072866907c61db41f287650aa21f344488f99104a0f5c1b543e38d0e1a7405a8ddf07c50f963b684d30aa10f8e34e86a1054602f47ad8a0508661a1c05a81b90a3e11042648769120a23d43a887650d7a1b0444d83d710090dae35e86c110090d166f88748852b20246868d090fb6340a128c4970db6194c45d8213805611d2106c5c519d9078616280f309b611020cfc4550c05063e0158ddb08e1)) (q (ReplayFast.packedGroup 6 0x1bc4454861f0c46189c421878108821b6c3c78d32836b06d40b883d712c106d63d5869f054200ec21c817102f203fc21084230836323464b835d0bfe38b46548ca30fbe3d220d9c69f007610e40b8817901fe06c43488685164e17fc5678b29117a23245968b2b1086220c45485a703022b7c19c8f4502d23e9a0bcc5790ace02ba07fc03b0d3e1eac0b881b10bde03fc2068411036606d47b986910542081436386cb0d8205e43ca8dd711260d7464f42058f5606cc150803b0d3e05c40d885ef01fe103420881b51ee608144498c9f06ba158a102c40908220f5c4048eb710521af436284670e9906d60da820507860f0405080e10542028456c8af500de2c22102c44103720a840708b13116e2c520dac1b5088206e415080e1161d06d61e183c10142038459d8aeb00de2c020d9c7ab054200ec3b5817101fe1024208840d03621a7c5878cd911262dd40fd8bcd07ae20244108205110e0f0a0bcc6c10e921d344228883078103fe07f82bd0f560aac097c23d041903fe0b881b10f561a7c01d82a101fe1dac5878c0f03e22dd207fc7ab054204bc0b885ef03621a7c01d81790366102c2bb8b15193e0384196835d01fd06ce2e2815682f305c42f781b10f561a4434f803b06ae10044fc8e87131605e41d4806682f31b8c0bc83e908821b2c233834f10621f4a0bcc3570862215c4378179036a0e8413a80a102de06cc1bb8b6a836b05ec0c180a082f310c413883a10302169a097c7ab054205c42f781b10f561a44342869f007606d431386210c4a05e421780e10fc20814097869c840b21643b58cd682f30494313888307860eb41e083bd02f2028400b80e1040a05fc56c41b580761a7c34887ab02e206c419585ef036a21643b58b0f19ae0cbc44383c0836b1eac34f803b0d2205c40d8832b0bde06d4220842f01c207c40dc885b16ed10be0b881b100762c3c58988c9116e2c4458a85fb0816055a0dac1710bde1eac348869f007610bc1e08565036a03840c18ad88bdf15ac2ac80ae885f1eac34f803b0d2205c40d8832b065e2bd4584842f11060f0c56c806f014110be4218849162a10bc2bbc89306710cbe3d5869f0d22038405083c30366160a195caef01c2303c3b584f50656159405083c31106210c4248711108a30542178c0918ca0d7419745658372220c233884310920d2c217432b9826110442d81b8836315dc2b280ae82e31eac34886850d3e00ec15181bd02e20cac06088af109e187c31186270f3a210c0d887d508c217bc6048c1310b21fbc57780e106be1a743fbc5b91e011fbe2bc856701691f560d881bd086e0a8c3fb432b865600ec34f87ab0ffa17bc34287ef036205a444b84370fa91ff63d586850d3e00ec3f781b102d2225c1518bd106562c540fd8b78865715e42b38d2e82e300ec44b869f086e1eac15186851c5a169c19587ef036205a40b887fd0bde2de45e881fb02622c5464582c9069e11923fec2a319561f5468b823b02a90cae71685ff0f561a7c0de803b086e0a8c34280c1115e189c42181b106561fde07b8c0a865706f415185ef1822304c4648157181e0cac16584648fdf06f444b84370546308460a85ef8bde0af412382ae8fbb15ac2ac80088fab2e6459681fb17cd1eee1de83ad0c191ede42788ae8f5b210c45747ab8bfa1ea628b80088f031b8c314887f0e221d223afc49700111d7606f85508eb318d428245978b2e3c02376c6570dd911360ea844d04451d5e0788fd88eab0bcc726475390b21cf636b87b687f30c8444a83f91f811c564418d6c843b1b0c011409f9ef6087404f46ed8c661aaa36fc78f13e5180e01586028d9f15e42b382fe883f107c21181568d430cb43fe43e187c2169a34ec5fd1a211a4e0e686288d0f136c3ea46179e9e28f2301c6db08e917be15e8464839b0d940e6450f8db61eda235c11b05b20b74178835707e33b0c21543198dae3cd2173c17f004e2e2a087c1df180d025e18f81588077043c1f88e1f015e1a7434382e70a3e077c71689e307c61a8434980970b4a00ec0c082f70ea6054c0ab81b302520c9c31483190bfe22845ec8bd70fb62f52173c6a10d261a74087809707e2169401d818105ee387c05786250a36130c0d980e5041a1af42418019006e00f4229811305ce2b6a01dc69d0d0e043c04b83f10b4a387c05786a108d6083435e848b0076147c28784d113c60bd408d854302fe009c02a8329126a3f8a2a1c0371e4e049409482648a1f043c34386930906164c40586288077043c1f88e1f015e083424586f50d7a1314349869d012e169435086250a36130c07284830bfe009401b803b00ca044c5768ae70fbe1b7c746446b821e0fc470f81a508d50fc604b810f0d3a1a8423486db07e2150c24a892f0bd217bc287835d07c600cc37889570a8e25dc4fc450f8a1e1bc464880e50a1a160c39b45ef81d213540148055030601ca2f4c78f0f22143e1eb850e8b0706ec2c145cf8b8a054a2c1c5c5180d150e08783f1012e1a742a186a08aaf1e441b14547823a3c9c10645438db611a4733811d0f2208342e286ef02a606ec3d581de8a7b143439b43f1812e1a7401583f1040226ac236816a87cb0f9424a894c87cb00ac36d83e51c4e12544d58477093a083224ac3e308db1b6c2348a1687e300ac04b86db08d2043c343869d0d421a4c2fe8e2d0b72) (q (ReplayFast.packedGroup 6 0x95412c883a850319d40178bfb022e126426a82c505921e841028d7118d6140413a864310ea07c6189887a83970014284811d02d619d40f881cb004600cc0178bfb01d2135424c8b331ae2360c3d081170986140440b82cd059221d448b41cb8cea05ac00281f1023a005c26582811b06126417480e516a6044c03f808100b6344463f8d970906072c13b87270d7a1b842cd85ab059a3714676878b10da197431442e9901a13640748b528503005c002811d02d619d440b88150b5e0a0440684d901d22cca140c4cb000a0394599811300fe02046b883a310e61b8c28f87510cba0ba20f8cac7155220542d741cb9c4a344440a8c7f1b2e1c846df41b58052311a0d9cf9302a906463d1860c825b38843408e7681ff04843cd83070c1902c670f8d10813f142405840998de2226c15187668127015c58e403b807603fc04f81b300b207c41f181b50a12195c19c869501e20d2418a89fb1cd20264553819104e20a046f981d501aa0a5c133835d1e76146c0498a09004604b43c087890de60832049c1f103660ce404f80f1069202645538191007603fc1f181b50a120c544fd8e6904e201646f981d501aa0a5c133835d0f360c5c00c809311fe0baa0c8c1b30672027c07880990142064407f81f1007606d400283490d2a195c28d8e2d0b2a24a41bb8780813300ec07f81b307c606d42848349062a0b5451d89fb1cd207c4371809f000a0ce43ab80f10cae224c3b7866909d238b42ca84930d8a1bdc379809906ee1d2c42b887f11c6072c0c8843104450dde02c81cf06f902660788271013206e44338df308990d260d9809f067203c434a81f1007606d400285a30a120f8c07f876f07460c640c489fb0a36256427f8e0f0e5a2174138862e867300ec07f86ed03690cbe1ae8377152d07c671681b3007603fc3b7866907c60cbc34e86d710b207c2197c3e3007606cc07f876f0cd20cbc36d84690f1e204c44986f103e2215c42d8859037211b45058a3b0f6a23941768431086e21ec1e7817b1d9e11441b141f18f1e204c30b81f0865f00ec04f83e31026224c3788206865711b44d54207840e30e214ac70d0f1106ce1f1803b013e17f4004865701fe06cc31986ab1c5a16942d186f11126204c103c78f039e055c62b831f0c6d06ce716809f0bfa002428d83e301fe260426a86570a1206cc01d876f0cd2124c35e86c50de60c5450189fb05aa16344ac8a3b0aa203a434a82070f0e1e24163829f0ea2075442b837d03e2017c4378348840f224c26a876f1b3a22a44218f1109be0fa2102c4d50ede3cf42a541fd82363f2a0fbc54b00da154a0f8c893102623720d9c055036609a413a827904e209bc04f803b01fe1dbc1f186f111261d844fe8a0313f60b544f3858d147606d432b800503e237c42d188930de20d5c3b786690f1e204c7a187eb11ba23942de831f07b6215c218849307a61b1437986390e961e2435582a503aa10920f8c0050a120f8c378803b01fe1dbc334846909aa15440748695046e07c436d878f1d2907c637188710f4e1d420dac09f079506ce04f8f4d140a06cc28483ca836700ec07f831507c5027e07f803b0a1a027c1508057036609a47a68a05036906ce04f81b31be217f40f884d10bfe03fc2d182a1007609c405a865703623ad43118713112622a4409874d02f2336a0f8c09f03661a7407f80e30a1a00ec3b786690aa226f416a81b5862a3ad20d9c057054203fc28681b301c6136c13c867f000300047b441b38bfa03fc44780570542027c01d876f0b460c6442c8a3704e206cc06f80e50342028426884e70e5206c44f682d50d7106ce01d80ff0bfa0c6404f85a310b2143433483eb1f3238b476841b18cae147a0ccc4d30a1a32e45bd8cc0813f027c2fe80ff111e0a8436c84690a1a00ec3b78ce702d61b1c37781890e9e296c4fd8e8d024e1e3c7348b6c813f03fc2fe850d00761dbc33480b50cae147c30786ab013e038c26a8551137a0b540d8409f8542015c0d9826904e227e401d85fd01fe02d432b851f0c1e1aac26584c309921874311809f006606642dc8c58833309c4150819906ba0dfc0bc85b90dc6375c37f86f50c9e224c4548caa836700ec2fe80ff016a195c28f860f0d5614347a68a050363229c18a8f5083331d3422088830dc505e6160878904960aaa0b8c76f1b62277c66340ff895205c40bc85ef03621eac34886850d3e02bc0d980ff036a07ec0f881f703721104050874d0ef2066438985c083f71af410641f7815e07c40dc847f0e9907c6284805301c200a40f8874d04e20054150817f04d225ec2c185f883e31b1410641b581fe05c42f781b10f561a7c2d286e51be203840bf8027002a1e9c3a640ff836600ec3b5817102f203fc0d887ab0d3e00ec2ff8e2d036a07c45248ad516ae07cc0fe88c1119a2bcc5758b5b16b2108420d83c916422c9417182d3163107c610381f705422d9c5ba8bb3084623045da41b5964e2e540f882a1183e329c211841d1ace224c40441b382e205e407f81b10d221a7c01d8439036606d43b5885d1aca221c4458627172a07ec5f28fa70b4d06d60da820502e217fc7168796840b06d43d5869f03660a8401d843902e205e407f8893195617fc7168b991ad6357c0f887df1842107414a41b58d3e1eac0d980e10d3a11a40b885ef03621a44342803b036a) (ReplayFast.packedGroup 6 0x11b439241678eda3c420b1c76d1e22058c1a482c104aa093416589eb1c1e218442b84d308d2001400184970eda059c2838c69135626b474389bf0a9e036436b876d0e5a09c407281a11d4e0f4c18d899c82cf01641f18ce10de23a5c4fd41638dae134c3b6872d04e2383c42f886110ae1dc400280031686362c221816301ca068422d8bf31d4e0f4c6ac81670a0e063470c84c7125a13fc4d0826b0481059e2db86010076245a0b1c0050eda134c6c5844308d2000c24b805901b2141c14b8c6913560b5478b87630dde33b2052c03b105a36ac19b8209174d020642b803b1b560204045867911a611246ac408b807620b41e0408190ae00ec1c8838710ba35646a1882d07aa2432001c0810a1a037c24b876d0006153c4de82d500fb3384392400381021434002837f0eda0a8466082bf055608ec1bb823d19da16f400f8daf0682013408a811101ee2aec26884d309ae000c70f80370046029403f807d1ab231e45f9827304ee10ec4d3892b0316058c0e88c2a8103059c26880df092e1db414c80f1010227f450187f90b1a155433a83ca8103020414f876d0f9a1c92040c16705320244078808f01160204268837f0eda0f244de89bf101e25641fa827714ea2f04396872f004606041cc86b30712046416d812087eb0a641e489bd05aa26fc4ac800502ce0244047808109a20dfc3b681df0e4a037437882971f021d84761889107e2243c1e9801f08261f9c1bb43f190ae3d8c43b43cb9c3e11a41decc6907790f2614c80f102ce13441bf80df092e1db42aa86690cea19e470f83bd08d21b6463489ab0ff212544f8882d1c1e1cb442b827707833b0c48b43a1902215821bfc2cd06910b1628480dc85330dc40b341f38f8e153a0b3c76d03e6136c0b382c5059a0dfa0f9c49701e603c41a4829903e60e8433a83e3077a00ac4b48bd2877b00cc2a343a18eda134c23480df092e15546ca89c100761fe4634816883e70a64079834900b203c43b68003006e008c3648e1f19da19d40f98ac4853303cc1a480590eda0a642698037028a008c14f823105522a1a1a1c037028a008a14cc16b0eda03cc1a48ab3092e0e8414b82990f9a0ddc4fe83210ff232446348fc2853303cc1ec423582b604220b3c0df0eda136c13c8167052e3a4c01480271dda1b5c712416789b60d243b6804d022e09e463880051b16142c65c83bd03aa309414c8291051e112411a8d5319d60d0c21d899f1efa07140b381631a7e0ed45f743bd8eda0e8614f8cb886ff09e463843778eda0ddc16282cd18a20dfc13c80f286ff14340028d1886ef01343b68349000a34642868377022e0dfc335808f08fa2f7c1cd8d2503fe2e1a1cdc95d00750dfe02c8a951c3e00dc33a80231a4a051431a808f05021abc5ef86590caa196c2e58d311a3a30643ed81ed1a5a242468343778eda03e4078834909b6344c1b8c44308f10d2638687848467143411943478dc60c04547433988f2362a18bc4d50db21db413d872c86133a842bd82fe85c7213c455428d96aa236c5ad42818d4e00ea135c6110c260de2119c2a301763b1c3b241f38caa23da0e5c01f0b7a044c08e8de311ed069e387867082d304740898de511ed044e0b481a70226013408b825902d6021425f82c9058a0b3415f8675046607cc61f81cb199d07ce14f81df0eb6358461981f3175d08ce63b8dab039709e413a876f1c4e245c1748e24834f05a40268675034e045415f80850a1a0a8465f41a7846604744068f2702d2013433a81cb02d633b425f85bd1c4a007c40a8ac682d308cc08e867502d203940748f2700b2203444e808502d633b4690814f03be0c845494169823a19d452381a7046605a401141a7810a0bfa0b4c67504d600145a081690a1a135403081a7167109ae08e808502d609ac7128675102a2d4c00f86b71dc908ce37e81cb82d60214135867504b2097c25287090e1a1c0c3878ced0b9a17240e580e9022e13545a98b411672205c40a850d08860d1c43989170c760dc428080d90c4622cc20741cb82d60214135870f0e1a097c12c811d0cea00cc0e58169022a203455c8ac7158a20542938aad011e02445398a5d028e0c4c3e7839b1591072e072880d157214d456241698066021408e86751682291c286880c810b047433a8005010a096412f8309155205a4019880d01ca0454599416981d2045c5994085839600140b58675010a03a40b4801717f60a0424c8b3282d303a408e8675046616bc174883b04b60d441a68117028e054452381690046132c03180ce846703a45548b3302261362042c1cb000a04740b586750066021424c8aa9004620340728b3300fa08cc17483f510750216019811d0cea389468882e91076093c1a88353028e3b3c13b8861051a02146248a73190210cc179888d10920b8a184c49917f605ac0e585af05d220d4002867504be094c370870b0de6120c1848281022e0202184cced0cba2fec00284830c76166c261811d061203a42828a470046147c08f80cf01a21c444358b0d0da21d2c14f885110960a2c1f8430999da19745fd80050906130c08e8d110a3e0c5c40642818396001408e816b0cea0a0401980230d862aa42d7849909063444047809114e609dc184883b0e160c5e3b68ac48503072c0028509023a05ac33a81130a360a040118aa90b5e0ba4715811685d3)))) (q (q (ReplayFast.packedGroup 6 0x17a43c9830106c60f3a09fc0030012011c06280eb0196032406f85030a121db40b380d913fa280c18c80f10ff216342a8813f12ae058c1f187931bf232420b1c5a30f223f0a09fca65150207bc0478a56808f000c28180090a121db4023829701a203ac06c831902ce27ec73489590e5a09dc1f1851d027e058c2d184051d2e00441378fc3041a0d7c0d28542827f000c004851b0eda142406c831902ce27ec4ac872d04ee09c44fe87f9027e009423b416780060024284876d0a49036613c805504d23a1c7a689ed140a2462023c319008d0336378889b1e59011e0018009008e03543b680eb01b203341f185090e5a09e42d1878f03be2f6c00989431f85058e2d186d70e5a09c413c814b806e09f2066c76d0db23c44396827104ee000c004804707c6146c06689ab027e0094100413f813609f40d684fe81b3011c06c80d481d7134426d84d31f3200dc251821c819b0b5400180090a12033206cc9ed05aa000c004850907c603365b481de808f000c00485090eda0144067805909b609e402380810e5a01f41f140818dae168a03ec27909b627b44fa82d51d0e24dc0c48cf316d209b4448835708563b0c5de8454808f016413c84db0006002406780510a1200ec3b680291e2227b44fa82d51d0e24dc134807500f20a7c1f180e902f6062474540038eda000c002807d1c3e020428680cd0ff227c406c807d1c3e03343fc89f11c1e215c36c84d30eda1cb44d582d507c61bc4023829703161f347c0827701150336040850d00fa387c23484971c420ef2040c07d1c3e134c36c849712f201f470f80810db2134c3b682770e59020603e8e1f019a020470740cd80fa387c26986d902cd020603e8e1f09a61b6400280030eda1cb404083490596062c06680d981b23c4402c40cd80fa387c0028003092e1db445f80cd01ca04fa066c03b014b0684116408180fa00ec023800500061db45a18dab0102029444b88cb1b6236bc060882080fb011c00284970eda01f4066850d01c603940758abd02961b6426981630332059c707872d10ae09c407b827700ae11240d08ea707a60c4c37c868118d1059e24b897882c70a84066414b88f2058c03e80cd01c600dc07580e50a1a011c00280030eda362c29f8dab054227946608f4d01ee0aac50286f704763384676814b1e49058e03e80cd01c603ac072850d000a000c3b684790542330415d8a3918f1051602b82a104d213ac13881a1013503ae066850d000a27ac0c580eb054211e465a40eb86920b1c03e80cd01c6062c072850d000a000c26880a103420a8413b8c3c819b01f40028003019a0d240c582c701b2016403084db0fc609e414f8c3b187a1d642998c3e819b01f4002876d019a14fc33a85331b1611e42218fc4819b0014001876d01d636ac0a284db1b1603343ac84c71e65051600280031a42016406684d3028903ae3b680eb02c62ebc0ad816882c701f407585290eda36540e7800500061db46908f3301b603a403082790a0a31f432182bb051e08a4148824305521122075c07d0a52142c02380050006125c3b680cd1a423ccc06d80e901d6014400e8061052e09e4134897712f61fe449b8e210eb238946128c71004e0aec14780790522090c188817d055233ac0e28f7108920bbc4b38d53134e10ea066c07d0006125c3b6865b056a033436c816300b2078c04ec0a1013a09c465d8ac10e59058e36c876d088638845f787f900d2363a066c65b00fa011c00280030eda033406c805900c208bc07487e30d360a7c2828cb8819b03344a781458cb60ad401b888880fb0014001876d02c6059c286807d16a2063479980d904d6136c269814484d72d44002818d1e66196c59d81e38736073a0c6c05900c2136c3ac8b3a80fb0014001834903160b1c06d80d900b2136c03e827903aa078c57d839b15fd059e0b1800500061db45a18b4113d61e1c1a488e9058e2d1c57e872708f22cd20b1c00500061db40b1850d02cd058e33a80051f8a19d400280030eda058c0c5807d1e19058e26d8371167501f6001834903160b1c13c829f15e9011e0028003092e1db436b81631c3e01f426d818d04d61e1c1a482cb03160b1c06d80d900a209e4396804713da27d4743858d04da09a41ee87e303aa19d42aa426b80fa136c0b180030eda09ac23c8b3a84d701f413c807d04d614cc0c684db02c6387c36b876d0e5a27b44f882d512a2273c507831b004e0a642de8a2b19ea37b44f14299892e0a6218dc6d700fa136c3b6872d13e2273c074826b0a6606340b18e1f092e09cc14cc5e7102a1c92139c5bd187109ae03e84db02c600143b68339031a01f400280030692062c1638279187a2bf414f87e2831b01f400280030eda143407181679686062c09fc2a1161501f60b18005000604fc02c850d054201f41a4818b058e2c2c61e80e504ee068423c80a080fb058c23c813f00b21434002876d00062d0c0728163006e27947a68a0500f904fe0b180371c3e0014001876d02ce348406c818b031a051423c813f1562374a0a2c03709a214a40a28a491ba506360028167000603640c58163006e1db455d802308f205120c5c2c10691059e0b180050a1a059c2868037000a1db42688145011a2aec011416788f21db40468d8a82c71b5c24b84d312f2134c2348003092e1db40b1850d02ce01642838c691356) (ReplayFast.packedGroup 6 0x46c4cb80be83c71e4c378811b017e1424023876d0dae205417a80b71416284416a880f1e461d8c16d82630e590096022890511ea000c0be80bf0a36011c79d816b004a078c3ac8059006e258a0f1c8151b42148c44d89e2804b011447a890511d2242c0b580bf0a3a0a04001817d0dce1e6c5dc830103c6009401b848104f606140e781ef043b0d5c71741ef8ac6226c6138d5507be35020f1c6e7017e146c00184830eb23f0a0c5c16b015602fc28e80b90736146c3ac863509fe1bc405580f100b2000c0be8045017e14243b681cf01aa0a5c3b189fb12b206647e1811b0de20a5c3b189fd0f26073c078894308aa062a0ccc5071c49062e794811b027a1cca05cc00302fa011405f851d008e1db46b984990c6602e414086e7090605ac0188019039e05445d085e51b3223c44158d9d113610fa0bec4db00b203aa05cc0bf0a3a18cc14080470eda2acc05c816b0de21e3c74b8815039e047450c8560817316d4291858f0c59011605f851d008e0f9c02386730f0e02fc28e80030eda2b146c08499017205f40c5816b008a227a0c5c6e703161e54368417d808e19cc3b687870006360424c80bf10b205f431e8dc08317227c33d88a9109620d437386d0817319cc24580b882fb2b1440c88591b7e370441a8885110e33d437a87fb0f3a212442387ff1b861b4444b86e1107e111478a80d3084d040632b8723036102e66da85db175d02ae0cc80bf00061db405c810102fa03940e8818b03c6147c26184cb01d632e40558c24831705ac37880bf0a12011c001876d0ce6062450189fb0b1a07642a58aab1d2e0e8a0bec16b017e142402380030eda05f433988930312205c50182d50b1a28ec2a888dd10b20e8a0bec0bf00061db40be851f0986132c07589d882fb05ac05f80470eda197433086630cae38343c9818b1d2239a40be8675010a36d46e187e708d5040605c8199017e000c08081ef043a147c32e8ced0de61e1416682a1160d087608080bf0006130c26580eb054232b20f7c199017204043c380bf000603940e881e30a3e130c26580eb195a02ac61141e38332039406f80bf0cae0652080c787017e011c24c810101be038c07281e303a211540d8822a8203011c24c878702d602fc080818b1cd2078c0d8851f0cba198467686f302fa1e1433a808502b63d4a0f1c0bf0986132c046417d88aa074450a842a820305ac37880bf0a12011c3b684db020227ec4df8a1919e6154444885df0cea174c0e88455085a0c7c27c832c817314bc0b586f10eda02fc28482970ec6280c2c689fb0332011c00180b915563a5c1d1854b0a9e3ba4334867501be065205cc16b0de21db405f8509052e1d8c4fd819903b202fc28486f10eda0a5c3b18a031cfe02ec0dd89fb1cd21634023800300ae13ac04a82ab0172111c15f800d1d2e0e8c2a886690cea05f20ecc047093239a405f80df01c6039401b81d109d627940d08449098606c4114419981ee059e05f876d02ce06641518cd9027e05aa0e2cced0d92300c011416782ce063637786f10319059e0b38199913605aa0c6c44b19d9059e15180bf0f0e011c00181670b7a33d409f8cb30bb2174c66d890519a5059e0b582a30eda02fc284876313fa279c02380031dea0e8c09f8ccd197a19746ef413f8cc222cc311851e817f011c001876d015e0024151850d017e226c09f80f71982331c3c388f511de32fc2ef8cc2827f000c004850d015e0a8c3b68d7d195e0b04157824b0f09036624c81d8817f000c68d4047808e0f8a04ac76d09b60362044c6610cc610aa023c1670de2022409f80470a1a00ec3b680570542338450189fb1cfe39a468f85a31d2e004c0068007017e02540dd80df01ca11240bec1a10451059e37880470a1a00ec001876d0546026444d89fb1cd203dc4c78a9d1d2e17145468a890c0a03044774089800634bc09f8167041a1b1c0c68e8d011205f20c6c16b0de2059c01584d30db211a47d88c4682fb00ac26986d9188d059e02386d908d204fc0b3817c831727ec670417d8a1a05ac2e28a431cce1bc407285830f261cda0b3c03b000602244d5816b041a171407686f7180e18141a6849b07c20cf444e416394e227f209fc0470006223a044c04705461434001876d05aa3b743e688a7017a0f5c71b408189b61db47d88f12808f022402a82790006002402380c501d6032c06485090eda0f8c03e8f1101021cb2044c13f053e000c0048047018a03ac06480df0a1200ec3b6831901e603c40b1808908d2168c0b3818b011e05f453481ef14c1062e234876d011a2aca0b3c0df155e299c1f5808f10c2297c76181ed1541058e00180090a121db433c8551137a0b540c483e28113058c02380f300060c6409f829f0012032c06485030a1227b416a857d1de622440448ec302ce10ac2ab88768113011c0018009018a03ac09f829f0316140c28489ed05aa3bcc13b818d033212541f1851d0a3620b443a88690f261f5c77d84ff1e7631cc0448022831b06340ccc5e90b4506364f6849507c620b43eb8c870122367a0c5c0030a06002428489ed05aa3bcc44880f30076215c0b38ec310c220b4486817d8f0a1bfc1064163808e03cc0018319027e0a7c00480c501d6140c284876d0e5a1ca4138827710ae3b0c0b38891114633cc4fe816312ad059e01d8911122620cc3c241639d86)) (q (ReplayFast.packedGroup 6 0xb041468b2c811f334c58a82cd0592336446d8caa811b096412a883f10322d7415f8cda810311041dc80a080fb15642b580b480a3213c7e84047988601a45e8404589ea00962c480050b09000e0228669000601f405f85090eda05ac3788051052e1d8c50189fb0b1a154401280f703b1009605f804502d60144012824504961e140238003093208c428d80b9054e1d647e181ef1169014602280470006126401286f719da09141258785046202fc11f814d066a059c28d80b90eb202ca022c76d008e02fc012824504961e1437b8ced00fa000c12482310cba0114028851b093216f431d84810a0a0164011816b1f8622d40a68641054e08fa028cd950bc22e82022c4990a3e130c2658d950a8a2cec08887d90f7d000e03e80bf004a1bdc676865d048a092c3c2804700061db46b980511dce011203ec0bf004a1bdc676865d000603ac6ee817c80a302fc012824504961e14001876d1ae6130c5128025048a092c3c280030eda35cc03e80bf0dee33b432e84c30a3e01447e1407d97fe02fa028c0bf004a1bdc676865d048a092c3c280030eda35cc261851f00b214240288669073618d42a580f109fe26f44df82d5101e25640cc816b039e07bc22a809a80a302fc01286f719da1974122824b0f0a000c3b68d730986147c0238d810cea03c4012823102d622d40f78194808b011c001876d0f0e19cc6c04025817e011c0558045004a014403e808d0102034c0488ec3011e116a048c0bf01a6011c0ef808f017e0324052408f8cea056c14f8b7281030144023800301560094040808d00b201f40be8045017e1474284876d012a037c06580f10cea056c2a88109137a27044df89c7011e024416a880f12a225644b883f1019e21ec1e982ed026e036414f8f4706ca0d8c132809b0b8e33d206ccc0d03da3292067c04702b619d405f850908623b0c1088b7302d60fcc679409580a2011c0558025011a016403e804501aa025433a80cf1d86116415440cf812a056c47640958342064a046c07d00a20094055808d008a05ec0bf845b017e011c04a80c90ba90256022817f018d0236028807d015600940228047011a025433a809c812b023405f851b000605f404a80e9008a027622d815e813702fc284876d0de21e4c67987631122226c14b84e108d5025659c89b115d10236001817d017e14243b680df011a02742a8408d81be000c0be808d12a624d404d408d800605f406f80bf011a046c0138509008e1db404a854f013b26fc5c0809b84f201da04ac5e1026902363b6827900ee24cc49c895113ee023439686d70601023601380bf0a12011c3b68077125e24e474389c713ee39dc2a7872d0bc21b5c09a879b0232183203ec05100fa061413d802701560094040800302fa02fc28d808d012a0bdc3738ed90032087448f4095830a09ec013800302fa025404d8953126a313a04dc0bf0a12026c7bc4095804e27f45018951126e398a046c185004e046c178813b1172253203ec05101560094040800302fa011405f8509008e1db40b58fc305e201f40468095039e07bc74540958cea056c2af408d81be03c433a815b0302154409b8951138101f602c800302fa011c3b6807d01e2023c33a808d1b2901f67e182f102361e4c02c80bf0a1209dc4a1835d03be0b6c06a8985052e07aa028c02500a2011c04280be80a3025405580250102000c71286d717f605f43b688610e52027476d89ed1d0e02fc2848e3b00a2033c068807d1419027605580250102000c71286d70eda05f4430872913e2283c02380591922382c3c887b1102a05aa04ac0ab004a02040018e2502fa011405f85090eda025404e80f10a0e0c3c4f6816b03aa0b541f6409d817e011404a808100062fec28d8ed90d86148204ac0c5019e0c3a040c00302fa02fc28480470eda1b6424c809519be26b43fc89bf13e2152c2a78e0f0e5a19d4430809d01022404729806917d1027602380bf0a12000c0be876d0932025466f89ad137e152c33a80450ff227c4707886108b6153c06f81870f85025602384990db2000c0be80bf0a121db404a80d9135a26fc2a780df027a01640c38bff0139061e09e800302fa011c24c876d017e142406c89ad137e152c33a86d90ff227c456e872c827b011c3b68f8d01b1026e1f6816a812b011c24c86d9000605f4022876d010235c433a89011c4225243fc885713e21cb418b827108b6394c0f840818db211a4001817d017e146c3b684ff0886190c02c80331922020404d82710e5a27b40b586f11f6102062218047017e02140784025800602ac0be80bf0a12011c3b68669004a1b6424c8eab0a9500963198003015605f405f851b0a3a14243b6802517f6389436b8081192238ec02880cf01a2025413c859b053e1cb403e8efe8103000c0128e250dae2fec05f80ab0a3a0a04022818b121624140be851b008e1db40b586f1102a020402c80f10336141c04d89ed04e23a1c7d880111546298c0c3826c81031bc42828ab501010096055818b02d6009405f851d05020114485890511ea19a4001817d0a36011c378879303c61b9c09e85050906005c0cf889b0c8235dc2ec8da0833f000c0be80bf0a121db40ea87bd01aa10b406f831f0aa211ac79489c0827b1e4c378811b008a02fc284876d00b203c40f781d501aa0a5c3b189fd1e5204f40d0819e83df) (q (ReplayFast.packedGroup 6 0x26e046803f00061e2444b82a304961b7437982af197a29fc33080c102c21b443ce88ae811b1dbc04d80bf011a036414480eb1b1605ac44b813f1b3903ae06c876f013602fc29b8897008a361a06cc76f0a1a0a8c07b80051981026e01d83e70cb2195c04d40bf817e1dbc2868daa817f1dbc05f40d39be201260888049009a120a05fc16b112a04fc6e140b3875a083a055ccff075a3412046c08d0156130c01f88970ede0a8c28f866101723364339812f055d0236059809b0ede1434060808d1b5502e644b876f1b8502ce075809b912e1dbc2868db0812b20dc2d3408f85da1334180408d8ce60f8a043c17b0342394c02a80271f5901b627981ad014101460908e190c1900fe0228897007e1dac0288087057e0af415d82c11b3a2d6c6428d6700da0194050408780a2225c01f80030ed6023404780870142019404a82a319b20b2c655409580b237fa047c897007e1dac163829f19b1021e043803f0ed6000c44b808d053e310c0368b14811b03f416682a319b1021e0288897053e32f203ec2b900da2cb2032c437086a0682028c29f112e00fc001876b00a2336416585710ada156c6558cd311b2234c66d8cdd1a5e096412a883f0f89014644b803f00061dac15f82bd05760b045ad8c851ace10dc02887dd0ad6156403e8db100ca02b461a40658ab215ac17f803b042e2ff45da80690bb613bc2f98dba80a3225c15e803f0ed60b046b38435086e0aec642827901ee06847ef403f848a225c14f803f0ede0114028808700ca0afc15e82c101ee248c21b81d7186a0f7c28e876f053e172c69088990f99019644b829f007e0114028876f04b209541228cd90c9e1d044918cdd11a623346698cdb007620f40b54051808a019401f876f053e225c12c8245011a310c66c8cbd0c9e0b340a6892300a22c52046c04500ca00fc3b78897048a0afc15e82c116b6248c6ce8c85086e10d40368aa6810f09643b7808702e20424047800500fa15140464087810e04240478533011b370c1608cd2810f021c15f82c116b614a46ce408799b232f41668529162901f665982c11b0d019612c825704aa09144dd82c305760532022c0c102d500fe3be803f0076011413f807d0cb222bc032861108821aa43ee80f7016501f601f807d008a09fc01f803b0efa0a7c44b825904aa019c046883f1032037c6448da1013601460368437154d011601f877d112e10d41ad8045057e0af415d80f70fba110402882750142019469e808190921232032c6590f59014615c805118a901161ad803f053e225c0a682c305921184346821f090e09d461b87b7188500fe3be829f112e00fc15e82c3059201140478cd3188633644678cdd00ca0d6c13a815f193d019615e84570786080c5e84045807e0b2416182bd0efa0a7c02284570102019404a8c3e81031edc04086650cc2036c07081bd15dd019601f804508ae030416482bd0efa0a7c043835f1c46025458680b909e213d403480651795025633b809080cb0eec095860d00ca0482048c0c107c5021e64c8c9b160a233c1018c9d07862f12022c03f05920b0c15e877d053e0d6c09e8c3704ea011201fc897007e021c21a835b1ac604f469b4087807e1df414f8897010e358c6e188d11b9221c404a809107c5021e14f877d007e09fc05f80f70a2e030414f877d007e09fc05f80b909ea0154276802909e21344043849701a6058445780a50c3e1b6c23989ab1d0e0cfc2dc8a0c81a70a7c3be803f04fe02fc332865f02fa054a05fcca5086e02ca05cc27f0efa0a7c44b844101721de445786650cc2161407e82bf021606f4606403f8efa0a7c0b3803f06ae02fc060884f0f6e186c332866106f2034c2c280fd057e042c0de84371815034e13f877d053e225c26884ed09ea00a402a826f12ee39a43fc899501a610dc05980f70b95034e711829f030e320c18086db08ed02fe01f835702ce09fc3be829f112e023c06f808100aa09bc4bb8f4d0ff2281405c84d109da00a423b86b10db61d8443888db119e35b205cc08f01be1df4012408189ea020201fc16704fe1df414f889704b2095405c808f01be0b3c07b80bf1ace34f455288d5119e0d7c6b58d6d11021de443888371c46034c01f81d704122e62069c0df184207e4115403f81a615cc2c385851df613d46e9860d007e386205fc0f7112e0a7c04780df0efa236c4698f831a9237341ef8871186a025406980d88173059c13f877d017219940c58437017e02ca0c5c77d02ce09fc05c86650cc2061c060829f03160d7c64b8c1b057e2c8c0fc80be8317388c19982ea830f0a7c00e817d0166302c0de80dc82fb007415f80f71e6502e60608161115e033c05286110c3e188c425884307a605f421b80b882fb05f469c835f0fed05f646a88cf1ad21fec67a41678efa225c21a835b029a0afc15d80f702ce34f469c8c55119e09d469d84f51bee210c28c88ae82cf10d444b8e310f6e359c15c88cf04ea35b40afc4f510921234050414d86b610d414f88971956325c09ece310f6d046601d86af0c161ab2084cee7007503ae2e8803a81b318042c340cf89da37c43a640bf857a311205cc5b91ca502ce0858457059d02ae4ed803a814b1b8c53c409b9ad60af466d409184b2095441b88130121025612c8255103220fc048cdcb1b8e336c46d82bd1ad5023e04782bf057a) (ReplayFast.packedGroup 6 0x74c33340bf831a057c00d80bf13563a1c4a540bf811a02fc0eb8df1033e215c0f18bfb1d5a12cc40c88970326006c4a589771d0e283c51d87b305da26e421b867711c1078e05f81d98326006c08d82f506be2b344a541d7817e064c00d84690db607566f5894a817f225c00d86e310e212240cf84d1005202fc0ea8470817f225c00d8509017d075624b80b4835b252c00d419f811a13b400d889709110666754800882e3125c3fc8e2082bf006c0b8815f03271e4c0b5415f803610d40af827506b21d5471284690b4e064c0b586f11a56061a0c9c01b04ea0d643aa843502be1ac43598f77031725dc4f385a702d6061e44a8321102e1faa0bec28b0085057e13a815f02e322e44c5416789ba11da0b1cc830c1a26641ab8f1f04dd02fe02a80bf067d05860bd8183039e08920afc1850e55013e018804e82af35b44248d3c829300fc75141459c2202fe79f8e0881370234754408199260ebc1754065866602fa00dc16b0102023404d8431086e10d403281050ed6006c0a48037028a1b64409878f10b2042608487ae82930a7c6f68f3f02910516378803708d21b6414f8ded13fa27ec4ab8e6912b21e4c133830104e238a4753401b8de2026c04083dd07b6029c4fe89e70dbe006c378809b07b602041ee80a713fa279c36f89fb1cd20d5c0468437020a10d401f835f0f360c0430682e5003a0f640a28dfe82931fd413382711dc1046644a82e31ad9026e040809b02920a8c08c414981362254040814902ae0a8c3b580a705aa049c51d8e9b128d055e0a4809b01021e4c190889505461bc40b180a68293204440b8148829b1e6c17d83250749052e01d86048293023425480ab80761714302409b81360d7c046808101561e3c0a4411990b2204c44a876b0232029a0a4c5171922002424b84a91d52180c7988e7a8157026c3cd8357024e18341ad8300813701640468def0102026c4cc89e91bfe0a5c053c6f10e61026e02c808d1bde052c44a83f707f60c7c19081bb135d020604684f502d6225405580a71bde01640a6809b04e209f40408033064207f408d8e9107f226540dd870707ed026e0a4814d014e01640468def015605ac44a829f1be63d347348a05132a2da4284809a82970a5c6ff409b9fae0fea040c08d014e37bc27a827d003205ac055812f014205240a68895007e030414f809b0ed2110404082eb07b2327a04dc29f02d61bc40a480a700b202340558895013606ec28b82b08293023427a80a71bde06e4050817b02961bec0b58157064207f47c2898500ce27a40a44157811a029c6f784f5037209f400c80a1029a02ac0b58895007e04bc0ab83ab0762324c060829f07b232aa0abc8950c1a0eec0608d3c829b02340538def015605ac27a835706be0d6c0dc814b04fa04bc00c801b0c1a204c3c786db027f0bb409ec7b5021311b450540a7815605ac04684f5053a04241ab835f06b606e4097813d037a225401f812705d60c9419882af08ca32ac0538c0a827b13d40828aa6825f225436586c10f361d343a888130ed2215c6f68119947e237a084c29d015605ac44a808d09ea042418f8321018204640dc812f0d961b043a6876913f23cfc6f6412f824e0bac1d283a701ee32aa08cc16b01820424190831f053a02ac44a803f02321e6c1d282fb08be0ab4655411982d602ac14e8109063e1bc469a88951332287c1fd8f4303763ae2084c0ab02d6225414e83f701d734d44cc40ab811a10dc08280aa817f388c1d240b9811a145a055c08d09ea10dc21a8aa681370d6c7e9408d813602341f140919392094425d84b91d6609844dd803d05fa08e2046c0ab0122026c046820d039e171437b8157067a315a055c09b0156204441888950122026c04686f10b8a081a055c25d112a026c01d803f01561dbc3c480c11f06359a055c25d0696225404d803f0ede1e240608d311b961f7c2e28dba812302ac33c8437013600ec01f88970f12097423280911ac502ae33c8437013600ec01f80ab08ca02e2055c0ab013619e421b803b01731dbc6b040ab800619e421b809b007600fc1a7846306a60d2c05980b91a4a349c464835f015634a205cc003069e00fc231834b0166026c19083e28167049c1d28c950d961b04059409b811a026c2848673007e225c3b780bf01d6046437a8cf50b9602e445786110d4a042440c813c8173023404d876f007e142405f80eb0232172c33983e70171046644b88170182372a075c08d013600fc28480bf001219cc00f85bd19ea030462f80b9069a0464680409b81d604bc44b8673011a03040a6809b027e371a0a6c03f1f7603ac060876f112e19cc04680b91b6204fe319851d0d4903ae04680ea825f023440b80eb8b960f9c04685cb01d61bd444b8673007e000c14f813d0f12092c1548cd3150a04ba09ec76f00062b1405c812f82c238d2075c89701d605aa084c76f000600fc5638dc71b7e20040b087890e0a1b42075c8190ce6023441a809b0a3a03041f38dc6813719cc6d680eb1b6502360b58895011a00fc04d83ef053a000c3c4850d017e04fc07b82d10e6a1bcc3858dd71026336a04dc08d007e0a5404d40eb8cb21a9430888ac813700fc046809b02d622540758789054604fc125870b055e336c65988170a6e0362075c08d007e02fa06cc03b19a5026e046803f013602fe00182950169))))) (q (q (q (ReplayFast.packedGroup 6 0x226c6bb884f0cc225fa060c4690de202ce3c7897c811b0234010807d093205ac378806b0a12049c305851f0b5a1e3c40a8cb70f4226ac0e78fbc811b01ac03e84d50042126400281271e76008c01f80d10f3e049c656829f178501f60b586f100d614240938f3b17f6008c265859b0b5600fc08f851d0d421e8c44d81451e0101ae09380331e7622d444e805d007d011e47b8084807f147c32e81c48043049c01082ff007e00cc021c5c5038900fe01f80e300420bfc28481270b8a114c0a9832d05460f840dd89ab1dba02ea01fc5a500420bfc01d81271e7622d426a820d0b8a147428d86c7038a30e462b85a1028203a406482370b2e058457140218b4a008424b8d47007e194c4d5846d0b4d00fe36d85a680433cec45a85a70db611a42fa802102d61e3c521850d17b500862d386db08d217d4072816b19da160c3c786ef0a79006e01f808d004203040848065112a006c2188437086a26e40a4802f00722fec0e9812b0086191c18480470b8a0304084801b086a10dc01f802100d626e2023c52b008e053c2c58b6b0b6220d431e8dc711a6373a021c03b0d32011c0a7858b0b622daa00dc0210212030401f8043003626e40ab806b805e00e4023c0ed1f2601163798cec8037011c010810900ca225406081210036023401f806b01fe32544098325008a35ac41a88370076097c25e8d6317320bfc0fa820918422cb408680c880d70304021806b008e00840848065112a048400d808d07720ed408c8d6d00fa358c4678d6717320c241048b2c80fb1b3c596807d01c205f2035c047004204240328895003602340b8804517ce02cc59680e100d605f63ee8d5482e3011c010810900ca2254060808d0d9e02cc095865f0cca301a059cbe71ac607fc5cc4047808600840848065112a0304090801b011a00fc022804708ca096c12e8247049e053419283530f06204c64a86cb0d820eb41d483ab1b9e3224600885900d21d44059857516b9011e02180450042042403288950182048400d803f1ca605240e7821902ae0554198817107520a741578047162905c601080c100a301443638cec82af010c0a481cf037600840848065112a0304090814f192a0d5c14e83fb13323c7c3fa41498182008409081530b8a030408489b9007200bc010803f024205447c9831f02a616f4032808d1f8e287c2b489e9031504be2e68152823304ac32f866502a5010e010810900ca22540608121007e010c22f814d064a0d4c42d881319261e8c7258dcf1f0e04aa021c0210212019444a801b007e04bc02180450232205c6b58835029a20f4129828a8233030402280210212019444a85a1029205ec2d380450042042403288950182048442d81191ada18343d18170829333945f383830732169c0ab8714825f09d400d412b8042042403280c1024222b463d8190821300840608e19086a0524181801b007e09d40be40d9940a2da2067c4f10b65033604f8b6881830334095816b011a033c3bb80c10ed21bc4409878f112a0084093801b00aa0a7c6f68f3713fa27ec13889e71cd21fac137835707b60bac09787a509da13c42dc40c18182204c44a8021007e0c9441b829f07b2336a067c16b01821bc409588130f1e225401f80cf02120c7c3f58a1f13d20a7c1ec8ded19ba336c46780d88213033c0b586f1030e04ac3c78021024e033400d8027011a015414f81090d961b043a4819f09a2064e36d846d188d042604082eb08820d5c276826f08d21b6c6f540cf82d603040c3812b10261e3c44a8021024e0334046803f10ae04240c980cf0d961eec14f81ad07b2324c1d982ea835b204c6558cd919b6236c06cc83501b1064e37888950042006c13883b7078e015414f8c9504d20c7c538897682131e3c36d8108830f04ac0b58813003610d442d82f7030a061c0d6819319c506b644a8021024e00fc22f832506a6325467d8f8718f5064e21a8895032633920c3c01b030a04ac42d843502d6204c44a8149030e35a46b58193908605c20c3c351063a094c41b4171886a2254441860b0c8a22b45f3411990b610d444a81191092220c305864518f62f9a095c021029a03343cd8127003600fc02a8171140a04ac18088710b220e9444a81870662063414e82af02c6030444a8cdd11a237b2095c021029a1e6c093801b007e10d40c2845f04ea010c1458305074a18341998e31112a31ec5f3812b036e18441ba417180363d3470880210f36049c180860d06ae05c20c6c009031714245b441878f360d1c62f89c882e3006c02a8f0882cf09ec093818513fd033600d876b019a05aa0afc4dd0b4502e60bf813681371b5c01381668043026c0ec8020813700840c9801b013611a436d818d03a9026e0108193011a026c75682ff017202fc2d240b98a121dac44b8765054602e205fc9fd141e39ea053c3131371008601082a30036252c4bb8f4d140a029c4f38193017e0634362816b030e0832047c6d908d2063451740218042064c0c6818b0359008600d81ef0052064c08d802102fe0d7c0af817110e21b8c0d680bf12ee1b2c7948951026a023c7e0815b10421f4a010c08d01f6046c0c9835f035a25dc7a68897031a0a7c7948a050ece0b74284831f004105c600d805504f202e4136800902e225da0f7c08d017206620f5c55d0ade0022053c0a702d5078e36d85a483af) (ReplayFast.packedGroup 6 0xd5c13883cf07a60bb4180817b1dea175c09b41458bce16f462b4141853e226c37880551396274416a8e87126a38246f68f0904d214d4293835704e201cc0bd83d2825b226c3788055004e2dbc4e589d105aa24d47048ded0a4e0ca206bc06b0042126406b81098656180a06bc06b09322f4c00d81271e761e6c43b83010c1a04241a380d717710426093879b060218341ab8bd3003621dc0358499004200ac4088109025a135402a847113563a1c784412d893200ac00d81b9025a2dbc4e589d105aa18c45b48ded027f149c238412d88b61922084c00300d5027601d80df01d20272035c12717860424284800900d63aa2095c17b02fe116c07d8fd482431a8c114406b824e0084084850900d60484095801b021a002424b8f3b00561b6423a89ad139a17b440888150f3621dc1808bb901ae1832095c009092e16f46768ea90d8e00ac36c847513561e6436c846911361bc400484970afa0a7c23687e5060218341ab812d07fe01640dd82b082430084035801b021a04242848009092e049c7138e390232048409585bd19da011425686bd0d8a1b1c37b874b01020c944dd412b8036044c02a8e391c4e0a7c08f4121824e12d425b84ed08820d1413f82850d963e4c040411f831e17b426889cb08823a1c7364119902220543cd8346821b056c086406b8212142403541139c4e06e40ee410d88b603ec0e78e8881af04b406b4109824e2f0c010801b053e2da44fe89fb0ff239a4028406b89520022031c78f16d227ec734829f00361bc474b8bdb1c4e38e467c86db09da1102028c5170012125c754802b0c0611d423886d909a238e467c806680430084035851700c638640328e6700d614245b489fb1cd2285403181090b7a0142084c109063e018c70c80650de2399c44d806b0a12008428b8b6913fa27ec4f38e690fe61e3c54e410980c638640328e6700d614240938f3b192a0d5c14f8b6913f639a43fa826f00aa22d2031c10917a60424196806300d6049c284892100030a8413a805301c2060c000828282130434031806b0a12042452c410d80d6008428b40ff91360512031cf3b116a0084086810500c62dac1968333113603aa031c021021a0c2406f80ff08d2018c27a806b0a121b6c0b5878f0de211b44ab8d330e6e282c4bb84410b0627e40498857102a0e043dc410d80d603fc23480630a1204341968b6b0db60cb45b581270d42008427a806b02d61454288878f0de2255c6998977014227e40d483570f4a158a086c05706b61a24084cf4d140a2da40b540ff80c6008403580051d59018e03181091c4a3f0c36b886102d603fc1b084ea82170284765858882131b64234806b0a1200840b585170de213ac4bb8f4d12ae28143c78099065a2daa031c06b0a1200840b5851700c61b6426e8c8f16d60cb404c82d50369018e03580210a22145c0b581271e762fec712802310c2018a07fce250f1e03fc2d240638f1e1b5c5fd8d1f00c625dc0b68a0f13a503fe40a87ae81930a7c6f5826e818739bc74b8a1880d7030c79d806b019222d2075c29d06b603ac6fd40c981920cb4199889b053a0c7c0938153117606ec1ad80eb07fd0326196833311360a7400d8021029e22ec1ad89f91cd226546fd86a3020a167a035c2ff00423aa401484ab095a030c199832d063e1bc444d810d0f360c1c07f810900d61674064406b80420bfc061831f06663aa401486f1065a226c08680ff0952125c3628ced0b7a04b40354109865a0ccc44d801b0042049c79d816f02ee05d41b4802300aa0a7c01c81631f2610cc351810b0449032601082ff01860c7c1998ea900521bc4196889b021a03fc1928331092e049c096831f1d5200a4378889b021a12ac256801b02120f3406489bb0c320dd2086cea908d212a43c788150db639d470040c985c20b7c44d8ea90952006c064887310f216c2064c01b1c723aa401484ab095a1d243a584d109e2138c4dd86290192213c15480551bfa0a7c645838d02c5042675484690da61af43718ced0f1e38042de8f2b0fe5032671c87490e9615ac27882c30c52213c48940c385fe125c0108b6b02d63aa436d80c300520cac23a40c3824e0bfc01084a916d63aa4076816b102a172436d878f006604fc5148146818309d462e407d9c3a044c017865b0caa0562017c8f70225008601782ff0042049c001807d01821e6c0a68b6b060e1b8c1968331003621cc3e981a70396007c12b804d04e6051c28682a1055e066c0718b0a818300bc17f816b0042049c79d8815011a030445a82a10a1a330c07b832d02d22482060c02102d600bc17f808d102a01f405980c1018603a408980c911362d7432c88b30c220a02064c02f05fe008408980e902d6023440a8e6713c6060c2e68e0515d9030e09385c304e63a145e140c19e76049c03e8023005e0bfc0b58021102a0234059804d01862f4c44d829f19b6030408b85c304e63a12060c04d04b203e425f81130cb2079a059c0e30a1a0a845a28cc3009a305a046c01f0d6e287203ec16b0de2000c01782ff004200cc37e8bfb008a11a42de80b300d705ac3cd8b6b060e03fc18f87f1065900be0b58021024e3cec002806b000601f424c84d5011a1c4c28d84cb0986038c01180c1165e00bc3718406811b01ac03e84d500421264002816b024e023411b80c10f362dac18380ff065a)) (q (ReplayFast.packedGroup 6 0x1a8c0358151113601241ad801b024e06ec0e481d307f610c403980ef06ea212448940739136327c17587a3116501ae1ad89f91e9a28145b4850d113603ac734899512f624dc07b805705460c7c1ff83f7015a01ac5828105004e061472a406b913638c407782df162a322c082838b071a009c0384049809205aa027c4ed038d012604e807300d601244d582d5009e026425480b8809f01cc027404980e60124027409b8f1e1d4c411818880c703841734049813601cc010804908d2180c24b80b900c5012603582a31136012404d878f00e6140c25980b90ece27f44f384b31136140c01d8127041a171436382eb063e36143f540b98a1234ba024c04901361b5c3c780730a0601ac4ce89771e9a255c50284690b8a387c04c8509091d026e039804900d6008409383011ee20a7400d8b6d105a21dc4bb897b1e9a2ee43fc8e7f140a168c369802b08ee080423a84d109ba125c1bd87cc80e70124035802100e6027404d8357133a0a744bb8f4d1cd21fe44f38a05132a02e43cd86f11f6a030a066c8911225030e00d889b01321f341ff85090ed206f4351833710221fb43f58e450d66125c1098ea88173279c3c788150dae1bc44ab84691d52086c7238098813702740108073009201ac0938f6f102a1b5c05c809101861bc410d8a1f0c6227a404d80990a121282061c1271ede012436b8815013a030c3c78021024e0bac64a86c105da1ed450580cd08da2a6a066c4970c963aa2061c073024e3dbc02486d70172024404e831f0de21b5c70a80c30d8211a47548a9a817320543c786c70dde0bac306889b063e0bb4752409d80060122039c0490042049c19683631ee225b4746878f102a1b5c3da86c70d82282c5098091131213044938073013a02e405ec1d1071d02e60ad86750bd502767548a9b010211240e8842911221bc477a408182b602e2039c1271ee2008440a878f00921b5c05e40498042049c024811900e600ac04086c70f1a1e6c04886db013a02f6196896d027902763cd86c10d96046400d8e27013a06e405e84d109aa3e5a05ec1930f35027600d8e270db61d44378821b09a239c2040c049004201cc015806b024e3a3404e80bd09a2033423481191136035c06c82710102024c18f897713ce1fb206cc6f10036389c3a580a50da61e3c695821a81af006c3b48e391bda126451689fc819b02f4268809d1d1a006c7138049004201cc015806b01221af444d82a3019a1d2c3b48e39093214343288470819b012404886bd0b7a011405e84d1013a3a3400d806b0042049c138827f03720a140408093025a3e4c7a684ad140a033205ec09d1d1a006c7138049004201cc015806b0de2226c05e80910d7a1d4424481b8817b006c71380570de2226c15180bd0ed238e46f68f37093227f413887f90ea21b4c23a40bd88820fa41388d9a813b3a34024802100e61c4404e88b30c1618542d9409d80921b14048806b1d1a03dc44d82a1004201cc08c8057024e336c2db87cb1f6a17dc30640918b7a33b2039c06b0122389c03984ed013a38e41a284410d9609c474685811d8a3d3406c4073804201240488e27023201ac02b80d71d1a01cc069850d0de2226c15186c516d227f450189fb13ce25444e78e7f1cd202f4049868919da116c13883570b7a052409b85e680e7389c6f8805709a213ec0718027025a1ce428682a316d2280c4fd8e7f126e39a405e80730d12116c0bd835707a504b601380e3025a09c414e8e92825b389c02b874b0a1a226c151876904661d940de8a0308b616340a4855081af0084024809100d6015c365879b0f4a035c069ce271be20d143a8850d0de20a843b482710c0e1d8a048c049023201ac02b8021024e006c7b88e8d106a1b2c3d280910ce6035c06988810b69035e27b85b481a737c41a28751058e06e406980e30c9a2d4a048c0910de2031a048c4ed1be222047548e0680930244024809d0419031e2768df1068a1d4415088930ed2263204ec6c71d1a006c7138f908123049c04e878f08d21b6c10680910d8e12a4746809f17b502764388f710dc6006c0a040918092083435e86c71d1a006c713812d0281012628180491136013a024c0490036013e2628e8c809301ac09384c5009213942e28e1f16ca02d2024ce8d1c4e37c402b81270a1a0a8c70489fd140627ec3fc8e7f1cd202f4049868908b609c41ab83cf07a6110417582fd05f206843ba877b06623e4c0248091009d01ae010806b17a6006c06b803b00061bc444d8e2703f605040968fc3004e027402a814f140624dc0ab86cb0912134419480c682af2f4c0358003053e035c00d8e2703f605040968fc300aa053c4fd8e6904d209c4784835713fa279c3fc878f11361bc401d812705d60c7c19883250fd61fcc40885bd0c0a024423c877b0881053e44d86f10006382470f809e82831e6c180882d0fa504b623480030f1e1b6c2368bdb1356094404f40c780e6073c06340d780d6000c06b8fc317a6006c03580211c4e0154096849700121bc4284889b053e2da44fe8a0313f6279c4a8896f1cd23c24134835704e204dc218845b02b619d42a44137879e0f4c176830102f63bd42ed8136825b035c7e1805502322f4c00d8e270042009c03586f1113604b422d81cf028205140a48e090a6237b20a4c29f11361bc44fe89fb13ce25447348f0904d2) (q (ReplayFast.packedGroup 6 0x11ba05fc0bf1c4901f608e807c802b00540dc415188d21d3a0a7c0311229053616681e082931bc459841458e7e3b3a0a0c027065104fe08e89208203040401d408b90ee022a09ec0e30fc504de269849c8267047470e412d8e0200ea095ce050075049e289857282431be4150893a82331dbc33988dc81ff3aa475640f790e21d42077c55b0ada02ba075c02102aa054c18f81cf02b616fa05ac0030a3e02d201bce3902b900b601b802d0905036602b8f688027004c0b540c983020bc408d85a3005604ea060c6e906221f4a04cc82d0295004e37880990006004c06080490a2e11a436c802b00123ec424b8e3281832e3c009c35f0132389436c86f10f2603047e0800f00260322060c9851c4a02b623486d90d75026600d86e310e602644c28a1f015a0084060816b11361bc43c983210fe60b5c17687d30d8e0242060c35f004102b604c8a1f0036204440f889b0de200843c98f748133006c04c80c10b4e21cc37185a3005605044f48f1f0c62006c6f98e110159030604c89e91e3e18c400d887306be0a7c4a58ebb04ce168c056c27103ba0f8c6f68b690a5a04fa04cc0211e3e006c43986e302d6226c3788793064202b406087f30fd616f404888110d8e1bdc04c87d281830d7c05ec3210f263c7c50c8e9105ba003c19f40ad86421e4c378889b02363f3419087930de2226c00d88730dc6024436380ad05da1f4c40887eb14323a440fe40ad82360c843c986f111360b647b38a230fd6177433685be81330c3419e80ec8107056c680406b8ece1d8c4488ec080cb061409540498a2e066201ac2351f8900b6277800309f50086010809900d601940568fc502b600240938f3b101a00d4016816b1f86030404180491136036412a814d017a0bdc76b40d98866056c02c80d908ba096407982bd097e37fa06cc89b06b62e345cc8e3101dd02b60b5806b013201947e180c10106006c0108059015a012409385090a2e0d6c0018b6913fa27ec06c87f91cd2056c30184711be6073c078887309a209c40a880d5144e110206cc9fd13f625447348f091be6003c09c83950269030624b84990f510196024827500aa03040328021030a02b4041801b053e37f46f9897b1e9a24dc50280710a5215045b4833301d5030602482750132008402482f700d6030404081cf024e06140a8833318ae16f40568e851ef1030604c802100ca01240c280ad00d625344a980f51d0e24d44ea805500f201c4074853b0a7e073c0a288151c4637cc06040bd824e16f402281b280cb02f402a8064817b09d4024406580d6049c5e180210092061403580bd05da0bdc06c80f70dce0194126803d052208e207bce430a2e1d7a032c0d9017a0bb4010804905ee1e6c1d28127123e0d5c032801b030a0264056806b1f460a4c717897b1e9a134426e8937140a01c40c680df000a12d425b8f930efe1614351815b035e2d7a06cc0bd05da008402482f70f360e9418f8127123e0d5c032801b030a02640568e3910e637f474e84d101221b141f440bd803600840248185013201ac1ad8df312ee3a1c4a8898b01020e740e780fb0d463132056c06b0042009c0158fc2813300ec03585c513c6006c04c80051baa01ac04c8509017a11a42e289e31a1e05aa04cc0bd00d617144f1801b041a1bdc37986c50d7a05ac0048099092e12c400180f7007620b443980ad1ca2100c70940bd8b8a01ac4f1816b0a06387c05e8008818301242b183571cad02f6024806b1f86142407f40ad8dc63962041cbd300d7049c035832d08a601ac060879b0ac60d5c4fc897712a20cb40938c9305da046404180c107fa01ac060879b0ac60d5c4fc897712a20124010802b026602f2041c06b01821e6c2b1835713f23d34502897712a21fe4150832d024e324c176836d015a01240108f3b0a1a05ac378831502321d8c3b388730ed222440618083005611c409984d103a211541f481591226243c36287130b7a06c400f8490810721cc2d48d1109f60d0c2cc87cb000a110402e807f01061e04486893f0d1d030e24b84991a210306061802101b2009c02482f700d604644a98935018201ac05e41198042020405e40d982d61e3c06c802100920bdc056806b1a2202c424b8ea9102a04644e68b6f0179046673489dd0f66024c1c389f881b303643c7816a81b303640b541098172205410640f78212008206cc02100920bdc06180d7902a02e2061c06b16fd02e636d813c815b01242bf80490042282c056878d0f360bdc430873c815b262c001806b009209dc06180ad10c201ac00182a10ac60d5c4fc8f4d140a262c0248277018602b406c89ab065a008405c802b08ea11dc24b871d015e142407540b9818601ac2b1835713f23d34502804904ee0a84001832d01ae03ac3b480b911223e3c45140eb8eca1d8c44886ef0de2201a06cc6b10db21c643b180d78a120882061c06b0ac60d5c4fc8f4d140a012413b82a113da262c010876b0e8e059c35886d30db233243b140b99316000c035832d00920084093856319260d5c17680ad10ae218405c87cb121d02e6218845503020e72056c32d024e324c176856306ae012401089b3073e05ec0c28181086204140e88120813b205c1df4099895234ba039c5cd03ad01ae151801b00920084093835b13f203dc7a68e69140a26540b5889b16d237b4075850d0ed2) (ReplayFast.packedGroup 6 0x1424007887300020c4c76180bf0b7a172406385590d2e1e040cb87d0818f1bc448989171122204476440bf8dc603fc01482a1001e290c67680e10d8a00dc0b784d11f29000671c816b0de200843c9800f12aa00044bb80bd83a21a8c0c640718026003c0578509004205ac3c9807101ee02ee05f818880e305ac44986f1004203fc150801b0ece3cfc4aa401380a6003c05785090042004c001816b05421e4c378801100e200ec10685c50dee02ec7138ec3015602dc05c851f114a244c3b4877b0ec60aac044c9fb08f6022205bc6db08da02da05dc20d0de61b1435e85c5004205ac3c980110de20a8407180530a12003c44983150ede04844fe8a031e6e3ca473f8271017606ec04c80a3089d02660018871014a1d440bc864f0986022428f40718042004c001800f015e05ac3c980110de20a8407180270236014c28480631c4e3b0c04380b91be2147c04c865d05ea004c00186e301320bb400780530042046c01380e3054202bc0b587930de2004428480631c4e3b0c0438ced0d8a01c40d280d31262134426184f70b322f1c74981b1122609c43b483cf0ec63cfc37c4099801e00840098003015e05ac3c980110a12018c7618e270de20a8407180270236014c043809919da197405a80b9898613240694099801e014c010811b004e038c00182a102d61e4c37880110a12018c7138ec3010e1b1437b80d309a2130c749851f04e21d2c3bd82ab011202f437c408788d2135424c8e9308e209c44d589b5101e15f449c8a331cc1018e37887930542009c08d805311260c5440b86730ede27f450189fb1e6e279c4a8858d1cd207dc0a487eb13f2176c16981388027003c057850900261714043806301321b5c68f8e87016f282c0108167016d018e2e2816b0de2003c0578509004205447d0800f015e14240c48a03126e27f479480210f26046c04d82d902be0c7c031866e810f0834362803b004205ac3c9800f0022013c71c8ec31c4e022c48b8f9105ea204405c404f854205ac37880210f26003c449876713fa27ec5078e69012609c40b7881305ea1ecc05c8857018d004e0b586f1004e008408d800f015e1424009804f1a3e0a844bb8f4d12a228140c487670ec63b0c448876901020bd443b891306761a8a027c01302d61bc400780af0a2a1444029850900420a8404380cd1bc213b46f88019019e3b0c7138037009e1c44138827f01260aac4bb8f4d0476254450280810ece0bd4448899103b60d9421440cd82d61bc4013800f0042006c71c8ec31c4e042417682f5019a13442f78913112210643b383d1079e280c0bd8271130503360b586f100420fa40aa86c51e9a33b450285f3019a1d9a084c01b1c4e003c7618e390de200843c9811b0102253416a8e871312203c236876705b2055444887e70bde319a040c0270042046c007813b010205ec0e880d78d46089a043c2a1002605ac378800f015e145428885090042021c6f084ed1be200640678ec31c4e00dc027871104e2024c7a680bd140a0bd43b389911122076c1b2842a819f0a840b586f100421e4c44988170ece27f44f389d70291021e150816b0de200843c98509001e006c71c8ec31c4e021c36286bf0d96024467685c9019e0bb417a87d3102216cc2f9863b12260554448897713ce1fa2067c0870d8a33b42e4850902d60a8400d8e3900421e4c05e8109019e0552043c50902d60a8400d8e27001e3b0c71c80270042035c17a816f07d209c426885ef0aba3a4c070808703a208a206bc2a1004205ac3c980bd012609c406b83cc817b1bc401087930236003c4bb8f4d1e52254450282d901021d9c18f889102ed006e23486f100421e4c00788930ece27f44fd89e712ae39a40a486db19f20244362816e802700840b5879300230bc408d835d159a2962007c01b001e00840cc801302d60c8440a86f111361fac50f8a191e3e3a54008833e80370084009800f02d62054190835f0d62066444d87eb017a287a007c0210026006c0f1801b1bd2140c0108013001e041c4bb400f803637a40b5850300420d7c0cc86bb130a3f040078f08803705ac28180210642004c1af84cf1ece288c4078a0b130a27a478f819900360834362894b067e0a7c44d8b691bda004413387f31c921aec13881650e36061a0a1c091003d042e00f890503d20242082c10501ee000c28b8ef6820b1b64378846900421e4c6f58c6281ef137401486d90de211a423b89ab1f620082025c2ff0d46115475680f709de2a6c0cd81050d7e1b04375804b021608a42cd85ab02e6132c3a186630c5103de712878f102a1bc47128ead0dae2fec17f86a308aa00840e88195033a089c2ae82f304f6218424187b10dd6050c5058d7514d615f2038c6c51a22015471280270dc605fc07481ad1f5e254c49a814100e21344138827501ed06b6712815b0b45061608d885710e206141ae82f104ea3d7a0d4c2a7054a09820d3c1d10ac1067e339820483331e4400941918b5e19d41b5418f8b3a16b41b7418d93ce11541d08916815720b4055418b89aa38920c3c78f1be213ec05883230ea105f60d8860f025905de0e8849e82eb04fc17f80850b5604b20b8c7eb1e420b620b7c6e310e20294077875082db3a842bd80ae82cf20440a5416391261bc440b81619cb605220aec2870041031e02b80c682af000c1f2415580aa)))) (q (q (ReplayFast.packedGroup 6 0x1bc400282a10dc600dc0218f4d140a1d9c0358891105e050c48986f71376042a021c003054211e40aa40378006009c07182a10a1a125c3b4877b1cba1d8c58589fd140627ec15589510b1a39a411e854f0aa6024c0a1806f0166178c09a4015804e021a009c0010952004c00a8001004205ac75487930de211a407b86d90542255c03889fd1efd006e007895a8027005408e80011d52004c01984f500861b8c01b8e3910e61d24362871319da173400d404389ea0004754846902d61bc400a800f00421b6c08382b312ee05b40ae4037802613d402b8015001e008401b89c513f205741ae816d00cd00de0b5881711261bc40108793009625da009c16b0de200843c980011d520a8400a811d092e003c014803f0dc6004c71c887300863b0c05f85cd0b92013c1e6803704e213442f7856f016a3a4a027c3130e221c4c2d6862903561f42021c0210f26003c13a895512ee25ec49b8c5d017900fe36d802c802705ac40b889300023aa401486f100421e4c02b82a1002a003c01f80130ed2010c025c9e702c1010e189887100ae0a84010893312ee055404986f909a209c40a28e988027224c37887611e6e27f413889e7002605ba01fc02102d61e4c00a895512ee279c0b140158002005424b802102d63aa437884690db200ac7d88e32802b005427a8001092e003c010816b1d521e4c378802b017200b40dc86db02de019c362816d19da01b43a240158042000424b816b1d521e4c04784a90542009c02980210236000424b816b000a3aa43c986f1002200b436986db0daa06140038e39007e010c4bb87f912a23c2c23880c701521344176803700ce1b14365801501221f4c0988811023d010e007802102d61e4c008800100a60a840038ec31c723aa43788027092e00b436d81850df233e40aa83cf09a20bb423887c9010100fe0078ec31c7205ac0108109019a32841778cc1056e10f43b98dd11349001e010816b0f263aa43788027092e00b436d81850da6003c44980070ed203bc3b08f3713fa09c44f3875100270524006c6c50121001e010816b0f263aa43788027092e00b436d81850da6001c4bb87f913ce11c40a484d101221b143a44007804205ac3c98ea90de2009c24b802d0db6003c67c815502de13c4362874519d9000600780af0002001c009811d0066010c00080130066047400780af000e000c150800d0096030c01f819b03a204fc22a82230206017419a82ab14fa008a009c00f015e001c0b586f100421e4c001805700020a84284811b017206e4009820d0d7a1b1437b804f1d86389c3a587510ed21dec27487630556022428f404f801e02bc0038001004205ac3c986f10236000c05c8013041a1bcc36286bd0372344423480570a120c543b7889313fa04844ab86db0131004e00181b91a2200ac15080af0186004c7618e27005a01ec36d89fd009d01ee79489511cc205ec7ac81a0809f000c71385090ec61d9c3b48891014a244c38981b0805b11a42be8e32802719cc3b78101196205e46c04007800e047400780af0a1200840b585110a2a1e4c3788013005a1694106831902a202b42e785a70d8a1b1c50881db14361d0c431402d8026001c000800f015e1454288816b0a120084027807100f613bc01685ab0d7e1b04361859b0686016c314874318c60d84781407180ae1bc40108793001e11a408286d9015a3b3c76181c314223d3404986f904e20f4c0f2887705da20543da404f8de21e4c0a880ba8027001c000800f015e1454288816b0066047428480ff0036004c10685c508a6052c37983270129006e23484f502d61bc40108793022638e41ae89f912ee255c36986db10e607743a486c50d9a1c4467680230b92016c03f86290d2e0092009c2a10de20084449801b0ece0d7450089fa800f000400780af0a1200840b587930de2001c10685c50d7a2a6c23480130632026c056895712a62614508897713fa013c150876301261da438f808b05ea143a027c0210236003c1788a1b05b20c7c064866e802700840b587930002015c009811318b63c744f040138542001c10686c502d61bc40108793001e02bc28488930026013a003c16b0de200843c9800100e2026c06b807b05ea205436b87b51416284c2be84c1000e031a06bc0710de200843c9800f015e142423486d90056255c492897713fa29dc23b82a10ec61c8404940c78042046c00781390276056c0bd81d108aa035a04dc6f1001e02bc284802102a201ec17a809a80e300843c98001001e02bc2848d11054201c408980b998b60d746bc40718de200843c988930036004e3b38a0718b500060098001001e02bc2848070816b03840ca4071823a003c010816b0b8a173c3c986f11486169c2d281bb01c21b6c23487368003004c029800f015e142401080010006038c0b582a10f26003402581d1027e1154521831f066a197405a84c3001602e472984d50932088c6208cac80170a8413a873b00160362025c17d010900360b586f100421e4c08e8509001e0c54080881713fa02144f381a6800301c4009800f015e1424010816b0f261bc400080f70096389407086d71a3e0a8413c897701b200344ab400182d61bc4010879300a6003c07f84690002205436d846d12ae282c4bb87b50f5e296404986f905da215c761860880030a8471c802102d61e4c28a8511023a) (ReplayFast.packedGroup 6 0x18627281228087007402f80610086264201fc00f000e000c010816b0f26004402a80251be2003414b8013008a166408d86f10002002404f80d10a361474065803f02fe03a433a806315c204ac599406381d205fc0ad804b804e015409a8f61129a14e46ec40459c4e22841b3871114dd004e003800302d61bc401087930002003c0ef86730ede224c40b87611e6e27f416a827113ce28ec00a814911ba00742de809110ae0114362837d0e950036012802102d61e4c00380030022046c000800f03be00347618e271e8e012c0098005094e129406d80dd003a017c03080431322205423c805b00bb1c5c40e8b6e80b703e402bc02102d61e4c0088e271be2003c0ef80490a4633b424286c5050a1d42024c0210f2600440078ec30789010e00781df025d004e000816b000e000c012800f00421e4c008800d1d86389c0ef8f47009637c401380550236027c02480090a3a146c6f880550042046c00781df0026166406a803f01be19d402184d102822e0c2a6404b9be200840b587930022009c02a811b001e077c24b804b00930bd402880d501be015c021815b02fe012202bc02700420bd402880090a3a146c6f8816b0f260044007804100a613dc31481290b9233b402286c9029e1362029c00f03be120c0298523008a053a029c63f072d0146004851d004205ac3c9801d002e017c7d485c901d5012e24b80090a3a146c010811b001e077c00980d50b3200fc06f817f02b6125c6f88055008601262688f60808705fc0ad84831ec200c40a68116807f37c4007803f008213dc3144041801e04940e6403f890600640e689908027017c4c8400d804a001c001816b001e00040ef86730ede224c40b8013137a272c51d88dd10ae00dc24b8005094a036c09e855509a205343c485e7001a0d1201bc013137a001c3b78673000605ac007800103be027c18a89fd13ce005400c87c10d0e1d72012c02102d61e4c00380030022009c02a811b0de2000400784d5093200b423886db135626d40c28e87101e1ad449c80f5116211247d9802504d209bc67c806906ae3e7c7bc4025800e039c00784490002077c14b829b002604f402080051346259412081bf1839004e4c482d5000e05ac007800103be0c5400a801d0589004608d82f115f22552003c16b0de200843c98001001e01243d48517092e12ac25684a91dee023c014803f0dc6001c0088297054e0a940098313004a3b0c01b8039842a00e41304037801e20bc1938354804b0474000800f03be1a0c00a8ee3143e1b2c78f8cf902dd004e003811d00021ea424b84a9004205ac3c98049001e145c77b808f0de200a401f812700aa077c13a895512ee25ec4f38937002a38e443980130016060c06f80791e66134402f802507d21a5c34586c50e2218a42e48cec802b1bc401087930002003c0ef8893102e05243f585bd012d004e00780fb0d460652008c007023a00043d48497004205ac3c98049001e145c77b808f0de200a401f8127095a12ac0ef80db01ba037c07d81eb01fa05b402f800b10e2019c1f482850e22063c242400b80aa008413a895503063eaa003c0010f52125c254802102d61e4c024800f0a2e3bdc04786f1005200fc02a81df02360614016800b01b60a5c0088007021a019409a894d12a63a1c31880508023046c17889551e3a3992005c0df01f607ac0b6815b02fe11047cd81348003004c150850d0002003c00280150076171400580ed1506290c6038b71081232fc1058ca08017005410686c50d7a002c0098003016205ac37880210f260a842868001092e02e401581b90022389c09b874b08e21da41b940118016004c001802102d61e4c05c81b9002a08343628001095e02c437880570542143424b83150ede224c4fe81210ff2180c62c80a510e2134432783d3002203940d04015800200140b5800b0026000c150850d001e005401b8043094e13ec2cd8e25102a023455f8cc30686012c0dc8ecf1d86389c70d83d30882028452284190ef60454027c68f00e5012e007802106ba3514209841718a5010e01b800b002a00cc08e8001000a004c00182a10a1a003c0b4819b03a204fc5218455044e162c0a3833504461a6c08185b105560c4c4398bc919420e4c6624037802a05ac37880210f26004c2868001092e003c18a86730ede224c40b89fd1406279c2c687eb0aa60c7c072813e802b05ac37880210f26002c009800300ae0a84286800f017206e401b84fb002a3b0c71380d308821b1436687110e261da467683430ec617342e4805b13f618a4734863f128900de0058013000600840b58793017206e408d86f1054214340008497001e00ac01686d30db621c400a8ec300f627f43b1876700d61da4448810b122500560058013000600840b58793017206e42868001092e0c54339876f019e280c46b858d0aa5002e005801301c6000c150850d0002125c0b58e1f041a1bc426a80290d7a1b14749827104ea00443b4876f1c4e1d2a008c1f30ec5002e00980e30a1a0004007802102d600143c9801102d2074409f8a43063e16f4005801f003602cc0268111102a096437e80a6802305ac37880210f260004002801301c6000c02b82a10a1a003c08d806300223b0c7138015094e129401b82f5102a02cc174883b02220d4458b4037894a129c286806300061e4c0088e270236)) (q (ReplayFast.packedGroup 5 0x400781df001a016400880b1041a00ac36386f3003a00142588fc501ba008c0ab801910e620b44b980c1061606a2011c00d0002003c0ef801d000a3484079805901ba3f1400885c50076001c0b5876f11260a5433c841f1b850076008820d0de61b1435e800d000e000c058802b004205ac3c98001001e077c004809f0a36147400e80190372389c09b81a50ea213f4011862903261652011c00f024a19f200ec46900b2000c3788793062a0df44fe8f2912ae316c36d81b901490046000800d00b2001c00180111a2213ec00280348023001c001800d018605ac37880210f26003c00081df005600b436d8011000a3f14690804d097e1bcc386809116c2272c4e8880f0c62316c23881b91e5d00460038003004205ac3c986f100560034061802d0db6000402c811b001e077c004809f0a3a0044439801903723b0c03d89c113fa007433a802301be035414b87630ece1da444880670736244a011c5531e72153200ec1b9034203c47308aa7130a13441c240198042003c0ef82f118b6261c2608f7902f6060400bc0f108aa088a008c00301861bc433983151126205c4fe89e7139e05243f585f10b7a0c7c041400d800e000c010816b0f26000400781df0022003410685c50d7a1b1436486f3003a387c004851d004a389c0d280170046006401e803102b216ec13f8e128047008c2c981251f51005e00b805f0b263ea2012c021001a171400e85a305ea046c0b586f10f26003c00081df1126204c0518170803b00342e2802702d61bc40108793003a02dc36d849700590076006820d0de61bdc36386c50d7a00840b58793000e000c008800f0002077c0c2801d000a12c44b9830b062226ec0d482610e960b3406d401d800200840b587930de2001c001800d030a007404f83150155007626a846900760084008802700aa046c00789fd14063ca44ab8937116211247d980df0c550036010816b0f26001c001801100aa046c3788001001e077c0128df1001a0a5c1528013007e20540258043092e001402e801d1e660184020804f094a129c23c816b001e077c02d80490381007625284a7003a11e402b4043801e00040ef816b0de200843c980070006004402a80251be2003414b8013007e012c40a82f51d86009c08d809f00a20114021404b801e3b0c01081a511420d9c0488429063e068a022c15b02fe1c5c07480f5009627545b740438012147428d8df1004205ac3c98011001e077c029804109ee18a409485c902a500fe003800300aa00946f8800d052e004c000800f054a00840b587930022077c022803f000a129c0218f33022e0184007804500822644027c8a5009d) (q (ReplayFast.packedGroup 4 0x46006811d000e05ac00a8eb10629002e0068007000605ac000800f002237c4009801d094e12940058ec31c4e0064712808d00fa00bc1938335114a00e43bd890e8033003c0ef813300360c9c19a80f90071002e0008007001a00440b5802104ea25544bd8937003203a40c1800b00ee3c640c5401980421e4c099831f00310076010816b0f26003c00481750a36147418f859b0b560064023811d001e077c00d80cb018a008a00cc95506ba39f475f4013800e000c0088df100aa003408e816b0002003c0ef80210ce61dbc4498817002a004c50f8989052e3c7c4e18a3b006e255408c8497000a129c252885701b604f42aa807d09a20534193833500710046003800300aa00340108001001e077c26a8029093200440b4813304e6007c00c8455003a24cc4bb89c112aa389c729801b033a037c334855500ea1da4138890f082a0f4a00ec499005213545164019801a0044000800702d209cc24c802909aa02740b54011800e126426a800d023a000c0b5800f0002077c004809f0a36147400880191d86007461c801b033a172406580c50d36008e7a38692803b02141cd812b1846352c0f68be8803300a426a8055001e077c010827512aa25dc4bd87f90b1a24dc65b819100ea01e422a887c802312640cf400d800e000c010816b0f26) (ReplayFast.packedGroup 2 0x800f001a000c2e2810e8007003408e80070002002c0198f2719da17340018005005e3f12001c0010016003408e80331e4e33b42e680070006030c45a80590042002404f801100260214096839b0c22184c19788268027003c0ef819b002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok474091 : (runProg 6 (evenMask 217) (s474091,get4 s474091 0) p474091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h35 h55 h76 h106
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u75 := (R Z5876 u11 11)
  have u99 := (R Z5883 u35 35)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s474091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3037,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z791,Z3823,Z791,Z791⟩,⟨Z1580,Z5191,Z1580,Z1580⟩,(R u106 Z2282 106)⟩,⟨⟨Z277,Z3202,Z277,Z277⟩,⟨Z1118,Z4335,Z1118,Z1118⟩,⟨(R u106 Z1756 106),Z5410,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2460⟩,⟨⟨Z392,Z3304,Z392,Z392⟩,⟨Z1321,Z4795,Z1321,Z1321⟩,⟨Z1972,Z5597,Z1972,Z1972⟩,(R u84 Z2663 84)⟩,⟨⟨Z683,Z3555,Z683,Z683⟩,⟨Z1505,(R Z4982 u76 76),Z1505,Z1505⟩,⟨Z2078,Z5779,Z2078,Z2078⟩,(R Z2887 u119 119)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3081,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z823,Z3856,Z823,Z823⟩,⟨Z1598,Z5267,Z1598,Z1598⟩,(R u109 Z2324 109)⟩,⟨⟨Z297,Z3241,Z297,Z297⟩,⟨(R u55 (R u21 Z1145 21) 55),Z4535,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨(R u99 Z1845 99),Z5456,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2480⟩,⟨⟨(R u65 Z440 65),Z3322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z4834,Z1354,Z1354⟩,⟨Z2030,Z5641,Z2030,Z2030⟩,Z2750⟩,⟨⟨Z711,Z3615,Z711,Z711⟩,⟨Z1524,(R Z5025 u76 76),Z1524,Z1524⟩,⟨(R u106 Z2175 106),Z5815,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u35 35),(R u45 Z3108 45),(R (R Z113 u11 11) u35 35),(R (R Z113 u11 11) u35 35)⟩,⟨(R u20 Z1000 20),(R Z3974 u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1630,Z5324,Z1630,Z1630⟩,(R u109 Z2363 109)⟩,⟨⟨Z328,Z3271,Z328,Z328⟩,⟨(R u84 Z1215 84),Z4643,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,(R u113 Z2508 113)⟩,⟨⟨(R u106 Z503 106),Z3386,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u20 Z1403 20),Z4878,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2046,Z5679,Z2046,Z2046⟩,Z2774⟩,⟨⟨(R Z746 u11 11),Z3691,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1541,Z5084,Z1541,Z1541⟩,⟨(R u99 Z2217 99),Z5864,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u106 Z2982 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3176,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1022 84),Z4175,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1655,Z5368,Z1655,Z1655⟩,(R u109 Z2422 109)⟩,⟨⟨Z355,Z3287,Z355,Z355⟩,⟨Z1274,Z4758,Z1274,Z1274⟩,⟨Z1951,Z5516,Z1951,Z1951⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z590 u11 11),Z3456,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u21 Z1464 21),(R Z4908 u76 76),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2062,Z5743,Z2062,Z2062⟩,(R u55 (R Z2809 u53 53) 55)⟩,⟨⟨(R u75 Z768 75),Z3765,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1557,Z5124,Z1557,Z1557⟩,⟨Z2260,Z5884,Z2260,Z2260⟩,Z3011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3048,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z795,Z3830,Z795,Z795⟩,⟨Z1585,Z5210,Z1585,Z1585⟩,(R u45 Z2305 45)⟩,⟨⟨Z285,Z3207,Z285,Z285⟩,⟨Z1122,Z4355,Z1122,Z1122⟩,⟨(R u99 Z1799 99),Z5416,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2468⟩,⟨⟨Z397,Z3309,Z397,Z397⟩,⟨Z1326,Z4804,Z1326,Z1326⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,(R u84 Z2670 84)⟩,⟨⟨Z694,Z3561,Z694,Z694⟩,⟨Z1510,(R Z4988 u76 76),Z1510,Z1510⟩,⟨Z2082,Z5790,Z2082,Z2082⟩,(R Z2891 u119 119)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z827,Z3861,Z827,Z827⟩,⟨Z1602,Z5286,Z1602,Z1602⟩,(R u109 Z2328 109)⟩,⟨⟨Z307,(R Z3258 u119 119),Z307,Z307⟩,⟨(R (R Z1177 u85 85) u119 119),Z4570,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R u99 Z1849 99),Z5461,(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2484⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3328,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1374,Z4856,Z1374,Z1374⟩,⟨Z2034,Z5645,Z2034,Z2034⟩,(R Z2755 u53 53)⟩,⟨⟨Z715,Z3620,Z715,Z715⟩,⟨Z1528,(R Z5042 u76 76),Z1528,Z1528⟩,⟨(R u106 Z2179 106),Z5827,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2950⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u109 Z3141 109),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1010 84),Z4034,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1635,Z5335,Z1635,Z1635⟩,(R u45 Z2384 45)⟩,⟨⟨Z335,Z3275,Z335,Z335⟩,⟨(R u84 Z1225 84),Z4702,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u109 Z1911 109),Z5494,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2514 113)⟩,⟨⟨(R u75 Z550 75),Z3395,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u84 Z1422 84),Z4882,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2050,Z5704,Z2050,Z2050⟩,Z2781⟩,⟨⟨(R u75 Z751 75),Z3716,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1545,Z5094,Z1545,Z1545⟩,⟨(R u99 (R u75 Z2230 75) 99),Z5868,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,(R u106 Z2986 106)⟩⟩,⟨⟨⟨Z261,Z3185,Z261,Z261⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z4239,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5372,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2435⟩,⟨⟨Z368,Z3292,Z368,Z368⟩,⟨Z1286,Z4763,Z1286,Z1286⟩,⟨Z1960,Z5553,Z1960,Z1960⟩,(R u113 Z2557 113)⟩,⟨⟨(R u109 Z648 109),Z3467,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1479,(R Z4936 u76 76),Z1479,Z1479⟩,⟨Z2066,Z5750,Z2066,Z2066⟩,Z2840⟩,⟨⟨Z778,Z3773,Z778,Z778⟩,⟨Z1562,Z5148,Z1562,Z1562⟩,⟨(R Z2264 u42 42),Z5889,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3052,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z802,Z3847,Z802,Z802⟩,⟨Z1589,Z5219,Z1589,Z1589⟩,(R u109 Z2316 109)⟩,⟨⟨Z289,Z3211,Z289,Z289⟩,⟨(R Z1126 u85 85),Z4446,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5438,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,Z2472⟩,⟨⟨Z402,Z3313,Z402,Z402⟩,⟨Z1332,Z4810,Z1332,Z1332⟩,⟨(R u99 Z2004 99),Z5620,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R u113 Z2712 113)⟩,⟨⟨Z699,Z3604,Z699,Z699⟩,⟨Z1515,(R Z5002 u76 76),Z1515,Z1515⟩,⟨(R u109 Z2122 109),Z5805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3094,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3875,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,(R u45 Z2333 45)⟩,⟨⟨Z318,(R Z3262 u119 119),Z318,Z318⟩,⟨(R (R Z1181 u85 85) u119 119),Z4606,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨(R u99 Z1853 99),Z5468,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u49 Z2490 49)⟩,⟨⟨Z471,Z3373,Z471,Z471⟩,⟨(R u75 Z1381 75),Z4860,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2038,Z5649,Z2038,Z2038⟩,(R Z2759 u53 53)⟩,⟨⟨Z719,Z3637,Z719,Z719⟩,⟨Z1532,(R Z5050 u76 76),Z1532,Z1532⟩,⟨(R u106 Z2183 106),Z5834,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z2968⟩⟩,⟨⟨⟨Z194,(R u109 Z3150 109),Z194,Z194⟩,⟨(R u84 Z1014 84),(R Z4102 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1640,Z5348,Z1640,Z1640⟩,(R u45 Z2396 45)⟩,⟨⟨Z342,Z3279,Z342,Z342⟩,⟨Z1235,(R Z4743 u76 76),Z1235,Z1235⟩,⟨Z1924,Z5500,Z1924,Z1924⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨(R (R u75 (R Z559 u67 67) 75) u76 76),Z3415,(R (R u75 (R Z559 u67 67) 75) u76 76),(R (R u75 (R Z559 u67 67) 75) u76 76)⟩,⟨(R u84 Z1435 84),Z4894,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2054,Z5719,Z2054,Z2054⟩,Z2785⟩,⟨⟨(R u75 Z756 75),Z3729,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1549,Z5101,Z1549,Z1549⟩,⟨Z2242,Z5873,Z2242,Z2242⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨Z268,Z3193,Z268,Z268⟩,⟨Z1076,Z4271,Z1076,Z1076⟩,⟨(R Z1734 u42 42),Z5386,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2449⟩,⟨⟨Z381,Z3296,Z381,Z381⟩,⟨Z1294,Z4775,Z1294,Z1294⟩,⟨Z1964,Z5573,Z1964,Z1964⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u109 Z657 109),Z3475,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1494 u85 85),(R Z4958 u76 76),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2070,Z5756,Z2070,Z2070⟩,Z2854⟩,⟨⟨Z782,Z3813,Z782,Z782⟩,⟨Z1571,Z5164,Z1571,Z1571⟩,(R Z2268 u42 42),Z3024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z3852,Z811,Z811⟩,⟨Z1594,Z5243,Z1594,Z1594⟩,(R u109 Z2320 109)⟩,⟨⟨Z293,(R u55 Z3222 55),Z293,Z293⟩,⟨(R u55 (R u21 Z1133 21) 55),Z4494,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨Z1829,Z5449,Z1829,Z1829⟩,Z2476⟩,⟨⟨Z406,Z3317,Z406,Z406⟩,⟨Z1337,Z4822,Z1337,Z1337⟩,⟨Z2012,Z5628,Z2012,Z2012⟩,Z2745⟩,⟨⟨Z705,Z3610,Z705,Z705⟩,⟨Z1519,(R Z5011 u76 76),Z1519,Z1519⟩,⟨(R u106 Z2170 106),Z5811,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3101,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z3882,Z934,Z934⟩,⟨Z1622,Z5316,Z1622,Z1622⟩,(R u109 Z2359 109)⟩,⟨⟨Z323,Z3267,Z323,Z323⟩,⟨(R u20 Z1201 20),Z4630,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1858,Z5477,Z1858,Z1858⟩,(R u49 Z2497 49)⟩,⟨⟨(R Z483 u42 42),Z3380,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u75 Z1386 75),Z4871,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2042,Z5659,Z2042,Z2042⟩,Z2770⟩,⟨⟨Z723,Z3660,Z723,Z723⟩,⟨Z1536,Z5062,Z1536,Z1536⟩,⟨(R u106 Z2187 106),Z5858,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z2972 u42 42)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3169,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1018 84),Z4146,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1647,Z5363,Z1647,Z1647⟩,(R u109 Z2411 109)⟩,⟨⟨(R Z349 u67 67),Z3283,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1259 u17 17),Z4753,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1939,Z5505,Z1939,Z1939⟩,(R u49 Z2528 49)⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z3436,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨Z1448,Z4899,Z1448,Z1448⟩,⟨Z2058,Z5728,Z2058,Z2058⟩,(R u55 Z2796 55)⟩,⟨⟨(R u75 Z761 75),Z3760,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1553,Z5114,Z1553,Z1553⟩,⟨Z2250,Z5879,Z2250,Z2250⟩,Z3003⟩⟩,⟨⟨⟨Z272,Z3198,Z272,Z272⟩,⟨(R u21 Z1086 21),Z4318,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u106 Z1749 106),Z5393,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2455⟩,⟨⟨Z387,Z3300,Z387,Z387⟩,⟨Z1315,Z4788,Z1315,Z1315⟩,⟨Z1968,Z5584,Z1968,Z1968⟩,(R u20 Z2646 20)⟩,⟨⟨Z665,Z3522,Z665,Z665⟩,⟨(R Z1499 u85 85),(R Z4965 u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2074,Z5762,Z2074,Z2074⟩,Z2880⟩,⟨⟨Z786,Z3818,Z786,Z786⟩,⟨Z1576,Z5182,Z1576,Z1576⟩,Z2273,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z792,Z3824,Z792,Z792⟩,⟨Z1582,Z5197,Z1582,Z1582⟩,Z2285⟩,⟨⟨Z281,Z3204,Z281,Z281⟩,⟨Z1119,Z4339,Z1119,Z1119⟩,⟨(R Z1761 u97 97),Z5412,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2461⟩,⟨⟨Z393,Z3306,Z393,Z393⟩,⟨Z1322,Z4796,Z1322,Z1322⟩,⟨Z1973,Z5602,Z1973,Z1973⟩,(R u84 Z2664 84)⟩,⟨⟨Z685,Z3557,Z685,Z685⟩,⟨Z1506,(R Z4985 u76 76),Z1506,Z1506⟩,⟨Z2079,Z5780,Z2079,Z2079⟩,(R Z2888 u119 119)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3082,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R Z824 u76 76),Z3857,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1599,Z5268,Z1599,Z1599⟩,(R u109 Z2325 109)⟩,⟨⟨Z298,Z3244,Z298,Z298⟩,⟨(R u55 Z1149 55),Z4543,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R u99 Z1846 99),Z5458,(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2481⟩,⟨⟨(R u65 Z441 65),Z3324,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z4838,Z1368,Z1368⟩,⟨Z2031,Z5642,Z2031,Z2031⟩,Z2751⟩,⟨⟨Z712,Z3616,Z712,Z712⟩,⟨Z1525,(R Z5030 u76 76),Z1525,Z1525⟩,⟨(R u106 Z2176 106),Z5823,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R u109 Z3134 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1007 84),Z3990,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1631,Z5326,Z1631,Z1631⟩,(R u109 Z2364 109)⟩,⟨⟨Z329,Z3272,Z329,Z329⟩,⟨(R u84 Z1219 84),Z4679,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u109 Z1899 109),Z5485,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u106 Z504 106),Z3388,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u20 Z1405 20),Z4879,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2047,Z5683,Z2047,Z2047⟩,Z2776⟩,⟨⟨(R Z747 u11 11),Z3692,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1542,Z5085,Z1542,Z1542⟩,⟨(R u99 Z2223 99),Z5865,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2983⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3179,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u21 Z1025 21),Z4179,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1656,Z5369,Z1656,Z1656⟩,(R u109 Z2423 109)⟩,⟨⟨Z357,Z3288,Z357,Z357⟩,⟨Z1282,Z4759,Z1282,Z1282⟩,⟨Z1953,Z5540,Z1953,Z1953⟩,(R u113 Z2553 113)⟩,⟨⟨(R u45 Z622 45),Z3460,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1474,(R Z4916 u76 76),Z1474,Z1474⟩,⟨Z2063,Z5746,Z2063,Z2063⟩,(R u55 (R Z2810 u53 53) 55)⟩,⟨⟨Z770,Z3767,Z770,Z770⟩,⟨Z1559,Z5129,Z1559,Z1559⟩,⟨Z2261,Z5885,Z2261,Z2261⟩,Z3012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3049,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z796,Z3842,Z796,Z796⟩,⟨Z1586,Z5211,Z1586,Z1586⟩,(R u109 Z2313 109)⟩,⟨⟨Z286,Z3208,Z286,Z286⟩,⟨(R Z1123 u85 85),Z4366,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u99 Z1808 99),Z5430,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2469⟩,⟨⟨Z399,Z3310,Z399,Z399⟩,⟨Z1327,Z4805,Z1327,Z1327⟩,⟨(R u55 Z1985 55),Z5606,(R u55 Z1985 55),(R u55 Z1985 55)⟩,(R u84 Z2672 84)⟩,⟨⟨Z695,Z3598,Z695,Z695⟩,⟨Z1511,(R Z4989 u76 76),Z1511,Z1511⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5792,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2892⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3089,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z828 u76 76),Z3866,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1603,Z5288,Z1603,Z1603⟩,Z2329⟩,⟨⟨Z308,(R Z3259 u119 119),Z308,Z308⟩,⟨(R (R Z1178 u85 85) u119 119),Z4575,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R u99 Z1850 99),Z5463,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2485⟩,⟨⟨(R u65 Z449 65),Z3337,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u75 Z1377 75),Z4857,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2035,Z5646,Z2035,Z2035⟩,(R Z2756 u53 53)⟩,⟨⟨Z716,Z3632,Z716,Z716⟩,⟨Z1529,(R Z5043 u76 76),Z1529,Z1529⟩,⟨(R u106 Z2180 106),Z5828,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2959⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u109 Z3143 109),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1011 84),(R Z4070 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1636,Z5337,Z1636,Z1636⟩,(R u45 Z2385 45)⟩,⟨⟨Z336,Z3276,Z336,Z336⟩,⟨(R u84 Z1226 84),(R Z4733 u76 76),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u109 Z1912 109),Z5495,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u75 Z551 75),Z3399,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u84 Z1425 84),Z4889,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2051,Z5708,Z2051,Z2051⟩,Z2782⟩,⟨⟨Z752,Z3725,Z752,Z752⟩,⟨Z1546,Z5097,Z1546,Z1546⟩,⟨(R u99 Z2232 99),Z5870,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u106 Z2988 106)⟩⟩,⟨⟨⟨Z262,Z3186,Z262,Z262⟩,⟨(R (R u21 Z1047 21) u53 53),Z4259,(R (R u21 Z1047 21) u53 53),(R (R u21 Z1047 21) u53 53)⟩,⟨Z1712,Z5377,Z1712,Z1712⟩,Z2440⟩,⟨⟨Z369,Z3293,Z369,Z369⟩,⟨Z1287,Z4764,Z1287,Z1287⟩,⟨Z1961,Z5555,Z1961,Z1961⟩,(R u113 Z2558 113)⟩,⟨⟨(R u109 Z651 109),Z3469,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1480,(R Z4941 u76 76),Z1480,Z1480⟩,⟨Z2067,Z5751,Z2067,Z2067⟩,(R u55 Z2842 55)⟩,⟨⟨Z779,Z3774,Z779,Z779⟩,⟨Z1563,Z5149,Z1563,Z1563⟩,⟨(R Z2265 u42 42),Z5890,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3053,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z803,Z3848,Z803,Z803⟩,⟨Z1590,Z5220,Z1590,Z1590⟩,(R u109 Z2317 109)⟩,⟨⟨Z290,(R u55 Z3216 55),Z290,Z290⟩,⟨(R Z1127 u85 85),Z4450,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5440,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,Z2473⟩,⟨⟨Z403,Z3314,Z403,Z403⟩,⟨Z1333,Z4811,Z1333,Z1333⟩,⟨Z2007,Z5621,Z2007,Z2007⟩,(R u113 Z2713 113)⟩,⟨⟨Z700,Z3606,Z700,Z700⟩,⟨Z1516,(R Z5007 u76 76),Z1516,Z1516⟩,⟨(R u106 Z2164 106),Z5806,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3095,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3879,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1609,Z5303,Z1609,Z1609⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z320,(R Z3263 u119 119),Z320,Z320⟩,⟨Z1182,Z4607,Z1182,Z1182⟩,⟨Z1855,Z5472,Z1855,Z1855⟩,(R u49 Z2492 49)⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨(R u75 Z1383 75),Z4863,(R u75 Z1383 75),(R u75 Z1383 75)⟩,⟨Z2039,Z5650,Z2039,Z2039⟩,Z2762⟩,⟨⟨Z720,Z3639,Z720,Z720⟩,⟨Z1533,(R Z5051 u76 76),Z1533,Z1533⟩,⟨(R u106 Z2184 106),Z5836,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z2969 u42 42)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u109 Z3151 109),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1015 84),(R Z4106 u76 76),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1641,Z5349,Z1641,Z1641⟩,(R u45 Z2397 45)⟩,⟨⟨Z346,Z3280,Z346,Z346⟩,⟨Z1236,(R Z4746 u76 76),Z1236,Z1236⟩,⟨Z1936,Z5502,Z1936,Z1936⟩,Z2522⟩,⟨⟨(R (R u75 (R Z560 u67 67) 75) u76 76),Z3417,(R (R u75 (R Z560 u67 67) 75) u76 76),(R (R u75 (R Z560 u67 67) 75) u76 76)⟩,⟨(R u84 Z1438 84),Z4895,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2055,Z5721,Z2055,Z2055⟩,Z2786⟩,⟨⟨(R u75 Z757 75),Z3730,(R u75 Z757 75),(R u75 Z757 75)⟩,⟨Z1550,Z5106,Z1550,Z1550⟩,⟨Z2247,Z5874,Z2247,Z2247⟩,Z2994⟩⟩,⟨⟨⟨Z269,Z3195,Z269,Z269⟩,⟨(R u21 Z1080 21),Z4294,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1735,Z5387,Z1735,Z1735⟩,Z2452⟩,⟨⟨Z382,Z3297,Z382,Z382⟩,⟨Z1295,Z4780,Z1295,Z1295⟩,⟨Z1965,Z5579,Z1965,Z1965⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u109 Z659 109),Z3517,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1495 u85 85),(R Z4961 u76 76),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2071,Z5757,Z2071,Z2071⟩,Z2866⟩,⟨⟨Z783,Z3814,Z783,Z783⟩,⟨Z1573,Z5168,Z1573,Z1573⟩,(R u106 Z2269 106),Z3025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3077,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z3853,Z812,Z812⟩,⟨Z1595,Z5247,Z1595,Z1595⟩,(R u109 Z2321 109)⟩,⟨⟨Z294,(R u55 Z3229 55),Z294,Z294⟩,⟨(R u55 (R u21 Z1142 21) 55),Z4498,(R u55 (R u21 Z1142 21) 55),(R u55 (R u21 Z1142 21) 55)⟩,⟨(R Z1840 u35 35),Z5450,(R Z1840 u35 35),(R Z1840 u35 35)⟩,Z2477⟩,⟨⟨(R u1 Z414 1),Z3318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,Z4824,Z1338,Z1338⟩,⟨(R u99 Z2016 99),Z5638,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2747⟩,⟨⟨Z708,Z3612,Z708,Z708⟩,⟨Z1520,(R Z5017 u76 76),Z1520,Z1520⟩,⟨(R u106 Z2171 106),Z5812,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z967 84),Z3887,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1627,Z5318,Z1627,Z1627⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z324,Z3268,Z324,Z324⟩,⟨(R u84 Z1209 84),Z4634,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1859,Z5478,Z1859,Z1859⟩,(R (R u49 (R Z2505 u17 17) 49) u53 53)⟩,⟨⟨(R Z484 u42 42),Z3382,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u75 Z1387 75),Z4872,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2043,Z5661,Z2043,Z2043⟩,Z2771⟩,⟨⟨Z724,Z3671,Z724,Z724⟩,⟨Z1538,Z5064,Z1538,Z1538⟩,⟨(R u106 Z2188 106),Z5859,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u106 Z2975 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3171,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1019 84),Z4159,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1648,Z5364,Z1648,Z1648⟩,(R u109 Z2412 109)⟩,⟨⟨(R Z351 u67 67),Z3284,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1260 u17 17),Z4754,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1940,Z5507,Z1940,Z1940⟩,(R u49 Z2530 49)⟩,⟨⟨Z578,Z3439,Z578,Z578⟩,⟨(R u21 Z1449 21),Z4900,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2059,Z5738,Z2059,Z2059⟩,(R u55 Z2797 55)⟩,⟨⟨(R u75 Z762 75),Z3761,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1554,Z5121,Z1554,Z1554⟩,⟨Z2251,Z5880,Z2251,Z2251⟩,Z3005⟩⟩,⟨⟨⟨Z273,Z3199,Z273,Z273⟩,⟨Z1096,Z4322,Z1096,Z1096⟩,⟨Z1751,Z5394,Z1751,Z1751⟩,Z2456⟩,⟨⟨Z388,Z3301,Z388,Z388⟩,⟨Z1318,Z4790,Z1318,Z1318⟩,⟨Z1969,Z5585,Z1969,Z1969⟩,(R u20 Z2647 20)⟩,⟨⟨Z671,Z3524,Z671,Z671⟩,⟨Z1500,(R Z4975 u76 76),Z1500,Z1500⟩,⟨Z2075,Z5763,Z2075,Z2075⟩,Z2881⟩,⟨⟨Z788,Z3820,Z788,Z788⟩,⟨Z1577,Z5185,Z1577,Z1577⟩,Z2274,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3046,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z793,Z3825,Z793,Z793⟩,⟨Z1583,Z5199,Z1583,Z1583⟩,(R Z2293 u76 76)⟩,⟨⟨Z282,Z3205,Z282,Z282⟩,⟨Z1120,Z4350,Z1120,Z1120⟩,⟨(R u99 Z1796 99),Z5414,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2466⟩,⟨⟨Z394,Z3307,Z394,Z394⟩,⟨Z1323,Z4801,Z1323,Z1323⟩,⟨Z1974,Z5603,Z1974,Z1974⟩,(R u84 Z2667 84)⟩,⟨⟨Z688,Z3559,Z688,Z688⟩,⟨Z1507,(R Z4986 u76 76),Z1507,Z1507⟩,⟨Z2080,Z5782,Z2080,Z2080⟩,(R Z2889 u119 119)⟩⟩,⟨⟨⟨Z35,Z3084,Z35,Z35⟩,⟨(R Z825 u76 76),Z3858,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1600,Z5281,Z1600,Z1600⟩,(R u109 Z2326 109)⟩,⟨⟨Z299,Z3247,Z299,Z299⟩,⟨Z1163,Z4550,Z1163,Z1163⟩,⟨(R u99 Z1847 99),Z5459,(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2482⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3325,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u75 Z1370 75),Z4845,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2032,Z5643,Z2032,Z2032⟩,Z2753⟩,⟨⟨Z713,Z3617,Z713,Z713⟩,⟨Z1526,(R Z5031 u76 76),Z1526,Z1526⟩,⟨(R u106 Z2177 106),Z5824,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u109 Z3137 109),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z1008 84),Z3998,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1633,Z5327,Z1633,Z1633⟩,(R u109 Z2365 109)⟩,⟨⟨Z330,Z3273,Z330,Z330⟩,⟨(R u84 Z1220 84),Z4694,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u109 Z1905 109),Z5486,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u106 Z505 106),Z3390,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u20 Z1411 20),Z4880,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2048,Z5684,Z2048,Z2048⟩,Z2777⟩,⟨⟨Z748,Z3694,Z748,Z748⟩,⟨Z1543,Z5090,Z1543,Z1543⟩,⟨(R u99 (R u75 Z2224 75) 99),Z5866,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,(R u106 Z2984 106)⟩⟩,⟨⟨⟨Z247,Z3180,Z247,Z247⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4195,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1657,Z5370,Z1657,Z1657⟩,(R u109 Z2424 109)⟩,⟨⟨Z362,Z3289,Z362,Z362⟩,⟨Z1283,Z4760,Z1283,Z1283⟩,⟨Z1956,Z5541,Z1956,Z1956⟩,(R u113 Z2554 113)⟩,⟨⟨(R u45 Z628 45),Z3463,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1476,(R Z4932 u76 76),Z1476,Z1476⟩,⟨Z2064,Z5748,Z2064,Z2064⟩,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨Z774,Z3769,Z774,Z774⟩,⟨Z1560,Z5144,Z1560,Z1560⟩,⟨Z2262,Z5886,Z2262,Z2262⟩,Z3015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3050,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z799,Z3843,Z799,Z799⟩,⟨Z1587,Z5217,Z1587,Z1587⟩,(R u109 Z2314 109)⟩,⟨⟨Z287,Z3209,Z287,Z287⟩,⟨(R Z1124 u85 85),Z4367,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5432,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2470⟩,⟨⟨Z400,Z3311,Z400,Z400⟩,⟨Z1330,Z4808,Z1330,Z1330⟩,⟨(R u55 Z1987 55),Z5607,(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R u84 Z2673 84)⟩,⟨⟨Z697,Z3601,Z697,Z697⟩,⟨Z1512,(R Z4991 u76 76),Z1512,Z1512⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5803,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3090,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z829 u76 76),Z3868,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1604,Z5298,Z1604,Z1604⟩,(R u45 Z2331 45)⟩,⟨⟨Z309,Z3260,Z309,Z309⟩,⟨(R (R Z1179 u85 85) u119 119),Z4602,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R u99 Z1851 99),Z5464,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2486⟩,⟨⟨(R u65 Z452 65),Z3343,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u75 Z1379 75),Z4858,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2036,Z5647,Z2036,Z2036⟩,(R Z2757 u53 53)⟩,⟨⟨Z717,Z3633,Z717,Z717⟩,⟨Z1530,(R Z5046 u76 76),Z1530,Z1530⟩,⟨(R u106 Z2181 106),Z5829,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z2964⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u109 Z3145 109),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1012 84),(R Z4086 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1638,Z5341,Z1638,Z1638⟩,(R u45 Z2393 45)⟩,⟨⟨Z340,Z3277,Z340,Z340⟩,⟨(R u84 Z1227 84),(R Z4738 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u109 Z1917 109),Z5498,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2517 113)⟩,⟨⟨(R u75 Z554 75),Z3412,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u84 Z1429 84),Z4890,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2052,Z5709,Z2052,Z2052⟩,Z2783⟩,⟨⟨Z753,Z3726,Z753,Z753⟩,⟨Z1547,Z5098,Z1547,Z1547⟩,⟨(R u99 (R u75 Z2233 75) 99),Z5871,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,(R u106 Z2989 106)⟩⟩,⟨⟨⟨Z263,Z3188,Z263,Z263⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),Z4266,(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨Z1724,Z5382,Z1724,Z1724⟩,Z2443⟩,⟨⟨Z378,Z3294,Z378,Z378⟩,⟨Z1288,Z4765,Z1288,Z1288⟩,⟨Z1962,Z5557,Z1962,Z1962⟩,Z2574⟩,⟨⟨(R u109 Z653 109),Z3470,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1485,(R Z4949 u76 76),Z1485,Z1485⟩,⟨Z2068,Z5752,Z2068,Z2068⟩,(R u55 Z2843 55)⟩,⟨⟨Z780,Z3810,Z780,Z780⟩,⟨Z1565,Z5152,Z1565,Z1565⟩,(R Z2266 u42 42),Z3022⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3055,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z805,Z3849,Z805,Z805⟩,⟨Z1592,Z5221,Z1592,Z1592⟩,(R u109 Z2318 109)⟩,⟨⟨Z291,Z3218,Z291,Z291⟩,⟨Z1128,Z4454,Z1128,Z1128⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5441,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,Z2474⟩,⟨⟨Z404,Z3315,Z404,Z404⟩,⟨Z1335,Z4812,Z1335,Z1335⟩,⟨(R u99 Z2008 99),Z5622,(R u99 Z2008 99),(R u99 Z2008 99)⟩,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨Z702,Z3608,Z702,Z702⟩,⟨Z1517,(R Z5008 u76 76),Z1517,Z1517⟩,⟨(R u106 Z2165 106),Z5807,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),Z3880,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1610,Z5309,Z1610,Z1610⟩,(R u109 Z2357 109)⟩,⟨⟨Z321,Z3264,Z321,Z321⟩,⟨(R u20 Z1199 20),Z4611,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1856,Z5473,Z1856,Z1856⟩,(R u49 Z2493 49)⟩,⟨⟨(R Z481 u42 42),Z3376,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u75 Z1384 75),Z4868,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2040,Z5652,Z2040,Z2040⟩,Z2763⟩,⟨⟨Z721,Z3641,Z721,Z721⟩,⟨Z1534,(R Z5053 u76 76),Z1534,Z1534⟩,⟨(R u106 Z2185 106),Z5853,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z2970 u42 42)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3153,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1016 84),(R Z4107 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1642,Z5352,Z1642,Z1642⟩,(R u109 Z2409 109)⟩,⟨⟨(R Z347 u67 67),Z3281,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1256 u17 17),(R Z4747 u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1937,Z5503,Z1937,Z1937⟩,(R u49 Z2525 49)⟩,⟨⟨(R (R u75 (R Z562 u67 67) 75) u76 76),Z3418,(R (R u75 (R Z562 u67 67) 75) u76 76),(R (R u75 (R Z562 u67 67) 75) u76 76)⟩,⟨(R Z1443 u76 76),Z4897,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2056,Z5724,Z2056,Z2056⟩,(R u55 Z2792 55)⟩,⟨⟨Z758,Z3732,Z758,Z758⟩,⟨Z1551,Z5109,Z1551,Z1551⟩,⟨Z2248,Z5875,Z2248,Z2248⟩,Z2999⟩⟩,⟨⟨⟨Z270,Z3196,Z270,Z270⟩,⟨(R u21 Z1084 21),Z4298,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R Z1736 u42 42),Z5391,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2453⟩,⟨⟨Z383,Z3298,Z383,Z383⟩,⟨Z1298,Z4784,Z1298,Z1298⟩,⟨Z1966,Z5581,Z1966,Z1966⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R u109 Z660 109),Z3519,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1497 u85 85),(R Z4962 u76 76),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2072,Z5759,Z2072,Z2072⟩,Z2877⟩,⟨⟨Z784,Z3816,Z784,Z784⟩,⟨Z1574,Z5171,Z1574,Z1574⟩,(R u106 Z2270 106),Z3026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z818,Z3854,Z818,Z818⟩,⟨Z1596,Z5258,Z1596,Z1596⟩,(R u109 Z2322 109)⟩,⟨⟨Z295,Z3234,Z295,Z295⟩,⟨(R u21 Z1143 21),Z4510,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1841 u35 35),Z5452,(R Z1841 u35 35),(R Z1841 u35 35)⟩,Z2478⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3320,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1340,Z4832,Z1340,Z1340⟩,⟨(R u99 Z2021 99),Z5639,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2748⟩,⟨⟨Z709,Z3613,Z709,Z709⟩,⟨Z1521,(R Z5021 u76 76),Z1521,Z1521⟩,⟨(R u106 Z2172 106),Z5813,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),Z3889,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1628,Z5319,Z1628,Z1628⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z325,Z3269,Z325,Z325⟩,⟨(R u84 Z1213 84),Z4635,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1861,Z5480,Z1861,Z1861⟩,(R u113 Z2506 113)⟩,⟨⟨(R Z485 u42 42),Z3384,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1389,Z4875,Z1389,Z1389⟩,⟨Z2044,Z5662,Z2044,Z2044⟩,Z2772⟩,⟨⟨Z732,Z3689,Z732,Z732⟩,⟨Z1539,Z5072,Z1539,Z1539⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,(R u106 Z2978 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3173,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1020 84),Z4170,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1653,Z5365,Z1653,Z1653⟩,(R u109 Z2419 109)⟩,⟨⟨(R Z352 u67 67),Z3285,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1261 u17 17),Z4756,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z1943,Z5508,Z1943,Z1943⟩,(R u113 Z2549 113)⟩,⟨⟨Z581,Z3451,Z581,Z581⟩,⟨(R u21 Z1452 21),Z4902,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2060,Z5739,Z2060,Z2060⟩,(R u55 Z2807 55)⟩,⟨⟨Z764,Z3763,Z764,Z764⟩,⟨Z1555,Z5122,Z1555,Z1555⟩,⟨Z2252,Z5881,Z2252,Z2252⟩,Z3006⟩⟩,⟨⟨⟨Z275,Z3200,Z275,Z275⟩,⟨Z1116,Z4330,Z1116,Z1116⟩,⟨(R u106 Z1752 106),Z5408,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2457⟩,⟨⟨Z389,Z3302,Z389,Z389⟩,⟨Z1319,Z4791,Z1319,Z1319⟩,⟨Z1970,Z5592,Z1970,Z1970⟩,(R u20 Z2648 20)⟩,⟨⟨Z676,Z3525,Z676,Z676⟩,⟨Z1501,(R Z4979 u76 76),Z1501,Z1501⟩,⟨Z2076,Z5764,Z2076,Z2076⟩,Z2882⟩,⟨⟨Z789,Z3821,Z789,Z789⟩,⟨Z1578,Z5189,Z1578,Z1578⟩,(R u106 Z2279 106),Z3032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3047,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,Z3829,Z794,Z794⟩,⟨Z1584,Z5205,Z1584,Z1584⟩,(R u45 Z2297 45)⟩,⟨⟨Z284,Z3206,Z284,Z284⟩,⟨Z1121,Z4354,Z1121,Z1121⟩,⟨(R u99 Z1797 99),Z5415,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2467⟩,⟨⟨Z395,Z3308,Z395,Z395⟩,⟨Z1324,Z4803,Z1324,Z1324⟩,⟨Z1976,Z5604,Z1976,Z1976⟩,(R u84 Z2669 84)⟩,⟨⟨Z692,Z3560,Z692,Z692⟩,⟨Z1509,(R Z4987 u76 76),Z1509,Z1509⟩,⟨Z2081,Z5785,Z2081,Z2081⟩,(R Z2890 u119 119)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3085,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z826 u76 76),Z3860,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1601,Z5284,Z1601,Z1601⟩,(R u109 Z2327 109)⟩,⟨⟨Z300,Z3250,Z300,Z300⟩,⟨Z1172,Z4558,Z1172,Z1172⟩,⟨(R u99 Z1848 99),Z5460,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2483⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3326,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u75 Z1373 75),Z4855,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2033,Z5644,Z2033,Z2033⟩,Z2754⟩,⟨⟨Z714,Z3618,Z714,Z714⟩,⟨Z1527,(R Z5032 u76 76),Z1527,Z1527⟩,⟨(R u106 Z2178 106),Z5826,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2946⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u109 Z3139 109),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z1009 84),Z4030,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1634,Z5329,Z1634,Z1634⟩,(R u45 Z2383 45)⟩,⟨⟨Z334,Z3274,Z334,Z334⟩,⟨(R u84 Z1221 84),Z4698,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u109 Z1906 109),Z5487,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2512 113)⟩,⟨⟨(R Z506 u76 76),Z3392,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1414 20),Z4881,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2049,Z5699,Z2049,Z2049⟩,Z2778⟩,⟨⟨(R Z749 u11 11),Z3696,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1544,Z5091,Z1544,Z1544⟩,⟨(R u99 Z2229 99),Z5867,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2985⟩⟩,⟨⟨⟨Z256,Z3182,Z256,Z256⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z4235,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1658,Z5371,Z1658,Z1658⟩,Z2433⟩,⟨⟨Z366,Z3291,Z366,Z366⟩,⟨Z1285,Z4762,Z1285,Z1285⟩,⟨Z1957,Z5542,Z1957,Z1957⟩,(R u113 Z2556 113)⟩,⟨⟨(R u45 Z634 45),Z3465,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,(R Z4933 u76 76),Z1477,Z1477⟩,⟨Z2065,Z5749,Z2065,Z2065⟩,(R u55 (R Z2813 u53 53) 55)⟩,⟨⟨Z777,Z3771,Z777,Z777⟩,⟨Z1561,Z5147,Z1561,Z1561⟩,⟨(R Z2263 u42 42),Z5888,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3051,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z801,Z3845,Z801,Z801⟩,⟨Z1588,Z5218,Z1588,Z1588⟩,(R u109 Z2315 109)⟩,⟨⟨Z288,Z3210,Z288,Z288⟩,⟨(R Z1125 u85 85),Z4402,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5437,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,Z2471⟩,⟨⟨Z401,Z3312,Z401,Z401⟩,⟨Z1331,Z4809,Z1331,Z1331⟩,⟨(R u55 Z1997 55),Z5619,(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R u84 Z2674 84)⟩,⟨⟨Z698,Z3602,Z698,Z698⟩,⟨Z1513,(R Z4997 u76 76),Z1513,Z1513⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5804,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3874,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5299,Z1605,Z1605⟩,(R u45 Z2332 45)⟩,⟨⟨Z310,(R Z3261 u119 119),Z310,Z310⟩,⟨(R Z1180 u119 119),Z4603,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u99 Z1852 99),Z5465,(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2487⟩,⟨⟨Z459,Z3372,Z459,Z459⟩,⟨Z1380,Z4859,Z1380,Z1380⟩,⟨Z2037,Z5648,Z2037,Z2037⟩,(R Z2758 u53 53)⟩,⟨⟨Z718,Z3635,Z718,Z718⟩,⟨Z1531,(R Z5047 u76 76),Z1531,Z1531⟩,⟨(R u106 Z2182 106),Z5832,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z2967 u42 42)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R u109 Z3147 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u84 Z1013 84),(R Z4090 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1639,Z5347,Z1639,Z1639⟩,(R u45 Z2394 45)⟩,⟨⟨Z341,Z3278,Z341,Z341⟩,⟨Z1232,(R Z4740 u76 76),Z1232,Z1232⟩,⟨(R Z1920 u97 97),Z5499,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u75 Z557 75),Z3413,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u84 Z1431 84),Z4893,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2053,Z5716,Z2053,Z2053⟩,Z2784⟩,⟨⟨(R u75 Z755 75),Z3727,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1548,Z5099,Z1548,Z1548⟩,⟨(R u99 (R u75 Z2235 75) 99),Z5872,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,(R u106 Z2991 106)⟩⟩,⟨⟨⟨Z267,Z3189,Z267,Z267⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),Z4270,(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R Z1733 u42 42),Z5385,(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2446⟩,⟨⟨Z379,Z3295,Z379,Z379⟩,⟨Z1291,Z4769,Z1291,Z1291⟩,⟨Z1963,Z5560,Z1963,Z1963⟩,Z2575⟩,⟨⟨(R u109 Z654 109),Z3473,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1486,(R Z4953 u76 76),Z1486,Z1486⟩,⟨Z2069,Z5753,Z2069,Z2069⟩,(R u55 Z2848 55)⟩,⟨⟨Z781,Z3811,Z781,Z781⟩,⟨Z1567,Z5161,Z1567,Z1567⟩,Z2267,Z3023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3058,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z807,Z3850,Z807,Z807⟩,⟨Z1593,Z5241,Z1593,Z1593⟩,(R u109 Z2319 109)⟩,⟨⟨Z292,(R u55 Z3220 55),Z292,Z292⟩,⟨Z1129,Z4474,Z1129,Z1129⟩,⟨Z1818,Z5443,Z1818,Z1818⟩,Z2475⟩,⟨⟨Z405,Z3316,Z405,Z405⟩,⟨Z1336,Z4818,Z1336,Z1336⟩,⟨(R u99 Z2010 99),Z5624,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2734⟩,⟨⟨Z703,Z3609,Z703,Z703⟩,⟨Z1518,(R Z5010 u76 76),Z1518,Z1518⟩,⟨(R u106 Z2166 106),Z5808,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z923 84),Z3881,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1616,Z5315,Z1616,Z1616⟩,(R u109 Z2358 109)⟩,⟨⟨Z322,Z3266,Z322,Z322⟩,⟨(R u20 Z1200 20),Z4627,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1857,Z5475,Z1857,Z1857⟩,(R u49 Z2496 49)⟩,⟨⟨(R Z482 u42 42),Z3378,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1385,Z4870,Z1385,Z1385⟩,⟨Z2041,Z5658,Z2041,Z2041⟩,Z2769⟩,⟨⟨Z722,Z3654,Z722,Z722⟩,⟨Z1535,Z5058,Z1535,Z1535⟩,⟨(R u106 Z2186 106),Z5856,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z2971 u42 42)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3158,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1017 84),Z4131,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1646,Z5360,Z1646,Z1646⟩,(R u109 Z2410 109)⟩,⟨⟨(R Z348 u67 67),Z3282,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1257 u17 17),(R Z4750 u76 76),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1938,Z5504,Z1938,Z1938⟩,(R u49 Z2527 49)⟩,⟨⟨(R (R u75 (R Z563 u67 67) 75) u76 76),Z3420,(R (R u75 (R Z563 u67 67) 75) u76 76),(R (R u75 (R Z563 u67 67) 75) u76 76)⟩,⟨Z1447,Z4898,Z1447,Z1447⟩,⟨Z2057,Z5726,Z2057,Z2057⟩,(R u55 Z2795 55)⟩,⟨⟨Z759,Z3756,Z759,Z759⟩,⟨Z1552,Z5112,Z1552,Z1552⟩,⟨Z2249,Z5877,Z2249,Z2249⟩,Z3000⟩⟩,⟨⟨⟨Z271,Z3197,Z271,Z271⟩,⟨(R u21 Z1085 21),Z4303,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R Z1737 u42 42),Z5392,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2454⟩,⟨⟨Z384,Z3299,Z384,Z384⟩,⟨Z1307,Z4787,Z1307,Z1307⟩,⟨Z1967,Z5582,Z1967,Z1967⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u109 Z664 109),Z3521,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1498 u85 85),(R Z4964 u76 76),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2073,Z5760,Z2073,Z2073⟩,Z2878⟩,⟨⟨Z785,Z3817,Z785,Z785⟩,⟨Z1575,Z5179,Z1575,Z1575⟩,(R u106 Z2271 106),Z3028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3079,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z819,Z3855,Z819,Z819⟩,⟨Z1597,Z5264,Z1597,Z1597⟩,(R u109 Z2323 109)⟩,⟨⟨Z296,Z3238,Z296,Z296⟩,⟨(R u55 (R u21 Z1144 21) 55),Z4523,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨(R Z1843 u35 35),Z5453,(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2479⟩,⟨⟨(R u65 Z437 65),Z3321,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z4833,Z1341,Z1341⟩,⟨(R Z2027 u119 119),Z5640,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2749⟩,⟨⟨Z710,Z3614,Z710,Z710⟩,⟨Z1522,(R Z5024 u76 76),Z1522,Z1522⟩,⟨(R u106 Z2174 106),Z5814,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨Z87,Z3104,Z87,Z87⟩,⟨(R Z988 u67 67),Z3890,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1629,Z5322,Z1629,Z1629⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z326,Z3270,Z326,Z326⟩,⟨(R u84 Z1214 84),Z4638,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1870,Z5483,Z1870,Z1870⟩,(R u113 Z2507 113)⟩,⟨⟨(R u106 Z492 106),Z3385,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u20 Z1402 20),Z4877,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2045,Z5676,Z2045,Z2045⟩,Z2773⟩,⟨⟨(R Z745 u11 11),Z3690,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1540,Z5077,Z1540,Z1540⟩,⟨(R (R Z2214 u11 11) u35 35),Z5863,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3175,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1021 84),Z4171,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z5367,Z1654,Z1654⟩,(R u109 Z2420 109)⟩,⟨⟨Z353,Z3286,Z353,Z353⟩,⟨Z1262,Z4757,Z1262,Z1262⟩,⟨Z1949,Z5515,Z1949,Z1949⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z586 u11 11),Z3452,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u21 Z1458 21),(R Z4905 u76 76),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2061,Z5742,Z2061,Z2061⟩,(R u55 (R Z2808 u53 53) 55)⟩,⟨⟨(R u75 Z767 75),Z3764,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1556,Z5123,Z1556,Z1556⟩,⟨Z2259,Z5882,Z2259,Z2259⟩,Z3009⟩⟩,⟨⟨⟨Z276,Z3201,Z276,Z276⟩,⟨Z1117,Z4334,Z1117,Z1117⟩,⟨(R u106 Z1753 106),Z5409,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2459⟩,⟨⟨Z390,Z3303,Z390,Z390⟩,⟨Z1320,Z4794,Z1320,Z1320⟩,⟨Z1971,Z5593,Z1971,Z1971⟩,(R u84 Z2661 84)⟩,⟨⟨Z682,Z3553,Z682,Z682⟩,⟨Z1502,(R Z4980 u76 76),Z1502,Z1502⟩,⟨Z2077,Z5766,Z2077,Z2077⟩,Z2886⟩,⟨⟨Z790,Z3822,Z790,Z790⟩,⟨Z1579,Z5190,Z1579,Z1579⟩,(R u106 Z2280 106),Z3035⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p474091 ok474091)
