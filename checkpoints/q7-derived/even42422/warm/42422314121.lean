import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s529234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528440377431) (lf 57349) (lf 57349)) (node (lf 7010483411371519295630) (lf 3490135) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200686117023) (lf 100061195714584) (lf 140200686117023) (lf 140200686117023)) (node (lf 1117015867454570696) (lf 9371873831031705026614) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 80999653353768227677749252) (lf 16846250171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515697) (lf 3277185) (lf 1515697) (lf 1515697)) (node (lf 15503909065) (lf 9371810766343270563868) (lf 15503909065) (lf 15503909065)) (node (lf 141302345490649) (lf 1135039060915486792) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1187857) (lf 70927023808577) (lf 1187857) (lf 1187857)) (node (lf 3959873589) (lf 123156241842260) (lf 3959873589) (lf 3959873589)) (node (lf 8707854107422429315212) (lf 7527055302971760164908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121032777)) (node (node (lf 963857191810515078) (lf 3326229) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570860077) (lf 7084387473004291375120) (lf 68723570860077) (lf 68723570860077)) (node (lf 8855446076609906933904) (lf 927837186387722286) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 140203773452495))) (node (node (node (lf 1335443) (lf 136905775538391) (lf 1335443) (lf 1335443)) (node (lf 18143888220177) (lf 3228003) (lf 18143888220177) (lf 18143888220177)) (node (lf 1581121) (lf 131954817695768) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 9298276005921082507318) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 141304224719085) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009357) (lf 16106676248) (lf 4094009357) (lf 4094009357)) (node (lf 14564270277) (lf 6715398556030482104350) (lf 14564270277) (lf 14564270277)) (node (lf 9445746397716005126304) (lf 131955220447310) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 114908697043081) (lf 141304358969537) (lf 114908697043081) (lf 114908697043081)) (node (lf 134152768102564) (lf 918813493921251344) (lf 134152768102564) (lf 134152768102564)) (node (lf 13893197967) (lf 7527136367765052981292) (lf 13893197967) (lf 13893197967)) (lf 16846282987)) (node (node (lf 10671579275) (lf 3277089) (lf 10671579275) (lf 10671579275)) (node (lf 103916399599773) (lf 8265069165716397735952) (lf 103916399599773) (lf 103916399599773)) (node (lf 14564384979) (lf 9150593962542034059310) (lf 14564384979) (lf 14564384979)) (lf 132507191877809))) (node (node (node (lf 1122439) (lf 70926621139061) (lf 1122439) (lf 1122439)) (node (lf 123708011454623) (lf 3342703) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 139646433132568) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135030266232406172) (lf 1135039059975962682) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 43433863553039) (lf 70927023792191) (lf 43433863553039) (lf 43433863553039)) (node (lf 7449485359) (lf 837764099630121004) (lf 7449485359) (lf 7449485359)) (node (lf 15772278987) (lf 7896026205547059920926) (lf 15772278987) (lf 15772278987)) (node (lf 1990885) (lf 131956428505172) (lf 1990885) (lf 1990885))) (node (node (lf 5704491033) (lf 9482761497348356702400) (lf 5704491033) (lf 5704491033)) (node (lf 1107989974287310998) (lf 1080949682139791376) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53331750395921) (lf 9298086849239174463532) (lf 53331750395921) (lf 53331750395921)) (lf 139104396091621)) (node (node (lf 121508719763613) (lf 3195197) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564735) (lf 1135039057157390352) (lf 1564735) (lf 1564735)) (node (lf 48934106603593) (lf 927840484922605620) (lf 48934106603593) (lf 48934106603593)) (lf 16846332147))) (node (node (node (lf 1138699) (lf 141303956185305) (lf 1138699) (lf 1138699)) (node (lf 8412526040113556504708) (lf 3449251) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 7084324429206577840156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114587295) (lf 9150593972437638709312) (lf 17114587295) (lf 17114587295))) (node (node (lf 113809185431687) (lf 140204578824383) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731410574) (lf 131953610481718) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 112713566560397) (lf 927828390294700062) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443613413) (lf 1144050660901109880) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228358203) (lf 7379481334988652527632) (lf 4228358203) (lf 4228358203)) (node (lf 123709085573265) (lf 7600923345159537033262) (lf 123709085573265) (lf 123709085573265)) (lf 69826438094895)) (node (node (lf 88521357615255) (lf 3195205) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672815) (lf 131951998779416) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287234073) (lf 1080969475899523126) (lf 53332287234073) (lf 53332287234073)) (lf 112434528969722038816768052)))) (node (node (node (node (lf 548871) (lf 66528440148023) (lf 548871) (lf 548871)) (node (lf 8191210140627843072142) (lf 3277145) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866543) (lf 1135007169977434136) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825608356753915930) (lf 1116992771199762486) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136196747268) (lf 70926889558077) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1908921) (lf 774708755769425936) (lf 1908921) (lf 1908921)) (node (lf 15503908999) (lf 1080976071224557596) (lf 15503908999) (lf 15503908999)) (node (lf 123709890961617) (lf 9150512914241415659596) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 44531361882121) (lf 70926889394241) (lf 44531361882121) (lf 44531361882121)) (node (lf 168232929935412) (lf 131955757965398) (lf 168232929935412) (lf 168232929935412)) (node (lf 61028331806735) (lf 9297942734051098345516) (lf 61028331806735) (lf 61028331806735)) (lf 15638241481)) (node (node (lf 7896026205551422750854) (lf 3277079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723570810909) (lf 7896071233846752313360) (lf 68723570810909) (lf 68723570810909)) (node (lf 14430134419) (lf 9150512897748741242926) (lf 14430134419) (lf 14430134419)) (lf 9372026984762366017710))) (node (node (node (lf 4630618117) (lf 140204310421719) (lf 4630618117) (lf 4630618117)) (node (lf 53330676293657) (lf 3178861) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567457) (lf 1008918473160097816) (lf 70922862567457) (lf 70922862567457)) (node (lf 9224371956932425629850) (lf 8265006138411358617658) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 6346382602072256233604) (lf 141304224522429) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 1008892084880957468) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 7527055295275178770462) (lf 15638077641) (lf 15638077641)) (node (lf 876645) (lf 9298122896727891165262) (lf 876645) (lf 876645))) (node (node (lf 114909770817673) (lf 141304224751809) (lf 114909770817673) (lf 114909770817673)) (node (lf 7986470967) (lf 1008885487810838544) (lf 7986470967) (lf 7986470967)) (node (lf 16040714383) (lf 8265006130714777223212) (lf 16040714383) (lf 16040714383)) (lf 68726792429645)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (node (lf 139101174472885) (lf 9371873810140984098832) (lf 139101174472885) (lf 139101174472885)) (node (lf 135804653084887) (lf 1144046258425413678) (lf 135804653084887) (lf 135804653084887)) (lf 141303419117745))) (node (node (node (lf 11208417415) (lf 113643749955257345633878072) (lf 11208417415) (lf 11208417415)) (node (lf 123708011454609) (lf 3277173) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197728417) (lf 1135024762163740696) (lf 141300197728417) (lf 141300197728417)) (node (lf 8523604047) (lf 1080976073640476736) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863667727) (lf 115457138711704186634616894) (lf 43433863667727) (lf 43433863667727)) (node (lf 7449468943) (lf 864786790463569966) (lf 7449468943) (lf 7449468943)) (node (lf 44535388921869) (lf 7084387480700872769566) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892515) (lf 139654083887188) (lf 1892515) (lf 1892515))) (node (node (lf 5704491013) (lf 3219847) (lf 5704491013) (lf 5704491013)) (node (lf 3825655833) (lf 1080950781651435536) (lf 3825655833) (lf 3825655833)) (node (lf 12396576851988690042896) (lf 1135039059036438572) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 132507057627309)) (node (node (lf 990895282853224602) (lf 3162431) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 69823350956091) (lf 810733698323546136) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769431) (lf 1116991671688134708) (lf 66526963769431) (lf 66526963769431)) (lf 1126035163149394130))) (node (node (node (lf 9597722763) (lf 9445854497302812229816) (lf 9597722763) (lf 9597722763)) (node (lf 12282290311) (lf 3416479) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 6862972507520915324956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332555800657) (lf 9372062987713613070400) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 96217938911371) (lf 140203773386943) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477585) (lf 1008911876090257472) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 1116979577060229150) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547813) (lf 1228822) (lf 16443547813) (lf 16443547813))) (node (node (lf 10256777031044749778950) (lf 3326221) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105016045559963) (lf 7895990169053459496976) (lf 105016045559963) (lf 105016045559963)) (node (lf 114912724066449) (lf 9298023799943902789678) (lf 114912724066449) (lf 114912724066449)) (lf 13503584176538449985582)) (node (node (lf 105014166282391) (lf 3342661) (lf 105014166282391) (lf 105014166282391)) (node (lf 96114251527134608856891438) (lf 963864884028997656) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 103971162662587912732344344) (lf 7600977392753112088630) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905641320629)))) (node (node (node (node (lf 1138821) (lf 69826975031351) (lf 1138821) (lf 1138821)) (node (lf 18144022470673) (lf 3490139) (lf 18144022470673) (lf 18144022470673)) (node (lf 140200551833759) (lf 131953878056984) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056413) (lf 9298122883533751631926) (lf 2056413) (lf 2056413))) (node (node (lf 112709673787531) (lf 114852675792889672658288700) (lf 112709673787531) (lf 112709673787531)) (node (lf 1342104577880981514) (lf 131952335257616) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 126458200129670) (lf 1080981568782778396) (lf 126458200129670) (lf 126458200129670)) (node (lf 141302345474209) (lf 1080981572004003916) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 88520417992845) (lf 116061638510497148659564608) (lf 88520417992845) (lf 88520417992845)) (node (lf 499765) (lf 1117015860944044099) (lf 499765) (lf 499765)) (node (lf 12322920488879339945998) (lf 7084369473998944649260) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9150666052579048063176)) (node (node (lf 5972959257) (lf 3490077) (lf 5972959257) (lf 5972959257)) (node (lf 95509714830349899919687708) (lf 1080973871395962896) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 64327403610181) (lf 1008901980485746734) (lf 64327403610181) (lf 64327403610181)) (lf 9372022478413690945710))) (node (node (node (lf 11074117765) (lf 140204310192311) (lf 11074117765) (lf 11074117765)) (node (lf 87046201075363972919820312) (lf 3309933) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96718788228421268019740704) (lf 963883575726948376) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8389402717) (lf 1080973874214535226) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046286980775231620) (lf 139104127525053) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304812884133) (lf 819744752982736926) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013061) (lf 8264925058224903012382) (lf 119311039013061) (lf 119311039013061)) (node (lf 942183) (lf 9371954909019137376334) (lf 942183) (lf 942183))) (node (node (lf 7674638256168252850316) (lf 141303956250817) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505339063) (lf 1143993478645219344) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535523156041) (lf 9371810775139363586092) (lf 44535523156041) (lf 44535523156041)) (lf 13429720636300764741676)) (node (node (lf 33537319477261) (lf 3326251) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905971869) (lf 1143993478645710864) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577650899) (lf 819754093865517108) (lf 16577650899) (lf 16577650899)) (lf 9445818464107209818288))) (node (node (node (lf 4899086345) (lf 136905775554745) (lf 4899086345) (lf 4899086345)) (node (lf 8265006124671624773776) (lf 3211639) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933327044768) (lf 136355548954648) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15101321423) (lf 1080977173152120896) (lf 15101321423) (lf 15101321423))) (node (node (lf 81605370723245044590043146) (lf 141304358985919) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131403519221903) (lf 1008901984982138926) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 1080969474288910366) (lf 59928820162573) (lf 59928820162573)) (node (lf 1089999768121016482) (lf 9371954913417183887446) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1243039678521868292) (lf 3285391) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 8120639513) (lf 7084324422609508073488) (lf 8120639513) (lf 8120639513)) (node (lf 114912858317001) (lf 7527091332868290822190) (lf 114912858317001) (lf 114912858317001)) (lf 9298240007368016167084)) (node (node (lf 18144022421519) (lf 3326271) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356146207) (lf 1008892084880637976) (lf 35738356146207) (lf 35738356146207)) (node (lf 66526426882073) (lf 1144046258828066868) (lf 66526426882073) (lf 66526426882073)) (lf 66528306045013))) (node (node (node (lf 13624270987) (lf 8523849851) (lf 13624270987) (lf 13624270987)) (node (lf 1450151) (lf 3359103) (lf 1450151) (lf 1450151)) (node (lf 125358017413317) (lf 7527082315773431414812) (lf 125358017413317) (lf 125358017413317)) (node (lf 70925010214945) (lf 927851480038883400) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 113810124955783) (lf 9445881521099197104318) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686383) (lf 131955086876748) (lf 16174686383) (lf 16174686383)) (node (lf 130306960629957) (lf 1080987066475216926) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 1605700) (lf 16040927463) (lf 16040927463))) (node (node (lf 10256777044239291965446) (lf 3260687) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126004373065261210) (lf 9371729694952907980816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 132506252353737) (lf 900815588623450158) (lf 132506252353737) (lf 132506252353737)) (lf 132507192090831)) (node (node (lf 122608365609119) (lf 3359055) (lf 122608365609119) (lf 122608365609119)) (node (lf 96114251522628260181950494) (lf 927837185984806936) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 103972048137830297449857048) (lf 1080976072969388086) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 136905641205941)))) (node (node (node (node (lf 1204359) (lf 113038991888536552793096246) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 3514795) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588751548574) (lf 131954280759320) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056415) (lf 9371954895824997842998) (lf 2056415) (lf 2056415))) (node (node (lf 86321394720901) (lf 141304224768189) (lf 86321394720901) (lf 86321394720901)) (node (lf 1342130966965354506) (lf 117653516083224) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 12101460473106039078920) (lf 9372062967922403770396) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 141302345375905) (lf 1135039061183922252) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 97317584773263) (lf 141304359002353) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702859493557) (lf 702640708586242064) (lf 134702859493557) (lf 134702859493557)) (node (lf 16040730831) (lf 8264979109117012951084) (lf 16040730831) (lf 16040730831)) (lf 909419)) (node (node (lf 10671595675) (lf 3522847) (lf 10671595675) (lf 10671595675)) (node (lf 106115557187765) (lf 9150503874056812068880) (lf 106115557187765) (lf 106115557187765)) (node (lf 1761367) (lf 8265105211006091182126) (lf 1761367) (lf 1761367)) (lf 132507192107185))) (node (node (node (lf 1105927) (lf 9150697582724241866934) (lf 1105927) (lf 1105927)) (node (lf 106113677910173) (lf 3244399) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 123151745450008) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101304989) (lf 1116994970223018042) (lf 15101304989) (lf 15101304989))) (node (node (lf 43431850270731) (lf 9445872513899808129212) (lf 43431850270731) (lf 43431850270731)) (node (lf 1062952877965025444) (lf 131951999082526) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302231115) (lf 9371729702649489375262) (lf 5302231115) (lf 5302231115)) (node (lf 942147) (lf 9372062995410194464846) (lf 942147) (lf 942147))) (node (node (lf 14161207443) (lf 9482770506747171700928) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 6862891436130552741904) (lf 135802505322647) (lf 135802505322647)) (node (lf 44535523123217) (lf 8265060173910305767468) (lf 44535523123217) (lf 44535523123217)) (lf 139104396091627)) (node (node (lf 103914654638235) (lf 3277107) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697948) (lf 1080987065535692816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16577650839) (lf 8264979113515059462196) (lf 16577650839) (lf 16577650839)) (lf 7986913395))) (node (node (node (lf 9731907717) (lf 141303956283609) (lf 9731907717) (lf 9731907717)) (node (lf 1368227) (lf 3309943) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 7084261378811794538524) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1144019866924777536) (lf 17114587351) (lf 17114587351))) (node (node (lf 96216999387275) (lf 141304358887615) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458745999) (lf 918834390481076278) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 900806792530427934) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852564549) (lf 1135039062526099552) (lf 7852564549) (lf 7852564549))) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 1080958478232944656) (lf 12953526453) (lf 12953526453)) (node (lf 123709085573321) (lf 7084387489496965791790) (lf 123709085573321) (lf 123709085573321)) (lf 9298240007367613317292)) (node (node (lf 86440483642843358226989070) (lf 3506497) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 34638576148511) (lf 864777994168942616) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426865737) (lf 9150422830154240180278) (lf 66526426865737) (lf 66526426865737)) (lf 68727329169461))) (node (node (node (lf 24740957921293) (lf 16980598971) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450149) (lf 3539327) (lf 1450149) (lf 1450149)) (node (lf 125358017388676) (lf 9297978754052024352796) (lf 125358017388676) (lf 125358017388676)) (node (lf 106390194929471084095471648) (lf 1117002666804412488) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 7600842263877932630150) (lf 70927023841401) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953460881) (lf 1008919577168183374) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132676) (lf 1144046257351671838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958119) (lf 1949806) (lf 1958119) (lf 1958119))) (node (node (lf 100615985488007) (lf 3195157) (lf 100615985488007) (lf 100615985488007)) (node (lf 68723839311931) (lf 7896026197850478526480) (lf 68723839311931) (lf 68723839311931)) (node (lf 8855446076609906966728) (lf 7896125293534955274286) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 140203907735727)) (node (node (lf 105014031999119) (lf 3244369) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 837768490630152216) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930377) (lf 927841584434233398) (lf 136904298930377) (lf 136904298930377)) (lf 1117027414004498612))))) (node (node (node (node (node (lf 90117) (lf 66528440377399) (lf 90117) (lf 90117)) (node (lf 8191075032088930599054) (lf 3178841) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309487) (lf 963870381587218456) (lf 105015911309487) (lf 105015911309487)) (node (lf 136354476007624) (lf 963870381587464246) (lf 136354476007624) (lf 136354476007624))) (node (node (lf 81000833945388945089052676) (lf 9372081034555501134010) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450121) (lf 3342721) (lf 1450121) (lf 1450121)) (node (lf 14430052487) (lf 900805693018800156) (lf 14430052487) (lf 14430052487)) (node (lf 123710025179297) (lf 1144046260170244168) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 18143082831885) (lf 70927023611969) (lf 18143082831885) (lf 18143082831885)) (node (lf 168229171806260) (lf 16106815555) (lf 168229171806260) (lf 168229171806260)) (node (lf 8707854109071898083468) (lf 7600842279266732589100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175145191)) (node (node (lf 963870386419851410) (lf 3162391) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738221912093) (lf 837748701165731856) (lf 35738221912093) (lf 35738221912093)) (node (lf 8855446076609772716176) (lf 7896134300734210031662) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 140203773452463))) (node (node (node (lf 729663413244969092) (lf 140204444672215) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 53328528777241) (lf 3260771) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356260897) (lf 927853678659469336) (lf 35738356260897) (lf 35738356260897)) (node (lf 2056395) (lf 9372062982216054931510) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049477) (lf 141304224719069) (lf 95118293049477) (lf 95118293049477)) (node (lf 7315365933) (lf 136347495456792) (lf 7315365933) (lf 7315365933)) (node (lf 15638012101) (lf 6862972508620426952734) (lf 15638012101) (lf 15638012101)) (node (lf 9445746397715736690848) (lf 1117005965339295822) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 97317584773261) (lf 141304358904033) (lf 97317584773261) (lf 97317584773261)) (node (lf 1098981675520925860) (lf 927820693310210064) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 131405532717199) (lf 7600923344060025405484) (lf 131405532717199) (lf 131405532717199)) (lf 16040943819)) (node (node (lf 12550660251) (lf 3293473) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021021) (lf 1080977169930895376) (lf 139100906021021) (lf 139100906021021)) (node (lf 135804250415315) (lf 9371954891426951331886) (lf 135804250415315) (lf 135804250415315)) (lf 141303419347153))) (node (node (node (lf 10134610055) (lf 66528440393817) (lf 10134610055) (lf 10134610055)) (node (lf 106113677893777) (lf 3178869) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171361) (lf 1008923970718318616) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510338135) (lf 1144046259230720058) (lf 6510338135) (lf 6510338135))) (node (node (lf 43432789794827) (lf 70927023726655) (lf 43432789794827) (lf 43432789794827)) (node (lf 7449468967) (lf 864785697394393132) (lf 7449468967) (lf 7449468967)) (node (lf 13893197963) (lf 1080963976730689566) (lf 13893197963) (lf 13893197963)) (node (lf 1876131) (lf 1117015860944044116) (lf 1876131) (lf 1876131))) (node (node (lf 3556974597) (lf 3162371) (lf 3556974597) (lf 3556974597)) (node (lf 1107986675685179542) (lf 6420178585559972954128) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53331750363153) (lf 1080981569856520236) (lf 53331750363153) (lf 53331750363153)) (lf 132507057823949)) (node (node (lf 121508719730829) (lf 3244349) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738356244535) (lf 1144046256412147728) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426882133) (lf 7896134304032744914996) (lf 66526426882133) (lf 66526426882133)) (lf 16443662547))) (node (node (node (lf 1006739467) (lf 141303956054201) (lf 1006739467) (lf 1006739467)) (node (lf 12282355879) (lf 3187075) (lf 12282355879) (lf 12282355879)) (node (lf 97926090784102505085681668) (lf 7527046286976412385308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371954918370892693662) (lf 9371954901322555981888) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 96217938927759) (lf 140204310388959) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 1008908582051905594) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 1080977170870419486) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676933) (lf 1144052859924365436) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650327047) (lf 3244301) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228358203) (lf 7527055287578597376016) (lf 4228358203) (lf 4228358203)) (node (lf 132505178595473) (lf 864786791604420654) (lf 132505178595473) (lf 132505178595473)) (lf 13503584176538450182222)) (node (node (lf 88521357615247) (lf 3227973) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672799) (lf 837764092583575576) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526963769369) (lf 9150449851752004452406) (lf 66526963769369) (lf 66526963769369)) (lf 112434676543674628493180980)))) (node (node (node (node (lf 548875) (lf 69826975260759) (lf 548875) (lf 548875)) (node (lf 8191210140077751713934) (lf 3293529) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 1144014369366392856) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827037) (lf 8265105215404137693238) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017453136398098436) (lf 70926889492541) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1908873) (lf 783715955024183312) (lf 1908873) (lf 1908873)) (node (lf 126458200178888) (lf 9371864809538799108124) (lf 126458200178888) (lf 126458200178888)) (node (lf 141302345474265) (lf 963882476215369804) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 44532435656717) (lf 70926620958785) (lf 44532435656717) (lf 44532435656717)) (node (lf 168232929935414) (lf 131955757334595) (lf 168232929935414) (lf 168232929935414)) (node (lf 61028197556239) (lf 9371729710346070769708) (lf 61028197556239) (lf 61028197556239)) (lf 16712081641)) (node (node (lf 2214797335) (lf 3293463) (lf 2214797335) (lf 2214797335)) (node (lf 68723570745373) (lf 1080969473349386256) (lf 68723570745373) (lf 68723570745373)) (node (lf 16309182611) (lf 9298086850338686091310) (lf 16309182611) (lf 16309182611)) (lf 8855513644349823500462))) (node (node (node (lf 565253) (lf 140204310421687) (lf 565253) (lf 565253)) (node (lf 53330676293649) (lf 3195245) (lf 53330676293649) (lf 53330676293649)) (node (lf 96716463925156082222497824) (lf 131955086163992) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1810525) (lf 1080969476167958586) (lf 1810525) (lf 1810525))) (node (node (lf 7526974222789667537028) (lf 139104664527069) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812916909) (lf 131951864864796) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399305) (lf 7600842271570151194654) (lf 14027399305) (lf 14027399305)) (node (lf 942181) (lf 9371909873022863589454) (lf 942181) (lf 942181))) (node (node (lf 114910844690577) (lf 141304224686305) (lf 114910844690577) (lf 114910844690577)) (node (lf 7986405399) (lf 131951059206160) (lf 7986405399) (lf 7986405399)) (node (lf 131406606491791) (lf 1080969475228434476) (lf 131406606491791) (lf 131406606491791)) (lf 68726792429613)) (node (node (lf 1946378253) (lf 3244331) (lf 1946378253) (lf 1946378253)) (node (lf 139101174472877) (lf 963849490866536464) (lf 139101174472877) (lf 139101174472877)) (node (lf 16577667287) (lf 9372062977818008420398) (lf 16577667287) (lf 16577667287)) (lf 9445818464107210014928))) (node (node (node (lf 1237127) (lf 141303956300021) (lf 1237127) (lf 1237127)) (node (lf 864779649745649808) (lf 3309941) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933595545776) (lf 1144031961552699416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6375989279) (lf 9371864829330008408128) (lf 6375989279) (lf 6375989279))) (node (node (lf 81604190059559036492267526) (lf 115457138711704186097745982) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123585039) (lf 918829992434565166) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162629) (lf 1080966175753977886) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990891) (lf 1144050653250650196) (lf 1990891) (lf 1990891))) (node (node (lf 5704687645) (lf 3227907) (lf 5704687645) (lf 5704687645)) (node (lf 8120639543) (lf 9150296708473952649232) (lf 8120639543) (lf 8120639543)) (node (lf 12396644407632502292496) (lf 1144046258291195948) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 139104127590605)) (node (node (lf 990895282651873420) (lf 3211583) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356211759) (lf 864776894657298456) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287348761) (lf 1080981570393391156) (lf 53332287348761) (lf 53332287348761)) (lf 2007157))) (node (node (node (lf 10403029131) (lf 9187586568371679461560) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 3441021) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 7084333436405832597532) (lf 125907840344261) (lf 125907840344261)) (node (lf 70925010280529) (lf 7896125307828606435400) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 113810124955787) (lf 9445881521099734106334) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702701) (lf 1008916278633300040) (lf 11879702701) (lf 11879702701)) (node (lf 130306960662733) (lf 8265105202209998159902) (lf 130306960662733) (lf 130306960662733)) (node (lf 15369543845) (lf 1310752) (lf 15369543845) (lf 15369543845))) (node (node (lf 10256777044239291973655) (lf 3162383) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 138001528627387) (lf 8264925050528321617936) (lf 138001528627387) (lf 138001528627387)) (node (lf 132506252353741) (lf 9371810776238875213870) (lf 132506252353741) (lf 132506252353741)) (lf 13503584176538181550126)) (node (node (lf 122606352326807) (lf 3375433) (lf 122606352326807) (lf 122606352326807)) (node (lf 96114251527134608856891422) (lf 1008900880973791256) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 103972048137830297584173080) (lf 918834385179476022) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 139104664576181)))) (node (node (node (node (lf 1204357) (lf 113039213253971786519593046) (lf 1204357) (lf 1204357)) (node (lf 35736342749213) (lf 3318163) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551768223) (lf 105558753935384) (lf 140200551768223) (lf 140200551768223)) (node (lf 1810587) (lf 9371909859828724056118) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 114852675792889672121417788) (lf 95118293049483) (lf 95118293049483)) (node (lf 1342130966965370924) (lf 89620666875928) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 126458200178822) (lf 1080987066340999196) (lf 126458200178822) (lf 126458200178822)) (node (lf 141302345441489) (lf 1080987069562224716) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 97316511015053) (lf 14167680482238421270592) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852236853) (lf 1144037461594194016) (lf 7852236853) (lf 7852236853)) (node (lf 14027448523) (lf 7896026213243641315372) (lf 14027448523) (lf 14027448523)) (lf 1925227)) (node (node (lf 84628054252200188107210760) (lf 3359007) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 95509714830349899919622172) (lf 7600977371862391160848) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 5973385285) (lf 131953072963630) (lf 5973385285) (lf 5973385285)) (lf 132507192107241))) (node (node (node (lf 13221601413) (lf 9372063017957968363734) (lf 13221601413) (lf 13221601413)) (node (lf 87046201075363972919787536) (lf 3342701) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96718788228420168508112928) (lf 1008919572671741976) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8389369941) (lf 1080976073237823546) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046286980976582788) (lf 9445872513900345131228) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 1008895937332641822) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1080959578684112926) (lf 128107668906181) (lf 128107668906181)) (node (lf 843843) (lf 1117024662808625230) (lf 843843) (lf 843843))) (node (node (lf 7674638256168252850312) (lf 141303956119745) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669463) (lf 5829873768000938803216) (lf 135802102669463) (lf 135802102669463)) (node (lf 53331750412365) (lf 1080973873275011116) (lf 53331750412365) (lf 53331750412365)) (lf 13429788191944845393964)) (node (node (lf 4093878285) (lf 3162419) (lf 4093878285) (lf 4093878285)) (node (lf 139100905906333) (lf 8265105194513416765456) (lf 139100905906333) (lf 139100905906333)) (node (lf 14430134423) (lf 7896026217641687826484) (lf 14430134423) (lf 14430134423)) (lf 9445818464106941382832))) (node (node (node (lf 4899151881) (lf 141303956299993) (lf 4899151881) (lf 4899151881)) (node (lf 1008911880453079184) (lf 3228023) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602263833815416992) (lf 138554572242968) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114603743) (lf 963875879145603136) (lf 17114603743) (lf 17114603743))) (node (node (lf 81605370723245044590043142) (lf 141304358953199) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105872015) (lf 131953073610798) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 9150449838557864919070) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876069) (lf 1135039061855010902) (lf 1876069) (lf 1876069))) (node (node (lf 1243039680132513816) (lf 3293443) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 12416639157) (lf 7527046280379342618640) (lf 12416639157) (lf 12416639157)) (node (lf 123709085573325) (lf 7896026214343152943150) (lf 123709085573325) (lf 123709085573325)) (lf 8855504637150434525356)) (node (node (lf 34636831121431) (lf 3350935) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823350956079) (lf 131951864545304) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332287332425) (lf 9372062981116543303732) (lf 53332287332425) (lf 53332287332425)) (lf 66528305913909))) (node (node (node (lf 1155085) (lf 17114833147) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 3383707) (lf 1515687) (lf 1515687)) (node (lf 112163609419908) (lf 819740899725983772) (lf 112163609419908) (lf 112163609419908)) (node (lf 106390194929471084095537232) (lf 1080977173688991816) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 113811198828687) (lf 9445881518900173848766) (lf 113811198828687) (lf 113811198828687)) (node (lf 12953460909) (lf 131955086164035) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 9150593953745941037086) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 1704016) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488019) (lf 3293455) (lf 100615985488019) (lf 100615985488019)) (node (lf 137451571470490) (lf 7600869285471334072336) (lf 137451571470490) (lf 137451571470490)) (node (lf 123709085524113) (lf 8265042160611307880494) (lf 123709085524113) (lf 123709085524113)) (lf 132507192090799)) (node (node (lf 87421577519247) (lf 3539279) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691405471) (lf 1008901980485435416) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622509769) (lf 9150503894947532996662) (lf 123709622509769) (lf 123709622509769)) (lf 1135043461982863588)))) (node (node (node (node (lf 1335431) (lf 113039213253971785714155574) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 3539297) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371810785588751483038) (lf 1144019866924613656) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1826971) (lf 1117024661198012470) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 139105067245805) (lf 112709673787525) (lf 112709673787525)) (node (lf 1342130966965370890) (lf 123156241842200) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 12101532535098593320968) (lf 7084324430306089467934) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9445746397716005191888) (lf 1144046260438679628) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 114909770817679) (lf 141304359002337) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702859460773) (lf 711647907975200784) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448463) (lf 1080966176693501996) (lf 14027448463) (lf 14027448463)) (lf 16040960235)) (node (node (lf 10537361555) (lf 3178785) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187757) (lf 9371864802941729341456) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232775720983) (lf 1080981569990737966) (lf 52232775720983) (lf 52232775720983)) (lf 141303419363561))) (node (node (node (lf 1543626759) (lf 9372063017957162926262) (lf 1543626759) (lf 1543626759)) (node (lf 123705863954589) (lf 3260783) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744829) (lf 16106815512) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980353229) (lf 8265105217603160948794) (lf 16980353229) (lf 16980353229))) (node (node (lf 43431850270727) (lf 9445872510601273245884) (lf 43431850270727) (lf 43431850270727)) (node (lf 1062946280693858444) (lf 1116982328389730334) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893214411) (lf 7084369466302363254814) (lf 13893214411) (lf 13893214411)) (node (lf 13060808272824844976194) (lf 1008923970718318676) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 115459056910483) (lf 9482770506747171569856) (lf 115459056910483) (lf 115459056910483)) (node (lf 135801968320663) (lf 7526974222785304559632) (lf 135801968320663) (lf 135801968320663)) (node (lf 53331750412305) (lf 1080976072298299436) (lf 53331750412305) (lf 53331750412305)) (lf 132507057873101)) (node (node (lf 103914386186381) (lf 3309875) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 9150593946049359642640) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076798002144061571222) (lf 1080966177230372916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958579))) (node (node (node (lf 13490004101) (lf 141303956283577) (lf 13490004101) (lf 13490004101)) (node (lf 12148121765) (lf 3342711) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 1080950782456741916) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 8265105220901695832128) (lf 14967038111) (lf 14967038111))) (node (node (lf 113809185431691) (lf 141304358756543) (lf 113809185431691) (lf 113809185431691)) (node (lf 855780697969049742) (lf 100066497560630) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323595) (lf 1080973872335487006) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906709733) (lf 1144046261780856928) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650343447) (lf 3514795) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 9297933711458680799248) (lf 16711622837) (lf 16711622837)) (node (lf 132505178595529) (lf 8264979110216524578862) (lf 132505178595529) (lf 132505178595529)) (lf 1957999)) (node (node (lf 86441664234464075638292494) (lf 3522881) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 69823216705591) (lf 86867055984664) (lf 69823216705591) (lf 69823216705591)) (node (lf 48933972287513) (lf 9371783759039157452854) (lf 48933972287513) (lf 48933972287513)) (lf 112434676557187077582389332))) (node (node (node (lf 42333143965709) (lf 17114816755) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515685) (lf 3178881) (lf 1515685) (lf 1515685)) (node (lf 14430101705) (lf 7084387479601361141788) (lf 14430101705) (lf 14430101705)) (node (lf 106390194929471083827036192) (lf 1135017065582329928) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 7600842271574581174410) (lf 70927023841377) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174817457) (lf 131955221094478) (lf 16174817457) (lf 16174817457)) (node (lf 8117504253868195217548) (lf 9372062969021915398174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911015) (lf 1998964) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532423) (lf 3227925) (lf 118208171532423) (lf 118208171532423)) (node (lf 33539064504365) (lf 8264961079325340647440) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265082710607389065360) (lf 1080976072432517166) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507191861423)) (node (node (lf 122606218043535) (lf 3260753) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200686117047) (lf 98961684070424) (lf 140200686117047) (lf 140200686117047)) (node (lf 123159866687688) (lf 7896134305132256542774) (lf 123159866687688) (lf 123159866687688)) (lf 1135041812513980596))))) (node (node (node (node (node (lf 548869) (lf 69827109511255) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 3211609) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309471) (lf 1008906378532012056) (lf 105015911309471) (lf 105015911309471)) (node (lf 761931) (lf 1008906378532257846) (lf 761931) (lf 761931))) (node (node (lf 81000834017446539126980612) (lf 2072701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1908913) (lf 10939293720) (lf 1908913) (lf 1908913)) (node (lf 15503909071) (lf 9371846795140289593372) (lf 15503909071) (lf 15503909071)) (node (lf 123710025113761) (lf 9372062992111659581512) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 44531361898509) (lf 70926889590881) (lf 44531361898509) (lf 44531361898509)) (node (lf 1378164162030911540) (lf 1008923975214694486) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 1695823) (lf 8264925065921484406828) (lf 1695823) (lf 1695823)) (lf 16175145189)) (node (node (lf 963870385950048390) (lf 3211543) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311917) (lf 8264979093723850162192) (lf 68723839311917) (lf 68723839311917)) (node (lf 5839167571) (lf 8265069182209072152622) (lf 5839167571) (lf 5839167571)) (lf 140203773255855))) (node (node (node (lf 1089541) (lf 140204444672183) (lf 1089541) (lf 1089541)) (node (lf 35736342700049) (lf 3309923) (lf 35736342700049) (lf 35736342700049)) (node (lf 70922862583869) (lf 112155823800344) (lf 70922862583869) (lf 70922862583869)) (node (lf 1663131) (lf 9372080996614564446262) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 141304224719037) (lf 112710479093893) (lf 112710479093893)) (node (lf 7315234829) (lf 783712101566103580) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 7084333437505344225310) (lf 13490495625) (lf 13490495625)) (node (lf 9445746396616225063072) (lf 8265105228598277226574) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 114909770817677) (lf 141304224751857) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499191) (lf 79170474541072) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 864785692092792876) (lf 16040845519) (lf 16040845519)) (lf 1126030764565946570)) (node (node (lf 12550627475) (lf 3326241) (lf 12550627475) (lf 12550627475)) (node (lf 106115557138605) (lf 9150512881256066826256) (lf 106115557138605) (lf 106115557138605)) (node (lf 119311441748119) (lf 1117024660661141550) (lf 119311441748119) (lf 119311441748119)) (lf 141303419347121))) (node (node (node (lf 11208351879) (lf 70926621139033) (lf 11208351879) (lf 11208351879)) (node (lf 123705863938193) (lf 3195253) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 131955757334552) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510338127) (lf 1080973874617188416) (lf 6510338127) (lf 6510338127))) (node (node (lf 25840603750407) (lf 69827243729007) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228243471) (lf 864785690951942188) (lf 4228243471) (lf 4228243471)) (node (lf 1053955576194228362) (lf 9297978755151535980574) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1925351) (lf 136355548954708) (lf 1925351) (lf 1925351))) (node (node (lf 5704687641) (lf 3187075) (lf 5704687641) (lf 5704687641)) (node (lf 9076653869361651826838) (lf 7084261372214724771856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12396644407632502292552) (lf 1080987067414741036) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 132507057823917)) (node (node (lf 846764701413228684) (lf 3277117) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356244527) (lf 9372062961325334003728) (lf 35738356244527) (lf 35738356244527)) (node (lf 48934106603545) (lf 1008905279020630068) (lf 48934106603545) (lf 48934106603545)) (lf 16846348531))) (node (node (node (lf 106507) (lf 9445854497302812360920) (lf 106507) (lf 106507)) (node (lf 11745419399) (lf 3219847) (lf 11745419399) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8264916049926136627228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1135039060378615872) (lf 1843297) (lf 1843297))) (node (node (lf 113810124972175) (lf 140204310388927) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664227982) (lf 131953878917178) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 9150512888952648220702) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676901) (lf 1146892) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 499771) (lf 7600842263873569800208) (lf 499771) (lf 499771)) (node (lf 123709085556937) (lf 8265006131814288850990) (lf 123709085556937) (lf 123709085556937)) (lf 13503584176538450182190)) (node (node (lf 105014166282395) (lf 3260741) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216607263) (lf 864785690750451736) (lf 69823216607263) (lf 69823216607263)) (node (lf 66526426767385) (lf 9371810780636921724982) (lf 66526426767385) (lf 66526426767385)) (lf 112434676557187076642734132)))) (node (node (node (node (lf 1161964988416442372) (lf 69826975260727) (lf 1161964988416442372) (lf 1161964988416442372)) (node (lf 1318945) (lf 3342681) (lf 1318945) (lf 1318945)) (node (lf 105015642808479) (lf 102260219002904) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810643) (lf 1080981570527608886) (lf 1810643) (lf 1810643))) (node (node (lf 86321394720907) (lf 68727329366077) (lf 86321394720907) (lf 86321394720907)) (node (lf 8560118009300832780424) (lf 927820693310562320) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 117661570236550) (lf 1080977170736201756) (lf 117661570236550) (lf 117661570236550)) (node (lf 123709890961569) (lf 1008918473160163404) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 44533509398541) (lf 14167680482238421467232) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 131956429054048) (lf 1482805) (lf 1482805)) (node (lf 61029271330831) (lf 7084360466799689891884) (lf 61029271330831) (lf 61029271330831)) (lf 16175145161)) (node (node (lf 5972893719) (lf 3326231) (lf 5972893719) (lf 5972893719)) (node (lf 95507501207548606221221916) (lf 9150449830861283524624) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 133055269986450) (lf 9371873826633658515502) (lf 133055269986450) (lf 133055269986450)) (lf 9372026984762365821102))) (node (node (node (lf 9463472261) (lf 135805995245751) (lf 9463472261) (lf 9463472261)) (node (lf 87045020344130017658339344) (lf 3244397) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96718788228421268288241696) (lf 1117004865827602456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510321749) (lf 9298023806540972556346) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046280383705464964) (lf 139104664527037) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 783715955963707422) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 783713202218582046) (lf 15638143177) (lf 15638143177)) (node (lf 827459) (lf 1080987069696442446) (lf 827459) (lf 827459))) (node (node (lf 7674566190327676371080) (lf 141304224555201) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65425170161687) (lf 1116971880478343184) (lf 65425170161687) (lf 65425170161687)) (node (lf 8781650092566125297806) (lf 9150449846254446313516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13429788191944845590604)) (node (node (lf 2214830093) (lf 3260715) (lf 2214830093) (lf 2214830093)) (node (lf 139101174472861) (lf 131951059697680) (lf 139101174472861) (lf 139101174472861)) (node (lf 14564384919) (lf 9372080992216517935150) (lf 14564384919) (lf 14564384919)) (lf 9445818464107210014896))) (node (node (node (lf 1368199) (lf 136905775554793) (lf 1368199) (lf 1368199)) (node (lf 1008894837821505680) (lf 3342709) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602264933595545760) (lf 131956428505112) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523603999) (lf 7896134310629814681664) (lf 8523603999) (lf 8523603999))) (node (node (lf 81605370651179753903570950) (lf 115457138711701987074490430) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 918829986596020270) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 7379562407478526738462) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925283) (lf 1080987070233313366) (lf 1925283) (lf 1925283))) (node (node (lf 5704687621) (lf 3252619) (lf 5704687621) (lf 5704687621)) (node (lf 4362543157) (lf 6420241635954756255760) (lf 4362543157) (lf 4362543157)) (node (lf 12396644407632502259728) (lf 9372062976718496792620) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 139104127393965)) (node (node (lf 990895282853224588) (lf 3244351) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738356211743) (lf 918820090991050776) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426882121) (lf 1080987067951611956) (lf 66526426882121) (lf 66526426882121)) (lf 68727597867093))) (node (node (node (lf 13624254603) (lf 9445854497302006923448) (lf 13624254603) (lf 13624254603)) (node (lf 466993) (lf 3506557) (lf 466993) (lf 466993)) (node (lf 112713432342661) (lf 1080959578549895196) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332287299617) (lf 1080976074177347656) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 113811198697611) (lf 9445881521099734106302) (lf 113811198697611) (lf 113811198697611)) (node (lf 12953460911) (lf 131954817695811) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301325) (lf 1080981568916996126) (lf 121510062301325) (lf 121510062301325)) (node (lf 1892455) (lf 1540156) (lf 1892455) (lf 1892455))) (node (node (lf 10256777044238889312262) (lf 3211535) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 104466222637210) (lf 1080959577744588816) (lf 104466222637210) (lf 104466222637210)) (node (lf 123709085556881) (lf 7527172397661583638574) (lf 123709085556881) (lf 123709085556881)) (lf 110621361574202983892762670)) (node (node (lf 105014166282383) (lf 3424585) (lf 105014166282383) (lf 105014166282383)) (node (lf 96114251527134608856825886) (lf 131952938418200) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 103972048106303450790821912) (lf 7896125297933001785398) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 139104933028069)))) (node (node (node (node (lf 1335429) (lf 113039213253971786519593014) (lf 1335429) (lf 1335429)) (node (lf 53328528793629) (lf 3375457) (lf 53328528793629) (lf 53328528793629)) (node (lf 7084410014100092207262) (lf 963875879145439256) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1827027) (lf 1080987068085829686) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093899) (lf 114852565098911132447113276) (lf 112710479093899) (lf 112710479093899)) (node (lf 1342130966160048138) (lf 94568939094040) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1646665) (lf 1135039057962696732) (lf 1646665) (lf 1646665)) (node (lf 123709622460577) (lf 9150593979034708475980) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 114908697059469) (lf 14167680482238152835136) (lf 114908697059469) (lf 114908697059469)) (node (lf 958517) (lf 139654083887171) (lf 958517) (lf 958517)) (node (lf 131405666967755) (lf 1080963977670213676) (lf 131405666967755) (lf 131405666967755)) (lf 7449976939)) (node (node (lf 2080612379) (lf 3440927) (lf 2080612379) (lf 2080612379)) (node (lf 95509714816837451367415836) (lf 8265060158517142978576) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852466261) (lf 1116988373153251374) (lf 7852466261) (lf 7852466261)) (lf 141303419363565))) (node (node (node (lf 13221798021) (lf 9372063017957968363702) (lf 13221798021) (lf 13221798021)) (node (lf 87046201075363972785569808) (lf 3162479) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691421881) (lf 131955220398104) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101305037) (lf 1080977172749467706) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 9445872513900345131196) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 1008893184392585246) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443753096) (lf 9150368773764572102686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 942187) (lf 1135039061318139982) (lf 942187) (lf 942187))) (node (node (lf 7674638256168252833928) (lf 141303419248833) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 6346382602065745772560) (lf 105015642742935) (lf 105015642742935)) (node (lf 44535523155985) (lf 7600977387255553949740) (lf 44535523155985) (lf 44535523155985)) (lf 110016824868412175078228012)) (node (node (lf 85837127663781805736280076) (lf 3195187) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7084401006900703232156) (lf 1080981567977472016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16577716439) (lf 1080963978207084596) (lf 16577716439) (lf 16577716439)) (lf 9445818463007429755056))) (node (node (node (lf 9731907719) (lf 141303956299961) (lf 9731907719) (lf 9731907719)) (node (lf 1008911880453062800) (lf 3252619) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 565315) (lf 139654083887128) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 131954280923200) (lf 15101321375) (lf 15101321375))) (node (node (lf 81605370723245044522893318) (lf 141304358953183) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458746023) (lf 1144009973803499566) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468941) (lf 9371810767442782191646) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852630117) (lf 1144046261109768278) (lf 7852630117) (lf 7852630117))) (node (node (lf 1243039680132481028) (lf 3318163) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 12953526455) (lf 7600833256674315042832) (lf 12953526455) (lf 12953526455)) (node (lf 132505178595533) (lf 1080963977804431406) (lf 132505178595533) (lf 132505178595533)) (lf 9298240007368015970476)) (node (node (lf 34636831121423) (lf 3375425) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823350956063) (lf 783713199668314136) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769429) (lf 7896044233139708969014) (lf 66526963769429) (lf 66526963769429)) (lf 68727329300565))) (node (node (node (lf 42333143932939) (lf 16980599027) (lf 42333143932939) (lf 42333143932939)) (node (lf 1368201) (lf 3408255) (lf 1368201) (lf 1368201)) (node (lf 1026932878649892996) (lf 7896026204447548293148) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 106389051217826615441096736) (lf 1008916274136907848) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 6420178585566483398790) (lf 9408965512754617893054) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 1117004868713644108) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 1117024659587399710) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908967) (lf 1769560) (lf 1908967) (lf 1908967))) (node (node (lf 118208171532435) (lf 3326223) (lf 118208171532435) (lf 118208171532435)) (node (lf 137451705688218) (lf 9371756716550672252944) (lf 137451705688218) (lf 137451705688218)) (node (lf 132505178546321) (lf 1080973873409228846) (lf 132505178546321) (lf 132505178546321)) (lf 140203907735783)) (node (node (lf 105014032031895) (lf 3178833) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200686117051) (lf 131953072652312) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904298930391) (lf 9298077847537477845046) (lf 136904298930391) (lf 136904298930391)) (lf 9298276040563618513076)))) (node (node (node (node (lf 1204363) (lf 113039213249465437307715638) (lf 1204363) (lf 1204363)) (node (lf 35736342749201) (lf 3162467) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588483047582) (lf 918844280247222296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1728715) (lf 1135039059707527222) (lf 1728715) (lf 1728715))) (node (node (lf 95118293082253) (lf 139105067245757) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 123151745310744) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 7527046288075924013086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8302034753247350751392) (lf 9372062994310682837068) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114910844559503) (lf 141304358969585) (lf 114910844559503) (lf 114910844559503)) (node (lf 103366442524836) (lf 774698303697911824) (lf 103366442524836) (lf 103366442524836)) (node (lf 131405666967695) (lf 9297996777246626889772) (lf 131405666967695) (lf 131405666967695)) (lf 16846266603)) (node (node (lf 12550643867) (lf 3211553) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472891) (lf 927820693713305616) (lf 139101174472891) (lf 139101174472891)) (node (lf 65426915254295) (lf 9371909855430677545006) (lf 65426915254295) (lf 65426915254295)) (lf 141303419363537))) (node (node (node (lf 9666265043505212620807) (lf 9372058511608756486326) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 106113677910161) (lf 3285391) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691389089) (lf 136347495596056) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 1080987068354265146) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603766799) (lf 2089087) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877965025420) (lf 810742501865848876) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15772262603) (lf 7527091324072197799966) (lf 15772262603) (lf 15772262603)) (node (lf 1892581) (lf 131955757334612) (lf 1892581) (lf 1892581))) (node (node (lf 1946361861) (lf 9482770506746634698944) (lf 1946361861) (lf 1946361861)) (node (lf 855785096552431766) (lf 7600761199080276983824) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53331750395977) (lf 9371864818334892130348) (lf 53331750395977) (lf 53331750395977)) (lf 139104127639757)) (node (node (lf 103914654638221) (lf 3326259) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298010295745849426076) (lf 9371954874934276915216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1777753) (lf 918833285667848244) (lf 1777753) (lf 1777753)) (lf 974963))) (node (node (node (lf 13490069641) (lf 136905641238745) (lf 13490069641) (lf 13490069641)) (node (lf 11611185285) (lf 3375481) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 9371657643955939688476) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587343) (lf 1080981571198697536) (lf 17114587343) (lf 17114587343))) (node (node (lf 87420906365063) (lf 140204578889967) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731410598) (lf 963870386754863158) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912724082829) (lf 7896125284738862252062) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443580645) (lf 9372063005305799114848) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830836387863) (lf 3424519) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 9371720687753653223440) (lf 16711688377) (lf 16711688377)) (node (lf 114912858284177) (lf 1080966176827719726) (lf 114912858284177) (lf 114912858284177)) (lf 69826438324303)) (node (node (lf 86441664369572614550798350) (lf 3547567) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 69823216705583) (lf 963857187447488536) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526426865689) (lf 864791189650931766) (lf 66526426865689) (lf 66526426865689)) (lf 112434676557187077582389300))) (node (node (node (lf 42334217707533) (lf 17114816747) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351817) (lf 3211649) (lf 1351817) (lf 1351817)) (node (lf 15503843529) (lf 1080966175619760156) (lf 15503843529) (lf 15503843529)) (node (lf 106390194929469984315408416) (lf 1080981571735568456) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 7600842271574581174406) (lf 70927023841345) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686353) (lf 131955220398147) (lf 16174686353) (lf 16174686353)) (node (lf 8707800064226900869260) (lf 6862972516317008347180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023655) (lf 2015350) (lf 2023655) (lf 2023655))) (node (node (lf 118209782210711) (lf 3277077) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064504349) (lf 9297978747454954586128) (lf 33539064504349) (lf 33539064504349)) (node (lf 8855378520966094717072) (lf 9150503890549486485550) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 140203773485263)) (node (node (lf 122608365592727) (lf 3293521) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115691307167) (lf 963869282075574296) (lf 106115691307167) (lf 106115691307167)) (node (lf 136354476007638) (lf 1080977172481032246) (lf 136354476007638) (lf 136354476007638)) (lf 1135043461982748852))))) (node (node (node (node (node (lf 90119) (lf 69827109511223) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 3227993) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911243935) (lf 131953609588760) (lf 105015911243935) (lf 105015911243935)) (node (lf 778267) (lf 131953609834550) (lf 778267) (lf 778267))) (node (node (lf 81000834017453136398098442) (lf 70926889558125) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515657) (lf 79169333690384) (lf 1515657) (lf 1515657)) (node (lf 14430101639) (lf 918820091528314908) (lf 14430101639) (lf 14430101639)) (node (lf 141302345490593) (lf 1080977173957427276) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 44532435656719) (lf 70926889590849) (lf 44532435656719) (lf 44532435656719)) (node (lf 168232929902644) (lf 1008923970718318659) (lf 168232929902644) (lf 168232929902644)) (node (lf 61029271347279) (lf 1080959579623637036) (lf 61029271347279) (lf 61029271347279)) (lf 16712016101)) (node (node (lf 963870386419851398) (lf 3227927) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 68723839311901) (lf 1080966174814453776) (lf 68723839311901) (lf 68723839311901)) (node (lf 16309215443) (lf 1080977171944161326) (lf 16309215443) (lf 16309215443)) (lf 9372026984762366017742))) (node (node (node (lf 106501) (lf 136905775308983) (lf 106501) (lf 106501)) (node (lf 53328528744465) (lf 3342691) (lf 53328528744465) (lf 53328528744465)) (node (lf 70922862583841) (lf 963882476215304216) (lf 70922862583841) (lf 70922862583841)) (node (lf 2056347) (lf 7379562422871689527354) (lf 2056347) (lf 2056347))) (node (node (lf 112711552966797) (lf 141304224653501) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723149) (lf 85767544659996) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564335817) (lf 7379481342685233922078) (lf 14564335817) (lf 14564335817)) (node (lf 843877) (lf 1080981572138221646) (lf 843877) (lf 843877))) (node (node (lf 114910844559501) (lf 141304224751841) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228309015) (lf 963849490866044944) (lf 4228309015) (lf 4228309015)) (node (lf 14966972559) (lf 7896071249239915102252) (lf 14966972559) (lf 14966972559)) (lf 1941613)) (node (node (lf 6862900449933387776138) (lf 3162411) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 9298086833846011674640) (lf 106115557138589) (lf 106115557138589)) (node (lf 14967054551) (lf 1135039059170656302) (lf 14967054551) (lf 14967054551)) (lf 132507057660081))) (node (node (node (lf 1171591) (lf 70926621122649) (lf 1171591) (lf 1171591)) (node (lf 123708011454621) (lf 3228021) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 1117010363385823256) (lf 141300197728433) (lf 141300197728433)) (node (lf 8523620447) (lf 9371846814931498893376) (lf 8523620447) (lf 8523620447))) (node (node (lf 43432789794823) (lf 69826975227967) (lf 43432789794823) (lf 43432789794823)) (node (lf 7449600047) (lf 837765199141748782) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 9371765731446508404766) (lf 1679437) (lf 1679437)) (node (lf 1990887) (lf 138554572243028) (lf 1990887) (lf 1990887))) (node (node (lf 3557007365) (lf 3195139) (lf 3557007365) (lf 3557007365)) (node (lf 1107989974220062870) (lf 7526983229984559317008) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 101553310987325458780586000) (lf 9371954890327439704108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 139104396091597)) (node (node (lf 990879889489084556) (lf 3326269) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356244511) (lf 774704900767711256) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287348809) (lf 131953475616820) (lf 53332287348809) (lf 53332287348809)) (lf 16577880275))) (node (node (node (lf 122891) (lf 9445854497302812360888) (lf 122891) (lf 122891)) (node (lf 15503581351) (lf 3391869) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 1080958479038251036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 1144046259633373248) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 113811198713999) (lf 140204310257855) (lf 113811198713999) (lf 113811198713999)) (node (lf 4362477613) (lf 1008911880586788928) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 131951999221790) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443547845) (lf 1163278) (lf 16443547845) (lf 16443547845))) (node (node (lf 10256632915856673923078) (lf 3293453) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 516155) (lf 783705505637187600) (lf 516155) (lf 516155)) (node (lf 132505178579145) (lf 1080969475362652206) (lf 132505178579145) (lf 132505178579145)) (lf 13503516619794991923246)) (node (node (lf 88521357582479) (lf 3293509) (lf 88521357582479) (lf 88521357582479)) (node (lf 96111964126363120197550110) (lf 918828887084204056) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 103972048137830297584173128) (lf 9371846809433940754486) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 139104933028083)))) (node (node (node (node (lf 1106053) (lf 65428660084791) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 3359067) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551833775) (lf 1008908577555300376) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810635) (lf 9150548930943806783542) (lf 1810635) (lf 1810635))) (node (node (lf 95117487743115) (lf 114852675792889672658419804) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959808045) (lf 1008895936393117712) (lf 3959808045) (lf 3959808045)) (node (lf 126457663258758) (lf 9371873816738053865500) (lf 126457663258758) (lf 126457663258758)) (node (lf 123709890896033) (lf 131955086229580) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79724190736521) (lf 14167680482238421467200) (lf 79724190736521) (lf 79724190736521)) (node (lf 466997) (lf 1117015863829921888) (lf 466997) (lf 466997)) (node (lf 12322920488879407095882) (lf 7527082324569524437036) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 16712016073)) (node (node (lf 48930482233367) (lf 3522841) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714830349899919687724) (lf 7527172381168909221904) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 5973385299) (lf 963865983540953134) (lf 5973385299) (lf 5973385299)) (lf 9372026984762097385646))) (node (node (node (lf 13221568645) (lf 140204310323415) (lf 13221568645) (lf 13221568645)) (node (lf 87046200935750735069642768) (lf 3260781) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 96718788228421268288176160) (lf 113255335444504) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6510321741) (lf 9371810782835944980538) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980976582794) (lf 139104664395965) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 783713201077731358) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 7895990176750040891422) (lf 14564270217) (lf 14564270217)) (node (lf 876647) (lf 9150593980134220103758) (lf 876647) (lf 876647))) (node (node (lf 7674638247921714299016) (lf 141303956250849) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015777091735) (lf 1134986279256260624) (lf 105015777091735) (lf 105015777091735)) (node (lf 1712209) (lf 9298023798844391161900) (lf 1712209) (lf 1712209)) (lf 13429788191944845590572)) (node (node (lf 4093911069) (lf 3309867) (lf 4093911069) (lf 4093911069)) (node (lf 103915996946589) (lf 1116971880478834704) (lf 103915996946589) (lf 103915996946589)) (node (lf 135804250415255) (lf 6863008549512073887796) (lf 135804250415255) (lf 135804250415255)) (lf 8892402629997261095088))) (node (node (node (lf 1677860873) (lf 136905775554777) (lf 1677860873) (lf 1677860873)) (node (lf 1008911880453079196) (lf 3162487) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595480224) (lf 1144037459110920216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321431) (lf 8265069192104676802624) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723237347941498886) (lf 141304358985975) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 927837185984978990) (lf 131404458762415) (lf 131404458762415)) (node (lf 59929625501773) (lf 8265006123018195828766) (lf 59929625501773) (lf 59929625501773)) (node (lf 1990819) (lf 9150593984532266614870) (lf 1990819) (lf 1990819))) (node (node (lf 1243022086335823876) (lf 3260675) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 4362543129) (lf 6862963493724590800912) (lf 4362543129) (lf 4362543129)) (node (lf 12396644407632368042000) (lf 810743596075876398) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 9298240007368016167116)) (node (node (lf 1302559) (lf 3277119) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 963856087935844376) (lf 69823350956087) (lf 69823350956087)) (node (lf 48934106505241) (lf 1135039059573309492) (lf 48934106505241) (lf 48934106505241)) (lf 68727597867061))) (node (node (node (lf 10403045515) (lf 9445854496202495295672) (lf 10403045515) (lf 10403045515)) (node (lf 1368229) (lf 3539325) (lf 1368229) (lf 1368229)) (node (lf 125907571875973) (lf 9371729701549977747484) (lf 125907571875973) (lf 125907571875973)) (node (lf 70925010280481) (lf 9371864833728054919240) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 96217938911367) (lf 9445881521099733975230) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702673) (lf 1008918473160097859) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 9371909846634584522782) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986864231) (lf 1556542) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517546408279848181766) (lf 3244303) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 137451705696443) (lf 9150368766067990708240) (lf 137451705696443) (lf 137451705696443)) (node (lf 132505178579089) (lf 7600959373956556062766) (lf 132505178579089) (lf 132505178579089)) (lf 140203907735787)) (node (node (lf 122606352326799) (lf 3375437) (lf 122606352326799) (lf 122606352326799)) (node (lf 96114251527134608588390430) (lf 1144008871808172056) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 103972048137830297584074776) (lf 8265060179407863906358) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 139104933028021)))) (node (node (node (node (lf 1138823) (lf 113039213253971786519461942) (lf 1138823) (lf 1138823)) (node (lf 18144022437905) (lf 3440993) (lf 18144022437905) (lf 18144022437905)) (node (lf 9371810785588751548590) (lf 1008911876090232856) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1827019) (lf 9150593966940080570422) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 141304224768245) (lf 112711552835723) (lf 112711552835723)) (node (lf 10994736881380318609418) (lf 100066497314840) (lf 10994736881380318609418) (lf 10994736881380318609418)) (node (lf 48933703852101) (lf 1144046257217454108) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441441) (lf 1117024662674407500) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 88520417992841) (lf 14167680481138641207360) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852236853) (lf 1144050655733727352) (lf 7852236853) (lf 7852236853)) (node (lf 14966989007) (lf 7084387488397454164012) (lf 14966989007) (lf 14966989007)) (lf 893035)) (node (node (lf 3959676955) (lf 3490079) (lf 3959676955) (lf 3959676955)) (node (lf 95509714830349899516968988) (lf 1080976070419251216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852433477) (lf 1144009971320127534) (lf 7852433477) (lf 7852433477)) (lf 132507192107217))) (node (node (node (lf 882795696314450053) (lf 9372063017957968232630) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 88521357631633) (lf 3211631) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691421873) (lf 117653516222488) (lf 106115691421873) (lf 106115691421873)) (node (lf 16980386013) (lf 131953878270010) (lf 16980386013) (lf 16980386013))) (node (node (lf 17043571204107) (lf 9445872513900345000124) (lf 17043571204107) (lf 17043571204107)) (node (lf 846773498580074636) (lf 131952335372318) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1663051) (lf 9297942726354516951070) (lf 1663051) (lf 1663051)) (node (lf 876611) (lf 1144046260572897358) (lf 876611) (lf 876611))) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 6420169578360718196752) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750412361) (lf 918828887621337132) (lf 53331750412361) (lf 53331750412361)) (lf 13429788191944442740780)) (node (node (lf 88521223397517) (lf 3227955) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697964) (lf 9371909838938003128336) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14967038103) (lf 837768492375031860) (lf 14967038103) (lf 14967038103)) (lf 1990771))) (node (node (node (lf 13490004103) (lf 136905775325369) (lf 13490004103) (lf 13490004103)) (node (lf 1351843) (lf 3277175) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 6420178592157042720796) (lf 680003) (lf 680003)) (node (lf 14967038159) (lf 1116998268757901376) (lf 14967038159) (lf 14967038159))) (node (node (lf 87420906365067) (lf 141304358953151) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384938639) (lf 837768497676632116) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 7527172388865490616350) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693637) (lf 1117024664016584800) (lf 7315693637) (lf 7315693637))) (node (node (lf 1243039680132513796) (lf 3326211) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 16711622839) (lf 8264916043329066860560) (lf 16711622839) (lf 16711622839)) (node (lf 114912858316945) (lf 9371765740242601426990) (lf 114912858316945) (lf 114912858316945)) (lf 9298226494919463764140)) (node (node (lf 34636696838159) (lf 3440961) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148527) (lf 819741997224149016) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287332377) (lf 1080966177364590646) (lf 53332287332377) (lf 53332287332377)) (lf 68727329300533))) (node (node (node (lf 15944059559941) (lf 16980599019) (lf 15944059559941) (lf 15944059559941)) (node (lf 1908903) (lf 3506559) (lf 1908903) (lf 1908903)) (node (lf 125357748953220) (lf 1080963976596471836) (lf 125357748953220) (lf 125357748953220)) (node (lf 106390194929471084095537184) (lf 131954817794120) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 7600770206283894702214) (lf 2105473) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686381) (lf 1144026466477916236) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 1135039058096914462) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577847527) (lf 1933420) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145171) (lf 3178773) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 819734302656217104) (lf 1548349) (lf 1548349)) (node (lf 132506252353681) (lf 9371846805035894243374) (lf 132506252353681) (lf 132506252353681)) (lf 140203907735759)) (node (node (lf 105014032031887) (lf 3211601) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372719) (lf 1144009971319816216) (lf 106115691372719) (lf 106115691372719)) (node (lf 136903762043081) (lf 9371864823832450269238) (lf 136903762043081) (lf 136903762043081)) (lf 1135043461982863540)))) (node (node (node (node (lf 1335435) (lf 140204444672243) (lf 1335435) (lf 1335435)) (node (lf 53328528793617) (lf 3195235) (lf 53328528793617) (lf 53328528793617)) (node (lf 9371806279240076607646) (lf 1008916274136809496) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2056403) (lf 1144046258962284598) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 139105067180221) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315267629) (lf 16107462680) (lf 7315267629) (lf 7315267629)) (node (lf 14027399365) (lf 1080958479172468766) (lf 14027399365) (lf 14027399365)) (node (lf 9445746397716005191840) (lf 963883575726997582) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 88520417976457) (lf 141304358969569) (lf 88520417976457) (lf 88520417976457)) (node (lf 134153036562613) (lf 819734300642705424) (lf 134153036562613) (lf 134153036562613)) (node (lf 16040714443) (lf 7379562415175108132908) (lf 16040714443) (lf 16040714443)) (lf 15906726091)) (node (node (lf 10671579283) (lf 3244321) (lf 10671579283) (lf 10671579283)) (node (lf 103916399665309) (lf 7896134284241535614992) (lf 103916399665309) (lf 103916399665309)) (node (lf 103367511432038939215151126) (lf 1080987067548958766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303419363505))) (node (node (node (lf 9597689991) (lf 2039929) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954577) (lf 3309935) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691323553) (lf 138546787287064) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353181) (lf 9150593969139103825978) (lf 16980353181) (lf 16980353181))) (node (node (lf 43432789811215) (lf 70927023792239) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 819749701120606252) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 819741999237611550) (lf 13758980235) (lf 13758980235)) (node (lf 1925349) (lf 1144031961552699476) (lf 1925349) (lf 1925349))) (node (node (lf 3557007385) (lf 9482770504547611443392) (lf 3557007385) (lf 3557007385)) (node (lf 1107989974287311014) (lf 8264843985735028801552) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 44535388905489) (lf 1080977171809943596) (lf 44535388905489) (lf 44535388905489)) (lf 130307900154029)) (node (node (lf 121506840682637) (lf 3178813) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808193998979228) (lf 1117024658647875600) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287348821) (lf 1080976072835170356) (lf 53332287348821) (lf 53332287348821)) (lf 16577896691))) (node (node (node (lf 900799099506311300) (lf 136905641107641) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148056197) (lf 3424633) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 6420241642551826022428) (lf 55531042054213) (lf 55531042054213)) (node (lf 14966972575) (lf 1080987068756918336) (lf 14966972575) (lf 14966972575))) (node (node (lf 96216999387271) (lf 140204578889919) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071953480082833550) (lf 1008906383028650038) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130305886871749) (lf 1080976071358775326) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241477) (lf 1135043461646352504) (lf 15638241477) (lf 15638241477))) (node (node (lf 30238247673863) (lf 3178765) (lf 30238247673863) (lf 30238247673863)) (node (lf 1531963) (lf 7084333429808762830864) (lf 1531963) (lf 1531963)) (node (lf 132506252353743) (lf 9371783754641110941742) (lf 132506252353743) (lf 132506252353743)) (lf 69826438291503)) (node (node (lf 86441664369572614550765582) (lf 3178821) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823216705567) (lf 1008893184392282136) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526963769417) (lf 7896071254737473241142) (lf 66526963769417) (lf 66526963769417)) (lf 112434676557187077582258228))) (node (node (node (lf 42334217805837) (lf 17114816699) (lf 42334217805837) (lf 42334217805837)) (node (lf 1908901) (lf 3244417) (lf 1908901) (lf 1908901)) (node (lf 13893181575) (lf 1080969474154692636) (lf 13893181575) (lf 13893181575)) (node (lf 123710025179345) (lf 1080987069293789256) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7600842271574514024582) (lf 70927023808609) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8855301943827497320592) (lf 1117005968225271886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8707854109071898132620) (lf 7084333445201925619756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1892519) (lf 2097280) (lf 1892519) (lf 1892519))) (node (node (lf 819742003734659206) (lf 3293461) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064438813) (lf 9371765723749927010320) (lf 33539064438813) (lf 33539064438813)) (node (lf 8855446076609906966672) (lf 9371864819434403758126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140203773485231)) (node (node (lf 122608365592719) (lf 3342673) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200686117039) (lf 918834384642424856) (lf 140200686117039) (lf 140200686117039)) (node (lf 136354006221000) (lf 9150512902146787754038) (lf 136354006221000) (lf 136354006221000)) (lf 2023543))))))
set_option maxRecDepth 524288 in
private def fstP : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56c701499394e6264a0c1c1830032061a058c0b11dc942561c790939366298c4df509180721bf42d5851b0925408e01d9022a11f1aa403282989fdf1aac353883f10b23fbc40a45a58b4a1f0c2c6508d85e6114a1f9c3f31ddd3d4e7a98ee69f233e443a747f38fe61fec1ad886ca11725644de50898bce421e4f0908594ca281221dc43b1ddd236646c8ef8a107413c4ef411182223b9a840ca2d20ff2954523507d92b225d23cdc79b1df140e64dc82a5207141ee82d87e092a325444b844e189c23b9283ccee51dce01a40545077930e08bc4a6899ea0eb00040c781d302cd1e1e3c38ef89fa33f444d9507392b226c2838ce15104a3b5a837cb0f104a2b7a836c653203541ae17b87aea0d326a4833ca65146d264631d87f292b7256c4c84fe18a0a3c5a7afc7bb06ce3d7c81a8fe0a0cb16fc7635063917e3b6a830c6f91df121a63e187fa90cb21941448868a0670dac44f9032a0bf27d4186905081ef03dc773505d8fb6416e4f28a3d149141668278a28a0af09d413484b50921415631a869b0c2e13fa7f6cfed13051ec63d882850f55414e368801b09254146183904f928a26ca826c9bd0fba256452641e583ca3baa825c6f90f2a1c6c3c4504994c6277a823ca55136d41164b89043947a273a820c0030e2e0a8c14c47378e6e28be4a88a2ea07f28a4396503da06a0a6281dcfbd14a140e614c903792a226b281ac9b714aa26aa819c7c50e3a220a817d02f1dcd40c6336822ea05f011c37e85b50a4e124a7f0c2c71fc140b61b28298a05728f44dc5027a04e0ee2814c6650a9d409e1db81a9053a021a812c7bf109620d2811c1d102cd04460348111008e14a407b502194c6260a80fc0470a52124a80ec1111dcd406e31a869aa033222c80bc2a30e6940560c7866f0bdd404e2c886d908c140463dc884310253e6e3dc8f9aa01f1c543b1500d800205a41f1816c81fb000c38c829481f703ec00b80fca017021c804ca3112cf284c4b350078e2e000c802c2950e62400e4d38a6314514006001800102d23f7c06a4fff9fbe03327fec66b0a8925564aa8a0a9ff721f43684f6d9eda28727eac6fd0b563f5249ec93d1dfd24fe49f8efe9ff308cc4c18a6313353fde51e89fa9feb261c52a89cc8f2f1e5c77b484f909e3bd27e5cfcb0d7a3f9a7f9c9f51fe3298c4b54fef91823bfa7f6ca631405236646c8eee9fcb1b8c77b44a1894216b4248404b80963f927f5c4e100da13122b1c56302653fa6067876912e725cc5098a3e9fcf14142848ef31fcb127c247479d8f3a3bca7f1c7310e5a0a7444283be9f470d947d14fc98f6e1eec7e44fe180061c6414d4fdf92de3f7652a89869fb725644c64fc99f923bea41ec83d1df93f66135828c9faf048c17b80a89fab12842484fd38dbe1bac1464fd194c6290a7e7ca5314aa28e27e6c9bb131605b27d1c7bb1f453f2e2848ef309d2127c23a4fc98dce1b427e3c4c70e593eb637b8fac9f8b158c7794fc380060a7415a82990e2e3bda50fc7b90daa25264a48a1f0d753f063de830a9f7f26147deca6513693eee2cc859d1dea1284245498b92aa262a7dccefd0dee239441e86cb0f213ede4af8fb594c6269a7d8cfb1135d3da61b28f689f6726ec7d8c0cf1f5f25544b94fad91ca1e427d5c6a90d4e3ea645e87629f4f0c447d2c18d02a93e8e18983089f430bd40974f9f93523e76532896c9f37210c40c4f998d523e5e14e82949f2b012c7744f7b9ef63ba27c9c66b108a179a7c8c6cb0fe53e3e53289a889eb005c00784f501613e3618a83089f171aac1df83bb1f130c341af83089f0f0dac44f83ba9f0b04440f682529f071aac7c0c36506113dfe0c5815288831104775485390a63bf27bec71b0f2a1d427bdc0431dcd3de60d682349eef05840aa4f7592b2255a7b9c79905923be27b8c2fd025d3dbe4a18f6d94c627d27b5ceb31d5a242c7284f6985420a627b3cf671df1107620e8eee9ecf1c6c3ca878c9ecb1fcc77d404980923ba27b1cee91dde3bac0f482528d2f1a5c77540df85de015406f812e9ec324f42fc89389ebf0c9c1854f5d820a033a7adc4f51dc93d66354829d056a0a640328ee49eaf1094444838e9eab003c25884e708e93d4e24a85050b32011c2464f5180523c942698f4f93d202244b4c95912d13d3637b851d0f2e1e2a3d1c6e10f4622843a84f4b8052063c2c981ad02a13d263d18ef69e8f230c21283ee9e8b1efc37086d09e870634015859302a13cfe22a80251e7d3d060158f3f8b26119a79ec00702e13cee3de881c9e7316642ce848d094e3bd279bc311029d3cd618883069e670fc44e68f31929a261c0b54f2f8e321aea796c033035a3b9240bc8170d62206a795c8850b2a1f6c3ef86d5062e229e77b88a71dd93ca602385290df2123a793c6ed0dde3be42948047091d3c96014845509a61b5c2324f2389423bd2790c6ab0d6a1cd278fc7b9062a0ca41834f1d88aa1b642c884cd08c13c6e38c82c706c60a841494f198e2a3c0208ac1150afd3c5e38c82c70ed93c563dd86ba9e27125424f84a71de23bd42c884669e23011c28d80f89e1f1154786c59308c13c2e021811b03ce03da784c2c706c60a4a045c2a70366021e043800301153c1e0808115024a3b9c77582cb01a70754068c0d1000e034a782c4c709a615fc781c1151dc93c0636b84cb0e59) (ReplayFast.packedGroup 6 0x20b64168efc904b209477e482b90563bf2199cefd06663ba21a0c7ff02b20f041a0441188223bba0bcc1791dd10cfe3ff83c1067d0d0e3ff815906850d1e0ac83c10ffe0d1a198cefd06623bba197ceef065e3ba2202c4051ddd0cde77e83371ddd10362068eee8807100c777440f881e3bba0bbc1771dd10fde1fb8eee927324e477f4f2b9e563bfa794cef91e523b9a087cee7021e3b927c2ceeb1dce3bbc7c28ee483db3bbc77581ed1dcd14862908ee685b33bbc77c82d91dcd147677c8ee70a3a3bca022c0451dcd00fe01f8ee6808f011c773434587821ffc0ac8344867b05641e0833c863b0ddc18e43218f960c8218fc3770f960c7a15bc07306ee0ada01bc45900e600da3d4ceff0f523bca3d2ceff0f4a3bda7b9cf731ded10fe775843f1ddd111677684451dd50b4677c82d11dcd046677581191dcd10de77684371ddd0b3e77782cf1df11e8677c87a11de51e9e77b87a71de5048e77581231dc904ae775812b1de50476779811d1dcd044e77281131dcd111e77f84471dd9049e77281271de50b3677782cd1dcd13d677b8ef109ea3b9249dc93b1dfd1fd63fa8efa8ff71fec77d47fd8ffa3bea3fbc7f71df53df677f8ef91efa3bda1ddc3bb1dd90ee61dc8eec876f0edc77647518ea23bda3abc7571ded3e2e7c58eec8e9b1d3477b47498e923bda7d0c0b50a5e01cc7d0409d813a3b92154ceed05523b92158ceed05623bda155cef705563bb2156cef7055a3b92157ceed055e3b92159cee505663bda15ac2b51ded0ae6393837705711fae3f58efa87630ec477643a7874e3bb2191c3770f960c8a1cfc39f1dd90ebe1d78eec874b0e9477641f19dde07c477541e583ca3bba221ceeb08863bb221eceeb087a3bba80eceeb203a3b9211bc2371dd506f67768ee5037a3baa347cef30d1e3baa34cceff1dd61a6477946959dd63bcc34a8ef482373bac773811b1de53c2e7758ee91dce3c2c77945fd8bfa3bd20bfc17f1dd106060c08ee8830f061c774486b8b7a1f2c3ff886a896b16f422c852f096917ee2fd8ef48b03160477946038c063bd22ffc5ff1de911d623a8ef088e711cc778447788ee3bc2379c6f31df91bde77c86f71df91bee37d8ef88f7f3bec3df8efc91cb3bf477788e51df116be7748efd0b5e3bd22dccee90b723bf219ccee91dde0ce477e484f9df6213c77e45ab8b563bd23c5c78b1df11d3e3a78ef6885f10bc77b47538ea63bda2bfc57f1de504567738ee5022a3bca782cee71e0a3bca2bec57d1de51cee39d8ef68e7f1cfc77b473d8e7a3bda2aac5551de5154e2a98ef28aaf155c77945518aa23bca2b6c56d1de515ae2b58ef28adf15bc77944f39de213cc77244f19de213c477b44e59de2139477944e189c23bc226fcef109be3bda26ccef309b23bc2273cef11de6139c77b4097812e3b923a1c7431ded13de77284f71ded13ae77b84eb1de5136e77984db1ded1d2e3a58ef68ad315a477944ff80e61c9c29784fe8a07116403987270a5e140a04dc09b1dc9138e77b84e31dc9137677284dd1de513e639384590a5e13e2277cef71dca13bc7794f5b9de23d6c77b446b88d63bc2274cef11de613a477245678ace3bca2b2c5651de50af6039872706ee0af2479c8f70eb61ffc1e088f29fcb3f94778402f805e3bc2236c46d1de13cb67968ef08dcf3bec3738ef09eab3bc477a8ef31eaa3bda7a6cef71dce3bf47798f4d1df143d637790f3918e3c5a824d049130543c600786f5092143be0e9818b02cd43b613182dca1d7003c37a848e8df3003c37c8492a1d3062c81150e78dde231c3b250e5857e03d607a8ee6a1c70c5486f90d302ad43867e887e2a1bf1eec18a8306a1bb1154234853d08cd16ae2d58efca1b705544acc959130143660c58bd6a1af10444778627040d06260c48ee8926f24dc77f50d580ce0a6a1c4c38902a942ee44690baa1a7413c4bb46018c023bd2868c3650525433e0a8816d219b40844bb438987121cba865c03b031643260e88168a18f1bbc80750c589961512861c7430f6940968128efc877f0efc77650198e2e4062860c32702cd42fe19a832f051942f638a872ca1771eec18a87e31fa20c2285cca63128520d641a8efc87eb0fd477750b78a6639b2419c8331df942d638a888b0e5d41ae2ad906a907320e477e50b38a3212d2858c717052542be3778f2ea15b06442f450ab8f7a1aea203c4071ddd06160c28ee8a1531c5c37790a785921d9a1dec3bd1dd9237e77e88df1ddd253601d800c928b28745108945129a277c4d580fd08cd3fa6384870d0ea51b8e01986e308e91d6603382c90e323fa23aac0330dc611e215aceed056a3b92238cef30f66133438681cd88e23bc2098c131050604b20e2c1cd0c260712217c7590d7e1d52216c013003a02a2136c42d04da10ba077c0ef01d2008a021c04300d2008a41dc6c50d9620ca41bc8370d8e20ea852c51b091d428e2cc859d09261bf637e8efc98bb1b5c26982a50e61316625d865d0c51315e308860b11e21bdc47743d198b2315c63783d118b9315e1e983d518ad31666408c6b07ca3162850c27f050a0ae2053c033014e11e284cc5f92131060e0c18ee8a13f3a5c4858e92a13b240477089031dad240648589011db5426e0e780fb1dce426c5b680c91745426e05f80bd1b0d42662ac869aa12f073c0c18ee902ba)) (q (ReplayFast.packedGroup 6 0x2d417041b79dd606dc77241b99dda06e477543a187423bb20e0ceed03823baa0dfceeb037e3b920e1ceed03863b920ddceed03763b92049c0931dc9025604a8ee4811b0234772492b92563bfa48cc9191dfd226677688991dfd22de47b87cb06ee22da44eceed113a3bea44bceff112e3bea44dcefb11363bda455cef711563bea3f3c7e71df50e8e1d18eec914b3bb477f88a51df522be77d88af1dd922c677688b11ded0ece1d98eec915b3bb477b88ad1df5227e776889f1ded02ce0598ee4815f02bc77240a981523b92056c0ad1dc91e8e77d8eff1dee1e8c779417582ea3ba209cc1391dd104de09b8ee8876b0ed477647f98ff23bea103c20d016a0f041034201841a056405a83c10401071e039820d038d07160398377041a071219aceef066a3ba219dcefd06763ba216bcef905ae3b9a16aceef05aa3be242ecef510ba3bea426cefb109a3bf2016c02d1dc912a62548ef28947128c77845598ab23bca2b9c5731de512b62568ef489673bd42598ef08ae315c47794f459dee3bec7a28efc8f8f1f1c77e47c58f8a3bf23bac7751df11e4e77c87931ded1ce639c8ef68e8f1d1c77b47ad91ee1d6c39387ac8f6323dc393852f0eb61ec23dac8f70a5e1c9c3da455b8ab63bca2afc55f1de51fb63f68efa8fe31fc477d47418e823bda36ec6dd1df51ba63748efa8dc33bec3708ef68e8b1d1477b46db8db63bda372c6e51ded11be2378ef08dd71bac77846df8dbe3bc2055c0ab1dc911e623c8ef0813f027c77244ed9de613b4772409981323b92052c0a51dc9028e0518ee480673bc40198ee480d33b9c0348ee48de31bc477c479f9df21e7c77f47999df21e6477b48d991b23bfa28acef90a2a3bca3b9c7731df11dc63b88ef88edf1dbc77c47979df21e5c77945ad9dd216b477a44a5894a3bc2257c4af1de912ae2558ef29e273c4c7794f239e463bc224fcef1093e3bca253cef5094e3bca172c3c1016a1d6c172437386ee0dca1b7c37707820dba793cf271dcd0b4e77782d31dcd04ee0ac813a89633bd477984b11de13c467738f111de53ce679c8ef28f5723dc393875b0a5e1eaa3d7c7270eb614bc3d742bb80e61c9c15d48b391ee1c9c3e588b2916b23dc1bb87cb0e4e22d23bfc77f1df11df63be8ef88e471c8c77c471f8e3e3bda38ec71d1ded1c863908ef88e373be438d8ef69eb33bb47ac8ef688a723dc1bb820d08a50fe61fc8eee87570eac776439b87363bb2228c8f7041a0f04228493192623bfa499c9331dfd0ea61d48eec87330e64776440188023bba225c8f707820ddc225423984723baa120c2411dd50fee1fd8eee886b3bb421a8eee9243248477f439d873a3bb2226c8f7041a0f041bb844c889f23dc1e08377041a113a1d6c3ad1dd9091e1238eea88733bb477584391ddd09261248eea87fb0ff47774935926a3bfa496c92d1dfd24a64948efe87ff0ffc777424f849e3baa129c2531dd509461288eea84ab0954775424d849a3baa2c1c5831de515e62bc8ef28af715ec779494192823bfa469ceff1df2234c77e48a99dfe22a4776479b8f363bfa48ec91d1dfd1a5e77f86971de924964928efe88933bfc77584491dd9212e77f8efd10963bea450ceff1dee228477d48599dfe3bd442c8efa91473bfc4518efa90c33bfc4308ef491af3bbc77f88d71df9214e77f88531de91e5677f8ef90f2a3bda220ceff08823bba21dceff08763bb2453c8a71dfd3d2677f8f491de51e7677f879d1df11a4e77f8ef50d263bca20ac4151ddd03fe07f8ee68d0f3bfc3438eea8b533bf42d48ef48b6b16d477e48d59dfe235477e48e39df2238c77e45b78b6e3ba20feceef03fa3ba20f5ceeb03d63ba20fdcee903f63b9a474cef911d23bba473ceef11ce3bf20ffceef03fe3b9a46dceef11b63bfa342ceeb0d0a3bca341cef50d063baa0f7ceeb03de3b9a2d3c5a71de91a0677f86811de919fe77a867f1de513f622c80730a5e1c9c27e48bb91ee1f2c1bb8727117522e647b872706ee22e2280c45900e61c9c28044fb88b201cc29784fa8487090c7754245848a3baa071c0e31dcd037606e8ee6847b08f47754133841a14bc05a8132826b01cc297820d026904c610680730a5e02d4098412d816a14bc039820d025904be05a852f00e604ba7b8c0b500e614bc7b845618ac23bca06fc0730a5e037a08fceeb023e3b9208bceeb022e3b9a094cef302523baa2aec55d1de502860508ee48aef15dc77940d781ae3b9a047c08f1dc915d62ba8ef2824b3bac77981251dc93c0e7738f031de5048677281211de502460488ee481b7036c7734f619dfe3d8477a441988323bba20fc41f1ddd0dd61e0837486db0f041bb836c839701cc1bb81ca83930ddc10681c88f931ffc3e587c886e30f041bb83708e4b1c9c3ad87248f031e0477c47778eee3be2291cef90a463b9a295cef90a563b9a28fc51f1df11e163c28ef881e703cc773477b8ef63be2292c5251df114b605a875b0a5e14b2078c0f11dcd03960728ee681c3038477340eb81d63b9a073c0e71dcd146677c85191de514a677c85291dcd144e2898ef28a373bcc28d8ee68a2f145c77945278a4e3b9a07cc0f91dcd106e20d8eee9ecf3bfc7b38ef68f131e2477c478d8f1a3be23c8c7911df11e3e3c78ef881f703ec7734f079de63c1c7724837906e3bf2418c8311df9) (ReplayFast.packedGroup 6 0x88410b8c61193618e432a90a1020e1a74078839f1a4614e468f50a1a0d62d441108c61042e326c0cc8f911a4e005c00790a1015a040c02350a18caa15942a98d1f1a463d4c1018f949f2341ac0c5800f1f2217cc84c908d20d63dec0bd8c9b042e2d442b68131013d426668f8d251a42116c239506ba12241ac0235091848a4236630907182823492836c5f308ed41ae5a8906d20d6326c05f8d231f2a121c0ae8d26a0df176c692506d9f221a52835c017001e08ec11f8b51020a02a282acd27090e348a7c8cf95031a2f9277ec5e117c93be61648cfe8f530bbc16f45778dfe1bf483085050a121ea477a8b510aea15dc6948ef91a5e246443988ed11d6198432c8c9b1a4e12340648f9519fe05942078d108f53418428486ff0dfa34c445f87610f520b7c67f4efb88b6349277cc631110a418428686ff0e061b1435e8ef516a215bc17e85750eae1eb468f891d1a5a177c3808673142e29844f6849b00a62f9277ac0c1017e33fc64d82f105c6104a778c79d0eea23ec6984ee985fa04d252ec0470921161617e8562873f12542f985f90b0a34945f28d2d1a560e7c7748d2f0f9a297432986a10c7205046304ee99a5a18dc35086190ca6195452e8c9b0fa622dc1078d0d07623182772ca2508ca29de50989e694bb34b46938d31100a1bdc500c7bf1065161668f8be50bf217cc2c28d2a91971b2c7b245858e1a0e7c3d982fd16a2088410b8c61193618e432a86a0873f34b46938d251256248c6978d310f9a20143df88330d7a3d9204ccc9b0ca2085c1078b5118c234ac31c892b124624bc34e8d2f1a6234b41cf887106a2161469287cd0c6602642f98d1e8133125438080991092223c52f8a6114d5193624a84c708b6167e7f281cc8b0b326c7728d2681330bf43d7828b0e0a04d404c809f08ea132c690439f925e34b41a88c9b124634c4326892b1a5e21c43bd87951196106c53b8a71143229cc5008a5d0b0a347c38088490f9e22341cf8d0c8b0b19342f98d251a4e16140ae88050b3d3b960ae880511ef0ce40c1483b8b96349a3ffc4cd1a4213ec31a863d049d1d6e2668fe48df33e542d6818487831d6c1e090ec841b1be477c40b591ee08343ff80b521ad14be41d8efc88e323dc3ad852f08e1029e77280a71de1169677d8ef50b4a3ba262bc8f70782315a77bcefb1f223bda7f4cfe91ded1d567788ef70eaa3b921bbc8f7041a0ddc84646e39de23b943718ef68e4f1c9c1bb90a09ddf3bbc85f8ee89de723dc29790c29dcf3bcc77a8ee721223bf2825c7270eb641aa077c0ef1dcd010e7748ee700863b922decef3214a3b9a216c42d1dc9116677c85bd08b242ca7f7cef51fde3bea813c8f721313bb68138eeca04b41c477e4eff9df6409477f501f9df23bdc8258efe9dd73be480f8ee682233be477281111dd540be8178efc8fe71ffc47b8efb0b7a1fca039c5bd00e61c9c29788f720a940ce7778ef71dda40cc77e505791ee16f4297906ca03716f447b852f203526464c88efa90d321a477d4feba0de3bf27f3c52f0b7a116482b44a19dd23bd42508ef08ac7083405a85629fc73bc47f58ee49f733bbc7dc8ef89f973bc47e58ee49faf3bac7eb8ee49fab3f9c7784fd39dea3bf47ea8ef09f933f4c7784fad9dde3bf47d68ef89f773eec7784fc39f923bc27c3cfe31dd923be7728fc31dd9012e7748ef300963bc2352c5bd041a23dc29786a4847708ec775423f847e3baa0f4ceeb1dde07a477441f99dd23bbc0fc8ee682e705cc77441e79dd63ba40f38ee68d4323dc297820d0d411a6e2de88f70a5e1a6a34fc8f7041a16f434f46a3841a16f447b852f0d45081647b87ff078223ba0acc20d02b20f04102469d8b7a0834297869c841705641e080b50415080e1068159016a080a104c20d02b20f0405a82088d233bfc3488eea8d1b3bd43468eea8d173bd43458efe8d133bd43448ef28497092c775492392463bfa48dc91b1dfd23b647b875b07821ffc47648f58eb60f043ff88f491e323dc3ad83c111e123ae47b875b0ffe23aa205c40b1ddd07ce77481f31dcd07d677781f51dd107de77781f71dcd078677581e11dd1078e77581e31dcd234677f88d11ddd233e77e88cf1dfd237677c88dd1df9238677c88e11ddd21be77b8eef1f0e3bb2035c06b1dc901c60388ee680df01bc773406d80da3b921b4ceef06d23bb21b5ceef06d63bb23bcc7791df11e0e3c18ef88827104c777440988123bba074c0e91dcd03b60768ee681b30364773417d82fa3ba2417c82f1df9168e77a85a31df920a64148efc9047208c77e45f58bea3bd22f9c5f31de916ce2d98ee882f705ec77445bb8ffe16f40ac85ba8b43168477a45b18b623bf220bc4171ddd1f2e2de87cb11ee21ba433c8f70ffe1f2c433486d91ee1ffc2de886c923f247c77f4927924e3bfa497c92f1dfd209e4138efc90cb16f43e587ff11ee2192410c8211df9207e40f8efc8bf317e477a45f78bee3bd23e0c7c11df51f0e3e18efa8fdf1fbc77d47e98fd23bea431ceff10c63bd242bcef510ae3bf242acefd10aa3bfa18cceed06323bea42dcefb10b63bfa428cefd10a23bea42fcefb10be3bd218dcefb06363bb2018c0311dc900d601a8ef085bb0f043ad82dc85b70f0405a82da8f6723dc3ad852f0f650b8e3ad80b507820b8a16fc75b016a0b7a170c75b0782))) (q (q (ReplayFast.packedGroup 6 0x347c8378be49de323fc3bb8d3094d7079c07a8a5f803a06024f8c04f13d634a431a85f30d2e1a0c2fc8d251a5a27c452f84930d7a1b1c37e906110821ec43a38f6494bf2b0c25d847d09f21d0c3a3873b0f3234bc36887cd11f21f043df88eb1a6127c63d987b520c21d1c2498d2f0eee23e469849eb8132348c29d817b96a205e65f281790b16017424a8d2302021f5469582fd1a4a0504630809f046e04bc0bd4849942628c23eac2450f5331848388be4873f24bc1cf8d2c8b17348c68f8537212234a21a8c7051de505e65f2811b0ad2013c24790610dfe1ea477c40998cca02645a8822704aa094c32f81990976150c68f8d2b08fa05e431e804f158613e427d87430e76029404a80231a4a165c368858b04371f0431440f1861a055a04cc557020212ec2828665098e34ac04c80f1043614b468f85490eee27dc698895314ca0d447918a2b0dae1c5c39840998aae026408084bb0cca131c027860b0cae197c32e8d271936093c69885cb02ba06a404f818709fe021c192874712be34bc53188fb136624ec86f88588f1f34943c78d290c5a05146868d1f0bf6014c3ea884910b219f42cb8a1714c227b424c48499a5634a4316856f0aaa2d441298d230cb6191433a8a1714c227b424c85970fd21fc442787ef1a5e23ec698884911e607b420980c119fd21265618ef10ede1b423eacd290a6e150c6918b510cae03c23c7cd25028a34341ad814118c2013c34a86970bea091411d85f91a4e2d4464d8d1f0a72057469181811a5612ec009870b0f1e11dc37386eb06411e3e02781451a1a050463087ff092206f4830831d04f21eca244cd2707c31714692439f8bba34921a8c7470f2a23ec697417b9a5234ac2828d1f098e0374027824f0352021c4af896314c6295451a89a713c60d440bd8d311936347c386807101fe0afc1cf87af05b20f7c858439f9a62347c38684c71a522b1426f8747096a00a4697846508c623ec3ea885912750d4668f8d2b0e1a1414263804f158a22f41a8807101fe0afc3bc87af09be00a423286a70d521d921a8c0dd02f5086e06e901d01e2347c6948d23097603940bdc7ff02f334942eb8f2281e3131c694810101ba013c2f085371a4612ec078901d01ca039c12787ff19fe06a4043895f14c6019451a89a70a523f4c37782c70e321d8c14c88bd027b0d7c20d40f19a5234ac17e85371a4612ec2f0849502020374027852d20c21ddc3bd84910b3216b42d5803b01e204bc04f824f039e019c066896f14aa261c195817081e333fc69884c704ea0a1c0788c9b07ca0d0c20e40f1823e018c01d8101039e08dc0668c6112d6298c4af813d010903760788b510133037402e8d1f013234a410d853d0a6e326c6908d2301ca197c0bc40999a5603c45a880dd00ba347c02780991a4614c4690863502f63d4c69383510c9e1a821a8c04f01e22d4406e805d1a3e026469185311a4218d40c8817b1ea6349c692810f00b2248c497892b1a6234b469783510e0221c431987cd1092297c5308a6b111e140c373906c82f7348c2bb848e813303c45a880dd00ba01643288099213205e60788b510262037402e8059009e2b0c04f84bb012231842968023041e418464d8491033e080c0ba40f1809e2b0c1108217044e041c0858c61193634a403486390caa0644350839f1a3e14fc29c8d211a56348c052892301e6008c6988cff031607e40b983e11a21037685080dd1a52086c1118c9b18c2039469185331a4234ac774809e81bb428469582fd026a037469080991a4614c468f8191073d0266695865101ca039c64d8cff041e318431c86a10132248c1f28d3081bb01a40278ac30136027c0c8802318c20e7c1078d1f193603946918f531a4e062c0ba404f81e234a402781791a3e015c0bd822704362d4464d90a101b905ee7ca81791a3e05ec64d815d0906349a0bdc1791a3e013c0788d2908fe348c29d89f082f3013c0788d290a8614f429b8b511a42348c695805501c23dc404f908c809f429424481791a220d240bd8d271f221e3c0788d2913d6064c02789f196a208dc84649eb8c86263c4ee8a1b1de912267c884890cf7129c68f4605928e0032287c79d0b0112260298495214a3e443c780f11a5241542448d2d0c021c04835865b090e16ac24d8d311a4627ac4f68a7314c227c450b867b0cea24143028d2f0a1e21cc47550558c8a190c82a44899f221e3c0788d2909123bd633a862d1a4912260268053214a3e440788d29142e29844f684991a5642cc8618d2f11f634c42448d2702c234441ab8411068a2092244c047009a42943c78ac3090e12246918d25211a05142cb82371a1a1fa43f88b510da23bd43b750c39a4a05142cb90bf8fde3432859c8590b2e3492852c78f01e2003c64d82531f2a05746938483213215bc695506b8e0223fc24d867b13da298450b4f9181e234a44a9c5d71a491e3e0788d290436326c3c7818f0b9605ec693478f81e234a410d8c9b044631840cc822716a2254c31e81c7013d1e363c786c50f19254e0788d29044e2d4400789531a46157484c495381e234a410d8c9b044631840cc822716a2037428284a70af23e542bb82030cb6122a2b6ca1312a60032078c00f01e23e442b9856d21313e467c880f100aa41ac850c13305fa34aa7c8c0f11f22349c7bd80dd02ba326a078d06b16a2) (ReplayFast.packedGroup 6 0x2f9402787391a3e34942ed85ac893321f447540538762014c48c8d2a80a72f9404c856f0d2634a40288d230c8a34bc3188673142e29844f684991a5a179438080530935179604c867a8adf1264696809917ca17942f18d1f0f0234a224cc3b1123a34aa1d8c05101321ca469483b11a3e2f9402785e1091e1af430184990ade34aa39cc051091915be2b78b51044e1e3a2bbd073052912765318a1d0d750ec604c8d31076234ac24e87291a5215d45a88be5044e094c39c88c70aee34b42f184a68e7307a40c684a68aef2f944a98852893b02640288d231a620ec4695857516a21d8467f82f10e1a1ca46948ac311f623fc46188bf0f5a34bc69687390e8212745f28253009e07b42bb849310421b421d8c7291a5234c404c880311f623fc6958d2f1a5a159c2ba87971a422d441d8849d17ca254c31f80990962349426981bd1176051485f483b833a0dc2401c0990f3a34aa394c0990e521e062b88d2a8e5302643948ef30d251ca669880991a5615ac2b88d211a3e1e0440188bf0e5217d46968d250932210422d86e69007026434a88030b5e062c5f2480380a21ffe37e848a87632d441d88d208f03026469585711de51ca60288679a0c2122a323c8b30e35190e35e86bf0f0d01460288d2a8c5f1e043be86d0893334846928d1f08b607321d8cc6100f602be05780110165064e0f3818882df289c35d405181323f142aa855b0abe2d446908d1f1a520144317816f03263d2448e89251a6234bc3238be5044e178433c825510b2285c4468a61037a27b42698498832705bc04c85551a42157c694862f1f8a2d442ad8d1f00a21ca477e83b10cba34a45a8809917ca089c12983491a221ffc4118d270c86064c33a898f13ba286a3ffc8f303da104c77c4349882223cc412419382c20d240c943b18132156c2af816f0e523f142aa8d2916a22f941138d311186094c0f68d1f0e163484692864d0f5a0bc41d847298132157c2ad85551f8a14743bd8777076334a469888fb1a5e2d4467f80bd1936347c6908d2521322f9422d8033044e051412a8d0d033218fc0e583b08cfb16642fd449d844e2f920b7c0990abe34a4696816f1de21e720b7c0990ab6347c69687010abe34a42ef85551a4218bc7e28b5100a21ffc32b883b0b5605bc3238673142e29844f68efb093905be37780991e921c542cc855b1a3e1c042af8d290bbe1554690862f1f8a2d440288505158a34c43b18919147234bc52a8729130e288435d88031a2227ac24d851b13da00ec5308a170cfa089c10f816e93d734a45a8817d17ca089c129483b91fe24146988d2f10e623ac2d547ff8132157c694855b1a3e34b42ef86008fe3098c19e46158c2a186c09d47d5897613ea12fc63b09fd00de236825f006d038607080db00451ea609b858b827218a2244c7c304350e7e019804282f7003c00b80a882f31b1c7b240dd8c52226c83540998b160264694817b02f22f9406e8d2b0f5212241cf47a98be6164c692458b97ca037468f87a91a46162c29c8b508f5302646948be501ba05e468f84970d061a5c0bd8635009e1ffc25d849109f61bd437e90610a5a22fc695901d00d234c43d988f305e20f860f680f482f705e4690817b1df6347a0bdcd2120e205e469084cd013234a45f280dd009e1ffc3d48d271a4a0504630823b193605740c08013003a02b204ccbe502f62d443ea8be50fe2349c2e5817b16a205e406e80990b1634ac1cfc70d13e105e65f28179073e34a43f8883a873f2f9406e817920de0e7c69085351ea6348a1cfc3e11a4e193c80d839f1a551f5669090710a7a1ea468f417b8a8214ec69080991a4505e60bc803317ca03743ea8d270ffe348c3f88d290be6347c84c853902f51fc63ff8d2317ca0374299853b02f634823eac59902f200cc5f280dd1e46415484c417997ca03748468d2102f227ac694417997ca03743ea81791a4e3e445f280dd009e2d440828d250282318411d8c9b01ee057452f4179a11a34847c88d2317ca03740bc864f16a214e468f8d2b0fe217ca846cf9120e32f9406e8d230a6634a429a906f8faa2d427c8cbe501ba013c3ff8d271f2234842688fe520e21ea45a8854100f634a4630823b08f2326c009906ea0e334846938be501ba013c68f84750a7e14f40098b511a5208fc64d906f82ba06027c8c7ff17ca03747c8905597ca349c68f85cf0f1e17fa7c8c7ff1a4e34942e28f228fe3406c1cf47a997ca03747a98d2b0e1a1f5417e8be501ba013c3ff8d271a4a17f43d48237193605740c3818106ae004c0a28d0d0fe2165c19086eb08f11fc642c87ef0fe21ed43d9871b0ead3d4e3ff8d2707c22f9277acfe508ed1ffe7a98b510ffe348429f8ef48fff3bd43ff86571ea62d442a18d291a56406c4978d2d0bca2f9277ac47b1a3d1ffe32b8f531f222d445618ef51a5217cc34b868d0bea347c5f28d250a7e013c6958d2109761ea43ff80a5036e02540de80230b1218a482a84f90b2e1d0c3a3906b8f823d9282acf5b20da222c37388bb1a5d1ffe32b8f531f223bd4694868d16a217cc68f853f1a4212ec3d4823b1a562f9402785f51a5a349434b81050ffe13fc3a1874708ee34bc00888f90f9a03d46988f650ef61f0447588289deb3d4c5a885411de93d4e7a98f9181ba2f927a9c47b1a3e1f54694853d1deb348404c8be49de7)) (q (ReplayFast.packedGroup 6 0x3bc64e98a409c1f11542cb802b0db205542338e098f9a25f2702c47f08f606126fac00102a9116638788d30c5e11643e586e69bd721fc1ba4ddd8cbe03ac0d082069aa7151c698cd2513c127b632f84c313d934b66928a2a9a4f224c2668d119a222782692ca6513ed348621c81ed049d347e76681611899344653289f70a8934367cf80d4998b04041284cc186be32fe38c82c9053531e60068c75a172277a639cfb513bd318627b80aa981320fc42787bb0626222436c904d0611224e22a84cd112530065228a6514f92f9617d87b2948f211c47288bd0cd6243453d8a7f14c6295451a8a471f561f725bec6a30ab12b6e41b883d0e1e1f2c3df4ac583460dc2561c6c1107929c622084188cd3110425bc66d031e07445ef420f88fa11ec1078a5f0cd2214c42a84b70626165418f8db0896f11ec23e8669041e12dc48f883d0f6e1b043658927125e1994429883f14be11fc24a859521be29c44da8a65140a17c40c8818d14eb07a40c34a71862a437c2ca89b9137a28f44e989ad149a1f8436a875106ce3d6225bc47b08fa083c52f866910a612dc2ca8c010b2a172c7024a69892a135a334c47b08fa083c52f8669096d299e2658df08cd3125426b8f230b2a19a42e88c0094bf1efc4258838944f0c5486f8027142f26ec0aa89f1942625fa4f7c94f001927b629680ea93d70c2c4c7d02b129d261e823830692330d7c20c48c9914e1d3a238c4c30a4e01bc314420f892a11c4791820f0f03135c3df467385fa1eca26bc6d908aa165c01590df2106119a107c4711e46083c26b847d08f620e442787810ce5224e01484648f031b642cb802b21ba277c53189b321bd19ce2b78e0488e3083c26b84b70cd638142e28c04841f11f423d820f106e20f438785f90f7e1f2c1ad8595062a36c2107c65109ae125423886cb0d821f143df881f0ce63c8c25784ad08aa1b6410786a10f02131c2cb90df210611823e6ca3d13c91e0639c88b3116e1f3415a84cd0f011f363a987770f660bf43c084cd0f1f06f405747818b2e37aa39cc7390eee1ec41d287568e731d3c26588871d310e963bb82f70f65083e33986370c6a1a3431c8739041e1f3c483888711121f346d88757074a3772107cc091bea31e42658221041e1d3c3ab8b7d198a0bdc09980e48e7337cc71084cd0996222433dc2b50ead19ce42386698b2a3822238c6510ce6135c25b847d08fe11ec41c870f0bf2409c351901b0c22183c31c883908e21f2c2ca835b18e6300409f8db088e319ec2e2859317fe1b9c334862f08f214b40088033180e07b4238870185fa0bc407a467b9bd630043349097031a07a465f467389ae11f423d86c30d9e005441e88390cba19cc33d8adf0bf2406c56d859308f119ee3358f23109e165c56d4673923a2b8226bc4b708fa11ec2ac855b094e135c24f84a70b223814253849f0b22172418a87bb0db21f848288a4289af1efc41e84d71071199e370874e89af20fc81285bf1c0d12de23d84b70ab6383225bc4d708f62b7423e84b70cce19ac705865120361a6c6f686111c061654334c7bf107a23c43be862f1e8a132c373466788fa11ec333884f0f7e20e2333cf2308f6165c70144d788fa11ec26b8839106e383c3df8e0d123238443e68e0289af11ec26b891d1c19135e42a884b10a611f423d883d0d961b0426b84b70f1e384c705866d0cce19a44988ddf07a60f546a98cc10ef60bc417080f28cd3384449e8449062622346d9875104b60c8a333c9251c19135e23d849f0b22380a25bc47d08f612dc29288e5106e20f4709870f0f6e1efc26b866910aa19cc70586670cda23342208a711bbe29cc4ea826d06260c7c6d9467391ca1e3c41b46698cd61f2c705835d0d36377c31b88fd1c21135e41f8f23100617e436c8e0b0ce2240c47d8ddf08720c4c3ee8a4306ca298c4d98304896f1ce423d8673096e200c3808e0d05e20b246a944b788f61ce43c0867308fa19ec4c38e0b0cd2199c33588d7088220f43e284b70a5a186c32f841d0832383446b8e13124a0bc470887af10e2232453a8a6914ce0dcc44944b78cd6235c70986670cd219cc25b84bb1bda15045bc8e0d00ba249417e84b51ee238443d7887109ae23244f78a7314e1261e33d86510a5a183c34d878f925e38323c0c78f0cda382c328869d0c1e14b239cc47f08f614a439c878f0f02254e0fc81868f1f19cc40187011c1a0bec17e8c031bbe08945bc473988f614a4339852108fa11fc3c78f2310061c0470682cd02320bdc39c8b791a2601a403e8ded00f213ec31e8c749007214c46b88368f1f07b4401878f0305200e0f6873900de036c0348b791006235c33587011c16383482b82f71bda01f46894803907a107420f87c506e610e23c7c67b03da0afc16687010e32235c425844108321eec1af830b136a26e45328a3d130a26b414d8007031a05b23c0c18f18051ce60f680f502321c0446b872988821072380c7b31c1919ee41c88371c1e1efc42388d68ce71c3470646458e320b1c1b3829a8c630d5c38787ca89371c6c38e88f0809f014c1d880991a4a013c24d8d290c6219643228d2d0baa24142d78d2b1a5e2f942ba887316a208141138f628c8b18c424d8d29009e34942fb85d717c918c624d8d29009e349404c8d270b7e129a2f2c1e704a515be2cb884e8937013c04c8780809f) (ReplayFast.packedGroup 6 0x87459440b3856a02ca7b1c32509ad3d4e0828e0593c2349669285489813214c1b28c089bd7221c85e476b8596230c3b4c7690d5e1daa698c4550056253268fc0eb01e6008c3678367058e20cc56381a31bd531d66f58ac6981b075c01d836700ce0b1418580d51f3a26d25fdc4550052224c63a846e95b70ab4159828c948f19c42a649818f8a237c41948cd83da094a237c0631299116679183d78326083e1928a68833f229c4a0419388fa11fc23d8495041e067c009819310721efc1eb84a71e4638140c243d788fa11ec0c98839033e1efc18a87b7106e0094107847f0a0a16541eb818d064e26040aa43d7802606121d2c4951df600d41908dc88327067c02d80150022004c107847d08fe11ec0c987bf14be2144427883d08b219741eb8593093e00cc237846d006a1b44260887d0a5a23c41d281f903110e96335870f08f606344668d1f18520e943d98beb05fa01f459448cd8cba1c3c23e847f0d46409c31c81ed119a03d41ff824a919b04640738fd887af004c012847f08f60f5c1808185064e063423d88cd081630321ebc8bd107e11fc23d81850a0a12540c6815512f2299450285f10cd6146c7a9849e832711ec23e83d7107a19740cf8013002a0c54387883f004a083c23f84950f763bec24f8f2308de165483886d10c5e3d8c26088d70a5a0c9c0c943d7833e004c23f847b030a125441f819f062a1edc77d8f230b2a00d440f818d15b621541908bfa833f083c23e847b092a0f5c0cf84550056291c2cb86d908ce279451e8a491a62129c702883f20a31eec7c8c3150fc13816401802b08aa165c36c846713ca28f4524897d13be298c4d9850510721edc193831506123bec70781570fc60d7c1b2818b0352221444389050872349c15a83ba90070c9c4014d31833e125452383d7031a2f6e18a8e0e948f067c1eb847d08f614143df8a5f107220fc387884f031a164c523855b187529e615a842e948f164c0158455092a12d4335805d0be2280c5048a0514c628f453289a713f627944bc90c508c6119c0aa8151098e133435481a9016602ac14e82b500c2166e1be8298833f3c8c1eb819f08fa11ec3df883d0cba127c52f86e7031a083c19388e508f219ac80d8a9b1a3e1b443d8873a833f3c8c1eb820f08f6067c41f8847106e0c9c46b419f862a1eec1eb820f064e067c791859507ae0634251849f041e11f423f847b0a0a291c41b883d0d9e008c56d859b13da233661b816517b5166e42a8595031a3bac2928c4117f630dc18f859b02ca10ec4668bdb182629e40d0820304da276e4ee89da95b711ec23e88370b2a2b6c1ad8bfa948f165446b88e5148e26044448885110e05540a9802703523d6c15a80b30ce610ba0cfcf2307ae128c24f820f08fa11ec282819f107a20e46988f6311ad34c61eb8327041d067e2ca818d092a1b043e383270276067c0d28479098e34c47ad802720e205544c0883708320d7456d84409a631b543f08a4514ca27dc5028ffd0be2235c3368a7087af083c23e847f08f6141424a8e051a6220dc41e883f0d821edc3e287bf062a3bec24f8f230b2a3e440008003004e0f5c8288a75032219b408381830be2073c50489510199414623f847b12a50f5e41f847f08f6061c24a83151df63c8c2ca8137027214140e7865f07ae1484828862887af420c3f08a4314c626cc4b5830907ae0352841c6d520d73d6c23c4f9188f611f4698883d0f7e125441b883f0f6e0c5477d8f230b2a127c23f8f910fc21aa48388a7520d6060a838c1910cda05542f8906fa10a25e2835c367061226e44dd8a3d142626b44bf815520aa064407280f314d5415603382c505353e465218a4b14c6284c4d9897f061205540c8818306ce07a277dc4550b2e00ac36c907b08cd34c670281370272008423e847b092a060c69887bb062a3bec2538f23095a11542cb802b0db2119c4f28a3d14921f843f1883f110a20e436586c10f8a17f47c887390c6a31627c8c65d11ae1a5c34582070a4218a277dce05004234c418a87bb08f6060c10784950b2a3bec22a802b0db2383c233819113be27940f48a63147a26cc52483090fc20d841e185d1108e11247294efb9c0a008409c8d310b2a11ec0c1865d026e11f424f8f9110721b043e28efb0c1e414429688d30eee211c2ca8ec4a0a3127c23f847b01ca03cc53581910cda11e431a8c389f23128c24f8e05004234c418a847b1ec6247c48e85951f2230ea812c4f108f13d8e2ca87cb05020d6c7b187771b8d3d8e2ca87b31b8d34c623d81830cba11f43df8a5f107221444278d31093e129437384590da2130443e852d11e207e2698c47d08f61efc41c884f10a2297c0c1820f0a0a125422a859300563d8c0c881e703d2409428c862f0cd61b4c37090c51a62119a815ca5513c5409642785930cba11ec47886110c46409c296855b1f233af42e58ec09ec7164c387865d08fe11ec7c88f630a36039407981f914d612d4335842716fa0a0c2288c169ec700ac2c9865d117a141424a8f531ec605540f4840b06022df43378c0e9f231ddc61d4f638056164c45e8f5311e2055443f830118193d4e22a897712fa298c51e8a3513ca119c35386a905921db24c0c98113a629344bb8a63146a235c4728fab108e1f8277ec63d08f13bee62c84789df31b5485d4ef38b2a0c541b283731b6d)))) (q (q (q (ReplayFast.packedGroup 6 0x194480d511b8596141445e91198ed228dc53289a9222f019c1b38cbea22b0b2c3df850509961b5c88a884b106622f43b48a3914aa278c78751158cd61dac8629099947e377650989fc96271efc370806706ce19144d489ab14ca295451b89b70ed6212c45088330fea22f41868f170d620c12573d08500ea1efc0c9847d08f6141424a8525221e19ac6ee84c72036426425186e71eb63ff44fa8a63134e2b9c58686d10e260d9c82a4ae78eee1dc43bd87b505f61b445738ad107a62c4a84cc4c7221e19ac24a84552132444e36b90c51e1b27e452a89e31e194266887866b0e3642641628f45096a3f9c568828305b5377603a8ddd22231b9c850c03308f1377623d847d00ea42146ee84cb214212d4141910b2219443e3df884b11a620ca886ce9118561714747510b8f7e1ddc3da9109909620ca850c0750f7e11f423d870f0e1a1c244198af10c5d377684280750f7e064c23e847f08f61b8438d86d106ce0b1412c8021002a007c84c84b505060a1c02e82db067a02b40c08ddd158e0ad40f0836ca1331c6c3df86e10da20964142870f0e1a0b6c41988dd2141421603a87bf08fa11ec28284951e46213c22a8833117a197484c82cb0a5a188c31284c10976130c478908509961b5c38a8769147228fc51a8a551426298c4f189fd145211942a48731004a040487cc29d0159421616586e111423d141b383750eae09648428ac6a1331efc42788330a3e1ddc3be878511ba426485084f90c6a17f2850c6e11e8a42841b382c50ea22b1c1b788aca1334264370875321433d1415a8367058a0dbc563509989960b146bd420f915a10ba03ac19300ea083a842c2eb05c5083e107849e944f211c3ed445983aa040c06843d78076075c0b3431f80ce4282059c061214101d605983d708b2064c19287bb210a0cdc19880750a520c7c5138dbb06260c1c4dc8a3d135a416638c8f689b7706a42ca9098944f064c1eb80b3210a0cdc1988075063e07b429487bb064a141424a8a270daa1c542688dbb06262234153830720b21cba6ddc4391b7615242a28101212319941284dbb93ea27dc5318a65136628ac183830d1f0d289e0c983d70166421419b833100ea0c7c87c84a3094a116419291091376284c4bf8595062a009c0aa431f83da14a425184a508fe00cc034901d01ea100c1668fc9051a095c0118a27085a098418f81bc944f0acc157904b04b60c4c1b28dba80eb43e48428075016611640c98505092a00ec8488a26a20f261c4b1503986be0c2c38b9038a1231b543dd83250b2a437c18a89b5137626f45328a1313a626144fb897f149a059c0a987e3039e06a444684392121289e87c845903260c948838595144d44263dd830706160c34189835f08720ac41da510787ae44167ad87549ed301947b4510384ae0a327f9cff301994406532896d019d421603a80b308b2064c192847f21f2165486f8315136a26ec5328a13130a25fc0aa81530002009c0d4908502cd43fe61d8c450b7e313287ec9ab21f7411c18550f980ea063422c50c384e20a0419e5085839e075c034901d049603d41aa87f0a067237c8195075965203945ef506b8076018c7ff90229eff3f7c06840b388b201d40c9849501653bce282854497070404083833380d202b2059c18f0cda0c942ca90df062a26d44dd8a6514262614502897f0be23dfc0aa8847035e000483a843b02ce084c609407587ae11640c98325067242147f28075066602cc8354631914e3df2199c033016716540d6909680eb0f5c0c9845906660ce419d90851fca128c252832508fe11ec2828495016614a40f38181002600841b3859521be26d44dc8a65147a27dc4e589ad1706009c6a790e3056206a4779810102320a341308631049e19942a380750c8918c612484490732211c33586311c7d3bce0f38a6b04960afc210844911860fa25c1cfe520d502ce1eb819308b20ccc19c833b210a3f9425184a5064a02cc009801d06ce165486f89b9147a26b45c1831f21f20a346a78f5b02460ab40564d4f804e3bca5c1c19301660c5422c859507ae0ccc19c833b210a00841b3817300263f9425184a5064a0ac44f690c3004e438c0d48b8304f21114190824b05de0b146a74b83851a0984097824b07322e0a861c01d002606f47ad80b093db040408281bd08590ac615582b1051902ce0c9845907ae0ccc19c9085064a11f423f847b0a0a060418a81cf03c2430c86f89b514ca25b44f690fb058a034408081051eb602ca87dc033020a2b5e16280d093db1654192831f15ae27b401280331de706cc87149ed863e3f9401189ed0e361b443e28ef295af0d841b68ad6a1f3095c13090f7853a43b603390dd858a0a4286bc7990ea5430e86f81a90a0a26d4532896d0b2a438c000800321430b1406a5085864a11f423f847b0a0a125484290a10302079c86f89b9217f28f44d690b986ce42ce38b9054a14b1b543dd8361111a438418250a18daa1eec19281730b2a437c18a89b5137a29944e989f7149a41443f18847111a112484881a9213306f484bc02721c54246127824b0cca04042a65085864a06448424ddd8cda060432f8ddd040e008c30981a30d3a0d9c571508d8c6a1a72842c59521be0c544dc89bb147a284c4d6897f02aa000c1b387170c8a4154775508380ca19127ecc2530cda063c7cecbdf182e) (ReplayFast.packedGroup 6 0x448618687faa23f05cc266821d0a5211ec23e80751e1a260c3df819308fe141424a884f1066104420783fb223e1994338912101ea04042a489f513f2298c52a8a3513c63eac449512181b6094a88fc4cd0a8a349c4fa84611f553c3610e852902e601d40c9832508fa11ec282877d1e19442603282c70c8a3dbe83487689e1b019468fc3670c8a26a44d58a6514aa28dc4db8f17151f1ac4185477d8f7e22f44619108843b05cc03a819308fa11ec282849500c6041410e8339066e0cc44c1803b0efa2a3c791866b0a9a27d44b5ca6312d62c4e16480ce951f041422a84cd005215247b7846e8efb260c3df849511ca20cc387884f0cd61df42528a8f09a23ff4582c9f7054a29944b08ae7804e0212547c8e50e363d1412b828d0f32264616787888efb11542668029001a3dbc2a3421d82e6041403a87bf03260c9423e847b0a0a125410e82cb162613442a489f514c628d43b58769109622f4419421d80ea08747918173020a018c23e847b0a0a1254887877d09a23ff44fa8a63134e0a9438b898186ce0a623becf2308f611f403a910f0cd61494373871b1e8a0b1412c801522162b4454782ef05b508760b9810500ea064c192847d08f6141424a84cd043a1c3c425884f1fce12d4335828300ba151c4fa89f914c6295451a89e30ed63c9438d8f45058a0b6c545421d8f7e141441988bd043a0b2c5898f250ed212de4ef846194c628d210ec7bf1066133408285050efa1e1410e8e051e49087626687bf0dc23d141628acb13221f520b9c075032611f423f847b0a0a12dc29485210a4e08740b9833913061ec42308f230dce00cc335910b21fd1ea643b8ed888c3260c24a845509961b5c2308f0d1ff91186198833700d21efc25784ad109e20cc4c08411081e03d4089828d04ae1ba439286d082e712dc294821d00d2149c29080750f7e064c23e847f08f62b9c4258833119e118425186e7006605cc88884f30ff23d9445283610f52008c1b78ae48f530d4c18e826f067a1ea20b9c7af05e20bf4861817288c32b9c23d80750f7e212c68f84b70a52087429081930a0a125426586d72226118427c86350c7626444a0870906aa2c12230c4551d2e3a442e185c91a221182889c70d0f5e3fee14184b495cf347c25b8529043a149c29080750f7e11f446187b10cd62b9c373803322163b6c5868ffb11e1442e80d847895cf19ac3d888c309962b9c74d901b1db5347e25b8529043a1c54034852100ea1efc23e847b0a0a1254791884f08aa132c36b8833117a347c27c863d058e1da451c8a3f146a29545098a6313c627f451484650a921cc40128101053a02a268fc47b032601d425b85290a42149c10e884f0f7e11f44198f2315ce233c88584cb0a0a347c3329112a23700ac2325113858e0d9c6bd8e3307820bb41b788a51281347e45e8495058e347a885c9230bf92b9e26587b111e2184443f84f906ce38ca10ec4b700ea064c23e847f08f6141410e8ae7220a11ec23e8075130619ac2948193067201a429387bf08fe442c4198411081e03d402e901d096a063c5be870d1899442e335807508fa1c3c25a828300b601743d9910b015602a480d873f161a3d12885d08521ff06346264ae793060cc419b86e100d21efc1928495095e12b44278adb1066104420780f5020240740898a47051a27d412b803104c2298c186831b13660d94181421d88fa01d43df86e1096e149c2948193064a11ec2828495058e0d9c573821d10962c02833d0671369347e3b490990a892c1625b80690a52064c23e847f08f63f9c25a833d0506016c02e83c102e703d40b98d1e843b1c64461866b0ed228fc51b8a3b1426299451e89fd1352273c2a2854d05260fc41f484c70202087414e84250f1d2b9e3df83670dc212b4427883315ce2c064508f6495cf126c4788f4510fe2b94563877185e21eca25bc075032611f423d8505092a2b9c19c8771130612dc3d88b010cd62c1437390ff0ca2197c7668cf102ba313287fc0330a5a12ec23c4b058cd611542659112960311ec23e8075130612dc3d887bf03263c8c42784cb10661974207852d09760b246bd49838f7e212c46b8832896f260c23e80750f7e064c19b833908f619ac58086510cbe1974419870f160a12dc091843f04a52c1616487b305be367a580c66b059214b430784c10d363d145688b0d15670bc416f498388fa01d43df8193067200ec198833708f6141425784ad109e2b6c41988bd0cba14b426084bb09861d647a28101002a02b23b8c19315ce0ce403a87bf064a11f423d8505092a1494472910f10661c3c427866b1566442c373911b098e406c7fe89f514c6260c3b88ecd1d82171487f47718cd600ec3b8877b0f6a1b4456882fd160a2a3c58080bd0b8a059a88dd10b006601d488ac6e708f1442e23d847d00ea443c33585250a0a125422a90c5096a132c36b89f905062954885910d13c6406c2308c4d0b8a3b32559c07508f61efc23e8ae711ca20cc427870f221e14940c98331066e0ce4370871b1e8a095c55984b515b60a347ad90d6956719ac02e8ab320362b8e0c68a9a9567007c00a80ad01560ad41b2908515c6100c55950858c72409a559cad1151e2b8c05e840515652b9e03a87bf03260c9423e847b0a0a12548428ae7162644543738033223620cc425866b11861ec476d8479223b)) (q (ReplayFast.packedGroup 6 0x26d44dc85fd14ca28f452889e51fde224a1a3c4af1e461c9438d847d0dc201d43de851f0a4a11ec775847f092a2b1c1958ab1157e255c1a386d092af1c6c3de832b13d6417c37085050d9e1f043e1862900d627ac01d802b08aa263c009819b016202a42638067224a04044a38957129e29944e98a3d12da27a44dc80cf08c60c2c183814502960a3c5e3498f80d627ac38d898f0046041c0e8818b163604cc04d90d693d7019c15a8d3106ca27aa55fc6e106820cac3de913b0d9e0d1e12c91250686253c1ab8353147a1fd44dc8f3511590d061a08273068d2ac6392847d00ea2b1c19584ad095e3c8c3de851f0a4a11ec775847f170a141455f871b0dc2436455886d1227a06dc4c781a5224a253c51e89b906160c1c1b2830d056a10e41da4ab1952e2ac40ae8adc931f01ac0db81a706be0c2c4c79124a1b3074486c513d8f861f04370871b0c5244fc4558dbb10be1ff43bb877b06b2107255fc03b039e44ec0339125128e253c5328a3d12da26e406a830b051e0d9415a8abea2771b8438d86d1227607948748989224a28f44a7513b8f861f04101913a970b0cac3de850518192b1e25684af0e4a1c6c23e86e100ea1ef428f852508f63bac23f8505092a2e14563832f066a2b6c547905f21ef060410dc021026e04e410d86d0a0bf1b8445584f70ead2a3e197833515b60c9438d8411081a07a4547901f020e1e643388eef0a9a095c018905f04c12b1e192871b0f7a2b1c0c089ad8dc2008409b813906ce1b4418587c1137218a451e88ab09ee26b487b8756958f0c9438d86e10f7a44f43688259058a0d9c0c9833f158e0d5c1a981a306da450e45687f4a27b1f043e1913d03c244ea89ec1cf0a0a041c1b3830b136a29944b68ad6970b12bc392847d08f644f45c251418dc21b447b287f904ae0c74456513f8dc21c6c36787c10c5222ac27b8dbb0eae1dec1358ada970b1c6c370851f0a4a3bac37c8183002600740108137027207a436881070f8218a445584f71b761d5c3cc87950ac60ad433880ab06ca0dcc31c8b84a27b1c9438d847d0a3e149423d8eeb0dc21be40c18021026e04e436882070f8244ee31488ab09ee06fc3468640a2731224368513784ee0a24386833f151d44d64568750a267018c3de803b065611bc4a38943129e29945318a3d12da257c4dc80cf22630214147830aa24f449c25a8fe7050e0d0a893c27705120d0a6ddc8ab09ee199a6a7c30d076925fe3e088828e4b11ec23e8eeb00ea11fc3928f23094a128c893859510863f943dc871b092a0c54882802720e244c419290df1a9e26ec4de8dbb0872284c4e9897f149a05543ef818d110a0cd419781e90562092c7b88750a26329d4195859d225f0634601512d850204ba893c0750e4a3c8c421847b08fa3bac2ca9126a257131c894c1a901053f7e194803b03ae16740668fdf02e1449e194836721be26e44de8a3d13a626b452690550d524142892c0671a61447e46c841aa2331c3c1ab886aa21b098c16d908585020d1283ac1bd077d3d8e0d68082951f104420687888e4b1c9423d8075092a3d8c3dc849514d20cac5478843204f0c5477d4a8f8db211543dc84950056165c18a84671df627944208a3d030623643ca897d03d22a3c7b0c1af02ad3c36387886b050e12d2547c43b114e3d82392c075092a157619484d68327098c16d817385020cfa03ac47d08f614140c9807502e615642a8855d0ab6146c28c84ab0952127c28984a70e4a0c944c1877d151d349e4528d1f88922502547c0671a3d1c965478d270dae1efc1649027104a1c942698f0ca04f20cc2078da51b3617246cf47258592019c19883370f7e209481387250dd21fb414690750cde23ec481843f1cc941d66cf8ed907ee23f472f50279db63b542df8ec88e4b1c54392866f11f61ea414e900385461e3a3d4c29520061cba392cd9f161a0fdc3688e5f0e4a23f43d44f0d9d363a4c6bd890307ee3922693c2cb0efa4462547c2c900ce0c9454780670e32115419c8337066200ec6938029001a252c52a89ab1ed20ac41074d2780ce2b6c1078365197e26ac52a894b1a612a3e38c877d06ce19144d489ab14ca295451b89b7151e1db210ec71b1e8905ce03a819308fa11ec0b9821d0a523c3419c89831a4e3c8c81384d10f6241d4039910ca0eb19ac87f502788f611f403a8f0d1306349c79186e70946087429481930672149c3df847f204e20cc208818d224a1c046228c510b8630ea813c47b08fa01d478689831a4e3c8c33586e70946129410e852903260cc419b83390a4e05cc23f9075223e131c0c691250e0243fc813908511562f4c21781b305614496335801101b6442c87f8be51fb1447e10e852908fa01d438c847b1e1a260c6938f230cd6128c252819306620cdc19c852702e611fc28284950a8a27d453189a71ed20ac488f8701041e448e80d90fe8e031c043d950758cd6073c0f6810b16fa063c83a511f80ea087423e847b1e1a260c6938f230cd61b9c0c983390a4e004400f910b1e8a43fc0c6873b1851349e10e852908f611f403a8f0d130614840b98505092a133488f8f2509fa1b5c3d889e31a4e29543358a2d109e3c644828e96a23f05cc266821d0a5211ec23e80751e1a260c0c987bf064a141424a86e10e32447c33585451a4e27d43558a63134e26cc7b48307115a) (ReplayFast.packedGroup 6 0x2df47f38ff31dd61ef419289e3094a451c2928033202a147c37390d717d6128c12b8eef087e0b3c00f86cd0a0a025408082551fae442c4c740958066405437390d7181e125404a4a8980461b4403590d4812b07a4019832f0dce0c9423c84c7229642440de8095014e0a8c5448022a12345244da8a6513ee3ff42a384412121452e09180911dde095c01151498f7a0c2c183835f06ca0c3421c83b90ff221b44524c0f8d9e1224035802297d719b408381910d3a060454d8b29081a1014011808f17e6303c1478beaa28f26347755107861a0a741de50f7804e06a40e080830622441a4f1c50508aa164c26586d70056119c4ef89e113c6298c5328a55136627dc4b1830b060e34c47fe835f061a0c444528449077206a40de81051fff018c0414ff39fce2df4096851f0a4a11ec23e8eeb00ea11fc28284951ffe43dc268810500c6263489e914712be25845318a65134e27dc7fe8ff2a28f009c1528084a28b20fc42288d9227f110449d513d804e13440d68d31010644ee4fb913794ca2582896c5bf0bae300a87bc6e7202a435c0c250d98622229286bc1370272086c86ac7210c5140961b390fd2165405601986e709e611e27ffcb7d025a11ec23e8eeb00ea141424a84550b26132c36b802b08ce277c4f08a6314ca269c4fb8d311ffa26347f9c1e911b211046928419057e0d7c38b90d49fcf2df4096847b00ea11fc24a86d51fcd3fbe1628d949fcf16544219051148629145318a651366281486f832506560ca47798a749f8310543c284189de719b40c885f09ddb18f427f4dbb8cda063c34e8c429a6319b47794d2591b21ca25bec12d08f611f47758505092a3c8c22a84cb0dae00ac23289e114ca27dc5be81050a912df6791812d092a11ec23e80751dd6349419284cb0dae1154015846513c6295451689e114ca27dc4ef8a6313661ef4183830d06221b5c2658717131a2df421c81bd1f0d3496791812d0996125436b845508f611f4015846513be298c4a18eeb224a125423d847d00ea04b47918eeb09961b5c22a802b08ca278453289f7099626345be8b8583d2060a5bec505020e15224c6c32913192dd636087fc9563041c0e88ffe81a7041c06949ad9fe615224c6c367216626ac52a89b71f811c9619584d6868f041c0c9c1d1019904b623d847d1dd601d40968347004e064c01d832b0b3a06340b68989147a253c54c846e832711ec23e8eeb068e041409680750e4a1ef423f8505092a064c0c38325131a09d414384a5067e2ac24c6c47b08fe11f4292851f0e361c9409683471dd604140c98187064a01d43de8505092a26344d68ab1804e11542c984cd08c6277c4f089e314c6299452a89b313ee258c183830b0a8e0c34188835f0cda22b421c8eec931b11ec23f847d0a4a147c38d8725025a064c0c38075131a12d44d6c1810dc226b24c6c27705120cfa37cc6e12049064e1a3812d08fa11ec77580750a0a12545ba898d032609d437c419388fa01d438d87250dc21254282847b1dd604b41a38b75131a44dc082851f0a4a064c25a86d115621f043e181e10c5222ac27886670eee1e547b888c1176e2ec42e28b3096eb073c08281e90cda06440d6822f13422b7651e89fb0a9927ae14e820e931b11ec23e8eeb068e041409680750652263402e84a50b262dda4c6c0750e4a1c6c23e86e1065211ec7758347025a147c292847f131a06144d6c013204a086a4c6c1050b2612d4142812f16ed0d1e096872508fa1b8403a87bd08f63bac24a834700760cac2ce818d02da26344c289d314ca28344da830706160c34188835f115a0ad41de8f7d037a211480a4347825a1c9438d847d0dc2147c292847f08f60d1c4d6832f13d62b7413e805b00ba12940c08593003a086c27b8dbb20be02ac3ca82b50c7219ac188831d1b892b764f5812d0e4a1c6c23e851f0a4a11fc23d9105158f1b8425a870d1b7643da547c8ad0ccd27ae4d68347025a1c9438d847d0dc201d43de852508f63bac2828495226e104420681e9151e407c336810703222df402e8b28935b0d1c19287250e3611f403a87bd0a3e149423d8eeb08fe26b40c0847d08f61c6c03a8347025a44dc88284b51fce1be6143833e868f04b4392871b08fa1b8428f852508f63bac03a847f068e1be40c48137043618446dd905f0eee1dec15a8373083d1be638d81e9020e064488285930df2255e02e8b248df312d4370870d1b76086c0c243478f7a0ca44d68184825b1c9438d847d0dc201d43de851f0a4a11ec775847f0a0a125479184af095a11540158347099a041403191330df20c94096832f066a27ac4ab818104362afc183830b06220d7c21c82b10382353a55fcd251369255e0d6808312be25845318a65136627dc183830b0a8e0c34188835f0ce222b421d82b1076d04b619285050dc21154266802b020a44cc3de8193157e04b40c0821b06ce255a096c105099a075409681ad168e2ccc31e87d48327041412c82c503260cfc8968a8a957f041437086d10f821f0c55881e10c521a342fe835710b21fa419f88c1040a09c40978b75176205145984ab1820a04b40d68207034606641b38b388df33bac38d8f2308aa133401581052266125437c818713d7018c08281e9035a020c4f2cd2512c1263e46c87888df3060c37083290f7a1be409b821b06ce081c4abc30b0d1a))) (q (q (ReplayFast.packedGroup 6 0x14b4311807511ea263425d84c1074a037437384a5012a01d40c3810502e63dc47d0875282e70b2c19488c716fe05cc5b8432f8596231c0c181731b462fdc2e58d9c830f12ec3aa80dd874a01d43de80950dde11f423f847b0a0a125422a802b2292061c290852703f235e406e8593065e10b4266846313be298c4d389b3143a26f425a805d030629ac19283f708060afc183806520b23cbc18688ad1f320eda4dec5930056115424a84cd08c6278453289f700ea1414387870d15b619942a2442d8a0a11ec23f847d00ea0e948a481870a42149c24a8095005635e406e832f0b2607e4034901d01ea2b1c13e82870302060c2168403037a0c441b289bc958f11f423f847b158d10b63708013085a02ac27b873f04352b1e0c08183026e04e41fb8ac704961c740df862895b7278c22088a11281278e42289578cd63b5a197c5930056115424a866d065e13340858d5308c50cbe0c8866d03f201a4197805b00ba03d40c183f71f3a1a7431c8c60865f1b8425a827f05121c3c3868181026e04e456386cb0e3a18a445584f70fea452c21740dd892a00ac6bc86e103f212bc25689e3099a2b6c5c2832f066a060409b813912ae17e434680dc92af35f44ab4dd38e3a18a26bec181027204dc00e88bf0e0235f438e88eb0c52315474d863d1d92050464b4d7d917e060401086e10da217f43e091570fd223ac3a8913f1ba12b6e0858a4780ca291a4f1c1f900d2278c5c2901d065e0cd40c08a6b15b6004c1fb8403081e02a47c281bd0d2e0d9445f87011c8535e622a86ef0e2a132c36b8ee52155278e0fc86e113c617e40c08137166e22843458c7189123d9259bc6e100d21a8438088ab09ee3bda4f1c6e100d207e41b9895790b217f21b9c671117e1c045868edb11d61c7443d86d0830f00ac22a8505092a061c2c98373099a041470284628fd733041dd4373a29202541d2818712ae07a403a87bd08fe11ec24a87eb096a09f4143805b00ba06040c1801d026e0c944f183730a5a194432e825308822f944ba43738b26188c59b82b506220d941b989bd863a36da3f5c09512ae01d4387870d0fd6194432e8975088224fa4bac66b20c51fae3868593012a01d423e852d0c46130425d87eb09963a3a3f5c70d0e1e0a248a08fe90cce0ad445087eb0622211445f88eb1ba5255e2c98191020e255c08381910cda12d4142870d026626f43288b28830f45241d280750f7a025423e847b0a0a125425784ad12ea008409b8187099a0414031914f1eda291c5c28325065e0cd4638852d0c16194432e87d50592456c6bc8d7f100a22fc42c8d7c98e31b84282860f098212ec3689147115a1fac18881cb036631c28a3cabf0eae0c1c89fc3110561291e266802b035a020c4b08a6513ee291c2a388590cca17f20c3c975026e007400984ad095e45241d2809500ea11ec282849522a6061c5c2832f066a44fc8a38f6d117e040434b91558882094a89fcadb166e14b4328865d0592456c8aa8859114244fa8aac8bf22aa36a28adc3f705be45661778252a2af1f9c2fe515597ca1ecc8a8c12304a52cde37084c1097602b43a9875702461ecc4504187892a01d404a83a5229212bc4ba8013003a04dc8a984ad08fe11ec28281071eda1b848a8852d0c1619740c38651177a216459b51518c46183c26084bb22a1454e282865f03d214b408386230c1e130425d8f6d0dc2454659c80ad0ea60bf40994b39820e0ad415681af03920d941b981331671453e082865f03ea07a429681ad0262183c25d81c7167525d623f847b12ea06025dec671117e3b6c3398bbc9edb1154377871509961b5c2a48f6d21552cde08388a1126e24ec3d2843b07ee04cc0d781c905922cda4bad14900ea02543778505039e07a40838719059203444ba89d3229b29043b3514b863a0ad28a4c07520e202528a3c4550dde44f638a86d7223f431c86ad0ab212328e4510ca55144141c62828ff386521ef487a8a3914aa26dc7f3c367061531d61f8830b17d7411c4e6417384c605cc1714b7d8c6a1f524dec1070cda14b4307869d1771254e450866688df197c2968625040d0e9603a87bd012a1bbc282849508de3c8c4218595062a2af44a9832f064a44641d290df136a26f453289d313ee29445028a4d102a3bcc82887df117a22fc3698885088224ec332854514eb131c23c495380ea02542378f2310862af423f847b14ea254a56ad07f147129d603a809508de3c8c4218abd08fe11ec282849514ea0c542ca8ef3020e41c45018001000625aa55ec7bd0dde231c1948a99902a253e81d90de929b0b1c1b38c7515a911be03a8095092a1b6422a87bd0b2e00ac23389df025b298c50e90ae812b02545be818d00ea167423d847d1dd600ec7f3812d0a4a12543de832b13c605b44c48985147a29944a789b5060e0c4454c894d004e11ba4a6c18d153240546dd8067037a25340a38bce951306e4314443f8dce00cc80a8a88812b2df4096847b08fa3bac03a8505092a1ef47f98325228e02540828063004e44f40f484d10e2e0a94042895f12c2298c53289a713ee3da414a8ffd207210e415f911e812b11fc292851f1fce125423d847d1dd604b45be80750f7a3fcc19289e30066405437390d7181e451c5f5832f0b1a2a2412b8095037a029c1518311063a2af204ac49508f611fc23e8075025a) (ReplayFast.packedGroup 6 0x232a4e4c1d1031e41aa4a3c10508aa13340149132874b00344a382c9220100de03a80dd06560e9401b8f230b3a0254377894f929e3e6a23ec66d031e17ba1d2c075012a14147f9847b08fa00dc52380dd00ea0cac2938f230b3a0e947f284a306e61ef404a86ef08fe07b446588ad139213c40e087ab0c821b2c34887010ccd272606e80371e460dcc290852708f601d4195859d074a11f404a87bd1196291c3778505092a07b44e44a479fca149c290801d0022007c03786f915b5285e21c81b906d20ee24f2ca17060d272621c88ad0b3a3f9419587bd0f5612240dc83690772069c1868013060e11e412584c702022afa3d5c7bd1eca1fec41f830d10321cfe81d8306875f0c440d9814e874b19b40c78dbb18861be431c8f2d179d00de1b9807501ba0cac23e847b099a00dc2ce91271bda1f5431a8e03225a382a01bc075012a14147f9847b08fa01d404a80dd06e6148429383a50f561b8419587bd03da232c21c8037003a007c06d806f0e7e2b6a01bc37300ea025406e83a50f5611fc25780650f7a0cac46583af087222b40f686e1095a25844e487d50c7a184c306873f077e04ec08c831b006e008c12c828c939322b4370820f0eae1c04365898790b23d921d7c439115a07b437084ad095e149c290847f0a0a125414e898702022584158825905a603d4037873f09120eba39fc68d038209421d7c01d115a1b8423e847b0da23d943fd858d0e3a1cfc2fc83af0c8211c24c3c029099a2794042496190be0c643fe48cba0b20d9487e47ab86e6042c23d8505092a291a3aaca6313910dce1b99104887b197c5ee437380ea0374195847d08f61eac3aa80690a4e148403a809501ba41c4195847f0a0a125425784ad06e640740f680f5057e0b4c16684d70e3207b480e80690f7a232c4b08031051a10f47c2824b0d2e06f45348311130e28e24b0c6e10f7a02b405484f7037a06dc1888489060e26d45328a3714d2216458048cb853a0ad41888365060e40d41494373895a1d54293852100ea025406e907106561ef423e8505092a135c370802b0316324c45682b506e6004c00a896110b235f4465905f2271232e37088ca9afb01a40fb81bb166f0da40d34961856a258459b4c0b8e3229a259bc8bf115a062c370832b041e1d5c3d9871d04e20a04475834318150dce03a87bd01ba0cac24a847f012a41c43aa85210a4e00ac0c58c93056a135c45686e106e6216421d8b3709ee3d942448c0f034a06ec1dd4b37856a22b437088cb0ead0dce37084ad00d2149c04a807508fa11fc24a8d7d06e617e459b4d7d856a01a428280e5015a2586263896113ea1c645318a3514d1324e18881af060e2ce6869814e94d31bbc4dbc8bf0ec5258633885448f571674893912e8eab025403a80dd0a0a1c641648ac7147229544a59124874b0cac534417390fe23d206ec075012a1bbc23f847b0a0a12541d280dd1e46129425181730a421eac4db84d10eaa079c2e489fd177a445427f863b0c6a2ce400e80f5020204642a487af13ea27dc5318a65146a2584807808b117a22fc21c893c977b079c009893f03112e0e21c841a96ff007407a49fd8e2a0afc3b38065054a15de2bb8a408b931ef437788c70652431c51c8a3f14aa284c52989fd103a20542e485448eab1eac4db84d1012a05cc29083a501ba1b9c2528f2300ea1bbc23f847b0a0a1254336810b1a6227d45318a35201e231c0fc875509fe11b477e8635035a2cfc7748c92936f02543d5871502e6037479180750f7a1bbc23f8505092a01a40198b7f03ce407407a82bf0ece28e451f8a3714aa284c5328a53136e27f44d48b83177a131c2a28ffd0cca110412881bd18c30c447c04bbd815a02ac14e90d103792e0e01987bd0dde231c194881d102a17242a284c701563cd40de4b7f874a037480a817300d202543d5852709463c8c23f866d0d3a2dfc0fc8191177a03d41668b82977b044c5c1c7af18992dfe06e8f2302e6149c1d290150d3a19b401980950f56128c03a87bd0dde141424a88c70652431c51c8a3f14aa284c52989fd103a2054698854d0ba2131c5c1904b18991eae0b985270a420e9406e809500ea11f423f847b065e1eaa59cc1e703012b6e244858d0da226c638e8470927f079c00880351dde046416680f48f5741c40fc8180865f1b9c00981390df20cba216c9b11de243ca197c1371ba6086a0b9c0dd074a01d404a847f08f6141424a81730ca2197c32e842d15b60cbc082806309a22c142a4432f812a141423d847f00ea0e9406e81730ca2197c32e842d15b6128c791832f0f5625d4220893d127e22943f783111b8e37342df8dca8f571eac3d7844122a12b6e2528f23092a44140828063065e009c4d38f710eaa131c2a489f714ca258404181a9036610e412849a792ea269a563c6ef0ecd269e4508563888224f2216c0dd1e4601d404a8505092a19b4083842d0a9a27d45318a35215110b606e81730ca23c8c336861b0c1610b403a809501ba128c0b98651020e19745de83a511423c8c336861b0c32182c2528f5b03222ce421787a50ac62ca22e5c7af2096048c0564173812a037479183a50dce14b425d85cb02e611fc23d89a694d71c644dec2c90529269e0f487558dce060400984788b9714b425d860f0c4a19b434e90a1085b041c0d681878262071c59f4173812a)) (q (ReplayFast.packedGroup 6 0x266653289c092f329944bc494394c6250a4cbc9dd1331182650c860892bb28644cb403d94c200f235dca230d75252e51286ba8c132844304403d92ba00f2006c94b0019250e4a1800ca2d30a7415a80650d520a528b3cf9514e5459637e8a73892200dc2494a0f94e6283c30449fd93fa0b6249fc00f127d2ef60078bbca07b0a9481e50ab80e242aa4e4c103139142be85781f890371bbc40d4f6d9eda0ad2401c32510053e767ce8252816702cc03440b58cc202d27d5cfab11c93bde3708ef6a15314248544f0589963c128aec6e122b93e663778f9893cf01ac4f3476b8a121daa6f5c6d51bd51df6463877c93db041c4f6421d8dee08727a6c71b1e993c2638c8f08869319841a44c5d8e2e317285bc537216d404e22a90129f9700cc7e54f3f9e7e00ca233c45508cd118e22a846288cb1154232446988aa11a278ec4971e39443e0338cbe9dcf1bdc88744a19f2a1282691c03b1dcd01460288d2284c3095c130426b84b209aa7aacfe51ea93bae8308eeaa2c722943fb51618f7a24f449b843b107e0ca440c515f8c1613fa816c2a32059254e3ca8952a2bb22b433d502d80ce1c5c81645518f2a15424a9c71b12a5456e167828ca2af10941f451538dee0c948a788398b5e20e28a8c0670e2e0d941518299206a0c0a8a7c6f7064a0c9c4728834a2971c343da4a8f8e362a3a8a4c70f10d9446e36b84cb2235451e0818080a28300740bf513f90f222e289ec7bf1ec944ce37387bf109e3d92897c8e505b21e22896c7bf0dc222b47b251278c7622e2892c353067944064608814a1fb222c39950f3913622ac31450af839e07b40c58168a07b1c5c0328367207a0c2a441c36b110542b6777817ea12301941b282a10102424418450ab803e01bc89c50a180ca0d941508309011242464dc8965947a2592835c1b120c7042c043504b84b21bec13550438cda42b27f4c71500ce0b244de82951fbf0a8c0de4f9b8b5e20da7ccc715136d3e060e8816a9037211445f881a9613235c58449bd815602bc030829d13793dd61b28cbe9edb0a741b2871905313d4e80e80aa9e8306a40554f358dc222b43fd4f2f9eea0032515ca6514553c5651c8a2194421aea778c97d02a93ba637088a10e9e1b2c2178ef70ff6216c7024ee583c609424f3c1bb0155212636b8f2509a6279c424872c9c27079c22881f89c0b096c18e43c182fe0f0419c4dd583ce094256dcadb0c5204e42c64dd38b2600ac7d34dbb86c235e619383029a6306bc79b4b138b3217f2584c339106d2b6e7bd81f3026e060255fc8bf2279293e307869a948f0afc08080f48e13118451446f38e121bcc3684a3584aa19b40c8810b165128761928818941720fc40a49a9a132431a4a2c3110366055a39fc8bd1275156e39f88148aa3228449b4075864a060a01bc075006e15442ad851b0a3226a424f86d9094e164442184550dde251438a8f15143a298c4fdca4320a1251624f84a70b22210c24a86d90f72115416490af143a2514531829d148610bc44287da935300dc24f80750a32129c28d855b0aa2141424a84550dde26a438a89b58dae42ac5128a1313ce3d024d4c71900ce0b244da89a914ca28dc563442d8dde019c216864493d71c6414a905913d526d614d829506ca27aa4d9c033004526b619289a7839e1062451c4bb09f2182c29645cb89963d4c79245c985de04ba23fc8c70dde42bc8488f1688f729545298814887b234444142978b2a06342f6417394c6293a09ec967011103761f88095a08628ea01bc075012a1bbc28284950f7a037419580370e2a0dcc791817300760a5c268810500c617244e48549135a27d40e78a63146a26cc8078a690ece0c2c45e8441057e04f214bc07501ba125404a832b006e0dcc791859d0dde253c0b9807501ba125404a803706e63c8c2ce84a308f6141480a843d08fe14b4328865f0cba0a5c46381d719dd0a5e14b81bd0872094409187af12ea229449e42978e2a42a4151806705920d945209073052d11fe23d809501ba01d424a803706e63c8c2ce8173202a10f401984a308fe189430e84bb0986172c09d8b09004510f60e8818f087a36ea0b9c07501ba125404a832b006e0dcc791859d09461c543de86ef08f614140b984d10b9227f44518f9b14ae294451e8a65147627ec4da900f14d234c418588bd088207b409e48a38a0a1bbc26885c90a4e14842ce832b0f7a228c0f688cb0872269c27f863d0c6a094408081190a921ebc4fa8ebd1d9a298c2ea8a4f1031269e0c68c2691470cac1b986e70b3a1c543de86ef0a0a36ec69889f514c628d452789b314d2206418388a3107e25c618687fc82e701d406e8495012a0cac01b83731e46167438a86ef08fe1414034817310863e6c52b8a59147a284c51d8a0b201e1d9c23e88c7057e0f8680e83e082e7125403a809501ba00dc1b980690a4e3c8c2ce847f08f6141480a8dbb203a05cc0de8ff303da251e21c824a82e70cac3778947118e0d041b08e1302e637524a3c71503da03d415f876705460d94520907305250dce0158d78806f01d406e832b012a1bbc23d850506e600dc01d810500c6251c79184a50b3a269c7cd8a57147a25c458949a78a0a0cac08289c900c63f7c2ce8a47115a10e455f852d0ca2197c32e89a71ee2094a55fc6e1020a130425d8757031a3e845934a478f7a) (ReplayFast.packedGroup 6 0x4ac614e92af8f7a0cac916475b8eb64ab626384cd08e94aae42087b9102544ae7c5912b0ead4aa67858011238d4a9e263820e92e325c40a752a58dc23d92951c6e1115a05e294fd121029d4a4e27381cca51b3ca49259247008e1bbc45f86bd251a4a4c0f6929d004e019415292a1057e03fc07d80110202046c268808512ce28c462e8476a5273ca49469247008e12342cc86f50d8e1af492588bf252646540c5929ea5431c642bb8764a53f1c6437787bd0656207452b8a5914a228444c5876502da05ac15f8009039e284c07f86d72537004423b5293917e1bbc337819125264a563de91cca527211452c817312aa29ec2f5890d0b2a22143f9528d808e3ca49259247091a4a542cc86f50d8e1af445f86ef0f7a4a4c3de81ed08721c642cc88bf0dde47349468a5714a228447de929aa53b01a480e80f6a4a306a4928529b862a437c184832506be105415f8764a52b1bd436386bd25294a6636c8a12a52f004c23b52958b3222fc37787bd251e4a4e8ca832b103a29447de90df252322b43d5528f8dde19bc4228191239a29644aa85eb0b2a4a3645687f2a517049428750418dae410480c518983da4622944c4ef015d4a1e01d9210a0831b5c5148a2d1f6a40ac8208464a41348240b852858c6e22e2226c44d0502113a941c2a321694a0626380aaa4ff1c5436b84cb1e320e2c398527d918e0ca479387bd0616011c7de848d14a2166440e522f807648ba93dc71b0f2a1e1a93ccf9524ef418424752758882093a939c6c9008549c60f680fa9177216445d526fa0762072936c6530d3d486e0e7921b03d949ae436835702fd49a63de803b2465451e03181b1228d232e3de832b1195473642291cca4cf3eb416a915aa4cb019c164876712e60352931c8852179498601d8f2ea4bf3c9492ed02b145a317292dcf950b72123292cc4cd08c5495e21d83b8a40b0afc90252558dee123c929c01b043949461af83b8a49f235c77f524d807648dc8648438a4971bf49235249886a0d5c20c5247808e123a922c8630519490e39b89b8a483215c19e523f945e295a901c0630206480a91ec43b083142066f59081144d48ee277918aa45f075c91752398b32286291bc1d7064e05c28abc0d5208b41141f645a99186455a2d1c5a30b5218a291ac1f901fd48ce8b7856d137548c64a1895ea45f05c47df830aa3c347844c44899913210f2916c30b060e0d7c6a7522b85922b3c5598afc8fa70cac38c87bb08aa1b6401484cd14261aec24e8a511372277c40c916f0fa611a2914c1e5034d489e2748474a44b25bc7ee8168a04b0c9c8125223a06a0c22910c8bf0ec910f61b5843ca43f277c234521d9e5e27a4234521b831e05a290cc4550052003290bc2d901fd464635e9190a42b23643c652139e0601a47bd81f901ed483e21d920e944f1b5451350799e0641e2908c101024a0744065520f90a624ea906d01d0495482e14e80b0944f221c51352098b3217fa903cf7b01f1481608080faa40707540654c0d864e303250ec59914392cde0fa8b36a20321048805201864e3f9a8ffc6990b0147f68de8468a3f716dc31451f9810a47de7db8294a3eb25a452d51f3888209428f8cff112bd28f64208a3ca3df272c1f851ed83a2040c06551eb898e11ca8f4c6d523cf221c39751e580ca1c5c8f1c2a5053147864a880caa3bf1e1c3c588bd057e0fc28eec1d3084e0fba8c9d1931431476e42387e4a3b31bdc472871b05b21e428ebc6190c360dc28eac0650e2e02247db8298a3a722f440951d185961da28e7c6d908d2416c3f151cd917e204a8e5c69323933d242c051c79fca139c23a51c5a10e17b28e1c8d90f3a1e328e0c6fd091d46fe42285ea9f03063c7c051bd94ee28c28ddc7970af146e609280aea36f11843b351b594222a02584c5af1611082609286950af50806104861b040146ce03684c4a363131c234471190c21c428d6c4550af6131c8d6872ca35f1c5c24e51ad944228b28cbc2c9053a019c38c9196a02f1c5c80b51ab8c4e23c28d4ca2d0e61469e3e68a49205628b44468f210fc54696313820aa347142424b8e708a1f1a6428751a18dfa16ac245519f89de15f28cec71b0dee1e544698786a33740dc8875199a04205aa8cbca2113560a528cacf950b5a12328c9ca1314a1464635f8790a31f1c6c3ca88d90f0d463603480f6a3173d243498578a3130b6407d48bb8d26180a45ac8bb0c2222d27b3c2d911b23d9a8c3c4e11fc61afc23a518585de0b8a8c1c5990b3a3e54246518185461ea28bfc79105e21e1a8becf5b0dc544be37b912e9ec7042c7b1517b83ce060a0c9c0630206064a8bcc35f053545de081820703aa2d1a8bac8d30f1145ce792871522e329dc4a5516f86560c1a8b6c9bf071945ae18a90510ba20552864c18f219142ee1b290ba9f3f1eec189888d0fc53dde38a876c94cb234c429883294c7019c7974a61835206f452ac18b02a1294e36c802b0b2e119c4f48959062a3ddc26b4a45863e3e7c1484a3d91121f7251dc0cf144b3e7c14a4a238d7626e250cc8c7065a2072509c7191291274e0408083053a131c3a949d193a627424e3c9d3138d26964e989a49347284c4d146bb947a1aea4f7ca3d13dd284651e8a3a801b29540064a0794aa281a4bdca5512f5278652a8a528c0b299430249dd94ca29124e0ca6513c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424c184537381360c5c9258047091a1ee42cc936ca6e31c6424e536f80ca02029b6c18b22de0cac4dd8c93131600040b6536b8e2a230c3b24fc79f8e15ea639cc7308d14da615a9288a6cf1f8441f8600a6cb0b1c6b58e6705e20b729b1c065260123ce30f820491db23cc30c88ec8cf71b1435e84c7099a19ea8eecfdd139a477204dc09b24950abe157828ca6c341242334ff59fea0f9a9afc5990ef9025604a83eca6bb073c0e98f7b01ed375634c8dd4812b02543b24839864a0c9c41c535b802a08729acc3190fe94d5e32988f0896f12dc3b35355803e0872890d12106114c0601593008137026c19487bd1e4e3ca4023848d118e16649a9c81d26a329449a7cfbd269b0d9c998534ba09e0c229a4c3150f76165c015815712ee413c9a3c36706114d163538730a68723044228816a3b71b5444391daa68305cc501533f9ef6079c94e533d8f2a24e299dc8a50ff94ce638b8298a66f00cc2798472a66b06b401381910b2a0542999c4c703994cc63de83290615418e0d682a509a2418a50ec181143a05fa997c32721de4cb67df90dea657230c96053298e161eca46ac84f0bfd233e46788d50c514c9e1408134a1a7434c0ab5325846a08c408081cf2571434e8698308a6471ee4194926f21bd4c8637381cca47f4aac91f8deaa3f705443de832923f54c7e38a82c700ca0a94983531d9f6e022298dc96914814c6631c869ca62f214c3005315853a0cca989c8a526231efc4258f649dcb06e477240a38066028a987c315029d4c3603282a50f51489e0199226a617003c23b53059fca4a4a960c2c725814be63d9828110d94bce26384d1006611d2976c1cf01fd4a3614e91f8a40b0b1c38c90e6a3fb01a41cf817501ed47ee40e91ad82e625da3e9c715058e077e15291f88137077c04d860783da101e023929c814713a4239409b8136077c034928d08763ca49259247008e123479386bd0d921bd43e980f701f207e40fb8413059a101c0c5843d08aa00ac36b8607235a4bac8fd91fd01460ee43de832b061a27928fec0230b1204ea8fdc3bb14c24c144bb51ad8dae115438b8885114a1ee48d791ad14861a4c4218f2a8c0f1ebc3038939127a4bac2fa84971ced3cc636386c511311f4e92386bd24963c9c0ef809b251a3c0c21e845500561b5c265860725d611a498289de8c0f1b5c22a8717110a229478087b9235e28a221ec03308ed02962778f49085d026e0ef82b5251a229c034843b248e011c24686bd0d8a1b1c3648757087a13dc271809b01ee03e40ff81f7080e18a41dd8589014a03ba04dc09b013e008c1dd858906d24bb48fd41df9e621f4c26986d725f207b4013928d1e52491c38a8065054a47f4975846913be27a47da8969052a481404241d983b2181c0ef47d39e624a3497c91c9099a3d9c38c8065114e07b422a80270876492c9238047091a3c9c36286c725d610f43e991950b6e16cc97984970f7a118c4ef89e91f6a413c24e89692612040407d80f7057e01c48b4862903823e2a984c08501060a740d48f8a8fa73cc4923928d114e1b1c023848d0b321af49258f271ece1f4c19587aaa60f47dc04451fd8dae221445287350b2e47f2805c10b20154be679892f909a61b5c0d68455004e492c7938065054a02244af93058f7a46ba96cc597062a1eec96c8156a6071ef424e52f980ca4a3445381ad1e62009c92392eb25f2258c4bd8a55258e465297cc1ad004e4be47a49301899a3d8a97cc6c50d7a1d3c3a884c7053a0222975c6c70d7a4b9e2c98597130d3cc6973871725f23cc4973871703f24bac92352ff887623441b5841aa5cf3cc40fc92470dea4b9c77a92b9022f004c0fc8f7b022e24fc0bf52fd89be18a2979c1f9026e01bc1b481b9034d4b9e798924703f24b9a798cf291e624bcc38a92f8a5f70194152894312be021297cc1ed004e491c35e82a508ee4b7c95c82bf0202046c97bc4d123f14bd626382a50202046c8fc84ff057e12fc07f51c98d32046c8e452f3a51a229c79881ed0876492c92386ff0dea3bd4017803525be4ae415f82cd02020a34979818d0d2e218c30152f38e3201947f2802725e606a40e684c723f20a741dd835f053640d495752f380ca3f9401381cd098e47e4041829d12be258c7da897b0536053c1af830d076d4bc64be829d25df259404051f980ca47e2976c36902754b3601392cd01053cc60c581ad004e492c92380470d7a12342cc80650e324bac0e792ed054a11dc0088f3101f20404040895f20420cac0b54f31839e0afc14a89ab06563cc2976c6c50d7a4a34453847725ca0044017810b25da03e409a82ab05fa1d42976c18b01c610341958b1ea5d7019435e81ad004e4b9c152847725d34ae496f8101057e47dc04052e78d7a4a344538477005e4ae497292df059a04d2972c6c50d7a3d24273874ea5c74024042520d837a4832970c6e708ed4b7e007801101fd4b7615792db8636098296cc95902dd438e015859721c54b5e4278834a5ab0afc91082d8a5a71b5439652d1857e0b6438a82a500ca15b4967c9af0529402e36b84d320161cc2966c151259725ec4b152c98da61b5c23b52c783220542962c2a50e2e13443988c5d25871b4c23b52c1854a4afe03292a0a57b01944a1895f01014aee19c85af17094ae6007801101ed4ade2c985e8a56b0644959c5af0305) (ReplayFast.packedGroup 6 0x8b604d822d036606bc99f901d00d20de404d822d036606bc30343c19ef60b6491a422d845a3ca21c5c2bf216108b611683c122de0e2c7a7802b22da4cfc4e2924b232a231c8c18916a2df0f04116933f22da3dec034838b232603e415f916f1e35464e1c583c1045a4cfc0898f1b072e491c8ca86f5092e06443d78c20a2df0e5c38a924b232a460c87384970b2628e45039042a2db0f0411683970e2a0e2c04d92131df20a8c78d84550dae1cc48ca8a2d092e3cae815911a845b0f040348f2b045a3c0c1bc50f986224dda384c70926d50de61cb809b2496011c463832d01ee0a8c1b18f09058e073c7c791ee845b3cac1e08069045a0e2c1cb8ef9008e03dc0e783789df3132c37392f286f30e5c04d82a3058e0de4925422d9e560f0404d901d1df2108c1164f2b878243e4795839709963be287ccf0300d2026c92580471e7203dc0f68fb786221ef49b64f4f8dce489a795c3970e2a0f04034809b1df21b5c7958731145228b48108fb512f6011c24685991e9e03e407b82bf215e001c14a4f4f8056271c80e4f2b9e9e0e5a78dc6e708793be61c586e7078210f26ddc59308d10e361888361071931ce1888dba87830e5c1c583c1098e134c99043c181360f041cb4bcb86220d8418443798e2a231c873832d146e290451589d10e660fbc1bc83f093871ef48b744078202042c93843c1854e009c1b291d4872f3ca41cb809b138a0f040d481b3035e01a478184ef239202ac00792b90e3203e40e781ed057e1094461836701290f064e283970136101c1e080691e0613bc909933f26ba15f416384231e92230c4cec3610e32025239bc36126610f0601384071ef627141cb809b0e320a84032873703f23da44d789670102022408084c701f603dc2be82bf059a00747a492a1117e0f022d4c311064e36ec5f585a8880f27141cb809b0e32101c16383630e6e3c0c277857d0f4e3d2421288c3012a073c0e980fb253a011602282dc8e6f0b1c01382a100ca3c6c28789af098e259c04081010afa3d2446192a0880f1cdc0f68407072e1cdc08d81ed01f60afc8e48719138a026c1508065052a3e3c51b922124951cde1cb809b0e6e10a47a4919f0136232c9254737872e026c39b917d1e0613bc015857b0cca01a40c5831106ca271c4bc897b133a270c99290f907191cde39b809a872f0e5c79449878b26261a4e2c6ed248d08b6015809b020240740c581d3045a267c4bd89c68a1f3c6c03282a126390e5e2878396922f06442c991fa872f27141cb802b01362f2c99f891712ee34c40c89194922f026c1b28916979727140fc809b20b23edc5e549c5872e00ac04d8365138a257c4bb89c703da101c5e5c09b05424dca4e3c18b1a61271604d89178622413c18487bd24951cde1b2831103660a848b69058872f0e5c287c09b06c2143a1cbd37b013645f40d9802700ca0e5c97281f903da042c0c580812596053a287d27d24950e5e188809a87173ca4795809b062e2f2c1cb802b0b2e143c99f838b08aa1b5492580471e4e1ee479c929d232607b2287c6d509a60a9c8d3846887170e5c2cb802b17961b5404d831709961cdc23489e9234e25641c58156872f026c5e5888d1e560c5c4e2811b05460e5c8c483630a1e10947ab899914fa271c274857b0cca1a544238916938f026c79589c502360e5c8c4836317960a8c18b850f1eae26fc7da9338872f3cac4e2811b17960e5c0348033244e13a436f857d0af602b417b87ad0d310e5e04d8bcb111a1c5436a82a30e5e28cc4e38a2908c20c5c0d98397013628c44b38f2b138a046c5e581ed257247ac63949c59796026c4468f2b062e1cdc80e860705460d8c4e283951eae0e3c0d484211df216549684ef99e561cdc04d8bcb1df2181a968c69704a9271604d8bcb0e6e00cc36a888d138a28bc23984c7202d3d3e151809a8e6f2f2c36a809b111a3cac18b81b309a20a9c7a78363072a1cdc4e24397872a0e5c1e290e724953d3e26881ed18e6259c518901698e70a9c0d9802701160224080800700164b4407d4bcb9e56026c18b8c73023647244448bcb00561b642cb8f4f267e13bc2bd8695108e4d260c687e52553055491cc95914993d3e7958c731796026c79481b30b2e00ac08d8317269206cc0f682a101f60afc38c8065052a4dfc4d54bcba392046c04d917d2552139c8e381b30af64ae434a8241047607b40c68425179531ce794937d1e9e165c36c802b1e56026c18b8c73267e4e040ab838b1e1226ac4f09238871706a4795901d0b2e00ac04d8317053a0e2c05784c7239e1ee49255381a70225da639c4cd18e63c6a9bed37d1e514dde0a7937712ed4e060b99238a6ff25ec0ab5239a496011c2468f270f7248e29bed37b013645f40d980271fca3d3c78d8065135e259c9998088a6f7026c150917ca6f3093c0718254a6ef413c6dd4f4f9e5607b420393770b2e1b64015809b099a06cc150846900ca3d3a9bbcf2b03da3f9497282d925be11da972c09b22fa0a840d980271fca1c649728476a6e7026c0d9802700ca1c6404492e50eb53be61b18ef8a33f3c0c8cf533985464ba61b18065267145b67da916ca5cb01949744f2ba6e63dec04d81af062e3ca49259247091a465479387b90b321654421819102a625dc4bc89f102e6281452591cd0bd61f84795866d0daa1b649725375872a)) (q (ReplayFast.packedGroup 6 0x32fc033822c997f08b422b82c909aa08c436b8715005611540f8803b128600344f7856d12ee277c4b789ab1312484465f91a10dde1ef44a54cbf8dae1c54015822d0b26298423487ff098e432c2be857b015e26f417b869921d61eb2118c45709aa07c41168f3900ce08c21bec22d007606343ff92311ba508c6277822d059200ac22a803b128600344bb899b12de26ac908857d0af63d24332837d0d2a06bc0c581d1085208c21bec02b031a164c7a1815506fa32fa79cc22d00ce115c15a81f109de08b416484d50056115401d8943001a25dc4cd896f13564844660857b015e19940d481bd14c2062c0e88597029e08c4456830d08420eda22bc22d09aa1154015845700c63ce48d091ed862249a28c5c063122e491a79cc22d08ae06cc03184d50056115401d8f431e6f250c4bb47359286266a286c2a12579115e116803b09aa018c22b8f3909a614348d086ef005611546a786052649143636b802b08aa164c90e450b9e6e064a22bc22d0a1a142c39a91a108ae3ce285ac81102cd3ce60f887351e7210e411691a10dde018c26a803b05921c6490c8963135628e46608295053a42d48f684c72442462a8f6c02b010606a41dd83b5110a22b418685970f72473a85ac6ef020248848e54f39845a018c26a803b1a9e47b479bd21912dd353e164822c8e6b08b426a80630056115401d8735128610e44bb8f4a8e6b164c0c680630056115401d82c90e3248644a189ab12ee330414a8f4302aa0a740d48d4e89ab07c405184d5098e11cc0e6800f0d7a123a26ac4d503e24c7439a8f391e6e009c0d982a7045a018c0449137045a468437782c926493ce60d982a7045a018c013803b12ee25f47f88965145e064c0448081098e04042bd869923de42d239ac22d0e6a131c8f84735845a13540d9931d054e018c013871503e200ec044895f12c6259c810897b14623cdc8d0873508ee003c79c832b02e202fc8fd47358da61b9c44687349e6f06cc013818d1e6d4c9651b87150ecd23160318027007606b408188c5032548fe45f923ea45305a43ffc59923061ffa8f8c473001e3f5435e81cc942b0c540aa4a0f837248a2462d1f10105135698e81f109aa028c11686758592019c38a803b004e0a9414a89ab1f1e003451b900089ab08b498e81f10a1a142c9b691a10146115e377822d0592019c38a81f10076009c1528295135626bc7c7800d1f5e259c51b86ad08ae47b421c93250d2a131c26a857b020202043b281ab118a22fc50789d5142a09b433a8ae8a6db07c4051818d045a0b24033931d0e2a00ec01382a5052a26ac4bd800d0d5a4c94263936d001e4b2c23a8155062a1b9a9b6c22d0076019c164931d0e2a0a9414a89ab1fba06347ea90a30dfa4ce6195816ca64b08b4164871500ce0a94802531d83e24c12923c06305921c6415082949ce30a749504a238dde1ef451189c2935b0b24151924683e307c44d6822d05921b5c22a87150a1239c48d086ef21aa1d9a972c7bd144139c624b85931ce14b460429009a0121cc24d6c22d059226b2965c59525c14a0636a872e9f4f00cc23949ad845a07c47d3829d248e26b293ed3450ecd491e38a850900ce0a547da8f8f145228dc3b386a70f521cc44468ef8a46b16843145231a19a05a2915ca1113de400635987669f4f26b40f88715045a142403382c905460a5469f8d031f1e0bc451b82df009a4702567c3111f4e25dc82789430d720c224d6d231006607c4116850900760b245678003135a0d1c06781bd0202400414e80030e2a08b428482951f1e28dc3b391c10d4e005c9409006a00308b4284803b159e000c91882c9135a0d1c0678101037a00cc0bd848f0d7a11da4d6c00303e21c541168509007625bc4b68faf1fba3e3c51f8cc10ece1da437686ef117a122c8d08599031a4324800816d087226b2567c22d24620b2401981f100ce1c5411685090076472408381bd045a00ec284871523920404567801702f602ac14e84c7052a26ac7da800d14521ab43984acf845a142401d91c1147200349158acf04ce123a8e0c22d21524702918c1f1045a009c08284d1233d47ee01382a7011647de4af896714621cc48f7c6ad1285472606790b11f5e1acc51f8766a33f1c5416481de922f15b44d741f1845a019c116891703e200ac22a803b001a26ac7ba822ca1b700ec4b5c067216121be918808283e3245c0158455045a142401d90db12d60ad41d28107087206f443780af09c613dc0bd822d091a092c0f881e50c5216848c9c593234525ae116810512d5436e48b802b08aa08b4284803b02020e9603383a492d7245c116806300561154284803b0749245e48b917d0366009c116803b22fa0414031850912d645f408280630542020248bc22d22fa041403180270a1200ec48b8a8d0749245e116917d026210e448b81a9004e45b4116810500c6142401d82c921b6033c456896d077645be7c78cc0a2db45f4082829d1f420b2438c802f0eb647e286dc22d020a018c013850900760b24067896f208e25ec18a8fa5255e46827d2c5951f49245e116803b122d42c6067800d12dd245e116917d004e04144e2891692d725ac4af49c580c60a7404082c90e3247da48bc22d22fa041403180271fca142416480cf12da44dc04184c70eb6003c017848f1ee21b143a9422d845a3ca21bcc30d21b5) (ReplayFast.packedGroup 6 0x1e1c15f87b5053610ec48c4dc9a09e05d42cc8fa7006611e424a86e70dd60c542ca8fa31086372461e85e7064206443328359037a093a8d6c01922c9464e2ca9114a30713cc2708628a2db1bf48a3c04714e5427e84f8e48a22f1bbc94a494d917a253430d91aa872f02dc17283969ff71c347fd87b29ebb1c6c3c34d4f8dfa16e47ca849285cb0b9413882e0997f018c7ae47378e6e02dc92d8209085a08b2505c9851f7a31ca39bc22d016e353c11680b703ae00ec10482cb0e6e46841968a0b00ce0352505c8c712a2273c1b383f08e6f08b401d818d245116a64c48951063d0df6116803b005606343ff81691312115403189ee841302dc88b820906fa496c8ca88c706521ef439b87ff24dd0df605b911704120d8465f822d0a120b2c0eb8a0b0b520df491d5117816e08b437686b10dde122c92d8599064e36561b3922e841302dc104925b1f2a46544638329091e1ffc99186bd0d8e4a42104c22d0a1202dc1938a0b09de353c1eb90e9031a08226a7c9891a6340dc88b4a0b816e0c9c11681d7007632fc01584550a120b2c031921924c218144b78a5b130a480c06583d702e204040c685992396468434a860111861ef45054cbf845a14249824b379fe2266c1174a8986ce0ca43de926f266103c607883b694ef00ac96c49d3a0fe1f822bdca2f12f90abe98d8f988463009c3024129887207a40de824a816f02dc92d9195024207c409484550056164c11886d713a625dc4ef8a7b08d2131c26982af024a15ec3328699111622fc422890c855f064415749d38e2a1bbc981480f8e2a019c16482a305290abe0d78150846302dc8ca812903e204847ca848f0dfe1b1435e925b23061bbc15784ef046215f47a483110f7a0d948e6903b0611123665680bf1b0108c6277822d0592164c8c18101024a049c0d7819104623d243a7857905be228449388431b290abe05b91950252164c01581f102423e5424786c50d7a496c8c186ef045a06cc15781010206353c18887bd02ae46b48e642af8366018c37783110f7a055c4bb897d02e625948e68f4913a508c6422866f085217ac11a89a5141904a60f88121016e3e5424786bd232a496c8c1822d244e009c03181b325260a9c09480810112451c08084c70af61a643de916c825307c405b8f95091e1af49138027024246544b1812912f607a40c88d3083e302dc8ca822d2326048411689ad045a142409080b71f2a123c35e848d0b6e46548be802700c604140f881b303d232fc094c1210366009c05b8f9524b61bbc8ca895f12c605cc4bd83110f7a053c0ab92cb0bba004c50e4121816e3e5424786f50dfe1b1c35e919524b6460c37787bd0252115401585930462203c38a86d702de252c35d895914ee295c23491cd098e134c21d81210afa15ec34c892b125e064450a8f64824304940908127032205440aa81a9061a0c5445287f5077e216c157480f816e496c8ca8f95091e04a4118802b0f7a1bd459b880f1512353a8d1c2b50f1d353e7a491fe951302dc92d91950f7a460c3778a88901f1b1c35e9183045a4a3c7a4880f0afa040c2774b37816e496c8ca8f95091e04a4118802b0f7a460c377822d0202203c544d1cd117e295c50886ef045a0b2438c8764901f1b1435e88a71e920b2438c874f0ea2131c94684ee8463164c8d1822c825302dc92d8f95091e1ef424685b70b6646548c1822d04622cdc094880f03d22a248b68d4e951310e434c8f310af6094427284d9151145b638a86ef239a22fc52b8a110eca03047cc4d4f816e203c0948f95091e1af459b92270462353c92d512b8352092a6a7c22d00c6009c37782c9054a467c95084c7117e1a642bd480f845a02dc7ca848f0d7a2cdc913806324b61b1c3de919523061bbc0d681030322353c0b991cd266644aa094c0b71f2a123c35e8b370dea45b423b8129002600d4407516d820208b405b8f95091e1af459b922700c608c46a78fb5215944ae0138083259a258c2ca897b114a4a7a856c0630e2a0b2479cc2a50529353e0d6802712be32fe9998082966f08c438a80b724b63e5424787bd0d7a12342db85b3232a460c377822d0a124bcc45d8033230e0b2423a876709e628e44f091cd1e6218a409b806b03762cda45dc105004e467a118c0b71f2a123c35e82312525203e0f4812b215908c68be8027016e3e5424786ff045a14240828231055645b416482df16c908c611680b7232a3e5424685b722fa14240f88439004e496c24787bd0d8a1af48c18d4f0462257c23084d58e322b1a118d17d0e3208c222bc0111de908c6082850900c61bbc5638a39147e28dc1188faf1292002406742318dde278482391cd114e44aa0f8c105035a04c43368b3d26322e8205bccbf09aa08c436b871508ae11540f880b723421bbc40781250d2a4c0c2bd84c70dae00ac4ef8a2908d23f1c2cb888b1175203e11680b723421bbc65f84d504621b5c38a802b08aa3ce4810849d2196203c8744f3992ee271a05bccbf04621c5422b84d503e208b401d818d0b261ffc79c8125071240840b491fb018602dc5ce51fb8e2a08b479c812523f50e2636b90cd053a0e228fdc6d70056115401d91fb053a250c1c4c593031a1b5c015897714520e247a151fb8056115401d91f1928643362c9802b12ee277c7a184690352131c0574f39835e432c8668f42997f))) (q (q (ReplayFast.packedGroup 6 0x363e7538eab0f660d2417e825296d3372402683431f290ea67918921006e17e42fb870f107e1254427885322da1bf45b488251b1e142472983a89b1f3aac4818e4c96d34df46c787b10f660bf47b982f116d14df62cb8ebc875319c43c3871b27020ea2729c5f710a61bf44278f23124220fc24a8d8f104a165c72989031d7d363e9be883d11ca1de42cb8e531b1e0f2c701537d8f6e409a490c0370bee1c3c41f84951e4612bc490884f23031eec8134db38b2e3a7a490c9210ce236cc7758be5117e311476a88ed26fa0fec7064db39b662f949c44db386ba219c3388dc920c201347ca918105f60a343da86e90e36414c1a1832b0fd24e2c6d98311087146063389181270e0cb41a28e0ca717380c601828d08960c6c0a28db2a70f10e41ff878b0e36132c1b29040a30319c43c3878d0e261c6c15f82ed0dae0b6c0338ed5087223ec8c0492186ba2164490892912624e1c9c48dc90f1a013417682db088204cc5c453898a123a9a9c3c0471dd629cc35e86c50dfe3a9c29d8bb51d7a3b4c76a82f90fb2231c1468dcb0876096c4468750a70b0c940e7815b03052e265c4853b044e30c25c4c671164e08a45da893117110ea644387b51d7a31147698ed5116a240c72e83a9028a372a9c1c63f11652da66c1853b16d14e064438ed3116a111472e89031daa209447288dd1c1a22cc1e5863f1b360bbc12a49918f321c6c37b88e513214dfe09a810b164e2ecc1148b88a6fb0c940f68b8502b633b29bdc7bb12914dde3d78ea6a6e720fc3fe87f9114a21143df536d8b32372299ec06925b14c962dc91649a9f4b6403486151a9e166491e932503d20602992c59922ca37247e5842ca647481438d531d9f6a42e26a7d1150066464c2398479092a1b4c37380371a9e0c543dc88430fc217b48edc95514954456019847300664b6403080690202478401d808d024a464c24a932313f2445415f82c923b619ac2f48a03204205a4064854ca3b7236401b919108f14456019919325b201a4092808d00c204048f08495264625bc01d80cb039e44540b6902114064c742f45115824a4b640348101007601840199193011a4784991896f019e3f2c83085050196073c4d5832522f219ac2f48a0513ba44540199193062a476c88251798882463c46c871722f21062991c03b1fba281c0b485e9039e4c76332866b24e9478601d81d7058a47840b4531b80ce3ec414852d980661854852c0230d8611e27a9c1bd1ea53f9e0d481af1ea523be3dd8fe68c2b006401984790d7a3e9c01b84930b123c8c37387bb0c2a4af41939105003a0c5486f9193031a04ec4dc90a513ca066c81b836711de02c295ec03308f21b9c35e86d31f4e18543dd8315094200dc6a791931e3e210c94ad04f14861f82949cb27186214d46135291806e353a947c8c715131bbc544528da02a3f8c00c906121ae49be2db8dc887b3437c3dd831507b20c22933c2cb01a148f62cc859d22c948ee01d9236a30f33c466f853d19b5299699b917d0066299441e888711ba238c4598629230e148c3bb81d7041633da918c2c5242d289638b82c500ce289418f521780ce0a527f1c7231fc523a647288e90b7547ee42587b50cd61a6c87f4919803a006490b48558f6a278a30ac03323f646b4019847908e600dc00c8dc9123216248829061093e129425186eb10aa18542dd48558d821afc472926722fe190c3da8854a1771b5485d51ada35a4412914c32b24431ef440c520b9e0603da901c49f016d46b68d691ff893e3e9a8d6c033235a47ee7918472a35b246400e8fd5006606348c98c3a9fab00cc7ea91ad0dbe11d28e5c18d1869215619888d710aa20d28d6c70d1fa9434e22082490cd63ab27eac7af05ee0bf40564919806644547d389191e453ece46c843b114e4cf2647c717143d246648c8019191e37268308a72991f24648d688430f7a00cc3778c8f03222e144219193064a437c8278a431b924142647c0332326441418a87150daa41445218a4b093a27c4002815492333e9c019859902ea05dc48c85b90f7a1bbc7919193191e280c0b9904f239a3ecc18a9011061222f41af836524793ece48c8fa71e4616e437787bd0b3200cc8c98c8f140605cc8e68fb508c212042db80370946127c0bb8175003a006480a8fb3032219b434e8c331faa03dc62681130f5e47ec1974fb3826e04e400c929d08823f2c8ff8fb2991f16dc7d380371e46127c48c85b90dde05dc0ba8599092a04dc09c801d003200cc7c99043253a11047e58c8f147228dc4f08f8f1f6622f44689011202a18a47f1871f101e0b2403392a1037a482a7d9d1cb0831323e7c9904308821ef47d986650d22179c2f491ff08320d7c8e589ab208e0c241858311027e201c0de8c8e9f6711043de824f04a606a40df81bd02020c448ff84191f660d7c86951ff917a2344863862923f71c7c7f14fb38006000420c841d06be0afc7d98308a3970d7c88749198b7216b448c8a43006611e436986e70b2a210c8284919923244126e4c6d308f124667d384811f4e05d42d68177026e04e400e91fb239624646e451fb80661afc23c49198e1e3ed424f80370b6e3f8c1e0902d00ce246446c88e110ca405431451cb9f6a281c53f849f094600dc2db8fe3078240b40338919117a236447088450cd618a448688872029246638b917f0f22) (ReplayFast.packedGroup 6 0x120c935844102fe0cd41ab83250dce12942db80370566229433b875d123e24bc23c87d70fd2285c3b047d78f561fec377831b22b61e323aec1e90dce00c4387820d090649ac2208677056622940bf83250b6e1254281824f020206a40de81b9004e1d7418684790ec31b9c3fd86cf091212fc011475d8f7a0c1c4dc89bb1fee27c40ab814f2326175c35dc4c70a9d19de77e8691049d0ace018870f041a120c01b87bd062215bc24085b70cee040415986bb0eba4052159c3110f7a07a441f817f24d60c94183908b14b6205c40c88bd0d5e0aca35dc1010b6e120418887bd0e1e05dc35d875d804e1c960d990908d7704dc37381e9267e4af494686bb02463d6c27091830f5e142410d887d21a6106233bc31103d220fc31986730882247c348824b0cee0c940bf8419026e072c35dd2bd026e1b9c27091831102086a33bc7bd060e26e4845903714b62064377918f205a4622339c6e7221518ce0f4850304a60d74436456f8b660832281c1e922a913f630b861d0b7510ce281860f09f910c63da8d3b0cd601cc3da8d448753182c30b84f8870f179c843846286931eec1a4438380ce1c647d8829a869f0b2c2848caa86930c9c81e42e9a07a49ea173c2a30e5d0ace1b28309137240dc7b4901d221e40b493d42298b22422478e4219a63208ea106c037045200c4387820d00ba12d410c8dc91dd63e54159892f031a3112159c18d188a0bf47b887b5220908663878031041a08a41c1850922da08648a488bf05021ecc76a865311d6184434d4219806214240238a730dfe45b4114891f125e3b544978933124e01743878761118e3b4c72e8c451b360b340718ced270a0864706824506ae44642018c91051a0e1c18d83b8841b08a4018870f041a12d41418287008237248b28f0d10da249c499891f125e0acc5cf8c311d523934755834f044a0ba417386331d3d0ace28486bb0c6a397476a8bb5188a089446381ed01ee4a7403884fa841b08a4018870f075215bc1a48dc91f2a19dc1068673006108366e48f95002e08347758535017e041408382b3086610c46228f5b1fae1ed233bc3a90ade0d241148031125e0acc62243498dce129411480310e1e14248b686772292249c499891f125e011c53986c70ff61bfc8b68bb51cba31147698ed51d7a08943198761118e0d246cd82cd070a0a3412d8d428d772ed429a8e908cef0a0442d87b3117e2ed476a853520ae3a422b7c3a904521994018870f107e12542b7850922da21ac432835b124e24bc33b85950bcd19de3dc86ef140628240b988130eba372c7698b0b0fae1aea2b7c0311b9215bc7ca4673831a2c9a2b7c18d0b2a30da219c23b031a2f72218c0ab047633721d4cc31045200c438782b307070e0c4978ea687073a9c3d987b105020bc44368d831ee645b2159c2b31b910b9e4389377118e223c1738430869321c44488a6f0f7a276c13688c7079e0f246e48eeb245e3e52173c9db14dd08a61738037006208a461885d71d3d0b9e114803105ce31142eb8ebc85cf00c4114853b0a660ea4173866b06921424219916c869324c449282fd0e1e00c46e48eeb009a3e547b8818d184e312460a80a1013e30dc5f48bcf0b2a0d241c1828d06360efa219c031045214cc38783a9096a19ac48e8433126214ec17382fd006e19b441f85090f5e1bbc3b0875d118e011c80e81ed14e6009c12786630ade309c2eb8e8a8adf06a436384df09e201948fc80830542257c798817324522b6a219cc4b0bae3afa1d4c2290a7600c4335866d008201746e49165176a142448e8931119a231c5db434986b6216c3ec8bfc85cf2c9c2eb8baa84533b34621803104520ace0c68f94845308a425280371d4a00c43878dc914e6459435e86c70dfe4be42848c4300621c3c498891d124a3b4446387611b320bc43d7910526fe07b467593851c160d5c88c8403051a1fec71d8365063508a601b8ea5188600c438784b5008201746e49165176614247fd8931123a396c7688225118e2332018c70f0bee17e40188ebb1e4600dc7528ecd045214246e48f950ade3aec6218b0700ce00ac0a292688453011c775916d04521ecc45f82fd05e23b445d980f911da101c03442298b2e2162018c921006e17dc387883f092a3c8c25783a906920b9c3388b891b66216443187b90866011c7758a730d7a1bfc11482fd051a04d43d78031056609841868efa8c5b40ec4e142299cba08a46224433971219c409985090f3e37247298e0d1f2a0cb446c42e7907e0b9c339885f0f72409a173ceeb05ce0cac8bd42e79bbe37ec6018e030a0e14ec299834f0c5a2de47068ded05fa1ebc3a487b30e8e344c33b8e1105ce286c1c289db086519ce33988670e4a2a2429d85090a663724106804d0656377c7068b791bda24247b882fd06a20284708828d0fde0982544ce9f1862393448481451d521fbc6e147259f2a2e146e488c3151119ce42c8d8f1b921c947ca434987523c8c49080370bf217dc387883f092a0d5c1a488590ce62da2729cb8902661e7c177878c8ce71b643dc83250dde206452b87cd112619cc6d98533005611926d9cc3104523932339c6731b1f14246d94673808e4cfc7c28a730dfe0d121a4c357064a20fc3388b69117e205c52b89651b1e14ec2848533008e0d2476a8673176d0d261a4824f253a06a401480650105)) (q (ReplayFast.packedGroup 6 0x212c3738665203a009c080883f057e038c35d814f061a0f7c4af888f10fa01948398a4101b1223e032884b004e020c26384d1251e254a1efc2bf20423ed40b9887d065a05ac0b6881707be001c45e88c724f60a94148487d857e0b6416980650e320a3414a8035053a09820fdc66b0cca009c0c6883f12ee25f44ac84612042259450682971096135407f86bb03f513560e781ed065a05aa0fdc2bf00ca03664258083098e134429984d512a5035e0be901d004e0834018870f00ba120425a8101004200dc41f849500c2004406b80d903f61994335887d0dce212c35d888f12fa259453a8082911f407435d8027031a223c0a746bb835206cc35d488fa03a040418683110dce009c0c68449114a093c43481a90b764a7c32c84790d961e4426386ef010647d4914487d907e0a5c502897904691aee224824e83f7004401380210062063441f84950bde28144bc81fb046b0c547d241fb80621c3c02e84b50dce11e40188021031a125441f85ef14123fdc08086ba82fb0084018818d0e1e08342418037107e1254336847d140628245028a0d20423fdc4b28979134a432c0be810100ba12d40fd8027035a04d499a822f05de1b9c0e792df01fe11e403084c71ec507ee387805d096a04043368483092a01a435d92d882fb0084018883f092a11f45019021219619b40c6870f041a120c01b8891231a01a40e7865b01f205a4000817d00664b642798f5b0d3a2a6c61c80ef189a16542c482f10b7647ea0beca0512f228243e68495096a164c2318f4300b6131c7a04021806208342418037107e1254010866d032217bc50487cd046a21f4448817d231a07ec336888f0d463132448c1910cda06b40858b291632193c98c488f8cda463403481fb03f203e4351842705e2305c1ae8e1282fb0644336817d153e2cac550888f0216446c8fe417d926224bc48e8f9d182e313c0be81f9079e3012447c66d1656313461a810b0a6a193c34e84f71855220622a911a90fb08d40188021032219b41068107165216dc351892f165508d60188021032219b4106870f00ba12d494885b7046a04c4099828105fa21ac80a869d189908d610680310e1e017425a81010042064424a883f0cda17bc5048ff7090600dc11a801d02ea03fc17781350d764af211ac0310e1e017494884b5004206441068483046a0a041ab813502fe0e7c0fc8329152d08d6018870f00ba4a441068481096a04040108191092a20fc33685ef141a26945048965140605cc2418037229221f444081ad046a08bc1e683d5102d22061cf81130fcd21f60fc87bd143a1bbc8c783c120c601a2409c12f0fce00cc6a7809100451f9e12c91028faf3ed44c0475d889209422b7c2a50add18ce38f84c485d30afc20c835f00ce443c8bc42b3877e0eec3de8f888043083401085b8814f079c8a080f6804300c438780a7096a0a1c02e82750056164c0108037107e1254194833f16ee37e429a853b070d029e15986e7004200c401b883f014e0c341ad87e90fde4524174456f89a24752174c7bd06520c1c3d589b921161bb435786ef206e296c1b39055102e4cfc45e82e8814f0acc0108031041a00dc41f84950c6645243ae86c70d961edc19480a70cca247c49787870dde206452c8a5112aa3ef42b785e6814f00c401082b30c66452410680370eba1b1c36587b70f821f5c22483290fce029c129824f00ba06f40e081b90b6e12241ba83b71f4201c4262903d09bd029e0188021056618cc8a4820d006e1d7436386cb0f6e1f043eb844906521f9c37381e702fa07841ba83b70772029c11b810516f62c7c2eb8b768faf0ca441f8bcb06220d848458a5b102e22f44638787126224bc3eb824f02fa2b146d7475d8dce1fec45289271252249444b875d02fa093c3ebc31106c220ec5fc8db70bae36e23aec329062236d2319c031107e125442d866b0f7a0ca49a18a5914a225547de8f930adf17bc0a2830685670084018870f10d60d6c88c8595062a0ca46d840218e1e00c41068483006e12540f487bd00420c542ca8f0d10ca21ac88c844105020a1c1ad817f026e04e42db82b304a6093c6e08dc50a66371c6de891d013e18f420c8027025e072c43e836b25f90ace41f8665123e179c20c8a0306be4d2a010c70f006207a441f8495004212d42c9802b050e01748a4863308821994497824b070e131c26684cb1dd206f2010c70f0062083424181e9006e1254373856f090216dc252875d0026007409b8177056610e401086cb0f8211e426391830fae122426f88130c6603dc339891f125e22ec3c34813804e131c0f4881310fa04bc45d82ef1a4921f60f489190e2a4bd2409c1010cd621b42a7828113ea04bc0b9911712311f5e77e8635049d008621c81370042004c37381e90da21f5c409887d0c521fcc33b487d8e26007425e87230e3e4af415284d1004e22ec07b80ff02020afc8fc481386d621f420c47d78dce22bc43b8479097a18a23aec031041a1c3c24181e90dce12942db84810f7a00dc0bf926b064a0d5c19a84410eba0094008846d006600d449f828d00c61f5c40988a10fde229449384d1054e0c442818fa11a1d204e3de87ab0dde463c46c82cf2072106a3ebc10500c61b2c3f487e7098a1d8424486910c82140c87b8fa11ee213443a84761942e1c9618887248ebb00c438781e9041a) (ReplayFast.packedGroup 6 0x17cc77540c785ea044c268842e814f31342998c34806300840189293041a193c474859523261b9c0088033006a224434880a7125622842688c2a814f3d943fe86cb0b0e1efc26285bb063a031a018c665092a131c01885930056118c84385e88063008406c80310b2a30dc61e88430b7100c606c846d08d618d401081fb0906193c34e84810b66029c27080c702ea1fe47b28897006105d6365821b181d031e22488a505d231c2053c4c7004e072c22488a51eca1b3c1748489097e137c011817702ea029c0828b23150e2c6c06392fa85d307840dc824a8397009c26381b3039622847b287fd0f6e0c3485041cb836613fc153862503962f1c1888e05179107ee0108c4512563d940bec6c722cd0366235802101b2311c61b8595188a248c4958c4b1eca1b1c3df880718060d0c1348a7281b311b423586350cca008424a84830c9e1a74240817d0b2a30f42f48a03140a30ec8108979126a248c49580d9188230fc3e781550002009c806921b253905f631a864f0d3a05f427e85bb0b0e16243fc8f65114a24ac45084ff054607ec011809717d907ee12b831c82fb16c43df87f91eca22944508897006213fc0d98625097a072c54986d08063460c0db806b1c0a02a2010c17d01ae00c4010818d006e20fc24a81fb098e1294121c5930056471423141fb831a07ec106c59311d107ee02d818d232623a20bec0d702fa0084018818d006e083438784b505d2090c0fd84c90dce212c23c8025006613547ec82550cb606a40cc85bb0c1a161c0e588a510d24a7c18689770b1f413c4e144d5804a112422081b321f113260fd8031006e008406b818d0b2a23a20fdc031041a00dc010817d01ae1c3c25a82e9048612040c68483092a11b423584c903f61654592853b185d07ee0c6883f1096163c0fd85ef1fb2233432d84d5065a16ec7ed858914b6205c45e88c70f1a1e1c36680ee8bdf212c22484411416135494e80f7049a01bc77e81ca83f7063401d81fb089211040eb8a0b02d107ee01d884b031a3f6412a81cf0cb606640b4820b130a07ec7de8413127a43644e1458f9096063449289311fb2073c32d85bb10d20c342f7803b0b1e05a22f7c4d50b1f26147de89c28993063441f85ef1872280c6268595204224c448e884b1fb2036426a424389020634387866b18662ca429a8c4d185211ac121886d06ae0cac60243df8ff61cf43684243965214d46148a9b1042208c368873b0f6a0bec1788bf30486030446642e98062008438784b501ae05f40c6820d090600dc41f84950cca193c2f78a03140a40844bc82e9004e0f7c409901b0d3618ac30686370b762084413882311d216542c791930dce4a7c00881b303561324591807b1845132648c8b2116622cbc26884c90c9221c444a860914d92466082853501ee07b41938bfe91d32c9461785351849204e0c6892f1266092c0e7816900761354425859518750f7e327818d035218e40a8814f0d36165418689270dce212c43485ba85d300c4010818d092a20fc33285ef14064084106864f0e1e120425a80d702fa120c01b803305d24cf401d8169039e0f7c12586390d36247c06c43df92660d743e5867285d300c4010818d092a20fc33285ef14064084106864f090205f424180372036247c49980d907be4a7206ccfb5204200ec0b68169064a073c0eb82e90839035e0be802100620634387820d090600dc41f84950202017425a848101ae00ec06c82bf05de04bc88a809f098e3d6c40986650c9e08fc80d85ef140628248108fb51fee05b40b4923b0a8e0c9428480c322f1204e01d818d0c42204c0b4887d9312254442dc0670195204e0e781d724e9188633587b51899036601d818d107e036433585ef140640840b68169064a073c0eb862117e6032461946218c9e092434d841d0c22183441188eb11d10366080818d107e03643108665123e24bc2f7878d1412142456e4621831a18840eb82c517a91886220824f10263dc40fdc18d03f61882409c18d013e4452310c78d0a1230d20fdc18d11b214241648bf081b300ec080818d107e073c32d8169131240844a88a03052e212c42d85bb0c421624105881302460bf403180cd0a12485206bc03100420174106870f090212d40be818d090600dc24a80d701b2280c81081fb01fe0f7e0e781ed064e05aa121cbf3182e0f4c62741fb892a1c3c018820d006e120c010817d00ba12d424080d701b228144bc8a031f6a40740138119031a038c1ef866b03f605442ca8919153a2f7c5e8824310fa0d5c6028163124301944a149198232407402e891883f7038c08c901d00ba06340d481fb0c9e092434d89190c6e16544328c13187e208c47e8c4083f74de41ae81fa92331c3c25a864f0ce61a6c01a860d0b76214414682d721060b4a1efca0512f2280c8278027031a20fc11a86e71096216c1ef88bb861a270a06cc18d107e0a5c06c85ee90fb00c41068021031a05f40fd81a9004e1c3c25a883f092a19ac8a487cb0bde2f7c60b88270dce280c5028c051f6a25e41e6814f061a21f20fdd37903f619ac8a48bdf17a2209c41181b3180a313c1f1843883f71aec4988bd281b3040480e81fb0cd604640c6883f0dce212c42d87e701b203fc32d81ed09aa16ec19689891fb61f0c81b8a5b0da2205c38988bd118e49ec152888f80ca260206cc11910b6)))) (q (q (q (ReplayFast.packedGroup 6 0x128424285fe89431b5c22a871510b200ac237c46f0847108c0c587bd0656288c649830d22c511be2d589828847062c36087b70f7e0cac5118c93061a4cea1e8c85907a21b5c22a87150d7a1b1c37e87f9061a288a1e8c6930996199417481f181a61a4c282850903e2011c2f98a72863b216434986970cca1b8445081790ffa3d9418687bf0656270c4dc89bb1fee262c18e83d1092a00dc2f9854d0926142402343d18d2e48240e88a5d0b32062c0b6431d820e011c539859902e2085c0b641fb8dc22c02069c69701a6216418e86e703f6229489981790ffa0ca43de830d060e26ec4f883d107cf3c8c78d43d1835a009c4b8818b039507ee1e8831d01a61a4c34b8f2301b207ec78d810703aa06bc0e2813116650f46069831d07a21a5a1ecc4bb03990f463738f231e3607340d78027098e143a18ec0d310b21a4c34b831d0a0a0f44284822d008e17bc2f988c714e605e4452892b123624b42118e6687a3034c349869707b20364438810703aa225419690e913122544162885a863b034c1e8831d07b316ac773431d8d2e0c7424a869307a23ca4438832d21d226244a888e887a31a4c1e884cb063a125434b866507b2034c42c86810d261a5c3df85ef0b561bf48d0883303aa14b423789230976337a1ecc4cb0dae00ac1ec8469118e431c51c8a3f146e3f746ee8a2b09aa3c64083888525d6072c52e81d303160cb42cc816a87b3277c4e0846113ee135408383e687a31a4c18e849501a6216434b86e111420f640bc8f6507a21efc52e8599251d0fae7de89cb07d50f6642c8f2910e2075444a8067064e0d1c4b78fdd24110c7634986970cca0c7408383d90996354c44043d98d2e0c7406988590dc222841e8c1791eca1ff43db87bf061a0ca418389bb131643a40e5431d81a6216418e86e1114203641e88f650ffa1edc1868329060e26e450890f487a3034c18e88a10dc2216489e431d8d26199426582e99a222202069c2e901a63ca417480d307a20c7434986970cca0c541ec873d137226ec50883e709411cf618a873c8943268c4f884a122fa165c01581548943042c7bc43d9858e0f621f3c5ef118e431a1ecc3e7039e0f647de89cb06ce12841f488c70bdd12860c5832506524ad21f3c3150f760d9c1f38beb0611034e1e8831d0d261a5c0ea84a10596034c4a889cf06ce0f9a48cc313212a3e8a250c4a10d2d225601d8871a0c2072a1f3c3e707da0c941938329117a214c7cd44a1a0c221c40e543d1863a0ba434986970a0a08b4083850903aa41840fd848f24f201040c58b1b17b20be4099431d85d21a4c34b831d0a0a08b4083850903aa41840fd91a1091e49e4020804d03160cb458d8bd7210a04ca18ec69708460ba4349831d110a229c36a83d1094222542658597005611a44ef902b1fe228b478c8f2911d3041c0ea8ad6912b0ba47d344a187a21a5c211831d114e0ba434086930d16225401984a0912b13e42cb8625097608b40ea820719c1128626383d10d2e108c18e88a70daa246c495888505d21a4c33284e1094208b4083882110d3190c23b48218e2a1cb4696854a89431b54340869310d220842969061094121a634b886910e300ec99748698daa208641087150e5a17bc51486ef118e11843b1482185d23ca21e8c69708460c74453891b05d21a04349868b1042134408584230842009c4348871112a23a407280e707a20ecc15291d5078e3272474c4d116762e6c1d183b307920a945a74895821607540988b4722ee066459d4871821608b40988b9290d3042c27f86250976071c1168131167920860d6869690273c6469684d4900f1eec7c6473d8f764d1a367c31506be1eec1844609853a289415a431d863a1a5c349866520c203640fd810703aa072c01d8609032604c47f8899b0c9206b45994609863a036483081cb00761a5c0ea8693020e108c2108665058a034c7f8899b0c120c3432483b9077e0d7c14e931a8c9306a40c5822e8c131a4c34b831d01b20b14069896f208e41840e5842105d21b3c30487950c921cf449c46cf8d261a5c06c82c501a600cc367473d9386234a367cff113ea1a5c34981070cca47ac2a546499386214a304c6930d2e0c7406c82c501a63fc44fa81070cca135223fc01700da01ac91a8dc8863b1a5c17486930cca0c7430485ef0dde231c23f900f1472411c78f447f8bde1ee48be84550db211fa315c757053a0b1c95f4609821617bc3dc88c70c1218ac51c8a3f13c237744b3864914ba1af4362854b098e13343ad8757004a3cb414e936e8c931bbc2cc8a190b5918ae87a85ee8c1313444d4854a8bdf16ac8b6431d8d2e1a4c33281070596034c7f889f5063a17bc268854a8bdf04c416581d5020e1cdc23782e516850c7634986970596034c83e8a411fe227d40838665063a1c5426a87690a96439c45e92f310a616ac264431d8d021a4c39b831d0b0f12ec29644d58996152a18ec6930d2e0b2c069907d148225bc7ee84230d021cdc15a852d085e130449789230eae1da435e86c1079e231c41990e90b5d0ba634986970cca1254174831d020e142416580d31fe227d42a6431d8be60c748b644c98d7a1b0441944c589be12067f2874e863b12542ae8f2285d317cc34b90611b92459c01c932e841b04cc17782fd0f1905e635e817883f7418406c8201039716b48b340d99e52) (ReplayFast.packedGroup 6 0x6b483b90ca8a5f02e434a81d1112a14bc2cc85f30bea1eec2ac91530d82489c36c83152196165c4c289dd0fc5156699681708a5f02e434a852f107e17e434986bf0ab2489a349c0b90a5e17e441f86950dee1a4c3c3856b0ab23e9a349c0b90a5e17e434a85530d263e9a511c2ed08a11a4e41f85598f7600ac2cb831503164aa43ef452f8dee14bc2ff85590ae21e1a05cc6f701a61a4c51185f30bf202e42978037095a45fc3da8786817302e445e88e503ae2916193836711de3ef44e582c507e102e63498a23148a02e42638a638996444205cc495112a199453185450a9e02e47918a6588aa00ac63c888094c712544fc902b13b5291624a866509a204142a789f920563c947914a2381a61a4c37b88950cca16ac33c8a2309a2018c082854b13ea27e44fb8ff1145603340eb88e5148a28064278a00948b134436a8887004e1cb435b800c94474684511843d0d82034c3498f1b110e26042d586f7148a2394264883d0f760c54523c83f064a41341834a458b56288c21e86c1006611cc27086511fa600642c680d3266e1a840268041002e1a4c78d86f70bfe215c7e48a450c4e0cf45324a45910e22cc31481b71fae289664a8ec70282314a511c6930b5619e44c08dc9002e003c8d0851f09961994511854b0202041c34684f9015602b40de829d0bfe213c4d18597062e469a511c9f92056268c46a4a1d853a019c15a82c506c6291250dc05d04191e060318105243213344fc854a8d271a4c3c08f230f023f949858fd2941f0da450747818f0200ac22a88950b56372492986d90b2e0c543dd85ff107e1f845318a4c942b16ac419478191ca1bdc24a85f30bf220dc41983250f011a4e34985050b5645948d08f2324a6125434b47d180ce250a34bc32709ad1a4e44a81b087b300ac00641b183ae0d9c606831f0d6a25b47c7905481a7199434b869301a606c43e8871b0f2a0f64429919d161244bc7d98505031600ec0e8810700ce06bc59b834687b31f4406981b111b21a4c34b83d9020e4184438901f231e062c0e8832b057e14147bf90228fa306c43e880d893530c1c185831106be10ec20d45a5827216923e8c6930fa2132c79186930fa2200e26588e88fa306c43e8869713524084438880321d126a634989df1352282e24a89db91023c8a4d4c9f50d261a5c08387d10362199433c854a934700ac2cb81f0927f1af449f49818daa1b5c78d493f8d7e1e22498d0610f1121f655890ca8cf3141433c47d181a606c446c86930d2e19942cc85f30fa223a41ec81070d16257c4fa887d125b06b40138ffe90fb2254083803308ee24b428291952322432c0e882bf10f924b6083854a8d17408434548e9898e13447d347d183621a4c34b866501b216643e8899f020e00ac43885ab0316432c0e88989130a08bc3e68fbd03e2052c4e147d19fba1a2e86588708d0348644b143d98362036218ecfe508f106c618e81b101a61a0434986971e4602dc34587d107b214b452e86bd11d2062c23b81af062e00bc0198035021607145e48b19264e0c8a48dc325031123a6069831d1e4602dc349868107b214b40fc87d114ba1af40238899a52e06023e8c5ab0b321a2c34b8fb70b591a2e349868101a606c418e8f23016e1eec34b868b0d8a1c4c26081cb0a5a062c3e88a5c8d171a2c349868101a606c418e8f23016e1a5c44c88e912361af424283d90a5a07344938ada925300cc93981370272460a493c6bd087a062c26381ad004e01947b18963124b25ec98743d981a60c7479180b712361af41ec491b8d261a04069831d1e4602dc48d8a5d14e614b400784bb08e5246e34b81b10396062c0e587bb0e321f462d586ef0b320c54195846f1376422c4c58a5b02da48a4000800913ca1f4451148e9913206c418e8f230f761a5c36381cb062a11bc4dd898b11d2432c874859910070cac40148e98d8e17bc52e85a10f912266349868101a606c418e8f23016e1a5c3118f31113214b40e586c10f8a29740c5832b062a41b486f80251e5a2ce2237c9c3060e16ac40143d191d20f4218ec1b10d261a5c2cb802b063a1c540f889df13d2256423786d908aa072c7ca93250dda1ee424e431d805606c42cb86d908aa034c34986970a1e041c284891b12ee277c23482c9063a229c33d891fa1b6072a48dc50f11d314240838ff10592034409681d110a62c22287c50f07a225da287c02b0b2e1b6418e88a707a2277c234867b039611be0c58a1487a317bc096c6d908aa1ee4096431d862e3d820f8c6d7099611a20d8c31d10b2034c34986970d1606c43738f2308ee073405b81ad004e003c25d8fd309fe22840bc87fd03960c344e1818b137627c44b841b18d261a5c18e810b10b2034c33284cd03621b844508f650ffa05e43df830d039607c44e189b91fee152a0d8c02908aa216436b8715036222940bc846f039506c638a81b1054e402a18ec85901a61a4c1f38455063a072c58486ed02f222144508f190dae1c549818a28863b0f9c42c80d30d021a4c34b868b0cca0c7401c8007007617bc03486ef07a202dc28285210a1e1b844508f650ffa1b2c244830d03ee270c4dc903714223fdc7b68757098e1c642a5885b948e1d9a287c00108aa1b5c38a842287a30f9c18e803910b2125401b85f307a2124c250c8a102f10c7618e885901a61a5c1e88495016e)) (q (ReplayFast.packedGroup 6 0x2bc0818b97168201fc5ac421781722a8416480b901a6288c10883f908020ff42af8aa10cfe1a545b68da9117e2fd41108c6d0332080c2d78837109e2c7c45a83ac842302e451185710abe2a8434a80d316460afc59382110e2a1b54443821700ce4c343d4829d015e0eb41d383151b9d085e44388b519ee2f0410b8c5284232c8c17680b91542084416f43f78d821d3c3a98875116e0eaa108cb2716460bb451183f707fe02e42b8855f0d2a034c13b827304ce114c59082110d821d3c1d587528423034c59182ed0d2a09cc229826704ee2c9c51183f707fe02e42b8855f15422cc441a88bf10822f1467d810304220ad464c83ad085d2c8655086950172034c3658b31106a22fc4208b2119f52cc606985f510ce20f2597c6cb0ff52c9e5118b2305da0fdc1ff8b26965b0d642294b278172034c511855f15421a5416f82670396074467c88bf0f7e4b5a591c0b91446157c550869505922db4659821717e92c860e881ca963f221c6d345718aca154c05b455f8ae2157c05b4a23954219fc34a80b901a60b2c0ea8b1f11e221fc31382071642288c1b38ca29643081c0ea842705960b946524b1f954219fc34a80d301722c7c10381991186109c5908aa10cfe1a5406980b9163e081c0cc88c30596288c6cb8c6f02822fda590cc1b1cb205046404b1f83aa230c21382cb19aa32e4511ca2305da09cc1714b1b8f7e1fe258cc4b126412c2e0c590df035a0c540138b38961315942a9822c960f15c42af822c960321fc47841619be205847484add80322dfa56dc473039a00bc7e44ad790e623c2558c5af0bfd2a9e3dd8bca9543129c54fc51b04590366370862921e61c743a740b981720362118c06504612a5e080854a94ff18d427f4a798f7e213c3fb4a6f83da2e0a4a3c1bd128d1e067e4843c8e6b1414116470786263d5a1f5c32911820fac99840b9817221c228ac4dd0a2a1c8c8d9456d8962028a2acc4b11e9d103e05882450159050e015856c81bf103c2098182817302e444a866502861edc3838063004e1e0422a80df0ab21a5408284cd0656181491989850d2721bc0b640df8f021154383802700c6225433280df0e6a1a4a06fc78108aa1c1c0138063017249a43c087070d2a133408280b90b321154013806302861edc36586c7112a21bc53780df1012486430291ed03e2258c4c289bb010602141eb81a9053a10e49164a6f8d2a133434685f909161f546128b21029609145e640df8d2a1a346e48041099a04145968c2d1ee2037c3ea878a90df1154013813f10dd1e0644a80b902861c1c791802700c61edc36086c701a619940e684770c6a003c00980111b92123c2cc864f0a0a146428f8559020a1e04244802703621c9450747818656210418a90df24d2422c3598a5b24511c1e38381430d823c8c21e4707828602e444a845500561c1c3c089fb8f6e27ea50ac9df236127ee4dc8989269a0cac63089c30616437c8748439037a0c341af88ad07711c1e015845502861edc05c88950dae1c1c19589fb21d21a542658781137231844e180670e2e10e40de830d001a28b47c349fb805611544c4878180ce27ba383c1430f6e02e444a80d30cca23041968a6f14f21a0c3838841110e28544864707865a075c46087c1040a0d041b38cc71bb614be0d1820a8287034c05c81430bf21e0453f85f51b92003c00d870700561154830883f112a14bc38d86d100ce1b4c37089430b2e27ea297ca7f01a602e40a185f90f0217d46e4800f0e0e132c36b90610916147c00b86790cca1ef4195852f130a27dc874854b0d1a040427c80ab015a06f414e888b24863182383c3e722fa11dc383886705020d6c1ab87b515130c541958db494ff050c2fa85f9133d1e060a185f50bf21e044cfd0610a32122a3c0ca89028617e42fa8679112a19945168dc9001e4b143c08a7e828719940a18063004e2a5c4b1899f153e1a4c34a8105010a13442668a7e8d2707440c581030d251d6e268875a953f050c01380630172225415082a514fe11540f889bb0f7a0cac91990df061a1b848a14a9d88aa47b254bca8902852a4e90c8fe49513009c03180b9112a199400692190d5a1adc8308a7f054a2a1c34a85191f761562543c063020a13449684a7fa0c21c6c7f286d1003600548368dc894f3075c083818b084e3fe48774a6f81720cb406988c1112a1a5487782c523b9285653d8a7f204241fc1eb87db028a1f722b6c6d90b2e119a0f8c455005615b20a1c0b9112a050c2ff81f1137620e479141f1892a0cac3de88951386437c630830d0ff23cd4373806708aa00ac79789e91102129a0a1c0b906561ef444a85990be614bc4c290cb02da1a5450a89b9138631840f88145028604fc0de89df154e1f4250ac59901721ef419585f30a5e26148658695112a05b406987cd03e226ec8278a431072441478d86d5110e2104492c3150fb920e622a802b00ce15b20f8c32b0f7a270c86f8c61061a05140a18f1b0fee07c4456452f912a3ef486f8f1b08aa00ac033860481731bdc297884f0f7e02e44728a14817302e434a80d3084e14bc3df884f058a074437b883906ce3fd4874452f81721a5429788e5112a4cba297c0b901a624942978a6d910a221c444879709de29e2492c0b90d2a199408181d1004e062c0d6822f124a267a349c1ad045d156608181d10316) (ReplayFast.packedGroup 5 0x1944296860f098212ec16480670e320a5414e84c30d42103c1b281bd015e09241dd8123002a009422a87b30e821c0c87886d1074e072c2d589ef13f50ff603380b905921c6411281c70a1226bc8398a410ece1bb41d381f087f31d4c21788b70dc10dde17887b304ee0b7a112cf2308aa00dc25685f90be612540e380b90a12034c3328225147e28dc6ee82110a9a431408382c90d060ddc37783f311d621cc43d92a507ef1ee494c43f39d6e1dc46c643779e46459401c8838844b071c05c850904220886164876884233c8c2fc85f3092a02e406988bd117e20dc37e832509ae28020e3c4a70172288c10b85710abe2a84344867f0d2a02dc11081c704220fcc1128377056a10bc0578753113e06ec38f923487e7084422a81c7044202e451182170ae22a8434a86bd0dc20e9c1f982b5015e019c0d4802b0b2e072c79b8a5487e72a8435e83a7042202e451180b70a0a1a540e580630a150e9e01c803b0b5a12421bbc0b7044a0ad43a986c50922003c00b80ac844b11540818029044a1d4c0d689c4844b141436282c9123d08460e380b9144615c42cf41c78172288c10b82110ae2157c5508695038e040c7d382251c8a0ddc72442258172288c2b886951542071c0818fa70abe08941d383f308b630ea1f9c0b9144615c42af8c2a874f02e4511855f0d2a071c1128c20838f02e40698a23042e15c42af86890d2a2e445cb8bad08b64c84239888700663cb45e08b411166189c0e342218172288c10b82110ae2157c34a80d3085208844458e651c8a392445a8b1906ef116c72a42218d2a2a84110810301a610a405c8a23042e08442af867f220a0ddc1d383f307ee33440e892b287ef10a41fb82030b5e302441b43f78332068c1b281af18f50fce164833903a20d946688405081a35621d5cd0d221d0e9e1bb80b90d2a034c2148a23042e08442b888bf1c96391c3268e5886ef1a5455082210206441422a80b9144615c42af86890cfe034c1bb86ef11d6187c311862710e6036421786d90f72465a1bbc37701722a8434a80d30852288c10b82110abe0e9c0e88cd0874f0ddc51185af11ed0dde05c8aa10d2a0b2406984291446085c108841308160d946ac42218d2a034c21480b91446085c108855f1715085e2b98561016d084606980b90d2a2a84511855f0ae208441fe8401042e08841f9868905920ddc36583f7074e1efa1bbc0b91542085c16480d30d2a288c2af857104220ff4200822107e619fc1bb83a7917e0d946af437787fa0fcc1fc8401074e080c2d78837107a215c35e86c506ee1d4a1d3c19906ca06bc6344221844210bc15a82c902062db2110c3ad0756))) (q (q (ReplayFast.packedGroup 3 0x132c05c80d30f621b5c38a82250cca0b2403389ad07fe0e9c20082e502421944296860f09761a840de84391c92102c08080af053a4012205c509102623f43ac4401899614246bd88a31b0d0e9e1fe8225038e02e422a850901a600e401d83a7264a1bb455f43ff8dae00a41528a8687fb071c11280b90a12034c33287370ca214b430786a10e320b2403383fd020a13342a589f508c23fc43b58a69019e00ec95d43fd81720b24033871907fa0a5414e910f01a608940e387370ca214b430786a1098612ec26084550a12103c0128365037a02bc08083ff0ea61af41d383a487ff02e41fe910f06be034c0e382250e6e) (ReplayFast.packedGroup 2 0x32fc01c8fd287fb019c05c82c90e32071c28483fd020a1344152919f000228ea1fec225038e02e44d6806705921c6409080d31e36260444387a9053a0ff40808107037a02bc0bd84c709c21cb41d38a2908c247021fec0b901a6071c112898102423c6c44385090cca23a441043a78ca214b2090c1c707fa)) (ReplayFast.packedGroup 1 0x12182420ff47f28225266604841fe9105038e041405c82c90e32142406986650a9627d42308ff114d2)))))
set_option maxRecDepth 524288 in
private def cutA : List (Nat × Nat) := [(6,0x18d021002800c004),(16,0x7c83240ac051),(22,9195003916),(23,9195003972),(24,0x1c20ce06482e012008002c81580a2018),(25,8926035980),(26,11074052164),(27,1695945),(30,0x34a02600b0038010007),(31,9195020302),(33,0x144092042005801c00c),(34,0x1600af04381bc07e00e),(35,1105934),(36,11208286230),(37,0xe60670140088016),(39,0xc00560100058016),(40,0xc0056013808002c),(41,0xc0056020008002c),(52,9328246796),(53,10403012620),(54,13624238092),(55,10403012622),(56,13624238094),(57,0x38419a08103681640a200d),(58,0x6b027806e016),(67,0x21804c016007002000d),(69,0x21806d02600f402000d),(70,86321394704396),(71,95117487726604),(72,0x66824411600c),(73,95118293032972),(74,0x7e03781a80cc04001f80e805c01e),(75,0x6682b411600c),(76,0xc0056014408002c),(77,0x67032007800e),(78,95118293082124),(79,0x66827412200c),(80,0x6682b412200c),(81,0x64014008800c),(82,0x1f80ac04001b00a000c),(83,0x1e00e0067014409a018),(84,0x15809c048022810800c),(85,0x19809c048022810800c),(86,0x1980ac048022810800c),(87,0xcc056027012000c),(88,0x1980ac04e022810800c),(89,0x43811604e01f8078018006),(90,0x3fc16e09f04081dc04200f),(91,0x6703200de03e),(92,15100395608),(99,0x7e03c01980b1048814409a00e),(104,0x21c04e017007802000f),(105,15100543064),(107,0xf906482440ac051),(108,0xf006f03701a40cc06502680e806c),(109,0x67824411600e),(110,0x5bc0fc03f01d00d805c01e),(111,0xff06b02bc07c016),(112,0x19e0a2049024410800e),(113,96217938927630),(114,0x67827c12200e),(115,0x6782bc12200e),(116,96217938878478),(117,0x67827c11600e),(118,0x6782bc11600e),(119,0x15e0a204f824810800e),(120,0x11407e03001740ac02a00f0038004),(121,0x6782bc13e00e),(122,0x15c09e048022810c00e),(123,0x19c09e048022810c00e),(124,0x19c0ae048022810c00e),(125,0xce057027812000e),(126,0x12a03780b8058005),(127,0x19c0ae04f022810c00e),(135,79723787042828),(136,0x9e037008001c00c),(137,97316509958156),(138,0x3c01c00ce066014001c00c),(139,0x74024410a04401f008002c00e),(140,97316510105614),(141,79719961985038),(142,97316510498830),(143,79723787190284),(144,15100215311),(145,97316510105612),(146,79719961985036),(147,97316510498828),(148,0x12003e01e008002c00c),(149,97316510498848),(150,0x18503b81d40de045),(151,0x160091044014401e00d),(152,0x91028808401e00d),(153,0x160091044014404200f),(154,0x160091044014404200d),(155,10403078166),(156,14161174550),(157,0x690268126017),(158,0x65409802c00e0034014004),(161,0xa201d4090045),(172,0x1bc09f04d00fc042017),(176,0x3c01ac0cc05b0130032017),(183,0x33007203501980c8042),(185,3187063),(186,0x3cc1cc0e406f037019408604201d002c00c),(187,0x6b82dc126016),(188,0x7e03e01ce074),(189,0xac04e024010e00c),(190,16309207062),(191,0xb604f024810c016),(192,0xd604f024810c016),(193,0x6b02d813c016),(194,0xd605b024810c016),(195,0x1c00dc04d01800a202100e004001e00d),(196,0x1ac0b604f024810c016),(201,0x43809c02100b803c01a006),(207,0x3e01e00e006002000d803c),(216,0x4e01f805c01e006),(219,86322064916492),(220,86322065145888),(221,86322065145868),(222,86315689574412),(223,0x6e827404000c),(224,0x6e8274078020),(225,0x6e827407800c),(226,86315756691469),(227,15100215376),(228,0xdc04e826807a021),(229,15435759638),(230,0x720330190044),(236,0x23c03e010007c02c00e),(239,0x1b40d404c017004001a004),(240,87421576544278),(241,87421576544270),(242,87421576790048),(243,87413322072078),(244,87415335419926),(245,0x6f827c040016),(246,87415335419918),(247,0x6f827c04000e),(248,0xca8114014006),(249,87421576462350),(250,87421576790038),(251,87421576790030),(252,87415335337998),(253,0xf807902000e806c),(254,0x6f827c07c016),(255,0x6f827c07c00e),(256,0x9f01f808402e00f),(257,0x1bc09f04d008402e00f),(258,0x1fe0fa06f02040ee03f),(259,0x1bc09f04d00fc04200f),(260,0xce06401bc0d804f),(261,0x1bc09f04d00fc02e00f),(262,0x7f0338122088037014404200f),(263,0x1e00cc05601d00d803c),(264,0x7083240fe058),(267,0xe104881bc0a003e),(268,0x1c20de04f82740b2051),(269,0xea07303901bc0dc065024c0e8016),(270,0xa203b01d00dc06c),(272,0x16e03f01bc09c00f),(276,0x7803a81800b2056028812008a00d),(278,13826064398),(280,0xc4810801a006),(282,0x11403a816402e004),(283,87421711687712),(284,0x60827c13a020),(285,0x70827c13a020),(286,0x60827c122020),(287,0x70827c122020),(288,0x70830413e020),(289,0x1e00b2056026012008a018),(290,0x708274122020),(291,0x70830413a020),(292,0x708304122020),(293,0xc004f0270120020),(294,0xe004f0270120020),(295,0xe00600278138020),(296,0x1c00c004f0270120020),(297,0xe00600278120020),(298,0xe00600270120020),(303,0x1fa0cd06501b40a200d),(304,0xe405a02b014a084),(309,0xe605b02b814e086),(310,0x28008002080f8078020),(331,0x5600f007502c8158090017),(340,97318389383180),(341,97318389776444),(342,97318389776396),(343,0x21a08103b81bc0da04e),(344,0x3a01700ad05302200d803c),(345,0x4c81f80c005602700ee03c),(346,95115004051468),(347,0xb0056829007a00d),(348,0xb005682900da03d),(349,0xb005682900da00d),(350,0xb005681b407a00d),(358,97318523617294),(359,97318524010558),(360,97318524010510),(361,96218475118606),(362,96218475511870),(363,96218475511822),(364,96214649913358),(365,0xb0057829807e00f),(366,0xb005782980de03f),(367,0xb005782980de00f),(368,0xb005781bc07e00f),(369,0x1600af05301bc07e00f),(370,96214717030415),(371,0x2d807c03681a80c803d),(372,0x1b40c00510270130090045),(396,0x5c82d40e803c),(397,99516876226620),(398,0x6602100d8044),(399,0x21c04e01f807801e006),(400,0x5c02d4148075),(401,0xb805a82900ea03d),(407,0x73037819409303a01b0088016),(408,0x5c82dc0ec03e),(409,0x1980ac048021001c00c),(410,0x5b829c07c016),(411,0x5b829c0ec03e),(412,0x5b81d807c016),(413,0x5b829c0ec016),(414,0xb805b829807e017),(415,0xb805b82980ee03f),(416,0x5b81dc07e017),(417,0xb805b82980ee017),(418,0x1700b705301dc07e017),(419,0x87014409c02100b803c014006),(420,0x7503680fc02e00d),(423,0x6702b813c06f02880fc03c00f),(424,0x1e20e506682c0102051),(436,0x5d826c07c03c),(437,0x7d82ec07c03c),(438,0x5d826807e03d),(439,0x7d02ec07e03d),(440,0xfa05d826807e03d),(441,0xee06f0368144090045),(442,0x7d02ec13403f),(443,0x1e20af04081bc0a200f),(444,0x19905a8150030004),(446,0x338190059022807802e00d),(449,0x1bc09c03a017004001e006),(451,0x7803001640ac054026012008a004),(452,0x18404801b40d405902280f402e00c),(453,0x12a05781b407402c),(454,0x27804001f80f405801c),(459,0xce06402bc0de06c),(460,0x6082ec16a03c),(461,0x6082ec15a03c),(462,0x7e830417603c),(463,0x144092022005801c00c),(464,0x5d82b413a03c),(465,0x7e82ec13a03c),(466,0x1bc09c042008003c00c004),(467,0x1c20cf06501bc0a200f),(468,0xdf06681b40a2045),(469,0x37813807402e00f003c014006),(470,0x7e830413a03c),(471,0x11401e806001a004),(472,0xfe06002b008002c),(473,0x7e82b413a03c),(474,0x1800ba05a02b013803c),(475,0x1f80c005d02d015803c),(476,0x1f80c005d02d013803c),(477,0x1f80c005d02b013803c),(478,0x1f80ba05a02b013803c),(479,0x1f80c005a02b013803c),(480,0x19c08a03700f802c00e),(488,0x18504001d40de058028811407c021),(491,0x22c03f01b006002e00f),(492,0x18d0228108014006),(495,0x7903981c80cd05a02880e806c),(496,0x2b811408601f008001c00c),(499,63777580548108),(501,0x10207702000fc07401e),(505,0xfe074033810207e037814409c02e),(506,0x7f830417603e),(507,0x6240ee075037819808a042),(508,0xfa07803a81b80cc05602040d803d),(509,0x7f830416e03e),(513,0x5d82dc15e03e),(514,0x5d82dc13e03e),(515,0x33815c05101f004401c00d),(516,0x7f82ec15e03e),(518,0x5b82bc13e03e),(519,0x3841980ac045021004000c),(520,0x7f82dc13e03e),(521,0x7f82bc13e03e),(522,0x1800ba05b02b813c03e),(523,0x1fc0c005d02d815c03e),(524,0x1fc0c005d02d813c03e),(525,0x1fc0c005d02b813c03e),(526,0x1fc0c005b02b813c03e),(527,0x1fc0ba05b02b813c03e),(529,0x3e010007703a01bc0d4064021008402e004),(534,0x77037813807e00f),(535,0xfc078033015806c),(536,0x1d00b005602040da059028813005800d),(537,0xcd036814408a00d),(538,0x6082e407c03c),(539,0x6082c407c03c),(540,0x6080f8078020),(541,0x60820007c03c),(542,0x72032008800c),(543,0x7903981bc0d2065028812408603a01b808800c),(544,0x60820007c020),(545,0x6082e4078020),(546,0x6082c4078020),(547,0x6082c410003c),(548,0x608200078020),(549,0x1820b8058020407e03d),(550,0xc104080fc07a021),(551,0x1820b004080fc07a021),(552,0x1820b8058020407e021),(555,0x64022c0d8044),(556,0x43809c03f017008401e00d),(560,3187055),(561,0x288054026012008a004),(562,0x288064026012008a004),(563,0x28806402a012008a004),(564,0x28806402a013008a004),(565,0x728334192044),(566,0x66832410a044),(567,0x2640800390160068017),(568,0x1f40dc069033c11600e),(569,0x660320108044),(570,0xe40660320108044),(571,0x720320108044),(572,0x720330108044),(573,0x6340fc07803b81c80cc036),(574,0xac01e00b20560288120042017),(575,0x3e81bc0dc04581b80b000c),(576,0x1f80f007503300d8044),(580,0x1e60de06e0328134074),(582,0x33815c09e02a00b802200f),(588,0x1fe0eb06f02040ee06f),(589,0x1fe0eb06f02040d803f),(590,0x30a07203501980c8042),(591,13489537092),(592,0xf807382000e806c),(593,15638011972),(594,13490004036),(595,13489602640),(596,15638011984),(597,13490004048),(598,15638011992),(599,13490004056),(600,0x6481600a0044),(601,0x7483240b0044),(602,0x1d00c904401640a2045),(603,0x28a06f035019809c02e),(610,0x1f80f0075032c0d8044),(612,0xfe07c03941ac076),(618,0x5400da060028813808a010),(620,0x66832c0a0044),(621,0x66832c0d8050),(622,0x66832c0a000c),(623,0x66832c0d8044),(624,0x66832c08800c),(625,0x66832c0d800c),(626,0x6e83340a0044),(627,0x6681b00a0044),(628,0x66814008800c),(629,0x6e83340d8050),(630,0x6e83340a000c),(631,0x6681b00a000c),(632,0x6e83340d8044),(633,0x6e833408800c),(634,0x15809c04381b008800c),(635,0x6e83340d800c),(636,0x1b80cd06501b40a2045),(637,0x1b80cd065014408a00d),(638,0xd706581dc0b2017),(639,0x1b80cd06501b40a200d),(640,0x1b80cd06501b408a00d),(641,0x1c009004000f8040016),(646,0x10807a01c008003400c004),(647,0x8003a81bc0d8058028811404200e),(649,13893197904),(650,0x6581b80a000c),(651,14966972496),(652,13892436048),(653,13892190222),(654,0x6781b80a000e),(655,13893197934),(656,13893197838),(657,0x67832c0dc00e),(658,14966972526),(659,14966972430),(660,13892435982),(661,0x6f833c0dc00e),(662,0x1bc0cf06501bc0a200f),(663,0x1bc0bb04f80fc02e00f),(680,0x3f81f00e004001d00dc06c),(681,0x70833c19a050),(682,0x78833c19a050),(683,0x678334122050),(684,0x7402c014008800c),(685,0x1f80f0077039019806c034),(686,0x7703a812008a03f),(689,0x3f81f80f0070020007c020),(690,0x708334192050),(691,0x788334192050),(692,0x668324122050),(693,0x78838419a050),(694,48383880888332),(695,0xda05101d007001a004),(696,0xe106681bc0a003e),(698,0x788324122050),(699,0x16f03500b805800a),(700,0x1e00e00670330190050),(701,2990357),(702,0x1e00ce0660320120050),(703,0x1e00e00670330120050),(704,0x1e00e00670320120050),(705,0x1e00e00660320120050),(706,0x1e20cf048822004200f),(707,0x1bc0cf06681bc0a200f),(709,0x3e81bc0dc0650268126016),(711,0xc281dc068017),(717,0x4a80d403d01a80b003a00a),(719,0x6603200d8044),(720,14430134360),(721,0x3e81b80d706502680ec058),(722,0x6981d00b0016),(723,14967038040),(724,0x22e04e01f807801e006),(725,14429372504),(726,14429126678),(727,0x6b81d80b0016),(728,14430134390),(729,14430134294),(730,14967038070),(731,14967037974),(732,14429372438),(733,0x1bc0d706901dc0b2017),(734,0xe606402180a000e),(740,0x15e091044014401e00d),(741,0x1b40a204e024011401e00d),(754,0x1c00c0048008002c00e),(759,7919566862),(761,0x70835c192058),(762,0x7c83841ae058),(763,0x7c835c192058),(764,0x7c8384192058),(765,0x700358190058),(766,0x7c03801ac058),(767,0x7c0358190058),(768,0xf80700358190058),(769,0x7c0380190058),(770,0x189021002800c004),(771,0xce01f008001c00c),(772,0x56813807e03c00f003c018006),(778,0x66024c08800c),(784,0x74038016008103681640a2018),(789,0x1f80ea07203300fc06f036019807e00d),(790,0xbb81dc068017),(791,0x1fe0f2072033c14406e),(792,0x1c80ac04001b80d803c),(793,0xce066032c11406c),(801,0xfe078039419c06e),(802,0x9501bc07e00a),(803,0x3f41f40eb06e02040ea06e),(804,0x48013a060010807802e010),(806,59379332784201),(819,0x1f80f007503300e806c),(820,0xe0060827810005902880f802e00f),(825,0x70837810808103a01640a2044),(826,0xde06d027005c01e00d),(827,0x72037418009e0420200088020),(828,0x6b03200dc04f),(829,0x3f01ce06c028813408a03c),(830,0x7003200b0057),(832,0x10d0228034014006),(834,0x70837c0a0020),(835,0x70837c100020),(837,0x30a06e02c015804200f),(838,0x7083740b0020),(839,0x7083740a0020),(840,0x708374100020),(841,0x4580ac04c02280d806a0170080034014006),(843,0x75024011407e017),(844,0x7082000a0020),(845,0x1c20de06e02040b2051),(846,0x1c20de06e01640a2021),(847,0x1c20de06e02040b2021),(848,0x1c20de06e02040a2021),(849,0x1c20de04081640a2021),(850,0x1c20dc04081640a2021),(861,0x1c009e040008003a00d),(871,20536844405),(877,15638241388),(878,15638241396),(879,15638241348),(880,15368880236),(881,0xcc06401b008800c),(882,15369281644),(883,15368880196),(884,15369281652),(885,15369281604),(888,15638257774),(889,0x1e40ea0748324144076),(891,15503114350),(892,0xdd04201d00d8044),(893,15503515758),(894,1892470),(896,0xf1074027811408604081bc0a200e),(899,0x4f010207501f80f407402c),(900,0x5b410206f036819807e02e),(904,0x3c01d20e60720320100058),(909,15771484268),(910,16846250092),(911,15772246124),(912,16846250094),(913,15772246126),(914,0x7201e804001a004),(915,0x7482b40da03d),(916,0x3f816c0ae04f020007c020),(922,13422419982),(923,0x6703200de06c),(924,0x3fc1f80ea074039019e0cc04081d40a2045),(925,0x7883ac19a06c),(926,20536270911),(927,0x1f80f8070030010007f),(929,0x78839419a06c),(930,0x78839415a06c),(931,0x7e83c419a06c),(932,0x78833415a06c),(933,0x7e839419a06c),(934,0x7e833415a06c),(935,0x1f80f0075039019806c),(936,0x1f80f0075039015806c),(937,0x1e00ea072033015806c),(938,3187007),(939,0x1f80ea072033015806c),(940,0xfc06f027004001e006),(941,0xc8042014409a00d),(942,0x38013c09c0480200078020),(944,0xfc05a026c0e403e010004001a004),(948,0x16e03f01bc09c02e),(951,0x7f83c41d606e),(953,0x7883ac15e06e),(954,0x7f83c41ce06e),(955,0x7f83c419e06e),(956,0x7f83c415e06e),(957,0x78833c15e06e),(958,0x1cc0d603f81d00de03f),(959,0x7f83ac15e06e),(960,0x3201700b0053022008800c),(961,0x7f839c15e06e),(962,0x7f833c15e06e),(963,0x1fc0f0075039819c06e),(964,0x1fc0f0075039815c06e),(965,0x1e00ea073033815c06e),(966,0xfe078033815c06e),(967,0x1980ac04800f004000c),(968,0x1fc0ea073033815c06e),(969,0x7883a40dc06c),(970,0x7882000dc06c),(971,0x7881b80d8050),(972,0x7882c40dc06c),(973,0x7883a410006e),(974,0x7882000dc050),(975,0x7882c410006e),(976,0x7882c40dc050),(977,0x1d40ac04001d00d8050),(978,0x7882c410006c),(979,0x7882c40d8050),(980,0x1f00da06a03200b805800a),(981,0x7e03c81c807703a01980ac036),(982,0x1e20e805802040de06d),(983,0x1e20e805801bc0da051),(984,0xf104081bc0da051),(985,0x1e20e805802040de051),(986,0x1e20e805802040da051),(991,16308420724),(992,16846315636),(993,16309182580),(994,16846315638),(995,16309182582),(996,0xfa07983480ee075),(997,0x1f20e805c02040ea059),(998,3285317),(1000,0x185021003c00c004),(1001,0x1bc0da04c01f804001a004),(1002,0x1b80cf066814408a00d),(1003,0x18503500fc05800a),(1011,0xe805c02c0146088),(1012,0x7c83cc16a074),(1013,0x12a07e030015809c03780f001e00a),(1014,0x7e83e41ca074),(1015,0x7e83e416a074),(1016,0xb805b82bc07e017),(1017,0x7e03c81d00e404081dc0e8059),(1018,0x1f80f80790390168074),(1019,0xfc07c03c8168074),(1020,0xf80790390168074),(1021,0xfc0790390168074),(1022,0xfc07c0390168074),(1023,0x6703200b2057),(1025,0x6401b40a204d),(1027,20536270906),(1031,0x12a03781b407a00f),(1035,0x2ec07e03c01dc0ac036),(1037,0x5d810207703781640ac036),(1039,0x7f83e41e6076),(1040,0x7c03781b40c80600288138098010),(1041,0x7f83e41ae076),(1042,0x7f83e416e076),(1043,0x7c835c16e076),(1044,0x7f83cc1ae076),(1045,0x7f83cc16e076),(1046,0x79835c16e076),(1047,0x7f839c1ae076),(1048,0x7f835c16e076),(1049,0x1fc0f807903981ac076),(1050,0x1fc0f8079039816c076),(1051,0xfe07c035816c076),(1052,0xca811401e006),(1053,0xfa05d827407e03d),(1054,0x1fc0f2073035816c076),(1060,0xf806d035012008a00d),(1061,0x7c82000ec074),(1062,0x7c83a40ec074),(1063,0x7c81d80e8058),(1064,0x7c82e40ec074),(1065,0x7c82000ec058),(1066,0xf8074038016008103b81b40b2051),(1067,0x7c82e40ec058),(1068,0x7c82000e8058),(1069,0x2dc09e04502180de06a033013802200e),(1070,0x7c83a40e8058),(1071,0x7c82e40e8058),(1072,0x7c83a4100058),(1073,0x7c82e4100058),(1074,0xf904081dc0ea059),(1075,0x1f20e805c02040ee075),(1076,0x3f81e00ce06402100dc044),(1077,0x1f20e805c01dc0ea059),(1078,0x1f20e805c02040ee059),(1079,0x26011406a0190080034014006),(1080,7382695958),(1086,0x2b014409c02100b803c014006),(1088,0x1440368144090045),(1089,0x3f81f80fb07903a807c03c),(1095,0x12a03500fc05800d),(1096,0x1ae09002c814404200d),(1097,0x288064028812008a00d),(1098,60479045230599),(1099,0x7e83ec100074),(1100,0x3901ac0c804f0218088016),(1101,0x7e83ec0e806c),(1102,0x7e83ec0e803c),(1103,0x7e83ec0d803c),(1104,0x7e82000e806c),(1106,0x7e82000e803c),(1107,0x7e82000d803c),(1108,0x7e837410003c),(1109,0x7e83740e806c),(1110,0x7e81d00d803c),(1111,0x7e83740e803c),(1112,0x7e83740d803c),(1113,0x1fa0fa06e02040ea06d),(1114,0xfd04081d40da03d),(1116,0x1fa0fa06e02040da03d),(1117,0x9902d40ee017),(1122,0x9c04c010805c01e00d),(1124,0x3c01d40e406602000d803c),(1125,0x7703780f402e00d),(1126,0x1c00c004800f804000e),(1127,0x3fc1b80d20650268100076),(1128,0x7f83ec10003e),(1129,0x7f82000ec06e),(1130,0xd606401d80e8058),(1131,0x7f82000ec03e),(1132,0x7f82000dc03e),(1133,0x7f837c10003e),(1134,0x7f83ec0ec06e),(1135,0x7f83ec0ec03e),(1136,0x7f83ec0dc03e),(1137,0x7f837c0ec06e),(1138,0x7f81d80dc03e),(1139,0x7f837c0ec03e),(1140,0xc8036814409a044),(1141,0x1fe0fa06f02040ee06f),(1142,0xff04081dc0de03f),(1143,0x9901d407e036),(1144,0x1fe0fa06f02040de03f),(1145,0x1fe0de06982040ee03f),(1146,0x1fe0fa06f01dc0de03f),(1152,0x1fc0f007002040f2041),(1163,0x12b021002800c004),(1164,0xf807502000f407402c),(1165,0x1ac09e049021806e016),(1166,0x7f83e41e2080),(1168,0x185021003400c004),(1169,0x7f83c41c2080),(1170,0x2e807c03c01d40e4064),(1171,0x7383341900750288110042017),(1172,0x7d039c1bc0cd022005801c00c),(1173,0x7e83c41c2080),(1174,0x21804c010804001e00d),(1175,0x7c83c41c2080),(1176,0xfe07803a815c06e),(1177,0x7c8384182080),(1178,0x788384182080),(1179,0x1fc0fc07c03c01c0080),(1180,0x1fc0fc07c03c0180080),(1181,0x1fc0fc07c0380180080),(1182,0x1fc0fc0780380180080),(1183,0xfe078039415c06e),(1184,0x1f80f80780380180080),(1185,0x185021002800c004),(1186,0x11402a00f401a004),(1187,0x13c09001f00f004000c),(1188,0x31207203501980c8042),(1189,0x32807203501980c8042),(1190,0x1fe0ae05182040de03f),(1191,0xee07503301640ac036),(1192,3285263),(1193,0xcc04001d00dc06c),(1194,3318105),(1195,0x3e01e00e004081e00b2051),(1196,3350805),(1197,3514653),(1198,3514655),(1200,0x1f80e405c81d00b003c),(1202,3285261),(1203,3318029),(1204,3350797),(1205,0x13808402e008003c00c004),(1208,0x8a03f01f00e403a0070030004),(1209,3006735),(1210,0x7f03c01c008103b81bc0b2051),(1212,3219733),(1213,3252501),(1215,0x1fc0fc07d83a8174074),(1216,0x6401b40ca00c),(1217,0x1cc0d604001d80e803e),(1219,0x3f01e40e404001d00aa045),(1221,3318039),(1222,65428257234959),(1223,0x3c01d40e605702000dc03e),(1224,0xb103b01b80d803e),(1225,3383583),(1227,3547423),(1228,3219773),(1230,0x3f01bc0cc04001f80f405c01e),(1231,0x6b03200dc050),(1233,0x14403a81b40a2045),(1234,3350817),(1235,0x1fc0c005d02d807c01f),(1236,0x9903f815c09e04001c807c036),(1238,0x19006f036814407a00f),(1240,0x3ac1b80d2067822c0d800e),(1241,0x144092045021808800c),(1242,0x3b81b40d406602c812008a042),(1243,0x5b810207703781a80cc04e),(1246,0x12a066027012008403781a801e00c),(1248,3219781),(1249,0x9901dc068017),(1250,0x2b40de01c008003c01a004),(1251,0x11401e808402e004),(1252,0x16409c036010805c01e00d),(1256,3350847),(1257,0x6340f007503901900a8034),(1261,0x2880c903681600a2048),(1262,3219829),(1264,3252599),(1265,0x3e01e00e004081dc0b2051),(1266,0xe405401b00d0030004),(1267,0x19809b048021007800c),(1269,0x12a07803300e806f03600b801a00a),(1270,0x15809302880f002200f),(1271,0x191021002800c004),(1272,3318037),(1278,0x2bc0da06602700f801c00d),(1280,0x1fc0e606b01d80e8058),(1283,3252569),(1285,0x14406481b40b0051),(1287,0x13609204500f8078020),(1288,3285359),(1289,0x31207203781980c8042),(1290,0x3080cd032015008a004),(1291,0x1f80b404d80f8078020),(1292,0xbb01dc0e406f033015807e017),(1293,0x7f0338192091037014404200f),(1294,0x5681b009c03f00f003c018006),(1295,0x6240ee07503681a80cc042),(1296,0x31a07203501980c8042),(1298,0x7e03c013807c),(1299,0x5d010207503901b40b2054),(1301,3219821),(1303,3285357),(1306,0x38018009c04801640a200d),(1310,0xba02040ee075039019007a034),(1314,0xfc07501f807802e00f),(1315,0x3e416e07c03a81c80c8034),(1319,0x1c20de06582040b2051),(1321,0x7502b812008a017),(1326,0x73035819000e),(1327,0x1cc0d605b02000ec074),(1328,0x45013a05401e005c018004),(1329,0x198074036814409a00c),(1330,0xda0510240114014006),(1331,0x3c01980b6036814408a036),(1332,0x2dc08103b81bc0d404e),(1333,0x12a03780b001e00a),(1334,0x10207d03a81b80a000c),(1335,0x3f81740ae01f00f004000e),(1336,0x3f81740b604f020007c020),(1337,15436791942),(1338,0x72021009a044),(1339,0x1d40d4066032011408401c),(1340,0xfc05a01d80e8058),(1343,0x1c20cd06501b40a200d),(1348,0x1e00b605a01dc0ea017),(1351,0x1e00cc03a01b80d803c),(1353,0x31a0e50360034014006),(1355,0x2a0091030014409c04c),(1356,0x1f80f007703a81c80cc036),(1358,0x1dc08a03d00b803c014004),(1359,13422428174),(1363,0x9901d407e03d),(1368,0xf806401d80b0016),(1369,0xf105782980de00f),(1374,0x7803b81d40de03f),(1375,0x4081dc0de06d033013808a042),(1377,0x1fc0e6072835816c076),(1378,0xfa05d827c07e03d),(1379,0x2dc07703781a809c02e),(1383,0x2c815007a03a00b802800c004),(1386,3055983),(1387,0x1fe0fd06f02040de03f),(1389,0x1980c805c02c014c044),(1390,0xae04f024c12000e),(1393,0xe005181800b2017),(1395,0x21804c016004001a00a),(1408,0x1fe0de05d82040de03f),(1410,0x2a206d026004001a00a),(1411,0x7883840a000e),(1412,0x7083340a000e),(1413,0x7501b008402e00d),(1417,0x7c03800b0057),(1420,0xcc03a01600a0044),(1421,0xf807202d00ec074),(1430,0x1820b5058020407a021),(1431,0xfc0758390168074),(1460,0xd605c02dc0ee06e),(1466,0xfc07c03cc168074),(1470,0x1c20cf066814408a00d),(1502,0xe806b022010a04401f008002c00e),(1509,0x9901c807e03d),(1517,64326262628376),(1522,0x1e20e806082040de051),(1533,0x1900a2048022805c01e00d),(1536,3154293),(1541,0x16e04081dc0de04e),(1542,0x7202700fc02e00f),(1579,0xff073837410203f),(1580,0x3fc1f40dc069033c19a09a),(1582,0xb601b408a00d),(1584,20536246333),(1593,0x9900fc07a017),(1594,0x1f80e403f01d00d805c01e),(1596,0x145021002800c004),(1607,0x31207703a81b40cc042),(1609,0xe403d01b0084030004),(1631,0x4380a204e017003c01a006),(1632,0x12a05d81bc01e00a),(1634,0x1c00c004f0270040011),(1679,0x3f01f00f00700200078020),(1680,0x1c009c01f00f004000e),(1681,0x7602c014002e007),(1683,0x3e01e00e004001d0078020),(1688,0xc881bc07e00f),(1703,0x66024410c059022008003000c),(1724,0x13201f80e8068017),(1726,0x13609201f00f001c00c),(1738,0xe405601f80d802e00f),(1757,0x28806402c813008a004),(1764,14362394734),(1769,0x11402c811407a017),(1770,0x600270120080028008002c00e),(1774,3318097),(1781,0x2d808103a81bc0da04c),(1786,0x11402a00d0030007),(1794,0x5c02d415a03d),(1796,2662677),(1799,0x750240114068018),(1848,0x15a07e037819805c00a),(1906,0x38018009b04800f004000e),(1907,0xd604001d80e806e),(1909,14362198030),(1910,0x19a0ca04e81b40a200d),(1911,0x3a016e0b0052022007c016),(1912,0x19002a00d0030004),(1913,0x5600f005902a0144090021),(1914,0x6402100d8044),(1915,0x1f80f807803300e806c),(1916,0xc803a01b40a204d),(1917,0xf0075039012008a034),(1919,0x1fc0e605b02000ec074),(1920,0x2d807c03681a80a2045),(1921,79719961837580),(1922,0x3c01c00ce036813408a00e),(1923,0x43812206f028013807e00c),(1924,0x12a03780fc07a02c),(1925,0x19c08a028008002c00e),(1927,0x28806402c8130090045),(1928,0xae04802280a000e),(1929,0x5101920750320140084004),(1930,0x2de07203501980c8042),(1931,0x2dc07e037819809c03f),(1932,0x2d807c03781b40a2045),(1933,0x6401d008800c),(1934,0x28807502c814408a00d),(1936,0x2d807c03981b409802c),(1937,13489602628),(1938,0x144036812008a00d),(1939,0x6401dc0ce00e),(1940,13422673934),(1941,0x31a06d028812008a042),(1942,73122086920221),(1943,0x199021002800c004),(1944,0xfb073820007c03c),(1945,0x7e02b00fc0740360170078030017),(1946,0xf205a01d00d803c),(1948,0x25406d03500b801a00a),(1949,0x2ec07e03b81980ac036),(1950,0x22c05601b007802e00b),(1951,0x288085032016409000c),(1953,0x11402c8114038017),(1954,0x1d40e605101d80e806c),(1955,0x9f02040de03f01e80d805c01e),(1956,0x7882000d8050),(1957,0x228059022808402e00d),(1958,0x15c07603701b00a000e),(1959,0xc803a014008800c),(1960,0x1b4090045016007001a00a),(1961,0x33011408401e008001c00c),(1962,0x8703601600a0044),(1964,0x2540ad036019407803a),(1965,0x6681b008800c),(1966,0x1fc0f007303380dc06c),(1967,0x7503780fc02e005),(1969,0x4300a204c0108034014004),(1970,0xfc07c03c81c8074),(1971,0x19c08003701b007c00e),(1972,0x9501a807a00d),(1973,0x3e01e00e0067030010204e),(1975,0x12b03f01bc09c02e),(1976,0x1e2091044014401e00d),(1978,0x12a03780f401e00a),(1979,0x5b80fc06f036819809c02e),(1981,9059876878),(1982,0x1f80e405602000dc06c),(1983,0x22e04e017007802000f),(1984,0x4580b205601b008402e00f),(1985,0x99019407a034),(1986,0x1c00c001f008001c00c),(1987,0x16c06002d013806d035019009803c),(1989,0x4c81f80c005602700ca03c),(1990,0x9901d40e403a),(1991,3219755),(1992,0x2e807803a81c80c8054),(1993,0xac02040ee05902b01500a2048),(1994,1105942),(1995,0x12a05681a805c00a),(1996,0x2dc08103b81bc0da04e),(1998,0x1c00c004f02400c0018),(1999,0x2e807503681900a803d),(2001,20536270909),(2002,0x22807502c80d002e004),(2003,0x66032008800c),(2004,0x2dc0ff03781a80cc04e),(2005,0x2dc0ff03b019409c03e),(2006,0x1d40ce05701d80dc03e),(2007,3318031),(2009,0x1f008003701b007c03c),(2010,3186987),(2012,0x35819c0b605701d80dc03e),(2014,3219763),(2015,2515223),(2016,0x33c1800ba05b02780dc03e),(2017,0xea07302880e6044),(2018,0x78833c122050),(2019,0x2d80e0067032012007c03681a80c8050),(2020,0x1ca0b80580298110044),(2021,0x10c06f027811001e00c),(2022,0x26605601b006002e006),(2023,3072367),(2024,3055923),(2026,0x78833011406f036814408800c),(2027,0x3c416209c045021004000c),(2028,0x38018009e04801640a2017),(2029,3350807),(2030,3252503),(2031,0x9d03680b404000c),(2032,0x2dc0cf03f01bc0cc03f),(2033,0xce06581b808800c),(2034,15368814660),(2035,0x33011408401e807401c00c),(2036,0x12a066024010806f036808001e00c),(2037,0x3fc1c00a303c01d80c0036),(2038,2826519),(2039,0x1f00ae03c015007e00f),(2040,3186959),(2041,65428391575615),(2043,3285329),(2046,0x5401020590288138098048),(2048,0x2dc06f035013808602e),(2049,0x33015809003680b404000c),(2051,0xda06402600b8058005),(2052,0x21a06d035019009802c),(2055,0x2dc07e03781b40cc04e),(2056,0x5d80fc07703a81980b2056),(2057,0x28807502c8130090045),(2058,0x6e81d008800c),(2059,0x2d807c036819009803d),(2060,0x2d8081036819009803d),(2061,0x1c20de06682040b2051),(2062,79716740612108),(2063,0xfe05702000dc06c),(2064,3186967),(2066,0x7203680fc02e00f),(2068,0x2a00e10288130090010),(2069,3252549),(2070,0x9501b407a00f),(2071,14966243342),(2072,0x9001640a202100f0070030010),(2073,0xfb03b01b007c03c),(2074,2515243),(2075,3285291),(2076,0x17607203680d801a00a),(2078,0x7203680fc06c00d),(2079,0x30807c03681a80c804c),(2080,0x2040da04c024011407a03a),(2081,0x5600b205602a0144090021),(2082,0x43c0fc04001f80e805c01e),(2083,3252531),(2084,2662679),(2085,0xb6057029c10c06e),(2087,3186995),(2088,0x17403c01d40c8054),(2089,0x1e40ea07303901ac0ce),(2090,0x12a03500fc07400f),(2091,0x1fe0e106682040b2051),(2092,0x9501bc07a00d),(2093,3055941),(2094,0x5140f807803a81c80c8054),(2095,0x1d40dd05601d00d800c),(2096,1892462),(2098,0x1f80f003e01840b2057),(2099,3006771),(2100,3006763),(2101,0x4300a204c01e80b004200d),(2103,2826517),(2104,0x6781dc0de03f),(2105,3350827),(2106,0x3f01800b405600f004000c),(2108,0x15809c042014001c00c),(2109,0x5140f007503901900a8034),(2111,3252597),(2112,0x4081d40e406f03681640a804c),(2113,0x9501bc07e00d),(2115,2826565),(2117,3350835),(2118,0x1c20de06681640a2021),(2119,0x12a03280e805800d),(2121,2597171),(2123,0x7502a00d803800d),(2124,3006801),(2125,0xf006702b812001f),(2126,0x1fc0f80780380102041),(2127,0x3e01e00e0066030010204c),(2128,0x1c809803d01a007001a004),(2129,0xce04301640ae017),(2130,0x1980920450218108044),(2131,0x2dc06f035019809c00f),(2132,0x2dc07703781b40a200f),(2133,0x7503981c80de06e022c0e800e),(2134,0x12a03781b401e00d),(2135,0x22c09f02b00f801c006),(2136,0x27010805c010007802800c004),(2137,0x12a03680fc07400f),(2138,0x8b01fc0ee05700f006002e006),(2139,0x1e00cc06401840a204f),(2140,0x9501b407e00f),(2141,64328745779261),(2142,0x2d807c03781b40c804c),(2143,0xc881b407e00f),(2144,0x22c03f00f006002e006),(2145,0x5b82c407e017),(2147,0x2dc07e03b81bc0da04e),(2148,0x4580b2056010805c01e006),(2149,0x11602b008402e00f),(2150,0xc202b012006402c811402e00c),(2151,0x2b015006c01c00c005c00c004),(2152,0x12a03500f405c02c),(2153,0xf00670304122059028813807c020),(2154,0x2de07703501980c8042),(2155,0xe607203781b80ca04981d00dc016),(2158,0x25403f01d00b001e00a),(2159,20536270902),(2160,0x4cc0f807503901900a8034),(2161,64326061178908),(2162,0x13c090045021805e00e),(2163,0x2dc07703781a807e02e),(2164,0x11601b008402e00f),(2165,0x748338190085),(2166,0x12a01f80e805800f),(2168,0x748358190085),(2169,0x3f41bc0d206502680e806c),(2170,0x16e03b81bc09c03f),(2173,0xc681c8074036),(2174,0x5b010206d035013007a02c),(2175,0xf007001800b2017),(2176,0xbb02040ee075039019807e036),(2178,7248314380),(2179,0x1f80ba04e00f006a02d),(2180,0x7e037813807e00d),(2182,0x16e0af03b80fc02e00f),(2183,0x9501bc07400f),(2184,0x6601d008800c),(2185,0x3c419206f03681640a2045),(2189,0x28806d028812008a042),(2190,0x1c20cf06682040b2051),(2191,0x7e03b81bc0da06a033019009c042),(2192,0x4c81f80f207201d00e403a),(2193,0x78037819a08103001640a2017),(2194,0xb705a829807e017),(2195,0x1fa0fa06682040da03d),(2196,0x43013a04c0080034014004),(2197,0xc004f024004001d),(2198,0xf803b01d00d803c),(2200,0x26410c039013006c02f0080034014004),(2201,0xfc03b01d00b0044),(2202,0x3c01d40e405601d00d803c),(2203,3219725),(2204,0xea07303901bc0dc0650288134074),(2205,2760973),(2206,0xfc07c03900ec074),(2207,0x1fa0dc05d82040da03d),(2209,0x3e01e40e405a01d00d803c),(2210,0x7e03800f2077037016407c020),(2211,15436791822),(2212,0x1f20c905c02040ee059),(2213,0x1e20c905802040da051),(2214,0x33006f035019809c02e),(2215,0x1f00f203b01b806e017),(2216,0x6d01e80d806800f),(2217,0x1f00f203b01b80b0037),(2219,0xfc04e02000fc07402e00f003c014006),(2220,0x1c00c005882bc13c020),(2222,0x1d40cc03a01b007800c),(2223,0x1be0cd06501b40a200d),(2224,0x2ec0fe07e03c01c008003b81980ac03c),(2226,14362394742),(2227,15436791830),(2228,0x2540ad036019407802e),(2229,0xba04500ea06402c815c0a8004),(2230,14362263566),(2231,0x18905d81bc01e00a),(2232,0x28a07203501980c8042),(2233,0x7203781b40cc064024011408400d),(2234,0x3c01d40e605702000ec06e),(2237,0xd605b008002c00e),(2238,0x6401b008800c),(2239,0x1fc0ea073033816206e),(2240,65978549993541),(2241,0x3e81bc0d2066826808800c),(2242,0x15e0a604881bc07e00f),(2243,0x3c01c00cc06402780a201e),(2244,0x19c09003700f804000e),(2245,0x1bc08403d007803400c004),(2246,0x19c09e048021801c00c),(2247,0x1cc0ce04001b80d803e),(2249,0xcc04201640aa044),(2250,0x6703200b0016),(2252,0x30a05601b0078030017),(2253,0xc881bc07400f),(2254,0xce04001d80dc06c),(2256,0x6703200ec058),(2257,0x19809003600f004000c),(2258,0x1f60de04f80fc02e00f),(2260,0x31806d035019009802c),(2261,0x1fe0de04d82040de03f),(2262,0x198093037811007c00c),(2263,0x30a07203681980c8042),(2266,3154287),(2267,0x30a06f035019809c02e),(2268,0x1980ac04e014004000c),(2269,0x38019c0cc06401b80d8050),(2270,2990405),(2271,0xac02040ee06002c81580a8018),(2273,0x19c0ae04001b80a003e),(2275,0xc804201b00a0044),(2276,0x6f035013805c010007802800c004),(2277,0xf0067016409c017),(2278,0xbb02040ee07203781980b2056),(2279,0x3e01d40e40540260114068004),(2280,0x2dc07e037813807e00f),(2281,0x5d81fe07803b81c80cc056),(2283,0x6f82ec07e03d),(2284,0x19c07603701b007c00e),(2285,3055961),(2287,0x27c0f0075039819c06e01f80e806c01e),(2288,0x15807e01800b804001e00a),(2289,0x25406d03500e801a00a),(2290,0x9501b407400d),(2291,0x5b010207503681a80c802c),(2292,0x2d808103a81b40d402c),(2295,0x185032802800c004),(2296,0x2b012006402c8114084017006002800c004),(2297,0x38013c09c048020007c020),(2299,0x8681b40d404c016002800c004),(2300,0x1a809802e016004001a004),(2303,0x66014008800c),(2304,0x9901c807e017),(2305,0xce037814008803e),(2306,0xb701dc0de03f),(2307,0x19c0ae048022802c00e),(2309,0x33813c08a043014001c00c),(2310,0x18009e01e008001c00c),(2311,0x7f03f01c008003b016007c03c),(2312,0x10e048814005c0170078030014006),(2313,0x19c05001f005801c00c),(2315,0x12a03500b805800f),(2316,0x18d0228034014006),(2318,0x320150098045021002800c004),(2319,0x30806402a013008a004),(2320,0x2ec07803b81980ac036),(2321,0x9581c8074034),(2322,0x21e05600f006002e006),(2323,0xe4064014008800c),(2324,0x2ec07803b81980ac017),(2325,0xc881bc0d404e017002800c004),(2327,0x1c80ac03f01d00d802e00f),(2328,0x12a03500fc05800f),(2329,0x3b81c808403400b802800c004),(2331,0x22c05601f805c01e006),(2332,3055893),(2333,0x11602b00fc02e00f),(2334,73673252462615),(2335,0x4081dc0ea06f03681980ac04c),(2336,0x3e416e0a603b016007e017),(2338,0x7c83a01600a60520220100058),(2339,0x12a03780f401e00d),(2340,0x3f81f20ba05c827807c03c),(2341,0x6703200ec00e),(2342,0x45818205902b00f002e00f),(2343,0x1cc0b604001d80e803e),(2344,0x1f80c005a00f007601d),(2345,0x8703b01d00dc06c),(2346,0x19c0c803b01d00dc06c),(2347,0x3f01740b404e020007c03c),(2348,0x5100a8051024011401a004),(2349,0x6703200ec016),(2350,0xa281b408a00d),(2351,59928216117261),(2352,0x33204200b803c014004),(2353,0x2d80fd03781b40c804c),(2354,0x1bc0d4066027007801e006),(2355,0x4380de04e01f807802000f),(2356,0x1dc08403400b803c014004),(2357,0xf9074027812408604081dc0b2016),(2358,0x1fe0e106e02040b2021),(2359,0x6f82180dc016),(2360,0x19c0ae04800f804000e),(2363,0x67032010c06e),(2364,0x6703200dc016),(2365,0x1fc0e606702000dc06c),(2366,0x16e0b601bc0da06a027013005c02c),(2367,0x5b00de06d028811407a01d),(2368,0x2d807c03a81b40d402c),(2369,0x2d808103781b40c803d),(2370,0x1fa0fa07082040da03d),(2371,0x8702440a002e00b803c01800a),(2372,0x15809c04801b00a000c),(2373,0x338190080037014004000c),(2375,65428391641151),(2376,13489848342),(2378,0x4cc0f007503901900a8034),(2381,0x720320116044),(2382,0x19c09e043008001c00c),(2383,0x8a03f01e40e403a0070030004),(2384,0xfc06f03300b805800a),(2385,0xf807381d00d803c),(2386,0xfc07c03c80e806c),(2387,0x1e00ac03a01b009a03c),(2389,0x5d810207e03b81d40cc056),(2390,0x1c80c8042014409a00d),(2391,0x4c81800ac04e01dc078017),(2392,0x4c818009c03b80f005a017),(2395,0x5600c005902b012008a018),(2396,0xce04f024010a00e),(2400,0xfc06f036819807e00d),(2401,0x6402100ca044),(2403,0x22805902a0084038004),(2404,0x6402100da065),(2405,0xc804201640aa044),(2406,0x15009801c00c004001a00a),(2407,0x19403500b805800a),(2408,0x6d035019009802c0080034014004),(2409,0x2d807c03a81b40d404c),(2410,0xb702bc102077035019807c00e),(2412,0xcc045021808800c),(2413,0x1c80ac05282100e803c),(2414,0x1c80a504201d007800c),(2415,0xce057027810a00e),(2416,0x6402100e8044),(2417,0x5b409802c0080034014004),(2418,0x31a07703501980c8042),(2419,0x1f80f207202000aa045),(2420,0x25406d01f80f405800d),(2422,0x19c0ae045021803e00e),(2423,0x64405801c0080034014004),(2424,0x45415a01c0080034014004),(2427,0x3681a80a202e016004001a004),(2429,0x1b4098042008003400c004),(2431,0x1f60ae04f020007c03c),(2432,0x218051022808401a00a),(2433,0x30a07703501980c8042),(2434,0x6401b00a0044),(2435,0x35013005c02c00e0034014004),(2436,0x4c82180fc060019409803c0080034014004),(2437,0x72032010e044),(2440,0xfc07202000ec074),(2441,0xe404001d80e803c),(2442,0x19809004200b401c00c),(2443,0x1c00d606402000ec058),(2446,0xc281b407e00f),(2447,0x1bc0da04c01f807001a004),(2448,0x6603200e8044),(2449,0x16e07581dc0d803f),(2450,8993554454),(2452,0x1f20f105802040de051),(2453,0x10206f036819807e00d),(2454,18724331574),(2455,0x7501f808402e006),(2456,0x9901dc07e03a),(2457,0x72032009a044),(2458,0x11403a816404200d),(2460,0x22c07702b006002e006),(2463,0xce010005801c00c),(2464,3072345),(2465,0x5d810207702c815807e036),(2466,0x2d806d035019c09802c),(2468,0x7c03c01d40c805902a00d002e004),(2470,20536287295),(2471,26374758463),(2472,25166798911),(2473,0x1f80ee072033015807e036),(2474,0x8b03b01d00dc06c),(2475,0x1fe0fa07082040de03f),(2476,0x3f01f00f207202e40e803c),(2477,0x8503b01d00dc06c),(2478,0x33812008a01f808403e00e),(2479,0x1cc07f03a01bc0ae03f),(2480,0x22e06402a012008a004),(2481,0x10c028811404200d),(2482,0x3f81800a603f01bc08003f),(2483,0x2e80e006b03200ea07203201600a8034),(2484,0x138090036014007800c),(2485,0x5b810206f036819807e02e),(2486,8993488983),(2488,0x30a07203781980c8042),(2489,0x1c80b403c81d00b203c),(2490,0x1f00e403d01d00d005801c),(2493,0x31207503501980c8042),(2497,0x1fa0fa04e82040ea06d)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem fstOK : fits4 (runProg 6 (evenMask 217) (s529234,get4 s529234 0) fstP).1 cutA = true := by rfl
set_option maxRecDepth 524288 in
private def nextS : Store4 := carry4 6 s529234 cutA
set_option maxRecDepth 524288 in
private def p529234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184430983748d070b2c06889730ed119fe7bd918c8c9b0a04142886a8c5b41848b3404383aa074c02146078dee1e548ba45f9857e1c5c90b45f5892a131c82084e88be714748c4459f915224ea2b9c327245e1edc7e1855f8de612d21b7c4c70afd0db61b6862706dd135e44283b8892340f494e445f914a0ee222ec35f05b20d94537445b8b3a0cb49a1445391b2407a200c06905b214a407c422588aa00ac4f742099e4645f20e3c047231905e62d591648243141410440d98dde231c1658f7681a7019c53540b981a602e409080d900d210040bc850508a6407422d8c0b146e3e3c0e380472346089414e8f090e32135a112c45d038f0484023855f038e05e432880b908b6036406984010a0a302c51b8225006e3c6c22a88bf0922226c4758e831d92117c3de86ef142512460908047044a116c3708179006e1d4436286cb092217d4952455f88b6048406c80d3017205e4229901d0a0a1004034829d056a1c645348a371f1e3c2426bc1ed01ea0afc86841c78242071c05c845b01b2011c22980d3080222fc034874709ae1ecc380827105020bc40f381ed11da0cb416383451aad135e0908047044a116c37080d3017205e401b8401117e1bbc37a885d039612443fe85990f7a0cac186862d1039117611280d908a6048480e80af036e05e4328868d0a421224034840f0026116c22e90f30b42163222ec45301b2048480e80af047601a4207800f08b608940e380b901a610bc952885d0e01116e06c812108a64074346822501a602e40bc80371e36141420081c70e2a3be44c08f99146e148451584f91e321cc4445829d0f1d114e11280d3017205e401b8651080222fc0e384530d4218d422d87b11df23a6a22dc0d302f219440e386a10c6a18e405c840108a600dc28288bf01b2199438c8a69147e377426b845b190a11742a644d78a96322c22ec101015e06bc15a445b8172034c0e38401117e08940908179006e114c32886a10c6a10a428280d90e3229a451b86371e361154377845d08b614fc4a48bb10f6e044c952885d0f6510a67418ec90c9a3a6a0bcc0b901a6100445f82250242036403481c7045a17cc2fc84d70dc2157c2298047095a29cc36381790ff218dc45686a1085219548c6870102262cb4733455f89ae048411685f90be602e40698401044a0364332855f110a22b4023933f203a22fc034929d01f2073c0f682bf065a10947a3891313a22a0a2b0c6c7228d157e0bc91468a1721ec44d92a489af02e420080d90242071c06984d711da114c30344d78172034c0e387b10e2a048411685f90be6100445f86ef044a036458a8ee11daa200402383e714e61b5c0bc8a21110a28b478c44538ca623ac30886a0844b036405c80d3038e19942008453220a1b544438225150228bc85e8f2311d1114e20080d30172036433285970db211543dc8841117e1bbc22988851112221c15a812d148629ec3f08915061a10841df81a90e3229da229c7b91082089460087da8817011c07c4401824217ba1ffc5971d41084638687b281b3071c1ff80d90422131c268859e8423036409083ff045a194410882bf0172034c0e385ef008e114c37384770816004401780350802297487886ff09ae03d416381ec89af048408c828d10be17fa200c3ff01b2114c9908635038e0484116852109fe16642d084850801114e05c80d3024217bc37783ff045a114c2cc85a1090a48fc2004453824217bc069884101720ffc1168651038e102c2298abd03d9114e1ff80d90242297435e86f50bde034c22980470172071c23b85ff0022219c380835706b62a22229c0b901a604842f7804701b20ffc1168651038e072c2d686bd0816079c44c440b917e1a840d686110c7218d44758c8a87ef1ee40f38183064a2a6206cc1c702420ffc1168b7d099a115432885050172034c2f785210dde22fc1fb85f50b42102c74d8e9711d621043088627157e0362205c12107fe08b41fb84850b42166405c80d3038e13343d884018172034c09085ef117e1bbc02383ff045a19442828211057e071c3328719058e29a451c8a3f13c23774955854b0dc20404085868d03da03d44d890aa87ef04841ff822d0bde071c5be86510a0a02e40698a5d0d7a1b1437a8c0b147e28dc6ee8f8f145610043d887b305ee1c647b483f6880322fc2668e9b11d621cc62e87390ccd0ffe10882bf024202e40e38665092a17cc2fc8065058e00dc20385ef008e3c8c2498029099a153c4fa89f913ee04b4815913702f23c9404282a11159015e02b805d01f10ff62a2807d0a99089645f88411219084603280b90e32084414a82a1054a0a7414d812101a6071c33285ef008e1bbc45f8765147228fc51b8461205627846ee896714f608942828651006e14841fb8fe5004e0ff499088ad098e18d44b084770a963d8c8848013002200bc01a810103da283c07a848905a60b347b2885d05190ff645f86ef06be19943dc88412556205448689150b320c941e18885084229741dd86c50dea18e43a887b30d420b340f6841487ef00dc28280b9024217bc37781c70cca1154266854b02161a343ea83f70242011c37088ad0eae1b1436584910bea3d92112c121008e071c11684950be617e4791889309261b649514211824202e48398a41044a141411685ef04221bbc3b24225824202e40698a690bdd) (ReplayFast.packedGroup 6 0x42c0f390a300620a5e0c68c2a80631b9c32a8219203600840c68bd3006231440d9831926e509e637386550432405401980ab09c21a6c34e81e303ce07b424490a300423d944528897158a0d840c68c1081df00dc048829705ce1424023827917720d2c07b80f90702134426580ee87032ee401b8047069603dc32a8b970ee2079c0c68b2a869701a403884d114fe2e5a13cc047006e02443a082c105ee03ec07c806909a209e415281ed03fe2d4c3b88b5685cf0a5c02980370122125438a8ba30a9a2a345d091130f621d041608ddd124624bc49586e705ee2d945d48ba716aa1d7c395894b0f6e3d9214bc03701220a5c2848380852f00dc048804705ce01a407c82c1052d0b9e336803701220a5c160827924e10a5e5d1834b175909e6048874105820bdc15282c71699014e01b8091092a1c5436a82971e4609e42688385008e0b9c3d8874105f60b0417b80fb01f20184152873100a628a45188fb51bba0a6414a83c5080e07b41a6c66d0a9d0b9e14b8f2301220b9c2ca8bac85cf09e4152827905ce14ec26882971e461b5438a8731145a25ec503907f069a009c8b584950bd2179c0c6884325210b9e14b8f23006e0fd417343ff8baa16fc0108eb287eb0e1413c803701221d0416082f7054a340c5aa82c7080d0e1613c803701221424082838197460b04191c2c916c909e614b8f23006e09e4034850905920c8c16085951b010c8e13c80690a120a5c791803705cd09e6048829704f200dc0e3804701f20b0419180ef069a3c8c7478bad0a763b0432a8771267e063461d40ef8066131c29a8615152203ba1a6c2970b2a3c8a1a5c53b0baa16fc0108bbe864700dc13c8091008e03e416082971e460b9e2ca8ea085830bc43a04279852e3c8c01b80910a12165413c810717390ace28480331e4600dc26386151faa2bec01191cb1f2909e614b8f230b2a00cc01b8ea10e8209e41408fd7037a0c5c1918dc0852f125422a8297053f3cac516429788aa125478c829f0a1200ac88d89df13d227044ac8a05025a1254948916d0bde16647d287cf052d0a7e62e829f0e820bc4140827905f6444c78c888d0996115401b8091092a0acc88d89c113ee152420587150daa041c0de83211f0d0ace38a801700d205e485486ef143e28da14fc03707fd088e05c88591d5a349c1138c34832f221405c8ead032e06d43388909087239420dac0b910b20b020cbc88501720e141c0888b1ca238d442c83f5126d058e36a888d05cd035e9bd8a368123024428487f90202125401b80670592361c17782df04c6088c06b854913ea11847f890a901a2033c0b1929081af024428480370ff20b246c382ef05be098c111804d04ce29cc2cc80d71d660d2c02e8133025e0b9457d84c70996133c8d68f230066008c869808f011a394469f8c8d053e0a8c21589d912b606d40ca8d4f19c606340f440fd83ae499a048c197098e040424a80fd203a024451c8a3f205637742a7866d13b5024604882c701fa40740cb87f90e2a439c948902f0bde074c3b8866d19e2038c6cf4091832e03f4050901d013e1fe404882a3035e319a048c19701fa0d344fa846113f240ac5058047006e407433689f71456281c050809f0ff2125404890a3031e11f4159902f0ee23132159c9f5209e210c42288a508760aca048c047006e065c050809f0122131c3fc871503f24a4407f86ef057e4b543b2843b117a0f4449c83bb01ae100c408822287a3221496988a4869b03f480e8197098e1fe408084950e2a153c332866d0ce23c8c22a86d72236277c81583d1145a216478c8731110a0a8c160c43b128103f60cb84c700ba040424a8715069a03f4152813503da1ff42a4854f0a0a011c23682c101fd11b602e813508663c8c335844103da11ac23680710cee13fa3fec06516091fe617e87408fa714143e947f79462259c57347d3808e03fa07ec197086611ac26381010e2a0a943e982c701fa401c7da90730d4e1b545148a4126561ccc873884b110a44f23eac32925210ef684c854886e718ec1de434d832e10cc2638101092a0464791866d0a9e27dc89b82a5035a021a0cbc34d09a2065c17a82fd0bb90d3624a901d069a1f5433683730bdd1f562658455020212542a78f2b13f10d36023834d00d246b401990a4869b044c3a08069069a132c0198615008e008c163825905ba2b4a3c7c0330c2a008a1a6c1130e824074023834d205e4c940bc81d30cda337c74981590c261a721a6c1130e8212543c7804715e601a438a82bf21ce28e4815911b25b1065e080871509a20a940cb82c1857e096e01391f8832f13443a0805d026a0a9469d80371d0e141c6bd878f03da337c16082bd057610e412d8e491b7e0d3421589d5132607740cb81951c660e84644478f858e35ea3b5c83122d917761528d3a8447088c17a82fd1a2a177415281128bbb142401b8dfc844701743a080371bfa14242ee81350ed6299c04f83a918ee1dc470a8223180d1dc684680b88ed701a40238ae11e4600cc33680231c2a185431a809f0d1a1a9463b86530c9e19548178e1f1c1a330c40282131c3624cc6f045dd823240743a084d11be210cc7038f23180e17742e280d71c351d0638687ae8e73142434143af804e0eba381cb750fed1bce82280ca8d43196410288228d2b2e2c5dc890917811a3634e80b88d13)) (q (ReplayFast.packedGroup 6 0xc411685050e2a001c080880300160a94032809101b6317439892c3004a17bc157808481b7019415287f68123002c03282a5006208b4003880301ce0394080850501721c542f7809118ba1cc439986d52586221442c80250c021c0c04285ad061a163c4af400b80160b1c018822d000e036c40180e50202141405c89810226043c80e819701d2115478d81dd0432027c13c8ab9042a2aaa13cc45500621ebc13b822385121e0210cc4551faa2bca0eec10115de2ad4410809f111a2aa421d821315d1065e018822d0a0a19c42a589f508c23e642f740e981d200c44c080dd0e2a28a40cb849c81d3001c08980311302002c163822d1006037428287150e621cb41518885087603a445e911f11ad03a605c893b127a21843d7400b806208b4003880301ce039408080dd0a0a1c540748053147228fc4c0901d1bba152c0058a21032f1ef42f7400b955e2b3410a809f1549001e01880dd045a141438a8007057e03b44018053130203a451c8a3712f63e3c51587310e5a0a7415185ef0a4e07740cb8f1b006637ac64780a90016001414d821903960d9c7988928843306f40d4818b14c21f640a741dd806208b42f787150a0a014c4c080e91472037422a92e481d300c411685050e2a1d9c06ecf270bdd014e38a82a500ca0a547da90731452290493e4007806208b438a805301ea200c00380dd032e12ec2f780e913024b0c15284ff006a18f40ee81ed1e5a042c5a08b3505ee0aea0eec6ef118e4b02074c031045a014c07a87151006001c06e81970bde1414398829d054a0a8c01980a9037a06ec7f980331e3608b432f81f901d2008c0ee861f027507768c18589124e29720cbd3210daa1cc414e82a501d700cc19940dd8e2a1b5c62e8731053a0a8c36b8031045a197c0298505017217bc290819713be03ac01284651346037405784f90c2208640ee81ec8433231c16388f516e2150c6d140dd804a073c0de81dd240a231c1638367065203720eec6ef0dae115438a81f9157e216421140eb81520ccc0e184f8800f014c07a8a2903ba00c402980f5100603ac15289811452118400340eb945203ac0eec5ef032f1b5c22a902108c2073c018822d0a0a1c5437790c721ea12740f681f9101620340c5816a81d728c44b38a2908c200c411685050bde065c87a898103da019401380ea832f28a42308031000f08b428287150bde1bbc86390f5000d03ae0858084800f07b45188967145240840758001000e00247b1849d0f723c6a075c1f903da062c0e790b5215d03a6361847680a700c411685050e2a018400880eb00d21344152805325861cc42f78091854a134438a8a29146211847da89671f32431c87a8299117a0d7c20d843b20d61102029c069054a1344018822d01d6018428280b90e2a00a462e8a29146211847da8967052a021404482c70bde042c0d48f9923e500c6048803700623c8c0748509008e065c8158a2d03ba00c47918197205628b478c88850e2a1b5c265873113be118407485090bde1bbc02982bf0582439c96a82a30369065e0188a0a81d300c47918455092a0a7c0188f2301d21c5436b84cb05461cc2074c0311e46065c0748f18832f00c47918455092a0a7a074c0311e46132c36b803701221c5439880e90e820bec1608197008e077607c8c5d00d1065e0188f23006e024424a85cb021a041c191410d817203be0de825481d300c405c8053006e02445d18ead032e088c46189051d6e3acc476884e806303a401b80310a1204342c98ea081d304340778031020e041428480370122125401980e903ba03bc018810500660434083850900a600dc0488e870566150400b8ead05923fa46c3907305ca0b7c52086ff04c642a4539924f0c9e19ca0eec0ef0062041408681070a1200dc04881dd0592361c17590031a7d07760778031020a00cc08681070a1200dc048849501d3131c75083ff1d5a15144fa84611f6a03a438a806705920a54407829d037a02a2074c0ef0062041c0828053002e025c85c880f215210e48b285b5203603a2086c0ef0062041c082850900a600dc88987b10e820bec16086e705ee043407482c920e6340c52082a321524c4a086c74105ee03bc0188105222600cc16081070a1200dc7eb81bd05920a8c68140e980c2203c0de88a50fd500c607780370122011c018874105820bdc07c806900e2134420382a5058e34046818a7f0a763412018c0ef006e00c429d83ff1d4100c60238037012203a4756810d09a23a1c0188a7f097e03da086c04700a600dc04881c700d200c4265827881d303a408681911899043607780e90a6a3a4c08681aba1fe079a086c047006e02440e380f701f6042c03882a509fe351431e82eb0576094415e826f05ba10e2074c0ef0a6a141c0238053006e024438a8031038e03dc07d810b021a018403882bf054a0a544d7896714fe337c69d802705d60aec04482bd04de0c6c0d582dd1b7e077421c830f12ba39244ec842a8063011c0778053006e024424a87150caa086401886d701d201a407c82bf05ce18d43b884f903da12f444089df2056118451690e70e621efc14e80a9002a016c2af42e7815e02ac14e8f3f237a1cc2074c6d70e2a10cc7928c89205601e48d440318caa011c0778053006e024401880f9002201a403886730216101c34882c709fe35ea018c0e904f2) (ReplayFast.packedGroup 6 0x194452783a68013002401d80db0a0a001c018815d01b219941d384bb0432125c1c2832309a2152c4fa8ff1059232fa10cc0db074e12ec018822301b619441d3860f0d1a130c25d86650a0a001c38a86d70996172c2a289f913ee40ac5158f3f0e620a7420740d982ba002416080db000e00c406c8ab3043214b432b865f07fe0c1426584971cd6167437e838113050c160038031060a1ebc38290f108e90c1617e8fd88433001c10c8497070a134408283050f5e0bf41648b62860b0414145870b1ee22e642ef8b94843300c410c8223870a13440828b8f05fa0c1409742198062132c1648d6c81b3057400482c101b600c425d80d90a5a197c1d483a507fe086417887af0516088a1ffc669000d0c1614587ae8433036c32f865d006203a420e83251e360d7c01d80db0a0a001c8cd898913723e0418281bd198a0862182c35f0f760c121d2c0db097614b432f865702ba002416080070b3a1bf44c1866915660e063dd865f0cba03a420e835f064a0c2c14bd19b1371057600480db0062002c14b852d0cae197c1c08e7d19b60574610438181b6002c14b852d000e0e9c32b838107073b342e78c4c8703001c2e985c71d790a5e14b8008864704147d34297800e036c25d829684330b241c140098582036c01880090702086408381e90646100c29684bb100635ec05e8cde86470acc37780db0a0a001c01887150cd63e6451f8a371bba0c3c2a28aed143e3be210cc2b301b614140038031043219ac45f8f99108a28fc2308ddd14f6152c48688871df1086606d800700620c8c29684bb100639b424b82191f4d0c8e15980db000e00c432b865d0cbe19443de83ff06463ef41d2866d1d9a3b6c40889a887ff39f473f85bf1ced0e060048f950582036c01883ff08460e04296865714e61bd43d782fd05922d821c0c3ff0f620acc06d8505006212ec4018549171e27d417e8461209e1ebc863828b0f7a22f42c2838088470b0400483ff0f62036c018810703d2100c29684bb100635b405e8cd688070b04083810101b6194428143ff8f62036c003849707fe04040828107070a07a422083a704a50ffe00384970f620acc7ca80db04320c8c7de8385074e14b432b865d14e61bd41d287af0cda06441fac2fd16510e9615987bd07010e1606d84bb09863f521c0c44103d20d2e20e832513510c8e00386ef01b614140188a3713ee294486388bd10060c8c2a5421985661bbc06d8505000e134410c8a3713ee2944863854b117a0c8e2ef866d0b8e07a4220841d064a4882182c313060908667c790ac80132acc15986ef01b6141438a82bf0ece28fc6ee8a370582001c018800915da287c77c85450a923ff4332866d0202140a004c2b30dde036c2828715057e1d9c51b82c1061e036c28286ef0e2a0afc3b38a3f1f5e03440e78a371f1e3774003803100ce203c02982df019e10dc1778009191e3be42a586650cda0862187c007092e3e3c06d8101020a041c01981e9101e3fa40de843909760e9c12842c185ca043616580db006204346ba80fd118e0acc0eb8323196503f616585050ed236a451f865d04f23ebc29682b301fa189425d81d70a7e082c66f410d8596036c00380310582231c13c8d77092e0432160c7b10596036c00380310566075c1608487061e0c8e32f820b0c4a14b2187ccaf194e17342e38cb5125e32c2160c2b303ae0b2c06d803122ca195c29686250976082c4018ca885673e54992410d81b6001c08686ed0dde0b0416585990b720acc01d818d03ae4892160c00722ce0634160896f1fba0c9c1eb42c183ae00ec06d82af8a0a0c7a086c2cb01b6141438a8767147e3ebc15788c70dfa0acc08642af8596036c38a87b1000e00c41578599058209e46bb85cd0b8e36ac4978da285831bf4086c10d22cd0abe16580db0a0a1c543b38a3f1f5e28e47ee8007055e1bf4159916522ce00e40c682bd83ae05a2159c505090e195c2dc852d007612ec2618cbf25b10abe16580db0a0a1c543b38a3913c2001c01890111df209e46ce8d7f0cae161a13cc65d11ea188c29640db800e00c405b822d0596142406d88c704f20b946c38d8d0f62248c48e8d850bbe362214fc04d0dfe123a13cc031045a142405b82cb1ce635bc17882e304ee1eba10ac4971101036e00380310ffe08b428480b724b600ec0c681d70b5205a2003c00701b5014e268805281d3197432f841a81b312ec8af852c800f085437780d901d2001c28480b900621c5403382c9215228fc51b8faf1f1e42b478d8a1f0012001406a91c9039e04040838439043306f41284215800e1c54377810d017200c42d685fa821b142401d81d724c9036600380d903961b1c35e8f95264a1bbc01584cb0dae11542848715157e4c0c4ef8a2908d2268c931898681b31b5c22a871501b61bbc06c89a30f7245c206cc00701b603640748509017204342308f99218e10ec42c88a50e7d043600380db021a0cac10c410d800e142407480db01b227d410a8279020204140864279807600ac22a83a48433142408381d121d20b247bf4215887610e4083867109a9036600380e90a120b2c0eb80d9118e0cb4520868313a20404082810707de108408640db8b56036a0eec02b0b2e0c543dd8887239d065e23d8a38821f02e430140e9806226b400340db8062024605c85fa801700c44014007808e))) (q (q (ReplayFast.packedGroup 6 0x241c282d282ef0574003808b092e002437f804d14e609c413b87af04b2036c1358177066a0434290822314fe0e7a0aec15d000e002413882770f5e022c76085db18990576003808b0bc2174c004827104ee1ebc61d40e581b6002437f804d14e6195c00382190a5a03640ae408b8016036c00486ff009a29cc32b827104ee1ebc00380311cda039480d808a81cb036c004827104ee1ebc00380311cda12ec0728a7f1cfe39dc2eb8c2081cb036c00486ff009a29cc32b827104ee1ebc0188e6d097614b4282800701ca19943b8854513ea1184827819b0566079c1c284410695039606d80090dfe0134539865704e209dc3d780311cda12ec29680071cfe19b4072819b831a3082072d01d05660e14281408b800e00c43d880538cd639fa004c0db000e002410c82e90116014c0cd80f301ca10ec119844881cb036c079800700620e0401992cb042608cc06d80e501dd08ce3368191058e2fca109c1ed0cda064461c419b800e00c400482e90702014c01992cb00d2022c02388030432036c29385050e2a066c08080e7203a19b40c8854b25b227d44fc89f713fe027c0508461209e25ec51589a507a208cc1df83bb061a054c10982c725fe0da48c1834b070716c48b642139962084c6b24233800e064433680db0a0a108421d823303a62fcc15983e5218d066e003800905d2014c034808b008e086407a819b0cda0e0c21d844705b90e0e0cd81911f39066e0de875c80a7022c174800900a608640d481ad0892036c003819b01ca28d20cdc21902c706b435d4053804e022c00482e9070200c4023821901b614840038163033619b42248383074a09440e084ff038a0544018880301b614144be896507fe03d415f805287ff01841528088874b001c00482e90116066c33680270062200c98f81ec8337058c01888030432036c29080070336042c224838317a2001c0b180db0a4200c4401819b02160e040e084ff038a3a321a5c0db0a0a1c5437787bd218e1d9c45e88c7057e0d2a1c1c18d0bc907162ca932083372e547768b3e82c700c440180db0a0a04040b1819b0a95058e0808031100607144be896502c5071601888030202036c0138505000e07142a4819b93ee44dc0b1c2a5010d022e018880301b614140038163004e06cc0cd81010116258c4b4897b13fe152c2a481c58ba617840a8419b82c606cc1748007033619b408581c5167d066e0b1800905d206cc0138219000e0c440cd83af02ae06342e28503251e0aca0cdc71512ee3ed47b4416380120ba41c08031008e200c10c80db0a0a001c01992cb02c60acc188819b07060e940f3838523e50e963368191035e2f421c1c101203a19b40c881af0a96054c4bd89f8833701a40188803000e066c80e809f0cda3f54749419b86221ef403480db0a0a1c541518ff306ca07e418480f513720afc81b829282c7001c018800905d20e0401992cb0e2a06340cd81a902c63c6a0e4cd330a862d620cdc1c90012001c02382e900d20e04019818d25b213cc0cd901d006202a439383831656150c61041c98012001c1748381006207221c1c2f70f5d07260c68033259630e20b1c31702c615ec0a9419b831a19b40d78a9b17a2008c0cd81c88703001c24b86d70062200c10c80db0a0a1c542c9821513be2704815904f13ee28b42a285491e321cc43368101110a0a741c08c8324fe11241dd83bf04a20d7c18681ed1af2079a1c0c3810062200c003849701b6141410a89c113ee151433687150dae40ac5168fdf0e610e06003925d04290ba6018880301b6141400386650702125c1744381806200244018219000e0e0431a86910c72073423986e71e5a1654643438181b60024293868d0702011c018838322da0acc2d883a500d200cc21e86c30dbe008c3d7813b03363f5a1d2c00700120e041c182b3031a036c01888030a4213fc990859518490e0e06d85270d1a086449a892f1246199401880471006148400386ef0f7a0e0c37383a509fe11d400883ff118e4a3c73785cd1d390ffe018880301b614140f689fd01ea107408083250a9626a482389f8874b1b9c018843c870b41c406d43838f7a1bbc06d8505000e1c5436a88430b2a0c548288a43149211848278a2f0ece0c2414787308703002406d8521000e00c4111863514fe13e41c082b3031a00cc9658c3a8703002406d852704461dc42908a7f0c6a13e40188047000e1bbc1c0923d0656253c78d4381801240740348031008e036c28280070e2a079c07a86ef057e1d9c51c87bd00664b2c23b8b030da62882111c0311006001c73684970446001c01888e90b2a3a3a160c0310c6a1a4431c88e91f4e06b4644421981b6149c00380310f62086480d869b0c6e088c4438e811d32125c4744223800e00c477c8e6d092e4c8210cc0070cd61ec406d852700622c3473f8497044608641608381093225d21c0c0070f6219ac87f82b285831b9c16083058f7e1b4210cc0070cd61ec40188e7f092e036c44382191db218ec4748e92858325d44f188eb10f6219437386d0844719ac242838284332c3442388871dae3b6443288b3116a45b437e88230f8a21e443b88271db61b4446186df0f9610d492480f3082d002606d8007006200243d8866b01b239fc0ae852d0cae0e0a0aec0070cd61ec406d80310c46183c25d8e931df2221c4598ed881b3) (ReplayFast.packedGroup 6 0x2bc35e8247070903be3cc82ab06fa03bc19d84ef024e0eb4217433b81de0df438d82ab0f320b141e8833b085e1d4c458893f0cba0f941d6c2ff075a02ba1f2c12305f219c4213843486771c6c3cc82c505560dcc077833b06fa13dc1fd812305f20f9433884271ad6238c21ac68d1ac90fee17f844503aa19c40838b4316d6088c3b840ef86760df438d82ab0f320dcc162828505020bbc17680ef0172211c3e583fb086a041c8d18f5b20ae164476543fb86e6211c27785952346109c72b40ef85de1e640bb82ed05de1c6c155879906e603bc21a433b86fa1c6c3cc88bd11821bdc3c4917f05de0bb41fd846d067603be08380ee867713bc19d43fb8172194413486a30a310df638d82ab0f320dcc16283fb05de0bb41be8105086a22f446086f722fe11b405c86510d36406c458842e88db2ee44818b8a886b0bb417787990e360a141408b8b08da1a5418787850f062ee45d18a91121614cc5df8b9710ce207c21a446d85de0a1414080b9108e1f2c5df4459a0ae02e21bec51906f910d63a586d086fb1c6c3cc837d07ff41843c3437d8e360aac3cc837308561b64014845507f60bbc033828505020df43e580b9112a16042bf8495098e31e4232437d87f61c6c155879906e60bbc1be88470172129c2c0437d87fe238c38d8799055610ac1fd82ed06e610d40e782b30416068c0cc83b507760c34442837d088f129c8d0437d8db200a422a859506fa1f9482d8f12886b0acc0eb8cf48857139c7f28752881f0bb48ac43ff87f60bb4177871b05561e641b982850502219c42083ff081e0814330865304a5103e1b988730ea23f942cb8ec487ff040c2138b8c87f71c6c155879906e60b141fd83a303aa0ffc207878d0f161af437b8751108221cc65a84238cc20812207c42703aa0b143cc871b0a0a0f9422c86f712a21e244e788bd08070d9c1f643ff884e07541628067050a0a0443387cb0dee22543c4878b117a14141b3915687f71c6c155879906e60b140338285050204141e8850507ca1bdc3c483fb1b4a207c3e580b9112a32fc4b783ff15a22a4c36843ff8e361e6433884451ace24245698da70da21d2c7f284cd1af50fee42380b907f60be4222867116d50fee6b3890b1b3d0f96142828110ce21046d243d1a0c21e2a1d2c5190f150e8e095844505fd0e1619d878a8703447405c43738dc244d21a5ce6905da36aa19dc0370b050c8e0eb82b2861f0c3c17782f117850c3e5b882fd1b510ba614282810f96211c5e282ef1b550b0621783a3015d09be2a985650e6d09a605c91a3203613ba119c87f26ad088e330865f0f19069647682b283370814159417789de05762c180370afd043638d837110f221fc49f875081e70d8c1b68e3c81cb1c8449840b599123a3c0a08c2a8013001c004804d2095025e00b800f015a08dc058409383ae0b14655400980120cec4c68334810f1a6c05c400981ca0cdc3de8269000e37242cc800900760c9438b806701e626244c28fdb206e25444b28a2f1f7a296c81689c306160c341af808702ba02d404b81bd01260234083818b01960a3c58e409780120c9413480071b92039419b80f31312259481b902d130a3ef44e1830d0f7a0c2c1af8087016a00442cc8717145e3f6c52d815d2042280c4a88067007604340838439255e0ee418a8225012e22941f39193031a19ac8df410d86be019c38b83370f7a0c9413b8271000e032c066828f0a0a066c3da878d07f6135c086408784de09d413884d1020a04bc15282bb010e2d4c0d4837309fd02d60728337064a09a40038dc901e626147de89c3131240dc8168fdb14b640844cd8a2f00ce1c5c2cc803b02ba02d40de8107062a0894324866d07cd02d61928269000e37242cc80e5066e1c5c0798989145e26147de8fdb14b640dc816815d0f7a0c2c1af89c3061a2544033803b04b209dc13a827102ee041c099834701961414147819b0f6a1e3405a8b48833710ec1dc8885250222920bbc7bd06160d7c4e1830d08724abc1dc829d110a3c0439984c70f1d043645e810c82bb1ef4185835f13860c340e781d1087206f420d92af077222f414e8885021b2074353872e81e7166401d800702e205b40e781d101e640dc4b2902d087204340de824f031a02e2086c27504e21344082812f054a44ac04340f38f7a09d413889b914ae0c2c1af83650872106c45e88d9102e211405c824f04a604bc0de40e584d2001c6e480db8b3248ec045d0bf1311002613480070df609dc1388723001205e428f878b0f221ed41a088d880632204824817080171344265878e801309a400386fb0e46187430b8dc90a3e16ec4188790800f001c06d8009009a1bfc539865702ee002c13580310a5a043427e83368063002402686ff001605dc06d8a730cae039413882770f5e001c045849702ba0b0434682590a42088c53f80690066407401180f50b12078c09d400b82ee0394004827104ee1ebc003808b092e0574160800b01b61bfc0268a730cae096401882630336148411180ed01e60b4c53f8033004616242dd81a504330c9c66141a5864e069431488cf0f8a20d470f893307aa37820d2c1a504270d9c6eb419b8d1a14b425d8df106462e5c11f8cdf02b630aa0bbc15d0cca022c00580db0a0a1c5415986ef02ee0afc3b38a3f146e37742a5819b05ca0c3a0cdc2b302ee)) (q (ReplayFast.packedGroup 6 0xb1c685807d16e1088e08e82fd059636a20a2c0ef11860b1c6bf40f3884e10940de40ef858e230c06e8007050209c40778da90ad6159c2aa8da304de03cc8d09195068a0cb46ab40f38ba6365a077c8c301ba001c17782ed05e22f0c733842701de2c242a98eb701e602fc67c40f38476325c62a81411d9103be46180dd098e03cc17682f11cce3b6c48482ef01dd03ce46180dd05e20bb47338edb12123b8c84e84c70a0a1da451b8a2b1bd61fbc6e88ec9028a3152077cee3000e160424a84a7093e1b5c93191bd1e1d037613880ef11860b1c06e80f304460ba430c861b04660bb417882e526ca109c0f78cf9078e0dd4721423381de230c16380dd01e6088c1748285050209c46d48be50e8e4d946d68909120e368c6d580b90ca21954436828e844703cc16080ef01ba0b1c461828504e20c3c6858da91afe2f9417e822326ca08cc5b8430f81e60b0407788c304e20bbc17682f117864d9474d8d4b084e109403e91a285d30a1417483f3075a0c3c01b826f0a860d2a174c2e9075a0c3c29d834b9db60bc46d142e985d20bbc1788bc30a6a3a6a174cda91afe0bf429a8b7084df35dc1788e8281e70b0407780dd058e230c47680f304de126c478862310e61d5c3708fe505d21414296876922da17bc51c85990cd6125c4238591140e179a174c0ef01e609bc4788873058210bc06e828509361d5c7f2862711da0a0c1478737096a0acc10585ee858303bc1428283050209c415882f305d6088a137c0ef11da037416386610ca61974137828f81de0b0406e40f381de23b406e80f30cc2197414782c185e20bf407d8323069d0a3e079865d0cc2037422c80ef11da0b1c137c26f05ca40ba137cd9f1966361c338909b0a120462079c0dd08b203bc580849b11e21844311887301e609bc17782ed05d61a543a88fe509f60fec1dd81bd0ce2109c72f426f81de03741638d5d1b3e369c1b18671121211146b340f381de23c443d849b11da0bc43a1894d0dfa1b4206ec0ef0f4e037405c80f3055609bc32988f1051e1844217869f16120b941d1426f81ba03bc13780f30556037405c87a701de0b1c46182850502083c17487cb108e04046a68e9d069608ce03e8427234503ce06e87a701de230c212836301e60bbc17682eb05ca2c242178233054202bc1478e2f10f220ea147c65315ad08ce1d882331a2d03ce1b180dd01de0b1c461822305e60be42268685048e4a241508cfd1602342a06ec7a701de0b1c46180dd05da36a406e82f905e60bb43d380ef058e03cc222817716020b04330865d01f6040c0ea8b4282ef0d9c6ae40f381ba0be417982ed0f4e03bc163836301e633f4150817681bb03bc46180dd051e10941b18e6301e638a2147c0dd0f4e03bc4618edb01de0b1c3d380dd05560e14172851b01de0b1c3d380dd05560e1414784ef00ca139c01484c7072e12541cc849b06e61b6423289df1f6a19121ccc0ef058e1e9c06e82ab070a0b9417786610cb20e641298427199e4d740e9801703010e166b2842707450a3e15587a701de0b1c461842f07a2227c47886610cba15fc08e82ef0256075465840dd81de0e1406e887f1602186c1ba40dd870a0d7c14782ab0f4e03bc16388c30e320c3c08082ff05ca0b04032829b135641cc8158a4107a2131c273802907f2119423484950ba6160406e8fe087f31a9c3b243d1861e04043d3815c858313bc1604385870a03bc46187a706ce390a1c2c28f05561e9c07783850cc20f44213840f07450f4607787a7051e0aac1c28661058e0d9c6ac8cc905de2e0410f840e8733007400c82ef05ca03da1c2c49b11e210ac1b9887306fa24242cb8ec686fb0d9c715428f8f4e03bc21283631c56109446191d71602399a111c363084a0b1c4618d6b1ab203ce8eb8b0081df0a14141828104e21c6c3cc80ef05a203cc08e851d1e9a1e343c580fb0d7a088c102887f10e61d4415882f3084a0d8c71540f38f3203bc16880f305560df422281c90ce21c6c1b98d9f1a8a0a3c71e8399062a37321bec0f305561e6407782d105fe0464156c671084e397c0e4c0b90d4a182c35140f381de0b443cc842506fa03cc15682a101320bd43a6810d0d2a0fe472f410d81720eb482b852b0f1903ce07782d10f320bcc17c80f306c62d645c382a1021903ce17c82f306c603bc168879901e614ec2a181c90542043471a80371c610436034810d034606740bd80f4839334fc01b81c881e703bc168837d089a0be41c2879901e50e1612083ad0a5603ea1bec42501de0b443cc871b06fa0bcc3a986bd0a521e2a1bec2d10f320ab4150809905ea2e2c19dce490a6a14a472842ad855a044c17f40ef8f321c6c077842506c60cec1c282ef05da0bac04c82a107a20fec1be8e2a87f70d8c212828505063d6c1fc8e5f01720eb425a849723ae389a1fcc53b0a8639441f2c0371c890f462128b8a875b406c05c438581de1e641b182c506da357219dc0ef084a0b1419d82f9024e0bbc17a82a119fd0cee0778363084a0b14033833b05da0bac1c284ef0542013c1d8829103ae22f47c789cb07d90e1638d879906c61094217875306fa345c15080af0c7e0fe443985190c850df6217887906e2184c1fc433b81de0d8c21282c506760db46ac433b81de0d8c1628799089a0bcc19d82a119fa04340ce81b318bd0cee38d84ef0ea6) (ReplayFast.packedGroup 6 0xa9c1a58d08870b0374077807700f6066c028822304e21164152836f9a06341c68282fd0a762d32138c37f04e213441b742718f4204ac2bf819d04e2222c1538d0886ff048c057436f9a0235ec15282fd015d088e028819b00ee037438b82270446131c31e828f11160c3e68482e990e622e2147c1a9037a01940139306844f0a8c147422380a2066c03d80771a0634041118cff05f20bec1238b4d0a6a15fa111c0ef01ba109407984d1033b1e841d1414590fe0512028c0dd01de0b4485c8051033603744d5902b033a0a9407980dd00f60bbc1768077015e0bc40f0845904a9081e8d2820483c3131c27486d70056119423484950b2602e42c0419d935e259c02880ef05a2019c3c1877f05e20bb4177819b00f607840ce865304a206a4079802701020224082836e833b01dc11189af12ce019c1028207049606741ba420781ba081c12581a901e64e0c01387bf0112134c1b386e715821b42103c425040d088e212822283c3014421282f105da01dc33081e1040a088e43f8873040f0ba41dd41e1839e3e3c4e580ef0f061dfc178819b00f601dc46e836723be0c9c0f083751a35014607782d100ce037438b82ed05de01dc45e820700a22d4414a80bf1f1e272c201420781de1e0c17882ed05de066c03d807701ba0a8c15281bd015e05ec10382550aca123a103c45904bd066e03d807701de0374213822305de0bb417882d1061e013c151819b0392097a0cdc1d5084e01dc1a7837d0336333c5a2822717b1066e3308201040e189c0cd404f83aa013c1008c9a861f0a940818b508447109c03b80ef01ba088c67f833b0f420bfc152830e867719c40e48d648447109c03d8077117a03bc06e82f905f60cec1118c570f161c4c1528065169a0a540818f8f01f6272c0e7840284470cec06e82fb05020be403d807701de0df42bf858104460b0428084b10cde0a94682422386fa185c3308501044619bc258433b85f20bec226828100ee0d3c19d837da4da02e21a7c4ed038602ba19dcb6d1b3e089c5fa407b80ee03bc3bb878500f60cec17f834f088a0a0428c434f81de01ec3c2807701ba222c15183631a1233f443988b90c260dc219dc07b01de1e143bb807701ba0c3c1528d06861f049c09182818ce207246cf410d89a2177203dc0ef058a14a203bc0ef01ba0bd417b82f300f601dc140810d05520b144458363061e14745c58e6506760d2e4399126861f097c2bf85f50b010a0603d82eb05e60bdc6b3410d80ee01ec17982f705ea03bc162810d0d2a0a0428e8e5f0a860f92140c2f505d60b1410f806501ba1c5c03b807b05e60bdc14e80ef045a097c24a857f05820a042728f250fae277a160c6230e46081437b878a85030b1411680dd05ea0bdc179807b00ee097c140857e821b0bd417582c5043e037403b807b05e60bdc0778873040a1bdc086878b045a1c8c12f857f0c760a0212fcb8b1ca214ec72f410d8a3a148c268825f1c9101de03d810d00ed09c64399284821b0bac17982f701de14a41628d6680ef037438b807b05d60bcc17a829d117a04340339231058a26ac7c78ac91ac22d7c4e580bf01760fb465283630552040c11d8c6b00ee0032086c2eb05ea0434034840a821b01ec17582f305ee03bc06e827109a204347244271961208b403d82f305ee037424f84d31c9101ee17582f705ea0a7407780dd084e1094154871700ca01ec16283c507960a644d5902b13c209c405c852901f608b40f3849508b63c94830878b0e46127c2688a7f0ed637c2138c42500f60f1421382f305ee0bd413883b304a909c613883a104a909c671e89091c81087e330865d01f501ee06e84250e2e0a741548065052a3ed451482eb05ee0bd45b6821f00f6369c1388909040a194c6cf407b853a22141d9873300f631b2138c0ef043e03742128717053a0aa403282951f6a28a462e82f705d62b4c17a8da7110e241c3df86e71b4a18bc412909b1aaa32cc1e18d5d0467068c1ba421f85d60bdc43f817681df0374077821f05ea0bdc175827104662c04163817684e3087c17582f305ee0b1c6b3421f81de0374003821f04e20b04330865d061e0b2c08e80fa861f0c3c17c82fb213632ca187cd67194a358417e80fb017e2d7a160c271043e03bc58082c702ee0bec1b38d58851f0a940de4271843e03bc06e80070842109c095827104662c0416382a506ce33f2119c427084223b430c86610ca6197432c825101f60b2c111890b12120c8c5a18cb7196a32bc9c1884f0b7e1232111c0fb16d632c405f8d84843f03bc17782ed0446109c21282330446109421380dd01de0bbc17682f1043e07041478b0105810ba62138d1b1a920f1c4848c9f04763512160c2a506ce346a147c2f105de001c30b86530cba15fc2c082818a02127a111c0dd01de0bbc17682f1043e0a94695421f84e22e2c1118281037a087c580837c843f19843298cd1043e397a140c88b1cca21cc31f88b8844709c46958c7f02f60a04580822306fe38aa140c6610ca61974668825103aa4632138c427084a03cc119c2230cc2194c1284223960223c40a2c873077503be46180ef028a0bbc17682eb05e23a6c5e18d4b1cce01f407980ae828b03bc46180dd000e088c1198145015e03cc13782cb1b520bec6b5426f80d23c42119c8c305ee0b1c6d44145828a037400388c30446)))) (q (q (q (ReplayFast.packedGroup 6 0x33e433582e303ae099c0e540bf809e03bc05f80c10a120b2c4768ead1b0e19ac171826502f108ce3df884f22a5089e159803b0361087e19387bb18e908661938ade83c70d9c71f41a38f7a2052060c0ef01823ab433580bf009e21c416281d71b0e078c67140c181de030433581a305663e5442280511dad068e05f80ef018219ac0eb8cf10cc2082c0d183671c79030683080bf01de013c43880c10f1608640f1c6610416189c0f14219843e418407780bf018221c40eb804f19e22adc29b853b19b62d2425684af025e02841138cf70e961b4410c832d0682330a10cc82b0431089e4428909120a1d446688cf50dca0d74028804d0519087e83080ef017e03043c5804f043e0a7c16d421f90e2075c0778f230752087c678820b0c26189427c421f9e460ea407780bf018221c40eb821f0c22184c31d8205041633dc4438905109e33d210fcf23075241843c580bf009e13e431181e3840a049e03d8178818321c40eb82c50e461dfc38d8cb31b3e198410585370c2635d427c8f22817f03bc02780c10f1a02fc2cc90611eba1e1c36582db04ee098c14f8021106a230442a8e1f065a21c208ec8c31db503be1d6845901bb193c05f80c19186142475b40bf809e1e346e4807b809a0b6a028d0611b92123c2cc8020809f01ec02884270246037415480f302f60304077804f084209541d6864f1b91014603d80dd055203bc09382c5009e014405f82fb05e20bf419d8d6b16be06f446080c102f604746b0853b1b9235940efc64f075904761c083851ac902fe08e8d6705de2e2c08381bd018202fc1c08254817f2e2c728825f017e0eb432a8cd0823b0bb4140844481bb01ec0938067058a037438b842511160a8c1b187a924621b5436b8fb5202a26fc514839321fa06bc263811c824f01ec034811301de0b44294840a80f703bc06e807b054a0b4402784d100a21c5c093810b03be3ed451490fd0e6611140f182f70a521e320f1c4d10132242447e8d471a7a01cc05c41df80ca1c5c9748299052a11141e283dd01320bdc73341598dae3174516902b112604ae24a8f28824f019406e82a5009e1344093802925c63172093c15901de037403d82a505a2013c028812702561e3449f803708ed056603280dd0e2e0a9402784d1004a02143eb895e82570bec17b82fd01320f4c5ae412781ba1c5c152804f09a2096a03dc04f020a037426880270e2e0b140ef404f81de14640274077851e0942027c0ef0f42014406e878d05da0bac027842505460ec2027c04f01de1e84028878d05d60bb403d807701ba04ac1d882a5024e0782095c05101de1e84027812b084e03743c682ed00f601dc0ac89ab217105662b287170f1a0afc263902b03c20a941478254825703bc02880770f421e3406e871705d60bb415f804f00f6131c2c0812b09d20a941d89231084e10944d58fb5051e28a4398815906be411c355819d028a0efa0cec30d061105661dd8145910a1cca095c04f0172037407784c700a201dc36b802b0b2611a4093d31d13bd01ee3d082ef0aae1e32027c0ef00a201dc06e807b05f20bd4093812b084e0a94027411d81ba222c2128717058a0a8c1b192311f6a26fc1c981a906fe0bcc1758d59227e35a203dc07b01de1462060c2a9015d01ee077805100ee1e8406e878d03c615f417682eb017201ec05780f30c720ec415181bd03aa1a7c0c8865517b101ee077805100ee037438b8495054a48c44d5902b1e4a127a03bc7a105a214743c6405180f6014415f819d0c1618443098205043e01dc34782c5023a03ec0ac82b280ef067410f86390182051403b80dd09a20a946318d3702822f9a10fc0c1028a014403d807701de037410f84d10bba0bf41528d3516a614ec69c421f83c60b1408e419d8182051402882bf00f601dc07780dd058a0a940ce811901f6087c11384d11a6a2d4c29d80871a71089e3d081e304820bfa0f1c7a10afd067606e8145054a014416280c100f601dc077842706fa067433887a1023a15fa0cecd391a52134417c82fb0afd03060a28051057e01ec03b80ef01ba0304213819d0ce2072411384ff03c60bec1528d28844f03740a2819d0182072433880770c7a0a940d68c64833b03040a28051057e01ec07780dd0f420b141528065045a078c24a819d09ca088e0d68f5083c7185c160419d81ba0514280805100f60b140cdc49f045903060a28051057e01dc07780dd03360304308862310fe21cc27f819d054a222c1b18d1c8337014416281188183066c111814500a20afc03d807701de037406082ff0f421dd43b78433057e0b1407d822d03ce087c07c846b040a007c36883490f7d03060a28051057e01ec03b80dd088a222c1538d4116b6030407d81e306c60dc468e422380a20b14023419b898e051406e88850e2e0a9403287330fae28a20a2c051057e01ec03b80dd058a01a408980fb01f2087c0078f7b02f602b407981990c7a05640de82270472222c1748d2e80a301ec03b80ef01ba066c028822304e20d2c091817b061e11641b782a3088a051417f82510eea1dbc3308205050a08cc1dd42858c7622cc3df828515162d7c5b586d112161fb45b742858f7e0a14141838515a2361436885390dce35cc25a8178870b19ac0bc430f89da067444582a3061d0d2e06e80ef00ee01ec0cd8051044609c41c2819d1116) (ReplayFast.packedGroup 6 0x16ac1968345006237a429b8dee816b125c0c68c1c80ab013c0058023011a418402a848f091649e401c859903ae01ec92a8097864e1eec6ca407b865a05c49a7898480ab01ec24a80551182013c0058023011a1c6c8308329016a02fc04b88450396075c1a08df715b232f436886610f82081205fc3291182013c0058023011a418401080510b323e5482981d706821f046fb8423197902d624a90611082025c43280210396294c79140978652230474e8af51be61b441a0887b22ce16dc102407b892a0154370855d1fc90156027800b0046023402a88bd00f61b847f286c10566418419387bb06ce23bc91789b90b321f3424984c9107a404c026924080f7013c0058023011a418438d8055117a1e4403d82130da101ee1598327009e002c011808d0f7e01ec0bc8dc900a2211c4168df280f7013c0058023011a418438d8055117a01ec3c840558566075c027800b0046023438d9061012e1e4457b82bf013a015204bc2b303ae1de404b8a450dc102761b3821e812f0acc38d9061064e025c82986d110622b6204bc82b058a3542046c00704221cda011c00b009e008c00387b311860b2c13b86db0dea0b8c6bf8acb0cba23b424d86d10f8a23c2011c023001641843bb81771182210474e870b10ca219c0e58357065a37da036c7bb1819008e282800b00461ddc3bd806d1182089a036c2c51afd01563df821d0da21c143da40238016013c00387b311860b2c37082770dea0b8c6bf8acb0cba23b424d8304801702fc011800b0ce219ac03690b700aa023429e854315e23a1c5cb8097000e230c07e8e9b230a1974476849b04ce3d1204bc52510e2075c66f823d0416427c7248627109e240c1028e9a811b01b405f80551cda3be40468a8f06da0d8c7184055817e025c011800b00da39b42a18b97009e3a3c2cb847300aa3e9a04bc023001601b42a0853d172202340368023001602fc85b8e730cd619c4292887103ae461c11e820b1c8a180c2fd862712061a84741408d80da008c005853d0a82230c39c8e8303ae0692036c023001619ac33880bf00da001c44a8037012e023404e88b5016a15042688533058a06f46468afd1d4205244b540b5817e008c005809d0cd63c8c2cb8e8e813b00dc03680070046002c3358671017e023c743853b10e22e5c0eb8cdf046e02d204bc0070cd619c448489051116221c0478e491d2e110c2fb884f10e22da40b08c2a811f1344531408d9d6a14cc74c406d80da1c6c28482cb05ca00dc6c3406d8046002c3358671017e013c04680371d0e1424162853b10e235ec5cb81d719be08f4036909e811b00dc011800b0a6615045d1804f00ba04bc011800b0cd619c405f808d056a1d4c35e81cb03ae338c11e80971ed617dc539408d8046002c338804f084a3944225823d06aa338c6fe81d70fa901b603d805080ab00bc0974023804602e402a869b0c6e18e430881c9017e0b14036808d011e241c47e80c101ba041405791a3013a0a7438b8887092a48c480a89ab09961b5c815900708c903761628611009e2db45df8bc305b61a8462b8265092503060e480b901b200dc04e810516da1e145e1409da3463e9c26584971cd9023e74c8bc10a6a14fc75a80371d01023611f8a25058a023402782db04c6023c6738be10282316a047c8fd120e075c1e681831c3e1a8470d406d817e072405c80550d3618e431b802300da31fc72a8141183102366368d9302822fd2036c24900da0e6c057810d085d01b61b38e3718fa050460840238172015434d86130c22013c21282c506c60dc46ae80231c550156329865101b900b61b184250c22184c31b83710cce2224716400b80161094162804f1b3e397c011c2db04e6112a005c2c5009e02fc060827104b6002c15a8ead1d26367c29a84cb05b62ee4019861504ca023c011400b817e3a4c02780c104e2002c036801d002e0b1412d802d000e132c7568d9f01ca0b6c8308dc900a2128c79182631dae215442387bf106a238c2d8843e805b002c05f804f018209c4217820f1162227c00b8ead0a121c6c8308dc900a21e1c32c8ed7108e11fa005c02d009e02fc060827104b602c4007803300aa002c10785971d81015605f8e92805b013c05f80c104e206f40838bb902660274046804f050e00b405680b100aa047c02e80f308a203947274271820a2ee4097805500ba3ab4072c50924ed01667f2812f00b2017423a40c18182230476d827905a1030602780c105960b846cf40c1809e0b043c28edb05b6098c1388e14817f02fc1c080c101ca0a14168c78505810a1607280bf07023b6c14282c1858a367a142c0bf0702039446082711c2a013c077427187c60f6c6788e3d0cbe14bc159425b84b20b1416d8ad08427096416d41778a0a089a072c0c10cd602fc072865d10e21e14109852f058a05da109c1d70f0a0b1465940e5858a19ac060821301ca36a446088fb11fe1bdc6d38da50f1218ec323884e8427030433580bf0702096c46082710cbe00dc43881790b5614bc0268281064e084a140c33d10ae1802138c25b11fe23ec48188c10cd6013c15981d719a233dc67a885708960e7466583db0fe2330a12dc0c1017e19ac338804f0a4a00dc4388e8303ae150c67c8bc30a5e08f47218e670786387c077c26305b5030605f83810976013c46182cb0a5a197432f811d1b52)) (q (ReplayFast.packedGroup 6 0x18dc77b406d918621144768ee080ab002c0188047009e1414046822d0cd600842cc923d22da23b48a4811d06ae07248bd40318062001c036403180aa0304018800b008e14a4028809280db015406080310cd6013c476806d01263b74770803707021ecc74282770512125c56d406d80aa23b401880b50cd6002c02780fd0f6601b408e8eb71156149c34d40fd80161bd4385870f228e047475b84290cae0eb2036c05511da02d4370866b0016013c3f987b30d8e1b2c08e914703be1d3a02ac0c1006202d40058047009e0acc3df916d205e01b491e869b075a18dc02a80fd254a00844118f290f6610a207ec047000e1ed429480511d65030605a800b107e21143df902f00da072434d83ad0c7218dc7b292a50da61b9c0038717092e05642658069203a0b9a036c00b205e02d437e80310cd6013c0368529000e0b1c03d87b304ee0b746d18ad1018101ee0038b0d01820472036c00b205e1bf401880b50cd6013c1168eb115f21254036807b0183126c7a24031816a002c023866b009e230c46085291e5201448178495006223e40608af900da01ec10e40c18f7e1a6c31b8eb500aa1ed495240319d5e2bfc1d6821d1d1200c475940b58016011c42380b5118614a402885951d4502d6423800b008e02d4159923d018200dc0108eb90ed60c9c6ff40c1801640bc8b686fd108e19ac0278f2901820374411932902390376003804f161e3b7476b882909361ecc38286d08183001c005822d108e013c1c0869b0c2223c421487b30e1602fe2ca8eca816b211c335800b009e21940498529006e23b47428ee11dba125c3d9838104ee0a2456d40938cd63abc04b8eb880f71ed473f80371d5901b633580370e1a3ab202ac7bf0dba21347b24023817219f2005c055056600ec060806d009e002c046805505661bf401186cb0f6e1e4481282db04ca0a7c06e81788047013c005808d00aa1bf4011835100f6122c829870d0f6a1c6a03dc067058a013c005808d00aa0acc37e802306a216642d585b50cd60eb412d86d10e361dcc3da8d850e1a35cc0c6853923c101b6027800b011a0154159803b03ae1bf40118351117a1dbc19382c506ce0fc410f89cd0f7e3f748298599246d015602a85090859015616288c10046002c83080551f2a21c48b385b70cd621141d6806d1b463b743bd805080db1de43bb80511b410156162800b03ae0cb402a877900da0d046504055865a0b14460800b004601ec02a877b0682355a03dc1d7118202e41d680b50b3a193c6774055a0c20b14460800b009e01543c88d8d1b461c6c29b87b50e1a35da02ac32d1182008c005804f05b6443413b82651c321ed402887471c46241471240238016013c0118055042200dc830807b0ef2024c05c81cb017e2304196910d1c3214cc70040bf8126013c093807a8127013c03d82130016008c018805504221c6c830870d01260acc05f923d008212d47e1832706ce0c2c4dd898b031a0f5a05fc093009e002c02a8211004600c403d8213043a211c15981d70cd61de401b8021017e33cc76785b50a5e078a06ec2130e360b6c13a826521460d9c2b940bf816a07240eb800b0e1a013c10880b11576339410e8535169601740978249048a12d4669842507920f3c3dd82b5245e13d491e40b58caa1a6c309820a81633ae467d8535047e2f12049c04f00160154108807b0ef20afc01b870d004600c446088450126075c01d845b065a167452b8a59004225444c58eb91e7a14d40654093806e3e540288eb90a6a2f1402e812f096a441203dc04f0016008c018805504221c6c83080370f22024c335807b012e096c05882050cb2198431681d70b3a33aa058c84510f61b443708fe510ca16447f740978ca61a6c308820480f7024c027800b00aa0844830802300621c6c01b87910566238c0eb807b0d36184c10582c5195a2ab42ca821c80f719ac027800b04221c6c3c8807b11c614bc16283671ab5024e027800b00aa0844830802300621c6c01b8791092a02e40e588951e46075c266807b04021984105852f00da06640d080bf016202ac15a8a1d047a10941b285331c5101ee16281d7012614cc658406d8cc2081a02ac04f0016008c04b88c100f601543d982cb04f209dc38582e31b5635dc422853d01690156027800b004600c404b807b118201b483087770ef6037402a81ca81bb037426681cc81bb1b8c24b82c51aed015604b90610016008c027803100da230403d80dd14e600ec02a40dd8ef61ddc282800f002e00e40208f95255a075c50e82c5015a02c465c8585046d01ee005804f011a418403d4097809e002c01180310dfa0acc0bb808d091649542cc8096818314140d840bf8566003c0bc866b247a164c0c685e91fda05a2036c04f0016008c01886bd0e0a1b847f287b3058a02fc036800f02f2123c2cb84970ef635c2036c0bf0566075c011804f001600c47f284cd0dc21d1435e806d091e468400b80410b2e19ac24b80ad19b239d4099823e80db02fc159804f0016008c01886e10a0a01b205fc04f0016008c0188fe5058a1c143d986bd118201ec3bb877b1aee14f424b80b58172368a03dc48f091649e401c80558b32075c03d403189a2132c3da803309461c1423a40238016013c011808d20c201543da827705121c3438290eb091e122c93c8475007216640eb80b50172) (ReplayFast.packedGroup 6 0x29b453d891080db00b416588c300620acc02a8d31139d015619383ee808b13bc24f86e2805b002c28d802c807f002c28d4031801613bc2138425234500b6016822d0062073c01682c7118601a40058f0309de1c6401f82b5234602b42138367092a0fb404a89cd0d4e40ac79f84a6807f1254461800b1e0610941b1899d07da1a9c4e689cf094e40ac81b8f3f262a3c22018c06900163c0c027920b008a03ea016c00b1e0613bc37b871b0f2e14747ae81150ca602e4882802d04d20ad41a7869e805b002c27781150172013c21280310d3e113c0164031817201a47818f0b031a164c6098241048e4ae4055400b8062002c2f78055007e00c4005806d0396079c2d686ff067e060a036c00b008e00c405c804f065a0d0403680071dd614a479485a700a2452c03d406d86820cb4005804700aa230401880b9009e024c38d90611dd614a479485a700a212b4257806d0fce112c04b820510f61b44372828d05ae412a04bce191c46210448288ad1c49024e46080310172013c4768e191c3e1ecc108870b1bce388c29e89051bee1d1c7124055807e00c405c800b009e0a2402a80070f6a011c77588710a523ca42d3832d00a23c8c265807b06aa427c219901d04be03cc12a407b9182387c70a8e1b040a24144398e1c80ab0a24018800b008e015441f885f06ae01ec294805080f7230401f80310016013c3d986ef11da387c19685ad07ed015614488c1006202e4027805500da1ecc476909d1ccd01b601880b900163bac43885a7065a0d04460806d1c3237944858e2280db0814439887b254a210470b8de31212388202ac289118200fc018800b08860d641aa80551dd621c41b185a7065a01b4102887310fe1c0c4208dd880db0d8c1b68dda80ab2304018804f0f6623b470f8ee1065a20242d68ed4807f00c405c800b009e19c401f807b05121ed402a844f06ba0d542f7806d10821b84456896080e71b843df914280db0ca470b4055801601b4027803f00f60a243da80550ce2109c01880b900e501ee02a803f0ce2109c01880b90016013c228806d045a452c039c0470bde3bac02888c10b4e398473182051082142a036c055001614a202ac03f0ce2109c01880b90016013c46187b30512114473188ed0bdd00fe3388031017200fc0c58c4c807f19c421380310172013c04982ad0ce200c405c83551c2a0d7401880b9065216bc2fe40318016013c33580310a0a08b402a807b229600fc0e4805b831e313201fc04f001600c4282822d00aa452c0058055000e00fc15284d100f6013c018850500da08b43358159016202d404b8eeb04ba43fc039864f1d2e211c339403f80164074034807b00aa00c4282822d00b600fc38680bf01ee05ec0de818d05462fb205fc00b00621414116803f0e1a407403d866b03de02fc89180ae807f002c80e8069007e01540188505045a19ac02787b5096a071c01980bf0151016e005901d00d200fc02a800700621414116866b009e016c212872705721ed425a825704f6011c77581c70f1e112c32d84f30d36397a02dc00b203a00fc03d804f0062141402a822d0cd606f402d870d21fe0304282822d0e1a0634595824b0a6a07bc1d68c2a8183407412081c680b740740348007045a19ac3da84b51dd6071c019865b1ea60eb40d5403f80f6013c00580310a0a0154116866b04fa0a2c01f805b00ba1ed405a8069253a07bc05f80ab075a063431040bf847603cc11c8e5e816b0a9415d809789a210c203dc04f001600c4282805500da01ec0e4809710aa0aca03dc04f001600c4282805500da001c116933f09a20a9405887b50566211403d885508b23a5a058c4d10cd609fc38682bb1a7601cc6a24097801600c4282822d0e1a0a24335804f084e0724049c4511cbd01b600380930459015600580310a0a08b402a806d012700842cc8eea80db0154005866b016202d40368097017e3dec9b68ecf0cb2024a05fc59d1d9e196447985ba80db02d4036805501621de400580310a0a08b438684950cd602fc25a80470566015c91e806904524d5205fc0b500da015405887790eea1c6c7f282b3001600c4282866b064e02fc368882922d902fe00d801f1fd603fc07c81c9047d02d6036805501621de400580310a0a08b4386866b108e211410e935511c6005402b84b50ce61dac10c82b28163002c0188505045a01b438680550162211c422821d0f7e1bdc12c8835016a12d41598287067902d600a8845108e002c33582b3205e19cc57140b180aa1c6c018850500f61bdc3c8800b045a01b4386866b1dd60acc05880b5161e03045dd85351d2a1d0c3688327017d0306587805d01c612d46798fe507c61b4405fc82d1c2d02d6005902f0d3618443098637016a1b8489e40b58b2a0d9c1ba8e3881632c5c05f821c80f700c4282866b0016230476e81c91dd6193c34d83ad0c1a18e474e85bb193202c425c81950c9614440ed899713e501b602a871b006214141ff80550e3601b405a84590ca601ec34d86370902164476240b580da255a049c20510fe078a036c055108e211410e88e306ce01b203dc69b075a024a036c66b161a2b94344869a80ab002c01885050cd6013c461808d00aa01b437e916d205e02d447886110d360374423807a816b002c018804f0a0a023402a806d205e230c335811d1dc21a6c1d688470127))) (q (q (ReplayFast.packedGroup 6 0x27bc4f4895f131211a4044814107ad05de016800b06ce1474181822d137212543e68f2481af134c01480d708d224844ef416189a600a435c88851e4224845144149892a40ac792407b80f63c92099c2a50059049e24f81cc81632114058408b884a022c016411d91820ca4422881481170a8404589bf1f6a413c7b486b51795045601480fd89a611a2071c06500621912060c7bf10a24d6204ac593109d022e0d9838c809f164c79789e908cd010e8238c72806341a478b402d805a010c060402d801602540718f03022a022c027803101fa00b208ac4e90066279a07ec3271e061b5c0868446809f07cc33f404380620acc071804300621bdc46e808b0e421e4416b822d092a002c7818095005a0c9c07e86d70d2e043444e884f009e449438140fd8116038c11680f38016127a060c08b01c608b40058095008600c401680f30182127c193822d092a3c0c28a86d70d2e043405c884f0bfa02e407e85a2821b00ac11684950b2606348b681c708ce16640e7919913bd0306071800b0086145401884ed018103f60e188af0c8103ce01882b281c70d9c0058031005a024c03390b3135626bc82381f10e7a0376274911081af164c53c40c1a2da40bc2d886288167024c033891721650256045802d0016109444582a306c60c441c789bf1f6a413c04a838b18e63c0c0349206809f1bdc3e2804e812b1c5c15192308117010c0058518809f237441a4043806200b400587150086022c02782cb26d628fc2308faf012a141401b8f071e9e02cc2d5802d009e022c165936b0062010c38a8461012a14140058a3f1f5e3c1c01b8f4f11aa02ce36b80930566075c86683890c110256045802d009e0b2c9b58a391fba00c400580930566111c0eb818d2181013e005802d0062013c15980b30bdd022e021802d0062002c02782b3012a022c059c51b2496127c25487ad031a164c61d408b8062010c04a82b3005a002c02780b30a0a030402682e301ae1eb425487ff031a022a06bc1d70596230c6598da90cc246ac105408b80620acc0eb8093005a022c0b440c18166141401882b303ae024c02180950dda1a9c7e5923d091e125405fc18d0056164c9b08168816700c415981d70596024c4618769147e3ebc18f4095801602e442784a70b561802021c043012a28e48238aa6812b00b404a82c726d50256461800b0182146c28291d0808700b438a80d700860a748f482c70e11010e06b802d0016010c04a936b057e0b2c781826e812b14140168887118600c40058a3708c228ac53d8deb098e02544878847088d010e06b80bf118600c4016800b201e28fc51b8faf14563c1c6f584c7066602b40578093003a007c05980430379035e05f88c30062002c15980c10a0a146c04981d70c121a0c08091d1005a28fc51b8faf145602cc6f584c701590306358802d0e2a00c400584470b2a289c0608a49053a28bc8f440c1805a221c4619081108e289c26389dd012a29f448740bf805a1b5446180310016003c012803308aa165c16380bf0dda1ac40bc8a271486292423087cd0ed23c4c282848e817f0b1c016803308aa1b5438a80d726d5026e461936b201e0b2c39a40958016109c07991b8806300b4005803101e602541b380bf0e2a0b1c9029069013502fe38a86ef0066115436b90d52409026e8598293053a41e204ac031084a0ca4213802d00160d9c3de830b131a422c034851d0136296c785845b094d01562cb85950ad900c601882c5065200b4018809500aa1ee442088c1001602fc0eb83ef139a2784880881708b61bb42cc8519094e122a05fc02d0062025402a9351016b2104058887080ab0b2c02a40b1918202fa04ac0b1012a00c4460802d065202d49a880bf902e116c2cc862c816b1ef419488c105961bbc0cb806c81630d9c01887bd07d602e4016800b039e0754092824d035206f41b0888b17960c448498390812b00b400588450ab21b5c22a803106521ef404a82cb0dde1c5478a806c812b129c1b38871133e1664917407b892a1802018c36700610156443884111820254036403180aa00c2036c6ef26d500c6034800b1e060304460832907d100b600584ef005a2304018807b1e0601a41b3806d053a0ccc0078329269a3ef41f589cb039e43941f4406d81620d9c03d806900163c0c018802d118201b41638f0920e63e3c52089cb21ea141405f406d81620d9c03d806900163c0c018802d118213bc3cb851d022a199405c8845016a02ac0d4806d017e030615f8f10817f0fa41f6832d26ba3c2a036c7970e3613bc4e58755133229ec1c9806d110a199a05ac22d092a01a40078033257203e49b68593039e0afc2f383ed13a22832058c00b09de01ec78182b5015e06a4075802d06524d3487189b922ba2844991407b86ce01ea04bc4ef024a468a04ad1b5121d01ee0168329006200b446082c507d201564e69047266100c60058427024a00c2016c00b005a0b1402a8101024a109c0ea8093012a0acc1008327194a32ec131807a812b00b4049800b00aa04940ea842702020b14027845104e601ea049c03b056501ee005804f00ce0b6c1b386f3117a230c37b871b0f2e1e2202ac02d058a0c8c02a406d81721994536884712210156005806d0f2e1c6c37b8031005a13bc027851905661e1c3c5857d0afe22f410984a70cca015410e88470eaa) (ReplayFast.packedGroup 6 0x9ae5288fbd2401098e13183290f7a1bbc463935306521ef437788c70016228437081eb0d8e09ac18687f5107e4d4440a426b86521ef437788c7060e422c52d88150b8617444f28025004e00ac122847884d306448bd4265a662098e00581fa838706cc0e1425f804e040408d81ad010108f601380fb25be040408d81a1035a06448c9823d02a109763778f991f9e47320cdc51b0335096e28e80e305b2239407d85750f1909661af8298849b1b9c9894249914a1a642248fa91275091e26e800709c5091627480071eb507ee42587bf03f5090637b88d3106908fe24a8497153d08f6977897c811f131c047423b80d2482a11cc495092e45f2024c6fb009108de1008843039508a605c835b0c05080636c859704021f8404a8227825a290a10fc5052405086601582b31f2a21c424b859326da2114335838684271bc43cd86df0e21065e38d81968417129c8ca41418b6e0502103c08501060a740d483b481af1ee406b8ad51f310816081892c8403125477d849e83e7064433685ea83df10e40f48fc08063064401841eb8b32459a0f3c35f0775078e4538fe503aa1d5c28486ef0e320b2414e85770ecd01662ca8fe509021d5c17b82b500b204145d741df89ce3f9408e8757059222fc73841dd864a20520edc44920e9075638d87950901070e0d481ad0892046c6ea41b18b26090c2f684c7140610bc7da8f96832b164c2f682431412131c3e68143032906ae0c881aa814b229c15a80a48357112408d81e70d32094a0d2c51b045a125424f802b0286164c23384630dae131c7a49169041d012602482d504d5067615f8290832f13bc3a94183820a14241648ba51b1201742e441778dea459a0b0c3170b2e055a0a4c51b249504ce096921e823b1e5c38d84e7090100fe36c803e81fb018c01d8681011103ce26384d3163102ce38a91e8807f165c82e8142806306b40a9402d8daa009c2cb80fc8017002c059803e801700c401f800b005a02d626981dc806303cc05a800b007e00c418a80d71486413c0b090de81af221c36a87e30fba165441f8841156102d6079803f0016221c36a8031005a0c9c013831521be26ec82789f114863e943ee80b9107e180a058c59902d901ee2ca8a26801700fc018800b0e361e5c03d83670a3a08b406b809b09ce10ac2588481108e221408e89b9209e40dc4df8a43016a02c208ec367030600fa06bc367007e00c47c6803f001601ec28e822d092a26e43e68142816b0d9c01f802d05421c1a03dc36700161e5c38d803f006201ec8458fbd14b6272c06b8329220202d437681d70a32477a06bc00b0f2e00fc37b851905663d7416281d7117a087a058cf590fb500fe018803f064e035c0588367061626e47de90371396002c3cb871b005a418428c806d0f0e0afc45e83e9084a0194148829d06e5038e28e822c81af00fc018811d026502c601f8327006240f401640958a3249e2025d0610a32012a01fc367007d022e36b80d6807f022c01f407b81c601ea036d061074900fe016803f00c6002c0cb89b9211640dc5088a5b00da04cc38d879706e60a7486e406d807e0254165806c812b0acc19480b110e101ee38d8176807f00c401681a5029200fc370809500f60d9c84186c50d961b344d59047033a0f7a04ac1a50016052401f86e1098e00b401480310e361e5c1b3851d045a125404588ad06e60a740d589df08ca118c847809513560ca487d41ab8016069401f87970e36022c1b9829d005a01941b38fb5209e0a4415f93311e9900fe1b3803e83331b5c22a91730dde0aca0a4c00b034a00c41b3808b007e1b840cc88ad032a26ac03d90470d96448201fc02d00ca0a9438b803f053208b40a489aa834b002c01f819a8343155c2b4822c80db01b41594199805a002c04590830329065e99882b2832b1e5c547418380623e320bbc2c501160d9c0168063001601ec3cb803106120c54547837309ce0a7490c89ab0521058619482b2828307ac331407b806200b40a0808b00f5050637782b32106047681a920080f700b403d89df1f6a420a071d331012501ee03d80b3806200b418a83672446420a04dcfe509ce165425881cc80f7230c016800b0dc222b431580b3098e00a404d807b08c6025407185670e6d038e4768329118600c4016836721060b1c4d58f8f13c2272c08e881507d202e448040958f7e025204dc8c3005a1414071407b892a1cda018c02d00161aac35887b70f7a1eec03d86e1011622b40a089df006202cc014809508d2131c04d8666806300c424a807b0d621ad4016871b058e230c8419073148204843b640318282277c03d87bb011622b437087bd0f6e1ac4355802d00160584059871b093e230c841812100610586014809508cd0506045807b0f761ad4016800b1f6a050438d879706e60a7444741419f6a04ce841802c812b02547b240b38016139c016848101371e5c461862a8087010c4e6407b8d6200b4995807b005a002c04d851d0335026e1b387bd0d72009c059407b826601ec01684d30d6a1aac04d873081af134c0148dba8137134c0148a2d205636ea03dc02d09a604cc3dd87bd0d62213c0a08a29145a11848158f2500f612542d7809b01ad050635a86ab0e6101ee05c807a81af1ef43dd884f0f6e454c01684d3005204cc35c86ab0016348c0b080d7061a05dc03192611286)) (q (ReplayFast.packedGroup 6 0x14243b440af86ca02ba10bc0a70006002c47280af146e3e3c1b2910e840714142848446837f063495b418f905e20a436840a780c2000c00588e50566074c2f78047047248f405381530a0a00dc0c6917d000619ac005802b0b2617a45018a0908c21f347d5846682a701a407c84132319029e11c866b203a044c0e4818f183e072433580370422029c74940af80c2000c00580af03a617bc11c8061015e01a4001800b0566074c2f7916d008e19ac0c6859910464b6401585930bd2282450287cd12f2050c0aa830d00e502be03082b50006002c47388e501260b2403381530a0a142422382b3012e087c337818f03a206dc4b79211015e0d3c0dd837d04062f7a0dbc45507b1054e001800b00c2019c47282c9012622f43b48a3f1f5e035406781012346074415940618006002c472800723fe000c00588e5000e074c04982b3117a01840808217024a054c22385050eb1054e0e8800b0cde063c1648bf308262f7a030c1530dae1154001800b11ca001c0e98093056602bc0db80ad002e01840bc802b23e106de0d480030016074c04982b311ce237c472800f02f2459491e8f43219a16c44be90210f9a432479f81bf036e12543148513016d054e001800b11ca001c0e9829d02a5074e034851b1e063c4420981c682a7024c001800b11ca034c033810d83e226ba04ec1cf03a64a7204cc0b9162605c2001c8d311ae22f415980030bde075c165809d0511000e15988d7031a000c8b6802580860c9c86f8fbf07ad000e15988d311ae000c0128495006e0264015859302a6001c38a86d708ce0b1c4ef8fb5021a019479c410d9e060c9c0864153892a0acc34b826281330acc0c6819b000e098c2ca82b30f760c9c18a8f5f13c9009600182b3031a1bf446988d7045a026415d82631fca1654012831502aa25dc827829880071664159818d11a6235c04981d7057a26244c2903712a225e415c82c1055e024c16582b3031a1bf42478737001e001c38a92cb055a05540a98003004e06a4908824513790b0624f8509063d0ae646b82b3031a0af44c2897913121f340eb809305760ae424a80bf02861b5c13142bb85661bf401588d70a0a00dc1628593031a0aec2cc882305a205541608593013208fc13183171cf2229c3e78e7a85a30acc0c686fd12ee25f481087cd057a026411f814304c50af604982bc85770acc0c6916d0126075c15d42c191ae0ae428282c1058b02e42d5931685830acc0eb8093031a0aee19385a902cd0ae6159802b2342164c0c68155055b0c54021429f800e14b439b42998e7a098a143cf4911910096012802b004e091423a424d94da4a2a120c2d90a3a3c0c07c420b8172221444388d7241d03be03382c90755036e35e8ac28133011c79480070b7901de0038f288087098c005820b05660c9c1448043114a036c8b6859900ee026436b823f049a001c28d836701de277c7928240849b0a2406d8099047e098c36b8077041645b42cc800b00862294159832706ce14a407789df1e4a2204120cf03021903be38b90211f6a413c0b58f3d0606063c8f18299061a0a740ed40998416002c021824c80ef082c15980772186036c3b5800b00860a1c45282891096098c0e781d3089224e449d8b07000e044415282bb013206341ea8bee80ef036c023804304160acc005884b0f7e098c1208715000e146c0cd82c701de073c0e9823b0d32112408d84d3054a01da077c28901b6002c10587bf1096090416383670dfa3bfc45e916d0b320acc193818d1e65036e10587bf0016212c06d80ef05960acc0eb83270dfa098c1b390b913563e3c7ee89cb24764d7c1f840ef8566002c46982410f3a146486180ef0f19036e10582b30016098c00380db1dcd010e10582b300161efc42582630086001c120836105120a8c1b6818d06222fe45f183531c09010e10580430b320a241598c731376262c4f8923b0527374c0cd404386c2082c15983270dfa002c773916d0efa0b2c0eb804307e10a2610582b30dfa098c00580b90b5605e47738a5f009a001c2538280850f212c3df88a5050b1ba418d87f484ff009c031800c8417098c4c6820a84fb119c13dc495012909ae26384d1024d082e10583290f7a098c1b39331137226ec3e6898b04d609dc79480371e46011c9b6827b031a05ac0e781d3092109ee131820b06ce4cc44dc87cd04d609dc7948eeb1e46418401b86e706521ef481e85b7202a3f8c99f868d21ae06443368a9b073d09de22a812b223509ae131800b0f3a1474071849503361b5c015846508ce3c142c980b8841709ac3778263000e1c5413b819b0a36115436b802b045a082c98184950b2609e64ef846684ef26341314275817209d2135c6ef118e098c003800b04d616642ce80b910b209d6253860084d70ca43de826b103909ce01c817884cb1084127426384c626e41b3826484e322ec381426384c6284481b836704e2443c023920502f109c61b3800b04c6216405c903711421b847be87950e36154414e8941117a234c87684210f7a0ca443890610a5248043c58fbd057e272c1f442638016228437082631efa0a7438d800b0f2a40dc1b3827121da14a48ce427186521ef483083672662422c52d90ed008e14a49b687870f1622f415f881d0d5e0a4a137c98b13e237d40b6426380162284370826326221bbc3de859d1432) (ReplayFast.packedGroup 6 0x1aa41b38807137240dc82a8f7b05660ca4421894f04064db21a0c2b300860d9c40389b914224814438433f8b3a129a0a7c14f004e00ac882433d8042024c425433b8e361e544c74335910a22b40d9836506220a849ba41fd85a60b34146417f80ca098c41f8335004e05fc3de87e90ec212220fac1050cda064434681311651061e0fc81e903fa07d408281ad0cda1a340c343358b260cd20bfc6e10126098c23b81cd001e004c00a84df0da21c6c37787ab064a05fc0fc81fd053d0cd626680270126125c2318387048627a4332866b0cda06344b4850303d20404199c16301050c8e0318f23112a018218fc06312c625bc067800101090c3e332866d0ac50c1642c84a1039509fe01d827e85f71ef463042f98db21ee44218f1d0b2241ea17bcf2301210bd60f4872880fb01f44bb42f39fa24142177c9bb22da17bc2cc818d0b2a09ba176c26f13750bae37088ad06e602bc3ab42e99f8a15d405b42e792b229343f042e58962471a04dc59701350b8e4db8f4882c306cc0b04281907e17fa026c00b0566214c0bc85ab009a0a0400d42e18b5a02420efc06703bd013e22a804e85bb001c28741758d8e05d216dc06513d503f601480fc850302e414042d786ca2462165d0ad1fd10b1e01d887c858b271415a42c18f7a48ca15ed2111e050aee22a8abe857300bc5de425f84be3c0a0b0c02b02c106ae0c681aa82b3001c0ac40c785fa031a157c1b31fcd0ab637791cc85334a1c781428980760d1a13bc0271ec509ae269826a84eb001c13b4269831a09a20cbc797032d09862fc82d881b3036405c41b5914a06d212ac36708b9091e34b8042846b04142034221899619ea10fd32f0085085e195914e84271b547cf4203957a010a0f5c509043d03ce2598212811f023c07941c58b260712072c50501c9078638d860683a71c7c26241bb8a1219e202bc0570459069e0018a008327164c8c941498b264b2a086c7c30b19036e0018efe817f000c41a40b3800620ca053c00301b5024e2ce81ea80930cd4024405b8702154a029cf9524dd006e41b80038036014c159805b031a000c4d5897b075d000e00d80530006002c82c88e480a70acc02d818d00a6006c001800b11ca02cc05f809300c6029c37088ad018205240398823109a45940078041009a0ac4130828d0f4e10dc10783b709ce0434660414985921c640318027061a05240bdc0270b2601844bb81548293127c273821f038a48ac77840a7803602fc031809301660acc02d818d004e014c3df80030016239445e8149093e087c05b80a712ee28a40c7817b061a05540a781c5035206b42b88557087209520c7ccc105923dba0bdc6e70e2a018c013818f0ec61a9c359860512da05ea0c7c6e70e2a009c51c8a3f04fe3ebc356817b832610e40bd81a9253e09ac931417b87720ed4442829d0e5d052600d80bf00c6024c013805b08aa164c061c4d30dae487205fc0b3003605240cd849524be45b44118053225902ce02987bf0006002c4728007115a02cc8b68823254902ce001800b11ca006c45e80930165016e00d80030016239445e85ef04e6080c02d81050eb1016e2d58053109e09d2029c01b0006002c47288bd00b61eec02980b90bde05e42d5827300c60c5405984a71eaa1b642cb806114864d9a05ac8470b2a30f2059c105017d014e02989770566006c013823480a7006c02980630126165400188470566009c18a8fa500fb250c4ac86ad149a4142030c4550052250a029d16d0b32000c2f788470566006c01383150b2a06347d2805312b2125450681490cd617aa02dc01b0006221c02d80630126002c4728007117a018410f80b50ed228fc51b8faf1456033c6f5807d016502d6001800b11ca221c164805a814f11844a186b3201d01ee03d92391f49018600180b50035016e001800b11ca1c54003801b0292066c24a884880a717b483781548037000c00588e5014e001c03080530e761d1c3a482450dfa016c05b808d0e1a0a0c17882fd096a17bc0bc82030592030c00d817b1b16041c7a288890379016e001800b11ca029c003806100a61d0c39d8459048e091447380370a5a17bc8b6823f0cd62bac0c7405380060184053845900162394123824511ce016c01b852d0bde08fc029405b814e000c00588e500b6069c284804702a5069e001800b11ca029c0308459048a22f4756866b0bde09cc1648067051207c451f405b8006018405384590202016c061c0030016239405388bd012602fe284875880b70acc80e85ef0ce2016a053c0610006002c47280af014e15a42ab80b6815f15542b380b6814f000c00588e503a6029c16480ae814f000c00581d30126029c22382b311ca02dc24a8061048a13bc36b84550032428c0f0802b0b2602fc4f48f2f01863a82057c06109de029c22381bb0006002c47284ed0ae2091c47388df034e02bc8b241a78016069c05b41bb8006002c4728061048a131c3db87bf0b224202057c0030016239403084ef09da15c412388e711be208c2d8862900d602bc44588b91db23b1c2ea8ede834f005c241858d0c5202bc44588b91db2419476940af80160da450781bb0cde069c2098d9e814f000c00581d30a0a000c00588e500c2091445e8093107228fc11040618006002c03080a70126019c47280af221e26bc45e82c9042e0a240f880448513))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc0188105000e019c164850904060b841a0843b114e040c25284a300fe0c5442181830c9a21ac097835b16e501fe252850905c2001c3de8341114e1bbc01b82c90e3201fc14780070dc2034c14e87510d8a1b2c19e92a480ff001c3708027020a0b2438c8509092a1e947b8876716ca28e451f8a3705be25ec6ee8f8f04ce15242a680d3067a01fc0c185e312e1040e0138593060d01d62ca86d901b100c600284a7000a00c438a84950566127c3778455136900c60188005092a080c159849f09521ef4377802b0b260a0406c80a5056a1b4c36c82eb115a01d2018c005092a0acc24f87bd0332129c1648719004e018c0028495056600dc24f87bd0dde164c1a080d90da61b6419a80d71e92040c01889ab205625ec90c8463045602ec263830d050e083c36286cb058a024c3fa813f107e06c2018c20305661ef41a0800500c60b2406b843b1e92127c3778027092a164c06c86d9066a33048b482db076e131c18684631c1200c2081cf49027a361a06bc2b30f7a127c3778027092a164c06c86d9066a1b4c38c8203117e035c0578765254228e414e89e10eae0ab4074c6c50125035e15987bd093e1bbc01384950b26036436c83350da6035c4d5902b13c2118c15684c701261b143a740d785661ef424f86ef004e12542c980d90db20cd436984a9040645a417580758d961fca002c203016e001415986ef0f7a001c033871900ea0b242828281056a035c0e586bd0d8a1bfc081843b114e1d443ab87a509c61d9c16f80e90a59040e10180b7000a01d415987bd0dde001c14080d703961bd436286bd056a45f422a80670e32141453488bf1472063c51086d90311035e00382b522fa00ac16480b70b2608e406b843b114e03640c38a390205061e823897b1f1606a496381bc82071c64282876681b311549b8827881af19ac06c8d7306ee39fa002c075040602dc28282b30f7a1bbc00281cb0d7a489c22a80d713021c5414b40d785661ef403a806701ae029463090351ee9035e38c82c9000a072c36282b30dde1ef410180b70a0a22fc08181de800b0acc37787bd00ea061c06b829f1e9e0c542ca88430daa1f845218a4b235e27c4002822a853f061c38a86ef0f7a080c05b850508aa1b5c14bca211472429a115c20302aa055c0c881a903d2110411540d78dde080c05b850505763d3c18a80d6830f1ef403a8203016e14148be82c9030e0294140cc6106ca0a5a0c3c7190dde1ef445f834902071db48338c6080eb018c10180b70a0a040c00382b30e320b243de86ef0682061c05c81cb0b5a1bfc03a88a708760c1406883470a5a236c49e87a50ece0b7c074ca3722de03a2068c5970db204b4140407583961bd436286bd0b5a0acc3de83410dde0b2438c810500c6141410188bf14d2063c51c8a3f2542411c7d7829d01a2073c0c4807521bd062600388ad06e61d5c1bb8be5097603a429641878206001c10180b705661ef41a086ef0592041401380630a0a0b84453843b030e0c1c1a38fe50a5a0a7c32b83150206001c3708187053e0c3410180b705661ef41a0850505c2229c8b386c70ff5061e1018103000e02dc15987bd06821414170843b114e3e542c98149038a004c01a802f097613c429683a7030e236c32b893d02ee06243d28eee853f080c0818007016e0acc3de83410a0a0b8421d88a70dde0b24082802700c60c1c17a91670cae0a7c1a3c4bb0982078a17ac20300c6009c082800705920acc3de86ef0682141417088a708760c1c38c86c50dfe078c26384bb23f214b414e87510f4a0b7c07482f519810c1e38c8455099a125c8fc8463053a277c4f4904f26e225a48948f8a85c31bbc3de82c90e32009c03188bf14d221143358a39147e28dc95089e112f637747c783fd055a205488785cf0b820c040aa410382060b82140ca43050241420efc2c90e320acc37787bd040622fc3b68a39146e41fc7c780d3053a0bac420831501361f7c100888503bd040e15986ef040602dc28281030e2a42b4164828fa0e6453211bc97708c22b1a081c347040602dc03185050592040c982813d8e320acc377802704060d247a4843b114e08dc1868315051e131c2b8893d117a10243b683b9076e28fc0d4829d02790a3e3708b2f0ccd08de1a488a7040610ec7a485930e321bbc3de803112ee11847da8173209e04b43b6830705b622f4408857122c100c6013820302ae00c40d481e904571a641274103868e080c05b810326090616164871905661bbc3de8f95117e21143b68a3913c20ab440a8599064a0612081c2c9056614141a488a702061afc365822b061a0c543fd422b82061b148b385b30e3a141415982c90692229c101843b1e92164c38c87bd0a2e144c03182f5046e034c66082db053a15c42ab84eb077618a46b18d9116ce08ac0dc41038a0a0acc1648349114e080c21d8f490e32009c1a5831505d6199c14e84c70ae2155c8fc8103051e07a4128434b8b260b2438c82b30f7a0bd4069829d0f46210c10042f58dde1ef410189ab20e6411c4bd8a41060e00c43b68325117a0bd21a4c4550e321bbc3de8203117e1db451c8a3713c228847c782ad0db245a404986c505d50d1e15987bd06830c441b29223248d0ca6080834d2039080e101834100860acc194884305e7165417990de868b0c542ca9295100d080e1a080430d4e) (ReplayFast.packedGroup 6 0xac35e86c70dea017401b84af267e03fc049807905ba01d445088591e6a0a1418c81fc81270074002820303f2017401b81c702263dec03480ff267e00f42d680b900520acc45f82110ce2037c76d405d807a072c37a86c70d8a1af400e8029000e082401582b30f7a00147bd820303f208b409085210a4e017403c8075056a229c1108f310eae13dc04986290b4a1b640994093840604dc6be40798b2e2284973405d88aa01a400387190dde1ef460587011472411c5108c610db20ad41b9403d800a00740348029000e3dec01e8f5b25b100f60148007003a08e415986ef0f7a080c00281f90056164c06c86d9007a00dc99f81c700ba12d437a870d0126410c5018a09209e1f346308463056a4a9a01ec029000e0acc3de86ef0056007411c859301b21b6400280690e323dec10181f9024200f44508075056a10ec0c389f9147201e4336885b0a99034615f876680f30ad40de901d1f16468c4dc84c70f9a118a03ac20303f20c4463089bb13e2055c0d481af203a1104125403d800e08e4377866b181622fc4228a3913c2281c15688150be216641928268803b00742d682f7003a16b401382b30dde1ef401e80d10db2165c24a80d8807b00740e586f50dfe1b1c36286bd05661ef401480070e3201fc101800503f20cd401e8037095e3cd418c831b056207f4146875105fa03ea01ec00505661ef43778029000e1c6400e8335007a04845348304807b133422a80b900fe009c0328203147228fc8238a2112ce4d8c21c93090202233200ec2b30f7a00a4003871900fe019437780051ef6080c0fc803d1fca01e415f807501c2210c09c80e9092a00dc25180ed003a03dc07880d7022e040c18e84f10b16043200ec01d00220502076c595027903a6101800503f20acc37787bd0052001c38c807f00ca00f47f28079057e01d407081390242115c07680e88273080c21d8f3111a20dac0498419064a253a076c595032206b40bb40e9845a149c2908fe505661ef403f8f7b040607e40e680d709e218a409c85b303010386014800700ca00f47f28079057e01d40028203059a0acc3de871900fe3dec0fc80e101d200dc25284a301da03dc09a80f1040607e47bd80f701c2035c08b81090207236c09f40f189be18ca076c01d002201bc0388103021103a61018029000e0acc3de871900fe019401e8fe500f20afc03a80e101d210ec377800503f208b409080ed0a42149c07380f10cda06b40c88177038a1dc47ce4177804e1c640a891b712ed038645388d106d61c744bf40758052001c38c82b30dde1ef40028f7b040607e433588bf108a1d949508a3908c20a744f08a7b00ea0ab4486801d0b32024c44281770d8a1c043a84079807a0acc3de8029000e1c6403f80051ef6080c0fc807925fe038401b80ff25be00740a0c06f00e2040c086831c827b4cd48378ef2821b13c431485b302fa1632084c0e90df218a2081cf7b040607e42db818081c3001415986ef0052001c38c803d04061ef403f80790876229c0fc92ff02063f940328f7b0242038411685270a423f940328f7b040607e494d80e901ea03c4080866d018e131c13b913b0a8d040e7f282b30f7a01fc0328f7b040607e424a810301c3165422b80f5020203840638191035a131c96640e188ae08b429385211fca0acc3de807f0406035c0e684f10c5204e42d9916702ee1b2415c80e08207125411685270a423f9415987bd1ef6080c0fc929b01ea03a40788101035a064424a8fe500ca031c26384f104ee4b34314895f0bb217041b4817323a6106a063c1ad0322071423a92cd005e031c09a40f19fca073406b84f10c5103a609c85b30219035e1018137141d01e601e8029000e0acc101800503f219ac45f884501ae27d45018a7b121a221403c8495006e128c07d823525be153c26380c703261ecc2f380e9090101e606b89f5005219ac00387190566080c00281f9024229a451c89e100ea004c56e875b152d00f615987bd0052001c38c807f004e019437782030b26133424b80d908c61b644ef89e9066a3ed482791ef12d225649b18439261200f414a829b22d201e41af80f0807b00a40848203087200140fc82bf0586035c11a803d006e275c4ca826d03b2333206bc17308c21c641598203000a07e45348075003a1f4a03fc3111ed20d9491140758dde1ef40028f7b040607e445f8845055a20542cc891a8053001454f8495094e0acc3de819b0406146c90981990dde00a403a80650e3207e42c9833501b200c407d82bf00fe035c0d581c302a225dc4be8fb50f9a069203fc3111ed240d47c140318202046c0d082e9032206b421792f102a1001609e81cb0d8e1af403f8031000e082415986ef0f7a0b2438c8509000a1254140802b0206229c9738221096e118a081c07f0062001c15987bd05020ad409e81cb0d8a001425682090dde019c16487190a12125453488bf1472063c815814322ba0dcc45684c717ca0eec0818107037904fe3438140827b01fc0188007220a01fc018800705661ef414082b50dde0b2438c8509000a1254101802b0b26036436c88ad027a10ec0c38a390ecd04f603f8031000e0acc3de8281056a1c642848005092a29a43358185147e27b46ee854c80ff01fc018810505921424002849505663c8c37784cd02071c641de876680ff0acc37787bd000a)) (q (ReplayFast.packedGroup 6 0x12a024c0490292003c03640498092014c3de805880db418428c848e80b30014013859d031a0cac4f2816d219e0c344c48fdb035206b44f78a5b08721acc91483b9108a2292024c005004e16740c681b30656433a00fc6ef0092007a025c2e702a90126002859d0656253a00fc005003e07ac05b86ef007e018c2ce86e70092014c0258149038a004c00884c709ca1364462832b0f7a283c12e8517114a12243d54053800a0cac3de90388097001400f81eb004e00ec2ce818d06561ef44f290cf1392097418681a90872117a024c005003e07ac01f8715004e16740c681b3054e0ebc0028063007625dc4be8237204225940b480bd010100fe982801f800a115401d859d031a08c44c29338800b007c0028059040601b201cc0a70879007e159800510e201641018039003e040408381e90096251a00fc071092a00fc025803900b201240028f9500a6372483085b3006e4db47f1801f00ea210c36a859500f1007e002936d0f7a012410181e90872007c42186d50b2a0bcc8288345064a292c1af895508323e4c46c407180b200fc0198149009600e402480051f2a014c6e490610b66123c9b6851f00e201d442186d500f341448ed81f280eb0644336805900660014373901502ea435c3468a9b087d01c63de8049000a080c00f88430daa0bcc1a2832506be07ba00fc0590066001410186e7202a05d486b843f0d9a007c06b862911c22274441404b8f7a012463089b9206e40b201fc0390f7a012400282030996125c10a89df13823e5410c8fb513ee2364816843b0a921414028804b110a2294421803e809740a449d4039800a012c0248005040611542c9802b00e2277c4f489c11f6a2564502902d00ce250c01c936d012a125403a81910bd205542f6866f062a20fc46c879d114a10ec49c407580b2080c092812880e300ac02486d70b26001413e4059800a21c4002820300ea0b640fc80710092009c02c80030672107c1af808b00f206b42b7408b840601d40fc800505b201640018339083e0d7c013804900e206cc2b74059804e0014038807502560124152820305b2134402c8065011602144b4809313fe0d32045c00500e201d410182d90115024e4af89691f6a05cc5198092811714a411a40598f7a016203ac2b3004e01c40828063009213443de8059011602144af896912ca3ed40b989ff1466268403a80930cda06b40c8822f0e2e47e4064854a81271ef40248005040607a421c871704b2106c20a88bd11b20c9442293451029022e152804880b3012403884d100b101c604580710565022e0248005040607e416c851d01c60a9407d849500ca046c111823c80e3001404a804b00e21254421918080f3080c0f48439083901d6024800504060a94130407180c6012400282031f2a0254025936d092a164c269808b13d225a44ac820503d201c421c8075107e21143ce86991a4d01d62c98027070e1994129824f020244a2038c0271289012602482b280df0e541c781a904c90126002804910e101b6034852907810126024806d047201bc4219181220901be024806d0f7a001438d86e100de318415a915d0c62131c10c8f5a80df01240368239000a26e44dd87cd12aa3e549b691050b2600ac2318f93098e254a036c049000a080c036851d242501b6002807900ce012427780050f2e1ef438d86e1151e065c6308365053a26e481b8291057e01b2024c005009221c202cc027062206cc850404980ea001438d8049062a0be47f28059000a080c16c8f7b0a52372483083c10f2216cc00f88e10f921b4202cc7bd00ea041405d8049062a0be47f288430b2a019401380050e36080c029906100b218c40f18453231e0a7426382bf0a0a47e418f86a913a50166421886500de13c4458805880df19ac2ca80871d8501263de833501260124002820305b207e438d852900a641841e0879125be01bc03888e10211012603a8105000a080c7ca8dc9018201240f4813111210306002906100a61ef405d8335012601d410181d511b21e548c7843b1f66137c2788037127a1dc40bf4049800a41840298f950f7a01d408280bb066a024c37080270e36080c422866b00921d443a781d3055613c41d6832f018249ac76b40c1820a0a2c09781f508721a52024c66b108a00147ca936d00a60414370871b040601243c980c1004212947b88bbb075a1d5c38183190561030600287930cd6211483080531f2a0414032927901ca147c3bd832f24d6030426383ad0a9633cc6d08b1113ea03144a140c18dc2073205dc0270e49024e03a8065004e00141018593099a125c23189df13d227040308969140a00e49b1936d1f2623643ca8441061e24e441f85e680eb0014438800500ea01e60258843062a1ef41004075800a1e5c03280270f7a1c6c10186e1066a1d4408e874f053a164c263807508c627a44b480850112040403c81ad0be501e601380650f7a0cd4002871b0f2e1b843a8829d0e9e131c08e859300ea118c4f48969011206cc04289df09b613ac22a82030fa200e410280950a32014c83084a9017607a421c8565231e3dac10d926a80eb001413d405d8cd606440e48c1e807b16540fd403180ca009c4568037018200c407d92b905a607f415892da805310e4129401d804e164c92c40058052001c15987bd000a3dec10181f9003a01a401e82090396) (ReplayFast.packedGroup 6 0x16643ad8477000a0cac031802700761154112926913121a4a00ac00520c21c6c37085050a4a147c03c932108ee131c2788013002200544628a0f227101e6002810500c6009c01d8455099a48640f890b112c626ec898402d800a00a40828063004e00ec28482c90e324722014c02900f2024c0168067000202e44cf85190b32026c38b856d000a026c36a803b03e208945188989219609340928fc6813713bc8dd40938002129a016c00500c601e4014803b0002267c83085190b32123c00780930e2e0a94016809b13c209fc35980af11b21e7443440af800a2104914409b8daa26ac516826123ce470a016c02708aa31e40164093804e02e404d82e50f2e1b640308a150af101e600286ef00521ee401d800100f21c64033806d0ad901e60028001094e02dc28286ef00521ee401d806305921c640369305051e42b2036c4550db207c44a54029800a000403685590056115401d80b9094e024c4cf859900f2019c302832b130a05c487481cf024a00a203cc0050002129c049899f0b321464036855900f21b5c0158455007602e438b80670fa20a8c0068605145226ac4c282612196470c092888b1f8d024e033800100f21c54377806d0ab21b5c0158455000a1ef4930816e811f00140158a9c80f30014000806d0ab200ac22a803b00ce00344b78a3909de02e425380790f2e14642bc4079800a019c27786ef0e32048416482e305320572036c00100da023c253807920c21464247800f25920a94970800500c6009c01d845501fa018493489df0296045203cc005017a166400084a700da023c031803b0dde02dc28288c500f2024c51c89e124322c6405781b5117e0cac79d40bd800a0004253806d011e018c01d899f0dde02dc28288c500f2024c51c89e124322c6405785ff036a20fc45f832b0345024e38a86ef1f32216412440798e2a0004047802703660a9c8fb808880db0014049803b000201b403182251372262405c84a700f21e5c28c832b138616042bc816d0202131c4374079800a0004253803b00c601b40f88a3f08aa009c03c4093800a00ec031800100da07c451f8455004e166419f899f00f3048437787190592462c171876d117e06d2036c4e7163100060368000807f125411f917c803f00140c6823f099a090a000c043000a007c2ce818d00f200fc00382d9012601a4000808b86560302000c093017a00cc00f806900f200fc003812b05b200044fa8a03011605240c98037098e0ca420540c1800a40840b580470a524bb205ec079003e00fc003812b0002164c13a90870115024e002801f00f200fc0038065054a1344013871705b216747948529004208d4042895f12d2413c51989c30e660c344428702807f01e4000801f115a024c01f806901773d6c04ac04725b100fe00287bd065608e400f818d0b2600ac4f2830d0e0600142ce883f00423c9c01f4093800a007c0c68001115a1b8403c859d0656024c05d8021006e12942518f650d8e1b2c04a914703fe1964327870304e20c3418c831b1376422c0fe89f114b61e440a7881b02c502ee002832b003e000445686e10b3a08b479385270f56025600286c70f8616ec8a34093800a1ef41958027003e16740c68593047e007426689e513be27a4121830d209e2564422830b1e8610ec928407980f2024c002801f0656066c002801f1e0616740c685930056146c11f86d708ce277c0e39021039e05aa049c079003e066c00287bd003e115428d823f0dae3c944ef89e912d225641528065235e3d2c12f86ef231101e60028001003e06343708079056a3c0c27780a5032e03ac42286ef0b2608fc01f40798002001400f818d033608fc2c980270b3a0cac3de89e5061a01e40ca86ef007d01e63709372807f00142ce85ed268248a2000c03f000a007c2ce818d06560c444e189bb131627c40b6816b1ba60ebc00081cf220a271c003811080eb07b494e403f800a007c18889c3137627c4149401f800a0634012806d000a007c03c800700ea019c2ce803f0042125401d818d065605b44c48985204208947de8a030dce270c186808b029a4dcc5518604811700142ce818d0bda17a47c990430cca22948a24079800a167400f803f004200ec0c68075115a0cac0b689851f7a09c203ac005007600142ce818d06561ef47e68c6080e304143de80ba807f00fc036c0050b2a16740c6832b062a0bb486f403f800a00fc00f803b0b3a0634025816d13121f3410a9021133626147de8a2f12ca3be43de89c306160c34188835f00ce01b4019814900e2051c03a81d1020e40c203ac717087206f41da83b9053a0512038c0050f7a16740c6816d130a3ef4185835f13860c441868fdb14b625e43028a610d66206442288a524ad01b60138105040a10e4103405991b229c201fc005007616740c6804b02da26244c28fdb00923ef41188a5b0d661ae440c883f108a2284138401f800a007c01d859d031a019c01f80050076089424f404b86560012024c005007601648be401f8096007c36a800510860cac179401f803e3d3c002803b0b3a0634024405980ce0892029c0050056164c22a803b031a1c5c03387d1054607c44bb89af1e86166c0aa404b800a007c01d859d031a45f4024c067044a00fe4c49338803f00140c68025000a018c013803b031a00fc00f80490f72210c36a8595062a))) (q (q (ReplayFast.packedGroup 6 0x5400080b9008e129c79180370b2e050c4ef8173025a0b6438d90611ece3bac02887911082166445e88171d8630f40ad867103da33a2014c005002200dc00a80010172011c253802900d201d40c5802f0ce200d416c871b20c21e4407f832b08223012017c015002200dc023802900ea000437080b910b2228401782b508763d9449d86cb11b6054c8ae905f09c6027c2448369077500d638c86ef002a004401b8047005201d40348001094e1b8424a88bf0ce200bc15a88ad009602bc4fc8a390eca0afc07c81010226153c04692a6805f00440008f23005600140c5832b0f7a324a014c0050002004479184a7002a011c01b849500520b6438d90611dd601443c8832b0f7a0cd42cc88bd04e226e484587cd14b6224c353881c805300040088f23094e1334032802b0dc200dc00a80b90dde1c6401488591142023c025843b127622f4057896314724c043b281ed057e08d419940298e321bbc00080111e46129c266806500561b8401b8015017222fc04788ad009602bc4b18a3926021d9415f8235010606a46904011802a0044011c077153d0046008801500523ca2008c015004601dc0088023002a08b42828f27000245f422a802f0f721b6401a830d062e0ad4794806d114e0b740ed406d9816284c51b4035802245f401785970056005400080b9006a210403681551e5204b44bb40358b2e1b643dc80150fc2089c794402f8dc2005411685051e4e000405c8f290e3200bc456804b006a216421d80bc806b012c11685051e4e302c45f80b6805f00541168f290a0a00bc002800101720054008806d1e521c64023917d005608b42828f2706561ef417d8c931372004c50880d0805f302c51c904705f5004e03483e08023008c00a8077000a033406280890f72005400080b906560c5458590df03da422c52d80cf0b2e3f94002801503da0cac453843b1e4e08b40008477039a004c0088035005e13c450780d7107e218c43092290ab607f42cc88bd228e107437f834281af02e42ff893b0b42234462c40cf82c6425a066c00501121ee400a822d0a0a3ca438c8f27108229a445f8a3913c20cac40a40c5800a00544658f288113005411685051e521c64793800101721b8404488591142023c21d804b017b24ec45e8763016f28e4057d04713c202ba047c8cb00090226011808f0dc2005411685051e521c647938a69117e28e451f904713c2259c04488ad009602be00287bd1386207440a830d0b3220fc2b087f48113019401381b305420222047c4c7099a4c82036c005031611047c24023953e00560028023092a005402fc001005b091c7914023800a0054196800100864cb400281d70076008c0b8402982423fca00ac067000a00ec000806d002a12540498f22802b001401d8029005a01b400a80bd0e2e02dc36a8009000e0004830805f01820104047843d0d7e02bc46c80c510c63f24048848722fd031600385ff0b321a2c81f40af800a00b436a8029108219c43968a29145e408454080ae811f0014014802d000e017c0608041007601b400a80bd011e002400080b9110a221c46c80f3087610f449e893b0dd61e7c92240c1800a37240728599058d017e0028015007600a4016806d017a00cc05b808f0012001c000805f01820314064878110c6043a064c43905520b3c091879f05fd031601687170daa1ee4420872d145a41fc49240c18066017c21c80b9110a221c46c893d12761e7c43187808013001c16a800880bf010408f805e817b11540158c79134502de0168803005102be86590e91022243204dc005062a4384237408f805200b403686d5111a200c80b8a291f6a40b2036c005005a0054014803b000201b424a8a6507cd01b6002802d0e2e0054014803b1e36260477c8455005607c4112800d137628c44c4896f00da023c14490cb0b3206ea047c1bd08720014958873080db00540478f1a805b001400a803b00ce00b40368495220a024e22a802b18f2050a036c00500da00b43dc8067002a00a401d804922fa292422a802b0db2165c3e8800d13be25bc830814308d214fc29880cf057e0cec4208f9080db001401687b900ce005401d86ef0e3201b4882402d800a019c00a803b220a07c411289bb13120cac3de8c61061643a415a88ad037a10e40f340158052009c0828015005a1344038c6d500c61c5c15292d0805b001400a8063005200ec00080611e46001401d802900c600540308fe5005a41840388081a616123a038c005010200ec0318029020a0054016906100e201847f287b9004e000428288c50872024c4af8a43010a020c14e81a90c620c54420809b0d5a1f744428477077e00d411483208137001401d8063002a009c18a82c081270014282803b00c600a40828015005a1ee40138173209e3fc43e88cbf019a1acc15f81cf06762104367841b1f8222f40ee4081800a00ec0318029002a01847f2933280e31ee4013831703660a8428680810d5a1adc4af89631f6a41fc14a82bf147a0cea030c0270db213342cb8061243d00560028029020a018c01d8093002a00b4014800100e222b40028495020a018c013803b06463c8c4af84cd03e22fec9b189bb08724c2200ac00500520414031803b002a024e26880270e2e0a9403cd2fb010a1ab48044015800a00a403886e1005a0414830832b0f7a0054247848b001e) (ReplayFast.packedGroup 6 0x1b5c1128943009e25f44c489df092a125c5308469133e14642638599091e432c0078017024a02aa008c01300ce00341528011008a00143738717004e00ec1358049020a01e2024c0010dee127c28c8149001e123a022c00d0026004438b8027054a011415f8049020a4bda022c0050016003400980110e2e009c0c68025054a019c01d8049020a13449668085035a257c21c90211f6a0964022404980021b9c37b849f0a320202008c027001a164c0084013801a001c00980dd000a0634012801303d619d400640458006001420b841b064a073c0b34013801a001c01585930dae004403380128053000458d4013800a0b240158455007607c40db8943135e25bc15e90cd053a034a008c00508aa00ec03180c2801b0014005818d004a00ec033800d062a16543dd80111fca004c38d8029005e009c7ad917d056a125431881970eae19ac44285f123b61f7a017c0050b2a0c5403e8fa48053002c41f88471f65004e002803b00ce003418a8011220a00140c680250076019c0068315002207ac38c82c9004e3e944bb846120021f42008c005031a05ec01a400d8016003438d801100263d6c8ae401380160004002800d00220874456811d24a648f402586f70f7e0634033803b004e004c4c48a8513dd004e002803b00ba008477a4011800200140058003001a494c91e88ad0dc21efc0c6802500ce00ec11281f10056164c4be8989135e055494f816d02d2493418681a9064a0c040e783bf083a0a740ce400d80160014456818d004a0b2400681eb0022004c122917d056a457421780370d8a2fc400082f106ee0b7c19b80da8027001438c82c900ce00ec01381052391004600588ad001a139c3708126801b0014005818d00ce00ec11281f10056164c4be89af02a205540698cc10352441a005c001000a0034005802910a609cc05c801306c600441518c7300860c9c189821f1376413c446898b137e02641ca838f039e06a40d98421203a0942014c011001a01b4021401380020014006800b0052214c0eb803b002500a6002800d031a0092008c0050006000400886f7001a002c131927b0a0a1eec6068528802731cc19380131375004600080110bde0004006800b002209cc01780290092011400386d5111a015402f4045800a00340eb804480bf1eec04d4049800200ac22a801104e600341b1871920aa019c48b4011805e0c5c014801100d201241228094809300140c6823f1c1d0046014802f00220124003849f048a3e9a024c005001a075c01d804580520d8c022850901dd00460028001031a0c5c006802b0db2383c7d2849512fa0b4402485cd111a0042017c0430019004e4c58098801b004c017888d062a00341b290bb1f46165482780b9137e017c15182d7072a10840d481af203a07b4128405f805e3e8c4dc9037205a004a029c0010b6216d4314402f800200140098053005e1efc151800d00660d94188807700fe02e4139884f00be44cc041904f110a062c4df81ed00dd01fe00087bf00fd020e00080050dee085c02e8fbf060501fe00082d900d21bdc294902f008e066c20092d900ea014407f866d01421dc405f84051a3101de00083110dce1bdc816915113563ed419290471452036c7c18a752031014e00980530b2e42ea029c001005e1bdc00983650622014c03f8273034e017c2cc89b913761f344c58275215e096a029c01300a60052017c0770026001c017800d0ab2015485d407780ee00140098597062a1b5c01787bb0426290c524904f145e4a0c2374077802a00be009800700ee00bc0cd807f800a1b5c6e98593047e00ac4be87cd08cd01de009806d8b2a42ea017c013000e003401780dc80bb000400280bf01660c9405840138002004c2f7805d00260034000806704e60d94188805f13720894882405f8002201c119830280bb000400680130bde00041b2827300ce443c4d781f1220900d6002818d062a00ac5ed8fa5092a08fc024897c805f0014033803b031a00ac2c981f1044a26bc4be910f01a60dec0aa4013801a004c002831306ca1eec18489bb13e2374c8824013800200bc025925326aa003401a82d923b200fc12081e1002600dc02e404b80024d6a01ac00506ca00ec03380351eb600ac2c98ace806b00140c992d900562b3a017c00d000a0d940c6802f00663d6c01a8a37008a012c034809480971c6416482810a121ac43b3403586220d947c78979221e053c03482ae805f0014188802b1ba6164c4bb897d1f6a413c3e6910f1f0608fc2334011800a16549a4400d802200340028015031a0ebc4bb8fb50e2e3da2014c011000a00540c683af12ee3ed482c401580021bf42d581a6801b0034008c31500020014032802706ca1eec403807f137226ec35b89ef13e23e94139400d800200344c88001000a494c1508179043a063412b82b715290036002871900ca009c0d9807f20b20d9418886b91356411c4bd800d0606057c0a740038006000600280010022125402f4001800a00a400880150002011c2538f23006e001c13a82d91dd6277c2cc815900d201d40c5808a805300140148263065a002c0088495002a000405c8047094e3c8c01b814313be27a43aa812d12d2256438d906100a21e547ae878b117a0afc017809d00160fc41f783630842067a017c06502c24c044538d1e805300140148011092a)) (q (ReplayFast.packedGroup 5 0x460028009001600040088505045a063411f8bdb0dc2164c25484ab006100460028009031a164c28d8c2e801b002c9b4400980020014004800d009a1254016400d800a002c0008011001205e400780150f760c542d5803b00ce0034791917d0daa082c23b85ff148e029a006c015012612540064011800a00040138063001205e400780150076004403081051e461d6c0388ef4802300242538009001b00042d58090801300140008013002200242ca800d0daa0634012803b0dfa00cc03380410072125401b8017107e008482882f30b3205945218a4b064a3ee47f88955057e03542f8853b0195005e00080050006063400680090b2a004400980330076009436a86fd008200e401b8fe3094600bc365917f1f5a1e1c3da8017020e286c59240178016000c21d81bd002e1a442cf40178002002c001843b0f8e1f1400b882d00a60da40f28418802f0004005843b1b92006c00b8019081a283c12786870c5100e600080050f7616540c68045005e20fc1a2905105e60d7c5218a4b064a40844aa80390b3217ac0f981690cd6073c02c40458d8210f2020c49f014500ce00080050dfa00cc36a80250076001c0f582450592127c91386c100ce00bc41f905114863ed47f880d5057a0744165402f800202fc02e83252659004e0028009062a00ec22a802b1f4a1f444bb401180160004002800300121eec2ca8315001a0634012803b00c6009c7d2802f13ca01ec4bb883f064a10ec810904f0036201c2cc835f134e05a2004c005031a00940068011008a00cc020819309d2002427084c7029200dc24a90150dce004c02484a5094626247fb804b0cda041c2a7404b8002002c02586f7037a013c4288051051a005c15481230151013e000800b000a012c3df80b31eca16d4452889d0cd6021c02790fe808300140008011008a40540c680250026019c37b87bf001a03740048049131240844a88a0300be19b41448041092a410c02a85990165010600080030a0a041c06081bb008216d4106868d1651017e000800b01ba1b9c019804b0dee1efc78d8495094a128c02a80bf01660cc42cc828d0bd219ac0644055800220fc425866b0be1013e0058001037a02fc059833100a60a340358fd680930014000818d004a0034008804501ba002437380330096004c37b87bf00760174024884d10a20b3c14684a51e35012e00592dc809300040028011008a037400986f70f7e00340c6803b00ba212c426866b00920724083862107ea3132024c0010016000c3df86f700ba212c06e8033037a3c6c01b80510f1a005c7eb914a808b000400580050022004c03386f7001a00ec22a802b0b26) (ReplayFast.packedGroup 4 0x14000800b001200340c6802700ca45b42cc800f1fca00440d6866d02162244009803d114e05449668959098e283406384950bd1004e0e48c4d05fa1ecc145813480230014004800300160004013806522da166438c800d031a10e4008803d114e004c1168495004224ec33285e9140a25e40aa830d062a01ca009c0090016000400188a703da10e48b690330a42004c0738a6f083a0da441380530d2224ea009c0010012002c00180050a42229c0f6843922da166402383832066004c348805308e20da40dc8a1701ea0eec20c830d057e0a74192826f259d004600080050012002c21c800f1fca45b42cc902f001a0634819866b002208b401080150422005c1d68087116202d477b40178006427472f4015801207b4166811901f5004600180010012002c0f6843922da148401b80110026039c537836900a60704690401380020024005916d1dca09440e080528023016c0e6400f800a0004004916d0b32009c006818d047e164c5ed801f003a1b8441f89e906f200a2006c013000a0024005801100d200fc78182b5014a025c277800d01d602b433781a9001e3d0c91e8959141a06fa009c001001214748ec40118012066c0048005000245b42cc86fd031a08fc2c98bdb0022073c0f68f4b12ee25648108a0d02d617a4192866f01b5)))) (q (ReplayFast.packedGroup 3 0x2c0118383008e00dc007800705b21e3407f8fad00ae1c340fb86cd096a04ec4d9400f800a0024000800b004600dc006804700ea125437e8069031a3c0c24f823b01f200ac36b859317b6103423387bf01b6270405f866f140a20fc2f8400d8012000c013800b0046125401b800d0336001c26882d9054a019411a808512be25a47da89ff23ca153c3368254801b00240058023092a497a005c009000217bc0008009001614a48ec400b8012003c03480bb000a00040c6800d001e0044005803503f5002e00580090cda0ad401f81c9189a307c38682110506044c25a8f5b01d50046004800b001e10e40f6920c801f) (ReplayFast.packedGroup 1 0x60014003800900020c9c18a82ef21bd001e0218003800200242f7800300020024002800d00d2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529234 : (runProg 6 (evenMask 217) (nextS,get4 nextS 0) p529234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1:=m.pinC 0 0 (by decide)
  have Z2:=m.pinC 0 1 (by decide)
  have Z3:=m.upC 0 0 [1,2] (by decide)
  have Z4:=m.upC 0 0 [1,4] (by decide)
  have Z7:=m.upC 0 0 [1,32] (by decide)
  have Z8:=m.upC 0 0 [2,4] (by decide)
  have Z11:=m.upC 0 0 [2,32] (by decide)
  have Z14:=m.upC 0 0 [4,32] (by decide)
  have Z18:=m.lowC 0 0 [1,2,4,8,16,32] (by decide)
  have Z19:=m.upC 0 1 [1,2] (by decide)
  have Z20:=m.upC 0 1 [1,4] (by decide)
  have Z21:=m.upC 0 1 [1,8] (by decide)
  have Z22:=m.upC 0 1 [1,16] (by decide)
  have Z24:=m.upC 0 1 [2,4] (by decide)
  have Z25:=m.upC 0 1 [2,8] (by decide)
  have Z26:=m.upC 0 1 [2,16] (by decide)
  have Z28:=m.upC 0 1 [4,8] (by decide)
  have Z29:=m.upC 0 1 [4,16] (by decide)
  have Z31:=m.upC 0 1 [8,16] (by decide)
  have Z34:=m.lowC 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z40:=m.upC 1 0 [0,5,9] (by decide)
  have Z42:=m.upC 1 0 [0,5,33] (by decide)
  have Z44:=m.upC 1 0 [0,9,33] (by decide)
  have Z62:=m.upC 1 1 [0,3,5] (by decide)
  have Z65:=m.upC 1 1 [0,3,33] (by decide)
  have Z67:=m.upC 1 1 [0,5,17] (by decide)
  have Z68:=m.upC 1 1 [0,5,33] (by decide)
  have Z71:=m.upC 1 1 [0,17,33] (by decide)
  have Z87:=m.lowC 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z99:=m.upC 2 0 [0,6,10] (by decide)
  have Z113:=m.lowC 2 0 [3,6,10,18,34] (by decide)
  have Z115:=m.upC 2 1 [3,0,6] (by decide)
  have Z118:=m.upC 2 1 [3,0,34] (by decide)
  have Z125:=m.upC 2 1 [0,6,10] (by decide)
  have Z126:=m.upC 2 1 [0,6,18] (by decide)
  have Z127:=m.upC 2 1 [0,6,34] (by decide)
  have Z128:=m.upC 2 1 [0,10,18] (by decide)
  have Z129:=m.upC 2 1 [0,10,34] (by decide)
  have Z130:=m.upC 2 1 [0,18,34] (by decide)
  have Z158:=m.upC 3 0 [7,11,19] (by decide)
  have Z160:=m.upC 3 0 [7,19,35] (by decide)
  have Z161:=m.upC 3 0 [11,19,35] (by decide)
  have Z173:=m.upC 3 1 [2,7,19] (by decide)
  have Z177:=m.upC 3 1 [2,19,35] (by decide)
  have Z179:=m.upC 3 1 [1,7,19] (by decide)
  have Z183:=m.upC 3 1 [1,19,35] (by decide)
  have Z186:=m.upC 3 1 [7,19,35] (by decide)
  have Z189:=m.lowC 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z195:=m.upC 4 0 [5,6,0] (by decide)
  have Z200:=m.upC 4 0 [5,0,20] (by decide)
  have Z206:=m.upC 4 0 [6,0,20] (by decide)
  have Z221:=m.upC 4 1 [5,6,0] (by decide)
  have Z225:=m.upC 4 1 [5,0,12] (by decide)
  have Z227:=m.upC 4 1 [5,0,36] (by decide)
  have Z231:=m.upC 4 1 [6,0,12] (by decide)
  have Z233:=m.upC 4 1 [6,0,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=m.upC 5 0 [4,13,37] (by decide)
  have Z258:=m.upC 5 0 [7,1,13] (by decide)
  have Z261:=m.upC 5 0 [7,13,21] (by decide)
  have Z262:=m.upC 5 0 [7,13,37] (by decide)
  have Z263:=m.upC 5 0 [7,21,37] (by decide)
  have Z267:=m.upC 5 0 [13,21,37] (by decide)
  have Z268:=m.lowC 5 0 [4,7,1,13,21] (by decide)
  have Z269:=m.lowC 5 0 [4,7,1,13,37] (by decide)
  have Z270:=m.lowC 5 0 [4,7,1,21,37] (by decide)
  have Z271:=m.lowC 5 0 [4,7,13,21,37] (by decide)
  have Z272:=m.lowC 5 0 [4,1,13,21,37] (by decide)
  have Z273:=m.lowC 5 0 [7,1,13,21,37] (by decide)
  have Z275:=m.upC 5 1 [4,7,13] (by decide)
  have Z276:=m.upC 5 1 [4,7,21] (by decide)
  have Z277:=m.upC 5 1 [4,7,37] (by decide)
  have Z281:=m.upC 5 1 [4,13,21] (by decide)
  have Z282:=m.upC 5 1 [4,13,37] (by decide)
  have Z283:=m.upC 5 1 [4,21,37] (by decide)
  have Z284:=m.upC 5 1 [7,1,13] (by decide)
  have Z286:=m.upC 5 1 [7,1,37] (by decide)
  have Z287:=m.upC 5 1 [7,13,21] (by decide)
  have Z288:=m.upC 5 1 [7,13,37] (by decide)
  have Z289:=m.upC 5 1 [7,21,37] (by decide)
  have Z290:=m.upC 5 1 [1,13,21] (by decide)
  have Z291:=m.upC 5 1 [1,13,37] (by decide)
  have Z293:=m.upC 5 1 [13,21,37] (by decide)
  have Z294:=m.lowC 5 1 [4,7,1,13,21] (by decide)
  have Z295:=m.lowC 5 1 [4,7,1,13,37] (by decide)
  have Z296:=m.lowC 5 1 [4,7,1,21,37] (by decide)
  have Z297:=m.lowC 5 1 [4,7,13,21,37] (by decide)
  have Z298:=m.lowC 5 1 [4,1,13,21,37] (by decide)
  have Z299:=m.lowC 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=m.upC 6 0 [7,4,14] (by decide)
  have Z304:=m.upC 6 0 [7,4,38] (by decide)
  have Z307:=m.upC 6 0 [7,2,38] (by decide)
  have Z308:=m.upC 6 0 [7,14,22] (by decide)
  have Z309:=m.upC 6 0 [7,14,38] (by decide)
  have Z310:=m.upC 6 0 [7,22,38] (by decide)
  have Z315:=m.upC 6 0 [4,14,38] (by decide)
  have Z317:=m.upC 6 0 [2,14,22] (by decide)
  have Z318:=m.upC 6 0 [2,14,38] (by decide)
  have Z320:=m.upC 6 0 [14,22,38] (by decide)
  have Z321:=m.lowC 6 0 [7,4,2,14,22] (by decide)
  have Z322:=m.lowC 6 0 [7,4,2,14,38] (by decide)
  have Z323:=m.lowC 6 0 [7,4,2,22,38] (by decide)
  have Z324:=m.lowC 6 0 [7,4,14,22,38] (by decide)
  have Z325:=m.lowC 6 0 [7,2,14,22,38] (by decide)
  have Z326:=m.lowC 6 0 [4,2,14,22,38] (by decide)
  have Z328:=m.upC 6 1 [7,4,14] (by decide)
  have Z329:=m.upC 6 1 [7,4,22] (by decide)
  have Z330:=m.upC 6 1 [7,4,38] (by decide)
  have Z331:=m.upC 6 1 [7,2,14] (by decide)
  have Z332:=m.upC 6 1 [7,2,22] (by decide)
  have Z333:=m.upC 6 1 [7,2,38] (by decide)
  have Z334:=m.upC 6 1 [7,14,22] (by decide)
  have Z335:=m.upC 6 1 [7,14,38] (by decide)
  have Z336:=m.upC 6 1 [7,22,38] (by decide)
  have Z340:=m.upC 6 1 [4,14,22] (by decide)
  have Z341:=m.upC 6 1 [4,14,38] (by decide)
  have Z342:=m.upC 6 1 [4,22,38] (by decide)
  have Z343:=m.upC 6 1 [2,14,22] (by decide)
  have Z344:=m.upC 6 1 [2,14,38] (by decide)
  have Z346:=m.upC 6 1 [14,22,38] (by decide)
  have Z347:=m.lowC 6 1 [7,4,2,14,22] (by decide)
  have Z348:=m.lowC 6 1 [7,4,2,14,38] (by decide)
  have Z349:=m.lowC 6 1 [7,4,2,22,38] (by decide)
  have Z350:=m.lowC 6 1 [7,4,14,22,38] (by decide)
  have Z351:=m.lowC 6 1 [7,2,14,22,38] (by decide)
  have Z352:=m.lowC 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=m.upC 7 0 [6,5,15] (by decide)
  have Z357:=m.upC 7 0 [6,5,39] (by decide)
  have Z362:=m.upC 7 0 [6,15,39] (by decide)
  have Z366:=m.upC 7 0 [5,3,39] (by decide)
  have Z368:=m.upC 7 0 [5,15,39] (by decide)
  have Z369:=m.upC 7 0 [5,23,39] (by decide)
  have Z380:=m.upC 7 1 [6,5,3] (by decide)
  have Z381:=m.upC 7 1 [6,5,15] (by decide)
  have Z382:=m.upC 7 1 [6,5,23] (by decide)
  have Z383:=m.upC 7 1 [6,5,39] (by decide)
  have Z384:=m.upC 7 1 [6,3,15] (by decide)
  have Z387:=m.upC 7 1 [6,15,23] (by decide)
  have Z388:=m.upC 7 1 [6,15,39] (by decide)
  have Z389:=m.upC 7 1 [6,23,39] (by decide)
  have Z390:=m.upC 7 1 [5,3,15] (by decide)
  have Z392:=m.upC 7 1 [5,3,39] (by decide)
  have Z393:=m.upC 7 1 [5,15,23] (by decide)
  have Z394:=m.upC 7 1 [5,15,39] (by decide)
  have Z395:=m.upC 7 1 [5,23,39] (by decide)
  have Z397:=m.upC 7 1 [3,15,39] (by decide)
  have Z399:=m.upC 7 1 [15,23,39] (by decide)
  have Z401:=m.lowC 7 1 [6,5,3,15,39] (by decide)
  have Z402:=m.lowC 7 1 [6,5,3,23,39] (by decide)
  have Z403:=m.lowC 7 1 [6,5,15,23,39] (by decide)
  have Z404:=m.lowC 7 1 [6,3,15,23,39] (by decide)
  have Z405:=m.lowC 7 1 [5,3,15,23,39] (by decide)
  have Z414:=m.upC 8 0 [9,0,24] (by decide)
  have Z443:=m.upC 8 1 [10,12,0] (by decide)
  have Z447:=m.upC 8 1 [10,0,40] (by decide)
  have Z455:=m.lowC 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=m.upC 9 0 [11,13,1] (by decide)
  have Z471:=m.upC 9 0 [11,13,25] (by decide)
  have Z472:=m.upC 9 0 [11,13,41] (by decide)
  have Z473:=m.upC 9 0 [11,1,25] (by decide)
  have Z475:=m.upC 9 0 [11,25,41] (by decide)
  have Z476:=m.upC 9 0 [13,1,25] (by decide)
  have Z477:=m.upC 9 0 [13,1,41] (by decide)
  have Z478:=m.upC 9 0 [13,25,41] (by decide)
  have Z479:=m.upC 9 0 [1,25,41] (by decide)
  have Z480:=m.lowC 9 0 [8,11,13,1,25] (by decide)
  have Z481:=m.lowC 9 0 [8,11,13,1,41] (by decide)
  have Z482:=m.lowC 9 0 [8,11,13,25,41] (by decide)
  have Z483:=m.lowC 9 0 [8,11,1,25,41] (by decide)
  have Z484:=m.lowC 9 0 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z518:=m.upC 10 0 [11,14,26] (by decide)
  have Z519:=m.upC 10 0 [11,14,42] (by decide)
  have Z520:=m.upC 10 0 [11,2,26] (by decide)
  have Z522:=m.upC 10 0 [11,26,42] (by decide)
  have Z529:=m.upC 10 0 [14,2,26] (by decide)
  have Z531:=m.upC 10 0 [14,26,42] (by decide)
  have Z533:=m.lowC 10 0 [11,8,14,2,26] (by decide)
  have Z534:=m.lowC 10 0 [11,8,14,2,42] (by decide)
  have Z535:=m.lowC 10 0 [11,8,14,26,42] (by decide)
  have Z536:=m.lowC 10 0 [11,8,2,26,42] (by decide)
  have Z537:=m.lowC 10 0 [11,14,2,26,42] (by decide)
  have Z538:=m.lowC 10 0 [8,14,2,26,42] (by decide)
  have Z550:=m.upC 10 1 [8,14,26] (by decide)
  have Z551:=m.upC 10 1 [8,14,42] (by decide)
  have Z554:=m.upC 10 1 [8,26,42] (by decide)
  have Z555:=m.upC 10 1 [14,2,26] (by decide)
  have Z556:=m.upC 10 1 [14,2,42] (by decide)
  have Z557:=m.upC 10 1 [14,26,42] (by decide)
  have Z559:=m.lowC 10 1 [11,8,14,2,26] (by decide)
  have Z560:=m.lowC 10 1 [11,8,14,2,42] (by decide)
  have Z561:=m.lowC 10 1 [11,8,14,26,42] (by decide)
  have Z562:=m.lowC 10 1 [11,8,2,26,42] (by decide)
  have Z563:=m.lowC 10 1 [11,14,2,26,42] (by decide)
  have Z564:=m.lowC 10 1 [8,14,2,26,42] (by decide)
  have Z566:=m.upC 11 0 [10,9,15] (by decide)
  have Z569:=m.upC 11 0 [10,9,43] (by decide)
  have Z572:=m.upC 11 0 [10,15,43] (by decide)
  have Z578:=m.upC 11 0 [9,15,43] (by decide)
  have Z590:=m.lowC 11 0 [10,15,3,27,43] (by decide)
  have Z622:=m.upC 12 0 [13,14,44] (by decide)
  have Z634:=m.upC 12 0 [14,28,44] (by decide)
  have Z648:=m.upC 12 1 [13,14,44] (by decide)
  have Z651:=m.upC 12 1 [13,8,44] (by decide)
  have Z654:=m.upC 12 1 [13,28,44] (by decide)
  have Z657:=m.upC 12 1 [14,8,44] (by decide)
  have Z659:=m.upC 12 1 [14,4,44] (by decide)
  have Z660:=m.upC 12 1 [14,28,44] (by decide)
  have Z663:=m.upC 12 1 [8,28,44] (by decide)
  have Z665:=m.lowC 12 1 [13,14,8,4,28] (by decide)
  have Z671:=m.sepC 13 (by decide)
  have Z676:=m.upC 13 0 [12,9,5] (by decide)
  have Z682:=m.upC 13 0 [15,9,5] (by decide)
  have Z683:=m.upC 13 0 [15,9,29] (by decide)
  have Z685:=m.upC 13 0 [15,5,29] (by decide)
  have Z688:=m.upC 13 0 [9,5,29] (by decide)
  have Z695:=m.lowC 13 0 [12,15,5,29,45] (by decide)
  have Z699:=m.upC 13 1 [12,15,5] (by decide)
  have Z700:=m.upC 13 1 [12,15,29] (by decide)
  have Z705:=m.upC 13 1 [12,5,29] (by decide)
  have Z711:=m.upC 13 1 [15,5,29] (by decide)
  have Z712:=m.upC 13 1 [15,5,45] (by decide)
  have Z713:=m.upC 13 1 [15,29,45] (by decide)
  have Z717:=m.upC 13 1 [5,29,45] (by decide)
  have Z718:=m.lowC 13 1 [12,15,9,5,29] (by decide)
  have Z719:=m.lowC 13 1 [12,15,9,5,45] (by decide)
  have Z720:=m.lowC 13 1 [12,15,9,29,45] (by decide)
  have Z722:=m.lowC 13 1 [12,9,5,29,45] (by decide)
  have Z723:=m.lowC 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=m.upC 14 0 [15,10,6] (by decide)
  have Z730:=m.upC 14 0 [15,10,30] (by decide)
  have Z732:=m.upC 14 0 [15,6,30] (by decide)
  have Z741:=m.upC 14 0 [10,6,30] (by decide)
  have Z745:=m.lowC 14 0 [15,12,10,6,30] (by decide)
  have Z746:=m.lowC 14 0 [15,12,10,6,46] (by decide)
  have Z748:=m.lowC 14 0 [15,12,6,30,46] (by decide)
  have Z749:=m.lowC 14 0 [15,10,6,30,46] (by decide)
  have Z751:=m.upC 14 1 [15,12,10] (by decide)
  have Z752:=m.upC 14 1 [15,12,6] (by decide)
  have Z753:=m.upC 14 1 [15,12,30] (by decide)
  have Z755:=m.upC 14 1 [15,10,6] (by decide)
  have Z756:=m.upC 14 1 [15,10,30] (by decide)
  have Z757:=m.upC 14 1 [15,10,46] (by decide)
  have Z758:=m.upC 14 1 [15,6,30] (by decide)
  have Z759:=m.upC 14 1 [15,6,46] (by decide)
  have Z760:=m.upC 14 1 [15,30,46] (by decide)
  have Z761:=m.upC 14 1 [12,10,6] (by decide)
  have Z762:=m.upC 14 1 [12,10,30] (by decide)
  have Z764:=m.upC 14 1 [12,6,30] (by decide)
  have Z767:=m.upC 14 1 [10,6,30] (by decide)
  have Z768:=m.upC 14 1 [10,6,46] (by decide)
  have Z769:=m.upC 14 1 [10,30,46] (by decide)
  have Z770:=m.upC 14 1 [6,30,46] (by decide)
  have Z771:=m.lowC 14 1 [15,12,10,6,30] (by decide)
  have Z772:=m.lowC 14 1 [15,12,10,6,46] (by decide)
  have Z773:=m.lowC 14 1 [15,12,10,30,46] (by decide)
  have Z774:=m.lowC 14 1 [15,12,6,30,46] (by decide)
  have Z775:=m.lowC 14 1 [15,10,6,30,46] (by decide)
  have Z776:=m.lowC 14 1 [12,10,6,30,46] (by decide)
  have Z777:=m.sepC 15 (by decide)
  have Z778:=m.upC 15 0 [14,13,11] (by decide)
  have Z779:=m.upC 15 0 [14,13,7] (by decide)
  have Z780:=m.upC 15 0 [14,13,31] (by decide)
  have Z781:=m.upC 15 0 [14,13,47] (by decide)
  have Z782:=m.upC 15 0 [14,11,7] (by decide)
  have Z783:=m.upC 15 0 [14,11,31] (by decide)
  have Z784:=m.upC 15 0 [14,11,47] (by decide)
  have Z785:=m.upC 15 0 [14,7,31] (by decide)
  have Z786:=m.upC 15 0 [14,7,47] (by decide)
  have Z788:=m.upC 15 0 [13,11,7] (by decide)
  have Z790:=m.upC 15 0 [13,11,47] (by decide)
  have Z794:=m.upC 15 0 [11,7,31] (by decide)
  have Z795:=m.upC 15 0 [11,7,47] (by decide)
  have Z796:=m.upC 15 0 [11,31,47] (by decide)
  have Z797:=m.upC 15 0 [7,31,47] (by decide)
  have Z798:=m.lowC 15 0 [14,13,11,7,31] (by decide)
  have Z799:=m.lowC 15 0 [14,13,11,7,47] (by decide)
  have Z800:=m.lowC 15 0 [14,13,11,31,47] (by decide)
  have Z802:=m.lowC 15 0 [14,11,7,31,47] (by decide)
  have Z803:=m.lowC 15 0 [13,11,7,31,47] (by decide)
  have Z805:=m.upC 15 1 [14,13,7] (by decide)
  have Z806:=m.upC 15 1 [14,13,31] (by decide)
  have Z807:=m.upC 15 1 [14,13,47] (by decide)
  have Z811:=m.upC 15 1 [14,7,31] (by decide)
  have Z812:=m.upC 15 1 [14,7,47] (by decide)
  have Z813:=m.upC 15 1 [14,31,47] (by decide)
  have Z817:=m.upC 15 1 [13,7,31] (by decide)
  have Z818:=m.upC 15 1 [13,7,47] (by decide)
  have Z819:=m.upC 15 1 [13,31,47] (by decide)
  have Z823:=m.upC 15 1 [7,31,47] (by decide)
  have Z824:=m.lowC 15 1 [14,13,11,7,31] (by decide)
  have Z825:=m.lowC 15 1 [14,13,11,7,47] (by decide)
  have Z826:=m.lowC 15 1 [14,13,11,31,47] (by decide)
  have Z827:=m.lowC 15 1 [14,13,7,31,47] (by decide)
  have Z828:=m.lowC 15 1 [14,11,7,31,47] (by decide)
  have Z829:=m.lowC 15 1 [13,11,7,31,47] (by decide)
  have Z849:=m.upC 16 0 [20,0,48] (by decide)
  have Z866:=m.upC 16 1 [17,0,48] (by decide)
  have Z872:=m.upC 16 1 [18,0,48] (by decide)
  have Z920:=m.upC 17 1 [19,21,25] (by decide)
  have Z921:=m.upC 17 1 [19,21,1] (by decide)
  have Z923:=m.upC 17 1 [19,25,1] (by decide)
  have Z934:=m.lowC 17 1 [16,21,25,1,49] (by decide)
  have Z967:=m.upC 18 1 [19,22,26] (by decide)
  have Z968:=m.upC 18 1 [19,22,2] (by decide)
  have Z969:=m.upC 18 1 [19,22,50] (by decide)
  have Z970:=m.upC 18 1 [19,26,2] (by decide)
  have Z988:=m.lowC 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.pinC 19 0 (by decide)
  have Z990:=m.pinC 19 1 (by decide)
  have Z1000:=m.upC 19 0 [23,27] (by decide)
  have Z1007:=m.upC 19 1 [18,17] (by decide)
  have Z1008:=m.upC 19 1 [18,23] (by decide)
  have Z1009:=m.upC 19 1 [18,27] (by decide)
  have Z1010:=m.upC 19 1 [18,3] (by decide)
  have Z1011:=m.upC 19 1 [18,51] (by decide)
  have Z1012:=m.upC 19 1 [17,23] (by decide)
  have Z1013:=m.upC 19 1 [17,27] (by decide)
  have Z1014:=m.upC 19 1 [17,3] (by decide)
  have Z1015:=m.upC 19 1 [17,51] (by decide)
  have Z1016:=m.upC 19 1 [23,27] (by decide)
  have Z1017:=m.upC 19 1 [23,3] (by decide)
  have Z1018:=m.upC 19 1 [23,51] (by decide)
  have Z1019:=m.upC 19 1 [27,3] (by decide)
  have Z1020:=m.upC 19 1 [27,51] (by decide)
  have Z1021:=m.upC 19 1 [3,51] (by decide)
  have Z1022:=m.lowC 19 1 [18,17,23,27,3,51] (by decide)
  have Z1023:=m.sepC 20 (by decide)
  have Z1025:=m.upC 20 0 [21,22,28] (by decide)
  have Z1044:=m.lowC 20 0 [21,22,16,28,4] (by decide)
  have Z1045:=m.lowC 20 0 [21,22,16,28,52] (by decide)
  have Z1046:=m.lowC 20 0 [21,22,16,4,52] (by decide)
  have Z1047:=m.lowC 20 0 [21,22,28,4,52] (by decide)
  have Z1048:=m.lowC 20 0 [21,16,28,4,52] (by decide)
  have Z1049:=m.lowC 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=m.sepC 21 (by decide)
  have Z1080:=m.upC 21 0 [20,23,53] (by decide)
  have Z1084:=m.upC 21 0 [20,29,5] (by decide)
  have Z1085:=m.upC 21 0 [20,29,53] (by decide)
  have Z1086:=m.upC 21 0 [20,5,53] (by decide)
  have Z1096:=m.upC 21 0 [29,5,53] (by decide)
  have Z1116:=m.upC 21 1 [23,29,5] (by decide)
  have Z1117:=m.upC 21 1 [23,29,53] (by decide)
  have Z1118:=m.upC 21 1 [23,5,53] (by decide)
  have Z1119:=m.upC 21 1 [17,29,5] (by decide)
  have Z1120:=m.upC 21 1 [17,29,53] (by decide)
  have Z1121:=m.upC 21 1 [17,5,53] (by decide)
  have Z1122:=m.upC 21 1 [29,5,53] (by decide)
  have Z1123:=m.lowC 21 1 [20,23,17,29,5] (by decide)
  have Z1124:=m.lowC 21 1 [20,23,17,29,53] (by decide)
  have Z1125:=m.lowC 21 1 [20,23,17,5,53] (by decide)
  have Z1126:=m.lowC 21 1 [20,23,29,5,53] (by decide)
  have Z1129:=m.sepC 22 (by decide)
  have Z1133:=m.upC 22 0 [23,20,54] (by decide)
  have Z1142:=m.upC 22 0 [20,18,54] (by decide)
  have Z1143:=m.upC 22 0 [20,30,6] (by decide)
  have Z1144:=m.upC 22 0 [20,30,54] (by decide)
  have Z1145:=m.upC 22 0 [20,6,54] (by decide)
  have Z1149:=m.upC 22 0 [30,6,54] (by decide)
  have Z1163:=m.upC 22 1 [23,30,6] (by decide)
  have Z1164:=m.upC 22 1 [23,30,54] (by decide)
  have Z1165:=m.upC 22 1 [23,6,54] (by decide)
  have Z1172:=m.upC 22 1 [18,30,6] (by decide)
  have Z1173:=m.upC 22 1 [18,30,54] (by decide)
  have Z1174:=m.upC 22 1 [18,6,54] (by decide)
  have Z1175:=m.upC 22 1 [30,6,54] (by decide)
  have Z1176:=m.lowC 22 1 [23,20,18,30,6] (by decide)
  have Z1177:=m.lowC 22 1 [23,20,18,30,54] (by decide)
  have Z1178:=m.lowC 22 1 [23,20,18,6,54] (by decide)
  have Z1179:=m.lowC 22 1 [23,20,30,6,54] (by decide)
  have Z1180:=m.lowC 22 1 [23,18,30,6,54] (by decide)
  have Z1181:=m.lowC 22 1 [20,18,30,6,54] (by decide)
  have Z1193:=m.upC 23 0 [21,19,31] (by decide)
  have Z1199:=m.upC 23 0 [19,31,7] (by decide)
  have Z1209:=m.upC 23 1 [22,21,19] (by decide)
  have Z1213:=m.upC 23 1 [22,19,31] (by decide)
  have Z1214:=m.upC 23 1 [22,19,7] (by decide)
  have Z1215:=m.upC 23 1 [22,19,55] (by decide)
  have Z1219:=m.upC 23 1 [21,19,31] (by decide)
  have Z1220:=m.upC 23 1 [21,19,7] (by decide)
  have Z1221:=m.upC 23 1 [21,19,55] (by decide)
  have Z1225:=m.upC 23 1 [19,31,7] (by decide)
  have Z1226:=m.upC 23 1 [19,31,55] (by decide)
  have Z1227:=m.upC 23 1 [19,7,55] (by decide)
  have Z1232:=m.lowC 23 1 [22,21,31,7,55] (by decide)
  have Z1235:=m.sepC 24 (by decide)
  have Z1236:=m.upC 24 0 [25,26,28] (by decide)
  have Z1256:=m.lowC 24 0 [25,26,28,16,8] (by decide)
  have Z1257:=m.lowC 24 0 [25,26,28,16,56] (by decide)
  have Z1259:=m.lowC 24 0 [25,26,16,8,56] (by decide)
  have Z1260:=m.lowC 24 0 [25,28,16,8,56] (by decide)
  have Z1261:=m.lowC 24 0 [26,28,16,8,56] (by decide)
  have Z1288:=m.sepC 25 (by decide)
  have Z1291:=m.upC 25 0 [24,27,9] (by decide)
  have Z1294:=m.upC 25 0 [24,29,9] (by decide)
  have Z1295:=m.upC 25 0 [24,29,57] (by decide)
  have Z1298:=m.upC 25 0 [24,9,57] (by decide)
  have Z1307:=m.upC 25 0 [29,9,57] (by decide)
  have Z1327:=m.upC 25 1 [27,29,57] (by decide)
  have Z1332:=m.upC 25 1 [29,17,57] (by decide)
  have Z1335:=m.lowC 25 1 [24,27,29,17,9] (by decide)
  have Z1337:=m.lowC 25 1 [24,27,29,9,57] (by decide)
  have Z1338:=m.lowC 25 1 [24,27,17,9,57] (by decide)
  have Z1340:=m.lowC 25 1 [27,29,17,9,57] (by decide)
  have Z1341:=m.sepC 26 (by decide)
  have Z1353:=m.upC 26 0 [24,30,10] (by decide)
  have Z1354:=m.upC 26 0 [24,30,58] (by decide)
  have Z1357:=m.upC 26 0 [24,10,58] (by decide)
  have Z1360:=m.upC 26 0 [30,10,58] (by decide)
  have Z1373:=m.upC 26 1 [27,30,10] (by decide)
  have Z1374:=m.upC 26 1 [27,30,58] (by decide)
  have Z1377:=m.upC 26 1 [27,10,58] (by decide)
  have Z1384:=m.upC 26 1 [30,18,10] (by decide)
  have Z1385:=m.upC 26 1 [30,18,58] (by decide)
  have Z1386:=m.upC 26 1 [30,10,58] (by decide)
  have Z1387:=m.upC 26 1 [18,10,58] (by decide)
  have Z1388:=m.lowC 26 1 [27,24,30,18,10] (by decide)
  have Z1389:=m.lowC 26 1 [27,24,30,18,58] (by decide)
  have Z1390:=m.lowC 26 1 [27,24,30,10,58] (by decide)
  have Z1391:=m.lowC 26 1 [27,24,18,10,58] (by decide)
  have Z1392:=m.lowC 26 1 [27,30,18,10,58] (by decide)
  have Z1393:=m.lowC 26 1 [24,30,18,10,58] (by decide)
  have Z1402:=m.upC 27 0 [26,19,11] (by decide)
  have Z1403:=m.upC 27 0 [26,19,59] (by decide)
  have Z1405:=m.upC 27 0 [25,31,19] (by decide)
  have Z1411:=m.upC 27 0 [31,19,11] (by decide)
  have Z1414:=m.upC 27 0 [19,11,59] (by decide)
  have Z1422:=m.upC 27 1 [26,25,19] (by decide)
  have Z1425:=m.upC 27 1 [26,31,19] (by decide)
  have Z1429:=m.upC 27 1 [26,19,59] (by decide)
  have Z1431:=m.upC 27 1 [25,31,19] (by decide)
  have Z1435:=m.upC 27 1 [25,19,59] (by decide)
  have Z1438:=m.upC 27 1 [31,19,59] (by decide)
  have Z1447:=m.sepC 28 (by decide)
  have Z1448:=m.upC 28 0 [29,30,24] (by decide)
  have Z1449:=m.upC 28 0 [29,30,20] (by decide)
  have Z1452:=m.upC 28 0 [29,24,20] (by decide)
  have Z1458:=m.upC 28 0 [30,24,20] (by decide)
  have Z1476:=m.upC 28 1 [29,30,12] (by decide)
  have Z1477:=m.upC 28 1 [29,30,60] (by decide)
  have Z1494:=m.lowC 28 1 [29,30,24,20,12] (by decide)
  have Z1495:=m.lowC 28 1 [29,30,24,20,60] (by decide)
  have Z1496:=m.lowC 28 1 [29,30,24,12,60] (by decide)
  have Z1498:=m.lowC 28 1 [29,24,20,12,60] (by decide)
  have Z1499:=m.lowC 28 1 [30,24,20,12,60] (by decide)
  have Z1500:=m.sepC 29 (by decide)
  have Z1504:=m.upC 29 0 [28,31,61] (by decide)
  have Z1505:=m.upC 29 0 [28,25,21] (by decide)
  have Z1506:=m.upC 29 0 [28,25,13] (by decide)
  have Z1508:=m.upC 29 0 [28,21,13] (by decide)
  have Z1509:=m.upC 29 0 [28,21,61] (by decide)
  have Z1514:=m.upC 29 0 [31,21,13] (by decide)
  have Z1515:=m.upC 29 0 [31,21,61] (by decide)
  have Z1516:=m.upC 29 0 [31,13,61] (by decide)
  have Z1519:=m.upC 29 0 [25,13,61] (by decide)
  have Z1520:=m.upC 29 0 [21,13,61] (by decide)
  have Z1521:=m.lowC 29 0 [28,31,25,21,13] (by decide)
  have Z1522:=m.lowC 29 0 [28,31,25,21,61] (by decide)
  have Z1523:=m.lowC 29 0 [28,31,25,13,61] (by decide)
  have Z1524:=m.lowC 29 0 [28,31,21,13,61] (by decide)
  have Z1525:=m.lowC 29 0 [28,25,21,13,61] (by decide)
  have Z1526:=m.lowC 29 0 [31,25,21,13,61] (by decide)
  have Z1527:=m.upC 29 1 [28,31,25] (by decide)
  have Z1528:=m.upC 29 1 [28,31,21] (by decide)
  have Z1530:=m.upC 29 1 [28,31,61] (by decide)
  have Z1532:=m.upC 29 1 [28,25,13] (by decide)
  have Z1534:=m.upC 29 1 [28,21,13] (by decide)
  have Z1536:=m.upC 29 1 [28,13,61] (by decide)
  have Z1537:=m.upC 29 1 [31,25,21] (by decide)
  have Z1538:=m.upC 29 1 [31,25,13] (by decide)
  have Z1539:=m.upC 29 1 [31,25,61] (by decide)
  have Z1541:=m.upC 29 1 [31,21,61] (by decide)
  have Z1542:=m.upC 29 1 [31,13,61] (by decide)
  have Z1543:=m.upC 29 1 [25,21,13] (by decide)
  have Z1545:=m.upC 29 1 [25,13,61] (by decide)
  have Z1546:=m.upC 29 1 [21,13,61] (by decide)
  have Z1547:=m.lowC 29 1 [28,31,25,21,13] (by decide)
  have Z1548:=m.lowC 29 1 [28,31,25,21,61] (by decide)
  have Z1549:=m.lowC 29 1 [28,31,25,13,61] (by decide)
  have Z1550:=m.lowC 29 1 [28,31,21,13,61] (by decide)
  have Z1551:=m.lowC 29 1 [28,25,21,13,61] (by decide)
  have Z1552:=m.lowC 29 1 [31,25,21,13,61] (by decide)
  have Z1553:=m.sepC 30 (by decide)
  have Z1554:=m.upC 30 0 [31,28,26] (by decide)
  have Z1555:=m.upC 30 0 [31,28,22] (by decide)
  have Z1556:=m.upC 30 0 [31,28,14] (by decide)
  have Z1557:=m.upC 30 0 [31,28,62] (by decide)
  have Z1558:=m.upC 30 0 [31,26,22] (by decide)
  have Z1559:=m.upC 30 0 [31,26,14] (by decide)
  have Z1560:=m.upC 30 0 [31,26,62] (by decide)
  have Z1561:=m.upC 30 0 [31,22,14] (by decide)
  have Z1562:=m.upC 30 0 [31,22,62] (by decide)
  have Z1563:=m.upC 30 0 [31,14,62] (by decide)
  have Z1564:=m.upC 30 0 [28,26,22] (by decide)
  have Z1565:=m.upC 30 0 [28,26,14] (by decide)
  have Z1566:=m.upC 30 0 [28,26,62] (by decide)
  have Z1568:=m.upC 30 0 [28,22,62] (by decide)
  have Z1569:=m.upC 30 0 [28,14,62] (by decide)
  have Z1571:=m.upC 30 0 [26,22,62] (by decide)
  have Z1572:=m.upC 30 0 [26,14,62] (by decide)
  have Z1573:=m.upC 30 0 [22,14,62] (by decide)
  have Z1574:=m.lowC 30 0 [31,28,26,22,14] (by decide)
  have Z1575:=m.lowC 30 0 [31,28,26,22,62] (by decide)
  have Z1576:=m.lowC 30 0 [31,28,26,14,62] (by decide)
  have Z1577:=m.lowC 30 0 [31,28,22,14,62] (by decide)
  have Z1578:=m.lowC 30 0 [31,26,22,14,62] (by decide)
  have Z1579:=m.lowC 30 0 [28,26,22,14,62] (by decide)
  have Z1582:=m.upC 30 1 [31,28,14] (by decide)
  have Z1583:=m.upC 30 1 [31,28,62] (by decide)
  have Z1584:=m.upC 30 1 [31,26,22] (by decide)
  have Z1585:=m.upC 30 1 [31,26,14] (by decide)
  have Z1586:=m.upC 30 1 [31,26,62] (by decide)
  have Z1587:=m.upC 30 1 [31,22,14] (by decide)
  have Z1588:=m.upC 30 1 [31,22,62] (by decide)
  have Z1589:=m.upC 30 1 [31,14,62] (by decide)
  have Z1590:=m.upC 30 1 [28,26,22] (by decide)
  have Z1591:=m.upC 30 1 [28,26,14] (by decide)
  have Z1593:=m.upC 30 1 [28,22,14] (by decide)
  have Z1594:=m.upC 30 1 [28,22,62] (by decide)
  have Z1595:=m.upC 30 1 [28,14,62] (by decide)
  have Z1596:=m.upC 30 1 [26,22,14] (by decide)
  have Z1597:=m.upC 30 1 [26,22,62] (by decide)
  have Z1598:=m.upC 30 1 [26,14,62] (by decide)
  have Z1599:=m.upC 30 1 [22,14,62] (by decide)
  have Z1600:=m.lowC 30 1 [31,28,26,22,14] (by decide)
  have Z1601:=m.lowC 30 1 [31,28,26,22,62] (by decide)
  have Z1602:=m.lowC 30 1 [31,28,26,14,62] (by decide)
  have Z1603:=m.lowC 30 1 [31,28,22,14,62] (by decide)
  have Z1604:=m.lowC 30 1 [31,26,22,14,62] (by decide)
  have Z1605:=m.lowC 30 1 [28,26,22,14,62] (by decide)
  have Z1606:=m.sepC 31 (by decide)
  have Z1609:=m.upC 31 0 [30,29,15] (by decide)
  have Z1610:=m.upC 31 0 [30,29,63] (by decide)
  have Z1616:=m.upC 31 0 [30,15,63] (by decide)
  have Z1622:=m.upC 31 0 [29,15,63] (by decide)
  have Z1627:=m.lowC 31 0 [30,29,27,23,15] (by decide)
  have Z1629:=m.lowC 31 0 [30,29,27,15,63] (by decide)
  have Z1630:=m.lowC 31 0 [30,29,23,15,63] (by decide)
  have Z1631:=m.lowC 31 0 [30,27,23,15,63] (by decide)
  have Z1632:=m.lowC 31 0 [29,27,23,15,63] (by decide)
  have Z1633:=m.upC 31 1 [30,29,27] (by decide)
  have Z1634:=m.upC 31 1 [30,29,23] (by decide)
  have Z1635:=m.upC 31 1 [30,29,15] (by decide)
  have Z1636:=m.upC 31 1 [30,29,63] (by decide)
  have Z1638:=m.upC 31 1 [30,27,15] (by decide)
  have Z1640:=m.upC 31 1 [30,23,15] (by decide)
  have Z1642:=m.upC 31 1 [30,15,63] (by decide)
  have Z1644:=m.upC 31 1 [29,27,15] (by decide)
  have Z1646:=m.upC 31 1 [29,23,15] (by decide)
  have Z1647:=m.upC 31 1 [29,23,63] (by decide)
  have Z1648:=m.upC 31 1 [29,15,63] (by decide)
  have Z1654:=m.lowC 31 1 [30,29,27,23,63] (by decide)
  have Z1655:=m.lowC 31 1 [30,29,27,15,63] (by decide)
  have Z1656:=m.lowC 31 1 [30,29,23,15,63] (by decide)
  have Z1657:=m.lowC 31 1 [30,27,23,15,63] (by decide)
  have Z1658:=m.lowC 31 1 [29,27,23,15,63] (by decide)
  have Z1669:=m.upC 32 0 [33,48,0] (by decide)
  have Z1679:=m.upC 32 0 [40,48,0] (by decide)
  have Z1701:=m.upC 32 1 [34,48,0] (by decide)
  have Z1712:=m.sepC 33 (by decide)
  have Z1723:=m.upC 33 0 [35,37,41] (by decide)
  have Z1724:=m.upC 33 0 [35,37,49] (by decide)
  have Z1726:=m.upC 33 0 [35,41,49] (by decide)
  have Z1733:=m.lowC 33 0 [32,35,37,41,49] (by decide)
  have Z1734:=m.lowC 33 0 [32,35,37,41,1] (by decide)
  have Z1735:=m.lowC 33 0 [32,35,37,49,1] (by decide)
  have Z1736:=m.lowC 33 0 [32,35,41,49,1] (by decide)
  have Z1737:=m.lowC 33 0 [32,37,41,49,1] (by decide)
  have Z1750:=m.upC 33 1 [35,37,49] (by decide)
  have Z1751:=m.upC 33 1 [35,37,1] (by decide)
  have Z1754:=m.upC 33 1 [35,49,1] (by decide)
  have Z1759:=m.lowC 33 1 [32,35,37,41,49] (by decide)
  have Z1760:=m.lowC 33 1 [32,35,37,41,1] (by decide)
  have Z1761:=m.lowC 33 1 [32,35,37,49,1] (by decide)
  have Z1762:=m.lowC 33 1 [32,35,41,49,1] (by decide)
  have Z1763:=m.lowC 33 1 [32,37,41,49,1] (by decide)
  have Z1796:=m.upC 34 1 [35,38,42] (by decide)
  have Z1797:=m.upC 34 1 [35,38,50] (by decide)
  have Z1798:=m.upC 34 1 [35,38,2] (by decide)
  have Z1799:=m.upC 34 1 [35,42,50] (by decide)
  have Z1800:=m.upC 34 1 [35,42,2] (by decide)
  have Z1808:=m.upC 34 1 [38,42,50] (by decide)
  have Z1809:=m.upC 34 1 [38,42,2] (by decide)
  have Z1811:=m.upC 34 1 [42,50,2] (by decide)
  have Z1812:=m.lowC 34 1 [35,32,38,42,50] (by decide)
  have Z1813:=m.lowC 34 1 [35,32,38,42,2] (by decide)
  have Z1814:=m.lowC 34 1 [35,32,38,50,2] (by decide)
  have Z1815:=m.lowC 34 1 [35,32,42,50,2] (by decide)
  have Z1817:=m.lowC 34 1 [32,38,42,50,2] (by decide)
  have Z1818:=m.sepC 35 (by decide)
  have Z1829:=m.upC 35 0 [33,39,43] (by decide)
  have Z1840:=m.lowC 35 0 [34,33,39,43,3] (by decide)
  have Z1843:=m.lowC 35 0 [34,39,43,51,3] (by decide)
  have Z1844:=m.lowC 35 0 [33,39,43,51,3] (by decide)
  have Z1845:=m.upC 35 1 [34,33,39] (by decide)
  have Z1846:=m.upC 35 1 [34,33,43] (by decide)
  have Z1847:=m.upC 35 1 [34,33,51] (by decide)
  have Z1848:=m.upC 35 1 [34,33,3] (by decide)
  have Z1849:=m.upC 35 1 [34,39,43] (by decide)
  have Z1850:=m.upC 35 1 [34,39,51] (by decide)
  have Z1851:=m.upC 35 1 [34,39,3] (by decide)
  have Z1852:=m.upC 35 1 [34,43,51] (by decide)
  have Z1853:=m.upC 35 1 [34,43,3] (by decide)
  have Z1855:=m.upC 35 1 [33,39,43] (by decide)
  have Z1858:=m.upC 35 1 [33,43,51] (by decide)
  have Z1870:=m.lowC 35 1 [33,39,43,51,3] (by decide)
  have Z1871:=m.sepC 36 (by decide)
  have Z1873:=m.upC 36 0 [37,38,44] (by decide)
  have Z1899:=m.upC 36 1 [37,38,44] (by decide)
  have Z1905:=m.upC 36 1 [37,44,52] (by decide)
  have Z1906:=m.upC 36 1 [37,44,4] (by decide)
  have Z1911:=m.upC 36 1 [38,44,52] (by decide)
  have Z1912:=m.upC 36 1 [38,44,4] (by decide)
  have Z1920:=m.lowC 36 1 [37,38,32,52,4] (by decide)
  have Z1924:=m.sepC 37 (by decide)
  have Z1928:=m.upC 37 0 [36,39,5] (by decide)
  have Z1936:=m.upC 37 0 [39,33,53] (by decide)
  have Z1937:=m.upC 37 0 [39,33,5] (by decide)
  have Z1938:=m.upC 37 0 [39,45,53] (by decide)
  have Z1940:=m.upC 37 0 [39,53,5] (by decide)
  have Z1943:=m.upC 37 0 [33,53,5] (by decide)
  have Z1944:=m.upC 37 0 [45,53,5] (by decide)
  have Z1949:=m.lowC 37 0 [36,33,45,53,5] (by decide)
  have Z1951:=m.upC 37 1 [36,39,33] (by decide)
  have Z1953:=m.upC 37 1 [36,39,53] (by decide)
  have Z1954:=m.upC 37 1 [36,39,5] (by decide)
  have Z1956:=m.upC 37 1 [36,33,53] (by decide)
  have Z1957:=m.upC 37 1 [36,33,5] (by decide)
  have Z1960:=m.upC 37 1 [36,53,5] (by decide)
  have Z1961:=m.upC 37 1 [39,33,45] (by decide)
  have Z1962:=m.upC 37 1 [39,33,53] (by decide)
  have Z1963:=m.upC 37 1 [39,33,5] (by decide)
  have Z1964:=m.upC 37 1 [39,45,53] (by decide)
  have Z1965:=m.upC 37 1 [39,45,5] (by decide)
  have Z1966:=m.upC 37 1 [39,53,5] (by decide)
  have Z1967:=m.upC 37 1 [33,45,53] (by decide)
  have Z1968:=m.upC 37 1 [33,45,5] (by decide)
  have Z1969:=m.upC 37 1 [33,53,5] (by decide)
  have Z1970:=m.upC 37 1 [45,53,5] (by decide)
  have Z1971:=m.lowC 37 1 [36,39,33,45,53] (by decide)
  have Z1972:=m.lowC 37 1 [36,39,33,45,5] (by decide)
  have Z1973:=m.lowC 37 1 [36,39,33,53,5] (by decide)
  have Z1974:=m.lowC 37 1 [36,39,45,53,5] (by decide)
  have Z1975:=m.lowC 37 1 [36,33,45,53,5] (by decide)
  have Z1976:=m.lowC 37 1 [39,33,45,53,5] (by decide)
  have Z1977:=m.sepC 38 (by decide)
  have Z1985:=m.upC 38 0 [39,46,54] (by decide)
  have Z1987:=m.upC 38 0 [39,54,6] (by decide)
  have Z1993:=m.upC 38 0 [36,54,6] (by decide)
  have Z1997:=m.upC 38 0 [46,54,6] (by decide)
  have Z1998:=m.lowC 38 0 [39,36,34,46,54] (by decide)
  have Z2003:=m.lowC 38 0 [36,34,46,54,6] (by decide)
  have Z2004:=m.upC 38 1 [39,36,34] (by decide)
  have Z2006:=m.upC 38 1 [39,36,54] (by decide)
  have Z2008:=m.upC 38 1 [39,34,46] (by decide)
  have Z2009:=m.upC 38 1 [39,34,54] (by decide)
  have Z2010:=m.upC 38 1 [39,34,6] (by decide)
  have Z2013:=m.upC 38 1 [39,54,6] (by decide)
  have Z2015:=m.upC 38 1 [36,34,54] (by decide)
  have Z2016:=m.upC 38 1 [36,34,6] (by decide)
  have Z2019:=m.upC 38 1 [36,54,6] (by decide)
  have Z2020:=m.upC 38 1 [34,46,54] (by decide)
  have Z2021:=m.upC 38 1 [34,46,6] (by decide)
  have Z2022:=m.upC 38 1 [34,54,6] (by decide)
  have Z2023:=m.upC 38 1 [46,54,6] (by decide)
  have Z2027:=m.lowC 38 1 [39,36,46,54,6] (by decide)
  have Z2030:=m.sepC 39 (by decide)
  have Z2031:=m.upC 39 0 [38,37,35] (by decide)
  have Z2032:=m.upC 39 0 [38,37,47] (by decide)
  have Z2034:=m.upC 39 0 [38,37,7] (by decide)
  have Z2035:=m.upC 39 0 [38,35,47] (by decide)
  have Z2037:=m.upC 39 0 [38,35,7] (by decide)
  have Z2039:=m.upC 39 0 [38,47,7] (by decide)
  have Z2041:=m.upC 39 0 [37,35,47] (by decide)
  have Z2043:=m.upC 39 0 [37,35,7] (by decide)
  have Z2045:=m.upC 39 0 [37,47,7] (by decide)
  have Z2048:=m.upC 39 0 [35,47,7] (by decide)
  have Z2051:=m.lowC 39 0 [38,37,35,47,55] (by decide)
  have Z2052:=m.lowC 39 0 [38,37,35,47,7] (by decide)
  have Z2053:=m.lowC 39 0 [38,37,35,55,7] (by decide)
  have Z2054:=m.lowC 39 0 [38,37,47,55,7] (by decide)
  have Z2055:=m.lowC 39 0 [38,35,47,55,7] (by decide)
  have Z2056:=m.lowC 39 0 [37,35,47,55,7] (by decide)
  have Z2057:=m.upC 39 1 [38,37,35] (by decide)
  have Z2058:=m.upC 39 1 [38,37,47] (by decide)
  have Z2059:=m.upC 39 1 [38,37,55] (by decide)
  have Z2060:=m.upC 39 1 [38,37,7] (by decide)
  have Z2061:=m.upC 39 1 [38,35,47] (by decide)
  have Z2062:=m.upC 39 1 [38,35,55] (by decide)
  have Z2063:=m.upC 39 1 [38,35,7] (by decide)
  have Z2064:=m.upC 39 1 [38,47,55] (by decide)
  have Z2065:=m.upC 39 1 [38,47,7] (by decide)
  have Z2066:=m.upC 39 1 [38,55,7] (by decide)
  have Z2067:=m.upC 39 1 [37,35,47] (by decide)
  have Z2068:=m.upC 39 1 [37,35,55] (by decide)
  have Z2069:=m.upC 39 1 [37,35,7] (by decide)
  have Z2070:=m.upC 39 1 [37,47,55] (by decide)
  have Z2071:=m.upC 39 1 [37,47,7] (by decide)
  have Z2072:=m.upC 39 1 [37,55,7] (by decide)
  have Z2073:=m.upC 39 1 [35,47,55] (by decide)
  have Z2074:=m.upC 39 1 [35,47,7] (by decide)
  have Z2075:=m.upC 39 1 [35,55,7] (by decide)
  have Z2076:=m.upC 39 1 [47,55,7] (by decide)
  have Z2077:=m.lowC 39 1 [38,37,35,47,55] (by decide)
  have Z2078:=m.lowC 39 1 [38,37,35,47,7] (by decide)
  have Z2079:=m.lowC 39 1 [38,37,35,55,7] (by decide)
  have Z2080:=m.lowC 39 1 [38,37,47,55,7] (by decide)
  have Z2081:=m.lowC 39 1 [38,35,47,55,7] (by decide)
  have Z2082:=m.lowC 39 1 [37,35,47,55,7] (by decide)
  have Z2084:=m.upC 40 0 [41,42,44] (by decide)
  have Z2121:=m.upC 40 1 [42,44,56] (by decide)
  have Z2122:=m.upC 40 1 [42,44,8] (by decide)
  have Z2128:=m.upC 40 1 [44,56,8] (by decide)
  have Z2133:=m.lowC 40 1 [41,42,32,56,8] (by decide)
  have Z2140:=m.upC 41 0 [40,43,9] (by decide)
  have Z2150:=m.upC 41 0 [43,33,57] (by decide)
  have Z2151:=m.upC 41 0 [43,33,9] (by decide)
  have Z2152:=m.upC 41 0 [43,57,9] (by decide)
  have Z2156:=m.upC 41 0 [33,57,9] (by decide)
  have Z2189:=m.sepC 42 (by decide)
  have Z2196:=m.upC 42 0 [43,46,10] (by decide)
  have Z2199:=m.upC 42 0 [43,58,10] (by decide)
  have Z2212:=m.lowC 42 0 [43,40,46,58,10] (by decide)
  have Z2217:=m.upC 42 1 [43,40,34] (by decide)
  have Z2218:=m.upC 42 1 [43,40,58] (by decide)
  have Z2219:=m.upC 42 1 [43,40,10] (by decide)
  have Z2220:=m.upC 42 1 [43,46,34] (by decide)
  have Z2221:=m.upC 42 1 [43,46,58] (by decide)
  have Z2223:=m.upC 42 1 [43,34,58] (by decide)
  have Z2224:=m.upC 42 1 [43,34,10] (by decide)
  have Z2225:=m.upC 42 1 [43,58,10] (by decide)
  have Z2229:=m.upC 42 1 [40,34,58] (by decide)
  have Z2230:=m.upC 42 1 [40,34,10] (by decide)
  have Z2232:=m.upC 42 1 [46,34,58] (by decide)
  have Z2233:=m.upC 42 1 [46,34,10] (by decide)
  have Z2235:=m.upC 42 1 [34,58,10] (by decide)
  have Z2238:=m.lowC 42 1 [43,40,46,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2243:=m.upC 43 0 [42,41,47] (by decide)
  have Z2244:=m.upC 43 0 [42,41,35] (by decide)
  have Z2245:=m.upC 43 0 [42,41,59] (by decide)
  have Z2246:=m.upC 43 0 [42,41,11] (by decide)
  have Z2247:=m.upC 43 0 [42,47,35] (by decide)
  have Z2248:=m.upC 43 0 [42,47,59] (by decide)
  have Z2249:=m.upC 43 0 [42,47,11] (by decide)
  have Z2250:=m.upC 43 0 [42,35,59] (by decide)
  have Z2251:=m.upC 43 0 [42,35,11] (by decide)
  have Z2252:=m.upC 43 0 [42,59,11] (by decide)
  have Z2253:=m.upC 43 0 [41,47,35] (by decide)
  have Z2254:=m.upC 43 0 [41,47,59] (by decide)
  have Z2255:=m.upC 43 0 [41,47,11] (by decide)
  have Z2256:=m.upC 43 0 [41,35,59] (by decide)
  have Z2257:=m.upC 43 0 [41,35,11] (by decide)
  have Z2258:=m.upC 43 0 [41,59,11] (by decide)
  have Z2259:=m.upC 43 0 [47,35,59] (by decide)
  have Z2260:=m.upC 43 0 [47,35,11] (by decide)
  have Z2261:=m.upC 43 0 [47,59,11] (by decide)
  have Z2262:=m.upC 43 0 [35,59,11] (by decide)
  have Z2263:=m.lowC 43 0 [42,41,47,35,59] (by decide)
  have Z2264:=m.lowC 43 0 [42,41,47,35,11] (by decide)
  have Z2265:=m.lowC 43 0 [42,41,47,59,11] (by decide)
  have Z2266:=m.lowC 43 0 [42,41,35,59,11] (by decide)
  have Z2267:=m.lowC 43 0 [42,47,35,59,11] (by decide)
  have Z2268:=m.lowC 43 0 [41,47,35,59,11] (by decide)
  have Z2273:=m.upC 43 1 [42,47,35] (by decide)
  have Z2274:=m.upC 43 1 [42,47,59] (by decide)
  have Z2276:=m.upC 43 1 [42,35,59] (by decide)
  have Z2285:=m.upC 43 1 [47,35,59] (by decide)
  have Z2290:=m.lowC 43 1 [42,41,47,35,11] (by decide)
  have Z2291:=m.lowC 43 1 [42,41,47,59,11] (by decide)
  have Z2292:=m.lowC 43 1 [42,41,35,59,11] (by decide)
  have Z2293:=m.lowC 43 1 [42,47,35,59,11] (by decide)
  have Z2294:=m.lowC 43 1 [41,47,35,59,11] (by decide)
  have Z2295:=m.pinC 44 0 (by decide)
  have Z2296:=m.pinC 44 1 (by decide)
  have Z2299:=m.upC 44 0 [45,36] (by decide)
  have Z2305:=m.upC 44 0 [46,12] (by decide)
  have Z2312:=m.lowC 44 0 [45,46,40,36,60,12] (by decide)
  have Z2313:=m.upC 44 1 [45,46] (by decide)
  have Z2314:=m.upC 44 1 [45,40] (by decide)
  have Z2315:=m.upC 44 1 [45,36] (by decide)
  have Z2316:=m.upC 44 1 [45,60] (by decide)
  have Z2317:=m.upC 44 1 [45,12] (by decide)
  have Z2318:=m.upC 44 1 [46,40] (by decide)
  have Z2319:=m.upC 44 1 [46,36] (by decide)
  have Z2320:=m.upC 44 1 [46,60] (by decide)
  have Z2321:=m.upC 44 1 [46,12] (by decide)
  have Z2322:=m.upC 44 1 [40,36] (by decide)
  have Z2323:=m.upC 44 1 [40,60] (by decide)
  have Z2324:=m.upC 44 1 [40,12] (by decide)
  have Z2325:=m.upC 44 1 [36,60] (by decide)
  have Z2326:=m.upC 44 1 [36,12] (by decide)
  have Z2327:=m.upC 44 1 [60,12] (by decide)
  have Z2328:=m.lowC 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2330:=m.upC 45 0 [44,47,41] (by decide)
  have Z2331:=m.upC 45 0 [44,47,37] (by decide)
  have Z2332:=m.upC 45 0 [44,47,61] (by decide)
  have Z2335:=m.upC 45 0 [44,41,61] (by decide)
  have Z2357:=m.upC 45 1 [44,47,37] (by decide)
  have Z2358:=m.upC 45 1 [44,47,61] (by decide)
  have Z2359:=m.upC 45 1 [44,47,13] (by decide)
  have Z2363:=m.upC 45 1 [44,37,61] (by decide)
  have Z2364:=m.upC 45 1 [44,37,13] (by decide)
  have Z2365:=m.upC 45 1 [44,61,13] (by decide)
  have Z2381:=m.lowC 45 1 [47,41,37,61,13] (by decide)
  have Z2383:=m.upC 46 0 [47,44,42] (by decide)
  have Z2384:=m.upC 46 0 [47,44,38] (by decide)
  have Z2385:=m.upC 46 0 [47,44,62] (by decide)
  have Z2396:=m.upC 46 0 [44,38,62] (by decide)
  have Z2397:=m.upC 46 0 [44,38,14] (by decide)
  have Z2398:=m.upC 46 0 [44,62,14] (by decide)
  have Z2409:=m.upC 46 1 [47,44,42] (by decide)
  have Z2410:=m.upC 46 1 [47,44,38] (by decide)
  have Z2411:=m.upC 46 1 [47,44,62] (by decide)
  have Z2412:=m.upC 46 1 [47,44,14] (by decide)
  have Z2419:=m.upC 46 1 [44,42,38] (by decide)
  have Z2420:=m.upC 46 1 [44,42,62] (by decide)
  have Z2421:=m.upC 46 1 [44,42,14] (by decide)
  have Z2422:=m.upC 46 1 [44,38,62] (by decide)
  have Z2423:=m.upC 46 1 [44,38,14] (by decide)
  have Z2424:=m.upC 46 1 [44,62,14] (by decide)
  have Z2433:=m.lowC 46 1 [47,42,38,62,14] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2440:=m.upC 47 0 [46,43,39] (by decide)
  have Z2446:=m.upC 47 0 [45,43,39] (by decide)
  have Z2452:=m.upC 47 0 [43,39,63] (by decide)
  have Z2453:=m.upC 47 0 [43,39,15] (by decide)
  have Z2454:=m.upC 47 0 [43,63,15] (by decide)
  have Z2455:=m.upC 47 0 [39,63,15] (by decide)
  have Z2456:=m.lowC 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=m.lowC 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=m.lowC 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=m.lowC 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=m.lowC 47 0 [46,43,39,63,15] (by decide)
  have Z2461:=m.lowC 47 0 [45,43,39,63,15] (by decide)
  have Z2466:=m.upC 47 1 [46,43,39] (by decide)
  have Z2467:=m.upC 47 1 [46,43,63] (by decide)
  have Z2468:=m.upC 47 1 [46,43,15] (by decide)
  have Z2470:=m.upC 47 1 [46,39,15] (by decide)
  have Z2471:=m.upC 47 1 [46,63,15] (by decide)
  have Z2472:=m.upC 47 1 [45,43,39] (by decide)
  have Z2473:=m.upC 47 1 [45,43,63] (by decide)
  have Z2474:=m.upC 47 1 [45,43,15] (by decide)
  have Z2476:=m.upC 47 1 [45,39,15] (by decide)
  have Z2477:=m.upC 47 1 [45,63,15] (by decide)
  have Z2478:=m.upC 47 1 [43,39,63] (by decide)
  have Z2479:=m.upC 47 1 [43,39,15] (by decide)
  have Z2480:=m.upC 47 1 [43,63,15] (by decide)
  have Z2481:=m.upC 47 1 [39,63,15] (by decide)
  have Z2482:=m.lowC 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=m.lowC 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=m.lowC 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=m.lowC 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=m.lowC 47 1 [46,43,39,63,15] (by decide)
  have Z2487:=m.lowC 47 1 [45,43,39,63,15] (by decide)
  have Z2488:=m.pinC 48 0 (by decide)
  have Z2489:=m.pinC 48 1 (by decide)
  have Z2490:=m.upC 48 0 [49,50] (by decide)
  have Z2491:=m.upC 48 0 [49,52] (by decide)
  have Z2492:=m.upC 48 0 [49,56] (by decide)
  have Z2493:=m.upC 48 0 [49,32] (by decide)
  have Z2495:=m.upC 48 0 [50,52] (by decide)
  have Z2496:=m.upC 48 0 [50,56] (by decide)
  have Z2497:=m.upC 48 0 [50,32] (by decide)
  have Z2499:=m.upC 48 0 [52,56] (by decide)
  have Z2500:=m.upC 48 0 [52,32] (by decide)
  have Z2502:=m.upC 48 0 [56,32] (by decide)
  have Z2505:=m.lowC 48 0 [49,50,52,56,32,16] (by decide)
  have Z2506:=m.upC 48 1 [49,50] (by decide)
  have Z2507:=m.upC 48 1 [49,52] (by decide)
  have Z2508:=m.upC 48 1 [49,56] (by decide)
  have Z2510:=m.upC 48 1 [49,16] (by decide)
  have Z2511:=m.upC 48 1 [50,52] (by decide)
  have Z2512:=m.upC 48 1 [50,56] (by decide)
  have Z2514:=m.upC 48 1 [50,16] (by decide)
  have Z2515:=m.upC 48 1 [52,56] (by decide)
  have Z2517:=m.upC 48 1 [52,16] (by decide)
  have Z2519:=m.upC 48 1 [56,16] (by decide)
  have Z2521:=m.lowC 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2527:=m.upC 49 0 [48,53,57] (by decide)
  have Z2528:=m.upC 49 0 [48,53,33] (by decide)
  have Z2530:=m.upC 49 0 [48,57,33] (by decide)
  have Z2549:=m.upC 49 1 [48,51,53] (by decide)
  have Z2550:=m.upC 49 1 [48,51,57] (by decide)
  have Z2551:=m.upC 49 1 [48,51,33] (by decide)
  have Z2553:=m.upC 49 1 [48,53,57] (by decide)
  have Z2554:=m.upC 49 1 [48,53,33] (by decide)
  have Z2555:=m.upC 49 1 [48,53,17] (by decide)
  have Z2556:=m.upC 49 1 [48,57,33] (by decide)
  have Z2557:=m.upC 49 1 [48,57,17] (by decide)
  have Z2558:=m.upC 49 1 [48,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2586:=m.upC 50 0 [48,54,58] (by decide)
  have Z2602:=m.upC 50 1 [51,48,54] (by decide)
  have Z2603:=m.upC 50 1 [51,48,58] (by decide)
  have Z2604:=m.upC 50 1 [51,48,34] (by decide)
  have Z2612:=m.upC 50 1 [48,54,58] (by decide)
  have Z2613:=m.upC 50 1 [48,54,34] (by decide)
  have Z2614:=m.upC 50 1 [48,54,18] (by decide)
  have Z2615:=m.upC 50 1 [48,58,34] (by decide)
  have Z2617:=m.upC 50 1 [48,34,18] (by decide)
  have Z2648:=m.upC 51 0 [59,35,19] (by decide)
  have Z2661:=m.upC 51 1 [50,55,19] (by decide)
  have Z2667:=m.upC 51 1 [49,55,19] (by decide)
  have Z2669:=m.upC 51 1 [49,59,19] (by decide)
  have Z2670:=m.upC 51 1 [49,35,19] (by decide)
  have Z2672:=m.upC 51 1 [55,59,19] (by decide)
  have Z2673:=m.upC 51 1 [55,35,19] (by decide)
  have Z2674:=m.upC 51 1 [59,35,19] (by decide)
  have Z2675:=m.lowC 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2682:=m.upC 52 0 [53,54,48] (by decide)
  have Z2688:=m.upC 52 0 [53,48,20] (by decide)
  have Z2694:=m.upC 52 0 [54,48,20] (by decide)
  have Z2708:=m.upC 52 1 [53,54,48] (by decide)
  have Z2712:=m.upC 52 1 [53,48,60] (by decide)
  have Z2713:=m.upC 52 1 [53,48,36] (by decide)
  have Z2718:=m.upC 52 1 [54,48,60] (by decide)
  have Z2719:=m.upC 52 1 [54,48,36] (by decide)
  have Z2731:=m.lowC 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2751:=m.upC 53 0 [49,61,37] (by decide)
  have Z2752:=m.upC 53 0 [49,61,21] (by decide)
  have Z2755:=m.lowC 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=m.lowC 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=m.lowC 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=m.lowC 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=m.lowC 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=m.lowC 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=m.upC 53 1 [52,55,61] (by decide)
  have Z2763:=m.upC 53 1 [52,55,37] (by decide)
  have Z2768:=m.upC 53 1 [52,61,37] (by decide)
  have Z2770:=m.upC 53 1 [52,37,21] (by decide)
  have Z2771:=m.upC 53 1 [55,49,61] (by decide)
  have Z2772:=m.upC 53 1 [55,49,37] (by decide)
  have Z2773:=m.upC 53 1 [55,49,21] (by decide)
  have Z2774:=m.upC 53 1 [55,61,37] (by decide)
  have Z2776:=m.upC 53 1 [55,37,21] (by decide)
  have Z2777:=m.upC 53 1 [49,61,37] (by decide)
  have Z2780:=m.upC 53 1 [61,37,21] (by decide)
  have Z2781:=m.lowC 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=m.lowC 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=m.lowC 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=m.lowC 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=m.lowC 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=m.lowC 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=m.upC 54 0 [52,62,38] (by decide)
  have Z2805:=m.upC 54 0 [50,62,22] (by decide)
  have Z2807:=m.upC 54 0 [62,38,22] (by decide)
  have Z2808:=m.lowC 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=m.lowC 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=m.lowC 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=m.lowC 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=m.lowC 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=m.lowC 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=m.upC 54 1 [55,52,62] (by decide)
  have Z2816:=m.upC 54 1 [55,52,38] (by decide)
  have Z2817:=m.upC 54 1 [55,52,22] (by decide)
  have Z2818:=m.upC 54 1 [55,50,62] (by decide)
  have Z2821:=m.upC 54 1 [55,62,38] (by decide)
  have Z2822:=m.upC 54 1 [55,62,22] (by decide)
  have Z2823:=m.upC 54 1 [55,38,22] (by decide)
  have Z2827:=m.upC 54 1 [52,62,38] (by decide)
  have Z2828:=m.upC 54 1 [52,62,22] (by decide)
  have Z2830:=m.upC 54 1 [50,62,38] (by decide)
  have Z2831:=m.upC 54 1 [50,62,22] (by decide)
  have Z2833:=m.upC 54 1 [62,38,22] (by decide)
  have Z2834:=m.lowC 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=m.lowC 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=m.lowC 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=m.lowC 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=m.lowC 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=m.lowC 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=m.upC 55 1 [54,53,51] (by decide)
  have Z2868:=m.upC 55 1 [54,53,63] (by decide)
  have Z2869:=m.upC 55 1 [54,53,39] (by decide)
  have Z2870:=m.upC 55 1 [54,53,23] (by decide)
  have Z2871:=m.upC 55 1 [54,51,63] (by decide)
  have Z2874:=m.upC 55 1 [54,63,39] (by decide)
  have Z2875:=m.upC 55 1 [54,63,23] (by decide)
  have Z2876:=m.upC 55 1 [54,39,23] (by decide)
  have Z2880:=m.upC 55 1 [53,63,39] (by decide)
  have Z2881:=m.upC 55 1 [53,63,23] (by decide)
  have Z2882:=m.upC 55 1 [53,39,23] (by decide)
  have Z2886:=m.upC 55 1 [63,39,23] (by decide)
  have Z2887:=m.lowC 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=m.lowC 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=m.lowC 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=m.lowC 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=m.lowC 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=m.lowC 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2895:=m.upC 56 0 [57,58,48] (by decide)
  have Z2902:=m.upC 56 0 [57,48,24] (by decide)
  have Z2908:=m.upC 56 0 [58,48,24] (by decide)
  have Z2921:=m.upC 56 1 [57,58,48] (by decide)
  have Z2924:=m.upC 56 1 [57,60,48] (by decide)
  have Z2927:=m.upC 56 1 [57,48,40] (by decide)
  have Z2930:=m.upC 56 1 [58,60,48] (by decide)
  have Z2933:=m.upC 56 1 [58,48,40] (by decide)
  have Z2942:=m.lowC 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=m.upC 57 0 [59,61,41] (by decide)
  have Z2959:=m.upC 57 0 [59,61,25] (by decide)
  have Z2960:=m.upC 57 0 [59,49,41] (by decide)
  have Z2962:=m.upC 57 0 [59,41,25] (by decide)
  have Z2963:=m.upC 57 0 [61,49,41] (by decide)
  have Z2964:=m.upC 57 0 [61,49,25] (by decide)
  have Z2965:=m.upC 57 0 [61,41,25] (by decide)
  have Z2967:=m.lowC 57 0 [56,59,61,49,41] (by decide)
  have Z2968:=m.lowC 57 0 [56,59,61,49,25] (by decide)
  have Z2969:=m.lowC 57 0 [56,59,61,41,25] (by decide)
  have Z2970:=m.lowC 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=m.lowC 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=m.lowC 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=m.upC 57 1 [56,59,61] (by decide)
  have Z2976:=m.upC 57 1 [56,59,25] (by decide)
  have Z2979:=m.upC 57 1 [56,61,25] (by decide)
  have Z2983:=m.upC 57 1 [59,61,49] (by decide)
  have Z2985:=m.upC 57 1 [59,61,25] (by decide)
  have Z2987:=m.upC 57 1 [59,49,25] (by decide)
  have Z2993:=m.lowC 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=m.lowC 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=m.lowC 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=m.lowC 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=m.lowC 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=m.lowC 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3002:=m.upC 58 0 [59,56,42] (by decide)
  have Z3003:=m.upC 58 0 [59,56,26] (by decide)
  have Z3005:=m.upC 58 0 [59,62,42] (by decide)
  have Z3006:=m.upC 58 0 [59,62,26] (by decide)
  have Z3009:=m.upC 58 0 [59,42,26] (by decide)
  have Z3011:=m.upC 58 0 [56,62,42] (by decide)
  have Z3012:=m.upC 58 0 [56,62,26] (by decide)
  have Z3015:=m.upC 58 0 [56,42,26] (by decide)
  have Z3018:=m.upC 58 0 [62,42,26] (by decide)
  have Z3020:=m.lowC 58 0 [59,56,62,50,42] (by decide)
  have Z3021:=m.lowC 58 0 [59,56,62,50,26] (by decide)
  have Z3022:=m.lowC 58 0 [59,56,62,42,26] (by decide)
  have Z3023:=m.lowC 58 0 [59,56,50,42,26] (by decide)
  have Z3024:=m.lowC 58 0 [59,62,50,42,26] (by decide)
  have Z3025:=m.lowC 58 0 [56,62,50,42,26] (by decide)
  have Z3026:=m.upC 58 1 [59,56,62] (by decide)
  have Z3028:=m.upC 58 1 [59,56,42] (by decide)
  have Z3031:=m.upC 58 1 [59,62,42] (by decide)
  have Z3032:=m.upC 58 1 [59,62,26] (by decide)
  have Z3035:=m.upC 58 1 [59,42,26] (by decide)
  have Z3037:=m.upC 58 1 [56,62,42] (by decide)
  have Z3038:=m.upC 58 1 [56,62,26] (by decide)
  have Z3041:=m.upC 58 1 [56,42,26] (by decide)
  have Z3042:=m.upC 58 1 [62,50,42] (by decide)
  have Z3044:=m.upC 58 1 [62,42,26] (by decide)
  have Z3046:=m.lowC 58 1 [59,56,62,50,42] (by decide)
  have Z3047:=m.lowC 58 1 [59,56,62,50,26] (by decide)
  have Z3048:=m.lowC 58 1 [59,56,62,42,26] (by decide)
  have Z3049:=m.lowC 58 1 [59,56,50,42,26] (by decide)
  have Z3050:=m.lowC 58 1 [59,62,50,42,26] (by decide)
  have Z3051:=m.lowC 58 1 [56,62,50,42,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=m.upC 59 0 [58,57,63] (by decide)
  have Z3055:=m.upC 59 0 [58,57,43] (by decide)
  have Z3058:=m.upC 59 0 [58,63,43] (by decide)
  have Z3064:=m.upC 59 0 [57,63,43] (by decide)
  have Z3078:=m.lowC 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=m.upC 59 1 [58,57,63] (by decide)
  have Z3080:=m.upC 59 1 [58,57,51] (by decide)
  have Z3081:=m.upC 59 1 [58,57,43] (by decide)
  have Z3082:=m.upC 59 1 [58,57,27] (by decide)
  have Z3084:=m.upC 59 1 [58,63,43] (by decide)
  have Z3085:=m.upC 59 1 [58,63,27] (by decide)
  have Z3088:=m.upC 59 1 [58,43,27] (by decide)
  have Z3090:=m.upC 59 1 [57,63,43] (by decide)
  have Z3091:=m.upC 59 1 [57,63,27] (by decide)
  have Z3092:=m.upC 59 1 [57,51,43] (by decide)
  have Z3094:=m.upC 59 1 [57,43,27] (by decide)
  have Z3095:=m.upC 59 1 [63,51,43] (by decide)
  have Z3097:=m.upC 59 1 [63,43,27] (by decide)
  have Z3099:=m.lowC 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=m.lowC 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=m.lowC 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=m.lowC 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=m.lowC 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=m.lowC 59 1 [57,63,51,43,27] (by decide)
  have Z3108:=m.upC 60 0 [61,62,44] (by decide)
  have Z3134:=m.upC 60 1 [61,62,44] (by decide)
  have Z3137:=m.upC 60 1 [61,56,44] (by decide)
  have Z3139:=m.upC 60 1 [61,52,44] (by decide)
  have Z3141:=m.upC 60 1 [61,44,28] (by decide)
  have Z3143:=m.upC 60 1 [62,56,44] (by decide)
  have Z3145:=m.upC 60 1 [62,52,44] (by decide)
  have Z3147:=m.upC 60 1 [62,44,28] (by decide)
  have Z3151:=m.upC 60 1 [52,44,28] (by decide)
  have Z3153:=m.lowC 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=m.upC 61 0 [63,57,53] (by decide)
  have Z3171:=m.upC 61 0 [63,57,29] (by decide)
  have Z3173:=m.upC 61 0 [63,53,29] (by decide)
  have Z3176:=m.upC 61 0 [57,53,29] (by decide)
  have Z3179:=m.lowC 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=m.lowC 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=m.lowC 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=m.lowC 61 0 [60,57,53,45,29] (by decide)
  have Z3185:=m.upC 61 1 [60,63,57] (by decide)
  have Z3188:=m.upC 61 1 [60,63,29] (by decide)
  have Z3189:=m.upC 61 1 [60,57,53] (by decide)
  have Z3191:=m.upC 61 1 [60,57,29] (by decide)
  have Z3193:=m.upC 61 1 [60,53,29] (by decide)
  have Z3195:=m.upC 61 1 [63,57,53] (by decide)
  have Z3196:=m.upC 61 1 [63,57,45] (by decide)
  have Z3197:=m.upC 61 1 [63,57,29] (by decide)
  have Z3199:=m.upC 61 1 [63,53,29] (by decide)
  have Z3200:=m.upC 61 1 [63,45,29] (by decide)
  have Z3201:=m.upC 61 1 [57,53,45] (by decide)
  have Z3202:=m.upC 61 1 [57,53,29] (by decide)
  have Z3203:=m.upC 61 1 [57,45,29] (by decide)
  have Z3204:=m.upC 61 1 [53,45,29] (by decide)
  have Z3205:=m.lowC 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=m.lowC 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=m.lowC 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=m.lowC 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=m.lowC 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=m.upC 62 0 [63,58,54] (by decide)
  have Z3218:=m.upC 62 0 [63,58,30] (by decide)
  have Z3220:=m.upC 62 0 [63,54,30] (by decide)
  have Z3222:=m.upC 62 0 [60,58,54] (by decide)
  have Z3229:=m.upC 62 0 [58,54,30] (by decide)
  have Z3234:=m.lowC 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=m.lowC 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=m.lowC 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=m.upC 62 1 [63,60,58] (by decide)
  have Z3241:=m.upC 62 1 [63,60,30] (by decide)
  have Z3242:=m.upC 62 1 [63,58,54] (by decide)
  have Z3243:=m.upC 62 1 [63,58,46] (by decide)
  have Z3244:=m.upC 62 1 [63,58,30] (by decide)
  have Z3246:=m.upC 62 1 [63,54,30] (by decide)
  have Z3247:=m.upC 62 1 [63,46,30] (by decide)
  have Z3248:=m.upC 62 1 [60,58,54] (by decide)
  have Z3250:=m.upC 62 1 [60,58,30] (by decide)
  have Z3252:=m.upC 62 1 [60,54,30] (by decide)
  have Z3254:=m.upC 62 1 [58,54,46] (by decide)
  have Z3255:=m.upC 62 1 [58,54,30] (by decide)
  have Z3256:=m.upC 62 1 [58,46,30] (by decide)
  have Z3257:=m.upC 62 1 [54,46,30] (by decide)
  have Z3258:=m.lowC 62 1 [63,60,58,54,46] (by decide)
  have Z3259:=m.lowC 62 1 [63,60,58,54,30] (by decide)
  have Z3260:=m.lowC 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=m.lowC 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=m.lowC 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=m.lowC 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=m.upC 63 0 [62,61,59] (by decide)
  have Z3267:=m.upC 63 0 [62,61,47] (by decide)
  have Z3268:=m.upC 63 0 [62,61,31] (by decide)
  have Z3270:=m.upC 63 0 [62,59,47] (by decide)
  have Z3271:=m.upC 63 0 [62,59,31] (by decide)
  have Z3274:=m.upC 63 0 [62,47,31] (by decide)
  have Z3276:=m.upC 63 0 [61,59,47] (by decide)
  have Z3277:=m.upC 63 0 [61,59,31] (by decide)
  have Z3280:=m.upC 63 0 [61,47,31] (by decide)
  have Z3283:=m.upC 63 0 [59,47,31] (by decide)
  have Z3285:=m.lowC 63 0 [62,61,59,55,47] (by decide)
  have Z3286:=m.lowC 63 0 [62,61,59,55,31] (by decide)
  have Z3287:=m.lowC 63 0 [62,61,59,47,31] (by decide)
  have Z3288:=m.lowC 63 0 [62,61,55,47,31] (by decide)
  have Z3289:=m.lowC 63 0 [62,59,55,47,31] (by decide)
  have Z3290:=m.lowC 63 0 [61,59,55,47,31] (by decide)
  have Z3292:=m.upC 63 1 [62,61,55] (by decide)
  have Z3293:=m.upC 63 1 [62,61,47] (by decide)
  have Z3295:=m.upC 63 1 [62,59,55] (by decide)
  have Z3296:=m.upC 63 1 [62,59,47] (by decide)
  have Z3297:=m.upC 63 1 [62,59,31] (by decide)
  have Z3298:=m.upC 63 1 [62,55,47] (by decide)
  have Z3301:=m.upC 63 1 [61,59,55] (by decide)
  have Z3302:=m.upC 63 1 [61,59,47] (by decide)
  have Z3303:=m.upC 63 1 [61,59,31] (by decide)
  have Z3304:=m.upC 63 1 [61,55,47] (by decide)
  have Z3306:=m.upC 63 1 [61,47,31] (by decide)
  have Z3307:=m.upC 63 1 [59,55,47] (by decide)
  have Z3308:=m.upC 63 1 [59,55,31] (by decide)
  have Z3309:=m.upC 63 1 [59,47,31] (by decide)
  have Z3310:=m.upC 63 1 [55,47,31] (by decide)
  have Z3311:=m.lowC 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=m.lowC 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=m.lowC 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=m.lowC 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=m.lowC 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=m.lowC 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=m.bitC 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=m.bitC 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=m.bitC 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=m.bitC 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=m.bitC 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=m.bitC 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3343:=m.bitC 2 2 (by decide)
  have Z3372:=m.bitC 5 0 (by decide)
  have Z3373:=m.bitC 5 1 (by decide)
  have Z3375:=m.bitC 5 2 (by decide)
  have Z3376:=m.bitC 5 3 (by decide)
  have Z3378:=m.bitC 5 4 (by decide)
  have Z3380:=m.bitC 5 5 (by decide)
  have Z3382:=m.bitC 6 0 (by decide)
  have Z3384:=m.bitC 6 1 (by decide)
  have Z3385:=m.bitC 6 2 (by decide)
  have Z3386:=m.bitC 6 3 (by decide)
  have Z3388:=m.bitC 6 4 (by decide)
  have Z3390:=m.bitC 6 5 (by decide)
  have Z3412:=m.bitC 9 0 (by decide)
  have Z3413:=m.bitC 9 1 (by decide)
  have Z3415:=m.bitC 9 2 (by decide)
  have Z3417:=m.bitC 9 3 (by decide)
  have Z3418:=m.bitC 9 4 (by decide)
  have Z3420:=m.bitC 9 5 (by decide)
  have Z3422:=m.bitC 10 0 (by decide)
  have Z3424:=m.bitC 10 1 (by decide)
  have Z3425:=m.bitC 10 2 (by decide)
  have Z3427:=m.bitC 10 3 (by decide)
  have Z3428:=m.bitC 10 4 (by decide)
  have Z3430:=m.bitC 10 5 (by decide)
  have Z3439:=m.bitC 11 5 (by decide)
  have Z3456:=m.bitC 13 4 (by decide)
  have Z3460:=m.bitC 14 0 (by decide)
  have Z3463:=m.bitC 14 2 (by decide)
  have Z3465:=m.bitC 14 4 (by decide)
  have Z3467:=m.bitC 14 5 (by decide)
  have Z3469:=m.bitC 15 0 (by decide)
  have Z3470:=m.bitC 15 1 (by decide)
  have Z3471:=m.bitC 15 2 (by decide)
  have Z3472:=m.bitC 15 3 (by decide)
  have Z3473:=m.bitC 15 4 (by decide)
  have Z3475:=m.bitC 15 5 (by decide)
  have Z3517:=m.bitC 20 0 (by decide)
  have Z3519:=m.bitC 20 1 (by decide)
  have Z3521:=m.bitC 20 2 (by decide)
  have Z3522:=m.bitC 20 3 (by decide)
  have Z3524:=m.bitC 20 4 (by decide)
  have Z3525:=m.bitC 20 5 (by decide)
  have Z3553:=m.bitC 24 0 (by decide)
  have Z3555:=m.bitC 24 1 (by decide)
  have Z3557:=m.bitC 24 2 (by decide)
  have Z3559:=m.bitC 24 3 (by decide)
  have Z3560:=m.bitC 24 4 (by decide)
  have Z3561:=m.bitC 24 5 (by decide)
  have Z3598:=m.bitC 29 0 (by decide)
  have Z3599:=m.bitC 29 1 (by decide)
  have Z3601:=m.bitC 29 2 (by decide)
  have Z3602:=m.bitC 29 3 (by decide)
  have Z3604:=m.bitC 29 5 (by decide)
  have Z3606:=m.bitC 30 0 (by decide)
  have Z3608:=m.bitC 30 1 (by decide)
  have Z3609:=m.bitC 30 2 (by decide)
  have Z3610:=m.bitC 30 3 (by decide)
  have Z3612:=m.bitC 30 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=m.bitC 31 0 (by decide)
  have Z3616:=m.bitC 31 2 (by decide)
  have Z3618:=m.bitC 31 4 (by decide)
  have Z3619:=m.bitC 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=m.bitC 33 0 (by decide)
  have Z3633:=m.bitC 33 1 (by decide)
  have Z3635:=m.bitC 33 2 (by decide)
  have Z3637:=m.bitC 33 3 (by decide)
  have Z3639:=m.bitC 33 4 (by decide)
  have Z3641:=m.bitC 33 5 (by decide)
  have Z3652:=m.bitC 35 0 (by decide)
  have Z3654:=m.bitC 35 2 (by decide)
  have Z3671:=m.bitC 37 0 (by decide)
  have Z3680:=m.bitC 38 0 (by decide)
  have Z3688:=m.bitC 38 5 (by decide)
  have Z3689:=m.bitC 39 0 (by decide)
  have Z3690:=m.bitC 39 1 (by decide)
  have Z3691:=m.bitC 39 2 (by decide)
  have Z3692:=m.bitC 39 3 (by decide)
  have Z3694:=m.bitC 39 4 (by decide)
  have Z3696:=m.bitC 39 5 (by decide)
  have Z3722:=m.bitC 42 4 (by decide)
  have Z3725:=m.bitC 43 0 (by decide)
  have Z3726:=m.bitC 43 1 (by decide)
  have Z3727:=m.bitC 43 2 (by decide)
  have Z3729:=m.bitC 43 3 (by decide)
  have Z3730:=m.bitC 43 4 (by decide)
  have Z3732:=m.bitC 43 5 (by decide)
  have Z3733:=m.bitC 44 0 (by decide)
  have Z3739:=m.bitC 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=m.bitC 47 0 (by decide)
  have Z3760:=m.bitC 47 2 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=m.bitC 47 5 (by decide)
  have Z3765:=m.bitC 48 0 (by decide)
  have Z3767:=m.bitC 48 1 (by decide)
  have Z3769:=m.bitC 48 2 (by decide)
  have Z3771:=m.bitC 48 3 (by decide)
  have Z3773:=m.bitC 48 4 (by decide)
  have Z3774:=m.bitC 48 5 (by decide)
  have Z3810:=m.bitC 53 0 (by decide)
  have Z3811:=m.bitC 53 1 (by decide)
  have Z3813:=m.bitC 53 2 (by decide)
  have Z3814:=m.bitC 53 3 (by decide)
  have Z3816:=m.bitC 53 4 (by decide)
  have Z3817:=m.bitC 53 5 (by decide)
  have Z3818:=m.bitC 54 0 (by decide)
  have Z3820:=m.bitC 54 1 (by decide)
  have Z3821:=m.bitC 54 2 (by decide)
  have Z3822:=m.bitC 54 3 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3824:=m.bitC 54 4 (by decide)
  have Z3825:=m.bitC 54 5 (by decide)
  have Z3842:=m.bitC 57 0 (by decide)
  have Z3843:=m.bitC 57 1 (by decide)
  have Z3845:=m.bitC 57 2 (by decide)
  have Z3847:=m.bitC 57 3 (by decide)
  have Z3848:=m.bitC 57 4 (by decide)
  have Z3849:=m.bitC 57 5 (by decide)
  have Z3850:=m.bitC 58 0 (by decide)
  have Z3852:=m.bitC 58 1 (by decide)
  have Z3853:=m.bitC 58 2 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3855:=m.bitC 58 3 (by decide)
  have Z3856:=m.bitC 58 4 (by decide)
  have Z3857:=m.bitC 58 5 (by decide)
  have Z3858:=m.bitC 59 0 (by decide)
  have Z3860:=m.bitC 59 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3874:=m.bitC 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3876:=m.bitC 61 2 (by decide)
  have Z3878:=m.bitC 61 4 (by decide)
  have Z3879:=m.bitC 61 5 (by decide)
  have Z3880:=m.bitC 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3882:=m.bitC 62 1 (by decide)
  have Z3885:=m.bitC 62 4 (by decide)
  have Z3886:=m.bitC 62 5 (by decide)
  have Z3887:=m.bitC 63 0 (by decide)
  have Z3888:=m.bitC 63 1 (by decide)
  have Z3889:=m.bitC 63 2 (by decide)
  have Z3890:=m.bitC 63 3 (by decide)
  have Z3892:=m.bitC 63 5 (by decide)
  have Z3899:=m.poolC true [11] [16,32] 1 0 (by decide)
  have Z3975:=m.poolC true [7,11] [32] 0 0 (by decide)
  have Z3986:=m.poolC true [7,21] [16] 1 0 (by decide)
  have Z3990:=m.poolC true [7,22] [16] 1 0 (by decide)
  have Z4019:=m.poolC true [7,38] [32] 0 0 (by decide)
  have Z4030:=m.poolC true [7,47] [16] 1 0 (by decide)
  have Z4034:=m.poolC true [7,55] [16] 1 0 (by decide)
  have Z4050:=m.poolC true [11,13] [16] 1 0 (by decide)
  have Z4058:=m.poolC true [11,21] [16] 1 0 (by decide)
  have Z4070:=m.poolC true [11,26] [16] 1 0 (by decide)
  have Z4099:=m.poolC true [11,42] [32] 0 0 (by decide)
  have Z4102:=m.poolC true [11,47] [16] 1 0 (by decide)
  have Z4103:=m.poolC true [11,47] [32] 0 0 (by decide)
  have Z4106:=m.poolC true [11,55] [16] 1 0 (by decide)
  have Z4107:=m.poolC true [11,55] [32] 0 0 (by decide)
  have Z4111:=m.poolC true [11,59] [32] 0 0 (by decide)
  have Z4131:=m.poolC true [13,22] [32] 0 0 (by decide)
  have Z4163:=m.poolC true [13,41] [32] 0 0 (by decide)
  have Z4171:=m.poolC true [13,47] [32] 0 0 (by decide)
  have Z4175:=m.poolC true [13,55] [32] 0 0 (by decide)
  have Z4194:=m.poolC true [14,22] [16] 1 0 (by decide)
  have Z4195:=m.poolC true [14,22] [32] 0 0 (by decide)
  have Z4202:=m.poolC true [14,26] [16] 1 0 (by decide)
  have Z4234:=m.poolC true [14,47] [16] 1 0 (by decide)
  have Z4235:=m.poolC true [14,47] [32] 0 0 (by decide)
  have Z4238:=m.poolC true [14,55] [16] 1 0 (by decide)
  have Z4239:=m.poolC true [14,55] [32] 0 0 (by decide)
  have Z4242:=m.poolC true [14,59] [16] 1 0 (by decide)
  have Z4258:=m.poolC true [21,25] [16] 1 0 (by decide)
  have Z4262:=m.poolC true [21,26] [16] 1 0 (by decide)
  have Z4266:=m.poolC true [21,28] [16] 1 0 (by decide)
  have Z4270:=m.poolC true [21,31] [16] 1 0 (by decide)
  have Z4271:=m.poolC true [21,31] [32] 0 0 (by decide)
  have Z4322:=m.poolC true [22,28] [16] 1 0 (by decide)
  have Z4327:=m.poolC true [22,31] [32] 0 0 (by decide)
  have Z4334:=m.poolC true [22,37] [16] 1 0 (by decide)
  have Z4335:=m.poolC true [22,37] [32] 0 0 (by decide)
  have Z4339:=m.poolC true [22,38] [32] 0 0 (by decide)
  have Z4350:=m.poolC true [22,47] [16] 1 0 (by decide)
  have Z4354:=m.poolC true [22,55] [16] 1 0 (by decide)
  have Z4366:=m.poolC true [22,62] [16] 1 0 (by decide)
  have Z4374:=m.poolC true [25,28] [16] 1 0 (by decide)
  have Z4434:=m.poolC true [26,37] [16] 1 0 (by decide)
  have Z4442:=m.poolC true [26,41] [16] 1 0 (by decide)
  have Z4446:=m.poolC true [26,42] [16] 1 0 (by decide)
  have Z4450:=m.poolC true [26,47] [16] 1 0 (by decide)
  have Z4454:=m.poolC true [26,55] [16] 1 0 (by decide)
  have Z4494:=m.poolC true [28,47] [16] 1 0 (by decide)
  have Z4498:=m.poolC true [28,55] [16] 1 0 (by decide)
  have Z4534:=m.poolC true [31,47] [16] 1 0 (by decide)
  have Z4535:=m.poolC true [31,47] [32] 0 0 (by decide)
  have Z4570:=m.poolC true [35,47] [16] 1 0 (by decide)
  have Z4575:=m.poolC true [35,55] [32] 0 0 (by decide)
  have Z4603:=m.poolC true [37,47] [32] 0 0 (by decide)
  have Z4606:=m.poolC true [37,55] [16] 1 0 (by decide)
  have Z4607:=m.poolC true [37,55] [32] 0 0 (by decide)
  have Z4610:=m.poolC true [37,59] [16] 1 0 (by decide)
  have Z4618:=m.poolC true [37,62] [16] 1 0 (by decide)
  have Z4630:=m.poolC true [38,47] [16] 1 0 (by decide)
  have Z4634:=m.poolC true [38,55] [16] 1 0 (by decide)
  have Z4635:=m.poolC true [38,55] [32] 0 0 (by decide)
  have Z4638:=m.poolC true [38,59] [16] 1 0 (by decide)
  have Z4654:=m.poolC true [41,47] [16] 1 0 (by decide)
  have Z4659:=m.poolC true [41,55] [32] 0 0 (by decide)
  have Z4674:=m.poolC true [42,47] [16] 1 0 (by decide)
  have Z4675:=m.poolC true [42,47] [32] 0 0 (by decide)
  have Z4678:=m.poolC true [42,55] [16] 1 0 (by decide)
  have Z4679:=m.poolC true [42,55] [32] 0 0 (by decide)
  have Z4694:=m.poolC true [47,55] [16] 1 0 (by decide)
  have Z4698:=m.poolC true [47,59] [16] 1 0 (by decide)
  have Z4699:=m.poolC true [47,59] [32] 0 0 (by decide)
  have Z4706:=m.poolC true [47,62] [16] 1 0 (by decide)
  have Z4719:=m.poolC true [55,62] [32] 0 0 (by decide)
  have Z4726:=m.poolC true [59,62] [16] 1 0 (by decide)
  have Z4733:=m.poolC true [7,11,13] [] 0 0 (by decide)
  have Z4734:=m.poolC true [7,11,14] [] 0 0 (by decide)
  have Z4735:=m.poolC true [7,11,21] [] 0 0 (by decide)
  have Z4738:=m.poolC true [7,11,26] [] 0 0 (by decide)
  have Z4742:=m.poolC true [7,11,37] [] 0 0 (by decide)
  have Z4743:=m.poolC true [7,11,38] [] 0 0 (by decide)
  have Z4744:=m.poolC true [7,11,41] [] 0 0 (by decide)
  have Z4745:=m.poolC true [7,11,42] [] 0 0 (by decide)
  have Z4746:=m.poolC true [7,11,47] [] 0 0 (by decide)
  have Z4747:=m.poolC true [7,11,55] [] 0 0 (by decide)
  have Z4748:=m.poolC true [7,11,59] [] 0 0 (by decide)
  have Z4749:=m.poolC true [7,11,61] [] 0 0 (by decide)
  have Z4750:=m.poolC true [7,11,62] [] 0 0 (by decide)
  have Z4751:=m.poolC true [7,13,14] [] 0 0 (by decide)
  have Z4752:=m.poolC true [7,13,21] [] 0 0 (by decide)
  have Z4753:=m.poolC true [7,13,22] [] 0 0 (by decide)
  have Z4756:=m.poolC true [7,13,28] [] 0 0 (by decide)
  have Z4759:=m.poolC true [7,13,37] [] 0 0 (by decide)
  have Z4760:=m.poolC true [7,13,38] [] 0 0 (by decide)
  have Z4763:=m.poolC true [7,13,47] [] 0 0 (by decide)
  have Z4764:=m.poolC true [7,13,55] [] 0 0 (by decide)
  have Z4769:=m.poolC true [7,14,22] [] 0 0 (by decide)
  have Z4773:=m.poolC true [7,14,31] [] 0 0 (by decide)
  have Z4775:=m.poolC true [7,14,37] [] 0 0 (by decide)
  have Z4780:=m.poolC true [7,14,55] [] 0 0 (by decide)
  have Z4781:=m.poolC true [7,14,59] [] 0 0 (by decide)
  have Z4784:=m.poolC true [7,21,22] [] 0 0 (by decide)
  have Z4787:=m.poolC true [7,21,28] [] 0 0 (by decide)
  have Z4788:=m.poolC true [7,21,31] [] 0 0 (by decide)
  have Z4790:=m.poolC true [7,21,37] [] 0 0 (by decide)
  have Z4791:=m.poolC true [7,21,38] [] 0 0 (by decide)
  have Z4794:=m.poolC true [7,21,47] [] 0 0 (by decide)
  have Z4795:=m.poolC true [7,21,55] [] 0 0 (by decide)
  have Z4797:=m.poolC true [7,21,61] [] 0 0 (by decide)
  have Z4798:=m.poolC true [7,21,62] [] 0 0 (by decide)
  have Z4802:=m.poolC true [7,22,31] [] 0 0 (by decide)
  have Z4803:=m.poolC true [7,22,35] [] 0 0 (by decide)
  have Z4804:=m.poolC true [7,22,37] [] 0 0 (by decide)
  have Z4805:=m.poolC true [7,22,38] [] 0 0 (by decide)
  have Z4806:=m.poolC true [7,22,41] [] 0 0 (by decide)
  have Z4807:=m.poolC true [7,22,42] [] 0 0 (by decide)
  have Z4808:=m.poolC true [7,22,47] [] 0 0 (by decide)
  have Z4809:=m.poolC true [7,22,55] [] 0 0 (by decide)
  have Z4810:=m.poolC true [7,22,59] [] 0 0 (by decide)
  have Z4812:=m.poolC true [7,22,62] [] 0 0 (by decide)
  have Z4818:=m.poolC true [7,25,38] [] 0 0 (by decide)
  have Z4825:=m.poolC true [7,25,62] [] 0 0 (by decide)
  have Z4831:=m.poolC true [7,26,41] [] 0 0 (by decide)
  have Z4832:=m.poolC true [7,26,42] [] 0 0 (by decide)
  have Z4833:=m.poolC true [7,26,47] [] 0 0 (by decide)
  have Z4836:=m.poolC true [7,26,61] [] 0 0 (by decide)
  have Z4837:=m.poolC true [7,26,62] [] 0 0 (by decide)
  have Z4838:=m.poolC true [7,28,31] [] 0 0 (by decide)
  have Z4842:=m.poolC true [7,28,41] [] 0 0 (by decide)
  have Z4844:=m.poolC true [7,28,47] [] 0 0 (by decide)
  have Z4845:=m.poolC true [7,28,55] [] 0 0 (by decide)
  have Z4853:=m.poolC true [7,31,42] [] 0 0 (by decide)
  have Z4855:=m.poolC true [7,31,55] [] 0 0 (by decide)
  have Z4856:=m.poolC true [7,31,59] [] 0 0 (by decide)
  have Z4859:=m.poolC true [7,35,37] [] 0 0 (by decide)
  have Z4864:=m.poolC true [7,35,55] [] 0 0 (by decide)
  have Z4868:=m.poolC true [7,37,38] [] 0 0 (by decide)
  have Z4871:=m.poolC true [7,37,47] [] 0 0 (by decide)
  have Z4872:=m.poolC true [7,37,55] [] 0 0 (by decide)
  have Z4873:=m.poolC true [7,37,59] [] 0 0 (by decide)
  have Z4875:=m.poolC true [7,37,62] [] 0 0 (by decide)
  have Z4876:=m.poolC true [7,38,41] [] 0 0 (by decide)
  have Z4877:=m.poolC true [7,38,42] [] 0 0 (by decide)
  have Z4878:=m.poolC true [7,38,47] [] 0 0 (by decide)
  have Z4879:=m.poolC true [7,38,55] [] 0 0 (by decide)
  have Z4880:=m.poolC true [7,38,59] [] 0 0 (by decide)
  have Z4881:=m.poolC true [7,38,61] [] 0 0 (by decide)
  have Z4882:=m.poolC true [7,38,62] [] 0 0 (by decide)
  have Z4883:=m.poolC true [7,41,42] [] 0 0 (by decide)
  have Z4885:=m.poolC true [7,41,55] [] 0 0 (by decide)
  have Z4886:=m.poolC true [7,41,59] [] 0 0 (by decide)
  have Z4888:=m.poolC true [7,41,62] [] 0 0 (by decide)
  have Z4889:=m.poolC true [7,42,47] [] 0 0 (by decide)
  have Z4890:=m.poolC true [7,42,55] [] 0 0 (by decide)
  have Z4893:=m.poolC true [7,42,62] [] 0 0 (by decide)
  have Z4894:=m.poolC true [7,47,55] [] 0 0 (by decide)
  have Z4895:=m.poolC true [7,47,59] [] 0 0 (by decide)
  have Z4897:=m.poolC true [7,47,62] [] 0 0 (by decide)
  have Z4898:=m.poolC true [7,55,59] [] 0 0 (by decide)
  have Z4899:=m.poolC true [7,55,61] [] 0 0 (by decide)
  have Z4900:=m.poolC true [7,55,62] [] 0 0 (by decide)
  have Z4902:=m.poolC true [7,59,62] [] 0 0 (by decide)
  have Z4905:=m.poolC true [11,13,21] [] 0 0 (by decide)
  have Z4907:=m.poolC true [11,13,25] [] 0 0 (by decide)
  have Z4910:=m.poolC true [11,13,31] [] 0 0 (by decide)
  have Z4912:=m.poolC true [11,13,37] [] 0 0 (by decide)
  have Z4915:=m.poolC true [11,13,42] [] 0 0 (by decide)
  have Z4916:=m.poolC true [11,13,47] [] 0 0 (by decide)
  have Z4917:=m.poolC true [11,13,55] [] 0 0 (by decide)
  have Z4922:=m.poolC true [11,14,22] [] 0 0 (by decide)
  have Z4924:=m.poolC true [11,14,26] [] 0 0 (by decide)
  have Z4926:=m.poolC true [11,14,31] [] 0 0 (by decide)
  have Z4930:=m.poolC true [11,14,41] [] 0 0 (by decide)
  have Z4931:=m.poolC true [11,14,42] [] 0 0 (by decide)
  have Z4932:=m.poolC true [11,14,47] [] 0 0 (by decide)
  have Z4933:=m.poolC true [11,14,55] [] 0 0 (by decide)
  have Z4940:=m.poolC true [11,21,28] [] 0 0 (by decide)
  have Z4941:=m.poolC true [11,21,31] [] 0 0 (by decide)
  have Z4943:=m.poolC true [11,21,37] [] 0 0 (by decide)
  have Z4946:=m.poolC true [11,21,42] [] 0 0 (by decide)
  have Z4947:=m.poolC true [11,21,47] [] 0 0 (by decide)
  have Z4948:=m.poolC true [11,21,55] [] 0 0 (by decide)
  have Z4951:=m.poolC true [11,21,62] [] 0 0 (by decide)
  have Z4958:=m.poolC true [11,22,38] [] 0 0 (by decide)
  have Z4961:=m.poolC true [11,22,47] [] 0 0 (by decide)
  have Z4962:=m.poolC true [11,22,55] [] 0 0 (by decide)
  have Z4965:=m.poolC true [11,22,62] [] 0 0 (by decide)
  have Z4967:=m.poolC true [11,25,28] [] 0 0 (by decide)
  have Z4972:=m.poolC true [11,25,41] [] 0 0 (by decide)
  have Z4973:=m.poolC true [11,25,42] [] 0 0 (by decide)
  have Z4982:=m.poolC true [11,26,37] [] 0 0 (by decide)
  have Z4984:=m.poolC true [11,26,41] [] 0 0 (by decide)
  have Z4985:=m.poolC true [11,26,42] [] 0 0 (by decide)
  have Z4986:=m.poolC true [11,26,47] [] 0 0 (by decide)
  have Z4987:=m.poolC true [11,26,55] [] 0 0 (by decide)
  have Z4989:=m.poolC true [11,26,61] [] 0 0 (by decide)
  have Z4990:=m.poolC true [11,26,62] [] 0 0 (by decide)
  have Z4995:=m.poolC true [11,28,41] [] 0 0 (by decide)
  have Z4997:=m.poolC true [11,28,47] [] 0 0 (by decide)
  have Z4998:=m.poolC true [11,28,55] [] 0 0 (by decide)
  have Z5005:=m.poolC true [11,31,41] [] 0 0 (by decide)
  have Z5006:=m.poolC true [11,31,42] [] 0 0 (by decide)
  have Z5007:=m.poolC true [11,31,47] [] 0 0 (by decide)
  have Z5008:=m.poolC true [11,31,55] [] 0 0 (by decide)
  have Z5011:=m.poolC true [11,31,62] [] 0 0 (by decide)
  have Z5012:=m.poolC true [11,35,37] [] 0 0 (by decide)
  have Z5016:=m.poolC true [11,35,47] [] 0 0 (by decide)
  have Z5017:=m.poolC true [11,35,55] [] 0 0 (by decide)
  have Z5021:=m.poolC true [11,37,38] [] 0 0 (by decide)
  have Z5022:=m.poolC true [11,37,41] [] 0 0 (by decide)
  have Z5023:=m.poolC true [11,37,42] [] 0 0 (by decide)
  have Z5024:=m.poolC true [11,37,47] [] 0 0 (by decide)
  have Z5025:=m.poolC true [11,37,55] [] 0 0 (by decide)
  have Z5026:=m.poolC true [11,37,59] [] 0 0 (by decide)
  have Z5029:=m.poolC true [11,38,41] [] 0 0 (by decide)
  have Z5030:=m.poolC true [11,38,42] [] 0 0 (by decide)
  have Z5031:=m.poolC true [11,38,47] [] 0 0 (by decide)
  have Z5032:=m.poolC true [11,38,55] [] 0 0 (by decide)
  have Z5036:=m.poolC true [11,41,42] [] 0 0 (by decide)
  have Z5037:=m.poolC true [11,41,47] [] 0 0 (by decide)
  have Z5038:=m.poolC true [11,41,55] [] 0 0 (by decide)
  have Z5039:=m.poolC true [11,41,59] [] 0 0 (by decide)
  have Z5040:=m.poolC true [11,41,61] [] 0 0 (by decide)
  have Z5041:=m.poolC true [11,41,62] [] 0 0 (by decide)
  have Z5042:=m.poolC true [11,42,47] [] 0 0 (by decide)
  have Z5043:=m.poolC true [11,42,55] [] 0 0 (by decide)
  have Z5044:=m.poolC true [11,42,59] [] 0 0 (by decide)
  have Z5045:=m.poolC true [11,42,61] [] 0 0 (by decide)
  have Z5046:=m.poolC true [11,42,62] [] 0 0 (by decide)
  have Z5047:=m.poolC true [11,47,55] [] 0 0 (by decide)
  have Z5050:=m.poolC true [11,47,62] [] 0 0 (by decide)
  have Z5051:=m.poolC true [11,55,59] [] 0 0 (by decide)
  have Z5052:=m.poolC true [11,55,61] [] 0 0 (by decide)
  have Z5053:=m.poolC true [11,55,62] [] 0 0 (by decide)
  have Z5058:=m.poolC true [13,14,22] [] 0 0 (by decide)
  have Z5062:=m.poolC true [13,14,31] [] 0 0 (by decide)
  have Z5069:=m.poolC true [13,14,55] [] 0 0 (by decide)
  have Z5072:=m.poolC true [13,14,62] [] 0 0 (by decide)
  have Z5073:=m.poolC true [13,21,22] [] 0 0 (by decide)
  have Z5077:=m.poolC true [13,21,31] [] 0 0 (by decide)
  have Z5079:=m.poolC true [13,21,37] [] 0 0 (by decide)
  have Z5083:=m.poolC true [13,21,47] [] 0 0 (by decide)
  have Z5084:=m.poolC true [13,21,55] [] 0 0 (by decide)
  have Z5090:=m.poolC true [13,22,28] [] 0 0 (by decide)
  have Z5091:=m.poolC true [13,22,31] [] 0 0 (by decide)
  have Z5098:=m.poolC true [13,22,55] [] 0 0 (by decide)
  have Z5101:=m.poolC true [13,22,62] [] 0 0 (by decide)
  have Z5106:=m.poolC true [13,25,37] [] 0 0 (by decide)
  have Z5120:=m.poolC true [13,26,41] [] 0 0 (by decide)
  have Z5121:=m.poolC true [13,26,42] [] 0 0 (by decide)
  have Z5123:=m.poolC true [13,26,55] [] 0 0 (by decide)
  have Z5125:=m.poolC true [13,26,61] [] 0 0 (by decide)
  have Z5127:=m.poolC true [13,28,31] [] 0 0 (by decide)
  have Z5134:=m.poolC true [13,28,55] [] 0 0 (by decide)
  have Z5144:=m.poolC true [13,31,55] [] 0 0 (by decide)
  have Z5147:=m.poolC true [13,31,62] [] 0 0 (by decide)
  have Z5150:=m.poolC true [13,35,41] [] 0 0 (by decide)
  have Z5156:=m.poolC true [13,35,62] [] 0 0 (by decide)
  have Z5158:=m.poolC true [13,37,41] [] 0 0 (by decide)
  have Z5161:=m.poolC true [13,37,55] [] 0 0 (by decide)
  have Z5164:=m.poolC true [13,37,62] [] 0 0 (by decide)
  have Z5168:=m.poolC true [13,38,55] [] 0 0 (by decide)
  have Z5171:=m.poolC true [13,38,62] [] 0 0 (by decide)
  have Z5179:=m.poolC true [13,42,55] [] 0 0 (by decide)
  have Z5183:=m.poolC true [13,47,55] [] 0 0 (by decide)
  have Z5188:=m.poolC true [13,55,61] [] 0 0 (by decide)
  have Z5189:=m.poolC true [13,55,62] [] 0 0 (by decide)
  have Z5191:=m.poolC true [13,59,62] [] 0 0 (by decide)
  have Z5197:=m.poolC true [14,21,31] [] 0 0 (by decide)
  have Z5199:=m.poolC true [14,21,37] [] 0 0 (by decide)
  have Z5204:=m.poolC true [14,21,55] [] 0 0 (by decide)
  have Z5209:=m.poolC true [14,22,26] [] 0 0 (by decide)
  have Z5210:=m.poolC true [14,22,28] [] 0 0 (by decide)
  have Z5211:=m.poolC true [14,22,31] [] 0 0 (by decide)
  have Z5212:=m.poolC true [14,22,35] [] 0 0 (by decide)
  have Z5213:=m.poolC true [14,22,37] [] 0 0 (by decide)
  have Z5214:=m.poolC true [14,22,38] [] 0 0 (by decide)
  have Z5215:=m.poolC true [14,22,41] [] 0 0 (by decide)
  have Z5216:=m.poolC true [14,22,42] [] 0 0 (by decide)
  have Z5217:=m.poolC true [14,22,47] [] 0 0 (by decide)
  have Z5218:=m.poolC true [14,22,55] [] 0 0 (by decide)
  have Z5219:=m.poolC true [14,22,59] [] 0 0 (by decide)
  have Z5220:=m.poolC true [14,22,61] [] 0 0 (by decide)
  have Z5221:=m.poolC true [14,22,62] [] 0 0 (by decide)
  have Z5236:=m.poolC true [14,26,31] [] 0 0 (by decide)
  have Z5238:=m.poolC true [14,26,37] [] 0 0 (by decide)
  have Z5240:=m.poolC true [14,26,41] [] 0 0 (by decide)
  have Z5241:=m.poolC true [14,26,42] [] 0 0 (by decide)
  have Z5243:=m.poolC true [14,26,55] [] 0 0 (by decide)
  have Z5245:=m.poolC true [14,26,61] [] 0 0 (by decide)
  have Z5246:=m.poolC true [14,26,62] [] 0 0 (by decide)
  have Z5247:=m.poolC true [14,28,31] [] 0 0 (by decide)
  have Z5254:=m.poolC true [14,28,55] [] 0 0 (by decide)
  have Z5258:=m.poolC true [14,31,35] [] 0 0 (by decide)
  have Z5263:=m.poolC true [14,31,47] [] 0 0 (by decide)
  have Z5264:=m.poolC true [14,31,55] [] 0 0 (by decide)
  have Z5265:=m.poolC true [14,31,59] [] 0 0 (by decide)
  have Z5267:=m.poolC true [14,31,62] [] 0 0 (by decide)
  have Z5268:=m.poolC true [14,35,37] [] 0 0 (by decide)
  have Z5270:=m.poolC true [14,35,41] [] 0 0 (by decide)
  have Z5273:=m.poolC true [14,35,55] [] 0 0 (by decide)
  have Z5279:=m.poolC true [14,37,42] [] 0 0 (by decide)
  have Z5281:=m.poolC true [14,37,55] [] 0 0 (by decide)
  have Z5285:=m.poolC true [14,38,41] [] 0 0 (by decide)
  have Z5288:=m.poolC true [14,38,55] [] 0 0 (by decide)
  have Z5289:=m.poolC true [14,38,59] [] 0 0 (by decide)
  have Z5294:=m.poolC true [14,41,55] [] 0 0 (by decide)
  have Z5295:=m.poolC true [14,41,59] [] 0 0 (by decide)
  have Z5298:=m.poolC true [14,42,47] [] 0 0 (by decide)
  have Z5299:=m.poolC true [14,42,55] [] 0 0 (by decide)
  have Z5302:=m.poolC true [14,42,62] [] 0 0 (by decide)
  have Z5303:=m.poolC true [14,47,55] [] 0 0 (by decide)
  have Z5304:=m.poolC true [14,47,59] [] 0 0 (by decide)
  have Z5307:=m.poolC true [14,55,59] [] 0 0 (by decide)
  have Z5308:=m.poolC true [14,55,61] [] 0 0 (by decide)
  have Z5309:=m.poolC true [14,55,62] [] 0 0 (by decide)
  have Z5311:=m.poolC true [14,59,62] [] 0 0 (by decide)
  have Z5315:=m.poolC true [21,22,28] [] 0 0 (by decide)
  have Z5316:=m.poolC true [21,22,31] [] 0 0 (by decide)
  have Z5318:=m.poolC true [21,22,37] [] 0 0 (by decide)
  have Z5319:=m.poolC true [21,22,38] [] 0 0 (by decide)
  have Z5322:=m.poolC true [21,22,47] [] 0 0 (by decide)
  have Z5323:=m.poolC true [21,22,55] [] 0 0 (by decide)
  have Z5325:=m.poolC true [21,22,61] [] 0 0 (by decide)
  have Z5326:=m.poolC true [21,22,62] [] 0 0 (by decide)
  have Z5329:=m.poolC true [21,25,31] [] 0 0 (by decide)
  have Z5331:=m.poolC true [21,25,37] [] 0 0 (by decide)
  have Z5341:=m.poolC true [21,26,31] [] 0 0 (by decide)
  have Z5346:=m.poolC true [21,26,42] [] 0 0 (by decide)
  have Z5348:=m.poolC true [21,26,55] [] 0 0 (by decide)
  have Z5352:=m.poolC true [21,28,31] [] 0 0 (by decide)
  have Z5358:=m.poolC true [21,28,47] [] 0 0 (by decide)
  have Z5359:=m.poolC true [21,28,55] [] 0 0 (by decide)
  have Z5361:=m.poolC true [21,28,61] [] 0 0 (by decide)
  have Z5363:=m.poolC true [21,31,35] [] 0 0 (by decide)
  have Z5364:=m.poolC true [21,31,37] [] 0 0 (by decide)
  have Z5365:=m.poolC true [21,31,38] [] 0 0 (by decide)
  have Z5366:=m.poolC true [21,31,41] [] 0 0 (by decide)
  have Z5367:=m.poolC true [21,31,42] [] 0 0 (by decide)
  have Z5368:=m.poolC true [21,31,47] [] 0 0 (by decide)
  have Z5369:=m.poolC true [21,31,55] [] 0 0 (by decide)
  have Z5370:=m.poolC true [21,31,59] [] 0 0 (by decide)
  have Z5371:=m.poolC true [21,31,61] [] 0 0 (by decide)
  have Z5372:=m.poolC true [21,31,62] [] 0 0 (by decide)
  have Z5378:=m.poolC true [21,35,55] [] 0 0 (by decide)
  have Z5382:=m.poolC true [21,37,38] [] 0 0 (by decide)
  have Z5383:=m.poolC true [21,37,41] [] 0 0 (by decide)
  have Z5385:=m.poolC true [21,37,47] [] 0 0 (by decide)
  have Z5386:=m.poolC true [21,37,55] [] 0 0 (by decide)
  have Z5389:=m.poolC true [21,37,62] [] 0 0 (by decide)
  have Z5393:=m.poolC true [21,38,55] [] 0 0 (by decide)
  have Z5395:=m.poolC true [21,38,61] [] 0 0 (by decide)
  have Z5404:=m.poolC true [21,42,55] [] 0 0 (by decide)
  have Z5408:=m.poolC true [21,47,55] [] 0 0 (by decide)
  have Z5411:=m.poolC true [21,47,62] [] 0 0 (by decide)
  have Z5413:=m.poolC true [21,55,61] [] 0 0 (by decide)
  have Z5414:=m.poolC true [21,55,62] [] 0 0 (by decide)
  have Z5416:=m.poolC true [21,59,62] [] 0 0 (by decide)
  have Z5424:=m.poolC true [22,25,41] [] 0 0 (by decide)
  have Z5434:=m.poolC true [22,26,37] [] 0 0 (by decide)
  have Z5437:=m.poolC true [22,26,42] [] 0 0 (by decide)
  have Z5439:=m.poolC true [22,26,55] [] 0 0 (by decide)
  have Z5442:=m.poolC true [22,26,62] [] 0 0 (by decide)
  have Z5443:=m.poolC true [22,28,31] [] 0 0 (by decide)
  have Z5449:=m.poolC true [22,28,47] [] 0 0 (by decide)
  have Z5450:=m.poolC true [22,28,55] [] 0 0 (by decide)
  have Z5453:=m.poolC true [22,28,62] [] 0 0 (by decide)
  have Z5456:=m.poolC true [22,31,38] [] 0 0 (by decide)
  have Z5457:=m.poolC true [22,31,41] [] 0 0 (by decide)
  have Z5459:=m.poolC true [22,31,47] [] 0 0 (by decide)
  have Z5460:=m.poolC true [22,31,55] [] 0 0 (by decide)
  have Z5462:=m.poolC true [22,31,61] [] 0 0 (by decide)
  have Z5463:=m.poolC true [22,31,62] [] 0 0 (by decide)
  have Z5464:=m.poolC true [22,35,37] [] 0 0 (by decide)
  have Z5465:=m.poolC true [22,35,38] [] 0 0 (by decide)
  have Z5466:=m.poolC true [22,35,41] [] 0 0 (by decide)
  have Z5468:=m.poolC true [22,35,47] [] 0 0 (by decide)
  have Z5469:=m.poolC true [22,35,55] [] 0 0 (by decide)
  have Z5472:=m.poolC true [22,35,62] [] 0 0 (by decide)
  have Z5475:=m.poolC true [22,37,42] [] 0 0 (by decide)
  have Z5477:=m.poolC true [22,37,55] [] 0 0 (by decide)
  have Z5478:=m.poolC true [22,37,59] [] 0 0 (by decide)
  have Z5480:=m.poolC true [22,37,62] [] 0 0 (by decide)
  have Z5481:=m.poolC true [22,38,41] [] 0 0 (by decide)
  have Z5482:=m.poolC true [22,38,42] [] 0 0 (by decide)
  have Z5483:=m.poolC true [22,38,47] [] 0 0 (by decide)
  have Z5484:=m.poolC true [22,38,55] [] 0 0 (by decide)
  have Z5485:=m.poolC true [22,38,59] [] 0 0 (by decide)
  have Z5486:=m.poolC true [22,38,61] [] 0 0 (by decide)
  have Z5487:=m.poolC true [22,38,62] [] 0 0 (by decide)
  have Z5488:=m.poolC true [22,41,42] [] 0 0 (by decide)
  have Z5489:=m.poolC true [22,41,47] [] 0 0 (by decide)
  have Z5490:=m.poolC true [22,41,55] [] 0 0 (by decide)
  have Z5491:=m.poolC true [22,41,59] [] 0 0 (by decide)
  have Z5493:=m.poolC true [22,41,62] [] 0 0 (by decide)
  have Z5494:=m.poolC true [22,42,47] [] 0 0 (by decide)
  have Z5495:=m.poolC true [22,42,55] [] 0 0 (by decide)
  have Z5498:=m.poolC true [22,42,62] [] 0 0 (by decide)
  have Z5499:=m.poolC true [22,47,55] [] 0 0 (by decide)
  have Z5500:=m.poolC true [22,47,59] [] 0 0 (by decide)
  have Z5502:=m.poolC true [22,47,62] [] 0 0 (by decide)
  have Z5503:=m.poolC true [22,55,59] [] 0 0 (by decide)
  have Z5504:=m.poolC true [22,55,61] [] 0 0 (by decide)
  have Z5505:=m.poolC true [22,55,62] [] 0 0 (by decide)
  have Z5507:=m.poolC true [22,59,62] [] 0 0 (by decide)
  have Z5508:=m.poolC true [22,61,62] [] 0 0 (by decide)
  have Z5509:=m.poolC true [25,26,28] [] 0 0 (by decide)
  have Z5514:=m.poolC true [25,26,41] [] 0 0 (by decide)
  have Z5515:=m.poolC true [25,26,42] [] 0 0 (by decide)
  have Z5517:=m.poolC true [25,26,55] [] 0 0 (by decide)
  have Z5525:=m.poolC true [25,28,41] [] 0 0 (by decide)
  have Z5527:=m.poolC true [25,28,47] [] 0 0 (by decide)
  have Z5528:=m.poolC true [25,28,55] [] 0 0 (by decide)
  have Z5552:=m.poolC true [25,37,41] [] 0 0 (by decide)
  have Z5555:=m.poolC true [25,37,55] [] 0 0 (by decide)
  have Z5559:=m.poolC true [25,38,41] [] 0 0 (by decide)
  have Z5560:=m.poolC true [25,38,42] [] 0 0 (by decide)
  have Z5567:=m.poolC true [25,41,47] [] 0 0 (by decide)
  have Z5568:=m.poolC true [25,41,55] [] 0 0 (by decide)
  have Z5569:=m.poolC true [25,41,59] [] 0 0 (by decide)
  have Z5573:=m.poolC true [25,42,55] [] 0 0 (by decide)
  have Z5577:=m.poolC true [25,47,55] [] 0 0 (by decide)
  have Z5582:=m.poolC true [25,55,61] [] 0 0 (by decide)
  have Z5583:=m.poolC true [25,55,62] [] 0 0 (by decide)
  have Z5585:=m.poolC true [25,59,62] [] 0 0 (by decide)
  have Z5592:=m.poolC true [26,28,42] [] 0 0 (by decide)
  have Z5594:=m.poolC true [26,28,55] [] 0 0 (by decide)
  have Z5595:=m.poolC true [26,28,59] [] 0 0 (by decide)
  have Z5597:=m.poolC true [26,28,62] [] 0 0 (by decide)
  have Z5601:=m.poolC true [26,31,41] [] 0 0 (by decide)
  have Z5602:=m.poolC true [26,31,42] [] 0 0 (by decide)
  have Z5604:=m.poolC true [26,31,55] [] 0 0 (by decide)
  have Z5605:=m.poolC true [26,31,59] [] 0 0 (by decide)
  have Z5607:=m.poolC true [26,31,62] [] 0 0 (by decide)
  have Z5616:=m.poolC true [26,35,62] [] 0 0 (by decide)
  have Z5617:=m.poolC true [26,37,38] [] 0 0 (by decide)
  have Z5618:=m.poolC true [26,37,41] [] 0 0 (by decide)
  have Z5619:=m.poolC true [26,37,42] [] 0 0 (by decide)
  have Z5620:=m.poolC true [26,37,47] [] 0 0 (by decide)
  have Z5621:=m.poolC true [26,37,55] [] 0 0 (by decide)
  have Z5622:=m.poolC true [26,37,59] [] 0 0 (by decide)
  have Z5623:=m.poolC true [26,37,61] [] 0 0 (by decide)
  have Z5624:=m.poolC true [26,37,62] [] 0 0 (by decide)
  have Z5625:=m.poolC true [26,38,41] [] 0 0 (by decide)
  have Z5626:=m.poolC true [26,38,42] [] 0 0 (by decide)
  have Z5628:=m.poolC true [26,38,55] [] 0 0 (by decide)
  have Z5629:=m.poolC true [26,38,59] [] 0 0 (by decide)
  have Z5631:=m.poolC true [26,38,62] [] 0 0 (by decide)
  have Z5632:=m.poolC true [26,41,42] [] 0 0 (by decide)
  have Z5633:=m.poolC true [26,41,47] [] 0 0 (by decide)
  have Z5634:=m.poolC true [26,41,55] [] 0 0 (by decide)
  have Z5635:=m.poolC true [26,41,59] [] 0 0 (by decide)
  have Z5638:=m.poolC true [26,42,47] [] 0 0 (by decide)
  have Z5639:=m.poolC true [26,42,55] [] 0 0 (by decide)
  have Z5640:=m.poolC true [26,42,59] [] 0 0 (by decide)
  have Z5641:=m.poolC true [26,42,61] [] 0 0 (by decide)
  have Z5642:=m.poolC true [26,42,62] [] 0 0 (by decide)
  have Z5643:=m.poolC true [26,47,55] [] 0 0 (by decide)
  have Z5644:=m.poolC true [26,47,59] [] 0 0 (by decide)
  have Z5646:=m.poolC true [26,47,62] [] 0 0 (by decide)
  have Z5647:=m.poolC true [26,55,59] [] 0 0 (by decide)
  have Z5648:=m.poolC true [26,55,61] [] 0 0 (by decide)
  have Z5649:=m.poolC true [26,55,62] [] 0 0 (by decide)
  have Z5650:=m.poolC true [26,59,61] [] 0 0 (by decide)
  have Z5651:=m.poolC true [26,59,62] [] 0 0 (by decide)
  have Z5652:=m.poolC true [26,61,62] [] 0 0 (by decide)
  have Z5653:=m.poolC true [28,31,35] [] 0 0 (by decide)
  have Z5658:=m.poolC true [28,31,47] [] 0 0 (by decide)
  have Z5659:=m.poolC true [28,31,55] [] 0 0 (by decide)
  have Z5661:=m.poolC true [28,31,61] [] 0 0 (by decide)
  have Z5662:=m.poolC true [28,31,62] [] 0 0 (by decide)
  have Z5668:=m.poolC true [28,35,55] [] 0 0 (by decide)
  have Z5676:=m.poolC true [28,37,55] [] 0 0 (by decide)
  have Z5683:=m.poolC true [28,38,55] [] 0 0 (by decide)
  have Z5689:=m.poolC true [28,41,55] [] 0 0 (by decide)
  have Z5690:=m.poolC true [28,41,59] [] 0 0 (by decide)
  have Z5693:=m.poolC true [28,42,47] [] 0 0 (by decide)
  have Z5698:=m.poolC true [28,47,55] [] 0 0 (by decide)
  have Z5699:=m.poolC true [28,47,59] [] 0 0 (by decide)
  have Z5703:=m.poolC true [28,55,61] [] 0 0 (by decide)
  have Z5704:=m.poolC true [28,55,62] [] 0 0 (by decide)
  have Z5713:=m.poolC true [31,35,55] [] 0 0 (by decide)
  have Z5716:=m.poolC true [31,35,62] [] 0 0 (by decide)
  have Z5721:=m.poolC true [31,37,55] [] 0 0 (by decide)
  have Z5724:=m.poolC true [31,37,62] [] 0 0 (by decide)
  have Z5726:=m.poolC true [31,38,42] [] 0 0 (by decide)
  have Z5727:=m.poolC true [31,38,47] [] 0 0 (by decide)
  have Z5728:=m.poolC true [31,38,55] [] 0 0 (by decide)
  have Z5732:=m.poolC true [31,41,42] [] 0 0 (by decide)
  have Z5734:=m.poolC true [31,41,55] [] 0 0 (by decide)
  have Z5735:=m.poolC true [31,41,59] [] 0 0 (by decide)
  have Z5737:=m.poolC true [31,41,62] [] 0 0 (by decide)
  have Z5738:=m.poolC true [31,42,47] [] 0 0 (by decide)
  have Z5739:=m.poolC true [31,42,55] [] 0 0 (by decide)
  have Z5743:=m.poolC true [31,47,55] [] 0 0 (by decide)
  have Z5744:=m.poolC true [31,47,59] [] 0 0 (by decide)
  have Z5746:=m.poolC true [31,47,62] [] 0 0 (by decide)
  have Z5748:=m.poolC true [31,55,61] [] 0 0 (by decide)
  have Z5749:=m.poolC true [31,55,62] [] 0 0 (by decide)
  have Z5751:=m.poolC true [31,59,62] [] 0 0 (by decide)
  have Z5755:=m.poolC true [35,37,42] [] 0 0 (by decide)
  have Z5757:=m.poolC true [35,37,55] [] 0 0 (by decide)
  have Z5760:=m.poolC true [35,37,62] [] 0 0 (by decide)
  have Z5761:=m.poolC true [35,38,41] [] 0 0 (by decide)
  have Z5764:=m.poolC true [35,38,55] [] 0 0 (by decide)
  have Z5769:=m.poolC true [35,41,47] [] 0 0 (by decide)
  have Z5770:=m.poolC true [35,41,55] [] 0 0 (by decide)
  have Z5771:=m.poolC true [35,41,59] [] 0 0 (by decide)
  have Z5772:=m.poolC true [35,41,61] [] 0 0 (by decide)
  have Z5775:=m.poolC true [35,42,55] [] 0 0 (by decide)
  have Z5779:=m.poolC true [35,47,55] [] 0 0 (by decide)
  have Z5784:=m.poolC true [35,55,61] [] 0 0 (by decide)
  have Z5785:=m.poolC true [35,55,62] [] 0 0 (by decide)
  have Z5787:=m.poolC true [35,59,62] [] 0 0 (by decide)
  have Z5792:=m.poolC true [37,38,55] [] 0 0 (by decide)
  have Z5793:=m.poolC true [37,38,59] [] 0 0 (by decide)
  have Z5796:=m.poolC true [37,41,42] [] 0 0 (by decide)
  have Z5797:=m.poolC true [37,41,47] [] 0 0 (by decide)
  have Z5798:=m.poolC true [37,41,55] [] 0 0 (by decide)
  have Z5803:=m.poolC true [37,42,55] [] 0 0 (by decide)
  have Z5807:=m.poolC true [37,47,55] [] 0 0 (by decide)
  have Z5808:=m.poolC true [37,47,59] [] 0 0 (by decide)
  have Z5811:=m.poolC true [37,55,59] [] 0 0 (by decide)
  have Z5812:=m.poolC true [37,55,61] [] 0 0 (by decide)
  have Z5813:=m.poolC true [37,55,62] [] 0 0 (by decide)
  have Z5815:=m.poolC true [37,59,62] [] 0 0 (by decide)
  have Z5817:=m.poolC true [38,41,42] [] 0 0 (by decide)
  have Z5819:=m.poolC true [38,41,55] [] 0 0 (by decide)
  have Z5820:=m.poolC true [38,41,59] [] 0 0 (by decide)
  have Z5823:=m.poolC true [38,42,47] [] 0 0 (by decide)
  have Z5824:=m.poolC true [38,42,55] [] 0 0 (by decide)
  have Z5826:=m.poolC true [38,42,61] [] 0 0 (by decide)
  have Z5827:=m.poolC true [38,42,62] [] 0 0 (by decide)
  have Z5828:=m.poolC true [38,47,55] [] 0 0 (by decide)
  have Z5829:=m.poolC true [38,47,59] [] 0 0 (by decide)
  have Z5831:=m.poolC true [38,47,62] [] 0 0 (by decide)
  have Z5832:=m.poolC true [38,55,59] [] 0 0 (by decide)
  have Z5833:=m.poolC true [38,55,61] [] 0 0 (by decide)
  have Z5834:=m.poolC true [38,55,62] [] 0 0 (by decide)
  have Z5836:=m.poolC true [38,59,62] [] 0 0 (by decide)
  have Z5838:=m.poolC true [41,42,47] [] 0 0 (by decide)
  have Z5839:=m.poolC true [41,42,55] [] 0 0 (by decide)
  have Z5842:=m.poolC true [41,42,62] [] 0 0 (by decide)
  have Z5843:=m.poolC true [41,47,55] [] 0 0 (by decide)
  have Z5844:=m.poolC true [41,47,59] [] 0 0 (by decide)
  have Z5847:=m.poolC true [41,55,59] [] 0 0 (by decide)
  have Z5848:=m.poolC true [41,55,61] [] 0 0 (by decide)
  have Z5849:=m.poolC true [41,55,62] [] 0 0 (by decide)
  have Z5851:=m.poolC true [41,59,62] [] 0 0 (by decide)
  have Z5853:=m.poolC true [42,47,55] [] 0 0 (by decide)
  have Z5854:=m.poolC true [42,47,59] [] 0 0 (by decide)
  have Z5856:=m.poolC true [42,47,62] [] 0 0 (by decide)
  have Z5858:=m.poolC true [42,55,61] [] 0 0 (by decide)
  have Z5859:=m.poolC true [42,55,62] [] 0 0 (by decide)
  have Z5863:=m.poolC true [47,55,59] [] 0 0 (by decide)
  have Z5864:=m.poolC true [47,55,61] [] 0 0 (by decide)
  have Z5865:=m.poolC true [47,55,62] [] 0 0 (by decide)
  have Z5867:=m.poolC true [47,59,62] [] 0 0 (by decide)
  have Z5869:=m.poolC true [55,59,61] [] 0 0 (by decide)
  have Z5870:=m.poolC true [55,59,62] [] 0 0 (by decide)
  have Z5871:=m.poolC true [55,61,62] [] 0 0 (by decide)
  have Z5873:=m.poolC false [5] [] 0 0 (by decide)
  have Z5874:=m.poolC false [6] [] 0 0 (by decide)
  have Z5876:=m.poolC false [10] [] 0 0 (by decide)
  have Z5877:=m.poolC false [15] [] 0 0 (by decide)
  have Z5880:=m.poolC false [29] [] 0 0 (by decide)
  have Z5881:=m.poolC false [30] [] 0 0 (by decide)
  have Z5882:=m.poolC false [33] [] 0 0 (by decide)
  have Z5883:=m.poolC false [34] [] 0 0 (by decide)
  have Z5884:=m.poolC false [39] [] 0 0 (by decide)
  have Z5885:=m.poolC false [43] [] 0 0 (by decide)
  have Z5886:=m.poolC false [53] [] 0 0 (by decide)
  have Z5887:=m.poolC false [54] [] 0 0 (by decide)
  have Z5888:=m.poolC false [57] [] 0 0 (by decide)
  have Z5889:=m.poolC false [58] [] 0 0 (by decide)
  have Z5890:=m.poolC false [63] [] 0 0 (by decide)
  intro h10 h21 h25 h35 h56 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u25 (R u10 (R u1 Z414 1) 10) 25)
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3002,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z771,Z3722,Z771,Z771⟩,⟨Z1589,(R (R Z4984 u76 76) u106 106),Z1589,Z1589⟩,⟨(R Z2293 u76 76),Z5631,(R Z2293 u76 76),(R Z2293 u76 76)⟩⟩,⟨⟨Z268,(R u109 Z3151 109),Z268,Z268⟩,⟨(R u84 Z1016 84),Z3890,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 Z1799 99),Z5147,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2467,(R Z5784 u56 56),Z2467,Z2467⟩⟩,⟨⟨Z353,Z3271,Z353,Z353⟩,⟨(R u25 Z1236 25),(R Z4654 u106 106),(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z1975,Z5318,Z1975,Z1975⟩,(R u20 Z2648 20)⟩,⟨⟨(R Z560 u76 76),Z3420,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1509,Z4838,Z1509,Z1509⟩,⟨Z2081,(R Z5481 u106 106),Z2081,Z2081⟩,Z2830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3028,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,Z3769,Z788,Z788⟩,⟨Z1606,(R (R Z5017 u56 56) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z5650,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3195,Z289,Z289⟩,⟨(R u21 Z1084 21),(R (R Z4107 u56 56) u76 76),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u99 Z1846 99),Z5209,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2485,(R (R Z5819 u56 56) u106 106),Z2485,Z2485⟩⟩,⟨⟨Z392,Z3297,Z392,Z392⟩,⟨(R (R Z1338 u74 74) u89 89),(R Z4742 u76 76),(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,⟨(R u99 Z2016 99),Z5364,(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u109 Z659 109),Z3472,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1534,Z4878,Z1534,Z1534⟩,⟨(R u99 Z2217 99),Z5500,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2876⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3053,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z813,Z3825,Z813,Z813⟩,⟨Z1642,(R (R Z5041 u76 76) u106 106),Z1642,Z1642⟩,⟨(R Z2381 u106 106),(R Z5703 u56 56),(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z310,Z3218,Z310,Z310⟩,⟨(R u21 Z1133 21),Z4266,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u109 Z1911 109),Z5241,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u113 Z2508 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u10 Z472 10),Z3316,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1390 u89 89),(R Z4764 u56 56),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2045,Z5395,Z2045,Z2045⟩,Z2771⟩,⟨⟨Z713,Z3599,Z713,Z713⟩,⟨Z1553,(R Z4899 u56 56),Z1553,Z1553⟩,⟨Z2244,(R Z5559 u106 106),Z2244,Z2244⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨Z194,Z3095,Z194,Z194⟩,⟨Z934,Z3861,Z934,Z934⟩,⟨Z1733,Z5077,Z1733,Z1733⟩,⟨(R u109 Z2424 109),Z5744,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z333,Z3252,Z333,Z333⟩,⟨(R Z1179 u85 85),(R Z4454 u56 56),(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨Z1957,(R Z5285 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2553 113),(R Z5870 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z522,Z3373,Z522,Z522⟩,⟨(R u25 Z1448 25),Z4803,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2065,Z5456,Z2065,Z2065⟩,Z2807⟩,⟨⟨Z751,Z3633,Z751,Z751⟩,⟨Z1571,(R (R Z4933 u56 56) u76 76),Z1571,Z1571⟩,⟨Z2260,(R Z5604 u56 56),Z2260,Z2260⟩,Z2970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3009,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z775,Z3729,Z775,Z775⟩,⟨Z1594,(R Z4989 u76 76),Z1594,Z1594⟩,⟨(R u45 Z2312 45),(R Z5635 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z272,Z3171,Z272,Z272⟩,⟨(R u84 Z1020 84),Z3986,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1811 99),(R Z5161 u56 56),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2472,Z5793,Z2472,Z2472⟩⟩,⟨⟨Z366,Z3280,Z366,Z366⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),(R Z4678 u56 56),(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨Z1987,Z5325,Z1987,Z1987⟩,(R u84 Z2670 84)⟩,⟨⟨Z564,Z3427,Z564,Z564⟩,⟨Z1519,Z4853,Z1519,Z1519⟩,⟨(R u109 Z2122 109),Z5485,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3037,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z796,Z3810,Z796,Z796⟩,⟨Z1622,(R Z5024 u76 76),Z1622,Z1622⟩,⟨(R u109 Z2328 109),Z5658,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z294,Z3200,Z294,Z294⟩,⟨Z1116,Z4171,Z1116,Z1116⟩,⟨(R u99 Z1850 99),Z5213,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2491 49),Z5826,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z397,Z3303,Z397,Z397⟩,⟨(R u25 Z1354 25),(R Z4746 u76 76),(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨(R u99 Z2022 99),Z5368,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2751⟩,⟨⟨Z671,Z3519,Z671,Z671⟩,⟨Z1539,Z4882,Z1539,Z1539⟩,⟨Z2221,(R Z5505 u56 56),Z2221,Z2221⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3078,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z823,Z3847,Z823,Z823⟩,⟨Z1648,(R Z5045 u76 76),Z1648,Z1648⟩,⟨(R u45 Z2396 45),(R Z5721 u56 56),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z320,Z3234,Z320,Z320⟩,⟨(R u21 Z1145 21),Z4327,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨Z1928,Z5247,Z1928,Z1928⟩,⟨(R u113 Z2514 113),(R (R Z5849 u56 56) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u10 Z477 10),Z3320,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u20 Z1402 20),(R Z4780 u56 56),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2053 u56 56),(R Z5413 u56 56),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z2776⟩,⟨⟨(R Z720 u74 74),Z3606,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1557,(R Z4907 u76 76),Z1557,Z1557⟩,⟨Z2248,(R Z5569 u106 106),Z2248,Z2248⟩,(R Z2942 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3101,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z970 84),Z3875,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1737,Z5090,Z1737,Z1737⟩,⟨Z2446,Z5751,Z2446,Z2446⟩⟩,⟨⟨Z340,Z3257,Z340,Z340⟩,⟨(R u20 Z1199 20),Z4535,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1963,(R Z5295 u106 106),Z1963,Z1963⟩,⟨(R u113 Z2557 113),Z5876,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z534 u9 9),Z3380,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1476,Z4807,Z1476,Z1476⟩,⟨Z2069,Z5462,Z2069,Z2069⟩,(R Z2811 u56 56)⟩,⟨⟨Z756,Z3641,Z756,Z756⟩,⟨Z1575,(R Z4946 u76 76),Z1575,Z1575⟩,⟨Z2264,Z5617,Z2264,Z2264⟩,Z2976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3018,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,Z3739,Z779,Z779⟩,⟨Z1598,(R (R Z4998 u56 56) u76 76),Z1598,Z1598⟩,⟨(R u109 Z2316 109),Z5641,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z277,Z3181,Z277,Z277⟩,⟨(R u21 (R Z1044 u17 17) 21),(R Z4034 u56 56),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5179 u56 56),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2477,(R Z5803 u56 56),Z2477,Z2477⟩⟩,⟨⟨Z381,Z3287,Z381,Z381⟩,⟨(R u25 (R u10 Z1294 10) 25),Z4699,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨(R Z2003 u35 35),Z5341,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z2675⟩,⟨⟨(R u10 Z578 10),Z3456,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1523,(R Z4864 u56 56),Z1523,Z1523⟩,⟨Z2150,(R Z5489 u106 106),Z2150,Z2150⟩,Z2839⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3044,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z800,Z3816,Z800,Z800⟩,⟨Z1631,(R Z5030 u76 76),Z1631,Z1631⟩,⟨(R u45 Z2332 45),(R Z5668 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z298,Z3204,Z298,Z298⟩,⟨Z1120,Z4202,Z1120,Z1120⟩,⟨Z1855,Z5217,Z1855,Z1855⟩,⟨(R u49 Z2496 49),Z5831,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z403,Z3308,Z403,Z403⟩,⟨Z1374,(R Z4750 u76 76),Z1374,Z1374⟩,⟨Z2031,Z5372,Z2031,Z2031⟩,(R Z2757 u56 56)⟩,⟨⟨Z685,Z3525,Z685,Z685⟩,⟨Z1545,(R Z4888 u106 106),Z1545,Z1545⟩,⟨(R u99 Z2229 99),(R Z5514 u106 106),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2890⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3082,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z827,Z3852,Z827,Z827⟩,⟨Z1657,(R (R Z5051 u56 56) u76 76),Z1657,Z1657⟩,⟨(R u109 Z2410 109),(R Z5728 u56 56),(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z324,Z3241,Z324,Z324⟩,⟨Z1165,Z4350,Z1165,Z1165⟩,⟨Z1940,(R Z5264 u56 56),Z1940,Z1940⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5856,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z3324,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u20 Z1414 20),Z4788,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2057,Z5434,Z2057,Z2057⟩,Z2782⟩,⟨⟨Z729,Z3612,Z729,Z729⟩,⟨Z1561,(R Z4916 u76 76),Z1561,Z1561⟩,⟨Z2252,(R Z5583 u56 56),Z2252,Z2252⟩,Z2960⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u45 Z3108 45),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1008 84),Z3880,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1759 u97 97) u106 106),Z5106,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2455,(R Z5761 u106 106),Z2455,Z2455⟩⟩,⟨⟨Z344,Z3261,Z344,Z344⟩,⟨(R u84 Z1215 84),(R Z4606 u56 56),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1967,(R Z5303 u56 56),Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z5882,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z538 u9 9),Z3386,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R Z1496 u89 89),Z4812,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2073,(R Z5466 u106 106),Z2073,Z2073⟩,Z2816⟩,⟨⟨Z760,Z3680,Z760,Z760⟩,⟨Z1579,(R Z4958 u76 76),Z1579,Z1579⟩,⟨Z2268,(R Z5621 u56 56),Z2268,Z2268⟩,Z2987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3023,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,Z3763,Z783,Z783⟩,⟨Z1602,(R (R Z5008 u56 56) u76 76),Z1602,Z1602⟩,⟨(R u109 Z2320 109),Z5646,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z284,Z3188,Z284,Z284⟩,⟨(R u21 (R Z1048 u17 17) 21),(R Z4099 u76 76),(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R Z1840 u35 35),Z5191,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2481,(R Z5812 u56 56),Z2481,Z2481⟩⟩,⟨⟨Z387,Z3292,Z387,Z387⟩,⟨Z1327,(R Z4733 u76 76),Z1327,Z1327⟩,⟨(R u99 Z2009 99),Z5358,(R u99 Z2009 99),(R u99 Z2009 99)⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨(R u109 Z648 109),Z3467,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1527,Z4873,Z1527,Z1527⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,Z2870⟩⟩,⟨⟨⟨Z88,Z3049,Z88,Z88⟩,⟨Z806,Z3821,Z806,Z806⟩,⟨Z1635,(R (R Z5037 u76 76) u106 106),Z1635,Z1635⟩,⟨(R u109 Z2359 109),(R Z5690 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z304,Z3208,Z304,Z304⟩,⟨(R Z1124 u85 85),(R Z4239 u56 56),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u45 Z1873 45),Z5221,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2502 49),Z5836,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3312,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,Z4756,Z1386,Z1386⟩,⟨Z2037,Z5385,Z2037,Z2037⟩,Z2762⟩,⟨⟨Z700,Z3559,Z700,Z700⟩,⟨Z1549,(R Z4894 u56 56),Z1549,Z1549⟩,⟨(R u99 Z2235 99),Z5527,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3090,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3856,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z5062,Z1712,Z1712⟩,⟨(R u109 Z2420 109),(R Z5737 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z329,Z3246,Z329,Z329⟩,⟨Z1175,Z4434,Z1175,Z1175⟩,⟨Z1951,(R Z5270 u106 106),Z1951,Z1951⟩,⟨(R u49 Z2530 49),(R Z5864 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z512,Z3328,Z512,Z512⟩,⟨(R u84 Z1431 84),(R Z4795 u56 56),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2061,Z5443,Z2061,Z2061⟩,Z2786⟩,⟨⟨Z745,Z3618,Z745,Z745⟩,⟨Z1565,(R Z4926 u76 76),Z1565,Z1565⟩,⟨Z2256,Z5595,Z2256,Z2256⟩,Z2965⟩⟩,⟨⟨⟨Z261,(R u109 Z3141 109),Z261,Z261⟩,⟨(R u84 Z1012 84),Z3886,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1763 u97 97) u106 106),Z5125,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2459,(R Z5771 u106 106),Z2459,Z2459⟩⟩,⟨⟨Z349,Z3265,Z349,Z349⟩,⟨(R u84 Z1225 84),Z4630,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1971,(R Z5309 u56 56),Z1971,Z1971⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5887,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z555,Z3413,Z555,Z555⟩,⟨Z1504,Z4832,Z1504,Z1504⟩,⟨Z2077,Z5475,Z2077,Z2077⟩,Z2822⟩,⟨⟨Z767,Z3691,Z767,Z767⟩,⟨Z1585,(R Z4967 u76 76),Z1585,Z1585⟩,⟨Z2285,(R Z5625 u106 106),Z2285,Z2285⟩,(R Z2996 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3003,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z772,Z3725,Z772,Z772⟩,⟨Z1590,(R Z4985 u76 76),Z1590,Z1590⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5632 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩⟩,⟨⟨Z269,Z3153,Z269,Z269⟩,⟨(R u84 Z1017 84),Z3892,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1800 99),(R Z5150 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2468,(R Z5785 u56 56),Z2468,Z2468⟩⟩,⟨⟨Z355,Z3274,Z355,Z355⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),(R (R Z4659 u56 56) u106 106),(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨Z1976,Z5319,Z1976,Z1976⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z561 u76 76),Z3422,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1514,(R Z4842 u106 106),Z1514,Z1514⟩,⟨Z2082,Z5482,Z2082,Z2082⟩,Z2831⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3031,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z790,Z3771,Z790,Z790⟩,⟨Z1609,(R Z5021 u76 76),Z1609,Z1609⟩,⟨(R u109 Z2325 109),Z5651,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,Z3196,Z290,Z290⟩,⟨(R u21 Z1085 21),(R Z4111 u76 76),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u99 Z1847 99),Z5210,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2486,(R Z5820 u106 106),Z2486,Z2486⟩⟩,⟨⟨Z393,Z3298,Z393,Z393⟩,⟨(R Z1340 u74 74),(R Z4743 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2019,Z5365,Z2019,Z2019⟩,(R u113 Z2719 113)⟩,⟨⟨(R u109 Z660 109),Z3473,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,(R Z4879 u56 56),Z1536,Z1536⟩,⟨Z2218,Z5502,Z2218,Z2218⟩,Z2880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3055,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z817,Z3842,Z817,Z817⟩,⟨Z1644,(R Z5042 u76 76),Z1644,Z1644⟩,⟨(R u45 Z2383 45),(R Z5704 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z315,Z3220,Z315,Z315⟩,⟨(R u21 Z1142 21),Z4270,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u109 Z1912 109),(R Z5243 u56 56),(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u113 Z2510 113),(R Z5844 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u10 Z473 10),Z3317,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R Z1391 u89 89),Z4769,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2048,(R Z5404 u56 56),Z2048,Z2048⟩,Z2772⟩,⟨⟨Z717,Z3601,Z717,Z717⟩,⟨Z1554,(R Z4900 u56 56),Z1554,Z1554⟩,⟨Z2245,Z5560,Z2245,Z2245⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3097,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z967 84),Z3866,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1734,Z5079,Z1734,Z1734⟩,⟨Z2433,Z5746,Z2433,Z2433⟩⟩,⟨⟨Z334,Z3254,Z334,Z334⟩,⟨Z1180,Z4494,Z1180,Z1180⟩,⟨Z1960,(R Z5288 u56 56),Z1960,Z1960⟩,⟨(R u113 Z2554 113),(R Z5871 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z529,Z3375,Z529,Z529⟩,⟨(R u21 Z1449 21),Z4804,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2066,(R Z5457 u106 106),Z2066,Z2066⟩,(R Z2808 u56 56)⟩,⟨⟨Z752,Z3635,Z752,Z752⟩,⟨Z1572,(R Z4940 u76 76),Z1572,Z1572⟩,⟨Z2261,Z5605,Z2261,Z2261⟩,Z2971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3011,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z776,Z3730,Z776,Z776⟩,⟨Z1595,(R Z4990 u76 76),Z1595,Z1595⟩,⟨(R u109 Z2313 109),Z5638,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z273,Z3173,Z273,Z273⟩,⟨(R u84 Z1021 84),Z3990,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5164,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2473,(R Z5796 u106 106),Z2473,Z2473⟩⟩,⟨⟨Z368,Z3283,Z368,Z368⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),(R Z4679 u56 56),(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨Z1993,Z5326,Z1993,Z1993⟩,(R u84 Z2672 84)⟩,⟨⟨(R u10 Z566 10),Z3428,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1520,(R Z4855 u56 56),Z1520,Z1520⟩,⟨(R u109 Z2128 109),Z5486,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2836⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3038,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z797,Z3811,Z797,Z797⟩,⟨Z1627,(R (R Z5025 u56 56) u76 76),Z1627,Z1627⟩,⟨Z2329,(R Z5659 u56 56),Z2329,Z2329⟩⟩,⟨⟨Z295,Z3201,Z295,Z295⟩,⟨Z1117,(R Z4175 u56 56),Z1117,Z1117⟩,⟨(R u99 Z1851 99),Z5214,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u49 Z2492 49),Z5827,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z399,Z3304,Z399,Z399⟩,⟨(R u25 Z1357 25),(R (R Z4747 u56 56) u76 76),(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2023,(R Z5369 u56 56),Z2023,Z2023⟩,Z2752⟩,⟨⟨(R u10 Z676 10),Z3521,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1541,(R Z4883 u106 106),Z1541,Z1541⟩,⟨(R u99 Z2223 99),Z5507,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2887⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3079,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z824 u76 76),Z3848,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1654,(R Z5046 u76 76),Z1654,Z1654⟩,⟨(R u45 Z2397 45),Z5724,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z321,Z3235,Z321,Z321⟩,⟨Z1149,Z4334,Z1149,Z1149⟩,⟨Z1936,(R Z5254 u56 56),Z1936,Z1936⟩,⟨(R u113 Z2515 113),(R Z5851 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u10 Z478 10),Z3321,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u20 Z1403 20),Z4781,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2054 u56 56),(R Z5414 u56 56),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z2777⟩,⟨⟨(R Z722 u74 74),Z3608,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1558,(R Z4910 u76 76),Z1558,Z1558⟩,⟨Z2249,(R Z5573 u56 56),Z2249,Z2249⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3102,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z988,Z3876,Z988,Z988⟩,⟨Z1750,Z5091,Z1750,Z1750⟩,⟨Z2452,Z5755,Z2452,Z2452⟩⟩,⟨⟨Z341,Z3258,Z341,Z341⟩,⟨(R u84 Z1209 84),Z4570,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1964,Z5298,Z1964,Z1964⟩,⟨(R u113 Z2558 113),Z5877,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z535 u9 9),Z3382,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1477,Z4808,Z1477,Z1477⟩,⟨Z2070,Z5463,Z2070,Z2070⟩,(R Z2812 u56 56)⟩,⟨⟨Z757,Z3652,Z757,Z757⟩,⟨Z1576,(R Z4947 u76 76),Z1576,Z1576⟩,⟨Z2265,(R Z5618 u106 106),Z2265,Z2265⟩,Z2979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3020,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,Z3756,Z780,Z780⟩,⟨Z1599,(R (R Z5005 u76 76) u106 106),Z1599,Z1599⟩,⟨(R u109 Z2317 109),Z5642,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3182,Z281,Z281⟩,⟨(R u21 (R Z1045 u17 17) 21),(R Z4050 u76 76),(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z5183 u56 56),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2478,(R Z5807 u56 56),Z2478,Z2478⟩⟩,⟨⟨Z382,(R Z3288 u56 56),Z382,Z382⟩,⟨(R u25 Z1295 25),Z4706,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨(R u99 Z2004 99),Z5346,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2681⟩,⟨⟨Z590,Z3460,Z590,Z590⟩,⟨Z1524,Z4868,Z1524,Z1524⟩,⟨(R u10 Z2151 10),(R (R Z5490 u56 56) u106 106),(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3046,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z802,Z3817,Z802,Z802⟩,⟨Z1632,(R Z5031 u76 76),Z1632,Z1632⟩,⟨(R u45 Z2335 45),(R Z5676 u56 56),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z299,Z3205,Z299,Z299⟩,⟨Z1121,Z4234,Z1121,Z1121⟩,⟨Z1858,(R Z5218 u56 56),Z1858,Z1858⟩,⟨(R u49 Z2497 49),(R Z5832 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z404,Z3309,Z404,Z404⟩,⟨Z1377,Z4751,Z1377,Z1377⟩,⟨Z2032,(R Z5378 u56 56),Z2032,Z2032⟩,(R Z2758 u56 56)⟩,⟨⟨(R u10 Z688 10),Z3553,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1546,Z4889,Z1546,Z1546⟩,⟨(R u99 Z2230 99),Z5515,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2891⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3084,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z828 u76 76),Z3853,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1658,(R (R Z5052 u56 56) u76 76),Z1658,Z1658⟩,⟨(R u109 Z2411 109),(R Z5732 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z325,Z3242,Z325,Z325⟩,⟨Z1172,(R Z4354 u56 56),Z1172,Z1172⟩,⟨Z1943,Z5265,Z1943,Z1943⟩,⟨Z2522,(R Z5858 u56 56),Z2522,Z2522⟩⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3325,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨(R u84 Z1422 84),Z4790,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2058,Z5437,Z2058,Z2058⟩,Z2783⟩,⟨⟨Z730,Z3613,Z730,Z730⟩,⟨Z1562,(R (R Z4917 u56 56) u76 76),Z1562,Z1562⟩,⟨Z2253,Z5585,Z2253,Z2253⟩,Z2962⟩⟩,⟨⟨⟨Z247,(R u109 Z3134 109),Z247,Z247⟩,⟨(R u84 Z1009 84),Z3881,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z5120 u106 106),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2456,(R Z5764 u56 56),Z2456,Z2456⟩⟩,⟨⟨Z346,Z3262,Z346,Z346⟩,⟨(R u84 Z1219 84),(R Z4607 u56 56),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1968,Z5304,Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z5884,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z550,Z3388,Z550,Z550⟩,⟨(R (R Z1498 u85 85) u89 89),Z4818,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2074,Z5468,Z2074,Z2074⟩,Z2817⟩,⟨⟨Z761,Z3688,Z761,Z761⟩,⟨Z1582,(R Z4961 u76 76),Z1582,Z1582⟩,⟨Z2273,Z5622,Z2273,Z2273⟩,(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3024,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,Z3764,Z784,Z784⟩,⟨Z1603,(R Z5011 u76 76),Z1603,Z1603⟩,⟨(R u109 Z2321 109),(R Z5647 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3189,Z286,Z286⟩,⟨(R u21 (R Z1049 u17 17) 21),(R Z4102 u76 76),(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R Z1843 u35 35),Z5197,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2482,(R Z5813 u56 56),Z2482,Z2482⟩⟩,⟨⟨Z388,Z3293,Z388,Z388⟩,⟨Z1332,(R Z4734 u76 76),Z1332,Z1332⟩,⟨(R u99 Z2010 99),(R Z5359 u56 56),(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u109 Z651 109),Z3469,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1528,Z4875,Z1528,Z1528⟩,⟨Z2196,(R Z5495 u56 56),Z2196,Z2196⟩,Z2871⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3050,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z807,Z3822,Z807,Z807⟩,⟨Z1636,(R (R (R Z5038 u56 56) u76 76) u106 106),Z1636,Z1636⟩,⟨(R u109 Z2363 109),Z5693,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z307,Z3210,Z307,Z307⟩,⟨(R Z1125 u85 85),Z4242,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R u109 Z1899 109),Z5236,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u49 (R Z2505 u17 17) 49),(R Z5838 u106 106),(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3313,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1387,Z4759,Z1387,Z1387⟩,⟨Z2039,(R Z5386 u56 56),Z2039,Z2039⟩,Z2763⟩,⟨⟨Z705,Z3560,Z705,Z705⟩,⟨Z1550,Z4895,Z1550,Z1550⟩,⟨Z2238,(R Z5528 u56 56),Z2238,Z2238⟩,(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3091,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z920 84),Z3857,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1723,(R Z5069 u56 56),Z1723,Z1723⟩,⟨(R u109 Z2421 109),Z5738,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z330,Z3247,Z330,Z330⟩,⟨(R Z1176 u85 85),(R Z4442 u106 106),(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1953,(R Z5273 u56 56),Z1953,Z1953⟩,⟨(R u113 Z2549 113),(R Z5865 u56 56),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z518,Z3337,Z518,Z518⟩,⟨(R u84 Z1435 84),Z4797,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2062,Z5449,Z2062,Z2062⟩,Z2787⟩,⟨⟨Z746,Z3619,Z746,Z746⟩,⟨Z1566,(R (R Z4930 u76 76) u106 106),Z1566,Z1566⟩,⟨Z2257,Z5597,Z2257,Z2257⟩,Z2967⟩⟩,⟨⟨⟨Z262,(R u109 Z3143 109),Z262,Z262⟩,⟨(R u84 Z1013 84),Z3887,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1796 99),Z5127,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2460,(R Z5772 u106 106),Z2460,Z2460⟩⟩,⟨⟨Z350,Z3267,Z350,Z350⟩,⟨(R u84 Z1226 84),(R Z4634 u56 56),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1972,Z5311,Z1972,Z1972⟩,⟨(R u113 Z2614 113),Z5888,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z556,Z3415,Z556,Z556⟩,⟨Z1505,Z4833,Z1505,Z1505⟩,⟨Z2078,(R Z5477 u56 56),Z2078,Z2078⟩,Z2823⟩,⟨⟨Z768,Z3692,Z768,Z768⟩,⟨Z1586,(R (R Z4972 u76 76) u106 106),Z1586,Z1586⟩,⟨(R (R Z2290 u76 76) u106 106),Z5626,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z2997 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3005,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,Z3726,Z773,Z773⟩,⟨Z1591,(R Z4986 u76 76),Z1591,Z1591⟩,⟨(R u45 Z2299 45),(R Z5633 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z270,Z3158,Z270,Z270⟩,⟨(R u84 Z1018 84),(R Z3899 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1808 99),Z5156,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2470,Z5787,Z2470,Z2470⟩⟩,⟨⟨Z357,Z3276,Z357,Z357⟩,⟨(R u25 (R Z1257 u17 17) 25),Z4674,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z1977,Z5322,Z1977,Z1977⟩,(R u84 Z2667 84)⟩,⟨⟨(R Z562 u76 76),Z3424,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1515,Z4844,Z1515,Z1515⟩,⟨(R u45 Z2084 45),Z5483,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2833⟩⟩,⟨⟨⟨Z35,Z3032,Z35,Z35⟩,⟨Z794,Z3773,Z794,Z794⟩,⟨Z1610,(R (R Z5022 u76 76) u106 106),Z1610,Z1610⟩,⟨(R u109 Z2326 109),Z5652,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,Z3197,Z291,Z291⟩,⟨(R u21 Z1086 21),Z4131,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u99 Z1848 99),Z5211,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2487,Z5823,Z2487,Z2487⟩⟩,⟨⟨Z394,Z3301,Z394,Z394⟩,⟨Z1341,(R (R Z4744 u76 76) u106 106),Z1341,Z1341⟩,⟨(R u99 Z2020 99),(R Z5366 u106 106),(R u99 Z2020 99),(R u99 Z2020 99)⟩,(R Z2731 u85 85)⟩,⟨⟨(R u109 Z663 109),Z3475,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1537,Z4880,Z1537,Z1537⟩,⟨Z2219,(R Z5503 u56 56),Z2219,Z2219⟩,Z2881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3058,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z818,Z3843,Z818,Z818⟩,⟨Z1646,(R (R Z5043 u56 56) u76 76),Z1646,Z1646⟩,⟨(R u45 Z2384 45),(R Z5713 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z317,Z3222,Z317,Z317⟩,⟨(R u21 Z1143 21),Z4271,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1920 u97 97),Z5245,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z5847 u56 56) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u10 Z475 10),Z3318,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1392,Z4773,Z1392,Z1392⟩,⟨(R Z2051 u56 56),(R Z5408 u56 56),(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z2773⟩,⟨⟨(R Z718 u74 74),Z3602,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1555,Z4902,Z1555,Z1555⟩,⟨Z2246,(R Z5567 u106 106),Z2246,Z2246⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3099,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z968 84),Z3868,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1735,Z5083,Z1735,Z1735⟩,⟨Z2435,(R Z5748 u56 56),Z2435,Z2435⟩⟩,⟨⟨Z335,Z3255,Z335,Z335⟩,⟨(R Z1181 u85 85),(R Z4498 u56 56),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z1961,Z5289,Z1961,Z1961⟩,⟨(R u113 Z2555 113),Z5873,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z531,Z3376,Z531,Z531⟩,⟨(R u25 (R u21 Z1452 21) 25),Z4805,(R u25 (R u21 Z1452 21) 25),(R u25 (R u21 Z1452 21) 25)⟩,⟨Z2067,Z5459,Z2067,Z2067⟩,(R Z2809 u56 56)⟩,⟨⟨Z753,Z3637,Z753,Z753⟩,⟨Z1573,(R Z4941 u76 76),Z1573,Z1573⟩,⟨Z2262,Z5607,Z2262,Z2262⟩,Z2972⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u9 9) u17 17),Z3012,(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R u1 Z18 1) u9 9) u17 17)⟩,⟨Z777,Z3732,Z777,Z777⟩,⟨Z1596,(R (R Z4995 u76 76) u106 106),Z1596,Z1596⟩,⟨(R u109 Z2314 109),(R Z5639 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z275,Z3176,Z275,Z275⟩,⟨(R u84 Z1022 84),Z4019,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5168 u56 56),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2474,(R Z5797 u106 106),Z2474,Z2474⟩⟩,⟨⟨Z369,(R Z3285 u56 56),Z369,Z369⟩,⟨Z1288,(R Z4694 u56 56),Z1288,Z1288⟩,⟨Z1997,Z5329,Z1997,Z1997⟩,(R u84 Z2673 84)⟩,⟨⟨(R u10 Z569 10),Z3430,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1521,Z4856,Z1521,Z1521⟩,⟨(R (R Z2133 u97 97) u106 106),Z5487,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3041,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z798,Z3813,Z798,Z798⟩,⟨Z1629,(R Z5026 u76 76),Z1629,Z1629⟩,⟨(R u45 Z2330 45),Z5661,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z296,Z3202,Z296,Z296⟩,⟨Z1118,Z4194,Z1118,Z1118⟩,⟨(R u99 Z1852 99),(R Z5215 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2493 49),(R Z5828 u56 56),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z401,Z3306,Z401,Z401⟩,⟨Z1360,(R Z4748 u76 76),Z1360,Z1360⟩,⟨Z2027,Z5370,Z2027,Z2027⟩,(R Z2755 u56 56)⟩,⟨⟨(R u10 Z682 10),Z3522,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1542,(R (R Z4885 u56 56) u106 106),Z1542,Z1542⟩,⟨(R u99 Z2224 99),Z5508,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2888⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3080,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z825 u76 76),Z3849,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1655,(R (R Z5047 u56 56) u76 76),Z1655,Z1655⟩,⟨(R u45 Z2398 45),Z5726,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z322,Z3236,Z322,Z322⟩,⟨Z1163,Z4335,Z1163,Z1163⟩,⟨Z1937,Z5258,Z1937,Z1937⟩,⟨(R u113 Z2517 113),(R Z5853 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u10 Z479 10),Z3322,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u20 Z1405 20),Z4784,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2055 u56 56),Z5416,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z2780⟩,⟨⟨(R Z723 u74 74),Z3609,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1559,(R Z4912 u76 76),Z1559,Z1559⟩,⟨Z2250,(R Z5577 u56 56),Z2250,Z2250⟩,Z2958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3103,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1000 20),Z3878,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1751,(R Z5098 u56 56),Z1751,Z1751⟩,⟨Z2453,(R Z5757 u56 56),Z2453,Z2453⟩⟩,⟨⟨Z342,Z3259,Z342,Z342⟩,⟨(R u84 Z1213 84),(R Z4575 u56 56),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1965,(R Z5299 u56 56),Z1965,Z1965⟩,⟨Z2575,Z5880,Z2575,Z2575⟩⟩,⟨⟨(R Z536 u9 9),Z3384,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z4809 u56 56),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2071,Z5464,Z2071,Z2071⟩,Z2813⟩,⟨⟨Z758,Z3654,Z758,Z758⟩,⟨Z1577,(R (R Z4948 u56 56) u76 76),Z1577,Z1577⟩,⟨Z2266,Z5619,Z2266,Z2266⟩,Z2983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3021,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z781,Z3758,Z781,Z781⟩,⟨Z1600,(R Z5006 u76 76),Z1600,Z1600⟩,⟨(R u109 Z2318 109),(R Z5643 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z282,Z3183,Z282,Z282⟩,⟨(R u21 (R Z1046 u17 17) 21),(R Z4058 u76 76),(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1818,(R Z5188 u56 56),Z1818,Z1818⟩,⟨Z2479,Z5808,Z2479,Z2479⟩⟩,⟨⟨Z383,(R Z3289 u56 56),Z383,Z383⟩,⟨(R u25 (R u10 Z1298 10) 25),(R Z4719 u56 56),(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨Z2006,(R Z5348 u56 56),Z2006,Z2006⟩,(R u49 Z2682 49)⟩,⟨⟨(R u45 Z622 45),Z3463,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1525,Z4871,Z1525,Z1525⟩,⟨(R u10 Z2152 10),(R Z5491 u106 106),(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3047,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z803,Z3818,Z803,Z803⟩,⟨Z1633,(R (R Z5032 u56 56) u76 76),Z1633,Z1633⟩,⟨(R u109 Z2357 109),(R Z5683 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3206,Z300,Z300⟩,⟨Z1122,Z4235,Z1122,Z1122⟩,⟨Z1870,Z5219,Z1870,Z1870⟩,⟨(R u49 Z2499 49),(R Z5833 u56 56),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z405,Z3310,Z405,Z405⟩,⟨Z1384,Z4752,Z1384,Z1384⟩,⟨Z2034,Z5382,Z2034,Z2034⟩,Z2759⟩,⟨⟨Z695,Z3555,Z695,Z695⟩,⟨Z1547,(R Z4890 u56 56),Z1547,Z1547⟩,⟨(R u99 Z2232 99),(R Z5517 u56 56),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2892⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3085,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z829 u76 76),Z3854,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5053 u56 56) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z5734 u56 56) u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z326,Z3243,Z326,Z326⟩,⟨Z1173,Z4366,Z1173,Z1173⟩,⟨Z1944,Z5267,Z1944,Z1944⟩,⟨(R u49 Z2527 49),(R Z5859 u56 56),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z3326,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u84 Z1425 84),Z4791,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2059,(R Z5439 u56 56),Z2059,Z2059⟩,Z2784⟩,⟨⟨Z732,Z3614,Z732,Z732⟩,⟨Z1563,(R Z4922 u76 76),Z1563,Z1563⟩,⟨Z2254,Z5592,Z2254,Z2254⟩,Z2963⟩⟩,⟨⟨⟨Z256,(R u109 Z3137 109),Z256,Z256⟩,⟨(R u84 Z1010 84),Z3882,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1761 u97 97),Z5121,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2457,(R Z5769 u106 106),Z2457,Z2457⟩⟩,⟨⟨Z347,Z3263,Z347,Z347⟩,⟨(R u84 Z1220 84),Z4610,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1969,(R Z5307 u56 56),Z1969,Z1969⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5885,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z551,Z3390,Z551,Z551⟩,⟨(R (R Z1499 u85 85) u89 89),Z4825,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2075,(R Z5469 u56 56),Z2075,Z2075⟩,Z2818⟩,⟨⟨Z762,Z3689,Z762,Z762⟩,⟨Z1583,(R (R Z4962 u56 56) u76 76),Z1583,Z1583⟩,⟨Z2274,Z5623,Z2274,Z2274⟩,Z2994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3025,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,Z3765,Z785,Z785⟩,⟨Z1604,(R Z5012 u76 76),Z1604,Z1604⟩,⟨(R u109 Z2322 109),(R Z5648 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z287,Z3191,Z287,Z287⟩,⟨Z1076,(R Z4103 u76 76),Z1076,Z1076⟩,⟨Z1844,Z5199,Z1844,Z1844⟩,⟨Z2483,Z5815,Z2483,Z2483⟩⟩,⟨⟨Z389,Z3295,Z389,Z389⟩,⟨(R (R Z1335 u74 74) u89 89),(R Z4735 u76 76),(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2013,Z5361,Z2013,Z2013⟩,(R u113 Z2712 113)⟩,⟨⟨(R u109 Z654 109),Z3470,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1530,(R Z4876 u106 106),Z1530,Z1530⟩,⟨Z2199,Z5498,Z2199,Z2199⟩,Z2874⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3051,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨Z811,Z3823,Z811,Z811⟩,⟨Z1638,(R (R Z5039 u76 76) u106 106),Z1638,Z1638⟩,⟨(R u109 Z2364 109),(R Z5698 u56 56),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z308,Z3211,Z308,Z308⟩,⟨(R Z1126 u85 85),Z4258,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u109 Z1905 109),Z5238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2506 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u10 Z470 10),Z3314,(R u10 Z470 10),(R u10 Z470 10)⟩,⟨(R Z1388 u89 89),Z4760,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2041,Z5389,Z2041,Z2041⟩,Z2768⟩,⟨⟨Z711,Z3561,Z711,Z711⟩,⟨Z1551,Z4897,Z1551,Z1551⟩,⟨Z2242,(R Z5552 u106 106),Z2242,Z2242⟩,(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3092,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z921 84),Z3858,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1724,Z5072,Z1724,Z1724⟩,⟨(R u109 Z2422 109),(R Z5739 u56 56),(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z331,Z3248,Z331,Z331⟩,⟨(R Z1177 u85 85),Z4446,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z1954,Z5279,Z1954,Z1954⟩,⟨(R u113 Z2550 113),Z5867,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z519,Z3343,Z519,Z519⟩,⟨(R u84 Z1438 84),Z4798,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2063,(R Z5450 u56 56),Z2063,Z2063⟩,Z2801⟩,⟨⟨Z748,Z3620,Z748,Z748⟩,⟨Z1568,(R Z4931 u76 76),Z1568,Z1568⟩,⟨Z2258,(R Z5601 u106 106),Z2258,Z2258⟩,Z2968⟩⟩,⟨⟨⟨Z263,(R u109 Z3145 109),Z263,Z263⟩,⟨(R u84 Z1014 84),Z3888,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1797 99),(R Z5134 u56 56),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2461,(R Z5775 u56 56),Z2461,Z2461⟩⟩,⟨⟨Z351,Z3268,Z351,Z351⟩,⟨(R u84 Z1227 84),(R Z4635 u56 56),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1973,Z5315,Z1973,Z1973⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5889,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z557,Z3417,Z557,Z557⟩,⟨Z1506,Z4836,Z1506,Z1506⟩,⟨Z2079,Z5478,Z2079,Z2079⟩,Z2827⟩,⟨⟨Z769,Z3694,Z769,Z769⟩,⟨Z1587,(R Z4973 u76 76),Z1587,Z1587⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5628 u56 56),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R Z2998 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3006,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z774,Z3727,Z774,Z774⟩,⟨Z1593,(R (R Z4987 u56 56) u76 76),Z1593,Z1593⟩,⟨(R u45 Z2305 45),(R (R Z5634 u56 56) u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z271,Z3169,Z271,Z271⟩,⟨(R u84 Z1019 84),(R Z3975 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1809 99),(R Z5158 u106 106),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨Z2471,(R Z5792 u56 56),Z2471,Z2471⟩⟩,⟨⟨Z362,Z3277,Z362,Z362⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),Z4675,(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨Z1985,(R Z5323 u56 56),Z1985,Z1985⟩,(R u84 Z2669 84)⟩,⟨⟨(R Z563 u76 76),Z3425,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1516,(R Z4845 u56 56),Z1516,Z1516⟩,⟨(R u109 Z2121 109),(R Z5484 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2834⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3035,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z795,Z3774,Z795,Z795⟩,⟨Z1616,(R Z5023 u76 76),Z1616,Z1616⟩,⟨(R u109 Z2327 109),Z5653,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z293,Z3199,Z293,Z293⟩,⟨Z1096,(R Z4163 u106 106),Z1096,Z1096⟩,⟨(R u99 Z1849 99),Z5212,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2490 49),(R Z5824 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z395,Z3302,Z395,Z395⟩,⟨(R u25 Z1353 25),(R Z4745 u76 76),(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨(R u99 Z2021 99),Z5367,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2734⟩,⟨⟨Z665,Z3517,Z665,Z665⟩,⟨Z1538,Z4881,Z1538,Z1538⟩,⟨(R u99 Z2220 99),(R Z5504 u56 56),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2882⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3064,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z819,Z3845,Z819,Z819⟩,⟨Z1647,(R Z5044 u76 76),Z1647,Z1647⟩,⟨(R u45 Z2385 45),Z5716,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z318,Z3229,Z318,Z318⟩,⟨(R u21 Z1144 21),Z4322,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1924,Z5246,Z1924,Z1924⟩,⟨(R u113 Z2512 113),(R (R Z5848 u56 56) u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u10 Z476 10),Z3319,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R Z1393 u89 89),Z4775,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2052,Z5411,Z2052,Z2052⟩,Z2774⟩,⟨⟨(R Z719 u74 74),Z3604,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1556,(R Z4905 u76 76),Z1556,Z1556⟩,⟨Z2247,(R (R Z5568 u56 56) u106 106),Z2247,Z2247⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3100,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z969 84),Z3874,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1736,(R Z5084 u56 56),Z1736,Z1736⟩,⟨Z2440,(R Z5749 u56 56),Z2440,Z2440⟩⟩,⟨⟨Z336,Z3256,Z336,Z336⟩,⟨(R u20 Z1193 20),Z4534,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1962,(R (R Z5294 u56 56) u106 106),Z1962,Z1962⟩,⟨(R u113 Z2556 113),Z5874,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z533 u9 9),Z3378,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u25 (R u21 Z1458 21) 25),(R Z4806 u106 106),(R u25 (R u21 Z1458 21) 25),(R u25 (R u21 Z1458 21) 25)⟩,⟨Z2068,(R Z5460 u56 56),Z2068,Z2068⟩,(R Z2810 u56 56)⟩,⟨⟨Z755,Z3639,Z755,Z755⟩,⟨Z1574,(R Z4943 u76 76),Z1574,Z1574⟩,⟨Z2263,Z5616,Z2263,Z2263⟩,Z2973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3015,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z3733,Z778,Z778⟩,⟨Z1597,(R Z4997 u76 76),Z1597,Z1597⟩,⟨(R u109 Z2315 109),Z5640,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z276,Z3179,Z276,Z276⟩,⟨(R u21 Z1025 21),Z4030,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5171,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2476,(R (R Z5798 u56 56) u106 106),Z2476,Z2476⟩⟩,⟨⟨Z380,(R Z3286 u56 56),Z380,Z380⟩,⟨(R u25 (R u10 Z1291 10) 25),Z4698,(R u25 (R u10 Z1291 10) 25),(R u25 (R u10 Z1291 10) 25)⟩,⟨(R Z1998 u35 35),Z5331,(R Z1998 u35 35),(R Z1998 u35 35)⟩,(R u84 Z2674 84)⟩,⟨⟨Z572,Z3439,Z572,Z572⟩,⟨Z1522,Z4859,Z1522,Z1522⟩,⟨(R u10 Z2140 10),(R Z5488 u106 106),(R u10 Z2140 10),(R u10 Z2140 10)⟩,Z2838⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z799,Z3814,Z799,Z799⟩,⟨Z1630,(R (R Z5029 u76 76) u106 106),Z1630,Z1630⟩,⟨(R u45 Z2331 45),Z5662,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z297,Z3203,Z297,Z297⟩,⟨Z1119,Z4195,Z1119,Z1119⟩,⟨(R u99 Z1853 99),Z5216,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2495 49),Z5829,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z402,Z3307,Z402,Z402⟩,⟨Z1373,(R Z4749 u76 76),Z1373,Z1373⟩,⟨Z2030,Z5371,Z2030,Z2030⟩,(R Z2756 u56 56)⟩,⟨⟨(R u10 Z683 10),Z3524,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1543,(R Z4886 u106 106),Z1543,Z1543⟩,⟨Z2225,Z5509,Z2225,Z2225⟩,Z2889⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3081,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z826 u76 76),Z3850,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1656,(R Z5050 u76 76),Z1656,Z1656⟩,⟨(R u109 Z2409 109),Z5727,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z323,Z3238,Z323,Z323⟩,⟨Z1164,Z4339,Z1164,Z1164⟩,⟨Z1938,Z5263,Z1938,Z1938⟩,⟨(R u113 Z2519 113),Z5854,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z3323,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u20 Z1411 20),Z4787,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2056 u56 56),(R Z5424 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z2781⟩,⟨⟨Z724,Z3610,Z724,Z724⟩,⟨Z1560,(R Z4915 u76 76),Z1560,Z1560⟩,⟨Z2251,(R Z5582 u56 56),Z2251,Z2251⟩,Z2959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3104,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1007 84),Z3879,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1754,Z5101,Z1754,Z1754⟩,⟨Z2454,Z5760,Z2454,Z2454⟩⟩,⟨⟨Z343,Z3260,Z343,Z343⟩,⟨(R u84 Z1214 84),Z4603,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1966,Z5302,Z1966,Z1966⟩,⟨(R u49 Z2586 49),Z5881,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z537,Z3385,Z537,Z537⟩,⟨(R (R Z1495 u85 85) u89 89),Z4810,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2072,Z5465,Z2072,Z2072⟩,Z2815⟩,⟨⟨Z759,Z3671,Z759,Z759⟩,⟨Z1578,(R Z4951 u76 76),Z1578,Z1578⟩,⟨Z2267,Z5620,Z2267,Z2267⟩,Z2985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3022,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z782,Z3760,Z782,Z782⟩,⟨Z1601,(R Z5007 u76 76),Z1601,Z1601⟩,⟨(R u109 Z2319 109),Z5644,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,Z3185,Z283,Z283⟩,⟨(R u21 Z1047 21),(R Z4070 u76 76),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1829,(R Z5189 u56 56),Z1829,Z1829⟩,⟨Z2480,(R Z5811 u56 56),Z2480,Z2480⟩⟩,⟨⟨Z384,(R Z3290 u56 56),Z384,Z384⟩,⟨(R u10 Z1307 10),Z4726,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u99 Z2008 99),Z5352,(R u99 Z2008 99),(R u99 Z2008 99)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R u45 Z634 45),Z3465,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1526,(R Z4872 u56 56),Z1526,Z1526⟩,⟨(R u10 Z2156 10),(R Z5493 u106 106),(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z2869⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3048,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z805,Z3820,Z805,Z805⟩,⟨Z1634,(R (R Z5036 u76 76) u106 106),Z1634,Z1634⟩,⟨(R u109 Z2358 109),(R (R Z5689 u56 56) u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z302,Z3207,Z302,Z302⟩,⟨(R Z1123 u85 85),(R Z4238 u56 56),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1871,Z5220,Z1871,Z1871⟩,⟨(R u49 Z2500 49),(R Z5834 u56 56),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3311,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1385,Z4753,Z1385,Z1385⟩,⟨Z2035,(R Z5383 u106 106),Z2035,Z2035⟩,(R Z2760 u56 56)⟩,⟨⟨Z699,Z3557,Z699,Z699⟩,⟨Z1548,Z4893,Z1548,Z1548⟩,⟨(R u99 Z2233 99),(R Z5525 u106 106),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z2893⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3088,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3855,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5058,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2419 109),(R Z5735 u106 106),(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z328,Z3244,Z328,Z328⟩,⟨Z1174,Z4374,Z1174,Z1174⟩,⟨Z1949,Z5268,Z1949,Z1949⟩,⟨(R u49 Z2528 49),(R Z5863 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z3327,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u84 Z1429 84),Z4794,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2060,Z5442,Z2060,Z2060⟩,Z2785⟩,⟨⟨Z741,Z3616,Z741,Z741⟩,⟨Z1564,(R Z4924 u76 76),Z1564,Z1564⟩,⟨Z2255,(R Z5594 u56 56),Z2255,Z2255⟩,Z2964⟩⟩,⟨⟨⟨Z258,(R u109 Z3139 109),Z258,Z258⟩,⟨(R u84 Z1011 84),Z3885,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5123 u56 56),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2458,(R (R Z5770 u56 56) u106 106),Z2458,Z2458⟩⟩,⟨⟨Z348,Z3264,Z348,Z348⟩,⟨(R u84 Z1221 84),Z4618,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1970,(R Z5308 u56 56),Z1970,Z1970⟩,⟨(R u113 Z2612 113),Z5886,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z554,Z3412,Z554,Z554⟩,⟨Z1500,(R Z4831 u106 106),Z1500,Z1500⟩,⟨Z2076,Z5472,Z2076,Z2076⟩,Z2821⟩,⟨⟨Z764,Z3690,Z764,Z764⟩,⟨Z1584,(R Z4965 u76 76),Z1584,Z1584⟩,⟨Z2276,Z5624,Z2276,Z2276⟩,(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3026,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z786,Z3767,Z786,Z786⟩,⟨Z1605,(R Z5016 u76 76),Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R Z5649 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z288,Z3193,Z288,Z288⟩,⟨(R u21 Z1080 21),(R (R Z4106 u56 56) u76 76),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u99 Z1845 99),(R Z5204 u56 56),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2484,(R Z5817 u106 106),Z2484,Z2484⟩⟩,⟨⟨Z390,Z3296,Z390,Z390⟩,⟨(R (R Z1337 u74 74) u89 89),(R Z4738 u76 76),(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨(R u99 Z2015 99),Z5363,(R u99 Z2015 99),(R u99 Z2015 99)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u109 Z657 109),Z3471,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1532,Z4877,Z1532,Z1532⟩,⟨Z2212,(R Z5499 u56 56),Z2212,Z2212⟩,Z2875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3052,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z812,Z3824,Z812,Z812⟩,⟨Z1640,(R (R Z5040 u76 76) u106 106),Z1640,Z1640⟩,⟨(R u109 Z2365 109),Z5699,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z309,Z3216,Z309,Z309⟩,⟨Z1129,Z4262,Z1129,Z1129⟩,⟨(R u109 Z1906 109),(R Z5240 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2507 113),(R Z5842 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u10 Z471 10),Z3315,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1389 u89 89),Z4763,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2043,(R Z5393 u56 56),Z2043,Z2043⟩,Z2770⟩,⟨⟨Z712,Z3598,Z712,Z712⟩,⟨Z1552,(R Z4898 u56 56),Z1552,Z1552⟩,⟨Z2243,(R Z5555 u56 56),Z2243,Z2243⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3094,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z923 84),Z3860,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1726,Z5073,Z1726,Z1726⟩,⟨(R u109 Z2423 109),(R Z5743 u56 56),(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z332,Z3250,Z332,Z332⟩,⟨(R Z1178 u85 85),Z4450,(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨Z1956,(R Z5281 u56 56),Z1956,Z1956⟩,⟨(R u113 Z2551 113),(R Z5869 u56 56),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z520,Z3372,Z520,Z520⟩,⟨Z1447,Z4802,Z1447,Z1447⟩,⟨Z2064,Z5453,Z2064,Z2064⟩,Z2805⟩,⟨⟨Z749,Z3632,Z749,Z749⟩,⟨Z1569,(R Z4932 u76 76),Z1569,Z1569⟩,⟨Z2259,Z5602,Z2259,Z2259⟩,Z2969⟩⟩,⟨⟨⟨Z267,(R u109 Z3147 109),Z267,Z267⟩,⟨(R u84 Z1015 84),Z3889,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 Z1798 99),(R Z5144 u56 56),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2466,(R Z5779 u56 56),Z2466,Z2466⟩⟩,⟨⟨Z352,Z3270,Z352,Z352⟩,⟨Z1232,Z4638,Z1232,Z1232⟩,⟨Z1974,Z5316,Z1974,Z1974⟩,⟨(R u113 (R u99 Z2617 99) 113),Z5890,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3418,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1508,Z4837,Z1508,Z1508⟩,⟨Z2080,Z5480,Z2080,Z2080⟩,Z2828⟩,⟨⟨Z770,Z3696,Z770,Z770⟩,⟨Z1588,(R Z4982 u76 76),Z1588,Z1588⟩,⟨(R (R Z2292 u76 76) u106 106),Z5629,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z2999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=fstP) (a:=cutA) (depth:=6) (init4 good) fstOK) p529234 ok529234)
